/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.SubgroupProduct
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Harish-Chandra's `Ξ` function

Let `G` be a locally compact topological group, `P` a closed subgroup, and `K` a compact subgroup
satisfying the Iwasawa decomposition `G = P K`. Write `δ_P` for the modular character
`MeasureTheory.Measure.modularCharacter` of `P`. Since `P ∩ K` is compact in `P`, `δ_P` is trivial
on `P ∩ K`, so `ρ(p k) := δ_P(p)` is well-defined and continuous on `G`
(`Subgroup.harishChandraRho`). **Harish-Chandra's function** (`Subgroup.harishChandraXi`) is the
average

`Ξ(g) = ∫_K δ_P(p(k g))^{1/2} dk`,

where `dk` is the Haar probability measure `TauCeti.haarProb ↥K` on `K`.

This file establishes the elementary, second-countable Hausdorff, and unimodular properties of `Ξ`:
positivity, continuity, `K`-bi-invariance, the doubling identity `∫_K Ξ(g₁ k g₂) dk = Ξ(g₁) Ξ(g₂)`
(so `Ξ` is a spherical function for `(G, K)`), normalization `Ξ ≡ 1` when `P` is unimodular (in
particular `P = G` unimodular or `G` commutative), the inversion formula
`Ξ(g) = δ_G(g) Ξ(g⁻¹)`, comparability under right and two-sided compact translates (without
unimodularity), `K`-independence up to positive constants, and for unimodular `G` the bound
`Ξ ≤ 1` and inversion symmetry `Ξ(g⁻¹) = Ξ(g)`. The compact-picture unitary normalized trivial
induction `π_min` and the matrix-coefficient identity `⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)` are proved in
`TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.UnitaryInduction`.

## Main definitions

* `Subgroup.harishChandraRho P K`: the extension `p k ↦ δ_P(p)` along `G = P K`.
* `Subgroup.harishChandraXi P K`: Harish-Chandra's function `Ξ(g) = ∫_K ρ(k g)^{1/2} dk`.

## Main results

* `Subgroup.harishChandraXi_pos`, `Subgroup.continuous_harishChandraXi`,
  `Subgroup.harishChandraXi_one`, `Subgroup.biInvariant_harishChandraXi`: `Ξ` is continuous,
  strictly positive, `K`-bi-invariant, and takes the value `1` at `1`.
* `Subgroup.integral_harishChandraXi_mul_mul`: **doubling identity**
  `∫_K Ξ(g₁ k g₂) dk = Ξ(g₁) Ξ(g₂)` for any left-invariant probability measure `dk` on `K`.
* `Subgroup.isSphericalFunction_harishChandraXi`: `Ξ` is a spherical function for `(G, K)`.
* `Subgroup.harishChandraXi_eq_one_of_modularCharacter_eq_one`,
  `Subgroup.harishChandraXi_top_eq_one`, `Subgroup.harishChandraXi_eq_one_of_comm`: when `P` is
  unimodular (in particular `P = G` with `G` unimodular, or `G` commutative), `Ξ ≡ 1`.
* `Subgroup.harishChandraXi_eq_modularCharacter_mul_inv`, `Subgroup.harishChandraXi_inv`,
  `Subgroup.harishChandraXi_le_one`: `Ξ(g) = δ_G(g) Ξ(g⁻¹)` on second-countable locally compact
  Hausdorff `G`, and `Ξ(g⁻¹) = Ξ(g)` and `Ξ(g) ≤ 1` when `G` is unimodular.
* `Subgroup.exists_harishChandraXi_mul_le`, `Subgroup.exists_harishChandraXi_mul_mul_le`:
  comparability of `Ξ` under right and two-sided compact translates.
* `Subgroup.exists_mul_le_harishChandraXi_and_le_mul`: independence of `K` up to positive
  constants for two decompositions `G = P K = P K'`.

## References

* **[BP15]**: Raphaël Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture
  for unitary groups: the archimedean case*, arXiv:1506.01452v3 (2015); locators use its
  pagination (§1.5).

## Provenance

Adapted from `https://github.com/SamPease/GSpinGGP` at commit
`3884ddffda17bf87d3708fc891e2c5d16799639c` (Apache 2.0, Copyright 2026 Samantha Pease):
`GSpinGGP/HarmonicAnalysis/HarishChandraXi.lean` (`IwasawaDecomp.rho`, `IwasawaDecomp.xi`, and
their elementary and unimodular properties).
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Subgroup

/-! ### 1. The Iwasawa modular function `ρ(p k) = δ_P(p)` -/

section Rho

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- When `P` is closed, `K` is compact, and `G = P K`, multiplication `P × K → G` is a quotient
map. -/
theorem isQuotientMap_mul (P K : Subgroup G) (hP : IsClosed (P : Set G)) [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) :
    IsQuotientMap fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := by
  have : IsClosed (P : Set G) := hP
  have hm : IsProperMap fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 :=
    isProperMap_fst_of_compactSpace.comp
      (ProperSMul.isProperMap_smul_pair_set (G := ↥P) (t := (K : Set G)))
  have hsurj : Function.Surjective fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := fun g ↦ by
    obtain ⟨p, hp, k, hk, e⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), e⟩
  exact hm.isClosedMap.isQuotientMap hm.continuous hsurj

open Classical in
/-- The extension of the modular character `δ_P` along `G = P K`: `p k ↦ δ_P(p)` on `P K`, and
`0` outside `P K`. When `P` is closed and `K` is compact this is independent of the choice of
factorization (`Subgroup.harishChandraRho_mul`). -/
def harishChandraRho (P K : Subgroup G) [LocallyCompactSpace ↥P] (g : G) : ℝ :=
  if h : ∃ p : ↥P, ∃ k : ↥K, (p : G) * k = g then (modularCharacter h.choose : ℝ) else 0

variable (P K : Subgroup G) [LocallyCompactSpace ↥P]

private theorem modularCharacter_eq_one_of_mem_K (hP : IsClosed (P : Set G)) [CompactSpace ↥K]
    (p : ↥P) (hp : (p : G) ∈ K) : (modularCharacter p : ℝ) = 1 := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hKP : IsCompact ((K.subgroupOf P : Subgroup ↥P) : Set ↥P) :=
    hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  rw [TauCeti.modularCharacter_eq_one_of_mem_of_isCompact hKP hp, NNReal.coe_one]

private theorem modularCharacter_eq_of_mul_eq (hP : IsClosed (P : Set G)) [CompactSpace ↥K]
    {p p' : ↥P} {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) (h : (p : G) * k = p' * k') :
    (modularCharacter p : ℝ) = (modularCharacter p' : ℝ) := by
  have hmem : ((p'⁻¹ * p : ↥P) : G) ∈ K := by
    have e : ((p'⁻¹ * p : ↥P) : G) = k' * k⁻¹ := by
      push_cast
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h]
      group
    rw [e]
    exact K.mul_mem hk' (K.inv_mem hk)
  have h1 := modularCharacter_eq_one_of_mem_K P K hP (p'⁻¹ * p) hmem
  rw [map_mul, map_inv, NNReal.coe_mul, NNReal.coe_inv] at h1
  have hp' : (modularCharacter p' : ℝ) ≠ 0 := by exact_mod_cast (modularCharacterFun_pos p').ne'
  field_simp at h1
  exact h1

/-- `ρ(g) = 0` outside `P K`. -/
theorem harishChandraRho_of_notMem {g : G} (hg : g ∉ (P : Set G) * (K : Set G)) :
    P.harishChandraRho K g = 0 := by
  have h : ¬∃ p : ↥P, ∃ k : ↥K, (p : G) * k = g := fun ⟨p, k, e⟩ ↦
    hg (Set.mem_mul.mpr ⟨p, p.property, k, k.property, e⟩)
  rw [harishChandraRho, dite_eq_right h]

/-- `ρ(g) ≥ 0` everywhere on `G`. -/
theorem harishChandraRho_nonneg (g : G) : 0 ≤ P.harishChandraRho K g := by
  unfold harishChandraRho
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- `ρ(p k) = δ_P(p)` for `p ∈ P` and `k ∈ K`. -/
theorem harishChandraRho_mul (hP : IsClosed (P : Set G)) [CompactSpace ↥K] (p : ↥P) {k : G}
    (hk : k ∈ K) : P.harishChandraRho K ((p : G) * k) = (modularCharacter p : ℝ) := by
  have hex : ∃ q : ↥P, ∃ l : ↥K, (q : G) * l = (p : G) * k := ⟨p, ⟨k, hk⟩, rfl⟩
  rw [harishChandraRho, dite_eq_left hex]
  obtain ⟨l, hl⟩ := hex.choose_spec
  exact modularCharacter_eq_of_mul_eq P K hP l.property hk hl

/-- `ρ(p) = δ_P(p)` for `p : ↥P`. -/
theorem harishChandraRho_coe (hP : IsClosed (P : Set G)) [CompactSpace ↥K] (p : ↥P) :
    P.harishChandraRho K p = (modularCharacter p : ℝ) := by
  simpa using P.harishChandraRho_mul K hP p K.one_mem

/-- `ρ(k) = 1` for `k ∈ K`. -/
theorem harishChandraRho_eq_one_of_mem (hP : IsClosed (P : Set G)) [CompactSpace ↥K] {k : G}
    (hk : k ∈ K) : P.harishChandraRho K k = 1 := by
  simpa using P.harishChandraRho_mul K hP 1 hk

/-- `ρ(1) = 1`. -/
@[simp]
theorem harishChandraRho_one (hP : IsClosed (P : Set G)) [CompactSpace ↥K] :
    P.harishChandraRho K 1 = 1 :=
  P.harishChandraRho_eq_one_of_mem K hP K.one_mem

/-- `ρ(g) > 0` for `g ∈ P K`. -/
theorem harishChandraRho_pos (hP : IsClosed (P : Set G)) [CompactSpace ↥K] {g : G}
    (hg : g ∈ (P : Set G) * (K : Set G)) : 0 < P.harishChandraRho K g := by
  obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp hg
  let p' : ↥P := ⟨p, hp⟩
  rw [P.harishChandraRho_mul K hP p' hk]
  exact_mod_cast modularCharacterFun_pos p'

/-- `ρ` is right `K`-invariant. -/
theorem harishChandraRho_mul_right (hP : IsClosed (P : Set G)) [CompactSpace ↥K] (g : G) {k : G}
    (hk : k ∈ K) : P.harishChandraRho K (g * k) = P.harishChandraRho K g := by
  by_cases hg : ∃ p : ↥P, ∃ l : ↥K, (p : G) * l = g
  · obtain ⟨p, l, rfl⟩ := hg
    rw [mul_assoc, P.harishChandraRho_mul K hP p (K.mul_mem l.property hk),
      P.harishChandraRho_mul K hP p l.property]
  · have hgk : ¬∃ p : ↥P, ∃ l : ↥K, (p : G) * l = g * k := fun ⟨p, l, h⟩ ↦
      hg ⟨p, l * ⟨k, hk⟩⁻¹, by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, h, mul_inv_cancel_right]⟩
    rw [harishChandraRho, dite_eq_right hgk, harishChandraRho, dite_eq_right hg]

/-- `ρ(p g) = δ_P(p) ρ(g)` for `p ∈ P`. -/
theorem harishChandraRho_mul_left (hP : IsClosed (P : Set G)) [CompactSpace ↥K] (p : ↥P) (g : G) :
    P.harishChandraRho K ((p : G) * g) = (modularCharacter p : ℝ) * P.harishChandraRho K g := by
  by_cases hg : ∃ q : ↥P, ∃ l : ↥K, (q : G) * l = g
  · obtain ⟨q, l, rfl⟩ := hg
    rw [← mul_assoc, ← Subgroup.coe_mul,
      P.harishChandraRho_mul K hP (p * q) l.property, P.harishChandraRho_mul K hP q l.property,
      map_mul, NNReal.coe_mul]
  · have hpg : ¬∃ q : ↥P, ∃ l : ↥K, (q : G) * l = (p : G) * g := fun ⟨q, l, h⟩ ↦
      hg ⟨p⁻¹ * q, l, by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, h, inv_mul_cancel_left]⟩
    rw [harishChandraRho, dite_eq_right hpg, harishChandraRho, dite_eq_right hg, mul_zero]

/-- **Cocycle relation**: if `x = p * k` with `p ∈ P` and `k ∈ K`, then
`ρ(x * y) = ρ(x) * ρ(k * y)`. -/
theorem harishChandraRho_mul_eq_mul (hP : IsClosed (P : Set G)) [CompactSpace ↥K] {x : G} {p : ↥P}
    {k : ↥K} (hx : (p : G) * k = x) (y : G) :
    P.harishChandraRho K (x * y) = P.harishChandraRho K x * P.harishChandraRho K ((k : G) * y) := by
  rw [← hx, mul_assoc, P.harishChandraRho_mul_left K hP p, P.harishChandraRho_mul K hP p k.property]

/-- `ρ` is continuous when `P` is closed, `K` is compact, and `G = P K`. -/
@[fun_prop]
theorem continuous_harishChandraRho (hP : IsClosed (P : Set G)) [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) : Continuous (P.harishChandraRho K) := by
  refine (P.isQuotientMap_mul K hP hPK).continuous_iff.mpr ?_
  exact ((NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).comp continuous_fst).congr
    fun x ↦ (P.harishChandraRho_mul K hP x.1 x.2.property).symm

/-- For two compact subgroups `K`, `K'` with `G = P K = P K'`, `ρ_K ≤ C ρ_{K'}` for a positive
constant `C`. -/
theorem exists_harishChandraRho_le_mul (K' : Subgroup G) (hP : IsClosed (P : Set G))
    [CompactSpace ↥K] [CompactSpace ↥K'] (hPK : (P : Set G) * (K : Set G) = univ)
    (hPK' : (P : Set G) * (K' : Set G) = univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, P.harishChandraRho K g ≤ C * P.harishChandraRho K' g := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨k₀, -, hmin⟩ := hK.exists_isMinOn ⟨1, K.one_mem⟩
    (P.continuous_harishChandraRho K' hP hPK').continuousOn
  have hm := P.harishChandraRho_pos K' hP (hPK' ▸ mem_univ k₀)
  refine ⟨(P.harishChandraRho K' k₀)⁻¹, inv_pos.mpr hm, fun g ↦ ?_⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
  let p' : ↥P := ⟨p, hp⟩
  rw [P.harishChandraRho_mul K hP p' hk, P.harishChandraRho_mul_left K' hP p',
    ← mul_assoc, mul_comm _ (modularCharacter p' : ℝ), mul_assoc]
  refine le_mul_of_one_le_right (NNReal.coe_nonneg _) ?_
  rw [inv_mul_eq_div, one_le_div hm]
  exact hmin hk

end Rho

/-! ### 2. Harish-Chandra's function `Ξ` and its spherical properties -/

section Xi

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Harish-Chandra's function** `Ξ(g) = ∫_K δ_P(p(k g))^{1/2} dk`, where `dk` is the Haar
probability measure `TauCeti.haarProb ↥K` on `K`. -/
def harishChandraXi (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K] (g : G) : ℝ :=
  ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂TauCeti.haarProb ↥K

variable (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

/-- Unfolding lemma for `Subgroup.harishChandraXi`. -/
theorem harishChandraXi_def (g : G) :
    P.harishChandraXi K g =
      ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂TauCeti.haarProb ↥K := by
  rw [harishChandraXi]

/-- `Ξ(g)` equals `∫_K ρ(k g)^{1/2} dν` for every left-invariant probability measure `ν` on `K`. -/
theorem harishChandraXi_eq_integral (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (g : G) :
    P.harishChandraXi K g = ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂ν := by
  rw [TauCeti.eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure ↥K ν, harishChandraXi_def]

/-- `Ξ(g) ≥ 0`. -/
theorem harishChandraXi_nonneg (g : G) : 0 ≤ P.harishChandraXi K g :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- `Ξ(1) = 1`. -/
@[simp]
theorem harishChandraXi_one (hP : IsClosed (P : Set G)) : P.harishChandraXi K 1 = 1 := by
  simp [harishChandraXi_def, fun k : ↥K ↦ P.harishChandraRho_eq_one_of_mem K hP k.property]

/-- `Ξ` is continuous on `G`. -/
@[fun_prop]
theorem continuous_harishChandraXi (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) : Continuous (P.harishChandraXi K) :=
  TauCeti.continuous_parametric_integral_of_compactSpace (TauCeti.haarProb ↥K)
    (f := fun g (k : ↥K) ↦ √(P.harishChandraRho K ((k : G) * g)))
    (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)))

/-- `Ξ(g) > 0` for all `g ∈ G`. -/
theorem harishChandraXi_pos (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ)
    (g : G) : 0 < P.harishChandraXi K g := by
  have hc : Continuous fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g)) :=
    Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const))
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
    hc.integrable_of_compactSpace).mpr ?_
  have hsupp : Function.support (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g))) = univ :=
    eq_univ_of_forall fun k ↦
      (Real.sqrt_pos.mpr (P.harishChandraRho_pos K hP (hPK ▸ mem_univ _))).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- `Ξ` is right `K`-invariant. -/
theorem harishChandraXi_mul_right (hP : IsClosed (P : Set G)) (g : G) {k : G} (hk : k ∈ K) :
    P.harishChandraXi K (g * k) = P.harishChandraXi K g := by
  refine integral_congr_ae (.of_forall fun k' ↦ ?_)
  dsimp only
  rw [← mul_assoc, P.harishChandraRho_mul_right K hP _ hk]

/-- `Ξ` is left `K`-invariant. -/
theorem harishChandraXi_mul_left {k : G} (hk : k ∈ K) (g : G) :
    P.harishChandraXi K (k * g) = P.harishChandraXi K g := by
  have h := integral_mul_right_eq_self (μ := TauCeti.haarProb ↥K)
    (fun k' : ↥K ↦ √(P.harishChandraRho K ((k' : G) * g))) (⟨k, hk⟩ : ↥K)
  simpa [harishChandraXi_def, mul_assoc] using h

/-- `Ξ` is `K`-bi-invariant. -/
theorem biInvariant_harishChandraXi (hP : IsClosed (P : Set G)) :
    K.BiInvariant (P.harishChandraXi K) :=
  biInvariant_iff.mpr fun a b g ↦ by
    rw [P.harishChandraXi_mul_right K hP _ b.property, P.harishChandraXi_mul_left K a.property]

private theorem integral_sqrt_rho_mul_mul (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (x g₂ : G) :
    ∫ k : ↥K, √(P.harishChandraRho K (x * (k : G) * g₂)) ∂TauCeti.haarProb ↥K =
      √(P.harishChandraRho K x) * P.harishChandraXi K g₂ := by
  obtain ⟨p, hp, k₀, hk₀, hx⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  have h1 : ∀ k : ↥K, √(P.harishChandraRho K (x * (k : G) * g₂)) =
      √(P.harishChandraRho K x) *
        √(P.harishChandraRho K (((⟨k₀, hk₀⟩ * k : ↥K) : G) * g₂)) := fun k ↦ by
    rw [mul_assoc, P.harishChandraRho_mul_eq_mul K hP (p := ⟨p, hp⟩) (k := ⟨k₀, hk₀⟩) hx,
      Real.sqrt_mul (P.harishChandraRho_nonneg K x), Subgroup.coe_mul, mul_assoc]
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  exact integral_mul_left_eq_self (μ := TauCeti.haarProb ↥K)
    (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g₂))) ⟨k₀, hk₀⟩

/-- **The doubling identity** (`[BP15]`, §1.5): for every left-invariant probability measure `ν` on
`K`, `∫_K Ξ(g₁ * k * g₂) dν(k) = Ξ(g₁) * Ξ(g₂)`. -/
theorem integral_harishChandraXi_mul_mul (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (g₁ g₂ : G) :
    ∫ k : ↥K, P.harishChandraXi K (g₁ * (k : G) * g₂) ∂ν =
      P.harishChandraXi K g₁ * P.harishChandraXi K g₂ := by
  have hcont : Continuous (Function.uncurry fun (k k' : ↥K) ↦
      √(P.harishChandraRho K ((k' : G) * (g₁ * (k : G) * g₂)))) :=
    Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      ((continuous_subtypeVal.comp continuous_snd).mul
        ((continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).mul continuous_const)))
  have hswap := integral_integral_swap_of_hasCompactSupport
    (μ := TauCeti.haarProb ↥K) (ν := TauCeti.haarProb ↥K) hcont
    (HasCompactSupport.of_compactSpace _)
  rw [TauCeti.eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure ↥K ν]
  simp_rw [harishChandraXi_def]
  rw [hswap]
  have hin : ∀ k' : ↥K,
      ∫ k : ↥K, √(P.harishChandraRho K ((k' : G) * (g₁ * (k : G) * g₂))) ∂TauCeti.haarProb ↥K =
        √(P.harishChandraRho K ((k' : G) * g₁)) * P.harishChandraXi K g₂ := fun k' ↦ by
    simpa [mul_assoc] using P.integral_sqrt_rho_mul_mul K hP hPK ((k' : G) * g₁) g₂
  simp_rw [hin]
  rw [integral_mul_const, harishChandraXi_def]

/-- **Harish-Chandra's `Ξ` is a spherical function** for `(G, K)` and every left-invariant
probability measure `ν` on `K`. -/
theorem isSphericalFunction_harishChandraXi {𝕜 : Type*} [RCLike 𝕜] (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] :
    K.IsSphericalFunction ν (fun g ↦ (P.harishChandraXi K g : 𝕜)) where
  continuous := RCLike.continuous_ofReal.comp (P.continuous_harishChandraXi K hP hPK)
  biInvariant := biInvariant_iff.mpr fun a b g ↦ by
    rw [P.harishChandraXi_mul_right K hP _ b.property, P.harishChandraXi_mul_left K a.property]
  map_one := by simp [P.harishChandraXi_one K hP]
  integral_eq_mul x y := by
    rw [integral_ofReal, P.integral_harishChandraXi_mul_mul K hP hPK ν x y, RCLike.ofReal_mul]

/-- When `P` is unimodular (`δ_P ≡ 1`), `Ξ ≡ 1`. -/
theorem harishChandraXi_eq_one_of_modularCharacter_eq_one (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (hmod : ∀ p : ↥P, modularCharacter p = 1) (g : G) :
    P.harishChandraXi K g = 1 := by
  have hρ : ∀ x : G, P.harishChandraRho K x = 1 := fun x ↦ by
    obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
    let p' : ↥P := ⟨p, hp⟩
    rw [P.harishChandraRho_mul K hP p' hk, hmod p', NNReal.coe_one]
  simp [harishChandraXi_def, hρ]

omit P [LocallyCompactSpace ↥P] in
/-- For `P = G` with `G` unimodular (in particular, when `G` is compact), `Ξ ≡ 1`. -/
@[simp]
theorem harishChandraXi_top_eq_one [LocallyCompactSpace G]
    (hG : (modularCharacter : G →* ℝ≥0) = 1) [LocallyCompactSpace ↥(⊤ : Subgroup G)] (g : G) :
    (⊤ : Subgroup G).harishChandraXi K g = 1 := by
  refine (⊤ : Subgroup G).harishChandraXi_eq_one_of_modularCharacter_eq_one K isClosed_univ
    (eq_univ_of_forall fun x ↦ Set.mem_mul.mpr ⟨x, trivial, 1, K.one_mem, mul_one x⟩) ?_ g
  intro p
  have h := (Subgroup.topContinuousMulEquiv (G := G)).modularCharacter_apply p
  rw [hG, one_apply] at h
  exact h.symm

/-- For commutative `G`, `Ξ ≡ 1`. -/
theorem harishChandraXi_eq_one_of_comm (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (hc : ∀ x y : G, x * y = y * x) (g : G) :
    P.harishChandraXi K g = 1 :=
  P.harishChandraXi_eq_one_of_modularCharacter_eq_one K hP hPK
    (fun _ ↦ TauCeti.modularCharacter_eq_one_of_mem_center
      (Subgroup.mem_center_iff.mpr fun _ ↦ Subtype.ext (hc _ _))) g

/-- **Right translates of `Ξ` on a compact set**: for every compact `S ⊆ G`, there is `C > 0`
such that `Ξ(g * s) ≤ C * Ξ(g)` for all `g ∈ G` and `s ∈ S`. -/
theorem exists_harishChandraXi_mul_le (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) {S : Set G} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s ∈ S, P.harishChandraXi K (g * s) ≤ C * P.harishChandraXi K g := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨C, hC⟩ := (hK.prod hS).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      continuous_mul)).continuousOn
  refine ⟨max C 1, by positivity, fun g s hs ↦ ?_⟩
  have hpt : ∀ k : ↥K, √(P.harishChandraRho K ((k : G) * (g * s))) ≤
      max C 1 * √(P.harishChandraRho K ((k : G) * g)) := fun k ↦ by
    obtain ⟨p, hp, k₀, hk₀, hkg⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g))
    rw [← mul_assoc, P.harishChandraRho_mul_eq_mul K hP (p := ⟨p, hp⟩) (k := ⟨k₀, hk₀⟩) hkg,
      Real.sqrt_mul (P.harishChandraRho_nonneg K _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (hC (k₀, s) ⟨hk₀, hs⟩)).trans (le_max_left _ _))
      (Real.sqrt_nonneg _)
  have hint : ∀ x : G,
      Integrable (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * x))) (TauCeti.haarProb ↥K) :=
    fun x ↦ (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const))).integrable_of_compactSpace
  simpa [harishChandraXi_def, integral_const_mul] using
    integral_mono (hint (g * s)) ((hint g).const_mul (max C 1)) hpt

end Xi

/-! ### 3. Second-countable Hausdorff and unimodular properties -/

section SecondCountableXi

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_sqrt_rho_mul_sqrt_rho (hPK : (P : Set G) * (K : Set G) = univ) (y : G) :
    Continuous fun x : G ↦ √(P.harishChandraRho K (x * y)) * √(P.harishChandraRho K x) := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  exact (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
    (continuous_id.mul continuous_const))).mul
    (Real.continuous_sqrt.comp (P.continuous_harishChandraRho K hP hPK))

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem sqrt_rho_mul_sqrt_rho_mul_left (y : G) (p : ↥P) (x : G) :
    √(P.harishChandraRho K ((p : G) * x * y)) * √(P.harishChandraRho K ((p : G) * x)) =
      (modularCharacter p : ℝ) • (√(P.harishChandraRho K (x * y)) * √(P.harishChandraRho K x)) := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have hd : 0 ≤ (modularCharacter p : ℝ) := NNReal.coe_nonneg _
  simp only [mul_assoc, P.harishChandraRho_mul_left K hP, Real.sqrt_mul hd, smul_eq_mul]
  linear_combination (√(P.harishChandraRho K (x * y)) * √(P.harishChandraRho K x)) *
    Real.mul_self_sqrt hd

/-- **Inversion formula**: `Ξ(g) = δ_G(g) * Ξ(g⁻¹)` on a second-countable locally compact Hausdorff
group (not necessarily unimodular). -/
theorem harishChandraXi_eq_modularCharacter_mul_inv (hPK : (P : Set G) * (K : Set G) = univ)
    (g : G) : P.harishChandraXi K g = (modularCharacter g : ℝ) * P.harishChandraXi K g⁻¹ := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have h := P.integral_mul_right_eq_modularCharacter_smul K hPK (TauCeti.haarProb ↥K)
    (continuous_sqrt_rho_mul_sqrt_rho P K hPK g⁻¹)
    (fun p x ↦ by simpa [mul_assoc] using sqrt_rho_mul_sqrt_rho_mul_left P K g⁻¹ p x) g
  have hL : (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g * g⁻¹)) *
      √(P.harishChandraRho K ((k : G) * g))) =
      fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g)) :=
    funext fun k ↦ by simp [mul_inv_cancel_right, P.harishChandraRho_eq_one_of_mem K hP k.property]
  have hR : (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g⁻¹)) * √(P.harishChandraRho K k)) =
      fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g⁻¹)) :=
    funext fun k ↦ by simp [P.harishChandraRho_eq_one_of_mem K hP k.property]
  rw [hL, hR] at h
  exact h

/-- **Inversion symmetry**: `Ξ(g⁻¹) = Ξ(g)` on a unimodular second-countable locally compact
Hausdorff group. -/
theorem harishChandraXi_inv (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.harishChandraXi K g⁻¹ = P.harishChandraXi K g := by
  have h := P.harishChandraXi_eq_modularCharacter_mul_inv K hPK g
  rw [hG, one_apply, NNReal.coe_one, one_mul] at h
  exact h.symm

/-- **`Ξ(g) ≤ 1`** on a unimodular second-countable locally compact Hausdorff group. -/
theorem harishChandraXi_le_one (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.harishChandraXi K g ≤ 1 := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have hρ_int : ∫ k : ↥K, P.harishChandraRho K ((k : G) * g) ∂TauCeti.haarProb ↥K = 1 := by
    rw [P.integral_mul_right_eq_of_modularCharacter_smul hG K hPK (TauCeti.haarProb ↥K)
      (P.continuous_harishChandraRho K hP hPK) (P.harishChandraRho_mul_left K hP) g]
    simp [fun k : ↥K ↦ P.harishChandraRho_eq_one_of_mem K hP k.property]
  have hint_ρ :
      Integrable (fun k : ↥K ↦ P.harishChandraRho K ((k : G) * g)) (TauCeti.haarProb ↥K) :=
    ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const)).integrable_of_compactSpace
  have hint_sq :
      Integrable (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g))) (TauCeti.haarProb ↥K) :=
    (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const))).integrable_of_compactSpace
  have hle : ∫ k : ↥K, 2 * √(P.harishChandraRho K ((k : G) * g)) ∂TauCeti.haarProb ↥K ≤
      ∫ k : ↥K, (P.harishChandraRho K ((k : G) * g) + 1) ∂TauCeti.haarProb ↥K := by
    refine integral_mono (hint_sq.const_mul 2) (hint_ρ.add (integrable_const 1)) fun k ↦ ?_
    have h0 : 0 ≤ P.harishChandraRho K ((k : G) * g) := P.harishChandraRho_nonneg K _
    nlinarith [Real.sq_sqrt h0, sq_nonneg (√(P.harishChandraRho K ((k : G) * g)) - 1)]
  rw [integral_const_mul, integral_add hint_ρ (integrable_const 1), hρ_int, integral_const,
    probReal_univ, one_smul, ← harishChandraXi_def] at hle
  linarith

/-- **Two-sided translates of `Ξ` on compact sets**: on a second-countable locally compact Hausdorff
group (not necessarily unimodular), for compact `S₁, S₂ ⊆ G` there is `C > 0` with
`Ξ(s₁ * g * s₂) ≤ C * Ξ(g)` for all `g ∈ G`, `s₁ ∈ S₁`, `s₂ ∈ S₂`. -/
theorem exists_harishChandraXi_mul_mul_le (hPK : (P : Set G) * (K : Set G) = univ)
    {S₁ S₂ : Set G} (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂,
      P.harishChandraXi K (s₁ * g * s₂) ≤ C * P.harishChandraXi K g := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  obtain ⟨C₂, hC₂, h₂⟩ := P.exists_harishChandraXi_mul_le K hP hPK hS₂
  obtain ⟨C₁, hC₁, h₁⟩ := P.exists_harishChandraXi_mul_le K hP hPK hS₁.inv
  obtain ⟨M, hM⟩ := hS₁.exists_bound_of_continuousOn
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).continuousOn
  set D := max M 1
  have hD : 0 < D := by positivity
  refine ⟨C₂ * (D * C₁), mul_pos hC₂ (mul_pos hD hC₁), fun g s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hstep2 : P.harishChandraXi K (s₁ * g) ≤ D * C₁ * P.harishChandraXi K g := by
    have hδs : (modularCharacter s₁ : ℝ) ≤ D :=
      ((le_abs_self _).trans (hM s₁ hs₁)).trans (le_max_left _ _)
    calc P.harishChandraXi K (s₁ * g)
        = (modularCharacter (s₁ * g) : ℝ) * P.harishChandraXi K (s₁ * g)⁻¹ :=
          P.harishChandraXi_eq_modularCharacter_mul_inv K hPK (s₁ * g)
      _ = (modularCharacter s₁ : ℝ) * ((modularCharacter g : ℝ) *
            P.harishChandraXi K (g⁻¹ * s₁⁻¹)) := by
          rw [map_mul, NNReal.coe_mul, mul_inv_rev, mul_assoc]
      _ ≤ D * ((modularCharacter g : ℝ) * (C₁ * P.harishChandraXi K g⁻¹)) := by
          refine mul_le_mul hδs
            (mul_le_mul_of_nonneg_left (h₁ g⁻¹ s₁⁻¹ (Set.inv_mem_inv.mpr hs₁))
              (NNReal.coe_nonneg _))
            (mul_nonneg (NNReal.coe_nonneg _) (P.harishChandraXi_nonneg K _)) hD.le
      _ = D * C₁ * ((modularCharacter g : ℝ) * P.harishChandraXi K g⁻¹) := by ring
      _ = D * C₁ * P.harishChandraXi K g := by
          rw [← P.harishChandraXi_eq_modularCharacter_mul_inv K hPK g]
  calc P.harishChandraXi K (s₁ * g * s₂) ≤ C₂ * P.harishChandraXi K (s₁ * g) := h₂ (s₁ * g) s₂ hs₂
    _ ≤ C₂ * (D * C₁ * P.harishChandraXi K g) := mul_le_mul_of_nonneg_left hstep2 hC₂.le
    _ = C₂ * (D * C₁) * P.harishChandraXi K g := by ring

private theorem exists_harishChandraXi_le_mul (K' : Subgroup G) [CompactSpace ↥K']
    (hPK : (P : Set G) * (K : Set G) = univ) (hPK' : (P : Set G) * (K' : Set G) = univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, P.harishChandraXi K g ≤ C * P.harishChandraXi K' g := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  obtain ⟨c, hc, hint⟩ :=
    P.exists_integral_eq_smul_integral_of_modularCharacter_smul (E := ℝ) K K' hPK hPK'
      (TauCeti.haarProb ↥K) (TauCeti.haarProb ↥K')
  obtain ⟨C, hC, hρ⟩ := P.exists_harishChandraRho_le_mul K K' hP hPK hPK'
  refine ⟨c * C, mul_pos hc hC, fun g ↦ ?_⟩
  let ψ : G → ℝ := fun x ↦ √(P.harishChandraRho K (x * g)) * √(P.harishChandraRho K x)
  have hle : ∀ k : ↥K', ψ k ≤ C * √(P.harishChandraRho K' ((k : G) * g)) := fun k ↦ by
    have h1 : √(P.harishChandraRho K ((k : G) * g)) ≤ √C * √(P.harishChandraRho K' ((k : G) * g)) :=
      (Real.sqrt_le_sqrt (hρ _)).trans_eq (Real.sqrt_mul hC.le _)
    have h2 : √(P.harishChandraRho K k) ≤ √C := by
      simpa [P.harishChandraRho_eq_one_of_mem K' hP k.property] using Real.sqrt_le_sqrt (hρ k)
    calc ψ k ≤ (√C * √(P.harishChandraRho K' ((k : G) * g))) * √C :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = (√C * √C) * √(P.harishChandraRho K' ((k : G) * g)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hC.le]
  have hxiK : P.harishChandraXi K g = ∫ k : ↥K, ψ k ∂TauCeti.haarProb ↥K := by
    rw [harishChandraXi_def]; congr 1; funext k
    simp [ψ, P.harishChandraRho_eq_one_of_mem K hP k.property]
  have hmono : ∫ k : ↥K', ψ k ∂TauCeti.haarProb ↥K' ≤ C * P.harishChandraXi K' g := by
    have hI := integral_mono (μ := TauCeti.haarProb ↥K')
      (show Continuous fun k : ↥K' ↦ ψ k from
        (continuous_sqrt_rho_mul_sqrt_rho P K hPK g).comp
          continuous_subtypeVal).integrable_of_compactSpace
      (show Continuous fun k : ↥K' ↦ C * √(P.harishChandraRho K' ((k : G) * g)) from
        continuous_const.mul (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K' hP
          hPK').comp (continuous_subtypeVal.mul continuous_const)))).integrable_of_compactSpace hle
    simpa [harishChandraXi_def, integral_const_mul] using hI
  rw [hxiK, hint ψ (continuous_sqrt_rho_mul_sqrt_rho P K hPK g)
    (fun p x ↦ by simpa [ψ, mul_assoc] using sqrt_rho_mul_sqrt_rho_mul_left P K g p x),
    smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono hc.le

/-- **Independence of `K`**: on a second-countable locally compact Hausdorff group, for two compact
subgroups `K`, `K'` with `G = P K = P K'`, `Ξ_K` and `Ξ_{K'}` are comparable up to positive
constants (without requiring `G` to be unimodular). -/
theorem exists_mul_le_harishChandraXi_and_le_mul (K' : Subgroup G) [CompactSpace ↥K']
    (hPK : (P : Set G) * (K : Set G) = univ) (hPK' : (P : Set G) * (K' : Set G) = univ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : G,
      c * P.harishChandraXi K' g ≤ P.harishChandraXi K g ∧
        P.harishChandraXi K g ≤ C * P.harishChandraXi K' g := by
  obtain ⟨C, hC, h⟩ := P.exists_harishChandraXi_le_mul K K' hPK hPK'
  obtain ⟨C', hC', h'⟩ := P.exists_harishChandraXi_le_mul K' K hPK' hPK
  refine ⟨C'⁻¹, C, inv_pos.mpr hC', hC, fun g ↦ ⟨?_, h g⟩⟩
  rw [inv_mul_le_iff₀ hC']
  exact h' g

end SecondCountableXi

end Subgroup
