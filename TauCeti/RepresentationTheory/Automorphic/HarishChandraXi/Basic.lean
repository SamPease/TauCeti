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
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.SubgroupProduct
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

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

This file establishes the elementary and unimodular properties of `Ξ`: positivity, continuity,
`K`-bi-invariance, the doubling identity `∫_K Ξ(g₁ k g₂) dk = Ξ(g₁) Ξ(g₂)` (so `Ξ` is a spherical
function for `(G, K)`), normalization `Ξ ≡ 1` when `P = G` is unimodular or `G` is commutative,
the bound `Ξ ≤ 1`, inversion symmetry `Ξ(g⁻¹) = Ξ(g)`, comparability under right and two-sided
compact translates, and independence of `K` up to positive constants. The compact-picture unitary
normalized trivial induction `π_min` and the matrix-coefficient identity
`⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)` are proved in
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
* `Subgroup.harishChandraXi_top_eq_one`, `Subgroup.harishChandraXi_eq_one_of_comm`: for `P = G`
  with `G` unimodular (in particular compact `G`), or for commutative `G`, `Ξ ≡ 1`.
* `Subgroup.harishChandraXi_le_one`, `Subgroup.harishChandraXi_inv`: for unimodular Hausdorff
  second-countable `G`, `Ξ(g) ≤ 1` and `Ξ(g⁻¹) = Ξ(g)`.
* `Subgroup.exists_harishChandraXi_mul_le`, `Subgroup.exists_harishChandraXi_mul_mul_le`:
  comparability of `Ξ` under right and two-sided compact translates.
* `Subgroup.exists_harishChandraXi_equiv`: independence of `K` up to positive constants for two
  decompositions `G = P K = P K'`.

## References

* Raphaël Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, arXiv:1506.01452v3 (2015), §1.5.

The proofs are adapted from `github.com/SamPease/GSpinGGP`
(`GSpinGGP/HarmonicAnalysis/HarishChandraXi.lean`).
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Subgroup

/-! ### 1. The Iwasawa modular function `ρ(p k) = δ_P(p)` -/

section Rho

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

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

/-- `ρ(p k) = δ_P(p)` for `p ∈ P` and `k ∈ K`. -/
theorem harishChandraRho_mul (hP : IsClosed (P : Set G)) [CompactSpace ↥K] (p : ↥P) {k : G}
    (hk : k ∈ K) : P.harishChandraRho K ((p : G) * k) = (modularCharacter p : ℝ) := by
  have hex : ∃ q : ↥P, ∃ l : ↥K, (q : G) * l = (p : G) * k := ⟨p, ⟨k, hk⟩, rfl⟩
  rw [harishChandraRho, dite_eq_left hex]
  obtain ⟨l, hl⟩ := hex.choose_spec
  exact modularCharacter_eq_of_mul_eq P K hP l.property hk hl

/-- `ρ(p) = δ_P(p)` on `P`. -/
theorem harishChandraRho_of_mem (hP : IsClosed (P : Set G)) [CompactSpace ↥K] (p : ↥P) :
    P.harishChandraRho K p = (modularCharacter p : ℝ) := by
  simpa using P.harishChandraRho_mul K hP p K.one_mem

/-- `ρ = 1` on `K`. -/
theorem harishChandraRho_of_mem_K (hP : IsClosed (P : Set G)) [CompactSpace ↥K] {k : G}
    (hk : k ∈ K) : P.harishChandraRho K k = 1 := by
  simpa using P.harishChandraRho_mul K hP 1 hk

/-- `ρ(g) > 0` for `g ∈ P K`. -/
theorem harishChandraRho_pos (hP : IsClosed (P : Set G)) [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) : 0 < P.harishChandraRho K g := by
  obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
  rw [show p * k = ((⟨p, hp⟩ : ↥P) : G) * k from rfl, P.harishChandraRho_mul K hP ⟨p, hp⟩ hk]
  exact_mod_cast modularCharacterFun_pos (⟨p, hp⟩ : ↥P)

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
    rw [← mul_assoc, show (p : G) * q = ((p * q : ↥P) : G) from rfl,
      P.harishChandraRho_mul K hP (p * q) l.property, P.harishChandraRho_mul K hP q l.property,
      map_mul, NNReal.coe_mul]
  · have hpg : ¬∃ q : ↥P, ∃ l : ↥K, (q : G) * l = (p : G) * g := fun ⟨q, l, h⟩ ↦
      hg ⟨p⁻¹ * q, l, by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, h, inv_mul_cancel_left]⟩
    rw [harishChandraRho, dite_eq_right hpg, harishChandraRho, dite_eq_right hg, mul_zero]

/-- **Cocycle relation**: if `x = p * k` with `p ∈ P` and `k ∈ K`, then
`ρ(x * y) = ρ(x) * ρ(k * y)`. -/
theorem harishChandraRho_mul_eq (hP : IsClosed (P : Set G)) [CompactSpace ↥K] {x : G} {p : ↥P}
    {k : ↥K} (hx : (p : G) * k = x) (y : G) :
    P.harishChandraRho K (x * y) = P.harishChandraRho K x * P.harishChandraRho K ((k : G) * y) := by
  rw [← hx, mul_assoc, P.harishChandraRho_mul_left K hP p, P.harishChandraRho_mul K hP p k.property]

/-- `ρ` is continuous when `P` is closed, `K` is compact, and `G = P K`. -/
theorem continuous_harishChandraRho (hP : IsClosed (P : Set G)) [CompactSpace ↥K]
    (hPK : (P : Set G) * (K : Set G) = univ) : Continuous (P.harishChandraRho K) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hm := hP.isProperMap_mul_of_isCompact hK
  have hsurj : Function.Surjective fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := fun g ↦ by
    obtain ⟨p, hp, k, hk, e⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), e⟩
  refine (hm.isClosedMap.isQuotientMap hm.continuous hsurj).continuous_iff.mpr ?_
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
  have hm := P.harishChandraRho_pos K' hP hPK' k₀
  refine ⟨(P.harishChandraRho K' k₀)⁻¹, inv_pos.mpr hm, fun g ↦ ?_⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
  let p' : ↥P := ⟨p, hp⟩
  rw [show p * k = (p' : G) * k from rfl, P.harishChandraRho_mul K hP p' hk,
    P.harishChandraRho_mul_left K' hP p', ← mul_assoc, mul_comm _ (modularCharacter p' : ℝ),
    mul_assoc]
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

/-- `Ξ(g)` equals `∫_K ρ(k g)^{1/2} dν` for every left-invariant probability measure `ν` on `K`. -/
theorem harishChandraXi_eq_integral (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (g : G) :
    P.harishChandraXi K g = ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂ν := by
  rw [TauCeti.eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure ↥K ν, harishChandraXi]

/-- `Ξ(g) ≥ 0`. -/
theorem harishChandraXi_nonneg (g : G) : 0 ≤ P.harishChandraXi K g :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- `Ξ(1) = 1`. -/
@[simp]
theorem harishChandraXi_one (hP : IsClosed (P : Set G)) : P.harishChandraXi K 1 = 1 := by
  simp [harishChandraXi, fun k : ↥K ↦ P.harishChandraRho_of_mem_K K hP k.property]

/-- `Ξ` is continuous on `G`. -/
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
    eq_univ_of_forall fun k ↦ (Real.sqrt_pos.mpr (P.harishChandraRho_pos K hP hPK _)).ne'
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
  simpa [harishChandraXi, mul_assoc] using h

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
    rw [mul_assoc, P.harishChandraRho_mul_eq K hP (p := ⟨p, hp⟩) (k := ⟨k₀, hk₀⟩) hx,
      Real.sqrt_mul (P.harishChandraRho_pos K hP hPK x).le, Subgroup.coe_mul, mul_assoc]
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
  unfold harishChandraXi
  rw [hswap]
  have hin : ∀ k' : ↥K,
      ∫ k : ↥K, √(P.harishChandraRho K ((k' : G) * (g₁ * (k : G) * g₂))) ∂TauCeti.haarProb ↥K =
        √(P.harishChandraRho K ((k' : G) * g₁)) * P.harishChandraXi K g₂ := fun k' ↦ by
    simpa [mul_assoc] using P.integral_sqrt_rho_mul_mul K hP hPK ((k' : G) * g₁) g₂
  simp_rw [hin]
  rw [integral_mul_const]
  rfl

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

omit P [LocallyCompactSpace ↥P] in
/-- For `P = G` with `G` unimodular (in particular, when `G` is compact), `Ξ ≡ 1`. -/
theorem harishChandraXi_top_eq_one [LocallyCompactSpace G] [(haar : Measure G).IsMulRightInvariant]
    [LocallyCompactSpace ↥(⊤ : Subgroup G)] (g : G) :
    (⊤ : Subgroup G).harishChandraXi K g = 1 := by
  have hρ : ∀ x : G, (⊤ : Subgroup G).harishChandraRho K x = 1 := fun x ↦ by
    have h1 := (⊤ : Subgroup G).harishChandraRho_of_mem K isClosed_univ
      (⟨x, trivial⟩ : ↥(⊤ : Subgroup G))
    have he : (⊤ : Subgroup G) ≃ₜ* G := Subgroup.topContinuousMulEquiv
    have hmod : modularCharacter (⟨x, trivial⟩ : ↥(⊤ : Subgroup G)) = 1 := by
      have h2 := he.modularCharacter_apply (⟨x, trivial⟩ : ↥(⊤ : Subgroup G))
      rw [Measure.modularCharacter_eq_one_of_isMulRightInvariant (haar : Measure G),
        one_apply] at h2
      exact h2.symm
    simp only [hmod, NNReal.coe_one] at h1
    exact h1
  simp [harishChandraXi, hρ]

/-- For commutative `G`, `Ξ ≡ 1`. -/
theorem harishChandraXi_eq_one_of_comm (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (hc : ∀ x y : G, x * y = y * x) (g : G) :
    P.harishChandraXi K g = 1 := by
  have hρ : ∀ x : G, P.harishChandraRho K x = 1 := fun x ↦ by
    obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
    rw [show p * k = ((⟨p, hp⟩ : ↥P) : G) * k from rfl, P.harishChandraRho_mul K hP ⟨p, hp⟩ hk,
      TauCeti.modularCharacter_eq_one_of_mem_center
        (Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (hc _ _)),
      NNReal.coe_one]
  simp [harishChandraXi, hρ]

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
    rw [← mul_assoc, P.harishChandraRho_mul_eq K hP (p := ⟨p, hp⟩) (k := ⟨k₀, hk₀⟩) hkg,
      Real.sqrt_mul (P.harishChandraRho_pos K hP hPK _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (hC (k₀, s) ⟨hk₀, hs⟩)).trans (le_max_left _ _))
      (Real.sqrt_nonneg _)
  have hint : ∀ x : G,
      Integrable (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * x))) (TauCeti.haarProb ↥K) :=
    fun x ↦ (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const))).integrable_of_compactSpace
  simpa [harishChandraXi, integral_const_mul] using
    integral_mono (hint (g * s)) ((hint g).const_mul (max C 1)) hpt

end Xi

/-! ### 3. Unimodular properties: `Ξ ≤ 1`, inversion symmetry, translates, `K`-independence -/

section UnimodularXi

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

/-- **`Ξ(g) ≤ 1`** on a unimodular second-countable locally compact Hausdorff group. -/
theorem harishChandraXi_le_one [(haar : Measure G).IsMulRightInvariant]
    (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.harishChandraXi K g ≤ 1 := by
  have hρ_int : ∫ k : ↥K, P.harishChandraRho K ((k : G) * g) ∂TauCeti.haarProb ↥K = 1 := by
    rw [P.integral_mul_right_eq_of_modularCharacter_smul K hP hPK (TauCeti.haarProb ↥K)
      (P.continuous_harishChandraRho K hP hPK) (P.harishChandraRho_mul_left K hP) g]
    simp [fun k : ↥K ↦ P.harishChandraRho_of_mem_K K hP k.property]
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
    have h0 : 0 ≤ P.harishChandraRho K ((k : G) * g) := (P.harishChandraRho_pos K hP hPK _).le
    nlinarith [Real.sq_sqrt h0, sq_nonneg (√(P.harishChandraRho K ((k : G) * g)) - 1)]
  rw [integral_const_mul, integral_add hint_ρ (integrable_const 1), hρ_int, integral_const,
    probReal_univ, one_smul] at hle
  unfold harishChandraXi
  linarith

/-- **Inversion symmetry**: `Ξ(g⁻¹) = Ξ(g)` on a unimodular second-countable locally compact
Hausdorff group. -/
theorem harishChandraXi_inv [(haar : Measure G).IsMulRightInvariant]
    (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.harishChandraXi K g⁻¹ = P.harishChandraXi K g := by
  let ψ : G → ℝ := fun x ↦ √(P.harishChandraRho K (x * g⁻¹)) * √(P.harishChandraRho K x)
  have hψc : Continuous ψ :=
    (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_id.mul continuous_const))).mul
      (Real.continuous_sqrt.comp (P.continuous_harishChandraRho K hP hPK))
  have hψP : ∀ (p : ↥P) (x : G), ψ ((p : G) * x) = (modularCharacter p : ℝ) • ψ x := fun p x ↦ by
    have hd : 0 ≤ (modularCharacter p : ℝ) := NNReal.coe_nonneg _
    simp only [ψ, mul_assoc, P.harishChandraRho_mul_left K hP, Real.sqrt_mul hd, smul_eq_mul]
    linear_combination (√(P.harishChandraRho K (x * g⁻¹)) * √(P.harishChandraRho K x)) *
      Real.mul_self_sqrt hd
  have h := P.integral_mul_right_eq_of_modularCharacter_smul K hP hPK (TauCeti.haarProb ↥K)
    hψc hψP g
  have hL : (fun k : ↥K ↦ ψ ((k : G) * g)) = fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g)) :=
    funext fun k ↦ by
      simp [ψ, mul_inv_cancel_right, P.harishChandraRho_of_mem_K K hP k.property]
  have hR : (fun k : ↥K ↦ ψ k) = fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g⁻¹)) :=
    funext fun k ↦ by simp [ψ, P.harishChandraRho_of_mem_K K hP k.property]
  rw [hL, hR] at h
  exact h.symm

/-- **Two-sided translates of `Ξ` on compact sets**: on a unimodular second-countable locally
compact Hausdorff group, for compact `S₁, S₂ ⊆ G` there is `C > 0` with
`Ξ(s₁ * g * s₂) ≤ C * Ξ(g)` for all `g ∈ G`, `s₁ ∈ S₁`, `s₂ ∈ S₂`. -/
theorem exists_harishChandraXi_mul_mul_le [(haar : Measure G).IsMulRightInvariant]
    (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) {S₁ S₂ : Set G}
    (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂,
      P.harishChandraXi K (s₁ * g * s₂) ≤ C * P.harishChandraXi K g := by
  obtain ⟨C₂, hC₂, h₂⟩ := P.exists_harishChandraXi_mul_le K hP hPK hS₂
  obtain ⟨C₁, hC₁, h₁⟩ := P.exists_harishChandraXi_mul_le K hP hPK hS₁.inv
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun g s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hstep1 := h₂ (s₁ * g) s₂ hs₂
  have hstep2 : P.harishChandraXi K (s₁ * g) ≤ C₁ * P.harishChandraXi K g := by
    rw [← P.harishChandraXi_inv K hP hPK (s₁ * g), mul_inv_rev, ← P.harishChandraXi_inv K hP hPK g]
    exact h₁ g⁻¹ s₁⁻¹ (Set.inv_mem_inv.mpr hs₁)
  calc P.harishChandraXi K (s₁ * g * s₂) ≤ C₂ * P.harishChandraXi K (s₁ * g) := hstep1
    _ ≤ C₂ * (C₁ * P.harishChandraXi K g) := mul_le_mul_of_nonneg_left hstep2 hC₂.le
    _ = C₂ * C₁ * P.harishChandraXi K g := by ring

private theorem exists_harishChandraXi_le_mul (K' : Subgroup G) (hP : IsClosed (P : Set G))
    [CompactSpace ↥K'] (hPK : (P : Set G) * (K : Set G) = univ)
    (hPK' : (P : Set G) * (K' : Set G) = univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, P.harishChandraXi K g ≤ C * P.harishChandraXi K' g := by
  obtain ⟨c, hc, hint⟩ :=
    P.exists_integral_eq_smul_integral_of_modularCharacter_smul (E := ℝ) K K' hP hPK hPK'
      (TauCeti.haarProb ↥K) (TauCeti.haarProb ↥K')
  obtain ⟨C, hC, hρ⟩ := P.exists_harishChandraRho_le_mul K K' hP hPK hPK'
  refine ⟨c * C, mul_pos hc hC, fun g ↦ ?_⟩
  let ψ : G → ℝ := fun x ↦ √(P.harishChandraRho K (x * g)) * √(P.harishChandraRho K x)
  have hψc : Continuous ψ :=
    (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_id.mul continuous_const))).mul
      (Real.continuous_sqrt.comp (P.continuous_harishChandraRho K hP hPK))
  have hψP : ∀ (p : ↥P) (x : G), ψ ((p : G) * x) = (modularCharacter p : ℝ) • ψ x := fun p x ↦ by
    have hd : 0 ≤ (modularCharacter p : ℝ) := NNReal.coe_nonneg _
    simp only [ψ, mul_assoc, P.harishChandraRho_mul_left K hP, Real.sqrt_mul hd, smul_eq_mul]
    linear_combination (√(P.harishChandraRho K (x * g)) * √(P.harishChandraRho K x)) *
      Real.mul_self_sqrt hd
  have hle : ∀ k : ↥K', ψ k ≤ C * √(P.harishChandraRho K' ((k : G) * g)) := fun k ↦ by
    have h1 : √(P.harishChandraRho K ((k : G) * g)) ≤ √C * √(P.harishChandraRho K' ((k : G) * g)) :=
      (Real.sqrt_le_sqrt (hρ _)).trans_eq (Real.sqrt_mul hC.le _)
    have h2 : √(P.harishChandraRho K k) ≤ √C := by
      simpa [P.harishChandraRho_of_mem_K K' hP k.property] using Real.sqrt_le_sqrt (hρ k)
    calc ψ k ≤ (√C * √(P.harishChandraRho K' ((k : G) * g))) * √C :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = (√C * √C) * √(P.harishChandraRho K' ((k : G) * g)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hC.le]
  have hxiK : P.harishChandraXi K g = ∫ k : ↥K, ψ k ∂TauCeti.haarProb ↥K := by
    unfold harishChandraXi; congr 1; funext k
    simp [ψ, P.harishChandraRho_of_mem_K K hP k.property]
  have hmono : ∫ k : ↥K', ψ k ∂TauCeti.haarProb ↥K' ≤ C * P.harishChandraXi K' g := by
    have hI := integral_mono (μ := TauCeti.haarProb ↥K')
      (show Continuous fun k : ↥K' ↦ ψ k from
        hψc.comp continuous_subtypeVal).integrable_of_compactSpace
      (show Continuous fun k : ↥K' ↦ C * √(P.harishChandraRho K' ((k : G) * g)) from
        continuous_const.mul (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K' hP
          hPK').comp (continuous_subtypeVal.mul continuous_const)))).integrable_of_compactSpace hle
    simpa [harishChandraXi, integral_const_mul] using hI
  rw [hxiK, hint ψ hψc hψP, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono hc.le

/-- **Independence of `K`**: for two compact subgroups `K`, `K'` with `G = P K = P K'`,
`Ξ_K` and `Ξ_{K'}` are comparable up to positive constants. -/
theorem exists_harishChandraXi_equiv (K' : Subgroup G) (hP : IsClosed (P : Set G))
    [CompactSpace ↥K'] (hPK : (P : Set G) * (K : Set G) = univ)
    (hPK' : (P : Set G) * (K' : Set G) = univ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : G,
      c * P.harishChandraXi K' g ≤ P.harishChandraXi K g ∧
        P.harishChandraXi K g ≤ C * P.harishChandraXi K' g := by
  obtain ⟨C, hC, h⟩ := P.exists_harishChandraXi_le_mul K K' hP hPK hPK'
  obtain ⟨C', hC', h'⟩ := P.exists_harishChandraXi_le_mul K' K hP hPK' hPK
  refine ⟨C'⁻¹, C, inv_pos.mpr hC', hC, fun g ↦ ⟨?_, h g⟩⟩
  rw [inv_mul_le_iff₀ hC']
  exact h' g

end UnimodularXi

end Subgroup
