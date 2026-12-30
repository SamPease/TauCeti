/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.SubgroupProduct
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.RepresentationTheory.Continuous.Average

/-!
# Harish-Chandra's `Ξ` function and unitary normalized trivial induction

Let `G` be a locally compact topological group, `P` a closed subgroup, and `K` a compact subgroup
satisfying the Iwasawa decomposition `G = P K`. Write `δ_P` for the modular character
`MeasureTheory.Measure.modularCharacter` of `P`. Since `P ∩ K` is compact in `P`, `δ_P` is trivial
on `P ∩ K`, so `ρ(p k) := δ_P(p)` is well-defined and continuous on `G`
(`Subgroup.harishChandraRho`). **Harish-Chandra's function** (`Subgroup.harishChandraXi`) is the
average

`Ξ(g) = ∫_K δ_P(p(k g))^{1/2} dk`,

where `dk` is the Haar probability measure on `K`.

When `G` is moreover unimodular, Hausdorff, and second countable, this file constructs the unitary
normalized induction `π_min` of the trivial character from `P` to `G` in its compact picture on
`L²(K, dk)^{P ∩ K}` (`Subgroup.trivialNormalizedInductionSpace`,
`Subgroup.trivialNormalizedInduction`), proves that `π_min` is strongly continuous and unitary,
constructs its `K`-fixed unit vector `e_K = 1_K`
(`Subgroup.trivialNormalizedInductionSphericalVector`),
and proves the defining matrix-coefficient identity

`⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)`

(`Subgroup.inner_trivialNormalizedInductionSphericalVector`).

## Main definitions

* `Subgroup.harishChandraRho P K`: the extension `p k ↦ δ_P(p)` along `G = P K`.
* `Subgroup.harishChandraXi P K`: Harish-Chandra's function `Ξ(g) = ∫_K ρ(k g)^{1/2} dk`.
* `Subgroup.trivialNormalizedInductionSpace P K`: the Hilbert space `L²(K, dk)^{P ∩ K}` of left
  `(P ∩ K)`-invariant functions in `L²(K, dk)`.
* `Subgroup.trivialNormalizedInduction P K`: the unitary normalized induction `π_min` of the
  trivial character from `P` to `G`.
* `Subgroup.trivialNormalizedInductionSphericalVector P K`: the `K`-fixed unit vector `e_K` equal
  to `1` on `K`.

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
* `Subgroup.isUnitary_trivialNormalizedInduction`,
  `Subgroup.continuous_trivialNormalizedInduction_apply`,
  `Subgroup.inner_trivialNormalizedInductionSphericalVector`: `π_min` is strongly continuous and
  unitary, and `⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)`.

## References

* Raphaël Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, arXiv:1506.01452v3 (2015), §1.5.

The integral-formula proofs for `Ξ` are adapted from `github.com/SamPease/GSpinGGP`
(`GSpinGGP/HarmonicAnalysis/HarishChandraXi.lean`).
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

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
probability measure on `K`. For unimodular second-countable Hausdorff `G`, this equals the
matrix coefficient `⟪e_K, π_min(g) e_K⟫` of the unitary normalized trivial induction
(`Subgroup.inner_trivialNormalizedInductionSphericalVector`). -/
def harishChandraXi (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K] (g : G) : ℝ :=
  ((haar : Measure ↥K) univ).toReal⁻¹ *
    ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂haar

variable (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

private theorem haar_K_toReal_pos : 0 < ((haar : Measure ↥K) univ).toReal :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.2 (NeZero.ne _)).ne' (measure_ne_top _ _)

private theorem haarProb_eq_smul_haar (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] : ν = ((haar : Measure ↥K) univ)⁻¹ • haar := by
  have hpos : (haar : Measure ↥K) univ ≠ 0 :=
    (Measure.measure_univ_pos.2 (NeZero.ne (haar : Measure ↥K))).ne'
  have htop : (haar : Measure ↥K) univ ≠ ⊤ := measure_ne_top (haar : Measure ↥K) univ
  have : IsHaarMeasure (((haar : Measure ↥K) univ)⁻¹ • (haar : Measure ↥K)) :=
    IsHaarMeasure.smul (haar : Measure ↥K) (ENNReal.inv_ne_zero.mpr htop)
      (ENNReal.inv_ne_top.mpr hpos)
  refine isMulLeftInvariant_eq_of_measure_univ_eq
    (μ := ((haar : Measure ↥K) univ)⁻¹ • (haar : Measure ↥K)) (μ' := ν) ?_
  simp [ENNReal.inv_mul_cancel hpos htop]

/-- `Ξ(g)` equals `∫_K ρ(k g)^{1/2} dν` for every left-invariant probability measure `ν` on `K`. -/
theorem harishChandraXi_eq_integral (ν : Measure ↥K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (g : G) :
    P.harishChandraXi K g = ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g)) ∂ν := by
  rw [haarProb_eq_smul_haar K ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    harishChandraXi]

/-- `Ξ(g) ≥ 0`. -/
theorem harishChandraXi_nonneg (g : G) : 0 ≤ P.harishChandraXi K g :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)

/-- `Ξ(1) = 1`. -/
@[simp]
theorem harishChandraXi_one (hP : IsClosed (P : Set G)) : P.harishChandraXi K 1 = 1 := by
  unfold harishChandraXi
  simp only [mul_one, fun k : ↥K ↦ P.harishChandraRho_of_mem_K K hP k.property, Real.sqrt_one,
    integral_const, smul_eq_mul, mul_one, Measure.real]
  exact inv_mul_cancel₀ (haar_K_toReal_pos K).ne'

/-- `Ξ` is continuous on `G`. -/
theorem continuous_harishChandraXi (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) : Continuous (P.harishChandraXi K) :=
  continuous_const.mul (TauCeti.continuous_parametric_integral_of_compactSpace _
    (f := fun g (k : ↥K) ↦ √(P.harishChandraRho K ((k : G) * g)))
    (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst))))

/-- `Ξ(g) > 0` for all `g ∈ G`. -/
theorem harishChandraXi_pos (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ)
    (g : G) : 0 < P.harishChandraXi K g := by
  refine mul_pos (inv_pos.mpr (haar_K_toReal_pos K)) ?_
  have hc : Continuous fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g)) :=
    Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const))
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
    hc.integrable_of_compactSpace).mpr ?_
  have hsupp : Function.support (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g))) = univ :=
    eq_univ_of_forall fun k ↦ (Real.sqrt_pos.mpr (P.harishChandraRho_pos K hP hPK _)).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- `Ξ` is right `K`-invariant. -/
theorem harishChandraXi_mul_right (hP : IsClosed (P : Set G)) (g : G) {k : G} (hk : k ∈ K) :
    P.harishChandraXi K (g * k) = P.harishChandraXi K g := by
  unfold harishChandraXi
  congr 1
  refine integral_congr_ae (.of_forall fun k' ↦ ?_)
  dsimp only
  rw [← mul_assoc, P.harishChandraRho_mul_right K hP _ hk]

/-- `Ξ` is left `K`-invariant. -/
theorem harishChandraXi_mul_left {k : G} (hk : k ∈ K) (g : G) :
    P.harishChandraXi K (k * g) = P.harishChandraXi K g := by
  have := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haar : Measure ↥K)
  unfold harishChandraXi
  congr 1
  have h := integral_mul_right_eq_self (μ := (haar : Measure ↥K))
    (fun k' : ↥K ↦ √(P.harishChandraRho K ((k' : G) * g))) (⟨k, hk⟩ : ↥K)
  simpa [mul_assoc] using h

/-- `Ξ` is `K`-bi-invariant. -/
theorem biInvariant_harishChandraXi (hP : IsClosed (P : Set G)) :
    K.BiInvariant (P.harishChandraXi K) :=
  biInvariant_iff.mpr fun a b g ↦ by
    rw [P.harishChandraXi_mul_right K hP _ b.property, P.harishChandraXi_mul_left K a.property]

private theorem integral_sqrt_rho_mul_mul (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (x g₂ : G) :
    ∫ k : ↥K, √(P.harishChandraRho K (x * (k : G) * g₂)) ∂(haar : Measure ↥K) =
      √(P.harishChandraRho K x) *
        ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g₂)) ∂(haar : Measure ↥K) := by
  obtain ⟨p, hp, k₀, hk₀, hx⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  have h1 : ∀ k : ↥K, √(P.harishChandraRho K (x * (k : G) * g₂)) =
      √(P.harishChandraRho K x) *
        √(P.harishChandraRho K (((⟨k₀, hk₀⟩ * k : ↥K) : G) * g₂)) := fun k ↦ by
    rw [mul_assoc, P.harishChandraRho_mul_eq K hP (p := ⟨p, hp⟩) (k := ⟨k₀, hk₀⟩) hx,
      Real.sqrt_mul (P.harishChandraRho_pos K hP hPK x).le, Subgroup.coe_mul, mul_assoc]
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  exact integral_mul_left_eq_self (μ := (haar : Measure ↥K))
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
    (μ := (haar : Measure ↥K)) (ν := (haar : Measure ↥K)) hcont
    (HasCompactSupport.of_compactSpace _)
  rw [haarProb_eq_smul_haar K ν, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  unfold harishChandraXi
  simp_rw [integral_const_mul]
  rw [hswap]
  have hin : ∀ k' : ↥K,
      ∫ k : ↥K, √(P.harishChandraRho K ((k' : G) * (g₁ * (k : G) * g₂))) ∂haar =
        √(P.harishChandraRho K ((k' : G) * g₁)) *
          ∫ k : ↥K, √(P.harishChandraRho K ((k : G) * g₂)) ∂haar := fun k' ↦ by
    simpa [mul_assoc] using P.integral_sqrt_rho_mul_mul K hP hPK ((k' : G) * g₁) g₂
  simp_rw [hin]
  rw [integral_mul_const]
  ring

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
  unfold harishChandraXi
  simp only [hρ, Real.sqrt_one, integral_const, smul_eq_mul, mul_one, Measure.real]
  exact inv_mul_cancel₀ (haar_K_toReal_pos K).ne'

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
  unfold harishChandraXi
  simp only [hρ, Real.sqrt_one, integral_const, smul_eq_mul, mul_one, Measure.real]
  exact inv_mul_cancel₀ (haar_K_toReal_pos K).ne'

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
  have hint : ∀ x : G, Integrable (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * x))) haar :=
    fun x ↦ (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const))).integrable_of_compactSpace
  have hle := integral_mono (hint (g * s)) ((hint g).const_mul (max C 1)) hpt
  rw [integral_const_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq
    (mul_left_comm _ _ _)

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
  have hρ_int : ∫ k : ↥K, P.harishChandraRho K ((k : G) * g) ∂haar =
      ((haar : Measure ↥K) univ).toReal := by
    rw [P.integral_mul_right_eq_of_modularCharacter_smul K hP hPK
      (P.continuous_harishChandraRho K hP hPK) (P.harishChandraRho_mul_left K hP) g]
    simp [fun k : ↥K ↦ P.harishChandraRho_of_mem_K K hP k.property, Measure.real]
  have hint_ρ : Integrable (fun k : ↥K ↦ P.harishChandraRho K ((k : G) * g)) haar :=
    ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const)).integrable_of_compactSpace
  have hint_sq : Integrable (fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g))) haar :=
    (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K hP hPK).comp
      (continuous_subtypeVal.mul continuous_const))).integrable_of_compactSpace
  have hle : ∫ k : ↥K, 2 * √(P.harishChandraRho K ((k : G) * g)) ∂haar ≤
      ∫ k : ↥K, (P.harishChandraRho K ((k : G) * g) + 1) ∂haar := by
    refine integral_mono (hint_sq.const_mul 2) (hint_ρ.add (integrable_const 1)) fun k ↦ ?_
    have h0 : 0 ≤ P.harishChandraRho K ((k : G) * g) := (P.harishChandraRho_pos K hP hPK _).le
    nlinarith [Real.sq_sqrt h0, sq_nonneg (√(P.harishChandraRho K ((k : G) * g)) - 1)]
  rw [integral_const_mul, integral_add hint_ρ (integrable_const 1), hρ_int, integral_const,
    smul_eq_mul, mul_one, Measure.real] at hle
  unfold harishChandraXi
  rw [inv_mul_le_iff₀ (haar_K_toReal_pos K), mul_one]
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
  have h := P.integral_mul_right_eq_of_modularCharacter_smul K hP hPK hψc hψP g
  have hL : (fun k : ↥K ↦ ψ ((k : G) * g)) = fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g)) :=
    funext fun k ↦ by
      simp [ψ, mul_inv_cancel_right, P.harishChandraRho_of_mem_K K hP k.property]
  have hR : (fun k : ↥K ↦ ψ k) = fun k : ↥K ↦ √(P.harishChandraRho K ((k : G) * g⁻¹)) :=
    funext fun k ↦ by simp [ψ, P.harishChandraRho_of_mem_K K hP k.property]
  rw [hL, hR] at h
  unfold harishChandraXi
  rw [h]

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
  obtain ⟨C, hC, hρ⟩ := P.exists_harishChandraRho_le_mul K K' hP hPK hPK'
  set μK := ((haar : Measure ↥K) univ).toReal
  set μK' := ((haar : Measure ↥K') univ).toReal
  have hμK : 0 < μK := haar_K_toReal_pos K
  have hμK' : 0 < μK' := haar_K_toReal_pos K'
  refine ⟨μK⁻¹ * c * C * μK', by positivity, fun g ↦ ?_⟩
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
  have hxiK : P.harishChandraXi K g = μK⁻¹ * ∫ k : ↥K, ψ k ∂haar := by
    unfold harishChandraXi; congr 2; funext k
    simp [ψ, P.harishChandraRho_of_mem_K K hP k.property]
  have hmono : ∫ k : ↥K', ψ k ∂haar ≤ C * (μK' * P.harishChandraXi K' g) := by
    have hI := integral_mono (μ := (haar : Measure ↥K'))
      (show Continuous fun k : ↥K' ↦ ψ k from
        hψc.comp continuous_subtypeVal).integrable_of_compactSpace
      (show Continuous fun k : ↥K' ↦ C * √(P.harishChandraRho K' ((k : G) * g)) from
        continuous_const.mul (Real.continuous_sqrt.comp ((P.continuous_harishChandraRho K' hP
          hPK').comp (continuous_subtypeVal.mul continuous_const)))).integrable_of_compactSpace hle
    rw [integral_const_mul] at hI
    refine hI.trans_eq ?_
    unfold harishChandraXi
    change C * _ = C * (μK' * (μK'⁻¹ * _))
    rw [← mul_assoc μK', mul_inv_cancel₀ hμK'.ne', one_mul]
  rw [hxiK, hint ψ hψc hψP, smul_eq_mul]
  calc μK⁻¹ * (c * ∫ k : ↥K', ψ k ∂haar)
      ≤ μK⁻¹ * (c * (C * (μK' * P.harishChandraXi K' g))) := by gcongr
    _ = μK⁻¹ * c * C * μK' * P.harishChandraXi K' g := by ring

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

/-! ### 4. Unitary normalized induction of the trivial character and `Ξ(g) = ⟪e_K, π_min(g) e_K⟫` -/

section UnitaryInduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Hilbert space of the compact picture of the unitary normalized induction of the trivial
character from `P` to `G`: the closed subspace `L²(K, dk)^{P ∩ K}` of left `(P ∩ K)`-invariant
functions in `L²(K, dk)` for the Haar probability measure `dk` on `K`. -/
abbrev trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K] :
    Submodule ℂ (Lp ℂ 2 (((haar : Measure ↥K) univ)⁻¹ • (haar : Measure ↥K))) :=
  (((((haar : Measure ↥K) univ)⁻¹ • (haar : Measure ↥K)).leftRegular ℂ ℂ 2).restrict
    (P.subgroupOf K).subtype).invariants

section CompactPictureHelpers

variable (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

private abbrev haarProbK : Measure ↥K := ((haar : Measure ↥K) univ)⁻¹ • (haar : Measure ↥K)

private instance : IsProbabilityMeasure (haarProbK K) := ⟨by
  simp [haarProbK, ENNReal.inv_mul_cancel (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
    (measure_ne_top _ _)]⟩

private instance : (haarProbK K).IsMulLeftInvariant := by dsimp [haarProbK]; infer_instance

private instance : (haarProbK K).IsHaarMeasure :=
  IsHaarMeasure.smul haar (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (Measure.measure_univ_pos.2 (NeZero.ne _)).ne')

/-- Continuous left `(P ∩ K)`-invariant functions on `K`. -/
private def invContinuousSubmodule : Submodule ℂ C(↥K, ℂ) where
  carrier := {f | ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k}
  add_mem' hf hg m k := by simp [hf m k, hg m k]
  zero_mem' _ _ := rfl
  smul_mem' c f hf m k := by simp [hf m k]

open Classical in
/-- Extend `f ∈ C(K, ℂ)^{P ∩ K}` to a function `F(p k) = δ_P(p)^{1/2} f(k)` on `G`. -/
private def extIndFun (f : invContinuousSubmodule P K) (g : G) : ℂ :=
  if h : ∃ p : ↥P, ∃ k : ↥K, (p : G) * k = g then
    (√(modularCharacter h.choose : ℝ) : ℂ) * f.val h.choose_spec.choose
  else 0

omit [MeasurableSpace G] [BorelSpace G] in
private theorem extIndFun_mul (hP : IsClosed (P : Set G)) (f : invContinuousSubmodule P K)
    (p : ↥P) (k : ↥K) :
    extIndFun P K f ((p : G) * k) = (√(modularCharacter p : ℝ) : ℂ) * f.val k := by
  have hex : ∃ q : ↥P, ∃ l : ↥K, (q : G) * l = (p : G) * k := ⟨p, k, rfl⟩
  rw [extIndFun, dite_eq_left hex]
  set q := hex.choose
  set l := hex.choose_spec.choose
  have hql : (q : G) * l = (p : G) * k := hex.choose_spec.choose_spec
  have hδ := modularCharacter_eq_of_mul_eq P K hP l.property k.property hql
  have hm : ((l * k⁻¹ : ↥K) : G) ∈ P := by
    have e : ((l * k⁻¹ : ↥K) : G) = (q : G)⁻¹ * p := by
      push_cast; rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hql, inv_mul_cancel_left]
    rw [e]
    exact P.mul_mem (P.inv_mem q.property) p.property
  have hf : f.val l = f.val k := by
    have := f.property ⟨l * k⁻¹, hm⟩ k
    simpa [mul_assoc] using this
  rw [hδ, hf]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_extIndFun (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (f : invContinuousSubmodule P K) :
    Continuous (extIndFun P K f) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hm := hP.isProperMap_mul_of_isCompact hK
  have hsurj : Function.Surjective fun x : ↥P × ↥K ↦ (x.1 : G) * x.2 := fun g ↦ by
    obtain ⟨p, hp, k, hk, e⟩ := Set.mem_mul.mp (hPK ▸ mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), e⟩
  refine (hm.isClosedMap.isQuotientMap hm.continuous hsurj).continuous_iff.mpr ?_
  refine ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter))).comp continuous_fst |>.mul
    (f.val.continuous.comp continuous_snd)).congr fun x ↦ (extIndFun_mul P K hP f x.1 x.2).symm

omit [MeasurableSpace G] [BorelSpace G] in
private theorem extIndFun_mul_left (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (f : invContinuousSubmodule P K) (p : ↥P) (x : G) :
    extIndFun P K f ((p : G) * x) = (√(modularCharacter p : ℝ) : ℂ) * extIndFun P K f x := by
  obtain ⟨q, hq, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  rw [← mul_assoc, show (p : G) * q = ((p * ⟨q, hq⟩ : ↥P) : G) from rfl,
    show q * k = ((⟨q, hq⟩ : ↥P) : G) * (⟨k, hk⟩ : ↥K) from rfl,
    extIndFun_mul P K hP f (p * ⟨q, hq⟩) ⟨k, hk⟩, extIndFun_mul P K hP f ⟨q, hq⟩ ⟨k, hk⟩,
    map_mul, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul, mul_assoc]

/-- The right-translation action on `C(K, ℂ)^{P ∩ K}`. -/
private def actContinuous (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ)
    (g : G) : invContinuousSubmodule P K →ₗ[ℂ] invContinuousSubmodule P K where
  toFun f :=
    ⟨⟨fun k ↦ extIndFun P K f ((k : G) * g),
      (continuous_extIndFun P K hP hPK f).comp (continuous_subtypeVal.mul continuous_const)⟩,
     fun m k ↦ by
      dsimp only [ContinuousMap.coe_mk, Subgroup.coe_mul]
      rw [mul_assoc, show ((m : ↥K) : G) = ((⟨(m : ↥K), m.property⟩ : ↥P) : G) from rfl,
        extIndFun_mul_left P K hP hPK f ⟨(m : ↥K), m.property⟩,
        modularCharacter_eq_one_of_mem_K P K hP ⟨(m : ↥K), m.property⟩ (m : ↥K).property,
        Real.sqrt_one, Complex.ofReal_one, one_mul]⟩
  map_add' f₁ f₂ := Subtype.ext <| ContinuousMap.ext fun k ↦ by
    obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g))
    change extIndFun P K (f₁ + f₂) ((k : G) * g) =
      extIndFun P K f₁ ((k : G) * g) + extIndFun P K f₂ ((k : G) * g)
    rw [← h, show p * l = ((⟨p, hp⟩ : ↥P) : G) * (⟨l, hl⟩ : ↥K) from rfl,
      extIndFun_mul P K hP, extIndFun_mul P K hP, extIndFun_mul P K hP]
    simp [mul_add]
  map_smul' c f := Subtype.ext <| ContinuousMap.ext fun k ↦ by
    obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g))
    change extIndFun P K (c • f) ((k : G) * g) = c * extIndFun P K f ((k : G) * g)
    rw [← h, show p * l = ((⟨p, hp⟩ : ↥P) : G) * (⟨l, hl⟩ : ↥K) from rfl,
      extIndFun_mul P K hP, extIndFun_mul P K hP]
    simp [mul_left_comm]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem actContinuous_one (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (f : invContinuousSubmodule P K) :
    actContinuous P K hP hPK 1 f = f := by
  ext k
  change extIndFun P K f ((k : G) * 1) = f.val k
  rw [mul_one, ← one_mul (k : G), show (1 : G) = ((1 : ↥P) : G) from rfl,
    extIndFun_mul P K hP f 1 k]
  simp

omit [MeasurableSpace G] [BorelSpace G] in
private theorem actContinuous_mul (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (g₁ g₂ : G) (f : invContinuousSubmodule P K) :
    actContinuous P K hP hPK (g₁ * g₂) f =
      actContinuous P K hP hPK g₁ (actContinuous P K hP hPK g₂ f) := by
  ext k
  obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g₁))
  change extIndFun P K f ((k : G) * (g₁ * g₂)) =
    extIndFun P K (actContinuous P K hP hPK g₂ f) ((k : G) * g₁)
  rw [← mul_assoc, ← h, show p * l = ((⟨p, hp⟩ : ↥P) : G) * (⟨l, hl⟩ : ↥K) from rfl,
    extIndFun_mul P K hP, mul_assoc, extIndFun_mul_left P K hP hPK]
  rfl

/-- Inclusion of `C(K, ℂ)^{P ∩ K}` into `L²(K, dk)^{P ∩ K}`. -/
private def invContinuousToLp :
    invContinuousSubmodule P K →ₗ[ℂ] P.trivialNormalizedInductionSpace K where
  toFun f :=
    ⟨ContinuousMap.toLp 2 (haarProbK K) ℂ f.val, fun m ↦ by
      change (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) (ContinuousMap.toLp 2 (haarProbK K) ℂ f.val) =
        ContinuousMap.toLp 2 (haarProbK K) ℂ f.val
      refine Lp.ext (Filter.EventuallyEq.trans
        (Measure.coeFn_leftRegular (haarProbK K) 2 (m : ↥K) _) ?_)
      have hpre := (measurePreserving_mul_left (haarProbK K)
        (m : ↥K)⁻¹).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (haarProbK K) (𝕜 := ℂ) f.val)
      filter_upwards [hpre, ContinuousMap.coeFn_toLp (p := 2) (haarProbK K) (𝕜 := ℂ) f.val]
        with k hk1 hk2
      dsimp only [Function.comp_apply] at hk1
      rw [hk1, hk2]
      exact f.property m⁻¹ k⟩
  map_add' f₁ f₂ := Subtype.ext (map_add (ContinuousMap.toLp 2 (haarProbK K) ℂ) f₁.val f₂.val)
  map_smul' c f := Subtype.ext (map_smul (ContinuousMap.toLp 2 (haarProbK K) ℂ) c f.val)

/-- Averaging a continuous function on `K` over the compact subgroup `P ∩ K`. -/
private def averageOverPK (hP : IsClosed (P : Set G)) (f : C(↥K, ℂ)) :
    invContinuousSubmodule P K :=
  have : CompactSpace ↥(P.subgroupOf K) :=
    isCompact_iff_compactSpace.mp (hP.preimage continuous_subtypeVal).isCompact
  let ν : Measure ↥(P.subgroupOf K) := ((haar : Measure ↥(P.subgroupOf K)) univ)⁻¹ • haar
  ⟨∫ m : ↥(P.subgroupOf K),
      f.comp ⟨fun k : ↥K ↦ (m : ↥K)⁻¹ * k, continuous_const.mul continuous_id⟩ ∂ν,
   fun m₀ k ↦ by
    have : IsMulRightInvariant (haar : Measure ↥(P.subgroupOf K)) :=
      isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _
    have : ν.IsMulRightInvariant := by dsimp [ν]; infer_instance
    have hcont : Continuous fun m : ↥(P.subgroupOf K) ↦
        f.comp ⟨fun x : ↥K ↦ (m : ↥K)⁻¹ * x, continuous_const.mul continuous_id⟩ := by
      let F : C(↥(P.subgroupOf K) × ↥K, ℂ) :=
        ⟨fun p ↦ f ((p.1 : ↥K)⁻¹ * p.2),
         f.continuous.comp ((continuous_subtypeVal.comp continuous_fst).inv.mul continuous_snd)⟩
      exact (ContinuousMap.curry F).continuous
    have heval : ∀ x : ↥K, (∫ m : ↥(P.subgroupOf K),
        f.comp ⟨fun y : ↥K ↦ (m : ↥K)⁻¹ * y, continuous_const.mul continuous_id⟩ ∂ν) x =
        ∫ m : ↥(P.subgroupOf K), f ((m : ↥K)⁻¹ * x) ∂ν := fun x ↦
      ((ContinuousMap.evalCLM ℂ x).integral_comp_comm hcont.integrable_of_compactSpace).symm
    rw [heval, heval]
    have hinv := integral_mul_left_eq_self (μ := ν)
      (fun m : ↥(P.subgroupOf K) ↦ f ((m : ↥K)⁻¹ * k)) m₀⁻¹
    simpa [mul_inv_rev, mul_assoc] using hinv⟩

omit [LocallyCompactSpace ↥P] in
private theorem invContinuousToLp_averageOverPK (hP : IsClosed (P : Set G)) (f : C(↥K, ℂ)) :
    have : CompactSpace ↥(P.subgroupOf K) :=
      isCompact_iff_compactSpace.mp (hP.preimage continuous_subtypeVal).isCompact
    (invContinuousToLp P K (averageOverPK P K hP f)).val =
      ∫ m : ↥(P.subgroupOf K),
        (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) (ContinuousMap.toLp 2 (haarProbK K) ℂ f)
        ∂(((haar : Measure ↥(P.subgroupOf K)) univ)⁻¹ • haar) := by
  have : CompactSpace ↥(P.subgroupOf K) :=
    isCompact_iff_compactSpace.mp (hP.preimage continuous_subtypeVal).isCompact
  let ν : Measure ↥(P.subgroupOf K) := ((haar : Measure ↥(P.subgroupOf K)) univ)⁻¹ • haar
  have hcont : Continuous fun m : ↥(P.subgroupOf K) ↦
      f.comp ⟨fun x : ↥K ↦ (m : ↥K)⁻¹ * x, continuous_const.mul continuous_id⟩ := by
    let F : C(↥(P.subgroupOf K) × ↥K, ℂ) :=
      ⟨fun p ↦ f ((p.1 : ↥K)⁻¹ * p.2),
       f.continuous.comp ((continuous_subtypeVal.comp continuous_fst).inv.mul continuous_snd)⟩
    exact (ContinuousMap.curry F).continuous
  change ContinuousMap.toLp 2 (haarProbK K) ℂ (∫ m : ↥(P.subgroupOf K),
    f.comp ⟨fun x : ↥K ↦ (m : ↥K)⁻¹ * x, continuous_const.mul continuous_id⟩ ∂ν) = _
  rw [← (ContinuousMap.toLp 2 (haarProbK K) ℂ).integral_comp_comm hcont.integrable_of_compactSpace]
  refine integral_congr_ae (.of_forall fun m ↦ Lp.ext ?_)
  have hpre := (measurePreserving_mul_left (haarProbK K)
    (m : ↥K)⁻¹).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (haarProbK K) (𝕜 := ℂ) f)
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (haarProbK K) (𝕜 := ℂ)
      (f.comp ⟨fun x : ↥K ↦ (m : ↥K)⁻¹ * x, continuous_const.mul continuous_id⟩),
    Measure.coeFn_leftRegular (𝕜 := ℂ) (haarProbK K) 2 (m : ↥K)
      (ContinuousMap.toLp 2 (haarProbK K) ℂ f), hpre] with k hk1 hk2 hk3
  dsimp only [Function.comp_apply] at hk3
  rw [hk1, hk2, hk3]
  rfl

omit [LocallyCompactSpace ↥P] in
private theorem denseRange_invContinuousToLp [T2Space G] (hP : IsClosed (P : Set G)) :
    DenseRange (invContinuousToLp P K) := by
  have : CompactSpace ↥(P.subgroupOf K) :=
    isCompact_iff_compactSpace.mp (hP.preimage continuous_subtypeVal).isCompact
  let ν : Measure ↥(P.subgroupOf K) := ((haar : Measure ↥(P.subgroupOf K)) univ)⁻¹ • haar
  have : IsProbabilityMeasure ν := ⟨by
    simp [ν, ENNReal.inv_mul_cancel (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
      (measure_ne_top _ _)]⟩
  have htoLp_dense : DenseRange (ContinuousMap.toLp 2 (haarProbK K) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (haarProbK K) ℂ (by norm_num)
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp htoLp_dense v.val ε hε
  refine ⟨averageOverPK P K hP f, ?_⟩
  rw [dist_eq_norm]
  have hL := invContinuousToLp_averageOverPK P K hP f
  have hR : v.val = ∫ m : ↥(P.subgroupOf K), (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) v.val ∂ν := by
    have hv : ∀ m : ↥(P.subgroupOf K), (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) v.val = v.val :=
      fun m ↦ v.property m
    simp_rw [hv]
    simp
  have hint1 : Integrable (fun m : ↥(P.subgroupOf K) ↦
      (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) (ContinuousMap.toLp 2 (haarProbK K) ℂ f)) ν :=
    ((Measure.continuous_leftRegular_apply (haarProbK K) 2 (by norm_num) _).comp
      continuous_subtypeVal).integrable_of_compactSpace
  have hint2 : Integrable (fun m : ↥(P.subgroupOf K) ↦
      (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) v.val) ν :=
    ((Measure.continuous_leftRegular_apply (haarProbK K) 2 (by norm_num) _).comp
      continuous_subtypeVal).integrable_of_compactSpace
  change ‖v.val - (invContinuousToLp P K (averageOverPK P K hP f)).val‖ < ε
  rw [norm_sub_rev, hL, hR, ← integral_sub hint1 hint2]
  calc ‖∫ m : ↥(P.subgroupOf K),
        ((haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) (ContinuousMap.toLp 2 (haarProbK K) ℂ f) -
          (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) v.val) ∂ν‖
      ≤ ∫ m : ↥(P.subgroupOf K),
        ‖(haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) (ContinuousMap.toLp 2 (haarProbK K) ℂ f) -
          (haarProbK K).leftRegular ℂ ℂ 2 (m : ↥K) v.val‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ = ‖ContinuousMap.toLp 2 (haarProbK K) ℂ f - v.val‖ := by
        simp [← map_sub, Measure.norm_leftRegular_apply]
    _ < ε := by rw [dist_eq_norm, norm_sub_rev] at hf; exact hf

private theorem norm_sq_toLp_haarProbK (h : C(↥K, ℂ)) :
    ‖ContinuousMap.toLp 2 (haarProbK K) ℂ h‖ ^ 2 = ∫ k : ↥K, ‖h k‖ ^ 2 ∂haarProbK K := by
  have h1 := L2.inner_def (𝕜 := ℂ) (ContinuousMap.toLp 2 (haarProbK K) ℂ h)
    (ContinuousMap.toLp 2 (haarProbK K) ℂ h)
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  have h2 : ∫ k : ↥K, ⟪(ContinuousMap.toLp 2 (haarProbK K) ℂ h) k,
      (ContinuousMap.toLp 2 (haarProbK K) ℂ h) k⟫_ℂ ∂haarProbK K =
      (RCLike.ofReal (∫ k : ↥K, ‖h k‖ ^ 2 ∂haarProbK K) : ℂ) := by
    rw [← integral_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (haarProbK K) (𝕜 := ℂ) h] with k hk
    rw [hk, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact RCLike.ofReal_injective (h1.trans h2)

private theorem norm_invContinuousToLp_actContinuous [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [(haar : Measure G).IsMulRightInvariant]
    (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    ‖invContinuousToLp P K (actContinuous P K hP hPK g f)‖ = ‖invContinuousToLp P K f‖ := by
  have hφc : Continuous fun x : G ↦ ‖extIndFun P K f x‖ ^ 2 :=
    (continuous_extIndFun P K hP hPK f).norm.pow 2
  have hφP : ∀ (p : ↥P) (x : G),
      ‖extIndFun P K f ((p : G) * x)‖ ^ 2 = (modularCharacter p : ℝ) • ‖extIndFun P K f x‖ ^ 2 :=
    fun p x ↦ by
      rw [extIndFun_mul_left P K hP hPK f p x, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _), smul_eq_mul]
  have heq := P.integral_mul_right_eq_of_modularCharacter_smul K hP hPK hφc hφP g
  have hR : ∀ k : ↥K, ‖extIndFun P K f k‖ ^ 2 = ‖f.val k‖ ^ 2 := fun k ↦ by
    rw [← one_mul (k : G), show (1 : G) = ((1 : ↥P) : G) from rfl, extIndFun_mul P K hP f 1 k]
    simp
  have hsq_eq : ‖invContinuousToLp P K (actContinuous P K hP hPK g f)‖ ^ 2 =
      ‖invContinuousToLp P K f‖ ^ 2 := by
    change ‖ContinuousMap.toLp 2 (haarProbK K) ℂ (actContinuous P K hP hPK g f).val‖ ^ 2 =
      ‖ContinuousMap.toLp 2 (haarProbK K) ℂ f.val‖ ^ 2
    rw [norm_sq_toLp_haarProbK, norm_sq_toLp_haarProbK, haarProbK, integral_smul_measure,
      integral_smul_measure]
    congr 1
    exact heq.trans (integral_congr_ae (.of_forall hR))
  nlinarith [norm_nonneg (invContinuousToLp P K (actContinuous P K hP hPK g f)),
    norm_nonneg (invContinuousToLp P K f)]

end CompactPictureHelpers

section TrivialInduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

/-- **The unitary normalized induction `π_min` of the trivial character from `P` to `G`**, realized
in the compact picture on `L²(K, dk)^{P ∩ K}` (`Subgroup.trivialNormalizedInductionSpace`). On a
continuous left `(P ∩ K)`-invariant function `f` on `K`, `(π_min(g) f)(k) = δ_P(p(k g))^{1/2}
f(k_K(k g))`; it extends uniquely by continuity to a unitary operator on `L²(K, dk)^{P ∩ K}`. -/
def trivialNormalizedInduction [(haar : Measure G).IsMulRightInvariant] (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) :
    ContRepresentation ℂ G (P.trivialNormalizedInductionSpace K) where
  toMonoidHom :=
    { toFun := fun g ↦ (((invContinuousToLp P K).comp (actContinuous P K hP hPK g)).extendOfIsometry
        (denseRange_invContinuousToLp P K hP)
        (norm_invContinuousToLp_actContinuous P K hP hPK g)).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext <| congrFun <|
        (denseRange_invContinuousToLp P K hP).equalizer (by fun_prop) continuous_id <|
          funext fun f ↦ by
            dsimp only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
            rw [one_apply_eq_self, LinearMap.extendOfIsometry_eq]
            exact congrArg (invContinuousToLp P K) (actContinuous_one P K hP hPK f)
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext <| congrFun <|
        (denseRange_invContinuousToLp P K hP).equalizer (by fun_prop) (by fun_prop) <|
          funext fun f ↦ by
            dsimp only [Function.comp_apply]
            rw [mul_apply_eq_comp]
            dsimp only [LinearIsometry.coe_toContinuousLinearMap]
            rw [LinearMap.extendOfIsometry_eq, LinearMap.extendOfIsometry_eq,
              LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.extendOfIsometry_eq,
              LinearMap.comp_apply]
            exact congrArg (invContinuousToLp P K) (actContinuous_mul P K hP hPK g₁ g₂ f) }

private theorem trivialNormalizedInduction_apply_invContinuousToLp
    [(haar : Measure G).IsMulRightInvariant] (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : invContinuousSubmodule P K) :
    P.trivialNormalizedInduction K hP hPK g (invContinuousToLp P K f) =
      invContinuousToLp P K (actContinuous P K hP hPK g f) :=
  LinearMap.extendOfIsometry_eq ((invContinuousToLp P K).comp (actContinuous P K hP hPK g))
    (denseRange_invContinuousToLp P K hP)
    (norm_invContinuousToLp_actContinuous P K hP hPK g) f

/-- `π_min` is unitary. -/
theorem isUnitary_trivialNormalizedInduction [(haar : Measure G).IsMulRightInvariant]
    (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ) :
    (P.trivialNormalizedInduction K hP hPK).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦
    (((invContinuousToLp P K).comp (actContinuous P K hP hPK g)).extendOfIsometry
      (denseRange_invContinuousToLp P K hP)
      (norm_invContinuousToLp_actContinuous P K hP hPK g)).norm_map v

/-- `π_min` is strongly continuous: every orbit `g ↦ π_min(g) v` is continuous. -/
theorem continuous_trivialNormalizedInduction_apply [(haar : Measure G).IsMulRightInvariant]
    (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ)
    (v : P.trivialNormalizedInductionSpace K) :
    Continuous fun g : G ↦ P.trivialNormalizedInduction K hP hPK g v := by
  have hunit := P.isUnitary_trivialNormalizedInduction K hP hPK
  have hcont_dense : ∀ f : invContinuousSubmodule P K,
      Continuous fun g : G ↦ P.trivialNormalizedInduction K hP hPK g (invContinuousToLp P K f) := by
    intro f
    have heq : (fun g : G ↦ P.trivialNormalizedInduction K hP hPK g (invContinuousToLp P K f)) =
        fun g ↦ invContinuousToLp P K (actContinuous P K hP hPK g f) := funext fun g ↦
      trivialNormalizedInduction_apply_invContinuousToLp P K hP hPK g f
    rw [heq]
    let F : C(G × ↥K, ℂ) :=
      ⟨fun p ↦ extIndFun P K f ((p.2 : G) * p.1),
       (continuous_extIndFun P K hP hPK f).comp
         ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)⟩
    have hcur : Continuous fun g : G ↦ (actContinuous P K hP hPK g f).val :=
      (ContinuousMap.curry F).continuous
    exact continuous_induced_rng.mpr ((ContinuousMap.toLp 2 (haarProbK K) ℂ).continuous.comp hcur)
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (denseRange_invContinuousToLp P K hP) v (ε / 3)
    (by positivity)
  have hf' : ‖invContinuousToLp P K f - v‖ < ε / 3 := by
    rw [dist_eq_norm, norm_sub_rev] at hf; exact hf
  have hnbhd := Metric.tendsto_nhds.mp ((hcont_dense f).continuousAt (x := g₀)) (ε / 3)
    (by positivity)
  filter_upwards [hnbhd] with g hg
  rw [dist_eq_norm] at hg ⊢
  have h1 : ‖P.trivialNormalizedInduction K hP hPK g v -
      P.trivialNormalizedInduction K hP hPK g (invContinuousToLp P K f)‖ < ε / 3 := by
    rw [← map_sub, hunit.norm_map, norm_sub_rev]; exact hf'
  have h2 : ‖P.trivialNormalizedInduction K hP hPK g₀ (invContinuousToLp P K f) -
      P.trivialNormalizedInduction K hP hPK g₀ v‖ < ε / 3 := by
    rw [← map_sub, hunit.norm_map]; exact hf'
  have htri₁ := norm_sub_le_norm_sub_add_norm_sub
    (P.trivialNormalizedInduction K hP hPK g v)
    (P.trivialNormalizedInduction K hP hPK g (invContinuousToLp P K f))
    (P.trivialNormalizedInduction K hP hPK g₀ v)
  have htri₂ := norm_sub_le_norm_sub_add_norm_sub
    (P.trivialNormalizedInduction K hP hPK g (invContinuousToLp P K f))
    (P.trivialNormalizedInduction K hP hPK g₀ (invContinuousToLp P K f))
    (P.trivialNormalizedInduction K hP hPK g₀ v)
  linarith

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace ↥P] in
/-- The spherical vector `e_K` of `π_min`: the constant function `1` on `K`. -/
def trivialNormalizedInductionSphericalVector : P.trivialNormalizedInductionSpace K :=
  invContinuousToLp P K ⟨ContinuousMap.const ↥K (1 : ℂ), fun _ _ ↦ rfl⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace ↥P] in
/-- `‖e_K‖ = 1`. -/
@[simp]
theorem norm_trivialNormalizedInductionSphericalVector :
    ‖P.trivialNormalizedInductionSphericalVector K‖ = 1 := by
  change ‖ContinuousMap.toLp 2 (haarProbK K) ℂ (ContinuousMap.const ↥K (1 : ℂ))‖ = 1
  have hsq : ‖ContinuousMap.toLp 2 (haarProbK K) ℂ (ContinuousMap.const ↥K (1 : ℂ))‖ ^ 2 = 1 := by
    rw [norm_sq_toLp_haarProbK]
    simp
  nlinarith [norm_nonneg (ContinuousMap.toLp 2 (haarProbK K) ℂ (ContinuousMap.const ↥K (1 : ℂ)))]

/-- `e_K` is fixed by `K`. -/
theorem trivialNormalizedInduction_apply_sphericalVector_of_mem
    [(haar : Measure G).IsMulRightInvariant] (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) {k : G} (hk : k ∈ K) :
    P.trivialNormalizedInduction K hP hPK k (P.trivialNormalizedInductionSphericalVector K) =
      P.trivialNormalizedInductionSphericalVector K := by
  rw [trivialNormalizedInductionSphericalVector,
    trivialNormalizedInduction_apply_invContinuousToLp P K hP hPK k]
  congr 1
  ext l
  change extIndFun P K ⟨ContinuousMap.const ↥K (1 : ℂ), fun _ _ ↦ rfl⟩ ((l : G) * k) = 1
  rw [← one_mul ((l : G) * k), show (1 : G) = ((1 : ↥P) : G) from rfl,
    show (l : G) * k = ((l * ⟨k, hk⟩ : ↥K) : G) from rfl, extIndFun_mul P K hP]
  simp

/-- **Harish-Chandra's `Ξ` function as a matrix coefficient** (`[BP15]`, §1.5):
`⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)` for all `g ∈ G`. -/
theorem inner_trivialNormalizedInductionSphericalVector
    [(haar : Measure G).IsMulRightInvariant] (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    ⟪P.trivialNormalizedInductionSphericalVector K,
      P.trivialNormalizedInduction K hP hPK g
        (P.trivialNormalizedInductionSphericalVector K)⟫_ℂ =
      (P.harishChandraXi K g : ℂ) := by
  let oneC : invContinuousSubmodule P K := ⟨ContinuousMap.const ↥K (1 : ℂ), fun _ _ ↦ rfl⟩
  have happ : P.trivialNormalizedInduction K hP hPK g
      (P.trivialNormalizedInductionSphericalVector K) =
      invContinuousToLp P K (actContinuous P K hP hPK g oneC) :=
    trivialNormalizedInduction_apply_invContinuousToLp P K hP hPK g oneC
  rw [happ]
  change ⟪ContinuousMap.toLp 2 (haarProbK K) ℂ oneC.val,
    ContinuousMap.toLp 2 (haarProbK K) ℂ (actContinuous P K hP hPK g oneC).val⟫_ℂ = _
  rw [L2.inner_def (𝕜 := ℂ), P.harishChandraXi_eq_integral K (haarProbK K) g,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (haarProbK K) (𝕜 := ℂ) oneC.val,
    ContinuousMap.coeFn_toLp (p := 2) (haarProbK K) (𝕜 := ℂ)
      (actContinuous P K hP hPK g oneC).val] with k hk1 hk2
  rw [hk1, hk2]
  change ⟪(1 : ℂ), extIndFun P K oneC ((k : G) * g)⟫_ℂ = (√(P.harishChandraRho K ((k : G) * g)) : ℂ)
  obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g))
  rw [← h, show p * l = ((⟨p, hp⟩ : ↥P) : G) * (⟨l, hl⟩ : ↥K) from rfl,
    extIndFun_mul P K hP oneC ⟨p, hp⟩ ⟨l, hl⟩, P.harishChandraRho_mul K hP ⟨p, hp⟩ hl]
  simp [oneC]

end TrivialInduction

end UnitaryInduction

end Subgroup

