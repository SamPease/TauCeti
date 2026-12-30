/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.HarishChandraXi.Basic
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.SubgroupProduct

/-!
# Unitary normalized trivial induction and Harish-Chandra's `Ξ` as a matrix coefficient

Let `G` be a unimodular, locally compact, Hausdorff, second countable topological group with a
closed subgroup `P` and a compact subgroup `K` satisfying `G = P K`. This file constructs the
unitary normalized induction `π_min` of the trivial character from `P` to `G` in its compact
picture on the Hilbert space `L²(K, dk)^{P ∩ K}` (`Subgroup.trivialNormalizedInductionSpace`,
`Subgroup.trivialNormalizedInduction`), where `dk = TauCeti.haarProb ↥K` is the Haar probability
measure on `K`.

On continuous left `(P ∩ K)`-invariant functions `f ∈ C(K, ℂ)^{P ∩ K}`, the action is given by
extending `f` to `F(p k) = δ_P(p)^{1/2} f(k)` on `G` and right-translating by `g`. Right-translation
invariance of `K`-integrals of `δ_P`-equivariant functions
(`Subgroup.integral_mul_right_eq_of_modularCharacter_smul`) shows that this action is isometric for
the `L²(K, dk)` norm; averaging over the compact subgroup `P ∩ K` shows that `C(K, ℂ)^{P ∩ K}` is
dense in `L²(K, dk)^{P ∩ K}`, so the action extends uniquely by continuity to a strongly continuous
unitary representation `π_min` of `G`.

The constant function `1` on `K` defines a `K`-fixed unit vector `e_K`
(`Subgroup.trivialNormalizedInductionSphericalVector`), and its diagonal matrix coefficient
recovers Harish-Chandra's function `Ξ` (`Subgroup.inner_trivialNormalizedInductionSphericalVector`):

`⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)`.

## Main definitions

* `Subgroup.trivialNormalizedInductionSpace P K`: the Hilbert space `L²(K, dk)^{P ∩ K}` of left
  `(P ∩ K)`-invariant functions in `L²(K, dk)`.
* `Subgroup.trivialNormalizedInduction P K`: the unitary normalized induction `π_min` of the
  trivial character from `P` to `G`.
* `Subgroup.trivialNormalizedInductionSphericalVector P K`: the `K`-fixed unit vector `e_K` equal
  to `1` on `K`.

## Main results

* `Subgroup.isUnitary_trivialNormalizedInduction`: `π_min` is unitary.
* `Subgroup.continuous_trivialNormalizedInduction_apply`: `π_min` is strongly continuous.
* `Subgroup.norm_trivialNormalizedInductionSphericalVector`,
  `Subgroup.trivialNormalizedInduction_apply_sphericalVector_of_mem`: `e_K` is a `K`-fixed unit
  vector.
* `Subgroup.inner_trivialNormalizedInductionSphericalVector`: `⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)`.

## References

* Raphaël Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture for unitary
  groups: the archimedean case*, arXiv:1506.01452v3 (2015), §1.5.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Hilbert space of the compact picture of the unitary normalized induction of the trivial
character from `P` to `G`: the closed subspace `L²(K, dk)^{P ∩ K}` of left `(P ∩ K)`-invariant
functions in `L²(K, dk)` for the Haar probability measure `dk` on `K`. -/
abbrev trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K] :
    Submodule ℂ (Lp ℂ 2 (TauCeti.haarProb ↥K)) :=
  ((TauCeti.leftRegularLp ℂ ↥K).restrict (P.subgroupOf K).subtype).invariants

section CompactPictureHelpers

variable (P K : Subgroup G) [CompactSpace ↥K]

/-- Continuous left `(P ∩ K)`-invariant functions on `K`. -/
private def invContinuousSubmodule : Submodule ℂ C(↥K, ℂ) where
  carrier := {f | ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k}
  add_mem' hf hg m k := by simp [hf m k, hg m k]
  zero_mem' _ _ := rfl
  smul_mem' c f hf m k := by simp [hf m k]

/-- Inclusion of `C(K, ℂ)^{P ∩ K}` into `L²(K, dk)^{P ∩ K}`. -/
private def invContinuousToLp :
    invContinuousSubmodule P K →ₗ[ℂ] P.trivialNormalizedInductionSpace K where
  toFun f :=
    ⟨ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f.val, fun m ↦ by
      change TauCeti.leftRegularLp ℂ ↥K (m : ↥K)
        (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f.val) =
        ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f.val
      rw [TauCeti.leftRegularLp_toLp]
      congr 1
      ext k
      exact f.property m⁻¹ k⟩
  map_add' f₁ f₂ :=
    Subtype.ext (map_add (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ) f₁.val f₂.val)
  map_smul' c f := Subtype.ext (map_smul (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ) c f.val)

/-- Averaging a continuous function on `K` over the compact subgroup `P ∩ K`. -/
private def averageOverPK (hP : IsClosed (P : Set G)) (f : C(↥K, ℂ)) :
    invContinuousSubmodule P K :=
  have : CompactSpace ↥(P.subgroupOf K) :=
    isCompact_iff_compactSpace.mp (hP.preimage continuous_subtypeVal).isCompact
  ⟨∫ m : ↥(P.subgroupOf K),
      f.comp (.mulLeft (m : ↥K)⁻¹) ∂TauCeti.haarProb ↥(P.subgroupOf K),
   fun m₀ k ↦ by
    have hcont : Continuous fun m : ↥(P.subgroupOf K) ↦ f.comp (.mulLeft (m : ↥K)⁻¹) := by
      let F : C(↥(P.subgroupOf K) × ↥K, ℂ) :=
        ⟨fun p ↦ f ((p.1 : ↥K)⁻¹ * p.2),
         f.continuous.comp ((continuous_subtypeVal.comp continuous_fst).inv.mul continuous_snd)⟩
      exact (ContinuousMap.curry F).continuous
    have heval : ∀ x : ↥K,
        (∫ m : ↥(P.subgroupOf K),
          f.comp (.mulLeft (m : ↥K)⁻¹) ∂TauCeti.haarProb ↥(P.subgroupOf K)) x =
        ∫ m : ↥(P.subgroupOf K), f ((m : ↥K)⁻¹ * x) ∂TauCeti.haarProb ↥(P.subgroupOf K) := fun x ↦
      ((ContinuousMap.evalCLM ℂ x).integral_comp_comm hcont.integrable_of_compactSpace).symm
    rw [heval, heval]
    have hinv := integral_mul_left_eq_self (μ := TauCeti.haarProb ↥(P.subgroupOf K))
      (fun m : ↥(P.subgroupOf K) ↦ f ((m : ↥K)⁻¹ * k)) m₀⁻¹
    simpa [mul_inv_rev, mul_assoc] using hinv⟩

private theorem denseRange_invContinuousToLp [T2Space G] (hP : IsClosed (P : Set G)) :
    DenseRange (invContinuousToLp P K) := by
  have : CompactSpace ↥(P.subgroupOf K) :=
    isCompact_iff_compactSpace.mp (hP.preimage continuous_subtypeVal).isCompact
  have htoLp_dense : DenseRange (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (TauCeti.haarProb ↥K) ℂ (by norm_num)
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp htoLp_dense v.val ε hε
  refine ⟨averageOverPK P K hP f, ?_⟩
  have hcont : Continuous fun m : ↥(P.subgroupOf K) ↦ f.comp (.mulLeft (m : ↥K)⁻¹) := by
    let F : C(↥(P.subgroupOf K) × ↥K, ℂ) :=
      ⟨fun p ↦ f ((p.1 : ↥K)⁻¹ * p.2),
       f.continuous.comp ((continuous_subtypeVal.comp continuous_fst).inv.mul continuous_snd)⟩
    exact (ContinuousMap.curry F).continuous
  have hL : (invContinuousToLp P K (averageOverPK P K hP f)).val =
      ∫ m : ↥(P.subgroupOf K), TauCeti.leftRegularLp ℂ ↥K (m : ↥K)
        (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f) ∂TauCeti.haarProb ↥(P.subgroupOf K) := by
    change ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (∫ m : ↥(P.subgroupOf K),
      f.comp (.mulLeft (m : ↥K)⁻¹) ∂TauCeti.haarProb ↥(P.subgroupOf K)) = _
    rw [← (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ).integral_comp_comm
      hcont.integrable_of_compactSpace]
    exact integral_congr_ae (.of_forall fun m ↦ (TauCeti.leftRegularLp_toLp f (m : ↥K)).symm)
  have hR : v.val = ∫ m : ↥(P.subgroupOf K), TauCeti.leftRegularLp ℂ ↥K (m : ↥K) v.val
      ∂TauCeti.haarProb ↥(P.subgroupOf K) := by
    have hv : ∀ m : ↥(P.subgroupOf K), TauCeti.leftRegularLp ℂ ↥K (m : ↥K) v.val = v.val :=
      fun m ↦ v.property m
    simp_rw [hv]; simp
  have hint1 : Integrable (fun m : ↥(P.subgroupOf K) ↦ TauCeti.leftRegularLp ℂ ↥K (m : ↥K)
      (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f)) (TauCeti.haarProb ↥(P.subgroupOf K)) :=
    ((TauCeti.continuous_leftRegularLp_apply _).comp
      continuous_subtypeVal).integrable_of_compactSpace
  have hint2 : Integrable (fun m : ↥(P.subgroupOf K) ↦
      TauCeti.leftRegularLp ℂ ↥K (m : ↥K) v.val) (TauCeti.haarProb ↥(P.subgroupOf K)) :=
    ((TauCeti.continuous_leftRegularLp_apply _).comp
      continuous_subtypeVal).integrable_of_compactSpace
  rw [dist_eq_norm]
  change ‖v.val - (invContinuousToLp P K (averageOverPK P K hP f)).val‖ < ε
  rw [norm_sub_rev, hL, hR, ← integral_sub hint1 hint2]
  calc ‖∫ m : ↥(P.subgroupOf K),
        (TauCeti.leftRegularLp ℂ ↥K (m : ↥K) (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f) -
          TauCeti.leftRegularLp ℂ ↥K (m : ↥K) v.val) ∂TauCeti.haarProb ↥(P.subgroupOf K)‖
      ≤ ∫ m : ↥(P.subgroupOf K),
        ‖TauCeti.leftRegularLp ℂ ↥K (m : ↥K) (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f) -
          TauCeti.leftRegularLp ℂ ↥K (m : ↥K) v.val‖ ∂TauCeti.haarProb ↥(P.subgroupOf K) :=
        norm_integral_le_integral_norm _
    _ = ‖ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f - v.val‖ := by
        simp_rw [← map_sub, (TauCeti.isUnitary_leftRegularLp ℂ ↥K).norm_map]
        simp
    _ < ε := by rw [dist_eq_norm, norm_sub_rev] at hf; exact hf

private theorem norm_sq_toLp_haarProb (h : C(↥K, ℂ)) :
    ‖ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ h‖ ^ 2 =
      ∫ k : ↥K, ‖h k‖ ^ 2 ∂TauCeti.haarProb ↥K := by
  have h1 := L2.inner_def (𝕜 := ℂ) (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ h)
    (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ h)
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  have h2 : ∫ k : ↥K, ⟪(ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ h) k,
      (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ h) k⟫_ℂ ∂TauCeti.haarProb ↥K =
      (RCLike.ofReal (∫ k : ↥K, ‖h k‖ ^ 2 ∂TauCeti.haarProb ↥K) : ℂ) := by
    rw [← integral_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb ↥K) (𝕜 := ℂ) h] with k hk
    rw [hk, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact RCLike.ofReal_injective (h1.trans h2)

section ActionHelpers

variable [LocallyCompactSpace ↥P]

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
  have hδ : (modularCharacter q : ℝ) = (modularCharacter p : ℝ) := by
    rw [← P.harishChandraRho_mul K hP q l.property, hql, P.harishChandraRho_mul K hP p k.property]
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
      have hδm : (modularCharacter (⟨(m : ↥K), m.property⟩ : ↥P) : ℝ) = 1 := by
        rw [← P.harishChandraRho_of_mem K hP, P.harishChandraRho_of_mem_K K hP (m : ↥K).property]
      rw [mul_assoc, show ((m : ↥K) : G) = ((⟨(m : ↥K), m.property⟩ : ↥P) : G) from rfl,
        extIndFun_mul_left P K hP hPK f ⟨(m : ↥K), m.property⟩, hδm, Real.sqrt_one,
        Complex.ofReal_one, one_mul]⟩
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
  have heq := P.integral_mul_right_eq_of_modularCharacter_smul K hP hPK (TauCeti.haarProb ↥K)
    hφc hφP g
  have hR : ∀ k : ↥K, ‖extIndFun P K f k‖ ^ 2 = ‖f.val k‖ ^ 2 := fun k ↦ by
    rw [← one_mul (k : G), show (1 : G) = ((1 : ↥P) : G) from rfl, extIndFun_mul P K hP f 1 k]
    simp
  have hsq_eq : ‖invContinuousToLp P K (actContinuous P K hP hPK g f)‖ ^ 2 =
      ‖invContinuousToLp P K f‖ ^ 2 := by
    change ‖ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (actContinuous P K hP hPK g f).val‖ ^ 2 =
      ‖ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f.val‖ ^ 2
    rw [norm_sq_toLp_haarProb, norm_sq_toLp_haarProb]
    exact heq.trans (integral_congr_ae (.of_forall hR))
  nlinarith [norm_nonneg (invContinuousToLp P K (actContinuous P K hP hPK g f)),
    norm_nonneg (invContinuousToLp P K f)]

end ActionHelpers

end CompactPictureHelpers

section SphericalVector

variable (P K : Subgroup G) [CompactSpace ↥K]

/-- The spherical vector `e_K` of `π_min`: the constant function `1` on `K`. -/
def trivialNormalizedInductionSphericalVector : P.trivialNormalizedInductionSpace K :=
  invContinuousToLp P K ⟨ContinuousMap.const ↥K (1 : ℂ), fun _ _ ↦ rfl⟩

/-- `‖e_K‖ = 1`. -/
@[simp]
theorem norm_trivialNormalizedInductionSphericalVector :
    ‖P.trivialNormalizedInductionSphericalVector K‖ = 1 := by
  change ‖ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (ContinuousMap.const ↥K (1 : ℂ))‖ = 1
  have hsq :
      ‖ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (ContinuousMap.const ↥K (1 : ℂ))‖ ^ 2 = 1 := by
    rw [norm_sq_toLp_haarProb]
    simp
  nlinarith [norm_nonneg
    (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (ContinuousMap.const ↥K (1 : ℂ)))]

end SphericalVector

section TrivialInduction

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (P K : Subgroup G) [LocallyCompactSpace ↥P] [CompactSpace ↥K]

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
    exact continuous_induced_rng.mpr
      ((ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ).continuous.comp hcur)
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
  change ⟪ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ oneC.val,
    ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (actContinuous P K hP hPK g oneC).val⟫_ℂ = _
  rw [L2.inner_def (𝕜 := ℂ), P.harishChandraXi_eq_integral K (TauCeti.haarProb ↥K) g,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb ↥K) (𝕜 := ℂ) oneC.val,
    ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb ↥K) (𝕜 := ℂ)
      (actContinuous P K hP hPK g oneC).val] with k hk1 hk2
  rw [hk1, hk2]
  change ⟪(1 : ℂ), extIndFun P K oneC ((k : G) * g)⟫_ℂ = (√(P.harishChandraRho K ((k : G) * g)) : ℂ)
  obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g))
  rw [← h, show p * l = ((⟨p, hp⟩ : ↥P) : G) * (⟨l, hl⟩ : ↥K) from rfl,
    extIndFun_mul P K hP oneC ⟨p, hp⟩ ⟨l, hl⟩, P.harishChandraRho_mul K hP ⟨p, hp⟩ hl]
  simp [oneC]

end TrivialInduction

end Subgroup
