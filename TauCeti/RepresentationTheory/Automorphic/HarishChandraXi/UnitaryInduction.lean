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
import TauCeti.MeasureTheory.Measure.Haar.SubgroupProduct
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Unitary normalized trivial induction and Harish-Chandra's `Ξ` as a matrix coefficient

Let `G` be a unimodular, locally compact, Hausdorff, second countable topological group with a
locally compact subgroup `P` (automatically closed in `G`) and a compact subgroup `K` satisfying
`G = P K`. This file constructs the unitary normalized induction `π_min` of the trivial character
from `P` to `G` in its compact picture on the Hilbert space `L²(K, dk)^{P ∩ K}`
(`Subgroup.trivialNormalizedInductionSpace`, `Subgroup.trivialNormalizedInduction`), where
`dk = TauCeti.haarProb ↥K` is the Haar probability measure on `K`.

On continuous left `(P ∩ K)`-invariant functions `f ∈ C(K, ℂ)^{P ∩ K}`
(`Subgroup.toLp_mem_trivialNormalizedInductionSpace`), the action extends `f` to
`F(p k) = δ_P(p)^{1/2} f(k)` on `G` and right-translates by `g`
(`Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`). Right-translation invariance of
`K`-integrals of `δ_P`-equivariant functions
(`Subgroup.integral_mul_right_eq_of_modularCharacter_smul`)
shows that this action is isometric for the `L²(K, dk)` norm; Haar averaging over the compact
subgroup `P ∩ K` (`TauCeti.haarAverage`) shows that `C(K, ℂ)^{P ∩ K}` is dense in
`L²(K, dk)^{P ∩ K}`, so the action extends uniquely by continuity to a strongly continuous unitary
representation `π_min` of `G`.

The constant function `1` on `K` defines a `K`-fixed unit vector `e_K`
(`Subgroup.trivialNormalizedInductionSphericalVector`,
`Subgroup.coe_trivialNormalizedInductionSphericalVector`), and its diagonal matrix coefficient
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

* `Subgroup.toLp_mem_trivialNormalizedInductionSpace`,
  `Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`: action of `π_min` on continuous
  `(P ∩ K)`-invariant functions on `K`.
* `Subgroup.isUnitary_trivialNormalizedInduction`: `π_min` is unitary.
* `Subgroup.continuous_trivialNormalizedInduction_apply`: `π_min` is strongly continuous.
* `Subgroup.coe_trivialNormalizedInductionSphericalVector`,
  `Subgroup.norm_trivialNormalizedInductionSphericalVector`,
  `Subgroup.trivialNormalizedInduction_apply_sphericalVector_of_mem`: `e_K` is the class of the
  constant function `1` on `K` and is a `K`-fixed unit vector.
* `Subgroup.inner_trivialNormalizedInductionSphericalVector`: `⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)`.

## References

* **[BP15]**: Raphaël Beuzart-Plessis, *A local trace formula for the Gan–Gross–Prasad conjecture
  for unitary groups: the archimedean case*, arXiv:1506.01452v3 (2015); locators use its
  pagination (§1.5).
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

/-- A continuous left `(P ∩ K)`-invariant function on `K` defines an element of
`Subgroup.trivialNormalizedInductionSpace P K`. -/
theorem toLp_mem_trivialNormalizedInductionSpace (P K : Subgroup G) [CompactSpace ↥K]
    (f : C(↥K, ℂ)) (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f ∈ P.trivialNormalizedInductionSpace K := by
  intro m
  rw [ContRepresentation.restrict_apply_apply, Subgroup.coe_subtype, TauCeti.leftRegularLp_toLp]
  congr 1
  ext k
  exact hf m⁻¹ k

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
  toFun f := ⟨ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f.val,
    P.toLp_mem_trivialNormalizedInductionSpace K f.val f.property⟩
  map_add' f₁ f₂ :=
    Subtype.ext (map_add (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ) f₁.val f₂.val)
  map_smul' c f :=
    Subtype.ext (map_smul (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ) c f.val)

@[simp]
private theorem invContinuousToLp_val (f : invContinuousSubmodule P K) :
    (invContinuousToLp P K f : Lp ℂ 2 (TauCeti.haarProb ↥K)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f.val :=
  rfl

private def leftTranslateCurve (f : C(↥K, ℂ)) : C(↥(P.subgroupOf K), C(↥K, ℂ)) :=
  ContinuousMap.curry
    ⟨fun p : ↥(P.subgroupOf K) × ↥K ↦ f ((p.1 : ↥K)⁻¹ * p.2),
     f.continuous.comp ((continuous_subtypeVal.comp continuous_fst).inv.mul continuous_snd)⟩

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
@[simp]
private theorem leftTranslateCurve_apply (f : C(↥K, ℂ)) (m : ↥(P.subgroupOf K)) :
    leftTranslateCurve P K f m = f.comp (.mulLeft (m : ↥K)⁻¹) :=
  rfl

private theorem haarAverage_leftTranslateCurve_mem [IsClosed (P : Set G)] (f : C(↥K, ℂ)) :
    TauCeti.haarAverage ↥(P.subgroupOf K) (𝕜 := ℂ) (leftTranslateCurve P K f) ∈
      invContinuousSubmodule P K := by
  intro m₀ k
  have heval : ∀ x : ↥K,
      (TauCeti.haarAverage ↥(P.subgroupOf K) (𝕜 := ℂ) (leftTranslateCurve P K f)) x =
        TauCeti.haarAverage ↥(P.subgroupOf K) (𝕜 := ℂ)
          ((ContinuousMap.ofClass (ContinuousMap.evalCLM (M := ℂ) ℂ x)).comp
            (leftTranslateCurve P K f)) :=
    fun x ↦ ((ContinuousMap.evalCLM (M := ℂ) ℂ x).haarAverage_comp_comm
      (G := ↥(P.subgroupOf K)) (leftTranslateCurve P K f)).symm
  rw [heval, heval, ← TauCeti.haarAverage_comp_mulLeft ↥(P.subgroupOf K) _ m₀]
  congr 1
  ext m
  simp [mul_inv_rev, mul_assoc]

/-- Averaging a continuous function on `K` over the compact subgroup `P ∩ K`. -/
private def averageOverPK [IsClosed (P : Set G)] (f : C(↥K, ℂ)) : invContinuousSubmodule P K :=
  ⟨TauCeti.haarAverage ↥(P.subgroupOf K) (𝕜 := ℂ) (leftTranslateCurve P K f),
    haarAverage_leftTranslateCurve_mem P K f⟩

private theorem denseRange_invContinuousToLp [IsClosed (P : Set G)] :
    DenseRange (invContinuousToLp P K) := by
  have htoLp_dense : DenseRange (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (TauCeti.haarProb ↥K) ℂ (by norm_num)
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp htoLp_dense v.val ε hε
  refine ⟨averageOverPK P K f, ?_⟩
  have hL : (invContinuousToLp P K (averageOverPK P K f) : Lp ℂ 2 (TauCeti.haarProb ↥K)) =
      ∫ m : ↥(P.subgroupOf K), TauCeti.leftRegularLp ℂ ↥K (m : ↥K)
        (ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f) ∂TauCeti.haarProb ↥(P.subgroupOf K) := by
    rw [invContinuousToLp_val, averageOverPK]
    dsimp only
    rw [← (ContinuousMap.toLp (E := ℂ) 2 (TauCeti.haarProb ↥K) ℂ).haarAverage_comp_comm
        (G := ↥(P.subgroupOf K)) (leftTranslateCurve P K f),
      TauCeti.haarAverage_apply]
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
  rw [dist_eq_norm, ← Submodule.norm_coe, AddSubgroupClass.coe_sub, norm_sub_rev, hL, hR,
    ← integral_sub hint1 hint2]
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
  have h1 := ContinuousMap.inner_toLp (μ := TauCeti.haarProb ↥K) (𝕜 := ℂ) h h
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  have h2 : ∫ k : ↥K, h k * starRingEnd ℂ (h k) ∂TauCeti.haarProb ↥K =
      (RCLike.ofReal (∫ k : ↥K, ‖h k‖ ^ 2 ∂TauCeti.haarProb ↥K) : ℂ) := by
    rw [← integral_ofReal]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.ofReal_eq_complex_ofReal]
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
  refine (P.isQuotientMap_mul K hP hPK).continuous_iff.mpr ?_
  refine ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter))).comp continuous_fst |>.mul
    (f.val.continuous.comp continuous_snd)).congr fun x ↦ (extIndFun_mul P K hP f x.1 x.2).symm

omit [MeasurableSpace G] [BorelSpace G] in
private theorem extIndFun_mul_left (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (f : invContinuousSubmodule P K) (p : ↥P) (x : G) :
    extIndFun P K f ((p : G) * x) = (√(modularCharacter p : ℝ) : ℂ) * extIndFun P K f x := by
  obtain ⟨q, hq, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  let q' : ↥P := ⟨q, hq⟩
  let k' : ↥K := ⟨k, hk⟩
  rw [← mul_assoc, ← Subgroup.coe_mul (x := p) (y := q'),
    extIndFun_mul P K hP f (p * q') k', extIndFun_mul P K hP f q' k',
    map_mul, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul, mul_assoc]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem extIndFun_right_translate_mem (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : invContinuousSubmodule P K) :
    (⟨fun k : ↥K ↦ extIndFun P K f ((k : G) * g),
      (continuous_extIndFun P K hP hPK f).comp (continuous_subtypeVal.mul continuous_const)⟩ :
        C(↥K, ℂ)) ∈ invContinuousSubmodule P K := by
  intro m k
  dsimp only [ContinuousMap.coe_mk, Subgroup.coe_mul]
  let mP : ↥P := ⟨(m : ↥K), m.property⟩
  have hδm : (modularCharacter mP : ℝ) = 1 := by
    rw [← P.harishChandraRho_coe K hP mP, P.harishChandraRho_eq_one_of_mem K hP (m : ↥K).property]
  rw [mul_assoc, extIndFun_mul_left P K hP hPK f mP, hδm, Real.sqrt_one, Complex.ofReal_one,
    one_mul]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem extIndFun_add (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ)
    (f₁ f₂ : invContinuousSubmodule P K) (x : G) :
    extIndFun P K (f₁ + f₂) x = extIndFun P K f₁ x + extIndFun P K f₂ x := by
  obtain ⟨p, hp, l, hl, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  let p' : ↥P := ⟨p, hp⟩
  let l' : ↥K := ⟨l, hl⟩
  rw [extIndFun_mul P K hP (f₁ + f₂) p' l', extIndFun_mul P K hP f₁ p' l',
    extIndFun_mul P K hP f₂ p' l']
  simp [mul_add]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem extIndFun_smul (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ)
    (c : ℂ) (f : invContinuousSubmodule P K) (x : G) :
    extIndFun P K (c • f) x = c * extIndFun P K f x := by
  obtain ⟨p, hp, l, hl, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
  let p' : ↥P := ⟨p, hp⟩
  let l' : ↥K := ⟨l, hl⟩
  rw [extIndFun_mul P K hP (c • f) p' l', extIndFun_mul P K hP f p' l']
  simp [mul_left_comm]

/-- The right-translation action on `C(K, ℂ)^{P ∩ K}`. -/
private def actContinuous (hP : IsClosed (P : Set G)) (hPK : (P : Set G) * (K : Set G) = univ)
    (g : G) : invContinuousSubmodule P K →ₗ[ℂ] invContinuousSubmodule P K where
  toFun f := ⟨⟨fun k ↦ extIndFun P K f ((k : G) * g),
    (continuous_extIndFun P K hP hPK f).comp (continuous_subtypeVal.mul continuous_const)⟩,
    extIndFun_right_translate_mem P K hP hPK g f⟩
  map_add' f₁ f₂ := Subtype.ext <| ContinuousMap.ext fun _ ↦ extIndFun_add P K hP hPK f₁ f₂ _
  map_smul' c f := Subtype.ext <| ContinuousMap.ext fun _ ↦ extIndFun_smul P K hP hPK c f _

omit [MeasurableSpace G] [BorelSpace G] in
@[simp]
private theorem actContinuous_apply (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : invContinuousSubmodule P K) (k : ↥K) :
    (actContinuous P K hP hPK g f).val k = extIndFun P K f ((k : G) * g) :=
  rfl

omit [MeasurableSpace G] [BorelSpace G] in
private theorem actContinuous_one (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (f : invContinuousSubmodule P K) :
    actContinuous P K hP hPK 1 f = f := by
  ext k
  rw [actContinuous_apply, mul_one, ← one_mul (k : G), ← Subgroup.coe_one (H := P),
    extIndFun_mul P K hP f 1 k]
  simp

omit [MeasurableSpace G] [BorelSpace G] in
private theorem actContinuous_mul (hP : IsClosed (P : Set G))
    (hPK : (P : Set G) * (K : Set G) = univ) (g₁ g₂ : G) (f : invContinuousSubmodule P K) :
    actContinuous P K hP hPK (g₁ * g₂) f =
      actContinuous P K hP hPK g₁ (actContinuous P K hP hPK g₂ f) := by
  ext k
  obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g₁))
  let p' : ↥P := ⟨p, hp⟩
  let l' : ↥K := ⟨l, hl⟩
  rw [actContinuous_apply, actContinuous_apply, ← mul_assoc, ← h,
    extIndFun_mul P K hP _ p' l', mul_assoc, extIndFun_mul_left P K hP hPK f p',
    actContinuous_apply]

private theorem norm_invContinuousToLp_actContinuous [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : invContinuousSubmodule P K) :
    ‖invContinuousToLp P K (actContinuous P K P.isClosed_of_weaklyLocallyCompactSpace hPK g f)‖ =
      ‖invContinuousToLp P K f‖ := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  have hφc : Continuous fun x : G ↦ ‖extIndFun P K f x‖ ^ 2 :=
    (continuous_extIndFun P K hP hPK f).norm.pow 2
  have hφP : ∀ (p : ↥P) (x : G),
      ‖extIndFun P K f ((p : G) * x)‖ ^ 2 = (modularCharacter p : ℝ) • ‖extIndFun P K f x‖ ^ 2 :=
    fun p x ↦ by
      rw [extIndFun_mul_left P K hP hPK f p x, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _), smul_eq_mul]
  have heq := P.integral_mul_right_eq_of_modularCharacter_smul hG K hPK (TauCeti.haarProb ↥K)
    hφc hφP g
  have hR : ∀ k : ↥K, ‖extIndFun P K f k‖ ^ 2 = ‖f.val k‖ ^ 2 := fun k ↦ by
    rw [← one_mul (k : G), ← Subgroup.coe_one (H := P), extIndFun_mul P K hP f 1 k]
    simp
  have hsq_eq : ‖invContinuousToLp P K (actContinuous P K hP hPK g f)‖ ^ 2 =
      ‖invContinuousToLp P K f‖ ^ 2 := by
    rw [← Submodule.norm_coe, ← Submodule.norm_coe, invContinuousToLp_val, invContinuousToLp_val,
      norm_sq_toLp_haarProb, norm_sq_toLp_haarProb]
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

/-- The underlying `L²(K, dk)` vector of `e_K` is the class of the constant function `1`. -/
@[simp]
theorem coe_trivialNormalizedInductionSphericalVector :
    (P.trivialNormalizedInductionSphericalVector K : Lp ℂ 2 (TauCeti.haarProb ↥K)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (ContinuousMap.const ↥K (1 : ℂ)) := by
  rw [trivialNormalizedInductionSphericalVector, invContinuousToLp_val]

/-- `‖e_K‖ = 1`. -/
theorem norm_trivialNormalizedInductionSphericalVector :
    ‖P.trivialNormalizedInductionSphericalVector K‖ = 1 := by
  rw [← Submodule.norm_coe, coe_trivialNormalizedInductionSphericalVector]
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

private def trivialNormalizedInductionOp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    P.trivialNormalizedInductionSpace K →L[ℂ] P.trivialNormalizedInductionSpace K :=
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  (((invContinuousToLp P K).comp
      (actContinuous P K P.isClosed_of_weaklyLocallyCompactSpace hPK g)).extendOfIsometry
    (denseRange_invContinuousToLp P K)
    (norm_invContinuousToLp_actContinuous P K hG hPK g)).toContinuousLinearMap

private theorem trivialNormalizedInductionOp_apply_invContinuousToLp
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ) (g : G)
    (f : invContinuousSubmodule P K) :
    trivialNormalizedInductionOp P K hG hPK g (invContinuousToLp P K f) =
      invContinuousToLp P K
        (actContinuous P K P.isClosed_of_weaklyLocallyCompactSpace hPK g f) := by
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  exact LinearMap.extendOfIsometry_eq _ (denseRange_invContinuousToLp P K)
    (norm_invContinuousToLp_actContinuous P K hG hPK g) f

private theorem trivialNormalizedInductionOp_one (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    trivialNormalizedInductionOp P K hG hPK 1 = 1 := by
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  refine ContinuousLinearMap.ext <| congrFun <|
    (denseRange_invContinuousToLp P K).equalizer (by fun_prop) continuous_id <| funext fun f ↦ ?_
  dsimp only [Function.comp_apply]
  rw [one_apply_eq_self, trivialNormalizedInductionOp_apply_invContinuousToLp, actContinuous_one]

private theorem trivialNormalizedInductionOp_mul (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g₁ g₂ : G) :
    trivialNormalizedInductionOp P K hG hPK (g₁ * g₂) =
      trivialNormalizedInductionOp P K hG hPK g₁ * trivialNormalizedInductionOp P K hG hPK g₂ := by
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  refine ContinuousLinearMap.ext <| congrFun <|
    (denseRange_invContinuousToLp P K).equalizer (by fun_prop) (by fun_prop) <| funext fun f ↦ ?_
  dsimp only [Function.comp_apply]
  rw [mul_apply_eq_comp, trivialNormalizedInductionOp_apply_invContinuousToLp,
    trivialNormalizedInductionOp_apply_invContinuousToLp,
    trivialNormalizedInductionOp_apply_invContinuousToLp, actContinuous_mul]

/-- **The unitary normalized induction `π_min` of the trivial character from `P` to `G`**, realized
in the compact picture on `L²(K, dk)^{P ∩ K}` (`Subgroup.trivialNormalizedInductionSpace`). On a
continuous left `(P ∩ K)`-invariant function `f` on `K`, `(π_min(g) f)(k) = δ_P(p)^{1/2} f(l)`
whenever `k * g = p * l` (`Subgroup.coeFn_trivialNormalizedInduction_apply_toLp`). -/
def trivialNormalizedInduction (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    ContRepresentation ℂ G (P.trivialNormalizedInductionSpace K) where
  toMonoidHom :=
    { toFun := trivialNormalizedInductionOp P K hG hPK
      map_one' := trivialNormalizedInductionOp_one P K hG hPK
      map_mul' := trivialNormalizedInductionOp_mul P K hG hPK }

/-- On a continuous left `(P ∩ K)`-invariant function `f` on `K`, `π_min(g)` acts a.e. by
`(π_min(g) f)(k) = δ_P(p)^{1/2} f(l)` whenever `k * g = p * l` with `p ∈ P` and `l ∈ K`. -/
theorem coeFn_trivialNormalizedInduction_apply_toLp (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) (f : C(↥K, ℂ))
    (hf : ∀ (m : P.subgroupOf K) (k : ↥K), f ((m : ↥K) * k) = f k) :
    ∀ᵐ (k : ↥K) ∂TauCeti.haarProb ↥K, ∀ (p : ↥P) (l : ↥K), (k : G) * g = (p : G) * l →
      ((P.trivialNormalizedInduction K hG hPK g
          ⟨ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f,
            P.toLp_mem_trivialNormalizedInductionSpace K f hf⟩ :
          Lp ℂ 2 (TauCeti.haarProb ↥K)) k) =
        (√(modularCharacter p : ℝ) : ℂ) * f l := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  let f' : invContinuousSubmodule P K := ⟨f, hf⟩
  have happ : P.trivialNormalizedInduction K hG hPK g (invContinuousToLp P K f') =
      invContinuousToLp P K (actContinuous P K hP hPK g f') :=
    trivialNormalizedInductionOp_apply_invContinuousToLp P K hG hPK g f'
  have hcoe : (P.trivialNormalizedInduction K hG hPK g
      ⟨ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ f,
        P.toLp_mem_trivialNormalizedInductionSpace K f hf⟩ : Lp ℂ 2 (TauCeti.haarProb ↥K)) =
      ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ (actContinuous P K hP hPK g f').val :=
    congrArg Subtype.val happ
  rw [hcoe]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb ↥K) (𝕜 := ℂ)
    (actContinuous P K hP hPK g f').val] with k hk p l hkl
  rw [hk, actContinuous_apply, hkl, extIndFun_mul P K hP f' p l]

/-- `π_min` is unitary. -/
theorem isUnitary_trivialNormalizedInduction (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) :
    (P.trivialNormalizedInduction K hG hPK).IsUnitary :=
  have : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦
    (((invContinuousToLp P K).comp
        (actContinuous P K P.isClosed_of_weaklyLocallyCompactSpace hPK g)).extendOfIsometry
      (denseRange_invContinuousToLp P K)
      (norm_invContinuousToLp_actContinuous P K hG hPK g)).norm_map v

/-- `π_min` is strongly continuous: every orbit `g ↦ π_min(g) v` is continuous. -/
@[fun_prop]
theorem continuous_trivialNormalizedInduction_apply (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (v : P.trivialNormalizedInductionSpace K) :
    Continuous fun g : G ↦ P.trivialNormalizedInduction K hG hPK g v := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  refine (P.trivialNormalizedInduction K hG hPK).continuous_apply_of_dense
    (denseRange_invContinuousToLp P K) ?_ v
  rintro _ ⟨f, rfl⟩
  have heq : (fun g : G ↦ P.trivialNormalizedInduction K hG hPK g (invContinuousToLp P K f)) =
      fun g ↦ invContinuousToLp P K (actContinuous P K hP hPK g f) :=
    funext fun g ↦ trivialNormalizedInductionOp_apply_invContinuousToLp P K hG hPK g f
  rw [heq]
  let F : C(G × ↥K, ℂ) :=
    ⟨fun p ↦ extIndFun P K f ((p.2 : G) * p.1),
     (continuous_extIndFun P K hP hPK f).comp
       ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)⟩
  exact continuous_induced_rng.mpr
    ((ContinuousMap.toLp 2 (TauCeti.haarProb ↥K) ℂ).continuous.comp
      (ContinuousMap.curry F).continuous)

/-- `e_K` is fixed by `K`. -/
theorem trivialNormalizedInduction_apply_sphericalVector_of_mem
    (hG : (modularCharacter : G →* ℝ≥0) = 1) (hPK : (P : Set G) * (K : Set G) = univ)
    {k : G} (hk : k ∈ K) :
    P.trivialNormalizedInduction K hG hPK k (P.trivialNormalizedInductionSphericalVector K) =
      P.trivialNormalizedInductionSphericalVector K := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  rw [trivialNormalizedInductionSphericalVector]
  refine (trivialNormalizedInductionOp_apply_invContinuousToLp P K hG hPK k _).trans ?_
  congr 1
  ext l
  rw [actContinuous_apply, ← one_mul ((l : G) * k), ← Subgroup.coe_one (H := P),
    ← Subgroup.coe_mul (x := l) (y := ⟨k, hk⟩), extIndFun_mul P K hP]
  simp

/-- **Harish-Chandra's `Ξ` function as a matrix coefficient** (`[BP15]`, §1.5):
`⟪e_K, π_min(g) e_K⟫_ℂ = Ξ(g)` for all `g ∈ G`. -/
theorem inner_trivialNormalizedInductionSphericalVector (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hPK : (P : Set G) * (K : Set G) = univ) (g : G) :
    ⟪P.trivialNormalizedInductionSphericalVector K,
      P.trivialNormalizedInduction K hG hPK g
        (P.trivialNormalizedInductionSphericalVector K)⟫_ℂ =
      (P.harishChandraXi K g : ℂ) := by
  have hP : IsClosed (P : Set G) := P.isClosed_of_weaklyLocallyCompactSpace
  let oneC : invContinuousSubmodule P K := ⟨ContinuousMap.const ↥K (1 : ℂ), fun _ _ ↦ rfl⟩
  have happ : P.trivialNormalizedInduction K hG hPK g
      (P.trivialNormalizedInductionSphericalVector K) =
      invContinuousToLp P K (actContinuous P K hP hPK g oneC) :=
    trivialNormalizedInductionOp_apply_invContinuousToLp P K hG hPK g oneC
  rw [happ, Submodule.coe_inner, coe_trivialNormalizedInductionSphericalVector,
    invContinuousToLp_val, ContinuousMap.inner_toLp, P.harishChandraXi_def K g,
    ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  obtain ⟨p, hp, l, hl, h⟩ := Set.mem_mul.mp (hPK ▸ mem_univ ((k : G) * g))
  let p' : ↥P := ⟨p, hp⟩
  let l' : ↥K := ⟨l, hl⟩
  dsimp only
  rw [actContinuous_apply, ← h, extIndFun_mul P K hP oneC p' l',
    P.harishChandraRho_mul K hP p' hl]
  simp [oneC]

end TrivialInduction

end Subgroup
