module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn, "Projections in an order
   unit space and orthogonality", arXiv:2410.07623, https://arxiv.org/abs/2410.07623. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2410_07623.AdjunctionProjections

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2410.07623`)

This module provides concrete intended-domain non-vacuity witnesses for the typeclasses and
theorem hypotheses in `Papers.arxiv_2410_07623` on $\mathbb{R}$,
`selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`,
`WithLp ∞ (ℝ × ℝ)`, and `OrderUnitSpace.AdjunctionSpace ℝ`.

## Main declarations

- `Papers.arxiv_2410_07623.witness_real_orderUnitSpace`,
  `Papers.arxiv_2410_07623.witness_real_absoluteOrderUnitSpace`: non-vacuity of
  `IsOrderUnitSpace`, `IsAbsoluteOrderUnitSpace`, and `StrictConvexSpace` on `ℝ`.
- `Papers.arxiv_2410_07623.witness_cstar_selfAdjoint_orderUnitSpace`,
  `Papers.arxiv_2410_07623.witness_cstar_selfAdjoint_absoluteOrderUnitSpace`,
  `Papers.arxiv_2410_07623.witness_cstar_selfAdjoint_orderProjection`: non-vacuity of
  `IsOrderUnitSpace`, `IsAbsoluteOrderUnitSpace`, and nontrivial `IsOrderProjection` on the
  self-adjoint part of the unital $\mathrm{C}^*$-algebra of bounded operators on $\mathbb{C}^2$.
- `Papers.arxiv_2410_07623.witness_prodLp_orderProjection`: nontrivial order projection
  `(1, 0)` in `WithLp ∞ (ℝ × ℝ)`.
- `Papers.arxiv_2410_07623.witness_adjunctionSpace_orderUnitSpace`,
  `Papers.arxiv_2410_07623.witness_adjunctionSpace_orderProjection`,
  `Papers.arxiv_2410_07623.witness_intended_domain_joint`: non-vacuity of
  `IsOrderUnitSpace`, `unitOrderSphere`, `IsOrderProjection`, and joint theorem hypotheses on
  `AdjunctionSpace ℝ` and `selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`.

## Source correspondence

- Non-vacuity verification for `OUP-ortho.tex` (`arXiv:2410.07623`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology PaperLib.OrderUnitSpace
open scoped CStarAlgebra ENNReal NNReal PaperLib.OrderUnitSpace

namespace Papers.arxiv_2410_07623

/-- Pointwise partial order lifted to `WithLp p V`. -/
local instance instPartialOrderWithLpWitness {p : ℝ≥0∞} {V : Type*} [PartialOrder V] :
    PartialOrder (WithLp p V) :=
  PartialOrder.lift WithLp.ofLp (WithLp.ofLp_injective p)

@[local simp]
private theorem withLp_le_iff {p : ℝ≥0∞} {V : Type*} [PartialOrder V] (x y : WithLp p V) :
    x ≤ y ↔ x.ofLp ≤ y.ofLp := Iff.rfl

/-- Translation-invariant ordered additive monoid structure on `WithLp p V`. -/
local instance instIsOrderedAddMonoidWithLpWitness {p : ℝ≥0∞} {V : Type*} [AddCommGroup V]
    [PartialOrder V] [IsOrderedAddMonoid V] : IsOrderedAddMonoid (WithLp p V) where
  add_le_add_left a b h c := _root_.add_le_add_left (show a.ofLp ≤ b.ofLp from h) c.ofLp

/-- Positive scalar monotonicity on `WithLp p V`. -/
local instance instPosSMulMonoWithLpWitness {p : ℝ≥0∞} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [PartialOrder V] [PosSMulMono ℝ V] : PosSMulMono ℝ (WithLp p V) where
  smul_le_smul_of_nonneg_left _ hr x _ hxy :=
    smul_le_smul_of_nonneg_left (b₁ := x.ofLp) hxy hr

/-- Ordered real module structure on `WithLp p V`. -/
local instance instIsOrderedModuleWithLpWitness {p : ℝ≥0∞} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] :
    IsOrderedModule ℝ (WithLp p V) where
  toPosSMulMono := instPosSMulMonoWithLpWitness
  toSMulPosMono := PosSMulMono.toSMulPosMono

/-- Pointwise ordered additive monoid structure on `A × B`. -/
local instance instIsOrderedAddMonoidProdWitness {A B : Type*} [AddCommMonoid A]
    [PartialOrder A] [IsOrderedAddMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] : IsOrderedAddMonoid (A × B) where
  add_le_add_left _ _ h c := ⟨_root_.add_le_add_left h.1 c.1, _root_.add_le_add_left h.2 c.2⟩

/-- Positive scalar monotonicity on `A × B`. -/
local instance instPosSMulMonoProdWitness {A B : Type*} [AddCommMonoid A] [Module ℝ A]
    [PartialOrder A] [PosSMulMono ℝ A] [AddCommMonoid B] [Module ℝ B] [PartialOrder B]
    [PosSMulMono ℝ B] : PosSMulMono ℝ (A × B) where
  smul_le_smul_of_nonneg_left _ hr _ _ hxy :=
    ⟨smul_le_smul_of_nonneg_left hxy.1 hr, smul_le_smul_of_nonneg_left hxy.2 hr⟩

/-- Ordered real module structure on `A × B`. -/
local instance instIsOrderedModuleProdWitness {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [PartialOrder A] [IsOrderedAddMonoid A] [IsOrderedModule ℝ A] [AddCommGroup B] [Module ℝ B]
    [PartialOrder B] [IsOrderedAddMonoid B] [IsOrderedModule ℝ B] :
    IsOrderedModule ℝ (A × B) where
  toPosSMulMono := instPosSMulMonoProdWitness
  toSMulPosMono := PosSMulMono.toSMulPosMono

/-- Order-unit space structure on `WithLp ∞ (A × B)` induced by `(eA, eB)`. -/
local instance instIsOrderUnitSpaceWithLpProdWitness {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [PartialOrder A] [IsOrderedAddMonoid A] [IsOrderedModule ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [PartialOrder B] [IsOrderedAddMonoid B]
    [IsOrderedModule ℝ B] {eA : A} {eB : B} [IsOrderUnitSpace A eA] [IsOrderUnitSpace B eB] :
    IsOrderUnitSpace (WithLp ∞ (A × B)) (WithLp.toLp ∞ (eA, eB)) where
  unit_nonneg := ⟨IsOrderUnitSpace.unit_nonneg (e := eA), IsOrderUnitSpace.unit_nonneg (e := eB)⟩
  norm_le_iff v {r} hr := by
    rw [WithLp.prod_norm_eq_sup, sup_le_iff,
      IsOrderUnitSpace.norm_le_iff (e := eA) v.fst hr,
      IsOrderUnitSpace.norm_le_iff (e := eB) v.snd hr,
      withLp_le_iff, withLp_le_iff]
    simp only [Prod.le_def, WithLp.ofLp_neg, WithLp.ofLp_smul,
      Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd]
    tauto

/-- Non-vacuity witness: `(ℝ, 1)` is an order-unit space, an absolute order-unit space, and a
strictly convex real normed space. -/
theorem witness_real_orderUnitSpace :
    IsOrderUnitSpace ℝ (1 : ℝ) ∧
      Nonempty (IsAbsoluteOrderUnitSpace ℝ (1 : ℝ)) ∧
      StrictConvexSpace ℝ ℝ :=
  ⟨inferInstance, ⟨inferInstance⟩, inferInstance⟩

/-- Non-vacuity witness: canonical `IsAbsoluteOrderUnitSpace ℝ 1` instance. -/
@[instance_reducible]
def witness_real_absoluteOrderUnitSpace : IsAbsoluteOrderUnitSpace ℝ (1 : ℝ) :=
  inferInstance

/-- Non-vacuity witness: the self-adjoint part of the unital C⋆-algebra of bounded linear
operators on `EuclideanSpace ℂ (Fin 2)` with unit `1` is an order-unit space and an absolute
order-unit space. -/
theorem witness_cstar_selfAdjoint_orderUnitSpace :
    IsOrderUnitSpace
      (selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 1 ∧
    Nonempty (IsAbsoluteOrderUnitSpace
      (selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 1) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- Non-vacuity witness: canonical `IsAbsoluteOrderUnitSpace` instance on
`selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`. -/
@[instance_reducible]
def witness_cstar_selfAdjoint_absoluteOrderUnitSpace :
    IsAbsoluteOrderUnitSpace
      (selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 1 :=
  inferInstance

private lemma cstar_hasOrderUnitProperty_of_idempotent {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : selfAdjoint A} (hp0 : (0 : A) ≤ p) (hpp : (p : A) * (p : A) = p) :
    HasOrderUnitProperty (selfAdjoint A) p := by
  refine ⟨hp0, fun v r hlo hhi ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · have hrp : r • (p : A) ≤ 0 := smul_nonpos_of_nonpos_of_nonneg hr hp0
    have hv0 : (v : A) = 0 := le_antisymm ((Subtype.coe_le_coe.mpr hhi).trans hrp)
      ((neg_nonneg.mpr hrp).trans (Subtype.coe_le_coe.mpr hlo))
    have hveq : v = 0 := Subtype.ext hv0
    rw [hveq, norm_zero, zero_smul, neg_zero]
    exact ⟨le_rfl, le_rfl⟩
  · set q : A := 1 - (p : A)
    have h1sa : IsSelfAdjoint (1 : A) := by simp [IsSelfAdjoint]
    have hq_sa : IsSelfAdjoint q := h1sa.sub p.2
    have hqp : q * (p : A) = 0 := by dsimp only [q]; rw [sub_mul, one_mul, hpp, sub_self]
    have hpq : (p : A) * q = 0 := by dsimp only [q]; rw [mul_sub, mul_one, hpp, sub_self]
    set a : A := (v : A) + r • (p : A)
    have ha0 : 0 ≤ a := by
      have h1 : -(r • (p : A)) ≤ (v : A) := Subtype.coe_le_coe.mpr hlo
      rwa [← sub_nonneg, sub_neg_eq_add] at h1
    have ha_le : a ≤ (2 * r) • (p : A) := by
      have h1 : (v : A) ≤ r • (p : A) := Subtype.coe_le_coe.mpr hhi
      calc a = (v : A) + r • (p : A) := rfl
        _ ≤ r • (p : A) + r • (p : A) := add_le_add h1 le_rfl
        _ = (2 * r) • (p : A) := by rw [← add_smul, two_mul]
    have hqaq : q * a * q = 0 := by
      have h0 : 0 ≤ q * a * q := hq_sa.conjugate_nonneg ha0
      have hle : q * a * q ≤ 0 := (hq_sa.conjugate_le_conjugate ha_le).trans_eq (by
        rw [mul_smul_comm, smul_mul_assoc, hqp, zero_mul, smul_zero])
      exact le_antisymm hle h0
    obtain ⟨s, hs_def⟩ : ∃ s : A, s = CFC.sqrt a := ⟨_, rfl⟩
    have hs_sa : IsSelfAdjoint s := hs_def ▸ (CFC.sqrt_nonneg a).isSelfAdjoint
    have hss : s * s = a := hs_def ▸ CFC.sqrt_mul_sqrt_self a ha0
    have hsq : s * q = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp (by
      rw [← CStarRing.norm_star_mul_self,
        show star (s * q) * (s * q) = q * (s * s) * q from by
          simp only [star_mul, hq_sa.star_eq, hs_sa.star_eq, mul_assoc],
        hss, hqaq, norm_zero]))
    have haq : a * q = 0 := by rw [← hss, mul_assoc, hsq, mul_zero]
    have hvq : (v : A) * q = 0 := by
      have hsub : (a - r • (p : A)) * q = 0 := by
        rw [sub_mul, haq, smul_mul_assoc, hpq, smul_zero, sub_zero]
      simpa only [a, add_sub_cancel_right] using hsub
    have hvp : (v : A) = (v : A) * (p : A) := by
      dsimp only [q] at hvq
      rw [mul_sub, mul_one, sub_eq_zero] at hvq
      exact hvq
    have hpv : (v : A) = (p : A) * (v : A) := by
      have hstar := congrArg star hvp
      simpa only [star_mul, v.2.star_eq, p.2.star_eq] using hstar
    have hpvp : (p : A) * (v : A) * (p : A) = (v : A) := by rw [← hpv, ← hvp]
    have h1 : -(‖v‖ • (1 : A)) ≤ (v : A) :=
      Subtype.coe_le_coe.mpr (neg_norm_smul_unit_le (e := (1 : selfAdjoint A)) v)
    have h2 : (v : A) ≤ ‖v‖ • (1 : A) :=
      Subtype.coe_le_coe.mpr (le_norm_smul_unit (e := (1 : selfAdjoint A)) v)
    have hconj1 := p.2.conjugate_le_conjugate h1
    have hconj2 := p.2.conjugate_le_conjugate h2
    have hunit_conj : (p : A) * (‖v‖ • (1 : A)) * (p : A) = ‖v‖ • (p : A) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hpp]
    have hneg_unit_conj : (p : A) * (-(‖v‖ • (1 : A))) * (p : A) = -(‖v‖ • (p : A)) := by
      rw [mul_neg, neg_mul, hunit_conj]
    rw [hneg_unit_conj, hpvp] at hconj1
    rw [hunit_conj, hpvp] at hconj2
    exact ⟨Subtype.coe_le_coe.mpr hconj1, Subtype.coe_le_coe.mpr hconj2⟩

private def coordZeroProjCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [PiLp.add_apply]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply] }
    1
    (fun x ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      change √(∑ i : Fin 2, ‖if i = 0 then x 0 else 0‖ ^ 2) ≤ √(∑ i : Fin 2, ‖x i‖ ^ 2)
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [↓reduceIte, one_ne_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _))

@[simp]
private lemma coordZeroProjCLM_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    coordZeroProjCLM x i = if i = 0 then x 0 else 0 := rfl

private lemma coordZeroProjCLM_isSelfAdjoint : IsSelfAdjoint coordZeroProjCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]

private lemma coordZeroProjCLM_idem : coordZeroProjCLM * coordZeroProjCLM = coordZeroProjCLM := by
  ext x i
  fin_cases i <;> simp

/-- Non-vacuity witness: the coordinate projection onto the first coordinate in
`selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))` is a nontrivial order
projection relative to `1`. -/
theorem witness_cstar_selfAdjoint_orderProjection :
    ∃ p : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      p ≠ 0 ∧ p ≠ 1 ∧ IsOrderProjection _ 1 p := by
  let p : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ⟨coordZeroProjCLM, coordZeroProjCLM_isSelfAdjoint⟩
  have hp_nonneg : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ p := by
    change (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ coordZeroProjCLM
    have hmul : star coordZeroProjCLM * coordZeroProjCLM = coordZeroProjCLM := by
      rw [coordZeroProjCLM_isSelfAdjoint.star_eq, coordZeroProjCLM_idem]
    exact hmul ▸ star_mul_self_nonneg coordZeroProjCLM
  have h1p_idem : (1 - (p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) *
      (1 - (p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      1 - (p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    change (1 - coordZeroProjCLM) * (1 - coordZeroProjCLM) = 1 - coordZeroProjCLM
    rw [mul_sub, mul_one, sub_mul, one_mul, coordZeroProjCLM_idem]
    abel
  have h1p_nonneg : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
      ((1 - p : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    change (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ 1 - coordZeroProjCLM
    have hmul : star (1 - coordZeroProjCLM) * (1 - coordZeroProjCLM) = 1 - coordZeroProjCLM := by
      have h1sa : IsSelfAdjoint (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        simp [IsSelfAdjoint]
      rw [(h1sa.sub coordZeroProjCLM_isSelfAdjoint).star_eq]
      exact h1p_idem
    exact hmul ▸ star_mul_self_nonneg (1 - coordZeroProjCLM)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro hp0
    have h0 := congrArg (fun T : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) ↦ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) (WithLp.toLp 2 ![1, 0]) 0) hp0
    simp [p] at h0
  · intro hp1
    have h1 := congrArg (fun T : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) ↦ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) (WithLp.toLp 2 ![0, 1]) 1) hp1
    simp [p] at h1
  · rw [isOrderProjection_def]
    exact ⟨cstar_hasOrderUnitProperty_of_idempotent hp_nonneg coordZeroProjCLM_idem,
      cstar_hasOrderUnitProperty_of_idempotent h1p_nonneg h1p_idem⟩

private lemma prodLp_fst_hasOrderUnitProperty {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [PartialOrder A] [IsOrderedAddMonoid A] [IsOrderedModule ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [PartialOrder B]
    {eA : A} [IsOrderUnitSpace A eA] :
    HasOrderUnitProperty (WithLp ∞ (A × B)) (WithLp.toLp ∞ (eA, (0 : B))) := by
  refine ⟨⟨IsOrderUnitSpace.unit_nonneg (e := eA), le_rfl⟩, fun v r hlo hhi ↦ ?_⟩
  rw [withLp_le_iff, Prod.le_def] at hlo hhi
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero] at hlo hhi
  have hvsnd : v.snd = 0 := le_antisymm hhi.2 hlo.2
  have hvsnd' : v.ofLp.2 = 0 := hvsnd
  have hvnorm : ‖v‖ = ‖v.fst‖ := by
    rw [WithLp.prod_norm_eq_sup, hvsnd, norm_zero, sup_eq_left.mpr (norm_nonneg v.fst)]
  rw [withLp_le_iff, withLp_le_iff, Prod.le_def, Prod.le_def]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero, hvnorm]
  rw [hvsnd']
  exact ⟨⟨neg_norm_smul_unit_le (e := eA) v.fst, le_rfl⟩,
    ⟨le_norm_smul_unit (e := eA) v.fst, le_rfl⟩⟩

private lemma prodLp_snd_hasOrderUnitProperty {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [PartialOrder A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [PartialOrder B] [IsOrderedAddMonoid B]
    [IsOrderedModule ℝ B] {eB : B} [IsOrderUnitSpace B eB] :
    HasOrderUnitProperty (WithLp ∞ (A × B)) (WithLp.toLp ∞ ((0 : A), eB)) := by
  refine ⟨⟨le_rfl, IsOrderUnitSpace.unit_nonneg (e := eB)⟩, fun v r hlo hhi ↦ ?_⟩
  rw [withLp_le_iff, Prod.le_def] at hlo hhi
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero] at hlo hhi
  have hvfst : v.fst = 0 := le_antisymm hhi.1 hlo.1
  have hvfst' : v.ofLp.1 = 0 := hvfst
  have hvnorm : ‖v‖ = ‖v.snd‖ := by
    rw [WithLp.prod_norm_eq_sup, hvfst, norm_zero, sup_eq_right.mpr (norm_nonneg v.snd)]
  rw [withLp_le_iff, withLp_le_iff, Prod.le_def, Prod.le_def]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero, hvnorm]
  rw [hvfst']
  exact ⟨⟨le_rfl, neg_norm_smul_unit_le (e := eB) v.snd⟩,
    ⟨le_rfl, le_norm_smul_unit (e := eB) v.snd⟩⟩

/-- Non-vacuity witness: `WithLp.toLp ∞ (1, 0)` is a nontrivial order projection in
`WithLp ∞ (ℝ × ℝ)` relative to `WithLp.toLp ∞ (1, 1)`. -/
theorem witness_prodLp_orderProjection :
    let e : WithLp ∞ (ℝ × ℝ) := WithLp.toLp ∞ (1, 1)
    let u : WithLp ∞ (ℝ × ℝ) := WithLp.toLp ∞ (1, 0)
    u ≠ 0 ∧ u ≠ e ∧ IsOrderProjection (WithLp ∞ (ℝ × ℝ)) e u := by
  intro e u
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p : WithLp ∞ (ℝ × ℝ) ↦ p.fst) h
    simp [u] at h1
  · intro h
    have h1 := congrArg (fun p : WithLp ∞ (ℝ × ℝ) ↦ p.snd) h
    simp [u, e] at h1
  · rw [isOrderProjection_def,
      show e - u = WithLp.toLp ∞ ((0 : ℝ), (1 : ℝ)) from
        WithLp.ofLp_injective ∞ (by ext <;> simp [e, u])]
    exact ⟨prodLp_fst_hasOrderUnitProperty (A := ℝ) (B := ℝ),
      prodLp_snd_hasOrderUnitProperty (A := ℝ) (B := ℝ)⟩

/-- Non-vacuity witness: `(AdjunctionSpace ℝ, AdjunctionSpace.unit)` is an order-unit space. -/
theorem witness_adjunctionSpace_orderUnitSpace :
    IsOrderUnitSpace (AdjunctionSpace ℝ) AdjunctionSpace.unit :=
  inferInstance

/-- Non-vacuity witness: `⟨2⁻¹, 2⁻¹⟩` is a nontrivial order projection in `AdjunctionSpace ℝ`
relative to `AdjunctionSpace.unit` and lies on `unitOrderSphere`. -/
theorem witness_adjunctionSpace_orderProjection :
    let u : AdjunctionSpace ℝ := ⟨2⁻¹, 2⁻¹⟩
    u ≠ 0 ∧ u ≠ AdjunctionSpace.unit ∧
      u ∈ unitOrderSphere (AdjunctionSpace ℝ) AdjunctionSpace.unit ∧
      IsOrderProjection (AdjunctionSpace ℝ) AdjunctionSpace.unit u := by
  intro u
  have hx : ‖(2⁻¹ : ℝ)‖ = 2⁻¹ := by norm_num
  have hproj : IsOrderProjection (AdjunctionSpace ℝ) AdjunctionSpace.unit u :=
    (remark_strict_order_projection (X := ℝ)).mpr inferInstance 2⁻¹ hx
  refine ⟨?_, ?_, ?_, hproj⟩
  · intro h
    have h1 := congrArg AdjunctionSpace.fst h
    norm_num [u] at h1
  · intro h
    have h1 := congrArg AdjunctionSpace.fst h
    norm_num [u] at h1
  · rw [mem_adjunctionSpace_unitOrderSphere_iff]
    exact ⟨rfl, hx⟩

/-- Joint intended-domain non-vacuity witness: `selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ]
EuclideanSpace ℂ (Fin 2))` admits a nontrivial order projection `p` in `unitOrderSphere` satisfying
`p ⊥∞ᵉ (1 - p)`, and `AdjunctionSpace ℝ` is complete and admits nontrivial order projections. -/
theorem witness_intended_domain_joint :
    (∃ p : selfAdjoint (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      p ≠ 0 ∧ p ≠ 1 ∧ p ∈ unitOrderSphere _ 1 ∧ IsOrderProjection _ 1 p ∧ p ⊥∞ᵉ (1 - p)) ∧
    CompleteSpace (AdjunctionSpace ℝ) := by
  obtain ⟨p, hp0, hp1, hproj⟩ := witness_cstar_selfAdjoint_orderProjection
  have hpsphere : p ∈ unitOrderSphere _ (1 : selfAdjoint
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
    mem_unitOrderSphere_of_hasOUP
      ((mem_unitPos_iff_le (e := (1 : selfAdjoint _))).mpr ⟨hproj.nonneg, hproj.le_unit⟩)
      hp0 hp1 hproj.hasOrderUnitProperty
  exact ⟨⟨p, hp0, hp1, hpsphere, hproj, (cor_poud hpsphere).out 1 2 |>.mp hproj⟩,
    inferInstance⟩

end Papers.arxiv_2410_07623
