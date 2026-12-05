module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.TwoVarDefs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Spectral Geometric Mean, Wasserstein Mean, Operator Fidelity, and Near-Order

Definitions and foundational APIs for `arXiv:2407.07438v1`:
1. Weighted spectral geometric mean `spectralGeomMean` (`\natural_t`, `\eqref{E:spectral-geomean}`)
   and its exact geodesic semi-metric identity (`spectralGeomMean_geodesic_eq`).
2. Weighted Wasserstein mean `wassersteinMean` (`\diamond_t`, `\eqref{E:Wass-expression}`), its
   expanded form (`wassersteinMean_eq_expanded`), and `[HK19, Theorem 5.1]`
   (`wassersteinMean_iff_eq`).
3. Operator fidelity `opFidelity` (`main.tex:379`) and its relation to `CStarAlgebra.geomMean`.
4. Near-order `nearOrder` (`\preceq`, `\eqref{E:near-order}`) and its basic properties:
   fidelity characterization, reflexivity, antisymmetry, implication from Loewner order,
   near-transitivity (`near_trans_left`, `near_trans_right`), inversion reversal, scaling and
   unitary congruence invariance, and order comparisons with `1`.

## Main declarations

* Spectral geometric mean: `spectralGeomMean`, `spectralGeomMean_def`, `spectralGeomMean_apply`,
  `spectralGeomMean_isStrictlyPositive`, `spectralGeomMean_zero`, `spectralGeomMean_one`,
  `spectralGeomMean_self`, `spectralGeomMean_smul`, `spectralGeomMean_unitary_conj`,
  `geomMean_inv_spectralGeomMean`, `spectralGeomMean_geodesic_eq`.
* Wasserstein mean & `[HK19, Thm 5.1]`: `wassersteinMean`, `wassersteinMean_def`,
  `wassersteinMean_apply`, `wassersteinMean_isStrictlyPositive`, `wassersteinMean_zero`,
  `wassersteinMean_one`, `wassersteinMean_self`, `wassersteinMean_smul`,
  `wassersteinMean_unitary_conj`, `wassersteinMean_eq_expanded`, `wassersteinMean_iff_eq`.
* Operator fidelity: `opFidelity`, `opFidelity_def`, `opFidelity_apply`,
  `opFidelity_isStrictlyPositive`, `opFidelity_self`, `geomMean_inv_eq_conjSqrt_opFidelity`.
* Near-order: `nearOrder`, `nearOrder_def`, `nearOrder_iff`, `nearOrder_iff_le_opFidelity`,
  `nearOrder_refl`, `nearOrder_of_le`, `nearOrder_antisymm`, `near_trans_left`,
  `near_trans_right`, `nearOrder_ringInverse_iff`, `nearOrder_smul_iff`,
  `nearOrder_unitary_conj_iff`, `one_nearOrder_iff`, `nearOrder_one_iff`.
-/

public section

namespace Papers.arxiv_2407_07438

open Ring Set
open scoped CStarAlgebra

section SpectralWassersteinAndFidelity

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ### Spectral Geometric Mean `\natural_t` (`\eqref{E:spectral-geomean}`) -/

/-- Weighted spectral geometric mean $A \natural_t B = (A^{-1} \# B)^t A (A^{-1} \# B)^t$
(`\eqref{E:spectral-geomean}`). -/
@[expose] noncomputable def spectralGeomMean (t : ℝ) (a b : A) : A :=
  let c := CStarAlgebra.geomMean a⁻¹ʳ b
  c ^ t * a * c ^ t

/-- Definitional unfolding of `spectralGeomMean`. -/
theorem spectralGeomMean_def (t : ℝ) (a b : A) :
    spectralGeomMean t a b =
      (CStarAlgebra.geomMean a⁻¹ʳ b) ^ t * a * (CStarAlgebra.geomMean a⁻¹ʳ b) ^ t := rfl

@[grind =]
lemma spectralGeomMean_apply (t : ℝ) (a b : A) :
    spectralGeomMean t a b =
      (CStarAlgebra.geomMean a⁻¹ʳ b) ^ t * a * (CStarAlgebra.geomMean a⁻¹ʳ b) ^ t := rfl

theorem spectralGeomMean_isStrictlyPositive (t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (spectralGeomMean t a b) := by
  let c := CStarAlgebra.geomMean a⁻¹ʳ b
  have hc : IsStrictlyPositive c := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hct := hc.rpow c t
  rw [spectralGeomMean_def, show c ^ t * a * c ^ t = c ^ t * a * star (c ^ t) by
    rw [hct.isSelfAdjoint.star_eq]]
  exact isStrictlyPositive_conj_of_isUnit hct.isUnit ha

@[simp, grind =]
theorem spectralGeomMean_zero {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    spectralGeomMean 0 a b = a := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  rw [spectralGeomMean_def, CFC.rpow_zero _ hc.nonneg, one_mul, mul_one]

@[simp, grind =]
theorem spectralGeomMean_one {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    spectralGeomMean 1 a b = b := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  rw [spectralGeomMean_def, CFC.rpow_one _ hc.nonneg]
  simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit] using
    CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hb

@[simp, grind =]
theorem spectralGeomMean_self (t : ℝ) {a : A} (ha : IsStrictlyPositive a) :
    spectralGeomMean t a a = a := by
  have hmid : CStarAlgebra.geomMean a⁻¹ʳ a = 1 := by
    symm
    refine (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean ha.ringInverse ha
      isStrictlyPositive_one).mp ?_
    simp [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit]
  rw [spectralGeomMean_def, hmid, CFC.one_rpow, one_mul, mul_one]

theorem spectralGeomMean_smul (t : ℝ) {α : ℝ} (hα : 0 < α) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    spectralGeomMean t (α • a) (α • b) = α • spectralGeomMean t a b := by
  rw [spectralGeomMean_def, spectralGeomMean_def, ringInverse_pos_smul hα ha.isUnit,
    ← metricGeomMean_half, metricGeomMean_smul (1 / 2) (inv_pos.mpr hα) hα ha.ringInverse hb]
  rw [show α⁻¹ ^ (1 - 1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) = 1 by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow (inv_pos.mpr hα).le hα.le,
      inv_mul_cancel₀ hα.ne', Real.one_rpow], one_smul, metricGeomMean_half,
    mul_smul_comm, smul_mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma ringInverse_unitary_conj {u a : A} (hu : u ∈ unitary A) (ha : IsUnit a) :
    (u * a * star u)⁻¹ʳ = u * a⁻¹ʳ * star u := by
  have hu_unit := isUnit_of_mem_unitary hu
  have h := ringInverse_conj_of_isUnit hu_unit ha
  have hcu : (↑hu_unit.unit⁻¹ : A) = star u :=
    IsUnit.mul_left_cancel hu_unit (by rw [hu_unit.mul_val_inv, Unitary.mul_star_self_of_mem hu])
  rwa [hcu, star_star] at h

private lemma geomMean_inv_unitary_conj {u a b : A} (hu : u ∈ unitary A)
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    CStarAlgebra.geomMean (u * a * star u)⁻¹ʳ (u * b * star u) =
      u * CStarAlgebra.geomMean a⁻¹ʳ b * star u := by
  rw [ringInverse_unitary_conj hu ha.isUnit, ← metricGeomMean_half, ← metricGeomMean_half,
    ← metricGeomMean_conj (1 / 2) (isUnit_of_mem_unitary hu) ha.ringInverse hb]

theorem spectralGeomMean_unitary_conj (t : ℝ) {u a b : A} (hu : u ∈ unitary A)
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    spectralGeomMean t (u * a * star u) (u * b * star u) =
      u * spectralGeomMean t a b * star u := by
  have hc_sp := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  rw [spectralGeomMean_def, spectralGeomMean_def, geomMean_inv_unitary_conj hu ha hb,
    rpow_unitary_conj hu hc_sp t]
  have h1 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  simp only [mul_assoc]
  rw [← mul_assoc (star u) u, h1, one_mul, ← mul_assoc (star u) u, h1, one_mul]

/-- Geodesic identity for the spectral geometric mean (`main.tex:182`):
`(A ♮_s B)⁻¹ # (A ♮_t B) = (A⁻¹ # B)^(t - s)`. -/
theorem geomMean_inv_spectralGeomMean (s t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    CStarAlgebra.geomMean (spectralGeomMean s a b)⁻¹ʳ (spectralGeomMean t a b) =
      (CStarAlgebra.geomMean a⁻¹ʳ b) ^ (t - s) := by
  let c := CStarAlgebra.geomMean a⁻¹ʳ b
  have hc : IsStrictlyPositive c := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hs := spectralGeomMean_isStrictlyPositive s ha hb
  have ht := spectralGeomMean_isStrictlyPositive t ha hb
  symm
  refine (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean hs.ringInverse ht
    (hc.rpow c (t - s))).mp ?_
  rw [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse hs.isUnit,
    spectralGeomMean_def, spectralGeomMean_def]
  simp only [mul_assoc]
  rw [← mul_assoc (c ^ (t - s)) (c ^ s), ← CFC.rpow_add hc.isUnit,
    ← mul_assoc a (c ^ s) (c ^ (t - s)), mul_assoc a, ← CFC.rpow_add hc.isUnit,
    show (t - s) + s = t by ring, show s + (t - s) = t by ring]

/-- Geodesic semi-metric identity (`main.tex:182`): `d(A ♮_s B, A ♮_t B) = |s - t| * d(A, B)`. -/
theorem spectralGeomMean_geodesic_eq (s t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    2 * ‖CFC.log (CStarAlgebra.geomMean (spectralGeomMean s a b)⁻¹ʳ (spectralGeomMean t a b))‖ =
      |s - t| * (2 * ‖CFC.log (CStarAlgebra.geomMean a⁻¹ʳ b)‖) := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  rw [geomMean_inv_spectralGeomMean s t ha hb, log_rpow hc (t - s), norm_smul, Real.norm_eq_abs,
    abs_sub_comm]
  ring

/-! ### Wasserstein Mean `\diamond_t` (`\eqref{E:Wass-expression}`) and `[HK19, Thm 5.1]` -/

/-- Weighted Wasserstein mean
$A \diamond_t B = [I \nabla_t (A^{-1} \# B)] A [I \nabla_t (A^{-1} \# B)]$
(`\eqref{E:Wass-expression}`). -/
@[expose] noncomputable def wassersteinMean (t : ℝ) (a b : A) : A :=
  let w := arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b)
  w * a * w

/-- Definitional unfolding of `wassersteinMean`. -/
theorem wassersteinMean_def (t : ℝ) (a b : A) :
    wassersteinMean t a b =
      arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b) * a *
        arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b) := rfl

@[grind =]
lemma wassersteinMean_apply (t : ℝ) (a b : A) :
    wassersteinMean t a b =
      arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b) * a *
        arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b) := rfl

theorem wassersteinMean_isStrictlyPositive {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (wassersteinMean t a b) := by
  have hc := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hw := isStrictlyPositive_arithMean₂ ht isStrictlyPositive_one hc
  let w := arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b)
  change IsStrictlyPositive (w * a * w)
  rw [show w * a * w = w * a * star w by rw [hw.isSelfAdjoint.star_eq]]
  exact isStrictlyPositive_conj_of_isUnit hw.isUnit ha

@[simp, grind =]
theorem wassersteinMean_zero (a b : A) : wassersteinMean 0 a b = a := by
  simp [wassersteinMean_def]

@[simp, grind =]
theorem wassersteinMean_one {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    wassersteinMean 1 a b = b := by
  rw [wassersteinMean_def, arithMean₂_one]
  simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit] using
    CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hb

@[simp, grind =]
theorem wassersteinMean_self (t : ℝ) {a : A} (ha : IsStrictlyPositive a) :
    wassersteinMean t a a = a := by
  have hmid : CStarAlgebra.geomMean a⁻¹ʳ a = 1 := by
    symm
    refine (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean ha.ringInverse ha
      isStrictlyPositive_one).mp ?_
    simp [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit]
  rw [wassersteinMean_def, hmid, arithMean₂_self, one_mul, mul_one]

theorem wassersteinMean_smul (t : ℝ) {α : ℝ} (hα : 0 < α) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    wassersteinMean t (α • a) (α • b) = α • wassersteinMean t a b := by
  rw [wassersteinMean_def, wassersteinMean_def, ringInverse_pos_smul hα ha.isUnit,
    ← metricGeomMean_half, metricGeomMean_smul (1 / 2) (inv_pos.mpr hα) hα ha.ringInverse hb]
  rw [show α⁻¹ ^ (1 - 1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) = 1 by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow (inv_pos.mpr hα).le hα.le,
      inv_mul_cancel₀ hα.ne', Real.one_rpow], one_smul, metricGeomMean_half,
    mul_smul_comm, smul_mul_assoc]

theorem wassersteinMean_unitary_conj (t : ℝ) {u a b : A} (hu : u ∈ unitary A)
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    wassersteinMean t (u * a * star u) (u * b * star u) =
      u * wassersteinMean t a b * star u := by
  have hw : arithMean₂ t 1 (CStarAlgebra.geomMean (u * a * star u)⁻¹ʳ (u * b * star u)) =
      u * arithMean₂ t 1 (CStarAlgebra.geomMean a⁻¹ʳ b) * star u := by
    rw [geomMean_inv_unitary_conj hu ha hb, arithMean₂_conj, mul_one,
      Unitary.mul_star_self_of_mem hu]
  rw [wassersteinMean_def, wassersteinMean_def, hw]
  have h1 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  simp only [mul_assoc]
  rw [← mul_assoc (star u) u, h1, one_mul, ← mul_assoc (star u) u, h1, one_mul]

theorem wassersteinMean_eq_expanded (t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    wassersteinMean t a b =
      (1 - t) ^ 2 • a + t ^ 2 • b +
        (t * (1 - t)) • (a * CStarAlgebra.geomMean a⁻¹ʳ b + CStarAlgebra.geomMean a⁻¹ʳ b * a) := by
  let c := CStarAlgebra.geomMean a⁻¹ʳ b
  have hcac : c * a * c = b := by
    simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit] using
      CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hb
  calc wassersteinMean t a b
      = ((1 - t) • (1 : A) + t • c) * a * ((1 - t) • (1 : A) + t • c) := rfl
    _ = (1 - t) ^ 2 • a + t ^ 2 • b +
          (t * (1 - t)) • (a * c + c * a) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcac]
        module

private lemma ringInverse_herm_conj {c a : A}
    (hc : IsStrictlyPositive c) (ha : IsStrictlyPositive a) :
    (c * a * c)⁻¹ʳ = c⁻¹ʳ * a⁻¹ʳ * c⁻¹ʳ := by
  have hcac : IsStrictlyPositive (c * a * c) := by
    nth_rw 2 [← hc.isSelfAdjoint.star_eq]
    exact isStrictlyPositive_conj_of_isUnit hc.isUnit ha
  refine ringInverse_eq_of_mul_eq_one hcac.isUnit ?_
  calc (c * a * c) * (c⁻¹ʳ * a⁻¹ʳ * c⁻¹ʳ)
      = c * (a * ((c * c⁻¹ʳ) * a⁻¹ʳ)) * c⁻¹ʳ := by simp only [mul_assoc]
    _ = 1 := by
        rw [Ring.mul_inverse_cancel c hc.isUnit, one_mul,
          Ring.mul_inverse_cancel a ha.isUnit, mul_one, Ring.mul_inverse_cancel c hc.isUnit]

/-- `[HK19, Theorem 5.1]` (`main.tex:195`): for `t ∈ [0, 1]` and strictly positive `A, B, X`,
`1 = (1 - t) • (A # X⁻¹) + t • (B # X⁻¹)` holds if and only if `X = A \diamond_t B`. -/
theorem wassersteinMean_iff_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b x : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hx : IsStrictlyPositive x) :
    (1 : A) = (1 - t) • CStarAlgebra.geomMean a x⁻¹ʳ + t • CStarAlgebra.geomMean b x⁻¹ʳ ↔
      x = wassersteinMean t a b := by
  let c := CStarAlgebra.geomMean a⁻¹ʳ b
  have hc : IsStrictlyPositive c := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  let w := arithMean₂ t 1 c
  have hw : IsStrictlyPositive w := isStrictlyPositive_arithMean₂ ht isStrictlyPositive_one hc
  constructor
  · intro heq
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
      rw [wassersteinMean_zero]
      have hx_inv : a⁻¹ʳ = x⁻¹ʳ := by
        simpa [CStarAlgebra.thompsonReflect_def] using
          (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean ha hx.ringInverse
            isStrictlyPositive_one).mpr heq
      simpa only [Ring.inverse_inverse ha.isUnit, Ring.inverse_inverse hx.isUnit] using
        (congrArg Ring.inverse hx_inv).symm
    rcases eq_or_lt_of_le ht.2 with rfl | _ht1
    · simp only [sub_self, zero_smul, one_smul, zero_add] at heq
      rw [wassersteinMean_one ha hb]
      have hx_inv : b⁻¹ʳ = x⁻¹ʳ := by
        simpa [CStarAlgebra.thompsonReflect_def] using
          (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean hb hx.ringInverse
            isStrictlyPositive_one).mpr heq
      simpa only [Ring.inverse_inverse hb.isUnit, Ring.inverse_inverse hx.isUnit] using
        (congrArg Ring.inverse hx_inv).symm
    let p := CStarAlgebra.geomMean a x⁻¹ʳ
    let q := CStarAlgebra.geomMean b x⁻¹ʳ
    have hp : IsStrictlyPositive p := CStarAlgebra.geomMean_isStrictlyPositive ha hx.ringInverse
    have hq : IsStrictlyPositive q := CStarAlgebra.geomMean_isStrictlyPositive hb hx.ringInverse
    have hpq_comm : Commute p q := by
      have hq_eq : q = t⁻¹ • (1 - (1 - t) • p) := by
        have h1 : t • q = 1 - (1 - t) • p := eq_sub_of_add_eq' heq.symm
        rw [← h1, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
      rw [hq_eq]
      change p * (t⁻¹ • (1 - (1 - t) • p)) = (t⁻¹ • (1 - (1 - t) • p)) * p
      simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
    have hsqrt_q : Commute p⁻¹ʳ (CFC.sqrt q) := by
      have hpinv_q := commute_ringInverse hp.isUnit hpq_comm
      rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hq.nonneg]
      exact (cfc_mul_eq_mul_cfc_of_intertwine hq.isSelfAdjoint hq.isSelfAdjoint
        hpinv_q.symm.eq (fun r : ℝ ↦ r ^ (1 / 2 : ℝ))).symm
    have hm_sp : IsStrictlyPositive (p⁻¹ʳ * q) := by
      have heq' : CFC.conjSqrt q p⁻¹ʳ = p⁻¹ʳ * q := by
        calc CFC.conjSqrt q p⁻¹ʳ = CFC.sqrt q * p⁻¹ʳ * CFC.sqrt q := rfl
          _ = p⁻¹ʳ * (CFC.sqrt q * CFC.sqrt q) := by rw [← hsqrt_q.eq, mul_assoc]
          _ = p⁻¹ʳ * q := by rw [CFC.sqrt_mul_sqrt_self q hq.nonneg]
      rw [← heq']
      exact (CFC.isStrictlyPositive_conjSqrt_iff q p⁻¹ʳ hq).mpr hp.ringInverse
    have ha_eq : a = p * x * p := by
      have hric : p * a⁻¹ʳ * p = x⁻¹ʳ := by
        simpa [CStarAlgebra.thompsonReflect_def] using
          CStarAlgebra.thompsonReflect_geomMean ha hx.ringInverse
      have hinv := congrArg Ring.inverse hric
      rw [ringInverse_herm_conj hp ha.ringInverse, Ring.inverse_inverse hx.isUnit,
        Ring.inverse_inverse ha.isUnit] at hinv
      calc a = (p * p⁻¹ʳ) * a * (p⁻¹ʳ * p) := by
            rw [Ring.mul_inverse_cancel p hp.isUnit, Ring.inverse_mul_cancel p hp.isUnit,
              one_mul, mul_one]
        _ = p * (p⁻¹ʳ * a * p⁻¹ʳ) * p := by simp only [mul_assoc]
        _ = p * x * p := by rw [hinv]
    have hb_eq : b = q * x * q := by
      have hric : q * b⁻¹ʳ * q = x⁻¹ʳ := by
        simpa [CStarAlgebra.thompsonReflect_def] using
          CStarAlgebra.thompsonReflect_geomMean hb hx.ringInverse
      have hinv := congrArg Ring.inverse hric
      rw [ringInverse_herm_conj hq hb.ringInverse, Ring.inverse_inverse hx.isUnit,
        Ring.inverse_inverse hb.isUnit] at hinv
      calc b = (q * q⁻¹ʳ) * b * (q⁻¹ʳ * q) := by
            rw [Ring.mul_inverse_cancel q hq.isUnit, Ring.inverse_mul_cancel q hq.isUnit,
              one_mul, mul_one]
        _ = q * (q⁻¹ʳ * b * q⁻¹ʳ) * q := by simp only [mul_assoc]
        _ = q * x * q := by rw [hinv]
    have hc_eq : p⁻¹ʳ * q = c := by
      refine (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean ha.ringInverse hb hm_sp).mp ?_
      have hpinv_q := commute_ringInverse hp.isUnit hpq_comm
      calc CStarAlgebra.thompsonReflect (p⁻¹ʳ * q) a⁻¹ʳ
          = (p⁻¹ʳ * q) * (p * x * p) * (p⁻¹ʳ * q) := by
              rw [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit, ha_eq]
        _ = (q * p⁻¹ʳ) * (p * x * p) * (p⁻¹ʳ * q) := by rw [hpinv_q.eq]
        _ = q * ((p⁻¹ʳ * p) * x * (p * p⁻¹ʳ)) * q := by simp only [mul_assoc]
        _ = b := by
              rw [Ring.inverse_mul_cancel p hp.isUnit, Ring.mul_inverse_cancel p hp.isUnit,
                one_mul, mul_one, hb_eq]
    have hq_eq : q = p * c := by
      calc q = (p * p⁻¹ʳ) * q := by rw [Ring.mul_inverse_cancel p hp.isUnit, one_mul]
        _ = p * (p⁻¹ʳ * q) := by simp only [mul_assoc]
        _ = p * c := by rw [hc_eq]
    have hpw : p * w = 1 := by
      calc p * w = (1 - t) • p + t • (p * c) := by
            simp only [w, arithMean₂_def, mul_add, mul_smul_comm, mul_one]
        _ = (1 - t) • p + t • q := by rw [hq_eq]
        _ = 1 := heq.symm
    have hpinv_eq : p⁻¹ʳ = w := ringInverse_eq_of_mul_eq_one hp.isUnit hpw
    calc x = (p⁻¹ʳ * p) * x * (p * p⁻¹ʳ) := by
          rw [Ring.inverse_mul_cancel p hp.isUnit, Ring.mul_inverse_cancel p hp.isUnit,
            one_mul, mul_one]
      _ = p⁻¹ʳ * (p * x * p) * p⁻¹ʳ := by simp only [mul_assoc]
      _ = wassersteinMean t a b := by rw [← ha_eq, hpinv_eq, wassersteinMean_def]
  · rintro rfl
    have hx_w : IsStrictlyPositive (wassersteinMean t a b) :=
      wassersteinMean_isStrictlyPositive ht ha hb
    have hwinv_comm : Commute w⁻¹ʳ c :=
      commute_ringInverse hw.isUnit (by
        change ((1 - t) • (1 : A) + t • c) * c = c * ((1 - t) • (1 : A) + t • c)
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
    have hp_val : CStarAlgebra.geomMean a (wassersteinMean t a b)⁻¹ʳ = w⁻¹ʳ := by
      symm
      refine (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean ha hx_w.ringInverse
        hw.ringInverse).mp ?_
      rw [CStarAlgebra.thompsonReflect_def, wassersteinMean_def]
      exact (ringInverse_herm_conj hw ha).symm
    have hsqrt_winv : Commute (CFC.sqrt c) w⁻¹ʳ := by
      rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hc.nonneg]
      exact cfc_mul_eq_mul_cfc_of_intertwine hc.isSelfAdjoint hc.isSelfAdjoint
        hwinv_comm.symm.eq (fun r : ℝ ↦ r ^ (1 / 2 : ℝ))
    have hwc_sp : IsStrictlyPositive (w⁻¹ʳ * c) := by
      have heq' : CFC.conjSqrt c w⁻¹ʳ = w⁻¹ʳ * c := by
        calc CFC.conjSqrt c w⁻¹ʳ = CFC.sqrt c * w⁻¹ʳ * CFC.sqrt c := rfl
          _ = w⁻¹ʳ * (CFC.sqrt c * CFC.sqrt c) := by rw [hsqrt_winv.eq, mul_assoc]
          _ = w⁻¹ʳ * c := by rw [CFC.sqrt_mul_sqrt_self c hc.nonneg]
      rw [← heq']
      exact (CFC.isStrictlyPositive_conjSqrt_iff c w⁻¹ʳ hc).mpr hw.ringInverse
    have hq_val : CStarAlgebra.geomMean b (wassersteinMean t a b)⁻¹ʳ = w⁻¹ʳ * c := by
      symm
      refine (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean hb hx_w.ringInverse hwc_sp).mp ?_
      have hcac : c * a * c = b := by
        simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit] using
          CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hb
      have hb_inv : b⁻¹ʳ = c⁻¹ʳ * a⁻¹ʳ * c⁻¹ʳ := by
        rw [← hcac]; exact ringInverse_herm_conj hc ha
      have hwas_inv : (wassersteinMean t a b)⁻¹ʳ = w⁻¹ʳ * a⁻¹ʳ * w⁻¹ʳ :=
        ringInverse_herm_conj hw ha
      calc CStarAlgebra.thompsonReflect (w⁻¹ʳ * c) b
          = (w⁻¹ʳ * c) * (c⁻¹ʳ * a⁻¹ʳ * c⁻¹ʳ) * (w⁻¹ʳ * c) := by
              rw [CStarAlgebra.thompsonReflect_def, hb_inv]
        _ = (w⁻¹ʳ * c) * (c⁻¹ʳ * a⁻¹ʳ * c⁻¹ʳ) * (c * w⁻¹ʳ) := by rw [hwinv_comm.eq]
        _ = w⁻¹ʳ * ((c * c⁻¹ʳ) * a⁻¹ʳ * (c⁻¹ʳ * c)) * w⁻¹ʳ := by simp only [mul_assoc]
        _ = (wassersteinMean t a b)⁻¹ʳ := by
              rw [Ring.mul_inverse_cancel c hc.isUnit, Ring.inverse_mul_cancel c hc.isUnit,
                one_mul, mul_one, ← hwas_inv]
    rw [hp_val, hq_val]
    calc (1 : A) = w⁻¹ʳ * w := (Ring.inverse_mul_cancel w hw.isUnit).symm
      _ = (1 - t) • w⁻¹ʳ + t • (w⁻¹ʳ * c) := by
          simp only [w, arithMean₂_def, mul_add, mul_smul_comm, mul_one]

/-- Operator fidelity $F(A, B) = (A^{1/2} B A^{1/2})^{1/2}$ (`main.tex:379`). -/
@[expose] noncomputable def opFidelity (a b : A) : A :=
  CFC.sqrt (CFC.conjSqrt a b)

/-- Definitional unfolding of `opFidelity`. -/
theorem opFidelity_def (a b : A) : opFidelity a b = CFC.sqrt (CFC.conjSqrt a b) := rfl

@[grind =]
lemma opFidelity_apply (a b : A) : opFidelity a b = CFC.sqrt (CFC.conjSqrt a b) := rfl

theorem opFidelity_isStrictlyPositive {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (opFidelity a b) :=
  IsStrictlyPositive.sqrt _ ((CFC.isStrictlyPositive_conjSqrt_iff a b ha).mpr hb)

@[simp, grind =]
theorem opFidelity_self {a : A} (ha : IsStrictlyPositive a) : opFidelity a a = a := by
  rw [opFidelity_def, CFC.conjSqrt_apply, CFC.sqrt_eq_rpow]
  have h1 : a ^ (1 / 2 : ℝ) * a * a ^ (1 / 2 : ℝ) = a ^ (2 : ℝ) := by
    calc a ^ (1 / 2 : ℝ) * a * a ^ (1 / 2 : ℝ)
        = a ^ (1 / 2 : ℝ) * a ^ (1 : ℝ) * a ^ (1 / 2 : ℝ) := by rw [CFC.rpow_one a ha.nonneg]
      _ = a ^ (2 : ℝ) := by
        rw [← CFC.rpow_add ha.isUnit, ← CFC.rpow_add ha.isUnit]; congr 1; norm_num
  rw [CFC.sqrt_eq_rpow, h1, CFC.rpow_rpow a 2 (1 / 2) ha, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    CFC.rpow_one a ha.nonneg]

theorem geomMean_inv_eq_conjSqrt_opFidelity {a b : A} (ha : IsStrictlyPositive a) :
    CStarAlgebra.geomMean a⁻¹ʳ b = CFC.conjSqrt a⁻¹ʳ (opFidelity a b) := by
  rw [opFidelity_def, CStarAlgebra.geomMean_def, Ring.inverse_inverse ha.isUnit]

end SpectralWassersteinAndFidelity

section NearOrderSection

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Near-order $A \preceq B \iff A^{-1} \# B \ge I$ (`\eqref{E:near-order}`). -/
def nearOrder (a b : A) : Prop :=
  (1 : A) ≤ CStarAlgebra.geomMean a⁻¹ʳ b

theorem nearOrder_def (a b : A) :
    nearOrder a b ↔ (1 : A) ≤ CStarAlgebra.geomMean a⁻¹ʳ b := Iff.rfl

@[simp]
theorem nearOrder_iff (a b : A) :
    nearOrder a b ↔ (1 : A) ≤ CStarAlgebra.geomMean a⁻¹ʳ b := Iff.rfl

theorem nearOrder_iff_le_opFidelity {a b : A} (ha : IsStrictlyPositive a) :
    nearOrder a b ↔ a ≤ opFidelity a b := by
  rw [nearOrder_iff, geomMean_inv_eq_conjSqrt_opFidelity ha]
  constructor
  · intro h
    have h1 := CFC.conjSqrt_le_conjSqrt (c := a) h
    rwa [CFC.conjSqrt_one a ha.nonneg, CFC.conjSqrt_conjSqrt_ringInverse a _ ha] at h1
  · intro h
    have h1 := CFC.conjSqrt_le_conjSqrt (c := a⁻¹ʳ) h
    rwa [CFC.conjSqrt_ringInverse_self a ha] at h1

theorem nearOrder_refl {a : A} (ha : IsStrictlyPositive a) : nearOrder a a := by
  rw [nearOrder_iff_le_opFidelity ha, opFidelity_self ha]

theorem nearOrder_of_le {a b : A} (ha : IsStrictlyPositive a) (h : a ≤ b) : nearOrder a b := by
  have h1 : CStarAlgebra.geomMean a⁻¹ʳ a = 1 := by
    symm
    refine (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean ha.ringInverse ha
      isStrictlyPositive_one).mp ?_
    simp [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit]
  rw [nearOrder_iff, ← h1, ← metricGeomMean_half, ← metricGeomMean_half]
  exact metricGeomMean_mono_right ⟨by norm_num, by norm_num⟩ h

theorem nearOrder_antisymm {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hab : nearOrder a b) (hba : nearOrder b a) : a = b := by
  have hc_sp := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hb
  have hc1 : (1 : A) ≤ CStarAlgebra.geomMean a⁻¹ʳ b := hab
  have hba_inv : CStarAlgebra.geomMean b⁻¹ʳ a = (CStarAlgebra.geomMean a⁻¹ʳ b)⁻¹ʳ := by
    rw [CStarAlgebra.geomMean_comm hb.ringInverse ha, ← metricGeomMean_half,
      ← metricGeomMean_half, metricGeomMean_ringInverse (1 / 2) ha.ringInverse hb,
      Ring.inverse_inverse ha.isUnit]
  have hc2 : CStarAlgebra.geomMean a⁻¹ʳ b ≤ 1 := by
    refine (ringInverse_le_ringInverse_iff isStrictlyPositive_one hc_sp).mp ?_
    simpa only [nearOrder_iff, Ring.inverse_one, ← hba_inv] using hba
  have hceq := le_antisymm hc2 hc1
  simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit, hceq, one_mul,
    mul_one] using CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hb

theorem near_trans_left {a b c : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hc : IsStrictlyPositive c) (hab : a ≤ b) (hbc : nearOrder b c) : nearOrder a c := by
  have hinv : b⁻¹ʳ ≤ a⁻¹ʳ := CStarAlgebra.ringInverse_le_ringInverse hab ha
  rw [nearOrder_iff] at hbc ⊢
  refine hbc.trans ?_
  rw [← metricGeomMean_half, ← metricGeomMean_half]
  exact metricGeomMean_mono_left ⟨by norm_num, by norm_num⟩ hb.ringInverse hc ha.ringInverse hinv

theorem near_trans_right {a b c : A}
    (hab : nearOrder a b) (hbc : b ≤ c) : nearOrder a c := by
  rw [nearOrder_iff] at hab ⊢
  refine hab.trans ?_
  rw [← metricGeomMean_half, ← metricGeomMean_half]
  exact metricGeomMean_mono_right ⟨by norm_num, by norm_num⟩ hbc

theorem nearOrder_ringInverse_iff {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder b⁻¹ʳ a⁻¹ʳ ↔ nearOrder a b := by
  rw [nearOrder_iff, nearOrder_iff, Ring.inverse_inverse hb.isUnit,
    CStarAlgebra.geomMean_comm hb ha.ringInverse]

theorem nearOrder_smul_iff {c : ℝ} (hc : 0 < c) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder (c • a) (c • b) ↔ nearOrder a b := by
  rw [nearOrder_iff, nearOrder_iff, ← metricGeomMean_half, ← metricGeomMean_half,
    ringInverse_pos_smul hc ha.isUnit, metricGeomMean_smul (1 / 2) (inv_pos.mpr hc) hc
      ha.ringInverse hb]
  rw [show (c⁻¹ ^ (1 - 1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) = 1 by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow (inv_pos.mpr hc).le hc.le,
      inv_mul_cancel₀ hc.ne', Real.one_rpow], one_smul]

theorem nearOrder_unitary_conj_iff {u a b : A} (hu : u ∈ unitary A)
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    nearOrder (u * a * star u) (u * b * star u) ↔ nearOrder a b := by
  rw [nearOrder_iff, nearOrder_iff, geomMean_inv_unitary_conj hu ha hb]
  have h1 : (1 : A) = u * 1 * star u := by
    rw [mul_one, Unitary.mul_star_self_of_mem hu]
  nth_rw 1 [h1]
  exact le_conj_iff_of_isUnit (isUnit_of_mem_unitary hu)

theorem one_nearOrder_iff {b : A} (hb : IsStrictlyPositive b) :
    nearOrder 1 b ↔ 1 ≤ b := by
  rw [nearOrder_iff, Ring.inverse_one, CStarAlgebra.geomMean_one_left, CFC.sqrt_eq_rpow]
  constructor
  · intro h
    let y : A := b ^ (1 / 2 : ℝ) - 1
    have hy : 0 ≤ y := sub_nonneg.mpr h
    have hy_sa : IsSelfAdjoint y :=
      (CFC.rpow_nonneg (a := b) (y := 1 / 2)).isSelfAdjoint.sub (isSelfAdjoint_iff.mpr (star_one A))
    have hb_eq : b = 1 + (y + y + star y * y) := by
      have hsq : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by
        rw [← CFC.rpow_add hb.isUnit, add_halves, CFC.rpow_one b hb.nonneg]
      rw [← hsq, show b ^ (1 / 2 : ℝ) = 1 + y by simp [y], add_mul, mul_add, mul_add]
      simp only [one_mul, mul_one, hy_sa.star_eq, add_assoc]
    rw [hb_eq]
    exact le_add_of_nonneg_right (add_nonneg (add_nonneg hy hy) (star_mul_self_nonneg y))
  · intro h
    simpa only [CFC.one_rpow] using
      CFC.rpow_le_rpow (p := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ h

theorem nearOrder_one_iff {a : A} (ha : IsStrictlyPositive a) :
    nearOrder a 1 ↔ a ≤ 1 := by
  rw [← nearOrder_ringInverse_iff ha isStrictlyPositive_one, Ring.inverse_one,
    one_nearOrder_iff ha.ringInverse]
  nth_rw 1 [← Ring.inverse_one (M₀ := A)]
  exact ringInverse_le_ringInverse_iff isStrictlyPositive_one ha

end NearOrderSection

end Papers.arxiv_2407_07438
