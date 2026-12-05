module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The Gauss image problem
   for pseudo-cones", arXiv:2412.06005, https://arxiv.org/abs/2412.06005, DOI:
   https://doi.org/10.1016/j.aim.2025.110461. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06005.Convexification
public import Papers.arxiv_2412_06005.GaussImage

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Explicit Counterexamples to Three Erroneous Claims in `arXiv:2412.06005v1`

Explicit $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) counterexamples for the three false claims in
`main.tex` on `C := nonnegQuadrantFinTwo` and
`lam := volume.toSphere.restrict (closure (omegaDualCone C))` (`nonnegQuadrantDualMeasure`):

1. **Unguarded necessity failure in `Theorem \ref{T1.1}` (`L158–160`)**: non-internal witnesses
   `truncatedQuadrantFinTwo` ($\lambda(K, \cdot) = 0$) and `bentQuadrantFinTwo`
   ($0 < \lambda(K, \Omega_C) < \lambda(\Omega_{C^\circ})$).
2. **Missing convex hull in `L324`**: two-point `twoPointDirSetFinTwo` $\subseteq \Omega_C$ with
   `K = twoPointConvexificationFinTwo` fails $\langle \rho_K|_\eta \rangle = r_K(\eta) + C$.
3. **Missing singular dual set $\omega_K$ in `L367`**: for the same $\eta$ and $K$,
   `negDiagUnitFinTwo` $\in \boldsymbol{\alpha}_K(\eta^c) \cap \Omega_{C^\circ}$, refuting
   $\boldsymbol{\alpha}_K(\Omega_C \setminus \eta) \subseteq \partial \Omega_{C^\circ}$.

## Source correspondence & errata

`main.tex` (`arXiv:2412.06005v1`): `L157–161` (`Theorem \ref{T1.1}`),
`L323–326` (missing `convexHull ℝ`), and `L362–368` (`Lemma \ref{4.0a}` proof, missing $\omega_K$).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_06005

open Convex

/-! ### Private `EuclideanSpace ℝ (Fin 2)` coordinate helpers -/

private noncomputable def vecFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]
@[simp] private lemma vecFinTwo_zero (a b : ℝ) : vecFinTwo a b 0 = a := rfl
@[simp] private lemma vecFinTwo_one (a b : ℝ) : vecFinTwo a b 1 = b := rfl

private lemma norm_vecFinTwo (a b : ℝ) : ‖vecFinTwo a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vecFinTwo, Real.norm_eq_abs, sq_abs]

private lemma sq_add_sq_eq_one_of_sphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
  have h2 := congrArg (· ^ 2) ((norm_eq_of_mem_sphere u).symm.trans (by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two])).symm
  rw [Real.sq_sqrt (by positivity), one_pow] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2

private lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma mem_omegaCone_nonnegQuadrantFinTwo_iff
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} :
    v ∈ omegaCone nonnegQuadrantFinTwo ↔ 0 < v.1 0 ∧ 0 < v.1 1 := by
  rw [mem_omegaCone]; constructor
  · intro hv; obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hv)
    have m0 := (interior_subset (hb (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo,
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hr).le]
      exact half_lt_self hr : v.1 - vecFinTwo (r / 2) 0 ∈ Metric.ball v.1 r))).1
    have m1 := (interior_subset (hb (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo,
        zero_pow two_ne_zero, zero_add, Real.sqrt_sq (half_pos hr).le]
      exact half_lt_self hr : v.1 - vecFinTwo 0 (r / 2) ∈ Metric.ball v.1 r))).2
    change 0 ≤ v.1 0 - r / 2 at m0; change 0 ≤ v.1 1 - r / 2 at m1; exact ⟨by linarith, by linarith⟩
  · intro hv
    have hsub : {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1} ⊆ nonnegQuadrantFinTwo :=
      fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩
    exact interior_maximal hsub
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)) hv

private lemma mem_polarCone_nonnegQuadrantFinTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polarCone nonnegQuadrantFinTwo ↔ x 0 ≤ 0 ∧ x 1 ≤ 0 := by
  rw [mem_polarCone]; refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ y hy ↦ ?_⟩
  · have h0 := h (vecFinTwo 1 0) (mem_nonnegQuadrantFinTwo.mpr ⟨zero_le_one, le_rfl⟩)
    rw [inner_finTwo, vecFinTwo_zero, vecFinTwo_one] at h0; linarith
  · have h1 := h (vecFinTwo 0 1) (mem_nonnegQuadrantFinTwo.mpr ⟨le_rfl, zero_le_one⟩)
    rw [inner_finTwo, vecFinTwo_zero, vecFinTwo_one] at h1; linarith
  · rw [inner_finTwo]; have hy' := mem_nonnegQuadrantFinTwo.mp hy; nlinarith [hy'.1, hy'.2]

private lemma mem_omegaDualCone_of_neg {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (h0 : u.1 0 < 0) (h1 : u.1 1 < 0) : u ∈ omegaDualCone nonnegQuadrantFinTwo := by
  rw [mem_omegaDualCone, interior_polarCone_iff]; intro y hy hy0
  have hy' := mem_nonnegQuadrantFinTwo.mp hy
  have hpos : 0 < y 0 ∨ 0 < y 1 := by
    by_contra hnot; push Not at hnot
    exact hy0 (by ext i; fin_cases i <;> simp <;> linarith [hy'.1, hy'.2, hnot.1, hnot.2])
  rw [inner_finTwo]; rcases hpos with h | h <;> nlinarith [hy'.1, hy'.2]

private lemma finrank_finTwo : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [finrank_euclideanSpace_fin]

/-! ### Section 1: Canonical admissible dual measure on $\mathbb{R}^2$ -/

section CanonicalMeasure

/-- The canonical admissible Gauss dual measure for `nonnegQuadrantFinTwo`, given by spherical
Haar measure restricted to `closure (omegaDualCone nonnegQuadrantFinTwo)`. -/
noncomputable def nonnegQuadrantDualMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.restrict
    (closure (omegaDualCone nonnegQuadrantFinTwo))

/-- Definitional unfolding of `nonnegQuadrantDualMeasure`. -/
theorem nonnegQuadrantDualMeasure_def :
    nonnegQuadrantDualMeasure =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.restrict
        (closure (omegaDualCone nonnegQuadrantFinTwo)) := by rfl

/-- `nonnegQuadrantDualMeasure` is an admissible Gauss dual measure for
`nonnegQuadrantFinTwo`. -/
theorem isGaussDualMeasure_nonnegQuadrantDualMeasure :
    IsGaussDualMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure :=
  isGaussDualMeasure_toSphere_restrict (by rw [finrank_finTwo]) salient_nonnegQuadrantFinTwo
    interior_nonnegQuadrantFinTwo_nonempty

private lemma nonnegQuadrantDualMeasure_pos_of_open_subset
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) (hU_sub : U ⊆ omegaDualCone nonnegQuadrantFinTwo) :
    0 < nonnegQuadrantDualMeasure U := by
  rw [nonnegQuadrantDualMeasure_def, Measure.restrict_apply hU_open.measurableSet,
    Set.inter_eq_left.mpr (hU_sub.trans subset_closure)]
  exact toSphere_pos_of_isOpen_nonempty hU_open hU_ne

/-- `nonnegQuadrantDualMeasure` assigns strictly positive measure to
`omegaDualCone nonnegQuadrantFinTwo`. -/
theorem nonnegQuadrantDualMeasure_omegaDualCone_pos :
    0 < nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo) :=
  nonnegQuadrantDualMeasure_pos_of_open_subset (isOpen_omegaDualCone nonnegQuadrantFinTwo)
    ⟨negDiagUnitFinTwo, mem_omegaDualCone_negDiagUnitFinTwo⟩ Subset.rfl

end CanonicalMeasure

/-! ### Section 2: Counterexample 1 — Unguarded necessity failure in `Theorem \ref{T1.1}` -/

section TheoremT11Counterexamples

/-- On `omegaCone nonnegQuadrantFinTwo`, the radial Gauss image of `truncatedQuadrantFinTwo` is
contained in `{negDiagUnitFinTwo}`. -/
theorem radialGaussImage_truncatedQuadrantFinTwo_subset :
    radialGaussImage nonnegQuadrantFinTwo truncatedQuadrantFinTwo
      (omegaCone nonnegQuadrantFinTwo) ⊆ {negDiagUnitFinTwo} := by
  intro u hu; rw [mem_radialGaussImage] at hu; obtain ⟨v, ⟨hv_om, _⟩, hnor⟩ := hu
  have hv_int := mem_omegaCone_nonnegQuadrantFinTwo_iff.mp hv_om
  obtain ⟨hr_pos, hr_mem, _⟩ := exists_smul_eq_pseudoRadialFun
    isCPseudoCone_truncatedQuadrantFinTwo.isPseudoCone
    (omegaCone_subset_omegaConeSet isCPseudoCone_truncatedQuadrantFinTwo hv_om)
  set y : EuclideanSpace ℝ (Fin 2) := pseudoRadialMap truncatedQuadrantFinTwo v
  rw [← pseudoRadialMap_def] at hr_mem
  have hy0 : 0 < y 0 := by simpa [y, pseudoRadialMap_def] using mul_pos hr_pos hv_int.1
  have hy1 : 0 < y 1 := by simpa [y, pseudoRadialMap_def] using mul_pos hr_pos hv_int.2
  have hsum : 1 ≤ y 0 + y 1 := (mem_truncatedQuadrantFinTwo.mp hr_mem).2.2
  set δ : ℝ := min (y 0) (y 1); have hδ : 0 < δ := lt_min hy0 hy1
  have hle1 := hnor.inner_sub_le (show y + vecFinTwo δ (-δ) ∈ truncatedQuadrantFinTwo from
    ⟨by change 0 ≤ y 0 + δ; linarith, by change 0 ≤ y 1 + (-δ); linarith [min_le_right (y 0) (y 1)],
      by change 1 ≤ (y 0 + δ) + (y 1 + (-δ)); linarith⟩)
  have hle2 := hnor.inner_sub_le (show y + vecFinTwo (-δ) δ ∈ truncatedQuadrantFinTwo from
    ⟨by change 0 ≤ y 0 + (-δ); linarith [min_le_left (y 0) (y 1)],
      by change 0 ≤ y 1 + δ; linarith, by change 1 ≤ (y 0 + (-δ)) + (y 1 + δ); linarith⟩)
  rw [add_sub_cancel_left, inner_finTwo, vecFinTwo_zero, vecFinTwo_one] at hle1 hle2
  have hu_eq : u.1 0 = u.1 1 := by
    have h1 := nonpos_of_mul_nonpos_right (show δ * (u.1 0 - u.1 1) ≤ 0 by linarith) hδ
    have h2 := nonpos_of_mul_nonpos_right (show δ * (u.1 1 - u.1 0) ≤ 0 by linarith) hδ; linarith
  have huP := mem_polarCone_nonnegQuadrantFinTwo_iff.mp
    (hnor.mem_polarCone isCPseudoCone_truncatedQuadrantFinTwo)
  have hsq : u.1 0 ^ 2 = (Real.sqrt 2)⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_add_sq_eq_one_of_sphere u, hu_eq]
  have hu0 : u.1 0 = -(Real.sqrt 2)⁻¹ :=
    (eq_or_eq_neg_of_sq_eq_sq (u.1 0) (Real.sqrt 2)⁻¹ hsq).resolve_left fun _ ↦ by
      have : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); linarith [huP.1]
  rw [Set.mem_singleton_iff]; ext i; fin_cases i <;>
    [change u.1 0 = (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) 0;
     change u.1 1 = (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) 1] <;>
    [rw [hu0, negDiagUnitFinTwo_def]; rw [← hu_eq, hu0, negDiagUnitFinTwo_def]] <;> rfl

/-- The Gauss image measure of `nonnegQuadrantDualMeasure` associated with
`truncatedQuadrantFinTwo` is identically zero. -/
theorem gaussImageMeasure_truncatedQuadrantFinTwo_eq_zero :
    gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure truncatedQuadrantFinTwo =
      0 := by
  refine Measure.measure_univ_eq_zero.mp ?_
  have hcompl := gaussImageMeasure_compl_omegaCone nonnegQuadrantDualMeasure
    isCPseudoCone_truncatedQuadrantFinTwo
  have hadd := measure_add_measure_compl (isOpen_omegaCone nonnegQuadrantFinTwo).measurableSet
    (μ := gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure truncatedQuadrantFinTwo)
  have hom_zero : gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure
      truncatedQuadrantFinTwo (omegaCone nonnegQuadrantFinTwo) = 0 := by
    rw [gaussImageMeasure_apply (by rw [finrank_finTwo]) salient_nonnegQuadrantFinTwo
      interior_nonnegQuadrantFinTwo_nonempty isGaussDualMeasure_nonnegQuadrantDualMeasure
      isCPseudoCone_truncatedQuadrantFinTwo (isOpen_omegaCone nonnegQuadrantFinTwo).measurableSet]
    exact measure_mono_null radialGaussImage_truncatedQuadrantFinTwo_subset <|
      (isGaussDualMeasure_iff.mp isGaussDualMeasure_nonnegQuadrantDualMeasure).2.2.2
        {negDiagUnitFinTwo} (MeasurableSet.singleton _)
        (Set.singleton_subset_iff.mpr (subset_closure mem_omegaDualCone_negDiagUnitFinTwo))
        (by rw [finrank_finTwo, dimH_singleton]; norm_num)
  rw [hom_zero, hcompl, zero_add] at hadd; exact hadd.symm

/-- **Counterexample 1A (zero-mass unguarded necessity failure in `Theorem \ref{T1.1}`)**:
`truncatedQuadrantFinTwo` is a non-internal `nonnegQuadrantFinTwo`-pseudo-cone with Gauss image
measure `0` under `nonnegQuadrantDualMeasure`, while `0 < lam (omegaDualCone C)`. -/
theorem theorem_T1_1_unguarded_necessity_counterexample_zero :
    IsGaussDualMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure ∧
      IsCPseudoCone nonnegQuadrantFinTwo truncatedQuadrantFinTwo ∧
      gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure
        truncatedQuadrantFinTwo = 0 ∧
      0 < nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo) ∧
      nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo) ≠
        gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure
          truncatedQuadrantFinTwo (omegaCone nonnegQuadrantFinTwo) := by
  refine ⟨isGaussDualMeasure_nonnegQuadrantDualMeasure, isCPseudoCone_truncatedQuadrantFinTwo,
    gaussImageMeasure_truncatedQuadrantFinTwo_eq_zero,
    nonnegQuadrantDualMeasure_omegaDualCone_pos, ?_⟩
  rw [gaussImageMeasure_truncatedQuadrantFinTwo_eq_zero, FunLike.coe_zero, Pi.zero_apply]
  exact nonnegQuadrantDualMeasure_omegaDualCone_pos.ne'

/-- The bent quadrant pseudo-cone
$\{x \in \mathbb{R}^2 \mid x_0 \ge 0,\; x_1 \ge 0,\; x_0 + 2 x_1 \ge 1,\; 2 x_0 + x_1 \ge 1\}$. -/
def bentQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + 2 * x 1 ∧ 1 ≤ 2 * x 0 + x 1}

/-- Definitional unfolding of `bentQuadrantFinTwo`. -/
theorem bentQuadrantFinTwo_def : bentQuadrantFinTwo =
    {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + 2 * x 1 ∧ 1 ≤ 2 * x 0 + x 1} := by rfl

@[simp, grind =]
theorem mem_bentQuadrantFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ bentQuadrantFinTwo ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + 2 * x 1 ∧ 1 ≤ 2 * x 0 + x 1 := by rfl

/-- `bentQuadrantFinTwo` is a `nonnegQuadrantFinTwo`-pseudo-cone. -/
theorem isCPseudoCone_bentQuadrantFinTwo :
    IsCPseudoCone nonnegQuadrantFinTwo bentQuadrantFinTwo := by
  let p := vecFinTwo 1 1; have hp : p ∈ bentQuadrantFinTwo := by simp [p]
  have hcl : IsClosed bentQuadrantFinTwo :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter <|
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter <|
        (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous))).inter
          (isClosed_le continuous_const ((continuous_const.mul
            (EuclideanSpace.proj (0 : Fin 2)).continuous).add
              (EuclideanSpace.proj (1 : Fin 2)).continuous))
  refine ⟨⟨⟨p, hp⟩, hcl, fun _ hx _ hy _ _ _ _ _ ↦
      ⟨by dsimp; nlinarith [hx.1, hy.1], by dsimp; nlinarith [hx.2.1, hy.2.1],
        by dsimp; nlinarith [hx.2.2.1, hy.2.2.1], by dsimp; nlinarith [hx.2.2.2, hy.2.2.2]⟩,
    fun h0 ↦ by linarith [show (1 : ℝ) ≤ 0 + 2 * 0 from h0.2.2.1], fun _ hy _ _ ↦
      ⟨by dsimp; nlinarith [hy.1], by dsimp; nlinarith [hy.2.1],
        by dsimp; nlinarith [hy.2.2.1], by dsimp; nlinarith [hy.2.2.2]⟩⟩, ?_⟩
  ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone, mem_nonnegQuadrantFinTwo]
  refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv _ hx _ _ ↦ ⟨by dsimp; nlinarith [hx.1, hv.1],
    by dsimp; nlinarith [hx.2.1, hv.2], by dsimp; nlinarith [hx.2.2.1, hv.1, hv.2],
    by dsimp; nlinarith [hx.2.2.2, hv.1, hv.2]⟩⟩
  · by_contra hneg; push Not at hneg
    have h0 := (hv p hp (-2 / v 0) (div_pos_of_neg_of_neg (by norm_num) hneg).le).1
    change 0 ≤ 1 + (-2 / v 0) * v 0 at h0; rw [div_mul_cancel₀ _ hneg.ne] at h0; linarith
  · by_contra hneg; push Not at hneg
    have h1 := (hv p hp (-2 / v 1) (div_pos_of_neg_of_neg (by norm_num) hneg).le).2.1
    change 0 ≤ 1 + (-2 / v 1) * v 1 at h1; rw [div_mul_cancel₀ _ hneg.ne] at h1; linarith

/-- The diagonal unit vector $(\tfrac{1}{\sqrt{2}}, \tfrac{1}{\sqrt{2}})$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def posDiagUnitFinTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨vecFinTwo (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹, by
    rw [mem_sphere_zero_iff_norm, norm_vecFinTwo, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num⟩

/-- Definitional unfolding of `posDiagUnitFinTwo`. -/
theorem posDiagUnitFinTwo_def :
    (posDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by rfl

@[simp] private lemma posDiagUnitFinTwo_zero : posDiagUnitFinTwo.1 0 = (Real.sqrt 2)⁻¹ := rfl
@[simp] private lemma posDiagUnitFinTwo_one : posDiagUnitFinTwo.1 1 = (Real.sqrt 2)⁻¹ := rfl

private lemma mem_omegaCone_posDiagUnitFinTwo :
    posDiagUnitFinTwo ∈ omegaCone nonnegQuadrantFinTwo := by
  rw [mem_omegaCone_nonnegQuadrantFinTwo_iff]
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  exact ⟨hpos, hpos⟩

private lemma radialGaussImage_bentQuadrantFinTwo_bounds
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hu : u ∈ radialGaussImage nonnegQuadrantFinTwo bentQuadrantFinTwo
      (omegaCone nonnegQuadrantFinTwo)) :
    u ∈ omegaDualCone nonnegQuadrantFinTwo ∧ 2 * u.1 0 ≤ u.1 1 ∧ 2 * u.1 1 ≤ u.1 0 := by
  rw [mem_radialGaussImage] at hu; obtain ⟨v, ⟨hv_om, _⟩, hnor⟩ := hu
  have hv_int := mem_omegaCone_nonnegQuadrantFinTwo_iff.mp hv_om
  obtain ⟨hr_pos, hy_mem, _⟩ := exists_smul_eq_pseudoRadialFun
    isCPseudoCone_bentQuadrantFinTwo.isPseudoCone
    (omegaCone_subset_omegaConeSet isCPseudoCone_bentQuadrantFinTwo hv_om)
  set y : EuclideanSpace ℝ (Fin 2) := pseudoRadialMap bentQuadrantFinTwo v
  rw [← pseudoRadialMap_def] at hy_mem
  have hy0 : 0 < y 0 := by simpa [y, pseudoRadialMap_def] using mul_pos hr_pos hv_int.1
  have hy1 : 0 < y 1 := by simpa [y, pseudoRadialMap_def] using mul_pos hr_pos hv_int.2
  have huP := mem_polarCone_nonnegQuadrantFinTwo_iff.mp
    (hnor.mem_polarCone isCPseudoCone_bentQuadrantFinTwo)
  have hpert : ∀ a b : ℝ, 0 ≤ y 0 + a → 0 ≤ y 1 + b → 1 ≤ (y 0 + a) + 2 * (y 1 + b) →
      1 ≤ 2 * (y 0 + a) + (y 1 + b) → a * u.1 0 + b * u.1 1 ≤ 0 := fun a b h0 h1 h2 h3 ↦ by
    have hle := hnor.inner_sub_le (show y + vecFinTwo a b ∈ bentQuadrantFinTwo from
      ⟨h0, h1, h2, h3⟩)
    rwa [add_sub_cancel_left, inner_finTwo, vecFinTwo_zero, vecFinTwo_one] at hle
  have h12 : 2 * u.1 0 ≤ u.1 1 := by
    rcases eq_or_lt_of_le hy_mem.2.2.1 with h1 | h1
    · have hp := hpert (y 1) (-(y 1 / 2)) (by linarith) (by linarith) (by linarith)
        (by linarith [hy_mem.2.2.2])
      linarith [nonpos_of_mul_nonpos_right (show (y 1 / 2) * (2 * u.1 0 - u.1 1) ≤ 0 by linarith)
        (half_pos hy1)]
    · set δ : ℝ := min (y 1 / 4) ((y 0 + 2 * y 1 - 1) / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ y 1 / 4 := min_le_left _ _
      have hδ2 : δ ≤ (y 0 + 2 * y 1 - 1) / 4 := min_le_right _ _
      have hp := hpert δ (-2 * δ) (by linarith) (by linarith) (by linarith)
        (by linarith [hy_mem.2.2.2])
      have hle := nonpos_of_mul_nonpos_right (show δ * (u.1 0 - 2 * u.1 1) ≤ 0 by linarith) hδ
      linarith [huP.2]
  have h21 : 2 * u.1 1 ≤ u.1 0 := by
    rcases eq_or_lt_of_le hy_mem.2.2.2 with h2 | h2
    · have hp := hpert (-(y 0 / 2)) (y 0) (by linarith) (by linarith)
        (by linarith [hy_mem.2.2.1]) (by linarith)
      linarith [nonpos_of_mul_nonpos_right (show (y 0 / 2) * (2 * u.1 1 - u.1 0) ≤ 0 by linarith)
        (half_pos hy0)]
    · set δ : ℝ := min (y 0 / 4) ((2 * y 0 + y 1 - 1) / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ y 0 / 4 := min_le_left _ _
      have hδ2 : δ ≤ (2 * y 0 + y 1 - 1) / 4 := min_le_right _ _
      have hp := hpert (-2 * δ) δ (by linarith) (by linarith) (by linarith [hy_mem.2.2.1])
        (by linarith)
      have hle := nonpos_of_mul_nonpos_right (show δ * (u.1 1 - 2 * u.1 0) ≤ 0 by linarith) hδ
      linarith [huP.1]
  have hu0 : u.1 0 < 0 := lt_of_le_of_ne huP.1 fun h0 ↦ by
    have h1 : u.1 1 = 0 := by linarith
    nlinarith [sq_add_sq_eq_one_of_sphere u]
  have hu1 : u.1 1 < 0 := lt_of_le_of_ne huP.2 fun h1 ↦ by
    have h0 : u.1 0 = 0 := by linarith
    nlinarith [sq_add_sq_eq_one_of_sphere u]
  exact ⟨mem_omegaDualCone_of_neg hu0 hu1, h12, h21⟩

private lemma bentQuadrantFinTwo_hit_subset :
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      u ∈ omegaDualCone nonnegQuadrantFinTwo ∧ 2 * u.1 0 < u.1 1 ∧ 2 * u.1 1 < u.1 0} ⊆
    radialGaussImage nonnegQuadrantFinTwo bentQuadrantFinTwo (omegaCone nonnegQuadrantFinTwo) := by
  rintro u ⟨_, hu01, hu10⟩
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsmul : (Real.sqrt 2 / 3) • posDiagUnitFinTwo.1 = vecFinTwo (1 / 3) (1 / 3) := by
    ext i; fin_cases i <;>
      · change (Real.sqrt 2 / 3) * (Real.sqrt 2)⁻¹ = 1 / 3
        rw [div_mul_eq_mul_div, mul_inv_cancel₀ h2.ne']
  have hrad_mem : (Real.sqrt 2 / 3) • posDiagUnitFinTwo.1 ∈ bentQuadrantFinTwo := by
    rw [hsmul]; simp; norm_num
  have hrad_eq : pseudoRadialFun bentQuadrantFinTwo posDiagUnitFinTwo.1 = Real.sqrt 2 / 3 := by
    refine le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨by positivity, hrad_mem⟩)
      (le_csInf ⟨Real.sqrt 2 / 3, by positivity, hrad_mem⟩ fun r ⟨_, hrK⟩ ↦ ?_)
    have hmem := (mem_bentQuadrantFinTwo.mp hrK).2.2.1
    simp only [PiLp.smul_apply, smul_eq_mul, posDiagUnitFinTwo_zero, posDiagUnitFinTwo_one] at hmem
    have hmul : 1 ≤ 3 * r * (Real.sqrt 2)⁻¹ := by linarith
    calc Real.sqrt 2 / 3 = (Real.sqrt 2 / 3) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt 2 / 3) * (3 * r * (Real.sqrt 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = r := by field_simp [h2.ne']
  have hmap_eq : pseudoRadialMap bentQuadrantFinTwo posDiagUnitFinTwo =
      vecFinTwo (1 / 3) (1 / 3) := by rw [pseudoRadialMap_def, hrad_eq, hsmul]
  refine mem_radialGaussImage.mpr ⟨posDiagUnitFinTwo,
    ⟨mem_omegaCone_posDiagUnitFinTwo, mem_omegaCone_posDiagUnitFinTwo⟩, ?_⟩
  rw [hmap_eq]; refine ⟨hmap_eq ▸ pseudoRadialMap_mem_frontier
      isCPseudoCone_bentQuadrantFinTwo.isPseudoCone
      (omegaCone_subset_omegaConeSet isCPseudoCone_bentQuadrantFinTwo
        mem_omegaCone_posDiagUnitFinTwo),
    norm_eq_of_mem_sphere u, fun z hz ↦ ?_⟩
  rw [inner_finTwo]; change (z 0 - 1 / 3) * u.1 0 + (z 1 - 1 / 3) * u.1 1 ≤ 0
  set a : ℝ := (u.1 1 - 2 * u.1 0) / 3; set b : ℝ := (u.1 0 - 2 * u.1 1) / 3
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hcomb : (z 0 - 1 / 3) * u.1 0 + (z 1 - 1 / 3) * u.1 1 =
      a * (1 - (2 * z 0 + z 1)) + b * (1 - (z 0 + 2 * z 1)) := by dsimp [a, b]; ring
  rw [hcomb]; nlinarith [hz.2.2.1, hz.2.2.2]

/-- For `bentQuadrantFinTwo`, the Gauss image measure of `omegaCone nonnegQuadrantFinTwo` is
strictly positive and strictly smaller than `nonnegQuadrantDualMeasure (omegaDualCone C)`. -/
theorem gaussImageMeasure_bentQuadrantFinTwo_pos_lt :
    0 < gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure bentQuadrantFinTwo
        (omegaCone nonnegQuadrantFinTwo) ∧
      gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure bentQuadrantFinTwo
          (omegaCone nonnegQuadrantFinTwo) <
        nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo) := by
  have hmeas : gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure bentQuadrantFinTwo
      (omegaCone nonnegQuadrantFinTwo) =
      nonnegQuadrantDualMeasure (radialGaussImage nonnegQuadrantFinTwo bentQuadrantFinTwo
        (omegaCone nonnegQuadrantFinTwo)) :=
    gaussImageMeasure_apply (by rw [finrank_finTwo]) salient_nonnegQuadrantFinTwo
      interior_nonnegQuadrantFinTwo_nonempty isGaussDualMeasure_nonnegQuadrantDualMeasure
      isCPseudoCone_bentQuadrantFinTwo (isOpen_omegaCone nonnegQuadrantFinTwo).measurableSet
  rw [hmeas]
  let f0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦ u.1 0
  let f1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦ u.1 1
  have hf0 : Continuous f0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hf1 : Continuous f1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  let U_hit : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | u ∈ omegaDualCone nonnegQuadrantFinTwo ∧ 2 * u.1 0 < u.1 1 ∧ 2 * u.1 1 < u.1 0}
  have hU_hit_open : IsOpen U_hit := (isOpen_omegaDualCone nonnegQuadrantFinTwo).inter
    ((isOpen_lt (continuous_const.mul hf0) hf1).inter (isOpen_lt (continuous_const.mul hf1) hf0))
  have hU_hit_ne : U_hit.Nonempty := by
    refine ⟨negDiagUnitFinTwo, mem_omegaDualCone_negDiagUnitFinTwo, ?_, ?_⟩ <;>
      · change 2 * -(Real.sqrt 2)⁻¹ < -(Real.sqrt 2)⁻¹
        linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have hpos := (nonnegQuadrantDualMeasure_pos_of_open_subset hU_hit_open hU_hit_ne
    (fun _ h ↦ h.1)).trans_le (measure_mono bentQuadrantFinTwo_hit_subset)
  let U_miss : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | u ∈ omegaDualCone nonnegQuadrantFinTwo ∧ u.1 1 < 2 * u.1 0}
  have hU_miss_open : IsOpen U_miss :=
    (isOpen_omegaDualCone nonnegQuadrantFinTwo).inter (isOpen_lt hf1 (continuous_const.mul hf0))
  have hU_miss_ne : U_miss.Nonempty := by
    have h10 : 0 < (Real.sqrt 10)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨⟨vecFinTwo (-(Real.sqrt 10)⁻¹) (-3 * (Real.sqrt 10)⁻¹), by
        rw [mem_sphere_zero_iff_norm, norm_vecFinTwo, neg_sq, mul_pow, neg_sq, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num⟩,
      mem_omegaDualCone_of_neg (by change -(Real.sqrt 10)⁻¹ < 0; linarith)
        (by change -3 * (Real.sqrt 10)⁻¹ < 0; linarith),
      by change -3 * (Real.sqrt 10)⁻¹ < 2 * -(Real.sqrt 10)⁻¹; linarith⟩
  have hU_miss_pos := nonnegQuadrantDualMeasure_pos_of_open_subset hU_miss_open hU_miss_ne
    (fun _ h ↦ h.1)
  have hsub_diff : radialGaussImage nonnegQuadrantFinTwo bentQuadrantFinTwo
      (omegaCone nonnegQuadrantFinTwo) ⊆ omegaDualCone nonnegQuadrantFinTwo \ U_miss := fun u hu ↦
    ⟨(radialGaussImage_bentQuadrantFinTwo_bounds hu).1,
      fun hum ↦ not_lt_of_ge (radialGaussImage_bentQuadrantFinTwo_bounds hu).2.1 hum.2⟩
  have := isGaussDualMeasure_nonnegQuadrantDualMeasure.isFiniteMeasure
  have hU_sub : U_miss ⊆ omegaDualCone nonnegQuadrantFinTwo := fun _ h ↦ h.1
  have hdiff_lt : nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo \ U_miss) <
      nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo) := by
    rw [measure_sdiff hU_sub hU_miss_open.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
    exact ENNReal.sub_lt_self (measure_ne_top _ _)
      nonnegQuadrantDualMeasure_omegaDualCone_pos.ne' hU_miss_pos.ne'
  exact ⟨hpos, (measure_mono hsub_diff).trans_lt hdiff_lt⟩

/-- **Counterexample 1B (positive fractional-mass unguarded necessity failure in
`Theorem \ref{T1.1}`)**: `bentQuadrantFinTwo` is a non-internal `nonnegQuadrantFinTwo`-pseudo-cone
whose Gauss image measure $\mu = \lambda(K, \cdot)$ satisfies
$0 < \mu(\Omega_C) < \lambda(\Omega_{C^\circ})$. -/
theorem theorem_T1_1_unguarded_necessity_counterexample_pos :
    IsGaussDualMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure ∧
      IsFiniteMeasure (gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure
        bentQuadrantFinTwo) ∧
      gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure bentQuadrantFinTwo
        (omegaCone nonnegQuadrantFinTwo)ᶜ = 0 ∧
      IsCPseudoCone nonnegQuadrantFinTwo bentQuadrantFinTwo ∧
      0 < gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure bentQuadrantFinTwo
        (omegaCone nonnegQuadrantFinTwo) ∧
      gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure bentQuadrantFinTwo
        (omegaCone nonnegQuadrantFinTwo) <
        nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo) ∧
      nonnegQuadrantDualMeasure (omegaDualCone nonnegQuadrantFinTwo) ≠
        gaussImageMeasure nonnegQuadrantFinTwo nonnegQuadrantDualMeasure bentQuadrantFinTwo
          (omegaCone nonnegQuadrantFinTwo) := by
  have := isGaussDualMeasure_nonnegQuadrantDualMeasure.isFiniteMeasure
  exact ⟨isGaussDualMeasure_nonnegQuadrantDualMeasure,
    isFiniteMeasure_gaussImageMeasure bentQuadrantFinTwo,
    gaussImageMeasure_compl_omegaCone nonnegQuadrantDualMeasure isCPseudoCone_bentQuadrantFinTwo,
    isCPseudoCone_bentQuadrantFinTwo, gaussImageMeasure_bentQuadrantFinTwo_pos_lt.1,
    gaussImageMeasure_bentQuadrantFinTwo_pos_lt.2,
    gaussImageMeasure_bentQuadrantFinTwo_pos_lt.2.ne'⟩

end TheoremT11Counterexamples

/-! ### Section 3: Counterexamples 2 & 3 — Two-point convexification in `L324` and `L367` -/

section TwoPointCounterexamples

/-- The unit vector $(\tfrac{1}{\sqrt{5}}, \tfrac{2}{\sqrt{5}})$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def oneTwoUnitFinTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨vecFinTwo (Real.sqrt 5)⁻¹ (2 * (Real.sqrt 5)⁻¹), by
    rw [mem_sphere_zero_iff_norm, norm_vecFinTwo, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num⟩

/-- Definitional unfolding of `oneTwoUnitFinTwo`. -/
theorem oneTwoUnitFinTwo_def :
    (oneTwoUnitFinTwo : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(Real.sqrt 5)⁻¹, 2 * (Real.sqrt 5)⁻¹] := by rfl

/-- The unit vector $(\tfrac{2}{\sqrt{5}}, \tfrac{1}{\sqrt{5}})$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoOneUnitFinTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨vecFinTwo (2 * (Real.sqrt 5)⁻¹) (Real.sqrt 5)⁻¹, by
    rw [mem_sphere_zero_iff_norm, norm_vecFinTwo, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num⟩

/-- Definitional unfolding of `twoOneUnitFinTwo`. -/
theorem twoOneUnitFinTwo_def :
    (twoOneUnitFinTwo : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * (Real.sqrt 5)⁻¹, (Real.sqrt 5)⁻¹] := by rfl

@[simp] private lemma oneTwoUnitFinTwo_zero : oneTwoUnitFinTwo.1 0 = (Real.sqrt 5)⁻¹ := rfl
@[simp] private lemma oneTwoUnitFinTwo_one : oneTwoUnitFinTwo.1 1 = 2 * (Real.sqrt 5)⁻¹ := rfl
@[simp] private lemma twoOneUnitFinTwo_zero : twoOneUnitFinTwo.1 0 = 2 * (Real.sqrt 5)⁻¹ := rfl
@[simp] private lemma twoOneUnitFinTwo_one : twoOneUnitFinTwo.1 1 = (Real.sqrt 5)⁻¹ := rfl

/-- The two-point compact subset $\eta = \{v_1, v_2\} \subseteq \Omega_C$ formed by
`oneTwoUnitFinTwo` and `twoOneUnitFinTwo`. -/
noncomputable def twoPointDirSetFinTwo : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {oneTwoUnitFinTwo, twoOneUnitFinTwo}

/-- Definitional unfolding of `twoPointDirSetFinTwo`. -/
theorem twoPointDirSetFinTwo_def :
    twoPointDirSetFinTwo = {oneTwoUnitFinTwo, twoOneUnitFinTwo} := by rfl

@[simp, grind =]
theorem mem_twoPointDirSetFinTwo {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} :
    v ∈ twoPointDirSetFinTwo ↔ v = oneTwoUnitFinTwo ∨ v = twoOneUnitFinTwo := by
  rw [twoPointDirSetFinTwo_def]; simp

/-- The convexification `K = \langle 1|_{\eta} \rangle` associated with `nonnegQuadrantFinTwo`
and `twoPointDirSetFinTwo`. -/
noncomputable def twoPointConvexificationFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexification nonnegQuadrantFinTwo twoPointDirSetFinTwo (fun _ ↦ 1)

/-- Definitional unfolding of `twoPointConvexificationFinTwo`. -/
theorem twoPointConvexificationFinTwo_def :
    twoPointConvexificationFinTwo =
      convexification nonnegQuadrantFinTwo twoPointDirSetFinTwo (fun _ ↦ 1) := by rfl

private lemma twoPointDirSetFinTwo_props :
    twoPointDirSetFinTwo.Nonempty ∧ IsCompact twoPointDirSetFinTwo ∧
      twoPointDirSetFinTwo ⊆ omegaCone nonnegQuadrantFinTwo := by
  have h5 : 0 < (Real.sqrt 5)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨⟨oneTwoUnitFinTwo, mem_twoPointDirSetFinTwo.mpr (Or.inl rfl)⟩,
    twoPointDirSetFinTwo_def ▸ isCompact_singleton.insert oneTwoUnitFinTwo, fun v hv ↦ ?_⟩
  rw [mem_omegaCone_nonnegQuadrantFinTwo_iff]
  rcases mem_twoPointDirSetFinTwo.mp hv with rfl | rfl <;> simp [h5]

private lemma twoPointDirSetFinTwo_sum {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hv : v ∈ twoPointDirSetFinTwo) : v.1 0 + v.1 1 = 3 * (Real.sqrt 5)⁻¹ := by
  rcases mem_twoPointDirSetFinTwo.mp hv with rfl | rfl <;> simp <;> ring

/-- `twoPointConvexificationFinTwo` is `nonnegQuadrantFinTwo`-defined by
`twoPointDirSetFinTwo`. -/
theorem isCDefinedBy_twoPointConvexificationFinTwo :
    IsCDefinedBy nonnegQuadrantFinTwo twoPointDirSetFinTwo twoPointConvexificationFinTwo :=
  isCDefinedBy_convexification salient_nonnegQuadrantFinTwo twoPointDirSetFinTwo_props.1
    twoPointDirSetFinTwo_props.2.1 twoPointDirSetFinTwo_props.2.2 continuousOn_const
    fun _ _ ↦ zero_lt_one

private lemma twoPointConvexificationFinTwo_sum_ge {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ twoPointConvexificationFinTwo) : 3 * (Real.sqrt 5)⁻¹ ≤ z 0 + z 1 := by
  have hrep := convexification_eq_convexHull_add_cone salient_nonnegQuadrantFinTwo
    twoPointDirSetFinTwo_props.1 twoPointDirSetFinTwo_props.2.1 twoPointDirSetFinTwo_props.2.2
    (f := fun _ ↦ (1 : ℝ)) continuousOn_const fun _ _ ↦ zero_lt_one
  rw [twoPointConvexificationFinTwo_def, hrep] at hz; obtain ⟨h, hh, c, hc, rfl⟩ := hz
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 3 * (Real.sqrt 5)⁻¹ ≤ x 0 + x 1} :=
    fun x hx y hy a b ha hb hab ↦ by
      have heq : a * (3 * (Real.sqrt 5)⁻¹) + b * (3 * (Real.sqrt 5)⁻¹) = 3 * (Real.sqrt 5)⁻¹ := by
        linear_combination (3 * (Real.sqrt 5)⁻¹) * hab
      change 3 * (Real.sqrt 5)⁻¹ ≤ (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
      linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hgen : ((fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ) • v.1) ''
      twoPointDirSetFinTwo) ⊆ {x : EuclideanSpace ℝ (Fin 2) | 3 * (Real.sqrt 5)⁻¹ ≤ x 0 + x 1} :=
    fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ by simp [twoPointDirSetFinTwo_sum hv]
  have hh_ge : 3 * (Real.sqrt 5)⁻¹ ≤ h 0 + h 1 := convexHull_min hgen hconv hh
  have hc' := mem_nonnegQuadrantFinTwo.mp hc
  change 3 * (Real.sqrt 5)⁻¹ ≤ (h 0 + c 0) + (h 1 + c 1); linarith [hc'.1, hc'.2]

private lemma pseudoRadialFun_twoPointConvexificationFinTwo
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1} (hv : v ∈ twoPointDirSetFinTwo) :
    pseudoRadialFun twoPointConvexificationFinTwo v.1 = 1 := by
  have hK := isCDefinedBy_twoPointConvexificationFinTwo.isCPseudoCone
  have hle := pseudoRadialFun_convexification_le nonnegQuadrantFinTwo twoPointDirSetFinTwo
    (fun _ ↦ 1) hv zero_lt_one
  rw [← twoPointConvexificationFinTwo_def] at hle
  obtain ⟨_, hr_mem, _⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (omegaCone_subset_omegaConeSet hK (twoPointDirSetFinTwo_props.2.2 hv))
  have hsum := twoPointConvexificationFinTwo_sum_ge hr_mem
  have h5 : 0 < (Real.sqrt 5)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hmul : 3 * (Real.sqrt 5)⁻¹ ≤
      pseudoRadialFun twoPointConvexificationFinTwo v.1 * (3 * (Real.sqrt 5)⁻¹) := by
    calc 3 * (Real.sqrt 5)⁻¹
        ≤ (pseudoRadialFun twoPointConvexificationFinTwo v.1 • v.1) 0 +
            (pseudoRadialFun twoPointConvexificationFinTwo v.1 • v.1) 1 := hsum
      _ = pseudoRadialFun twoPointConvexificationFinTwo v.1 * (v.1 0 + v.1 1) := by
            simp only [PiLp.smul_apply, smul_eq_mul, mul_add]
      _ = pseudoRadialFun twoPointConvexificationFinTwo v.1 * (3 * (Real.sqrt 5)⁻¹) := by
            rw [twoPointDirSetFinTwo_sum hv]
  exact le_antisymm hle (by nlinarith)

private lemma midpoint_mem_twoPointConvexificationFinTwo :
    (1 / 2 : ℝ) • oneTwoUnitFinTwo.1 + (1 / 2 : ℝ) • twoOneUnitFinTwo.1 ∈
      twoPointConvexificationFinTwo := by
  have hmem : ∀ v ∈ twoPointDirSetFinTwo, v.1 ∈ twoPointConvexificationFinTwo := fun v hv ↦ by
    rw [twoPointConvexificationFinTwo_def]
    simpa only [one_smul] using smul_mem_convexification (C := nonnegQuadrantFinTwo)
      (η := twoPointDirSetFinTwo) (f := fun _ ↦ (1 : ℝ)) hv
  exact isCDefinedBy_twoPointConvexificationFinTwo.isCPseudoCone.convex
    (hmem _ (mem_twoPointDirSetFinTwo.mpr (Or.inl rfl)))
    (hmem _ (mem_twoPointDirSetFinTwo.mpr (Or.inr rfl))) (by norm_num) (by norm_num) (by norm_num)

/-- **Counterexample 2 (`main.tex` `L324`, missing `convexHull ℝ`)**: for `twoPointDirSetFinTwo`
and `K = twoPointConvexificationFinTwo`, `K` is $C$-defined by $\eta$, yet
$\langle \rho_K|_\eta \rangle \ne r_K(\eta) + C$. -/
theorem convexification_ne_radialImage_add_cone_counterexample :
    IsCDefinedBy nonnegQuadrantFinTwo twoPointDirSetFinTwo twoPointConvexificationFinTwo ∧
      convexification nonnegQuadrantFinTwo twoPointDirSetFinTwo
          (fun v ↦ pseudoRadialFun twoPointConvexificationFinTwo v.1) ≠
        pseudoRadialMap twoPointConvexificationFinTwo '' twoPointDirSetFinTwo +
          (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hdef := isCDefinedBy_twoPointConvexificationFinTwo
  refine ⟨hdef, fun heq ↦ ?_⟩
  have hp_rhs : (1 / 2 : ℝ) • oneTwoUnitFinTwo.1 + (1 / 2 : ℝ) • twoOneUnitFinTwo.1 ∈
      pseudoRadialMap twoPointConvexificationFinTwo '' twoPointDirSetFinTwo +
        (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← heq, ← hdef.eq_convexification]; exact midpoint_mem_twoPointConvexificationFinTwo
  obtain ⟨_, ⟨v, hv, rfl⟩, c, hc, hsum⟩ := hp_rhs
  have hc' := mem_nonnegQuadrantFinTwo.mp hc
  have h5 : 0 < (Real.sqrt 5)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  rw [pseudoRadialMap_def, pseudoRadialFun_twoPointConvexificationFinTwo hv, one_smul] at hsum
  rcases mem_twoPointDirSetFinTwo.mp hv with rfl | rfl
  · have h1 := congrArg (· 1) hsum; simp at h1; linarith [hc'.2]
  · have h0 := congrArg (· 0) hsum; simp at h0; linarith [hc'.1]

private lemma pseudoRadialMap_twoPointConvexificationFinTwo_posDiag :
    pseudoRadialMap twoPointConvexificationFinTwo posDiagUnitFinTwo =
      (1 / 2 : ℝ) • oneTwoUnitFinTwo.1 + (1 / 2 : ℝ) • twoOneUnitFinTwo.1 := by
  let r₀ : ℝ := (3 / 2 : ℝ) * Real.sqrt 2 * (Real.sqrt 5)⁻¹
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr₀_smul : r₀ • posDiagUnitFinTwo.1 =
      (1 / 2 : ℝ) • oneTwoUnitFinTwo.1 + (1 / 2 : ℝ) • twoOneUnitFinTwo.1 := by
    ext i; fin_cases i <;>
      · change r₀ * _ = _; simp [r₀]; field_simp [h2.ne']; ring
  have hmem : r₀ • posDiagUnitFinTwo.1 ∈ twoPointConvexificationFinTwo :=
    hr₀_smul ▸ midpoint_mem_twoPointConvexificationFinTwo
  have hle : pseudoRadialFun twoPointConvexificationFinTwo posDiagUnitFinTwo.1 ≤ r₀ :=
    csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨by positivity, hmem⟩
  have hge : r₀ ≤ pseudoRadialFun twoPointConvexificationFinTwo posDiagUnitFinTwo.1 := by
    refine le_csInf ⟨r₀, by positivity, hmem⟩ fun r ⟨_, hrK⟩ ↦ ?_
    have hsum := twoPointConvexificationFinTwo_sum_ge hrK
    simp only [PiLp.smul_apply, smul_eq_mul, posDiagUnitFinTwo_zero, posDiagUnitFinTwo_one] at hsum
    have hmul : 3 * (Real.sqrt 5)⁻¹ ≤ 2 * r * (Real.sqrt 2)⁻¹ := by linarith
    calc r₀ = (Real.sqrt 2 / 2) * (3 * (Real.sqrt 5)⁻¹) := by dsimp [r₀]; ring
      _ ≤ (Real.sqrt 2 / 2) * (2 * r * (Real.sqrt 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = r := by field_simp [h2.ne']
  rw [pseudoRadialMap_def, le_antisymm hle hge, hr₀_smul]

private lemma isPseudoOuterNormal_twoPointConvexificationFinTwo_negDiag
    {y : EuclideanSpace ℝ (Fin 2)} (hy_fr : y ∈ frontier twoPointConvexificationFinTwo)
    (hy_sum : y 0 + y 1 = 3 * (Real.sqrt 5)⁻¹) :
    IsPseudoOuterNormal twoPointConvexificationFinTwo y negDiagUnitFinTwo.1 := by
  refine ⟨hy_fr, norm_eq_of_mem_sphere negDiagUnitFinTwo, fun z hz ↦ ?_⟩
  rw [inner_finTwo, PiLp.sub_apply, negDiagUnitFinTwo_def]
  change (z 0 - y 0) * -(Real.sqrt 2)⁻¹ + (z 1 - y 1) * -(Real.sqrt 2)⁻¹ ≤ 0
  have hsum := twoPointConvexificationFinTwo_sum_ge hz
  have h2 : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); nlinarith

/-- **Counterexample 3 (`main.tex` `L367`, missing $\omega_K$)**: for `twoPointDirSetFinTwo` and
`K = twoPointConvexificationFinTwo`, `negDiagUnitFinTwo` belongs to
`radialGaussImage nonnegQuadrantFinTwo K twoPointDirSetFinTwoᶜ` and lies in
`omegaDualCone nonnegQuadrantFinTwo`, refuting
`radialGaussImage C K ηᶜ ⊆ {u | u.1 ∈ frontier (polarCone C : Set E)}`. -/
theorem radialGaussImage_compl_not_subset_frontier_polarCone_counterexample :
    twoPointDirSetFinTwo.Nonempty ∧ IsCompact twoPointDirSetFinTwo ∧
      twoPointDirSetFinTwo ⊆ omegaCone nonnegQuadrantFinTwo ∧
      IsCDefinedBy nonnegQuadrantFinTwo twoPointDirSetFinTwo twoPointConvexificationFinTwo ∧
      negDiagUnitFinTwo ∈ radialGaussImage nonnegQuadrantFinTwo twoPointConvexificationFinTwo
        twoPointDirSetFinTwoᶜ ∧
      negDiagUnitFinTwo.1 ∉
        frontier (polarCone nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ (radialGaussImage nonnegQuadrantFinTwo twoPointConvexificationFinTwo
          twoPointDirSetFinTwoᶜ ⊆
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          u.1 ∈ frontier (polarCone nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)))}) := by
  have hv_not : posDiagUnitFinTwo ∉ twoPointDirSetFinTwo := fun hmem ↦ by
    have h5 : 0 < (Real.sqrt 5)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    rcases mem_twoPointDirSetFinTwo.mp hmem with heq | heq <;>
      have hd := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1 0 - v.1 1)
        heq <;> simp at hd <;> linarith
  have hv_fr := pseudoRadialMap_mem_frontier
    isCDefinedBy_twoPointConvexificationFinTwo.isCPseudoCone.isPseudoCone
    (omegaCone_subset_omegaConeSet isCDefinedBy_twoPointConvexificationFinTwo.isCPseudoCone
      mem_omegaCone_posDiagUnitFinTwo)
  have hsum : (pseudoRadialMap twoPointConvexificationFinTwo posDiagUnitFinTwo) 0 +
      (pseudoRadialMap twoPointConvexificationFinTwo posDiagUnitFinTwo) 1 =
      3 * (Real.sqrt 5)⁻¹ := by
    rw [pseudoRadialMap_twoPointConvexificationFinTwo_posDiag]; simp; ring
  have hrad_mem : negDiagUnitFinTwo ∈
      radialGaussImage nonnegQuadrantFinTwo twoPointConvexificationFinTwo
        twoPointDirSetFinTwoᶜ :=
    mem_radialGaussImage.mpr ⟨posDiagUnitFinTwo, ⟨hv_not, mem_omegaCone_posDiagUnitFinTwo⟩,
      isPseudoOuterNormal_twoPointConvexificationFinTwo_negDiag hv_fr hsum⟩
  have hnot_fr : negDiagUnitFinTwo.1 ∉
      frontier (polarCone nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun hfr ↦ hfr.2 (mem_omegaDualCone.mp mem_omegaDualCone_negDiagUnitFinTwo)
  exact ⟨twoPointDirSetFinTwo_props.1, twoPointDirSetFinTwo_props.2.1,
    twoPointDirSetFinTwo_props.2.2, isCDefinedBy_twoPointConvexificationFinTwo,
    hrad_mem, hnot_fr, fun hsub ↦ hnot_fr (hsub hrad_mem)⟩

/-- Sharpness confirmation for `Lemma \ref{4.0a}`: `negDiagUnitFinTwo` belongs to
`singularDualDirections nonnegQuadrantFinTwo twoPointConvexificationFinTwo`, explaining why
`radialGaussImage_compl_subset_of_isCDefinedBy` holds once $\omega_K$ is adjoined. -/
theorem negDiagUnitFinTwo_mem_singularDualDirections_twoPointConvexification :
    negDiagUnitFinTwo ∈
      singularDualDirections nonnegQuadrantFinTwo twoPointConvexificationFinTwo := by
  have hK := isCDefinedBy_twoPointConvexificationFinTwo.isCPseudoCone
  have hrev : ∀ v ∈ twoPointDirSetFinTwo, pseudoRadialMap twoPointConvexificationFinTwo v ∈
      revSphericalImage twoPointConvexificationFinTwo {negDiagUnitFinTwo} := fun v hv ↦ by
    have hv_fr := pseudoRadialMap_mem_frontier hK.isPseudoCone
      (omegaCone_subset_omegaConeSet hK (twoPointDirSetFinTwo_props.2.2 hv))
    have hv_sum : (pseudoRadialMap twoPointConvexificationFinTwo v) 0 +
        (pseudoRadialMap twoPointConvexificationFinTwo v) 1 = 3 * (Real.sqrt 5)⁻¹ := by
      rw [pseudoRadialMap_def, pseudoRadialFun_twoPointConvexificationFinTwo hv, one_smul]
      exact twoPointDirSetFinTwo_sum hv
    exact (mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK
      (Set.singleton_subset_iff.mpr (subset_closure mem_omegaDualCone_negDiagUnitFinTwo))).mpr
      ⟨negDiagUnitFinTwo, rfl,
        isPseudoOuterNormal_twoPointConvexificationFinTwo_negDiag hv_fr hv_sum⟩
  refine ⟨mem_omegaDualCone_negDiagUnitFinTwo, fun hsub ↦ ?_⟩
  have h0 := congrArg (· 0)
    (hsub (hrev _ (mem_twoPointDirSetFinTwo.mpr (Or.inl rfl)))
      (hrev _ (mem_twoPointDirSetFinTwo.mpr (Or.inr rfl))))
  rw [pseudoRadialMap_def, pseudoRadialMap_def,
    pseudoRadialFun_twoPointConvexificationFinTwo (mem_twoPointDirSetFinTwo.mpr (Or.inl rfl)),
    pseudoRadialFun_twoPointConvexificationFinTwo (mem_twoPointDirSetFinTwo.mpr (Or.inr rfl)),
    one_smul, one_smul, oneTwoUnitFinTwo_zero, twoOneUnitFinTwo_zero] at h0
  have h5 : 0 < (Real.sqrt 5)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); linarith

end TwoPointCounterexamples

/-! ### Section 4: Joint non-vacuity witnesses for Theorems `T1.1` and `T6.1` -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for **Theorem 1.1 (`\ref{T1.1}`, sufficiency and repaired
necessity)**: `nonnegQuadrantFinTwo`, `nonnegQuadrantDualMeasure`, and the gauss image measure
`gaussImageMeasure _ _ twoPointConvexificationFinTwo` satisfy all standing and theorem
hypotheses simultaneously (`n = 2`, salient cone with nonempty interior, admissible `lam`,
internal `K`, `mu (omegaCone C)ᶜ = 0`, and `lam (omegaDualCone C) = mu (omegaCone C)`). -/
theorem theorem_T1_1_repaired_nonvacuity_witness :
    let C := nonnegQuadrantFinTwo
    let lam := nonnegQuadrantDualMeasure
    let K := twoPointConvexificationFinTwo
    let mu := gaussImageMeasure C lam K
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ((C : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) :
        ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient ∧
      (interior (C : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      IsGaussDualMeasure C lam ∧
      IsInternalCPseudoCone C K ∧
      mu (omegaCone C)ᶜ = 0 ∧
      lam (omegaDualCone C) = mu (omegaCone C) := by
  have hint_c : IsInternalCPseudoCone nonnegQuadrantFinTwo twoPointConvexificationFinTwo :=
    isInternalCPseudoCone_of_isCDefinedBy salient_nonnegQuadrantFinTwo
      twoPointDirSetFinTwo_props.1 twoPointDirSetFinTwo_props.2.1
      twoPointDirSetFinTwo_props.2.2 isCDefinedBy_twoPointConvexificationFinTwo
  refine ⟨by rw [finrank_finTwo], salient_nonnegQuadrantFinTwo,
    interior_nonnegQuadrantFinTwo_nonempty, isGaussDualMeasure_nonnegQuadrantDualMeasure, hint_c,
    gaussImageMeasure_compl_omegaCone nonnegQuadrantDualMeasure hint_c.isCPseudoCone, ?_⟩
  exact (gaussImageMeasure_omegaCone_eq_of_isInternal (by rw [finrank_finTwo])
    salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
    isGaussDualMeasure_nonnegQuadrantDualMeasure hint_c).symm

/-- The hyperbolic pseudo-cone $\{x \in \mathbb{R}^2 \mid x_0 \ge 0,\; x_1 \ge 0,\;
x_0 x_1 \ge 1\}$. -/
def hyperbolicQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1}

/-- Definitional unfolding of `hyperbolicQuadrantFinTwo`. -/
theorem hyperbolicQuadrantFinTwo_def :
    hyperbolicQuadrantFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1} := by
  rfl

@[simp, grind =]
theorem mem_hyperbolicQuadrantFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hyperbolicQuadrantFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1 := by
  rfl

/-- `hyperbolicQuadrantFinTwo` is a restricted `nonnegQuadrantFinTwo`-pseudo-cone. -/
theorem isRestrictedCPseudoCone_hyperbolicQuadrantFinTwo :
    IsRestrictedCPseudoCone nonnegQuadrantFinTwo hyperbolicQuadrantFinTwo := by
  have hcl : IsClosed hyperbolicQuadrantFinTwo :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter <|
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter <|
        isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous.mul
          (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hconv : Convex ℝ hyperbolicQuadrantFinTwo := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨by dsimp; nlinarith [hx.1, hy.1], by dsimp; nlinarith [hx.2.1, hy.2.1], ?_⟩
    have hprod : 4 ≤ (x 0 * y 1 + x 1 * y 0) ^ 2 := by
      have hsq : 0 ≤ (x 0 * y 1 - x 1 * y 0) ^ 2 := sq_nonneg _
      have h1 : 1 ≤ (x 0 * x 1) * (y 0 * y 1) :=
        one_mul (1 : ℝ) ▸ mul_le_mul hx.2.2 hy.2.2 zero_le_one
          (mul_nonneg hx.1 hx.2.1)
      linarith
    have hsum2 : 2 ≤ x 0 * y 1 + x 1 * y 0 := by
      nlinarith [mul_nonneg hx.1 hy.2.1, mul_nonneg hx.2.1 hy.1]
    change 1 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1)
    have hquad : a ^ 2 + b ^ 2 + 2 * a * b = 1 := by linear_combination (a + b + 1) * hab
    have h1 := mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hy.2.2 (sq_nonneg b)
    have h3 := mul_le_mul_of_nonneg_left hsum2 (mul_nonneg ha hb)
    linarith [show (a * x 0 + b * y 0) * (a * x 1 + b * y 1) =
      a ^ 2 * (x 0 * x 1) + b ^ 2 * (y 0 * y 1) + (a * b) * (x 0 * y 1 + x 1 * y 0) by ring]
  have hp : vecFinTwo 1 1 ∈ hyperbolicQuadrantFinTwo := by simp
  have hcp : IsCPseudoCone nonnegQuadrantFinTwo hyperbolicQuadrantFinTwo := by
    refine ⟨⟨⟨vecFinTwo 1 1, hp⟩, hcl, hconv,
      fun h0 ↦ by linarith [show (1 : ℝ) ≤ 0 * 0 from h0.2.2],
      fun y hy r hr ↦ ⟨by dsimp; nlinarith [hy.1, hr], by dsimp; nlinarith [hy.2.1, hr], by
        have hr2 : 1 ≤ r * r := by nlinarith [hr]
        have hxy : 1 ≤ r * r * (y 0 * y 1) :=
          one_mul (1 : ℝ) ▸ mul_le_mul hr2 hy.2.2 zero_le_one (by positivity)
        simp only [PiLp.smul_apply, smul_eq_mul]; exact hxy.trans_eq (by ring)⟩⟩, ?_⟩
    ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone, mem_nonnegQuadrantFinTwo]
    refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv x hx t ht ↦
        ⟨by dsimp; nlinarith [hx.1, hv.1, ht], by dsimp; nlinarith [hx.2.1, hv.2, ht], by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h1 : 0 ≤ t * (x 0 * v 1 + v 0 * x 1) :=
            mul_nonneg ht (add_nonneg (mul_nonneg hx.1 hv.2) (mul_nonneg hv.1 hx.2.1))
          have h2 : 0 ≤ t * t * (v 0 * v 1) :=
            mul_nonneg (mul_nonneg ht ht) (mul_nonneg hv.1 hv.2)
          have hexp : (x 0 + t * v 0) * (x 1 + t * v 1) =
              x 0 * x 1 + t * (x 0 * v 1 + v 0 * x 1) + t * t * (v 0 * v 1) := by ring
          linarith [hx.2.2]⟩⟩
    · by_contra hneg; push Not at hneg
      have h0 := (hv _ hp (-2 / v 0) (div_pos_of_neg_of_neg (by norm_num) hneg).le).1
      change 0 ≤ 1 + (-2 / v 0) * v 0 at h0; rw [div_mul_cancel₀ _ hneg.ne] at h0; linarith
    · by_contra hneg; push Not at hneg
      have h1 := (hv _ hp (-2 / v 1) (div_pos_of_neg_of_neg (by norm_num) hneg).le).2.1
      change 0 ≤ 1 + (-2 / v 1) * v 1 at h1; rw [div_mul_cancel₀ _ hneg.ne] at h1; linarith
  refine isRestrictedCPseudoCone_iff.mpr ⟨hcp, fun y u hnor ↦ ?_⟩
  have hyK : y ∈ hyperbolicQuadrantFinTwo := hcp.isClosed.frontier_subset hnor.mem_frontier
  have hy0 : 0 < y 0 := lt_of_le_of_ne hyK.1 fun h0 ↦ by
    have hmul := hyK.2.2; rw [← h0, zero_mul] at hmul; linarith
  have hy1 : 0 < y 1 := lt_of_le_of_ne hyK.2.1 fun h1 ↦ by
    have hmul := hyK.2.2; rw [← h1, mul_zero] at hmul; linarith
  have huP := mem_polarCone_nonnegQuadrantFinTwo_iff.mp (hnor.mem_polarCone hcp)
  have htest1 : vecFinTwo (2 * y 0) (y 1 / 2) ∈ hyperbolicQuadrantFinTwo := by
    simp only [mem_hyperbolicQuadrantFinTwo, vecFinTwo_zero, vecFinTwo_one]
    exact ⟨by positivity, by positivity, by linarith [hyK.2.2]⟩
  have htest2 : vecFinTwo (y 0 / 2) (2 * y 1) ∈ hyperbolicQuadrantFinTwo := by
    simp only [mem_hyperbolicQuadrantFinTwo, vecFinTwo_zero, vecFinTwo_one]
    exact ⟨by positivity, by positivity, by linarith [hyK.2.2]⟩
  have hle1 := hnor.inner_sub_le htest1
  have hle2 := hnor.inner_sub_le htest2
  rw [inner_finTwo, PiLp.sub_apply, PiLp.sub_apply, vecFinTwo_zero, vecFinTwo_one] at hle1 hle2
  have hu0 : u 0 < 0 := lt_of_le_of_ne huP.1 fun h0 ↦ by
    have hu1_ge : 0 ≤ u 1 := by
      have hneg : -(y 1 / 2) * u 1 ≤ 0 := by
        rw [h0] at hle1
        linarith [show (2 * y 0 - y 0) * 0 + (y 1 / 2 - y 1) * u 1 = -(y 1 / 2) * u 1 by ring]
      nlinarith [half_pos hy1]
    have hu1 : u 1 = 0 := le_antisymm huP.2 hu1_ge
    have hn : ‖u‖ = 1 := hnor.norm_eq_one
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) ((hn.symm.trans (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two])).symm)
      rw [Real.sq_sqrt (by positivity), one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [h0, hu1] at hsq; norm_num at hsq
  have hu1 : u 1 < 0 := lt_of_le_of_ne huP.2 fun h1 ↦ by
    have hu0_ge : 0 ≤ u 0 := by
      have hneg : -(y 0 / 2) * u 0 ≤ 0 := by
        rw [h1] at hle2
        linarith [show (y 0 / 2 - y 0) * u 0 + (2 * y 1 - y 1) * 0 = -(y 0 / 2) * u 0 by ring]
      nlinarith [half_pos hy0]
    have hu0_eq : u 0 = 0 := le_antisymm huP.1 hu0_ge
    have hn : ‖u‖ = 1 := hnor.norm_eq_one
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) ((hn.symm.trans (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two])).symm)
      rw [Real.sq_sqrt (by positivity), one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [hu0_eq, h1] at hsq; norm_num at hsq
  let hus : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨u, mem_sphere_zero_iff_norm.mpr hnor.norm_eq_one⟩
  exact mem_omegaDualCone.mp (mem_omegaDualCone_of_neg (u := hus) hu0 hu1)

/-- Joint non-vacuity witness for **Theorem 6.1 (`\ref{T6.1}`)**: `nonnegQuadrantFinTwo`,
`nonnegQuadrantDualMeasure`, and the distinct restricted pseudo-cones `K = hyperbolicQuadrantFinTwo`
and `L = (2 : ℝ) • hyperbolicQuadrantFinTwo` satisfy all hypotheses of
`isCPseudoCone_smul_eq_of_gaussImageMeasure_eq`. -/
theorem theorem_T6_1_nonvacuity_witness :
    let C := nonnegQuadrantFinTwo
    let lam := nonnegQuadrantDualMeasure
    let K := hyperbolicQuadrantFinTwo
    let L := (2 : ℝ) • hyperbolicQuadrantFinTwo
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ((C : PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) :
        ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient ∧
      (interior (C : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      IsGaussDualMeasure C lam ∧
      (∀ U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        IsOpen U → U.Nonempty → U ⊆ omegaDualCone C → 0 < lam U) ∧
      IsRestrictedCPseudoCone C K ∧
      IsRestrictedCPseudoCone C L ∧
      gaussImageMeasure C lam K = gaussImageMeasure C lam L ∧
      K ≠ L := by
  have hK := isRestrictedCPseudoCone_hyperbolicQuadrantFinTwo
  have hL : IsRestrictedCPseudoCone nonnegQuadrantFinTwo
      ((2 : ℝ) • hyperbolicQuadrantFinTwo) := hK.smul_pos (by norm_num)
  have hmeas := gaussImageMeasure_smul_pos (by rw [finrank_finTwo]) salient_nonnegQuadrantFinTwo
    interior_nonnegQuadrantFinTwo_nonempty isGaussDualMeasure_nonnegQuadrantDualMeasure
    hK.isCPseudoCone (by norm_num : (0 : ℝ) < 2)
  have hne : hyperbolicQuadrantFinTwo ≠ (2 : ℝ) • hyperbolicQuadrantFinTwo := fun heq ↦ by
    have hmem : vecFinTwo 1 1 ∈ (2 : ℝ) • hyperbolicQuadrantFinTwo := heq ▸ (by simp)
    obtain ⟨z, hz, hzeq⟩ := hmem
    have hz0 : 2 * z 0 = 1 := congrArg (· 0) hzeq
    have hz1 : 2 * z 1 = 1 := congrArg (· 1) hzeq
    nlinarith [hz.2.2]
  exact ⟨by rw [finrank_finTwo], salient_nonnegQuadrantFinTwo,
    interior_nonnegQuadrantFinTwo_nonempty, isGaussDualMeasure_nonnegQuadrantDualMeasure,
    fun _ hUo hUne hUsub ↦ nonnegQuadrantDualMeasure_pos_of_open_subset hUo hUne hUsub,
    hK, hL, hmeas.symm, hne⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_06005
