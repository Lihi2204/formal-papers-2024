module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10190.ClosingWinding

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The $9$-Quasiconformal Closing Map $\beta$ in $\mathbb{R}^3$

This module formalizes Lemma 5 of Burkart, Fletcher, and Nicks
(*Interpolating quasiregular power mappings*, `arXiv:2411.10190`), assembling the closing map
$\beta = \mu \circ \nu \circ \mu$ from the Möbius inversion `closingMu` and angle-tripling map
`closingNu` of `Papers.arxiv_2411_10190.ClosingWinding`. We establish its explicit unit-sphere
formula, reflection symmetry across $\{x_3 = 0\}$ (eq. (7)), identity outside
$X$ (eq. (8)), global $3$-Lipschitz extension to $\{\lVert x \rVert \ge 1\}$, geometric
$9$-quasiconformality, analytic $(9, 3)$-quasiregularity, norm containment inside $A(1, e^3)$,
and surjectivity onto the closed unit disc and slit ball.

## Main declarations

- `Papers.arxiv_2411_10190.closingBeta`, `closingBeta_closingCenter`,
  `closingBeta_of_norm_eq_one`, `closingBeta_reflect_z`, `closingBeta_eq_id_of_notMem_X`,
  `lipschitzOnWith_closingBeta`, `locallyLipschitzOn_closingBeta`, `continuousOn_closingBeta`,
  `isQuasiconformalMapOn_closingBeta`, `isQuasiregularOn_closingBeta`,
  `closingSupportX_subset_ring`, `closingSupportX_disjoint_z_eq_zero`,
  `closingBeta_mem_twoBalls_of_mem_X`, `closingBeta_norm_lt_of_mem_X`,
  `closingBeta_norm_le_exp_three`, `closingBeta_image_sphere_eq_disc`,
  `closingBeta_surj_ball_sdiff_disc`.

## Source correspondence

- `BFN_interp.tex`:
  - Lemma 5: `closingBeta`, `isQuasiconformalMapOn_closingBeta`,
    `isQuasiregularOn_closingBeta`, `continuousOn_closingBeta`, `lipschitzOnWith_closingBeta`,
    `locallyLipschitzOn_closingBeta`, `closingBeta_of_norm_eq_one`,
    `closingBeta_eq_id_of_notMem_X`.
  - eq. (7): `closingBeta_reflect_z`.
  - eq. (8): `closingSupportX_subset_ring`, `closingSupportX_disjoint_z_eq_zero`,
    `closingBeta_mem_twoBalls_of_mem_X`, `closingBeta_norm_le_exp_three`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_10190

section Helpers

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_fin3]; simp

private lemma fin3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma locallyLipschitzOn_of_lipschitzOnWith {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hf : LipschitzOnWith K f s) :
    LocallyLipschitzOn s f := fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, hf⟩

end Helpers

section ClosingBeta

/-- The $9$-quasiconformal closing map $\beta = \mu \circ \nu \circ \mu$ on $\mathbb{R}^3$. -/
noncomputable def closingBeta (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  closingMu (closingNu (closingMu x))

/-- `closingBeta` fixes `closingCenter`. -/
@[simp] theorem closingBeta_closingCenter : closingBeta closingCenter = closingCenter := by
  simp only [closingBeta, closingMu_eq_closingCenter_iff.mpr rfl, closingNu_closingCenter]

/-- On the unit sphere $\lVert x \rVert = 1$,
$\beta(x_0, x_1, x_2) = (x_0 / (1 + |x_2|),\; x_1 / (1 + |x_2|),\; 0)$. -/
theorem closingBeta_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    closingBeta x = WithLp.toLp 2 ![x 0 / (1 + |x 2|), x 1 / (1 + |x 2|), 0] := by
  by_cases hne : x = closingCenter
  · subst hne; rw [closingBeta_closingCenter]; apply fin3_ext <;> simp
  · have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← norm_sq_fin3, hx, one_pow]
    have hden_pos : 0 < ‖x - closingCenter‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have h1x0_pos : 0 < 1 - x 0 := by
      have : ‖x - closingCenter‖ ^ 2 = 2 * (1 - x 0) := by
        rw [norm_sq_fin3]; simp only [PiLp.sub_apply, closingCenter_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, sub_zero]; linarith
      linarith
    have hmu := closingMu_of_norm_eq_one hx hne
    have hnu : closingNu (closingMu x) =
        WithLp.toLp 2 ![-|x 2| / (1 - x 0), x 1 / (1 - x 0), 0] := by
      rw [closingNu_boundary (by rw [hmu]; rfl)]
      apply fin3_ext
      · change -|(closingMu x) 2| = -|x 2| / (1 - x 0)
        rw [hmu]; change -|x 2 / (1 - x 0)| = _
        rw [abs_div, abs_of_pos h1x0_pos, neg_div]
      · rw [hmu]; rfl
      · rfl
    let y := closingNu (closingMu x)
    have hy0 : y 0 = -|x 2| / (1 - x 0) := by dsimp only [y]; rw [hnu]; rfl
    have hy1 : y 1 = x 1 / (1 - x 0) := by dsimp only [y]; rw [hnu]; rfl
    have hy2 : y 2 = 0 := by dsimp only [y]; rw [hnu]; rfl
    have h1abs : 0 < 1 + |x 2| := by linarith [abs_nonneg (x 2)]
    have hDy : ‖y - closingCenter‖ ^ 2 = 2 * (1 + |x 2|) / (1 - x 0) := by
      rw [norm_sq_fin3]; change (y 0 - 1) ^ 2 + (y 1 - 0) ^ 2 + (y 2 - 0) ^ 2 = _
      rw [hy0, hy1, hy2]
      have hsq : |x 2| ^ 2 = x 2 ^ 2 := sq_abs (x 2)
      field_simp [h1x0_pos.ne']; linear_combination hsq + hnorm
    change closingMu y = _; rw [closingMu_apply, hDy]
    apply fin3_ext
    · change 1 + 2 / (2 * (1 + |x 2|) / (1 - x 0)) * (y 0 - 1) = x 0 / (1 + |x 2|)
      rw [hy0]; field_simp [h1x0_pos.ne', h1abs.ne']; ring
    · change 0 + 2 / (2 * (1 + |x 2|) / (1 - x 0)) * (y 1 - 0) = x 1 / (1 + |x 2|)
      rw [hy1]; field_simp [h1x0_pos.ne', h1abs.ne']; ring
    · change 0 + 2 / (2 * (1 + |x 2|) / (1 - x 0)) * (y 2 - 0) = 0
      rw [hy2]; ring

/-- Reflection symmetry on the unit sphere: for $\lVert x \rVert = 1$,
$\beta(x_0, x_1, x_2) = \beta(x_0, x_1, -x_2)$. -/
theorem closingBeta_reflect_z {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    closingBeta x = closingBeta (WithLp.toLp 2 ![x 0, x 1, -x 2]) := by
  have hx' : ‖(WithLp.toLp 2 ![x 0, x 1, -x 2] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_fin3]
    have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← norm_sq_fin3, hx, one_pow]
    change x 0 ^ 2 + x 1 ^ 2 + (-x 2) ^ 2 = 1 ^ 2; linarith
  rw [closingBeta_of_norm_eq_one hx, closingBeta_of_norm_eq_one hx']
  apply fin3_ext <;> simp

/-- On $\{\lVert x \rVert \ge 1\} \setminus X$, `closingBeta` equals the identity. -/
theorem closingBeta_eq_id_of_notMem_X {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 ≤ ‖x‖)
    (hxX : x ∉ closingSupportX) : closingBeta x = x := by
  by_cases hne : x = closingCenter
  · subst hne; exact closingBeta_closingCenter
  · have hnot2 : x ∉ ball (WithLp.toLp 2 ![0, 0, 1]) (Real.sqrt 2) ∪
        ball (WithLp.toLp 2 ![0, 0, -1]) (Real.sqrt 2) :=
      fun h ↦ hxX ⟨h, by simp only [mem_ball, dist_zero_right, not_lt]; exact hx⟩
    have hwedge : |(closingMu x) 2| ≤ (closingMu x) 0 := by
      linarith [(closingMu_wedge_iff hne).mpr hnot2]
    rw [closingBeta, closingNu_of_wedge hwedge, closingMu_involutive]

private lemma closingNu_first_coord_le {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 ≤ w 0) :
    (closingNu w) 0 ≤ w 0 := by
  by_cases hwedge : |w 2| ≤ w 0
  · rw [closingNu_of_wedge hwedge]
  · have hlt : w 0 < |w 2| := not_le.mp hwedge
    have hpos : 0 < w 0 ^ 2 + w 2 ^ 2 := by
      have : 0 < |w 2| := hw.trans_lt hlt; nlinarith [sq_abs (w 2), sq_nonneg (w 0)]
    rw [show closingNu w = _ from ite_eq_right hwedge]
    change |w 2| * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) ≤ w 0
    rw [div_le_iff₀ hpos, ← sq_abs (w 2)]
    have hfac : 0 ≤ (|w 2| - w 0) ^ 2 * (|w 2| + w 0) + 2 * |w 2| * w 0 * (|w 2| - w 0) :=
      add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
        (mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le))
    have hid : w 0 * (w 0 ^ 2 + |w 2| ^ 2) - |w 2| * (3 * w 0 ^ 2 - |w 2| ^ 2) =
        (|w 2| - w 0) ^ 2 * (|w 2| + w 0) + 2 * |w 2| * w 0 * (|w 2| - w 0) := by ring
    linarith

private lemma dist_closingNu_center_ge {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 ≤ w 0) :
    dist w closingCenter ≤ dist (closingNu w) closingCenter := by
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_fin3, dist_sq_fin3, closingNu_apply_one]
  simp only [closingCenter_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_zero]
  linarith [closingNu_sq_add_sq w, closingNu_first_coord_le hw]

/-- `closingBeta` is globally $3$-Lipschitz on $\{\lVert x \rVert \ge 1\}$. -/
theorem lipschitzOnWith_closingBeta :
    LipschitzOnWith 3 closingBeta {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖x‖} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hcenter : ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      dist (closingBeta x) closingCenter ≤ dist x closingCenter := fun x hx ↦ by
    by_cases hne : x = closingCenter
    · subst hne; simp
    · have hdw_pos : 0 < dist (closingMu x) closingCenter :=
        dist_pos.mpr (closingMu_eq_closingCenter_iff.not.mpr hne)
      rw [closingBeta, dist_closingMu_center]
      calc 2 / dist (closingNu (closingMu x)) closingCenter
          ≤ 2 / dist (closingMu x) closingCenter := div_le_div_of_nonneg_left zero_le_two hdw_pos
            (dist_closingNu_center_ge ((closingMu_one_le_norm_iff hne).mp hx))
        _ = dist x closingCenter := by
            rw [dist_closingMu_center]; field_simp [dist_ne_zero.mpr hne]
  intro x₁ hx₁ x₂ hx₂
  by_cases h1 : x₁ = closingCenter
  · subst h1; rw [closingBeta_closingCenter, dist_comm, dist_comm closingCenter]
    calc dist (closingBeta x₂) closingCenter ≤ dist x₂ closingCenter := hcenter x₂ hx₂
      _ ≤ (3 : ℝ≥0) * dist x₂ closingCenter := by
          norm_num; linarith [dist_nonneg (x := x₂) (y := closingCenter)]
  · by_cases h2 : x₂ = closingCenter
    · subst h2; rw [closingBeta_closingCenter]
      calc dist (closingBeta x₁) closingCenter ≤ dist x₁ closingCenter := hcenter x₁ hx₁
        _ ≤ (3 : ℝ≥0) * dist x₁ closingCenter := by
            norm_num; linarith [dist_nonneg (x := x₁) (y := closingCenter)]
    · let w₁ := closingMu x₁; let w₂ := closingMu x₂
      let y₁ := closingNu w₁; let y₂ := closingNu w₂
      have hw₁0 : 0 ≤ w₁ 0 := (closingMu_one_le_norm_iff h1).mp hx₁
      have hw₂0 : 0 ≤ w₂ 0 := (closingMu_one_le_norm_iff h2).mp hx₂
      have hdx₁ : 0 < dist x₁ closingCenter := dist_pos.mpr h1
      have hdx₂ : 0 < dist x₂ closingCenter := dist_pos.mpr h2
      have hge₁ := dist_closingNu_center_ge hw₁0
      have hge₂ := dist_closingNu_center_ge hw₂0
      have hdy₁ : 0 < dist y₁ closingCenter :=
        (dist_pos.mpr (closingMu_eq_closingCenter_iff.not.mpr h1)).trans_le hge₁
      have hdy₂ : 0 < dist y₂ closingCenter :=
        (dist_pos.mpr (closingMu_eq_closingCenter_iff.not.mpr h2)).trans_le hge₂
      have hdist_β : dist (closingBeta x₁) (closingBeta x₂) =
          2 / (dist y₁ closingCenter * dist y₂ closingCenter) * dist y₁ y₂ := by
        simpa only [closingBeta, closingMu_def, w₁, w₂, y₁, y₂, Real.sq_sqrt zero_le_two] using
          EuclideanGeometry.dist_inversion_inversion (dist_pos.mp hdy₁) (dist_pos.mp hdy₂)
            (Real.sqrt 2)
      have hdist_w : dist w₁ w₂ =
          2 / (dist x₁ closingCenter * dist x₂ closingCenter) * dist x₁ x₂ := by
        simpa only [w₁, w₂, closingMu_def, Real.sq_sqrt zero_le_two] using
          EuclideanGeometry.dist_inversion_inversion h1 h2 (Real.sqrt 2)
      have hlip_y : dist y₁ y₂ ≤ (3 : ℝ) * dist w₁ w₂ := by
        simpa using (lipschitzOnWith_iff_dist_le_mul.mp lipschitzOnWith_closingNu) w₁ hw₁0 w₂ hw₂0
      have hprod₁ : dist w₁ closingCenter * dist x₁ closingCenter = 2 := by
        rw [show dist w₁ closingCenter = 2 / dist x₁ closingCenter from dist_closingMu_center x₁]
        exact div_mul_cancel₀ 2 hdx₁.ne'
      have hprod₂ : dist w₂ closingCenter * dist x₂ closingCenter = 2 := by
        rw [show dist w₂ closingCenter = 2 / dist x₂ closingCenter from dist_closingMu_center x₂]
        exact div_mul_cancel₀ 2 hdx₂.ne'
      rw [hdist_β]
      calc 2 / (dist y₁ closingCenter * dist y₂ closingCenter) * dist y₁ y₂
          ≤ 2 / (dist y₁ closingCenter * dist y₂ closingCenter) * ((3 : ℝ) * dist w₁ w₂) :=
            mul_le_mul_of_nonneg_left hlip_y (by positivity)
        _ = 3 * (dist w₁ closingCenter / dist y₁ closingCenter) *
              (dist w₂ closingCenter / dist y₂ closingCenter) * dist x₁ x₂ := by
            rw [hdist_w]
            have h12 : dist w₁ closingCenter * dist w₂ closingCenter *
                (dist x₁ closingCenter * dist x₂ closingCenter) = 4 := by
              calc _ = (dist w₁ closingCenter * dist x₁ closingCenter) *
                    (dist w₂ closingCenter * dist x₂ closingCenter) := by ring
                _ = 4 := by rw [hprod₁, hprod₂]; norm_num
            field_simp [hdy₁.ne', hdy₂.ne', hdx₁.ne', hdx₂.ne']
            linear_combination -dist x₁ x₂ * h12
        _ ≤ 3 * 1 * 1 * dist x₁ x₂ := by
            have hmul := mul_le_mul ((div_le_one hdy₁).mpr hge₁) ((div_le_one hdy₂).mpr hge₂)
              (by positivity) zero_le_one
            nlinarith [dist_nonneg (x := x₁) (y := x₂)]
        _ = (3 : ℝ≥0) * dist x₁ x₂ := by norm_num

/-- `closingBeta` is locally Lipschitz on $\{\lVert x \rVert \ge 1\}$. -/
theorem locallyLipschitzOn_closingBeta :
    LocallyLipschitzOn {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖x‖} closingBeta :=
  locallyLipschitzOn_of_lipschitzOnWith lipschitzOnWith_closingBeta

/-- `closingBeta` extends continuously to $\{\lVert x \rVert \ge 1\}$. -/
theorem continuousOn_closingBeta :
    ContinuousOn closingBeta {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖x‖} :=
  lipschitzOnWith_closingBeta.continuousOn

/-- `closingBeta` is a geometric $9$-quasiconformal map from
$\{x \in \mathbb{R}^3 : \lVert x \rVert > 1\}$ onto
$\mathbb{R}^3 \setminus \mathrm{closedUnitDisc}$. -/
theorem isQuasiconformalMapOn_closingBeta :
    IsQuasiconformalMapOn 9 closingBeta
      {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖} (univ \ closedUnitDisc) := by
  let U2 : Set (EuclideanSpace ℝ (Fin 3)) := {w | 0 < w 0} \ {closingCenter}
  let U3 : Set (EuclideanSpace ℝ (Fin 3)) :=
    (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) \ {closingCenter}
  have hU2_open : IsOpen U2 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).sdiff isClosed_singleton
  have himg : closingNu '' U2 = U3 := by
    ext y; constructor
    · rintro ⟨w, ⟨hw0, hwne⟩, rfl⟩
      refine ⟨bijOn_closingNu.mapsTo hw0, fun hEq ↦ hwne ?_⟩
      exact bijOn_closingNu.injOn hw0 (by norm_num) (hEq.trans closingNu_closingCenter.symm)
    · rintro ⟨hyV, hyne⟩
      obtain ⟨w, hw0, rfl⟩ := bijOn_closingNu.surjOn hyV
      refine ⟨w, ⟨hw0, fun hEq ↦ hyne ?_⟩, rfl⟩
      rw [mem_singleton_iff.mp hEq, closingNu_closingCenter]; rfl
  have hnu_res : IsQuasiconformalMapOn 9 closingNu U2 U3 :=
    himg ▸ isQuasiconformalMapOn_closingNu.restrict_open sdiff_subset hU2_open
  have hcomp : IsQuasiconformalMapOn (1 * 9 * 1) (closingMu ∘ closingNu ∘ closingMu)
      {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖} (univ \ closedUnitDisc) :=
    (isQuasiconformalMapOn_closingMu_ext.comp hnu_res).comp isQuasiconformalMapOn_closingMu_slit
  rw [one_mul, mul_one] at hcomp
  exact hcomp.congr fun _ _ ↦ rfl

/-- `closingBeta` is analytically $(9, 3)$-quasiregular on
$\{x \in \mathbb{R}^3 : \lVert x \rVert > 1\}$. -/
theorem isQuasiregularOn_closingBeta :
    IsQuasiregularOn 9 3 closingBeta {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖} := by
  obtain ⟨_, _, dfNu, hdfNu⟩ := closingNu_fderiv_off_null
  let Z : Set (EuclideanSpace ℝ (Fin 3)) :=
    sphere (WithLp.toLp 2 ![0, 0, 1]) (Real.sqrt 2) ∪
      sphere (WithLp.toLp 2 ![0, 0, -1]) (Real.sqrt 2)
  have hZ0 : volume Z = 0 :=
    measure_union_null (Measure.addHaar_sphere volume _ _) (Measure.addHaar_sphere volume _ _)
  have hR : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  refine isQuasiregularOn_of_locallyLipschitzOn_off_null_equiv (Z := Z) (by norm_num)
    (by norm_num) (isOpen_lt continuous_const continuous_norm)
    (locallyLipschitzOn_closingBeta.mono fun _ (h : 1 < _) ↦ le_of_lt h) hZ0 fun x ⟨hx1, hxZ⟩ ↦ ?_
  have hx1' : 1 < ‖x‖ := hx1
  have hxne : x ≠ closingCenter := fun hEq ↦ by rw [hEq, norm_closingCenter] at hx1'; linarith
  let w := closingMu x
  have hw0 : 0 < w 0 := (closingMu_one_lt_norm_iff hxne).mp hx1'
  have hwne : w ≠ closingCenter := closingMu_eq_closingCenter_iff.not.mpr hxne
  have hwZ : w ∉ {z : EuclideanSpace ℝ (Fin 3) | z 0 = z 2} ∪ {z | z 0 = -z 2} := by
    have hden : 0 < ‖x - closingCenter‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxne)
    rintro (h | h)
    · have hw02 : w 0 = w 2 := h
      have hsub := closingMu_zero_sub_two hxne
      have h0 : (dist x (WithLp.toLp 2 ![0, 0, 1]) ^ 2 - 2) / ‖x - closingCenter‖ ^ 2 = 0 := by
        linarith
      have hsq : dist x (WithLp.toLp 2 ![0, 0, 1]) ^ 2 = 2 := by
        rcases div_eq_zero_iff.mp h0 with h1 | h2 <;> linarith
      exact hxZ (Or.inl (by rw [mem_sphere, ← Real.sqrt_sq dist_nonneg, hsq]))
    · have hw02 : w 0 = -w 2 := h
      have hadd := closingMu_zero_add_two hxne
      have h0 : (dist x (WithLp.toLp 2 ![0, 0, -1]) ^ 2 - 2) / ‖x - closingCenter‖ ^ 2 = 0 := by
        linarith
      have hsq : dist x (WithLp.toLp 2 ![0, 0, -1]) ^ 2 = 2 := by
        rcases div_eq_zero_iff.mp h0 with h1 | h2 <;> linarith
      exact hxZ (Or.inr (by rw [mem_sphere, ← Real.sqrt_sq dist_nonneg, hsq]))
  let y := closingNu w
  have hyne : y ≠ closingCenter := fun hEq ↦ hwne <|
    bijOn_closingNu.injOn hw0 (by norm_num) (hEq.trans closingNu_closingCenter.symm)
  obtain ⟨hnu_fd, hnu_det, hnu_out, hnu_in⟩ := hdfNu w ⟨hw0, hwZ⟩
  let e1 := EuclideanGeometry.inversionFDerivEquiv closingCenter x (Real.sqrt 2) hR hxne
  let e2 := dfNu w
  let e3 := EuclideanGeometry.inversionFDerivEquiv closingCenter y (Real.sqrt 2) hR hyne
  let df := (e1.trans e2).trans e3
  have hmu1_fd : HasFDerivAt closingMu
      (e1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x :=
    EuclideanGeometry.hasFDerivAt_inversionFDerivEquiv closingCenter x (Real.sqrt 2) hR hxne
  have hmu3_fd : HasFDerivAt closingMu
      (e3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) y :=
    EuclideanGeometry.hasFDerivAt_inversionFDerivEquiv closingCenter y (Real.sqrt 2) hR hyne
  have hdet1 : e1.toLinearMap.det < 0 := by
    change (e1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap.det < 0
    rw [← hmu1_fd.fderiv]
    exact EuclideanGeometry.det_fderiv_inversion_neg hR hxne
  have hdet3 : e3.toLinearMap.det < 0 := by
    change (e3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap.det < 0
    rw [← hmu3_fd.fderiv]
    exact EuclideanGeometry.det_fderiv_inversion_neg hR hyne
  have hdet : 0 < (df : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
    have hcomp : (df : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        e3.toLinearMap.comp (e2.toLinearMap.comp e1.toLinearMap) :=
      LinearMap.ext fun _ ↦ rfl
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp]
    have h13 : 0 < e3.toLinearMap.det * e1.toLinearMap.det :=
      mul_pos_of_neg_of_neg hdet3 hdet1
    nlinarith
  have hout : df.outerDilatation ≤ 9 := by
    calc df.outerDilatation ≤ (e1.trans e2).outerDilatation * e3.outerDilatation :=
          ContinuousLinearEquiv.outerDilatation_trans_le _ _
      _ ≤ (e1.outerDilatation * e2.outerDilatation) * e3.outerDilatation :=
          mul_le_mul_of_nonneg_right (ContinuousLinearEquiv.outerDilatation_trans_le _ _)
            e3.outerDilatation_nonneg
      _ = e2.outerDilatation := by
          simp only [e1, e3, EuclideanGeometry.outerDilatation_inversionFDerivEquiv, one_mul,
            mul_one]
      _ ≤ 9 := hnu_out
  have hin : df.innerDilatation ≤ 3 := by
    calc df.innerDilatation ≤ (e1.trans e2).innerDilatation * e3.innerDilatation :=
          ContinuousLinearEquiv.innerDilatation_trans_le _ _
      _ ≤ (e1.innerDilatation * e2.innerDilatation) * e3.innerDilatation :=
          mul_le_mul_of_nonneg_right (ContinuousLinearEquiv.innerDilatation_trans_le _ _)
            e3.innerDilatation_nonneg
      _ = e2.innerDilatation := by
          simp only [e1, e3, EuclideanGeometry.innerDilatation_inversionFDerivEquiv, one_mul,
            mul_one]
      _ ≤ 3 := hnu_in
  have hfd_comp : HasFDerivAt closingBeta
      (df : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x := by
    have hclm : (df : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (e3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          ((e2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
            (e1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rw [hclm]
    change HasFDerivAt (closingMu ∘ (closingNu ∘ closingMu)) _ x
    exact hmu3_fd.comp x (hnu_fd.comp x hmu1_fd)
  exact ⟨df, hfd_comp, hdet, hout, hin⟩

private lemma norm_lt_one_add_sqrt_two_of_mem_twoBalls {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ ball (WithLp.toLp 2 ![0, 0, 1]) (Real.sqrt 2) ∪
      ball (WithLp.toLp 2 ![0, 0, -1]) (Real.sqrt 2)) :
    ‖z‖ < 1 + Real.sqrt 2 := by
  have hstep : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 → z ∈ ball p (Real.sqrt 2) →
      ‖z‖ < 1 + Real.sqrt 2 := fun p hp hball ↦ by
    rw [mem_ball, dist_eq_norm] at hball
    calc ‖z‖ = ‖(z - p) + p‖ := by simp
      _ ≤ ‖z - p‖ + ‖p‖ := norm_add_le _ _
      _ < 1 + Real.sqrt 2 := by rw [hp]; linarith
  rcases hz with h | h <;> exact hstep _
    (by refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_; rw [norm_sq_fin3]; norm_num) h

private lemma one_add_sqrt_two_le_exp_three : 1 + Real.sqrt 2 ≤ Real.exp 3 := by
  have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith [Real.add_one_le_exp (3 : ℝ)]

/-- The support set $X$ lies inside the closed annulus $\{1 \le \lVert x \rVert \le e^3\}$. -/
theorem closingSupportX_subset_ring :
    closingSupportX ⊆ {x : EuclideanSpace ℝ (Fin 3) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp 3} := fun x hx ↦
  ⟨by have hnb := hx.2; simp only [mem_ball, dist_zero_right, not_lt] at hnb; exact hnb,
    (norm_lt_one_add_sqrt_two_of_mem_twoBalls hx.1).le.trans one_add_sqrt_two_le_exp_three⟩

/-- Every point of the support set $X$ has nonzero third coordinate $x_2 \ne 0$. -/
theorem closingSupportX_disjoint_z_eq_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closingSupportX) : x 2 ≠ 0 := by
  intro hz
  have h1 : 1 ≤ ‖x‖ := (closingSupportX_subset_ring hx).1
  have hsq1 : 1 ≤ x 0 ^ 2 + x 1 ^ 2 := by
    have : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    rw [norm_sq_fin3, hz] at this; linarith
  rcases hx.1 with hb | hb
  · rw [mem_ball] at hb
    have hd : dist x (WithLp.toLp 2 ![0, 0, 1]) ^ 2 < 2 := by
      have := pow_lt_pow_left₀ hb dist_nonneg two_ne_zero
      rwa [Real.sq_sqrt two_pos.le] at this
    rw [dist_sq_fin3, hz] at hd; simp at hd; linarith
  · rw [mem_ball] at hb
    have hd : dist x (WithLp.toLp 2 ![0, 0, -1]) ^ 2 < 2 := by
      have := pow_lt_pow_left₀ hb dist_nonneg two_ne_zero
      rwa [Real.sq_sqrt two_pos.le] at this
    rw [dist_sq_fin3, hz] at hd; simp at hd; linarith

/-- `closingBeta` maps the support set $X$ into
$B((0, 0, 1), \sqrt{2}) \cup B((0, 0, -1), \sqrt{2})$. -/
theorem closingBeta_mem_twoBalls_of_mem_X {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closingSupportX) :
    closingBeta x ∈ ball (WithLp.toLp 2 ![0, 0, 1]) (Real.sqrt 2) ∪
      ball (WithLp.toLp 2 ![0, 0, -1]) (Real.sqrt 2) := by
  have hxne : x ≠ closingCenter := by
    rintro rfl
    rcases hx.1 with h | h
    · rw [mem_ball] at h
      have hsq : dist closingCenter (WithLp.toLp 2 ![0, 0, 1]) ^ 2 = 2 := by
        rw [dist_sq_fin3]; norm_num
      have : dist closingCenter (WithLp.toLp 2 ![0, 0, 1]) = Real.sqrt 2 := by
        rw [← Real.sqrt_sq dist_nonneg, hsq]
      linarith
    · rw [mem_ball] at h
      have hsq : dist closingCenter (WithLp.toLp 2 ![0, 0, -1]) ^ 2 = 2 := by
        rw [dist_sq_fin3]; norm_num
      have : dist closingCenter (WithLp.toLp 2 ![0, 0, -1]) = Real.sqrt 2 := by
        rw [← Real.sqrt_sq dist_nonneg, hsq]
      linarith
  have hx1 : 1 ≤ ‖x‖ := by
    have hnb := hx.2; simp only [mem_ball, dist_zero_right, not_lt] at hnb; exact hnb
  have hw0 : 0 ≤ (closingMu x) 0 := (closingMu_one_le_norm_iff hxne).mp hx1
  have hwlt : (closingMu x) 0 < |(closingMu x) 2| := by
    by_contra hle; push Not at hle
    exact (closingMu_wedge_iff hxne).mp (sub_nonneg.mpr hle) hx.1
  have hylt : (closingNu (closingMu x)) 0 < |(closingNu (closingMu x)) 2| :=
    closingNu_out_wedge hw0 hwlt
  have hyne : closingNu (closingMu x) ≠ closingCenter := fun hEq ↦ by
    rw [hEq] at hylt; norm_num at hylt
  have hβne : closingBeta x ≠ closingCenter := closingMu_eq_closingCenter_iff.not.mpr hyne
  by_contra hnot
  have hge := (closingMu_wedge_iff hβne).mpr hnot
  rw [closingBeta, closingMu_involutive] at hge
  linarith

/-- For every $x \in X$, $\lVert \beta(x) \rVert < 1 + \sqrt{2}$. -/
theorem closingBeta_norm_lt_of_mem_X {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closingSupportX) :
    ‖closingBeta x‖ < 1 + Real.sqrt 2 :=
  norm_lt_one_add_sqrt_two_of_mem_twoBalls (closingBeta_mem_twoBalls_of_mem_X hx)

/-- On the closed annulus $\{1 \le \lVert x \rVert \le e^3\}$,
$\lVert \beta(x) \rVert \le e^3$. -/
theorem closingBeta_norm_le_exp_three {x : EuclideanSpace ℝ (Fin 3)}
    (h1 : 1 ≤ ‖x‖) (h2 : ‖x‖ ≤ Real.exp 3) :
    ‖closingBeta x‖ ≤ Real.exp 3 := by
  by_cases hxX : x ∈ closingSupportX
  · exact (closingBeta_norm_lt_of_mem_X hxX).le.trans one_add_sqrt_two_le_exp_three
  · rw [closingBeta_eq_id_of_notMem_X h1 hxX]; exact h2

/-- `closingBeta` maps the unit sphere $\partial B(0, 1)$ onto the closed unit disc
$\{y_0^2 + y_1^2 \le 1,\; y_2 = 0\}$. -/
theorem closingBeta_image_sphere_eq_disc :
    closingBeta '' sphere 0 1 = closedUnitDisc := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hx
    rw [closingBeta_of_norm_eq_one hx1]
    have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← norm_sq_fin3, hx1, one_pow]
    have hden : 0 < 1 + |x 2| := by linarith [abs_nonneg (x 2)]
    refine ⟨?_, rfl⟩
    change (x 0 / (1 + |x 2|)) ^ 2 + (x 1 / (1 + |x 2|)) ^ 2 ≤ 1
    rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hden)]
    have hsq : |x 2| ^ 2 = x 2 ^ 2 := sq_abs (x 2)
    nlinarith [abs_nonneg (x 2)]
  · intro hy
    have hle : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := hy.1
    have hy2 : y 2 = 0 := hy.2
    let r2 : ℝ := y 0 ^ 2 + y 1 ^ 2
    have hden : 0 < 1 + r2 := by positivity
    let x : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![2 * y 0 / (1 + r2), 2 * y 1 / (1 + r2), (1 - r2) / (1 + r2)]
    have hx1 : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_fin3]
      change (2 * y 0 / (1 + r2)) ^ 2 + (2 * y 1 / (1 + r2)) ^ 2 +
        ((1 - r2) / (1 + r2)) ^ 2 = 1 ^ 2
      field_simp [hden.ne']
      dsimp only [r2]; ring
    refine ⟨x, by simpa [mem_sphere_zero_iff_norm] using hx1, ?_⟩
    rw [closingBeta_of_norm_eq_one hx1]
    have hx2_nn : 0 ≤ x 2 := div_nonneg (by linarith) hden.le
    have h1plus : 1 + |x 2| = 2 / (1 + r2) := by
      rw [abs_of_nonneg hx2_nn]
      change 1 + (1 - r2) / (1 + r2) = 2 / (1 + r2)
      field_simp [hden.ne']; ring
    apply fin3_ext
    · change (2 * y 0 / (1 + r2)) / (1 + |x 2|) = y 0
      rw [h1plus]; field_simp [hden.ne']
    · change (2 * y 1 / (1 + r2)) / (1 + |x 2|) = y 1
      rw [h1plus]; field_simp [hden.ne']
    · exact hy2.symm

/-- `closingBeta` maps the exterior support $X \cap \{\lVert x \rVert > 1\}$ onto
$((B((0, 0, 1), \sqrt{2}) \cup B((0, 0, -1), \sqrt{2})) \cup B(0, 1)) \setminus
\text{closedUnitDisc}$, and in particular `closingBeta '' (closingSupportX ∩ {x | 1 < ‖x‖})`
covers $B(0, 1) \setminus \text{closedUnitDisc}$. -/
theorem closingBeta_surj_ball_sdiff_disc :
    ball 0 1 \ closedUnitDisc ⊆ closingBeta '' (closingSupportX ∩ {x | 1 < ‖x‖}) := by
  intro y hy
  have hbij := isQuasiconformalMapOn_closingBeta.2.2.2.1
  have hyV : y ∈ univ \ closedUnitDisc := ⟨trivial, hy.2⟩
  obtain ⟨x, hx, hβx⟩ := hbij.surjOn hyV
  have hx1 : 1 < ‖x‖ := hx
  refine ⟨x, ⟨?_, hx1⟩, hβx⟩
  by_contra hxX
  have heq : closingBeta x = x := closingBeta_eq_id_of_notMem_X hx1.le hxX
  rw [heq] at hβx
  have hy1 : ‖y‖ < 1 := by simpa [mem_ball_zero_iff] using hy.1
  linarith [hβx ▸ hx1]

end ClosingBeta

end Papers.arxiv_2411_10190
