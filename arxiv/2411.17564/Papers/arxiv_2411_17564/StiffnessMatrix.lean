module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v1), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17564.LocalMapping

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Topology.Algebra.Order.Field

/-!
# Cap Triangle Cotangent Stiffness Spectrum, `f → 0⁺` Asymptotics, and Locking

This module formalizes the cap-triangle cotangent stiffness matrix, exact spectral decomposition,
`f → 0⁺` asymptotics, finite-energy locking dichotomy, and statement-discrepancy counterexample
witnesses of `arXiv:2411.17564v1` under standard Lean axioms:

1. **Cap triangle cotangent spectrum, `f → 0⁺` asymptotics, and locking**: `capVertices`,
   `capTriangle`, `capCot1..3`, `capCotSum`,
   `localLaplaceStiffness (capTriangle ...) = (1 / 2) • cotangentStiffnessMatrix`, eigenpairs
   `capEig1..3` and `capMode1..3`, mode energies, `f → 0⁺` limits, and the locking dichotomy
   (`nhds 0` vs. `Filter.atTop`) with needle specializations (`s = 0`, `s = 1`).
2. **Source discrepancy witnesses on the right-isosceles cap `(0, 0), (2, 0), (1, 1)`**: concrete
   non-degenerate counterexamples verifying the `1 / 2` factor in `\eqref{eq:cot}`, the stiff-mode
   limit `\lim v_3 = (1 - s, s, -1)`, and the `+ β` sign in `e_3`.

## Main declarations

* `Papers.«arxiv-2411.17564».capVertices`, `capTriangle`, `cotangentStiffnessMatrix`,
  `localLaplaceStiffness_capTriangle_eq_half_cotangentStiffnessMatrix`.
* `Papers.«arxiv-2411.17564».capBeta`, `capEig1`, `capEig2`, `capEig3`, `capAlpha`, `capMode1`,
  `capMode2`, `capMode3`, `cotangentModeEnergy`, `capSpectrum_bounds`,
  `capTriangle_eigenpairs_orthogonality_and_energies`.
* `Papers.«arxiv-2411.17564».tendsto_f_mul_capEig3`, `tendsto_capEig2_div_f`,
  `tendsto_f_smul_capMode2`, `tendsto_capMode3`, `capEnergyAt`,
  `tendsto_capEnergyAt_dichotomy`.
* `Papers.«arxiv-2411.17564».localLaplaceStiffness_ne_cotangentStiffnessMatrix_witness`,
  `not_tendsto_capMode2_limit_witness`, `capMode3_energy_ne_sub_beta_witness`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v1`):
  Section 1 (`\eqref{eq:f}`, `\eqref{eq:eig}`, `\eqref{eq:lin}`) and Appendix A
  (`\eqref{eq:cot}`, `\eqref{eq:f_bis}`, `\eqref{eq:eig_bis}`).

## Formalization notes

Three minor statement discrepancies in Section 1 and Appendix A of `arXiv:2411.17564v1` are
verified with counterexamples on the right-isosceles cap `L₀ = 2, s = 1 / 2, f = 1 / 2` alongside
their repaired forms: (1) `\eqref{eq:cot}` omits `1 / 2`
(`localLaplaceStiffness_ne_cotangentStiffnessMatrix_witness`); (2) line 290 writes `\lim v_2`
where `\lim v_3 = (1 - s, s, -1)` (`not_tendsto_capMode2_limit_witness`); (3) line 1207 writes
`(c - β) / 2` instead of `(c + β) / 2` in `e_3` (`capMode3_energy_ne_sub_beta_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2411_17564

open Filter Function MeasureTheory Metric Set
open scoped EuclideanGeometry Matrix RealInnerProductSpace Topology

/-! ### 1. Cap Triangle Cotangent Spectrum, `f → 0⁺` Asymptotics, and Locking -/

/-- Vertex triple `(0, 0), (L₀, 0), (s * L₀, f * L₀)` of a planar cap (allowing `f = 0`). -/
def capVertices (L₀ s f : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![L₀, 0], WithLp.toLp 2 ![s * L₀, f * L₀]]

theorem capVertices_def (L₀ s f : ℝ) : capVertices L₀ s f =
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![L₀, 0], WithLp.toLp 2 ![s * L₀, f * L₀]] := rfl

/-- On a zero-height cap (`f = 0`), `vertexJacDet = 0` while `temperedVertexStiffness` evaluates
cleanly to `L₀ ^ 2 / (2 * Jmin) > 0` on entry `(2, 2)` whenever `0 < L₀` and `0 < Jmin`. -/
theorem temperedVertexStiffness_capVertices_zero {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) {Jmin : ℝ}
    (hJmin : 0 < Jmin) :
    vertexJacDet (capVertices L₀ s 0) = 0 ∧
    temperedVertexStiffness (capVertices L₀ s 0) Jmin 2 2 = L₀ ^ 2 / (2 * Jmin) ∧
    0 < temperedVertexStiffness (capVertices L₀ s 0) Jmin 2 2 := by
  have hdet : vertexJacDet (capVertices L₀ s 0) = 0 := by
    simp [vertexJacDet_def, Matrix.det_fin_two, vertexJacMatrix_apply, capVertices_def]
  have h22 : temperedVertexStiffness (capVertices L₀ s 0) Jmin 2 2 = L₀ ^ 2 / (2 * Jmin) := by
    rw [temperedVertexStiffness_apply_eq_half_div_max, hdet, max_eq_right hJmin.le]
    simp only [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      vertexJacMatrix_apply, capVertices_def, refShapeGrad_def, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      WithLp.ofLp_sub, Pi.sub_apply]
    field_simp [hJmin.ne']; ring
  exact ⟨hdet, h22, h22 ▸ by positivity⟩

/-- Parameterized nondegenerate planar cap triangle `(0, 0), (L₀, 0), (s * L₀, f * L₀)`. -/
noncomputable def capTriangle (L₀ : ℝ) (hL₀ : 0 < L₀) (s f : ℝ) (hf : 0 < f) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := capVertices L₀ s f
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (capVertices L₀ s f) 0,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub, capVertices_def, i1,
      i2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, sub_zero, mul_zero, zero_add] at h0 h1
    have hc2 : c i2 = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hf.ne' hL₀.ne')
    rw [hc2, zero_mul, add_zero] at h0
    have hc1 : c i1 = 0 := (mul_eq_zero.mp h0).resolve_right hL₀.ne'
    rcases i with ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · exact hc1
    · exact hc2

@[simp] theorem capTriangle_points_zero {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) {f : ℝ} (hf : 0 < f) :
    (capTriangle L₀ hL₀ s f hf).points 0 = WithLp.toLp 2 ![0, 0] := rfl
@[simp] theorem capTriangle_points_one {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) {f : ℝ} (hf : 0 < f) :
    (capTriangle L₀ hL₀ s f hf).points 1 = WithLp.toLp 2 ![L₀, 0] := rfl
@[simp] theorem capTriangle_points_two {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) {f : ℝ} (hf : 0 < f) :
    (capTriangle L₀ hL₀ s f hf).points 2 = WithLp.toLp 2 ![s * L₀, f * L₀] := rfl

private lemma jacDet_area_and_grad_capTriangle {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) {f : ℝ}
    (hf : 0 < f) :
    let T := capTriangle L₀ hL₀ s f hf
    jacDet T = f * L₀ ^ 2 ∧
    volume.real T.closedInterior = (1 / 2) * f * L₀ ^ 2 ∧
    FiniteElement.affineGrad (FiniteElement.barycentricCoord T 0) =
      WithLp.toLp 2 ![-1 / L₀, (s - 1) / (f * L₀)] ∧
    FiniteElement.affineGrad (FiniteElement.barycentricCoord T 1) =
      WithLp.toLp 2 ![1 / L₀, -s / (f * L₀)] ∧
    FiniteElement.affineGrad (FiniteElement.barycentricCoord T 2) =
      WithLp.toLp 2 ![0, 1 / (f * L₀)] := by
  intro T
  have hJ : jacDet T = f * L₀ ^ 2 := by
    simp [T, jacDet_def, Matrix.det_fin_two, jacMatrix_apply]; ring
  have hpos : 0 < jacDet T := hJ ▸ by positivity
  have hJne : f * L₀ ^ 2 ≠ 0 := by positivity
  have hsolve (i : Fin 3) (v : Fin 2 → ℝ)
      (hv : (jacMatrix T).adjugateᵀ *ᵥ refShapeGrad i = (f * L₀ ^ 2) • v) :
      FiniteElement.affineGrad (FiniteElement.barycentricCoord T i) = WithLp.toLp 2 v := by
    have hadj := adjugate_transpose_jacMatrix_mulVec_refShapeGrad T i
    rw [hJ, hv] at hadj; ext c; exact mul_left_cancel₀ hJne (congrFun hadj.symm c)
  refine ⟨hJ, by linarith [jacDet_eq_two_mul_area_of_pos hpos, hJ],
    hsolve 0 _ ?_, hsolve 1 _ ?_, hsolve 2 _ ?_⟩
  all_goals ext c; fin_cases c <;>
    simp [T, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      jacMatrix_apply, refShapeGrad_def] <;> field_simp [hL₀.ne', hf.ne']
  ring

/-- Base length `L₀`, apex altitude `f * L₀`, flatness `f`, symmetry parameter `s`, longest-edge
property, and upper bound `f ≤ √3 / 2` on `capTriangle`. -/
theorem geometry_and_longest_edge_capTriangle {L₀ : ℝ} (hL₀ : 0 < L₀) {s f : ℝ} (hf : 0 < f) :
    let T := capTriangle L₀ hL₀ s f hf
    jacDet T = f * L₀ ^ 2 ∧
    volume.real T.closedInterior = (1 / 2) * f * L₀ ^ 2 ∧
    ‖T.points 1 - T.points 0‖ = L₀ ∧
    FiniteElement.simplexAltitude T 2 = f * L₀ ∧
    FiniteElement.simplexAltitude T 2 / ‖T.points 1 - T.points 0‖ = f ∧
    ⟪T.points 2 - T.points 0, T.points 1 - T.points 0⟫ / ‖T.points 1 - T.points 0‖ ^ 2 = s ∧
    (s ^ 2 + f ^ 2 ≤ 1 → (1 - s) ^ 2 + f ^ 2 ≤ 1 →
      ‖T.points 2 - T.points 0‖ ≤ ‖T.points 1 - T.points 0‖ ∧
      ‖T.points 2 - T.points 1‖ ≤ ‖T.points 1 - T.points 0‖ ∧
      f ≤ Real.sqrt 3 / 2) := by
  intro T
  obtain ⟨hJ, hA, _, _, hg2⟩ := jacDet_area_and_grad_capTriangle hL₀ s hf
  have hlen : ‖T.points 1 - T.points 0‖ = L₀ := by
    rw [EuclideanSpace.norm_eq]
    simp only [T, Fin.sum_univ_two, capTriangle_points_one, capTriangle_points_zero,
      WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hL₀.le
  have halt : FiniteElement.simplexAltitude T 2 = f * L₀ := by
    rw [FiniteElement.simplexAltitude_def, hg2, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq (by positivity), one_div, inv_inv]
  refine ⟨hJ, hA, hlen, halt, by rw [halt, hlen]; exact mul_div_cancel_right₀ f hL₀.ne', ?_,
    fun h1 h2 ↦ ?_⟩
  · rw [hlen, PiLp.inner_apply, Fin.sum_univ_two]; simp [T]; field_simp [hL₀.ne']
  · have he1 : ‖T.points 2 - T.points 0‖ ^ 2 = (s ^ 2 + f ^ 2) * L₀ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [T]; ring
    have he2 : ‖T.points 2 - T.points 1‖ ^ 2 = ((1 - s) ^ 2 + f ^ 2) * L₀ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [T]; ring
    have hf_sq : f ^ 2 ≤ 3 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    refine ⟨?_, ?_, le_of_sq_le_sq ?_ (by positivity)⟩
    · rw [hlen]; exact le_of_sq_le_sq (by nlinarith [he1, sq_nonneg L₀]) hL₀.le
    · rw [hlen]; exact le_of_sq_le_sq (by nlinarith [he2, sq_nonneg L₀]) hL₀.le
    · rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith

/-- Cotangent `c_1 = s / f` at vertex `x_1`. -/
noncomputable def capCot1 (s f : ℝ) : ℝ := s / f
/-- Cotangent `c_2 = (1 - s) / f` at vertex `x_2`. -/
noncomputable def capCot2 (s f : ℝ) : ℝ := (1 - s) / f
/-- Cotangent `c_3 = f - s * (1 - s) / f` at apex vertex `x_3`. -/
noncomputable def capCot3 (s f : ℝ) : ℝ := f - s * (1 - s) / f
/-- Sum of the three interior-angle cotangents `c = c_1 + c_2 + c_3`. -/
noncomputable def capCotSum (s f : ℝ) : ℝ := capCot1 s f + capCot2 s f + capCot3 s f

theorem capCot1_def (s f : ℝ) : capCot1 s f = s / f := rfl
theorem capCot2_def (s f : ℝ) : capCot2 s f = (1 - s) / f := rfl
theorem capCot3_def (s f : ℝ) : capCot3 s f = f - s * (1 - s) / f := rfl
theorem capCotSum_def (s f : ℝ) : capCotSum s f = capCot1 s f + capCot2 s f + capCot3 s f := rfl

private lemma cot_angle_eq_of_det_pos {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hdet : 0 < (p₁ - p₂).ofLp 0 * (p₃ - p₂).ofLp 1 - (p₁ - p₂).ofLp 1 * (p₃ - p₂).ofLp 0) :
    ∠ p₁ p₂ p₃ ∈ Set.Ioo 0 Real.pi ∧
    Real.cot (∠ p₁ p₂ p₃) =
      ((p₁ - p₂).ofLp 0 * (p₃ - p₂).ofLp 0 + (p₁ - p₂).ofLp 1 * (p₃ - p₂).ofLp 1) /
        ((p₁ - p₂).ofLp 0 * (p₃ - p₂).ofLp 1 - (p₁ - p₂).ofLp 1 * (p₃ - p₂).ofLp 0) := by
  let u := p₁ - p₂; let v := p₃ - p₂
  let D := u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0
  have hlag : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = D ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, D]; ring
  have hprod_pos : 0 < ‖u‖ * ‖v‖ := by
    have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by nlinarith [hlag, sq_pos_of_pos hdet, sq_nonneg ⟪u, v⟫]
    exact mul_pos (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos)
      (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos)
  have hsin_sq : Real.sin (InnerProductGeometry.angle u v) ^ 2 = (D / (‖u‖ * ‖v‖)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    have hne : ‖u‖ ^ 2 * ‖v‖ ^ 2 ≠ 0 := by rw [← mul_pow]; exact pow_ne_zero 2 hprod_pos.ne'
    rw [InnerProductGeometry.cos_angle, div_pow, mul_pow] at h1
    rw [div_pow, mul_pow, ← hlag, sub_div, div_self hne]; linarith
  have hsin : Real.sin (InnerProductGeometry.angle u v) = D / (‖u‖ * ‖v‖) := by
    rw [← Real.sqrt_sq (InnerProductGeometry.sin_angle_nonneg u v), hsin_sq,
      Real.sqrt_sq (div_nonneg hdet.le hprod_pos.le)]
  have hsin_pos : 0 < Real.sin (InnerProductGeometry.angle u v) := hsin ▸ div_pos hdet hprod_pos
  have hang : ∠ p₁ p₂ p₃ = InnerProductGeometry.angle u v := rfl
  rw [hang]
  refine ⟨⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u v) fun h0 ↦ by
      rw [← h0, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi u v) fun hpi ↦ by
      rw [hpi, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos⟩, ?_⟩
  rw [Real.cot_eq_cos_div_sin, InnerProductGeometry.cos_angle, hsin,
    div_div_div_cancel_right₀ hprod_pos.ne', PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, u, v, D]; ring

/-- Geometric interior-angle cotangents `Real.cot` of `capTriangle` and apex angle dominance
`θ_3 ≥ θ_1, θ_2` under the longest-edge condition. -/
theorem cot_angles_and_ordering_capTriangle {L₀ : ℝ} (hL₀ : 0 < L₀) {s f : ℝ} (hf : 0 < f) :
    let T := capTriangle L₀ hL₀ s f hf
    Real.cot (∠ (T.points 1) (T.points 0) (T.points 2)) = capCot1 s f ∧
    Real.cot (∠ (T.points 2) (T.points 1) (T.points 0)) = capCot2 s f ∧
    Real.cot (∠ (T.points 0) (T.points 2) (T.points 1)) = capCot3 s f ∧
    (s ^ 2 + f ^ 2 ≤ 1 → (1 - s) ^ 2 + f ^ 2 ≤ 1 →
      ∠ (T.points 1) (T.points 0) (T.points 2) ≤ ∠ (T.points 0) (T.points 2) (T.points 1) ∧
      ∠ (T.points 2) (T.points 1) (T.points 0) ≤ ∠ (T.points 0) (T.points 2) (T.points 1)) := by
  intro T
  have hd : 0 < f * L₀ ^ 2 := by positivity
  have h0 : (T.points 1 - T.points 0).ofLp 0 * (T.points 2 - T.points 0).ofLp 1 -
      (T.points 1 - T.points 0).ofLp 1 * (T.points 2 - T.points 0).ofLp 0 = f * L₀ ^ 2 := by
    simp [T]; ring
  have h1 : (T.points 2 - T.points 1).ofLp 0 * (T.points 0 - T.points 1).ofLp 1 -
      (T.points 2 - T.points 1).ofLp 1 * (T.points 0 - T.points 1).ofLp 0 = f * L₀ ^ 2 := by
    simp [T]; ring
  have h2 : (T.points 0 - T.points 2).ofLp 0 * (T.points 1 - T.points 2).ofLp 1 -
      (T.points 0 - T.points 2).ofLp 1 * (T.points 1 - T.points 2).ofLp 0 = f * L₀ ^ 2 := by
    simp [T]; ring
  obtain ⟨hb0, hc0⟩ := cot_angle_eq_of_det_pos (h0 ▸ hd)
  obtain ⟨hb1, hc1⟩ := cot_angle_eq_of_det_pos (h1 ▸ hd)
  obtain ⟨hb2, hc2⟩ := cot_angle_eq_of_det_pos (h2 ▸ hd)
  have hcot0 : Real.cot (∠ (T.points 1) (T.points 0) (T.points 2)) = capCot1 s f := by
    rw [hc0, h0, capCot1_def]; simp [T]; field_simp [hL₀.ne', hf.ne']
  have hcot1 : Real.cot (∠ (T.points 2) (T.points 1) (T.points 0)) = capCot2 s f := by
    rw [hc1, h1, capCot2_def]; simp [T]; field_simp [hL₀.ne', hf.ne']; ring
  have hcot2 : Real.cot (∠ (T.points 0) (T.points 2) (T.points 1)) = capCot3 s f := by
    rw [hc2, h2, capCot3_def]; simp [T]; field_simp [hL₀.ne', hf.ne']; ring
  have hanti : ∀ {α β : ℝ}, α ∈ Set.Ioo 0 Real.pi → β ∈ Set.Ioo 0 Real.pi →
      Real.cot β ≤ Real.cot α → α ≤ β := by
    rintro α β ⟨hα1, hα2⟩ ⟨hβ1, hβ2⟩ hle; by_contra hlt; push Not at hlt
    have hsin_α := Real.sin_pos_of_pos_of_lt_pi hα1 hα2
    have hsin_β := Real.sin_pos_of_pos_of_lt_pi hβ1 hβ2
    have hsin_d : 0 < Real.sin (α - β) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hpos : 0 < Real.cot β - Real.cot α := by
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
        div_sub_div _ _ hsin_β.ne' hsin_α.ne',
        show Real.cos β * Real.sin α - Real.sin β * Real.cos α = Real.sin (α - β) by
          rw [Real.sin_sub]; ring]
      exact div_pos hsin_d (mul_pos hsin_β hsin_α)
    linarith
  refine ⟨hcot0, hcot1, hcot2, fun hs1 hs2 ↦ ⟨hanti hb0 hb2 ?_, hanti hb1 hb2 ?_⟩⟩
  · rw [hcot0, hcot2, capCot1_def, capCot3_def]
    exact (show f - s * (1 - s) / f = (f ^ 2 - s * (1 - s)) / f by field_simp [hf.ne']).trans_le
      (div_le_div_of_nonneg_right (by linarith) hf.le)
  · rw [hcot1, hcot2, capCot2_def, capCot3_def]
    exact (show f - s * (1 - s) / f = (f ^ 2 - s * (1 - s)) / f by field_simp [hf.ne']).trans_le
      (div_le_div_of_nonneg_right (by linarith) hf.le)

/-- Cotangent product sum `c_1 c_2 + c_2 c_3 + c_3 c_1 = 1`, explicit formula
`c = f + (1 - s + s ^ 2) / f`, and bound `3 ≤ c ^ 2` (strict off `(1 / 2, √3 / 2)`). -/
theorem capCot_identities_and_bound (s : ℝ) {f : ℝ} (hf : 0 < f) :
    capCot1 s f * capCot2 s f + capCot2 s f * capCot3 s f + capCot3 s f * capCot1 s f = 1 ∧
    capCotSum s f = f + (1 - s + s ^ 2) / f ∧
    3 ≤ (capCotSum s f) ^ 2 ∧
    ((s, f) ≠ (1 / 2, Real.sqrt 3 / 2) → 3 < (capCotSum s f) ^ 2) := by
  have hc : capCot1 s f * capCot2 s f + capCot2 s f * capCot3 s f + capCot3 s f * capCot1 s f =
      1 := by rw [capCot1_def, capCot2_def, capCot3_def]; field_simp [hf.ne']; ring
  have hsum : capCotSum s f = f + (1 - s + s ^ 2) / f := by
    rw [capCotSum_def, capCot1_def, capCot2_def, capCot3_def]; field_simp [hf.ne']; ring
  have hid : (capCotSum s f) ^ 2 - 3 = ((capCot1 s f - capCot2 s f) ^ 2 +
      (capCot2 s f - capCot3 s f) ^ 2 + (capCot3 s f - capCot1 s f) ^ 2) / 2 := by
    rw [capCotSum_def]; linear_combination 3 * hc
  have h3 : 3 ≤ (capCotSum s f) ^ 2 := by
    nlinarith [sq_nonneg (capCot1 s f - capCot2 s f),
      sq_nonneg (capCot2 s f - capCot3 s f), sq_nonneg (capCot3 s f - capCot1 s f)]
  refine ⟨hc, hsum, h3, fun hne ↦ ?_⟩
  by_contra hle; push Not at hle
  have h12 : capCot1 s f = capCot2 s f := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg (capCot1 s f - capCot2 s f),
      sq_nonneg (capCot2 s f - capCot3 s f), sq_nonneg (capCot3 s f - capCot1 s f)]
  have h23 : capCot2 s f = capCot3 s f := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg (capCot1 s f - capCot2 s f),
      sq_nonneg (capCot2 s f - capCot3 s f), sq_nonneg (capCot3 s f - capCot1 s f)]
  rw [capCot1_def, capCot2_def, div_eq_div_iff hf.ne' hf.ne'] at h12
  have hs : s = 1 / 2 := by nlinarith
  rw [hs, capCot2_def, capCot3_def] at h23
  have hf_sq : f ^ 2 = 3 / 4 := by
    have hm : ((1 - 1 / 2) / f) * f = (f - 1 / 2 * (1 - 1 / 2) / f) * f :=
      congrArg (fun t ↦ t * f) h23
    field_simp [hf.ne'] at hm; linarith
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hf_eq : f = Real.sqrt 3 / 2 := by
    rw [← Real.sqrt_sq hf.le, hf_sq, ← hsq, Real.sqrt_sq (by positivity)]
  exact hne (Prod.ext hs hf_eq)

/-- Unscaled `3 × 3` cotangent matrix (`![![c_2 + c_3, -c_3, -c_2], ...]`). -/
noncomputable def cotangentStiffnessMatrix (s f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![capCot2 s f + capCot3 s f, -capCot3 s f, -capCot2 s f],
    ![-capCot3 s f, capCot1 s f + capCot3 s f, -capCot1 s f],
    ![-capCot2 s f, -capCot1 s f, capCot1 s f + capCot2 s f]]

theorem cotangentStiffnessMatrix_def (s f : ℝ) : cotangentStiffnessMatrix s f =
    Matrix.of ![![capCot2 s f + capCot3 s f, -capCot3 s f, -capCot2 s f],
      ![-capCot3 s f, capCot1 s f + capCot3 s f, -capCot1 s f],
      ![-capCot2 s f, -capCot1 s f, capCot1 s f + capCot2 s f]] := rfl

/-- Exact factor-`1 / 2` theorem: `localLaplaceStiffness (capTriangle ...) = (1 / 2) • K_cot`. -/
theorem localLaplaceStiffness_capTriangle_eq_half_cotangentStiffnessMatrix
    {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) {f : ℝ} (hf : 0 < f) :
    localLaplaceStiffness (capTriangle L₀ hL₀ s f hf) =
      (1 / 2 : ℝ) • cotangentStiffnessMatrix s f := by
  obtain ⟨_, harea, hg0, hg1, hg2⟩ := jacDet_area_and_grad_capTriangle hL₀ s hf
  ext i j; rw [localLaplaceStiffness_apply_eq_area_mul_inner, harea]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hg0, hg1, hg2, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, cotangentStiffnessMatrix_def,
      Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      capCot1_def, capCot2_def, capCot3_def]; field_simp [hL₀.ne', hf.ne']; ring)

/-- Spectral radical `β = √(c^2 - 3)`. -/
noncomputable def capBeta (s f : ℝ) : ℝ := Real.sqrt ((capCotSum s f) ^ 2 - 3)
/-- First (rigid-mode) eigenvalue `λ_1 = 0`. -/
def capEig1 : ℝ := 0
/-- Second eigenvalue `λ_2 = c - √(c^2 - 3)`. -/
noncomputable def capEig2 (s f : ℝ) : ℝ := capCotSum s f - capBeta s f
/-- Third (stiff) eigenvalue `λ_3 = c + √(c^2 - 3)`. -/
noncomputable def capEig3 (s f : ℝ) : ℝ := capCotSum s f + capBeta s f
/-- Interpolation weight `α = (2 c_1 - c_2 - c_3 + β) / (c_1 + c_2 - 2 c_3 + 2 β)`. -/
noncomputable def capAlpha (s f : ℝ) : ℝ :=
  (2 * capCot1 s f - capCot2 s f - capCot3 s f + capBeta s f) /
    (capCot1 s f + capCot2 s f - 2 * capCot3 s f + 2 * capBeta s f)
/-- First eigenvector `v_1 = ![1, 1, 1]`. -/
def capMode1 : Fin 3 → ℝ := ![1, 1, 1]
/-- Second eigenvector `v_2 = ![c_3 - c_1 - β, -c_3 + c_2 + β, c_1 - c_2]`. -/
noncomputable def capMode2 (s f : ℝ) : Fin 3 → ℝ :=
  ![capCot3 s f - capCot1 s f - capBeta s f,
    -capCot3 s f + capCot2 s f + capBeta s f, capCot1 s f - capCot2 s f]
/-- Third eigenvector `v_3 = ![1 - α, α, -1]`. -/
noncomputable def capMode3 (s f : ℝ) : Fin 3 → ℝ := ![1 - capAlpha s f, capAlpha s f, -1]
/-- Quadratic mode energy `(1 / 2) * (u ⬝ᵥ (cotangentStiffnessMatrix s f *ᵥ u))`. -/
noncomputable def cotangentModeEnergy (s f : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (u ⬝ᵥ (cotangentStiffnessMatrix s f *ᵥ u))

theorem capBeta_def (s f : ℝ) : capBeta s f = Real.sqrt ((capCotSum s f) ^ 2 - 3) := rfl
theorem capEig1_def : capEig1 = 0 := rfl
theorem capEig2_def (s f : ℝ) : capEig2 s f = capCotSum s f - capBeta s f := rfl
theorem capEig3_def (s f : ℝ) : capEig3 s f = capCotSum s f + capBeta s f := rfl
theorem capAlpha_def (s f : ℝ) :
    capAlpha s f = (2 * capCot1 s f - capCot2 s f - capCot3 s f + capBeta s f) /
      (capCot1 s f + capCot2 s f - 2 * capCot3 s f + 2 * capBeta s f) := rfl
theorem capMode1_def : capMode1 = ![1, 1, 1] := rfl
theorem capMode2_def (s f : ℝ) : capMode2 s f =
    ![capCot3 s f - capCot1 s f - capBeta s f, -capCot3 s f + capCot2 s f + capBeta s f,
      capCot1 s f - capCot2 s f] := rfl
theorem capMode3_def (s f : ℝ) : capMode3 s f = ![1 - capAlpha s f, capAlpha s f, -1] := rfl
theorem cotangentModeEnergy_def (s f : ℝ) (u : Fin 3 → ℝ) :
    cotangentModeEnergy s f u = (1 / 2) * (u ⬝ᵥ (cotangentStiffnessMatrix s f *ᵥ u)) := rfl

/-- Product `λ_2 * λ_3 = 3`, strict eigenvalue ordering `0 = λ_1 < λ_2 < λ_3`, positivity of the
`capAlpha` denominator, and `capAlpha s f ∈ Set.Icc 0 1` under the longest-edge condition. -/
theorem capSpectrum_bounds (s : ℝ) {f : ℝ} (hf : 0 < f) :
    capEig2 s f * capEig3 s f = 3 ∧
    capEig1 < capEig2 s f ∧
    ((s, f) ≠ (1 / 2, Real.sqrt 3 / 2) → capEig2 s f < capEig3 s f) ∧
    ((s, f) ≠ (1 / 2, Real.sqrt 3 / 2) → s ^ 2 + f ^ 2 ≤ 1 → (1 - s) ^ 2 + f ^ 2 ≤ 1 →
      0 < capCot1 s f + capCot2 s f - 2 * capCot3 s f + 2 * capBeta s f ∧
      capAlpha s f ∈ Set.Icc 0 1) := by
  obtain ⟨hc1, hsum, h3, h3_lt⟩ := capCot_identities_and_bound s hf
  have hβ_sq : (capBeta s f) ^ 2 = (capCotSum s f) ^ 2 - 3 := Real.sq_sqrt (by linarith)
  have hprod : capEig2 s f * capEig3 s f = 3 := by
    rw [capEig2_def, capEig3_def]
    linarith [show (capCotSum s f - capBeta s f) * (capCotSum s f + capBeta s f) =
      (capCotSum s f) ^ 2 - (capBeta s f) ^ 2 by ring]
  have hq : 0 < 1 - s + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hc_pos : 0 < capCotSum s f := by rw [hsum]; positivity
  have heig3_pos : 0 < capEig3 s f := by
    rw [capEig3_def, capBeta_def]; linarith [Real.sqrt_nonneg ((capCotSum s f) ^ 2 - 3)]
  have heig2_pos : capEig1 < capEig2 s f := by
    rw [capEig1_def]; by_contra hle; push Not at hle; nlinarith
  refine ⟨hprod, heig2_pos, fun hne ↦ ?_, fun hne h1 h2 ↦ ?_⟩
  · have hβ : 0 < capBeta s f := Real.sqrt_pos.mpr (by linarith [h3_lt hne])
    rw [capEig2_def, capEig3_def]; linarith
  · let a := capCot1 s f - capCot3 s f; let b := capCot2 s f - capCot3 s f
    have ha : 0 ≤ a := by
      dsimp only [a]; rw [capCot1_def, capCot3_def]
      linarith [div_nonneg (show 0 ≤ 1 - (1 - s) ^ 2 - f ^ 2 by linarith) hf.le,
        show s / f - (f - s * (1 - s) / f) = (1 - (1 - s) ^ 2 - f ^ 2) / f by
          field_simp [hf.ne']; ring]
    have hb : 0 ≤ b := by
      dsimp only [b]; rw [capCot2_def, capCot3_def]
      linarith [div_nonneg (show 0 ≤ 1 - s ^ 2 - f ^ 2 by linarith) hf.le,
        show (1 - s) / f - (f - s * (1 - s) / f) = (1 - s ^ 2 - f ^ 2) / f by
          field_simp [hf.ne']; ring]
    have hβ_pos : 0 < capBeta s f := Real.sqrt_pos.mpr (by linarith [h3_lt hne])
    have hab_sq : (capBeta s f) ^ 2 = a ^ 2 - a * b + b ^ 2 := by
      rw [hβ_sq, capCotSum_def]; dsimp only [a, b]; linear_combination 3 * hc1
    have hden_pos : 0 < capCot1 s f + capCot2 s f - 2 * capCot3 s f + 2 * capBeta s f := by
      linarith [show capCot1 s f + capCot2 s f - 2 * capCot3 s f = a + b by
        dsimp only [a, b]; ring]
    have hnum_nn : 0 ≤ 2 * a - b + capBeta s f := by
      rcases le_or_gt b (2 * a) with hle | hgt
      · linarith
      · have hsq : (b - 2 * a) ^ 2 ≤ (capBeta s f) ^ 2 := by
          rw [hab_sq]; nlinarith [mul_nonneg ha (show 0 ≤ b - a by linarith)]
        linarith [le_of_sq_le_sq hsq hβ_pos.le]
    have hdiff_nn : 0 ≤ 2 * b - a + capBeta s f := by
      rcases le_or_gt a (2 * b) with hle | hgt
      · linarith
      · have hsq : (a - 2 * b) ^ 2 ≤ (capBeta s f) ^ 2 := by
          rw [hab_sq]; nlinarith [mul_nonneg hb (show 0 ≤ a - b by linarith)]
        linarith [le_of_sq_le_sq hsq hβ_pos.le]
    refine ⟨hden_pos, ?_, ?_⟩
    · rw [capAlpha_def]; exact div_nonneg (by dsimp only [a, b] at hnum_nn; linarith) hden_pos.le
    · rw [capAlpha_def, div_le_one hden_pos]; dsimp only [a, b] at hdiff_nn; linarith

/-- Exact matrix-vector eigenpairs for `cotangentStiffnessMatrix` and `(1 / 2)`-scaled eigenpairs
for `localLaplaceStiffness (capTriangle ...)`, nonvanishing eigenvectors, pairwise Euclidean
orthogonality, and mode energies. -/
theorem capTriangle_eigenpairs_orthogonality_and_energies {L₀ : ℝ} (hL₀ : 0 < L₀) {s f : ℝ}
    (hf : 0 < f) (hne : (s, f) ≠ (1 / 2, Real.sqrt 3 / 2))
    (h1 : s ^ 2 + f ^ 2 ≤ 1) (h2 : (1 - s) ^ 2 + f ^ 2 ≤ 1) :
    let K := localLaplaceStiffness (capTriangle L₀ hL₀ s f hf)
    cotangentStiffnessMatrix s f *ᵥ capMode1 = 0 ∧
    cotangentStiffnessMatrix s f *ᵥ capMode2 s f = capEig2 s f • capMode2 s f ∧
    cotangentStiffnessMatrix s f *ᵥ capMode3 s f = capEig3 s f • capMode3 s f ∧
    K *ᵥ capMode1 = 0 ∧
    K *ᵥ capMode2 s f = ((1 / 2) * capEig2 s f) • capMode2 s f ∧
    K *ᵥ capMode3 s f = ((1 / 2) * capEig3 s f) • capMode3 s f ∧
    capMode1 ≠ 0 ∧ capMode2 s f ≠ 0 ∧ capMode3 s f ≠ 0 ∧
    dotProduct capMode1 (capMode2 s f) = 0 ∧
    dotProduct capMode1 (capMode3 s f) = 0 ∧
    dotProduct (capMode2 s f) (capMode3 s f) = 0 ∧
    cotangentModeEnergy s f capMode1 = 0 ∧
    cotangentModeEnergy s f (capMode2 s f) =
      ((capCotSum s f - capBeta s f) / 2) * dotProduct (capMode2 s f) (capMode2 s f) ∧
    cotangentModeEnergy s f (capMode3 s f) =
      ((capCotSum s f + capBeta s f) / 2) * dotProduct (capMode3 s f) (capMode3 s f) := by
  intro K
  obtain ⟨hc, _, h3, _⟩ := capCot_identities_and_bound s hf
  have hβ_sq : (capBeta s f) ^ 2 = (capCot1 s f + capCot2 s f + capCot3 s f) ^ 2 - 3 := by
    rw [capBeta_def, Real.sq_sqrt (by linarith), capCotSum_def]
  have hden := ((capSpectrum_bounds s hf).2.2.2 hne h1 h2).1.ne'
  have he1 : cotangentStiffnessMatrix s f *ᵥ capMode1 = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cotangentStiffnessMatrix_def, capMode1_def]
  have he2 : cotangentStiffnessMatrix s f *ᵥ capMode2 s f = capEig2 s f • capMode2 s f := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, cotangentStiffnessMatrix_def, capMode2_def, capEig2_def,
        capCotSum_def, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · linear_combination -hβ_sq - 3 * hc
    · linear_combination hβ_sq + 3 * hc
    · ring
  have he3 : cotangentStiffnessMatrix s f *ᵥ capMode3 s f = capEig3 s f • capMode3 s f := by
    let D := capCot1 s f + capCot2 s f - 2 * capCot3 s f + 2 * capBeta s f
    have hD_vec : D • capMode3 s f =
        ![2 * capCot2 s f - capCot1 s f - capCot3 s f + capBeta s f,
          2 * capCot1 s f - capCot2 s f - capCot3 s f + capBeta s f, -D] := by
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
          capMode3_def, capAlpha_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, D] <;>
        field_simp [hden]
      ring
    have hscaled : cotangentStiffnessMatrix s f *ᵥ (D • capMode3 s f) =
        capEig3 s f • (D • capMode3 s f) := by
      rw [hD_vec]; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, cotangentStiffnessMatrix_def, capEig3_def, capCotSum_def,
          Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, D]
      · linear_combination -hβ_sq - 3 * hc
      · linear_combination -hβ_sq - 3 * hc
      · linear_combination 2 * hβ_sq + 6 * hc
    rw [Matrix.mulVec_smul, smul_comm] at hscaled
    exact smul_right_injective (Fin 3 → ℝ) hden hscaled
  have hK : K = (1 / 2 : ℝ) • cotangentStiffnessMatrix s f :=
    localLaplaceStiffness_capTriangle_eq_half_cotangentStiffnessMatrix hL₀ s hf
  have hm1 : capMode1 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [capMode1_def] at this
  have hm3 : capMode3 s f ≠ 0 := fun h0 ↦ by have := congrFun h0 2; simp [capMode3_def] at this
  have hf_le := ((geometry_and_longest_edge_capTriangle hL₀ hf).2.2.2.2.2.2 h1 h2).2.2
  have hm2 : capMode2 s f ≠ 0 := fun h0 ↦ by
    have h2z := congrFun h0 2
    simp only [capMode2_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.zero_apply, capCot1_def, capCot2_def] at h2z
    have hs : s = 1 / 2 := by
      have hm : (s / f - (1 - s) / f) * f = 0 * f := congrArg (fun t ↦ t * f) h2z
      field_simp [hf.ne'] at hm; linarith
    have h0z := congrFun h0 0
    simp only [capMode2_def, Matrix.cons_val_zero, Pi.zero_apply, hs, capCot1_def,
      capCot3_def] at h0z
    have hf_lt : f < Real.sqrt 3 / 2 := lt_of_le_of_ne hf_le fun hfeq ↦ hne (Prod.ext hs hfeq)
    have hsq : f ^ 2 < (Real.sqrt 3 / 2) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg 3]) hf_lt
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    have hneg : f - 1 / 2 * (1 - 1 / 2) / f - 1 / 2 / f < 0 := by
      rw [show f - 1 / 2 * (1 - 1 / 2) / f - 1 / 2 / f = (4 * f ^ 2 - 3) / (4 * f) by
        field_simp [hf.ne']; ring]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith [show 0 ≤ capBeta (1 / 2) f from Real.sqrt_nonneg _]
  have hsym_cot : (cotangentStiffnessMatrix s f).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cotangentStiffnessMatrix_def]
  have hd23 : dotProduct (capMode2 s f) (capMode3 s f) = 0 := by
    have hcomm : dotProduct (capMode2 s f) (cotangentStiffnessMatrix s f *ᵥ capMode3 s f) =
        dotProduct (cotangentStiffnessMatrix s f *ᵥ capMode2 s f) (capMode3 s f) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym_cot.eq]
    rw [he2, he3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hcomm
    nlinarith [(capSpectrum_bounds s hf).2.2.1 hne]
  refine ⟨he1, he2, he3,
    by rw [hK, Matrix.smul_mulVec, he1, smul_zero],
    by rw [hK, Matrix.smul_mulVec, he2, smul_smul],
    by rw [hK, Matrix.smul_mulVec, he3, smul_smul],
    hm1, hm2, hm3,
    by simp [dotProduct, Fin.sum_univ_three, capMode1_def, capMode2_def]; ring,
    by simp [dotProduct, Fin.sum_univ_three, capMode1_def, capMode3_def],
    hd23,
    by rw [cotangentModeEnergy_def, he1, dotProduct_zero, mul_zero],
    by rw [cotangentModeEnergy_def, he2, dotProduct_smul, smul_eq_mul, capEig2_def]; ring,
    by rw [cotangentModeEnergy_def, he3, dotProduct_smul, smul_eq_mul, capEig3_def]; ring⟩

private lemma tendsto_f_mul_capCotSum_and_beta (s : ℝ) :
    Tendsto (fun f : ℝ ↦ f ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun f : ℝ ↦ f * capCotSum s f) (𝓝[>] 0) (𝓝 (1 - s + s ^ 2)) ∧
    Tendsto (fun f : ℝ ↦ f * capBeta s f) (𝓝[>] 0) (𝓝 (1 - s + s ^ 2)) := by
  have hq : 0 < 1 - s + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hf2 : Tendsto (fun f : ℝ ↦ f ^ 2) (𝓝[>] 0) (𝓝 0) := by
    convert ((continuous_pow 2 : Continuous fun f : ℝ ↦ f ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds using 2; norm_num
  have hc_eq : (fun f : ℝ ↦ f * capCotSum s f) =ᶠ[𝓝[>] 0] fun f ↦ f ^ 2 + (1 - s + s ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
    rw [(capCot_identities_and_bound s hf).2.1]; field_simp [hf.ne']
  have hβ_eq : (fun f : ℝ ↦ f * capBeta s f) =ᶠ[𝓝[>] 0]
      fun f ↦ Real.sqrt ((f ^ 2 + (1 - s + s ^ 2)) ^ 2 - 3 * f ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
    calc f * capBeta s f
        = Real.sqrt (f ^ 2) * Real.sqrt ((capCotSum s f) ^ 2 - 3) := by
          rw [capBeta_def, Real.sqrt_sq hf.le]
      _ = Real.sqrt (f ^ 2 * ((capCotSum s f) ^ 2 - 3)) := (Real.sqrt_mul (sq_nonneg f) _).symm
      _ = Real.sqrt ((f ^ 2 + (1 - s + s ^ 2)) ^ 2 - 3 * f ^ 2) := by
          congr 1; rw [(capCot_identities_and_bound s hf).2.1]; field_simp [hf.ne']
  have hc_cont : Continuous (fun f : ℝ ↦ f ^ 2 + (1 - s + s ^ 2)) := by fun_prop
  have hβ_cont : Continuous (fun f : ℝ ↦
      Real.sqrt ((f ^ 2 + (1 - s + s ^ 2)) ^ 2 - 3 * f ^ 2)) := by fun_prop
  refine ⟨hf2, Tendsto.congr' hc_eq.symm ?_, Tendsto.congr' hβ_eq.symm ?_⟩
  · convert (hc_cont.tendsto 0).mono_left nhdsWithin_le_nhds using 2; ring
  · convert (hβ_cont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    symm; simpa using Real.sqrt_sq hq.le

/-- Stiff-eigenvalue asymptotic `f * capEig3 s f → 2 * (1 - s + s ^ 2)` as `f → 0⁺`. -/
theorem tendsto_f_mul_capEig3 (s : ℝ) :
    Tendsto (fun f : ℝ ↦ f * capEig3 s f) (𝓝[>] 0) (𝓝 (2 * (1 - s + s ^ 2))) := by
  obtain ⟨_, hc, hβ⟩ := tendsto_f_mul_capCotSum_and_beta s
  have heq : (fun f : ℝ ↦ f * capEig3 s f) = fun f ↦ f * capCotSum s f + f * capBeta s f := by
    ext f; rw [capEig3_def]; ring
  rw [heq, show 2 * (1 - s + s ^ 2) = (1 - s + s ^ 2) + (1 - s + s ^ 2) by ring]
  exact hc.add hβ

/-- Soft-eigenvalue asymptotic `capEig2 s f / f → 3 / (2 * (1 - s + s ^ 2))` as `f → 0⁺`. -/
theorem tendsto_capEig2_div_f (s : ℝ) :
    Tendsto (fun f : ℝ ↦ capEig2 s f / f) (𝓝[>] 0) (𝓝 (3 / (2 * (1 - s + s ^ 2)))) := by
  have hq_ne : 2 * (1 - s + s ^ 2) ≠ 0 := by
    have : 0 < 1 - s + s ^ 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
    positivity
  have heq : (fun f : ℝ ↦ capEig2 s f / f) =ᶠ[𝓝[>] 0] fun f ↦ 3 / (f * capEig3 s f) := by
    filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
    have hp := (capSpectrum_bounds s hf).1
    have he3 : capEig3 s f ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hp; norm_num at hp
    field_simp [hf.ne', he3]; linarith
  exact Tendsto.congr' heq.symm (tendsto_const_nhds.div (tendsto_f_mul_capEig3 s) hq_ne)

/-- Scaled second eigenvector limit `f • capMode2 s f → ![-1 - s, 2 - s, 2 * s - 1]` as `f → 0⁺`.
-/
theorem tendsto_f_smul_capMode2 (s : ℝ) :
    Tendsto (fun f : ℝ ↦ f • capMode2 s f) (𝓝[>] 0) (𝓝 ![-1 - s, 2 - s, 2 * s - 1]) := by
  obtain ⟨hf2, _, hβ⟩ := tendsto_f_mul_capCotSum_and_beta s
  rw [tendsto_pi_nhds]; intro i
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have heq : (fun f : ℝ ↦ (f • capMode2 s f) 0) =ᶠ[𝓝[>] 0]
        fun f ↦ f ^ 2 + (-s * (1 - s) - s) - f * capBeta s f := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
      change f * (capCot3 s f - capCot1 s f - capBeta s f) = _
      rw [capCot1_def, capCot3_def]; field_simp [hf.ne']; ring
    refine Tendsto.congr' heq.symm ?_
    convert (hf2.add (tendsto_const_nhds (x := -s * (1 - s) - s))).sub hβ using 2; simp; ring
  · have heq : (fun f : ℝ ↦ (f • capMode2 s f) 1) =ᶠ[𝓝[>] 0]
        fun f ↦ -f ^ 2 + (s * (1 - s) + (1 - s)) + f * capBeta s f := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
      change f * (-capCot3 s f + capCot2 s f + capBeta s f) = _
      rw [capCot2_def, capCot3_def]; field_simp [hf.ne']; ring
    refine Tendsto.congr' heq.symm ?_
    convert ((hf2.neg).add (tendsto_const_nhds (x := s * (1 - s) + (1 - s)))).add hβ using 2
    simp; ring
  · have heq : (fun f : ℝ ↦ (f • capMode2 s f) 2) =ᶠ[𝓝[>] 0] fun _ ↦ 2 * s - 1 := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
      change f * (capCot1 s f - capCot2 s f) = _
      rw [capCot1_def, capCot2_def]; field_simp [hf.ne']; ring
    exact Tendsto.congr' heq.symm tendsto_const_nhds

/-- Stiff third eigenvector limit `capMode3 s f → ![1 - s, s, -1]` as `f → 0⁺`. -/
theorem tendsto_capMode3 (s : ℝ) :
    Tendsto (fun f : ℝ ↦ capMode3 s f) (𝓝[>] 0) (𝓝 ![1 - s, s, -1]) := by
  obtain ⟨hf2, _, hβ⟩ := tendsto_f_mul_capCotSum_and_beta s
  have hnum : Tendsto (fun f : ℝ ↦ (2 * s - (1 - s) + s * (1 - s)) - f ^ 2 + f * capBeta s f)
      (𝓝[>] 0) (𝓝 (3 * s)) := by
    convert ((tendsto_const_nhds (x := 2 * s - (1 - s) + s * (1 - s))).sub hf2).add hβ using 2
    ring
  have hden : Tendsto (fun f : ℝ ↦ (1 + 2 * s * (1 - s)) - 2 * f ^ 2 + 2 * (f * capBeta s f))
      (𝓝[>] 0) (𝓝 3) := by
    convert ((tendsto_const_nhds (x := 1 + 2 * s * (1 - s))).sub (hf2.const_mul 2)).add
      (hβ.const_mul 2) using 2
    ring
  have hα : Tendsto (fun f : ℝ ↦ capAlpha s f) (𝓝[>] 0) (𝓝 s) := by
    have heq : (fun f : ℝ ↦ capAlpha s f) =ᶠ[𝓝[>] 0] fun f ↦
        ((2 * s - (1 - s) + s * (1 - s)) - f ^ 2 + f * capBeta s f) /
          ((1 + 2 * s * (1 - s)) - 2 * f ^ 2 + 2 * (f * capBeta s f)) := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
      rw [capAlpha_def, capCot1_def, capCot2_def, capCot3_def]; field_simp [hf.ne']; ring
    refine Tendsto.congr' heq.symm ?_
    convert hnum.div hden (by norm_num) using 2; ring
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simpa [capMode3_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hα
  · simpa [capMode3_def] using hα
  · simp [capMode3_def]

/-- Totalized function extending `f ↦ localDirichletEnergy (capTriangle L₀ hL₀ s f hf) u` (`0` for
`f ≤ 0`) for `f → 0⁺` filter limits. -/
noncomputable def capEnergyAt (L₀ : ℝ) (hL₀ : 0 < L₀) (s : ℝ) (u : Fin 3 → ℝ) (f : ℝ) : ℝ :=
  if hf : 0 < f then localDirichletEnergy (capTriangle L₀ hL₀ s f hf) u else 0

theorem capEnergyAt_of_pos {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) (u : Fin 3 → ℝ) {f : ℝ} (hf : 0 < f) :
    capEnergyAt L₀ hL₀ s u f = localDirichletEnergy (capTriangle L₀ hL₀ s f hf) u := by
  simp [capEnergyAt, hf]

/-- Locking theorem and needle specializations (`s = 0`, `s = 1`): equivalence of
`span {v_1, lim(f • v_2)}`, orthogonality to `![1 - s, s, -1]`, and
`u 2 = (1 - s) * u 0 + s * u 1`, plus the `f → 0⁺` dichotomy (`nhds 0` vs. `Filter.atTop`). -/
theorem tendsto_capEnergyAt_dichotomy {L₀ : ℝ} (hL₀ : 0 < L₀) (s : ℝ) (u : Fin 3 → ℝ) :
    (u ∈ Submodule.span ℝ ({![1, 1, 1], ![-1 - s, 2 - s, 2 * s - 1]} : Set (Fin 3 → ℝ)) ↔
      dotProduct u ![1 - s, s, -1] = 0) ∧
    (dotProduct u ![1 - s, s, -1] = 0 ↔ u 2 = (1 - s) * u 0 + s * u 1) ∧
    (∀ {f : ℝ} (hf : 0 < f), localDirichletEnergy (capTriangle L₀ hL₀ s f hf) u =
      (1 / 4) * f * (u 1 - u 0) ^ 2 + (u 2 - ((1 - s) * u 0 + s * u 1)) ^ 2 / (4 * f)) ∧
    (u 2 = (1 - s) * u 0 + s * u 1 → Tendsto (capEnergyAt L₀ hL₀ s u) (𝓝[>] 0) (𝓝 0)) ∧
    (u 2 ≠ (1 - s) * u 0 + s * u 1 → Tendsto (capEnergyAt L₀ hL₀ s u) (𝓝[>] 0) atTop) ∧
    (dotProduct u ![1, 0, -1] = 0 ↔ u 2 = u 0) ∧
    (dotProduct u ![0, 1, -1] = 0 ↔ u 2 = u 1) := by
  have hdot : dotProduct u ![1 - s, s, -1] = 0 ↔ u 2 = (1 - s) * u 0 + s * u 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hspan :
      u ∈ Submodule.span ℝ ({![1, 1, 1], ![-1 - s, 2 - s, 2 * s - 1]} : Set (Fin 3 → ℝ)) ↔
        dotProduct u ![1 - s, s, -1] = 0 := by
    rw [hdot, Submodule.mem_span_pair]
    refine ⟨?_, fun hu2 ↦ ⟨u 0 - ((u 1 - u 0) / 3) * (-1 - s), (u 1 - u 0) / 3, ?_⟩⟩
    · rintro ⟨a, b, rfl⟩; simp; ring
    · ext i; fin_cases i <;> simp <;> linarith
  have hform {f : ℝ} (hf : 0 < f) : localDirichletEnergy (capTriangle L₀ hL₀ s f hf) u =
      (1 / 4) * f * (u 1 - u 0) ^ 2 + (u 2 - ((1 - s) * u 0 + s * u 1)) ^ 2 / (4 * f) := by
    rw [localDirichletEnergy_eq_half_dotProduct,
      localLaplaceStiffness_capTriangle_eq_half_cotangentStiffnessMatrix hL₀ s hf]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
      cotangentStiffnessMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, capCot1_def, capCot2_def,
      capCot3_def]
    field_simp [hf.ne']; ring
  refine ⟨hspan, hdot, hform, fun hu ↦ ?_, fun hne ↦ ?_, ?_, ?_⟩
  · have heq : capEnergyAt L₀ hL₀ s u =ᶠ[𝓝[>] 0] fun f ↦ (1 / 4) * f * (u 1 - u 0) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
      rw [capEnergyAt_of_pos hL₀ s u hf, hform hf, hu, sub_self]; norm_num
    refine Tendsto.congr' heq.symm ?_
    have hc : Continuous (fun f : ℝ ↦ (1 / 4) * f * (u 1 - u 0) ^ 2) := by fun_prop
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2; ring
  · set c : ℝ := (u 2 - ((1 - s) * u 0 + s * u 1)) ^ 2 / 4
    have hc_pos : 0 < c := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by norm_num)
    have hlow : ∀ᶠ f in 𝓝[>] (0 : ℝ), c * f⁻¹ ≤ capEnergyAt L₀ hL₀ s u f := by
      filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
      rw [capEnergyAt_of_pos hL₀ s u hf, hform hf]
      linarith [show 0 ≤ (1 / 4) * f * (u 1 - u 0) ^ 2 by positivity,
        show (u 2 - ((1 - s) * u 0 + s * u 1)) ^ 2 / (4 * f) = c * f⁻¹ by dsimp only [c]; ring]
    exact tendsto_atTop_mono' _ hlow (Tendsto.const_mul_atTop hc_pos tendsto_inv_nhdsGT_zero)
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Source Discrepancy Witnesses on the Right-Isosceles Cap `(0, 0), (2, 0), (1, 1)` -/

/-- Counterexample witness on `L₀ = 2, s = 1 / 2, f = 1 / 2`: `localLaplaceStiffness` has `(2, 2)`
entry `1` whereas `cotangentStiffnessMatrix (1 / 2) (1 / 2)` has `(2, 2)` entry `2`. -/
theorem localLaplaceStiffness_ne_cotangentStiffnessMatrix_witness :
    let T := capTriangle 2 (by norm_num) (1 / 2) (1 / 2) (by norm_num)
    (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ 1 ∧
    localLaplaceStiffness T 2 2 = 1 ∧
    cotangentStiffnessMatrix (1 / 2) (1 / 2) 2 2 = 2 ∧
    localLaplaceStiffness T ≠ cotangentStiffnessMatrix (1 / 2) (1 / 2) := by
  intro T
  have h11 : localLaplaceStiffness T 2 2 = 1 := by
    rw [localLaplaceStiffness_capTriangle_eq_half_cotangentStiffnessMatrix]
    norm_num [cotangentStiffnessMatrix_def, capCot1_def, capCot2_def]
  have hcot : cotangentStiffnessMatrix (1 / 2) (1 / 2) 2 2 = 2 := by
    norm_num [cotangentStiffnessMatrix_def, capCot1_def, capCot2_def]
  exact ⟨by norm_num, h11, hcot, fun heq ↦ by linarith [congrFun (congrFun heq 2) 2]⟩

/-- Counterexample witness at `s = 1 / 2`: `capMode2 (1 / 2) f 2 = 0` for all `f`, so `capMode2`
cannot converge to `![1 / 2, 1 / 2, -1]` as `f → 0⁺`, whereas `capMode3 (1 / 2) f` does. -/
theorem not_tendsto_capMode2_limit_witness :
    (∀ f : ℝ, capMode2 (1 / 2) f 2 = 0) ∧
    ¬ Tendsto (fun f : ℝ ↦ capMode2 (1 / 2) f) (𝓝[>] 0) (𝓝 ![1 / 2, 1 / 2, -1]) ∧
    Tendsto (fun f : ℝ ↦ capMode3 (1 / 2) f) (𝓝[>] 0) (𝓝 ![1 / 2, 1 / 2, -1]) := by
  have hz (f : ℝ) : capMode2 (1 / 2) f 2 = 0 := by
    simp [capMode2_def, capCot1_def, capCot2_def]; ring
  refine ⟨hz, fun ht ↦ ?_, ?_⟩
  · have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    have ht2 := (tendsto_pi_nhds.mp ht) 2
    simp only [hz, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at ht2
    have h01 : (0 : ℝ) = -1 := tendsto_nhds_unique tendsto_const_nhds ht2
    norm_num at h01
  · convert tendsto_capMode3 (1 / 2) using 2; ext i; fin_cases i <;> norm_num

/-- Counterexample witness at `s = 1 / 2, f = 1 / 2`: `cotangentModeEnergy` of `capMode3` is
`9 / 4` (`= ((c + β) / 2) * ‖v_3‖^2`), distinct from `((c - β) / 2) * ‖v_3‖^2 = 3 / 4`. -/
theorem capMode3_energy_ne_sub_beta_witness :
    cotangentModeEnergy (1 / 2) (1 / 2) (capMode3 (1 / 2) (1 / 2)) = 9 / 4 ∧
    ((capCotSum (1 / 2) (1 / 2) - capBeta (1 / 2) (1 / 2)) / 2) *
        dotProduct (capMode3 (1 / 2) (1 / 2)) (capMode3 (1 / 2) (1 / 2)) = 3 / 4 ∧
    (1 / 2) * capEig3 (1 / 2) (1 / 2) *
        dotProduct (capMode3 (1 / 2) (1 / 2)) (capMode3 (1 / 2) (1 / 2)) ≠
      ((capCotSum (1 / 2) (1 / 2) - capBeta (1 / 2) (1 / 2)) / 2) *
        dotProduct (capMode3 (1 / 2) (1 / 2)) (capMode3 (1 / 2) (1 / 2)) := by
  have hc : capCotSum (1 / 2) (1 / 2) = 2 := by
    norm_num [capCotSum_def, capCot1_def, capCot2_def, capCot3_def]
  have hβ : capBeta (1 / 2) (1 / 2) = 1 := by rw [capBeta_def, hc]; norm_num
  have hα : capAlpha (1 / 2) (1 / 2) = 1 / 2 := by
    rw [capAlpha_def, hβ]; norm_num [capCot1_def, capCot2_def, capCot3_def]
  have hdot : dotProduct (capMode3 (1 / 2) (1 / 2)) (capMode3 (1 / 2) (1 / 2)) = 3 / 2 := by
    rw [capMode3_def, hα]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hne_eq : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ (1 / 2, Real.sqrt 3 / 2) := fun h ↦ by
    have hsq : ((1 / 2 : ℝ)) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := congrArg (fun p : ℝ × ℝ ↦ p.2 ^ 2) h
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have heig := capTriangle_eigenpairs_orthogonality_and_energies zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) hne_eq (by norm_num) (by norm_num)
  have he3 := heig.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [he3, hc, hβ, hdot]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [capEig3_def, hc, hβ]; norm_num

end Papers.arxiv_2411_17564
