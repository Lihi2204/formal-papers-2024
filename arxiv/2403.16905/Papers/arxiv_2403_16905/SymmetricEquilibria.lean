module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2403_16905.LocalStability
public import Papers.arxiv_2403_16905.SymmetricCurves

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unstable Zhou–Kadanoff Equilibrium and Upper-Boundary Fixed Point in the Symmetric Case

Section 4.1.1 (Theorem 2) and Section 4.1.2 (Proposition 5) of
Théophile Dolmaire and Juan J. L. Velázquez, *Properties of some dynamical systems for three
collapsing inelastic particles* (`arXiv:2403.16905v1`), proved under standard Lean axioms:
fixed-point classification of `oneCollisionMap r b b θ`, exact Jacobian `zkJacobianMatrix r b θ`,
`1 - Tr(J) + det(J) < 0`, eigenvalue `μ > 1`, nonlinear instability of `zkEquilibrium r b θ`,
stability equivalence for `(flatFixedMinus r α, 0)` with Theorem 2 erratum counterexamples, and
uniqueness, negative vertical derivative, and two-step escape for `upperBoundaryFixedPt b`.
-/

public section

namespace Papers.arxiv_2403_16905

private theorem rpow_sum_pos {r : ℝ} (hr : 0 < r) : 0 < r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) :=
  add_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _)

/-! ### Zhou–Kadanoff equilibrium and fixed-point classification -/

/-- Zhou–Kadanoff equilibrium `(x₀, y₀)` of `oneCollisionMap r b b θ`. -/
noncomputable def zkEquilibrium (r b θ : ℝ) : ℝ × ℝ :=
  (symmCurvesInterX r (reducedAlpha r θ), symmY b (symmCurvesInterW r (reducedAlpha r θ)))

theorem zkEquilibrium_def (r b θ : ℝ) :
    zkEquilibrium r b θ = (symmCurvesInterX r (reducedAlpha r θ),
      symmY b (symmCurvesInterW r (reducedAlpha r θ))) := by rfl

/-- Domain, coordinate, and fixed-point properties of `zkEquilibrium r b θ`. -/
theorem zkEquilibrium_spec {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hα : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ) :
    let p := zkEquilibrium r b θ; let α := reducedAlpha r θ
    0 < p.1 ∧ p.1 < r ^ ((2 : ℝ) / 3) ∧ 0 < p.2 ∧ p.2 < 1 / (2 * b) ∧
      symmW b p.2 = symmCurvesInterW r α ∧
      Function.IsFixedPt (oneCollisionMap r b b θ) p ∧
      Function.IsFixedPt (twoCollisionMap r b b θ) p ∧
      p ∈ twoCollisionDomain r b b θ := by
  intro p α; have hα_pos : 0 < α := lt_trans (rpow_sum_pos hr.1) hα
  have hp1 : p.1 = symmCurvesInterX r α := congrArg Prod.fst (zkEquilibrium_def r b θ)
  have hp2 : p.2 = symmY b (symmCurvesInterW r α) := congrArg Prod.snd (zkEquilibrium_def r b θ)
  obtain ⟨hx_gt, -, hw_lt1, -, hw_cb, hhyp, hcub, -⟩ := symmCurvesInter_spec hr hα_pos.le
  have hx_pos : 0 < p.1 := hp1 ▸ lt_trans (div_pos hr.1 (by linarith)) hx_gt
  have hw_pos : 0 < symmCurvesInterW r α := (symmCurvesInterW_pos_iff hr hα_pos.le).mpr hα
  have hx_lt_xC : p.1 < r ^ ((2 : ℝ) / 3) := (strictAntiOn_cubicBranch hr.1).lt_iff_gt
    (Real.rpow_nonneg hr.1.le _) hx_pos.le |>.mp
    (by rw [cubicBranch_rpow_two_thirds hr.1, hp1, ← hw_cb]; exact hw_pos)
  have hy_pos : 0 < p.2 := hp2 ▸ (symmY_pos_iff hb hw_lt1.le).mpr hw_pos
  have hy_lt : p.2 < 1 / (2 * b) := by
    rw [hp2, symmY_eq]; exact (div_lt_div_iff_of_pos_right (by positivity)).mpr
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr hw_lt1)])
  have hw_eq : symmW b p.2 = symmCurvesInterW r α := hp2 ▸ symmW_symmY hb.ne' hw_lt1.le
  have hp_eta : (p.1, p.2) = p := Prod.mk.eta
  have hfix1 : Function.IsFixedPt (oneCollisionMap r b b θ) p := hp_eta ▸
    (isFixedPt_oneCollisionMap_symm_pos_iff hr.1 hb hx_pos hy_pos).mpr
      ⟨hy_lt, by rwa [hp1, hw_eq], by rwa [hp1, hw_eq]⟩
  have hfix2 : Function.IsFixedPt (twoCollisionMap r b b θ) p := by
    rw [Function.IsFixedPt, twoCollisionMap_apply, hfix1.eq, hfix1.eq]
  have hw2 :=
    (isTwoCollisionWellDefined_of_isFixedPt_symm hr.1 hx_pos (hp_eta.symm ▸ hfix1)).2.2
  refine ⟨hx_pos, hx_lt_xC, hy_pos, hy_lt, hw_eq, hfix1, hfix2, ?_⟩
  rw [mem_twoCollisionDomain_iff]; intro n; dsimp only; rw [hfix2.iterate n, hfix1.eq]
  exact ⟨hx_pos.le, hy_pos.le, hx_pos.le, hy_pos.le, hp_eta ▸ hw2⟩

private theorem flat_quad_eq_zero_iff {r α x : ℝ} :
    x ^ 2 - α * x + r = 0 ↔
      4 * r ≤ α ^ 2 ∧ (x = flatFixedMinus r α ∨ x = flatFixedPlus r α) := by
  refine ⟨fun hq ↦ ?_, fun ⟨hΔ, hroot⟩ ↦ ?_⟩
  · have hΔ : 4 * r ≤ α ^ 2 := by nlinarith [sq_nonneg (2 * x - α),
      show (2 * x - α) ^ 2 + (4 * r - α ^ 2) = 4 * (x ^ 2 - α * x + r) by ring]
    have hfac : (x - flatFixedMinus r α) * (x - flatFixedPlus r α) = 0 := by
      linear_combination hq - x * flatFixedMinus_add_flatFixedPlus r α +
        flatFixedMinus_mul_flatFixedPlus hΔ
    exact ⟨hΔ, (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp⟩
  · have hfac : (x - flatFixedMinus r α) * (x - flatFixedPlus r α) = 0 := by
      rcases hroot with rfl | rfl <;> simp
    linear_combination hfac + x * flatFixedMinus_add_flatFixedPlus r α -
      flatFixedMinus_mul_flatFixedPlus hΔ

/-- Complete classification of fixed points of `oneCollisionMap r b b θ` in
`{p | 0 < p.1 ∧ 0 < p.2}`. -/
theorem fixedPoints_oneCollisionMap_symm_pos {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hθ : θ ∈ Set.Ico (Real.pi / 2) Real.pi) :
    let α := reducedAlpha r θ
    (α ≤ r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) →
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) p} = ∅) ∧
    (r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α →
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) p} =
        {zkEquilibrium r b θ}) := by
  intro α; have hα0 : 0 ≤ α := reducedAlpha_nonneg hr.1.le ⟨hθ.1, hθ.2.le⟩
  have huniq : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → Function.IsFixedPt (oneCollisionMap r b b θ) p →
      0 < symmCurvesInterW r α ∧ p = zkEquilibrium r b θ := fun p hx hy hfix ↦ by
    have hp_eta : (p.1, p.2) = p := Prod.mk.eta
    obtain ⟨hy_lt, hhyp, hcub⟩ :=
      (isFixedPt_oneCollisionMap_symm_pos_iff hr.1 hb hx hy).mp (hp_eta.symm ▸ hfix)
    have hrad : 0 < 1 - 2 * b * p.2 := by linarith [(lt_div_iff₀' (by positivity)).mp hy_lt]
    have hw_lt1 : symmW b p.2 < 1 :=
      (symmW_eq b p.2).symm ▸ sub_lt_self 1 (Real.sqrt_pos.mpr hrad)
    obtain ⟨hx_eq, hw_eq⟩ :=
      (symmCurvesInter_spec hr hα0).2.2.2.2.2.2.2 p.1 (symmW b p.2) hx hw_lt1.le hhyp hcub
    have hw_pos : 0 < symmW b p.2 := by
      rw [symmW_eq]
      linarith [Real.sqrt_one, Real.sqrt_lt_sqrt hrad.le (by nlinarith : 1 - 2 * b * p.2 < 1)]
    exact ⟨hw_eq ▸ hw_pos, by
      rw [zkEquilibrium_def]; exact Prod.ext hx_eq (by rw [← hw_eq, symmY_symmW hb.ne' hrad.le])⟩
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hy hfix; linarith [(symmCurvesInterW_pos_iff hr hα0).mp (huniq p hx hy hfix).1]
  · ext p; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hy, hfix⟩ ↦ (huniq p hx hy hfix).2, fun h ↦ ?_⟩
    obtain ⟨hx, -, hy, -, -, hfix, -, -⟩ := zkEquilibrium_spec hr hb hgt; exact h ▸ ⟨hx, hy, hfix⟩

/-- Complete classification of fixed points of `oneCollisionMap r b b θ` in
`{p | 0 < p.1 ∧ 0 ≤ p.2}`. -/
theorem fixedPoints_oneCollisionMap_symm_nonneg {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hθ : θ ∈ Set.Ico (Real.pi / 2) Real.pi) :
    let α := reducedAlpha r θ
    (α ≤ r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) →
      ∀ p : ℝ × ℝ, (0 < p.1 ∧ 0 ≤ p.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) p) ↔
        p.2 = 0 ∧ 4 * r ≤ α ^ 2 ∧ (p.1 = flatFixedMinus r α ∨ p.1 = flatFixedPlus r α)) ∧
    (r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α →
      4 * r < α ^ 2 ∧ flatFixedMinus r α ≠ flatFixedPlus r α ∧
      zkEquilibrium r b θ ≠ (flatFixedMinus r α, 0) ∧
      zkEquilibrium r b θ ≠ (flatFixedPlus r α, 0) ∧
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) p} =
        {(flatFixedMinus r α, 0), (flatFixedPlus r α, 0), zkEquilibrium r b θ}) := by
  intro α; have hα0 : 0 ≤ α := reducedAlpha_nonneg hr.1.le ⟨hθ.1, hθ.2.le⟩
  obtain ⟨hpos_empty, hpos_zk⟩ := fixedPoints_oneCollisionMap_symm_pos hr hb hθ
  have hsplit : ∀ p : ℝ × ℝ,
      (0 < p.1 ∧ 0 ≤ p.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) p) ↔
        (p.2 = 0 ∧ 4 * r ≤ α ^ 2 ∧ (p.1 = flatFixedMinus r α ∨ p.1 = flatFixedPlus r α)) ∨
          p ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) q} := by
    rintro ⟨x, y⟩; simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨hx, hy, hfix⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · exact Or.inl (((isFixedPt_oneCollisionMap_symm_nonneg_iff hr.1 hb hx le_rfl).mp hfix).elim
          (fun ⟨_, hq⟩ ↦ ⟨rfl, flat_quad_eq_zero_iff.mp hq⟩) (fun ⟨h0, _⟩ ↦ (lt_irrefl 0 h0).elim))
      · exact Or.inr ⟨hx, hy_pos, hfix⟩
    · rintro (⟨rfl, hΔ, hroot⟩ | ⟨hx, hy, hfix⟩)
      · have hα_pos : 0 < α := lt_of_le_of_ne hα0 fun h0 ↦ by rw [← h0] at hΔ; linarith [hr.1]
        have hx : 0 < x := hroot.elim (fun h ↦ h ▸ flatFixedMinus_pos hr.1 hα_pos)
          fun h ↦ h ▸ lt_of_lt_of_le (flatFixedMinus_pos hr.1 hα_pos)
            (flatFixedMinus_le_flatFixedPlus r α)
        exact ⟨hx, le_rfl, (isFixedPt_oneCollisionMap_symm_nonneg_iff hr.1 hb hx le_rfl).mpr
          (Or.inl ⟨rfl, flat_quad_eq_zero_iff.mpr ⟨hΔ, hroot⟩⟩)⟩
      · exact ⟨hx, hy.le, hfix⟩
  refine ⟨fun hle p ↦ by rw [hsplit p, hpos_empty hle]; simp, fun hgt ↦ ?_⟩
  have hΔ : 4 * r < α ^ 2 := four_mul_lt_sq_of_rpow_sum_lt hr hgt
  obtain ⟨-, -, hzk2, -, -, -, -, -⟩ := zkEquilibrium_spec hr hb hgt
  refine ⟨hΔ, (flatFixedMinus_lt_flatFixedPlus hΔ).ne, fun h ↦ by linarith [congrArg Prod.snd h],
    fun h ↦ by linarith [congrArg Prod.snd h], ?_⟩
  ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, hsplit (x, y), hpos_zk hgt, Set.mem_singleton_iff,
    Set.mem_insert_iff, Prod.mk.injEq]
  exact ⟨fun h ↦ h.elim (fun ⟨hy, _, hr⟩ ↦ hr.imp (⟨·, hy⟩) fun h1 ↦ Or.inl ⟨h1, hy⟩)
    (Or.inr ∘ Or.inr), fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, hΔ.le, Or.inl h1⟩)
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, hΔ.le, Or.inr h1⟩) (Or.inr ·)⟩

/-! ### Exact Jacobian, eigenvalue strictly above `1`, and nonlinear instability -/

/-- Exact `2 × 2` Jacobian matrix of `oneCollisionMap r b b θ` at `zkEquilibrium r b θ`. -/
noncomputable def zkJacobianMatrix (r b θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let α := reducedAlpha r θ; let x := symmCurvesInterX r α
  let w := symmCurvesInterW r α; let D := (α + 1) * w + x - α
  Matrix.of ![![r * (1 - w) / D ^ 2, r * b * (x + 1) / ((1 - w) * D ^ 2)],
    ![w * (α * (w - 1) - x) / (b * D ^ 3),
      ((x + w) * D - 2 * (α + 1) * w * (x + w / 2)) / ((1 - w) * D ^ 3)]]

theorem zkJacobianMatrix_def (r b θ : ℝ) :
    zkJacobianMatrix r b θ =
      let α := reducedAlpha r θ; let x := symmCurvesInterX r α
      let w := symmCurvesInterW r α; let D := (α + 1) * w + x - α
      Matrix.of ![![r * (1 - w) / D ^ 2, r * b * (x + 1) / ((1 - w) * D ^ 2)],
        ![w * (α * (w - 1) - x) / (b * D ^ 3),
          ((x + w) * D - 2 * (α + 1) * w * (x + w / 2)) / ((1 - w) * D ^ 3)]] := by rfl

/-- Agreement of `oneCollisionJacobian` at `zkEquilibrium r b θ` with `zkJacobianMatrix r b θ` and
Fréchet differentiability of `oneCollisionMap r b b θ` at `zkEquilibrium r b θ`. -/
theorem hasFDerivAt_oneCollisionMap_zkEquilibrium {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hα : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ) :
    oneCollisionJacobian r b b θ (zkEquilibrium r b θ) = zkJacobianMatrix r b θ ∧
      HasFDerivAt (oneCollisionMap r b b θ) (jacobianCLM (zkJacobianMatrix r b θ))
        (zkEquilibrium r b θ) := by
  let p := zkEquilibrium r b θ; let α := reducedAlpha r θ
  let x := symmCurvesInterX r α; let w := symmCurvesInterW r α; let D := (α + 1) * w + x - α
  obtain ⟨-, -, -, hy_lt, hw_eq, -, -, -⟩ := zkEquilibrium_spec hr hb hα
  obtain ⟨-, -, hw_lt1, -, -, hhyp, -, -⟩ :=
    symmCurvesInter_spec hr (lt_trans (rpow_sum_pos hr.1) hα).le
  have hrad : 0 < 1 - 2 * b * p.2 := by linarith [(lt_div_iff₀' (by positivity)).mp hy_lt]
  have hs_eq : Real.sqrt (1 - 2 * b * p.2) = 1 - w := by
    have := symmW_eq b p.2; rw [hw_eq] at this; linarith
  have hp1_eq : p.1 = x := congrArg Prod.fst (zkEquilibrium_def r b θ)
  have hden_eq : oneCollisionDenom r b b θ p = -D := by
    rw [← (Prod.mk.eta : (p.1, p.2) = p), oneCollisionDenom_symm_eq_w hb.ne', hp1_eq, hw_eq]
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    rw [hyperbolaImplicit_def] at hhyp; change x * D - r * (w - 1) = 0 at hhyp
    rw [h0, mul_zero] at hhyp; linarith [mul_neg_of_pos_of_neg hr.1 (by linarith : w - 1 < 0)]
  have hJ_eq : oneCollisionJacobian r b b θ p = zkJacobianMatrix r b θ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, oneCollisionJacobian_def,
        zkJacobianMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · rw [hs_eq, hden_eq]; ring
    · rw [hp1_eq, hs_eq, hden_eq, div_self hb.ne', div_one]; ring
    · rw [hp1_eq, hs_eq, hden_eq]; change _ = w * (α * (w - 1) - x) / (b * D ^ 3)
      field_simp [hb.ne', hD_ne]; ring
    · rw [hp1_eq, hs_eq, hden_eq, div_self hb.ne']
      change _ = ((x + w) * D - 2 * (α + 1) * w * (x + w / 2)) / ((1 - w) * D ^ 3)
      field_simp [sub_ne_zero.mpr hw_lt1.ne', hD_ne]; ring
  exact ⟨hJ_eq, hJ_eq ▸ hasFDerivAt_oneCollisionMap hb.ne' hb.ne' hrad
    (hden_eq ▸ neg_ne_zero.mpr hD_ne)⟩

private theorem zkJacobian_algebra {r b α x w : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hr0 : 0 < r) (hb : 0 < b) (hα_pos : 0 < α) (hx_pos : 0 < x) (hx_lt1 : x < 1)
    (hw_pos : 0 < w) (hw_lt1 : w < 1)
    (hhyp : x * ((α + 1) * w + x - α) - r * (w - 1) = 0)
    (hcub : 2 * x ^ 2 * (x + w / 2) - r ^ 2 * (2 - w) * (w - 1) ^ 2 = 0)
    (hM00 : M 0 0 = r * (1 - w) / ((α + 1) * w + x - α) ^ 2)
    (hM01 : M 0 1 = r * b * (x + 1) / ((1 - w) * ((α + 1) * w + x - α) ^ 2))
    (hM10 : M 1 0 = w * (α * (w - 1) - x) / (b * ((α + 1) * w + x - α) ^ 3))
    (hM11 : M 1 1 = ((x + w) * ((α + 1) * w + x - α) - 2 * (α + 1) * w * (x + w / 2)) /
      ((1 - w) * ((α + 1) * w + x - α) ^ 3)) :
    0 < M 0 0 ∧ 0 < 1 - M 0 0 ∧ 0 < M 0 1 ∧ 0 < M 1 0 ∧ 1 - M 1 1 < 0 ∧
      1 - Matrix.trace M + Matrix.det M < 0 := by
  obtain ⟨D, hD_def⟩ : ∃ D, (α + 1) * w + x - α = D := ⟨_, rfl⟩
  rw [hD_def] at hhyp hM00 hM01 hM10 hM11; clear hD_def
  have h1mw : 0 < 1 - w := sub_pos.mpr hw_lt1; have h2mw : 0 < 2 - w := by linarith
  have hD_neg : D < 0 := by
    by_contra! hD0
    linarith [mul_nonneg hx_pos.le hD0, mul_neg_of_pos_of_neg hr0 (by linarith : w - 1 < 0)]
  have hnegD : 0 < -D := neg_pos.mpr hD_neg; have hD2_pos : 0 < D ^ 2 := sq_pos_of_neg hD_neg
  have hD2_rel : (2 - w) * D ^ 2 = 2 * x + w := by
    have hmul : x ^ 2 * ((2 - w) * D ^ 2 - (2 * x + w)) = 0 := by
      linear_combination (2 - w) * (x * D + r * (w - 1)) * hhyp - hcub
    linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hx_pos.ne')]
  have hx_lt_negD : x < -D := by
    have hsq_pos : 0 < (2 - w) * (D ^ 2 - x ^ 2) := by
      rw [show (2 - w) * (D ^ 2 - x ^ 2) = 2 * x * (1 - x) + w * (1 + x ^ 2) by
        linear_combination hD2_rel]; nlinarith [sq_nonneg x]
    have habs := sq_lt_sq.mp (show x ^ 2 < (-D) ^ 2 by nlinarith)
    rwa [abs_of_pos hx_pos, abs_of_pos hnegD] at habs
  have h1m00 : 0 < 1 - M 0 0 := by
    rw [hM00, show 1 - r * (1 - w) / D ^ 2 = ((-D) * (-D - x)) / D ^ 2 by
      field_simp [hD_neg.ne]; linear_combination -hhyp]
    exact div_pos (mul_pos hnegD (by linarith)) hD2_pos
  have h01_pos : 0 < M 0 1 := by rw [hM01]; positivity
  have h10_pos : 0 < M 1 0 := by
    rw [hM10]; exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hw_pos (by nlinarith))
      (mul_neg_of_pos_of_neg hb (Odd.pow_neg (by decide) hD_neg))
  have h1m11 : 1 - M 1 1 < 0 := by
    set N := (1 - w) * D ^ 3 - (x + w) * D + 2 * (α + 1) * w * (x + w / 2)
    have h2mw_N : 0 < (2 - w) * N := by
      rw [show (2 - w) * N = (-D) * w * (x + 1) + (2 - w) * (α + 1) * w * (2 * x + w) by
        dsimp only [N]; linear_combination (1 - w) * D * hD2_rel]; positivity
    rw [show 1 - M 1 1 = N / ((1 - w) * D ^ 3) by
      rw [hM11]; dsimp only [N]; field_simp [h1mw.ne', hD_neg.ne]; ring]
    exact div_neg_of_pos_of_neg (pos_of_mul_pos_right h2mw_N h2mw.le)
      (mul_neg_of_pos_of_neg h1mw (Odd.pow_neg (by decide) hD_neg))
  refine ⟨by rw [hM00]; positivity, h1m00, h01_pos, h10_pos, h1m11, ?_⟩
  rw [show 1 - Matrix.trace M + Matrix.det M = (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0 by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring]
  linarith [mul_neg_of_pos_of_neg h1m00 h1m11, mul_pos h01_pos h10_pos]

/-- Entry signs and stability inequality `1 - Tr(J) + det(J) < 0` for `zkJacobianMatrix r b θ`. -/
theorem zkJacobianMatrix_stability_ineq {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hα : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ) :
    let J := zkJacobianMatrix r b θ
    0 < J 0 0 ∧ 0 < 1 - J 0 0 ∧ 0 < J 0 1 ∧ 0 < J 1 0 ∧ 1 - J 1 1 < 0 ∧
      1 - Matrix.trace J + Matrix.det J < 0 := by
  intro J; have hα_pos : 0 < reducedAlpha r θ := lt_trans (rpow_sum_pos hr.1) hα
  obtain ⟨hx_pos, hx_lt_xC, -, -, -, -, -, -⟩ := zkEquilibrium_spec hr hb hα
  rw [congrArg Prod.fst (zkEquilibrium_def r b θ)] at hx_pos hx_lt_xC
  obtain ⟨-, -, hw_lt1, -, -, hhyp, hcub, -⟩ := symmCurvesInter_spec hr hα_pos.le
  rw [hyperbolaImplicit_def] at hhyp; rw [cubicImplicit_def] at hcub
  exact zkJacobian_algebra hr.1 hb hα_pos hx_pos
    (lt_trans hx_lt_xC (Real.rpow_lt_one hr.1.le hr.2 (by norm_num)))
    ((symmCurvesInterW_pos_iff hr hα_pos.le).mpr hα) hw_lt1 hhyp hcub
    (by simp [J, zkJacobianMatrix_def]) (by simp [J, zkJacobianMatrix_def])
    (by simp [J, zkJacobianMatrix_def]) (by simp [J, zkJacobianMatrix_def])

private theorem trace_det_eigenpair {M : Matrix (Fin 2) (Fin 2) ℝ}
    (ht_gt1 : 1 < Matrix.trace M) (hineq : 1 - Matrix.trace M + Matrix.det M < 0) :
    ∃ μ₁ μ₂ S : ℝ, 0 < S ∧ 1 < μ₂ ∧ |μ₁| < μ₂ ∧ μ₂ - μ₁ = S ∧
      μ₁ + μ₂ = M 0 0 + M 1 1 ∧ μ₁ * μ₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0 ∧
      μ₂ ^ 2 - Matrix.trace M * μ₂ + Matrix.det M = 0 := by
  set t := Matrix.trace M; set d := Matrix.det M
  have hdisc : 0 < t ^ 2 - 4 * d := by
    linarith [sq_nonneg (t - 2), show (t - 2) ^ 2 - 4 * (1 - t + d) = t ^ 2 - 4 * d by ring]
  set S := Real.sqrt (t ^ 2 - 4 * d); have hS_pos : 0 < S := Real.sqrt_pos.mpr hdisc
  have hS_sq : S ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc.le
  have hS_gt : 2 - t < S := lt_of_le_of_lt (le_abs_self _)
    ((abs_of_pos hS_pos) ▸ sq_lt_sq.mp (by linarith : (2 - t) ^ 2 < S ^ 2))
  refine ⟨(t - S) / 2, (t + S) / 2, S, hS_pos, by linarith,
    abs_lt.mpr ⟨by linarith, by linarith⟩, by ring,
    by linarith [Matrix.trace_fin_two M],
    by rw [← Matrix.det_fin_two M]; linear_combination -hS_sq / 4,
    by linear_combination hS_sq / 4⟩

/-- Existence of a real eigenvalue `μ > 1` with a positive-quadrant eigenvector for
`zkJacobianMatrix r b θ`. -/
theorem exists_zkJacobianMatrix_eigenvalue_gt_one {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hα : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ) :
    let J := zkJacobianMatrix r b θ
    ∃ μ > 1, μ ^ 2 - Matrix.trace J * μ + Matrix.det J = 0 ∧
      ∃ v : ℝ × ℝ, 0 < v.1 ∧ 0 < v.2 ∧ jacobianCLM J v = μ • v := by
  intro J; dsimp only [J]
  obtain ⟨M, hJM⟩ : ∃ M, zkJacobianMatrix r b θ = M := ⟨_, rfl⟩
  have hstab := zkJacobianMatrix_stability_ineq hr hb hα
  dsimp only at hstab; rw [hJM] at hstab ⊢; clear J hJM
  obtain ⟨hM00, h1mM00, hM01, -, h1mM11, hineq⟩ := hstab
  obtain ⟨_, μ, _, _, hμ_gt1, _, _, _, _, hchar⟩ :=
    trace_det_eigenpair (by rw [Matrix.trace_fin_two]; linarith) hineq
  refine ⟨μ, hμ_gt1, hchar, (M 0 1, μ - M 0 0), hM01, by dsimp only; linarith, ?_⟩
  ext <;> simp only [jacobianCLM_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · ring
  · rw [Matrix.trace_fin_two M, Matrix.det_fin_two M] at hchar; linear_combination -hchar

private theorem fderiv_unstable_of_trace_det {G : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hx_p : 0 < p.1) (hy_p : 0 < p.2)
    (hfix1 : Function.IsFixedPt G p) (hfd : HasFDerivAt G (jacobianCLM M) p)
    (hM01 : 0 < M 0 1) (ht_gt1 : 1 < Matrix.trace M)
    (hineq : 1 - Matrix.trace M + Matrix.det M < 0) :
    ∃ ε₀ > 0, ∀ δ > 0, ∃ q₀ : ℝ × ℝ, 0 < q₀.1 ∧ 0 < q₀.2 ∧
      ‖q₀ - p‖ < δ ∧ ∃ n : ℕ, ε₀ ≤ ‖G^[n] q₀ - p‖ := by
  obtain ⟨μ₁, μ₂, S, hS_pos, hμ₂_gt1, habs_μ₁_lt, hS_diff, hsum, hprod, -⟩ :=
    trace_det_eigenpair ht_gt1 hineq
  set c := M 0 1; have hcS_pos : 0 < c * S := mul_pos hM01 hS_pos
  let Lp := jacobianCLM (Matrix.of ![![c, c], ![μ₁ - M 0 0, μ₂ - M 0 0]])
  let Lq := jacobianCLM (Matrix.of ![![μ₂ - M 0 0, -c], ![-(μ₁ - M 0 0), c]])
  have hPQ : ∀ z, Lp (Lq z) = (c * S) • z := fun z ↦ by
    ext <;> simp only [Lp, Lq, jacobianCLM_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination c * z.1 * hS_diff
    · linear_combination c * z.2 * hS_diff
  have hQM : ∀ z, Lq (jacobianCLM M z) = (μ₁ * (Lq z).1, μ₂ * (Lq z).2) := fun z ↦ by
    ext <;> simp only [Lq, jacobianCLM_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination (M 0 0 * z.1 + c * z.2) * hsum - z.1 * hprod
    · linear_combination -(M 0 0 * z.1 + c * z.2) * hsum + z.1 * hprod
  set K₁ := ‖Lq‖ + 1; set K₂ := ‖Lp‖ + 1
  have hK₁_pos : 0 < K₁ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hK₂_pos : 0 < K₂ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hLq_le : ∀ z, ‖Lq z‖ ≤ K₁ * ‖z‖ := fun z ↦ (Lq.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith) (norm_nonneg z))
  have hnorm_cone : ∀ z, |(Lq z).1| ≤ |(Lq z).2| → c * S * ‖z‖ ≤ K₂ * |(Lq z).2| := fun z hc ↦ by
    have h1 : c * S * ‖z‖ ≤ ‖Lp‖ * ‖Lq z‖ := by
      rw [← abs_of_pos hcS_pos, ← Real.norm_eq_abs, ← norm_smul, ← hPQ z]; exact Lp.le_opNorm (Lq z)
    rw [Prod.norm_def (Lq z), Real.norm_eq_abs, Real.norm_eq_abs, max_eq_right hc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K₂]; linarith) (abs_nonneg _))
  set gap := min ((μ₂ - 1) / 2) ((μ₂ - |μ₁|) / 2)
  have hgap_pos : 0 < gap := lt_min (by linarith) (by linarith)
  set η := gap * (c * S) / (K₁ * K₂)
  have hη_pos : 0 < η := div_pos (mul_pos hgap_pos hcS_pos) (mul_pos hK₁_pos hK₂_pos)
  have hη_prod : K₁ * K₂ * η = gap * (c * S) := by
    dsimp only [η]; field_simp [hK₁_pos.ne', hK₂_pos.ne']
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.eventually_nhds_iff.mp (hfd.isLittleO.bound hη_pos)
  set ε₀ := min (min p.1 p.2 / 2) (ε₁ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos (lt_min hx_p hy_p)) (half_pos hε₁_pos)
  refine ⟨ε₀, hε₀_pos, fun δ hδ ↦ ?_⟩
  set v₂ : ℝ × ℝ := (c, μ₂ - M 0 0)
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr fun hv0 ↦ hM01.ne' (congrArg Prod.fst hv0)
  set s := min δ ε₀ / (2 * ‖v₂‖)
  have hs_pos : 0 < s := div_pos (lt_min hδ hε₀_pos) (mul_pos two_pos hv₂_pos)
  set q₀ : ℝ × ℝ := p + s • v₂; have hq₀_sub : q₀ - p = s • v₂ := add_sub_cancel_left p (s • v₂)
  have hq₀_norm : ‖q₀ - p‖ < min δ ε₀ := by
    rw [hq₀_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
      show s * ‖v₂‖ = min δ ε₀ / 2 by dsimp only [s]; field_simp [hv₂_pos.ne']]
    exact half_lt_self (lt_min hδ hε₀_pos)
  have hq₀_lt_ε₀ : ‖q₀ - p‖ < ε₀ := hq₀_norm.trans_le (min_le_right _ _)
  have hq₀_pos : 0 < q₀.1 ∧ 0 < q₀.2 := by
    have hp_min : ε₀ ≤ min p.1 p.2 / 2 := min_le_left _ _
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
      max_lt_iff] at hq₀_lt_ε₀
    exact ⟨by linarith [(abs_lt.mp hq₀_lt_ε₀.1).1, min_le_left p.1 p.2],
      by linarith [(abs_lt.mp hq₀_lt_ε₀.2).1, min_le_right p.1 p.2]⟩
  refine ⟨q₀, hq₀_pos.1, hq₀_pos.2, hq₀_norm.trans_le (min_le_left _ _), ?_⟩
  by_contra! hstay
  set ρ := (1 + μ₂) / 2
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith
  have hcSs_pos : 0 < c * S * s := mul_pos hcS_pos hs_pos
  have hind : ∀ n : ℕ, |(Lq (G^[n] q₀ - p)).1| ≤ |(Lq (G^[n] q₀ - p)).2| ∧
      ρ ^ n * (c * S * s) ≤ |(Lq (G^[n] q₀ - p)).2| := Nat.rec
    (by
      have h0 : Lq (s • v₂) = (0, c * S * s) := by
        ext <;> simp only [Lq, v₂, jacobianCLM_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · ring
        · linear_combination c * s * hS_diff
      rw [Function.iterate_zero_apply, hq₀_sub, pow_zero, one_mul, h0]
      simp [abs_of_pos hcSs_pos, hcSs_pos.le])
    fun n ⟨ih_cone, ih_grow⟩ ↦ by
      set zn := G^[n] q₀ - p; set rem := (G (G^[n] q₀) - p) - jacobianCLM M zn
      have herr : ‖rem‖ ≤ η * ‖zn‖ := by
        have hbnd := hε₁_ball (dist_eq_norm (G^[n] q₀) p ▸
          (hstay n).trans (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₁_pos)))
        rwa [hfix1.eq] at hbnd
      have hstep : Lq (G^[n + 1] q₀ - p) = (μ₁ * (Lq zn).1 + (Lq rem).1,
          μ₂ * (Lq zn).2 + (Lq rem).2) := by
        rw [show G^[n + 1] q₀ - p = jacobianCLM M zn + rem by
          rw [Function.iterate_succ_apply']; dsimp only [rem]; abel, map_add, hQM]; rfl
      have hrem_bd : ‖Lq rem‖ ≤ gap * |(Lq zn).2| := (hLq_le rem).trans <| le_of_mul_le_mul_left
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr hK₁_pos.le) hcS_pos.le).trans
          ((by ring : c * S * (K₁ * (η * ‖zn‖)) = K₁ * η * (c * S * ‖zn‖)).trans_le
            ((mul_le_mul_of_nonneg_left (hnorm_cone zn ih_cone)
              (mul_nonneg hK₁_pos.le hη_pos.le)).trans_eq
              (by linear_combination |(Lq zn).2| * hη_prod)))) hcS_pos
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hrem_bd
      have hB_next : (μ₂ - gap) * |(Lq zn).2| ≤ |(Lq (G^[n + 1] q₀ - p)).2| := by
        rw [hstep]; dsimp only
        have htri := abs_sub_abs_le_abs_sub (μ₂ * (Lq zn).2) (-(Lq rem).2)
        rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by linarith : 0 < μ₂)] at htri
        linarith [le_trans (le_max_right _ _) hrem_bd]
      have hA_next : |(Lq (G^[n + 1] q₀ - p)).1| ≤ (|μ₁| + gap) * |(Lq zn).2| := by
        rw [hstep]; dsimp only; have htri := abs_add_le (μ₁ * (Lq zn).1) (Lq rem).1
        rw [abs_mul] at htri; linarith [mul_le_mul_of_nonneg_left ih_cone (abs_nonneg μ₁),
          le_trans (le_max_left _ _) hrem_bd]
      have hgap1 : gap ≤ (μ₂ - 1) / 2 := min_le_left _ _
      have hgap2 : gap ≤ (μ₂ - |μ₁|) / 2 := min_le_right _ _
      refine ⟨hA_next.trans ((mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
        hB_next), ?_⟩
      rw [pow_succ', mul_assoc]; exact (mul_le_mul_of_nonneg_left ih_grow (by linarith)).trans
        ((mul_le_mul_of_nonneg_right (by dsimp only [ρ]; linarith) (abs_nonneg _)).trans hB_next)
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hρ_gt1).atTop_mul_const hcSs_pos)
    |>.eventually (Filter.eventually_gt_atTop (K₁ * ε₀))).exists
  have h1 := hLq_le (G^[N] q₀ - p); rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  linarith [(hind N).2,
    ((le_max_right _ _).trans h1).trans_lt (mul_lt_mul_of_pos_left (hstay N) hK₁_pos)]

/-- Nonlinear dynamical Lyapunov instability of `zkEquilibrium r b θ` in the open positive quadrant,
for both `oneCollisionMap r b b θ` and `twoCollisionMap r b b θ`. -/
theorem zkEquilibrium_unstable {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1) (hb : 0 < b)
    (hα : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ) :
    (∃ ε₀ > 0, ∀ δ > 0, ∃ q₀ : ℝ × ℝ, 0 < q₀.1 ∧ 0 < q₀.2 ∧
      ‖q₀ - zkEquilibrium r b θ‖ < δ ∧
      ∃ n : ℕ, ε₀ ≤ ‖(oneCollisionMap r b b θ)^[n] q₀ - zkEquilibrium r b θ‖) ∧
    ¬ IsLyapunovStableNonneg (oneCollisionMap r b b θ) (zkEquilibrium r b θ) ∧
    ¬ IsLyapunovStableNonneg (twoCollisionMap r b b θ) (zkEquilibrium r b θ) := by
  obtain ⟨hx_p, -, hy_p, -, -, hfix1, -, -⟩ := zkEquilibrium_spec hr hb hα
  obtain ⟨-, hfd⟩ := hasFDerivAt_oneCollisionMap_zkEquilibrium hr hb hα
  obtain ⟨hJ00, -, hJ01, -, h1mJ11, hineq⟩ := zkJacobianMatrix_stability_ineq hr hb hα
  obtain ⟨ε₀, hε₀_pos, hescape⟩ := fderiv_unstable_of_trace_det hx_p hy_p hfix1 hfd hJ01
    (by rw [Matrix.trace_fin_two]; linarith) hineq
  refine ⟨⟨ε₀, hε₀_pos, hescape⟩, fun hstab1 ↦ ?_, fun hstab2 ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := (isLyapunovStableNonneg_iff _ _).mp hstab1 ε₀ hε₀_pos
    obtain ⟨q₀, hq1, hq2, hq_δ, n, hn_ge⟩ := hescape δ hδ
    linarith [(hball q₀ hq1.le hq2.le hq_δ n).2.2]
  · obtain ⟨η₁, hη₁_pos, hη₁_cont⟩ := Metric.continuousAt_iff.mp hfd.continuousAt ε₀ hε₀_pos
    obtain ⟨δ, hδ, hball⟩ := (isLyapunovStableNonneg_iff _ _).mp hstab2 (min ε₀ η₁)
      (lt_min hε₀_pos hη₁_pos)
    obtain ⟨q₀, hq1, hq2, hq_δ, n, hn_ge⟩ := hescape δ hδ
    have hF_iter : ∀ m : ℕ, (twoCollisionMap r b b θ)^[m] q₀ =
        (oneCollisionMap r b b θ)^[2 * m] q₀ := Nat.rec rfl fun m ih ↦ by
      rw [Function.iterate_succ_apply', ih, show 2 * (m + 1) = 2 + 2 * m by omega,
        Function.iterate_add_apply]; exact twoCollisionMap_symm_eq_iterate r b θ _
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm := (hball q₀ hq1.le hq2.le hq_δ m).2.2; rw [hF_iter m] at hm
      linarith [min_le_left ε₀ η₁]
    · have hm := (hball q₀ hq1.le hq2.le hq_δ m).2.2; rw [hF_iter m] at hm
      have hG_lt := hη₁_cont (by rw [dist_eq_norm]; exact hm.trans_le (min_le_right ε₀ η₁))
      rw [hfix1.eq, dist_eq_norm,
        ← Function.iterate_succ_apply' (oneCollisionMap r b b θ) (2 * m) q₀] at hG_lt; linarith

/-! ### Stability equivalence for `p_-` and source erratum counterexamples -/

private theorem flat_line_unstable_of_ge_half {r b θ x₀ : ℝ}
    (hx₀_ge : reducedAlpha r θ / 2 ≤ x₀) (hx₀_lt : x₀ < reducedAlpha r θ)
    (hq : x₀ ^ 2 - reducedAlpha r θ * x₀ + r = 0) :
    ¬ IsLyapunovStableNonneg (oneCollisionMap r b b θ) (x₀, 0) := by
  set α := reducedAlpha r θ; intro hstab
  set y_rem := α - x₀; have hy_pos : 0 < y_rem := sub_pos.mpr hx₀_lt
  have hprod : x₀ * y_rem = r := by dsimp only [y_rem]; linear_combination -hq
  obtain ⟨δ, hδ_pos, hball⟩ := (isLyapunovStableNonneg_iff (oneCollisionMap r b b θ) (x₀, 0)).mp
    hstab (y_rem / 2) (half_pos hy_pos)
  set δ' := min (δ / 2) (y_rem / 4)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by positivity)
  have hx₀_pos : 0 < x₀ := by linarith
  set q₀ : ℝ × ℝ := (x₀ + δ', 0)
  have hq₀_norm : ‖q₀ - (x₀, 0)‖ < δ := by
    rw [Prod.norm_def]; simp only [q₀, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, sub_zero,
      Real.norm_eq_abs, abs_zero, abs_of_pos hδ'_pos, max_eq_left hδ'_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  set ρ := x₀ / (y_rem - δ'); have hden_pos : 0 < y_rem - δ' := by
    linarith [min_le_right (δ / 2) (y_rem / 4)]
  have hρ_gt1 : 1 < ρ := (one_lt_div hden_pos).mpr (by dsimp only [y_rem]; linarith)
  have horb := hball q₀ (by dsimp only [q₀]; linarith) le_rfl hq₀_norm
  have hind : ∀ n : ℕ, ((oneCollisionMap r b b θ)^[n] q₀).2 = 0 ∧
      ρ ^ n * δ' ≤ ((oneCollisionMap r b b θ)^[n] q₀).1 - x₀ :=
    Nat.rec (by simp [q₀]) fun n ⟨ih2, ih1⟩ ↦ by
      set xn := ((oneCollisionMap r b b θ)^[n] q₀).1
      have hnorm_n := (horb n).2.2; rw [Prod.norm_def, max_lt_iff] at hnorm_n
      have h1 := hnorm_n.1; simp only [Prod.fst_sub, Real.norm_eq_abs] at h1
      have hxn_lt : xn - x₀ < y_rem / 2 := lt_of_le_of_lt (le_abs_self _) h1
      have hxn_ge_d : δ' ≤ xn - x₀ :=
        (le_mul_of_one_le_left hδ'_pos.le (one_le_pow₀ hρ_gt1.le)).trans ih1
      have hα_sub_pos : 0 < α - xn := by dsimp only [y_rem] at hxn_lt; linarith
      have heta : (oneCollisionMap r b b θ)^[n] q₀ = (xn, 0) := Prod.ext rfl ih2
      rw [Function.iterate_succ_apply', heta, oneCollisionMap_snd_zero]; refine ⟨rfl, ?_⟩
      dsimp only; rw [show r / (α - xn) - x₀ = (x₀ / (α - xn)) * (xn - x₀) by
        field_simp [hα_sub_pos.ne']; linear_combination -hprod, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih1 (by positivity)).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hx₀_pos.le hα_sub_pos (by dsimp only [y_rem]; linarith))
        (by linarith))
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hρ_gt1).atTop_mul_const hδ'_pos)
    |>.eventually (Filter.eventually_gt_atTop (y_rem / 2))).exists
  have hnorm_N := (horb N).2.2; rw [Prod.norm_def, max_lt_iff] at hnorm_N
  have h1 := hnorm_N.1; simp only [Prod.fst_sub, Real.norm_eq_abs] at h1
  linarith [(hind N).2, lt_of_le_of_lt (le_abs_self _) h1]

/-- Instability of the larger flat-surface fixed point `(flatFixedPlus r α, 0)` whenever
`0 < reducedAlpha r θ` and `4 * r ≤ reducedAlpha r θ ^ 2`. -/
theorem not_isLyapunovStableNonneg_flatFixedPlus {r b θ : ℝ} (hr : 0 < r)
    (hα : 0 < reducedAlpha r θ) (hΔ : 4 * r ≤ reducedAlpha r θ ^ 2) :
    ¬ IsLyapunovStableNonneg (oneCollisionMap r b b θ) (flatFixedPlus r (reducedAlpha r θ), 0) :=
  flat_line_unstable_of_ge_half
    (by rw [flatFixedPlus_eq]; linarith [Real.sqrt_nonneg (reducedAlpha r θ ^ 2 - 4 * r)])
    (lt_trans (flatFixedPlus_lt_asymptote hr hα hΔ) (by linarith [div_pos hr hα]))
    (flat_quad_eq_zero_iff.mpr ⟨hΔ, Or.inr rfl⟩)

/-- Unconditional stability equivalence: for `r ∈ (0, 1)`, `b > 0`, and `θ ∈ [π / 2, π)`, a fixed
point in `{p | 0 < p.1 ∧ 0 < p.2}` (namely `zkEquilibrium r b θ`) exists if and only if
`(flatFixedMinus r (reducedAlpha r θ), 0)` is nonlinearly Lyapunov stable in `(ℝ₊)²`. -/
theorem exists_pos_fixedPt_iff_lyapunovStable_flatFixedMinus {r b θ : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hb : 0 < b) (hθ : θ ∈ Set.Ico (Real.pi / 2) Real.pi) :
    (∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) p) ↔
      IsLyapunovStableNonneg (oneCollisionMap r b b θ)
        (flatFixedMinus r (reducedAlpha r θ), 0) := by
  set α := reducedAlpha r θ; set xm := flatFixedMinus r α
  obtain ⟨hempty, -⟩ := fixedPoints_oneCollisionMap_symm_pos hr hb hθ
  refine ⟨fun ⟨p, hp1, hp2, hfix⟩ ↦ ?_, fun hstab ↦ ?_⟩
  · have hgt : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α := by
      by_contra! hle
      have hmem : p ∈ {q : ℝ × ℝ |
          0 < q.1 ∧ 0 < q.2 ∧ Function.IsFixedPt (oneCollisionMap r b b θ) q} := ⟨hp1, hp2, hfix⟩
      rw [hempty hle] at hmem; exact hmem
    exact (oneCollisionMap_symm_lyapunovStable_iff hr hb
      ⟨lt_trans (rpow_sum_pos hr.1) hgt, reducedAlpha_lt_one hr.1 hr.2 θ⟩
      (four_mul_lt_sq_of_rpow_sum_lt hr hgt)).mpr hgt
  · have hα_pos : 0 < α := lt_of_le_of_ne (reducedAlpha_nonneg hr.1.le ⟨hθ.1, hθ.2.le⟩) fun h0 ↦ by
      have hxm0 : xm = 0 := by
        dsimp only [xm]; rw [flatFixedMinus_eq, ← h0,
          Real.sqrt_eq_zero_of_nonpos (by linarith [hr.1])]; ring
      obtain ⟨δ, hδ, hball⟩ := (isLyapunovStableNonneg_iff _ _).mp hstab 1 one_pos
      have hq_norm : ‖(δ / 2, (0 : ℝ)) - (xm, 0)‖ < δ := by
        rw [hxm0, Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs,
          abs_zero, abs_of_pos (half_pos hδ), max_eq_left (half_pos hδ).le]; exact half_lt_self hδ
      have h1 := (hball (δ / 2, 0) (half_pos hδ).le le_rfl hq_norm 1).1
      rw [Function.iterate_one, oneCollisionMap_snd_zero] at h1
      change 0 ≤ r / (α - δ / 2) at h1; rw [← h0, zero_sub, div_neg] at h1
      linarith [div_pos hr.1 (half_pos hδ)]
    have hxm_pos : 0 < xm := flatFixedMinus_pos hr.1 hα_pos
    have hfix_xm : Function.IsFixedPt (oneCollisionMap r b b θ) (xm, 0) := by
      rw [Function.IsFixedPt]; by_contra hne
      obtain ⟨δ, hδ, hball⟩ := (isLyapunovStableNonneg_iff _ _).mp hstab _
        (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hlt := (hball (xm, 0) hxm_pos.le le_rfl (by simp [hδ]) 1).2.2
      rw [Function.iterate_one] at hlt; exact lt_irrefl _ hlt
    obtain ⟨-, hq⟩ | ⟨hy0, -⟩ :=
      (isFixedPt_oneCollisionMap_symm_nonneg_iff hr.1 hb hxm_pos le_rfl).mp hfix_xm
    swap; · exact False.elim (lt_irrefl 0 hy0)
    have hΔ_lt : 4 * r < α ^ 2 := lt_of_le_of_ne (flat_quad_eq_zero_iff.mp hq).1 fun heq ↦ by
      have hxm_half : xm = α / 2 := by
        dsimp only [xm]; rw [flatFixedMinus_eq, show α ^ 2 - 4 * r = 0 by linarith, Real.sqrt_zero]
        ring
      exact flat_line_unstable_of_ge_half hxm_half.ge (by linarith) hq hstab
    obtain ⟨hx, -, hy, -, -, hfix, -, -⟩ := zkEquilibrium_spec hr hb
      ((oneCollisionMap_symm_lyapunovStable_iff hr hb
        ⟨hα_pos, reducedAlpha_lt_one hr.1 hr.2 θ⟩ hΔ_lt).mp hstab)
    exact ⟨zkEquilibrium r b θ, hx, hy, hfix⟩

private theorem arccos_mem_Ico_of_neg {u : ℝ} (h1 : -1 < u) (h2 : u ≤ 0) :
    Real.arccos u ∈ Set.Ico (Real.pi / 2) Real.pi := by
  rw [Set.mem_Ico, ← Real.arccos_zero, ← Real.arccos_neg_one]
  exact ⟨Real.strictAntiOn_arccos.antitoneOn ⟨h1.le, by linarith⟩ (by norm_num) h2,
    Real.strictAntiOn_arccos (by norm_num) ⟨h1.le, by linarith⟩ h1⟩

/-- Genuine-parameter counterexample when `α ^ 2 < 4 * r`: for `r = 1 / 16`, `b = 1`,
`θ = arccos (-12 / 17)` (`α = 3 / 8`), `oneCollisionMap` has zero fixed points in
`{p | 0 < p.1 ∧ 0 ≤ p.2}`. -/
theorem erratum_thm2_no_flat_fixed_points_counterexample :
    let r : ℝ := 1 / 16; let b : ℝ := 1; let θ : ℝ := Real.arccos (-12 / 17)
    r ∈ Set.Ioo 0 1 ∧ 0 < b ∧ θ ∈ Set.Ico (Real.pi / 2) Real.pi ∧
      reducedAlpha r θ = 3 / 8 ∧ reducedAlpha r θ ^ 2 < 4 * r ∧
      ∀ p : ℝ × ℝ, 0 < p.1 → 0 ≤ p.2 → ¬ Function.IsFixedPt (oneCollisionMap r b b θ) p := by
  intro r b θ; have hθ := arccos_mem_Ico_of_neg (u := -12 / 17) (by norm_num) (by norm_num)
  have hα_eq : reducedAlpha r θ = 3 / 8 := by
    dsimp only [r, θ]; rw [reducedAlpha_eq, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have hα_le_sum : reducedAlpha r θ ≤ r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) := by
    by_contra! hgt; have := four_mul_lt_sq_of_rpow_sum_lt (by dsimp [r]; norm_num) hgt
    rw [hα_eq] at this; dsimp only [r] at this; norm_num at this
  refine ⟨by dsimp [r]; norm_num, by dsimp [b]; norm_num, hθ, hα_eq,
    by rw [hα_eq]; dsimp [r]; norm_num, fun p hp1 hp2 hfix ↦ ?_⟩
  have hΔ := (((fixedPoints_oneCollisionMap_symm_nonneg (by dsimp [r]; norm_num)
    (by dsimp [b]; norm_num) hθ).1 hα_le_sum p).mp ⟨hp1, hp2, hfix⟩).2.1
  rw [hα_eq] at hΔ; dsimp only [r] at hΔ; norm_num at hΔ

/-- Genuine-parameter counterexample when `r ^ (1 / 3) + r ^ (2 / 3) < α`: for `r = 1 / 64`,
`b = 1`, `θ = arccos (-4 / 5)` (`α = 13 / 32 > 5 / 16`), `zkEquilibrium` exists and
`(flatFixedMinus r α, 0)` is stable, while `(flatFixedPlus r α, 0)` is unstable. -/
theorem erratum_thm2_flatFixedPlus_unstable_counterexample :
    let r : ℝ := 1 / 64; let b : ℝ := 1; let θ : ℝ := Real.arccos (-4 / 5)
    let α := reducedAlpha r θ
    r ∈ Set.Ioo 0 1 ∧ 0 < b ∧ θ ∈ Set.Ico (Real.pi / 2) Real.pi ∧
      r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < α ∧
      Function.IsFixedPt (oneCollisionMap r b b θ) (zkEquilibrium r b θ) ∧
      IsLyapunovStableNonneg (oneCollisionMap r b b θ) (flatFixedMinus r α, 0) ∧
      ¬ IsLyapunovStableNonneg (oneCollisionMap r b b θ) (flatFixedPlus r α, 0) := by
  intro r b θ α; have hθ := arccos_mem_Ico_of_neg (u := -4 / 5) (by norm_num) (by norm_num)
  have hα_eq : reducedAlpha r θ = 13 / 32 := by
    dsimp only [r, θ]; rw [reducedAlpha_eq, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have hr_pow : ∀ e : ℝ, r ^ e = (1 / 4 : ℝ) ^ (3 * e) := fun e ↦ by
    dsimp only [r]; rw [show (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (1 / 4) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hgt : r ^ ((1 : ℝ) / 3) + r ^ ((2 : ℝ) / 3) < reducedAlpha r θ := by
    rw [hr_pow, hr_pow, hα_eq]; norm_num
  have hr_Ioo : r ∈ Set.Ioo 0 1 := by dsimp [r]; norm_num
  have hb_pos : 0 < b := by dsimp [b]; norm_num
  have hΔ : 4 * r < reducedAlpha r θ ^ 2 := four_mul_lt_sq_of_rpow_sum_lt hr_Ioo hgt
  exact ⟨hr_Ioo, hb_pos, hθ, hgt, (zkEquilibrium_spec hr_Ioo hb_pos hgt).2.2.2.2.2.1,
    (oneCollisionMap_symm_lyapunovStable_iff hr_Ioo hb_pos (by rw [hα_eq]; norm_num) hΔ).mpr hgt,
    not_isLyapunovStableNonneg_flatFixedPlus hr_Ioo.1 (by rw [hα_eq]; norm_num) hΔ.le⟩

/-! ### Upper-boundary fixed point on `φ₁ = 0` and two-step instability -/

/-- Boundary fixed point `p_up = (0, 1 / (2 * b))` of `oneCollisionMap r b b θ` on `φ₁ = 0`. -/
noncomputable def upperBoundaryFixedPt (b : ℝ) : ℝ × ℝ := (0, 1 / (2 * b))

theorem upperBoundaryFixedPt_def (b : ℝ) : upperBoundaryFixedPt b = (0, 1 / (2 * b)) := by rfl

/-- Well-definedness, fixed-point property, and uniqueness of `upperBoundaryFixedPt b` on
`φ₁ = 0`. -/
theorem isFixedPt_upperBoundaryFixedPt_iff {r b θ y : ℝ} (hr : 0 < r) (hb : b ≠ 0) :
    IsOneCollisionWellDefined r b b θ (upperBoundaryFixedPt b) ∧
      Function.IsFixedPt (oneCollisionMap r b b θ) (upperBoundaryFixedPt b) ∧
      IsTwoCollisionWellDefined r b b θ (upperBoundaryFixedPt b) ∧
      Function.IsFixedPt (twoCollisionMap r b b θ) (upperBoundaryFixedPt b) ∧
      ((IsOneCollisionWellDefined r b b θ (0, y) ∧
          Function.IsFixedPt (oneCollisionMap r b b θ) (0, y)) ↔ y = 1 / (2 * b)) ∧
      (reducedAlpha r θ ≠ 0 →
        (Function.IsFixedPt (oneCollisionMap r b b θ) (0, y) ↔ y = 1 / (2 * b))) := by
  have hrad_up : 1 - 2 * b * (1 / (2 * b)) = 0 := by field_simp [hb]; ring
  have hden_up : oneCollisionDenom r b b θ (upperBoundaryFixedPt b) = -1 := by
    rw [upperBoundaryFixedPt_def, oneCollisionDenom_eq, hrad_up, Real.sqrt_zero, div_self hb]; ring
  have hw1_up : IsOneCollisionWellDefined r b b θ (upperBoundaryFixedPt b) :=
    (isOneCollisionWellDefined_iff ..).mpr ⟨by rw [upperBoundaryFixedPt_def, hrad_up],
      by rw [hden_up]; norm_num⟩
  have hfix1_up : Function.IsFixedPt (oneCollisionMap r b b θ) (upperBoundaryFixedPt b) := by
    rw [Function.IsFixedPt]; ext
    · rw [oneCollisionMap_fst, upperBoundaryFixedPt_def, hrad_up, Real.sqrt_zero, mul_zero,
        zero_div]
    · rw [oneCollisionMap_snd, hden_up, upperBoundaryFixedPt_def, hrad_up, Real.sqrt_zero,
        div_self hb]; field_simp [hb]; ring
  have hw2_up : IsTwoCollisionWellDefined r b b θ (upperBoundaryFixedPt b) :=
    (isTwoCollisionWellDefined_iff ..).mpr ⟨hw1_up, by rwa [hfix1_up.eq]⟩
  have hcore : Function.IsFixedPt (oneCollisionMap r b b θ) (0, y) →
      (oneCollisionDenom r b b θ (0, y) ≠ 0 ∨ reducedAlpha r θ ≠ 0) → y = 1 / (2 * b) := by
    intro hfix hcond; rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - 2 * b * y)) with hs0 | hs_pos
    · have hs_eq : Real.sqrt (1 - 2 * b * y) = 0 := hs0.symm
      have hden0 : oneCollisionDenom r b b θ (0, y) = -1 := by
        rw [oneCollisionDenom_eq, hs_eq, div_self hb]; ring
      have hsnd := congrArg Prod.snd hfix
      rw [oneCollisionMap_snd, hden0, hs_eq, div_self hb] at hsnd
      exact hsnd.symm.trans (by field_simp [hb]; ring)
    · have hfst := congrArg Prod.fst hfix; rw [oneCollisionMap_fst] at hfst
      have hden0 := (div_eq_zero_iff.mp hfst).resolve_left (mul_pos hr hs_pos).ne'
      refine hcond.elim (fun hne ↦ (hne hden0).elim) fun hα_ne ↦ ?_
      have hsnd := congrArg Prod.snd hfix
      rw [oneCollisionMap_snd, hden0, sq, mul_zero, div_zero] at hsnd; dsimp only at hsnd
      rw [← hsnd, oneCollisionDenom_snd_zero, sub_zero] at hden0; exact (hα_ne hden0).elim
  exact ⟨hw1_up, hfix1_up, hw2_up,
    by rw [Function.IsFixedPt, twoCollisionMap_apply, hfix1_up.eq, hfix1_up.eq],
    ⟨fun ⟨hw1, hfix⟩ ↦ hcore hfix (Or.inl ((isOneCollisionWellDefined_iff ..).mp hw1).2),
      fun hy ↦ hy ▸ ⟨hw1_up, hfix1_up⟩⟩,
    fun hα_ne ↦ ⟨fun hfix ↦ hcore hfix (Or.inr hα_ne), fun hy ↦ hy ▸ hfix1_up⟩⟩

/-- Exact formula and strict negativity of the vertical derivative along `φ₁ = 0` below
`upperBoundaryFixedPt b` when `0 < reducedAlpha r θ`. -/
theorem deriv_oneCollisionMap_snd_fst_zero_neg {r b θ y : ℝ} (hb : 0 < b)
    (hα : 0 < reducedAlpha r θ)
    (hy : y ∈ Set.Ioo ((1 - 1 / (reducedAlpha r θ + 1) ^ 2) / (2 * b)) (1 / (2 * b))) :
    let α := reducedAlpha r θ; let s := Real.sqrt (1 - 2 * b * y)
    deriv (fun z ↦ (oneCollisionMap r b b θ (0, z)).2) y =
        -(1 - s) * α / (s * (1 - (α + 1) * s) ^ 3) ∧
      deriv (fun z ↦ (oneCollisionMap r b b θ (0, z)).2) y < 0 := by
  intro α s; have hα1 : 1 < α + 1 := by linarith
  have hrad_pos : 0 < 1 - 2 * b * y := by linarith [(lt_div_iff₀' (by positivity)).mp hy.2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_lt : s < 1 / (α + 1) := by
    have hlt := Real.sqrt_lt_sqrt hrad_pos.le
      (by linarith [(div_lt_iff₀' (by positivity)).mp hy.1] : 1 - 2 * b * y < 1 / (α + 1) ^ 2)
    rwa [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), ← one_div] at hlt
  have hs_lt1 : s < 1 := lt_trans hs_lt ((div_lt_one (by positivity)).mpr hα1)
  have h1mαs : 0 < 1 - (α + 1) * s := by linarith [(lt_div_iff₀' (by positivity)).mp hs_lt]
  have hden_eq : oneCollisionDenom r b b θ (0, y) = -(1 - (α + 1) * s) := by
    rw [oneCollisionDenom_eq, div_self hb.ne', div_one]; dsimp only [α, s]; ring
  have hcomp : HasDerivAt (fun z ↦ (oneCollisionMap r b b θ (0, z)).2)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (jacobianCLM (oneCollisionJacobian r b b θ (0, y)))) (0, 1)) y :=
    (hasFDerivAt_oneCollisionMap (r := r) hb.ne' hb.ne' (p := (0, y)) hrad_pos
      (by rw [hden_eq]; linarith)).snd.comp_hasDerivAt y
      ((hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y))
  have hJ11 : oneCollisionJacobian r b b θ (0, y) 1 1 =
      -(1 - s) * α / (s * (1 - (α + 1) * s) ^ 3) := by
    simp only [oneCollisionJacobian_def, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; rw [hden_eq, div_self hb.ne']
    change ((0 + (1 - s) / 1) * -(1 - (α + 1) * s) +
      2 * (1 - s) * (0 + 1 / (2 * 1) * (1 - s)) * (α + 1 / 1)) /
      (s * (-(1 - (α + 1) * s)) ^ 3) = _
    field_simp [hs_pos.ne', h1mαs.ne']; ring
  rw [hcomp.deriv, show ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (jacobianCLM (oneCollisionJacobian r b b θ (0, y)))) (0, 1) =
    oneCollisionJacobian r b b θ (0, y) 1 1 by
    simp [ContinuousLinearMap.comp_apply, jacobianCLM_apply], hJ11]
  have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt1
  exact ⟨rfl, div_neg_of_neg_of_pos (by nlinarith) (by positivity)⟩

/-- Two-step nonlinear instability of `upperBoundaryFixedPt b` in
`{p | 0 ≤ p.1 ∧ p.2 ≤ 1 / (2 * b)}`: every `p ≠ upperBoundaryFixedPt b` in this set close enough to
`upperBoundaryFixedPt b` leaves `φ₁ ≥ 0` after `1` or `2` iterations of `oneCollisionMap`. -/
theorem upperBoundaryFixedPt_two_step_escape {r b θ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hα : 0 ≤ reducedAlpha r θ) :
    (∃ δ > 0, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.2 ≤ 1 / (2 * b) → p ≠ upperBoundaryFixedPt b →
      ‖p - upperBoundaryFixedPt b‖ < δ →
      (oneCollisionMap r b b θ p).1 < 0 ∨ ((oneCollisionMap r b b θ)^[2] p).1 < 0) ∧
    ¬ IsLyapunovStableNonneg (oneCollisionMap r b b θ) (upperBoundaryFixedPt b) := by
  set α := reducedAlpha r θ; have hα1 : 0 < α + 1 := by linarith
  set δ := min (1 / (2 * (α + 1))) (1 / (4 * b * (α + 1) ^ 2)); have hδ_pos : 0 < δ := by positivity
  have hstep1_lt : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.2 < 1 / (2 * b) →
      1 - 2 * b * p.2 < 1 / (α + 1) ^ 2 → (oneCollisionMap r b b θ p).1 < 0 :=
    fun p hp1 hp2_lt hrad_bd ↦ by
      have hrad_pos : 0 < 1 - 2 * b * p.2 := by linarith [(lt_div_iff₀' (by positivity)).mp hp2_lt]
      set s := Real.sqrt (1 - 2 * b * p.2); have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
      have hlt := Real.sqrt_lt_sqrt hrad_pos.le hrad_bd
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq hα1.le, ← one_div] at hlt
      have hα1_s : (α + 1) * s < 1 := (lt_div_iff₀' hα1).mp hlt
      rw [oneCollisionMap_fst]; exact div_neg_of_pos_of_neg (mul_pos hr hs_pos)
        (by rw [oneCollisionDenom_eq, div_self hb.ne', div_one]; linarith)
  have hesc : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.2 ≤ 1 / (2 * b) → p ≠ upperBoundaryFixedPt b →
      ‖p - upperBoundaryFixedPt b‖ < δ →
      (oneCollisionMap r b b θ p).1 < 0 ∨ ((oneCollisionMap r b b θ)^[2] p).1 < 0 :=
    fun p hp1 hp2_le hp_ne hp_norm ↦ by
      rw [Prod.norm_def, max_lt_iff] at hp_norm; rcases lt_or_eq_of_le hp2_le with hp2_lt | hp2_eq
      · refine Or.inl (hstep1_lt p hp1 hp2_lt ?_)
        have hy_diff : 1 / (2 * b) - p.2 < δ := by
          have := hp_norm.2; rw [upperBoundaryFixedPt_def, Real.norm_eq_abs, Prod.snd_sub] at this
          linarith [(abs_lt.mp this).1]
        have hmul := mul_lt_mul_of_pos_left (hy_diff.trans_le (min_le_right _ _))
          (by positivity : 0 < 2 * b)
        rw [show 2 * b * (1 / (2 * b) - p.2) = 1 - 2 * b * p.2 by field_simp [hb.ne'],
          show 2 * b * (1 / (4 * b * (α + 1) ^ 2)) = 1 / (α + 1) ^ 2 / 2 by
            field_simp [hb.ne', hα1.ne']; ring] at hmul
        linarith [show 0 < 1 / (α + 1) ^ 2 by positivity]
      · right
        have hx_pos : 0 < p.1 := lt_of_le_of_ne hp1 fun hx0 ↦ hp_ne (Prod.ext hx0.symm hp2_eq)
        have hx_lt_δ : p.1 < 1 / (2 * (α + 1)) := by
          have := hp_norm.1; rw [upperBoundaryFixedPt_def, Real.norm_eq_abs, Prod.fst_sub] at this
          dsimp only at this; rw [sub_zero, abs_of_pos hx_pos] at this
          exact this.trans_le (min_le_left _ _)
        set x := p.1; set y' := (x + 1 / 2) / (b * (x + 1) ^ 2)
        have hrad0 : 1 - 2 * b * (1 / (2 * b)) = 0 := by field_simp [hb.ne']; ring
        have hden0 : oneCollisionDenom r b b θ (x, 1 / (2 * b)) = -(x + 1) := by
          rw [oneCollisionDenom_eq, hrad0, Real.sqrt_zero, div_self hb.ne']; ring
        have hp_eta : p = (x, 1 / (2 * b)) := Prod.ext rfl hp2_eq
        have hp' : oneCollisionMap r b b θ p = (0, y') := by
          rw [hp_eta]; ext
          · rw [oneCollisionMap_fst, hrad0, Real.sqrt_zero, mul_zero, zero_div]
          · rw [oneCollisionMap_snd, hden0, hrad0, Real.sqrt_zero, div_self hb.ne']; dsimp only [y']
            field_simp [hb.ne', (by linarith : x + 1 ≠ 0)]; ring
        rw [Function.iterate_succ_apply', Function.iterate_one, hp']
        refine hstep1_lt (0, y') le_rfl ((lt_div_iff₀' (by positivity)).mpr ?_) ?_
        · dsimp only [y']; linarith [sq_pos_of_pos (div_pos hx_pos (by linarith : 0 < x + 1)),
            show 1 - 2 * b * ((x + 1 / 2) / (b * (x + 1) ^ 2)) = (x / (x + 1)) ^ 2 by
              field_simp [hb.ne', (by linarith : x + 1 ≠ 0)]; ring]
        · rw [show 1 - 2 * b * y' = (x / (x + 1)) ^ 2 by
            dsimp only [y']; field_simp [hb.ne', (by linarith : x + 1 ≠ 0)]; ring]
          have hlt_base : x / (x + 1) < 1 / (α + 1) := by
            rw [div_lt_div_iff₀ (by linarith) hα1]
            nlinarith [(lt_div_iff₀' (mul_pos two_pos hα1)).mp hx_lt_δ]
          exact (pow_lt_pow_left₀ hlt_base (by positivity) (by norm_num : 2 ≠ 0)).trans_eq
            (one_div_pow (α + 1) 2)
  refine ⟨⟨δ, hδ_pos, hesc⟩, fun hstab ↦ ?_⟩
  obtain ⟨δ_s, hδ_s, hball⟩ := (isLyapunovStableNonneg_iff _ _).mp hstab 1 one_pos
  set η := min (1 / (4 * b)) (min (δ / 2) (δ_s / 2)); have hη_pos : 0 < η := by positivity
  set p₀ : ℝ × ℝ := (0, 1 / (2 * b) - η)
  have hp₀_2 : 0 ≤ p₀.2 := by
    dsimp only [p₀]; have : 1 / (4 * b) = 1 / (2 * b) / 2 := by ring
    linarith [min_le_left (1 / (4 * b)) (min (δ / 2) (δ_s / 2)),
      show 0 < 1 / (2 * b) by positivity]
  have hp₀_norm : ‖p₀ - upperBoundaryFixedPt b‖ = η := by
    rw [upperBoundaryFixedPt_def, Prod.norm_def]
    simp [p₀, Real.norm_eq_abs, abs_of_pos hη_pos, hη_pos.le]
  have hδs' : ‖p₀ - upperBoundaryFixedPt b‖ < δ_s :=
    hp₀_norm ▸ lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ_s)
  rcases hesc p₀ le_rfl (by dsimp only [p₀]; linarith)
    (fun h ↦ by have := congrArg Prod.snd h; dsimp only [p₀] at this
                rw [upperBoundaryFixedPt_def] at this; linarith)
    (hp₀_norm ▸ lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
      (half_lt_self hδ_pos)) with h1 | h2
  · have := (hball p₀ le_rfl hp₀_2 hδs' 1).1; rw [Function.iterate_one] at this; linarith
  · have := (hball p₀ le_rfl hp₀_2 hδs' 2).1; linarith

end Papers.arxiv_2403_16905
