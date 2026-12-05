module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Tamer Başar, "Sliding-Mode Nash Equilibrium Seeking for a
   Quadratic Duopoly Game", arXiv:2405.15762, https://arxiv.org/abs/2405.15762. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15762.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Nash Equilibrium Characterization and Assumption 1 for the Quadratic Duopoly Game

This module establishes the first-order necessary and sufficient Nash equilibrium conditions for
strictly self-concave two-player quadratic games using `GameTheory.IsNashEquilibrium`, proves
existence and uniqueness of the Nash equilibrium `θ* = -H⁻¹ h` under Assumption 1 via the
Levy–Desplanques theorem (`Matrix.IsStrictlyRowDiagDominant.isUnit`), and verifies the concrete
Section IV duopoly market benchmark.

## Main declarations

- `Papers.arxiv_2405_15762.hasDerivAt_payoff1_first`, `hasDerivAt_payoff2_second`: partial
  derivatives of `J₁, J₂` match the pseudogradient `G(θ) = H θ + h`.
- `Papers.arxiv_2405_15762.isNashEquilibrium_iff_pseudogradient_eq_zero`: necessary and
  sufficient first-order characterization on `GameTheory.IsNashEquilibrium`.
- `Papers.arxiv_2405_15762.existsUnique_isNashEquilibrium_of_isUnit_hessian`: unique Nash
  equilibrium `θ* = -H⁻¹ h` when `H` is invertible.
- `Papers.arxiv_2405_15762.Assumption1.isUnit_hessian`,
  `Assumption1.existsUnique_isNashEquilibrium`: Levy–Desplanques nonsingularity and unique Nash
  equilibrium under Assumption 1.
- `Papers.arxiv_2405_15762.duopolyBenchmarkGame`, `duopolyBenchmarkParams`,
  `duopolyBenchmarkGame_nashEquilibrium`, `duopolyBenchmarkGame_payoff_nashEquilibrium`:
  Section IV duopoly market witness satisfying all standing hypotheses and Assumption 1.

## Source correspondence

Corresponds to `VSS_2024_SMC-NES_v10.tex` (`arXiv:2405.15762`),
Section I (footnote 1), Section II, and Section IV.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_15762

public section

open Matrix

/-! ## 1. Pseudogradient and Quadratic Deviation Identities -/

/-- Partial derivative of `J₁(θ₁, θ₂)` with respect to `θ₁` equals the first pseudogradient
component `G₁(θ) = H₁₁¹ θ₁ + H₁₂¹ θ₂ + h₁¹`. -/
theorem hasDerivAt_payoff1_first (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    HasDerivAt (fun x ↦ g.payoff1 (Function.update θ 0 x)) (g.pseudogradient θ 0) (θ 0) := by
  have hfun : (fun x ↦ g.payoff1 (Function.update θ 0 x)) =
      fun x ↦ (g.h11₁ / 2) * x ^ 2 + (g.h22₁ / 2) * (θ 1) ^ 2 + g.h12₁ * x * θ 1 +
        g.lin1₁ * x + g.lin2₁ * θ 1 + g.c₁ := by
    funext x
    simp
  rw [hfun, DuopolyGame.pseudogradient_zero]
  have h1 : HasDerivAt (fun x : ℝ ↦ (g.h11₁ / 2) * x ^ 2) ((g.h11₁ / 2) * (2 * θ 0)) (θ 0) := by
    simpa [pow_one] using (hasDerivAt_pow 2 (θ 0)).const_mul (g.h11₁ / 2)
  have h2 : HasDerivAt (fun _ : ℝ ↦ (g.h22₁ / 2) * (θ 1) ^ 2) 0 (θ 0) := hasDerivAt_const _ _
  have h3 : HasDerivAt (fun x : ℝ ↦ g.h12₁ * x * θ 1) (g.h12₁ * 1 * θ 1) (θ 0) :=
    ((hasDerivAt_id (θ 0)).const_mul g.h12₁).mul_const (θ 1)
  have h4 : HasDerivAt (fun x : ℝ ↦ g.lin1₁ * x) (g.lin1₁ * 1) (θ 0) :=
    (hasDerivAt_id (θ 0)).const_mul g.lin1₁
  have h5 : HasDerivAt (fun _ : ℝ ↦ g.lin2₁ * θ 1) 0 (θ 0) := hasDerivAt_const _ _
  have h6 : HasDerivAt (fun _ : ℝ ↦ g.c₁) 0 (θ 0) := hasDerivAt_const _ _
  convert (((((h1.add h2).add h3).add h4).add h5).add h6) using 1
  ring

/-- Partial derivative of `J₂(θ₁, θ₂)` with respect to `θ₂` equals the second pseudogradient
component `G₂(θ) = H₂₁² θ₁ + H₂₂² θ₂ + h₂²`. -/
theorem hasDerivAt_payoff2_second (g : DuopolyGame) (θ : Fin 2 → ℝ) :
    HasDerivAt (fun y ↦ g.payoff2 (Function.update θ 1 y)) (g.pseudogradient θ 1) (θ 1) := by
  have hfun : (fun y ↦ g.payoff2 (Function.update θ 1 y)) =
      fun y ↦ (g.h11₂ / 2) * (θ 0) ^ 2 + (g.h22₂ / 2) * y ^ 2 + g.h21₂ * θ 0 * y +
        g.lin1₂ * θ 0 + g.lin2₂ * y + g.c₂ := by
    funext y
    simp
  rw [hfun, DuopolyGame.pseudogradient_one]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (g.h11₂ / 2) * (θ 0) ^ 2) 0 (θ 1) := hasDerivAt_const _ _
  have h2 : HasDerivAt (fun y : ℝ ↦ (g.h22₂ / 2) * y ^ 2) ((g.h22₂ / 2) * (2 * θ 1)) (θ 1) := by
    simpa [pow_one] using (hasDerivAt_pow 2 (θ 1)).const_mul (g.h22₂ / 2)
  have h3 : HasDerivAt (fun y : ℝ ↦ g.h21₂ * θ 0 * y) (g.h21₂ * θ 0 * 1) (θ 1) :=
    (hasDerivAt_id (θ 1)).const_mul (g.h21₂ * θ 0)
  have h4 : HasDerivAt (fun _ : ℝ ↦ g.lin1₂ * θ 0) 0 (θ 1) := hasDerivAt_const _ _
  have h5 : HasDerivAt (fun y : ℝ ↦ g.lin2₂ * y) (g.lin2₂ * 1) (θ 1) :=
    (hasDerivAt_id (θ 1)).const_mul g.lin2₂
  have h6 : HasDerivAt (fun _ : ℝ ↦ g.c₂) 0 (θ 1) := hasDerivAt_const _ _
  convert (((((h1.add h2).add h3).add h4).add h5).add h6) using 1
  ring

/-- Exact quadratic Taylor identity for unilateral player-1 deviations. -/
theorem payoff1_update_sub (g : DuopolyGame) (θ : Fin 2 → ℝ) (x : ℝ) :
    g.payoff1 (Function.update θ 0 x) - g.payoff1 θ =
      (g.h11₁ / 2) * (x - θ 0) ^ 2 + g.pseudogradient θ 0 * (x - θ 0) := by
  simp only [DuopolyGame.payoff1_apply, DuopolyGame.pseudogradient_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Exact quadratic Taylor identity for unilateral player-2 deviations. -/
theorem payoff2_update_sub (g : DuopolyGame) (θ : Fin 2 → ℝ) (y : ℝ) :
    g.payoff2 (Function.update θ 1 y) - g.payoff2 θ =
      (g.h22₂ / 2) * (y - θ 1) ^ 2 + g.pseudogradient θ 1 * (y - θ 1) := by
  simp only [DuopolyGame.payoff2_apply, DuopolyGame.pseudogradient_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-! ## 2. First-Order Nash Equilibrium Characterization -/

private lemma quadratic_nonpos_iff {a b : ℝ} (ha : a < 0) :
    (∀ d : ℝ, (a / 2) * d ^ 2 + b * d ≤ 0) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hb
    have h1 := h (-b / a)
    have hval : (a / 2) * (-b / a) ^ 2 + b * (-b / a) = -(b ^ 2 / (2 * a)) := by
      field_simp [ha.ne]
      ring
    rw [hval] at h1
    have hpos : 0 < -(b ^ 2 / (2 * a)) := by
      have hnum : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hden : 2 * a < 0 := by linarith
      have hneg : b ^ 2 / (2 * a) < 0 := div_neg_of_pos_of_neg hnum hden
      linarith
    linarith
  · rintro rfl d
    have hsq : 0 ≤ d ^ 2 := sq_nonneg d
    nlinarith

/-- Under strict self-concavity (`H₁₁¹ < 0`, `H₂₂² < 0`), `θ` is a Nash equilibrium of the
quadratic duopoly game if and only if its pseudogradient vanishes (`G(θ) = 0`). -/
theorem isNashEquilibrium_iff_pseudogradient_eq_zero {g : DuopolyGame}
    (hconc : g.IsStrictlyConcaveSelf) (θ : Fin 2 → ℝ) :
    GameTheory.IsNashEquilibrium g.payoff θ ↔ g.pseudogradient θ = 0 := by
  rw [GameTheory.isNashEquilibrium_iff, Fin.forall_fin_two]
  simp only [DuopolyGame.payoff_zero, DuopolyGame.payoff_one]
  have h1 : (∀ x : ℝ, g.payoff1 (Function.update θ 0 x) ≤ g.payoff1 θ) ↔
      g.pseudogradient θ 0 = 0 := by
    have hsub : (∀ x : ℝ, g.payoff1 (Function.update θ 0 x) ≤ g.payoff1 θ) ↔
        (∀ d : ℝ, (g.h11₁ / 2) * d ^ 2 + g.pseudogradient θ 0 * d ≤ 0) := by
      constructor
      · intro h d
        have hx := sub_nonpos.mpr (h (θ 0 + d))
        rw [payoff1_update_sub] at hx
        simpa using hx
      · intro h x
        have hx := h (x - θ 0)
        rw [← payoff1_update_sub] at hx
        exact sub_nonpos.mp hx
    exact hsub.trans (quadratic_nonpos_iff (DuopolyGame.isStrictlyConcaveSelf_iff.mp hconc).1)
  have h2 : (∀ y : ℝ, g.payoff2 (Function.update θ 1 y) ≤ g.payoff2 θ) ↔
      g.pseudogradient θ 1 = 0 := by
    have hsub : (∀ y : ℝ, g.payoff2 (Function.update θ 1 y) ≤ g.payoff2 θ) ↔
        (∀ d : ℝ, (g.h22₂ / 2) * d ^ 2 + g.pseudogradient θ 1 * d ≤ 0) := by
      constructor
      · intro h d
        have hy := sub_nonpos.mpr (h (θ 1 + d))
        rw [payoff2_update_sub] at hy
        simpa using hy
      · intro h y
        have hy := h (y - θ 1)
        rw [← payoff2_update_sub] at hy
        exact sub_nonpos.mp hy
    exact hsub.trans (quadratic_nonpos_iff (DuopolyGame.isStrictlyConcaveSelf_iff.mp hconc).2)
  rw [h1, h2]
  constructor
  · intro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩

/-- Equivalent matrix-equation form of the Nash equilibrium condition: `H *ᵥ θ = -h`. -/
theorem isNashEquilibrium_iff_hessian_mulVec_eq_neg {g : DuopolyGame}
    (hconc : g.IsStrictlyConcaveSelf) (θ : Fin 2 → ℝ) :
    GameTheory.IsNashEquilibrium g.payoff θ ↔ g.hessian *ᵥ θ = -g.linearVec := by
  rw [isNashEquilibrium_iff_pseudogradient_eq_zero hconc, DuopolyGame.pseudogradient_def,
    add_eq_zero_iff_eq_neg]

/-- When `H` is invertible, the closed-form candidate `θ* = -H⁻¹ h` has zero pseudogradient. -/
theorem pseudogradient_nashEquilibrium {g : DuopolyGame} (hH : IsUnit g.hessian) :
    g.pseudogradient g.nashEquilibrium = 0 := by
  have hdet : IsUnit g.hessian.det := (Matrix.isUnit_iff_isUnit_det g.hessian).mp hH
  rw [DuopolyGame.pseudogradient_def, DuopolyGame.nashEquilibrium_def, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g.hessian hdet, Matrix.one_mulVec,
    neg_add_cancel]

/-- When `g` is strictly self-concave and `H` is invertible, `θ* = -H⁻¹ h` is a Nash
equilibrium. -/
theorem isNashEquilibrium_nashEquilibrium {g : DuopolyGame}
    (hconc : g.IsStrictlyConcaveSelf) (hH : IsUnit g.hessian) :
    GameTheory.IsNashEquilibrium g.payoff g.nashEquilibrium :=
  (isNashEquilibrium_iff_pseudogradient_eq_zero hconc _).mpr (pseudogradient_nashEquilibrium hH)

/-- Any Nash equilibrium of a strictly self-concave game with invertible Hessian equals
`g.nashEquilibrium`. -/
theorem eq_nashEquilibrium_of_isNashEquilibrium {g : DuopolyGame}
    (hconc : g.IsStrictlyConcaveSelf) (hH : IsUnit g.hessian) {θ : Fin 2 → ℝ}
    (hθ : GameTheory.IsNashEquilibrium g.payoff θ) :
    θ = g.nashEquilibrium := by
  have hmul := (isNashEquilibrium_iff_hessian_mulVec_eq_neg hconc θ).mp hθ
  have hdet : IsUnit g.hessian.det := (Matrix.isUnit_iff_isUnit_det g.hessian).mp hH
  rw [DuopolyGame.nashEquilibrium_def]
  calc
    θ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ θ := (Matrix.one_mulVec θ).symm
    _ = (g.hessian⁻¹ * g.hessian) *ᵥ θ := by rw [Matrix.nonsing_inv_mul g.hessian hdet]
    _ = g.hessian⁻¹ *ᵥ (g.hessian *ᵥ θ) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = g.hessian⁻¹ *ᵥ (-g.linearVec) := by rw [hmul]
    _ = -(g.hessian⁻¹ *ᵥ g.linearVec) := Matrix.mulVec_neg _ _

/-- Existence and uniqueness of the Nash equilibrium when `H` is invertible. -/
theorem existsUnique_isNashEquilibrium_of_isUnit_hessian {g : DuopolyGame}
    (hconc : g.IsStrictlyConcaveSelf) (hH : IsUnit g.hessian) :
    ∃! θ : Fin 2 → ℝ, GameTheory.IsNashEquilibrium g.payoff θ :=
  ⟨g.nashEquilibrium, isNashEquilibrium_nashEquilibrium hconc hH,
    fun _ hθ ↦ eq_nashEquilibrium_of_isNashEquilibrium hconc hH hθ⟩

/-! ## 3. Consequences of Assumption 1 (Levy–Desplanques Invertibility) -/

/-- Under Assumption 1, the first row dominance margin `α₁` is strictly positive. -/
theorem Assumption1.alpha1_pos {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    0 < alpha1 g K₁ K₂ := by
  rw [alpha1_def]
  exact (Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp (assumption1_iff.mp h).1) 0

/-- Under Assumption 1, the second row dominance margin `α₂` is strictly positive. -/
theorem Assumption1.alpha2_pos {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    0 < alpha2 g K₁ K₂ := by
  rw [alpha2_def]
  exact (Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp (assumption1_iff.mp h).1) 1

/-- Under Assumption 1, the minimum row dominance margin `α₀ = min {α₁, α₂}` is positive. -/
theorem Assumption1.alpha0_pos {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    0 < alpha0 g K₁ K₂ := by
  rw [alpha0_def]
  exact lt_min h.alpha1_pos h.alpha2_pos

private lemma mul_neg_of_abs_pos_of_sgn_eq_neg {a b : ℝ} (hab : 0 < |a * b|)
    (hsgn : ODE.scalarSgn b = -ODE.scalarSgn a) : a * b < 0 := by
  have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at hab
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hb_sgn : ODE.scalarSgn b = 1 := by
      rw [hsgn, ODE.scalarSgn_of_neg ha_neg, neg_neg]
    have hb_pos : 0 < b := by
      rcases lt_trichotomy b 0 with h | rfl | h
      · rw [ODE.scalarSgn_of_neg h] at hb_sgn; norm_num at hb_sgn
      · rw [ODE.scalarSgn_zero] at hb_sgn; norm_num at hb_sgn
      · exact h
    nlinarith
  · have hb_sgn : ODE.scalarSgn b = -1 := by
      rw [hsgn, ODE.scalarSgn_of_pos ha_pos]
    have hb_neg : b < 0 := by
      rcases lt_trichotomy b 0 with h | rfl | h
      · exact h
      · rw [ODE.scalarSgn_zero] at hb_sgn; norm_num at hb_sgn
      · rw [ODE.scalarSgn_of_pos h] at hb_sgn; norm_num at hb_sgn
    nlinarith

/-- Under Assumption 1, both diagonal entries `H₁₁¹ K₁` and `H₂₂² K₂` of `H * K` are strictly
negative. -/
theorem Assumption1.diag_mul_neg {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    g.h11₁ * K₁ < 0 ∧ g.h22₂ * K₂ < 0 := by
  have h1 : 0 < |g.h11₁ * K₁| := by
    have hα1 := h.alpha1_pos
    rw [alpha1_eq] at hα1
    linarith [abs_nonneg (g.h12₁ * K₂)]
  have h2 : 0 < |g.h22₂ * K₂| := by
    have hα2 := h.alpha2_pos
    rw [alpha2_eq] at hα2
    linarith [abs_nonneg (g.h21₂ * K₁)]
  have h' := assumption1_iff.mp h
  exact ⟨mul_neg_of_abs_pos_of_sgn_eq_neg h1 h'.2.1,
    mul_neg_of_abs_pos_of_sgn_eq_neg h2 h'.2.2⟩

/-- Under strict self-concavity and Assumption 1, both control gains `K₁, K₂` are strictly
positive. -/
theorem Assumption1.gain_pos_of_isStrictlyConcaveSelf {g : DuopolyGame} {K₁ K₂ : ℝ}
    (hconc : g.IsStrictlyConcaveSelf) (h : Assumption1 g K₁ K₂) :
    0 < K₁ ∧ 0 < K₂ := by
  have ⟨h1, h2⟩ := h.diag_mul_neg
  have hconc' := DuopolyGame.isStrictlyConcaveSelf_iff.mp hconc
  exact ⟨by nlinarith [hconc'.1], by nlinarith [hconc'.2]⟩

/-- Under Assumption 1, the diagonal gain matrix `K = diag(K₁, K₂)` is invertible. -/
theorem Assumption1.isUnit_gainMatrix {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    IsUnit (gainMatrix K₁ K₂) := by
  have ⟨h1, h2⟩ := h.diag_mul_neg
  have hK1 : K₁ ≠ 0 := fun h0 ↦ by simp [h0] at h1
  have hK2 : K₂ ≠ 0 := fun h0 ↦ by simp [h0] at h2
  rw [Matrix.isUnit_iff_isUnit_det, gainMatrix_def, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact (mul_ne_zero hK1 hK2).isUnit

/-- By the Levy–Desplanques theorem, `H * K` is invertible under Assumption 1. -/
theorem Assumption1.isUnit_hessian_mul_gain {g : DuopolyGame} {K₁ K₂ : ℝ}
    (h : Assumption1 g K₁ K₂) :
    IsUnit (g.hessian * gainMatrix K₁ K₂) :=
  (assumption1_iff.mp h).1.isUnit

/-- Under Assumption 1, the Hessian matrix `H` is invertible (Levy–Desplanques theorem). -/
theorem Assumption1.isUnit_hessian {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    IsUnit g.hessian := by
  have hHK : IsUnit (g.hessian * gainMatrix K₁ K₂) := h.isUnit_hessian_mul_gain
  have hdet : IsUnit (g.hessian * gainMatrix K₁ K₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hHK
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det g.hessian).mpr (isUnit_of_mul_isUnit_left hdet)

/-- Under Assumption 1, `H⁻¹ ∘ H = id` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem Assumption1.hessianCLM_inv_comp {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    (hessianInvCLM g).comp (hessianCLM g) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hdet : IsUnit g.hessian.det := (Matrix.isUnit_iff_isUnit_det g.hessian).mp h.isUnit_hessian
  rw [hessianInvCLM_def, hessianCLM_def, ← matToEuclidCLM_mul,
    Matrix.nonsing_inv_mul g.hessian hdet, matToEuclidCLM_one]

/-- Under Assumption 1, `H ∘ H⁻¹ = id` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem Assumption1.hessianCLM_comp_inv {g : DuopolyGame} {K₁ K₂ : ℝ} (h : Assumption1 g K₁ K₂) :
    (hessianCLM g).comp (hessianInvCLM g) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hdet : IsUnit g.hessian.det := (Matrix.isUnit_iff_isUnit_det g.hessian).mp h.isUnit_hessian
  rw [hessianCLM_def, hessianInvCLM_def, ← matToEuclidCLM_mul,
    Matrix.mul_nonsing_inv g.hessian hdet, matToEuclidCLM_one]

/-- Under Assumption 1, the operator norm `‖H⁻¹‖` is strictly positive. -/
theorem Assumption1.hessianInvCLM_norm_pos {g : DuopolyGame} {K₁ K₂ : ℝ}
    (h : Assumption1 g K₁ K₂) :
    0 < ‖hessianInvCLM g‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hid := h.hessianCLM_inv_comp
  rw [h0, ContinuousLinearMap.zero_comp] at hid
  have hev := congrArg (fun L ↦ (L (WithLp.toLp 2 ![1, 0])).ofLp 0) hid
  simp at hev

/-- Under Assumption 1, the operator norm `‖H‖` is strictly positive. -/
theorem Assumption1.hessianCLM_norm_pos {g : DuopolyGame} {K₁ K₂ : ℝ}
    (h : Assumption1 g K₁ K₂) :
    0 < ‖hessianCLM g‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hid := h.hessianCLM_comp_inv
  rw [h0, ContinuousLinearMap.zero_comp] at hid
  have hev := congrArg (fun L ↦ (L (WithLp.toLp 2 ![1, 0])).ofLp 0) hid
  simp at hev

/-- Under strict self-concavity and Assumption 1, the duopoly game admits a unique Nash
equilibrium `g.nashEquilibrium = -H⁻¹ h`. -/
theorem Assumption1.existsUnique_isNashEquilibrium {g : DuopolyGame} {K₁ K₂ : ℝ}
    (hconc : g.IsStrictlyConcaveSelf) (h : Assumption1 g K₁ K₂) :
    ∃! θ : Fin 2 → ℝ, GameTheory.IsNashEquilibrium g.payoff θ :=
  existsUnique_isNashEquilibrium_of_isUnit_hessian hconc h.isUnit_hessian

/-! ## 4. Section IV Duopoly Market Benchmark Witness -/

/-- The Section IV duopoly market game with `S_d = 100`, `p = 1/5`, `m₁ = m₂ = 30`:
`J₁(θ₁, θ₂) = (θ₁ - 30)(100 - 5(θ₁ - θ₂))`, `J₂(θ₁, θ₂) = (θ₂ - 30)(5(θ₁ - θ₂))`. -/
def duopolyBenchmarkGame : DuopolyGame where
  h11₁ := -10
  h22₁ := 0
  h12₁ := 5
  lin1₁ := 250
  lin2₁ := -150
  c₁ := -3000
  h11₂ := 0
  h22₂ := -10
  h21₂ := 5
  lin1₂ := -150
  lin2₂ := 150
  c₂ := 0

/-- The Section IV controller parameters: `a₁ = 3/40`, `a₂ = 1/20`, `K₁ = K₂ = 3/5`,
`ω₁ = 27`, `ω₂ = 22`. -/
noncomputable def duopolyBenchmarkParams : NESParams where
  a₁ := 3 / 40
  a₂ := 1 / 20
  ω := 1
  ω₁' := 27
  ω₂' := 22
  K₁ := 3 / 5
  K₂ := 3 / 5

/-- The Section IV duopoly benchmark game is strictly concave in each player's own action. -/
theorem duopolyBenchmarkGame_isStrictlyConcaveSelf :
    duopolyBenchmarkGame.IsStrictlyConcaveSelf := by
  rw [DuopolyGame.isStrictlyConcaveSelf_iff]
  constructor <;> norm_num [duopolyBenchmarkGame]

/-- The Section IV duopoly benchmark satisfies Assumption 1 with `K₁ = K₂ = 3/5`. -/
theorem duopolyBenchmarkGame_assumption1 :
    Assumption1 duopolyBenchmarkGame (3 / 5) (3 / 5) := by
  rw [assumption1_iff, Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · match i with
    | 0 =>
      rw [← alpha1_def, alpha1_eq]
      norm_num [duopolyBenchmarkGame]
    | 1 =>
      rw [← alpha2_def, alpha2_eq]
      norm_num [duopolyBenchmarkGame]
  · rw [ODE.scalarSgn_of_pos (by norm_num),
      ODE.scalarSgn_of_neg (by norm_num [duopolyBenchmarkGame])]
    norm_num
  · rw [ODE.scalarSgn_of_pos (by norm_num),
      ODE.scalarSgn_of_neg (by norm_num [duopolyBenchmarkGame])]
    norm_num

/-- The minimum diagonal-dominance margin of the Section IV benchmark is `α₀ = 3`. -/
theorem duopolyBenchmarkGame_alpha0 :
    alpha0 duopolyBenchmarkGame (3 / 5) (3 / 5) = 3 := by
  rw [alpha0_def, alpha1_eq, alpha2_eq]
  norm_num [duopolyBenchmarkGame]

/-- Exact Nash equilibrium `θ* = [130/3, 110/3]ᵀ` of the Section IV duopoly benchmark. -/
theorem duopolyBenchmarkGame_nashEquilibrium :
    duopolyBenchmarkGame.nashEquilibrium = ![130 / 3, 110 / 3] := by
  symm
  refine eq_nashEquilibrium_of_isNashEquilibrium duopolyBenchmarkGame_isStrictlyConcaveSelf
    duopolyBenchmarkGame_assumption1.isUnit_hessian ?_
  rw [isNashEquilibrium_iff_pseudogradient_eq_zero duopolyBenchmarkGame_isStrictlyConcaveSelf]
  ext i
  fin_cases i
  · change duopolyBenchmarkGame.pseudogradient ![130 / 3, 110 / 3] 0 = 0
    rw [DuopolyGame.pseudogradient_zero]
    norm_num [duopolyBenchmarkGame]
  · change duopolyBenchmarkGame.pseudogradient ![130 / 3, 110 / 3] 1 = 0
    rw [DuopolyGame.pseudogradient_one]
    norm_num [duopolyBenchmarkGame]

/-- Exact Nash equilibrium payoffs `J₁(θ*) = 8000/9` and `J₂(θ*) = 2000/9` of the Section IV
duopoly benchmark. -/
theorem duopolyBenchmarkGame_payoff_nashEquilibrium :
    duopolyBenchmarkGame.payoff 0 duopolyBenchmarkGame.nashEquilibrium = 8000 / 9 ∧
      duopolyBenchmarkGame.payoff 1 duopolyBenchmarkGame.nashEquilibrium = 2000 / 9 := by
  rw [duopolyBenchmarkGame_nashEquilibrium]
  simp only [DuopolyGame.payoff_zero, DuopolyGame.payoff_one, DuopolyGame.payoff1_apply,
    DuopolyGame.payoff2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> norm_num [duopolyBenchmarkGame]

end

end Papers.arxiv_2405_15762
