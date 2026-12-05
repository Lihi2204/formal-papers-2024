module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.SVOGSAlgorithm

/-!
# SVOGS Lyapunov Contraction (Lemma 1) and SCSC Linear Convergence (Theorem 2)

Formalization of Lemma 1 (`\label{lem:convergenceLya}`, together with Lemmas
`\label{lem:lem1prooflem3}` and `\label{lem:lem1prooflem4}`) for both the
strongly-convex-strongly-concave ($\mu > 0$) and convex-concave ($\mu = 0$) regimes, and
Theorem 2 proving linear convergence in the
strongly-convex-strongly-concave setting.

## Main declarations

- `Papers.arxiv_2405_16126.scscErrorConst`, `Papers.arxiv_2405_16126.ccErrorConst`: explicit
  polynomial subproblem accuracy constants for $\mu > 0$ and $\mu = 0$.
- `Papers.arxiv_2405_16126.svogs_one_step_contraction_scsc`,
  `Papers.arxiv_2405_16126.svogs_one_step_contraction_cc`: Lemma `\label{lem:convergenceLya}`
  (one-step conditional contraction of $\widetilde{\Phi}^k$ in expectation).
- `Papers.arxiv_2405_16126.svogs_multi_step_contraction_scsc`,
  `Papers.arxiv_2405_16126.svogs_cc_energy_sum`: multi-step SCSC geometric decay and CC
  telescoped dissipation bound.
- `Papers.arxiv_2405_16126.svogs_scsc_params_valid`,
  `Papers.arxiv_2405_16126.svogs_convergence_scsc`: Theorem `\label{thm:convergenceSVOGSscsc}`
  parameter validity and linear convergence bound.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 4 (`\label{lem:convergenceLya}`, lines 453–460).
- Section 4.2 (`\label{thm:convergenceSVOGSscsc}`, lines 507–517).
- Appendix C.1 (`\label{lem:lem1prooflem3}`, lines 901–1106).
- Appendix C.4 (`\label{appx:proofconscsc}`, lines 1384–1391).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 1–2) for documented notes
on Algorithm 1's snapshot update $w^{k+1} = z^{k+1}$ vs. $z^k$ and the subproblem accuracy exponent
when $\mu = 0$.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-- Helper: quadratic splitting of $-\frac{1}{8\eta}\|\hat{u} - z\|^2$ leaving $-\frac{1}{16\eta}$
and $-\frac{1}{64\eta}$ intact. -/
private lemma split_eighth_uHat {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {η : ℝ} (hη : 0 < η) (u uHat zCurr : SaddleSpace X Y) :
    -(8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 ≤
      -(16 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 - (64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 -
      (3 / (128 * η)) * ‖u - zCurr‖ ^ 2 + (3 / (64 * η)) * ‖u - uHat‖ ^ 2 := by
  have hsq2 : ‖u - zCurr‖ ^ 2 ≤ 2 * ‖uHat - zCurr‖ ^ 2 + 2 * ‖u - uHat‖ ^ 2 := by
    have heq : u - zCurr = (uHat - zCurr) + (u - uHat) := by abel
    have htri : ‖u - zCurr‖ ≤ ‖uHat - zCurr‖ + ‖u - uHat‖ := by
      rw [heq]; exact norm_add_le _ _
    nlinarith [norm_nonneg (u - zCurr), sq_nonneg (‖uHat - zCurr‖ - ‖u - uHat‖)]
  have hmul := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ 3 / (128 * η))
  have e1 : (8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 =
      (16 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 + (64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 +
      (3 / (128 * η)) * (2 * ‖uHat - zCurr‖ ^ 2) := by
    field_simp [hη.ne']; ring
  have e2 : (3 / (128 * η)) * (2 * ‖u - uHat‖ ^ 2) = (3 / (64 * η)) * ‖u - uHat‖ ^ 2 := by
    field_simp [hη.ne']; ring
  linarith

/-- Helper: quadratic splitting of $-\frac{\gamma}{\eta}\|w - \hat{u}\|^2$. -/
private lemma split_gamma_w {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {η γ : ℝ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (u uHat wCurr : SaddleSpace X Y) :
    -(γ / η) * ‖wCurr - uHat‖ ^ 2 ≤
      -(γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 - (γ / (4 * η)) * ‖wCurr - u‖ ^ 2 +
      (γ / (2 * η)) * ‖u - uHat‖ ^ 2 := by
  have hsq2 : ‖wCurr - u‖ ^ 2 ≤ 2 * ‖wCurr - uHat‖ ^ 2 + 2 * ‖u - uHat‖ ^ 2 := by
    have heq : wCurr - u = (wCurr - uHat) - (u - uHat) := by abel
    have htri : ‖wCurr - u‖ ≤ ‖wCurr - uHat‖ + ‖u - uHat‖ := by
      rw [heq]; exact norm_sub_le _ _
    nlinarith [norm_nonneg (wCurr - u), sq_nonneg (‖wCurr - uHat‖ - ‖u - uHat‖)]
  have hmul := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ γ / (4 * η))
  have e1 : (γ / η) * ‖wCurr - uHat‖ ^ 2 =
      (γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 + (γ / (4 * η)) * (2 * ‖wCurr - uHat‖ ^ 2) := by
    field_simp [hη.ne']; ring
  have e2 : (γ / (4 * η)) * (2 * ‖u - uHat‖ ^ 2) = (γ / (2 * η)) * ‖u - uHat‖ ^ 2 := by
    field_simp [hη.ne']; ring
  linarith

section OneStepContraction

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Explicit polynomial subproblem accuracy constant for the SCSC ($\mu > 0$) contraction. -/
noncomputable def scscErrorConst (η μ δ γ : ℝ) : ℝ :=
  64 * η * (2 * δ ^ 2 / μ + 128 * η * δ ^ 2 + η⁻¹ + 4 / (η ^ 2 * μ) + 5 * μ +
    3 / (64 * η) + γ / (2 * η))

/-- Definitional unfolding of `scscErrorConst`. -/
theorem scscErrorConst_def (η μ δ γ : ℝ) :
    scscErrorConst η μ δ γ =
      64 * η * (2 * δ ^ 2 / μ + 128 * η * δ ^ 2 + η⁻¹ + 4 / (η ^ 2 * μ) + 5 * μ +
        3 / (64 * η) + γ / (2 * η)) := rfl

/-- Positivity of `scscErrorConst`. -/
theorem scscErrorConst_pos {η μ δ γ : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hδ : 0 < δ) (hγ : 0 ≤ γ) :
    0 < scscErrorConst η μ δ γ := by
  rw [scscErrorConst_def]; positivity

/-- Helper: zero mean of `inner ℝ (svogsDelta ... S - svogsDeltaMean ...) v` under
`uniformBatchExp`. -/
private lemma uniformBatchExp_inner_svogsDelta_sub_eq_zero
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zCurr zPrev wPrev v : SaddleSpace X Y) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
      inner ℝ (svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev) v) =
      0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnb : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b hnR.ne'
  rw [uniformBatchExp_def, smul_eq_mul, ← sum_inner]
  have hsmul : ((n : ℝ) ^ b)⁻¹ *
      inner ℝ (∑ S : Fin b → Fin n,
        (svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev)) v =
      inner ℝ ((((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n,
        (svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev)) v := by
    rw [inner_smul_left]; simp [conj_trivial]
  rw [hsmul]
  have havg : (((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n,
      (svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow,
      smul_smul, inv_mul_cancel₀ hnb, one_smul]
    have hu := uniformBatchExp_svogsDelta (b := b) hn hb F α zCurr zPrev wPrev
    rw [uniformBatchExp_def] at hu
    rw [hu, sub_self]
  rw [havg, inner_zero_left]

/-- Explicit polynomial subproblem accuracy constant for the SCSC ($\mu > 0$) contraction. -/
private lemma svogs_scsc_pointwise_step
    {n b : ℕ} (hn : 0 < n)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η μ γ p α : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hμ : 0 < μ) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (hp0 : 0 < p)
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y)
    (uHat u : SaddleSpace X Y) (S : Fin b → Fin n)
    (hopt : 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ uHat + uHat -
        (((1 - γ) • zCurr + γ • wCurr) - η • svogsDelta hn F α zCurr zPrev wPrev S))
      (zStar - uHat))
    (hvi : 0 ≤ inner ℝ (avgOp F zStar) (uHat - zStar))
    (herr : ‖u - uHat‖ ^ 2 ≤ (scscErrorConst η μ δ γ)⁻¹ * ‖uHat - zCurr‖ ^ 2) :
    let G := avgDiffOp hn F
    let dMean := svogsDeltaMean hn F α zCurr zPrev
    let dFun := svogsDelta hn F α zCurr zPrev wPrev S
    p * lyapunovAligned G η μ γ p zStar u zCurr wCurr u +
        (1 - p) * lyapunovAligned G η μ γ p zStar u zCurr wCurr wCurr ≤
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      2 * α * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
      2 * η * ‖dFun - dMean‖ ^ 2 +
      ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
        ‖wCurr - zStar‖ ^ 2 -
      2 * inner ℝ (dFun - dMean) (zCurr - zStar) -
      (16 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 -
      (γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 := by
  intro G dMean dFun
  have h3p := svogs_three_point_step hn hη zCurr wCurr dFun uHat zStar hopt hvi dMean
  have hdrift := svogs_drift_bound_scsc (α := α) hn hδ hη hμ hsc hG zStar zCurr zPrev uHat u
  have hvar_y := neg_two_inner_le_young (dFun - dMean) (uHat - zCurr) (c := 2 * η) (by positivity)
  have hu_zstar : (η⁻¹ + μ) * ‖u - zStar‖ ^ 2 ≤
      η⁻¹ * ‖uHat - zStar‖ ^ 2 + (3 * μ / 2) * ‖uHat - zStar‖ ^ 2 +
      (η⁻¹ + 4 / (η ^ 2 * μ) + 5 * μ) * ‖u - uHat‖ ^ 2 := by
    have hexp : ‖u - zStar‖ ^ 2 =
        ‖uHat - zStar‖ ^ 2 + ‖u - uHat‖ ^ 2 + 2 * inner ℝ (u - uHat) (uHat - zStar) := by
      have heq : u - zStar = (uHat - zStar) + (u - uHat) := by abel
      have hna := norm_add_sq_real (uHat - zStar) (u - uHat)
      rw [← heq] at hna
      rw [hna, real_inner_comm (uHat - zStar) (u - uHat)]
      ring
    have hy : 2 * η⁻¹ * inner ℝ (u - uHat) (uHat - zStar) ≤
        (4 / (η ^ 2 * μ)) * ‖u - uHat‖ ^ 2 + (μ / 4) * ‖uHat - zStar‖ ^ 2 := by
      have h := neg_two_inner_le_young (-(η⁻¹ • (u - uHat))) (uHat - zStar)
        (c := 4 / μ) (by positivity)
      rw [inner_neg_left, inner_smul_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hη.le), mul_pow] at h
      simp only [conj_trivial] at h
      have hinv : (4 / μ)⁻¹ = μ / 4 := by field_simp [hμ.ne']
      have hc : (4 / μ) * (η⁻¹ ^ 2 * ‖u - uHat‖ ^ 2) =
          (4 / (η ^ 2 * μ)) * ‖u - uHat‖ ^ 2 := by field_simp [hη.ne', hμ.ne']
      rw [hinv, hc] at h
      linarith
    have h54 : ‖u - zStar‖ ^ 2 ≤ (5 / 4 : ℝ) * ‖uHat - zStar‖ ^ 2 + 5 * ‖u - uHat‖ ^ 2 := by
      have heq : u - zStar = (uHat - zStar) + (u - uHat) := by abel
      have htri : ‖u - zStar‖ ≤ ‖uHat - zStar‖ + ‖u - uHat‖ := by
        rw [heq]; exact norm_add_le _ _
      nlinarith [norm_nonneg (u - zStar),
        sq_nonneg ((1 / 2 : ℝ) * ‖uHat - zStar‖ - 2 * ‖u - uHat‖)]
    have hmul54 := mul_le_mul_of_nonneg_left h54 hμ.le
    have hηexp : η⁻¹ * ‖u - zStar‖ ^ 2 =
        η⁻¹ * ‖uHat - zStar‖ ^ 2 + η⁻¹ * ‖u - uHat‖ ^ 2 +
        2 * η⁻¹ * inner ℝ (u - uHat) (uHat - zStar) := by
      rw [hexp]; ring
    linarith
  have hsplit_z := split_eighth_uHat hη u uHat zCurr
  have hsplit_w := split_gamma_w hη hγ0 u uHat wCurr
  have herr_abs :
      (2 * δ ^ 2 / μ + 128 * η * δ ^ 2 + η⁻¹ + 4 / (η ^ 2 * μ) + 5 * μ +
        3 / (64 * η) + γ / (2 * η)) * ‖u - uHat‖ ^ 2 ≤
      (64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 := by
    set B := 2 * δ ^ 2 / μ + 128 * η * δ ^ 2 + η⁻¹ + 4 / (η ^ 2 * μ) + 5 * μ +
      3 / (64 * η) + γ / (2 * η)
    have hB_pos : 0 < B := by positivity
    have hmul := mul_le_mul_of_nonneg_left herr hB_pos.le
    have hB : scscErrorConst η μ δ γ = 64 * η * B := rfl
    have hsimp : B * (scscErrorConst η μ δ γ)⁻¹ = (64 * η)⁻¹ := by
      rw [hB]; field_simp [hη.ne', hB_pos.ne']
    rwa [← mul_assoc, hsimp] at hmul
  have hlhs :
      p * lyapunovAligned G η μ γ p zStar u zCurr wCurr u +
        (1 - p) * lyapunovAligned G η μ γ p zStar u zCurr wCurr wCurr =
      (η⁻¹ + μ) * ‖u - zStar‖ ^ 2 +
      2 * inner ℝ (G zCurr - G u) (u - zStar) +
      (64 * η)⁻¹ * ‖u - zCurr‖ ^ 2 +
      (γ / (4 * η)) * ‖wCurr - u‖ ^ 2 +
      ((1 - p) * ((2 * γ + η * μ) / (2 * p * η))) * ‖wCurr - zStar‖ ^ 2 := by
    simp only [lyapunovAligned_def]
    have hc1 : p * (((1 - γ) / η + μ / 2) + (2 * γ + η * μ) / (2 * p * η)) +
        (1 - p) * ((1 - γ) / η + μ / 2) = η⁻¹ + μ := by
      field_simp [hη.ne', hp0.ne']; ring
    linear_combination ‖u - zStar‖ ^ 2 * hc1
  have hw_coeff : (γ / η + (1 - p) * ((2 * γ + η * μ) / (2 * p * η))) * ‖wCurr - zStar‖ ^ 2 =
      ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
        ‖wCurr - zStar‖ ^ 2 := by
    have h2γμ : 0 < 2 * γ + η * μ := by positivity
    congr 1; field_simp [hη.ne', hp0.ne', h2γμ.ne']; ring
  have hcomb_uhat : (-((1 - γ) / η) + (2 * η)⁻¹ + (4 * η)⁻¹) * ‖uHat - zCurr‖ ^ 2 ≤
      -(8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 := by
    have hcoeff : -((1 - γ) / η) + (2 * η)⁻¹ + (4 * η)⁻¹ ≤ -(8 * η)⁻¹ := by
      have hdiff : -(8 * η)⁻¹ - (-((1 - γ) / η) + (2 * η)⁻¹ + (4 * η)⁻¹) =
          (1 - 8 * γ) / (8 * η) := by field_simp [hη.ne']; ring
      have hnn : 0 ≤ (1 - 8 * γ) / (8 * η) := by
        have : 0 ≤ 1 - 8 * γ := by linarith
        positivity
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hcross_sign : -inner ℝ (G zCurr - G zPrev) (zCurr - zStar) =
      inner ℝ (G zPrev - G zCurr) (zCurr - zStar) := by
    rw [← inner_neg_left, neg_sub]
  dsimp only [G, dMean, dFun] at h3p hvar_y hlhs hcross_sign ⊢
  rw [norm_sub_rev zCurr u, norm_sub_rev zCurr uHat, norm_sub_rev uHat u] at hdrift
  have h1 := add_le_add h3p hdrift
  have h2 := add_le_add h1 hvar_y
  have h3 := add_le_add h2 hu_zstar
  have h4 := add_le_add h3 hsplit_z
  have h5 := add_le_add h4 hsplit_w
  have h6 := add_le_add h5 herr_abs
  have h7 := add_le_add h6 hcomb_uhat
  rw [norm_sub_rev zCurr uHat, hlhs, ← hcross_sign, ← hw_coeff]
  have hlin : (128 * η)⁻¹ * ‖u - zCurr‖ ^ 2 - 3 / (128 * η) * ‖u - zCurr‖ ^ 2 =
      -((64 * η)⁻¹ * ‖u - zCurr‖ ^ 2) := by
    field_simp [hη.ne']; ring
  linarith only [h7, hlin]

/-- **Lemma 1, SCSC ($\mu > 0$) one-step conditional contraction**
for Algorithm 1 with literal snapshot update $w^{k+1} = z^{k+1}$ w.p. $p$ and $w^k$ w.p. $1 - p$. -/
theorem svogs_one_step_contraction_scsc
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η μ γ p α : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hμ : 0 < μ) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (hp0 : 0 < p)
    (hημ : η * μ ≤ 1)
    (hα_def : α = max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ)))
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ α)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ α * γ / (4 * η))
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y)
    (uHat u : (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (uHat S) + uHat S -
        (((1 - γ) • zCurr + γ • wCurr) - η • svogsDelta hn F α zCurr zPrev wPrev S))
      (zStar - uHat S))
    (hvi : ∀ S, 0 ≤ inner ℝ (avgOp F zStar) (uHat S - zStar))
    (herr : ∀ S, ‖u S - uHat S‖ ^ 2 ≤ (scscErrorConst η μ δ γ)⁻¹ * ‖uHat S - zCurr‖ ^ 2) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
        p * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (u S) zCurr wCurr wCurr) ≤
      α * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar zCurr zPrev wPrev wCurr -
      (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
      (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) := by
  set G := avgDiffOp hn F
  set dMean := svogsDeltaMean hn F α zCurr zPrev
  set dFun : (Fin b → Fin n) → SaddleSpace X Y := svogsDelta hn F α zCurr zPrev wPrev
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hpt : ∀ S : Fin b → Fin n,
      p * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr wCurr ≤
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      2 * α * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
      2 * η * ‖dFun S - dMean‖ ^ 2 +
      ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
        ‖wCurr - zStar‖ ^ 2 -
      2 * inner ℝ (dFun S - dMean) (zCurr - zStar) -
      (16 * η)⁻¹ * ‖zCurr - uHat S‖ ^ 2 -
      (γ / (2 * η)) * ‖wCurr - uHat S‖ ^ 2 := fun S ↦
    svogs_scsc_pointwise_step hn hδ hη hμ hγ0 hγ8 hp0 hsc hG zStar zCurr zPrev wPrev wCurr
      (uHat S) (u S) S (hopt S) (hvi S) (herr S)
  have hnb_nn : (0 : ℝ) ≤ ((n : ℝ) ^ b)⁻¹ := by positivity
  have hnb_ne : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b hnR.ne'
  have hmean_zero := uniformBatchExp_inner_svogsDelta_sub_eq_zero hn hb F α zCurr zPrev wPrev
    (zCurr - zStar)
  have hvar := uniformBatchExp_svogsDelta_var_le hn hb hsim α zCurr zPrev wPrev
  have havg_ineq :
      uniformBatchExp (fun S : Fin b → Fin n ↦
        p * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr wCurr) ≤
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      2 * α * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
      2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) +
      ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
        ‖wCurr - zStar‖ ^ 2 -
      2 * uniformBatchExp (fun S : Fin b → Fin n ↦ inner ℝ (dFun S - dMean) (zCurr - zStar)) -
      (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
      (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) := by
    simp only [uniformBatchExp_def, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun S _ ↦ hpt S)
      hnb_nn
    have hconst_avg : ∀ c : ℝ, ((n : ℝ) ^ b)⁻¹ * ∑ _S : Fin b → Fin n, c = c := by
      intro c
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hnb_ne]
    have hsimp_rhs :
        ((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
          (((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
           2 * α * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
           4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
           2 * η * ‖dFun S - dMean‖ ^ 2 +
           ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
             ‖wCurr - zStar‖ ^ 2 -
           2 * inner ℝ (dFun S - dMean) (zCurr - zStar) -
           (16 * η)⁻¹ * ‖zCurr - uHat S‖ ^ 2 -
           (γ / (2 * η)) * ‖wCurr - uHat S‖ ^ 2) =
        ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
        2 * α * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
        4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
        2 * η * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖dFun S - dMean‖ ^ 2) +
        ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
          ‖wCurr - zStar‖ ^ 2 -
        2 * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, inner ℝ (dFun S - dMean) (zCurr - zStar)) -
        (16 * η)⁻¹ * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖zCurr - uHat S‖ ^ 2) -
        (γ / (2 * η)) * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖wCurr - uHat S‖ ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [mul_sub, mul_sub, mul_sub, mul_add, mul_add, mul_add, mul_add]
      rw [hconst_avg, hconst_avg, hconst_avg, hconst_avg]
      simp only [← Finset.mul_sum]
      ring
    exact le_trans hmul hsimp_rhs.le
  change uniformBatchExp (fun S : Fin b → Fin n ↦ inner ℝ (dFun S - dMean) (zCurr - zStar)) = 0
    at hmean_zero
  change uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) ≤ _ at hvar
  rw [hmean_zero, mul_zero, sub_zero] at havg_ineq
  have hvar_mul : 2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) ≤
      (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
      (4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 2 * η)
    rw [norm_sub_rev zCurr wPrev] at h1
    have hre : 2 * η * ((2 * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
        (2 * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2) =
        (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
        (4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by ring
    exact hre ▸ h1
  have hα_ge1 : 1 - η * μ / 6 ≤ α := by rw [hα_def]; exact le_max_left _ _
  have hα_ge2 : 1 - p * η * μ / (2 * γ + η * μ) ≤ α := by rw [hα_def]; exact le_max_right _ _
  have hz_coeff : ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 ≤
      α * ((1 - γ) / η + μ / 2) * ‖zCurr - zStar‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hpos : 0 ≤ (1 - γ) / η + μ / 2 := by
      have : 0 ≤ 1 - γ := by linarith
      positivity
    have h1 : (1 - γ) / η ≤ (1 - η * μ / 6) * ((1 - γ) / η + μ / 2) := by
      have hdiff : (1 - η * μ / 6) * ((1 - γ) / η + μ / 2) - (1 - γ) / η =
          (μ / 12) * (4 + 2 * γ - η * μ) := by field_simp [hη.ne']; ring
      have hnn : 0 ≤ (μ / 12) * (4 + 2 * γ - η * μ) := by
        have : 0 ≤ 4 + 2 * γ - η * μ := by linarith
        positivity
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hα_ge1 hpos)
  have hprev_coeff :
      (4 * η * δ ^ 2 * α ^ 2 + 4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 ≤
      α * (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcomb : 4 * η * δ ^ 2 * α ^ 2 + 4 * η * δ ^ 2 * α ^ 2 / (b : ℝ) =
        (64 * η)⁻¹ * (256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ)) := by
      field_simp [hη.ne', hbR.ne']; ring
    rw [hcomb, mul_comm α]
    exact mul_le_mul_of_nonneg_left hcond1 (by positivity)
  have hwprev_coeff : (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 ≤
      α * (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : α * γ / (4 * η) = α * (γ / (4 * η)) := by ring
    linarith
  have hwcurr_coeff :
      ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
        ‖wCurr - zStar‖ ^ 2 ≤
      α * ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hα_ge2 (by positivity)
  rw [lyapunovAligned_def]
  have hcomb1 := add_le_add havg_ineq hvar_mul
  have hcomb2 := add_le_add hcomb1 hz_coeff
  have hcomb3 := add_le_add hcomb2 hprev_coeff
  have hcomb4 := add_le_add hcomb3 hwprev_coeff
  have hcomb5 := add_le_add hcomb4 hwcurr_coeff
  have hrhs_eq :
      (((1 - γ) / η * ‖zCurr - zStar‖ ^ 2 + 2 * α * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
          4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
          2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) +
          (1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η)) *
            ‖wCurr - zStar‖ ^ 2 -
          (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
          (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2)) +
        ((4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
          (4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2) +
        α * ((1 - γ) / η + μ / 2) * ‖zCurr - zStar‖ ^ 2 +
        α * (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
        α * (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
        α * ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2) -
      (2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) +
        ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
        (4 * η * δ ^ 2 * α ^ 2 + 4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 +
        (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
        ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
          ‖wCurr - zStar‖ ^ 2) =
      α * (((1 - γ) / η + μ / 2) * ‖zCurr - zStar‖ ^ 2 +
          2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
          (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
          (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
          ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2) -
        (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
        (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) := by
    ring
  have hsub := sub_nonpos.mpr hcomb5
  have hdiff :
      uniformBatchExp (fun S : Fin b → Fin n ↦
          p * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr (u S) +
          (1 - p) * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr wCurr) -
        (α * (((1 - γ) / η + μ / 2) * ‖zCurr - zStar‖ ^ 2 +
            2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
            (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
            (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
            ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2) -
          (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
          (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2)) ≤
      0 := by
    calc _ = (uniformBatchExp (fun S : Fin b → Fin n ↦
              p * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr (u S) +
              (1 - p) * lyapunovAligned G η μ γ p zStar (u S) zCurr wCurr wCurr) +
            2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) +
            ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
            (4 * η * δ ^ 2 * α ^ 2 + 4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 +
            (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
            ((1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η))) *
              ‖wCurr - zStar‖ ^ 2) -
          (((1 - γ) / η * ‖zCurr - zStar‖ ^ 2 +
              2 * α * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
              4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
              2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) +
              (1 - p * η * μ / (2 * γ + η * μ)) * ((2 * γ + η * μ) / (2 * p * η)) *
                ‖wCurr - zStar‖ ^ 2 -
              (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
              (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2)) +
            ((4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
              (4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2) +
            α * ((1 - γ) / η + μ / 2) * ‖zCurr - zStar‖ ^ 2 +
            α * (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
            α * (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
            α * ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2) := by
          rw [← hrhs_eq]; ring
      _ ≤ 0 := hsub
  exact le_of_sub_nonpos hdiff

/-- **Appendix C.1** — SCSC ($\mu > 0$) one-step conditional
contraction under the bounded-trajectory hypothesis $\mathbb{E}[\widetilde{\Phi}^k] \le
\widetilde{\Phi}^0$ (which holds automatically by induction from
`svogs_one_step_contraction_scsc`). -/
theorem lem_lem1prooflem4_scsc
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η μ γ p α : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hμ : 0 < μ) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (hp0 : 0 < p)
    (hημ : η * μ ≤ 1)
    (hα_def : α = max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ)))
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ α)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ α * γ / (4 * η))
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y)
    (uHat u : (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (uHat S) + uHat S -
        (((1 - γ) • zCurr + γ • wCurr) - η • svogsDelta hn F α zCurr zPrev wPrev S))
      (zStar - uHat S))
    (hvi : ∀ S, 0 ≤ inner ℝ (avgOp F zStar) (uHat S - zStar))
    (herr : ∀ S, ‖u S - uHat S‖ ^ 2 ≤ (scscErrorConst η μ δ γ)⁻¹ * ‖uHat S - zCurr‖ ^ 2) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
        p * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (u S) zCurr wCurr wCurr) ≤
      α * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar zCurr zPrev wPrev wCurr -
      (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
      (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) :=
  svogs_one_step_contraction_scsc hn hb hδ hη hμ hγ0 hγ8 hp0 hημ hα_def hcond1 hcond2 hsc hsim hG
    zStar zCurr zPrev wPrev wCurr uHat u hopt hvi herr

/-- Polynomial error constant for the convex-concave ($\mu = 0$) Lyapunov contraction on a domain
of diameter $D \ge 0$. -/
noncomputable def ccErrorConst (η δ γ D : ℝ) : ℝ :=
  64 * η * (2 * δ * D + 2 * D / η + 128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η))

/-- Definitional unfolding of `ccErrorConst`. -/
theorem ccErrorConst_def (η δ γ D : ℝ) :
    ccErrorConst η δ γ D =
      64 * η * (2 * δ * D + 2 * D / η + 128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) := rfl

/-- Positivity of `ccErrorConst`. -/
theorem ccErrorConst_pos {η δ γ D : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hD : 0 ≤ D) :
    0 < ccErrorConst η δ γ D := by
  rw [ccErrorConst_def]; positivity

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
private lemma ccErrorConst_abs_bound
    {δ η γ D : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hγ0 : 0 ≤ γ) (hD0 : 0 ≤ D)
    {u uHat zCurr : SaddleSpace X Y}
    (herr : ‖u - uHat‖ ≤ (ccErrorConst η δ γ D)⁻¹ * min ‖uHat - zCurr‖ (‖uHat - zCurr‖ ^ 2)) :
    (2 * δ * D + 2 * D / η) * ‖u - uHat‖ +
      (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) * ‖u - uHat‖ ^ 2 ≤
      (64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 + 0 := by
  rw [add_zero]
  have hc_pos : 0 < ccErrorConst η δ γ D := ccErrorConst_pos hη hδ hγ0 hD0
  have hcc_ge_one : 1 ≤ ccErrorConst η δ γ D := by
    rw [ccErrorConst_def]
    have h1 : 64 * η * η⁻¹ = 64 := by field_simp [hη.ne']
    have h2 : 0 ≤ 64 * η *
        (2 * δ * D + 2 * D / η + 128 * η * δ ^ 2 + 3 / (64 * η) + γ / (2 * η)) := by positivity
    linarith
  have herr_lin : ‖u - uHat‖ ≤ (ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖ ^ 2 :=
    le_trans herr (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hc_pos.le))
  have herr_sq : ‖u - uHat‖ ^ 2 ≤ (ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖ ^ 2 := by
    have h1 : ‖u - uHat‖ ≤ (ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖ :=
      le_trans herr (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hc_pos.le))
    have hinv_le : ((ccErrorConst η δ γ D)⁻¹) ^ 2 ≤ (ccErrorConst η δ γ D)⁻¹ := by
      have hle1 : (ccErrorConst η δ γ D)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcc_ge_one
      nlinarith [inv_nonneg.mpr hc_pos.le]
    have hsq1 : ‖u - uHat‖ ^ 2 ≤ ((ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖) ^ 2 := by
      nlinarith [norm_nonneg (u - uHat),
        show 0 ≤ (ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖ by positivity]
    calc ‖u - uHat‖ ^ 2
        ≤ ((ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖) ^ 2 := hsq1
      _ = ((ccErrorConst η δ γ D)⁻¹) ^ 2 * ‖uHat - zCurr‖ ^ 2 := mul_pow _ _ _
      _ ≤ (ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  set B1 := 2 * δ * D + 2 * D / η
  set B2 := 128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)
  have hB_pos : 0 < B1 + B2 := by positivity
  have hsimp : (B1 + B2) * (ccErrorConst η δ γ D)⁻¹ = (64 * η)⁻¹ := by
    have hsc_eq : ccErrorConst η δ γ D = 64 * η * (B1 + B2) := by rw [ccErrorConst_def]; ring
    rw [hsc_eq]; field_simp [hη.ne', hB_pos.ne']
  calc B1 * ‖u - uHat‖ + B2 * ‖u - uHat‖ ^ 2
      ≤ B1 * ((ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖ ^ 2) +
        B2 * ((ccErrorConst η δ γ D)⁻¹ * ‖uHat - zCurr‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left herr_lin (by positivity))
          (mul_le_mul_of_nonneg_left herr_sq (by positivity))
    _ = ((B1 + B2) * (ccErrorConst η δ γ D)⁻¹) * ‖uHat - zCurr‖ ^ 2 := by ring
    _ = (64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 := by rw [hsimp]

private lemma svogs_cc_pointwise_step
    {n b : ℕ} (hn : 0 < n)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η γ p D errAdd : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp0 : 0 < p)
    (hcc : IsConvexConcave f (avgOp F))
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y)
    (uHat u : SaddleSpace X Y) (S : Fin b → Fin n)
    (hopt : 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ uHat + uHat -
        (((1 - γ) • zCurr + γ • wCurr) - η • svogsDelta hn F 1 zCurr zPrev wPrev S))
      (zStar - uHat))
    (hvi : 0 ≤ inner ℝ (avgOp F zStar) (uHat - zStar))
    (hDbound : ‖uHat - zStar‖ ≤ D)
    (herr_abs :
      (2 * δ * D + 2 * D / η) * ‖u - uHat‖ +
        (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) * ‖u - uHat‖ ^ 2 ≤
        (64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 + errAdd) :
    let G := avgDiffOp hn F
    let dMean := svogsDeltaMean hn F 1 zCurr zPrev
    let dFun := svogsDelta hn F 1 zCurr zPrev wPrev S
    p * lyapunovAligned G η 0 γ p zStar u zCurr wCurr u +
        (1 - p) * lyapunovAligned G η 0 γ p zStar u zCurr wCurr wCurr ≤
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
      2 * η * ‖dFun - dMean‖ ^ 2 +
      (γ / (p * η)) * ‖wCurr - zStar‖ ^ 2 -
      2 * inner ℝ (dFun - dMean) (zCurr - zStar) -
      (16 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 -
      (γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 + errAdd := by
  intro G dMean dFun
  have h3p := svogs_three_point_step hn hη zCurr wCurr dFun uHat zStar hopt hvi dMean
  have hdrift := svogs_drift_bound_cc (α := 1) hn hδ hη hcc hG zStar zCurr zPrev uHat u hDbound
  have hvar_y := neg_two_inner_le_young (dFun - dMean) (uHat - zCurr) (c := 2 * η) (by positivity)
  have hu_zstar : η⁻¹ * ‖u - zStar‖ ^ 2 ≤
      η⁻¹ * ‖uHat - zStar‖ ^ 2 + η⁻¹ * ‖u - uHat‖ ^ 2 + (2 * D / η) * ‖u - uHat‖ := by
    have hexp : ‖u - zStar‖ ^ 2 =
        ‖uHat - zStar‖ ^ 2 + ‖u - uHat‖ ^ 2 + 2 * inner ℝ (u - uHat) (uHat - zStar) := by
      have heq : u - zStar = (uHat - zStar) + (u - uHat) := by abel
      have hna := norm_add_sq_real (uHat - zStar) (u - uHat)
      rw [← heq] at hna
      rw [hna, real_inner_comm (uHat - zStar) (u - uHat)]
      ring
    have hcs : inner ℝ (u - uHat) (uHat - zStar) ≤ D * ‖u - uHat‖ := by
      have h1 := le_trans (le_abs_self _) (abs_real_inner_le_norm (u - uHat) (uHat - zStar))
      have h2 := mul_le_mul_of_nonneg_left hDbound (norm_nonneg (u - uHat))
      linarith
    have hmul := mul_le_mul_of_nonneg_left
      (show ‖u - zStar‖ ^ 2 ≤
        ‖uHat - zStar‖ ^ 2 + ‖u - uHat‖ ^ 2 + 2 * D * ‖u - uHat‖ by linarith)
      (inv_nonneg.mpr hη.le)
    have hre : η⁻¹ * (2 * D * ‖u - uHat‖) = (2 * D / η) * ‖u - uHat‖ := by ring
    linarith
  have hsplit_z := split_eighth_uHat hη u uHat zCurr
  have hsplit_w := split_gamma_w hη hγ0 u uHat wCurr
  have hlhs :
      p * lyapunovAligned G η 0 γ p zStar u zCurr wCurr u +
        (1 - p) * lyapunovAligned G η 0 γ p zStar u zCurr wCurr wCurr =
      η⁻¹ * ‖u - zStar‖ ^ 2 +
      2 * inner ℝ (G zCurr - G u) (u - zStar) +
      (64 * η)⁻¹ * ‖u - zCurr‖ ^ 2 +
      (γ / (4 * η)) * ‖wCurr - u‖ ^ 2 +
      ((1 - p) * (γ / (p * η))) * ‖wCurr - zStar‖ ^ 2 := by
    simp only [lyapunovAligned_def, mul_zero, add_zero, zero_div]
    have h2p : (2 * γ) / (2 * p * η) = γ / (p * η) := by field_simp [hη.ne', hp0.ne']
    rw [h2p]
    have hc1 : p * ((1 - γ) / η + γ / (p * η)) + (1 - p) * ((1 - γ) / η) = η⁻¹ := by
      field_simp [hη.ne', hp0.ne']; ring
    linear_combination ‖u - zStar‖ ^ 2 * hc1
  have hw_coeff : (γ / η + (1 - p) * (γ / (p * η))) * ‖wCurr - zStar‖ ^ 2 =
      (γ / (p * η)) * ‖wCurr - zStar‖ ^ 2 := by
    field_simp [hη.ne', hp0.ne']; ring
  have hcomb_uhat : (-((1 - γ) / η) + (2 * η)⁻¹ + (4 * η)⁻¹) * ‖uHat - zCurr‖ ^ 2 ≤
      -(8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 := by
    have hcoeff : -((1 - γ) / η) + (2 * η)⁻¹ + (4 * η)⁻¹ ≤ -(8 * η)⁻¹ := by
      have hdiff : -(8 * η)⁻¹ - (-((1 - γ) / η) + (2 * η)⁻¹ + (4 * η)⁻¹) =
          (1 - 8 * γ) / (8 * η) := by field_simp [hη.ne']; ring
      have hnn : 0 ≤ (1 - 8 * γ) / (8 * η) := by
        have : 0 ≤ 1 - 8 * γ := by linarith
        positivity
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hcross_sign : -inner ℝ (G zCurr - G zPrev) (zCurr - zStar) =
      inner ℝ (G zPrev - G zCurr) (zCurr - zStar) := by
    rw [← inner_neg_left, neg_sub]
  dsimp only [G, dMean, dFun] at h3p hvar_y hlhs hcross_sign ⊢
  simp only [one_pow, mul_one] at hdrift
  rw [norm_sub_rev zCurr u, norm_sub_rev zCurr uHat, norm_sub_rev uHat u] at hdrift
  have h7 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add h3p hdrift) hvar_y) hu_zstar) hsplit_z) hsplit_w) herr_abs) hcomb_uhat
  rw [norm_sub_rev zCurr uHat]
  have hrw1 :
      p * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar u zCurr wCurr u +
        (1 - p) * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar u zCurr wCurr wCurr -
      (((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
        2 * inner ℝ (avgDiffOp hn F zPrev - avgDiffOp hn F zCurr) (zCurr - zStar) +
        4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
        2 * η * ‖svogsDelta hn F 1 zCurr zPrev wPrev S - svogsDeltaMean hn F 1 zCurr zPrev‖ ^ 2 +
        (γ / (p * η)) * ‖wCurr - zStar‖ ^ 2 -
        2 * inner ℝ (svogsDelta hn F 1 zCurr zPrev wPrev S - svogsDeltaMean hn F 1 zCurr zPrev)
          (zCurr - zStar) -
        (16 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 -
        (γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 + errAdd) =
      ((η⁻¹ * ‖uHat - zStar‖ ^ 2 +
        -2 * inner ℝ (svogsDeltaMean hn F 1 zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar)
          (uHat - zStar) +
        -2 * inner ℝ (svogsDelta hn F 1 zCurr zPrev wPrev S - svogsDeltaMean hn F 1 zCurr zPrev)
          (uHat - zCurr) +
        η⁻¹ * ‖u - zStar‖ ^ 2 + -(8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 +
        -(γ / η) * ‖wCurr - uHat‖ ^ 2 +
        ((2 * δ * D + 2 * D / η) * ‖u - uHat‖ +
          (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) * ‖u - uHat‖ ^ 2) +
        (-((1 - γ) / η) + (2 * η)⁻¹ + (4 * η)⁻¹) * ‖uHat - zCurr‖ ^ 2) -
        (((1 - γ) / η * ‖zCurr - zStar‖ ^ 2 + γ / η * ‖wCurr - zStar‖ ^ 2 -
          γ / η * ‖wCurr - uHat‖ ^ 2 - (1 - γ) / η * ‖uHat - zCurr‖ ^ 2 -
          2 * inner ℝ (svogsDelta hn F 1 zCurr zPrev wPrev S - svogsDeltaMean hn F 1 zCurr zPrev)
            (uHat - zCurr) -
          2 * inner ℝ (svogsDelta hn F 1 zCurr zPrev wPrev S - svogsDeltaMean hn F 1 zCurr zPrev)
            (zCurr - zStar) -
          2 * inner ℝ (svogsDeltaMean hn F 1 zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar)
            (uHat - zStar)) +
        (2 * δ * D * ‖u - uHat‖ + 128 * η * δ ^ 2 * ‖u - uHat‖ ^ 2 +
          (128 * η)⁻¹ * ‖u - zCurr‖ ^ 2 -
          2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (u - zStar) +
          (4 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 + 4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 -
          2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (zCurr - zStar)) +
        (2 * η * ‖svogsDelta hn F 1 zCurr zPrev wPrev S - svogsDeltaMean hn F 1 zCurr zPrev‖ ^ 2 +
          (2 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2) +
        (η⁻¹ * ‖uHat - zStar‖ ^ 2 + η⁻¹ * ‖u - uHat‖ ^ 2 + (2 * D / η) * ‖u - uHat‖) +
        (-(16 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 - (64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 -
          3 / (128 * η) * ‖u - zCurr‖ ^ 2 + 3 / (64 * η) * ‖u - uHat‖ ^ 2) +
        (-(γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 - γ / (4 * η) * ‖wCurr - u‖ ^ 2 +
          γ / (2 * η) * ‖u - uHat‖ ^ 2) +
        ((64 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 + errAdd) +
        -(8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2)) := by
    rw [hlhs, ← hcross_sign, ← hw_coeff]
    ring
  exact le_of_sub_nonpos (hrw1 ▸ sub_nonpos.mpr h7)

private lemma svogs_one_step_contraction_cc_gen
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η γ p D errAdd : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp0 : 0 < p)
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ 1)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ γ / (4 * η))
    (hcc : IsConvexConcave f (avgOp F))
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y)
    (uHat u : (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (uHat S) + uHat S -
        (((1 - γ) • zCurr + γ • wCurr) - η • svogsDelta hn F 1 zCurr zPrev wPrev S))
      (zStar - uHat S))
    (hvi : ∀ S, 0 ≤ inner ℝ (avgOp F zStar) (uHat S - zStar))
    (hDbound : ∀ S, ‖uHat S - zStar‖ ≤ D)
    (herr_abs : ∀ S,
      (2 * δ * D + 2 * D / η) * ‖u S - uHat S‖ +
        (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) * ‖u S - uHat S‖ ^ 2 ≤
        (64 * η)⁻¹ * ‖uHat S - zCurr‖ ^ 2 + errAdd) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
        p * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (u S) zCurr wCurr wCurr) ≤
      lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar zCurr zPrev wPrev wCurr -
      (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
      (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) + errAdd := by
  set G := avgDiffOp hn F
  set dMean := svogsDeltaMean hn F 1 zCurr zPrev
  set dFun : (Fin b → Fin n) → SaddleSpace X Y := svogsDelta hn F 1 zCurr zPrev wPrev
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hpt : ∀ S : Fin b → Fin n,
      p * lyapunovAligned G η 0 γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned G η 0 γ p zStar (u S) zCurr wCurr wCurr ≤
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
      2 * η * ‖dFun S - dMean‖ ^ 2 +
      (γ / (p * η)) * ‖wCurr - zStar‖ ^ 2 -
      2 * inner ℝ (dFun S - dMean) (zCurr - zStar) -
      (16 * η)⁻¹ * ‖zCurr - uHat S‖ ^ 2 -
      (γ / (2 * η)) * ‖wCurr - uHat S‖ ^ 2 + errAdd := fun S ↦
    svogs_cc_pointwise_step hn hδ hη hγ0 hγ8 hp0 hcc hG zStar zCurr zPrev wPrev wCurr
      (uHat S) (u S) S (hopt S) (hvi S) (hDbound S) (herr_abs S)
  have hnb_nn : (0 : ℝ) ≤ ((n : ℝ) ^ b)⁻¹ := by positivity
  have hnb_ne : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b hnR.ne'
  have hmean_zero := uniformBatchExp_inner_svogsDelta_sub_eq_zero hn hb F 1 zCurr zPrev wPrev
    (zCurr - zStar)
  have hvar := uniformBatchExp_svogsDelta_var_le hn hb hsim 1 zCurr zPrev wPrev
  simp only [one_pow, mul_one] at hvar
  have havg_ineq :
      uniformBatchExp (fun S : Fin b → Fin n ↦
        p * lyapunovAligned G η 0 γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned G η 0 γ p zStar (u S) zCurr wCurr wCurr) ≤
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
      2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) +
      (γ / (p * η)) * ‖wCurr - zStar‖ ^ 2 -
      2 * uniformBatchExp (fun S : Fin b → Fin n ↦ inner ℝ (dFun S - dMean) (zCurr - zStar)) -
      (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
      (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) + errAdd := by
    simp only [uniformBatchExp_def, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun S _ ↦ hpt S)
      hnb_nn
    have hconst_avg : ∀ c : ℝ, ((n : ℝ) ^ b)⁻¹ * ∑ _S : Fin b → Fin n, c = c := by
      intro c
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hnb_ne]
    have hsimp_rhs :
        ((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
          (((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
           2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
           4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
           2 * η * ‖dFun S - dMean‖ ^ 2 +
           (γ / (p * η)) * ‖wCurr - zStar‖ ^ 2 -
           2 * inner ℝ (dFun S - dMean) (zCurr - zStar) -
           (16 * η)⁻¹ * ‖zCurr - uHat S‖ ^ 2 -
           (γ / (2 * η)) * ‖wCurr - uHat S‖ ^ 2 + errAdd) =
        ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
        2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
        4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 +
        2 * η * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖dFun S - dMean‖ ^ 2) +
        (γ / (p * η)) * ‖wCurr - zStar‖ ^ 2 -
        2 * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, inner ℝ (dFun S - dMean) (zCurr - zStar)) -
        (16 * η)⁻¹ * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖zCurr - uHat S‖ ^ 2) -
        (γ / (2 * η)) * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖wCurr - uHat S‖ ^ 2) + errAdd := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [mul_add, mul_sub, mul_sub, mul_sub, mul_add, mul_add, mul_add, mul_add]
      rw [hconst_avg, hconst_avg, hconst_avg, hconst_avg, hconst_avg]
      simp only [← Finset.mul_sum]; ring
    exact le_trans hmul hsimp_rhs.le
  change uniformBatchExp (fun S : Fin b → Fin n ↦ inner ℝ (dFun S - dMean) (zCurr - zStar)) = 0
    at hmean_zero
  change uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) ≤ _ at hvar
  rw [hmean_zero, mul_zero, sub_zero] at havg_ineq
  have hvar_mul : 2 * η * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) ≤
      (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
      (4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 2 * η)
    rw [norm_sub_rev zCurr wPrev] at h1
    have hre : 2 * η * ((2 * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
        (2 * δ ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2) =
        (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 +
        (4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by ring
    exact hre ▸ h1
  have hprev_coeff : (4 * η * δ ^ 2 + 4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 ≤
      (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcomb : 4 * η * δ ^ 2 + 4 * η * δ ^ 2 / (b : ℝ) =
        (64 * η)⁻¹ * (256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ)) := by
      field_simp [hη.ne', hbR.ne']; ring
    rw [hcomb]
    exact le_trans (mul_le_mul_of_nonneg_left hcond1 (by positivity)) (by simp)
  have hwprev_coeff : (4 * η * δ ^ 2 / (b : ℝ)) * ‖wPrev - zCurr‖ ^ 2 ≤
      (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcond2 (sq_nonneg _)
  rw [lyapunovAligned_def]
  simp only [zero_div, mul_zero, add_zero]
  have h2p : (2 * γ) / (2 * p * η) = γ / (p * η) := by field_simp [hη.ne', hp0.ne']
  rw [h2p]
  have hcomb3 := add_le_add (add_le_add (add_le_add havg_ineq hvar_mul) hprev_coeff) hwprev_coeff
  have hlin :
      (4 * η * δ ^ 2 + 4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 =
      4 * η * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 + (4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by
    ring
  linarith only [hcomb3, hlin]

/-- **Lemma 1**, Convex-Concave ($\mu = 0$) one-step conditional
contraction for Algorithm 1 on a domain of diameter $D$. -/
theorem svogs_one_step_contraction_cc
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η γ p D : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (hp0 : 0 < p) (hD0 : 0 ≤ D)
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ 1)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ γ / (4 * η))
    (hcc : IsConvexConcave f (avgOp F))
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y)
    (uHat u : (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (uHat S) + uHat S -
        (((1 - γ) • zCurr + γ • wCurr) - η • svogsDelta hn F 1 zCurr zPrev wPrev S))
      (zStar - uHat S))
    (hvi : ∀ S, 0 ≤ inner ℝ (avgOp F zStar) (uHat S - zStar))
    (hDbound : ∀ S, ‖uHat S - zStar‖ ≤ D)
    (herr : ∀ S, ‖u S - uHat S‖ ≤
      (ccErrorConst η δ γ D)⁻¹ * min ‖uHat S - zCurr‖ (‖uHat S - zCurr‖ ^ 2)) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
        p * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (u S) zCurr wCurr wCurr) ≤
      lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar zCurr zPrev wPrev wCurr -
      (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
      (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) := by
  simpa only [add_zero] using svogs_one_step_contraction_cc_gen hn hb hδ hη hγ0 hγ8 hp0 hcond1
    hcond2 hcc hsim hG zStar zCurr zPrev wPrev wCurr uHat u hopt hvi hDbound
    (fun S ↦ ccErrorConst_abs_bound hδ hη hγ0 hD0 (herr S))

/-- **Unified Lemma 1** — one-step conditional Lyapunov contraction
covering both the convex-concave ($\mu = 0$) and strongly-convex-strongly-concave ($\mu > 0$)
regimes under $0 \le \mu$ and $0 < \delta$. -/
theorem svogs_one_step_contraction
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η μ γ p D α : ℝ}
    (hμ : 0 ≤ μ) (hδ : 0 < δ) (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (hp0 : 0 < p) (hD0 : 0 ≤ D)
    (hημ : η * μ ≤ 1)
    (hα_def : α = max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ)))
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ α)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ α * γ / (4 * η))
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y)
    (uHat u : (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (uHat S) + uHat S -
        (((1 - γ) • zCurr + γ • wCurr) - η • svogsDelta hn F α zCurr zPrev wPrev S))
      (zStar - uHat S))
    (hvi : ∀ S, 0 ≤ inner ℝ (avgOp F zStar) (uHat S - zStar))
    (hDbound : ∀ S, ‖uHat S - zStar‖ ≤ D)
    (herr : ∀ S, ‖u S - uHat S‖ ≤
      (if μ = 0 then ccErrorConst η δ γ D else scscErrorConst η μ δ γ)⁻¹ *
        min ‖uHat S - zCurr‖ (‖uHat S - zCurr‖ ^ 2)) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
        p * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (u S) zCurr wCurr (u S) +
        (1 - p) * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (u S) zCurr wCurr wCurr) ≤
      α * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar zCurr zPrev wPrev wCurr -
      (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖zCurr - uHat S‖ ^ 2) -
      (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖wCurr - uHat S‖ ^ 2) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hα1 : α = 1 := by simp [hα_def]
    subst hα1
    simp only [one_pow, mul_one, one_mul, ↓reduceIte] at hcond1 hcond2 hopt herr ⊢
    exact svogs_one_step_contraction_cc hn hb hδ hη hγ0 hγ8 hp0 hD0 hcond1 hcond2
      (hsc.isConvexConcave le_rfl) hsim hG zStar zCurr zPrev wPrev wCurr uHat u hopt hvi
      hDbound herr
  · have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have hscsc_ge1 : 1 ≤ scscErrorConst η μ δ γ := by
      rw [scscErrorConst_def]
      have h1 : 64 * η * η⁻¹ = 64 := by field_simp [hη.ne']
      have h2 : 0 ≤ 64 * η * (2 * δ ^ 2 / μ + 128 * η * δ ^ 2 + 4 / (η ^ 2 * μ) + 5 * μ +
          3 / (64 * η) + γ / (2 * η)) := by positivity
      linarith
    have hc_pos : 0 < scscErrorConst η μ δ γ := scscErrorConst_pos hη hμ_pos hδ hγ0
    have herr_sq : ∀ S, ‖u S - uHat S‖ ^ 2 ≤
        (scscErrorConst η μ δ γ)⁻¹ * ‖uHat S - zCurr‖ ^ 2 := by
      intro S
      have hS := herr S
      simp only [hμ_ne, ↓reduceIte] at hS
      have hlin : ‖u S - uHat S‖ ≤ (scscErrorConst η μ δ γ)⁻¹ * ‖uHat S - zCurr‖ :=
        le_trans hS (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hc_pos.le))
      have hinv_le : ((scscErrorConst η μ δ γ)⁻¹) ^ 2 ≤ (scscErrorConst η μ δ γ)⁻¹ := by
        have hle1 : (scscErrorConst η μ δ γ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hscsc_ge1
        nlinarith [inv_nonneg.mpr hc_pos.le]
      calc ‖u S - uHat S‖ ^ 2
          ≤ ((scscErrorConst η μ δ γ)⁻¹ * ‖uHat S - zCurr‖) ^ 2 := by
            nlinarith [norm_nonneg (u S - uHat S),
              show 0 ≤ (scscErrorConst η μ δ γ)⁻¹ * ‖uHat S - zCurr‖ by positivity]
        _ = ((scscErrorConst η μ δ γ)⁻¹) ^ 2 * ‖uHat S - zCurr‖ ^ 2 := mul_pow _ _ _
        _ ≤ (scscErrorConst η μ δ γ)⁻¹ * ‖uHat S - zCurr‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    exact svogs_one_step_contraction_scsc hn hb hδ hη hμ_pos hγ0 hγ8 hp0 hημ hα_def hcond1
      hcond2 hsc hsim hG zStar zCurr zPrev wPrev wCurr uHat u hopt hvi herr_sq

end OneStepContraction

/-! ### Multi-Step Contractions and Theorem 2 (`thm:convergenceSVOGSscsc`) -/

section MultiStepAndTheorem2

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Multi-step SCSC Lyapunov Contraction (Lemma `\label{lem:convergenceLya}` iterated $K$
times)**: $\mathbb{E}[\widetilde{\Phi}^K] \le \alpha^K \widetilde{\Phi}^0$. -/
theorem svogs_multi_step_contraction_scsc
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η μ γ p α : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hμ : 0 < μ) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hημ : η * μ ≤ 1)
    (hα_def : α = max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ)))
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ α)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ α * γ / (4 * η))
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ st S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
      (zStar - exactSol st S))
    (hvi : ∀ st S, 0 ≤ inner ℝ (avgOp F zStar) (exactSol st S - zStar))
    (herr : ∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤
      (scscErrorConst η μ δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2)
    (K : ℕ) :
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
      stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
        (svogsTraj z₀ solver ω K le_rfl)) ≤
      α ^ K * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀) := by
  have hα_nn : 0 ≤ α := by
    rw [hα_def]
    exact le_trans (by linarith : 0 ≤ 1 - η * μ / 6) (le_max_left _ _)
  induction K with
  | zero =>
    rw [pow_zero, one_mul, svogsExp_def]
    have huniq : ∀ ω : SVOGSOutcome n b 0, svogsOutcomeProb p ω = 1 := fun ω ↦ by
      simp [svogsOutcomeProb_def]
    simp only [huniq, one_mul, svogsTraj_zero, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (SVOGSOutcome n b 0) = 1 := Fintype.card_unique
    rw [hcard, one_nsmul]
  | succ m ih =>
    rw [svogsExp_succ]
    have hstep_le : ∀ ω : SVOGSOutcome n b m,
        uniformBatchExp (fun S : Fin b → Fin n ↦
          p * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                (svogsTraj z₀ solver (Fin.snoc ω (S, true)) (m + 1) le_rfl) +
          (1 - p) * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                (svogsTraj z₀ solver (Fin.snoc ω (S, false)) (m + 1) le_rfl)) ≤
        α * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
              (svogsTraj z₀ solver ω m le_rfl) := by
      intro ω
      set st := svogsTraj z₀ solver ω m le_rfl
      simp_rw [svogsTraj_snoc_last]
      have h1 := svogs_one_step_contraction_scsc hn hb hδ hη hμ hγ0 hγ8 hp0 hημ hα_def
        hcond1 hcond2 hsc hsim hG zStar st.zCurr st.zPrev st.wPrev st.wCurr
        (exactSol st) (solver st) (hopt st) (hvi st) (herr st)
      have hnn1 : 0 ≤ (16 * η)⁻¹ *
          uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.zCurr - exactSol st S‖ ^ 2) := by
        have : 0 ≤ uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.zCurr - exactSol st S‖ ^ 2) := by
          rw [uniformBatchExp_def, smul_eq_mul]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        positivity
      have hnn2 : 0 ≤ (γ / (2 * η)) *
          uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.wCurr - exactSol st S‖ ^ 2) := by
        have : 0 ≤ uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.wCurr - exactSol st S‖ ^ 2) := by
          rw [uniformBatchExp_def, smul_eq_mul]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        positivity
      have heq_step : ∀ S,
          p * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (st.step solver S true) +
          (1 - p) * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (st.step solver S false) =
          p * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (solver st S) st.zCurr st.wCurr
                (solver st S) +
          (1 - p) * lyapunovAligned (avgDiffOp hn F) η μ γ p zStar (solver st S) st.zCurr st.wCurr
                st.wCurr := fun S ↦ rfl
      rw [funext heq_step]
      have hst_def : stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar st =
          lyapunovAligned (avgDiffOp hn F) η μ γ p zStar st.zCurr st.zPrev st.wPrev st.wCurr :=
        rfl
      rw [hst_def]
      linarith
    calc svogsExp p (fun ω : SVOGSOutcome n b m ↦
            uniformBatchExp (fun S : Fin b → Fin n ↦
              p * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                    (svogsTraj z₀ solver (Fin.snoc ω (S, true)) (m + 1) le_rfl) +
              (1 - p) * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                    (svogsTraj z₀ solver (Fin.snoc ω (S, false)) (m + 1) le_rfl)))
        ≤ svogsExp p (fun ω : SVOGSOutcome n b m ↦
            α * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                  (svogsTraj z₀ solver ω m le_rfl)) := by
          rw [svogsExp_def, svogsExp_def]
          exact Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hstep_le ω) (svogsOutcomeProb_nonneg hp0.le hp1 ω)
      _ = α * svogsExp p (fun ω : SVOGSOutcome n b m ↦
            stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                  (svogsTraj z₀ solver ω m le_rfl)) := by
          rw [svogsExp_def, svogsExp_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ by ring
      _ ≤ α * (α ^ m * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                (SVOGSState.init z₀)) :=
          mul_le_mul_of_nonneg_left ih hα_nn
      _ = α ^ (m + 1) * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
                (SVOGSState.init z₀) := by rw [pow_succ']; ring

private lemma svogs_cc_energy_sum_gen
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η γ p D errAdd : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹)
    (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ 1)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ γ / (4 * η))
    (hcc : IsConvexConcave f (avgOp F))
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ st S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
      (zStar - exactSol st S))
    (hvi : ∀ st S, 0 ≤ inner ℝ (avgOp F zStar) (exactSol st S - zStar))
    (hDbound : ∀ st S, ‖exactSol st S - zStar‖ ≤ D)
    (herr_abs : ∀ st S,
      (2 * δ * D + 2 * D / η) * ‖solver st S - exactSol st S‖ +
        (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) *
          ‖solver st S - exactSol st S‖ ^ 2 ≤
        (64 * η)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2 + errAdd)
    (K : ℕ) :
    ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let S := (ω k).1
      (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
      (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2) ≤
      (1 - γ + γ / p) * ‖z₀ - zStar‖ ^ 2 + (K : ℝ) * (η * errAdd) := by
  suffices htele : ∀ K : ℕ,
      η * svogsExp p (fun ω : SVOGSOutcome n b K ↦
        stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar
          (svogsTraj z₀ solver ω K le_rfl)) +
      ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        let st := svogsTraj z₀ solver ω k.val k.isLt.le
        let S := (ω k).1
        (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
        (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2) ≤
      η * stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (SVOGSState.init z₀) +
        (K : ℝ) * (η * errAdd) by
    have hK := htele K
    have hΦK_nn : 0 ≤ svogsExp p (fun ω : SVOGSOutcome n b K ↦
        stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar
          (svogsTraj z₀ solver ω K le_rfl)) := by
      rw [svogsExp_def]
      refine Finset.sum_nonneg fun ω _ ↦ mul_nonneg (svogsOutcomeProb_nonneg hp0.le hp1 ω) ?_
      exact lyapunovAligned_nonneg hδ hη hηδ le_rfl hγ0 hγ8 hp0 hG zStar _ _ _ _
    have hinit : η * stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (SVOGSState.init z₀) =
        (1 - γ + γ / p) * ‖z₀ - zStar‖ ^ 2 := by
      rw [stateLyapunovAligned_init]; field_simp [hη.ne', hp0.ne']; ring
    rw [hinit] at hK; nlinarith
  intro m
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, zero_mul]
    rw [svogsExp_def]
    have huniq : ∀ ω : SVOGSOutcome n b 0, svogsOutcomeProb p ω = 1 := fun ω ↦ by
      simp [svogsOutcomeProb_def]
    simp only [huniq, one_mul, svogsTraj_zero, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (SVOGSOutcome n b 0) = 1 := Fintype.card_unique
    rw [hcard, one_nsmul]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprefix_sum : ∀ k : Fin m,
        svogsExp p (fun ω : SVOGSOutcome n b (m + 1) ↦
          let st := svogsTraj z₀ solver ω (k.castSucc).val (k.castSucc).isLt.le
          let S := (ω k.castSucc).1
          (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
          (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2) =
        svogsExp p (fun ω : SVOGSOutcome n b m ↦
          let st := svogsTraj z₀ solver ω k.val k.isLt.le
          let S := (ω k).1
          (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
          (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2) := by
      intro k; rw [svogsExp_succ]
      have hnb : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b (Nat.cast_pos.mpr hn).ne'
      refine congrArg (svogsExp p) (funext fun ω ↦ ?_)
      let φ : SVOGSOutcome n b (m + 1) → ℝ := fun ω' ↦
        (1 / 16 : ℝ) * ‖(svogsTraj z₀ solver ω' k.castSucc.val k.castSucc.isLt.le).zCurr -
          exactSol (svogsTraj z₀ solver ω' k.castSucc.val k.castSucc.isLt.le)
            (ω' k.castSucc).1‖ ^ 2 +
        (γ / 2) * ‖(svogsTraj z₀ solver ω' k.castSucc.val k.castSucc.isLt.le).wCurr -
          exactSol (svogsTraj z₀ solver ω' k.castSucc.val k.castSucc.isLt.le)
            (ω' k.castSucc).1‖ ^ 2
      set val := (1 / 16 : ℝ) * ‖(svogsTraj z₀ solver ω k.val k.isLt.le).zCurr -
          exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2 +
        (γ / 2) * ‖(svogsTraj z₀ solver ω k.val k.isLt.le).wCurr -
          exactSol (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1‖ ^ 2
      have hpt_eq : ∀ (S : Fin b → Fin n) (upd : Bool), φ (Fin.snoc ω (S, upd)) = val := by
        intro S upd
        simp only [φ, val, Fin.val_castSucc,
          svogsTraj_snoc_prefix z₀ solver ω S upd k.val k.isLt.le, Fin.snoc_castSucc]
      change uniformBatchExp (fun S : Fin b → Fin n ↦
          p * φ (Fin.snoc ω (S, true)) + (1 - p) * φ (Fin.snoc ω (S, false))) = val
      simp_rw [hpt_eq]
      have hcomb : ∀ _S : Fin b → Fin n, p * val + (1 - p) * val = val := fun _ ↦ by ring
      rw [uniformBatchExp_def, smul_eq_mul, funext hcomb, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        inv_mul_cancel_left₀ hnb]
    simp_rw [hprefix_sum]
    have hprob1 : ∑ ω : SVOGSOutcome n b m, svogsOutcomeProb p ω = 1 := by
      have h := svogsExp_const_one (n := n) (b := b) (K := m) hn p
      simpa only [svogsExp_def, mul_one] using h
    let ψ : SVOGSOutcome n b (m + 1) → ℝ := fun ω' ↦
      (1 / 16 : ℝ) * ‖(svogsTraj z₀ solver ω' m (Nat.le_succ m)).zCurr -
        exactSol (svogsTraj z₀ solver ω' m (Nat.le_succ m)) (ω' (Fin.last m)).1‖ ^ 2 +
      (γ / 2) * ‖(svogsTraj z₀ solver ω' m (Nat.le_succ m)).wCurr -
        exactSol (svogsTraj z₀ solver ω' m (Nat.le_succ m)) (ω' (Fin.last m)).1‖ ^ 2
    have hlast_step :
        η * svogsExp p (fun ω : SVOGSOutcome n b (m + 1) ↦
          stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar
            (svogsTraj z₀ solver ω (m + 1) le_rfl)) +
        svogsExp p ψ ≤
        η * svogsExp p (fun ω : SVOGSOutcome n b m ↦
          stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar
            (svogsTraj z₀ solver ω m le_rfl)) + η * errAdd := by
      rw [svogsExp_succ, svogsExp_succ]
      have hconst_add : η * errAdd =
          ∑ ω : SVOGSOutcome n b m, svogsOutcomeProb p ω * (η * errAdd) := by
        rw [← Finset.sum_mul, hprob1, one_mul]
      rw [hconst_add]
      simp only [svogsExp_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hprob_nn := svogsOutcomeProb_nonneg hp0.le hp1 ω
      set st := svogsTraj z₀ solver ω m le_rfl
      have hone := svogs_one_step_contraction_cc_gen hn hb hδ hη hγ0 hγ8 hp0
        hcond1 hcond2 hcc hsim hG zStar st.zCurr st.zPrev st.wPrev st.wCurr
        (exactSol st) (solver st) (hopt st) (hvi st) (hDbound st) (herr_abs st)
      have hmul_η := mul_le_mul_of_nonneg_left hone hη.le
      have h1_eq : uniformBatchExp (fun S : Fin b → Fin n ↦
            p * stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar
                  (svogsTraj z₀ solver (Fin.snoc ω (S, true)) (m + 1) le_rfl) +
            (1 - p) * stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar
                  (svogsTraj z₀ solver (Fin.snoc ω (S, false)) (m + 1) le_rfl)) =
          uniformBatchExp (fun S : Fin b → Fin n ↦
            p * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (solver st S) st.zCurr st.wCurr
                  (solver st S) +
            (1 - p) * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (solver st S) st.zCurr
                  st.wCurr st.wCurr) := by
        congr 1; ext S; rw [svogsTraj_snoc_last, svogsTraj_snoc_last]
        simp [stateLyapunovAligned_def, SVOGSState.step_zCurr,
          SVOGSState.step_zPrev, SVOGSState.step_wPrev, SVOGSState.step_wCurr, st]
      have h2_eq : uniformBatchExp (fun S : Fin b → Fin n ↦
            p * ψ (Fin.snoc ω (S, true)) + (1 - p) * ψ (Fin.snoc ω (S, false))) =
          (1 / 16 : ℝ) * uniformBatchExp (fun S : Fin b → Fin n ↦
              ‖st.zCurr - exactSol st S‖ ^ 2) +
          (γ / 2) * uniformBatchExp (fun S : Fin b → Fin n ↦
              ‖st.wCurr - exactSol st S‖ ^ 2) := by
        simp only [uniformBatchExp_def, smul_eq_mul]
        have hpt_s : ∀ S : Fin b → Fin n,
            p * ψ (Fin.snoc ω (S, true)) + (1 - p) * ψ (Fin.snoc ω (S, false)) =
            (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
            (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2 := fun S ↦ by
          simp only [ψ, svogsTraj_snoc_prefix z₀ solver ω S true m le_rfl,
            svogsTraj_snoc_prefix z₀ solver ω S false m le_rfl, Fin.snoc_last, st]; ring
        simp_rw [hpt_s, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [h1_eq, h2_eq]
      have hrhs : η * (lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar
            st.zCurr st.zPrev st.wPrev st.wCurr -
          (16 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.zCurr - exactSol st S‖ ^ 2) -
          (γ / (2 * η)) * uniformBatchExp (fun S : Fin b → Fin n ↦
            ‖st.wCurr - exactSol st S‖ ^ 2) + errAdd) =
          η * stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar st + η * errAdd -
          ((1 / 16 : ℝ) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.zCurr - exactSol st S‖ ^ 2) +
           (γ / 2) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.wCurr - exactSol st S‖ ^ 2)) := by
        simp only [stateLyapunovAligned_def]; field_simp [hη.ne']; ring
      rw [hrhs] at hmul_η
      have hmul_p := mul_le_mul_of_nonneg_left (show
          η * uniformBatchExp (fun S : Fin b → Fin n ↦
            p * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (solver st S) st.zCurr st.wCurr
                  (solver st S) +
            (1 - p) * lyapunovAligned (avgDiffOp hn F) η 0 γ p zStar (solver st S) st.zCurr
                  st.wCurr st.wCurr) +
          ((1 / 16 : ℝ) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.zCurr - exactSol st S‖ ^ 2) +
           (γ / 2) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖st.wCurr - exactSol st S‖ ^ 2)) ≤
          η * stateLyapunovAligned (avgDiffOp hn F) η 0 γ p zStar st + η * errAdd by linarith)
        hprob_nn
      linarith
    push_cast; linarith

/-- **Telescoped Convex-Concave Dissipation Bound (equation `\label{eq:99-bound2}`)**: summing
`svogs_one_step_contraction_cc` over $k = 0, \dots, K - 1$ and using $\widetilde{\Phi}^K \ge 0$. -/
theorem svogs_cc_energy_sum
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η γ p D : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹)
    (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp0 : 0 < p) (hp1 : p ≤ 1) (hD0 : 0 ≤ D)
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ 1)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ γ / (4 * η))
    (hcc : IsConvexConcave f (avgOp F))
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ st S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
      (zStar - exactSol st S))
    (hvi : ∀ st S, 0 ≤ inner ℝ (avgOp F zStar) (exactSol st S - zStar))
    (hDbound : ∀ st S, ‖exactSol st S - zStar‖ ≤ D)
    (herr : ∀ st S, ‖solver st S - exactSol st S‖ ≤
      (ccErrorConst η δ γ D)⁻¹ * min ‖exactSol st S - st.zCurr‖ (‖exactSol st S - st.zCurr‖ ^ 2))
    (K : ℕ) :
    ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let S := (ω k).1
      (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
      (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2) ≤
      (1 - γ + γ / p) * ‖z₀ - zStar‖ ^ 2 := by
  simpa only [mul_zero, add_zero] using svogs_cc_energy_sum_gen hn hb hδ hη hηδ hγ0 hγ8 hp0 hp1
    hcond1 hcond2 hcc hsim hG zStar z₀ exactSol solver hopt hvi hDbound
    (fun st S ↦ ccErrorConst_abs_bound hδ hη hγ0 hD0 (herr st S)) K

/-- **Telescoped Convex-Concave Dissipation Bound under Uniform Absolute Subproblem Error**:
when $\|u^k - \hat{u}^k\|^2 \le \zeta$ uniformly (e.g. from a fixed number of Extragradient steps),
the summed dissipation incurs only an explicit additive error
$K \eta \bigl((2\delta D + 2 D/\eta)\sqrt{\zeta} + (128\eta\delta^2 + \eta^{-1} + 3/(64\eta) +
\gamma/(2\eta))\zeta\bigr)$. -/
theorem svogs_cc_energy_sum_abs
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {δ η γ p D ζ : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹)
    (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp0 : 0 < p) (hp1 : p ≤ 1) (hD0 : 0 ≤ D)
    (hcond1 : 256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ 1)
    (hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ γ / (4 * η))
    (hcc : IsConvexConcave f (avgOp F))
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (hopt : ∀ st S, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
      (zStar - exactSol st S))
    (hvi : ∀ st S, 0 ≤ inner ℝ (avgOp F zStar) (exactSol st S - zStar))
    (hDbound : ∀ st S, ‖exactSol st S - zStar‖ ≤ D)
    (herr : ∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤ ζ) (K : ℕ) :
    ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      let st := svogsTraj z₀ solver ω k.val k.isLt.le
      let S := (ω k).1
      (1 / 16 : ℝ) * ‖st.zCurr - exactSol st S‖ ^ 2 +
      (γ / 2) * ‖st.wCurr - exactSol st S‖ ^ 2) ≤
      (1 - γ + γ / p) * ‖z₀ - zStar‖ ^ 2 +
        (K : ℝ) * (η * ((2 * δ * D + 2 * D / η) * Real.sqrt ζ +
          (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) * ζ)) := by
  refine svogs_cc_energy_sum_gen hn hb hδ hη hηδ hγ0 hγ8 hp0 hp1 hcond1 hcond2 hcc hsim hG
    zStar z₀ exactSol solver hopt hvi hDbound (fun st S ↦ ?_) K
  have h1 : ‖solver st S - exactSol st S‖ ≤ Real.sqrt ζ := by
    have hs := Real.sqrt_le_sqrt (herr st S)
    rwa [Real.sqrt_sq (norm_nonneg _)] at hs
  have hB1 : 0 ≤ 2 * δ * D + 2 * D / η := by positivity
  have hB2 : 0 ≤ 128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η) := by positivity
  have hnn : 0 ≤ (64 * η)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 hB1, mul_le_mul_of_nonneg_left (herr st S) hB2]

/-- Parameter validity for Theorem 2. -/
theorem svogs_scsc_params_valid {n : ℕ} (hn : 0 < n) {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) :
    let m : ℝ := min (Real.sqrt n) (δ / μ)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    0 < b ∧ 0 < γ ∧ γ ≤ 1 / 8 ∧ 0 < p ∧ p ≤ 1 ∧ 0 < η ∧ η ≤ (32 * δ)⁻¹ ∧ η * μ ≤ 1 ∧
      7 / 8 ≤ α ∧ α ≤ 1 ∧
      256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ α ∧
      4 * η * δ ^ 2 / (b : ℝ) ≤ α * γ / (4 * η) := by
  intro m b γ p η α
  have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hm_ge1 : 1 ≤ m := by
    refine le_min ?_ ?_
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt h1
    · rw [one_le_div hμ]; exact hμδ
  have hb_ge_m : m ≤ (b : ℝ) := Nat.le_ceil m
  have hb_ge1 : (1 : ℝ) ≤ b := le_trans hm_ge1 hb_ge_m
  have hb_pos : 0 < b := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hb_ge1)
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  have hγ8 : γ ≤ 1 / 8 := by
    rw [one_div]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 8) (by linarith)
  have hp1 : p ≤ 1 := le_trans hγ8 (by norm_num)
  have hη_pos : 0 < η := lt_min (div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity))
    (by positivity)
  have hη32 : η ≤ (32 * δ)⁻¹ := min_le_right _ _
  have hηδ : η * δ ≤ 1 / 32 := by
    have h32 : (0 : ℝ) < 32 * δ := by positivity
    have h1 := mul_le_mul_of_nonneg_right hη32 h32.le
    rw [inv_mul_cancel₀ h32.ne'] at h1
    linarith
  have hημ : η * μ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hμδ hη_pos.le]
  have hα_ge : 7 / 8 ≤ α := by
    have h1 : 7 / 8 ≤ 1 - η * μ / 6 := by
      linarith [mul_le_mul_of_nonneg_left hμδ hη_pos.le]
    exact le_trans h1 (le_max_left _ _)
  have hα_le : α ≤ 1 := max_le (by linarith [show 0 ≤ η * μ / 6 by positivity])
    (by linarith [show 0 ≤ p * η * μ / (2 * γ + η * μ) by positivity])
  have hcond1 : 256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ α := by
    have hfrac : ((b : ℝ) + 1) / (b : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < b)]; linarith
    have hηδ2 : (η * δ) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      have : 0 ≤ η * δ := by positivity
      nlinarith
    have h256 : 256 * η ^ 2 * δ ^ 2 * α ^ 2 * ((b : ℝ) + 1) / (b : ℝ) =
        (256 * (η * δ) ^ 2) * (((b : ℝ) + 1) / (b : ℝ)) * α ^ 2 := by ring
    rw [h256]
    have hprod : (256 * (η * δ) ^ 2) * (((b : ℝ) + 1) / (b : ℝ)) ≤ 1 / 2 := by
      nlinarith [show 0 ≤ 256 * (η * δ) ^ 2 by positivity]
    nlinarith
  have hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ α * γ / (4 * η) := by
    have hη_le : η ≤ Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ) := min_le_left _ _
    have h4δη : 4 * δ * η ≤ Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) := by
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * δ), mul_comm] at hη_le
    have hsq : (4 * δ * η) ^ 2 ≤ (7 / 8 : ℝ) * γ * (b : ℝ) := by
      calc (4 * δ * η) ^ 2 ≤ Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) ^ 2 := by
            nlinarith [show 0 ≤ 4 * δ * η by positivity]
        _ = (7 / 8 : ℝ) * γ * (b : ℝ) := Real.sq_sqrt (by positivity)
    have hsq2 : 16 * η ^ 2 * δ ^ 2 ≤ α * γ * (b : ℝ) := by
      nlinarith [show 0 ≤ γ * (b : ℝ) by positivity]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < b) (by positivity : (0 : ℝ) < 4 * η)]
    nlinarith
  exact ⟨hb_pos, hγ_pos, hγ8, hγ_pos, hp1, hη_pos, hη32, hημ, hα_ge, hα_le, hcond1, hcond2⟩

/-- **Theorem 2** — linear convergence of $\widetilde{\Phi}^K$
and $\mathbb{E}[\|z^K - z^*\|^2]$ in the strongly-convex-strongly-concave setting. -/
theorem svogs_convergence_scsc
    {n : ℕ} (hn : 0 < n)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {f : SaddleSpace X Y → ℝ}
    {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ)
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (K : ℕ) :
    let m : ℝ := min (Real.sqrt n) (δ / μ)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, 0 ≤ inner ℝ
        (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr + γ • st.wCurr) -
            η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        (zStar - exactSol st S)) →
      (∀ st S, 0 ≤ inner ℝ (avgOp F zStar) (exactSol st S - zStar)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤
        (scscErrorConst η μ δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
          (svogsTraj z₀ solver ω K le_rfl)) ≤
        α ^ K * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀) ∧
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤
        2 * η * α ^ K * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
          (SVOGSState.init z₀) := by
  intro m b γ p η α exactSol solver hopt hvi herr
  have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  obtain ⟨hb_pos, hγ_pos, hγ8, hp0, hp1, hη_pos, hη32, hημ, _, _, hcond1, hcond2⟩ :=
    svogs_scsc_params_valid hn hμ hμδ
  have hlya := svogs_multi_step_contraction_scsc hn hb_pos hδ hη_pos hμ hγ_pos.le hγ8
    hp0 hp1 hημ rfl hcond1 hcond2 hsc hsim hG zStar z₀ exactSol solver hopt hvi herr K
  refine ⟨hlya, ?_⟩
  have hdist_le : (2 * η)⁻¹ * svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar
          (svogsTraj z₀ solver ω K le_rfl)) := by
    rw [svogsExp_def, svogsExp_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hlb := half_inv_eta_norm_sq_le_lyapunovAligned hδ hη_pos hη32 hμ.le hγ_pos.le hγ8 hp0 hG
      zStar (svogsTraj z₀ solver ω K le_rfl).zCurr (svogsTraj z₀ solver ω K le_rfl).zPrev
      (svogsTraj z₀ solver ω K le_rfl).wPrev (svogsTraj z₀ solver ω K le_rfl).wCurr
    have hmul := mul_le_mul_of_nonneg_left hlb (svogsOutcomeProb_nonneg hp0.le hp1 ω)
    have heq : (2 * η)⁻¹ * (svogsOutcomeProb p ω *
        ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) =
        svogsOutcomeProb p ω * ((2 * η)⁻¹ *
        ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) := by ring
    rw [heq]
    exact hmul
  have h2η_pos : 0 < 2 * η := by positivity
  have hmul := mul_le_mul_of_nonneg_left (le_trans hdist_le hlya) h2η_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ h2η_pos.ne', one_mul] at hmul
  linarith

end MultiStepAndTheorem2

end Papers.arxiv_2405_16126
