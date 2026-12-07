module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Adway Girish, Alliot Nagle, Martin Jaggi, Hyeji Kim, Michael Gastpar, "Attention with Markov:
   A Framework for Principled Analysis of Transformers via Markov Chains", arXiv:2402.04161
   (v2), https://arxiv.org/abs/2402.04161. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04161.LossAndGrad
import Mathlib.Tactic

/-!
# Global Minima of the Single-Layer Transformer Population Loss

This module formalizes Theorem 1 (`thm:globalmin_tie`), Remark 1 (infinite multiplicity of global
minima), and the $d^2$ vs. $dr$ dimension repair and counterexample (`proofs.tex:161-167`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_04161.globalMinTiedLe`,
  `Papers.arxiv_2402_04161.globalMinTiedLe_isGlobalMin`: Explicit weight-tied global minimum
  for $p + q \le 1$, including the boundary $p + q = 1$ (`globalMinTiedLe_a_eq_zero_of_add_eq_one`,
  `globalMinTiedLe_predProb_of_add_eq_one`).
* `Papers.arxiv_2402_04161.globalMinTiedGt`,
  `Papers.arxiv_2402_04161.globalMinTiedGt_isGlobalMin`: Explicit weight-tied global minimum
  for $p + q > 1$ with corrected scaling $w_* = \sqrt{\frac{2}{dr}(1 - \frac{1}{d}
  \log\frac{(1-p)(1-q)}{pq})}$.
* `Papers.arxiv_2402_04161.proofs_d_sq_vs_dr_counterexample`,
  `Papers.arxiv_2402_04161.proofs_d_sq_vs_dr_concrete_witness`: Counterexamples showing that
  the literal $2 / d^2$ formula in `proofs.tex:167` fails when $r \ne d$.
* `Papers.arxiv_2402_04161.tiedGlobalMin_exists`,
  `Papers.arxiv_2402_04161.untiedGlobalMin_of_tied`,
  `Papers.arxiv_2402_04161.untiedGlobalMin_exists`: Theorem 1 (`thm:globalmin_tie`) for all
  $(p, q) \in (0, 1)^2$ in both weight-tied and non-weight-tied parameter spaces.
* `Papers.arxiv_2402_04161.tiedGlobalMin_set_infinite`,
  `Papers.arxiv_2402_04161.untiedGlobalMin_set_infinite`: Remark 1 establishing infinite
  multiplicity of global minima for all $N, d, r \ge 1$ and $m \ge 0$.

## Source correspondence

* Section 3.1 (`framework.tex:55-83`): Theorem 1 (`thm:globalmin_tie`) and Remark 1.
* Appendix B (`proofs.tex:51-84`): Proof of Theorem 1 for $p + q \le 1$, weight-tying.
* Appendix B (`proofs.tex:120-196`): Proof of Theorem 1 for $p + q > 1$, weight-tying.
* Appendix B (`proofs.tex:200-204`): Extension to non-weight-tied parameters.

## Formalization Notes

In `proofs.tex:153-168`, the hidden feed-forward dimension $r$ is conflated with $d$ when writing
$\mathbf{1}\mathbf{1}^\top$ for $\mathbf{W}_1 \in \mathbb{R}^{r \times d}$, yielding
$\beta_1 = -w^2 d^2 / 2$ and $w_* = \sqrt{(2/d^2)(1 - (1/d)\log\frac{(1-p)(1-q)}{pq})}$ instead
of $\beta_1 = -w^2 d r / 2$ and $w_* = \sqrt{(2/(dr))(1 - (1/d)\log\frac{(1-p)(1-q)}{pq})}$.
See `proofs_d_sq_vs_dr_counterexample` and `proofs_d_sq_vs_dr_concrete_witness`.
-/

public section

namespace Papers.arxiv_2402_04161

open Real BigOperators InnerProductSpace
open scoped Gradient Matrix

/-! ### 1. Log-Odds, Sigmoid, and Matrix Calculus Helpers -/

private lemma ratio_pos {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < ((1 - p) * (1 - q)) / (p * q) :=
  div_pos (mul_pos (sub_pos.mpr hp₁) (sub_pos.mpr hq₁)) (mul_pos hp₀ hq₀)

private lemma ratio_ge_one_of_add_le_one {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    (hpq : p + q ≤ 1) :
    1 ≤ ((1 - p) * (1 - q)) / (p * q) := by
  rw [le_div_iff₀ (mul_pos hp₀ hq₀)]
  nlinarith

private lemma ratio_eq_one_of_add_eq_one {p q : ℝ} (hp₀ : 0 < p) (hq₀ : 0 < q)
    (hpq : p + q = 1) :
    ((1 - p) * (1 - q)) / (p * q) = 1 := by
  rw [div_eq_one_iff_eq (ne_of_gt (mul_pos hp₀ hq₀))]
  nlinarith

private lemma log_ratio_neg_of_one_lt_add {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q) :
    Real.log (((1 - p) * (1 - q)) / (p * q)) < 0 := by
  refine Real.log_neg (ratio_pos hp₀ hp₁ hq₀ hq₁) ?_
  rw [div_lt_one (mul_pos hp₀ hq₀)]
  nlinarith

private lemma log_ratio_add_log_odds {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Real.log (((1 - p) * (1 - q)) / (p * q)) + Real.log (p / (1 - p)) =
      Real.log ((1 - q) / q) := by
  have h1 : (((1 - p) * (1 - q)) / (p * q)) ≠ 0 := ne_of_gt (ratio_pos hp₀ hp₁ hq₀ hq₁)
  have h2 : (p / (1 - p)) ≠ 0 := ne_of_gt (div_pos hp₀ (sub_pos.mpr hp₁))
  rw [← Real.log_mul h1 h2]
  congr 1
  have hp_ne : p ≠ 0 := ne_of_gt hp₀
  have h1p_ne : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp₁)
  have hq_ne : q ≠ 0 := ne_of_gt hq₀
  field_simp [hp_ne, h1p_ne, hq_ne]

private lemma sigmoid_log_one_sub_div {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Real.sigmoid (Real.log ((1 - q) / q)) = 1 - q := by
  rw [sigmoid_log_div (sub_pos.mpr hq₁) hq₀]
  have h : 1 - q + q = 1 := by ring
  rw [h, div_one]

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma sigmoid_injective : Function.Injective Real.sigmoid :=
  fun _ _ h ↦ (StrictMono.injective fun _ _ hlt ↦ Real.sigmoid_lt hlt) h

private lemma toEuclideanLin_smul {m₁ m₂ : ℕ} (c : ℝ) (M : Matrix (Fin m₁) (Fin m₂) ℝ)
    (v : EuclideanSpace ℝ (Fin m₂)) :
    (c • M).toEuclideanLin v = c • M.toEuclideanLin v := by
  ext i
  simp [toEuclideanLin_apply, Finset.mul_sum]

private lemma differentiableAt_tiedLogit_of_W_2_zero {N d m r : ℕ} {θ : TiedWeights N d m r}
    (hW2 : θ.W_2 = 0) (y : Fin N → Fin 2) (n : Fin N) :
    DifferentiableAt ℝ (fun θ' ↦ tiedLogit θ' y n) θ := by
  have hfun : (fun θ' : TiedWeights N d m r ↦ tiedLogit θ' y n) =
      (fun θ' : UntiedWeights N d m r ↦ logit θ' y n) ∘
        (TiedWeights.toUntiedCLM : TiedWeights N d m r →L[ℝ] UntiedWeights N d m r) := by
    ext θ'; rw [Function.comp_apply, TiedWeights.toUntiedCLM_apply, tiedLogit_eq]
  rw [hfun]
  have h0 := differentiableAt_logit_of_W_2_zero (θ₀ := θ.toUntied) (by simpa using hW2) y n
  rw [← TiedWeights.toUntiedCLM_apply θ] at h0
  exact h0.comp θ TiedWeights.toUntiedCLM.differentiableAt

private lemma differentiableAt_tiedLogit_of_ne_zero {N d m r : ℕ} {θ : TiedWeights N d m r}
    (y : Fin N → Fin 2) (n : Fin N)
    (hne : ∀ j : Fin r, (θ.W_1.toEuclideanLin (tiedAttnOut θ y n)) j ≠ 0) :
    DifferentiableAt ℝ (fun θ' ↦ tiedLogit θ' y n) θ := by
  have hfun : (fun θ' : TiedWeights N d m r ↦ tiedLogit θ' y n) =
      (fun θ' : UntiedWeights N d m r ↦ logit θ' y n) ∘
        (TiedWeights.toUntiedCLM : TiedWeights N d m r →L[ℝ] UntiedWeights N d m r) := by
    ext θ'; rw [Function.comp_apply, TiedWeights.toUntiedCLM_apply, tiedLogit_eq]
  rw [hfun]
  have hne' : ∀ j : Fin r,
      (θ.toUntied.W_1.toEuclideanLin (attnOut θ.toUntied y n)) j ≠ 0 := by
    simpa [tiedAttnOut_eq] using hne
  have h0 := differentiableAt_logit_of_ne_zero (θ₀ := θ.toUntied) y n hne'
  rw [← TiedWeights.toUntiedCLM_apply θ] at h0
  exact h0.comp θ TiedWeights.toUntiedCLM.differentiableAt

/-! ### 2. Case `p + q ≤ 1` -/

/-- Explicit weight-tied global minimum $\boldsymbol{\theta}_*$ (`proofs.tex:80`) in the regime
$p + q \le 1$, parameterized by arbitrary
$\mathbf{W}_K, \mathbf{W}_Q, \mathbf{W}_V \in \mathbb{R}^{m \times d}$ and
$\mathbf{W}_1 \in \mathbb{R}^{r \times d}$. -/
noncomputable def globalMinTiedLe (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    TiedWeights N d m r where
  a := Real.sqrt ((d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) • onesVec d
  p := 0
  W_O := 0
  W_K := W_K
  W_Q := W_Q
  W_V := W_V
  W_2 := 0
  W_1 := W_1
  b := Real.log (p / (1 - p))

/-- Unfolding lemma for `globalMinTiedLe`. -/
theorem globalMinTiedLe_def (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    globalMinTiedLe p q N d m r W_K W_Q W_V W_1 =
      { a := Real.sqrt ((d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) • onesVec d
        p := 0
        W_O := 0
        W_K := W_K
        W_Q := W_Q
        W_V := W_V
        W_2 := 0
        W_1 := W_1
        b := Real.log (p / (1 - p)) } := by
  rfl

@[simp] theorem globalMinTiedLe_a (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).a =
      Real.sqrt ((d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) • onesVec d := by
  rfl

@[simp] theorem globalMinTiedLe_p (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).p = 0 := by
  rfl

@[simp] theorem globalMinTiedLe_W_O (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).W_O = 0 := by
  rfl

@[simp] theorem globalMinTiedLe_W_K (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).W_K = W_K := by
  rfl

@[simp] theorem globalMinTiedLe_W_Q (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).W_Q = W_Q := by
  rfl

@[simp] theorem globalMinTiedLe_W_V (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).W_V = W_V := by
  rfl

@[simp] theorem globalMinTiedLe_W_2 (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).W_2 = 0 := by
  rfl

@[simp] theorem globalMinTiedLe_W_1 (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).W_1 = W_1 := by
  rfl

@[simp] theorem globalMinTiedLe_b (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).b = Real.log (p / (1 - p)) := by
  rfl

/-- At the boundary $p + q = 1$, the token embedding $\mathbf{e}_* = \mathbf{a}_*$ of
`globalMinTiedLe` vanishes identically. -/
theorem globalMinTiedLe_a_eq_zero_of_add_eq_one {p q : ℝ}
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hpq : p + q = 1) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).a = 0 := by
  simp [ratio_eq_one_of_add_eq_one hp₀ hq₀ hpq]

private noncomputable def scaledLeWeights (t p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    TiedWeights N d m r :=
  let c : ℝ := Real.sqrt ((d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)))
  { a := c • onesVec d
    p := fun _ ↦ t • onesVec d
    W_O := 0
    W_K := W_K
    W_Q := W_Q
    W_V := W_V
    W_2 := 0
    W_1 := W_1
    b := Real.log (p / (1 - p)) - t * c * (d : ℝ) }

private lemma scaledLeWeights_zero (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    scaledLeWeights 0 p q N d m r W_K W_Q W_V W_1 =
      globalMinTiedLe p q N d m r W_K W_Q W_V W_1 := by
  ext <;> simp [scaledLeWeights, globalMinTiedLe]

private lemma scaledLeWeights_predProb_eq {t p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q ≤ 1)
    {N d m r : ℕ} (hd : 0 < d) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb (scaledLeWeights t p q N d m r W_K W_Q W_V W_1) x n =
      markovKernel p q (x n) 1 := by
  set θ := scaledLeWeights t p q N d m r W_K W_Q W_V W_1
  set c : ℝ := Real.sqrt ((d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)))
  have hlog_nonneg : 0 ≤ Real.log (((1 - p) * (1 - q)) / (p * q)) :=
    Real.log_nonneg (ratio_ge_one_of_add_le_one hp₀ hq₀ hpq)
  have hrad_nonneg : 0 ≤ (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)) :=
    mul_nonneg (by positivity) hlog_nonneg
  have hc_sq : c ^ 2 = (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)) :=
    Real.sq_sqrt hrad_nonneg
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have ha_sq : c * c * (d : ℝ) = Real.log (((1 - p) * (1 - q)) / (p * q)) := by
    calc c * c * (d : ℝ) = c ^ 2 * (d : ℝ) := by ring
      _ = ((d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) * (d : ℝ) := by rw [hc_sq]
      _ = Real.log (((1 - p) * (1 - q)) / (p * q)) := by field_simp [hd_ne]
  have hlogit : tiedLogit θ x n =
      bitVal (x n) * Real.log (((1 - p) * (1 - q)) / (p * q)) + Real.log (p / (1 - p)) := by
    have ha : θ.a = c • onesVec d := rfl
    have hp_n : θ.p n = t • onesVec d := rfl
    have hWO : θ.W_O = 0 := rfl
    have hW2 : θ.W_2 = 0 := rfl
    have hb : θ.b = Real.log (p / (1 - p)) - t * c * (d : ℝ) := rfl
    rw [tiedLogit_eq, logit_def, TiedWeights.toUntied_a, TiedWeights.toUntied_b,
      ffOut_of_W_2_zero (by simpa using hW2), attnOut_of_W_O_zero (by simpa using hWO),
      embedVec_def, TiedWeights.toUntied_e, TiedWeights.toUntied_p, ha, hp_n, hb]
    rw [inner_add_right]
    simp_rw [real_inner_smul_left, real_inner_smul_right, inner_onesVec_self]
    rw [← ha_sq]
    ring
  rw [tiedPredProb_eq, predProb_def, ← tiedLogit_eq, hlogit]
  rcases fin_two_eq_zero_or_one (x n) with hx | hx <;> rw [hx]
  · simp [sigmoid_log_div_one_sub hp₀ hp₁]
  · simp only [bitVal_one, one_mul, markovKernel_one_one]
    rw [log_ratio_add_log_odds hp₀ hp₁ hq₀ hq₁, sigmoid_log_one_sub_div hq₀ hq₁]

private lemma scaledLeWeights_isGlobalMin {t p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q ≤ 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θ := scaledLeWeights t p q N d m r W_K W_Q W_V W_1
    (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
      tiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0 := by
  intro θ
  have hpred : ∀ (x : Fin N → Fin 2) (n : Fin N),
      tiedPredProb θ x n = markovKernel p q (x n) 1 :=
    scaledLeWeights_predProb_eq hp₀ hp₁ hq₀ hq₁ hpq hd W_K W_Q W_V W_1
  obtain ⟨hloss, hmin⟩ := isGlobalMin_tiedLoss_of_predProb_eq hp₀ hp₁ hq₀ hq₁ hN hpred
  have hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ' ↦ tiedLogit θ' y n) θ := fun n y ↦
    differentiableAt_tiedLogit_of_W_2_zero rfl y n
  have hgrad := hasGradientAt_tiedLoss_zero_of_predProb_eq hDiff hpred
  exact ⟨hmin, hpred, hloss, hgrad, hgrad.gradient⟩

/-- For $p + q \le 1$, `globalMinTiedLe` predicts the exact Markov kernel at every position. -/
theorem globalMinTiedLe_predProb_eq {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q ≤ 1)
    {N d m r : ℕ} (hd : 0 < d) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb (globalMinTiedLe p q N d m r W_K W_Q W_V W_1) x n =
      markovKernel p q (x n) 1 := by
  rw [← scaledLeWeights_zero]
  exact scaledLeWeights_predProb_eq hp₀ hp₁ hq₀ hq₁ hpq hd W_K W_Q W_V W_1 x n

/-- Edge case $p + q = 1$: `globalMinTiedLe` predicts the constant probability $p = 1 - q$ across
all contexts and positions. -/
theorem globalMinTiedLe_predProb_of_add_eq_one {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q = 1)
    {N d m r : ℕ} (hd : 0 < d) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb (globalMinTiedLe p q N d m r W_K W_Q W_V W_1) x n = p ∧
      tiedPredProb (globalMinTiedLe p q N d m r W_K W_Q W_V W_1) x n = 1 - q := by
  have hpred := globalMinTiedLe_predProb_eq hp₀ hp₁ hq₀ hq₁ hpq.le hd W_K W_Q W_V W_1 x n
  rcases fin_two_eq_zero_or_one (x n) with hx | hx
  · rw [hx, markovKernel_zero_one] at hpred
    exact ⟨hpred, by linarith⟩
  · rw [hx, markovKernel_one_one] at hpred
    exact ⟨by linarith, hpred⟩

/-- Theorem 1 (`thm:globalmin_tie`), $p + q \le 1$ weight-tied case (`proofs.tex:51-84`):
`globalMinTiedLe` satisfies properties (i)--(iv) for any choice of $\mathbf{W}_{K,Q,V},
\mathbf{W}_1$. -/
theorem globalMinTiedLe_isGlobalMin {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q ≤ 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θ := globalMinTiedLe p q N d m r W_K W_Q W_V W_1
    (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
      tiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0 := by
  simpa [scaledLeWeights_zero] using
    scaledLeWeights_isGlobalMin (t := 0) hp₀ hp₁ hq₀ hq₁ hpq hN hd W_K W_Q W_V W_1

/-! ### 3. Case `p + q > 1` and `d^2` vs. `dr` Repair -/

/-- Explicit weight-tied global minimum $\boldsymbol{\theta}_*$ (`proofs.tex:167-172`) in the
regime $p + q > 1$, with the corrected hidden-width
denominator $dr$ in $w_*$ and arbitrary $\mathbf{W}_{K,Q,V} \in \mathbb{R}^{m \times d}$. -/
noncomputable def globalMinTiedGt (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) : TiedWeights N d m r where
  a := onesVec d
  p := fun _ ↦ (-2⁻¹ : ℝ) • onesVec d
  W_O := 0
  W_K := W_K
  W_Q := W_Q
  W_V := W_V
  W_2 := (-Real.sqrt ((2 / ((d : ℝ) * (r : ℝ))) *
    (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))))) • onesMat d r
  W_1 := Real.sqrt ((2 / ((d : ℝ) * (r : ℝ))) *
    (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)))) • onesMat r d
  b := Real.log (p / (1 - p)) + (d : ℝ) / 2

/-- Unfolding lemma for `globalMinTiedGt`. -/
theorem globalMinTiedGt_def (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    globalMinTiedGt p q N d m r W_K W_Q W_V =
      { a := onesVec d
        p := fun _ ↦ (-2⁻¹ : ℝ) • onesVec d
        W_O := 0
        W_K := W_K
        W_Q := W_Q
        W_V := W_V
        W_2 := (-Real.sqrt ((2 / ((d : ℝ) * (r : ℝ))) *
          (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))))) • onesMat d r
        W_1 := Real.sqrt ((2 / ((d : ℝ) * (r : ℝ))) *
          (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)))) • onesMat r d
        b := Real.log (p / (1 - p)) + (d : ℝ) / 2 } := by
  rfl

@[simp] theorem globalMinTiedGt_a (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).a = onesVec d := by
  rfl

@[simp] theorem globalMinTiedGt_p (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).p = fun _ ↦ (-2⁻¹ : ℝ) • onesVec d := by
  rfl

@[simp] theorem globalMinTiedGt_W_O (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).W_O = 0 := by
  rfl

@[simp] theorem globalMinTiedGt_W_K (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).W_K = W_K := by
  rfl

@[simp] theorem globalMinTiedGt_W_Q (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).W_Q = W_Q := by
  rfl

@[simp] theorem globalMinTiedGt_W_V (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).W_V = W_V := by
  rfl

@[simp] theorem globalMinTiedGt_W_2 (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).W_2 =
      (-Real.sqrt ((2 / ((d : ℝ) * (r : ℝ))) *
        (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))))) • onesMat d r := by
  rfl

@[simp] theorem globalMinTiedGt_W_1 (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).W_1 =
      Real.sqrt ((2 / ((d : ℝ) * (r : ℝ))) *
        (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)))) • onesMat r d := by
  rfl

@[simp] theorem globalMinTiedGt_b (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).b = Real.log (p / (1 - p)) + (d : ℝ) / 2 := by
  rfl

/-- Anti-transpose symmetry $\mathbf{W}_2 = -\mathbf{W}_1^\top$ of `globalMinTiedGt`. -/
theorem globalMinTiedGt_W_2_eq_neg_transpose (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    (globalMinTiedGt p q N d m r W_K W_Q W_V).W_2 =
      -(globalMinTiedGt p q N d m r W_K W_Q W_V).W_1.transpose := by
  ext i j
  simp [globalMinTiedGt]

private lemma ansatzGt_preact {N d m r : ℕ} {θ : TiedWeights N d m r} {t w : ℝ}
    (ha : θ.a = t • onesVec d) (hp : ∀ k, θ.p k = (-(t / 2)) • onesVec d)
    (hWO : θ.W_O = 0) (hW1 : θ.W_1 = w • onesMat r d)
    (x : Fin N → Fin 2) (n : Fin N) :
    θ.W_1.toEuclideanLin (tiedAttnOut θ x n) =
      (w * (t * (bitVal (x n) - 1 / 2)) * (d : ℝ)) • onesVec r := by
  have hy : tiedAttnOut θ x n = (t * (bitVal (x n) - 1 / 2)) • onesVec d := by
    rw [tiedAttnOut_eq, attnOut_of_W_O_zero (by simpa using hWO), embedVec_def,
      TiedWeights.toUntied_e, TiedWeights.toUntied_p, ha, hp n]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply]
    ring
  rw [hW1, hy, toEuclideanLin_smul, toEuclideanLin_onesMat_smul_onesVec, smul_smul]
  congr 1
  ring

private lemma ansatzGt_logit {N d m r : ℕ} {θ : TiedWeights N d m r} {t w b : ℝ}
    (ht : 0 ≤ t) (hw : 0 ≤ w)
    (ha : θ.a = t • onesVec d) (hp : ∀ k, θ.p k = (-(t / 2)) • onesVec d)
    (hWO : θ.W_O = 0) (hW1 : θ.W_1 = w • onesMat r d) (hW2 : θ.W_2 = (-w) • onesMat d r)
    (hb : θ.b = b) (x : Fin N → Fin 2) (n : Fin N) :
    tiedLogit θ x n =
      if x n = 0 then -(t ^ 2 * (d : ℝ) / 2) + b
      else t ^ 2 * (d : ℝ) * (1 / 2 - w ^ 2 * (d : ℝ) * (r : ℝ) / 2) + b := by
  have hy : tiedAttnOut θ x n = (t * (bitVal (x n) - 1 / 2)) • onesVec d := by
    rw [tiedAttnOut_eq, attnOut_of_W_O_zero (by simpa using hWO), embedVec_def,
      TiedWeights.toUntied_e, TiedWeights.toUntied_p, ha, hp n]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply]
    ring
  have hpre := ansatzGt_preact ha hp hWO hW1 x n
  rw [tiedLogit_eq, logit_def, TiedWeights.toUntied_a, TiedWeights.toUntied_b, ha, hb, ffOut_def,
    ← tiedAttnOut_eq, TiedWeights.toUntied_W_1, TiedWeights.toUntied_W_2, hpre]
  rcases fin_two_eq_zero_or_one (x n) with hx | hx <;> rw [hx]
  · simp only [↓reduceIte, bitVal_zero, zero_sub]
    have hnonpos : w * (t * -(1 / 2 : ℝ)) * (d : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw
        (mul_nonpos_of_nonneg_of_nonpos ht (by norm_num))) (Nat.cast_nonneg d)
    have hrelu : reluVec ((w * (t * (-(1 / 2 : ℝ))) * (d : ℝ)) • onesVec r) = 0 := by
      ext j
      simp only [reluVec_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
        PiLp.zero_apply]
      exact relu_of_nonpos hnonpos
    rw [hrelu, map_zero, add_zero, hy, hx, bitVal_zero]
    rw [real_inner_smul_left, real_inner_smul_right, inner_onesVec_self]
    ring
  · simp only [one_ne_zero, ↓reduceIte, bitVal_one]
    have hnonneg : 0 ≤ w * (t * (1 / 2)) * (d : ℝ) := by positivity
    have hrelu : reluVec ((w * (t * (1 - 1 / 2)) * (d : ℝ)) • onesVec r) =
        (w * (t * (1 / 2)) * (d : ℝ)) • onesVec r := by
      ext j
      simp only [reluVec_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
      have harg : w * (t * (1 - 1 / 2)) * (d : ℝ) = w * (t * (1 / 2)) * (d : ℝ) := by ring
      rw [harg]
      exact relu_of_nonneg hnonneg
    rw [hrelu, hW2, toEuclideanLin_smul, toEuclideanLin_onesMat_smul_onesVec, smul_smul, hy, hx,
      bitVal_one, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, inner_onesVec_self]
    ring

private noncomputable def scaledGtScalar (t p q : ℝ) (d r : ℕ) : ℝ :=
  Real.sqrt ((2 / ((d : ℝ) * (r : ℝ))) *
    (1 - (t ^ 2 * (d : ℝ))⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))))

private noncomputable def scaledGtWeights (t p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) : TiedWeights N d m r :=
  let w : ℝ := scaledGtScalar t p q d r
  { a := t • onesVec d
    p := fun _ ↦ (-(t / 2)) • onesVec d
    W_O := 0
    W_K := W_K
    W_Q := W_Q
    W_V := W_V
    W_2 := (-w) • onesMat d r
    W_1 := w • onesMat r d
    b := Real.log (p / (1 - p)) + t ^ 2 * (d : ℝ) / 2 }

private lemma scaledGtWeights_one (p q : ℝ) (N d m r : ℕ)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    scaledGtWeights 1 p q N d m r W_K W_Q W_V = globalMinTiedGt p q N d m r W_K W_Q W_V := by
  ext <;> simp [scaledGtWeights, scaledGtScalar, globalMinTiedGt]

private lemma scaledGtScalar_pos {t p q : ℝ} (ht : 0 < t)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    0 < scaledGtScalar t p q d r := by
  have hlog : Real.log (((1 - p) * (1 - q)) / (p * q)) < 0 :=
    log_ratio_neg_of_one_lt_add hp₀ hp₁ hq₀ hq₁ hpq
  have htd : 0 < t ^ 2 * (d : ℝ) := mul_pos (sq_pos_of_pos ht) (Nat.cast_pos.mpr hd)
  have hfac : 0 < 1 - (t ^ 2 * (d : ℝ))⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)) := by
    nlinarith [inv_pos.mpr htd]
  have hdr : 0 < (d : ℝ) * (r : ℝ) := mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hr)
  exact Real.sqrt_pos.mpr (mul_pos (div_pos (by norm_num) hdr) hfac)

private lemma scaledGtWeights_predProb_eq {t p q : ℝ} (ht : 0 < t)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hd : 0 < d) (hr : 0 < r) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb (scaledGtWeights t p q N d m r W_K W_Q W_V) x n =
      markovKernel p q (x n) 1 := by
  set θ := scaledGtWeights t p q N d m r W_K W_Q W_V
  set w := scaledGtScalar t p q d r
  have hw_pos : 0 < w := scaledGtScalar_pos ht hp₀ hp₁ hq₀ hq₁ hpq hd hr
  have hlog : Real.log (((1 - p) * (1 - q)) / (p * q)) < 0 :=
    log_ratio_neg_of_one_lt_add hp₀ hp₁ hq₀ hq₁ hpq
  have htd : 0 < t ^ 2 * (d : ℝ) := mul_pos (sq_pos_of_pos ht) (Nat.cast_pos.mpr hd)
  have hrad_nonneg : 0 ≤ (2 / ((d : ℝ) * (r : ℝ))) *
      (1 - (t ^ 2 * (d : ℝ))⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) := by
    have hfac : 0 ≤ 1 - (t ^ 2 * (d : ℝ))⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)) := by
      nlinarith [inv_pos.mpr htd]
    exact mul_nonneg (div_nonneg (by norm_num) (by positivity)) hfac
  have hw_sq : w ^ 2 = (2 / ((d : ℝ) * (r : ℝ))) *
      (1 - (t ^ 2 * (d : ℝ))⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) :=
    Real.sq_sqrt hrad_nonneg
  have hlogit := ansatzGt_logit (θ := θ) (t := t) (w := w)
    (b := Real.log (p / (1 - p)) + t ^ 2 * (d : ℝ) / 2)
    (le_of_lt ht) (le_of_lt hw_pos) rfl (fun _ ↦ rfl) rfl rfl rfl rfl x n
  rw [tiedPredProb_eq, predProb_def, ← tiedLogit_eq, hlogit]
  rcases fin_two_eq_zero_or_one (x n) with hx | hx <;> rw [hx]
  · simp only [↓reduceIte, markovKernel_zero_one]
    have harg : -(t ^ 2 * (d : ℝ) / 2) + (Real.log (p / (1 - p)) + t ^ 2 * (d : ℝ) / 2) =
        Real.log (p / (1 - p)) := by ring
    rw [harg, sigmoid_log_div_one_sub hp₀ hp₁]
  · simp only [one_ne_zero, ↓reduceIte, markovKernel_one_one]
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have harg : t ^ 2 * (d : ℝ) * (1 / 2 - w ^ 2 * (d : ℝ) * (r : ℝ) / 2) +
        (Real.log (p / (1 - p)) + t ^ 2 * (d : ℝ) / 2) =
        Real.log (((1 - p) * (1 - q)) / (p * q)) + Real.log (p / (1 - p)) := by
      rw [hw_sq]
      field_simp [ht_ne, hd_ne, hr_ne]
      ring
    rw [harg, log_ratio_add_log_odds hp₀ hp₁ hq₀ hq₁, sigmoid_log_one_sub_div hq₀ hq₁]

private lemma scaledGtWeights_isGlobalMin {t p q : ℝ} (ht : 0 < t)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    let θ := scaledGtWeights t p q N d m r W_K W_Q W_V
    (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
      tiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0 := by
  intro θ
  have hpred : ∀ (x : Fin N → Fin 2) (n : Fin N),
      tiedPredProb θ x n = markovKernel p q (x n) 1 :=
    scaledGtWeights_predProb_eq ht hp₀ hp₁ hq₀ hq₁ hpq hd hr W_K W_Q W_V
  obtain ⟨hloss, hmin⟩ := isGlobalMin_tiedLoss_of_predProb_eq hp₀ hp₁ hq₀ hq₁ hN hpred
  have hw_pos : 0 < scaledGtScalar t p q d r :=
    scaledGtScalar_pos ht hp₀ hp₁ hq₀ hq₁ hpq hd hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ' ↦ tiedLogit θ' y n) θ := by
    intro n y
    refine differentiableAt_tiedLogit_of_ne_zero y n fun j ↦ ?_
    have hpre := ansatzGt_preact (θ := θ) (t := t) (w := scaledGtScalar t p q d r)
      rfl (fun _ ↦ rfl) rfl rfl y n
    rw [hpre]
    simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    rcases fin_two_eq_zero_or_one (y n) with hy | hy <;> rw [hy]
    · simp only [bitVal_zero]
      exact mul_ne_zero (mul_ne_zero hw_pos.ne' (mul_ne_zero ht.ne' (by norm_num))) hd_pos.ne'
    · simp only [bitVal_one]
      exact mul_ne_zero (mul_ne_zero hw_pos.ne' (mul_ne_zero ht.ne' (by norm_num))) hd_pos.ne'
  have hgrad := hasGradientAt_tiedLoss_zero_of_predProb_eq hDiff hpred
  exact ⟨hmin, hpred, hloss, hgrad, hgrad.gradient⟩

/-- For $p + q > 1$, `globalMinTiedGt` predicts the exact Markov kernel at every position. -/
theorem globalMinTiedGt_predProb_eq {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hd : 0 < d) (hr : 0 < r) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin N → Fin 2) (n : Fin N) :
    tiedPredProb (globalMinTiedGt p q N d m r W_K W_Q W_V) x n =
      markovKernel p q (x n) 1 := by
  rw [← scaledGtWeights_one]
  exact scaledGtWeights_predProb_eq one_pos hp₀ hp₁ hq₀ hq₁ hpq hd hr W_K W_Q W_V x n

/-- Theorem 1 (`thm:globalmin_tie`), $p + q > 1$ weight-tied case (`proofs.tex:120-196`, with
corrected hidden-width scaling $2 / (dr)$): `globalMinTiedGt` satisfies properties (i)--(iv) for
any choice of $\mathbf{W}_{K,Q,V}$. -/
theorem globalMinTiedGt_isGlobalMin {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    let θ := globalMinTiedGt p q N d m r W_K W_Q W_V
    (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
      tiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0 := by
  simpa [scaledGtWeights_one] using
    scaledGtWeights_isGlobalMin one_pos hp₀ hp₁ hq₀ hq₁ hpq hN hd hr W_K W_Q W_V

/-- Erratum counterexample (`proofs.tex:161-167`): for any $N, d \ge 1$ and $r \ne d$, and
any $(p, q) \in (0, 1)^2$ with $p + q > 1$, using the literal $2 / d^2$ formula for $w_*$ from
`proofs.tex:167` fails to match the Markov kernel on the constant-$1$ sequence at position $0$
and yields population loss strictly greater than `entropyRate p q`. -/
theorem proofs_d_sq_vs_dr_counterexample {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hdr : d ≠ r)
    {θ : TiedWeights N d m r}
    (wLit : ℝ)
    (hwLit : wLit = Real.sqrt ((2 / (d : ℝ) ^ 2) *
      (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)))))
    (ha : θ.a = onesVec d) (hp : ∀ k, θ.p k = (-2⁻¹ : ℝ) • onesVec d)
    (hWO : θ.W_O = 0) (hW1 : θ.W_1 = wLit • onesMat r d)
    (hW2 : θ.W_2 = -θ.W_1.transpose)
    (hb : θ.b = Real.log (p / (1 - p)) + (d : ℝ) / 2) :
    let x : Fin N → Fin 2 := fun _ ↦ 1
    tiedPredProb θ x ⟨0, hN⟩ ≠ markovKernel p q (x ⟨0, hN⟩) 1 ∧
      entropyRate p q < tiedLoss p q θ := by
  intro x
  have hlog : Real.log (((1 - p) * (1 - q)) / (p * q)) < 0 :=
    log_ratio_neg_of_one_lt_add hp₀ hp₁ hq₀ hq₁ hpq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hfac : 0 < 1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)) := by
    nlinarith [inv_pos.mpr hd_pos]
  have hrad_pos : 0 < (2 / (d : ℝ) ^ 2) *
      (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) :=
    mul_pos (div_pos (by norm_num) (sq_pos_of_pos hd_pos)) hfac
  have hw_nonneg : 0 ≤ wLit := by rw [hwLit]; exact Real.sqrt_nonneg _
  have hw_sq : wLit ^ 2 = (2 / (d : ℝ) ^ 2) *
      (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) := by
    rw [hwLit]; exact Real.sq_sqrt (le_of_lt hrad_pos)
  have ha' : θ.a = (1 : ℝ) • onesVec d := by simpa using ha
  have hp' : ∀ k, θ.p k = (-(1 / 2 : ℝ)) • onesVec d := fun k ↦ by
    simpa [one_div] using hp k
  have hW2' : θ.W_2 = (-wLit) • onesMat d r := by
    rw [hW2, hW1]
    ext i j
    simp
  have hlogit := ansatzGt_logit (θ := θ) (t := 1) (w := wLit)
    (b := Real.log (p / (1 - p)) + (d : ℝ) / 2)
    zero_le_one hw_nonneg ha' hp' hWO hW1 hW2' hb x ⟨0, hN⟩
  have hx0 : x ⟨0, hN⟩ = 1 := rfl
  simp only [hx0, one_ne_zero, ↓reduceIte] at hlogit
  have hdiff : tiedLogit θ x ⟨0, hN⟩ - Real.log ((1 - q) / q) =
      ((d : ℝ) - (r : ℝ)) * (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) := by
    rw [hlogit, ← log_ratio_add_log_odds hp₀ hp₁ hq₀ hq₁, hw_sq]
    field_simp [hd_ne]
    ring
  have hdr_ne : (d : ℝ) - (r : ℝ) ≠ 0 := by
    intro hzero
    exact hdr (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hzero))
  have hlogit_ne : tiedLogit θ x ⟨0, hN⟩ ≠ Real.log ((1 - q) / q) := by
    intro heq
    have hprod : ((d : ℝ) - (r : ℝ)) *
        (1 - (d : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q))) = 0 := by
      rw [← hdiff, heq, sub_self]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact hdr_ne h1
    · linarith
  have hpred_ne : tiedPredProb θ x ⟨0, hN⟩ ≠ markovKernel p q (x ⟨0, hN⟩) 1 := by
    rw [hx0, markovKernel_one_one, tiedPredProb_eq, predProb_def, ← tiedLogit_eq,
      ← sigmoid_log_one_sub_div hq₀ hq₁]
    exact fun heq ↦ hlogit_ne (sigmoid_injective heq)
  have hloss_ne : tiedLoss p q θ ≠ entropyRate p q := by
    intro heq
    have hall := (tiedLoss_eq_entropyRate_iff hp₀ hp₁ hq₀ hq₁ hN θ).mp heq
    exact hpred_ne (hall x ⟨0, hN⟩)
  have hloss_gt : entropyRate p q < tiedLoss p q θ :=
    lt_of_le_of_ne (entropyRate_le_tiedLoss hp₀ hp₁ hq₀ hq₁ hN θ) hloss_ne.symm
  exact ⟨hpred_ne, hloss_gt⟩

/-- Concrete $(N, d, m, r) = (1, 1, 1, 2)$, $p = q = 3/4$ witness refuting the literal $2 / d^2$
formula of `proofs.tex:167`. -/
theorem proofs_d_sq_vs_dr_concrete_witness :
    let p : ℝ := 3 / 4
    let q : ℝ := 3 / 4
    let wLit : ℝ := Real.sqrt (2 * (1 - Real.log ((1 / 4 * (1 / 4)) / (3 / 4 * (3 / 4)))))
    let θ : TiedWeights 1 1 1 2 :=
      { a := onesVec 1
        p := fun _ ↦ (-2⁻¹ : ℝ) • onesVec 1
        W_O := 0
        W_K := 0
        W_Q := 0
        W_V := 0
        W_2 := -(wLit • onesMat 2 1).transpose
        W_1 := wLit • onesMat 2 1
        b := Real.log ((3 / 4) / (1 - 3 / 4)) + 1 / 2 }
    tiedPredProb θ (fun _ ↦ 1) 0 ≠ markovKernel p q 1 1 ∧ entropyRate p q < tiedLoss p q θ := by
  intro p q wLit θ
  have hwLit : wLit = Real.sqrt ((2 / ((1 : ℕ) : ℝ) ^ 2) *
      (1 - ((1 : ℕ) : ℝ)⁻¹ * Real.log (((1 - p) * (1 - q)) / (p * q)))) := by
    dsimp [wLit, p, q]
    norm_num
  exact proofs_d_sq_vs_dr_counterexample (N := 1) (d := 1) (m := 1) (r := 2) (θ := θ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos one_pos (by decide) wLit hwLit rfl (fun _ ↦ rfl) rfl rfl rfl
    (by dsimp [θ, p]; norm_num)

/-! ### 4. Unified Theorem 1 (`thm:globalmin_tie`), Untied Extension, and Remark 1 -/

/-- Theorem 1 (`thm:globalmin_tie`), weight-tied case (`framework.tex:55-68`): for all
$(p, q) \in (0, 1)^2$ and $N, d, r \ge 1$, there exists a global minimum
$\boldsymbol{\theta}_* \in \mathbb{R}^{D-d}$ satisfying properties (i)--(iv). -/
theorem tiedGlobalMin_exists {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r) :
    ∃ θ : TiedWeights N d m r,
      (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
      tiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0 := by
  rcases le_or_gt (p + q) 1 with hpq | hpq
  · exact ⟨globalMinTiedLe p q N d m r 0 0 0 0,
      globalMinTiedLe_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq hN hd 0 0 0 0⟩
  · exact ⟨globalMinTiedGt p q N d m r 0 0 0,
      globalMinTiedGt_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq hN hd hr 0 0 0⟩

/-- Extension of any kernel-matching weight-tied parameter to $\mathbb{R}^D$ (`proofs.tex:200-204`)
satisfies global optimality, kernel matching, and entropy-rate loss (properties (i)--(iii)). -/
theorem untiedGlobalMin_of_tied_predProb_eq {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) {θ : TiedWeights N d m r}
    (hpred : ∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) :
    (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ.toUntied ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ.toUntied x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ.toUntied = entropyRate p q := by
  have hpred' : ∀ (x : Fin N → Fin 2) (n : Fin N),
      predProb θ.toUntied x n = markovKernel p q (x n) 1 := by
    simpa [tiedPredProb_eq] using hpred
  obtain ⟨hloss, hmin⟩ := isGlobalMin_untiedLoss_of_predProb_eq hp₀ hp₁ hq₀ hq₁ hN hpred'
  exact ⟨hmin, hpred', hloss⟩

/-- Extension of any kernel-matching, logit-differentiable weight-tied parameter to $\mathbb{R}^D$
(`proofs.tex:200-204`) satisfies all four properties (i)--(iv) of Theorem 1 for `untiedLoss`. -/
theorem untiedGlobalMin_of_tied {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) {θ : TiedWeights N d m r}
    (hpred : ∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1)
    (hDiff : ∀ (n : Fin N) (y : Fin N → Fin 2),
      DifferentiableAt ℝ (fun θ' ↦ logit θ' y n) θ.toUntied) :
    (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ.toUntied ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ.toUntied x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ.toUntied = entropyRate p q ∧
      HasGradientAt (untiedLoss p q) 0 θ.toUntied ∧ ∇ (untiedLoss p q) θ.toUntied = 0 := by
  obtain ⟨hmin, hpred', hloss⟩ :=
    untiedGlobalMin_of_tied_predProb_eq hp₀ hp₁ hq₀ hq₁ hN hpred
  have hgrad := hasGradientAt_untiedLoss_zero_of_predProb_eq hDiff hpred'
  exact ⟨hmin, hpred', hloss, hgrad, hgrad.gradient⟩

private lemma scaledLeWeights_toUntied_isGlobalMin {t p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q ≤ 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θ := (scaledLeWeights t p q N d m r W_K W_Q W_V W_1).toUntied
    (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0 := by
  refine untiedGlobalMin_of_tied hp₀ hp₁ hq₀ hq₁ hN
    (scaledLeWeights_predProb_eq hp₀ hp₁ hq₀ hq₁ hpq hd W_K W_Q W_V W_1) fun n y ↦ ?_
  exact differentiableAt_logit_of_W_2_zero (by simp [scaledLeWeights]) y n

private lemma scaledGtWeights_toUntied_isGlobalMin {t p q : ℝ} (ht : 0 < t)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    let θ := (scaledGtWeights t p q N d m r W_K W_Q W_V).toUntied
    (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0 := by
  refine untiedGlobalMin_of_tied hp₀ hp₁ hq₀ hq₁ hN
    (scaledGtWeights_predProb_eq ht hp₀ hp₁ hq₀ hq₁ hpq hd hr W_K W_Q W_V) fun n y ↦ ?_
  refine differentiableAt_logit_of_ne_zero y n fun j ↦ ?_
  have hw_pos : 0 < scaledGtScalar t p q d r :=
    scaledGtScalar_pos ht hp₀ hp₁ hq₀ hq₁ hpq hd hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpre := ansatzGt_preact
    (θ := scaledGtWeights t p q N d m r W_K W_Q W_V) (t := t) (w := scaledGtScalar t p q d r)
    rfl (fun _ ↦ rfl) rfl rfl y n
  have hpre' : ((scaledGtWeights t p q N d m r W_K W_Q W_V).toUntied.W_1.toEuclideanLin
      (attnOut (scaledGtWeights t p q N d m r W_K W_Q W_V).toUntied y n)) j =
      ((scaledGtScalar t p q d r * (t * (bitVal (y n) - 1 / 2)) * (d : ℝ)) • onesVec r) j := by
    simpa [tiedAttnOut_eq] using congr_arg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) hpre
  rw [hpre']
  simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  rcases fin_two_eq_zero_or_one (y n) with hy | hy <;> rw [hy]
  · simp only [bitVal_zero]
    exact mul_ne_zero (mul_ne_zero hw_pos.ne' (mul_ne_zero ht.ne' (by norm_num))) hd_pos.ne'
  · simp only [bitVal_one]
    exact mul_ne_zero (mul_ne_zero hw_pos.ne' (mul_ne_zero ht.ne' (by norm_num))) hd_pos.ne'

/-- Untied extension of `globalMinTiedLe` satisfies properties (i)--(iv) for $p + q \le 1$. -/
theorem globalMinTiedLe_toUntied_isGlobalMin {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : p + q ≤ 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ)
    (W_1 : Matrix (Fin r) (Fin d) ℝ) :
    let θ := (globalMinTiedLe p q N d m r W_K W_Q W_V W_1).toUntied
    (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0 := by
  simpa [scaledLeWeights_zero] using
    scaledLeWeights_toUntied_isGlobalMin (t := 0) hp₀ hp₁ hq₀ hq₁ hpq hN hd W_K W_Q W_V W_1

/-- Untied extension of `globalMinTiedGt` satisfies properties (i)--(iv) for $p + q > 1$. -/
theorem globalMinTiedGt_toUntied_isGlobalMin {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : 1 < p + q)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (W_K W_Q W_V : Matrix (Fin m) (Fin d) ℝ) :
    let θ := (globalMinTiedGt p q N d m r W_K W_Q W_V).toUntied
    (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0 := by
  simpa [scaledGtWeights_one] using
    scaledGtWeights_toUntied_isGlobalMin one_pos hp₀ hp₁ hq₀ hq₁ hpq hN hd hr W_K W_Q W_V

/-- Theorem 1 (`thm:globalmin_tie`), non-weight-tied case (`framework.tex:69`,
`proofs.tex:200-204`): for all $(p, q) \in (0, 1)^2$ and $N, d, r \ge 1$, there exists a global
minimum $\bar{\boldsymbol{\theta}}_* \in \mathbb{R}^D$ satisfying properties (i)--(iv). -/
theorem untiedGlobalMin_exists {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r) :
    ∃ θ : UntiedWeights N d m r,
      (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0 := by
  rcases le_or_gt (p + q) 1 with hpq | hpq
  · exact ⟨(globalMinTiedLe p q N d m r 0 0 0 0).toUntied,
      globalMinTiedLe_toUntied_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq hN hd 0 0 0 0⟩
  · exact ⟨(globalMinTiedGt p q N d m r 0 0 0).toUntied,
      globalMinTiedGt_toUntied_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq hN hd hr 0 0 0⟩

/-- Remark 1 (`framework.tex:77-80`): there exist infinitely many weight-tied global minima
satisfying properties (i)--(iv) for every $(p, q) \in (0, 1)^2$, $N, d, r \ge 1$, and $m \ge 0$. -/
theorem tiedGlobalMin_set_infinite {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r) :
    {θ : TiedWeights N d m r |
      (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
      tiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0}.Infinite := by
  rcases le_or_gt (p + q) 1 with hpq | hpq
  · let f : ℝ → TiedWeights N d m r := fun t ↦ scaledLeWeights t p q N d m r 0 0 0 0
    have hinj : Set.InjOn f (Set.Ioi 0) := by
      intro t₁ _ t₂ _ heq
      have h0 := congr_arg (fun θ : TiedWeights N d m r ↦ θ.p ⟨0, hN⟩ ⟨0, hd⟩) heq
      simpa [f, scaledLeWeights] using h0
    have hsub : f '' Set.Ioi 0 ⊆ {θ : TiedWeights N d m r |
        (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
        (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
        tiedLoss p q θ = entropyRate p q ∧
        HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0} := by
      rintro _ ⟨t, _, rfl⟩
      exact scaledLeWeights_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq hN hd 0 0 0 0
    exact ((Set.Ioi_infinite (0 : ℝ)).image hinj).mono hsub
  · let f : ℝ → TiedWeights N d m r := fun t ↦ scaledGtWeights t p q N d m r 0 0 0
    have hinj : Set.InjOn f (Set.Ioi 0) := by
      intro t₁ _ t₂ _ heq
      have h0 := congr_arg (fun θ : TiedWeights N d m r ↦ θ.a ⟨0, hd⟩) heq
      simpa [f, scaledGtWeights] using h0
    have hsub : f '' Set.Ioi 0 ⊆ {θ : TiedWeights N d m r |
        (∀ θ' : TiedWeights N d m r, tiedLoss p q θ ≤ tiedLoss p q θ') ∧
        (∀ (x : Fin N → Fin 2) (n : Fin N), tiedPredProb θ x n = markovKernel p q (x n) 1) ∧
        tiedLoss p q θ = entropyRate p q ∧
        HasGradientAt (tiedLoss p q) 0 θ ∧ ∇ (tiedLoss p q) θ = 0} := by
      rintro _ ⟨t, ht, rfl⟩
      exact scaledGtWeights_isGlobalMin ht hp₀ hp₁ hq₀ hq₁ hpq hN hd hr 0 0 0
    exact ((Set.Ioi_infinite (0 : ℝ)).image hinj).mono hsub

/-- Remark 1 (`framework.tex:77-80`) for the non-weight-tied parameter space: there exist
infinitely many untied global minima satisfying properties (i)--(iv). -/
theorem untiedGlobalMin_set_infinite {p q : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {N d m r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r) :
    {θ : UntiedWeights N d m r |
      (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
      (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
      untiedLoss p q θ = entropyRate p q ∧
      HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0}.Infinite := by
  rcases le_or_gt (p + q) 1 with hpq | hpq
  · let f : ℝ → UntiedWeights N d m r := fun t ↦ (scaledLeWeights t p q N d m r 0 0 0 0).toUntied
    have hinj : Set.InjOn f (Set.Ioi 0) := by
      intro t₁ _ t₂ _ heq
      have h0 := congr_arg (fun θ : UntiedWeights N d m r ↦ θ.p ⟨0, hN⟩ ⟨0, hd⟩) heq
      simpa [f, scaledLeWeights] using h0
    have hsub : f '' Set.Ioi 0 ⊆ {θ : UntiedWeights N d m r |
        (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
        (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
        untiedLoss p q θ = entropyRate p q ∧
        HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0} := by
      rintro _ ⟨t, _, rfl⟩
      exact scaledLeWeights_toUntied_isGlobalMin hp₀ hp₁ hq₀ hq₁ hpq hN hd 0 0 0 0
    exact ((Set.Ioi_infinite (0 : ℝ)).image hinj).mono hsub
  · let f : ℝ → UntiedWeights N d m r := fun t ↦ (scaledGtWeights t p q N d m r 0 0 0).toUntied
    have hinj : Set.InjOn f (Set.Ioi 0) := by
      intro t₁ _ t₂ _ heq
      have h0 := congr_arg (fun θ : UntiedWeights N d m r ↦ θ.a ⟨0, hd⟩) heq
      simpa [f, scaledGtWeights] using h0
    have hsub : f '' Set.Ioi 0 ⊆ {θ : UntiedWeights N d m r |
        (∀ θ' : UntiedWeights N d m r, untiedLoss p q θ ≤ untiedLoss p q θ') ∧
        (∀ (x : Fin N → Fin 2) (n : Fin N), predProb θ x n = markovKernel p q (x n) 1) ∧
        untiedLoss p q θ = entropyRate p q ∧
        HasGradientAt (untiedLoss p q) 0 θ ∧ ∇ (untiedLoss p q) θ = 0} := by
      rintro _ ⟨t, ht, rfl⟩
      exact scaledGtWeights_toUntied_isGlobalMin ht hp₀ hp₁ hq₀ hq₁ hpq hN hd hr 0 0 0
    exact ((Set.Ioi_infinite (0 : ℝ)).image hinj).mono hsub

/-- Non-vacuity witness instantiating the Theorem 1 hypotheses and global minima for
$(N, d, m, r) = (1, 1, 1, 1)$ in both $p + q \le 1$ and $p + q > 1$ regimes. -/
theorem globalMin_nonvacuous_witness :
    (let θ := globalMinTiedLe (1 / 4) (1 / 4) 1 1 1 1 0 0 0 0
     tiedLoss (1 / 4) (1 / 4) θ = entropyRate (1 / 4) (1 / 4) ∧
       HasGradientAt (tiedLoss (1 / 4) (1 / 4)) 0 θ) ∧
    (let θ := globalMinTiedGt (3 / 4) (3 / 4) 1 1 1 1 0 0 0
     tiedLoss (3 / 4) (3 / 4) θ = entropyRate (3 / 4) (3 / 4) ∧
       HasGradientAt (tiedLoss (3 / 4) (3 / 4)) 0 θ) := by
  have h1 := globalMinTiedLe_isGlobalMin (p := 1 / 4) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (N := 1) (d := 1) (m := 1) (r := 1) one_pos one_pos 0 0 0 0
  have h2 := globalMinTiedGt_isGlobalMin (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (N := 1) (d := 1) (m := 1) (r := 1) one_pos one_pos one_pos 0 0 0
  exact ⟨⟨h1.2.2.1, h1.2.2.2.1⟩, ⟨h2.2.2.1, h2.2.2.2.1⟩⟩

end Papers.arxiv_2402_04161
