module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.Algorithms

import Papers.arxiv_2412_09077.Auxiliary

/-!
# Discrete Lyapunov Framework and $O(1 / A_k)$ Convergence Rates for SPPA

This module formalizes the discrete-time Lyapunov convergence rate analysis from the first part
of Section 3 of Yuan–Zhang (`arXiv:2412.09077v1`) on an arbitrary real Hilbert space `H`:

1. Discrete Lyapunov function `Papers.arxiv_2412_09077.discreteLyapunov`, single-step
   dissipation bound `Papers.arxiv_2412_09077.discreteLyapunov_succ_sub_le`, and monotonicity
   `Papers.arxiv_2412_09077.antitone_discreteLyapunov`.
2. Last-iterate $O(1 / A_k)$ convergence rate `Papers.arxiv_2412_09077.sppa_rate_bound` and
   summability estimates `Papers.arxiv_2412_09077.summable_and_tsum_sppa_inner_le`,
   `Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_normL_sq_le`, and
   `Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_norm_sq_le_id` for the Symplectic
   Proximal Point Algorithm (SPPA).
3. Explicit counterexample `Papers.arxiv_2412_09077.counterexample_sppa_tsum_unweighted_norm`
   showing the `L⁻¹`-weighted dual norm is essential when `L ≠ I`.

Concrete parameter schedules, $o(1 / A_k)$ refinements, and intended-domain witnesses are in
`Papers.arxiv_2412_09077.DiscreteRates`.

## Main declarations

* `Papers.arxiv_2412_09077.IsSPPAParamSeq`, `Papers.arxiv_2412_09077.discreteLyapunov`,
  `Papers.arxiv_2412_09077.discreteLyapunov_succ_sub_le`,
  `Papers.arxiv_2412_09077.antitone_discreteLyapunov`,
  `Papers.arxiv_2412_09077.sppa_rate_bound`,
  `Papers.arxiv_2412_09077.summable_and_tsum_sppa_inner_le`,
  `Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_normL_sq_le`,
  `Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_norm_sq_le_id`: discrete Lyapunov
  theorem for SPPA.
* `Papers.arxiv_2412_09077.counterexample_sppa_tsum_unweighted_norm`: counterexample
  demonstrating why the unweighted gradient-norm sum can exceed the Lyapunov initial bound when
  `L ≠ I`.

## Source correspondence

* Section 3 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 431–487,
  `\eqref{eq:lyapunovdiscrete}`, `\eqref{eq:discreterate}`,
  `\eqref{eq:valuesum}`, `\eqref{eq:normsum}`):
  `Papers.arxiv_2412_09077.IsSPPAParamSeq`, `Papers.arxiv_2412_09077.discreteLyapunov`,
  `Papers.arxiv_2412_09077.discreteLyapunov_succ_sub_le`,
  `Papers.arxiv_2412_09077.antitone_discreteLyapunov`,
  `Papers.arxiv_2412_09077.sppa_rate_bound`,
  `Papers.arxiv_2412_09077.summable_and_tsum_sppa_inner_le`,
  `Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_normL_sq_le`,
  `Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_norm_sq_le_id`,
  `Papers.arxiv_2412_09077.counterexample_sppa_tsum_unweighted_norm`.

## Formalization Notes

* `\eqref{eq:normsum}` (Section 3, line 452) writes `‖∇̃f(x_{k+1})‖²` in place of the
  `L⁻¹`-weighted norm `‖∇̃f(x_{k+1})‖_{L⁻¹}²` that appears in the proof (line 484).
  `Papers.arxiv_2412_09077.counterexample_sppa_tsum_unweighted_norm` shows the unweighted bound
  fails for `L = 8 I`, and `Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_normL_sq_le`
  proves the repaired `L⁻¹`-weighted bound.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section SPPALyapunov

/-- Standing positivity condition on SPPA step-size sequences `(a, b, c)`: `0 ≤ a 0`, `0 ≤ b 0`,
`0 < a k` and `0 < b k` for all `k ≥ 1`, and `0 < c k` for all `k` (so every proximal step is
well-posed including `k = 0`). -/
def IsSPPAParamSeq (a b c : ℕ → ℝ) : Prop :=
  0 ≤ a 0 ∧ 0 ≤ b 0 ∧ (∀ k ≥ 1, 0 < a k ∧ 0 < b k) ∧ ∀ k, 0 < c k

/-- Definitional formula for `Papers.arxiv_2412_09077.IsSPPAParamSeq`. -/
theorem isSPPAParamSeq_def (a b c : ℕ → ℝ) :
    IsSPPAParamSeq a b c ↔
      0 ≤ a 0 ∧ 0 ≤ b 0 ∧ (∀ k ≥ 1, 0 < a k ∧ 0 < b k) ∧ ∀ k, 0 < c k := (Iff.rfl)

@[simp, grind =]
theorem isSPPAParamSeq_iff {a b c : ℕ → ℝ} :
    IsSPPAParamSeq a b c ↔
      0 ≤ a 0 ∧ 0 ≤ b 0 ∧ (∀ k ≥ 1, 0 < a k ∧ 0 < b k) ∧ ∀ k, 0 < c k := (Iff.rfl)

namespace IsSPPAParamSeq

theorem a_nonneg {a b c : ℕ → ℝ} (h : IsSPPAParamSeq a b c) (k : ℕ) : 0 ≤ a k := by
  cases k with
  | zero => exact h.1
  | succ k => exact (h.2.2.1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).1.le

theorem b_nonneg {a b c : ℕ → ℝ} (h : IsSPPAParamSeq a b c) (k : ℕ) : 0 ≤ b k := by
  cases k with
  | zero => exact h.2.1
  | succ k => exact (h.2.2.1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2.le

theorem c_pos {a b c : ℕ → ℝ} (h : IsSPPAParamSeq a b c) (k : ℕ) : 0 < c k :=
  h.2.2.2 k

theorem a_pos_of_pos {a b c : ℕ → ℝ} (h : IsSPPAParamSeq a b c) {k : ℕ} (hk : 1 ≤ k) :
    0 < a k :=
  (h.2.2.1 k hk).1

theorem b_pos_of_pos {a b c : ℕ → ℝ} (h : IsSPPAParamSeq a b c) {k : ℕ} (hk : 1 ≤ k) :
    0 < b k :=
  (h.2.2.1 k hk).2

theorem mul_ab_pos_of_pos {a b c : ℕ → ℝ} (h : IsSPPAParamSeq a b c) {k : ℕ} (hk : 1 ≤ k) :
    0 < a k * b k :=
  mul_pos (h.a_pos_of_pos hk) (h.b_pos_of_pos hk)

end IsSPPAParamSeq

section DiscreteLyapunovDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete-time Lyapunov function
`E(k) = A k * ((f (x k)).toReal - (f xStar).toReal) + (1 / 2) * normL L (z k - xStar) ^ 2`. -/
def discreteLyapunov (L : H →L[ℝ] H) (f : H → EReal) (A : ℕ → ℝ) (x z : ℕ → H)
    (xStar : H) (k : ℕ) : ℝ :=
  A k * ((f (x k)).toReal - (f xStar).toReal) + (1 / 2 : ℝ) * normL L (z k - xStar) ^ 2

/-- Definitional formula for `Papers.arxiv_2412_09077.discreteLyapunov`. -/
theorem discreteLyapunov_def (L : H →L[ℝ] H) (f : H → EReal) (A : ℕ → ℝ) (x z : ℕ → H)
    (xStar : H) (k : ℕ) :
    discreteLyapunov L f A x z xStar k =
      A k * ((f (x k)).toReal - (f xStar).toReal) + (1 / 2 : ℝ) * normL L (z k - xStar) ^ 2 :=
  (rfl)

/-- Nonnegativity of `Papers.arxiv_2412_09077.discreteLyapunov` when `0 ≤ A k`, `f (x k) ≠ ⊤`,
and `xStar ∈ minimizerSet f`. -/
theorem discreteLyapunov_nonneg (L : H →L[ℝ] H) {f : H → EReal} (hf : IsClosedProperConvex f)
    {A : ℕ → ℝ} {x z : ℕ → H} {xStar : H} (hxStar : xStar ∈ minimizerSet f) {k : ℕ}
    (hAk : 0 ≤ A k) (hxk : f (x k) ≠ ⊤) :
    0 ≤ discreteLyapunov L f A x z xStar k := by
  rw [discreteLyapunov_def, minimizer_toReal_eq_minValue hxStar]
  have hgap : 0 ≤ (f (x k)).toReal - minValue f :=
    sub_minValue_nonneg hf.isProper ⟨xStar, hxStar⟩ hxk
  exact add_nonneg (mul_nonneg hAk hgap) (by positivity)

/-- Zero-step evaluation of `Papers.arxiv_2412_09077.discreteLyapunov` for SPPA sequences. -/
theorem discreteLyapunov_zero_sppa (L : H →L[ℝ] H) (f : H → EReal) (A a b c : ℕ → ℝ)
    (x₀ xStar : H) :
    discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar 0 =
      A 0 * ((f x₀).toReal - (f xStar).toReal) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 := by
  rw [discreteLyapunov_def, sppaX_zero, sppaZ_zero]

end DiscreteLyapunovDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Finiteness of SPPA iterates `f (sppaX L f a b c x₀ k) ≠ ⊤` under `IsSPPAParamSeq` and
`f x₀ ≠ ⊤`. -/
theorem sppaX_ne_top_of_param {L : H →L[ℝ] H} {f : H → EReal} (hL : IsPosDefOp L)
    (hf : IsClosedProperConvex f) {a b c : ℕ → ℝ} (hparam : IsSPPAParamSeq a b c)
    {x₀ : H} (hx₀ : f x₀ ≠ ⊤) (k : ℕ) :
    f (sppaX L f a b c x₀ k) ≠ ⊤ := by
  cases k with
  | zero => simpa [sppaX_zero] using hx₀
  | succ k =>
    exact apply_sppaX_succ_ne_top hL hf x₀ (hparam.b_nonneg k) (hparam.c_pos k)

/-- **Single-step discrete Lyapunov difference bound for SPPA.** For a single index `k : ℕ`
satisfying `0 ≤ a k`, `0 ≤ b k`, `0 < c k`, `A k = a k * b k`, `0 ≤ A (k + 1) - A k`, and
`f (x k) ≠ ⊤`,
`E(k + 1) - E(k) ≤ (-a k * c k + a k ^ 2 / 2) * ‖∇̃f(x_{k+1})‖_{L⁻¹}² +`
`(A (k + 1) - A k - a k) * ⟪∇̃f(x_{k+1}), x_{k+1} - xStar⟫`. -/
theorem discreteLyapunov_succ_sub_le {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {a b c : ℕ → ℝ} {A : ℕ → ℝ}
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ minimizerSet f) {k : ℕ}
    (ha : 0 ≤ a k) (hb : 0 ≤ b k) (hc : 0 < c k)
    (hAk : A k = a k * b k) (hA_mono : 0 ≤ A (k + 1) - A k)
    (hxk : f (sppaX L f a b c x₀ k) ≠ ⊤) :
    discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar (k + 1) -
        discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar k ≤
      (-a k * c k + a k ^ 2 / 2) *
          normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2 +
        (A (k + 1) - A k - a k) *
          ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ := by
  set x := sppaX L f a b c x₀
  set z := sppaZ L f a b c x₀
  set g := sppaSubgrad L f a b c x₀ k
  have hg_mem : g ∈ TauCeti.subdifferential (innerₗ H) f (x (k + 1)) :=
    sppaSubgrad_mem_subdifferential hL hf x₀ hb hc
  have hsub_xk := toReal_sub_toReal_le_inner_of_mem_subdifferential hg_mem hxk
  have hsub_xStar := toReal_sub_toReal_le_inner_of_mem_subdifferential hg_mem
    (minimizer_apply_ne_top hf.isProper hxStar)
  have hAk_nn : 0 ≤ A k := by rw [hAk]; exact mul_nonneg ha hb
  have h1 : A k * ((f (x (k + 1))).toReal - (f (x k)).toReal) ≤
      A k * ⟪g, x (k + 1) - x k⟫_ℝ := mul_le_mul_of_nonneg_left hsub_xk hAk_nn
  have h2 : (A (k + 1) - A k) * ((f (x (k + 1))).toReal - (f xStar).toReal) ≤
      (A (k + 1) - A k) * ⟪g, x (k + 1) - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hsub_xStar hA_mono
  have hsplit : discreteLyapunov L f A x z xStar (k + 1) - discreteLyapunov L f A x z xStar k =
      A k * ((f (x (k + 1))).toReal - (f (x k)).toReal) +
        (A (k + 1) - A k) * ((f (x (k + 1))).toReal - (f xStar).toReal) +
        ((1 / 2 : ℝ) * normL L (z (k + 1) - xStar) ^ 2 -
          (1 / 2 : ℝ) * normL L (z k - xStar) ^ 2) := by
    simp only [discreteLyapunov_def]; ring
  have hquad := half_normL_sub_sq_sub_eq_add hL.isPositive (z (k + 1)) (z k) xStar
  have hz_step : z (k + 1) - z k = -(a k) • posDefInv L hL g :=
    sppaZ_succ_sub_eq hL f a b c x₀ k
  have hnorm_step : (1 / 2 : ℝ) * normL L (z (k + 1) - z k) ^ 2 =
      (a k ^ 2 / 2) * normL (posDefInv L hL) g ^ 2 := by
    rw [hz_step, normL_smul, abs_neg, abs_of_nonneg ha, mul_pow,
      normL_posDefInv_apply hL g]
    ring
  have hinner_step : innerL L (z (k + 1) - z k) (z k - xStar) =
      -a k * ⟪g, z k - xStar⟫_ℝ := by
    rw [hz_step, innerL_smul_left, innerL_posDefInv_left]
  have hzk_eq : z k - xStar =
      b k • (x (k + 1) - x k) + c k • posDefInv L hL g + (x (k + 1) - xStar) := by
    have hz0 := sppaZ_eq hL f a b c x₀ hb hc
    change z k = b k • (x (k + 1) - x k) + c k • posDefInv L hL g + x (k + 1) at hz0
    rw [hz0]
    abel
  have hgg : ⟪g, posDefInv L hL g⟫_ℝ = normL (posDefInv L hL) g ^ 2 := by
    rw [real_inner_comm, normL_sq (isPosDefOp_posDefInv hL).isPositive g]
  have hinner_expand : ⟪g, z k - xStar⟫_ℝ =
      b k * ⟪g, x (k + 1) - x k⟫_ℝ + c k * normL (posDefInv L hL) g ^ 2 +
        ⟪g, x (k + 1) - xStar⟫_ℝ := by
    rw [hzk_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hgg]
  have h_ab : -a k * ⟪g, z k - xStar⟫_ℝ =
      -A k * ⟪g, x (k + 1) - x k⟫_ℝ - a k * c k * normL (posDefInv L hL) g ^ 2 -
        a k * ⟪g, x (k + 1) - xStar⟫_ℝ := by
    rw [hinner_expand]
    linear_combination ⟪g, x (k + 1) - x k⟫_ℝ * hAk
  linarith [hsplit, h1, h2, hquad, hnorm_step, hinner_step, h_ab]

/-- **Monotonicity of the discrete Lyapunov sequence.** Under the SPPA rate conditions
`A k = a k * b k`, `0 ≤ A (k + 1) - A k ≤ a k`, and `a k / 2 ≤ c k`, the discrete Lyapunov
sequence `discreteLyapunov L f A (sppaX ...) (sppaZ ...) xStar` is antitone at every
minimizer `xStar ∈ minimizerSet f`. -/
theorem antitone_discreteLyapunov {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {a b c A : ℕ → ℝ}
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) {x₀ : H} (hx₀ : f x₀ ≠ ⊤)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) :
    Antitone (discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := discreteLyapunov_succ_sub_le hL hf x₀ hxStar
    (hparam.a_nonneg k) (hparam.b_nonneg k) (hparam.c_pos k) (hA k) (hA_mono k)
    (sppaX_ne_top_of_param hL hf hparam hx₀ k)
  have hnorm_coef : -a k * c k + a k ^ 2 / 2 ≤ 0 := by
    have hc := mul_le_mul_of_nonneg_left (hc_ge k) (hparam.a_nonneg k)
    linarith
  have hinner_nonneg : 0 ≤ ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ := by
    have hmem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ (hparam.b_nonneg k)
      (hparam.c_pos k)
    have hsub := toReal_sub_toReal_le_inner_of_mem_subdifferential hmem
      (minimizer_apply_ne_top hf.isProper hxStar)
    have hgap := sub_minValue_nonneg hf.isProper ⟨xStar, hxStar⟩
      (apply_sppaX_succ_ne_top (a := a) hL hf x₀ (hparam.b_nonneg k) (hparam.c_pos k))
    rw [minimizer_toReal_eq_minValue hxStar] at hsub
    exact hgap.trans hsub
  have hterm1 : (-a k * c k + a k ^ 2 / 2) *
      normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hnorm_coef (sq_nonneg _)
  have hterm2 : (A (k + 1) - A k - a k) *
      ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hA_le k)) hinner_nonneg
  linarith

/-- **Last-iterate $O(1 / A_k)$ convergence rate of SPPA.** Under `hparam : IsSPPAParamSeq a b c`,
`A k = a k * b k`, `0 ≤ A (k + 1) - A k ≤ a k`, and `a k / 2 ≤ c k`, for all `k ≥ 1`,
`(f (sppaX L f a b c x₀ k)).toReal - minValue f ≤
  (A 0 / A k) * ((f x₀).toReal - minValue f) + distL L x₀ (minimizerSet f) ^ 2 / (2 * A k)`. -/
theorem sppa_rate_bound {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {a b c A : ℕ → ℝ} (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (f (sppaX L f a b c x₀ k)).toReal - minValue f ≤
      (A 0 / A k) * ((f x₀).toReal - minValue f) +
        distL L x₀ (minimizerSet f) ^ 2 / (2 * A k) := by
  have hAk_pos : 0 < A k := by rw [hA k]; exact hparam.mul_ab_pos_of_pos hk
  have hfor : ∀ xStar ∈ minimizerSet f,
      (f (sppaX L f a b c x₀ k)).toReal - minValue f ≤
        (A 0 / A k) * ((f x₀).toReal - minValue f) +
          (2 * A k)⁻¹ * normL L (x₀ - xStar) ^ 2 := fun xStar hxStar ↦ by
    have hanti := antitone_discreteLyapunov hL hf hparam hA hA_mono hA_le hc_ge hx₀ hxStar
      (Nat.zero_le k)
    rw [discreteLyapunov_zero_sppa, discreteLyapunov_def,
      minimizer_toReal_eq_minValue hxStar] at hanti
    have hz_nn : 0 ≤ (1 / 2 : ℝ) * normL L (sppaZ L f a b c x₀ k - xStar) ^ 2 := by positivity
    have hle : A k * ((f (sppaX L f a b c x₀ k)).toReal - minValue f) ≤
        A 0 * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 := by
      linarith
    calc (f (sppaX L f a b c x₀ k)).toReal - minValue f
        = (A k * ((f (sppaX L f a b c x₀ k)).toReal - minValue f)) / A k := by
          field_simp [hAk_pos.ne']
      _ ≤ (A 0 * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2) / A k :=
          div_le_div_of_nonneg_right hle hAk_pos.le
      _ = (A 0 / A k) * ((f x₀).toReal - minValue f) +
            (2 * A k)⁻¹ * normL L (x₀ - xStar) ^ 2 := by
          field_simp [hAk_pos.ne']
  have hinf := le_add_mul_distL_sq_of_forall hΩ (by positivity) hfor
  refine hinf.trans_eq ?_
  rw [inv_mul_eq_div]

private lemma sppa_dissipation_terms_nonneg {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {a b c A : ℕ → ℝ}
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) {x₀ : H} (hx₀ : f x₀ ≠ ⊤)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) (k : ℕ) :
    0 ≤ (a k + A k - A (k + 1)) *
        ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ ∧
      0 ≤ (a k * c k - a k ^ 2 / 2) *
        normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2 ∧
      (a k + A k - A (k + 1)) *
          ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ +
        (a k * c k - a k ^ 2 / 2) *
          normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2 ≤
        discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar k -
          discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar (k + 1) := by
  have hmem := sppaSubgrad_mem_subdifferential (a := a) hL hf x₀ (hparam.b_nonneg k)
    (hparam.c_pos k)
  have hsub := toReal_sub_toReal_le_inner_of_mem_subdifferential hmem
    (minimizer_apply_ne_top hf.isProper hxStar)
  have hgap := sub_minValue_nonneg hf.isProper ⟨xStar, hxStar⟩
    (apply_sppaX_succ_ne_top (a := a) hL hf x₀ (hparam.b_nonneg k) (hparam.c_pos k))
  rw [minimizer_toReal_eq_minValue hxStar] at hsub
  have hinner_nn : 0 ≤ ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ :=
    hgap.trans hsub
  have hc1 : 0 ≤ a k + A k - A (k + 1) := by linarith [hA_le k]
  have hc2 : 0 ≤ a k * c k - a k ^ 2 / 2 := by
    have hc := mul_le_mul_of_nonneg_left (hc_ge k) (hparam.a_nonneg k)
    linarith
  have hstep := discreteLyapunov_succ_sub_le hL hf x₀ hxStar
    (hparam.a_nonneg k) (hparam.b_nonneg k) (hparam.c_pos k) (hA k) (hA_mono k)
    (sppaX_ne_top_of_param hL hf hparam hx₀ k)
  refine ⟨mul_nonneg hc1 hinner_nn, mul_nonneg hc2 (sq_nonneg _), ?_⟩
  linarith

/-- **Subgradient inner-product summability for SPPA.** For every `xStar ∈ minimizerSet f`,
`k ↦ (a k + A k - A (k + 1)) * ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ`
is summable with sum bounded by
`A 0 * ((f x₀).toReal - minValue f) + (1 / 2) * normL L (x₀ - xStar) ^ 2`. -/
theorem summable_and_tsum_sppa_inner_le {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) {a b c A : ℕ → ℝ}
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) {x₀ : H} (hx₀ : f x₀ ≠ ⊤)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) :
    Summable (fun k ↦ (a k + A k - A (k + 1)) *
        ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ) ∧
      (∑' k, (a k + A k - A (k + 1)) *
          ⟪sppaSubgrad L f a b c x₀ k, sppaX L f a b c x₀ (k + 1) - xStar⟫_ℝ) ≤
        A 0 * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 := by
  have hE_nn : ∀ k,
      0 ≤ discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar k := fun k ↦
    discreteLyapunov_nonneg (A := A) (x := sppaX L f a b c x₀) (z := sppaZ L f a b c x₀) (k := k)
      L hf hxStar (by rw [hA k]; exact mul_nonneg (hparam.a_nonneg k) (hparam.b_nonneg k))
      (sppaX_ne_top_of_param hL hf hparam hx₀ k)
  have hres := antitone_and_summable_of_le_sub_succ hE_nn
    (fun k ↦ (sppa_dissipation_terms_nonneg hL hf hparam hA hA_mono hA_le hc_ge hx₀ hxStar k).1)
    (fun k ↦ by
      have h := sppa_dissipation_terms_nonneg hL hf hparam hA hA_mono hA_le hc_ge hx₀ hxStar k
      linarith [h.2.1, h.2.2])
  refine ⟨hres.2.2.1, ?_⟩
  have hE0 := hres.2.2.2.1
  rwa [discreteLyapunov_zero_sppa, minimizer_toReal_eq_minValue hxStar] at hE0

/-- **Dual `L⁻¹`-weighted subgradient norm-squared summability for SPPA.** Under the SPPA rate
conditions, `k ↦ (a k * c k - a k ^ 2 / 2) * normL (posDefInv L hL) (sppaSubgrad ... k) ^ 2` is
summable with sum bounded by
`A 0 * ((f x₀).toReal - minValue f) + (1 / 2) * distL L x₀ (minimizerSet f) ^ 2`. -/
theorem summable_and_tsum_sppa_subgrad_normL_sq_le {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {a b c A : ℕ → ℝ} (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) :
    Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) *
        normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2) ∧
      (∑' k, (a k * c k - a k ^ 2 / 2) *
          normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2) ≤
        A 0 * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * distL L x₀ (minimizerSet f) ^ 2 := by
  have hfor : ∀ xStar ∈ minimizerSet f,
      Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) *
          normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2) ∧
        (∑' k, (a k * c k - a k ^ 2 / 2) *
            normL (posDefInv L hL) (sppaSubgrad L f a b c x₀ k) ^ 2) ≤
          A 0 * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * normL L (x₀ - xStar) ^ 2 :=
    fun xStar hxStar ↦ by
      have hE_nn : ∀ k,
          0 ≤ discreteLyapunov L f A (sppaX L f a b c x₀) (sppaZ L f a b c x₀) xStar k :=
        fun k ↦ discreteLyapunov_nonneg (A := A) (x := sppaX L f a b c x₀)
          (z := sppaZ L f a b c x₀) (k := k) L hf hxStar
          (by rw [hA k]; exact mul_nonneg (hparam.a_nonneg k) (hparam.b_nonneg k))
          (sppaX_ne_top_of_param hL hf hparam hx₀ k)
      have hres := antitone_and_summable_of_le_sub_succ hE_nn
        (fun k ↦ (sppa_dissipation_terms_nonneg hL hf hparam hA hA_mono hA_le hc_ge hx₀
          hxStar k).2.1)
        (fun k ↦ by
          have h := sppa_dissipation_terms_nonneg hL hf hparam hA hA_mono hA_le hc_ge hx₀
            hxStar k
          linarith [h.1, h.2.2])
      refine ⟨hres.2.2.1, ?_⟩
      have hE0 := hres.2.2.2.1
      rwa [discreteLyapunov_zero_sppa, minimizer_toReal_eq_minValue hxStar] at hE0
  have ⟨x₀Star, hx₀Star⟩ := hΩ
  refine ⟨(hfor x₀Star hx₀Star).1, le_add_mul_distL_sq_of_forall hΩ (by positivity)
    (fun xStar hxStar ↦ (hfor xStar hxStar).2)⟩

/-- **Unweighted subgradient norm-squared summability when `L = id`.** Specialization of
`Papers.arxiv_2412_09077.summable_and_tsum_sppa_subgrad_normL_sq_le` to
`L = ContinuousLinearMap.id ℝ H`. -/
theorem summable_and_tsum_sppa_subgrad_norm_sq_le_id {f : H → EReal}
    (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {a b c A : ℕ → ℝ} (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) :
    Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) *
        ‖sppaSubgrad (ContinuousLinearMap.id ℝ H) f a b c x₀ k‖ ^ 2) ∧
      (∑' k, (a k * c k - a k ^ 2 / 2) *
          ‖sppaSubgrad (ContinuousLinearMap.id ℝ H) f a b c x₀ k‖ ^ 2) ≤
        A 0 * ((f x₀).toReal - minValue f) +
          (1 / 2 : ℝ) * distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2 := by
  have h := summable_and_tsum_sppa_subgrad_normL_sq_le isPosDefOp_id hf hΩ hparam hA
    hA_mono hA_le hc_ge hx₀
  simpa only [posDefInv_id, normL_id] using h

/-- **Counterexample to the unweighted subgradient-norm sum inequality for `L ≠ I`.** On
`H = ℝ` with `L = 8 • id`, `f(x) = 4 x²`, `x₀ = 1`, `a_k = 1`, `b₀ = 0`, `b_k = 1` (`k ≥ 1`),
`c_k = 1`, all SPPA rate hypotheses hold, the unweighted series is summable, and its sum strictly
exceeds `A 0 * ((f x₀).toReal - minValue f) + (1 / 2) * distL L x₀ (minimizerSet f) ^ 2`. -/
theorem counterexample_sppa_tsum_unweighted_norm :
    let L : ℝ →L[ℝ] ℝ := (8 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → EReal := fun x ↦ ((4 * x ^ 2 : ℝ) : EReal)
    let x₀ : ℝ := 1
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let c : ℕ → ℝ := fun _ ↦ 1
    let A : ℕ → ℝ := fun k ↦ a k * b k
    IsPosDefOp L ∧ IsClosedProperConvex f ∧ (minimizerSet f).Nonempty ∧ f x₀ ≠ ⊤ ∧
      IsSPPAParamSeq a b c ∧ (∀ k, A k = a k * b k) ∧ (∀ k, 0 ≤ A (k + 1) - A k) ∧
      (∀ k, A (k + 1) - A k ≤ a k) ∧ (∀ k, a k / 2 ≤ c k) ∧
      Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) *
        ‖sppaSubgrad L f a b c x₀ k‖ ^ 2) ∧
      A 0 * ((f x₀).toReal - minValue f) + (1 / 2 : ℝ) * distL L x₀ (minimizerSet f) ^ 2 <
        ∑' k, (a k * c k - a k ^ 2 / 2) * ‖sppaSubgrad L f a b c x₀ k‖ ^ 2 := by
  intro L f x₀ a b c A
  have hL : IsPosDefOp L := isPosDefOp_id.smul (by norm_num)
  have hf : IsClosedProperConvex f :=
    isClosedProperConvex_coe (continuous_const.mul (continuous_pow 2))
      ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ by
        simp only [smul_eq_mul]
        nlinarith [sq_nonneg (x - y), mul_nonneg hs ht]⟩
  have h0_min : (0 : ℝ) ∈ minimizerSet f := by
    rw [mem_minimizerSet_iff]
    intro y
    change ((4 * (0 : ℝ) ^ 2 : ℝ) : EReal) ≤ ((4 * y ^ 2 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    norm_num; positivity
  have hΩ : (minimizerSet f).Nonempty := ⟨0, h0_min⟩
  have hx₀ : f x₀ ≠ ⊤ := EReal.coe_ne_top _
  have hparam : IsSPPAParamSeq a b c := by
    refine ⟨by norm_num [a], by norm_num [b], fun k hk ↦ ?_, fun k ↦ by norm_num [c]⟩
    have hk0 : k ≠ 0 := by omega
    simp [a, b, hk0]
  have hA : ∀ k, A k = a k * b k := fun _ ↦ rfl
  have hA_mono : ∀ k, 0 ≤ A (k + 1) - A k := fun k ↦ by
    cases k with
    | zero => norm_num [A, a, b]
    | succ k => norm_num [A, a, b]
  have hA_le : ∀ k, A (k + 1) - A k ≤ a k := fun k ↦ by
    cases k with
    | zero => norm_num [A, a, b]
    | succ k => norm_num [A, a, b]
  have hc_ge : ∀ k, a k / 2 ≤ c k := fun _ ↦ by norm_num [a, c]
  have hinv_eq : ∀ g : ℝ, posDefInv L hL g = (8 : ℝ)⁻¹ * g := fun g ↦ by
    apply (hL.equiv).injective
    simp only [IsPosDefOp.equiv_apply, apply_posDefInv]
    change g = (8 : ℝ) * ((8 : ℝ)⁻¹ * g)
    ring
  have hnormL_inv : ∀ g : ℝ, normL (posDefInv L hL) g ^ 2 = (1 / 8 : ℝ) * ‖g‖ ^ 2 := fun g ↦ by
    rw [normL_sq (isPosDefOp_posDefInv hL).isPositive g, hinv_eq g, Real.inner_apply,
      Real.norm_eq_abs, sq_abs]
    ring
  have hL_sum := summable_and_tsum_sppa_subgrad_normL_sq_le hL hf hΩ hparam hA hA_mono hA_le hc_ge
    hx₀
  have hsum : Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) *
      ‖sppaSubgrad L f a b c x₀ k‖ ^ 2) := by
    have h8 := hL_sum.1.mul_left 8
    refine h8.congr fun k ↦ ?_
    rw [hnormL_inv]
    ring
  have hxt0 : sppaXtilde L f a b c x₀ 0 = 1 := by
    rw [sppaXtilde_def, sppaZ_zero, sppaX_zero]
    simp [x₀, b]
  have hx1 : (1 / 2 : ℝ) = sppaX L f a b c x₀ 1 := by
    rw [sppaX_succ, eq_precondProx_iff_mem_subdifferential hL hf (by norm_num [b, c])]
    rw [hxt0, TauCeti.mem_subdifferential_coe_iff]
    intro z
    simp only [b, c, ite_true, zero_add, div_one, inv_one, innerₗ_apply_apply,
      Real.inner_apply, smul_eq_mul, L, smul_apply, ContinuousLinearMap.id_apply]
    nlinarith [sq_nonneg (2 * z - 1)]
  have hg0 : sppaSubgrad L f a b c x₀ 0 = 4 := by
    rw [sppaSubgrad_def, ← hx1, hxt0]
    simp [b, c, L]
    norm_num
  have hterm0 : (a 0 * c 0 - a 0 ^ 2 / 2) * ‖sppaSubgrad L f a b c x₀ 0‖ ^ 2 = 8 := by
    rw [hg0]
    norm_num [a, c]
  have hle_tsum : 8 ≤ ∑' k, (a k * c k - a k ^ 2 / 2) * ‖sppaSubgrad L f a b c x₀ k‖ ^ 2 := by
    have hnn : ∀ k, 0 ≤ (a k * c k - a k ^ 2 / 2) * ‖sppaSubgrad L f a b c x₀ k‖ ^ 2 := fun k ↦
      mul_nonneg (by norm_num [a, c]) (sq_nonneg _)
    calc (8 : ℝ) = (a 0 * c 0 - a 0 ^ 2 / 2) * ‖sppaSubgrad L f a b c x₀ 0‖ ^ 2 := hterm0.symm
      _ ≤ ∑' k, (a k * c k - a k ^ 2 / 2) * ‖sppaSubgrad L f a b c x₀ k‖ ^ 2 :=
        hsum.le_tsum 0 (fun k _ ↦ hnn k)
  have hrhs_le : A 0 * ((f x₀).toReal - minValue f) +
      (1 / 2 : ℝ) * distL L x₀ (minimizerSet f) ^ 2 ≤ 4 := by
    have hA0 : A 0 = 0 := by norm_num [A, a, b]
    have hdist_le : distL L x₀ (minimizerSet f) ^ 2 ≤ normL L (x₀ - 0) ^ 2 :=
      distL_sq_le_normL_sub_sq L x₀ h0_min
    have hnorm8 : normL L (x₀ - 0) ^ 2 = 8 := by
      rw [normL_sq hL.isPositive]
      simp [L, x₀]
    rw [hA0, zero_mul, zero_add]
    linarith
  exact ⟨hL, hf, hΩ, hx₀, hparam, hA, hA_mono, hA_le, hc_ge, hsum,
    lt_of_le_of_lt hrhs_le (lt_of_lt_of_le (by norm_num) hle_tsum)⟩

end SPPALyapunov

end Papers.arxiv_2412_09077
