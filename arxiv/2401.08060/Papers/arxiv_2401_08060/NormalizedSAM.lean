module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Hoang-Chau Luong, Boris S.
   Mordukhovich, Dat Ba Tran, "Fundamental Convergence Analysis of Sharpness-Aware
   Minimization", arXiv:2401.08060, https://arxiv.org/abs/2401.08060. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_08060/README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2401_08060.Algorithms
public import Papers.arxiv_2401_08060.DescentConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Convergence of Normalized SAM and Absolute-Error Inexact Gradient Descent

Convergence analysis of Inexact Gradient Descent (`IGD`) with absolute errors and normalized
variants of Sharpness-Aware Minimization (`SAM`, `RSAM`, `VaSSO`, `F-SAM`) for `arXiv:2401.08060`
(*Fundamental Convergence Analysis of Sharpness-Aware Minimization* by Pham Duy Khanh, Hoang-Chau
Luong, Boris S. Mordukhovich, and Dat Ba Tran), proved under standard Lean axioms.

## Main declarations

- **Absolute-error IGD convergence (`Theorem 3.3`, `Appendix C.2`)**:
  - `Papers.arxiv_2401_08060.convergence_IGD_part_i`,
    `Papers.arxiv_2401_08060.convergence_IGD_part_ii`,
    `Papers.arxiv_2401_08060.convergence_IGD_part_iii`,
    `Papers.arxiv_2401_08060.convergence_IGD_global_min`
- **Constant-error counterexample (`Example 3.4`, `Appendix A.2`)**:
  - `Papers.arxiv_2401_08060.constErrorIGDSeq1D`,
    `Papers.arxiv_2401_08060.constErrorIGDSeq1D_zero`,
    `Papers.arxiv_2401_08060.constErrorIGDSeq1D_succ`,
    `Papers.arxiv_2401_08060.example_const_error_igd_nonstationary`
- **General normalized SAM framework (`Corollary 3.5`, `Appendix C.5`, `Remark D.1`)**:
  - `Papers.arxiv_2401_08060.coro_general_part_i`,
    `Papers.arxiv_2401_08060.coro_general_part_ii`,
    `Papers.arxiv_2401_08060.coro_general_part_iii`,
    `Papers.arxiv_2401_08060.coro_general_global_min`
  - `Papers.arxiv_2401_08060.sam_convergence`,
    `Papers.arxiv_2401_08060.rsam_convergence`,
    `Papers.arxiv_2401_08060.vasso_convergence`,
    `Papers.arxiv_2401_08060.fsam_convergence`

## Source correspondence

- `neurips_2024.tex` (`arXiv:2401.08060`):
  - Section 3.2 Theorem 3.3 and Appendix C.2:
    `convergence_IGD_part_i`, `convergence_IGD_part_ii`, `convergence_IGD_part_iii`,
    `convergence_IGD_global_min`.
  - Section 3.2 Example 3.4 and Appendix A.2:
    `constErrorIGDSeq1D`, `example_const_error_igd_nonstationary`.
  - Section 3.2 Corollary 3.5 and Appendix C.5:
    `coro_general_part_i`, `coro_general_part_ii`, `coro_general_part_iii`,
    `coro_general_global_min`.
  - Appendix D Remark D.1:
    `sam_convergence`, `rsam_convergence`, `vasso_convergence`, `fsam_convergence`.
  - See `Papers/arxiv_2401_08060/NormalizedRemarks.lean` for Remarks 3.6, E.2, E.3 and the
    joint non-vacuity witness.

## Formalization Notes

- Theorem 3.3 writes `t_k \varepsilon_k` for `t_i \varepsilon_i` and
  Appendix C.2 omits the factor `c₂` in `u_k - u_{k+1}` (benign typos documented in
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_08060

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

/-! ### `limsup` bounds and Theorem 3.3 (`IGD` with absolute errors) -/

private lemma limsup_ereal_lt_of_eventually_le {ε : ℕ → ℝ} {K B : ℝ} (hKB : K < B)
    (hε : ∀ᶠ k in atTop, ε k ≤ K) :
    Filter.limsup (fun k ↦ (ε k : EReal)) atTop < (B : EReal) := by
  have hle : Filter.limsup (fun k ↦ (ε k : EReal)) atTop ≤ (K : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (hε.mono fun _ hk ↦ EReal.coe_le_coe_iff.2 hk)
  exact hle.trans_lt (EReal.coe_lt_coe_iff.2 hKB)

private lemma limsup_ereal_lt_two_of_eventually_le {ε : ℕ → ℝ} {K : ℝ} (hK : K < 2)
    (hε : ∀ᶠ k in atTop, ε k ≤ K) :
    Filter.limsup (fun k ↦ (ε k : EReal)) atTop < 2 :=
  limsup_ereal_lt_of_eventually_le hK hε

private lemma exists_eventually_le_lt_of_limsup_lt {ε : ℕ → ℝ} {B : ℝ}
    (hlim : Filter.limsup (fun k ↦ (ε k : EReal)) atTop < (B : EReal)) :
    ∃ M : ℝ, M < B ∧ ∀ᶠ k in atTop, ε k ≤ M := by
  let L₀ : EReal := Filter.limsup (fun k ↦ (ε k : EReal)) atTop
  have hM : ∃ M : ℝ, M < B ∧ L₀ < (M : EReal) := by
    cases hL : L₀ with
    | bot => exact ⟨B - 1, by linarith, hL ▸ EReal.bot_lt_coe _⟩
    | top =>
      exfalso
      have htop : (⊤ : EReal) < (B : EReal) := hL ▸ hlim
      exact not_le_of_gt htop le_top
    | coe r =>
      have hr : r < B := EReal.coe_lt_coe_iff.1 (hL ▸ hlim)
      refine ⟨(r + B) / 2, by linarith, ?_⟩
      exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨M, hMB, hLM⟩ := hM
  have hev := Filter.eventually_lt_of_limsup_lt (f := atTop) (u := fun k ↦ (ε k : EReal)) hLM
  exact ⟨M, hMB, hev.mono fun _ hk ↦ (EReal.coe_lt_coe_iff.1 hk).le⟩

private lemma igd_quad_step_bound {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1LipschitzGrad L f) {t ε : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIGDSeq f t ε x g) (k : ℕ) (hLt : L * t k ≤ 1) :
    f (x (k + 1)) ≤ f (x k) -
      (t k / 2) * (2 - L * t k - ε k + L * t k * ε k) * ‖gradient f (x k)‖ ^ 2 +
      t k * ε k * ((1 - L * t k) / 2 + L * t k * ε k / 2) := by
  rcases isIGDSeq_iff.1 hseq with ⟨ht, _, hstep, herr⟩
  have hdesc := hf.satisfiesDescentCondition.apply_le (x k) (x (k + 1))
  have hdiff : x (k + 1) - x k = -(t k • g k) := by rw [hstep k, sub_sub_cancel_left]
  rw [hdiff] at hdesc
  have hinner_neg : ⟪gradient f (x k), -(t k • g k)⟫ = -t k * ⟪gradient f (x k), g k⟫ := by
    rw [inner_neg_right, inner_smul_right]; ring
  have hnorm_neg : ‖-(t k • g k)‖ ^ 2 = t k ^ 2 * ‖g k‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (ht k).le, mul_pow]
  rw [hinner_neg, hnorm_neg] at hdesc
  have hgk_sq : ‖g k‖ ^ 2 =
      2 * ⟪gradient f (x k), g k⟫ + ‖g k - gradient f (x k)‖ ^ 2 - ‖gradient f (x k)‖ ^ 2 := by
    have heq := norm_sub_sq_real (g k) (gradient f (x k))
    rw [real_inner_comm] at heq
    linarith
  have hprod : -(ε k) * ‖gradient f (x k)‖ + ‖gradient f (x k)‖ ^ 2 ≤
      ⟪gradient f (x k), g k⟫ := by
    have hsplit : ⟪gradient f (x k), g k⟫ =
        ⟪gradient f (x k), g k - gradient f (x k)⟫ + ‖gradient f (x k)‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hcs : -(‖gradient f (x k)‖ * ‖g k - gradient f (x k)‖) ≤
        ⟪gradient f (x k), g k - gradient f (x k)⟫ := by
      have h1 := abs_real_inner_le_norm (gradient f (x k)) (g k - gradient f (x k))
      linarith [(abs_le.1 h1).1]
    have herr_mul : ‖gradient f (x k)‖ * ‖g k - gradient f (x k)‖ ≤
        ε k * ‖gradient f (x k)‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (herr k) (norm_nonneg _)
    linarith
  have h1m : 0 ≤ t k * (1 - L * t k) := mul_nonneg (ht k).le (sub_nonneg.2 hLt)
  have hmul1 : -t k * ⟪gradient f (x k), g k⟫ + (L / 2) * (t k ^ 2 * ‖g k‖ ^ 2) =
      -(t k * (1 - L * t k)) * ⟪gradient f (x k), g k⟫ +
        (L * t k ^ 2 / 2) * (‖g k - gradient f (x k)‖ ^ 2 - ‖gradient f (x k)‖ ^ 2) := by
    rw [hgk_sq]; ring
  have hmul2 : -(t k * (1 - L * t k)) * ⟪gradient f (x k), g k⟫ ≤
      -(t k * (1 - L * t k)) * (-(ε k) * ‖gradient f (x k)‖ + ‖gradient f (x k)‖ ^ 2) := by
    nlinarith [hprod, h1m]
  have hnorm_half : ‖gradient f (x k)‖ ≤ (1 + ‖gradient f (x k)‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖gradient f (x k)‖ - 1)]
  have hcoeff_nn : 0 ≤ t k * (1 - L * t k) * ε k :=
    mul_nonneg h1m (isIGDSeq_iff.1 hseq |>.2.1 k).le
  have herr_sq : ‖g k - gradient f (x k)‖ ^ 2 ≤ ε k ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (herr k) 2
  have hmul3 : (L * t k ^ 2 / 2) * (‖g k - gradient f (x k)‖ ^ 2 - ‖gradient f (x k)‖ ^ 2) ≤
      (L * t k ^ 2 / 2) * (ε k ^ 2 - ‖gradient f (x k)‖ ^ 2) := by
    have hLnn : 0 ≤ L * t k ^ 2 / 2 := by positivity [hf.pos]
    nlinarith [herr_sq, hLnn]
  have hmul4 : t k * (1 - L * t k) * ε k * ‖gradient f (x k)‖ ≤
      t k * (1 - L * t k) * ε k * ((1 + ‖gradient f (x k)‖ ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hnorm_half hcoeff_nn
  linarith [hdesc, hmul1, hmul2, hmul3, hmul4]

private lemma igd_descent_constants {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1LipschitzGrad L f) {t ε : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIGDSeq f t ε x g) (ht_lim : Tendsto t atTop (𝓝 0))
    (hε_limsup : Filter.limsup (fun k ↦ (ε k : EReal)) atTop < 2) :
    ∃ c₁ > 0, ∃ c₂ ∈ Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
      L * t k < 1 ∧
      f (x (k + 1)) + c₁ * t k * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) + c₂ * t k * ε k := by
  obtain ⟨M₀, hM₀_lt, hM₀_ev⟩ := exists_eventually_le_lt_of_limsup_lt hε_limsup
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hM_lt : M < 2 := max_lt zero_lt_two hM₀_lt
  let c₁ : ℝ := (2 - M) / 4
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  let c₂ : ℝ := 3 / 4
  have hc₂ : c₂ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hLt_lim : Tendsto (fun k ↦ L * t k) atTop (𝓝 0) := by
    simpa using ht_lim.const_mul L
  have hLt_ev : ∀ᶠ k in atTop, L * t k ≤ 1 / 4 :=
    (hLt_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hM₀_ev.and hLt_ev)
  refine ⟨c₁, hc₁, c₂, hc₂, K, fun k hk ↦ ?_⟩
  rcases hK k hk with ⟨hεk_le_M₀, hLtk_le⟩
  have hεk_le_M : ε k ≤ M := hεk_le_M₀.trans (le_max_right 0 M₀)
  have hLtk_nn : 0 ≤ L * t k := mul_nonneg hf.pos.le (isIGDSeq_iff.1 hseq |>.1 k).le
  have hεk_nn : 0 ≤ ε k := (isIGDSeq_iff.1 hseq |>.2.1 k).le
  have hLtk_lt1 : L * t k < 1 := by linarith
  refine ⟨hLtk_lt1, ?_⟩
  have hquad := igd_quad_step_bound hf hseq k hLtk_lt1.le
  have hc₁_le : c₁ ≤ (2 - L * t k - ε k + L * t k * ε k) / 2 := by
    have hsplit : 2 - L * t k - ε k + L * t k * ε k =
        (1 - L * t k) * (2 - ε k) + L * t k := by ring
    have h1 : (1 / 2 : ℝ) * (2 - M) ≤ (1 - L * t k) * (2 - ε k) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    dsimp [c₁]; linarith
  have hc₂_ge : (1 - L * t k) / 2 + L * t k * ε k / 2 ≤ c₂ := by
    have h1 : (1 - L * t k) / 2 ≤ 1 / 2 := by linarith
    have h2 : L * t k * ε k / 2 ≤ (1 / 4) * 2 / 2 := by
      have : L * t k * ε k ≤ (1 / 4) * 2 :=
        mul_le_mul hLtk_le (by linarith) hεk_nn (by norm_num)
      linarith
    dsimp [c₂]; linarith
  have htk_nn : 0 ≤ t k := (isIGDSeq_iff.1 hseq |>.1 k).le
  have ht1 : c₁ * t k * ‖gradient f (x k)‖ ^ 2 ≤
      (t k / 2) * (2 - L * t k - ε k + L * t k * ε k) * ‖gradient f (x k)‖ ^ 2 := by
    have : c₁ * t k ≤ (t k / 2) * (2 - L * t k - ε k + L * t k * ε k) := by
      have := mul_le_mul_of_nonneg_right hc₁_le htk_nn
      linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have ht2 : t k * ε k * ((1 - L * t k) / 2 + L * t k * ε k / 2) ≤ c₂ * t k * ε k := by
    have hte_nn : 0 ≤ t k * ε k := mul_nonneg htk_nn hεk_nn
    have := mul_le_mul_of_nonneg_left hc₂_ge hte_nn
    linarith
  have hsum_le :
      f (x (k + 1)) + c₁ * t k * ‖gradient f (x k)‖ ^ 2 ≤
        f (x k) + t k * ε k * ((1 - L * t k) / 2 + L * t k * ε k / 2) :=
    (add_le_add hquad ht1).trans_eq (by ring)
  exact hsum_le.trans (add_le_add le_rfl ht2)

private lemma tail_sum_pos_and_tendsto {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable a) :
    (∀ k, 0 < ∑' i, a (k + i)) ∧
      (∀ k, (∑' i, a (k + i)) - (∑' i, a ((k + 1) + i)) = a k) ∧
      Tendsto (fun k ↦ ∑' i, a (k + i)) atTop (𝓝 0) := by
  have hshift : ∀ k, Summable (fun i ↦ a (k + i)) := fun k ↦ by
    simpa [Nat.add_comm] using (summable_nat_add_iff k).2 ha_sum
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · have h0 : a (k + 0) ≤ ∑' i, a (k + i) :=
      (hshift k).le_tsum 0 (fun i _ ↦ (ha_pos _).le)
    simpa using lt_of_lt_of_le (ha_pos k) h0
  · have hzero := (hshift k).tsum_eq_zero_add
    have heq : (fun i ↦ a (k + (i + 1))) = (fun i ↦ a ((k + 1) + i)) := by
      ext i; rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
    rw [heq, Nat.add_zero] at hzero
    linarith
  · have hlim : Tendsto (fun k ↦ (∑' i, a i) - ∑ i ∈ Finset.range k, a i) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' i, a i)).sub ha_sum.hasSum.tendsto_sum_nat
    refine hlim.congr fun k ↦ ?_
    have hsum := ha_sum.sum_add_tsum_nat_add k
    have heq : (∑' i, a (i + k)) = ∑' i, a (k + i) := tsum_congr fun i ↦ by rw [Nat.add_comm]
    linarith

private lemma igd_summable_t_sq_grad_and_tendsto_f {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC1LipschitzGrad L f)
    {t ε : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIGDSeq f t ε x g) (hte_sum : Summable (fun k ↦ t k * ε k))
    (ht_lim : Tendsto t atTop (𝓝 0))
    (hε_limsup : Filter.limsup (fun k ↦ (ε k : EReal)) atTop < 2)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    Summable (fun k ↦ t k * ‖gradient f (x k)‖ ^ 2) ∧
      ∃ Lf : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 Lf) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K, hK⟩ := igd_descent_constants hf hseq ht_lim hε_limsup
  rcases isIGDSeq_iff.1 hseq with ⟨ht, hε, _, _⟩
  have hte_pos : ∀ k, 0 < t k * ε k := fun k ↦ mul_pos (ht k) (hε k)
  obtain ⟨_, htail_diff, htail_lim⟩ := tail_sum_pos_and_tendsto hte_pos hte_sum
  let u : ℕ → ℝ := fun k ↦ c₂ * ∑' i, t (k + i) * ε (k + i)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    mul_nonneg hc₂.1.le (tsum_nonneg fun i ↦ (hte_pos _).le)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa [u] using htail_lim.const_mul c₂
  let V : ℕ → ℝ := fun k ↦ f (x k) + u k
  have hV_step : ∀ k ≥ K, c₁ * t k * ‖gradient f (x k)‖ ^ 2 ≤ V k - V (k + 1) := fun k hk ↦ by
    have hdiff : u k - u (k + 1) = c₂ * t k * ε k := by
      dsimp [u]; rw [← mul_sub, htail_diff k]; ring
    linarith [(hK k hk).2, hdiff]
  obtain ⟨B, hB⟩ := hf_bdd
  have hV_ge : ∀ k, B ≤ V k := fun k ↦ by
    have := hB (mem_range_self k)
    linarith [hu_nn k]
  have hsum_tail : Summable (fun m ↦ t (K + m) * ‖gradient f (x (K + m))‖ ^ 2) := by
    refine summable_of_sum_range_le (c := (V K - B) / c₁)
      (fun m ↦ mul_nonneg (ht _).le (sq_nonneg _)) fun N ↦ ?_
    have hle_tele : ∑ m ∈ Finset.range N, (c₁ * (t (K + m) * ‖gradient f (x (K + m))‖ ^ 2)) ≤
        ∑ m ∈ Finset.range N, (V (K + m) - V (K + (m + 1))) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      simpa [mul_assoc, Nat.add_assoc] using hV_step (K + m) (Nat.le_add_right K m)
    have htele : ∑ m ∈ Finset.range N, (V (K + m) - V (K + (m + 1))) = V K - V (K + N) := by
      clear hle_tele
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    rw [← Finset.mul_sum, htele] at hle_tele
    rw [le_div_iff₀ hc₁, mul_comm]
    linarith [hV_ge (K + N)]
  have hsum_all : Summable (fun k ↦ t k * ‖gradient f (x k)‖ ^ 2) :=
    (summable_nat_add_iff K).1 (hsum_tail.congr fun m ↦ by rw [Nat.add_comm])
  have hV_anti : Antitone (fun m ↦ V (K + m)) :=
    antitone_nat_of_succ_le fun m ↦ by
      have hnn : 0 ≤ c₁ * t (K + m) * ‖gradient f (x (K + m))‖ ^ 2 :=
        mul_nonneg (mul_nonneg hc₁.le (ht _).le) (sq_nonneg _)
      have hst := hV_step (K + m) (Nat.le_add_right K m)
      rw [← Nat.add_assoc]
      linarith
  have hV_bdd : BddBelow (Set.range fun m ↦ V (K + m)) := ⟨B, by rintro _ ⟨m, rfl⟩; exact hV_ge _⟩
  have hV_lim_shift : Tendsto (fun m ↦ V (K + m)) atTop (𝓝 (⨅ m, V (K + m))) :=
    tendsto_atTop_ciInf hV_anti hV_bdd
  have hV_lim : Tendsto V atTop (𝓝 (⨅ m, V (K + m))) :=
    (tendsto_add_atTop_iff_nat K).1 (hV_lim_shift.congr fun m ↦ by rw [Nat.add_comm])
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 ((⨅ m, V (K + m)) - 0)) :=
    (hV_lim.sub hu_lim).congr fun k ↦ by dsimp [V]; ring
  exact ⟨hsum_all, _, hf_lim⟩

/-- **Theorem 3.3(i)**: Under `IsC1LipschitzGrad L f`, `IsIGDSeq f t ε x g`, `∑ t_k = ∞`,
`t_k ↓ 0`, `∑ t_k ε_k < ∞`, `limsup ε_k < 2`, and `inf_k f(x^k) > -∞`, the gradients satisfy
`∇ f (x^k) → 0` and every accumulation point of `{x^k}` is stationary. -/
theorem convergence_IGD_part_i {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ε : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsIGDSeq f t ε x g)
    (ht_div : ¬ Summable t) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (hte_sum : Summable (fun k ↦ t k * ε k))
    (hε_limsup : Filter.limsup (fun k ↦ (ε k : EReal)) atTop < 2)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasTendstoZeroGrad f x ∧ HasStationaryClusterPts f x := by
  rcases isIGDSeq_iff.1 hseq with ⟨ht, hε, hstep, herr⟩
  obtain ⟨hsum_sq, _⟩ :=
    igd_summable_t_sq_grad_and_tendsto_f hf hseq hte_sum ht_lim hε_limsup hf_bdd
  have hL : 0 < L := hf.pos
  have hstep_ineq : ∀ k, ‖gradient f (x (k + 1))‖ - ‖gradient f (x k)‖ ≤
      (L * t k) * ‖gradient f (x k)‖ + (L * t k * ε k) := fun k ↦ by
    calc ‖gradient f (x (k + 1))‖ - ‖gradient f (x k)‖
        ≤ ‖gradient f (x (k + 1)) - gradient f (x k)‖ := norm_sub_norm_le _ _
      _ ≤ L * ‖x (k + 1) - x k‖ := hf.norm_gradient_sub_le _ _
      _ = L * (t k * ‖g k‖) := by
          rw [hstep k, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (ht k).le]
      _ ≤ L * (t k * (‖gradient f (x k)‖ + ε k)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (ht k).le) hL.le
          have htri := norm_add_le (gradient f (x k)) (g k - gradient f (x k))
          rw [add_sub_cancel] at htri
          linarith [herr k]
      _ = (L * t k) * ‖gradient f (x k)‖ + (L * t k * ε k) := by ring
  have hβ_bdd : BddAbove (Set.range (fun k ↦ L * t k)) :=
    ⟨L * t 0, by rintro _ ⟨k, rfl⟩; exact mul_le_mul_of_nonneg_left (ht_anti (Nat.zero_le k)) hL.le⟩
  have hβ_div : ¬ Summable (fun k ↦ L * t k) := fun h ↦
    ht_div ((h.mul_left L⁻¹).congr fun k ↦ by field_simp [hL.ne'])
  have hγ_sum : Summable (fun k ↦ L * t k * ε k) :=
    (hte_sum.mul_left L).congr fun k ↦ by ring
  have hβα_sum : Summable (fun k ↦ (L * t k) * ‖gradient f (x k)‖ ^ 2) :=
    (hsum_sq.mul_left L).congr fun k ↦ by ring
  have hgrad_lim : HasTendstoZeroGrad f x := hasTendstoZeroGrad_iff.2 <|
    three_sequences_lemma (fun k ↦ norm_nonneg _) (fun k ↦ mul_nonneg hL.le (ht k).le)
      (fun k ↦ mul_nonneg (mul_nonneg hL.le (ht k).le) (hε k).le)
      (Filter.Eventually.of_forall hstep_ineq) hβ_bdd hβ_div hγ_sum hβα_sum
  exact ⟨hgrad_lim, hgrad_lim.hasStationaryClusterPts hf.contDiff⟩

/-- **Theorem 3.3(ii)**: Under the assumptions of Theorem 3.3, if `xBar` is an accumulation point
of `{x^k}`, then `f (x^k) → f xBar`. -/
theorem convergence_IGD_part_ii {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ε : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsIGDSeq f t ε x g)
    (ht_lim : Tendsto t atTop (𝓝 0))
    (hte_sum : Summable (fun k ↦ t k * ε k))
    (hε_limsup : Filter.limsup (fun k ↦ (ε k : EReal)) atTop < 2)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := by
  obtain ⟨_, Lf, hf_lim⟩ :=
    igd_summable_t_sq_grad_and_tendsto_f hf hseq hte_sum ht_lim hε_limsup hf_bdd
  have hcluster_f : MapClusterPt (f xBar) atTop (fun k ↦ f (x k)) :=
    hxBar.map hf.contDiff.continuous.continuousAt tendsto_map
  have hmem : f xBar ∈ Optimization.clusterSet (fun k ↦ f (x k)) :=
    Optimization.mem_clusterSet_iff.2 hcluster_f
  rw [Optimization.clusterSet_eq_singleton_of_tendsto hf_lim, mem_singleton_iff] at hmem
  rwa [hmem]

/-- **Theorem 3.3(iii)**: Under the assumptions of Theorem 3.3, if `f` satisfies the KL property at
an accumulation point `xBar` with desingularizing function `φ` satisfying the quasi-subadditivity
sum bound, `∑ t_k / φ'(∑_{i ≥ k} t_i ε_i) < ∞`, and `f(x^k) > f(xBar)` eventually, then
`x^k → xBar`. -/
theorem convergence_IGD_part_iii {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ε : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsIGDSeq f t ε x g)
    (ht_lim : Tendsto t atTop (𝓝 0))
    (hte_sum : Summable (fun k ↦ t k * ε k))
    (hε_limsup : Filter.limsup (fun k ↦ (ε k : EReal)) atTop < 2)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x)
    {η : ℝ} {φ : ℝ → ℝ} (hKL : SatisfiesKLAtWith f xBar η φ)
    (hdesing : SatisfiesDesingularizingSumBound η φ)
    (hsum_phi : Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * ε (k + i)))⁻¹))
    (hgt : ∀ᶠ k in atTop, f xBar < f (x k)) :
    Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K, hK⟩ := igd_descent_constants hf hseq ht_lim hε_limsup
  rcases isIGDSeq_iff.1 hseq with ⟨ht, hε, hstep, herr⟩
  have hte_pos : ∀ k, 0 < t k * ε k := fun k ↦ mul_pos (ht k) (hε k)
  obtain ⟨htail_pos, htail_diff, htail_lim⟩ := tail_sum_pos_and_tendsto hte_pos hte_sum
  let tail : ℕ → ℝ := fun k ↦ ∑' i, t (k + i) * ε (k + i)
  let u : ℕ → ℝ := fun k ↦ c₂ * tail k
  have hu_pos : ∀ k, 0 < u k := fun k ↦ mul_pos hc₂.1 (htail_pos k)
  have hu_lim : Tendsto u atTop (𝓝 0) := by simpa [u] using htail_lim.const_mul c₂
  let E : ℕ → ℝ := fun k ↦ f (x k) - f xBar + u k
  have hf_lim := convergence_IGD_part_ii hf hseq ht_lim hte_sum hε_limsup hf_bdd hxBar
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using ((hf_lim.sub_const (f xBar)).add hu_lim)
  have hE_step : ∀ k ≥ K, c₁ * t k * ‖gradient f (x k)‖ ^ 2 ≤ E k - E (k + 1) := fun k hk ↦ by
    have hdiff : u k - u (k + 1) = c₂ * t k * ε k := by
      dsimp [u, tail]; rw [← mul_sub, htail_diff k]; ring
    have := (hK k hk).2
    dsimp [E]; linarith
  rcases satisfiesKLAtWith_iff.1 hKL with ⟨hdes, U, hU, hkl⟩
  rcases satisfiesDesingularizingSumBound_iff.1 hdesing with ⟨C, hC, hsubadd⟩
  obtain ⟨R, hR, hball_U⟩ := Metric.mem_nhds_iff.1 hU
  let Δ : ℕ → ℝ := fun k ↦ φ (E k)
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by
    have hcont0 : ContinuousWithinAt φ (Ico 0 η) 0 := hdes.continuousOn 0 ⟨le_rfl, hdes.eta_pos⟩
    have hev_mem : ∀ᶠ k in atTop, E k ∈ Ico 0 η := by
      filter_upwards [hgt, hE_lim.eventually (Iio_mem_nhds hdes.eta_pos)] with k hk_gt hk_lt
      have : 0 < E k := by dsimp [E]; linarith [hu_pos k]
      exact ⟨this.le, hk_lt⟩
    have hlim : Tendsto (fun k ↦ φ (E k)) atTop (𝓝 (φ 0)) :=
      hcont0.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hE_lim, hev_mem⟩)
    rwa [hdes.map_zero] at hlim
  let a : ℕ → ℝ := fun k ↦ t k * (deriv φ (tail k))⁻¹
  have ha_sum : Summable a := hsum_phi
  have ha_tail_lim : Tendsto (fun k ↦ ∑' j, a (k + j)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ (∑' j, a j) - ∑ j ∈ Finset.range k, a j) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' j, a j)).sub ha_sum.hasSum.tendsto_sum_nat
    refine hlim.congr fun k ↦ ?_
    have hsum := ha_sum.sum_add_tsum_nat_add k
    have heq : (∑' j, a (j + k)) = ∑' j, a (k + j) := tsum_congr fun j ↦ by rw [Nat.add_comm]
    linarith
  have ha_shift : ∀ k, Summable (fun j ↦ a (k + j)) := fun k ↦
    ((summable_nat_add_iff k).2 hsum_phi).congr fun j ↦ by
      dsimp [a, tail]; rw [Nat.add_comm j k]
  have hte_shift : ∀ k, Summable (fun j ↦ t (k + j) * ε (k + j)) := fun k ↦
    ((summable_nat_add_iff k).2 hte_sum).congr fun j ↦ by rw [Nat.add_comm j k]
  let tail_a : ℕ → ℝ := fun k ↦ ∑' j, a (k + j)
  have hCc₁ : 0 < C * c₁ := mul_pos hC hc₁
  have hsmall : Tendsto (fun k ↦ (1 / (C * c₁)) * Δ k + tail_a k + tail k) atTop (𝓝 0) := by
    simpa using (((hΔ_lim.const_mul (1 / (C * c₁))).add ha_tail_lim).add htail_lim)
  have hev_setup : ∀ᶠ k in atTop, K ≤ k ∧ f xBar < f (x k) ∧ E k < η ∧ tail k < η ∧
      (1 / (C * c₁)) * Δ k + tail_a k + tail k < R / 2 :=
    (eventually_ge_atTop K).and <| hgt.and <|
      (hE_lim.eventually (Iio_mem_nhds hdes.eta_pos)).and <|
        (htail_lim.eventually (Iio_mem_nhds hdes.eta_pos)).and
          (hsmall.eventually (Iio_mem_nhds (half_pos hR)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev_setup
  obtain ⟨KBar, hKBar_ge, hxKBar⟩ := Filter.frequently_atTop.1
    (hxBar.frequently (Metric.ball_mem_nhds xBar (half_pos hR))) K₀
  rw [dist_eq_norm] at hxKBar
  have hE_anti : ∀ k ≥ K, E (k + 1) ≤ E k := fun k hk ↦ by
    have hnn : 0 ≤ c₁ * t k * ‖gradient f (x k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hc₁.le (ht k).le) (sq_nonneg _)
    linarith [hE_step k hk]
  have hE_lt_eta : ∀ k ≥ KBar, E k < η := fun k hk ↦ by
    have hEk_le : E k ≤ E KBar := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep_m := hE_anti (KBar + m) ((hK₀ KBar hKBar_ge).1.trans (Nat.le_add_right _ _))
        rw [← Nat.add_assoc]
        linarith
    exact hEk_le.trans_lt (hK₀ KBar hKBar_ge).2.2.1
  have htail_lt_eta : ∀ k ≥ KBar, tail k < η := fun k hk ↦ by
    have hle : tail k ≤ tail KBar := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
      induction m with
      | zero => simp
      | succ m ih =>
        have hdiff_m := htail_diff (KBar + m)
        have hnn_m : 0 ≤ t (KBar + m) * ε (KBar + m) := (hte_pos _).le
        have hst : tail (KBar + (m + 1)) ≤ tail (KBar + m) := by
          dsimp [tail]; rw [← Nat.add_assoc]; linarith
        linarith
    exact hle.trans_lt (hK₀ KBar hKBar_ge).2.2.2.1
  have hE_pos : ∀ k ≥ KBar, 0 < E k := fun k hk ↦ by
    have hgt_k := (hK₀ k (hKBar_ge.trans hk)).2.1
    dsimp [E]; linarith [hu_pos k]
  have hΔ_nn : ∀ k ≥ KBar, 0 ≤ Δ k := fun k hk ↦
    hdes.nonneg ⟨(hE_pos k hk).le, hE_lt_eta k hk⟩
  have ha_nn : ∀ k ≥ KBar, 0 ≤ a k := fun k hk ↦
    mul_nonneg (ht k).le (inv_nonneg.2 (hdes.deriv_pos ⟨htail_pos k, htail_lt_eta k hk⟩).le)
  have hstep_kl : ∀ k ≥ KBar, x k ∈ Metric.ball xBar R →
      t k * ‖gradient f (x k)‖ ≤
        (1 / (C * c₁)) * (Δ k - Δ (k + 1)) + a k := fun k hk hx_ball ↦ by
    have hkK₀ := hK₀ k (hKBar_ge.trans hk)
    have hfk_pos : 0 < f (x k) - f xBar := sub_pos.2 hkK₀.2.1
    have hEk_pos : 0 < E k := hE_pos k hk
    have hEk_lt : E k < η := hE_lt_eta k hk
    have huk_pos : 0 < u k := hu_pos k
    have huk_lt : u k < η := by
      have h1 : u k ≤ tail k := by
        dsimp [u]; exact mul_le_of_le_one_left (htail_pos k).le hc₂.2.le
      exact h1.trans_lt (htail_lt_eta k hk)
    have hfk_lt : f (x k) - f xBar < η := by dsimp [E] at hEk_lt; linarith
    have hkl_k := hkl (x k) (hball_U hx_ball) hfk_pos hfk_lt
    have hφf_pos : 0 < deriv φ (f (x k) - f xBar) := hdes.deriv_pos ⟨hfk_pos, hfk_lt⟩
    have hφu_pos : 0 < deriv φ (u k) := hdes.deriv_pos ⟨huk_pos, huk_lt⟩
    have hφE_pos : 0 < deriv φ (E k) := hdes.deriv_pos ⟨hEk_pos, hEk_lt⟩
    have hinv_f_le : (deriv φ (f (x k) - f xBar))⁻¹ ≤ ‖gradient f (x k)‖ := by
      rw [inv_eq_one_div, div_le_iff₀ hφf_pos, mul_comm]; exact hkl_k
    have hsub_k := hsubadd (f (x k) - f xBar) ⟨hfk_pos, hfk_lt⟩ (u k) ⟨huk_pos, huk_lt⟩ hEk_lt
    have hsum_inv : C * (deriv φ (E k))⁻¹ ≤ ‖gradient f (x k)‖ + (deriv φ (u k))⁻¹ := by
      dsimp [E]; linarith
    have hdenom_pos : 0 < ‖gradient f (x k)‖ + (deriv φ (u k))⁻¹ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) (inv_pos.2 hφu_pos)
    have hderiv_E_ge : C / (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹) ≤ deriv φ (E k) := by
      rw [div_le_iff₀ hdenom_pos]
      have hmul := mul_le_mul_of_nonneg_left hsum_inv hφE_pos.le
      rw [mul_left_comm, mul_inv_cancel₀ hφE_pos.ne', mul_one] at hmul
      linarith
    have hconc : deriv φ (E k) * (E k - E (k + 1)) ≤ Δ k - Δ (k + 1) :=
      hdes.mul_sub_le_sub (hE_pos (k + 1) (hk.trans k.le_succ)).le
        (hE_anti k hkK₀.1) hEk_lt hEk_pos
    have hdec_k := hE_step k hkK₀.1
    have hct_nn : 0 ≤ c₁ * t k * ‖gradient f (x k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hc₁.le (ht k).le) (sq_nonneg _)
    have hprod_le : (C * c₁ * t k * ‖gradient f (x k)‖ ^ 2) ≤
        (Δ k - Δ (k + 1)) * (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹) := by
      have h1 : (C / (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹)) *
          (c₁ * t k * ‖gradient f (x k)‖ ^ 2) ≤ Δ k - Δ (k + 1) := by
        calc (C / (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹)) *
              (c₁ * t k * ‖gradient f (x k)‖ ^ 2)
            ≤ deriv φ (E k) * (c₁ * t k * ‖gradient f (x k)‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hderiv_E_ge hct_nn
          _ ≤ deriv φ (E k) * (E k - E (k + 1)) :=
              mul_le_mul_of_nonneg_left hdec_k hφE_pos.le
          _ ≤ Δ k - Δ (k + 1) := hconc
      have h2 := mul_le_mul_of_nonneg_right h1 hdenom_pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hdenom_pos.ne'] at h2
      linarith
    have hsq_le : (t k * ‖gradient f (x k)‖) ^ 2 ≤
        ((Δ k - Δ (k + 1)) / (C * c₁)) * (t k * (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹)) := by
      have hmul := mul_le_mul_of_nonneg_left hprod_le (div_pos (ht k) hCc₁).le
      have hlhs : (t k / (C * c₁)) * (C * c₁ * t k * ‖gradient f (x k)‖ ^ 2) =
          (t k * ‖gradient f (x k)‖) ^ 2 := by
        field_simp [hCc₁.ne']
      have hrhs : (t k / (C * c₁)) * ((Δ k - Δ (k + 1)) *
            (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹)) =
          ((Δ k - Δ (k + 1)) / (C * c₁)) *
            (t k * (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹)) := by ring
      linarith
    have hΔ_diff_nn : 0 ≤ (Δ k - Δ (k + 1)) / (C * c₁) := by
      have h1 : 0 ≤ deriv φ (E k) * (c₁ * t k * ‖gradient f (x k)‖ ^ 2) :=
        mul_nonneg hφE_pos.le hct_nn
      have h2 : deriv φ (E k) * (c₁ * t k * ‖gradient f (x k)‖ ^ 2) ≤
          deriv φ (E k) * (E k - E (k + 1)) :=
        mul_le_mul_of_nonneg_left hdec_k hφE_pos.le
      exact div_nonneg (h1.trans (h2.trans hconc)) hCc₁.le
    have hB_nn : 0 ≤ t k * (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹) :=
      mul_nonneg (ht k).le hdenom_pos.le
    have hS_le : t k * ‖gradient f (x k)‖ ≤
        ((Δ k - Δ (k + 1)) / (C * c₁) + t k * (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹)) / 2 := by
      have hsq2 : (t k * ‖gradient f (x k)‖) ^ 2 ≤
          (((Δ k - Δ (k + 1)) / (C * c₁) +
            t k * (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹)) / 2) ^ 2 := by
        nlinarith [sq_nonneg ((Δ k - Δ (k + 1)) / (C * c₁) -
          t k * (‖gradient f (x k)‖ + (deriv φ (u k))⁻¹))]
      nlinarith [mul_nonneg (ht k).le (norm_nonneg (gradient f (x k))),
        add_nonneg hΔ_diff_nn hB_nn]
    have hanti_deriv : (deriv φ (u k))⁻¹ ≤ (deriv φ (tail k))⁻¹ := by
      have hle_tail : u k ≤ tail k := by
        dsimp [u]; exact mul_le_of_le_one_left (htail_pos k).le hc₂.2.le
      have hd_le : deriv φ (tail k) ≤ deriv φ (u k) :=
        hdes.antitoneOn_deriv ⟨huk_pos, huk_lt⟩ ⟨htail_pos k, htail_lt_eta k hk⟩ hle_tail
      have hφtail_pos : 0 < deriv φ (tail k) := hdes.deriv_pos ⟨htail_pos k, htail_lt_eta k hk⟩
      exact (inv_anti₀ hφtail_pos hd_le)
    have hta_le : t k * (deriv φ (u k))⁻¹ ≤ a k :=
      mul_le_mul_of_nonneg_left hanti_deriv (ht k).le
    have hinv_eq : (Δ k - Δ (k + 1)) / (C * c₁) = (1 / (C * c₁)) * (Δ k - Δ (k + 1)) := by ring
    linarith
  have hind : ∀ m : ℕ, x (KBar + m) ∈ Metric.ball xBar R ∧
      ∑ j ∈ Finset.range m, t (KBar + j) * ‖gradient f (x (KBar + j))‖ ≤
        (1 / (C * c₁)) * (Δ KBar - Δ (KBar + m)) + ∑ j ∈ Finset.range m, a (KBar + j) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, by simp⟩
      rw [Nat.add_zero, Metric.mem_ball, dist_eq_norm]
      exact hxKBar.trans (half_lt_self hR)
    | succ m ih =>
      have hm_step := hstep_kl (KBar + m) (Nat.le_add_right KBar m) ih.1
      have hsum_le : ∑ j ∈ Finset.range (m + 1), t (KBar + j) * ‖gradient f (x (KBar + j))‖ ≤
          (1 / (C * c₁)) * (Δ KBar - Δ (KBar + (m + 1))) +
            ∑ j ∈ Finset.range (m + 1), a (KBar + j) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          show KBar + (m + 1) = KBar + m + 1 by omega]
        linarith [ih.2, hm_step]
      refine ⟨?_, hsum_le⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖x (KBar + (m + 1)) - xBar‖ ≤
          ‖x KBar - xBar‖ + ∑ j ∈ Finset.range (m + 1), ‖x (KBar + j + 1) - x (KBar + j)‖ := by
        have hdiff_eq : x (KBar + (m + 1)) - xBar =
            (x KBar - xBar) + ∑ j ∈ Finset.range (m + 1), (x (KBar + j + 1) - x (KBar + j)) := by
          have htele : ∑ j ∈ Finset.range (m + 1), (x (KBar + j + 1) - x (KBar + j)) =
              x (KBar + (m + 1)) - x KBar := by
            clear ih hm_step hsum_le
            induction m + 1 with
            | zero => simp
            | succ k ihk =>
              rw [Finset.sum_range_succ, ihk, show KBar + (k + 1) = KBar + k + 1 by omega]
              abel
          rw [htele]; abel
        rw [hdiff_eq]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      have hstep_sum_le : ∑ j ∈ Finset.range (m + 1), ‖x (KBar + j + 1) - x (KBar + j)‖ ≤
          ∑ j ∈ Finset.range (m + 1), t (KBar + j) * ‖gradient f (x (KBar + j))‖ +
            ∑ j ∈ Finset.range (m + 1), t (KBar + j) * ε (KBar + j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hstep (KBar + j), sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (ht _).le]
        have htri_g := norm_add_le (gradient f (x (KBar + j)))
          (g (KBar + j) - gradient f (x (KBar + j)))
        rw [add_sub_cancel] at htri_g
        have hle_g : ‖g (KBar + j)‖ ≤ ‖gradient f (x (KBar + j))‖ + ε (KBar + j) := by
          linarith [herr (KBar + j)]
        have := mul_le_mul_of_nonneg_left hle_g (ht (KBar + j)).le
        linarith
      have hΔ_bound : (1 / (C * c₁)) * (Δ KBar - Δ (KBar + (m + 1))) ≤
          (1 / (C * c₁)) * Δ KBar := by
        have h1 : 0 ≤ Δ (KBar + (m + 1)) := hΔ_nn _ (Nat.le_add_right KBar (m + 1))
        exact mul_le_mul_of_nonneg_left (by linarith) (div_pos one_pos hCc₁).le
      have ha_bound : ∑ j ∈ Finset.range (m + 1), a (KBar + j) ≤ tail_a KBar :=
        (ha_shift KBar).sum_le_tsum _ fun j _ ↦ ha_nn _ (Nat.le_add_right KBar j)
      have hte_bound : ∑ j ∈ Finset.range (m + 1), t (KBar + j) * ε (KBar + j) ≤ tail KBar :=
        (hte_shift KBar).sum_le_tsum _ fun j _ ↦ (hte_pos _).le
      have hKBar_small := (hK₀ KBar hKBar_ge).2.2.2.2
      linarith
  have hsum_tgrad_shift : Summable (fun j ↦ t (KBar + j) * ‖gradient f (x (KBar + j))‖) := by
    refine summable_of_sum_range_le
      (c := (1 / (C * c₁)) * Δ KBar + tail_a KBar)
      (fun j ↦ mul_nonneg (ht _).le (norm_nonneg _)) fun m ↦ ?_
    have h1 := (hind m).2
    have h2 : 0 ≤ Δ (KBar + m) := hΔ_nn _ (Nat.le_add_right KBar m)
    have h3 : (1 / (C * c₁)) * (Δ KBar - Δ (KBar + m)) ≤ (1 / (C * c₁)) * Δ KBar :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos one_pos hCc₁).le
    have h4 : ∑ j ∈ Finset.range m, a (KBar + j) ≤ tail_a KBar :=
      (ha_shift KBar).sum_le_tsum _ fun j _ ↦ ha_nn _ (Nat.le_add_right KBar j)
    linarith
  have hsum_tgrad : Summable (fun k ↦ t k * ‖gradient f (x k)‖) :=
    (summable_nat_add_iff KBar).1 (hsum_tgrad_shift.congr fun j ↦ by rw [Nat.add_comm])
  have hsum_diff : Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsum_tgrad.add hte_sum)
    rw [hstep k, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (ht k).le]
    have htri_g := norm_add_le (gradient f (x k)) (g k - gradient f (x k))
    rw [add_sub_cancel] at htri_g
    have hle_g : ‖g k‖ ≤ ‖gradient f (x k)‖ + ε k := by linarith [herr k]
    have := mul_le_mul_of_nonneg_left hle_g (ht k).le
    linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (hsum_diff.congr fun k ↦ by rw [dist_comm (x k) (x (k + 1)), dist_eq_norm]))
  have hmem : xBar ∈ Optimization.clusterSet x := Optimization.mem_clusterSet_iff.2 hxBar
  rw [Optimization.clusterSet_eq_singleton_of_tendsto hy, mem_singleton_iff] at hmem
  rwa [hmem]

/-- **Theorem 3.3(iii) global-minimizer dichotomy**: if the accumulation point `xBar` in
Theorem 3.3(iii) is a global minimizer of `f`, then either `f(x^k) = f(xBar)` at some step `k`,
or `x^k → xBar`. -/
theorem convergence_IGD_global_min {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ε : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsIGDSeq f t ε x g)
    (ht_lim : Tendsto t atTop (𝓝 0))
    (hte_sum : Summable (fun k ↦ t k * ε k))
    (hε_limsup : Filter.limsup (fun k ↦ (ε k : EReal)) atTop < 2)
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x)
    (hmin : IsMinOn f Set.univ xBar)
    {η : ℝ} {φ : ℝ → ℝ} (hKL : SatisfiesKLAtWith f xBar η φ)
    (hdesing : SatisfiesDesingularizingSumBound η φ)
    (hsum_phi : Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * ε (k + i)))⁻¹)) :
    (∃ k, f (x k) = f xBar) ∨ Tendsto x atTop (𝓝 xBar) := by
  by_cases hhit : ∃ k, f (x k) = f xBar
  · exact Or.inl hhit
  · push Not at hhit
    have hgt : ∀ᶠ k in atTop, f xBar < f (x k) := Filter.Eventually.of_forall fun k ↦
      lt_of_le_of_ne (hmin (mem_univ (x k))) (Ne.symm (hhit k))
    exact Or.inr (convergence_IGD_part_iii hf hseq ht_lim hte_sum hε_limsup hf_bdd hxBar
      hKL hdesing hsum_phi hgt)

/-! ### Example 3.4: `IGD` with constant error converging to a nonstationary point -/

/-- Canonical sequence `x^{k+1} = x^k - 2 t_k (x^k - ρ (x^k / |x^k|))` on `ℝ¹` for
Example 3.4. -/
noncomputable def constErrorIGDSeq1D (ρ : ℝ) (t : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => x₀
  | k + 1 =>
    let y := constErrorIGDSeq1D ρ t x₀ k
    y - (2 * t k) • ((y.ofLp 0 - ρ * (y.ofLp 0 / |y.ofLp 0|)) • EuclideanSpace.single 0 1)

@[simp, grind =]
theorem constErrorIGDSeq1D_zero (ρ : ℝ) (t : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    constErrorIGDSeq1D ρ t x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem constErrorIGDSeq1D_succ (ρ : ℝ) (t : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ) :
    constErrorIGDSeq1D ρ t x₀ (k + 1) =
      constErrorIGDSeq1D ρ t x₀ k -
        (2 * t k) • (((constErrorIGDSeq1D ρ t x₀ k).ofLp 0 -
          ρ * ((constErrorIGDSeq1D ρ t x₀ k).ofLp 0 /
            |(constErrorIGDSeq1D ρ t x₀ k).ofLp 0|)) • EuclideanSpace.single 0 1) := by
  rfl

private lemma euclideanSpace_fin1_eq_smul (y : EuclideanSpace ℝ (Fin 1)) :
    y = y.ofLp 0 • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i; simp

private lemma gradient_norm_sq_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
  have h : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ((2 : ℝ) • y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv ?_
    ext v; simp [two_smul]
  exact h.gradient

private lemma one_add_sum_le_prod_one_add {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (N : ℕ) :
    1 + ∑ i ∈ Finset.range N, u i ≤ ∏ i ∈ Finset.range N, (1 + u i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, u i := Finset.sum_nonneg fun i _ ↦ hu i
    nlinarith [hu N]

private lemma pos_of_antitone_nonneg_not_summable {t : ℕ → ℝ} (ht_nn : ∀ k, 0 ≤ t k)
    (ht_anti : Antitone t) (ht_div : ¬ Summable t) (k : ℕ) : 0 < t k := by
  by_contra hle; push Not at hle
  have htk0 : t k = 0 := le_antisymm hle (ht_nn k)
  have htail : ∀ m ≥ k, t m = 0 := fun m hm ↦ le_antisymm ((ht_anti hm).trans_eq htk0) (ht_nn m)
  exact ht_div (summable_of_ne_finset_zero (s := Finset.range k) fun m hm ↦
    htail m (by rw [Finset.mem_range, not_lt] at hm; exact hm))

/-- **Example 3.4**: On `ℝ¹` with `f x = ‖x‖ ^ 2`, `ρ > 0`, `x₀.ofLp 0 > ρ`, and step sizes
`t_k ∈ [0, 1 / 2]` with `t_k` antitone and `∑ t_k = ∞` (without even requiring `t_k → 0`), the
sequence `constErrorIGDSeq1D ρ t x₀` is an `IGD` sequence with constant error `ε_k = 2 * ρ`
satisfying `ρ ≤ (x^k)_0` for all `k`, and converges to the nonstationary point `ρ • e₀`. -/
theorem example_const_error_igd_nonstationary {ρ : ℝ} (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : ρ < x₀.ofLp 0)
    {t : ℕ → ℝ} (ht_mem : ∀ k, t k ∈ Set.Icc (0 : ℝ) (1 / 2))
    (ht_anti : Antitone t) (ht_div : ¬ Summable t) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x := constErrorIGDSeq1D ρ t x₀
    let g := fun k ↦ gradient f (x k - (ρ / ‖gradient f (x k)‖) • gradient f (x k))
    IsC1LipschitzGrad 2 f ∧
      IsIGDSeq f t (fun _ ↦ 2 * ρ) x g ∧
      (∀ k, ρ ≤ (x k).ofLp 0) ∧
      Tendsto x atTop (𝓝 (ρ • e₀)) ∧
      ¬ IsStationaryPoint f (ρ • e₀) := by
  intro f e₀ x g
  have hf_lip : IsC1LipschitzGrad 2 f := by
    rw [isC1LipschitzGrad_iff]
    refine ⟨zero_lt_two, contDiff_norm_sq (𝕜 := ℝ), fun u v ↦ ?_⟩
    rw [gradient_norm_sq_eq u, gradient_norm_sq_eq v, ← smul_sub, norm_smul,
      Real.norm_of_nonneg zero_le_two]
  have ht_pos : ∀ k, 0 < t k :=
    pos_of_antitone_nonneg_not_summable (fun k ↦ (ht_mem k).1) ht_anti ht_div
  have he₀_coord : e₀.ofLp 0 = 1 := by simp [e₀]
  have hstep_coord : ∀ k, 0 < (x k).ofLp 0 →
      (x (k + 1)).ofLp 0 - ρ = (1 - 2 * t k) * ((x k).ofLp 0 - ρ) := fun k hxk_pos ↦ by
    dsimp [x]
    rw [constErrorIGDSeq1D_succ, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, he₀_coord, mul_one, abs_of_pos hxk_pos, div_self hxk_pos.ne', mul_one]
    ring
  have hx_ge : ∀ k, ρ ≤ (x k).ofLp 0 := fun k ↦ by
    induction k with
    | zero => exact hx₀.le
    | succ k ih =>
      have hcoord := hstep_coord k (hρ.trans_le ih)
      have h1m : 0 ≤ 1 - 2 * t k := by linarith [(ht_mem k).2]
      nlinarith [sub_nonneg.2 ih]
  have hcoord_prod : ∀ k, (x k).ofLp 0 - ρ =
      (x₀.ofLp 0 - ρ) * ∏ i ∈ Finset.range k, (1 - 2 * t i) := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [hstep_coord k (hρ.trans_le (hx_ge k)), ih, Finset.prod_range_succ]; ring
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hgk_eq : ∀ k, g k = (2 * ((x k).ofLp 0 - ρ)) • e₀ := fun k ↦ by
    have hxk_pos : 0 < (x k).ofLp 0 := hρ.trans_le (hx_ge k)
    have hxk_vec : x k = (x k).ofLp 0 • e₀ := euclideanSpace_fin1_eq_smul (x k)
    have hgrad_xk : gradient f (x k) = (2 * (x k).ofLp 0) • e₀ := by
      rw [gradient_norm_sq_eq (x k)]; nth_rw 1 [hxk_vec]; rw [smul_smul]
    have hnorm_grad : ‖gradient f (x k)‖ = 2 * (x k).ofLp 0 := by
      rw [hgrad_xk, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    have hpert : (ρ / ‖gradient f (x k)‖) • gradient f (x k) = ρ • e₀ := by
      rw [hnorm_grad, hgrad_xk, smul_smul]
      congr 1; field_simp [hxk_pos.ne']
    dsimp [g]; rw [hpert]; nth_rw 1 [hxk_vec]
    rw [← sub_smul, gradient_norm_sq_eq, smul_smul]
  have hIGD : IsIGDSeq f t (fun _ ↦ 2 * ρ) x g := by
    refine isIGDSeq_iff.2 ⟨ht_pos, fun _ ↦ mul_pos zero_lt_two hρ, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hxk_pos : 0 < (x k).ofLp 0 := hρ.trans_le (hx_ge k)
      rw [hgk_eq k]
      dsimp [x]; simp only [constErrorIGDSeq1D_succ]
      rw [abs_of_pos hxk_pos, div_self hxk_pos.ne', mul_one, smul_smul, smul_smul]
      congr 2; ring
    · have hxk_vec : x k = (x k).ofLp 0 • e₀ := euclideanSpace_fin1_eq_smul (x k)
      have hgrad_xk : gradient f (x k) = (2 * (x k).ofLp 0) • e₀ := by
        rw [gradient_norm_sq_eq (x k)]; nth_rw 1 [hxk_vec]; rw [smul_smul]
      rw [hgk_eq k, hgrad_xk, ← sub_smul]
      have hcoef : 2 * ((x k).ofLp 0 - ρ) - 2 * (x k).ofLp 0 = -(2 * ρ) := by ring
      rw [hcoef, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hprod_lim : Tendsto (fun k ↦ ∏ i ∈ Finset.range k, (1 - 2 * t i)) atTop (𝓝 0) := by
    have hsum_div : ¬ Summable (fun i ↦ 2 * t i) := fun h ↦
      ht_div ((h.mul_left (1 / 2 : ℝ)).congr fun i ↦ by ring)
    have hsum_atTop : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, (2 * t i)) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i ↦ by linarith [(ht_mem i).1])).1
        hsum_div
    have hinv_lim : Tendsto (fun k ↦ (1 + ∑ i ∈ Finset.range k, (2 * t i))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hsum_atTop)
    refine squeeze_zero (fun k ↦ Finset.prod_nonneg fun i _ ↦ by linarith [(ht_mem i).2])
      (fun k ↦ ?_) hinv_lim
    have hterm : ∀ i, 1 - 2 * t i ≤ (1 + 2 * t i)⁻¹ := fun i ↦ by
      have hpos : 0 < 1 + 2 * t i := by linarith [(ht_mem i).1]
      rw [inv_eq_one_div, le_div_iff₀ hpos]
      nlinarith [sq_nonneg (2 * t i)]
    have hle1 : ∏ i ∈ Finset.range k, (1 - 2 * t i) ≤
        ∏ i ∈ Finset.range k, (1 + 2 * t i)⁻¹ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hnn : 0 ≤ ∏ i ∈ Finset.range k, (1 - 2 * t i) :=
          Finset.prod_nonneg fun i _ ↦ by linarith [(ht_mem i).2]
        exact mul_le_mul ih (hterm k) (by linarith [(ht_mem k).2])
          (Finset.prod_nonneg fun i _ ↦ inv_nonneg.2 (by linarith [(ht_mem i).1]))
    rw [Finset.prod_inv_distrib] at hle1
    have hge_prod : 0 < 1 + ∑ i ∈ Finset.range k, (2 * t i) := by
      have hsnn : 0 ≤ ∑ i ∈ Finset.range k, (2 * t i) :=
        Finset.sum_nonneg fun i _ ↦ by linarith [(ht_mem i).1]
      linarith
    have hinv2 := inv_anti₀ hge_prod (one_add_sum_le_prod_one_add
      (fun i ↦ by linarith [(ht_mem i).1]) k)
    exact hle1.trans hinv2
  have hx_lim : Tendsto x atTop (𝓝 (ρ • e₀)) := by
    have hcoord_lim : Tendsto (fun k ↦ (x k).ofLp 0) atTop (𝓝 ρ) := by
      have h0 : Tendsto (fun k ↦ (x₀.ofLp 0 - ρ) * ∏ i ∈ Finset.range k, (1 - 2 * t i))
          atTop (𝓝 0) := by
        simpa using hprod_lim.const_mul (x₀.ofLp 0 - ρ)
      have h1 : Tendsto (fun k ↦ ρ + ((x k).ofLp 0 - ρ)) atTop (𝓝 (ρ + 0)) :=
        tendsto_const_nhds.add (h0.congr fun k ↦ (hcoord_prod k).symm)
      simpa using h1
    have hvec : Tendsto (fun k ↦ (x k).ofLp 0 • e₀) atTop (𝓝 (ρ • e₀)) :=
      hcoord_lim.smul_const e₀
    exact hvec.congr fun k ↦ (euclideanSpace_fin1_eq_smul (x k)).symm
  have hnot_stat : ¬ IsStationaryPoint f (ρ • e₀) := by
    rw [isStationaryPoint_iff, gradient_norm_sq_eq, smul_smul]
    intro h0
    have hn : ‖(2 * ρ) • e₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one] at hn
    linarith
  exact ⟨hf_lip, hIGD, hx_ge, hx_lim, hnot_stat⟩

/-! ### Corollary 3.5 and Remark D.1 (`SAM`, `RSAM`, `VaSSO`, `F-SAM`) -/

private lemma limsup_mul_lt_two {L : ℝ} (hL : 0 < L) {ρ : ℕ → ℝ}
    (hρ : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal)) :
    Filter.limsup (fun k ↦ ((L * ρ k : ℝ) : EReal)) atTop < 2 := by
  obtain ⟨M, hM_lt, hM_ev⟩ := exists_eventually_le_lt_of_limsup_lt hρ
  have hLM_lt : L * M < 2 := by
    have := mul_lt_mul_of_pos_left hM_lt hL
    rwa [mul_div_cancel₀ 2 hL.ne'] at this
  exact limsup_ereal_lt_two_of_eventually_le hLM_lt
    (hM_ev.mono fun _ hk ↦ mul_le_mul_of_nonneg_left hk hL.le)

/-- **Corollary 3.5(i)**: Under `IsC1LipschitzGrad L f`, `IsGeneralNormSAMSeq f t ρ d x`,
`∑ t_k = ∞`, `t_k ↓ 0`, `∑ t_k ρ_k < ∞`, `limsup ρ_k < 2 / L`, and `inf_k f(x^k) > -∞`,
`∇ f (x^k) → 0` and every accumulation point of `{x^k}` is stationary. -/
theorem coro_general_part_i {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {d x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsGeneralNormSAMSeq f t ρ d x)
    (ht_div : ¬ Summable t) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasTendstoZeroGrad f x ∧ HasStationaryClusterPts f x :=
  convergence_IGD_part_i hf (hseq.isIGDSeq hf) ht_div ht_anti ht_lim
    ((htρ_sum.mul_left L).congr fun k ↦ by ring) (limsup_mul_lt_two hf.pos hρ_limsup) hf_bdd

/-- **Corollary 3.5(ii)**: Under the hypotheses of Corollary 3.5, if `xBar` is an accumulation
point of `{x^k}`, then `f(x^k) → f(xBar)`. -/
theorem coro_general_part_ii {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {d x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsGeneralNormSAMSeq f t ρ d x)
    (ht_lim : Tendsto t atTop (𝓝 0)) (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
  convergence_IGD_part_ii hf (hseq.isIGDSeq hf) ht_lim
    ((htρ_sum.mul_left L).congr fun k ↦ by ring) (limsup_mul_lt_two hf.pos hρ_limsup) hf_bdd hxBar

/-- **Corollary 3.5(iii)**: Under the hypotheses of Corollary 3.5 plus the KL property at `xBar`,
the desingularizing sum bound, `∑ t_k / φ'(∑_{i ≥ k} L t_i ρ_i) < ∞`, and `f(x^k) > f(xBar)`
eventually, `x^k → xBar`. -/
theorem coro_general_part_iii {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {d x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsGeneralNormSAMSeq f t ρ d x)
    (ht_lim : Tendsto t atTop (𝓝 0)) (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x)
    {η : ℝ} {φ : ℝ → ℝ} (hKL : SatisfiesKLAtWith f xBar η φ)
    (hdesing : SatisfiesDesingularizingSumBound η φ)
    (hsum_phi : Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (L * ρ (k + i))))⁻¹))
    (hgt : ∀ᶠ k in atTop, f xBar < f (x k)) :
    Tendsto x atTop (𝓝 xBar) :=
  convergence_IGD_part_iii hf (hseq.isIGDSeq hf) ht_lim
    ((htρ_sum.mul_left L).congr fun k ↦ by ring) (limsup_mul_lt_two hf.pos hρ_limsup) hf_bdd
    hxBar hKL hdesing hsum_phi hgt

/-- **Corollary 3.5(iii) global-minimizer dichotomy**: either `f(x^k) = f(xBar)` for some `k`, or
`x^k → xBar`. -/
theorem coro_general_global_min {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {d x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsGeneralNormSAMSeq f t ρ d x)
    (ht_lim : Tendsto t atTop (𝓝 0)) (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : MapClusterPt xBar atTop x)
    (hmin : IsMinOn f Set.univ xBar)
    {η : ℝ} {φ : ℝ → ℝ} (hKL : SatisfiesKLAtWith f xBar η φ)
    (hdesing : SatisfiesDesingularizingSumBound η φ)
    (hsum_phi : Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (L * ρ (k + i))))⁻¹)) :
    (∃ k, f (x k) = f xBar) ∨ Tendsto x atTop (𝓝 xBar) :=
  convergence_IGD_global_min hf (hseq.isIGDSeq hf) ht_lim
    ((htρ_sum.mul_left L).congr fun k ↦ by ring) (limsup_mul_lt_two hf.pos hρ_limsup) hf_bdd
    hxBar hmin hKL hdesing hsum_phi

private lemma coro_general_all {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {d x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hg : IsGeneralNormSAMSeq f t ρ d x)
    (ht_div : ¬ Summable t) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasTendstoZeroGrad f x ∧ HasStationaryClusterPts f x ∧
      (∀ xBar, MapClusterPt xBar atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
      (∀ xBar, MapClusterPt xBar atTop x → ∀ η φ, SatisfiesKLAtWith f xBar η φ →
        SatisfiesDesingularizingSumBound η φ →
        Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (L * ρ (k + i))))⁻¹) →
        (∀ᶠ k in atTop, f xBar < f (x k)) → Tendsto x atTop (𝓝 xBar)) :=
  ⟨(coro_general_part_i hf hg ht_div ht_anti ht_lim htρ_sum hρ_limsup hf_bdd).1,
    (coro_general_part_i hf hg ht_div ht_anti ht_lim htρ_sum hρ_limsup hf_bdd).2,
    fun _ hxBar ↦ coro_general_part_ii hf hg ht_lim htρ_sum hρ_limsup hf_bdd hxBar,
    fun _ hxBar _ _ hKL hd hs hgt ↦
      coro_general_part_iii hf hg ht_lim htρ_sum hρ_limsup hf_bdd hxBar hKL hd hs hgt⟩

/-- **Remark D.1 (SAM)**: specialization of Corollary 3.5 to `IsSAMSeq f t ρ x`. -/
theorem sam_convergence {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsSAMSeq f t ρ x)
    (ht_pos : ∀ k, 0 < t k) (hρ_pos : ∀ k, 0 < ρ k) (hgrad : ∀ k, gradient f (x k) ≠ 0)
    (ht_div : ¬ Summable t) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasTendstoZeroGrad f x ∧ HasStationaryClusterPts f x ∧
      (∀ xBar, MapClusterPt xBar atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
      (∀ xBar, MapClusterPt xBar atTop x → ∀ η φ, SatisfiesKLAtWith f xBar η φ →
        SatisfiesDesingularizingSumBound η φ →
        Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (L * ρ (k + i))))⁻¹) →
        (∀ᶠ k in atTop, f xBar < f (x k)) → Tendsto x atTop (𝓝 xBar)) :=
  coro_general_all hf (hseq.isGeneralNormSAMSeq ht_pos hρ_pos hgrad) ht_div ht_anti ht_lim
    htρ_sum hρ_limsup hf_bdd

/-- **Remark D.1 (RSAM)**: specialization of Corollary 3.5 to `IsRSAMSeq f lam t ρ Δ x`. -/
theorem rsam_convergence {n : ℕ} {L lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {Δ x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsRSAMSeq f lam t ρ Δ x)
    (ht_pos : ∀ k, 0 < t k) (hρ_pos : ∀ k, 0 < ρ k)
    (hd : ∀ k, Δ k + lam • gradient f (x k + Δ k) ≠ 0)
    (ht_div : ¬ Summable t) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasTendstoZeroGrad f x ∧ HasStationaryClusterPts f x ∧
      (∀ xBar, MapClusterPt xBar atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
      (∀ xBar, MapClusterPt xBar atTop x → ∀ η φ, SatisfiesKLAtWith f xBar η φ →
        SatisfiesDesingularizingSumBound η φ →
        Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (L * ρ (k + i))))⁻¹) →
        (∀ᶠ k in atTop, f xBar < f (x k)) → Tendsto x atTop (𝓝 xBar)) :=
  coro_general_all hf (hseq.isGeneralNormSAMSeq ht_pos hρ_pos hd) ht_div ht_anti ht_lim htρ_sum
    hρ_limsup hf_bdd

/-- **Remark D.1 (VaSSO)**: specialization of Corollary 3.5 to `IsVaSSOSeq f θ t ρ d x`. -/
theorem vasso_convergence {n : ℕ} {L θ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {d x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsVaSSOSeq f θ t ρ d x)
    (ht_pos : ∀ k, 0 < t k) (hρ_pos : ∀ k, 0 < ρ k) (hd : ∀ k, d (k + 1) ≠ 0)
    (ht_div : ¬ Summable t) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasTendstoZeroGrad f x ∧ HasStationaryClusterPts f x ∧
      (∀ xBar, MapClusterPt xBar atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
      (∀ xBar, MapClusterPt xBar atTop x → ∀ η φ, SatisfiesKLAtWith f xBar η φ →
        SatisfiesDesingularizingSumBound η φ →
        Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (L * ρ (k + i))))⁻¹) →
        (∀ᶠ k in atTop, f xBar < f (x k)) → Tendsto x atTop (𝓝 xBar)) :=
  coro_general_all hf (hseq.isGeneralNormSAMSeq ht_pos hρ_pos hd) ht_div ht_anti ht_lim htρ_sum
    hρ_limsup hf_bdd

/-- **Remark D.1 (F-SAM)**: specialization of Corollary 3.5 to `IsFSAMSeq f θ σ t ρ m d x`. -/
theorem fsam_convergence {n : ℕ} {L θ σ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t ρ : ℕ → ℝ} {m d x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf : IsC1LipschitzGrad L f) (hseq : IsFSAMSeq f θ σ t ρ m d x)
    (ht_pos : ∀ k, 0 < t k) (hρ_pos : ∀ k, 0 < ρ k) (hd : ∀ k, d k ≠ 0)
    (ht_div : ¬ Summable t) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_limsup : Filter.limsup (fun k ↦ (ρ k : EReal)) atTop < ((2 / L : ℝ) : EReal))
    (hf_bdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    HasTendstoZeroGrad f x ∧ HasStationaryClusterPts f x ∧
      (∀ xBar, MapClusterPt xBar atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
      (∀ xBar, MapClusterPt xBar atTop x → ∀ η φ, SatisfiesKLAtWith f xBar η φ →
        SatisfiesDesingularizingSumBound η φ →
        Summable (fun k ↦ t k * (deriv φ (∑' i, t (k + i) * (L * ρ (k + i))))⁻¹) →
        (∀ᶠ k in atTop, f xBar < f (x k)) → Tendsto x atTop (𝓝 xBar)) :=
  coro_general_all hf (hseq.isGeneralNormSAMSeq ht_pos hρ_pos hd) ht_div ht_anti ht_lim htρ_sum
    hρ_limsup hf_bdd

end Papers.arxiv_2401_08060
