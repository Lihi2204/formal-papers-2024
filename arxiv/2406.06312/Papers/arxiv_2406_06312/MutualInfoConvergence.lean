module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.MutualInfoStationary

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Asymptotic Convergence and Upper Bound `thm:mutual` of `miEstMachine` (`alg:mut_est`)

Formalizes single-communicating-class aperiodic Perron–Frobenius convergence of
`(miEstMachine hn hm hc hβ hδ).stateDist p t` to `miStationary`, the worst-case asymptotic
error bound `(miEstEstimator hn hm hc hβ hδ).worstCaseErrProb ε ≤ δ`, and the non-asymptotic
minimax upper bound `thm_mutual_upper` of Theorem 2 (`\label{thm:mutual}`, lines 117–120).

## Main declarations

- **Asymptotic convergence**: `miEstMachine_stateDist_tendsto`.
- **Asymptotic error bound (`lem:bias_mach2`)**: `miStationary_errProb_eq`,
  `miStationary_bias_errProb_le`, `miEstEstimator_errProb_tendsto`,
  `miEstEstimator_limsup_errProb_le`, `miEstEstimator_worstCaseErrProb_le`.
- **Minimax upper bound (`thm:mutual`)**: `thm_mutual_upper`,
  `minimaxMutualInfoStates_pos_of_upper_bound`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Communicating-Class Perron–Frobenius State Convergence -/

section MachineConvergence

private lemma samaniegoMatrix_diag_pos_of_pos' {S : ℕ} (hS : 2 ≤ S) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (sb : Fin S) :
    0 < samaniegoMatrix S θ sb sb := by
  have hdenom : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [samaniegoMatrix_apply]
  have h1 : ¬ sb.val = sb.val + 1 := by omega
  have h2 : ¬ sb.val + 1 = sb.val := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases hs0 : sb.val = 0
  · have hpos : (0 : ℝ) < ((S - 1 - sb.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq : 0 < 1 - θ := sub_pos.mpr hθ1
    have hnn : 0 ≤ (sb.val : ℝ) / ((S - 1 : ℕ) : ℝ) * θ := by positivity
    linarith [mul_pos (div_pos hpos hdenom) hq]
  · have hpos : (0 : ℝ) < (sb.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hq : 0 ≤ 1 - θ := (sub_pos.mpr hθ1).le
    have hnn : 0 ≤ ((S - 1 - sb.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - θ) := by positivity
    linarith [mul_pos (div_pos hpos hdenom) hθ0]

private lemma samaniegoMatrix_step_up_pos_of_pos' {S : ℕ} (hS : 2 ≤ S) {θ : ℝ}
    (hθ0 : 0 < θ) {sb sb' : Fin S} (h : sb'.val = sb.val + 1) :
    0 < samaniegoMatrix S θ sb sb' := by
  have hdenom : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [samaniegoMatrix_apply]
  simp only [h, ↓reduceIte]
  have hpos : (0 : ℝ) < ((S - 1 - sb.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := sb'.isLt; omega)
  exact mul_pos (div_pos hpos hdenom) hθ0

private lemma samaniegoMatrix_step_down_pos_of_pos' {S : ℕ} (hS : 2 ≤ S) {θ : ℝ}
    (hθ1 : θ < 1) {sb sb' : Fin S} (h : sb'.val + 1 = sb.val) :
    0 < samaniegoMatrix S θ sb sb' := by
  have hdenom : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [samaniegoMatrix_apply]
  have hne : ¬ (sb'.val = sb.val + 1) := by omega
  simp only [hne, h, ↓reduceIte]
  have hpos : (0 : ℝ) < (sb.val : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (div_pos hpos hdenom) (sub_pos.mpr hθ1)

private lemma miEpochBiasKernel_diag_pos {M S_b : ℕ} (hM : 2 ≤ M) (hSb : 2 ≤ S_b)
    (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) (sb : Fin S_b) :
    0 < miEpochBiasKernel M S_b k sb sb := by
  rw [miEpochBiasKernel_def]
  by_cases hsat : k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0
  · simp [hsat]
  · simp only [hsat, ↓reduceIte]
    have ⟨hθ0, hθ1⟩ := miCounterBiasTheta_pos_and_lt_one (by omega : 1 ≤ M) hsat
    exact samaniegoMatrix_diag_pos_of_pos' hSb hθ0 hθ1 sb

private lemma miEpochStayKernel_pow_le_transMatrix_pow {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (sb : Fin (miBiasStates (clockStates (n * m) c) β δ)) (t : ℕ)
    (u u' : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c))) :
    ((miEpochStayKernel hn hm hc p) ^ t) u u' ≤
      (((miEstMachine hn hm hc hβ hδ).transMatrix p) ^ t)
        (miProdEquiv n m c β δ (u, sb)) (miProdEquiv n m c β δ (u', sb)) := by
  let P := (miEstMachine hn hm hc hβ hδ).transMatrix p
  let Q := miEpochStayKernel hn hm hc p
  have hP_nn : ∀ a b, 0 ≤ P a b :=
    ((miEstMachine hn hm hc hβ hδ).transMatrix_isStochasticMatrix p).nonneg
  have hQ_nn := miEpochStayKernel_nonneg hn hm hc p
  have hstep1 : ∀ a b, Q a b ≤
      P (miProdEquiv n m c β δ (a, sb)) (miProdEquiv n m c β δ (b, sb)) := by
    intro a b
    dsimp only [P, Q]
    rw [miTransMatrix_prodEquiv_eq]
    simp only [↓reduceIte, mul_one]
    have hex : 0 ≤ if b = miInitEpochU hn hm hc then
        ∑ k : Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
            Fin (2 * clockStates (n * m) c),
          miEpochExitKernel hn hm hc p k a *
            miEpochBiasKernel (clockStates (n * m) c)
              (miBiasStates (clockStates (n * m) c) β δ) k sb sb
      else 0 := by
      split_ifs
      · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (miEpochExitKernel_nonneg hn hm hc p k a) ?_
        have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
        have hSb2 : 2 ≤ miBiasStates (clockStates (n * m) c) β δ :=
          miBiasStates_ge_two (by omega : 1 ≤ clockStates (n * m) c) hβ hδ
        exact (miEpochBiasKernel_diag_pos hM2 hSb2 k sb).le
      · exact le_rfl
    linarith
  induction t generalizing u u' with
  | zero =>
    by_cases h : u = u'
    · subst h; simp
    · have h' : miProdEquiv n m c β δ (u, sb) ≠ miProdEquiv n m c β δ (u', sb) := fun heq ↦
        h (congrArg Prod.fst ((miProdEquiv n m c β δ).injective heq))
      simp [h, h']
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← (miProdEquiv n m c β δ).sum_comp]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hcol : ∀ w, (Q ^ t) u w * Q w u' ≤
        ((P ^ t) (miProdEquiv n m c β δ (u, sb)) (miProdEquiv n m c β δ (w, sb))) *
          P (miProdEquiv n m c β δ (w, sb)) (miProdEquiv n m c β δ (u', sb)) := fun w ↦
      mul_le_mul (ih u w) (hstep1 w u') (hQ_nn w u') (Matrix.pow_apply_nonneg hP_nn t _ _)
    calc ∑ w, (Q ^ t) u w * Q w u'
        ≤ ∑ w, (P ^ t) (miProdEquiv n m c β δ (u, sb)) (miProdEquiv n m c β δ (w, sb)) *
            P (miProdEquiv n m c β δ (w, sb)) (miProdEquiv n m c β δ (u', sb)) :=
          Finset.sum_le_sum fun w _ ↦ hcol w
      _ ≤ ∑ w, ∑ sb'',
            (P ^ t) (miProdEquiv n m c β δ (u, sb)) (miProdEquiv n m c β δ (w, sb'')) *
              P (miProdEquiv n m c β δ (w, sb'')) (miProdEquiv n m c β δ (u', sb)) :=
          Finset.sum_le_sum fun w _ ↦ Finset.single_le_sum
            (f := fun sb'' ↦
              (P ^ t) (miProdEquiv n m c β δ (u, sb)) (miProdEquiv n m c β δ (w, sb'')) *
                P (miProdEquiv n m c β δ (w, sb'')) (miProdEquiv n m c β δ (u', sb)))
            (fun sb'' _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP_nn t _ _) (hP_nn _ _))
            (Finset.mem_univ sb)

private lemma miEpochStayKernel_pow_to_top_pos {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c : ℝ}
    (hc : 0 < c) (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)))
    (hu : 1 ≤ u.2.1.val) :
    0 < ((miEpochStayKernel hn hm hc p) ^ (clockStates (n * m) c - 1 - u.2.1.val)) u
      (u.1, ⟨clockStates (n * m) c - 1,
        by have := clockStates_ge_two (n := n * m) (by nlinarith) hc; omega⟩, u.2.2) := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  let Q := miEpochStayKernel hn hm hc p
  have hQ_nn := miEpochStayKernel_nonneg hn hm hc p
  set d := clockStates (n * m) c - 1 - u.2.1.val
  have hclk_eq : u.2.1.val + d = clockStates (n * m) c - 1 := by
    have := u.2.1.isLt; omega
  clear_value d
  induction d generalizing u with
  | zero =>
    have hclk_top : u.2.1 = ⟨clockStates (n * m) c - 1, by omega⟩ := Fin.ext (by omega)
    have heq : u = (u.1, ⟨clockStates (n * m) c - 1, by omega⟩, u.2.2) := by
      ext <;> simp [hclk_top]
    rw [pow_zero, ← heq]; simp
  | succ d ih =>
    have hnext : u.2.1.val + 1 < clockStates (n * m) c := by omega
    let v : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
        (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
          Fin (2 * clockStates (n * m) c)) :=
      (u.1, ⟨u.2.1.val + 1, hnext⟩, u.2.2)
    have huv : 0 < Q u v := by
      dsimp only [Q, v]
      rw [miEpochStayKernel_apply]
      have hne0 : u.2.1.val ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, clkStayKernel_apply]
      have hne_clk : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates (n * m) c)) ≠ u.2.1 :=
        Fin.ne_of_val_ne (by simp)
      simp only [hne_clk, ↓reduceIte, hnext, ↓reduceDIte, zero_add, one_mul]
      have hcnt := miNextCntPMF_self_ge_eighth hM2 p u.1 u.2.2
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(u.2.1.val : ℤ)) := by positivity
      exact mul_pos (by linarith) hpow_pos
    have hih := ih v (by simp [v]) (by dsimp [v]; omega)
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun w _ ↦
        mul_nonneg (hQ_nn u w) (Matrix.pow_apply_nonneg hQ_nn d w _))
      ⟨v, Finset.mem_univ v, mul_pos huv hih⟩

private lemma miTransMatrix_hasAccess_any_to_u0 {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (u : (Fin n × Fin m) × Fin (clockStates (n * m) c) ×
      (Fin (2 * clockStates (n * m) c) × Fin (2 * clockStates (n * m) c) ×
        Fin (2 * clockStates (n * m) c)))
    (sb : Fin (miBiasStates (clockStates (n * m) c) β δ)) :
    HasAccess ((miEstMachine hn hm hc hβ hδ).transMatrix p)
      (miProdEquiv n m c β δ (u, sb))
      (miProdEquiv n m c β δ (miInitEpochU hn hm hc, sb)) := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  have hSb2 : 2 ≤ miBiasStates (clockStates (n * m) c) β δ :=
    miBiasStates_ge_two (by omega : 1 ≤ clockStates (n * m) c) hβ hδ
  let M := clockStates (n * m) c
  let S_b := miBiasStates M β δ
  let P := (miEstMachine hn hm hc hβ hδ).transMatrix p
  let Q := miEpochStayKernel hn hm hc p
  have hP_nn : ∀ a b, 0 ≤ P a b :=
    ((miEstMachine hn hm hc hβ hδ).transMatrix_isStochasticMatrix p).nonneg
  have exit_pos : ∀ (xy : Fin n × Fin m)
      (k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M)),
      0 < P (miProdEquiv n m c β δ ((xy, ⟨M - 1, by omega⟩, k), sb))
        (miProdEquiv n m c β δ (miInitEpochU hn hm hc, sb)) := fun xy k ↦ by
    dsimp only [P]
    rw [miTransMatrix_prodEquiv_eq]
    simp only [↓reduceIte]
    have hq_nn : 0 ≤ Q (xy, ⟨M - 1, by omega⟩, k) (miInitEpochU hn hm hc) * (1 : ℝ) := by
      rw [mul_one]; exact miEpochStayKernel_nonneg hn hm hc p _ _
    have hex : 0 < miEpochExitKernel hn hm hc p k (xy, ⟨M - 1, by omega⟩, k) *
        miEpochBiasKernel M S_b k sb sb := by
      rw [miEpochExitKernel_apply]
      have hne0 : (clockStates (n * m) c - 1 : ℕ) ≠ 0 := by omega
      have hsum : (clockStates (n * m) c - 1) + 1 = clockStates (n * m) c := by omega
      dsimp only [M]
      simp only [hne0, ↓reduceIte, clkExitVec_def, hsum]
      have hcnt := miNextCntPMF_self_ge_eighth hM2 p xy k
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((clockStates (n * m) c - 1 : ℕ) : ℤ)) := by positivity
      exact mul_pos (mul_pos hpow (by linarith)) (miEpochBiasKernel_diag_pos hM2 hSb2 k sb)
    have hsum_pos : 0 < ∑ k' : Fin (2 * M) × Fin (2 * M) × Fin (2 * M),
        miEpochExitKernel hn hm hc p k' (xy, ⟨M - 1, by omega⟩, k) *
          miEpochBiasKernel M S_b k' sb sb :=
      Finset.sum_pos' (fun k' _ ↦ mul_nonneg (miEpochExitKernel_nonneg hn hm hc p k' _)
        ((miEpochBiasKernel_diag_pos hM2 hSb2 k' sb).le)) ⟨k, Finset.mem_univ k, hex⟩
    linarith
  by_cases hu0 : u.2.1.val = 0
  · obtain ⟨xy, hxy⟩ := exists_pos_pmf_prod hn hm p
    let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
    let v₁ : (Fin n × Fin m) × Fin M × (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :=
      (xy, ⟨1, by omega⟩, (cnt1, cnt1, cnt1))
    have huv₁ : 0 < P (miProdEquiv n m c β δ (u, sb)) (miProdEquiv n m c β δ (v₁, sb)) := by
      have hq : 0 < Q u v₁ := by
        dsimp only [Q, v₁, cnt1, M]
        rw [miEpochStayKernel_apply]
        simp only [hu0, ↓reduceIte]
        by_cases h2M : 2 < clockStates (n * m) c
        · have hne12 : (⟨1, by omega⟩ : Fin (clockStates (n * m) c)) ≠ ⟨2, h2M⟩ :=
            Fin.ne_of_val_ne (by simp)
          simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
          exact mul_pos (mul_pos hxy (by norm_num)) one_pos
        · simp only [h2M, ↓reduceDIte, add_zero]
          exact mul_pos (mul_pos hxy (by norm_num)) one_pos
      have hpow1 := miEpochStayKernel_pow_le_transMatrix_pow hn hm hc hβ hδ p sb 1 u v₁
      rw [pow_one, pow_one] at hpow1
      exact lt_of_lt_of_le hq hpow1
    have hv₁_top : 0 < (Q ^ (M - 2)) v₁ (xy, ⟨M - 1, by omega⟩, (cnt1, cnt1, cnt1)) := by
      have htop := miEpochStayKernel_pow_to_top_pos hn hm hc p v₁ (by simp [v₁])
      simpa [Q, M, v₁, show clockStates (n * m) c - 1 - 1 = clockStates (n * m) c - 2 by omega]
        using htop
    have hp_top : 0 < (P ^ (M - 2)) (miProdEquiv n m c β δ (v₁, sb))
        (miProdEquiv n m c β δ ((xy, ⟨M - 1, by omega⟩, (cnt1, cnt1, cnt1)), sb)) :=
      lt_of_lt_of_le hv₁_top (miEpochStayKernel_pow_le_transMatrix_pow hn hm hc hβ hδ p sb _ _ _)
    have hacc1 : HasAccess P (miProdEquiv n m c β δ (u, sb))
        (miProdEquiv n m c β δ (v₁, sb)) := hasAccess_of_pos huv₁
    have hacc2 : HasAccess P (miProdEquiv n m c β δ (v₁, sb))
        (miProdEquiv n m c β δ (miInitEpochU hn hm hc, sb)) := by
      refine ⟨M - 2 + 1, by omega, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP_nn (M - 2) _ w)
        (hP_nn w _))
        ⟨miProdEquiv n m c β δ ((xy, ⟨M - 1, by omega⟩, (cnt1, cnt1, cnt1)), sb),
          Finset.mem_univ _, mul_pos hp_top (exit_pos xy (cnt1, cnt1, cnt1))⟩
    exact hacc1.trans hP_nn hacc2
  · have hu1 : 1 ≤ u.2.1.val := Nat.one_le_iff_ne_zero.mpr hu0
    have hq_top : 0 < (Q ^ (M - 1 - u.2.1.val)) u (u.1, ⟨M - 1, by omega⟩, u.2.2) :=
      miEpochStayKernel_pow_to_top_pos hn hm hc p u hu1
    have hp_top : 0 < (P ^ (M - 1 - u.2.1.val)) (miProdEquiv n m c β δ (u, sb))
        (miProdEquiv n m c β δ ((u.1, ⟨M - 1, by omega⟩, u.2.2), sb)) :=
      lt_of_lt_of_le hq_top (miEpochStayKernel_pow_le_transMatrix_pow hn hm hc hβ hδ p sb _ _ _)
    refine ⟨M - 1 - u.2.1.val + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hP_nn _ _ w) (hP_nn w _))
      ⟨miProdEquiv n m c β δ ((u.1, ⟨M - 1, by omega⟩, u.2.2), sb), Finset.mem_univ _,
        mul_pos hp_top (exit_pos u.1 u.2.2)⟩

private lemma miTransMatrix_hasAccess_u0_sb {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (sb sb' : Fin (miBiasStates (clockStates (n * m) c) β δ)) :
    HasAccess ((miEstMachine hn hm hc hβ hδ).transMatrix p)
      (miProdEquiv n m c β δ (miInitEpochU hn hm hc, sb))
      (miProdEquiv n m c β δ (miInitEpochU hn hm hc, sb')) := by
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  let M := clockStates (n * m) c
  let S_b := miBiasStates M β δ
  have hSb2 : 2 ≤ S_b := miBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let P := (miEstMachine hn hm hc hβ hδ).transMatrix p
  let u₀ := miInitEpochU hn hm hc
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  let k₁ : Fin (2 * M) × Fin (2 * M) × Fin (2 * M) := (cnt1, cnt1, cnt1)
  have hP_nn : ∀ a b, 0 ≤ P a b :=
    ((miEstMachine hn hm hc hβ hδ).transMatrix_isStochasticMatrix p).nonneg
  obtain ⟨xy, hxy⟩ := exists_pos_pmf_prod hn hm p
  let u_top : (Fin n × Fin m) × Fin M × (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :=
    (xy, ⟨M - 1, by omega⟩, k₁)
  have hsat1 : ¬ (k₁.1.val = 0 ∨ k₁.2.1.val = 0 ∨ k₁.2.2.val = 0) := by simp [k₁, cnt1]
  have ⟨h01, h11⟩ := miCounterBiasTheta_pos_and_lt_one (by omega : 1 ≤ M) hsat1
  have hadj : ∀ a b : Fin S_b, (a = b ∨ b.val = a.val + 1 ∨ b.val + 1 = a.val) →
      HasAccess P (miProdEquiv n m c β δ (u₀, a)) (miProdEquiv n m c β δ (u₀, b)) := by
    intro a b hab
    have hq_top : 0 < ((miEpochStayKernel hn hm hc p) ^ (M - 1)) u₀ u_top :=
      miEpochStayKernel_pow_pos_path hn hm hc p hxy (by omega) (M - 1) (by omega) (by omega)
    have hp_top : 0 < (P ^ (M - 1)) (miProdEquiv n m c β δ (u₀, a))
        (miProdEquiv n m c β δ (u_top, a)) :=
      lt_of_lt_of_le hq_top (miEpochStayKernel_pow_le_transMatrix_pow hn hm hc hβ hδ p a _ _ _)
    have hexit : 0 < miEpochExitKernel hn hm hc p k₁ u_top := by
      rw [miEpochExitKernel_apply]
      have hne0 : (clockStates (n * m) c - 1 : ℕ) ≠ 0 := by omega
      have hsum : (clockStates (n * m) c - 1) + 1 = clockStates (n * m) c := by omega
      dsimp only [u_top, M]
      simp only [hne0, ↓reduceIte, clkExitVec_def, hsum]
      have hcnt := miNextCntPMF_self_ge_eighth hM2 p xy k₁
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((clockStates (n * m) c - 1 : ℕ) : ℤ)) := by positivity
      exact mul_pos hpow (by linarith)
    have hbias_pos : 0 < miEpochBiasKernel M S_b k₁ a b := by
      rw [miEpochBiasKernel_def]
      simp only [hsat1, ↓reduceIte]
      rcases hab with rfl | hup | hdn
      · exact samaniegoMatrix_diag_pos_of_pos' hSb2 h01 h11 a
      · exact samaniegoMatrix_step_up_pos_of_pos' hSb2 h01 hup
      · exact samaniegoMatrix_step_down_pos_of_pos' hSb2 h11 hdn
    have hp_exit : 0 < P (miProdEquiv n m c β δ (u_top, a))
        (miProdEquiv n m c β δ (u₀, b)) := by
      dsimp only [P, u₀]
      rw [miTransMatrix_prodEquiv_eq]
      simp only [↓reduceIte]
      have hq_nn : 0 ≤ miEpochStayKernel hn hm hc p u_top (miInitEpochU hn hm hc) *
          (if a = b then 1 else 0) :=
        mul_nonneg (miEpochStayKernel_nonneg hn hm hc p _ _) (by split_ifs <;> norm_num)
      have hsum_pos : 0 < ∑ k : Fin (2 * M) × Fin (2 * M) × Fin (2 * M),
          miEpochExitKernel hn hm hc p k u_top * miEpochBiasKernel M S_b k a b := by
        refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (miEpochExitKernel_nonneg hn hm hc p k _) ?_)
          ⟨k₁, Finset.mem_univ k₁, mul_pos hexit hbias_pos⟩
        rw [miEpochBiasKernel_def]
        by_cases hsat : k.1.val = 0 ∨ k.2.1.val = 0 ∨ k.2.2.val = 0
        · simp [hsat, Matrix.one_apply]; split_ifs <;> norm_num
        · simp only [hsat, ↓reduceIte]
          have ⟨h0, h1⟩ := miCounterBiasTheta_pos_and_lt_one (by omega : 1 ≤ M) hsat
          exact (samaniegoMatrix_isStochasticMatrix hSb2 h0.le h1.le).nonneg a b
      linarith
    refine ⟨(M - 1) + 1, by omega, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun w _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hP_nn (M - 1) _ w) (hP_nn w _))
      ⟨miProdEquiv n m c β δ (u_top, a), Finset.mem_univ _, mul_pos hp_top hp_exit⟩
  have hup : ∀ (d : ℕ) (a b : Fin S_b), b.val = a.val + d →
      HasAccess P (miProdEquiv n m c β δ (u₀, a)) (miProdEquiv n m c β δ (u₀, b)) := by
    intro d
    induction d with
    | zero => intro a b h; obtain rfl := Fin.ext h.symm; exact hadj a a (Or.inl rfl)
    | succ d ih =>
      intro a b h
      let mid : Fin S_b := ⟨b.val - 1, by omega⟩
      exact (ih a mid (by dsimp [mid]; omega)).trans hP_nn
        (hadj mid b (Or.inr (Or.inl (by dsimp [mid]; omega))))
  have hdown : ∀ (d : ℕ) (a b : Fin S_b), a.val = b.val + d →
      HasAccess P (miProdEquiv n m c β δ (u₀, a)) (miProdEquiv n m c β δ (u₀, b)) := by
    intro d
    induction d with
    | zero => intro a b h; obtain rfl := Fin.ext h; exact hadj a a (Or.inl rfl)
    | succ d ih =>
      intro a b h
      let mid : Fin S_b := ⟨a.val - 1, by omega⟩
      exact (hadj a mid (Or.inr (Or.inr (by dsimp [mid]; omega)))).trans hP_nn
        (ih mid b (by dsimp [mid]; omega))
  rcases le_total sb.val sb'.val with h | h
  · exact hup (sb'.val - sb.val) sb sb' (by omega)
  · exact hdown (sb.val - sb'.val) sb sb' (by omega)

/-- Convergence of the composite machine distribution `(miEstMachine hn hm hc hβ hδ).stateDist p t`
to `miStationary hn hm hc hβ hδ p` as `t → ∞`. -/
theorem miEstMachine_stateDist_tendsto {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m))
    (s : Fin (miTotalStates n m c β δ)) :
    Tendsto (fun t : ℕ ↦ ((miEstMachine hn hm hc hβ hδ).stateDist p t s).toReal)
      atTop (𝓝 (miStationary hn hm hc hβ hδ p s)) := by
  classical
  have hM2 : 2 ≤ clockStates (n * m) c := clockStates_ge_two (by nlinarith) hc
  let M := clockStates (n * m) c
  let S_b := miBiasStates M β δ
  have hSb2 : 2 ≤ S_b := miBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let mach := miEstMachine hn hm hc hβ hδ
  let P := mach.transMatrix p
  let init := mach.init
  let u₀ := miInitEpochU hn hm hc
  let sb₀ : Fin S_b := ⟨0, miBiasStates_pos M β δ⟩
  have hinit_eq : init = miProdEquiv n m c β δ (u₀, sb₀) := miEstMachine_init_eq hn hm hc hβ hδ
  have hP_stoch := mach.transMatrix_isStochasticMatrix p
  have hP_nn : ∀ a b, 0 ≤ P a b := hP_stoch.nonneg
  have hinit_self : HasAccess P init init := by
    rw [hinit_eq]; exact miTransMatrix_hasAccess_u0_sb hn hm hc hβ hδ p sb₀ sb₀
  have haccess_R_init : ∀ w : Fin (miTotalStates n m c β δ), HasAccess P w init := by
    intro w
    obtain ⟨⟨u, sb⟩, rfl⟩ := (miProdEquiv n m c β δ).surjective w
    rw [hinit_eq]
    exact (miTransMatrix_hasAccess_any_to_u0 hn hm hc hβ hδ p u sb).trans hP_nn
      (miTransMatrix_hasAccess_u0_sb hn hm hc hβ hδ p sb sb₀)
  let R : Set (Fin (miTotalStates n m c β δ)) := Matrix.communicatingClass P init
  have hComm : Matrix.IsCommunicatingClass P R :=
    Matrix.isCommunicatingClass_communicatingClass hP_nn hinit_self
  have hinit_R : init ∈ R := by
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
    exact ⟨hinit_self, hinit_self⟩
  have hno_exit : ∀ a ∈ R, ∀ w ∉ R, P a w = 0 := by
    intro a ha w hw
    by_contra hne
    have hpos : 0 < P a w := lt_of_le_of_ne (hP_nn a w) (Ne.symm hne)
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
      at ha hw
    exact hw ⟨ha.1.trans hP_nn (hasAccess_of_pos hpos), haccess_R_init w⟩
  have hSubStoch : Matrix.submatrixClass P R ∈ rowStochastic ℝ R := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun a b ↦ hP_nn a.1 b.1, fun a ↦ ?_⟩
    calc ∑ b : R, Matrix.submatrixClass P R a b
        = ∑ b : R, P a.1 b.1 := rfl
      _ = ∑ w ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.coe_injective⟩, P a.1 w := by
          rw [Finset.sum_map]; rfl
      _ = ∑ w : Fin (miTotalStates n m c β δ), P a.1 w := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
          exact hno_exit a.1 a.2 w fun hwR ↦
            hw (Finset.mem_map.mpr ⟨⟨w, hwR⟩, Finset.mem_univ _, rfl⟩)
      _ = 1 := hP_stoch.row_sum a.1
  have hSubIrr : (Matrix.submatrixClass P R).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hP_nn hComm
  obtain ⟨xy_pos, hxy_pos⟩ := exists_pos_pmf_prod hn hm p
  let cnt1 : Fin (2 * M) := ⟨1, by omega⟩
  let u_diag : (Fin n × Fin m) × Fin M × (Fin (2 * M) × Fin (2 * M) × Fin (2 * M)) :=
    (xy_pos, ⟨1, by omega⟩, (cnt1, cnt1, cnt1))
  let s_diag : Fin (miTotalStates n m c β δ) := miProdEquiv n m c β δ (u_diag, sb₀)
  have hs_diag_mem : s_diag ∈ R := by
    have hq : 0 < miEpochStayKernel hn hm hc p u₀ u_diag := by
      dsimp only [u₀, u_diag, cnt1, M]
      rw [miEpochStayKernel_apply, miInitEpochU_def]
      dsimp only
      simp only [↓reduceIte]
      by_cases h2M : 2 < clockStates (n * m) c
      · have hne12 : (⟨1, by omega⟩ : Fin (clockStates (n * m) c)) ≠ ⟨2, h2M⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp only [h2M, ↓reduceDIte, hne12, ↓reduceIte, add_zero]
        exact mul_pos (mul_pos hxy_pos (by norm_num)) one_pos
      · simp only [h2M, ↓reduceDIte, add_zero]
        exact mul_pos (mul_pos hxy_pos (by norm_num)) one_pos
    have hp1 : 0 < P init s_diag := by
      rw [hinit_eq]
      have h1 := miEpochStayKernel_pow_le_transMatrix_pow hn hm hc hβ hδ p sb₀ 1 u₀ u_diag
      rw [pow_one, pow_one] at h1
      exact lt_of_lt_of_le hq h1
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
    exact ⟨hasAccess_of_pos hp1, haccess_R_init s_diag⟩
  have hdiag_pos : 0 < Matrix.submatrixClass P R ⟨s_diag, hs_diag_mem⟩ ⟨s_diag, hs_diag_mem⟩ := by
    rw [Matrix.submatrixClass_apply]
    have hq_diag : 0 < miEpochStayKernel hn hm hc p u_diag u_diag := by
      dsimp only [u_diag, cnt1, M]
      rw [miEpochStayKernel_apply]
      simp only [Nat.one_ne_zero, ↓reduceIte, clkStayKernel_apply]
      have hcnt : (1 / 8 : ℝ) ≤ (miNextCntPMF hM2 p xy_pos
          (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
          (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)).toReal :=
        miNextCntPMF_self_ge_eighth hM2 p xy_pos _
      have hpow_half : (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
      have hclk : 0 < (1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ))) +
          (if h : 1 + 1 < clockStates (n * m) c then
            if (⟨1, by omega⟩ : Fin (clockStates (n * m) c)) = ⟨1 + 1, h⟩ then
              (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) else 0 else 0) := by
        rw [hpow_half]
        have hnn : 0 ≤ if h : 1 + 1 < clockStates (n * m) c then
            if (⟨1, by omega⟩ : Fin (clockStates (n * m) c)) = ⟨1 + 1, h⟩ then
              (1 / 2 : ℝ) else 0 else 0 := by split_ifs <;> positivity
        linarith
      exact mul_pos (mul_pos one_pos (by linarith)) hclk
    have h1 := miEpochStayKernel_pow_le_transMatrix_pow hn hm hc hβ hδ p sb₀ 1 u_diag u_diag
    rw [pow_one, pow_one] at h1
    exact lt_of_lt_of_le hq_diag h1
  have hPer : Matrix.matrixPeriod (Matrix.submatrixClass P R) = 1 :=
    Matrix.matrixPeriod_eq_one_of_pos_diag hSubIrr ⟨⟨s_diag, hs_diag_mem⟩, hdiag_pos⟩
  let π := miStationary hn hm hc hβ hδ p
  have hπ_prob := miStationary_isProbDist hn hm hc hβ hδ p
  have hπ_stat := miStationary_isStationaryMeasure hn hm hc hβ hδ p
  have hπ_outside : ∀ w, w ∉ R → π w = 0 := by
    intro w hwR
    by_contra hne
    have hpos : 0 < π w := lt_of_le_of_ne (hπ_prob.nonneg w) (Ne.symm hne)
    obtain ⟨⟨u, sb⟩, rfl⟩ := (miProdEquiv n m c β δ).surjective w
    dsimp only [π] at hpos
    rw [miStationary_prodEquiv_apply, miMuNorm_def] at hpos
    have hZ_pos : 0 < ∑ w', miEpochMu hn hm hc p w' := by
      linarith [sum_miEpochMu_ge_one hn hm hc p]
    have hmu_pos : 0 < miEpochMu hn hm hc p u := by
      by_contra hle
      have h0 : miEpochMu hn hm hc p u = 0 :=
        le_antisymm (not_lt.mp hle) (miEpochMu_nonneg hn hm hc p u)
      simp [h0] at hpos
    have hex_t : ∃ t : ℕ, 0 < ((miEpochStayKernel hn hm hc p) ^ t) (miInitEpochU hn hm hc) u := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ t : ℕ, ((miEpochStayKernel hn hm hc p) ^ t) (miInitEpochU hn hm hc) u = 0 :=
        fun t ↦ le_antisymm (hnone t)
          (Matrix.pow_apply_nonneg (miEpochStayKernel_nonneg hn hm hc p) t _ u)
      have hsum := (miEpochMu_hasSum_pow hn hm hc p u).tsum_eq
      simp_rw [h0, tsum_zero] at hsum
      linarith
    obtain ⟨t, ht⟩ := hex_t
    have hpt : 0 < (P ^ t) (miProdEquiv n m c β δ (u₀, sb))
        (miProdEquiv n m c β δ (u, sb)) :=
      lt_of_lt_of_le ht (miEpochStayKernel_pow_le_transMatrix_pow hn hm hc hβ hδ p sb t u₀ u)
    have hacc1 : HasAccess P init (miProdEquiv n m c β δ (u₀, sb)) := by
      rw [hinit_eq]; exact miTransMatrix_hasAccess_u0_sb hn hm hc hβ hδ p sb₀ sb
    have hacc_iw : HasAccess P init (miProdEquiv n m c β δ (u, sb)) := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [pow_zero, Matrix.one_apply] at ht
        by_cases hu : miInitEpochU hn hm hc = u
        · subst hu; exact hacc1
        · simp [hu] at ht
      · exact hacc1.trans hP_nn ⟨t, Nat.one_le_iff_ne_zero.mpr ht0, hpt⟩
    rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
      at hwR
    exact hwR ⟨hacc_iw, haccess_R_init _⟩
  have hstate_pow : ∀ t : ℕ, (mach.stateDist p t s).toReal = (P ^ t) init s := fun t ↦ by
    have hvec := congrFun (mach.stateDist_toProbDist_eq_vecMul p t) s
    simp_rw [PMF.toProbDist_apply] at hvec
    rw [hvec, Matrix.vecMul, dotProduct, Fintype.sum_eq_single init (fun w hw ↦ by
      simp [PMF.pure_apply, show w ≠ mach.init from hw])]
    simp [PMF.pure_apply, P, init]
  change Tendsto (fun t : ℕ ↦ (mach.stateDist p t s).toReal) atTop
    (𝓝 (miStationary hn hm hc hβ hδ p s))
  simp_rw [hstate_pow]
  by_cases hsR : s ∈ R
  · let ν : R → ℝ := fun r ↦ π r.1
    have hν_sum : ∑ r : R, ν r = 1 := by
      calc ∑ r : R, π r.1
          = ∑ w ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.coe_injective⟩, π w := by
              rw [Finset.sum_map]; rfl
        _ = ∑ w : Fin (miTotalStates n m c β δ), π w := by
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            exact hπ_outside w fun hwR ↦ hw (Finset.mem_map.mpr ⟨⟨w, hwR⟩, Finset.mem_univ _, rfl⟩)
        _ = 1 := hπ_prob.sum_eq_one
    have hν_ne : ν ≠ 0 := fun h0 ↦ by
      have hz : ∑ r : R, ν r = 0 := Finset.sum_eq_zero fun r _ ↦ congrFun h0 r
      linarith
    have hν_stat : ν ᵥ* Matrix.submatrixClass P R = ν := by
      ext r'
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrixClass_apply]
      calc ∑ r : R, π r.1 * P r.1 r'.1
          = ∑ w ∈ (Finset.univ : Finset R).map ⟨Subtype.val, Subtype.coe_injective⟩,
              π w * P w r'.1 := by rw [Finset.sum_map]; rfl
        _ = ∑ w : Fin (miTotalStates n m c β δ), π w * P w r'.1 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            have h0 : π w = 0 := hπ_outside w fun hwR ↦
              hw (Finset.mem_map.mpr ⟨⟨w, hwR⟩, Finset.mem_univ _, rfl⟩)
            rw [h0, zero_mul]
        _ = (π ᵥ* P) r'.1 := rfl
        _ = π r'.1 := congrFun ((isStationaryMeasure_iff P π).mp hπ_stat) r'.1
    have _hneR : Nonempty R := ⟨⟨init, hinit_R⟩⟩
    have hlim := Matrix.tendsto_pow_apply_of_vecMul_eq_of_isIrreducible_rowStochastic
      hSubStoch hSubIrr hPer hν_ne hν_stat ⟨init, hinit_R⟩ ⟨s, hsR⟩
    rw [hν_sum, inv_one, one_mul] at hlim
    exact hlim.congr fun t ↦
      Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hP_nn hComm t ⟨init, hinit_R⟩ ⟨s, hsR⟩
  · have hzero_seq : ∀ t : ℕ, (P ^ t) init s = 0 := fun t ↦ by
      by_contra hne
      have hpos : 0 < (P ^ t) init s :=
        lt_of_le_of_ne (Matrix.pow_apply_nonneg hP_nn t init s) (Ne.symm hne)
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [pow_zero, Matrix.one_apply] at hpos
        by_cases hs : init = s
        · subst hs; exact hsR hinit_R
        · simp [hs] at hpos
      · rw [show R = Matrix.communicatingClass P init from rfl, Matrix.mem_communicatingClass_iff]
          at hsR
        exact hsR ⟨⟨t, Nat.one_le_iff_ne_zero.mpr ht0, hpos⟩, haccess_R_init s⟩
    have hπs : miStationary hn hm hc hβ hδ p s = 0 := hπ_outside s hsR
    simp_rw [hzero_seq, hπs]
    exact tendsto_const_nhds

end MachineConvergence

/-! ### 2. Asymptotic Error Guarantee and Theorem `thm:mutual` Upper Bound -/

section AsymptoticErrorAndUpperBound

private lemma tendsto_sum_univ' {ι α : Type*} [Fintype ι] {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i : ι, f i a) l (𝓝 (∑ i : ι, g i)) := by
  classical
  have hind : ∀ s : Finset ι, Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert j s hj ih => simp_rw [Finset.sum_insert hj]; exact (hf j).add ih
  exact hind Finset.univ

theorem miStationary_errProb_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m)) (ε : ℝ) :
    ((by
      classical
      exact ∑ s : Fin (miTotalStates n m c β δ),
        if |(miEstEstimator hn hm hc hβ hδ).estimate s - mutualInfoBits p| > ε then
          miStationary hn hm hc hβ hδ p s
        else 0) : ℝ) =
    ((by
      classical
      exact ∑ sb : Fin (miBiasStates (clockStates (n * m) c) β δ),
        if |clampedMiEstimate n m (clockStates (n * m) c)
            (miBiasStates (clockStates (n * m) c) β δ) sb - mutualInfoBits p| > ε then
          samaniegoStationary (miBiasStates (clockStates (n * m) c) β δ)
            (miBiasParam (clockStates (n * m) c) p) sb
        else 0) : ℝ) := by
  classical
  rw [← (miProdEquiv n m c β δ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun sb _ ↦ ?_
  have hest : ∀ u, (miEstEstimator hn hm hc hβ hδ).estimate (miProdEquiv n m c β δ (u, sb)) =
      clampedMiEstimate n m (clockStates (n * m) c)
        (miBiasStates (clockStates (n * m) c) β δ) sb := fun u ↦ by
    rw [miEstEstimator_estimate_apply, miProdEquiv_apply, Equiv.symm_apply_apply]
  simp_rw [hest, miStationary_prodEquiv_apply]
  by_cases hgt : |clampedMiEstimate n m (clockStates (n * m) c)
      (miBiasStates (clockStates (n * m) c) β δ) sb - mutualInfoBits p| > ε
  · simp only [hgt, ↓reduceIte, ← Finset.sum_mul, sum_miMuNorm_eq_one hn hm hc p, one_mul]
  · simp only [hgt, ↓reduceIte, Finset.sum_const_zero]

theorem miStationary_bias_errProb_le {n m : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hc : 1 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (hε : 3 * (10 : ℝ) ^ (-5 : ℤ) + psiCMI c n m + β ≤ ε) (p : PMF (Fin n × Fin m)) :
    (by
      classical
      exact ∑ sb : Fin (miBiasStates (clockStates (n * m) c) β δ),
        if |clampedMiEstimate n m (clockStates (n * m) c)
            (miBiasStates (clockStates (n * m) c) β δ) sb - mutualInfoBits p| > ε then
          samaniegoStationary (miBiasStates (clockStates (n * m) c) β δ)
            (miBiasParam (clockStates (n * m) c) p) sb
        else 0) ≤ δ := by
  classical
  set M := clockStates (n * m) c
  set S_b := miBiasStates M β δ
  have hc0 : 0 < c := by linarith
  have hM2 : 2 ≤ M := clockStates_ge_two (by nlinarith) hc0
  have hSb2 : 2 ≤ S_b := miBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  have ⟨hθ0, hθ1, b, hθ_eq, hb_le⟩ := lem_bias_mach_mi hn hm hc p
  have hbm2 := (lem_bias_mach2_mi (by omega : 1 ≤ M) hβ hδ hθ0.le hθ1.le hθ_eq).1
  have hI_mem : mutualInfoBits p ∈ Set.Icc (0 : ℝ) (min (Real.logb 2 n) (Real.logb 2 m)) :=
    ⟨mutualInfoBits_nonneg p, le_min
      ((mutualInfoBits_le_left p).trans (by
        simpa [Fintype.card_fin] using shannonEntropyBits_le_logb_card (p.map Prod.fst)))
      ((mutualInfoBits_le_right p).trans (by
        simpa [Fintype.card_fin] using shannonEntropyBits_le_logb_card (p.map Prod.snd)))⟩
  have hσ := samaniegoStationary_isProbDist (by omega : 1 ≤ S_b) hθ0.le hθ1.le
  refine (Finset.sum_le_sum fun sb _ ↦ ?_).trans hbm2
  dsimp only [M, S_b]
  split_ifs with h1 h2
  · exact le_rfl
  · have hclamp := abs_clampedMiEstimate_sub_le (M := clockStates (n * m) c)
      (S_bias := miBiasStates (clockStates (n * m) c) β δ) hI_mem sb
    have htri : |rawMiEstimate (clockStates (n * m) c)
          (miBiasStates (clockStates (n * m) c) β δ) sb - mutualInfoBits p| ≤
        |rawMiEstimate (clockStates (n * m) c)
          (miBiasStates (clockStates (n * m) c) β δ) sb - (mutualInfoBits p + b)| + |b| := by
      have hid : rawMiEstimate (clockStates (n * m) c)
            (miBiasStates (clockStates (n * m) c) β δ) sb - mutualInfoBits p =
          (rawMiEstimate (clockStates (n * m) c)
            (miBiasStates (clockStates (n * m) c) β δ) sb - (mutualInfoBits p + b)) + b := by ring
      rw [hid]
      exact abs_add_le _ _
    linarith
  · exact hσ.nonneg sb
  · exact le_rfl

theorem miEstEstimator_errProb_tendsto {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n × Fin m)) (ε : ℝ) :
    Tendsto ((miEstEstimator hn hm hc hβ hδ).errProb p ε) atTop
      (𝓝 (by
        classical
        exact ∑ sb : Fin (miBiasStates (clockStates (n * m) c) β δ),
          if |clampedMiEstimate n m (clockStates (n * m) c)
              (miBiasStates (clockStates (n * m) c) β δ) sb - mutualInfoBits p| > ε then
            samaniegoStationary (miBiasStates (clockStates (n * m) c) β δ)
              (miBiasParam (clockStates (n * m) c) p) sb
          else 0)) := by
  classical
  rw [← miStationary_errProb_eq hn hm hc hβ hδ p ε]
  have herr_eq : (fun t : ℕ ↦ (miEstEstimator hn hm hc hβ hδ).errProb p ε t) =
      fun t : ℕ ↦ ∑ s : Fin (miTotalStates n m c β δ),
        if |(miEstEstimator hn hm hc hβ hδ).estimate s - mutualInfoBits p| > ε then
          ((miEstMachine hn hm hc hβ hδ).stateDist p t s).toReal
        else 0 := funext fun t ↦ by
    rw [(miEstEstimator hn hm hc hβ hδ).errProb_eq_sum_ite p ε t, miEstEstimator_machine]
  change Tendsto (fun t : ℕ ↦ (miEstEstimator hn hm hc hβ hδ).errProb p ε t) atTop _
  rw [herr_eq]
  refine tendsto_sum_univ' fun s ↦ ?_
  by_cases hgt : |(miEstEstimator hn hm hc hβ hδ).estimate s - mutualInfoBits p| > ε
  · simp only [hgt, ↓reduceIte]
    exact miEstMachine_stateDist_tendsto hn hm hc hβ hδ p s
  · simp only [hgt, ↓reduceIte]
    exact tendsto_const_nhds

theorem miEstEstimator_limsup_errProb_le {n m : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hc : 1 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (hε : 3 * (10 : ℝ) ^ (-5 : ℤ) + psiCMI c n m + β ≤ ε) (p : PMF (Fin n × Fin m)) :
    Filter.limsup (fun t : ℕ ↦ (miEstEstimator hn hm (by linarith : 0 < c) hβ hδ).errProb p ε t)
      Filter.atTop ≤ δ := by
  have hc0 : 0 < c := by linarith
  rw [(miEstEstimator_errProb_tendsto hn hm hc0 hβ hδ p ε).limsup_eq]
  exact miStationary_bias_errProb_le hn hm hc hβ hδ hε p

/-- Worst-case asymptotic `ε`-error probability of `miEstEstimator` (`lem:bias_mach2`,
`thm:mutual`): for `2 ≤ n`, `2 ≤ m`, `1 < c`, `0 < β`, `0 < δ`, and
`ε ≥ 3 · 10^{-5} + ψ_{c,MI}(n, m) + β`,
`(miEstEstimator hn hm (by linarith) hβ hδ).worstCaseErrProb ε ≤ δ`. -/
theorem miEstEstimator_worstCaseErrProb_le {n m : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hc : 1 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (hε : 3 * (10 : ℝ) ^ (-5 : ℤ) + psiCMI c n m + β ≤ ε) :
    (miEstEstimator hn hm (by linarith : 0 < c) hβ hδ).worstCaseErrProb ε ≤ δ := by
  rw [MutualInfoEstimator.worstCaseErrProb_def]
  have _hne : Nonempty (PMF (Fin n × Fin m)) := ⟨PMF.pure (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact ciSup_le fun p ↦ miEstEstimator_limsup_errProb_le hn hm hc hβ hδ hε p

/-- **Theorem 2 Upper Bound (`thm:mutual`, L117–120)**: for `2 ≤ n`, `2 ≤ m`, `1 < c`, `0 < β`,
`0 < δ`, and `ε ≥ 3 · 10^{-5} + β + ψ_{c,MI}(n, m)`,
`S_MI*(n, m, ε, δ) ≤ miTotalStates n m c β δ` and
`miTotalStates n m c β δ ≤ n m (288 (c log₂(n m) + 2)^6 / (β² δ) + 16 (c log₂(n m) + 2)^4)`.
Combined with `psiCMI_isBigO_of_le_four`, for `1 < c ≤ 4` we have
`ψ_{c,MI}(n, m) = O(min {2^{√(log₂ n)} n^{-(c-1)/2}, 2^{√(log₂ m)} m^{-(c-1)/2}})`. -/
theorem thm_mutual_upper {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {c β δ ε : ℝ} (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (hε : 3 * (10 : ℝ) ^ (-5 : ℤ) + β + psiCMI c n m ≤ ε) :
    minimaxMutualInfoStates n m ε δ ≤ miTotalStates n m c β δ ∧
      (minimaxMutualInfoStates n m ε δ : ℝ) ≤
        ((n * m : ℕ) : ℝ) *
          (288 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 6 / (β ^ 2 * δ) +
            16 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ^ 4) := by
  have hc0 : 0 < c := by linarith
  have hpos : 0 < miTotalStates n m c β δ := miTotalStates_pos hn hm hc0 β δ
  have hwc : (miEstEstimator hn hm hc0 hβ hδ).worstCaseErrProb ε ≤ δ :=
    miEstEstimator_worstCaseErrProb_le hn hm hc hβ hδ (by linarith)
  have hle : minimaxMutualInfoStates n m ε δ ≤ miTotalStates n m c β δ :=
    minimaxMutualInfoStates_le_of_exists hpos ⟨miEstEstimator hn hm hc0 hβ hδ, hwc⟩
  exact ⟨hle, (Nat.cast_le.mpr hle).trans (miTotalStates_le hn hm hc0 hβ hδ)⟩

lemma minimaxMutualInfoStates_pos_of_upper_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {c β δ ε : ℝ} (hc : 1 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (hε : 3 * (10 : ℝ) ^ (-5 : ℤ) + β + psiCMI c n m ≤ ε) :
    0 < minimaxMutualInfoStates n m ε δ := by
  have hc0 : 0 < c := by linarith
  exact (minimaxMutualInfoStates_spec ⟨miTotalStates n m c β δ,
    miTotalStates_pos hn hm hc0 β δ, miEstEstimator hn hm hc0 hβ hδ,
    miEstEstimator_worstCaseErrProb_le hn hm hc hβ hδ (by linarith)⟩).1

end AsymptoticErrorAndUpperBound

end Papers.arxiv_2406_06312

end
