module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.QLearning
public import Papers.arxiv_2409_04351.Learning

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Data.Nat.Nth

/-!
# Finite-Window Q-Learning Contraction and Cesaro Noise Averaging

Formalizes the stochastic-approximation engine underlying the trajectory-level finite-window
Q-learning convergence theorem of Section 7 (`Refined_Window_L.tex`, `L1307–1363`) under
standard Lean axioms:

- `VisitStepSizeCesaro`: Robbins–Monro conditions (`not_summable_qLearningStepSize`,
  `summable_qLearningStepSize_sq`) and Cesaro-averaged asynchronous linear noise filter
  (`tendsto_asyncLinearNoise_zero_of_visit_cesaro`) for the exact paper step-size schedule
  $\alpha_t(I, u) = (1 + \sum_{k=0}^t \mathbf{1}_{\{I_k = I, u_k = u\}})^{-1}$.
- `TimeVaryingAsyncContraction`: `tendsto_of_async_timeVarying_contraction`, extending the
  Bertsekas–Tsitsiklis asynchronous contraction-perturbation theorem to time-varying $\beta$-
  contractions $T_k$ with a martingale difference noise term plus a Cesaro-vanishing fixed-point
  drift $T_k x^* - T^* x^*$.
- `FiniteWindowQIter`: trajectory-level recursion `finiteWindowQIter`, deterministic uniform bound
  `abs_finiteWindowQIter_le`, and conditional almost-sure convergence
  `tendsto_finiteWindowQLearning_ae` on any filtered probability space where every $(I, u)$ pair is
  visited infinitely often and the one-step conditional observation discrepancy averages to zero
  along visit times.

## Main declarations

- `Papers.arxiv_2409_04351.qLearningStepSize_nth`,
  `Papers.arxiv_2409_04351.not_summable_qLearningStepSize`,
  `Papers.arxiv_2409_04351.summable_qLearningStepSize_sq`,
  `Papers.arxiv_2409_04351.tendsto_asyncLinearNoise_zero_of_visit_cesaro`.
- `Papers.arxiv_2409_04351.tendsto_of_async_timeVarying_contraction`.
- `Papers.arxiv_2409_04351.finiteWindowQIter`,
  `Papers.arxiv_2409_04351.abs_finiteWindowQIter_le`,
  `Papers.arxiv_2409_04351.tendsto_finiteWindowQLearning_ae`.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Equation `\label{Q_l_alg_finite}` (`L1307–1313`) and Assumption `\label{Q_assumption_finite}`
  (`L1319–1337`): `qLearningStepSize_nth`, `finiteWindowQIter`.
- Theorem `L1338–1363`: `tendsto_of_async_timeVarying_contraction`,
  `tendsto_finiteWindowQLearning_ae`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

/-! ### Visit-Count Step-Size Schedule and Cesaro Noise Filter -/

section VisitStepSizeCesaro

lemma qLearningStepSize_nth {Y U : Type*} {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (I : InfoWindow Y U N) (u : U)
    (hinf : {k : ℕ | trajI k = I ∧ trajU k = u}.Infinite) (n : ℕ) :
    qLearningStepSize trajI trajU (Nat.nth (fun k ↦ trajI k = I ∧ trajU k = u) n) I u =
      1 / ((n : ℝ) + 2) := by
  classical
  let p : ℕ → Prop := fun k ↦ trajI k = I ∧ trajU k = u
  have hp_inf : (Set.ofPred p).Infinite := hinf
  let e : ℕ → ℕ := Nat.nth p
  have hmem : p (e n) := Nat.nth_mem_of_infinite hp_inf n
  have hcnt : ((Finset.range (e n)).filter p).card = n := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite hp_inf n
  have hcnt_succ : ((Finset.range (e n + 1)).filter p).card = n + 1 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [hmem, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp), hcnt]
  have hcnt_sum : ∑ k ∈ Finset.range (e n + 1),
      ({k' : ℕ | trajI k' = I ∧ trajU k' = u}.indicator (fun _ ↦ (1 : ℝ)) k) =
      (n : ℝ) + 1 := by
    have hcard : ∑ k ∈ Finset.range (e n + 1),
        ({k' : ℕ | trajI k' = I ∧ trajU k' = u}.indicator (fun _ ↦ (1 : ℝ)) k) =
        (((Finset.range (e n + 1)).filter p).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : p k <;> simp [p, hk]
    rw [hcard, hcnt_succ]
    push_cast
    ring
  rw [qLearningStepSize_of_mem trajI trajU hmem, hcnt_sum]
  ring

theorem not_summable_qLearningStepSize {Y U : Type*} {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (I : InfoWindow Y U N) (u : U)
    (hinf : {k : ℕ | trajI k = I ∧ trajU k = u}.Infinite) :
    ¬ Summable (fun t ↦ qLearningStepSize trajI trajU t I u) := by
  classical
  let p : ℕ → Prop := fun k ↦ trajI k = I ∧ trajU k = u
  have hp_inf : (Set.ofPred p).Infinite := hinf
  have hrm : IsRobbinsMonroStepSize (polyStepSize 1 2 1) :=
    isRobbinsMonroStepSize_polyStepSize_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
  intro hsum
  apply hrm.not_summable
  refine (hsum.comp_injective (Nat.nth_strictMono hp_inf).injective).congr fun n ↦ ?_
  rw [Function.comp_apply, qLearningStepSize_nth trajI trajU I u hinf n, polyStepSize_apply,
    Real.rpow_one]

theorem summable_qLearningStepSize_sq {Y U : Type*} {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (I : InfoWindow Y U N) (u : U)
    (hinf : {k : ℕ | trajI k = I ∧ trajU k = u}.Infinite) :
    Summable (fun t ↦ qLearningStepSize trajI trajU t I u ^ 2) := by
  classical
  let p : ℕ → Prop := fun k ↦ trajI k = I ∧ trajU k = u
  have hp_inf : (Set.ofPred p).Infinite := hinf
  let e : ℕ → ℕ := Nat.nth p
  have hrm : IsRobbinsMonroStepSize (polyStepSize 1 2 1) :=
    isRobbinsMonroStepSize_polyStepSize_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have hout : ∀ k ∉ Set.range e, qLearningStepSize trajI trajU k I u ^ 2 = 0 := by
    intro k hk
    rw [Nat.range_nth_of_infinite hp_inf, Set.mem_ofPred_eq] at hk
    rw [qLearningStepSize_of_notMem trajI trajU hk, sq, mul_zero]
  rw [← (Nat.nth_strictMono hp_inf).injective.summable_iff hout]
  refine hrm.summable_sq.congr fun n ↦ ?_
  rw [polyStepSize_apply, Real.rpow_one, Function.comp_apply,
    qLearningStepSize_nth trajI trajU I u hinf n]

private lemma count_nth_le_iff {p : ℕ → Prop} [DecidablePred p]
    (hp_inf : (Set.ofPred p).Infinite) (m n : ℕ) :
    Nat.count p m ≤ n ↔ m ≤ Nat.nth p n := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hmem : p (Nat.nth p n) := Nat.nth_mem_of_infinite hp_inf n
    have hcnt_lt : Nat.count p (Nat.nth p n) < Nat.count p m := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      refine Finset.card_lt_card ⟨fun k hk ↦ ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨hk.1.trans hlt, hk.2⟩
      · rw [Finset.not_subset]
        exact ⟨Nat.nth p n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩,
          fun hmem_l ↦ by simp at hmem_l⟩
    rw [Nat.count_nth_of_infinite hp_inf n] at hcnt_lt
    exact absurd h (not_le_of_gt hcnt_lt)
  · intro h
    rw [Nat.count_eq_card_filter_range]
    calc
      ((Finset.range m).filter p).card
          ≤ ((Finset.range (Nat.nth p n)).filter p).card :=
            Finset.card_le_card (Finset.filter_subset_filter p (Finset.range_mono h))
      _ = n := by rw [← Nat.count_eq_card_filter_range, Nat.count_nth_of_infinite hp_inf n]

private lemma not_pred_of_lt_nth {p : ℕ → Prop} (hp_inf : (Set.ofPred p).Infinite)
    {n k : ℕ} (hk₀ : Nat.nth p n < k) (hk₁ : k < Nat.nth p (n + 1)) : ¬ p k := by
  classical
  intro hpk
  let j := Nat.count p k
  have hej : Nat.nth p j = k := Nat.nth_count hpk
  have hj_lt : j < n + 1 :=
    (Nat.nth_strictMono hp_inf).lt_iff_lt.mp (by rw [hej]; exact hk₁)
  have hj_gt : n < j :=
    (Nat.nth_strictMono hp_inf).lt_iff_lt.mp (by rw [hej]; exact hk₀)
  omega

private lemma asyncLinearNoise_eq_const_on_gap {α d : ℕ → ℝ} {m a b : ℕ}
    (hma : m ≤ a) (hab : a ≤ b) (hzero : ∀ k, a ≤ k → k < b → α k = 0) :
    asyncLinearNoise α d m b = asyncLinearNoise α d m a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
      have hk0 : α k = 0 := hzero k hak (Nat.lt_succ_self k)
      rw [asyncLinearNoise_succ_of_le α d (hma.trans hak), hk0, sub_zero, one_mul, zero_mul,
        add_zero]
      exact ih fun j hj₀ hj₁ ↦ hzero j hj₀ (Nat.lt_succ_of_lt hj₁)

private lemma asyncLinearNoise_visit_eq_cesaro {Y U : Type*} {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (I : InfoWindow Y U N) (u : U)
    (hinf : {k : ℕ | trajI k = I ∧ trajU k = u}.Infinite) (d : ℕ → ℝ) (m n₀ : ℕ)
    (hn₀_ge : m ≤ Nat.nth (fun k ↦ trajI k = I ∧ trajU k = u) n₀)
    (hgap₀ : ∀ k, m ≤ k → k < Nat.nth (fun k ↦ trajI k = I ∧ trajU k = u) n₀ →
      ¬ (trajI k = I ∧ trajU k = u)) :
    let p : ℕ → Prop := fun k ↦ trajI k = I ∧ trajU k = u
    ∀ n : ℕ, n₀ ≤ n →
      ((n : ℝ) + 1) * asyncLinearNoise (fun k ↦ qLearningStepSize trajI trajU k I u) d m
          (Nat.nth p n) =
        ∑ j ∈ Finset.Ico n₀ n, d (Nat.nth p j) := by
  classical
  intro p n hn
  let α : ℕ → ℝ := fun k ↦ qLearningStepSize trajI trajU k I u
  let e : ℕ → ℕ := Nat.nth p
  have hp_inf : (Set.ofPred p).Infinite := hinf
  have hW_n₀ : asyncLinearNoise α d m (e n₀) = 0 := by
    have hzero : ∀ k, m ≤ k → k < e n₀ → α k = 0 := fun k hmk hke ↦
      qLearningStepSize_of_notMem trajI trajU (hgap₀ k hmk hke)
    rw [asyncLinearNoise_eq_const_on_gap le_rfl hn₀_ge hzero, asyncLinearNoise_of_le _ _ le_rfl]
  induction n, hn using Nat.le_induction with
  | base =>
      rw [Finset.Ico_self, Finset.sum_empty]
      change ((n₀ : ℝ) + 1) * asyncLinearNoise α d m (e n₀) = 0
      rw [hW_n₀, mul_zero]
  | succ j hj ih =>
      have hmj : m ≤ e j := hn₀_ge.trans ((Nat.nth_strictMono hp_inf).monotone hj)
      have hj_succ : e j + 1 ≤ e (j + 1) := Nat.succ_le_of_lt
        ((Nat.nth_strictMono hp_inf) (Nat.lt_succ_self j))
      have hgap_zero : ∀ k, e j + 1 ≤ k → k < e (j + 1) → α k = 0 := by
        intro k hk₀ hk₁
        have hnot : ¬ p k := not_pred_of_lt_nth hp_inf (Nat.lt_of_succ_le hk₀) hk₁
        exact qLearningStepSize_of_notMem trajI trajU hnot
      have hW_gap : asyncLinearNoise α d m (e (j + 1)) = asyncLinearNoise α d m (e j + 1) :=
        asyncLinearNoise_eq_const_on_gap (hmj.trans (Nat.le_succ (e j))) hj_succ hgap_zero
      have hα_j : α (e j) = 1 / ((j : ℝ) + 2) := qLearningStepSize_nth trajI trajU I u hinf j
      have hstep : ((j : ℝ) + 2) * asyncLinearNoise α d m (e j + 1) =
          ((j : ℝ) + 1) * asyncLinearNoise α d m (e j) + d (e j) := by
        rw [asyncLinearNoise_succ_of_le α d hmj, hα_j]
        have hne : ((j : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [Finset.sum_Ico_succ_top hj, ← ih, ← hstep, ← hW_gap]
      push_cast
      ring

theorem tendsto_asyncLinearNoise_zero_of_visit_cesaro {Y U : Type*} {N : ℕ}
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (I : InfoWindow Y U N) (u : U)
    (hinf : {k : ℕ | trajI k = I ∧ trajU k = u}.Infinite) {d : ℕ → ℝ}
    (hces : Tendsto (fun n : ℕ ↦
        (∑ j ∈ Finset.range n,
          d (Nat.nth (fun k ↦ trajI k = I ∧ trajU k = u) j)) / ((n : ℝ) + 1))
      atTop (𝓝 0)) (m : ℕ) :
    Tendsto (asyncLinearNoise (fun k ↦ qLearningStepSize trajI trajU k I u) d m) atTop (𝓝 0) := by
  classical
  let p : ℕ → Prop := fun k ↦ trajI k = I ∧ trajU k = u
  let α : ℕ → ℝ := fun k ↦ qLearningStepSize trajI trajU k I u
  let e : ℕ → ℕ := Nat.nth p
  have hp_inf : (Set.ofPred p).Infinite := hinf
  let n₀ : ℕ := Nat.count p m
  have hn₀_ge : m ≤ e n₀ := (count_nth_le_iff hp_inf m n₀).mp le_rfl
  have hgap₀ : ∀ k, m ≤ k → k < e n₀ → ¬ p k := by
    intro k hmk hke hpk
    have hcnt_lt : Nat.count p k < n₀ :=
      (Nat.nth_strictMono hp_inf).lt_iff_lt.mp (by rw [Nat.nth_count hpk]; exact hke)
    have hcnt_ge : n₀ ≤ Nat.count p k := by
      change Nat.count p m ≤ Nat.count p k
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact Finset.card_le_card (Finset.filter_subset_filter p (Finset.range_mono hmk))
    omega
  have hsub_tendsto : Tendsto (fun n : ℕ ↦ asyncLinearNoise α d m (e n)) atTop (𝓝 0) := by
    have hC0 : Tendsto (fun n : ℕ ↦
        (∑ j ∈ Finset.range n₀, d (e j)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul
          (∑ j ∈ Finset.range n₀, d (e j))
    have hdiff : Tendsto (fun n : ℕ ↦
        (∑ j ∈ Finset.range n, d (e j)) / ((n : ℝ) + 1) -
          (∑ j ∈ Finset.range n₀, d (e j)) / ((n : ℝ) + 1)) atTop (𝓝 (0 - 0)) :=
      hces.sub hC0
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hsplit : ∑ j ∈ Finset.Ico n₀ n, d (e j) =
        ∑ j ∈ Finset.range n, d (e j) - ∑ j ∈ Finset.range n₀, d (e j) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive (fun j ↦ d (e j)) (Nat.zero_le n₀) hn,
        add_sub_cancel_left]
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    have hvis := asyncLinearNoise_visit_eq_cesaro trajI trajU I u hinf d m n₀ hn₀_ge hgap₀ n hn
    change ((n : ℝ) + 1) * asyncLinearNoise α d m (e n) = ∑ j ∈ Finset.Ico n₀ n, d (e j) at hvis
    rw [← sub_div, ← hsplit, ← hvis]
    field_simp [hpos]
  let idx : ℕ → ℕ := fun k ↦ Nat.count p k
  have hidx_eq : ∀ k ≥ e n₀, asyncLinearNoise α d m k = asyncLinearNoise α d m (e (idx k)) := by
    intro k hk
    dsimp only [idx]
    by_cases hpk : p k
    · change asyncLinearNoise α d m k = asyncLinearNoise α d m (Nat.nth p (Nat.count p k))
      rw [Nat.nth_count hpk]
    · let c := Nat.count p k
      have hk_le_ec : k ≤ e c := (count_nth_le_iff hp_inf k c).mp le_rfl
      have hk_lt_ec : k < e c := lt_of_le_of_ne hk_le_ec fun heq ↦
        hpk (heq ▸ Nat.nth_mem_of_infinite hp_inf c)
      have hmk : m ≤ k := hn₀_ge.trans hk
      have hgap : ∀ j, k ≤ j → j < e c → α j = 0 := by
        intro j hkj hjec
        have hnot : ¬ p j := by
          intro hpj
          have hcnt_ge : c ≤ Nat.count p j := by
            change Nat.count p k ≤ Nat.count p j
            rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
            exact Finset.card_le_card (Finset.filter_subset_filter p (Finset.range_mono hkj))
          have hcnt_lt : Nat.count p j < c :=
            (Nat.nth_strictMono hp_inf).lt_iff_lt.mp (by rw [Nat.nth_count hpj]; exact hjec)
          omega
        exact qLearningStepSize_of_notMem trajI trajU hnot
      exact (asyncLinearNoise_eq_const_on_gap hmk hk_lt_ec.le hgap).symm
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨e N, fun k hk ↦ ?_⟩
    dsimp only [idx]
    rw [← Nat.count_nth_of_infinite hp_inf N]
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact Finset.card_le_card (Finset.filter_subset_filter p (Finset.range_mono hk))
  exact (hsub_tendsto.comp hidx_top).congr' (by
    filter_upwards [eventually_ge_atTop (e n₀)] with k hk
    exact (hidx_eq k hk).symm)

end VisitStepSizeCesaro

/-! ### Time-Varying Asynchronous Contraction-Perturbation Theorem -/

section TimeVaryingAsyncContraction

theorem tendsto_of_async_timeVarying_contraction {ι : Type*} [Fintype ι]
    {T : ℕ → (ι → ℝ) → (ι → ℝ)} {TStar : (ι → ℝ) → (ι → ℝ)}
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hT : ∀ k (u v : ι → ℝ), dist (T k u) (T k v) ≤ β * dist u v)
    {xStar : ι → ℝ} (hxStar : TStar xStar = xStar)
    {x α dMart : ℕ → ι → ℝ}
    (hrec : ∀ k i, x (k + 1) i = (1 - α k i) * x k i + α k i * (T k (x k) i + dMart k i))
    (hα : ∀ k i, 0 ≤ α k i ∧ α k i ≤ 1)
    (hα_ns : ∀ i, ¬ Summable (fun k ↦ α k i))
    (hdMart_sum : ∀ i, ∃ L : ℝ, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, α j i * dMart j i)
      atTop (𝓝 L))
    (hT_noise : ∀ (m : ℕ) (i : ι), Tendsto
      (asyncLinearNoise (fun k ↦ α k i) (fun k ↦ T k xStar i - TStar xStar i) m) atTop (𝓝 0))
    (hbdd : ∃ M : ℝ, ∀ k i, |x k i| ≤ M) :
    ∀ i : ι, Tendsto (fun k ↦ x k i) atTop (𝓝 (xStar i)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro i; exact isEmptyElim i
  obtain ⟨M, hM⟩ := hbdd
  let Mstar : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |xStar i|)
  let D₀ : ℝ := max M 0 + Mstar
  have hD₀_nn : 0 ≤ D₀ := add_nonneg (le_max_right M 0)
    ((abs_nonneg (xStar (Classical.arbitrary ι))).trans
      (Finset.le_sup' (fun i ↦ |xStar i|) (Finset.mem_univ _)))
  have hinit : ∀ k i, |x k i - xStar i| ≤ D₀ := fun k i ↦
    (abs_sub _ _).trans (add_le_add ((hM k i).trans (le_max_left M 0))
      (Finset.le_sup' (fun j ↦ |xStar j|) (Finset.mem_univ i)))
  rcases eq_or_lt_of_le hD₀_nn with hD₀_zero | hD₀_pos
  · intro i
    have hconst : (fun k ↦ x k i) = fun _ ↦ xStar i := by
      ext k; exact sub_eq_zero.mp (abs_nonpos_iff.mp (hD₀_zero ▸ hinit k i))
    rw [hconst]; exact tendsto_const_nhds
  let γ : ℝ := (1 + β) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hβγ : β < γ := by dsimp only [γ]; linarith
  have hγ₁ : γ < 1 := by dsimp only [γ]; linarith
  let D : ℕ → ℝ := fun t ↦ γ ^ t * D₀
  have hD_pos : ∀ t, 0 < D t := fun t ↦ mul_pos (pow_pos hγ_pos t) hD₀_pos
  have hbracket : ∀ t : ℕ, ∃ m : ℕ, ∀ k ≥ m, ∀ i : ι, |x k i - xStar i| ≤ D t := by
    intro t
    induction t with
    | zero => exact ⟨0, fun k _ i ↦ by simpa only [D, pow_zero, one_mul] using hinit k i⟩
    | succ t ih =>
      obtain ⟨m, hm⟩ := ih
      have hT_bound : ∀ k ≥ m, ∀ i : ι, |T k (x k) i - T k xStar i| ≤ β * D t := fun k hk i ↦ by
        have hdist_x : dist (x k) xStar ≤ D t :=
          (dist_pi_le_iff (hD_pos t).le).mpr fun j ↦ by rw [Real.dist_eq]; exact hm k hk j
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist (T k (x k)) (T k xStar) i).trans ((hT k (x k) xStar).trans
          (mul_le_mul_of_nonneg_left hdist_x hβ₀))
      have hcoord : ∀ i : ι, ∃ N_i ≥ m, ∀ k ≥ N_i, |x k i - xStar i| ≤ D (t + 1) := by
        intro i
        let W₁ : ℕ → ℝ := asyncLinearNoise (fun k ↦ α k i) (fun k ↦ dMart k i) m
        let W₂ : ℕ → ℝ := asyncLinearNoise (fun k ↦ α k i)
          (fun k ↦ T k xStar i - TStar xStar i) m
        let W : ℕ → ℝ := fun k ↦ W₁ k + W₂ k
        let Y : ℕ → ℝ := fun k ↦ |(x k i - xStar i) - W k|
        let U : ℕ → ℝ := fun k ↦ max (Y k - β * D t) 0
        have hU_step : ∀ k ≥ m, U (k + 1) ≤ (1 - α k i) * U k := fun k hk ↦ by
          have h1α : 0 ≤ 1 - α k i := sub_nonneg.mpr (hα k i).2
          have hdiff : (x (k + 1) i - xStar i) - W (k + 1) =
              (1 - α k i) * ((x k i - xStar i) - W k) + α k i * (T k (x k) i - T k xStar i) := by
            dsimp only [W, W₁, W₂]
            rw [hrec k i, asyncLinearNoise_succ_of_le _ _ hk, asyncLinearNoise_succ_of_le _ _ hk]
            have hstar := congrFun hxStar i
            rw [← hstar]
            ring
          have hY_le : Y (k + 1) ≤ (1 - α k i) * Y k + α k i * (β * D t) := by
            dsimp only [Y]; rw [hdiff]
            calc |(1 - α k i) * ((x k i - xStar i) - W k) + α k i * (T k (x k) i - T k xStar i)|
                ≤ |(1 - α k i) * ((x k i - xStar i) - W k)| +
                    |α k i * (T k (x k) i - T k xStar i)| := abs_add_le _ _
              _ = (1 - α k i) * |(x k i - xStar i) - W k| +
                    α k i * |T k (x k) i - T k xStar i| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα k i).1]
              _ ≤ (1 - α k i) * |(x k i - xStar i) - W k| + α k i * (β * D t) :=
                  add_le_add_right (mul_le_mul_of_nonneg_left (hT_bound k hk i) (hα k i).1) _
          have hsub : Y (k + 1) - β * D t ≤ (1 - α k i) * U k := by
            calc Y (k + 1) - β * D t
                ≤ (1 - α k i) * Y k + α k i * (β * D t) - β * D t := sub_le_sub_right hY_le _
              _ = (1 - α k i) * (Y k - β * D t) := by ring
              _ ≤ (1 - α k i) * U k := mul_le_mul_of_nonneg_left (le_max_left _ _) h1α
          exact max_le hsub (mul_nonneg h1α (le_max_right _ _))
        have hU_prod : ∀ k ≥ m, U k ≤ D t * ∏ j ∈ Finset.Ico m k, (1 - α j i) := by
          have hUm : U m ≤ D t := by
            have hWm : W m = 0 := by
              dsimp only [W, W₁, W₂]
              rw [asyncLinearNoise_of_le _ _ le_rfl, asyncLinearNoise_of_le _ _ le_rfl, add_zero]
            have hYm : Y m ≤ D t := by
              dsimp only [Y]; rw [hWm, sub_zero]; exact hm m le_rfl i
            exact max_le (by linarith [mul_nonneg hβ₀ (hD_pos t).le]) (hD_pos t).le
          have hU_le : ∀ k ≥ m, U k ≤ U m * ∏ j ∈ Finset.Ico m k, (1 - α j i) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => simp
            | succ j hj ih =>
              calc U (j + 1) ≤ (1 - α j i) * U j := hU_step j hj
                _ ≤ (1 - α j i) * (U m * ∏ l ∈ Finset.Ico m j, (1 - α l i)) :=
                    mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα j i).2)
                _ = U m * ∏ l ∈ Finset.Ico m (j + 1), (1 - α l i) := by
                    rw [Finset.prod_Ico_succ_top hj]; ring
          exact fun k hk ↦ (hU_le k hk).trans (mul_le_mul_of_nonneg_right hUm
            (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα j i).2))
        have hprod0 : Tendsto (fun k ↦ ∏ j ∈ Finset.Ico m k, (1 - α j i)) atTop (𝓝 0) := by
          simpa only [one_mul] using
            tendsto_prod_one_sub_mul_zero (fun k ↦ (hα k i).1) (hα_ns i) one_pos (m := m)
              (fun k _ ↦ by simpa only [one_mul] using (hα k i).2)
        obtain ⟨L_i, hL_i⟩ := hdMart_sum i
        have hW₁0 : Tendsto W₁ atTop (𝓝 0) :=
          tendsto_asyncLinearNoise_zero_of_tendsto_sum (fun k ↦ hα k i) (hα_ns i) hL_i m
        have hW0 : Tendsto W atTop (𝓝 0) := by
          simpa only [add_zero] using hW₁0.add (hT_noise m i)
        have herr0 : Tendsto (fun k ↦ D t * ∏ j ∈ Finset.Ico m k, (1 - α j i) + |W k|)
            atTop (𝓝 0) := by
          simpa only [mul_zero, abs_zero, add_zero] using (hprod0.const_mul (D t)).add hW0.abs
        have hgap : 0 < (γ - β) * D t := mul_pos (sub_pos.mpr hβγ) (hD_pos t)
        obtain ⟨N_i, hN_i⟩ := (eventually_ge_atTop m |>.and
          (herr0.eventually (gt_mem_nhds hgap))).exists_forall_of_atTop
        refine ⟨N_i, (hN_i N_i le_rfl).1, fun k hk ↦ ?_⟩
        obtain ⟨hkm, herr_lt⟩ := hN_i k hk
        have hY_le : Y k ≤ β * D t + D t * ∏ j ∈ Finset.Ico m k, (1 - α j i) := by
          linarith [le_max_left (Y k - β * D t) 0, hU_prod k hkm]
        have hx_le : |x k i - xStar i| ≤ Y k + |W k| := by
          rw [show x k i - xStar i = ((x k i - xStar i) - W k) + W k by ring]
          exact abs_add_le _ _
        have hDsucc : D (t + 1) = β * D t + (γ - β) * D t := by
          dsimp only [D]; rw [pow_succ']; ring
        linarith
      have hfin : ∀ s : Finset ι, ∃ m' ≥ m, ∀ i ∈ s, ∀ k ≥ m', |x k i - xStar i| ≤ D (t + 1) := by
        intro s; classical
        induction s using Finset.induction with
        | empty => exact ⟨m, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert i s _ ihs =>
          obtain ⟨m₁, hm₁, hs₁⟩ := ihs; obtain ⟨m₂, hm₂, hi₂⟩ := hcoord i
          refine ⟨max m₁ m₂, hm₁.trans (le_max_left m₁ m₂), fun j hj k hk ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact hi₂ k ((le_max_right m₁ m₂).trans hk)
          · exact hs₁ j hjs k ((le_max_left m₁ m₂).trans hk)
      obtain ⟨m', _, hm'⟩ := hfin Finset.univ
      exact ⟨m', fun k hk i ↦ hm' i (Finset.mem_univ i) k hk⟩
  intro i; rw [Metric.tendsto_atTop]; intro ε hε
  have hD0 : Tendsto D atTop (𝓝 0) := by
    simpa only [D, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_pos.le hγ₁).mul_const D₀
  obtain ⟨t, ht⟩ := (hD0.eventually (gt_mem_nhds hε)).exists
  obtain ⟨m, hm⟩ := hbracket t
  exact ⟨m, fun k hk ↦ by rw [Real.dist_eq]; exact (hm k hk i).trans_lt ht⟩

end TimeVaryingAsyncContraction

/-! ### Trajectory-Level Finite-Window Q-Learning Iterates and Convergence -/

section FiniteWindowQIter

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
variable [Fintype Y] [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]

omit [Fintype Y] in
/-- Trajectory-level finite-window Q-learning iterates (`eq. Q_l_alg_finite`) driven by observed
windows `trajI`, actions `trajU`, and next observations `trajYNext` using `qLearningStepSize`. -/
noncomputable def finiteWindowQIter (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ)
    {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (trajYNext : ℕ → Y) :
    ℕ → InfoWindow Y U N → U → ℝ
  | 0 => Q₀
  | t + 1 =>
      let Qt := finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext t
      qLearningStep m zStar β (qLearningStepSize trajI trajU t) (trajYNext t) Qt

omit [Fintype Y] in
lemma finiteWindowQIter_zero (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ)
    {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (trajYNext : ℕ → Y) :
    finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext 0 = Q₀ := by
  unfold finiteWindowQIter; rfl

omit [Fintype Y] in
lemma finiteWindowQIter_succ (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ)
    {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (trajYNext : ℕ → Y) (t : ℕ) :
    finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext (t + 1) =
      qLearningStep m zStar β (qLearningStepSize trajI trajU t) (trajYNext t)
        (finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext t) := by
  rw [finiteWindowQIter]

private lemma abs_finset_inf'_le {A : Type*} [Fintype A] [Nonempty A] {g : A → ℝ} {M : ℝ}
    (hg : ∀ a : A, |g a| ≤ M) :
    |Finset.univ.inf' Finset.univ_nonempty g| ≤ M :=
  abs_le.mpr ⟨(Finset.le_inf'_iff Finset.univ_nonempty g).mpr fun a _ ↦ (abs_le.mp (hg a)).1,
    (Finset.inf'_le g (Finset.mem_univ (Classical.arbitrary A))).trans (abs_le.mp (hg _)).2⟩

theorem abs_finiteWindowQIter_le [Nonempty Y] (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U) (trajYNext : ℕ → Y)
    (t : ℕ) (I : InfoWindow Y U N) (u : U) :
    |finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext t I u| ≤
      max (Finset.univ.sup' Finset.univ_nonempty fun p : InfoWindow Y U N × U ↦ |Q₀ p.1 p.2|)
        (C / (1 - β)) := by
  let M : ℝ :=
    max (Finset.univ.sup' Finset.univ_nonempty fun p : InfoWindow Y U N × U ↦ |Q₀ p.1 p.2|)
      (C / (1 - β))
  suffices h : ∀ k I' u', |finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k I' u'| ≤ M from
    h t I u
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hCM : C + β * M ≤ M := by
    have hdiv : C ≤ M * (1 - β) := (div_le_iff₀ h1β).mp (le_max_right _ _)
    linarith
  intro k
  induction k with
  | zero =>
      intro I' u'
      rw [finiteWindowQIter_zero]
      exact (Finset.le_sup' (fun p : InfoWindow Y U N × U ↦ |Q₀ p.1 p.2|)
        (Finset.mem_univ (I', u'))).trans (le_max_left _ _)
  | succ k ih =>
      intro I' u'
      rw [finiteWindowQIter_succ, qLearningStep_def]
      set α := qLearningStepSize trajI trajU k I' u'
      have hα₀ : 0 ≤ α := qLearningStepSize_nonneg trajI trajU k I' u'
      have hα₁ : α ≤ 1 := qLearningStepSize_le_one trajI trajU k I' u'
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
      have hc : |approxWindowCost m zStar I' u'| ≤ C :=
        abs_beliefCost_le m (windowBelief m zStar I') u' fun x ↦ hbound x u'
      have hinf : |Finset.univ.inf' Finset.univ_nonempty
          fun v : U ↦ finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k
            (shiftInfoWindow I' u' (trajYNext k)) v| ≤ M :=
        abs_finset_inf'_le fun v ↦ ih _ v
      calc
        |(1 - α) * finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k I' u' +
            α * (approxWindowCost m zStar I' u' +
              β * Finset.univ.inf' Finset.univ_nonempty fun v : U ↦
                finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k
                  (shiftInfoWindow I' u' (trajYNext k)) v)|
            ≤ |(1 - α) * finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k I' u'| +
                |α * (approxWindowCost m zStar I' u' +
                  β * Finset.univ.inf' Finset.univ_nonempty fun v : U ↦
                    finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k
                      (shiftInfoWindow I' u' (trajYNext k)) v)| := abs_add_le _ _
        _ = (1 - α) * |finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k I' u'| +
              α * |approxWindowCost m zStar I' u' +
                β * Finset.univ.inf' Finset.univ_nonempty fun v : U ↦
                  finiteWindowQIter m zStar β Q₀ trajI trajU trajYNext k
                    (shiftInfoWindow I' u' (trajYNext k)) v| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg hα₀]
        _ ≤ (1 - α) * M + α * (C + β * M) := by
              refine add_le_add (mul_le_mul_of_nonneg_left (ih I' u') h1α)
                (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hc ?_)) hα₀)
              rw [abs_mul, abs_of_nonneg hβ₀]
              exact mul_le_mul_of_nonneg_left hinf hβ₀
        _ ≤ (1 - α) * M + α * M := add_le_add_right (mul_le_mul_of_nonneg_left hCM hα₀) _
        _ = M := by ring

omit [Fintype Y] [Fintype U] [Nonempty U] in
private lemma measurable_obsProb_pointBelief (m : POMDPModel X Y U) (u : U) (y' : Y) :
    Measurable fun x : X ↦ obsProb m (pointBelief x) u y' := by
  have heq : (fun x : X ↦ obsProb m (pointBelief x) u y') =
      fun x : X ↦ (∫⁻ x', m.obsKernel x' {y'} ∂(actionKernel m u x)).toReal := by
    ext x
    rw [obsProb_def, initObsProb_def, measureEval_apply, beliefStep_coe, pointBelief_coe,
      Measure.dirac_bind (actionKernel m u).measurable]
    have hnn : ∀ x', 0 ≤ obsLikelihood m y' x' := fun x' ↦ obsLikelihood_nonneg m y' x'
    have hsm : AEStronglyMeasurable (obsLikelihood m y') (actionKernel m u x) :=
      (measurable_obsLikelihood m y').aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hsm]
    congr 1
    refine lintegral_congr fun x' ↦ ?_
    rw [obsLikelihood_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  exact ((Kernel.measurable_coe m.obsKernel (measurableSet_singleton y')).lintegral_kernel
    (κ := actionKernel m u)).ennreal_toReal

omit [MeasurableSpace Y] [MeasurableSpace U] [Fintype Y] [MeasurableSingletonClass Y]
  [Fintype U] [Nonempty U] in
private lemma stronglyMeasurable_qLearningStepSize {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {N : ℕ}
    {trajI : ℕ → Ω → InfoWindow Y U N} {trajU : ℕ → Ω → U}
    (hI_meas : ∀ k I, MeasurableSet[ℱ k] {ω | trajI k ω = I})
    (hU_meas : ∀ k u, MeasurableSet[ℱ k] {ω | trajU k ω = u})
    (t : ℕ) (I : InfoWindow Y U N) (u : U) :
    StronglyMeasurable[ℱ t] (fun ω ↦ qLearningStepSize (trajI · ω) (trajU · ω) t I u) := by
  classical
  have hpair : ∀ k ≤ t, MeasurableSet[ℱ t] {ω | trajI k ω = I ∧ trajU k ω = u} := by
    intro k hk
    exact ℱ.mono hk _ ((hI_meas k I).inter (hU_meas k u))
  have hcnt_meas : StronglyMeasurable[ℱ t]
      (fun ω ↦ 1 + ∑ k ∈ Finset.range (t + 1),
        ({ω' | trajI k ω' = I ∧ trajU k ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
    refine stronglyMeasurable_const.add ?_
    rw [show (fun ω ↦ ∑ k ∈ Finset.range (t + 1),
        ({ω' | trajI k ω' = I ∧ trajU k ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω)) =
        ∑ k ∈ Finset.range (t + 1), fun ω ↦
          ({ω' | trajI k ω' = I ∧ trajU k ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω) by
      ext ω; simp only [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum (Finset.range (t + 1)) fun k hk ↦
      stronglyMeasurable_const.indicator (hpair k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hstep_eq : (fun ω ↦ qLearningStepSize (trajI · ω) (trajU · ω) t I u) =
      {ω' | trajI t ω' = I ∧ trajU t ω' = u}.indicator
        (fun ω ↦ 1 / (1 + ∑ k ∈ Finset.range (t + 1),
          ({ω' | trajI k ω' = I ∧ trajU k ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω))) := by
    ext ω
    by_cases ht : trajI t ω = I ∧ trajU t ω = u
    · rw [Set.indicator_of_mem ht, qLearningStepSize_of_mem (trajI · ω) (trajU · ω) ht]
      congr 2
    · rw [Set.indicator_of_notMem ht, qLearningStepSize_of_notMem (trajI · ω) (trajU · ω) ht]
  rw [hstep_eq]
  exact ((stronglyMeasurable_const.div hcnt_meas).indicator (hpair t le_rfl))

omit [Fintype Y] in
private lemma stronglyMeasurable_finiteWindowQIter [Finite Y] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ)
    {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    {trajI : ℕ → Ω → InfoWindow Y U N} {trajU : ℕ → Ω → U} {trajYNext : ℕ → Ω → Y}
    (hI_meas : ∀ k I, MeasurableSet[ℱ k] {ω | trajI k ω = I})
    (hU_meas : ∀ k u, MeasurableSet[ℱ k] {ω | trajU k ω = u})
    (hY_meas : ∀ k y', MeasurableSet[ℱ (k + 1)] {ω | trajYNext k ω = y'})
    (t : ℕ) (I : InfoWindow Y U N) (u : U) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t I u) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  induction t generalizing I u with
  | zero =>
      simp_rw [finiteWindowQIter_zero]
      exact stronglyMeasurable_const
  | succ t ih =>
      let V_t : InfoWindow Y U N → Ω → ℝ := fun J ω ↦
        Finset.univ.inf' Finset.univ_nonempty fun v : U ↦
          finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t J v
      have hV_meas : ∀ J, StronglyMeasurable[ℱ t] (V_t J) := fun J ↦ by
        let : MeasurableSpace Ω := ℱ t
        have hfn : V_t J = Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ fun ω ↦
            finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t J v := by
          ext ω; simp only [V_t, Finset.inf'_apply]
        rw [hfn]
        exact Finset.inf'_induction (p := fun g : Ω → ℝ ↦ StronglyMeasurable g)
          Finset.univ_nonempty _ (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun v _ ↦ ih J v
      have hVY_eq : (fun ω ↦ V_t (shiftInfoWindow I u (trajYNext t ω)) ω) =
          ∑ y' : Y, fun ω ↦
            ({ω' | trajYNext t ω' = y'}.indicator (fun _ ↦ (1 : ℝ)) ω) *
              V_t (shiftInfoWindow I u y') ω := by
        ext ω
        rw [Finset.sum_apply, Finset.sum_eq_single (trajYNext t ω)]
        · simp
        · intro y' _ hy'; simp [hy'.symm]
        · intro hmem; exact absurd (Finset.mem_univ (trajYNext t ω)) hmem
      have hVY_meas : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ V_t (shiftInfoWindow I u (trajYNext t ω)) ω) := by
        rw [hVY_eq]
        exact Finset.stronglyMeasurable_sum Finset.univ fun y' _ ↦
          (stronglyMeasurable_const.indicator (hY_meas t y')).mul
            ((hV_meas (shiftInfoWindow I u y')).mono (ℱ.mono (Nat.le_succ t)))
      have hα_succ : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ qLearningStepSize (trajI · ω) (trajU · ω) t I u) :=
        (stronglyMeasurable_qLearningStepSize hI_meas hU_meas t I u).mono
          (ℱ.mono (Nat.le_succ t))
      have hQ_succ : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω)
            (trajYNext · ω) t I u) :=
        (ih I u).mono (ℱ.mono (Nat.le_succ t))
      simp_rw [finiteWindowQIter_succ, qLearningStep_def]
      exact ((stronglyMeasurable_const.sub hα_succ).mul hQ_succ).add
        (hα_succ.mul (stronglyMeasurable_const.add (hVY_meas.const_mul β)))

private noncomputable def finiteWindowV {Ω : Type*}
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ) {N : ℕ}
    (Q₀ : InfoWindow Y U N → U → ℝ)
    (trajI : ℕ → Ω → InfoWindow Y U N) (trajU : ℕ → Ω → U) (trajYNext : ℕ → Ω → Y)
    (t : ℕ) (ω : Ω) (J : InfoWindow Y U N) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun v : U ↦
    finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t J v

private noncomputable def finiteWindowDMart {Ω : Type*}
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ) {N : ℕ}
    (Q₀ : InfoWindow Y U N → U → ℝ) (trajX : ℕ → Ω → X)
    (trajI : ℕ → Ω → InfoWindow Y U N) (trajU : ℕ → Ω → U) (trajYNext : ℕ → Ω → Y)
    (p : InfoWindow Y U N × U) (t : ℕ) (ω : Ω) : ℝ :=
  {ω' | trajI t ω' = p.1 ∧ trajU t ω' = p.2}.indicator
    (fun ω' ↦ β * ∑ y' : Y,
      ({ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ)) ω' -
        obsProb m (pointBelief (trajX t ω')) p.2 y') *
        finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω' (shiftInfoWindow p.1 p.2 y')) ω

private lemma finiteWindowDMart_eq {Ω : Type*}
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ) {N : ℕ}
    (Q₀ : InfoWindow Y U N → U → ℝ) (trajX : ℕ → Ω → X)
    (trajI : ℕ → Ω → InfoWindow Y U N) (trajU : ℕ → Ω → U) (trajYNext : ℕ → Ω → Y)
    (p : InfoWindow Y U N × U) (t : ℕ) (ω : Ω) :
    finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω =
      {ω' | trajI t ω' = p.1 ∧ trajU t ω' = p.2}.indicator
        (fun ω' ↦ β * (finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω'
            (shiftInfoWindow p.1 p.2 (trajYNext t ω')) -
          ∑ y' : Y, obsProb m (pointBelief (trajX t ω')) p.2 y' *
            finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω'
              (shiftInfoWindow p.1 p.2 y'))) ω := by
  dsimp only [finiteWindowDMart]
  congr 1; ext ω'; congr 2
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single (trajYNext t ω')]
  · simp
  · intro y' _ hy'; simp [hy'.symm]
  · intro hmem; exact absurd (Finset.mem_univ (trajYNext t ω')) hmem

private lemma abs_indicator_le_abs {Ω : Type*} (A' : Set Ω) (f : Ω → ℝ) (ω : Ω) :
    |A'.indicator f ω| ≤ |f ω| := by
  by_cases hω : ω ∈ A'
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg _

private lemma abs_finiteWindowDMart_le [Nonempty Y] {Ω : Type*}
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    (trajX : ℕ → Ω → X) (trajI : ℕ → Ω → InfoWindow Y U N)
    (trajU : ℕ → Ω → U) (trajYNext : ℕ → Ω → Y)
    (p : InfoWindow Y U N × U) (t : ℕ) (ω : Ω) :
    |finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω| ≤
      2 * β *
        max (Finset.univ.sup' Finset.univ_nonempty fun q : InfoWindow Y U N × U ↦ |Q₀ q.1 q.2|)
          (C / (1 - β)) := by
  let M : ℝ :=
    max (Finset.univ.sup' Finset.univ_nonempty fun q : InfoWindow Y U N × U ↦ |Q₀ q.1 q.2|)
      (C / (1 - β))
  have hV_bdd : ∀ J, |finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω J| ≤ M := fun J ↦
    abs_finset_inf'_le fun v ↦
      abs_finiteWindowQIter_le m zStar hβ₀ hβ₁ hbound Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω)
        t J v
  rw [finiteWindowDMart_eq]
  refine (abs_indicator_le_abs _ _ ω).trans ?_
  rw [abs_mul, abs_of_nonneg hβ₀]
  have hsum_le : |∑ y' : Y, obsProb m (pointBelief (trajX t ω)) p.2 y' *
      finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω (shiftInfoWindow p.1 p.2 y')| ≤ M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ y' : Y, |obsProb m (pointBelief (trajX t ω)) p.2 y' *
          finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω (shiftInfoWindow p.1 p.2 y')|
          = ∑ y' : Y, obsProb m (pointBelief (trajX t ω)) p.2 y' *
              |finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω
                (shiftInfoWindow p.1 p.2 y')| :=
            Finset.sum_congr rfl fun y' _ ↦ by
              rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ p.2 y')]
      _ ≤ ∑ y' : Y, obsProb m (pointBelief (trajX t ω)) p.2 y' * M :=
            Finset.sum_le_sum fun y' _ ↦
              mul_le_mul_of_nonneg_left (hV_bdd _) (obsProb_nonneg m _ p.2 y')
      _ = M := by rw [← Finset.sum_mul, sum_obsProb, one_mul]
  have hinner : |finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω
        (shiftInfoWindow p.1 p.2 (trajYNext t ω)) -
      ∑ y' : Y, obsProb m (pointBelief (trajX t ω)) p.2 y' *
        finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω (shiftInfoWindow p.1 p.2 y')| ≤
      2 * M := by
    calc
      |finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω
            (shiftInfoWindow p.1 p.2 (trajYNext t ω)) -
          ∑ y' : Y, obsProb m (pointBelief (trajX t ω)) p.2 y' *
            finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω (shiftInfoWindow p.1 p.2 y')|
          ≤ |finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω
                (shiftInfoWindow p.1 p.2 (trajYNext t ω))| +
              |∑ y' : Y, obsProb m (pointBelief (trajX t ω)) p.2 y' *
                finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω
                  (shiftInfoWindow p.1 p.2 y')| := abs_sub _ _
      _ ≤ M + M := add_le_add (hV_bdd _) hsum_le
      _ = 2 * M := by ring
  exact (mul_le_mul_of_nonneg_left hinner hβ₀).trans_eq (by dsimp only [M]; ring)

private lemma isMartingaleDifference_finiteWindowDMart [Nonempty Y]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    {trajX : ℕ → Ω → X} {trajI : ℕ → Ω → InfoWindow Y U N} {trajU : ℕ → Ω → U}
    {trajYNext : ℕ → Ω → Y}
    (hX_meas : ∀ k, Measurable[ℱ k] (trajX k))
    (hI_meas : ∀ k I, MeasurableSet[ℱ k] {ω | trajI k ω = I})
    (hU_meas : ∀ k u, MeasurableSet[ℱ k] {ω | trajU k ω = u})
    (hY_meas : ∀ k y', MeasurableSet[ℱ (k + 1)] {ω | trajYNext k ω = y'})
    (hY_cond : ∀ k I u y', ∀ᵐ ω ∂μ, trajI k ω = I → trajU k ω = u →
      μ[{ω' | trajYNext k ω' = y'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω =
        obsProb m (pointBelief (trajX k ω)) u y')
    (p : InfoWindow Y U N × U) :
    IsMartingaleDifference (finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p) ℱ μ := by
  classical
  let M : ℝ :=
    max (Finset.univ.sup' Finset.univ_nonempty fun q : InfoWindow Y U N × U ↦ |Q₀ q.1 q.2|)
      (C / (1 - β))
  let Kd : ℝ := 2 * β * M
  have hQ_meas : ∀ t I u, StronglyMeasurable[ℱ t] (fun ω ↦
      finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t I u) :=
    stronglyMeasurable_finiteWindowQIter m zStar β Q₀ hI_meas hU_meas hY_meas
  have hV_meas : ∀ t J, StronglyMeasurable[ℱ t]
      (fun ω ↦ finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω J) := fun t J ↦ by
    let : MeasurableSpace Ω := ℱ t
    have hfn : (fun ω ↦ finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω J) =
        Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ fun ω ↦
          finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t J v := by
      ext ω; simp only [finiteWindowV, Finset.inf'_apply]
    rw [hfn]
    exact Finset.inf'_induction (p := fun g : Ω → ℝ ↦ StronglyMeasurable g)
      Finset.univ_nonempty _ (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun v _ ↦ hQ_meas t J v
  have hV_bdd : ∀ t ω J, |finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω J| ≤ M :=
    fun t ω J ↦ abs_finset_inf'_le fun v ↦
      abs_finiteWindowQIter_le m zStar hβ₀ hβ₁ hbound Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω)
        t J v
  have hobs_meas : ∀ t u y', StronglyMeasurable[ℱ t]
      (fun ω ↦ obsProb m (pointBelief (trajX t ω)) u y') :=
    fun t u y' ↦ ((measurable_obsProb_pointBelief m u y').comp (hX_meas t)).stronglyMeasurable
  have hsm : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t) := fun t ↦ by
    have hE : MeasurableSet[ℱ (t + 1)] {ω | trajI t ω = p.1 ∧ trajU t ω = p.2} :=
      ℱ.mono (Nat.le_succ t) _ ((hI_meas t p.1).inter (hU_meas t p.2))
    refine StronglyMeasurable.indicator ?_ hE
    have hsum_sm : StronglyMeasurable[ℱ (t + 1)] (fun ω' ↦ ∑ y' : Y,
        ({ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ)) ω' -
          obsProb m (pointBelief (trajX t ω')) p.2 y') *
          finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω'
            (shiftInfoWindow p.1 p.2 y')) := by
      rw [show (fun ω' ↦ ∑ y' : Y,
          ({ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ)) ω' -
            obsProb m (pointBelief (trajX t ω')) p.2 y') *
            finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω'
              (shiftInfoWindow p.1 p.2 y')) =
          ∑ y' ∈ Finset.univ, fun ω' ↦
            ({ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ)) ω' -
              obsProb m (pointBelief (trajX t ω')) p.2 y') *
              finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω'
                (shiftInfoWindow p.1 p.2 y') by ext ω'; simp only [Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum Finset.univ fun y' _ ↦
        ((stronglyMeasurable_const.indicator (hY_meas t y')).sub
          ((hobs_meas t p.2 y').mono (ℱ.mono (Nat.le_succ t)))).mul
            ((hV_meas t (shiftInfoWindow p.1 p.2 y')).mono (ℱ.mono (Nat.le_succ t)))
    exact hsum_sm.const_mul β
  have hint : ∀ t, Integrable (finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t) μ :=
    fun t ↦ Integrable.of_bound ((hsm t).mono (ℱ.le (t + 1))).aestronglyMeasurable Kd
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_finiteWindowDMart_le m zStar hβ₀ hβ₁ hbound Q₀ trajX trajI trajU trajYNext
          p t ω)
  rw [isMartingaleDifference_iff]
  refine ⟨hsm, hint, fun t ↦ ?_⟩
  let E : Set Ω := {ω | trajI t ω = p.1 ∧ trajU t ω = p.2}
  have hE_fk : MeasurableSet[ℱ t] E := (hI_meas t p.1).inter (hU_meas t p.2)
  let g : Y → Ω → ℝ := fun y' ω' ↦
    E.indicator (fun ω'' ↦
      β * finiteWindowV m zStar β Q₀ trajI trajU trajYNext t ω'' (shiftInfoWindow p.1 p.2 y')) ω'
  let h : Y → Ω → ℝ := fun y' ω' ↦
    {ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ)) ω' -
      obsProb m (pointBelief (trajX t ω')) p.2 y'
  have hg_meas : ∀ y', StronglyMeasurable[ℱ t] (g y') := fun y' ↦
    ((hV_meas t (shiftInfoWindow p.1 p.2 y')).const_mul β).indicator hE_fk
  have hh_int : ∀ y', Integrable (h y') μ := fun y' ↦ by
    have hh_sm : StronglyMeasurable (h y') :=
      (((stronglyMeasurable_const.indicator (hY_meas t y')).mono (ℱ.le (t + 1))).sub
        ((hobs_meas t p.2 y').mono (ℱ.le t)))
    exact Integrable.of_bound hh_sm.aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      have h1 : |{ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 :=
        (abs_indicator_le_abs _ _ ω).trans (by norm_num)
      have h2 : |obsProb m (pointBelief (trajX t ω)) p.2 y'| ≤ 1 := by
        rw [abs_of_nonneg (obsProb_nonneg m _ p.2 y')]
        exact (Finset.single_le_sum (fun u' _ ↦ obsProb_nonneg m _ p.2 u')
          (Finset.mem_univ y')).trans_eq (sum_obsProb m _ p.2)
      exact (abs_sub _ _).trans (by linarith))
  have hgh_int : ∀ y', Integrable (g y' * h y') μ := fun y' ↦
    (hh_int y').bdd_mul ((hg_meas y').mono (ℱ.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; refine (abs_indicator_le_abs _ _ ω).trans ?_
        rw [abs_mul, abs_of_nonneg hβ₀]
        exact mul_le_mul_of_nonneg_left (hV_bdd t ω _) hβ₀)
  have hgh_ce : ∀ y' : Y, μ[g y' * h y' | ℱ t] =ᵐ[μ] 0 := fun y' ↦ by
    have hmul := condExp_mul_of_stronglyMeasurable_left (hg_meas y') (hgh_int y') (hh_int y')
    have hind_int : Integrable ({ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (ℱ.le (t + 1) _ (hY_meas t y'))
    have hobs_int : Integrable (fun ω' ↦ obsProb m (pointBelief (trajX t ω')) p.2 y') μ :=
      Integrable.of_bound ((hobs_meas t p.2 y').mono (ℱ.le t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (obsProb_nonneg m _ p.2 y')]
          exact (Finset.single_le_sum (fun u' _ ↦ obsProb_nonneg m _ p.2 u')
            (Finset.mem_univ y')).trans_eq (sum_obsProb m _ p.2))
    have hh_eq : h y' = ({ω'' | trajYNext t ω'' = y'}.indicator (fun _ ↦ (1 : ℝ))) -
        (fun ω' ↦ obsProb m (pointBelief (trajX t ω')) p.2 y') := rfl
    have hsub := condExp_sub hind_int hobs_int (ℱ t)
    have hobs_ce : μ[fun ω' ↦ obsProb m (pointBelief (trajX t ω')) p.2 y' | ℱ t] =
        fun ω' ↦ obsProb m (pointBelief (trajX t ω')) p.2 y' :=
      condExp_of_stronglyMeasurable (ℱ.le t) (hobs_meas t p.2 y') hobs_int
    filter_upwards [hmul, hsub, hY_cond t p.1 p.2 y'] with ω h1 h2 h4
    simp only [Pi.zero_apply]; rw [h1]; simp only [Pi.mul_apply]
    by_cases hω : ω ∈ E
    · rw [hh_eq, h2]; simp only [Pi.sub_apply]
      rw [hobs_ce, h4 hω.1 hω.2, sub_self, mul_zero]
    · have hg0 : g y' ω = 0 := Set.indicator_of_notMem hω _; rw [hg0, zero_mul]
  have hd_split : finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t =
      ∑ y' ∈ Finset.univ, g y' * h y' := by
    ext ω
    dsimp only [finiteWindowDMart, g, h, E]
    rw [Finset.sum_apply]
    by_cases hω : trajI t ω = p.1 ∧ trajU t ω = p.2
    · have hmem : ω ∈ {ω' | trajI t ω' = p.1 ∧ trajU t ω' = p.2} := hω
      simp only [Set.indicator_of_mem hmem, Pi.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ by ring
    · have hnot : ω ∉ {ω' | trajI t ω' = p.1 ∧ trajU t ω' = p.2} := hω
      simp only [Set.indicator_of_notMem hnot, Pi.mul_apply, zero_mul, Finset.sum_const_zero]
  have hlin := condExp_finsetSum (s := Finset.univ) (fun y' _ ↦ hgh_int y') (ℱ t)
  rw [hd_split]
  filter_upwards [hlin, ae_all_iff.mpr hgh_ce] with ω h1 h2
  simp only [Pi.zero_apply]
  rw [h1, Finset.sum_apply]
  exact Finset.sum_eq_zero fun y' _ ↦ h2 y'

private noncomputable def finiteWindowTimeBellman
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) (β : ℝ) {N : ℕ}
    (x : X) (Q' : (InfoWindow Y U N × U) → ℝ) (p : InfoWindow Y U N × U) : ℝ :=
  approxWindowCost m zStar p.1 p.2 +
    β * ∑ y' : Y,
      (Finset.univ.inf' Finset.univ_nonempty fun v : U ↦ Q' (shiftInfoWindow p.1 p.2 y', v)) *
        obsProb m (pointBelief x) p.2 y'

private lemma dist_finiteWindowTimeBellman_le
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) {N : ℕ}
    (x : X) (Q₁ Q₂ : (InfoWindow Y U N × U) → ℝ) :
    dist (finiteWindowTimeBellman m zStar β x Q₁) (finiteWindowTimeBellman m zStar β x Q₂) ≤
      β * dist Q₁ Q₂ := by
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]
  intro p
  rw [Real.dist_eq]
  dsimp only [finiteWindowTimeBellman]
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  calc
    |∑ y' : Y, (Finset.univ.inf' Finset.univ_nonempty
          fun v : U ↦ Q₁ (shiftInfoWindow p.1 p.2 y', v)) *
          obsProb m (pointBelief x) p.2 y' -
        ∑ y' : Y, (Finset.univ.inf' Finset.univ_nonempty
          fun v : U ↦ Q₂ (shiftInfoWindow p.1 p.2 y', v)) *
          obsProb m (pointBelief x) p.2 y'|
        = |∑ y' : Y, ((Finset.univ.inf' Finset.univ_nonempty
            fun v : U ↦ Q₁ (shiftInfoWindow p.1 p.2 y', v)) -
          (Finset.univ.inf' Finset.univ_nonempty
            fun v : U ↦ Q₂ (shiftInfoWindow p.1 p.2 y', v))) *
            obsProb m (pointBelief x) p.2 y'| := by
          rw [← Finset.sum_sub_distrib]
          exact congrArg abs (Finset.sum_congr rfl fun y' _ ↦ by ring)
    _ ≤ ∑ y' : Y, |(Finset.univ.inf' Finset.univ_nonempty
          fun v : U ↦ Q₁ (shiftInfoWindow p.1 p.2 y', v)) -
        (Finset.univ.inf' Finset.univ_nonempty
          fun v : U ↦ Q₂ (shiftInfoWindow p.1 p.2 y', v))| *
          obsProb m (pointBelief x) p.2 y' := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y' _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ p.2 y')]
    _ ≤ ∑ y' : Y, dist Q₁ Q₂ * obsProb m (pointBelief x) p.2 y' := by
          refine Finset.sum_le_sum fun y' _ ↦
            mul_le_mul_of_nonneg_right ?_ (obsProb_nonneg m _ p.2 y')
          have hinf' : ∀ f g : U → ℝ,
              |Finset.univ.inf' Finset.univ_nonempty f -
                Finset.univ.inf' Finset.univ_nonempty g| ≤
              Finset.univ.sup' Finset.univ_nonempty fun v ↦ |f v - g v| := by
            intro f g
            rw [abs_le]; constructor
            · rw [neg_le_sub_iff_le_add]
              suffices Finset.univ.inf' Finset.univ_nonempty g -
                  (Finset.univ.sup' Finset.univ_nonempty fun v ↦ |f v - g v|) ≤
                  Finset.univ.inf' Finset.univ_nonempty f by linarith
              refine Finset.le_inf' Finset.univ_nonempty f fun v hv ↦ ?_
              have := Finset.inf'_le g hv
              have := (le_abs_self (g v - f v)).trans (by
                simpa only [abs_sub_comm] using Finset.le_sup' (fun w ↦ |f w - g w|) hv)
              linarith
            · rw [sub_le_iff_le_add]
              suffices Finset.univ.inf' Finset.univ_nonempty f -
                  (Finset.univ.sup' Finset.univ_nonempty fun v ↦ |f v - g v|) ≤
                  Finset.univ.inf' Finset.univ_nonempty g by linarith
              refine Finset.le_inf' Finset.univ_nonempty g fun v hv ↦ ?_
              have := Finset.inf'_le f hv
              have := (le_abs_self (f v - g v)).trans (Finset.le_sup' (fun w ↦ |f w - g w|) hv)
              linarith
          refine (hinf' _ _).trans (Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_)
          rw [← Real.dist_eq]
          exact dist_le_pi_dist Q₁ Q₂ (shiftInfoWindow p.1 p.2 y', v)
    _ = dist Q₁ Q₂ := by rw [← Finset.mul_sum, sum_obsProb, mul_one]

private lemma tendsto_finiteWindowTimeBellman_noise
    (m : POMDPModel X Y U) (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {N : ℕ} (trajX : ℕ → X) (trajI : ℕ → InfoWindow Y U N) (trajU : ℕ → U)
    (hinf : ∀ I u, {k : ℕ | trajI k = I ∧ trajU k = u}.Infinite)
    (hces : ∀ I u y', Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.range n,
        (obsProb m (pointBelief (trajX (Nat.nth (fun k ↦ trajI k = I ∧ trajU k = u) j))) u y' -
          approxWindowObsProb m zStar I u y')) / ((n : ℝ) + 1)) atTop (𝓝 0))
    (m₀ : ℕ) (p : InfoWindow Y U N × U) :
    Tendsto (asyncLinearNoise (fun t ↦ qLearningStepSize trajI trajU t p.1 p.2)
      (fun t ↦ finiteWindowTimeBellman m zStar β (trajX t)
          (fun q ↦ approxOptimalQ m zStar β N q.1 q.2) p -
        approxQBellmanOp m zStar β (approxOptimalQ m zStar β N) p.1 p.2) m₀) atTop (𝓝 0) := by
  have hdiff_eq :
      (fun t ↦ finiteWindowTimeBellman m zStar β (trajX t)
          (fun q ↦ approxOptimalQ m zStar β N q.1 q.2) p -
        approxQBellmanOp m zStar β (approxOptimalQ m zStar β N) p.1 p.2) = fun t ↦
      ∑ y' : Y,
        (β * approxOptimalValue m zStar β N (shiftInfoWindow p.1 p.2 y')) *
          (obsProb m (pointBelief (trajX t)) p.2 y' -
            approxWindowObsProb m zStar p.1 p.2 y') := by
    ext t
    dsimp only [finiteWindowTimeBellman]
    rw [approxQBellmanOp_def]
    simp_rw [← approxOptimalValue_eq_inf_approxOptimalQ m zStar hβ₀ hβ₁]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ by ring
  rw [hdiff_eq]
  have hlin : ∀ t,
      asyncLinearNoise (fun k ↦ qLearningStepSize trajI trajU k p.1 p.2)
        (fun k ↦ ∑ y' : Y,
          (β * approxOptimalValue m zStar β N (shiftInfoWindow p.1 p.2 y')) *
            (obsProb m (pointBelief (trajX k)) p.2 y' -
              approxWindowObsProb m zStar p.1 p.2 y')) m₀ t =
      ∑ y' : Y,
        (β * approxOptimalValue m zStar β N (shiftInfoWindow p.1 p.2 y')) *
          asyncLinearNoise (fun k ↦ qLearningStepSize trajI trajU k p.1 p.2)
            (fun k ↦ obsProb m (pointBelief (trajX k)) p.2 y' -
              approxWindowObsProb m zStar p.1 p.2 y') m₀ t := by
    intro t
    induction t with
    | zero => simp [asyncLinearNoise_zero]
    | succ k ih =>
        rw [asyncLinearNoise_succ]
        by_cases hk : k < m₀
        · simp_rw [asyncLinearNoise_succ]
          simp [hk]
        · simp only [hk, ↓reduceIte, ih]
          simp_rw [asyncLinearNoise_succ]
          simp only [hk, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y' _ ↦ by ring
  rw [funext hlin]
  have hterm : ∀ y' : Y, Tendsto (fun t ↦
      (β * approxOptimalValue m zStar β N (shiftInfoWindow p.1 p.2 y')) *
        asyncLinearNoise (fun k ↦ qLearningStepSize trajI trajU k p.1 p.2)
          (fun k ↦ obsProb m (pointBelief (trajX k)) p.2 y' -
            approxWindowObsProb m zStar p.1 p.2 y') m₀ t) atTop (𝓝 0) := by
    intro y'
    have ht := (tendsto_asyncLinearNoise_zero_of_visit_cesaro trajI trajU p.1 p.2
      (hinf p.1 p.2) (d := fun k ↦ obsProb m (pointBelief (trajX k)) p.2 y' -
        approxWindowObsProb m zStar p.1 p.2 y') (hces p.1 p.2 y') m₀).const_mul
      (β * approxOptimalValue m zStar β N (shiftInfoWindow p.1 p.2 y'))
    rwa [mul_zero] at ht
  suffices hs : ∀ s : Finset Y, Tendsto (fun t ↦ ∑ y' ∈ s,
      (β * approxOptimalValue m zStar β N (shiftInfoWindow p.1 p.2 y')) *
        asyncLinearNoise (fun k ↦ qLearningStepSize trajI trajU k p.1 p.2)
          (fun k ↦ obsProb m (pointBelief (trajX k)) p.2 y' -
            approxWindowObsProb m zStar p.1 p.2 y') m₀ t) atTop (𝓝 0) from hs Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa only [add_zero] using (hterm a).add ih

theorem tendsto_finiteWindowQLearning_ae [Nonempty Y]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C)
    {N : ℕ} (Q₀ : InfoWindow Y U N → U → ℝ)
    {trajX : ℕ → Ω → X} {trajI : ℕ → Ω → InfoWindow Y U N} {trajU : ℕ → Ω → U}
    {trajYNext : ℕ → Ω → Y}
    (hX_meas : ∀ k, Measurable[ℱ k] (trajX k))
    (hI_meas : ∀ k I, MeasurableSet[ℱ k] {ω | trajI k ω = I})
    (hU_meas : ∀ k u, MeasurableSet[ℱ k] {ω | trajU k ω = u})
    (hY_meas : ∀ k y', MeasurableSet[ℱ (k + 1)] {ω | trajYNext k ω = y'})
    (hY_cond : ∀ k I u y', ∀ᵐ ω ∂μ, trajI k ω = I → trajU k ω = u →
      μ[{ω' | trajYNext k ω' = y'}.indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω =
        obsProb m (pointBelief (trajX k ω)) u y') :
    ∀ᵐ ω ∂μ,
      (∀ I u, {k : ℕ | trajI k ω = I ∧ trajU k ω = u}.Infinite) →
      (∀ I u y', Tendsto (fun n : ℕ ↦
        (∑ j ∈ Finset.range n,
          (obsProb m
              (pointBelief (trajX (Nat.nth (fun k ↦ trajI k ω = I ∧ trajU k ω = u) j) ω)) u y' -
            approxWindowObsProb m zStar I u y')) / ((n : ℝ) + 1)) atTop (𝓝 0)) →
      ∀ I u, Tendsto (fun t ↦
        finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t I u)
        atTop (𝓝 (approxOptimalQ m zStar β N I u)) := by
  classical
  let M : ℝ :=
    max (Finset.univ.sup' Finset.univ_nonempty fun p : InfoWindow Y U N × U ↦ |Q₀ p.1 p.2|)
      (C / (1 - β))
  let Kd : ℝ := 2 * β * M
  have hQ_bdd : ∀ t ω I u,
      |finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t I u| ≤ M :=
    fun t ω I u ↦
      abs_finiteWindowQIter_le m zStar hβ₀ hβ₁ hbound Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω)
        t I u
  have hdMart_md : ∀ p : InfoWindow Y U N × U,
      IsMartingaleDifference (finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p) ℱ μ :=
    fun p ↦ isMartingaleDifference_finiteWindowDMart m zStar hβ₀ hβ₁ hbound Q₀
      hX_meas hI_meas hU_meas hY_meas hY_cond p
  have hdMart_L2 : ∀ p t,
      MemLp (finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t) 2 μ := fun p t ↦
    MemLp.of_bound
      (((hdMart_md p).stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      Kd (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_finiteWindowDMart_le m zStar hβ₀ hβ₁ hbound Q₀ trajX trajI trajU trajYNext
          p t ω)
  have hcond_sq : ∀ p t, μ[fun ω' ↦
      ‖finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω'‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun _ ↦ Kd ^ 2 := fun p t ↦ by
    simp_rw [Real.norm_eq_abs, sq_abs]
    have hle : (fun ω' ↦
        finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω' ^ 2) ≤ᵐ[μ]
        fun _ ↦ Kd ^ 2 := ae_of_all _ fun ω' ↦ by
      dsimp only
      rw [← sq_abs (finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω')]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_finiteWindowDMart_le m zStar hβ₀ hβ₁ hbound Q₀ trajX trajI trajU trajYNext p t ω')
        2
    have hint_sq : Integrable (fun ω' ↦
        finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω' ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hdMart_L2 p t).integrable_sq
    have hmono := condExp_mono (m := ℱ t) hint_sq (integrable_const (Kd ^ 2)) hle
    rwa [condExp_const (ℱ.le t) (Kd ^ 2)] at hmono
  have hcond_nn : ∀ p t, 0 ≤ᵐ[μ] μ[fun ω' ↦
      ‖finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω'‖ ^ 2 | ℱ t] :=
    fun p t ↦ condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg _)
  have hnoise_conv : ∀ p : InfoWindow Y U N × U, ∀ᵐ ω ∂μ,
      Summable (fun t ↦ qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2 ^ 2) →
      ∃ s : ℝ, Tendsto (fun n ↦ ∑ t ∈ Finset.range n,
        qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2 *
          finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω) atTop (𝓝 s) := by
    intro p
    have hae := (hdMart_md p).ae_exists_tendsto_weightedNoiseSum_on_event (hdMart_L2 p)
      (w := fun t ω ↦ qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2)
      (fun t ↦ stronglyMeasurable_qLearningStepSize hI_meas hU_meas t p.1 p.2)
    filter_upwards [hae, ae_all_iff.mpr (hcond_sq p),
      ae_all_iff.mpr (hcond_nn p)] with ω hω hsq hnn hsum_α2
    have hsum_var : Summable (fun t ↦
        qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2 ^ 2 *
          μ[fun ω' ↦
            ‖finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω'‖ ^ 2 | ℱ t] ω) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (sq_nonneg _) (hnn t))
        (fun t ↦ mul_le_mul_of_nonneg_left (hsq t) (sq_nonneg _)) (hsum_α2.mul_right (Kd ^ 2))
    obtain ⟨s, hs⟩ := hω hsum_var
    exact ⟨s, hs.congr fun n ↦ by simp [weightedNoiseSum_def, smul_eq_mul]⟩
  filter_upwards [ae_all_iff.mpr hnoise_conv] with ω hω hinf hces I u
  let xStar : (InfoWindow Y U N × U) → ℝ := fun p ↦ approxOptimalQ m zStar β N p.1 p.2
  have hxStar :
      (fun (Q' : (InfoWindow Y U N × U) → ℝ) (p : InfoWindow Y U N × U) ↦
        approxQBellmanOp m zStar β (fun J v ↦ Q' (J, v)) p.1 p.2) xStar = xStar := by
    ext p
    exact congrFun (congrFun (approxOptimalQ_fixedPt m zStar hβ₀ hβ₁ N) p.1) p.2
  have hrec : ∀ t (p : InfoWindow Y U N × U),
      finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) (t + 1) p.1 p.2 =
        (1 - qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2) *
          finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω) (trajYNext · ω) t p.1 p.2 +
          qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2 *
            (finiteWindowTimeBellman m zStar β (trajX t ω)
                (fun q ↦ finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω)
                  (trajYNext · ω) t q.1 q.2) p +
              finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω) := by
    intro t p
    dsimp only [finiteWindowTimeBellman]
    rw [finiteWindowQIter_succ, qLearningStep_def, finiteWindowDMart_eq]
    by_cases hmem : trajI t ω = p.1 ∧ trajU t ω = p.2
    · have hmem' : ω ∈ {ω' | trajI t ω' = p.1 ∧ trajU t ω' = p.2} := hmem
      simp only [Set.indicator_of_mem hmem', finiteWindowV]
      have hcomm : (∑ y' : Y, obsProb m (pointBelief (trajX t ω)) p.2 y' *
          Finset.univ.inf' Finset.univ_nonempty (fun v ↦ finiteWindowQIter m zStar β Q₀
            (trajI · ω) (trajU · ω) (trajYNext · ω) t (shiftInfoWindow p.1 p.2 y') v)) =
          ∑ y' : Y, (Finset.univ.inf' Finset.univ_nonempty (fun v ↦ finiteWindowQIter m zStar β Q₀
            (trajI · ω) (trajU · ω) (trajYNext · ω) t (shiftInfoWindow p.1 p.2 y') v)) *
            obsProb m (pointBelief (trajX t ω)) p.2 y' :=
        Finset.sum_congr rfl fun y' _ ↦ mul_comm _ _
      rw [hcomm]
      ring
    · have hzero : qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2 = 0 :=
        qLearningStepSize_of_notMem (trajI · ω) (trajU · ω) hmem
      simp [hzero]
  exact tendsto_of_async_timeVarying_contraction (ι := InfoWindow Y U N × U)
    (T := fun t ↦ finiteWindowTimeBellman m zStar β (trajX t ω))
    (TStar := fun Q' p ↦ approxQBellmanOp m zStar β (fun J v ↦ Q' (J, v)) p.1 p.2)
    hβ₀ hβ₁ (fun t ↦ dist_finiteWindowTimeBellman_le m zStar hβ₀ (trajX t ω))
    (xStar := xStar) hxStar
    (x := fun t p ↦ finiteWindowQIter m zStar β Q₀ (trajI · ω) (trajU · ω)
      (trajYNext · ω) t p.1 p.2)
    (α := fun t p ↦ qLearningStepSize (trajI · ω) (trajU · ω) t p.1 p.2)
    (dMart := fun t p ↦ finiteWindowDMart m zStar β Q₀ trajX trajI trajU trajYNext p t ω)
    hrec
    (fun t p ↦ ⟨qLearningStepSize_nonneg (trajI · ω) (trajU · ω) t p.1 p.2,
      qLearningStepSize_le_one (trajI · ω) (trajU · ω) t p.1 p.2⟩)
    (fun p ↦ not_summable_qLearningStepSize (trajI · ω) (trajU · ω) p.1 p.2 (hinf p.1 p.2))
    (fun p ↦ hω p (summable_qLearningStepSize_sq (trajI · ω) (trajU · ω) p.1 p.2 (hinf p.1 p.2)))
    (fun m₀ p ↦ tendsto_finiteWindowTimeBellman_noise m zStar hβ₀ hβ₁ (trajX · ω) (trajI · ω)
      (trajU · ω) hinf hces m₀ p)
    ⟨M, fun t p ↦ hQ_bdd t ω p.1 p.2⟩ (I, u)

end FiniteWindowQIter

end Papers.arxiv_2409_04351
