module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07103.BernoulliStoppingSetup
public import PaperLib.Probability.OptimalStopping.SnellEnvelope
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Optimality of the Myopic Strategy in Bernoulli Stopping Problems

This module formalizes Section 3.1 (finite-horizon monotone optimality), Section 3.2 (Ferguson's
sufficient condition), and Section 3.3 (uniform integrability and infinite-horizon convergence)
of Zakaria Derbazi, *"On a connection between total positivity and Bernoulli stopping problems"*
(`arXiv:2411.07103`), building on `Papers.arxiv_2411_07103.BernoulliStoppingSetup` and
`PaperLib.Probability.OptimalStopping.SnellEnvelope`.

## Main declarations

- `Papers.arxiv_2411_07103.finiteMyopicRule`,
  `Papers.arxiv_2411_07103.thm_monotone_finite`: general finite-horizon one-step lookahead
  stopping rule and optimality theorem for monotone stopping problems via
  `ProbabilityTheory.snellEnvelope`.
- `Papers.arxiv_2411_07103.truncatedReward`,
  `Papers.arxiv_2411_07103.thm_monotone_finite_bernoulli`: truncated reward sequence and
  Bernoulli specialization of finite-horizon monotone optimality.
- `Papers.arxiv_2411_07103.IsInfiniteAdmissibleStoppingTime`,
  `Papers.arxiv_2411_07103.optimalStoppingValue`,
  `Papers.arxiv_2411_07103.finiteOptimalStoppingValue`: infinite-horizon and finite-horizon
  optimal expected stopping values `V^*` and `V_n^*`.
- `Papers.arxiv_2411_07103.bernoulliFutureExcess`, `Papers.arxiv_2411_07103.lem_uniformT`,
  `Papers.arxiv_2411_07103.lem_vanish`: uniform integrability of `T_k = sup_{j ≥ k} (Y_j - Y_k)`
  for `k ≥ 0`.
- `Papers.arxiv_2411_07103.thm_convergence`, `Papers.arxiv_2411_07103.thm_convergence_myopic`,
  `Papers.arxiv_2411_07103.cor_monotone`: convergence of finite-horizon optimal values and
  infinite-horizon optimality of the myopic strategy.
- `Papers.arxiv_2411_07103.thm_ferguson`, `Papers.arxiv_2411_07103.thm_ferguson_extended`,
  `Papers.arxiv_2411_07103.cor_ferguson`,
  `Papers.arxiv_2411_07103.counterexample_ferguson_ratio_not_iff_diff`: Ferguson's nonincreasing
  ratio/difference sufficient conditions (including the extended `WithTop ℝ` ratio allowing
  `f k = 0` under `p k < 1`) across all three existence regimes of Theorem 3.1 and a
  counterexample satisfying `0 < p_k < 1`
  to the parenthetical equivalence of nonincreasing `g / f` and `g - f`.

## Source correspondence
- `myopic_20251225.tex:305-307`:
  `finiteMyopicRule`, `thm_monotone_finite`, `thm_monotone_finite_bernoulli`.
- `myopic_20251225.tex:312-332`: `thm_ferguson`, `thm_ferguson_extended`, `cor_ferguson`,
  `counterexample_ferguson_ratio_not_iff_diff`.
- `myopic_20251225.tex:348-399`: `bernoulliFutureExcess`,
  `lem_uniformT`, `lem_vanish`, `thm_convergence`, `thm_convergence_myopic`, `cor_monotone`.

## Formalization Notes
- In Theorem 3.3 (`\label{thm.ferguson}`, `myopic_20251225.tex:313`), the parenthetical claim
  "(or equivalently, the difference $g - f$)" does not hold in general: nonincreasing $g / f$ and
  nonincreasing $g - f$ are each independently sufficient, but not equivalent (see
  `counterexample_ferguson_ratio_not_iff_diff` with strictly positive $p_k = 4^{-k} \in (0, 1)$).
  Moreover, optimal one-step lookahead stopping uses the standing terminal reward $f_\infty = 0$
  from Section 1 (`:42`).
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Section 3.1: Finite-horizon monotone optimality -/

section FiniteHorizon

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Truncated reward sequence equal to `f k` for `k ≤ N` and `0` for `k > N`. -/
def truncatedReward (f : ℕ → ℝ) (N k : ℕ) : ℝ := if k ≤ N then f k else 0

/-- Definitional unfolding of `truncatedReward`. -/
theorem truncatedReward_def (f : ℕ → ℝ) (N k : ℕ) :
    truncatedReward f N k = if k ≤ N then f k else 0 := by unfold truncatedReward; rfl

/-- Evaluation of `truncatedReward` for `k ≤ N`. -/
@[simp]
theorem truncatedReward_of_le (f : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N) :
    truncatedReward f N k = f k := by
  unfold truncatedReward; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

/-- Evaluation of `truncatedReward` for `N < k`. -/
@[simp]
theorem truncatedReward_of_gt (f : ℕ → ℝ) {N k : ℕ} (hk : N < k) :
    truncatedReward f N k = 0 := by
  unfold truncatedReward; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hk)

private noncomputable def finiteSnellAux (p f : ℕ → ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    let m := N - (d + 1)
    p (m + 1) * max (f (m + 1)) (finiteSnellAux p f N d) +
      (1 - p (m + 1)) * finiteSnellAux p f N d

private noncomputable def finiteSnellValue (p f : ℕ → ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then finiteSnellAux p f N (N - n) else 0

private lemma finiteSnellValue_self (p f : ℕ → ℝ) (N : ℕ) :
    finiteSnellValue p f N N = 0 := by simp [finiteSnellValue, finiteSnellAux]

private lemma finiteSnellValue_of_lt (p f : ℕ → ℝ) {N n : ℕ} (hn : n < N) :
    finiteSnellValue p f N n =
      p (n + 1) * max (f (n + 1)) (finiteSnellValue p f N (n + 1)) +
        (1 - p (n + 1)) * finiteSnellValue p f N (n + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hn)
  have hn_eq : N - (d + 1) = n := by omega
  have hsucc : N - (n + 1) = d := by omega
  simp [finiteSnellValue, hn.le, show n + 1 ≤ N from hn, hd, finiteSnellAux, hn_eq, hsucc]

private lemma finiteSnellValue_nonneg {p f : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (hf : ∀ k ≥ 1, 0 ≤ f k) {N n : ℕ} (hn : n ≤ N) : 0 ≤ finiteSnellValue p f N n := by
  suffices ∀ d m, m ≤ N → N - m = d → 0 ≤ finiteSnellValue p f N m from this (N - n) n hn rfl
  intro d; induction d with
  | zero => intro m _ hsub; rw [show m = N by omega, finiteSnellValue_self]
  | succ d ih =>
    intro m hm hsub; have hlt : m < N := by omega
    rw [finiteSnellValue_of_lt p f hlt]
    have hih := ih (m + 1) hlt (by omega)
    have hp1 := hp (m + 1) (by omega)
    nlinarith [le_trans (hf (m + 1) (by omega))
      (le_max_left (f (m + 1)) (finiteSnellValue p f N (m + 1)))]

private lemma condExp_trial_succ_ae_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X) (n : ℕ) :
    μ[X (n + 1) | bernoulliFiltration X (fun _ hk ↦ hX.measurable hk) n] =ᵐ[μ]
      fun _ ↦ p (n + 1) := by
  have hce := condExp_indep_eq (hX.measurable (by omega)).comap_le
    ((bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)).le n)
    (Measurable.of_comap_le le_rfl).stronglyMeasurable (indep_comap_bernoulliFiltration hX n)
  filter_upwards [hce] with ω hω; rw [hω, hX.integral_eq (by omega)]

private lemma snellEnvelope_bernoulliReward_ae_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X)
    (hf : ∀ k ≥ 1, 0 ≤ f k) (fInf : ℝ) (N : ℕ) :
    ∀ n ≤ N,
      snellEnvelope (fun k ω ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω)
        (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)) μ N n =ᵐ[μ]
      fun ω ↦ max (bernoulliReward X f fInf (n : WithTop ℕ) ω) (finiteSnellValue p f N n) := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω
  let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
  suffices ∀ d m, m ≤ N → N - m = d →
      snellEnvelope Z ℱ μ N m =ᵐ[μ] fun ω ↦ max (Z m ω) (finiteSnellValue p f N m) from
    fun n hn ↦ this (N - n) n hn rfl
  intro d; induction d with
  | zero =>
    intro m _ hsub; rw [show m = N by omega]; refine ae_of_all μ fun ω ↦ ?_
    rw [snellEnvelope_self, finiteSnellValue_self]; dsimp only; rw [max_eq_left]
    cases N with
    | zero => dsimp only [Z]; rw [bernoulliReward_coe, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    | succ k =>
      dsimp only [Z]; rw [bernoulliReward_coe_of_pos X f fInf (by omega) ω]
      exact mul_nonneg (hX.nonneg (by omega) ω) (hf (k + 1) (by omega))
  | succ d ih =>
    intro m hm hsub; have hlt : m < N := by omega
    have hv_nn := finiteSnellValue_nonneg (fun k hk ↦ hX.prob_mem_Icc hk) hf hlt
    let c := max (f (m + 1)) (finiteSnellValue p f N (m + 1)) - finiteSnellValue p f N (m + 1)
    have hdecomp : (fun ω ↦ max (Z (m + 1) ω) (finiteSnellValue p f N (m + 1))) =
        (fun _ ↦ finiteSnellValue p f N (m + 1)) + c • X (m + 1) := by
      ext ω; simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      rw [bernoulliReward_coe_of_pos X f fInf (by omega) ω]
      rcases hX.zero_or_one (show 1 ≤ m + 1 by omega) ω with h0 | h1 <;>
        [rw [h0, zero_mul, mul_zero, add_zero, max_eq_right hv_nn];
          rw [h1, one_mul, mul_one, add_sub_cancel]]
    have hint2 : Integrable (X (m + 1)) μ :=
      (integrable_const (1 : ℝ)).mono' (hX.measurable (by omega)).aestronglyMeasurable
        (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hX.abs_le_one (by omega) ω)
    filter_upwards [(condExp_congr_ae (ih (m + 1) hlt (by omega))).trans (hdecomp ▸
      (condExp_add (integrable_const _) (hint2.smul c) (ℱ m)).trans
        (Filter.EventuallyEq.add (condExp_const (ℱ.le m) _).eventuallyEq
          (condExp_smul c (X (m + 1)) (ℱ m)))), condExp_trial_succ_ae_eq hX m] with ω h1 hXce
    rw [snellEnvelope_of_lt Z ℱ μ hlt ω, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hXce,
      finiteSnellValue_of_lt p f hlt]; dsimp [c]; ring_nf

private lemma exists_abs_truncatedReward_le (f : ℕ → ℝ) (N : ℕ) :
    ∃ M : ℝ, ∀ k ≥ 1, |truncatedReward f N k| ≤ M := by
  refine ⟨∑ j ∈ Finset.Icc 1 N, |f j|, fun k hk ↦ ?_⟩
  by_cases hkN : k ≤ N
  · rw [truncatedReward_of_le f hkN]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
  · rw [truncatedReward_of_gt f (by omega), abs_zero]
    exact Finset.sum_nonneg fun j _ ↦ abs_nonneg (f j)

private lemma continuationPayoff_truncated_self (p f : ℕ → ℝ) (N : ℕ) :
    continuationPayoff p (truncatedReward f N) N = 0 := by
  rw [continuationPayoff_def,
    tsum_congr fun j ↦ by rw [truncatedReward_of_gt f (by omega), mul_zero], tsum_zero]

private lemma continuationPayoff_truncated_le_finiteSnellValue {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (N : ℕ) :
    ∀ k ≤ N, continuationPayoff p (truncatedReward f N) k ≤ finiteSnellValue p f N k := by
  have htrunc_bdd := exists_abs_truncatedReward_le f N
  suffices ∀ d m, m ≤ N → N - m = d →
      continuationPayoff p (truncatedReward f N) m ≤ finiteSnellValue p f N m from
    fun k hk ↦ this (N - k) k hk rfl
  intro d; induction d with
  | zero => intro m _ hsub; rw [show m = N by omega, continuationPayoff_truncated_self,
      finiteSnellValue_self]
  | succ d ih =>
    intro m hm hsub; have hlt : m < N := by omega
    have hih := ih (m + 1) hlt (by omega)
    have hpred := continuationPayoff_pred_eq hp htrunc_bdd (show 1 ≤ m + 1 by omega)
    rw [Nat.add_sub_cancel] at hpred
    rw [hpred, truncatedReward_of_le f hlt, finiteSnellValue_of_lt p f hlt]
    have hp1 := hp (m + 1) (by omega)
    nlinarith [le_max_left (f (m + 1)) (finiteSnellValue p f N (m + 1))]

private lemma finiteSnellValue_eq_continuationPayoff_of_le {p f : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) {N : ℕ}
    (hmono : IsMonotoneBernoulliProblem (truncatedReward f N)
      (continuationPayoff p (truncatedReward f N))) :
    ∀ k, 1 ≤ k → k ≤ N → continuationPayoff p (truncatedReward f N) k ≤ f k →
      finiteSnellValue p f N k = continuationPayoff p (truncatedReward f N) k := by
  have htrunc_bdd := exists_abs_truncatedReward_le f N
  suffices ∀ d m, 1 ≤ m → m ≤ N → N - m = d →
      continuationPayoff p (truncatedReward f N) m ≤ f m →
      finiteSnellValue p f N m = continuationPayoff p (truncatedReward f N) m from
    fun k hk1 hkN hgk ↦ this (N - k) k hk1 hkN rfl hgk
  intro d; induction d with
  | zero => intro m _ _ hsub _; rw [show m = N by omega, continuationPayoff_truncated_self,
      finiteSnellValue_self]
  | succ d ih =>
    intro m hm1 hmN hsub hgm; have hlt : m < N := by omega
    have hsucc : continuationPayoff p (truncatedReward f N) (m + 1) ≤ f (m + 1) := by
      have h1 := (isMonotoneBernoulliProblem_iff.mp hmono) m hm1
        (by rwa [truncatedReward_of_le f hmN])
      rwa [truncatedReward_of_le f hlt] at h1
    have hpred := continuationPayoff_pred_eq hp htrunc_bdd (show 1 ≤ m + 1 by omega)
    rw [Nat.add_sub_cancel] at hpred
    rw [finiteSnellValue_of_lt p f hlt, ih (m + 1) (by omega) hlt (by omega) hsucc,
      max_eq_left hsucc, hpred, truncatedReward_of_le f hlt]

section GeneralFiniteHorizon

/-- Finite-horizon myopic (one-step lookahead) stopping rule on `[n, N]` for an adapted reward
process `Z` over filtration `ℱ` under measure `μ`: stops at the first date `k ∈ [n, N]` where
either `k = N` or `μ[Z (k + 1) | ℱ k] ω ≤ Z k ω`. -/
noncomputable def finiteMyopicRule (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n N : ℕ) (ω : Ω) : WithTop ℕ :=
  if n ≤ N then
    ⨅ (k : ℕ) (_ : n ≤ k ∧ k ≤ N ∧ (k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω)), ((k : ℕ) : WithTop ℕ)
  else (n : WithTop ℕ)

/-- Definitional unfolding of `finiteMyopicRule`. -/
theorem finiteMyopicRule_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n N : ℕ) (ω : Ω) :
    finiteMyopicRule Z ℱ μ n N ω =
      if n ≤ N then
        ⨅ (k : ℕ) (_ : n ≤ k ∧ k ≤ N ∧ (k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω)),
          ((k : ℕ) : WithTop ℕ)
      else (n : WithTop ℕ) := by unfold finiteMyopicRule; rfl

private lemma finiteMyopicRule_le_iff {Z : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {n N m : ℕ} (hnN : n ≤ N) (hmN : m ≤ N) {ω : Ω} :
    finiteMyopicRule Z ℱ μ n N ω ≤ (m : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc n m, k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω := by
  rw [finiteMyopicRule_def, ite_eq_left hnN]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hgt : ((m + 1 : ℕ) : WithTop ℕ) ≤
        ⨅ (k : ℕ) (_ : n ≤ k ∧ k ≤ N ∧ (k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω)),
          ((k : ℕ) : WithTop ℕ) := by
      refine le_iInf₂ fun k hk ↦ Nat.cast_le.mpr ?_
      by_contra hle
      have hkm : k ≤ m := by omega
      rcases hk.2.2 with hEq | hle'
      · exact (hno k (Finset.mem_Icc.mpr ⟨hk.1, hkm⟩)).1 hEq
      · exact not_le_of_gt (hno k (Finset.mem_Icc.mpr ⟨hk.1, hkm⟩)).2 hle'
    have hcontra : m + 1 ≤ m := Nat.cast_le.mp (hgt.trans h)
    omega
  · rintro ⟨k, hk, hc⟩
    rcases Finset.mem_Icc.mp hk with ⟨hnk, hkm⟩
    exact (iInf₂_le k ⟨hnk, hkm.trans hmN, hc⟩).trans (Nat.cast_le.mpr hkm)

/-- Finite-Horizon Monotone Optimality: in any finite-horizon
monotone stopping rule problem on `[n, N]` for an adapted integrable reward process `Z`, the
myopic (one-step lookahead) stopping rule `finiteMyopicRule Z ℱ μ n N` is admissible on `[n, N]`
and maximizes expected stopped reward over all admissible stopping times on `[n, N]`. -/
theorem thm_monotone_finite {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} {n N : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ)
    (hmono : ∀ k, n ≤ k → k < N →
      ∀ᵐ ω ∂μ, μ[Z (k + 1) | ℱ k] ω ≤ Z k ω →
        (k + 1 = N ∨ μ[Z (k + 2) | ℱ (k + 1)] ω ≤ Z (k + 1) ω)) :
    let τM := finiteMyopicRule Z ℱ μ n N
    IsAdmissibleStoppingTime ℱ n N τM ∧
      ∀ τ : Ω → WithTop ℕ, IsAdmissibleStoppingTime ℱ n N τ →
        ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, stoppedValue Z τM ω ∂μ := by
  classical
  intro τM
  have hτM_bounds : ∀ ω, (n : WithTop ℕ) ≤ τM ω ∧ τM ω ≤ (N : WithTop ℕ) := fun ω ↦ by
    dsimp only [τM]; rw [finiteMyopicRule_def, ite_eq_left hnN]
    exact ⟨le_iInf₂ fun k hk ↦ Nat.cast_le.mpr hk.1,
      iInf₂_le N ⟨hnN, le_rfl, Or.inl rfl⟩⟩
  have hτM_adm : IsAdmissibleStoppingTime ℱ n N τM := ⟨fun m ↦ by
    change MeasurableSet[ℱ m] {ω : Ω | τM ω ≤ (m : WithTop ℕ)}
    by_cases hNm : N ≤ m
    · rw [show {ω : Ω | τM ω ≤ (m : WithTop ℕ)} = Set.univ from Set.eq_univ_of_forall fun ω ↦
        (hτM_bounds ω).2.trans (WithTop.coe_le_coe.mpr hNm)]; exact MeasurableSet.univ
    · have hmN : m < N := Nat.lt_of_not_le hNm
      rw [show {ω : Ω | τM ω ≤ (m : WithTop ℕ)} =
          ⋃ k ∈ Finset.Icc n m, {ω : Ω | μ[Z (k + 1) | ℱ k] ω ≤ Z k ω} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, τM,
          finiteMyopicRule_le_iff hnN hmN.le]
        exact ⟨fun ⟨k, hk, hc⟩ ↦ ⟨k, hk,
          hc.resolve_left ((Finset.mem_Icc.mp hk).2.trans_lt hmN).ne⟩,
          fun ⟨k, hk, hle⟩ ↦ ⟨k, hk, Or.inr hle⟩⟩]
      exact Finset.measurableSet_biUnion _ fun k hk ↦ ℱ.mono (Finset.mem_Icc.mp hk).2 _
        (measurableSet_le stronglyMeasurable_condExp.measurable
          (hZ_meas k ((Finset.mem_Icc.mp hk).2.trans hmN.le)).measurable),
    fun ω ↦ (hτM_bounds ω).1, fun ω ↦ (hτM_bounds ω).2⟩
  refine ⟨hτM_adm, fun τ hτ ↦ ?_⟩
  let A : ℕ → Set Ω := fun k ↦ {ω | k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω}
  have hfwd : ∀ d k, n ≤ k → k ≤ N → N - k = d →
      ∀ᵐ ω ∂μ, ω ∈ A k → snellEnvelope Z ℱ μ N k ω = Z k ω := by
    intro d; induction d with
    | zero => intro k _ _ hsub; rw [show k = N by omega]
              exact ae_of_all μ fun ω _ ↦ snellEnvelope_self Z ℱ μ N ω
    | succ d ih =>
      intro k hnk hkN hsub; have hlt : k < N := by omega
      have hAk_meas : MeasurableSet[ℱ k] (A k) := by
        rw [show A k = {ω | μ[Z (k + 1) | ℱ k] ω ≤ Z k ω} by ext ω; simp [A, show k ≠ N by omega]]
        exact measurableSet_le stronglyMeasurable_condExp.measurable (hZ_meas k hkN).measurable
      have hind_ae : (A k).indicator (snellEnvelope Z ℱ μ N (k + 1)) =ᵐ[μ]
          (A k).indicator (Z (k + 1)) := by
        filter_upwards [ih (k + 1) (by omega) (by omega) (by omega), hmono k hnk hlt] with ω h1 h2
        by_cases hm : ω ∈ A k
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
          exact h1 (h2 (hm.resolve_left (by omega)))
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
      filter_upwards [(condExp_indicator (m := ℱ k) (integrable_snellEnvelope hZ_int (by omega))
        hAk_meas).symm.trans ((condExp_congr_ae hind_ae).trans
          (condExp_indicator (m := ℱ k) (hZ_int (k + 1) (by omega)) hAk_meas))] with ω hω hm
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm] at hω
      rw [snellEnvelope_of_lt Z ℱ μ hlt ω, hω, max_eq_left (hm.resolve_left (by omega))]
  have hiff_ae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc n N,
      (k = N ∨ μ[Z (k + 1) | ℱ k] ω ≤ Z k ω) ↔ snellEnvelope Z ℱ μ N k ω ≤ Z k ω := by
    refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hnk, hkN⟩
    by_cases heq : k = N
    · subst heq; exact ae_of_all μ fun ω ↦ by simp [snellEnvelope_self]
    · have hlt : k < N := lt_of_le_of_ne hkN heq
      have hce_le : μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] μ[snellEnvelope Z ℱ μ N (k + 1) | ℱ k] :=
        condExp_mono (hZ_int (k + 1) (by omega)) (integrable_snellEnvelope hZ_int (by omega))
          (ae_of_all μ fun ω ↦ le_snellEnvelope Z ℱ μ N (k + 1) ω)
      filter_upwards [hfwd (N - k) k hnk hkN rfl, hce_le] with ω hω1 hω2
      exact ⟨fun hA ↦ (hω1 hA).le, fun hsnell ↦ Or.inr (hω2.trans
        (max_le_iff.mp (snellEnvelope_of_lt Z ℱ μ hlt ω ▸ hsnell)).2)⟩
  let τStar := firstOptimalStoppingTime Z ℱ μ N n
  have hτStar_adm := isAdmissibleStoppingTime_firstOptimalStoppingTime (μ := μ) hnN hZ_meas
  have hτ_ae_eq : τM =ᵐ[μ] τStar := by
    filter_upwards [hiff_ae] with ω hω
    lift τM ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτM_adm.2.2 ω) with a ha
    lift τStar ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτStar_adm.2.2 ω) with b hb
    have haN : a ≤ N := WithTop.coe_le_coe.mp (ha ▸ hτM_adm.2.2 ω)
    have hbN : b ≤ N := WithTop.coe_le_coe.mp (hb ▸ hτStar_adm.2.2 ω)
    have hab : a ≤ b := WithTop.coe_le_coe.mp (ha ▸ (finiteMyopicRule_le_iff hnN hbN).mpr (by
      obtain ⟨k, hk, hs⟩ := (firstOptimalStoppingTime_le_iff hnN hbN).mp
        (show τStar ω ≤ (b : WithTop ℕ) from hb.symm.le)
      exact ⟨k, hk, (hω k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hbN⟩)).mpr hs⟩))
    have hba : b ≤ a :=
      WithTop.coe_le_coe.mp (hb ▸ (firstOptimalStoppingTime_le_iff hnN haN).mpr (by
      obtain ⟨k, hk, hc⟩ := (finiteMyopicRule_le_iff hnN haN).mp
        (show τM ω ≤ (a : WithTop ℕ) from ha.symm.le)
      exact ⟨k, hk, (hω k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans haN⟩)).mp hc⟩))
    exact congrArg _ (le_antisymm hab hba)
  exact (integral_stoppedValue_le_firstOptimalStoppingTime hnN hτ hZ_meas hZ_int).trans_eq
    (integral_congr_ae (hτ_ae_eq.symm.mono fun ω hω ↦ by
      simp only [stoppedValue]; dsimp only [τStar] at hω; rw [hω]))

end GeneralFiniteHorizon

/-- Bernoulli specialization of finite-horizon monotone optimality:
over horizon `N ≥ 1`, for nonnegative rewards `f` and monotone `N`-horizon continuation payoff
`g^(N) = continuationPayoff p (truncatedReward f N)`, the truncated myopic stopping rule
`fun ω ↦ min (myopicRule X f g^(N) ω) (N : WithTop ℕ)` is admissible on `[1, N]` and maximizes
expected stopped reward `∫ ω, stoppedBernoulliReward Y τ ω ∂μ` over all admissible stopping
times `τ` on `[1, N]`. -/
theorem thm_monotone_finite_bernoulli {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} (fInf : ℝ) (hX : IsBernoulliTrials μ p X)
    (hf : ∀ k ≥ 1, 0 ≤ f k) {N : ℕ} (hN : 1 ≤ N)
    (hmono : IsMonotoneBernoulliProblem (truncatedReward f N)
      (continuationPayoff p (truncatedReward f N))) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f fInf
    let gN := continuationPayoff p (truncatedReward f N)
    let τN : Ω → WithTop ℕ := fun ω ↦ min (myopicRule X f gN ω) (N : WithTop ℕ)
    IsAdmissibleStoppingTime ℱ 1 N τN ∧
      ∀ τ : Ω → WithTop ℕ, IsAdmissibleStoppingTime ℱ 1 N τ →
        ∫ ω, stoppedBernoulliReward Y τ ω ∂μ ≤ ∫ ω, stoppedBernoulliReward Y τN ω ∂μ := by
  intro ℱ Y gN τN
  have hτN_adm : IsAdmissibleStoppingTime ℱ 1 N τN := by
    refine ⟨(isStoppingTime_myopicRule (fun _ hk ↦ hX.measurable hk) f gN).min_const N,
      fun ω ↦ ?_, fun _ ↦ min_le_right _ _⟩
    exact le_min (one_le_myopicRule X f gN ω) (WithTop.coe_le_coe.mpr hN)
  refine ⟨hτN_adm, fun τ hτ ↦ ?_⟩
  let Z : ℕ → Ω → ℝ := fun k ω ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω
  have hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k) :=
    fun k _ ↦ stronglyAdapted_bernoulliReward (fun _ hk ↦ hX.measurable hk) f fInf k
  have hZ_int : ∀ k ≤ N, Integrable (Z k) μ :=
    fun k _ ↦ integrable_bernoulliReward_nat hX f fInf k
  let τStar := firstOptimalStoppingTime Z ℱ μ N 1
  have hτStar_adm := isAdmissibleStoppingTime_firstOptimalStoppingTime (μ := μ) hN hZ_meas
  have h_all_ae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 N,
      snellEnvelope Z ℱ μ N k ω = max (Z k ω) (finiteSnellValue p f N k) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
      snellEnvelope_bernoulliReward_ae_eq hX hf fInf N k (Finset.mem_Icc.mp hk).2
  have hae_le : stoppedValue Z τStar ≤ᵐ[μ] stoppedValue Z τN := by
    filter_upwards [h_all_ae] with ω hω
    lift τStar ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτStar_adm.2.2 ω) with a ha
    lift τN ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτN_adm.2.2 ω) with b hb
    have ha1 : 1 ≤ a := WithTop.coe_le_coe.mp (ha ▸ hτStar_adm.2.1 ω)
    have haN : a ≤ N := WithTop.coe_le_coe.mp (ha ▸ hτStar_adm.2.2 ω)
    have hb1 : 1 ≤ b := WithTop.coe_le_coe.mp (hb ▸ hτN_adm.2.1 ω)
    have hbN : b ≤ N := WithTop.coe_le_coe.mp (hb ▸ hτN_adm.2.2 ω)
    have hstop_eq : ∀ (σ : Ω → WithTop ℕ) (m : ℕ),
        σ ω = (m : WithTop ℕ) → stoppedValue Z σ ω = Z m ω := by
      intro σ m hm
      simp only [stoppedValue, hm]
      rfl
    rw [hstop_eq τStar a ha.symm, hstop_eq τN b hb.symm]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h_snell_le : snellEnvelope Z ℱ μ N a ω ≤ Z a ω := by
        have hmem := (firstOptimalStoppingTime_le_iff hN haN).mp
          (show firstOptimalStoppingTime Z ℱ μ N 1 ω ≤ (a : WithTop ℕ) from ha.symm.le)
        rcases hmem with ⟨k, hk, hle⟩
        rw [Finset.mem_Icc] at hk
        have hka : k = a := by
          by_contra! hne
          have hlt_k : (k : WithTop ℕ) < firstOptimalStoppingTime Z ℱ μ N 1 ω := by
            dsimp only [τStar] at ha
            rw [← ha]
            exact Nat.cast_lt.mpr (by omega)
          have hstrict := (lt_firstOptimalStoppingTime_iff hN (hk.2.trans haN)).mp hlt_k k
            (Finset.mem_Icc.mpr ⟨hk.1, le_rfl⟩)
          exact not_lt_of_ge hle hstrict
        rwa [hka] at hle
      rw [hω a (Finset.mem_Icc.mpr ⟨ha1, haN⟩)] at h_snell_le
      have hv_le : finiteSnellValue p f N a ≤ Z a ω := (max_le_iff.mp h_snell_le).2
      have hnot_stop : ¬ (X a ω = 1 ∧ gN a ≤ f a) := by
        rintro ⟨hXa, hga⟩
        have hlt_myopic : (a : WithTop ℕ) < myopicRule X f gN ω := by
          have hlt_min : (a : WithTop ℕ) < τN ω := hb ▸ Nat.cast_lt.mpr hab
          exact lt_of_lt_of_le hlt_min (min_le_left _ _)
        exact not_lt_of_ge ((myopicRule_le_coe_iff X f gN ω a).mpr
          ⟨a, Finset.mem_Icc.mpr ⟨ha1, le_rfl⟩, hXa, hga⟩) hlt_myopic
      have hXa0 : X a ω = 0 := by
        rcases hX.zero_or_one ha1 ω with h0 | h1
        · exact h0
        · exfalso
          refine hnot_stop ⟨h1, ?_⟩
          have hZa_eq : Z a ω = f a := by
            dsimp only [Z]
            rw [bernoulliReward_coe_of_pos X f fInf ha1 ω, h1, one_mul]
          exact (continuationPayoff_truncated_le_finiteSnellValue
            (fun k hk ↦ hX.prob_mem_Icc hk) N a haN).trans (hZa_eq ▸ hv_le)
      have hZa0 : Z a ω = 0 := by
        dsimp only [Z]
        rw [bernoulliReward_coe_of_pos X f fInf ha1 ω, hXa0, zero_mul]
      have hZb_nn : 0 ≤ Z b ω := by
        simp only [Z, bernoulliReward_coe_of_pos X f fInf hb1 ω]
        exact mul_nonneg (hX.nonneg hb1 ω) (hf b hb1)
      linarith
    · exact le_rfl
    · exfalso
      have hb_lt_N : b < N := lt_of_lt_of_le hba haN
      have hmyopic_le : myopicRule X f gN ω ≤ (b : WithTop ℕ) := by
        have hmin_eq : min (myopicRule X f gN ω) (N : WithTop ℕ) = (b : WithTop ℕ) := hb.symm
        rcases min_cases (myopicRule X f gN ω) (N : WithTop ℕ) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (h1 ▸ hmin_eq).le
        · exfalso
          have hN_eq : (N : WithTop ℕ) = (b : WithTop ℕ) := h2 ▸ hmin_eq
          exact absurd (Nat.cast_injective hN_eq) (by omega)
      obtain ⟨k, hk, hXk, hgk⟩ := (myopicRule_le_coe_iff X f gN ω b).mp hmyopic_le
      rw [Finset.mem_Icc] at hk
      have h_snell_le_k : snellEnvelope Z ℱ μ N k ω ≤ Z k ω := by
        rw [hω k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans hbN⟩)]
        have hv_eq := finiteSnellValue_eq_continuationPayoff_of_le
          (fun k hk ↦ hX.prob_mem_Icc hk) hmono k hk.1 (hk.2.trans hbN) hgk
        have hZk : Z k ω = f k := by
          dsimp only [Z]
          rw [bernoulliReward_coe_of_pos X f fInf hk.1 ω, hXk, one_mul]
        rw [hv_eq, hZk]
        exact max_le le_rfl hgk
      have hlt_star : (k : WithTop ℕ) < firstOptimalStoppingTime Z ℱ μ N 1 ω := by
        dsimp only [τStar] at ha
        rw [← ha]
        exact Nat.cast_lt.mpr (by omega)
      have hstrict := (lt_firstOptimalStoppingTime_iff hN (hk.2.trans hbN)).mp hlt_star k
        (Finset.mem_Icc.mpr ⟨hk.1, le_rfl⟩)
      exact not_lt_of_ge h_snell_le_k hstrict
  have h_eq_stopped : ∀ σ : Ω → WithTop ℕ, IsAdmissibleStoppingTime ℱ 1 N σ →
      stoppedBernoulliReward (bernoulliReward X f fInf) σ = stoppedValue Z σ := by
    intro σ hσ
    ext ω
    exact stoppedBernoulliReward_eq_stoppedValue (bernoulliReward X f fInf)
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hσ.2.2 ω))
  dsimp only [Y]
  rw [h_eq_stopped τ hτ, h_eq_stopped τN hτN_adm]
  exact (integral_stoppedValue_le_firstOptimalStoppingTime hN hτ hZ_meas hZ_int).trans
    (integral_mono_ae (integrable_stoppedValue_firstOptimalStoppingTime hN hZ_meas hZ_int)
      (integrable_stoppedValue_of_isAdmissibleStoppingTime hτN_adm hZ_int) hae_le)

end FiniteHorizon

/-! ### Section 3.3: Uniform integrability and infinite-horizon convergence -/

section Convergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Admissibility for infinite-horizon stopping rules starting at trial `1`. -/
def IsInfiniteAdmissibleStoppingTime (ℱ : Filtration ℕ m0) (τ : Ω → WithTop ℕ) : Prop :=
  IsStoppingTime ℱ τ ∧ ∀ ω, (1 : WithTop ℕ) ≤ τ ω

/-- Definitional unfolding of `IsInfiniteAdmissibleStoppingTime`. -/
theorem isInfiniteAdmissibleStoppingTime_def (ℱ : Filtration ℕ m0) (τ : Ω → WithTop ℕ) :
    IsInfiniteAdmissibleStoppingTime ℱ τ = (IsStoppingTime ℱ τ ∧ ∀ ω, (1 : WithTop ℕ) ≤ τ ω) := by
  unfold IsInfiniteAdmissibleStoppingTime; rfl

/-- Equivalence characterizing `IsInfiniteAdmissibleStoppingTime`. -/
@[simp]
theorem isInfiniteAdmissibleStoppingTime_iff {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ} :
    IsInfiniteAdmissibleStoppingTime ℱ τ ↔ IsStoppingTime ℱ τ ∧ ∀ ω, (1 : WithTop ℕ) ≤ τ ω := by
  unfold IsInfiniteAdmissibleStoppingTime; exact Iff.rfl

/-- Optimal expected reward `V^* = sup_{τ ∈ 𝒯} 𝔼[Y_τ]` over all infinite-horizon stopping rules
starting from trial `1`. -/
noncomputable def optimalStoppingValue (Y : WithTop ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) : ℝ :=
  sSup ((fun τ ↦ ∫ ω,
    stoppedBernoulliReward Y τ ω ∂μ) '' {τ | IsInfiniteAdmissibleStoppingTime ℱ τ})

/-- Finite-horizon optimal expected reward `V_n^*` over admissible stopping times on `[1, n]`. -/
noncomputable def finiteOptimalStoppingValue (Y : WithTop ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0)
    (μ : Measure Ω) (n : ℕ) : ℝ :=
  sSup ((fun τ ↦ ∫ ω, stoppedBernoulliReward Y τ ω ∂μ) '' {τ | IsAdmissibleStoppingTime ℱ 1 n τ})

/-- Future excess process: `T_k(ω) = ⨆ j : ℕ, (Y_{k + j}(ω) - Y_k(ω))`. -/
noncomputable def bernoulliFutureExcess (Y : WithTop ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ⨆ j : ℕ, (Y ((k + j : ℕ) : WithTop ℕ) ω - Y (k : WithTop ℕ) ω)

/-- Definitional unfolding of `bernoulliFutureExcess`. -/
theorem bernoulliFutureExcess_def (Y : WithTop ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    bernoulliFutureExcess Y k ω =
      ⨆ j : ℕ, (Y ((k + j : ℕ) : WithTop ℕ) ω - Y (k : WithTop ℕ) ω) := by
  unfold bernoulliFutureExcess; rfl

private lemma bddAbove_bernoulliReward_range {X : ℕ → Ω → ℝ} {f : ℕ → ℝ} {fInf : ℝ}
    {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M) (ω : Ω) (hX_bdd : ∀ k ≥ 1, |X k ω| ≤ 1) :
    BddAbove (Set.range fun n : WithTop ℕ ↦ |bernoulliReward X f fInf n ω|) :=
  ⟨max M |fInf|, by
    rintro _ ⟨n, rfl⟩; dsimp only; cases n with
    | top => rw [bernoulliReward_top]; exact le_max_right M |fInf|
    | coe m =>
      change |bernoulliReward X f fInf ((m : ℕ) : WithTop ℕ) ω| ≤ max M |fInf|
      cases m with
      | zero => rw [bernoulliReward_coe]; simp [le_trans (abs_nonneg _) (hf 1 le_rfl)]
      | succ k =>
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        rw [bernoulliReward_coe_of_pos X f fInf hk1 ω, abs_mul]
        exact ((mul_le_mul (hX_bdd (k + 1) hk1) (hf (k + 1) hk1) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul M)).trans (le_max_left M |fInf|)⟩

private lemma bernoulliFutureExcess_nonneg_and_le {X : ℕ → Ω → ℝ} {f : ℕ → ℝ} {fInf : ℝ}
    {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M) (hX_bdd : ∀ k ≥ 1, ∀ ω, |X k ω| ≤ 1) (k : ℕ) (ω : Ω) :
    0 ≤ bernoulliFutureExcess (bernoulliReward X f fInf) k ω ∧
      bernoulliFutureExcess (bernoulliReward X f fInf) k ω ≤
        2 * ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω| := by
  let Y := bernoulliReward X f fInf
  have hY_bdd := bddAbove_bernoulliReward_range (fInf := fInf) hf ω (fun j hj ↦ hX_bdd j hj ω)
  have hterm : ∀ j : ℕ, Y ((k + j : ℕ) : WithTop ℕ) ω - Y (k : WithTop ℕ) ω ≤
      2 * ⨆ n : WithTop ℕ, |Y n ω| := fun j ↦ by
    linarith [(le_abs_self _).trans (le_ciSup hY_bdd ((k + j : ℕ) : WithTop ℕ)),
      (neg_le_abs _).trans (le_ciSup hY_bdd (k : WithTop ℕ))]
  have hdiff_bdd :
      BddAbove (Set.range fun j : ℕ ↦ Y ((k + j : ℕ) : WithTop ℕ) ω - Y (k : WithTop ℕ) ω) :=
    ⟨2 * ⨆ n : WithTop ℕ, |Y n ω|, by rintro _ ⟨j, rfl⟩; exact hterm j⟩
  exact ⟨by
      rw [bernoulliFutureExcess_def]
      have h0 := le_ciSup hdiff_bdd 0; rwa [add_zero, sub_self] at h0,
    by rw [bernoulliFutureExcess_def]; exact ciSup_le hterm⟩

private lemma uniformIntegrable_bernoulliFutureExcess_of_integrable
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {fInf M : ℝ}
    (hX : IsBernoulliTrials μ p X) (hf : ∀ k ≥ 1, |f k| ≤ M)
    (hS_int : Integrable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω|) μ) :
    UniformIntegrable (fun k : ℕ ↦ bernoulliFutureExcess (bernoulliReward X f fInf) k) 1 μ ∧
      ∀ k : ℕ, ∀ a > 0,
        μ.real {ω | a < |bernoulliFutureExcess (bernoulliReward X f fInf) k ω|} ≤
          (2 * ∫ ω, ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω| ∂μ) / a := by
  let Y := bernoulliReward X f fInf
  have hT_meas : ∀ k : ℕ, Measurable (bernoulliFutureExcess Y k) := fun k ↦ by
    rw [show bernoulliFutureExcess Y k =
      fun ω ↦ ⨆ j : ℕ, (Y ((k + j : ℕ) : WithTop ℕ) ω - Y (k : WithTop ℕ) ω) from
      funext fun ω ↦ bernoulliFutureExcess_def Y k ω]
    exact Measurable.iSup fun j ↦
      ((stronglyAdapted_bernoulliReward (fun _ hk ↦ hX.measurable hk) f fInf
        (k + j)).measurable.mono ((bernoulliFiltration X _).le _) le_rfl).sub
      ((stronglyAdapted_bernoulliReward (fun _ hk ↦ hX.measurable hk) f fInf k).measurable.mono
        ((bernoulliFiltration X _).le _) le_rfl)
  have hT_bound : ∀ k : ℕ, ∀ ω, |bernoulliFutureExcess Y k ω| ≤ 2 * ⨆ n : WithTop ℕ, |Y n ω| :=
    fun k ω ↦ by
      obtain ⟨h0, hle⟩ := bernoulliFutureExcess_nonneg_and_le (fInf := fInf) hf
        (fun j hj ω' ↦ hX.abs_le_one hj ω') k ω
      rwa [abs_of_nonneg h0]
  have h2S_int : Integrable (fun ω ↦ 2 * ⨆ n : WithTop ℕ, |Y n ω|) μ := hS_int.const_mul 2
  have hUI_const : UniformIntegrable (fun _ : ℕ ↦ fun ω ↦ 2 * ⨆ n : WithTop ℕ, |Y n ω|) 1 μ :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr h2S_int)
  refine ⟨⟨hUI_const.unifIntegrable.ae_mono (fun k ↦ (hT_meas k).aestronglyMeasurable)
      (fun k ↦ ae_of_all μ fun ω ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hT_bound k ω).trans (le_abs_self _))),
      lt_of_le_of_lt (iSup_le fun k ↦ (eLpNorm_mono_ae ((hT_meas k).aestronglyMeasurable)
        (ae_of_all μ fun ω ↦ by
          simp only [Real.norm_eq_abs]; exact (hT_bound k ω).trans (le_abs_self _))).trans
        (le_iSup (fun _ : ℕ ↦ eLpNorm (fun ω ↦ 2 * ⨆ n : WithTop ℕ, |Y n ω|) 1 μ) k))
        hUI_const.iSup_eLpNorm_lt⟩, fun k a ha ↦ ?_⟩
  have hTk_int : Integrable (fun ω ↦ |bernoulliFutureExcess Y k ω|) μ :=
    h2S_int.mono' (hT_meas k).norm.aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hT_bound k ω)
  have hmeas_le : μ.real {ω | a < |bernoulliFutureExcess Y k ω|} ≤
      μ.real {ω | a ≤ |bernoulliFutureExcess Y k ω|} :=
    measureReal_mono (fun _ (h : a < _) ↦ le_of_lt h) (measure_ne_top μ _)
  rw [le_div_iff₀ ha, mul_comm]
  exact (mul_le_mul_of_nonneg_left hmeas_le ha.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ abs_nonneg _) hTk_int a).trans
      (by rw [← integral_const_mul]; exact integral_mono hTk_int h2S_int (hT_bound k)))

/-- Uniform integrability of `T_k = sup_{j ≥ k} (Y_j - Y_k)` (`k ≥ 0`). -/
theorem lem_uniformT {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {fInf : ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (hfInf : 0 ≤ fInf)
    (hsum : Summable (fun k : ℕ ↦ p (k + 1)) ∨ Summable (fun k : ℕ ↦ |f (k + 1)|)) :
    UniformIntegrable (fun k : ℕ ↦ bernoulliFutureExcess (bernoulliReward X f fInf) k) 1 μ ∧
      ∀ k : ℕ, ∀ a > 0,
        μ.real {ω | a < |bernoulliFutureExcess (bernoulliReward X f fInf) k ω|} ≤
          (2 * ∫ ω, ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω| ∂μ) / a := by
  obtain ⟨M, hf⟩ := hf_bdd
  exact uniformIntegrable_bernoulliFutureExcess_of_integrable hX hf
    (thm_existence hX ⟨M, hf⟩ hfInf (hsum.elim (fun h ↦ Or.inr (Or.inl h)) Or.inl)).1

/-- Vanishing integral lemma (`\label{lem.vanish}`, Lemma 1 in Chapter 5 of Ferguson):
if `T` is uniformly integrable and `μ.real (A n) → 0`, then `∫ ω in A n, |T n ω| ∂μ → 0`. -/
theorem lem_vanish {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} (hT : UniformIntegrable T 1 μ)
    {A : ℕ → Set Ω} (hA : Tendsto (fun n ↦ μ.real (A n)) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω in A n, |T n ω| ∂μ) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := (unifIntegrable_iff.mp hT.unifIntegrable) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA δ'.toReal
    (ENNReal.toReal_pos (lt_min hδpos zero_lt_one).ne' hδ'top)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hAn_real : μ.real (A n) < δ'.toReal := by
    have hdist := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
  have hAn_le : μ (A n) ≤ δ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]
    exact (ENNReal.ofReal_le_ofReal hAn_real.le).trans
      ((ENNReal.ofReal_toReal hδ'top).le.trans (min_le_left δ 1))
  have hint_on : IntegrableOn (T n) (A n) μ :=
    (memLp_one_iff_integrable.mp (hT.memLp n)).integrableOn
  have heq_int : ∫ ω in A n, |T n ω| ∂μ = (eLpNorm (T n) 1 (μ.restrict (A n))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hint_on,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] <;>
      [rfl; exact hint_on.aestronglyMeasurable]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), heq_int]
  linarith [(ENNReal.toReal_mono ENNReal.ofReal_ne_top (hδ n (A n) hAn_le)).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)]

private lemma integrable_stoppedBernoulliReward_of_iSup {μ : Measure Ω}
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {fInf : ℝ} (hX : IsBernoulliTrials μ p X)
    (hS_int : Integrable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω|) μ)
    {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M) {τ : Ω → WithTop ℕ} (hτ_meas : Measurable τ) :
    Integrable (stoppedBernoulliReward (bernoulliReward X f fInf) τ) μ := by
  let Y := bernoulliReward X f fInf
  have hY_meas : Measurable (fun q : WithTop ℕ × Ω ↦ Y q.1 q.2) :=
    measurable_from_prod_countable_right fun n ↦ by
      cases n with
      | top => simp only [Y, bernoulliReward_top]; exact measurable_const
      | coe m =>
        change Measurable fun y ↦ Y ((m : ℕ) : WithTop ℕ) y
        simp only [Y, bernoulliReward_coe]; split_ifs
        · exact measurable_const
        · exact (hX.measurable (by omega)).mul_const _
  have hstop_meas : Measurable (stoppedBernoulliReward Y τ) := by
    rw [show stoppedBernoulliReward Y τ = (fun q : WithTop ℕ × Ω ↦ Y q.1 q.2) ∘ (fun ω ↦ (τ ω, ω))
      from funext fun ω ↦ stoppedBernoulliReward_apply Y τ ω]
    exact hY_meas.comp (hτ_meas.prodMk measurable_id)
  refine hS_int.mono' hstop_meas.aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, stoppedBernoulliReward_apply]
  exact le_ciSup
    (bddAbove_bernoulliReward_range (fInf := fInf) hf ω (fun j hj ↦ hX.abs_le_one hj ω)) (τ ω)

private lemma measurable_of_isStoppingTime {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) : Measurable τ :=
  measurable_to_countable' fun x ↦ by
    cases x with
    | top =>
      rw [show τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : WithTop ℕ)})ᶜ by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        cases τ ω with
        | top => simp
        | coe n => exact iff_of_false WithTop.coe_ne_top (not_forall.mpr ⟨n, not_not.mpr le_rfl⟩)]
      exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ n)).compl
    | coe n =>
      change MeasurableSet (τ ⁻¹' {((n : ℕ) : WithTop ℕ)})
      cases n with
      | zero =>
        rw [show τ ⁻¹' {((0 : ℕ) : WithTop ℕ)} = {ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} by
          ext ω; simp [nonpos_iff_eq_zero]]; exact ℱ.le 0 _ (hτ 0)
      | succ k =>
        rw [show τ ⁻¹' {(Nat.cast (k + 1) : WithTop ℕ)} =
            {ω | τ ω ≤ (Nat.cast (k + 1) : WithTop ℕ)} \ {ω | τ ω ≤ (Nat.cast k : WithTop ℕ)} by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
            Set.mem_ofPred_eq]
          cases τ ω with
          | top => exact iff_of_false (WithTop.top_ne_natCast (k + 1)) (by simp)
          | coe m =>
            change (Nat.cast m : WithTop ℕ) = (Nat.cast (k + 1) : WithTop ℕ) ↔
              (Nat.cast m : WithTop ℕ) ≤ (Nat.cast (k + 1) : WithTop ℕ) ∧
              ¬ (Nat.cast m : WithTop ℕ) ≤ (Nat.cast k : WithTop ℕ)
            simp only [Nat.cast_inj, Nat.cast_le]; omega]
        exact (ℱ.le (k + 1) _ (hτ (k + 1))).diff (ℱ.le k _ (hτ k))

private lemma bddAbove_stoppedBernoulliReward_set {μ : Measure Ω}
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {fInf M : ℝ} (hX : IsBernoulliTrials μ p X)
    (hf : ∀ k ≥ 1, |f k| ≤ M)
    (hS_int : Integrable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω|) μ)
    {S : Set (Ω → WithTop ℕ)}
    (hS_st : ∀ σ ∈ S, IsStoppingTime (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)) σ) :
    BddAbove ((fun σ ↦ ∫ ω, stoppedBernoulliReward (bernoulliReward X f fInf) σ ω ∂μ) '' S) :=
  ⟨∫ ω, ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω| ∂μ, by
    rintro _ ⟨σ, hσ, rfl⟩
    refine integral_mono (integrable_stoppedBernoulliReward_of_iSup hX hS_int hf
      (measurable_of_isStoppingTime (hS_st σ hσ))) hS_int fun ω ↦ ?_
    rw [stoppedBernoulliReward_apply]
    exact (le_abs_self _).trans (le_ciSup
      (bddAbove_bernoulliReward_range (fInf := fInf) hf ω (fun j hj ↦ hX.abs_le_one hj ω)) (σ ω))⟩

private lemma thm_convergence_of_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {M : ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf : ∀ k ≥ 1, |f k| ≤ M)
    (hS_int : Integrable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f 0 n ω|) μ) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    Tendsto (finiteOptimalStoppingValue Y ℱ μ) Filter.atTop (𝓝 (optimalStoppingValue Y ℱ μ)) := by
  intro ℱ Y
  have hUI := (uniformIntegrable_bernoulliFutureExcess_of_integrable hX hf hS_int).1
  have h_inf_bdd := bddAbove_stoppedBernoulliReward_set hX hf hS_int
    (S := {τ | IsInfiniteAdmissibleStoppingTime ℱ τ})
    fun _ hτ ↦ (isInfiniteAdmissibleStoppingTime_iff.mp hτ).1
  have h_fin_le_inf : ∀ n ≥ 1, finiteOptimalStoppingValue Y ℱ μ n ≤ optimalStoppingValue Y ℱ μ :=
    fun n hn ↦ csSup_le_csSup h_inf_bdd
      ⟨_, ⟨fun _ ↦ (1 : WithTop ℕ), ⟨isStoppingTime_const ℱ 1, fun _ ↦ le_rfl,
        fun _ ↦ WithTop.coe_le_coe.mpr hn⟩, rfl⟩⟩
      (by rintro _ ⟨τ, hτ, rfl⟩; exact ⟨τ, isInfiniteAdmissibleStoppingTime_iff.mpr ⟨hτ.1, hτ.2.1⟩,
        rfl⟩)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hτ_near⟩ := exists_lt_of_lt_csSup
    (⟨_, ⟨fun _ ↦ (1 : WithTop ℕ),
      isInfiniteAdmissibleStoppingTime_iff.mpr ⟨isStoppingTime_const ℱ 1, fun _ ↦ le_rfl⟩, rfl⟩⟩ :
      ((fun τ ↦ ∫ ω, stoppedBernoulliReward Y τ ω ∂μ) ''
        {τ | IsInfiniteAdmissibleStoppingTime ℱ τ}).Nonempty)
    (sub_lt_self (optimalStoppingValue Y ℱ μ) (half_pos hε))
  have hτ' := isInfiniteAdmissibleStoppingTime_iff.mp hτ
  let A : ℕ → Set Ω := fun k ↦ {ω | (k : WithTop ℕ) < τ ω ∧ τ ω < ⊤}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    ((measurable_of_isStoppingTime hτ'.1) measurableSet_Ioi).inter
      ((measurable_of_isStoppingTime hτ'.1) measurableSet_Iio)
  have htend_A : Tendsto (fun k : ℕ ↦ μ.real (A k)) Filter.atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet)
      (fun _ _ hij _ ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_lt (WithTop.coe_le_coe.mpr hij) h1, h2⟩)
      ⟨0, measure_ne_top μ (A 0)⟩
    rw [show (⋂ k : ℕ, A k) = ∅ by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, A]
      by_cases htop : τ ω = ⊤
      · exact ⟨0, fun h ↦ absurd h.2 (by simp [htop])⟩
      · lift τ ω to ℕ using htop with m hm
        exact ⟨m, fun h ↦ by have : m < m := WithTop.coe_lt_coe.mp h.1; omega⟩, measure_empty] at ht
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (lem_vanish hUI htend_A) (ε / 2) (half_pos hε)
  refine ⟨max K 1, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := le_trans (le_max_left K 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right K 1) hn
  let τn : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (n : WithTop ℕ)
  have hτn_adm : IsAdmissibleStoppingTime ℱ 1 n τn :=
    ⟨hτ'.1.min_const n, fun ω ↦ le_min (hτ'.2 ω) (WithTop.coe_le_coe.mpr hn1),
      fun _ ↦ min_le_right _ _⟩
  have hτn_le_fin : ∫ ω, stoppedBernoulliReward Y τn ω ∂μ ≤ finiteOptimalStoppingValue Y ℱ μ n :=
    le_csSup (bddAbove_stoppedBernoulliReward_set hX hf hS_int fun _ hσ ↦ hσ.1) ⟨τn, hτn_adm, rfl⟩
  have hpt : ∀ ω, stoppedBernoulliReward Y τ ω - stoppedBernoulliReward Y τn ω ≤
      (A n).indicator (fun ω' ↦ |bernoulliFutureExcess Y n ω'|) ω := fun ω ↦ by
    by_cases hle : τ ω ≤ (n : WithTop ℕ)
    · simp only [stoppedBernoulliReward_apply, min_eq_left hle, sub_self, τn]
      exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω
    · have hgt : (n : WithTop ℕ) < τ ω := not_le.mp hle
      have heq_n : τn ω = (n : WithTop ℕ) := min_eq_right hgt.le
      by_cases htop : τ ω = ⊤
      · simp only [stoppedBernoulliReward_apply, htop, bernoulliReward_top, heq_n, Y]
        have hY_nn : 0 ≤ bernoulliReward X f 0 (n : WithTop ℕ) ω := by
          rw [bernoulliReward_coe_of_pos X f 0 hn1 ω]
          exact mul_nonneg (hX.nonneg hn1 ω) (hf_nn n hn1)
        linarith [Set.indicator_nonneg (s := A n)
          (f := fun ω' ↦ |bernoulliFutureExcess Y n ω'|) (fun _ _ ↦ abs_nonneg _) ω]
      · rw [Set.indicator_of_mem (⟨hgt, lt_top_iff_ne_top.mpr htop⟩ : ω ∈ A n)]
        lift τ ω to ℕ using htop with m hm
        have hm_gt : n < m := WithTop.coe_lt_coe.mp (hm ▸ hgt)
        obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩
        simp only [stoppedBernoulliReward_apply, ← hm, heq_n]
        have hY_bdd := bddAbove_bernoulliReward_range (fInf :=
          0) hf ω (fun r hr ↦ hX.abs_le_one hr ω)
        have hbdd_j : BddAbove (Set.range fun j' : ℕ ↦
            Y ((n + j' : ℕ) : WithTop ℕ) ω - Y (n : WithTop ℕ) ω) :=
          ⟨2 * ⨆ r : WithTop ℕ, |Y r ω|, by
            rintro _ ⟨j', rfl⟩
            linarith [(le_abs_self (Y ((n + j' : ℕ) : WithTop ℕ) ω)).trans
                (le_ciSup hY_bdd ((n + j' : ℕ) : WithTop ℕ)),
              (neg_le_abs (Y (n : WithTop ℕ) ω)).trans (le_ciSup hY_bdd (n : WithTop ℕ))]⟩
        rw [bernoulliFutureExcess_def]; exact (le_ciSup hbdd_j j).trans (le_abs_self _)
  have hint_diff : ∫ ω, stoppedBernoulliReward Y τ ω ∂μ - ∫ ω, stoppedBernoulliReward Y τn ω ∂μ ≤
      ∫ ω in A n, |bernoulliFutureExcess Y n ω| ∂μ := by
    have h1 := integrable_stoppedBernoulliReward_of_iSup hX hS_int hf
      (measurable_of_isStoppingTime hτ'.1)
    have h2 := integrable_stoppedBernoulliReward_of_iSup hX hS_int hf
      (measurable_of_isStoppingTime hτn_adm.1)
    rw [← integral_sub h1 h2, ← integral_indicator (hA_meas n)]
    exact integral_mono (h1.sub h2)
      ((memLp_one_iff_integrable.mp (hUI.memLp n)).norm.indicator (hA_meas n)) hpt
  have hAn_small : ∫ ω in A n, |bernoulliFutureExcess Y n ω| ∂μ < ε / 2 := by
    have hdist := hK n hnK
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (h_fin_le_inf n hn1)), neg_sub]; linarith

/-- Convergence of finite-horizon optimal values: when `f ≥ 0`,
`fInf = 0`, and `∑ p_k < ∞` or `∑ f_k < ∞`, `finiteOptimalStoppingValue Y ℱ μ n →
optimalStoppingValue Y ℱ μ` as `n → ∞`. -/
theorem thm_convergence {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hsum : Summable (fun k : ℕ ↦ p (k + 1)) ∨ Summable (fun k : ℕ ↦ f (k + 1))) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    Tendsto (finiteOptimalStoppingValue Y ℱ μ) Filter.atTop (𝓝 (optimalStoppingValue Y ℱ μ)) := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hsum_abs : Summable (fun k : ℕ ↦ p (k + 1)) ∨ Summable (fun k : ℕ ↦ |f (k + 1)|) :=
    hsum.elim Or.inl
      (fun h ↦ Or.inr (h.congr fun k ↦ (abs_of_nonneg (hf_nn (k + 1) (by omega))).symm))
  exact thm_convergence_of_integrable hX hf_nn hf
    (thm_existence hX ⟨M, hf⟩ le_rfl (hsum_abs.elim (fun h ↦ Or.inr (Or.inl h)) Or.inl)).1

private lemma limsup_integral_le_of_dominated {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {f bound : Ω → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ) (hf_meas : AEStronglyMeasurable f μ)
    (hbound_int : Integrable bound μ) (hF_bound : ∀ n, ∀ᵐ ω ∂μ, |F n ω| ≤ bound ω)
    (hf_bound : ∀ᵐ ω ∂μ, |f ω| ≤ bound ω)
    (hlimsup : ∀ᵐ ω ∂μ, Filter.limsup (fun n : ℕ ↦ F n ω) Filter.atTop ≤ f ω) :
    Filter.limsup (fun n : ℕ ↦ ∫ ω, F n ω ∂μ) Filter.atTop ≤ ∫ ω, f ω ∂μ := by
  let G : ℕ → Ω → ℝ := fun n ω ↦ max (F n ω) (f ω)
  have hG_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ G n ω) Filter.atTop (𝓝 (f ω)) := by
    filter_upwards [hlimsup, ae_all_iff.mpr hF_bound] with ω hω hb
    have h_bdd : IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ F n ω) :=
      ⟨bound ω, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
        (le_abs_self _).trans (hb n))⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hω (lt_add_of_pos_right _ hε)) h_bdd)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
    have hlt := hN n hn; dsimp only [G]
    rcases le_total (F n ω) (f ω) with hle | hge <;>
      [rw [max_eq_right hle]; rw [max_eq_left hge]] <;> linarith
  have hG_bound : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖G n ω‖ ≤ bound ω := fun n ↦ by
    filter_upwards [hF_bound n, hf_bound] with ω h1 h2
    rw [Real.norm_eq_abs]; dsimp only [G]
    rcases le_total (F n ω) (f ω) with hle | hge <;>
      [rwa [max_eq_right hle]; rwa [max_eq_left hge]]
  have htend_G := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hF_meas n).sup hf_meas) hbound_int hG_bound hG_tendsto
  have hint_le : ∀ n : ℕ, ∫ ω, F n ω ∂μ ≤ ∫ ω, G n ω ∂μ := fun n ↦
    integral_mono (hbound_int.mono' (hF_meas n) (hF_bound n))
      (hbound_int.mono' ((hF_meas n).sup hf_meas)
        (by filter_upwards [hG_bound n] with ω h; rwa [Real.norm_eq_abs] at h))
      fun _ ↦ le_max_left _ _
  have h_cobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ ∫ ω, F n ω ∂μ) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨-∫ ω, bound ω ∂μ, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ by
        rw [← integral_neg]
        exact integral_mono_ae hbound_int.neg (hbound_int.mono' (hF_meas n) (hF_bound n))
          (by filter_upwards [hF_bound n] with ω h; linarith [neg_abs_le (F n ω)]))⟩
  by_contra! hgt
  obtain ⟨c, hc1, hc2⟩ := exists_between hgt
  exact not_lt_of_ge (Filter.limsup_le_of_le h_cobdd
    (((tendsto_order.mp htend_G).2 c hc1).mono fun n hn ↦ (hint_le n).trans hn.le)) hc2

private lemma finiteOptimalStoppingValue_le_finiteSnellValue {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {fInf : ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k) {N : ℕ} (hN : 1 ≤ N) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f fInf
    finiteOptimalStoppingValue Y ℱ μ N ≤ finiteSnellValue p f N 0 := by
  intro ℱ Y
  refine csSup_le ⟨∫ ω, stoppedBernoulliReward Y (fun _ ↦ (1 : WithTop ℕ)) ω ∂μ,
    ⟨fun _ ↦ (1 : WithTop ℕ), ⟨isStoppingTime_const ℱ 1, fun _ ↦ le_rfl,
      fun _ ↦ WithTop.coe_le_coe.mpr hN⟩, rfl⟩⟩ ?_
  rintro _ ⟨σ, hσ, rfl⟩; dsimp only
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Y (k : WithTop ℕ) ω
  rw [show stoppedBernoulliReward Y σ = stoppedValue Z σ from
    funext fun ω ↦ stoppedBernoulliReward_eq_stoppedValue Y
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hσ.2.2 ω))]
  refine (integral_stoppedValue_le_snellEnvelope hN hσ
    (fun k _ ↦ stronglyAdapted_bernoulliReward (fun _ hk ↦ hX.measurable hk) f fInf k)
    (fun k _ ↦ integrable_bernoulliReward_nat hX f fInf k)).trans ?_
  rw [integral_congr_ae (snellEnvelope_bernoulliReward_ae_eq hX hf_nn fInf N 1 hN)]
  set V1 := finiteSnellValue p f N 1
  have hV1_nn : 0 ≤ V1 := finiteSnellValue_nonneg (fun k hk ↦ hX.prob_mem_Icc hk) hf_nn hN
  have hlin : (fun ω ↦ max (Z 1 ω) V1) = fun ω ↦ V1 + (max (f 1) V1 - V1) * X 1 ω := by
    ext ω; dsimp only [Z, Y]; rw [bernoulliReward_coe_of_pos X f fInf le_rfl ω]
    rcases hX.zero_or_one le_rfl ω with h0 | h1 <;> [rw [h0, zero_mul, mul_zero, add_zero,
      max_eq_right hV1_nn]; rw [h1, one_mul, mul_one, add_sub_cancel]]
  have hX1_int : Integrable (X 1) μ :=
    (integrable_const (1 : ℝ)).mono' (hX.measurable le_rfl).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hX.abs_le_one le_rfl ω)
  rw [hlin, integral_add (integrable_const V1) (hX1_int.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, hX.integral_eq le_rfl,
    finiteSnellValue_of_lt p f (show 0 < N by omega)]; linarith

private def firstSuccessEvent (X : ℕ → Ω → ℝ) (m j : ℕ) : Set Ω :=
  {ω | (∀ r < j, X (m + 1 + r) ω = 0) ∧ X (m + 1 + j) ω = 1}

private lemma measurableSet_firstSuccessEvent {X : ℕ → Ω → ℝ}
    (hX : ∀ k ≥ 1, Measurable (X k)) (m j : ℕ) : MeasurableSet (firstSuccessEvent X m j) := by
  rw [show firstSuccessEvent X m j =
    (⋂ r ∈ Finset.range j, {ω | X (m + 1 + r) ω = 0}) ∩ {ω | X (m + 1 + j) ω = 1} by
      ext ω; simp [firstSuccessEvent]]
  exact (Finset.measurableSet_biInter _ fun r _ ↦
    hX (m + 1 + r) (by omega) (measurableSet_singleton 0)).inter
    (hX (m + 1 + j) (by omega) (measurableSet_singleton 1))

private lemma pairwise_disjoint_firstSuccessEvent (X : ℕ → Ω → ℝ) (m : ℕ) :
    Pairwise (Function.onFun Disjoint (firstSuccessEvent X m)) := fun j₁ j₂ hne ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1.2, h2.1 j₁ hlt]
    · linarith [h2.2, h1.1 j₂ hgt]

private lemma measureReal_firstSuccessEvent {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X) (m j : ℕ) :
    μ.real (firstSuccessEvent X m j) =
      embeddedTransition p (m : WithTop ℕ) ((m + 1 + j : ℕ) : WithTop ℕ) := by
  let S : ℕ → Set Ω := fun i ↦
    if i = m + j then {ω | X (i + 1) ω = 1} else {ω | X (i + 1) ω = 0}
  have heq : firstSuccessEvent X m j = ⋂ i ∈ Finset.Icc m (m + j), S i := by
    ext ω; simp only [firstSuccessEvent, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, S]
    refine ⟨fun ⟨h0, h1⟩ i ⟨hmi, himj⟩ ↦ ?_, fun h ↦ ⟨fun r hr ↦ ?_, ?_⟩⟩
    · by_cases hij : i = m + j
      · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        simpa [add_assoc, add_comm, add_left_comm] using h1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        simpa [show m + 1 + (i - m) = i + 1 by omega] using h0 (i - m) (by omega)
    · have hm := h (m + r) ⟨by omega, by omega⟩
      rw [ite_eq_right_iff.mpr fun he ↦ absurd he (by omega)] at hm
      simpa [add_assoc, add_comm, add_left_comm] using hm
    · have hm := h (m + j) ⟨by omega, le_rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hm
      simpa [add_assoc, add_comm, add_left_comm] using hm
  have hmeas_S : ∀ i ∈ Finset.Icc m (m + j),
      MeasurableSet[MeasurableSpace.comap (X (i + 1)) inferInstance] (S i) := fun i _ ↦ by
    dsimp only [S]; split_ifs <;> [exact ⟨{1}, measurableSet_singleton 1, rfl⟩;
      exact ⟨{0}, measurableSet_singleton 0, rfl⟩]
  rw [heq, Measure.real, hX.iIndepFun.meas_biInter hmeas_S, ENNReal.toReal_prod,
    show Finset.Icc m (m + j) = insert (m + j) (Finset.Ico m (m + j)) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.prod_insert (by simp)]
  have hhead : (μ (S (m + j))).toReal = p (m + 1 + j) := by
    change μ.real (S (m + j)) = p (m + 1 + j)
    dsimp only [S]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hX.prob_eq_one (by omega)]
    congr 1; omega
  have htail : ∏ i ∈ Finset.Ico m (m + j), (μ (S i)).toReal =
      ∏ k ∈ Finset.Ioo m (m + 1 + j), (1 - p k) := by
    refine Finset.prod_nbij (fun i ↦ i + 1) (fun i hi ↦ by simp at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun k hk ↦ ⟨k - 1, by simp at hk ⊢; omega, by simp at hk; dsimp only; omega⟩) fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi; change μ.real (S i) = 1 - p (i + 1)
    dsimp only [S]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hcompl : {ω | X (i + 1) ω = 0} = {ω | X (i + 1) ω = 1}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases hX.zero_or_one (show 1 ≤ i + 1 by omega) ω with h0 | h1 <;> [simp [h0]; simp [h1]]
    have h1m : MeasurableSet {ω | X (i + 1) ω = 1} :=
      (hX.measurable (show 1 ≤ i + 1 by omega)) (measurableSet_singleton 1)
    rw [hcompl, measureReal_compl h1m, probReal_univ, hX.prob_eq_one (by omega)]
  rw [hhead, htail, embeddedTransition_coe_coe, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]

/-- Infinite-Horizon Optimality of the Myopic Strategy (`\label{thm.convergene.myopic}`,
Theorem 2 in Chapter 5 of Ferguson): under `(A1)` and `(A2)`, monotonicity
`IsMonotoneBernoulliProblem f (continuationPayoff p f)`, and convergence `V_n^* → V^*`, the
myopic stopping rule `myopicRule X f (continuationPayoff p f)` is admissible and achieves the
optimal infinite-horizon expected reward `V^*`. -/
theorem thm_convergence_myopic {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {fInf : ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hA1 : Integrable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω|) μ)
    (hA2 : ∀ᵐ ω ∂μ,
      Filter.limsup (fun k : ℕ ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω) Filter.atTop ≤ fInf)
    (hmono : IsMonotoneBernoulliProblem f (continuationPayoff p f))
    (hconv : Tendsto
      (finiteOptimalStoppingValue (bernoulliReward X f fInf)
        (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)) μ)
      Filter.atTop
      (𝓝 (optimalStoppingValue (bernoulliReward X f fInf)
        (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)) μ))) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f fInf
    let τ := myopicRule X f (continuationPayoff p f)
    IsInfiniteAdmissibleStoppingTime ℱ τ ∧
      ∫ ω, stoppedBernoulliReward Y τ ω ∂μ = optimalStoppingValue Y ℱ μ := by
  intro ℱ Y τ; obtain ⟨M, hf⟩ := hf_bdd
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ hX.prob_mem_Icc hk
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf 1 le_rfl)
  let g := continuationPayoff p f
  have hτ_adm : IsInfiniteAdmissibleStoppingTime ℱ τ := isInfiniteAdmissibleStoppingTime_iff.mpr
    ⟨isStoppingTime_myopicRule (fun _ hk ↦ hX.measurable hk) f g, one_le_myopicRule X f g⟩
  refine ⟨hτ_adm, le_antisymm
    (le_csSup (bddAbove_stoppedBernoulliReward_set hX hf hA1
      fun _ hσ ↦ (isInfiniteAdmissibleStoppingTime_iff.mp hσ).1) ⟨τ, hτ_adm, rfl⟩) ?_⟩
  have hY_nat_nn : ∀ k : ℕ, ∀ ω, 0 ≤ Y (k : WithTop ℕ) ω := fun k ω ↦ by
    cases k with
    | zero => dsimp only [Y]; rw [bernoulliReward_coe]; simp
    | succ r =>
      dsimp only [Y]; rw [bernoulliReward_coe_of_pos X f fInf (by omega) ω]
      exact mul_nonneg (hX.nonneg (by omega) ω) (hf_nn (r + 1) (by omega))
  have hY_nat_le_M : ∀ k : ℕ, ∀ ω, Y (k : WithTop ℕ) ω ≤ M := fun k ω ↦ by
    cases k with
    | zero => dsimp only [Y]; rw [bernoulliReward_coe]; simpa using hM
    | succ r =>
      dsimp only [Y]; rw [bernoulliReward_coe_of_pos X f fInf (by omega) ω]
      exact (le_abs_self _).trans (by
        rw [abs_mul]; exact (mul_le_mul (hX.abs_le_one (by omega) ω) (hf (r + 1) (by omega))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul M))
  have hfInf_nn : 0 ≤ fInf := by
    obtain ⟨ω, hω⟩ := hA2.exists
    exact (Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun k ↦ hY_nat_nn k ω)
      ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ hY_nat_le_M k ω)⟩).trans hω
  by_cases hne : ∃ k ≥ 1, g k ≤ f k
  · let S := {k : ℕ | 1 ≤ k ∧ g k ≤ f k}
    let kStar := sInf S
    have hkStar_mem : kStar ∈ S := Nat.sInf_mem hne
    have hkStar1 : 1 ≤ kStar := hkStar_mem.1
    have hlt_before : ∀ k, 1 ≤ k → k < kStar → f k < g k := fun k hk1 hlt ↦
      not_le.mp fun hle ↦ not_lt_of_ge (Nat.sInf_le (s := S) ⟨hk1, hle⟩) hlt
    have hle_after : ∀ k, kStar ≤ k → g k ≤ f k := fun k hk ↦
      hmono.le_of_le hkStar1 hk hkStar_mem.2
    have hg_le_kStar_pred : ∀ n, n ≤ kStar - 1 → g n ≤ g (kStar - 1) := by
      suffices ∀ d n, n ≤ kStar - 1 → (kStar - 1) - n = d → g n ≤ g (kStar - 1) from
        fun n hn ↦ this ((kStar - 1) - n) n hn rfl
      intro d; induction d with
      | zero => intro n _ hsub; rw [show n = kStar - 1 by omega]
      | succ d ih =>
        intro n hn hsub; have hlt := hlt_before (n + 1) (by omega) (by omega)
        have hrec := continuationPayoff_pred_eq hp ⟨M, hf⟩ (show 1 ≤ n + 1 by omega)
        rw [Nat.add_sub_cancel] at hrec; have hp1 := hp (n + 1) (by omega)
        exact (by dsimp only [g]; nlinarith : g n ≤ g (n + 1)).trans
          (ih (n + 1) (by omega) (by omega))
    let W : ℕ → ℝ := fun n ↦ if n < kStar - 1 then g (kStar - 1) else g n
    have hW_step : ∀ n, p (n + 1) * max (f (n + 1)) (W (n + 1)) +
        (1 - p (n + 1)) * W (n + 1) ≤ W n := fun n ↦ by
      have hp1 := hp (n + 1) (by omega)
      by_cases hn : n < kStar - 1
      · have hWn : W n = g (kStar - 1) := ite_eq_left_iff.mpr fun h ↦ absurd hn h
        have hWn1 : W (n + 1) = g (kStar - 1) := by
          dsimp only [W]; split_ifs <;> [rfl; (congr 1; omega)]
        have hf_le := (hlt_before (n + 1) (by omega) (by omega)).le.trans
          (hg_le_kStar_pred (n + 1) (by omega))
        rw [hWn, hWn1, max_eq_right hf_le]; ring_nf; exact le_rfl
      · have hWn : W n = g n := ite_eq_right_iff.mpr fun h ↦ absurd h hn
        have hWn1 : W (n + 1) = g (n + 1) := ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hn
        have hrec := continuationPayoff_pred_eq hp ⟨M, hf⟩ (show 1 ≤ n + 1 by omega)
        rw [Nat.add_sub_cancel] at hrec
        rw [hWn, hWn1, max_eq_left (hle_after (n + 1) (by omega))]; exact hrec.symm.le
    have hV_le_W : ∀ N n, n ≤ N → finiteSnellValue p f N n ≤ W n := fun N ↦ by
      suffices ∀ d n, n ≤ N → N - n = d → finiteSnellValue p f N n ≤ W n from
        fun n hn ↦ this (N - n) n hn rfl
      intro d; induction d with
      | zero =>
        intro n _ hsub; rw [show n = N by omega, finiteSnellValue_self]
        dsimp only [W]; split_ifs <;> exact continuationPayoff_nonneg hp hf_nn _
      | succ d ih =>
        intro n hn hsub; have hlt : n < N := by omega
        rw [finiteSnellValue_of_lt p f hlt]
        have hih := ih (n + 1) hlt (by omega); have hp1 := hp (n + 1) (by omega)
        have hmax := max_le_max_left (f (n + 1)) hih
        exact (by nlinarith : p (n + 1) * max (f (n + 1)) (finiteSnellValue p f N (n + 1)) +
          (1 - p (n + 1)) * finiteSnellValue p f N (n + 1) ≤
          p (n + 1) * max (f (n + 1)) (W (n + 1)) + (1 - p (n + 1)) * W (n + 1)).trans (hW_step n)
    have hW0 : W 0 = g (kStar - 1) := by dsimp only [W]; split_ifs <;> [rfl; (congr 1; omega)]
    have hopt_le_g : optimalStoppingValue Y ℱ μ ≤ g (kStar - 1) :=
      le_of_tendsto hconv (by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        exact (finiteOptimalStoppingValue_le_finiteSnellValue hX hf_nn hN).trans
          (hW0 ▸ hV_le_W N 0 (Nat.zero_le N)))
    have hstop_nn : ∀ ω, 0 ≤ stoppedBernoulliReward Y τ ω := fun ω ↦ by
      rw [stoppedBernoulliReward_apply]
      cases τ ω with
      | top => dsimp only [Y]; rw [bernoulliReward_top]; exact hfInf_nn
      | coe m => exact hY_nat_nn m ω
    have hstop_int := integrable_stoppedBernoulliReward_of_iSup hX hA1 hf
      (measurable_of_isStoppingTime (isInfiniteAdmissibleStoppingTime_iff.mp hτ_adm).1)
    have hpart_le : ∀ K : ℕ, ∑ j ∈ Finset.range K,
        embeddedTransition p ((kStar - 1 : ℕ) : WithTop ℕ)
          (((kStar - 1) + 1 + j : ℕ) : WithTop ℕ) * f ((kStar - 1) + 1 + j) ≤
        ∫ ω, stoppedBernoulliReward Y τ ω ∂μ := fun K ↦ by
      have hterm : ∀ j : ℕ, embeddedTransition p ((kStar - 1 : ℕ) : WithTop ℕ)
            (((kStar - 1) + 1 + j : ℕ) : WithTop ℕ) * f ((kStar - 1) + 1 + j) =
          ∫ ω in firstSuccessEvent X (kStar - 1) j, stoppedBernoulliReward Y τ ω ∂μ := fun j ↦ by
        have hcongr : Set.EqOn (stoppedBernoulliReward Y τ)
            (fun _ ↦ f ((kStar - 1) + 1 + j)) (firstSuccessEvent X (kStar - 1) j) := fun ω hω ↦ by
          have hidx : (kStar - 1) + 1 + j = kStar + j := by omega
          have hτ_le : τ ω ≤ ((kStar + j : ℕ) : WithTop ℕ) :=
            (myopicRule_le_coe_iff X f g ω (kStar + j)).mpr
              ⟨kStar + j, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hidx ▸ hω.2,
                hle_after (kStar + j) (by omega)⟩
          have hτ_ge : ((kStar + j : ℕ) : WithTop ℕ) ≤ τ ω := by
            dsimp only [τ]; rw [myopicRule_def]
            refine le_iInf₂ fun k ⟨hk1, hXk, hgk⟩ ↦ ?_
            have hk_ge : kStar ≤ k := Nat.sInf_le (s := S) ⟨hk1, hgk⟩
            suffices kStar + j ≤ k from WithTop.coe_le_coe.mpr this
            by_contra! hlt; have h0 := hω.1 (k - kStar) (by omega)
            rw [show (kStar - 1) + 1 + (k - kStar) = k by omega] at h0; linarith
          rw [stoppedBernoulliReward_apply, le_antisymm hτ_le hτ_ge]; dsimp only [Y]
          rw [bernoulliReward_coe_of_pos X f fInf (by omega) ω, ← hidx, hω.2, one_mul]
        rw [setIntegral_congr_fun
          (measurableSet_firstSuccessEvent (fun _ hk ↦ hX.measurable hk) (kStar - 1) j) hcongr,
          setIntegral_const, smul_eq_mul, measureReal_firstSuccessEvent hX (kStar - 1) j]
      simp_rw [hterm]
      rw [← integral_biUnion_finset (Finset.range K)
        (fun j _ ↦ measurableSet_firstSuccessEvent (fun _ hk ↦ hX.measurable hk) (kStar - 1) j)
        (fun _ _ _ _ hne ↦ pairwise_disjoint_firstSuccessEvent X (kStar - 1) hne)
        (fun _ _ ↦ hstop_int.integrableOn)]
      exact setIntegral_le_integral hstop_int (ae_of_all μ hstop_nn)
    have htend := (summable_continuationPayoff hp hf (kStar - 1)).hasSum.tendsto_sum_nat
    rw [← continuationPayoff_def] at htend
    exact hopt_le_g.trans (le_of_tendsto htend (Filter.Eventually.of_forall hpart_le))
  · push Not at hne
    have hτ_top : ∀ ω, τ ω = ⊤ := fun ω ↦ by
      dsimp only [τ]; rw [myopicRule_def]
      exact top_unique (le_iInf₂ fun k hk ↦ absurd hk.2.2 (not_le_of_gt (hne k hk.1)))
    have hint_τ : ∫ ω, stoppedBernoulliReward Y τ ω ∂μ = fInf := by
      rw [show stoppedBernoulliReward Y τ = fun _ ↦ fInf by
        ext ω; rw [stoppedBernoulliReward_apply,
          hτ_top ω]; dsimp only [Y]; rw [bernoulliReward_top],
        integral_const, probReal_univ, one_smul]
    have hg_mono : Monotone g := monotone_nat_of_le_succ fun n ↦ by
      have hrec := continuationPayoff_pred_eq hp ⟨M, hf⟩ (show 1 ≤ n + 1 by omega)
      rw [Nat.add_sub_cancel] at hrec
      have hp1 := hp (n + 1) (by omega); have hlt := hne (n + 1) (by omega)
      dsimp only [g]; nlinarith
    have hV_le_gN : ∀ N n, n ≤ N → finiteSnellValue p f N n ≤ g N := fun N ↦ by
      suffices ∀ d n, n ≤ N → N - n = d → finiteSnellValue p f N n ≤ g N from
        fun n hn ↦ this (N - n) n hn rfl
      intro d; induction d with
      | zero => intro n _ hsub; rw [show n = N by omega, finiteSnellValue_self]
                exact continuationPayoff_nonneg hp hf_nn N
      | succ d ih =>
        intro n hn hsub; have hlt : n < N := by omega
        rw [finiteSnellValue_of_lt p f hlt]
        have hih := ih (n + 1) hlt (by omega); have hp1 := hp (n + 1) (by omega)
        have hmax := max_le ((hne (n + 1) (by omega)).le.trans (hg_mono hlt)) hih; nlinarith
    let U : ℕ → Ω → ℝ := fun N ω ↦ ⨆ j : ℕ, Y ((N + 1 + j : ℕ) : WithTop ℕ) ω
    have hU_meas : ∀ N, Measurable (U N) := fun N ↦ Measurable.iSup fun j ↦
      (stronglyAdapted_bernoulliReward (fun _ hk ↦ hX.measurable hk) f fInf
        (N + 1 + j)).measurable.mono (ℱ.le _) le_rfl
    have hU_bdd_j : ∀ N ω, BddAbove (Set.range fun j : ℕ ↦ Y ((N + 1 + j : ℕ) : WithTop ℕ) ω) :=
      fun N ω ↦ ⟨⨆ n : WithTop ℕ, |Y n ω|, by
        rintro _ ⟨j, rfl⟩
        exact (le_abs_self _).trans (le_ciSup (bddAbove_bernoulliReward_range (fInf := fInf) hf ω
          (fun r hr ↦ hX.abs_le_one hr ω)) ((N + 1 + j : ℕ) : WithTop ℕ))⟩
    have hU_nn : ∀ N ω, 0 ≤ U N ω := fun N ω ↦
      (hY_nat_nn (N + 1 + 0) ω).trans (le_ciSup (hU_bdd_j N ω) 0)
    have hU_bound : ∀ N ω, |U N ω| ≤ ⨆ n : WithTop ℕ, |Y n ω| := fun N ω ↦ by
      rw [abs_of_nonneg (hU_nn N ω)]
      exact ciSup_le fun j ↦ (le_abs_self _).trans (le_ciSup
        (bddAbove_bernoulliReward_range (fInf := fInf) hf ω (fun r hr ↦ hX.abs_le_one hr ω))
        ((N + 1 + j : ℕ) : WithTop ℕ))
    have hU_int : ∀ N, Integrable (U N) μ := fun N ↦ hA1.mono' (hU_meas N).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hU_bound N ω)
    have hgN_le_intU : ∀ N, g N ≤ ∫ ω, U N ω ∂μ := fun N ↦ by
      have htend := (summable_continuationPayoff hp hf N).hasSum.tendsto_sum_nat
      rw [← continuationPayoff_def] at htend
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun K ↦ ?_)
      have hterm : ∀ j : ℕ, embeddedTransition p (N : WithTop ℕ) ((N + 1 + j : ℕ) : WithTop ℕ) *
          f (N + 1 + j) ≤ ∫ ω in firstSuccessEvent X N j, U N ω ∂μ := fun j ↦ by
        rw [← measureReal_firstSuccessEvent hX N j, ← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
          (hU_int N).integrableOn
          (measurableSet_firstSuccessEvent (fun _ hk ↦ hX.measurable hk) N j) fun ω hω ↦ ?_
        rw [show f (N + 1 + j) = Y ((N + 1 + j : ℕ) : WithTop ℕ) ω by
          dsimp only [Y]; rw [bernoulliReward_coe_of_pos X f fInf (by omega) ω, hω.2, one_mul]]
        exact le_ciSup (hU_bdd_j N ω) j
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans <|
        (integral_biUnion_finset (Finset.range K)
          (fun j _ ↦ measurableSet_firstSuccessEvent (fun _ hk ↦ hX.measurable hk) N j)
          (fun _ _ _ _ hne ↦ pairwise_disjoint_firstSuccessEvent X N hne)
          (fun _ _ ↦ (hU_int N).integrableOn)).symm.trans_le
          (setIntegral_le_integral (hU_int N) (ae_of_all μ (hU_nn N)))
    have hU_limsup : ∀ᵐ ω ∂μ, Filter.limsup (fun N : ℕ ↦ U N ω) Filter.atTop ≤ fInf := by
      filter_upwards [hA2] with ω hω
      have hY_bdd : IsBoundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ ↦ Y (k : WithTop ℕ) ω) :=
        ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ hY_nat_le_M k ω)⟩
      have hU_cobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦ U N ω) :=
        Filter.IsBoundedUnder.isCoboundedUnder_le
          ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N ↦ hU_nn N ω)⟩
      refine le_trans ?_ hω; by_contra! hgt
      obtain ⟨c, hc1, hc2⟩ := exists_between hgt
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hc1 hY_bdd)
      exact not_lt_of_ge (Filter.limsup_le_of_le hU_cobdd (by
        filter_upwards [Filter.eventually_ge_atTop K] with N hNK
        exact ciSup_le fun j ↦ (hK (N + 1 + j) (by omega)).le)) hc2
    have hdom := limsup_integral_le_of_dominated
      (fun N ↦ (hU_meas N).aestronglyMeasurable) (aestronglyMeasurable_const (b := fInf)) hA1
      (fun N ↦ ae_of_all μ (hU_bound N))
      (ae_of_all μ fun ω ↦ by
        rw [show |fInf| = |Y ⊤ ω| by dsimp only [Y]; rw [bernoulliReward_top]]
        exact le_ciSup (bddAbove_bernoulliReward_range (fInf := fInf) hf ω
          (fun r hr ↦ hX.abs_le_one hr ω)) ⊤) hU_limsup
    have hU_int_bdd : IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦ ∫ ω, U N ω ∂μ) :=
      ⟨∫ ω, ⨆ n : WithTop ℕ, |Y n ω| ∂μ, Filter.eventually_map.mpr (Filter.Eventually.of_forall
        fun N ↦ integral_mono (hU_int N) hA1 fun ω ↦ (le_abs_self _).trans (hU_bound N ω))⟩
    calc optimalStoppingValue Y ℱ μ
        = Filter.limsup (finiteOptimalStoppingValue Y ℱ μ) Filter.atTop := hconv.limsup_eq.symm
      _ ≤ Filter.limsup (fun N : ℕ ↦ ∫ ω, U N ω ∂μ) Filter.atTop := by
        refine Filter.limsup_le_limsup ?_ hconv.isBoundedUnder_ge.isCoboundedUnder_le hU_int_bdd
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        exact (finiteOptimalStoppingValue_le_finiteSnellValue hX hf_nn hN).trans
          ((hV_le_gN N 0 (Nat.zero_le N)).trans (hgN_le_intU N))
      _ ≤ ∫ _, fInf ∂μ := hdom
      _ = ∫ ω, stoppedBernoulliReward Y τ ω ∂μ := by
        rw [integral_const, probReal_univ, one_smul, hint_τ]

/-- Corollary: when `f ≥ 0`, `fInf = 0`, `∑ p_k < ∞` or `∑ f_k < ∞`,
and the Bernoulli stopping problem is monotone, the myopic stopping rule is optimal in the
infinite-horizon Bernoulli stopping problem. -/
theorem cor_monotone {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hsum : Summable (fun k : ℕ ↦ p (k + 1)) ∨ Summable (fun k : ℕ ↦ f (k + 1)))
    (hmono : IsMonotoneBernoulliProblem f (continuationPayoff p f)) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    let τ := myopicRule X f (continuationPayoff p f)
    IsInfiniteAdmissibleStoppingTime ℱ τ ∧
      ∫ ω, stoppedBernoulliReward Y τ ω ∂μ = optimalStoppingValue Y ℱ μ := by
  have hsum_abs : Summable (fun k : ℕ ↦ |f (k + 1)|) ∨ Summable (fun k : ℕ ↦ p (k + 1)) ∨
      (Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1)) ∧
        Filter.limsup (fun k : ℕ ↦ |f (k + 1)|) Filter.atTop ≤ (0 : ℝ)) :=
    hsum.elim (fun h ↦ Or.inr (Or.inl h))
      (fun h ↦ Or.inl (h.congr fun k ↦ (abs_of_nonneg (hf_nn (k + 1) (by omega))).symm))
  obtain ⟨hA1, hA2⟩ := thm_existence hX hf_bdd le_rfl hsum_abs
  exact thm_convergence_myopic hX hf_nn hf_bdd hA1 hA2 hmono
    (thm_convergence hX hf_nn hf_bdd hsum)

end Convergence

/-! ### Section 3.2: Ferguson's sufficient condition -/

section Ferguson

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Ferguson's Theorem: for a Bernoulli stopping problem with `f ≥ 0`,
bounded `f`, `fInf = 0`, and any of the three existence regimes `(i)`, `(ii)`, or `(iii)` of
Theorem 3.1 (`thm_existence`), if either `f > 0` with `g / f` nonincreasing or `g - f` is
nonincreasing, then the problem is monotone and the myopic stopping rule
`myopicRule X f (continuationPayoff p f)` is optimal in the infinite-horizon problem. -/
theorem thm_ferguson {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_nn : ∀ k ≥ 1, 0 ≤ f k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hcase : Summable (fun k : ℕ ↦ |f (k + 1)|) ∨ Summable (fun k : ℕ ↦ p (k + 1)) ∨
      (Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1)) ∧
        Filter.limsup (fun k : ℕ ↦ |f (k + 1)|) Filter.atTop ≤ 0))
    (hferg :
      ((∀ k ≥ 1, 0 < f k) ∧
        ∀ k ≥ 1, continuationPayoff p f (k + 1) / f (k + 1) ≤ continuationPayoff p f k / f k) ∨
      (∀ k ≥ 1, continuationPayoff p f (k + 1) - f (k + 1) ≤ continuationPayoff p f k - f k)) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    let τ := myopicRule X f (continuationPayoff p f)
    IsMonotoneBernoulliProblem f (continuationPayoff p f) ∧
      IsInfiniteAdmissibleStoppingTime ℱ τ ∧
      ∫ ω, stoppedBernoulliReward Y τ ω ∂μ = optimalStoppingValue Y ℱ μ := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hmono : IsMonotoneBernoulliProblem f (continuationPayoff p f) := hferg.elim
    (fun ⟨hf_pos, hrat⟩ ↦ isMonotoneBernoulliProblem_iff.mpr fun k hk hgk ↦
      (div_le_one (hf_pos (k + 1) (by omega))).mp
        ((hrat k hk).trans ((div_le_one (hf_pos k hk)).mpr hgk)))
    (fun hdiff ↦ isMonotoneBernoulliProblem_iff.mpr fun k hk hgk ↦ by linarith [hdiff k hk])
  obtain ⟨hA1, hA2⟩ := thm_existence hX ⟨M, hf⟩ le_rfl hcase
  exact ⟨hmono, thm_convergence_myopic hX hf_nn ⟨M, hf⟩ hA1 hA2 hmono
    (thm_convergence_of_integrable hX hf_nn hf hA1)⟩

/-- Extended Ferguson's Theorem (`\label{thm.ferguson}`, `myopic_20251225.tex:316`): allows
`f k = 0` on the ratio branch by taking the extended ratio `g k / f k` in `WithTop ℝ` to be `⊤`
when `f k = 0`, under the standing condition `∀ k ≥ 1, p k < 1`. -/
theorem thm_ferguson_extended {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hp_lt_one : ∀ k ≥ 1, p k < 1)
    (hf_nn : ∀ k ≥ 1, 0 ≤ f k) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hcase : Summable (fun k : ℕ ↦ |f (k + 1)|) ∨ Summable (fun k : ℕ ↦ p (k + 1)) ∨
      (Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1)) ∧
        Filter.limsup (fun k : ℕ ↦ |f (k + 1)|) Filter.atTop ≤ 0))
    (hratio : ∀ k ≥ 1,
      (if f (k + 1) = 0 then (⊤ : WithTop ℝ)
        else ((continuationPayoff p f (k + 1) / f (k + 1) : ℝ) : WithTop ℝ)) ≤
      (if f k = 0 then (⊤ : WithTop ℝ)
        else ((continuationPayoff p f k / f k : ℝ) : WithTop ℝ))) :
    IsMonotoneBernoulliProblem f (continuationPayoff p f) ∧
      IsInfiniteAdmissibleStoppingTime (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk))
        (myopicRule X f (continuationPayoff p f)) ∧
      ∫ ω, stoppedBernoulliReward (bernoulliReward X f 0)
          (myopicRule X f (continuationPayoff p f)) ω ∂μ =
        optimalStoppingValue (bernoulliReward X f 0)
          (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)) μ := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ hX.prob_mem_Icc hk
  have hmono : IsMonotoneBernoulliProblem f (continuationPayoff p f) :=
    isMonotoneBernoulliProblem_iff.mpr fun k hk hgk ↦ by
      by_cases hfk0 : f k = 0
      · have hgk0 : continuationPayoff p f k = 0 :=
          le_antisymm (hfk0 ▸ hgk) (continuationPayoff_nonneg hp hf_nn k)
        have hrec := continuationPayoff_pred_eq hp ⟨M, hf⟩ (show 1 ≤ k + 1 by omega)
        rw [Nat.add_sub_cancel, hgk0] at hrec
        have hterm1 : 0 ≤ p (k + 1) * f (k + 1) :=
          mul_nonneg (hp (k + 1) (by omega)).1 (hf_nn (k + 1) (by omega))
        exact (nonpos_of_mul_nonpos_right (by linarith)
          (sub_pos.mpr (hp_lt_one (k + 1) (by omega)))).trans (hf_nn (k + 1) (by omega))
      · have hfk_pos : 0 < f k := lt_of_le_of_ne (hf_nn k hk) (Ne.symm hfk0)
        have hrat := hratio k hk
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfk0] at hrat
        have hfk1_ne : f (k + 1) ≠ 0 := fun h0 ↦ not_le_of_gt (WithTop.coe_lt_top _)
          (by rwa [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hrat)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfk1_ne, WithTop.coe_le_coe] at hrat
        exact (div_le_one (lt_of_le_of_ne (hf_nn (k + 1) (by omega)) (Ne.symm hfk1_ne))).mp
          (hrat.trans ((div_le_one hfk_pos).mpr hgk))
  obtain ⟨hA1, hA2⟩ := thm_existence hX ⟨M, hf⟩ le_rfl hcase
  exact ⟨hmono, thm_convergence_myopic hX hf_nn ⟨M, hf⟩ hA1 hA2 hmono
    (thm_convergence_of_integrable hX hf_nn hf hA1)⟩

/-- Corollary of Ferguson's Theorem (`\label{cor.ferguson}`, extending Theorem 1 in
`\cite{FergusonOdds}`): under any of the three existence regimes of Theorem 3.1 (`thm_existence`),
if `f > 0` and `g_k = h_k + w f_k` for some `w ∈ [0, 1)` and sequence `h` such that `h / f` is
nonincreasing, then the problem is monotone and the myopic stopping rule is optimal. -/
theorem cor_ferguson {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_pos : ∀ k ≥ 1, 0 < f k)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M)
    (hcase : Summable (fun k : ℕ ↦ |f (k + 1)|) ∨ Summable (fun k : ℕ ↦ p (k + 1)) ∨
      (Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1)) ∧
        Filter.limsup (fun k : ℕ ↦ |f (k + 1)|) Filter.atTop ≤ 0))
    (hdecomp : ∃ (w : ℝ) (_ : w ∈ Set.Ico (0 : ℝ) 1) (h : ℕ → ℝ),
      (∀ k ≥ 1, continuationPayoff p f k = h k + w * f k) ∧
      (∀ k ≥ 1, h (k + 1) / f (k + 1) ≤ h k / f k)) :
    let ℱ := bernoulliFiltration X (fun _ hk ↦ hX.measurable hk)
    let Y := bernoulliReward X f 0
    let τ := myopicRule X f (continuationPayoff p f)
    IsMonotoneBernoulliProblem f (continuationPayoff p f) ∧
      IsInfiniteAdmissibleStoppingTime ℱ τ ∧
      ∫ ω, stoppedBernoulliReward Y τ ω ∂μ = optimalStoppingValue Y ℱ μ := by
  obtain ⟨w, _, h, hg_decomp, h_ratio⟩ := hdecomp
  refine thm_ferguson hX (fun k hk ↦ (hf_pos k hk).le) hf_bdd hcase (Or.inl ⟨hf_pos, fun k hk ↦ ?_⟩)
  rw [hg_decomp (k + 1) (by omega), hg_decomp k hk, add_div,
    mul_div_cancel_right₀ w (hf_pos (k + 1) (by omega)).ne', add_div,
    mul_div_cancel_right₀ w (hf_pos k hk).ne']
  linarith [h_ratio k hk]

/-- **Counterexample to the parenthetical equivalence in Theorem 3.3 (`\label{thm.ferguson}`,
`myopic_20251225.tex:313`)**: for `p k = 4^(-k) ∈ (0, 1)` (`k ≥ 1`) and `f = (3, 2, 1, 1, ...)`,
all standing hypotheses (`0 < p k < 1`, `∑ p_k < ∞`, `0 < f k ≤ 3`) hold and `g / f` is
nonincreasing on `k ≥ 1`, yet `g 2 - f 2 ≤ 1/48 - 2 < -1 ≤ g 3 - f 3`, so `g - f` is not
nonincreasing. -/
theorem counterexample_ferguson_ratio_not_iff_diff :
    let p : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ((1 / 4 : ℝ)) ^ k
    let f : ℕ → ℝ := fun k ↦ if k = 1 then 3 else if k = 2 then 2 else 1
    (∀ k ≥ 1, 0 < p k ∧ p k < 1) ∧
      Summable (fun k : ℕ ↦ p (k + 1)) ∧
      (∀ k ≥ 1, 0 < f k ∧ |f k| ≤ 3) ∧
      (∀ k ≥ 1, continuationPayoff p f (k + 1) / f (k + 1) ≤ continuationPayoff p f k / f k) ∧
      ¬ (∀ k ≥ 1, continuationPayoff p f (k + 1) - f (k + 1) ≤ continuationPayoff p f k - f k) := by
  intro p f
  have hp : ∀ k ≥ 1, 0 < p k ∧ p k < 1 := fun k hk ↦ by
    have hne : k ≠ 0 := by omega
    simp only [p, hne, ↓reduceIte]
    exact ⟨pow_pos (by norm_num) k, pow_lt_one₀ (by norm_num) (by norm_num) hne⟩
  have hp_icc : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1 := fun k hk ↦ ⟨(hp k hk).1.le, (hp k hk).2.le⟩
  have hf_bdd : ∀ k ≥ 1, 0 < f k ∧ |f k| ≤ 3 := fun k _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hsum_p : Summable (fun k : ℕ ↦ p (k + 1)) := by
    rw [show (fun k : ℕ ↦ p (k + 1)) = fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k by
      ext k; simp only [p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ']]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)
  have hg_le_geom : ∀ k ≥ 2, continuationPayoff p f k ≤ (1 / 4 : ℝ) ^ (k + 1) * (4 / 3) :=
    fun k hk ↦ by
    have hgeom : Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [continuationPayoff_def]
    calc ∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
            f (k + 1 + j) ≤ ∑' j : ℕ, (1 / 4 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ j := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_)
            (summable_continuationPayoff hp_icc (fun r hr ↦ (hf_bdd r hr).2) k) hgeom
          rw [show f (k + 1 + j) = 1 by dsimp only [f]; split_ifs <;> first | rfl | omega, mul_one,
            embeddedTransition_coe_coe, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
            show p (k + 1 + j) = (1 / 4 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ j by simp [p, pow_add]; ring]
          exact mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀
            (fun i hi ↦ sub_nonneg.mpr (hp_icc i (by have := (Finset.mem_Ioo.mp hi).1; omega)).2)
            (fun i hi ↦ sub_le_self 1 (hp_icc i (by have := (Finset.mem_Ioo.mp hi).1; omega)).1))
      _ = (1 / 4 : ℝ) ^ (k + 1) * (4 / 3) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hg2_le : continuationPayoff p f 2 ≤ 1 / 48 := by
    have h := hg_le_geom 2 le_rfl; norm_num at h; exact h
  have hg3_le : continuationPayoff p f 3 ≤ 1 / 192 := by
    have h := hg_le_geom 3 (by omega); norm_num at h; exact h
  have hg1_rec : continuationPayoff p f 1 = 1 / 8 + (15 / 16) * continuationPayoff p f 2 := by
    have h := continuationPayoff_pred_eq hp_icc ⟨3, fun k hk ↦ (hf_bdd k hk).2⟩ (by omega : 1 ≤ 2)
    norm_num [p, f] at h; linarith
  have hg2_rec : continuationPayoff p f 2 = 1 / 64 + (63 / 64) * continuationPayoff p f 3 := by
    have h := continuationPayoff_pred_eq hp_icc ⟨3, fun k hk ↦ (hf_bdd k hk).2⟩ (by omega : 1 ≤ 3)
    norm_num [p, f] at h; linarith
  refine ⟨hp, hsum_p, hf_bdd, fun k hk ↦ ?_, fun hdiff ↦ ?_⟩
  · by_cases hk1 : k = 1
    · subst hk1; rw [show f 1 = 3 from rfl, show f 2 = 2 from rfl, hg1_rec]; linarith
    · by_cases hk2 : k = 2
      · subst hk2; rw [show f 2 = 2 from rfl, show f 3 = 1 from rfl, hg2_rec]; linarith
      · have hfk : f k = 1 := by simp [f, hk1, hk2]
        have hfk1 : f (k + 1) = 1 := by dsimp only [f]; split_ifs <;> first | rfl | omega
        rw [hfk, hfk1, div_one, div_one]
        have hrec := continuationPayoff_pred_eq hp_icc ⟨3, fun r hr ↦ (hf_bdd r hr).2⟩
          (by omega : 1 ≤ k + 1)
        rw [Nat.add_sub_cancel, hfk1, mul_one] at hrec; have hp1 := hp_icc (k + 1) (by omega)
        have hpow : (1 / 4 : ℝ) ^ (k + 1 + 1) ≤ (1 / 4 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        nlinarith [hg_le_geom (k + 1) (by omega)]
  · have h2 := hdiff 2 (by omega)
    rw [show f 2 = 2 from rfl, show f 3 = 1 from rfl] at h2
    linarith [continuationPayoff_nonneg hp_icc (fun r hr ↦ (hf_bdd r hr).1.le) 3]

end Ferguson

end

end Papers.arxiv_2411_07103
