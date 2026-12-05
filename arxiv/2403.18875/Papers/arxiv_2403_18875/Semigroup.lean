module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Papers.arxiv_2403_18875.JumpIteration
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Minimal Transition Semigroup, Honesty, Backward/Forward ODEs, and Lemma 1

This module sums the Feller–Reuter jump-count series `eiyJumpProb` from `JumpIteration.lean` to
construct the minimal transition probabilities `eiyTransitionProb` of
$(E_t, I_t, Y_{(0,t]})_{t \ge 0}$ on $\mathbb{N}^3$, establishes exponential polynomial moment
bounds for all orders $k \in \mathbb{N}$, proves the exact backward and forward Kolmogorov
differential equations (including Lemma 1, `\label{lemma2.1}`, Eq. (2.2), and Appendix A.1's
infinitesimal right-derivative expansion at $t = 0$), proves honesty (non-explosion)
$\sum_{s'} p_t(s, s') = 1$ via a finite-box parabolic maximum principle, and derives the
Chapman–Kolmogorov semigroup identity.

## Main declarations

* `Papers.«arxiv-2403.18875».eiyTransitionProb`: minimal transition probability
  $p_t(s, s') = \sum_{n=0}^{\infty} \delta^{(n)}_t(s, s')$.
* `Papers.«arxiv-2403.18875».tsum_eiyTransitionProb_mul_weight_le`: exponential polynomial moment
  bounds $\sum_{s'} p_t(s, s') W_k(s') \le e^{C_k t} W_k(s)$.
* `Papers.«arxiv-2403.18875».hasDerivWithinAt_eiyTransitionProb_zero`: Appendix A.1 infinitesimal
  right-derivative expansion at $t = 0$.
* `Papers.«arxiv-2403.18875».isEIYBackwardKolmogorovSolution_eiyTransitionProb`: Lemma 1
  (`\label{lemma2.1}`, Eq. (2.2)) on the genuine minimal transition semigroup.
* `Papers.«arxiv-2403.18875».hasDerivAt_eiyTransitionProb_forward`: forward Kolmogorov differential
  equation for $(E_t, I_t, Y_{(0,t]})_{t \ge 0}$.
* `Papers.«arxiv-2403.18875».tsum_eiyTransitionProb_eq_one`: honesty (non-explosion)
  $\sum_{s'} p_t(s, s') = 1$.
* `Papers.«arxiv-2403.18875».eiyTransitionProb_add`: Chapman–Kolmogorov semigroup identity.
-/

public section

namespace Papers.arxiv_2403_18875

open Filter MeasureTheory Topology intervalIntegral

/-! ### Private Analysis Helpers -/

private theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t : ℝ ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) S)
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | insert x s hx ih =>
    have hfun : (fun a ↦ ∑ i ∈ insert x s, f i a) = fun a ↦ f x a + ∑ i ∈ s, f i a := by
      ext a; exact Finset.sum_insert hx
    rw [hfun, Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun v ↦ ∑ i ∈ s, f i v) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ v in a..b, ∑ i ∈ s, f i v) = ∑ i ∈ s, ∫ v in a..b, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hx, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem continuousOn_primitive_Ici {g : ℝ → ℝ}
    (hg : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T) :
    ContinuousOn (fun t : ℝ ↦ ∫ v in (0 : ℝ)..t, g v) (Set.Ici 0) := by
  intro t (ht : 0 ≤ t)
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g v) (Set.uIcc 0 (t + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' (hg (t + 1) ht1) Set.left_mem_uIcc
  have hsub : Set.uIcc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [Set.uIcc_of_le ht1]
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (t + 1), Iio_mem_nhds (by linarith), fun x ⟨hx1, (hx2 : 0 ≤ x)⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact (hcont t (Set.mem_uIcc_of_le ht (by linarith))).mono_of_mem_nhdsWithin hsub

private theorem hasDerivWithinAt_primitive_Ici {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, g v) (g t) (Set.Ici 0) t := by
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hmeas : StronglyMeasurableAtFilter g (𝓝[>] (0 : ℝ)) volume :=
      (hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
    have hcont : ContinuousWithinAt g (Set.Ioi 0) 0 :=
      (hg 0 le_rfl).mono Set.Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
  · have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      (hg.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t htpos
    have hcont : ContinuousAt g t := hg.continuousAt (Ici_mem_nhds htpos)
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt

private theorem hasDerivAt_exp_neg_mul' (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(c * u))) (-c * Real.exp (-(c * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(c * u)) (-c) t := by
    simpa [Pi.neg_apply, mul_one] using ((hasDerivAt_id t).const_mul c).fun_neg
  simpa [mul_comm] using h1.exp

private theorem intervalIntegral_tendsto_of_bound {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {t C : ℝ} (ht : 0 ≤ t) (hF_cont : ∀ n, Continuous (F n))
    (hbound : ∀ n v, v ∈ Set.Ioc 0 t → ‖F n v‖ ≤ C)
    (hlim : ∀ v ∈ Set.Ioc 0 t, Tendsto (fun n ↦ F n v) atTop (𝓝 (f v))) :
    Tendsto (fun n ↦ ∫ v in (0 : ℝ)..t, F n v) atTop (𝓝 (∫ v in (0 : ℝ)..t, f v)) := by
  simp_rw [intervalIntegral.integral_of_le ht]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hF_cont n).aestronglyMeasurable) (integrable_const C)
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦
      hbound n v hv))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ hlim v hv))

/-! ### Minimal Transition Probabilities and Convergence of Jump Partial Sums -/

/-- Minimal transition probability $p_t(s, s') = \sum_{n=0}^{\infty} \delta^{(n)}_t(s, s')$ of the
three-dimensional exposed-infected-isolated Markov process $(E_t, I_t, Y_{(0,t]})_{t \ge 0}$. -/
noncomputable def eiyTransitionProb (lam mu alpha nu t : ℝ) (s s' : ℕ × ℕ × ℕ) : ℝ :=
  ∑' n : ℕ, eiyJumpProb lam mu alpha nu n t s s'

theorem eiyTransitionProb_def (lam mu alpha nu t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyTransitionProb lam mu alpha nu t s s' =
      ∑' n : ℕ, eiyJumpProb lam mu alpha nu n t s s' := by rfl

/-- Boundedness of the single-state partial sums $p^{(N)}_t(s, s') \le 1$. -/
theorem eiyPartialProb_le_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    eiyPartialProb lam mu alpha nu N t s s' ≤ 1 := by
  set B := max (eiyTotal s + N) (eiyTotal s')
  have hs'B : s' ∈ eiyStateBox B := mem_eiyStateBox_of_total_le (le_max_right _ _)
  have hnonneg : ∀ r ∈ eiyStateBox B, 0 ≤ eiyPartialProb lam mu alpha nu N t s r := fun r _ ↦ by
    rw [eiyPartialProb_def]
    exact Finset.sum_nonneg fun n _ ↦ eiyJumpProb_nonneg hlam hmu halpha hnu n ht s r
  exact (Finset.single_le_sum hnonneg hs'B).trans
    (sum_eiyPartialProb_le_one hlam hmu halpha hnu N ht s B (le_max_left _ _))

/-- Summability of the $n$-jump series $\sum_{n=0}^\infty \delta^{(n)}_t(s, s')$. -/
theorem summable_eiyJumpProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    Summable (fun n : ℕ ↦ eiyJumpProb lam mu alpha nu n t s s') := by
  refine summable_of_sum_range_le (c := 1)
    (fun n ↦ eiyJumpProb_nonneg hlam hmu halpha hnu n ht s s') fun N ↦ ?_
  rcases N with _ | N
  · simp
  · simpa [eiyPartialProb_def] using
      eiyPartialProb_le_one hlam hmu halpha hnu N ht s s'

theorem tendsto_eiyPartialProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    Tendsto (fun N : ℕ ↦ eiyPartialProb lam mu alpha nu N t s s') atTop
      (𝓝 (eiyTransitionProb lam mu alpha nu t s s')) := by
  have h := (summable_eiyJumpProb hlam hmu halpha hnu ht s s').hasSum.tendsto_sum_nat
  have hcomp := h.comp (tendsto_add_atTop_nat 1)
  have heq : ((fun n ↦ ∑ i ∈ Finset.range n, eiyJumpProb lam mu alpha nu i t s s') ∘
      fun a ↦ a + 1) = fun N ↦ eiyPartialProb lam mu alpha nu N t s s' := by
    ext N; simp [eiyPartialProb_def]
  rw [heq, ← eiyTransitionProb_def] at hcomp
  exact hcomp

theorem eiyTransitionProb_nonneg {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    0 ≤ eiyTransitionProb lam mu alpha nu t s s' :=
  tsum_nonneg fun n ↦ eiyJumpProb_nonneg hlam hmu halpha hnu n ht s s'

theorem eiyTransitionProb_le_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    eiyTransitionProb lam mu alpha nu t s s' ≤ 1 :=
  le_of_tendsto (tendsto_eiyPartialProb hlam hmu halpha hnu ht s s')
    (Eventually.of_forall fun N ↦ eiyPartialProb_le_one hlam hmu halpha hnu N ht s s')

theorem eiyJumpProb_le_eiyTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    eiyJumpProb lam mu alpha nu n t s s' ≤ eiyTransitionProb lam mu alpha nu t s s' :=
  (summable_eiyJumpProb hlam hmu halpha hnu ht s s').le_tsum n
    (fun m _ ↦ eiyJumpProb_nonneg hlam hmu halpha hnu m ht s s')

theorem eiyPartialProb_le_eiyTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    eiyPartialProb lam mu alpha nu N t s s' ≤ eiyTransitionProb lam mu alpha nu t s s' := by
  rw [eiyPartialProb_def, eiyTransitionProb_def]
  exact (summable_eiyJumpProb hlam hmu halpha hnu ht s s').sum_le_tsum _
    (fun m _ ↦ eiyJumpProb_nonneg hlam hmu halpha hnu m ht s s')

@[simp]
theorem eiyTransitionProb_zero (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyTransitionProb lam mu alpha nu 0 s s' = if s' = s then 1 else 0 := by
  rw [eiyTransitionProb_def, tsum_eq_single 0]
  · exact eiyJumpProb_zero_time_zero lam mu alpha nu s s'
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact eiyJumpProb_succ_zero_time lam mu alpha nu n s s'

/-- Shift invariance of `eiyTransitionProb` in the cumulative isolated coordinate $y$. -/
theorem eiyTransitionProb_add_isolated (lam mu alpha nu t : ℝ) (e i y e' i' y' k : ℕ) :
    eiyTransitionProb lam mu alpha nu t (e, i, y + k) (e', i', y' + k) =
      eiyTransitionProb lam mu alpha nu t (e, i, y) (e', i', y') := by
  simp only [eiyTransitionProb_def, eiyJumpProb_add_isolated]

/-- Vanishing of `eiyTransitionProb` whenever $i + y > i' + y'$. -/
theorem eiyTransitionProb_eq_zero_of_gt (lam mu alpha nu t : ℝ)
    {e i y e' i' y' : ℕ} (hgt : i' + y' < i + y) :
    eiyTransitionProb lam mu alpha nu t (e, i, y) (e', i', y') = 0 := by
  rw [eiyTransitionProb_def]
  simp_rw [eiyJumpProb_eq_zero_of_gt lam mu alpha nu _ t hgt]
  exact tsum_zero

/-- Monotonicity of the total count $e + i + y$: `eiyTransitionProb` vanishes whenever
$e' + i' + y' < e + i + y$. -/
theorem eiyTransitionProb_eq_zero_of_total_lt (lam mu alpha nu t : ℝ)
    {s s' : ℕ × ℕ × ℕ} (hlt : eiyTotal s' < eiyTotal s) :
    eiyTransitionProb lam mu alpha nu t s s' = 0 := by
  rw [eiyTransitionProb_def]
  simp_rw [eiyJumpProb_eq_zero_of_total_outside lam mu alpha nu _ t (Or.inl hlt)]
  exact tsum_zero

private theorem eiyJumpProb_eq_zero_of_isolated_gt (lam mu alpha nu : ℝ) :
    ∀ (n : ℕ) (t : ℝ) {e i y e' i' y' : ℕ},
      y' < y → eiyJumpProb lam mu alpha nu n t (e, i, y) (e', i', y') = 0
  | 0, t, e, i, y, e', i', y', hgt => by
    rw [eiyJumpProb_zero]
    have hne : (e', i', y') ≠ (e, i, y) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    simp [hne]
  | n + 1, t, e, i, y, e', i', y', hgt => by
    rw [eiyJumpProb_succ]
    have hint : ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu (e, i, y) * v) *
        ∑ r ∈ eiyRateSupport (e, i, y),
          eiyOffRate lam mu alpha nu (e, i, y) r *
            eiyJumpProb lam mu alpha nu n v r (e', i', y') = 0 := by
      trans ∫ _ in (0 : ℝ)..t, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun v _ ↦ ?_
        have hsum : ∑ r ∈ eiyRateSupport (e, i, y),
            eiyOffRate lam mu alpha nu (e, i, y) r *
              eiyJumpProb lam mu alpha nu n v r (e', i', y') = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [mem_eiyRateSupport] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · simp [eiyOffRate_self]
          · rw [eiyJumpProb_eq_zero_of_isolated_gt lam mu alpha nu n v hgt, mul_zero]
          · rw [eiyJumpProb_eq_zero_of_isolated_gt lam mu alpha nu n v hgt, mul_zero]
          · rw [eiyJumpProb_eq_zero_of_isolated_gt lam mu alpha nu n v
              (Nat.lt_succ_of_lt hgt), mul_zero]
        rw [hsum, mul_zero]
      · exact intervalIntegral.integral_zero
    rw [hint, mul_zero]

/-- Monotonicity of the cumulative isolated count $Y$: `eiyTransitionProb` vanishes whenever
$y' < y$. -/
theorem eiyTransitionProb_eq_zero_of_isolated_gt (lam mu alpha nu t : ℝ)
    {e i y e' i' y' : ℕ} (hgt : y' < y) :
    eiyTransitionProb lam mu alpha nu t (e, i, y) (e', i', y') = 0 := by
  rw [eiyTransitionProb_def]
  simp_rw [eiyJumpProb_eq_zero_of_isolated_gt lam mu alpha nu _ t hgt]
  exact tsum_zero

/-! ### Uniform Polynomial Moment Bounds for `eiyTransitionProb` -/

/-- Summability of $s' \mapsto p_t(s, s') W_k(s')$ for every polynomial degree $k \in \mathbb{N}$
and $t \ge 0$, with explicit exponential bound $e^{C_k t} W_k(s)$. -/
theorem summable_and_tsum_eiyTransitionProb_mul_weight_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    Summable (fun s' ↦ eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s') ∧
      ∑' s', eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s' ≤
        Real.exp (eiyWeightGrowth k lam nu * t) * eiyWeight k s := by
  have hnonneg : ∀ s', 0 ≤ eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s' := fun s' ↦
    mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht s s')
      (le_of_lt (eiyWeight_pos k s'))
  have hfin : ∀ F : Finset (ℕ × ℕ × ℕ),
      ∑ s' ∈ F, eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s' ≤
        Real.exp (eiyWeightGrowth k lam nu * t) * eiyWeight k s := by
    intro F
    have htend : Tendsto (fun N : ℕ ↦
        ∑ s' ∈ F, eiyPartialProb lam mu alpha nu N t s s' * eiyWeight k s') atTop
        (𝓝 (∑ s' ∈ F, eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s')) :=
      tendsto_finset_sum' F fun s' _ ↦
        (tendsto_eiyPartialProb hlam hmu halpha hnu ht s s').mul_const (eiyWeight k s')
    refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    set M := F.sup eiyTotal
    set B := max (eiyTotal s + N) M
    have hsub : F ⊆ eiyStateBox B := fun s' hs' ↦
      mem_eiyStateBox_of_total_le ((Finset.le_sup (f := eiyTotal) hs').trans (le_max_right _ _))
    have hbox_nn : ∀ r ∈ eiyStateBox B,
        0 ≤ eiyPartialProb lam mu alpha nu N t s r * eiyWeight k r := fun r _ ↦
      mul_nonneg
        (by rw [eiyPartialProb_def]; exact Finset.sum_nonneg fun n _ ↦
          eiyJumpProb_nonneg hlam hmu halpha hnu n ht s r)
        (le_of_lt (eiyWeight_pos k r))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦ hbox_nn r hr).trans
      (sum_eiyPartialProb_mul_weight_le hlam hmu halpha hnu k N ht s B (le_max_left _ _))
  have hsum : Summable (fun s' ↦ eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s') :=
    summable_of_sum_le hnonneg hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

theorem summable_eiyTransitionProb_mul_weight {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    Summable (fun s' ↦ eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s') :=
  (summable_and_tsum_eiyTransitionProb_mul_weight_le hlam hmu halpha hnu k ht s).1

theorem tsum_eiyTransitionProb_mul_weight_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    ∑' s', eiyTransitionProb lam mu alpha nu t s s' * eiyWeight k s' ≤
      Real.exp (eiyWeightGrowth k lam nu * t) * eiyWeight k s :=
  (summable_and_tsum_eiyTransitionProb_mul_weight_le hlam hmu halpha hnu k ht s).2

theorem summable_eiyTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    Summable (fun s' ↦ eiyTransitionProb lam mu alpha nu t s s') := by
  simpa [eiyWeight_zero] using
    summable_eiyTransitionProb_mul_weight hlam hmu halpha hnu 0 ht s

theorem tsum_eiyTransitionProb_le_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    ∑' s', eiyTransitionProb lam mu alpha nu t s s' ≤ 1 := by
  simpa [eiyWeight_zero, eiyWeightGrowth_def] using
    tsum_eiyTransitionProb_mul_weight_le hlam hmu halpha hnu 0 ht s

/-! ### Backward Integral Equation, Continuity, and Lemma 1 (Eq. (2.2)) -/

private theorem continuous_eiyPartialProb (lam mu alpha nu : ℝ) (N : ℕ) (s s' : ℕ × ℕ × ℕ) :
    Continuous (fun t : ℝ ↦ eiyPartialProb lam mu alpha nu N t s s') := by
  have h : (fun t : ℝ ↦ eiyPartialProb lam mu alpha nu N t s s') =
      fun t ↦ ∑ n ∈ Finset.range (N + 1), eiyJumpProb lam mu alpha nu n t s s' := by
    ext t; exact eiyPartialProb_def lam mu alpha nu N t s s'
  rw [h]
  exact continuous_finset_sum' _ fun n _ ↦ continuous_eiyJumpProb lam mu alpha nu n s s'

/-- Exact backward Duhamel integral equation for `eiyTransitionProb` on $[0, \infty)$. -/
theorem eiyTransitionProb_backward_integral {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    eiyTransitionProb lam mu alpha nu t s s' =
      eiyJumpProb lam mu alpha nu 0 t s s' +
        Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
          ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) *
            ∑ r ∈ eiyRateSupport s,
              eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu v r s' := by
  set q := eiyExitRate lam mu alpha nu s
  have hq : 0 ≤ q := eiyExitRate_nonneg hlam hmu halpha hnu s
  have hlhs : Tendsto (fun N ↦ eiyPartialProb lam mu alpha nu (N + 1) t s s') atTop
      (𝓝 (eiyTransitionProb lam mu alpha nu t s s')) :=
    (tendsto_eiyPartialProb hlam hmu halpha hnu ht s s').comp (tendsto_add_atTop_nat 1)
  have hint : Tendsto (fun N ↦ ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
      ∑ r ∈ eiyRateSupport s,
        eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s') atTop
      (𝓝 (∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu v r s')) := by
    refine intervalIntegral_tendsto_of_bound (C := Real.exp (q * t) * q) ht (fun N ↦ ?_)
      (fun N v hv ↦ ?_) (fun v hv ↦ ?_)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_finset_sum' _ fun r _ ↦
          continuous_const.mul (continuous_eiyPartialProb lam mu alpha nu N r s'))
    · have hv0 : 0 ≤ v := hv.1.le
      have hsum_nn : 0 ≤ ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s' :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (eiyOffRate_nonneg hlam hmu halpha hnu s r)
          (by rw [eiyPartialProb_def]; exact Finset.sum_nonneg fun n _ ↦
            eiyJumpProb_nonneg hlam hmu halpha hnu n hv0 r s')
      have hnn : 0 ≤ Real.exp (q * v) * ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s' :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) hsum_nn
      rw [Real.norm_of_nonneg hnn]
      have hsum_le : ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s' ≤ q := by
        calc
          _ ≤ ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1 :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (eiyPartialProb_le_one hlam hmu halpha hnu N hv0 r s')
              (eiyOffRate_nonneg hlam hmu halpha hnu s r)
          _ = q := by
            simp_rw [mul_one]
            exact sum_eiyOffRate_eiyRateSupport lam mu alpha nu s
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hq)) hsum_le
        hsum_nn (le_of_lt (Real.exp_pos _))
    · refine tendsto_const_nhds.mul (tendsto_finset_sum' _ fun r _ ↦ ?_)
      exact tendsto_const_nhds.mul (tendsto_eiyPartialProb hlam hmu halpha hnu hv.1.le r s')
  have hrhs : Tendsto (fun N ↦ eiyJumpProb lam mu alpha nu 0 t s s' +
      Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s') atTop
      (𝓝 (eiyJumpProb lam mu alpha nu 0 t s s' +
        Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
          ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu v r s')) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hint)
  have heq : (fun N ↦ eiyPartialProb lam mu alpha nu (N + 1) t s s') =
      fun N ↦ eiyJumpProb lam mu alpha nu 0 t s s' +
        Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
          ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s' := by
    ext N; exact eiyPartialProb_succ_eq lam mu alpha nu N t s s'
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private theorem intervalIntegrable_eiyTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (s s' : ℕ × ℕ × ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun v : ℝ ↦ eiyTransitionProb lam mu alpha nu v s s') volume 0 T := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
  have hm : AEStronglyMeasurable (fun v : ℝ ↦ eiyTransitionProb lam mu alpha nu v s s')
      (volume.restrict (Set.Ioc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (continuous_eiyPartialProb lam mu alpha nu N s s').aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦
        tendsto_eiyPartialProb hlam hmu halpha hnu hv.1.le s s'))
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ by
    rw [Real.norm_of_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le s s')]
    exact eiyTransitionProb_le_one hlam hmu halpha hnu hv.1.le s s')

/-- Continuity of $t \mapsto p_t(s, s')$ on $[0, \infty)$. -/
theorem continuousOn_eiyTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (s s' : ℕ × ℕ × ℕ) :
    ContinuousOn (fun t : ℝ ↦ eiyTransitionProb lam mu alpha nu t s s') (Set.Ici 0) := by
  set q := eiyExitRate lam mu alpha nu s
  set g : ℝ → ℝ := fun v ↦ Real.exp (q * v) *
    ∑ r ∈ eiyRateSupport s,
      eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu v r s'
  have hg_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T := by
    intro T hT
    have hsum_int : IntervalIntegrable (fun v ↦ ∑ r ∈ eiyRateSupport s,
        eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu v r s') volume 0 T :=
      intervalIntegrable_finset_sum' _ fun r _ ↦
        (intervalIntegrable_eiyTransitionProb hlam hmu halpha hnu r s' hT).const_mul _
    exact hsum_int.continuousOn_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ v in (0 : ℝ)..t, g v) (Set.Ici 0) :=
    continuousOn_primitive_Ici hg_int
  have hrhs_cont : ContinuousOn (fun t : ℝ ↦ eiyJumpProb lam mu alpha nu 0 t s s' +
      Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, g v) (Set.Ici 0) :=
    (continuous_eiyJumpProb lam mu alpha nu 0 s s').continuousOn.add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hprim)
  exact hrhs_cont.congr fun t ht ↦
    eiyTransitionProb_backward_integral hlam hmu halpha hnu ht s s'

/-- Right-hand / on-$[0,\infty)$ backward Kolmogorov derivative for `eiyTransitionProb`. -/
theorem hasDerivWithinAt_eiyTransitionProb_backward {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    HasDerivWithinAt (fun u : ℝ ↦ eiyTransitionProb lam mu alpha nu u s s')
      (∑ r ∈ eiyRateSupport s,
        eiyRateMatrix lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu t r s')
      (Set.Ici 0) t := by
  set q := eiyExitRate lam mu alpha nu s
  set g : ℝ → ℝ := fun v ↦ Real.exp (q * v) *
    ∑ r ∈ eiyRateSupport s,
      eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu v r s'
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_finset_sum' _ fun r _ ↦
        continuousOn_const.mul (continuousOn_eiyTransitionProb hlam hmu halpha hnu r s'))
  have hprim := hasDerivWithinAt_primitive_Ici hg_cont ht
  have h0 : HasDerivWithinAt (fun u : ℝ ↦ eiyJumpProb lam mu alpha nu 0 u s s')
      (-q * eiyJumpProb lam mu alpha nu 0 t s s') (Set.Ici 0) t :=
    (hasDerivAt_eiyJumpProb_zero lam mu alpha nu t s s').hasDerivWithinAt
  have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-(q * u)))
      (-q * Real.exp (-(q * t))) (Set.Ici 0) t :=
    (hasDerivAt_exp_neg_mul' q t).hasDerivWithinAt
  have hcomb := h0.add (hexp.mul hprim)
  have hcongr : Set.EqOn (fun u ↦ eiyTransitionProb lam mu alpha nu u s s')
      (fun u ↦ eiyJumpProb lam mu alpha nu 0 u s s' +
        Real.exp (-(q * u)) * ∫ v in (0 : ℝ)..u, g v) (Set.Ici 0) :=
    fun u hu ↦ eiyTransitionProb_backward_integral hlam hmu halpha hnu hu s s'
  refine (hcomb.congr hcongr (hcongr ht)).congr_deriv ?_
  have hback := eiyTransitionProb_backward_integral hlam hmu halpha hnu ht s s'
  have hcancel : Real.exp (-(q * t)) * g t =
      ∑ r ∈ eiyRateSupport s,
        eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu t r s' := by
    simp only [g, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hself : s ∈ eiyRateSupport s := by simp [mem_eiyRateSupport]
  have hsplit : ∑ r ∈ eiyRateSupport s,
      eiyRateMatrix lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu t r s' =
      -q * eiyTransitionProb lam mu alpha nu t s s' +
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu t r s' := by
    rw [← Finset.sum_erase_add _ _ hself]
    have hdiag : eiyRateMatrix lam mu alpha nu s s = -q := by
      simp [q, eiyExitRate_def, eiyRateMatrix_self]
    rw [hdiag, add_comm]
    congr 1
    rw [← Finset.sum_erase_add _ _ hself, eiyOffRate_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : r ≠ s := (Finset.mem_erase.mp hr).1
    rw [eiyOffRate_def]; simp [hne]
  rw [hsplit, hback, ← hcancel]
  ring

/-- Backward Kolmogorov differential equation for `eiyTransitionProb` at every $t > 0$. -/
theorem hasDerivAt_eiyTransitionProb_backward {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 < t) (s s' : ℕ × ℕ × ℕ) :
    HasDerivAt (fun u : ℝ ↦ eiyTransitionProb lam mu alpha nu u s s')
      (∑ r ∈ eiyRateSupport s,
        eiyRateMatrix lam mu alpha nu s r * eiyTransitionProb lam mu alpha nu t r s') t :=
  (hasDerivWithinAt_eiyTransitionProb_backward hlam hmu halpha hnu ht.le s s').hasDerivAt
    (Ici_mem_nhds ht)

/-- Appendix A.1 infinitesimal right-derivative expansion at $t = 0$:
$\lim_{h \to 0^+} \frac{p_h(s, s') - \mathbf{1}_{s'=s}}{h} = \tilde{Q}_{s, s'}$. -/
theorem hasDerivWithinAt_eiyTransitionProb_zero {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (s s' : ℕ × ℕ × ℕ) :
    HasDerivWithinAt (fun u : ℝ ↦ eiyTransitionProb lam mu alpha nu u s s')
      (eiyRateMatrix lam mu alpha nu s s') (Set.Ici 0) 0 := by
  have h := hasDerivWithinAt_eiyTransitionProb_backward hlam hmu halpha hnu le_rfl s s'
  refine h.congr_deriv ?_
  simp_rw [eiyTransitionProb_zero, mul_ite, mul_one, mul_zero]
  by_cases hmem : s' ∈ eiyRateSupport s
  · rw [Finset.sum_eq_single s' (fun r _ hr ↦ by simp [Ne.symm hr]) (fun h ↦ (h hmem).elim)]
    simp
  · rw [Finset.sum_eq_zero (fun r hr ↦ by
      have : s' ≠ r := fun heq ↦ hmem (heq ▸ hr)
      simp [this]), eiyRateMatrix_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hmem]

/-- **Lemma 1 (`\label{lemma2.1}`, Eq. (2.2))**: The minimal transition probabilities
$p_{(e,i),(e',i',y)}(t) = \mathrm{eiyTransitionProb}(t, (e, i, 0), (e', i', y))$ satisfy
`IsEIYBackwardKolmogorovSolution`: the repaired Dirac initial condition at $t = 0$, vanishing for
$i > i' + y$, and the backward Kolmogorov ODE Eq. (2.2) for all $t > 0$ and $i \le i' + y$. -/
theorem isEIYBackwardKolmogorovSolution_eiyTransitionProb {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) :
    IsEIYBackwardKolmogorovSolution lam mu alpha nu
      (fun t s s' ↦ eiyTransitionProb lam mu alpha nu t (s.1, s.2, 0) s') := by
  rw [isEIYBackwardKolmogorovSolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s s'
    rw [eiyTransitionProb_zero, eiyInitialCondition_eq_ite]
  · intro t _ e i e' i' y hgt
    exact eiyTransitionProb_eq_zero_of_gt lam mu alpha nu t (by omega)
  · intro t ht e i e' i' y _
    have hderiv :=
      hasDerivAt_eiyTransitionProb_backward hlam hmu halpha hnu ht (e, i, 0) (e', i', y)
    refine hderiv.congr_deriv ?_
    rw [eiyBackwardKolmogorovRHS_eq_sum_eiyRateMatrix]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases r with ⟨re, ri, ry⟩
    by_cases hle : ry ≤ y
    · simp only [hle, ↓reduceIte]
      have hshift := eiyTransitionProb_add_isolated lam mu alpha nu t re ri 0 e' i' (y - ry) ry
      simp only [zero_add, Nat.sub_add_cancel hle] at hshift
      rw [hshift]
    · simp only [hle, ↓reduceIte]
      rw [eiyTransitionProb_eq_zero_of_isolated_gt lam mu alpha nu t (by omega), mul_zero]

/-! ### Forward Integral Equation and Forward Kolmogorov ODE for `eiyTransitionProb` -/

private theorem eiyPartialProb_forward_integral (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ)
    (s s' : ℕ × ℕ × ℕ) :
    eiyPartialProb lam mu alpha nu (N + 1) t s s' =
      eiyJumpProb lam mu alpha nu 0 t s s' +
        Real.exp (-(eiyExitRate lam mu alpha nu s' * t)) *
          ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s' * v) *
            ∑ r ∈ eiyInSupport s',
              eiyPartialProb lam mu alpha nu N v s r * eiyOffRate lam mu alpha nu r s' := by
  rw [eiyPartialProb_def, Finset.sum_range_succ', add_comm]
  congr 1
  simp_rw [eiyJumpProb_forward_integral, ← Finset.mul_sum]
  congr 1
  have hint : ∀ n ∈ Finset.range (N + 1),
      IntervalIntegrable (fun v ↦ Real.exp (eiyExitRate lam mu alpha nu s' * v) *
        ∑ r ∈ eiyInSupport s',
          eiyJumpProb lam mu alpha nu n v s r * eiyOffRate lam mu alpha nu r s')
        volume 0 t := fun n _ ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_finset_sum' _ fun r _ ↦
        (continuous_eiyJumpProb lam mu alpha nu n s r).mul continuous_const)).intervalIntegrable 0 t
  rw [← intervalIntegral_finset_sum' (Finset.range (N + 1)) hint]
  congr 1; ext v
  simp_rw [eiyPartialProb_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact forward Duhamel integral equation for `eiyTransitionProb` on $[0, \infty)$. -/
theorem eiyTransitionProb_forward_integral {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    eiyTransitionProb lam mu alpha nu t s s' =
      eiyJumpProb lam mu alpha nu 0 t s s' +
        Real.exp (-(eiyExitRate lam mu alpha nu s' * t)) *
          ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s' * v) *
            ∑ r ∈ eiyInSupport s',
              eiyTransitionProb lam mu alpha nu v s r * eiyOffRate lam mu alpha nu r s' := by
  set q' := eiyExitRate lam mu alpha nu s'
  have hq' : 0 ≤ q' := eiyExitRate_nonneg hlam hmu halpha hnu s'
  set M := ∑ r ∈ eiyInSupport s', eiyOffRate lam mu alpha nu r s'
  have hlhs : Tendsto (fun N ↦ eiyPartialProb lam mu alpha nu (N + 1) t s s') atTop
      (𝓝 (eiyTransitionProb lam mu alpha nu t s s')) :=
    (tendsto_eiyPartialProb hlam hmu halpha hnu ht s s').comp (tendsto_add_atTop_nat 1)
  have hint : Tendsto (fun N ↦ ∫ v in (0 : ℝ)..t, Real.exp (q' * v) *
      ∑ r ∈ eiyInSupport s',
        eiyPartialProb lam mu alpha nu N v s r * eiyOffRate lam mu alpha nu r s') atTop
      (𝓝 (∫ v in (0 : ℝ)..t, Real.exp (q' * v) *
        ∑ r ∈ eiyInSupport s',
          eiyTransitionProb lam mu alpha nu v s r * eiyOffRate lam mu alpha nu r s')) := by
    refine intervalIntegral_tendsto_of_bound (C := Real.exp (q' * t) * M) ht (fun N ↦ ?_)
      (fun N v hv ↦ ?_) (fun v hv ↦ ?_)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_finset_sum' _ fun r _ ↦
          (continuous_eiyPartialProb lam mu alpha nu N s r).mul continuous_const)
    · have hv0 : 0 ≤ v := hv.1.le
      have hsum_nn : 0 ≤ ∑ r ∈ eiyInSupport s',
          eiyPartialProb lam mu alpha nu N v s r * eiyOffRate lam mu alpha nu r s' :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg
          (by rw [eiyPartialProb_def]; exact Finset.sum_nonneg fun n _ ↦
            eiyJumpProb_nonneg hlam hmu halpha hnu n hv0 s r)
          (eiyOffRate_nonneg hlam hmu halpha hnu r s')
      have hnn : 0 ≤ Real.exp (q' * v) * ∑ r ∈ eiyInSupport s',
          eiyPartialProb lam mu alpha nu N v s r * eiyOffRate lam mu alpha nu r s' :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) hsum_nn
      rw [Real.norm_of_nonneg hnn]
      have hsum_le : ∑ r ∈ eiyInSupport s',
          eiyPartialProb lam mu alpha nu N v s r * eiyOffRate lam mu alpha nu r s' ≤ M := by
        calc
          _ ≤ ∑ r ∈ eiyInSupport s', 1 * eiyOffRate lam mu alpha nu r s' :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
              (eiyPartialProb_le_one hlam hmu halpha hnu N hv0 s r)
              (eiyOffRate_nonneg hlam hmu halpha hnu r s')
          _ = M := by simp [M]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hq')) hsum_le
        hsum_nn (le_of_lt (Real.exp_pos _))
    · refine tendsto_const_nhds.mul (tendsto_finset_sum' _ fun r _ ↦ ?_)
      exact (tendsto_eiyPartialProb hlam hmu halpha hnu hv.1.le s r).mul_const _
  have hrhs := (tendsto_const_nhds (x := eiyJumpProb lam mu alpha nu 0 t s s')).add
    ((tendsto_const_nhds (x := Real.exp (-(q' * t)))).mul hint)
  have heq : (fun N ↦ eiyPartialProb lam mu alpha nu (N + 1) t s s') =
      fun N ↦ eiyJumpProb lam mu alpha nu 0 t s s' +
        Real.exp (-(q' * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q' * v) *
          ∑ r ∈ eiyInSupport s',
            eiyPartialProb lam mu alpha nu N v s r * eiyOffRate lam mu alpha nu r s' := by
    ext N; exact eiyPartialProb_forward_integral lam mu alpha nu N t s s'
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Forward Kolmogorov derivative for `eiyTransitionProb` on $[0, \infty)$. -/
theorem hasDerivWithinAt_eiyTransitionProb_forward {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s s' : ℕ × ℕ × ℕ) :
    HasDerivWithinAt (fun u : ℝ ↦ eiyTransitionProb lam mu alpha nu u s s')
      (∑ r ∈ eiyInSupport s',
        eiyTransitionProb lam mu alpha nu t s r * eiyRateMatrix lam mu alpha nu r s')
      (Set.Ici 0) t := by
  set q' := eiyExitRate lam mu alpha nu s'
  set g : ℝ → ℝ := fun v ↦ Real.exp (q' * v) *
    ∑ r ∈ eiyInSupport s',
      eiyTransitionProb lam mu alpha nu v s r * eiyOffRate lam mu alpha nu r s'
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_finset_sum' _ fun r _ ↦
        (continuousOn_eiyTransitionProb hlam hmu halpha hnu s r).mul continuousOn_const)
  have hprim := hasDerivWithinAt_primitive_Ici hg_cont ht
  have h0 : HasDerivWithinAt (fun u : ℝ ↦ eiyJumpProb lam mu alpha nu 0 u s s')
      (-q' * eiyJumpProb lam mu alpha nu 0 t s s') (Set.Ici 0) t := by
    have h0' := (hasDerivAt_eiyJumpProb_zero lam mu alpha nu t s s').hasDerivWithinAt
      (s := Set.Ici 0)
    refine h0'.congr_deriv ?_
    rw [eiyJumpProb_zero]
    split_ifs with heq
    · subst heq; rfl
    · simp
  have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-(q' * u)))
      (-q' * Real.exp (-(q' * t))) (Set.Ici 0) t :=
    (hasDerivAt_exp_neg_mul' q' t).hasDerivWithinAt
  have hcomb := h0.add (hexp.mul hprim)
  have hcongr : Set.EqOn (fun u ↦ eiyTransitionProb lam mu alpha nu u s s')
      (fun u ↦ eiyJumpProb lam mu alpha nu 0 u s s' +
        Real.exp (-(q' * u)) * ∫ v in (0 : ℝ)..u, g v) (Set.Ici 0) :=
    fun u hu ↦ eiyTransitionProb_forward_integral hlam hmu halpha hnu hu s s'
  refine (hcomb.congr hcongr (hcongr ht)).congr_deriv ?_
  have hfwd := eiyTransitionProb_forward_integral hlam hmu halpha hnu ht s s'
  have hcancel : Real.exp (-(q' * t)) * g t =
      ∑ r ∈ eiyInSupport s',
        eiyTransitionProb lam mu alpha nu t s r * eiyOffRate lam mu alpha nu r s' := by
    simp only [g, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hsplit : ∑ r ∈ eiyInSupport s',
      eiyTransitionProb lam mu alpha nu t s r * eiyRateMatrix lam mu alpha nu r s' =
      -q' * eiyTransitionProb lam mu alpha nu t s s' +
        ∑ r ∈ eiyInSupport s',
          eiyTransitionProb lam mu alpha nu t s r * eiyOffRate lam mu alpha nu r s' := by
    have hself : s' ∈ eiyInSupport s' := by simp [mem_eiyInSupport]
    rw [← Finset.sum_erase_add _ _ hself]
    have hdiag : eiyRateMatrix lam mu alpha nu s' s' = -q' := by
      simp [q', eiyExitRate_def, eiyRateMatrix_self]
    rw [hdiag, add_comm]
    have hmul : eiyTransitionProb lam mu alpha nu t s s' * -q' =
        -q' * eiyTransitionProb lam mu alpha nu t s s' := by ring
    rw [hmul]
    congr 1
    rw [← Finset.sum_erase_add _ _ hself, eiyOffRate_self, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : s' ≠ r := (Finset.mem_erase.mp hr).1.symm
    rw [eiyOffRate_def]; simp [hne]
  rw [hsplit, hfwd, ← hcancel]
  ring

/-- Forward Kolmogorov differential equation for `eiyTransitionProb` at every $t > 0$. -/
theorem hasDerivAt_eiyTransitionProb_forward {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 < t) (s s' : ℕ × ℕ × ℕ) :
    HasDerivAt (fun u : ℝ ↦ eiyTransitionProb lam mu alpha nu u s s')
      (∑ r ∈ eiyInSupport s',
        eiyTransitionProb lam mu alpha nu t s r * eiyRateMatrix lam mu alpha nu r s') t :=
  (hasDerivWithinAt_eiyTransitionProb_forward hlam hmu halpha hnu ht.le s s').hasDerivAt
    (Ici_mem_nhds ht)

/-! ### Honesty (Non-Explosion) via Finite-Box Parabolic Maximum Principle -/

private noncomputable def eiyPartialRowSum (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ)
    (s : ℕ × ℕ × ℕ) : ℝ :=
  ∑ s' ∈ eiyStateBox (eiyTotal s + N), eiyPartialProb lam mu alpha nu N t s s'

private theorem eiyPartialRowSum_eq_sum_box (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ)
    (s : ℕ × ℕ × ℕ) {B : ℕ} (hB : eiyTotal s + N ≤ B) :
    eiyPartialRowSum lam mu alpha nu N t s =
      ∑ s' ∈ eiyStateBox B, eiyPartialProb lam mu alpha nu N t s s' := by
  rw [eiyPartialRowSum]
  have hsub : eiyStateBox (eiyTotal s + N) ⊆ eiyStateBox B := fun r hr ↦ by
    rcases r with ⟨e, i, y⟩
    simp only [eiyStateBox_def, Finset.mem_product, Finset.mem_range] at hr ⊢
    omega
  exact Finset.sum_subset hsub fun s' _ hs' ↦
    eiyPartialProb_eq_zero_of_notMem_box lam mu alpha nu N t le_rfl hs'

private theorem eiyPartialRowSum_succ_eq (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ)
    (s : ℕ × ℕ × ℕ) :
    eiyPartialRowSum lam mu alpha nu (N + 1) t s =
      Real.exp (-(eiyExitRate lam mu alpha nu s * t)) +
        Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
          ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) *
            ∑ r ∈ eiyRateSupport s,
              eiyOffRate lam mu alpha nu s r * eiyPartialRowSum lam mu alpha nu N v r := by
  set B := eiyTotal s + (N + 1)
  set q := eiyExitRate lam mu alpha nu s
  rw [eiyPartialRowSum]
  simp_rw [eiyPartialProb_succ_eq, Finset.sum_add_distrib]
  congr 1
  · simp only [eiyJumpProb_zero]
    rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs'])
      (fun hs ↦ (hs (mem_eiyStateBox_of_total_le (by omega))).elim)]
    simp [q]
  · rw [← Finset.mul_sum]
    congr 1
    have hint : ∀ s' ∈ eiyStateBox B,
        IntervalIntegrable (fun v ↦ Real.exp (q * v) *
          ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s')
          volume 0 t := fun s' _ ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_finset_sum' _ fun r _ ↦
          continuous_const.mul
            (continuous_eiyPartialProb lam mu alpha nu N r s'))).intervalIntegrable 0 t
    rw [← intervalIntegral_finset_sum' (eiyStateBox B) hint]
    congr 1; ext v
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrate : eiyOffRate lam mu alpha nu s r = 0
    · simp [hrate]
    · have hne : eiyRateMatrix lam mu alpha nu s r ≠ 0 := by
        rw [eiyOffRate_def] at hrate; split_ifs at hrate with h <;> simp_all
      have hrB : eiyTotal r + N ≤ B := by
        rcases s with ⟨se, si, sy⟩; rcases r with ⟨re, ri, ry⟩
        have htot := (total_le_of_eiyRateMatrix_ne_zero hne).2
        simp only [eiyTotal_apply, B] at htot ⊢; omega
      rw [eiyPartialRowSum_eq_sum_box lam mu alpha nu N v r hrB, Finset.mul_sum, Finset.mul_sum]

private theorem tendsto_eiyPartialRowSum {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    Tendsto (fun N ↦ eiyPartialRowSum lam mu alpha nu N t s) atTop
      (𝓝 (∑' s', eiyTransitionProb lam mu alpha nu t s s')) := by
  have hmono : Monotone (fun N ↦ eiyPartialRowSum lam mu alpha nu N t s) := by
    intro m n hmn
    dsimp only
    rw [eiyPartialRowSum_eq_sum_box lam mu alpha nu m t s
      (by omega : eiyTotal s + m ≤ eiyTotal s + n), eiyPartialRowSum]
    refine Finset.sum_le_sum fun s' _ ↦ ?_
    simp only [eiyPartialProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmn))
      fun k _ _ ↦ eiyJumpProb_nonneg hlam hmu halpha hnu k ht s s'
  have hbdd : ∀ N, eiyPartialRowSum lam mu alpha nu N t s ≤
      ∑' s', eiyTransitionProb lam mu alpha nu t s s' := fun N ↦ by
    rw [eiyPartialRowSum]
    calc
      _ ≤ ∑ s' ∈ eiyStateBox (eiyTotal s + N), eiyTransitionProb lam mu alpha nu t s s' :=
        Finset.sum_le_sum fun s' _ ↦
          eiyPartialProb_le_eiyTransitionProb hlam hmu halpha hnu N ht s s'
      _ ≤ ∑' s', eiyTransitionProb lam mu alpha nu t s s' :=
        (summable_eiyTransitionProb hlam hmu halpha hnu ht s).sum_le_tsum _
          (fun r _ ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu ht s r)
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun N ↦ eiyPartialRowSum lam mu alpha nu N t s) atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciSup hmono ⟨∑' s', eiyTransitionProb lam mu alpha nu t s s',
      Set.forall_mem_range.mpr hbdd⟩⟩
  have hL_le : L ≤ ∑' s', eiyTransitionProb lam mu alpha nu t s s' :=
    le_of_tendsto hL (Eventually.of_forall hbdd)
  have hL_ge : ∑' s', eiyTransitionProb lam mu alpha nu t s s' ≤ L := by
    refine (summable_eiyTransitionProb hlam hmu halpha hnu ht s).tsum_le_of_sum_le fun F ↦ ?_
    have hF_tend : Tendsto (fun N ↦ ∑ s' ∈ F, eiyPartialProb lam mu alpha nu N t s s') atTop
        (𝓝 (∑ s' ∈ F, eiyTransitionProb lam mu alpha nu t s s')) :=
      tendsto_finset_sum' F fun s' _ ↦ tendsto_eiyPartialProb hlam hmu halpha hnu ht s s'
    refine le_of_tendsto_of_tendsto hF_tend hL (Eventually.of_forall fun N ↦ ?_)
    dsimp only
    set B := max (eiyTotal s + N) (F.sup eiyTotal)
    have hsub : F ⊆ eiyStateBox B := fun s' hs' ↦
      mem_eiyStateBox_of_total_le ((Finset.le_sup (f := eiyTotal) hs').trans (le_max_right _ _))
    rw [eiyPartialRowSum_eq_sum_box lam mu alpha nu N t s (le_max_left _ _)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by
      rw [eiyPartialProb_def]
      exact Finset.sum_nonneg fun k _ ↦ eiyJumpProb_nonneg hlam hmu halpha hnu k ht s r
  rwa [le_antisymm hL_le hL_ge] at hL

private theorem eiyDefect_integral_eq {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    (1 - ∑' s', eiyTransitionProb lam mu alpha nu t s s') =
      Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
        ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) *
          ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
            (1 - ∑' s', eiyTransitionProb lam mu alpha nu v r s') := by
  set q := eiyExitRate lam mu alpha nu s
  have hq : 0 ≤ q := eiyExitRate_nonneg hlam hmu halpha hnu s
  have hrow_eq : ∑' s', eiyTransitionProb lam mu alpha nu t s s' =
      Real.exp (-(q * t)) + Real.exp (-(q * t)) *
        ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
          ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
            (∑' s', eiyTransitionProb lam mu alpha nu v r s') := by
    have hlhs := (tendsto_eiyPartialRowSum hlam hmu halpha hnu ht s).comp (tendsto_add_atTop_nat 1)
    have hint : Tendsto (fun N ↦ ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyPartialRowSum lam mu alpha nu N v r) atTop
        (𝓝 (∫ v in (0 : ℝ)..t, Real.exp (q * v) *
          ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
            (∑' s', eiyTransitionProb lam mu alpha nu v r s'))) := by
      refine intervalIntegral_tendsto_of_bound (C := Real.exp (q * t) * q) ht (fun N ↦ ?_)
        (fun N v hv ↦ ?_) (fun v hv ↦ ?_)
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_finset_sum' _ fun r _ ↦ continuous_const.mul
            (continuous_finset_sum' _ fun s' _ ↦ continuous_eiyPartialProb lam mu alpha nu N r s'))
      · have hv0 : 0 ≤ v := hv.1.le
        have hsum_nn : 0 ≤ ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyPartialRowSum lam mu alpha nu N v r :=
          Finset.sum_nonneg fun r _ ↦ mul_nonneg (eiyOffRate_nonneg hlam hmu halpha hnu s r)
            (Finset.sum_nonneg fun s' _ ↦ by
              rw [eiyPartialProb_def]
              exact Finset.sum_nonneg fun n _ ↦ eiyJumpProb_nonneg hlam hmu halpha hnu n hv0 r s')
        have hnn : 0 ≤ Real.exp (q * v) * ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyPartialRowSum lam mu alpha nu N v r :=
          mul_nonneg (le_of_lt (Real.exp_pos _)) hsum_nn
        rw [Real.norm_of_nonneg hnn]
        have hsum_le : ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyPartialRowSum lam mu alpha nu N v r ≤ q := by
          calc
            _ ≤ ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1 :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                (sum_eiyPartialProb_le_one hlam hmu halpha hnu N hv0 r _ le_rfl)
                (eiyOffRate_nonneg hlam hmu halpha hnu s r)
            _ = q := by simp_rw [mul_one]; exact sum_eiyOffRate_eiyRateSupport lam mu alpha nu s
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hq)) hsum_le
          hsum_nn (le_of_lt (Real.exp_pos _))
      · refine tendsto_const_nhds.mul (tendsto_finset_sum' _ fun r _ ↦ ?_)
        exact tendsto_const_nhds.mul (tendsto_eiyPartialRowSum hlam hmu halpha hnu hv.1.le r)
    have hrhs := (tendsto_const_nhds (x := Real.exp (-(q * t)))).add
      ((tendsto_const_nhds (x := Real.exp (-(q * t)))).mul hint)
    have heq : ((fun N ↦ eiyPartialRowSum lam mu alpha nu N t s) ∘ fun a ↦ a + 1) =
        fun N ↦ Real.exp (-(q * t)) + Real.exp (-(q * t)) *
          ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
            ∑ r ∈ eiyRateSupport s,
              eiyOffRate lam mu alpha nu s r * eiyPartialRowSum lam mu alpha nu N v r := by
      ext N; exact eiyPartialRowSum_succ_eq lam mu alpha nu N t s
    rw [heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hone : (1 : ℝ) = Real.exp (-(q * t)) + Real.exp (-(q * t)) *
      ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1 := by
    simp_rw [mul_one, sum_eiyOffRate_eiyRateSupport]
    have hftc : ∫ v in (0 : ℝ)..t, Real.exp (q * v) * q = Real.exp (q * t) - 1 := by
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u ↦ Real.exp (q * u)) (Real.exp (q * v) * q) v := fun v _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id v).const_mul q).exp
      have hc : IntervalIntegrable (fun v ↦ Real.exp (q * v) * q) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable 0 t
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc
    rw [hftc]
    calc
      (1 : ℝ) = Real.exp (-(q * t)) * Real.exp (q * t) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = Real.exp (-(q * t)) + Real.exp (-(q * t)) * (Real.exp (q * t) - 1) := by ring
  have hint_sub : (∫ v in (0 : ℝ)..t, Real.exp (q * v) *
      ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1) -
      (∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (∑' s', eiyTransitionProb lam mu alpha nu v r s')) =
      ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (1 - ∑' s', eiyTransitionProb lam mu alpha nu v r s') := by
    have h1_int : IntervalIntegrable (fun v ↦ Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 t
    have h2_int : IntervalIntegrable (fun v ↦ Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (∑' s', eiyTransitionProb lam mu alpha nu v r s')) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr ?_
      have hm : AEStronglyMeasurable (fun v ↦ Real.exp (q * v) *
          ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
            (∑' s', eiyTransitionProb lam mu alpha nu v r s')) (volume.restrict (Set.Ioc 0 t)) :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun N ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_finset_sum' _ fun r _ ↦ continuous_const.mul
              (continuous_finset_sum' _ fun s' _ ↦
                continuous_eiyPartialProb lam mu alpha nu N r s'))).aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦
            tendsto_const_nhds.mul (tendsto_finset_sum' _ fun r _ ↦
              tendsto_const_nhds.mul (tendsto_eiyPartialRowSum hlam hmu halpha hnu hv.1.le r))))
      refine Integrable.mono' (integrable_const (Real.exp (q * t) * q)) hm ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ ?_)
      have hsum_nn : 0 ≤ ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (∑' s', eiyTransitionProb lam mu alpha nu v r s') :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (eiyOffRate_nonneg hlam hmu halpha hnu s r)
          (tsum_nonneg fun s' ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hv.1.le r s')
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hsum_nn)]
      have hsum_le : ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (∑' s', eiyTransitionProb lam mu alpha nu v r s') ≤ q := by
        calc
          _ ≤ ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1 :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (tsum_eiyTransitionProb_le_one hlam hmu halpha hnu hv.1.le r)
              (eiyOffRate_nonneg hlam hmu halpha hnu s r)
          _ = q := by simp_rw [mul_one]; exact sum_eiyOffRate_eiyRateSupport lam mu alpha nu s
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hq)) hsum_le
        hsum_nn (le_of_lt (Real.exp_pos _))
    rw [← intervalIntegral.integral_sub h1_int h2_int]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
  calc
    1 - ∑' s', eiyTransitionProb lam mu alpha nu t s s'
        = (Real.exp (-(q * t)) + Real.exp (-(q * t)) *
            ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
              ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1) -
          (Real.exp (-(q * t)) + Real.exp (-(q * t)) *
            ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
              ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
                (∑' s', eiyTransitionProb lam mu alpha nu v r s')) := by
      conv_lhs => rw [hone, hrow_eq]
    _ = Real.exp (-(q * t)) *
          ((∫ v in (0 : ℝ)..t, Real.exp (q * v) *
              ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1) -
           (∫ v in (0 : ℝ)..t, Real.exp (q * v) *
              ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
                (∑' s', eiyTransitionProb lam mu alpha nu v r s'))) := by ring
    _ = _ := by rw [hint_sub]

private theorem continuousOn_eiyDefect {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (s : ℕ × ℕ × ℕ) :
    ContinuousOn (fun t : ℝ ↦ 1 - ∑' s', eiyTransitionProb lam mu alpha nu t s s') (Set.Ici 0) := by
  set q := eiyExitRate lam mu alpha nu s
  have hq : 0 ≤ q := eiyExitRate_nonneg hlam hmu halpha hnu s
  set g : ℝ → ℝ := fun v ↦ Real.exp (q * v) *
    ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
      (1 - ∑' s', eiyTransitionProb lam mu alpha nu v r s')
  have hg_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T := by
    intro T hT
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    have hm : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_finset_sum' _ fun r _ ↦ continuous_const.mul
            (continuous_const.sub (continuous_finset_sum' _ fun s' _ ↦
              continuous_eiyPartialProb lam mu alpha nu N r s')))).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦
          tendsto_const_nhds.mul (tendsto_finset_sum' _ fun r _ ↦
            tendsto_const_nhds.mul (tendsto_const_nhds.sub
              (tendsto_eiyPartialRowSum hlam hmu halpha hnu hv.1.le r)))))
    refine Integrable.mono' (integrable_const (Real.exp (q * T) * q)) hm ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun v hv ↦ ?_)
    have hv0 : 0 ≤ v := hv.1.le
    have hsum_nn : 0 ≤ ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
        (1 - ∑' s', eiyTransitionProb lam mu alpha nu v r s') :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (eiyOffRate_nonneg hlam hmu halpha hnu s r)
        (sub_nonneg.mpr (tsum_eiyTransitionProb_le_one hlam hmu halpha hnu hv0 r))
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hsum_nn)]
    have hsum_le : ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
        (1 - ∑' s', eiyTransitionProb lam mu alpha nu v r s') ≤ q := by
      calc
        _ ≤ ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * 1 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (by
              have hts : (0 : ℝ) ≤ ∑' s', eiyTransitionProb lam mu alpha nu v r s' :=
                tsum_nonneg fun s' ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hv0 r s'
              linarith)
            (eiyOffRate_nonneg hlam hmu halpha hnu s r)
        _ = q := by simp_rw [mul_one]; exact sum_eiyOffRate_eiyRateSupport lam mu alpha nu s
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hq)) hsum_le
      hsum_nn (le_of_lt (Real.exp_pos _))
  have hprim := continuousOn_primitive_Ici hg_int
  have hrhs : ContinuousOn (fun t : ℝ ↦ Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, g v)
      (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hprim
  exact hrhs.congr fun t ht ↦ eiyDefect_integral_eq hlam hmu halpha hnu ht s

private theorem hasDerivAt_eiyDefect {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 < t) (s : ℕ × ℕ × ℕ) :
    HasDerivAt (fun u : ℝ ↦ 1 - ∑' s', eiyTransitionProb lam mu alpha nu u s s')
      (-eiyExitRate lam mu alpha nu s * (1 - ∑' s', eiyTransitionProb lam mu alpha nu t s s') +
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (1 - ∑' s', eiyTransitionProb lam mu alpha nu t r s')) t := by
  set q := eiyExitRate lam mu alpha nu s
  set g : ℝ → ℝ := fun v ↦ Real.exp (q * v) *
    ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
      (1 - ∑' s', eiyTransitionProb lam mu alpha nu v r s')
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_finset_sum' _ fun r _ ↦
        continuousOn_const.mul (continuousOn_eiyDefect hlam hmu halpha hnu r))
  have hprim := hasDerivWithinAt_primitive_Ici hg_cont ht.le
  have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-(q * u)))
      (-q * Real.exp (-(q * t))) (Set.Ici 0) t :=
    (hasDerivAt_exp_neg_mul' q t).hasDerivWithinAt
  have hcomb := hexp.mul hprim
  have hcongr : Set.EqOn (fun u ↦ 1 - ∑' s', eiyTransitionProb lam mu alpha nu u s s')
      (fun u ↦ Real.exp (-(q * u)) * ∫ v in (0 : ℝ)..u, g v) (Set.Ici 0) :=
    fun u hu ↦ eiyDefect_integral_eq hlam hmu halpha hnu hu s
  have hwithin : HasDerivWithinAt (fun u : ℝ ↦ 1 - ∑' s', eiyTransitionProb lam mu alpha nu u s s')
      (-q * (1 - ∑' s', eiyTransitionProb lam mu alpha nu t s s') +
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (1 - ∑' s', eiyTransitionProb lam mu alpha nu t r s')) (Set.Ici 0) t := by
    refine (hcomb.congr hcongr (hcongr ht.le)).congr_deriv ?_
    have hdef := eiyDefect_integral_eq hlam hmu halpha hnu ht.le s
    have hcancel : Real.exp (-(q * t)) * g t =
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (1 - ∑' s', eiyTransitionProb lam mu alpha nu t r s') := by
      simp only [g, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hdef, ← hcancel]; ring
  exact hwithin.hasDerivAt (Ici_mem_nhds ht)

private theorem deriv_nonneg_of_max_on_Icc {f : ℝ → ℝ} {f' t₀ T : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hmax : ∀ t ∈ Set.Icc 0 T, f t ≤ f t₀)
    (hderiv : HasDerivAt f f' t₀) : 0 ≤ f' := by
  have htend : Tendsto (fun x ↦ (x - t₀)⁻¹ * (f x - f t₀)) (𝓝[<] t₀) (𝓝 f') := by
    have hsub : Set.Iio t₀ ⊆ {t₀}ᶜ := fun x (hx : x < t₀) ↦ ne_of_lt hx
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono t₀ hsub)
    refine h.congr' (Eventually.of_forall fun x ↦ ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hev : ∀ᶠ x in 𝓝[<] t₀, 0 ≤ (x - t₀)⁻¹ * (f x - f t₀) := by
    filter_upwards [Ioo_mem_nhdsLT ht₀.1] with x hx
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hx.2.le))
      (sub_nonpos.mpr (hmax x ⟨hx.1.le, hx.2.le.trans ht₀.2⟩))
  exact ge_of_tendsto htend hev

/-- **Honesty (non-explosion)**: for all non-negative rates and all $t \ge 0$, the minimal
transition probabilities of $(E_t, I_t, Y_{(0,t]})$ sum to $1$. Proved via a finite-box parabolic
maximum principle on the defect $h(t, s) = 1 - \sum_{s'} p_t(s, s')$ damped by the linear Lyapunov
weight $W_1(s) = 1 + e + i + y$. -/
theorem tsum_eiyTransitionProb_eq_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) :
    ∑' s', eiyTransitionProb lam mu alpha nu t s s' = 1 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [eiyTransitionProb_zero]
  set h : ℝ → (ℕ × ℕ × ℕ) → ℝ := fun u r ↦ 1 - ∑' s', eiyTransitionProb lam mu alpha nu u r s'
  suffices hh : h t s ≤ 0 by
    have hge : 0 ≤ h t s :=
      sub_nonneg.mpr (tsum_eiyTransitionProb_le_one hlam hmu halpha hnu ht s)
    linarith [show h t s = 1 - ∑' s', eiyTransitionProb lam mu alpha nu t s s' from rfl]
  set β : ℝ := eiyWeightGrowth 1 lam nu + 1
  have hβ_pos : 0 < β := by
    have := eiyWeightGrowth_nonneg 1 hlam hnu; linarith
  suffices hε : ∀ ε : ℝ, 0 < ε → Real.exp (-(β * t)) * h t s - ε * eiyWeight 1 s ≤ 0 by
    by_contra hpos; push Not at hpos
    set ε := Real.exp (-(β * t)) * h t s / (2 * eiyWeight 1 s)
    have hWpos : 0 < eiyWeight 1 s := eiyWeight_pos 1 s
    have hεpos : 0 < ε := div_pos (mul_pos (Real.exp_pos _) hpos) (by positivity)
    have hle := hε ε hεpos
    have hcalc : ε * eiyWeight 1 s = Real.exp (-(β * t)) * h t s / 2 := by
      dsimp only [ε]; field_simp
    rw [hcalc] at hle
    have hmul : 0 < Real.exp (-(β * t)) * h t s := mul_pos (Real.exp_pos _) hpos
    linarith
  intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε)
  set F := eiyStateBox B
  have hFne : F.Nonempty := ⟨(0, 0, 0), mem_eiyStateBox_of_total_le (by simp)⟩
  set u : ℝ → (ℕ × ℕ × ℕ) → ℝ := fun v r ↦ Real.exp (-(β * v)) * h v r - ε * eiyWeight 1 r
  have hu_out : ∀ v, 0 ≤ v → ∀ r, r ∉ F → u v r < 0 := by
    intro v hv r hr
    have hrB : B < eiyTotal r := by
      by_contra hle; push Not at hle; exact hr (mem_eiyStateBox_of_total_le hle)
    have hWgt : 1 / ε < eiyWeight 1 r := by
      rw [eiyWeight_def, pow_one]
      have hnat : (B : ℝ) < (1 + eiyTotal r : ℕ) := by
        exact_mod_cast (by omega : B < 1 + eiyTotal r)
      linarith
    have hεW : 1 < ε * eiyWeight 1 r := by have := (div_lt_iff₀ hε).mp hWgt; linarith
    have hh_le : h v r ≤ 1 := by
      have hts : (0 : ℝ) ≤ ∑' s', eiyTransitionProb lam mu alpha nu v r s' :=
        tsum_nonneg fun s' ↦ eiyTransitionProb_nonneg hlam hmu halpha hnu hv r s'
      dsimp only [h]; linarith
    have hexp_le : Real.exp (-(β * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hhh : Real.exp (-(β * v)) * h v r ≤ 1 := by
      have hh_nn : 0 ≤ h v r :=
        sub_nonneg.mpr (tsum_eiyTransitionProb_le_one hlam hmu halpha hnu hv r)
      nlinarith [Real.exp_pos (-(β * v))]
    dsimp only [u]; linarith
  have hmax_each : ∀ r ∈ F,
      ∃ t_r ∈ Set.Icc (0 : ℝ) t, ∀ v ∈ Set.Icc (0 : ℝ) t, u v r ≤ u t_r r := by
    intro r _
    have hcont : ContinuousOn (fun v ↦ u v r) (Set.Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
        ((continuousOn_eiyDefect hlam hmu halpha hnu r).mono Set.Icc_subset_Ici_self)).sub
        continuousOn_const
    exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hcont
  choose tmax htmax_mem htmax_ge using hmax_each
  obtain ⟨s₀, hs₀F, hs₀max⟩ :=
    F.exists_max_image (fun r ↦ if hr : r ∈ F then u (tmax r hr) r else 0) hFne
  set t₀ := tmax s₀ hs₀F
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) t := htmax_mem s₀ hs₀F
  have hglobal : ∀ v ∈ Set.Icc (0 : ℝ) t, ∀ r ∈ F, u v r ≤ u t₀ s₀ := by
    intro v hv r hr
    have h1 : u v r ≤ u (tmax r hr) r := htmax_ge r hr v hv
    have h2 := hs₀max r hr
    simp only [hr, hs₀F, ↓reduceDIte] at h2
    exact h1.trans h2
  have hmax_le_zero : u t₀ s₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hlt
      · have hu0 : u 0 s₀ = -ε * eiyWeight 1 s₀ := by
          dsimp only [u, h]; simp [eiyTransitionProb_zero]
        have hneg : u 0 s₀ < 0 := by rw [hu0]; have := eiyWeight_pos 1 s₀; nlinarith
        rw [← h0] at hpos; linarith
      · exact hlt
    have hderiv_u : HasDerivAt (fun v ↦ u v s₀)
        (-β * Real.exp (-(β * t₀)) * h t₀ s₀ +
          Real.exp (-(β * t₀)) * (-eiyExitRate lam mu alpha nu s₀ * h t₀ s₀ +
            ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r * h t₀ r)) t₀ := by
      have h1 := (hasDerivAt_exp_neg_mul' β t₀).mul
        (hasDerivAt_eiyDefect hlam hmu halpha hnu ht₀_pos s₀)
      simpa [u] using h1.sub_const (ε * eiyWeight 1 s₀)
    have hderiv_ge := deriv_nonneg_of_max_on_Icc ⟨ht₀_pos, ht₀_mem.2⟩
      (fun v hv ↦ hglobal v hv s₀ hs₀F) hderiv_u
    have hall_le : ∀ r ∈ eiyRateSupport s₀, u t₀ r ≤ u t₀ s₀ := fun r _ ↦ by
      by_cases hrF : r ∈ F
      · exact hglobal t₀ ht₀_mem r hrF
      · exact (hu_out t₀ ht₀_mem.1 r hrF).le.trans hpos.le
    set q₀ := eiyExitRate lam mu alpha nu s₀
    have hsum_bound : Real.exp (-(β * t₀)) *
        ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r * h t₀ r ≤
        q₀ * (Real.exp (-(β * t₀)) * h t₀ s₀) +
          ε * (eiyWeightGrowth 1 lam nu * eiyWeight 1 s₀) := by
      have h1 : Real.exp (-(β * t₀)) *
          ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r * h t₀ r =
          ∑ r ∈ eiyRateSupport s₀,
            eiyOffRate lam mu alpha nu s₀ r * (Real.exp (-(β * t₀)) * h t₀ r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1]
      have h2 : ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r *
          (Real.exp (-(β * t₀)) * h t₀ r) ≤
          ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r *
            (Real.exp (-(β * t₀)) * h t₀ s₀ + ε * (eiyWeight 1 r - eiyWeight 1 s₀)) := by
        refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_
          (eiyOffRate_nonneg hlam hmu halpha hnu s₀ r)
        have hle := hall_le r hr; dsimp only [u] at hle; linarith
      have h3 : ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r *
          (Real.exp (-(β * t₀)) * h t₀ s₀ + ε * (eiyWeight 1 r - eiyWeight 1 s₀)) =
          q₀ * (Real.exp (-(β * t₀)) * h t₀ s₀) +
            ε * (∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r * eiyWeight 1 r -
              q₀ * eiyWeight 1 s₀) := by
        have hq_eq : ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r = q₀ :=
          sum_eiyOffRate_eiyRateSupport lam mu alpha nu s₀
        calc
          _ = ∑ r ∈ eiyRateSupport s₀,
              (eiyOffRate lam mu alpha nu s₀ r * (Real.exp (-(β * t₀)) * h t₀ s₀) +
                ε * (eiyOffRate lam mu alpha nu s₀ r * eiyWeight 1 r) -
                ε * (eiyOffRate lam mu alpha nu s₀ r * eiyWeight 1 s₀)) :=
            Finset.sum_congr rfl fun r _ ↦ by ring
          _ = (∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r) *
                (Real.exp (-(β * t₀)) * h t₀ s₀) +
              ε * (∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r * eiyWeight 1 r) -
              ε * ((∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r) *
                eiyWeight 1 s₀) := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [hq_eq]; ring
      have h4 := sum_eiyOffRate_mul_eiyWeight_le (mu := mu) (alpha := alpha) hlam hnu 1 s₀
      have h5 : ∑ r ∈ eiyRateSupport s₀, eiyOffRate lam mu alpha nu s₀ r * eiyWeight 1 r -
          q₀ * eiyWeight 1 s₀ ≤ eiyWeightGrowth 1 lam nu * eiyWeight 1 s₀ := by
        dsimp only [q₀]; linarith
      nlinarith
    have hWpos : 0 < eiyWeight 1 s₀ := eiyWeight_pos 1 s₀
    have hu_eq : Real.exp (-(β * t₀)) * h t₀ s₀ = u t₀ s₀ + ε * eiyWeight 1 s₀ := by
      dsimp only [u]; ring
    have hβdiff : β - eiyWeightGrowth 1 lam nu = 1 := by dsimp only [β]; ring
    nlinarith [mul_pos hβ_pos hpos, mul_pos hε hWpos]
  by_cases hsF : s ∈ F
  · exact (hglobal t ⟨ht, le_rfl⟩ s hsF).trans hmax_le_zero
  · exact (hu_out t ht s hsF).le

/-! ### Chapman–Kolmogorov Semigroup Identity -/

/-- Chapman–Kolmogorov semigroup identity for `eiyTransitionProb`: for all $t, u \ge 0$,
$p_{t+u}(x, z) = \sum_{y \in \mathbb{N}^3} p_t(x, y) p_u(y, z)$. -/
theorem eiyTransitionProb_add {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (x z : ℕ × ℕ × ℕ) :
    eiyTransitionProb lam mu alpha nu (t + u) x z =
      ∑' y : ℕ × ℕ × ℕ,
        eiyTransitionProb lam mu alpha nu t x y * eiyTransitionProb lam mu alpha nu u y z := by
  have h1 : ENNReal.ofReal (eiyTransitionProb lam mu alpha nu (t + u) x z) =
      ∑' n : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu n (t + u) x z) := by
    rw [eiyTransitionProb_def, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ eiyJumpProb_nonneg hlam hmu halpha hnu n (add_nonneg ht hu) x z)
      (summable_eiyJumpProb hlam hmu halpha hnu (add_nonneg ht hu) x z)]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu n (t + u) x z) =
      ∑' y : ℕ × ℕ × ℕ, ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal (eiyJumpProb lam mu alpha nu k t x y) *
          ENNReal.ofReal (eiyJumpProb lam mu alpha nu (n - k) u y z) := by
    intro n
    rw [eiyJumpProb_add lam mu alpha nu n t u x z (eiyTotal x + n) le_rfl]
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (eiyJumpProb_nonneg hlam hmu halpha hnu k ht x y)
        (eiyJumpProb_nonneg hlam hmu halpha hnu (n - k) hu y z))]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
      mul_nonneg (eiyJumpProb_nonneg hlam hmu halpha hnu _ ht x y)
        (eiyJumpProb_nonneg hlam hmu halpha hnu _ hu y z))]
    rw [Finset.sum_comm, tsum_eq_sum (s := eiyStateBox (eiyTotal x + n))]
    · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      exact ENNReal.ofReal_mul (eiyJumpProb_nonneg hlam hmu halpha hnu k ht x y)
    · intro y hy
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [eiyJumpProb_eq_zero_of_notMem_box lam mu alpha nu k t (by omega) hy,
        ENNReal.ofReal_zero, zero_mul]
  have hcauchy : ∀ y : ℕ × ℕ × ℕ,
      (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal (eiyJumpProb lam mu alpha nu k t x y) *
          ENNReal.ofReal (eiyJumpProb lam mu alpha nu (n - k) u y z)) =
      (∑' k : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu k t x y)) *
        (∑' m : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu m u y z)) := by
    intro y
    let f : ℕ → ℕ → ENNReal := fun k m ↦
      ENNReal.ofReal (eiyJumpProb lam mu alpha nu k t x y) *
        ENNReal.ofReal (eiyJumpProb lam mu alpha nu m u y z)
    have hdiag : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k (n - k)) =
        ∑' k : ℕ, ∑' m : ℕ, f k m := by
      have h1_eq : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k (n - k)) =
          ∑' p : (Σ n : ℕ, Fin (n + 1)), f p.2.1 (p.1 - p.2.1) := by
        rw [tsum_sigma']
        refine tsum_congr fun n ↦ ?_
        rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range (fun k ↦ f k (n - k)) (n + 1)]
      rw [h1_eq]
      let g : (Σ n : ℕ, Fin (n + 1)) → ℕ × ℕ := fun ⟨n, k⟩ ↦ (k.1, n - k.1)
      have hbij : Function.Bijective g := by
        refine ⟨?_, ?_⟩
        · rintro ⟨n₁, ⟨k₁, hk₁⟩⟩ ⟨n₂, ⟨k₂, hk₂⟩⟩ h
          simp only [g, Prod.mk.injEq] at h
          have hn : n₁ = n₂ := by omega
          subst hn
          congr 1
          exact Fin.ext h.1
        · rintro ⟨k, m⟩
          exact ⟨⟨k + m, ⟨k, by omega⟩⟩, by simp [g]⟩
      have heq_fn : (fun p : (Σ n : ℕ, Fin (n + 1)) ↦ f p.2.1 (p.1 - p.2.1)) =
          fun p ↦ f (Equiv.ofBijective g hbij p).1 (Equiv.ofBijective g hbij p).2 := rfl
      rw [heq_fn, Equiv.tsum_eq (Equiv.ofBijective g hbij) (fun p ↦ f p.1 p.2), tsum_prod']
    calc
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal (eiyJumpProb lam mu alpha nu k t x y) *
            ENNReal.ofReal (eiyJumpProb lam mu alpha nu (n - k) u y z)
          = ∑' k : ℕ, ∑' m : ℕ, f k m := hdiag
      _ = ∑' k : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu k t x y) *
            (∑' m : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu m u y z)) := by
        refine tsum_congr fun k ↦ ENNReal.tsum_mul_left
      _ = (∑' k : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu k t x y)) *
            (∑' m : ℕ, ENNReal.ofReal (eiyJumpProb lam mu alpha nu m u y z)) :=
        ENNReal.tsum_mul_right
  have henn : ENNReal.ofReal (eiyTransitionProb lam mu alpha nu (t + u) x z) =
      ∑' y : ℕ × ℕ × ℕ,
        ENNReal.ofReal (eiyTransitionProb lam mu alpha nu t x y *
          eiyTransitionProb lam mu alpha nu u y z) := by
    rw [h1]
    simp_rw [hterm]
    rw [tsum_comm]
    refine tsum_congr fun y ↦ ?_
    rw [hcauchy y,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ eiyJumpProb_nonneg hlam hmu halpha hnu k ht x y)
        (summable_eiyJumpProb hlam hmu halpha hnu ht x y),
      ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ eiyJumpProb_nonneg hlam hmu halpha hnu m hu y z)
        (summable_eiyJumpProb hlam hmu halpha hnu hu y z),
      ← eiyTransitionProb_def, ← eiyTransitionProb_def,
      ← ENNReal.ofReal_mul (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x y)]
  have hsum_rhs : Summable (fun y : ℕ × ℕ × ℕ ↦
      eiyTransitionProb lam mu alpha nu t x y * eiyTransitionProb lam mu alpha nu u y z) :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x y)
        (eiyTransitionProb_nonneg hlam hmu halpha hnu hu y z))
      (fun y ↦ mul_le_of_le_one_right (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x y)
        (eiyTransitionProb_le_one hlam hmu halpha hnu hu y z))
      (summable_eiyTransitionProb hlam hmu halpha hnu ht x)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x y)
      (eiyTransitionProb_nonneg hlam hmu halpha hnu hu y z)) hsum_rhs] at henn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (eiyTransitionProb_nonneg hlam hmu halpha hnu (add_nonneg ht hu) x z)
    (tsum_nonneg fun y ↦ mul_nonneg (eiyTransitionProb_nonneg hlam hmu halpha hnu ht x y)
      (eiyTransitionProb_nonneg hlam hmu halpha hnu hu y z))).mp henn

end Papers.arxiv_2403_18875

end
