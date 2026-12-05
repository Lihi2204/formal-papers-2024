module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kolmogorov Transition Kernel, Uniqueness, Non-Explosion, and Moment Bounds (`arXiv:2405.06123v1`)

This module constructs the canonical transition-probability kernel `kolmogorovKernel` of the
two-dimensional time-inhomogeneous linear birth-death process by variation of parameters along the
jump count `n + 2 * k - j`, proves uniqueness of state probabilities for any
`IsTwoDimBirthDeathProcess`, establishes non-explosion (`∑' p, kolmogorovKernel = 1`), and derives
uniform all-order polynomial moment bounds on `[0, T]` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_06123.hasDerivWithinAt_integral_Ici` and
  `Papers.arxiv_2405_06123.eq_on_Ici_of_hasDerivWithinAt_zero`:
  interval-integral right-endpoint differentiation and constancy on `[0, ∞)`.
* `Papers.arxiv_2405_06123.kolmogorovKernel`, `kolmogorovKernel_zero`,
  `kolmogorovKernel_eq_zero_of_not_mem_reachable`, `continuousOn_kolmogorovKernel`,
  `hasDerivWithinAt_kolmogorovKernel`, `kolmogorovKernel_nonneg`:
  canonical kernel satisfying the Kolmogorov forward equations and initial condition.
* `Papers.arxiv_2405_06123.stateProb_eq_kolmogorovKernel`:
  uniqueness of state probabilities for any `IsTwoDimBirthDeathProcess`.
* `Papers.arxiv_2405_06123.summable_pow_mul_kolmogorovKernel`,
  `Papers.arxiv_2405_06123.summable_kolmogorovKernel`,
  `Papers.arxiv_2405_06123.tsum_kolmogorovKernel_eq_one`,
  `Papers.arxiv_2405_06123.hasSum_kolmogorovKernel_eq_one`:
  non-explosion (conservation of total probability) and polynomial moment summability.
* `Papers.arxiv_2405_06123.uniform_moment_bound_stateProb`:
  uniform compact-interval moment bounds for all orders `r : ℕ`.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 2 (`\label{Section2}`),
  non-explosivity discussion (line 135) and Eqs. `\label{probeqdiff}`–`\label{condini}`.
-/

public section

open MeasureTheory Filter

namespace Papers.arxiv_2405_06123

section Helpers

/-- Fundamental theorem of calculus at the upper limit on `[0, ∞)` for a function continuous on
`[0, ∞)`. -/
theorem hasDerivWithinAt_integral_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ ∫ x in (0 : ℝ)..u, f x) (f t) (Set.Ici 0) t := by
  let g : ℝ → ℝ := fun x ↦ f (max x 0)
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
  have hd : HasDerivWithinAt (fun u ↦ ∫ x in (0 : ℝ)..u, g x) (g t) (Set.Ici 0) t :=
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hgt : g t = f t := by simp [g, max_eq_left ht]
  rw [hgt] at hd
  refine hd.congr (fun u hu ↦ intervalIntegral.integral_congr fun x hx ↦ ?_)
    (intervalIntegral.integral_congr fun x hx ↦ ?_)
  · rw [Set.uIcc_of_le hu] at hx; simp [g, max_eq_left hx.1]
  · rw [Set.uIcc_of_le ht] at hx; simp [g, max_eq_left hx.1]

private lemma antitoneOn_Ici_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ}
    (hf' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hnonpos : ∀ t ∈ Set.Ici (0 : ℝ), f' t ≤ 0) :
    AntitoneOn f (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hf' t ht).continuousWithinAt)
    (fun t ht ↦ (hf' t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hnonpos t (interior_subset ht))

/-- A function on `[0, ∞)` whose right derivative within `[0, ∞)` vanishes everywhere on `[0, ∞)`
is constant. -/
theorem eq_on_Ici_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hf' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f 0 (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have h1 : f t ≤ f 0 :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hf' (fun _ _ ↦ le_rfl) h0 ht ht
  have h2 : -f t ≤ -f 0 :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (fun s hs ↦ by simpa using (hf' s hs).fun_neg) (fun _ _ ↦ le_rfl) h0 ht ht
  linarith

private lemma continuousOn_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    {T : Set ℝ} (hf : ∀ a ∈ s, ContinuousOn (f a) T) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma intervalIntegrable_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun x ↦ ∑ k ∈ s, f k x) volume a b :=
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simpa [Finset.sum_insert hi] using hi_int.add hs_int

private lemma intervalIntegral_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun x ↦ ∑ k ∈ s, f k x) volume a b :=
      intervalIntegrable_finset_sum_real s f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

end Helpers

section KolmogorovKernel

private noncomputable def rateExp (lam mu : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, (n : ℝ) * (lam s + mu s))

private noncomputable def rateInvExp (lam mu : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, (n : ℝ) * (lam s + mu s))

private lemma rateInvExp_zero (lam mu : ℝ → ℝ) (n : ℕ) : rateInvExp lam mu n 0 = 1 := by
  simp [rateInvExp]

private lemma rateInvExp_mul_rateExp (lam mu : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    rateInvExp lam mu n t * rateExp lam mu n t = 1 := by
  rw [rateInvExp, rateExp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma rateExp_pos (lam mu : ℝ → ℝ) (n : ℕ) (t : ℝ) : 0 < rateExp lam mu n t :=
  Real.exp_pos _

private lemma rateInvExp_pos (lam mu : ℝ → ℝ) (n : ℕ) (t : ℝ) : 0 < rateInvExp lam mu n t :=
  Real.exp_pos _

private lemma hasDerivWithinAt_rateExp {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (rateExp lam mu n) ((n : ℝ) * (lam t + mu t) * rateExp lam mu n t)
      (Set.Ici 0) t := by
  have hcont : ContinuousOn (fun s ↦ (n : ℝ) * (lam s + mu s)) (Set.Ici 0) :=
    continuousOn_const.mul (hlam.add hmu)
  exact (hasDerivWithinAt_integral_Ici hcont ht).exp.congr_deriv (by
    simp only [rateExp]; ring)

private lemma hasDerivWithinAt_rateInvExp {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (rateInvExp lam mu n) (-(n : ℝ) * (lam t + mu t) * rateInvExp lam mu n t)
      (Set.Ici 0) t := by
  have hcont : ContinuousOn (fun s ↦ (n : ℝ) * (lam s + mu s)) (Set.Ici 0) :=
    continuousOn_const.mul (hlam.add hmu)
  exact ((hasDerivWithinAt_integral_Ici hcont ht).fun_neg).exp.congr_deriv (by
    simp only [rateInvExp]; ring)

private noncomputable def kolmogorovKernelAux (lam mu : ℝ → ℝ) (j : ℕ) :
    ℕ → ℝ → ℕ → ℕ → ℝ
  | 0, t, n, k =>
      if n = j ∧ k = 0 then rateInvExp lam mu j t else 0
  | d + 1, t, n, k =>
      if j ≤ n + k ∧ n + 2 * k = j + (d + 1) then
        rateInvExp lam mu n t *
          ∫ u in (0 : ℝ)..t,
            rateExp lam mu n u *
              ((if 1 ≤ n then
                  ((n - 1 : ℕ) : ℝ) * lam u * kolmogorovKernelAux lam mu j d u (n - 1) k
                else 0) +
               (if 1 ≤ k then
                  ((n + 1 : ℕ) : ℝ) * mu u * kolmogorovKernelAux lam mu j d u (n + 1) (k - 1)
                else 0))
      else 0

/-- Canonical transition-probability kernel `p_{n,k}(t)` of the two-dimensional
time-inhomogeneous linear birth-death process starting from `(j, 0)`, defined by variation
of parameters via structural recursion on the jump count `d = n + 2 * k - j`. -/
noncomputable def kolmogorovKernel (lam mu : ℝ → ℝ) (j : ℕ) (t : ℝ) (n k : ℕ) : ℝ :=
  if j ≤ n + k then kolmogorovKernelAux lam mu j (n + 2 * k - j) t n k else 0

private lemma kolmogorovKernelAux_eq_zero_of_lt (lam mu : ℝ → ℝ) (j d : ℕ) (t : ℝ)
    {n k : ℕ} (h : n + k < j) :
    kolmogorovKernelAux lam mu j d t n k = 0 := by
  cases d <;> simp only [kolmogorovKernelAux, ite_eq_right_iff] <;> omega

private lemma kolmogorovKernelAux_eq_kolmogorovKernel (lam mu : ℝ → ℝ) (j d : ℕ) (t : ℝ)
    {n k : ℕ} (hd : n + 2 * k = j + d) :
    kolmogorovKernelAux lam mu j d t n k = kolmogorovKernel lam mu j t n k := by
  by_cases hnk : j ≤ n + k
  · have hsub : n + 2 * k - j = d := by omega
    simp [kolmogorovKernel, hnk, hsub]
  · rw [kolmogorovKernel, ite_eq_right_iff.mpr (fun h ↦ (hnk h).elim),
      kolmogorovKernelAux_eq_zero_of_lt lam mu j d t (by omega)]

/-- Outside `reachableStateSpace j`, `kolmogorovKernel` vanishes identically. -/
theorem kolmogorovKernel_eq_zero_of_not_mem_reachable (lam mu : ℝ → ℝ) (j : ℕ) (t : ℝ)
    {n k : ℕ} (h : (n, k) ∉ reachableStateSpace j) :
    kolmogorovKernel lam mu j t n k = 0 := by
  simp only [mem_reachableStateSpace_iff] at h; simp [kolmogorovKernel, h]

/-- Initial condition for `kolmogorovKernel` at `t = 0`: Kronecker delta at `(j, 0)`. -/
@[simp]
theorem kolmogorovKernel_zero (lam mu : ℝ → ℝ) (j n k : ℕ) :
    kolmogorovKernel lam mu j 0 n k = if n = j ∧ k = 0 then 1 else 0 := by
  by_cases hnk : j ≤ n + k
  · rw [kolmogorovKernel, ite_eq_left_iff.mpr (fun h ↦ (h hnk).elim)]
    rcases hk0 : n + 2 * k - j with _ | d
    · rcases (by omega : n = j ∧ k = 0) with ⟨rfl, rfl⟩
      simp [kolmogorovKernelAux, rateInvExp_zero]
    · have hnj : ¬ (n = j ∧ k = 0) := fun ⟨h1, h2⟩ ↦ by subst h1 h2; omega
      simp [kolmogorovKernelAux, hnj]
  · have hnj : ¬ (n = j ∧ k = 0) := fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact hnk (by omega)
    simp [kolmogorovKernel, hnk, hnj]

private lemma continuousOn_kolmogorovKernelAux {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j d n k : ℕ) :
    ContinuousOn (fun t ↦ kolmogorovKernelAux lam mu j d t n k) (Set.Ici 0) := by
  induction d generalizing n k with
  | zero =>
    by_cases h : n = j ∧ k = 0
    · simp only [kolmogorovKernelAux, h, and_self, ↓reduceIte]
      exact fun t ht ↦ (hasDerivWithinAt_rateInvExp hlam hmu j ht).continuousWithinAt
    · simp only [kolmogorovKernelAux, h, ↓reduceIte]; exact continuousOn_const
  | succ d ih =>
    by_cases h : j ≤ n + k ∧ n + 2 * k = j + (d + 1)
    · simp only [kolmogorovKernelAux, h, and_self, ↓reduceIte]
      have hrate : ContinuousOn (rateInvExp lam mu n) (Set.Ici 0) :=
        fun t ht ↦ (hasDerivWithinAt_rateInvExp hlam hmu n ht).continuousWithinAt
      have hrate_pos : ContinuousOn (rateExp lam mu n) (Set.Ici 0) :=
        fun t ht ↦ (hasDerivWithinAt_rateExp hlam hmu n ht).continuousWithinAt
      have h1 : ContinuousOn
          (fun u ↦ if 1 ≤ n then
            ((n - 1 : ℕ) : ℝ) * lam u * kolmogorovKernelAux lam mu j d u (n - 1) k else 0)
          (Set.Ici 0) := by
        split_ifs
        · exact (continuousOn_const.mul hlam).mul (ih (n - 1) k)
        · exact continuousOn_const
      have h2 : ContinuousOn
          (fun u ↦ if 1 ≤ k then
            ((n + 1 : ℕ) : ℝ) * mu u * kolmogorovKernelAux lam mu j d u (n + 1) (k - 1) else 0)
          (Set.Ici 0) := by
        split_ifs
        · exact (continuousOn_const.mul hmu).mul (ih (n + 1) (k - 1))
        · exact continuousOn_const
      exact hrate.mul fun t ht ↦
        (hasDerivWithinAt_integral_Ici (hrate_pos.mul (h1.add h2)) ht).continuousWithinAt
    · simp only [kolmogorovKernelAux, h, ↓reduceIte]; exact continuousOn_const

/-- Continuity of `kolmogorovKernel` in `t` on `[0, ∞)` when `lam` and `mu` are continuous on
`[0, ∞)`. -/
theorem continuousOn_kolmogorovKernel {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j n k : ℕ) :
    ContinuousOn (fun t ↦ kolmogorovKernel lam mu j t n k) (Set.Ici 0) := by
  by_cases hnk : j ≤ n + k
  · simp only [kolmogorovKernel, hnk, ↓reduceIte]
    exact continuousOn_kolmogorovKernelAux hlam hmu j (n + 2 * k - j) n k
  · simp only [kolmogorovKernel, hnk, ↓reduceIte]; exact continuousOn_const

/-- `kolmogorovKernel` satisfies the Kolmogorov forward differential equation on `[0, ∞)`. -/
theorem hasDerivWithinAt_kolmogorovKernel {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ kolmogorovKernel lam mu j s n k)
      ((if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * kolmogorovKernel lam mu j t (n - 1) k else 0) +
       (if 1 ≤ k then
          ((n + 1 : ℕ) : ℝ) * mu t * kolmogorovKernel lam mu j t (n + 1) (k - 1) else 0) -
       (n : ℝ) * (lam t + mu t) * kolmogorovKernel lam mu j t n k)
      (Set.Ici 0) t := by
  by_cases hnk : j ≤ n + k
  · rcases hd : n + 2 * k - j with _ | d
    · rcases (by omega : n = j ∧ k = 0) with ⟨rfl, rfl⟩
      have hfun : (fun s ↦ kolmogorovKernel lam mu n s n 0) = rateInvExp lam mu n := by
        ext s; simp [kolmogorovKernel, kolmogorovKernelAux]
      rw [hfun]
      convert hasDerivWithinAt_rateInvExp hlam hmu n ht using 1
      have hpred : (if 1 ≤ n then
          ((n - 1 : ℕ) : ℝ) * lam t * kolmogorovKernel lam mu n t (n - 1) 0 else 0) = 0 := by
        split_ifs with hn1
        · have hlt : ¬ (n ≤ n - 1) := by omega
          simp [kolmogorovKernel, hlt]
        · rfl
      rw [hpred]; simp [kolmogorovKernel, kolmogorovKernelAux]
    · have hsum : n + 2 * k = j + (d + 1) := by omega
      let F : ℝ → ℝ := fun u ↦
        (if 1 ≤ n then
          ((n - 1 : ℕ) : ℝ) * lam u * kolmogorovKernelAux lam mu j d u (n - 1) k else 0) +
        (if 1 ≤ k then
          ((n + 1 : ℕ) : ℝ) * mu u * kolmogorovKernelAux lam mu j d u (n + 1) (k - 1) else 0)
      have hfun : (fun s ↦ kolmogorovKernel lam mu j s n k) =
          fun s ↦ rateInvExp lam mu n s * ∫ u in (0 : ℝ)..s, rateExp lam mu n u * F u := by
        ext s; simp [F, kolmogorovKernel, hnk, kolmogorovKernelAux, hsum]
      have hF_cont : ContinuousOn F (Set.Ici 0) := by
        refine ContinuousOn.add ?_ ?_
        · split_ifs
          · exact (continuousOn_const.mul hlam).mul
              (continuousOn_kolmogorovKernelAux hlam hmu j d _ _)
          · exact continuousOn_const
        · split_ifs
          · exact (continuousOn_const.mul hmu).mul
              (continuousOn_kolmogorovKernelAux hlam hmu j d _ _)
          · exact continuousOn_const
      have hrate_pos : ContinuousOn (rateExp lam mu n) (Set.Ici 0) :=
        fun u hu ↦ (hasDerivWithinAt_rateExp hlam hmu n hu).continuousWithinAt
      have hd_prod : HasDerivWithinAt (fun s ↦ kolmogorovKernel lam mu j s n k)
          (-(n : ℝ) * (lam t + mu t) * rateInvExp lam mu n t *
              (∫ u in (0 : ℝ)..t, rateExp lam mu n u * F u) +
            rateInvExp lam mu n t * (rateExp lam mu n t * F t)) (Set.Ici 0) t := by
        refine ((hasDerivWithinAt_rateInvExp hlam hmu n ht).fun_mul
          (hasDerivWithinAt_integral_Ici (hrate_pos.mul hF_cont) ht)).congr
          (fun s _ ↦ congr_fun hfun s) (congr_fun hfun t)
      convert hd_prod using 1
      have hFt :
          (if 1 ≤ n then
            ((n - 1 : ℕ) : ℝ) * lam t * kolmogorovKernel lam mu j t (n - 1) k else 0) +
          (if 1 ≤ k then
            ((n + 1 : ℕ) : ℝ) * mu t * kolmogorovKernel lam mu j t (n + 1) (k - 1) else 0) =
          F t := by
        simp only [F]
        congr 1
        · split_ifs
          · rw [kolmogorovKernelAux_eq_kolmogorovKernel lam mu j d t (by omega)]
          · rfl
        · split_ifs
          · rw [kolmogorovKernelAux_eq_kolmogorovKernel lam mu j d t (by omega)]
          · rfl
      have hval : kolmogorovKernel lam mu j t n k =
          rateInvExp lam mu n t * ∫ u in (0 : ℝ)..t, rateExp lam mu n u * F u :=
        congr_fun hfun t
      rw [hFt, hval]
      have hmul := rateInvExp_mul_rateExp lam mu n t
      linear_combination -F t * hmul
  · have hfun : (fun s ↦ kolmogorovKernel lam mu j s n k) = fun _ ↦ 0 := by
      ext s; simp [kolmogorovKernel, hnk]
    rw [hfun]
    have hpred1 :
        (if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * kolmogorovKernel lam mu j t (n - 1) k else 0) =
          0 := by
      split_ifs
      · have hlt : ¬ (j ≤ (n - 1) + k) := by omega
        simp [kolmogorovKernel, hlt]
      · rfl
    have hpred2 :
        (if 1 ≤ k then
          ((n + 1 : ℕ) : ℝ) * mu t * kolmogorovKernel lam mu j t (n + 1) (k - 1) else 0) = 0 := by
      split_ifs
      · have hlt : ¬ (j ≤ (n + 1) + (k - 1)) := by omega
        simp [kolmogorovKernel, hlt]
      · rfl
    rw [hpred1, hpred2]
    simp only [kolmogorovKernel, hnk, ↓reduceIte, mul_zero, add_zero, sub_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) 0

/-- **Uniqueness of state probabilities**: for any process satisfying
`IsTwoDimBirthDeathProcess P X Y lam mu j` with continuous intensities on `[0, ∞)`, its state
probabilities coincide with `kolmogorovKernel lam mu j` for all `t ≥ 0` and `(n, k)`. -/
theorem stateProb_eq_kolmogorovKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) :
    stateProb P X Y t n k = kolmogorovKernel lam mu j t n k := by
  suffices h : ∀ m : ℕ, ∀ n k : ℕ, n + 2 * k = m → ∀ s ≥ 0,
      stateProb P X Y s n k = kolmogorovKernel lam mu j s n k from
    h (n + 2 * k) n k rfl t ht
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n k hm s hs
    by_cases hnk : j ≤ n + k
    · let diff : ℝ → ℝ := fun u ↦ stateProb P X Y u n k - kolmogorovKernel lam mu j u n k
      let g : ℝ → ℝ := fun u ↦ rateExp lam mu n u * diff u
      have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) u := by
        intro u hu
        have hp1 :
            (if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam u * stateProb P X Y u (n - 1) k else 0) =
            (if 1 ≤ n then
              ((n - 1 : ℕ) : ℝ) * lam u * kolmogorovKernel lam mu j u (n - 1) k else 0) := by
          split_ifs with hn1
          · rw [ih ((n - 1) + 2 * k) (by omega) (n - 1) k rfl u hu]
          · rfl
        have hp2 :
            (if 1 ≤ k then
              ((n + 1 : ℕ) : ℝ) * mu u * stateProb P X Y u (n + 1) (k - 1) else 0) =
            (if 1 ≤ k then
              ((n + 1 : ℕ) : ℝ) * mu u * kolmogorovKernel lam mu j u (n + 1) (k - 1) else 0) := by
          split_ifs with hk1
          · rw [ih ((n + 1) + 2 * (k - 1)) (by omega) (n + 1) (k - 1) rfl u hu]
          · rfl
        have hd_sp := IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
          (lam := lam) (mu := mu) (j := j) u hu n k
        have hd_ker := hasDerivWithinAt_kolmogorovKernel hlam hmu j n k hu
        have hd_diff : HasDerivWithinAt diff (-(n : ℝ) * (lam u + mu u) * diff u)
            (Set.Ici 0) u := by
          convert hd_sp.sub hd_ker using 1; rw [hp1, hp2]; simp only [diff]; ring
        convert (hasDerivWithinAt_rateExp hlam hmu n hu).mul hd_diff using 1
        simp only [diff]; ring
      have hgs : g s = 0 := by
        rw [eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv hs]
        simp [g, diff, stateProb_zero lam mu j]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hgs).resolve_left (rateExp_pos lam mu n s).ne')
    · rw [stateProb_eq_zero_of_lt lam mu j hs (by omega)]; simp [kolmogorovKernel, hnk]

private lemma kolmogorovKernelAux_nonneg {lam mu : ℝ → ℝ}
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j d n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kolmogorovKernelAux lam mu j d t n k := by
  induction d generalizing n k t with
  | zero =>
    simp only [kolmogorovKernelAux]
    split_ifs
    · exact (rateInvExp_pos lam mu j t).le
    · exact le_rfl
  | succ d ih =>
    simp only [kolmogorovKernelAux]
    by_cases h : j ≤ n + k ∧ n + 2 * k = j + (d + 1)
    · simp only [h, and_self, ↓reduceIte]
      refine mul_nonneg (rateInvExp_pos lam mu n t).le
        (intervalIntegral.integral_nonneg ht fun u hu ↦
          mul_nonneg (rateExp_pos lam mu n u).le (add_nonneg ?_ ?_))
      · split_ifs
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlam_nn u hu.1)) (ih (n - 1) k hu.1)
        · exact le_rfl
      · split_ifs
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hmu_nn u hu.1))
            (ih (n + 1) (k - 1) hu.1)
        · exact le_rfl
    · simp only [h, ↓reduceIte]; exact le_rfl

/-- Nonnegativity of `kolmogorovKernel` for all `t ≥ 0` when `lam` and `mu` are nonnegative on
`[0, ∞)`. -/
theorem kolmogorovKernel_nonneg {lam mu : ℝ → ℝ}
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kolmogorovKernel lam mu j t n k := by
  simp only [kolmogorovKernel]
  split_ifs
  · exact kolmogorovKernelAux_nonneg hlam_nn hmu_nn j (n + 2 * k - j) n k ht
  · exact le_rfl

/-! #### Weighted jump-level telescoping, non-explosion, and all-order moment bounds -/

private def jumpLevel (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun p ↦ p.1 + 2 * p.2 = m)

private def jumpBall (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter (fun p ↦ p.1 + 2 * p.2 ≤ m)

private lemma mem_jumpLevel_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ jumpLevel m ↔ p.1 + 2 * p.2 = m := by
  simp only [jumpLevel, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private lemma mem_jumpBall_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ jumpBall m ↔ p.1 + 2 * p.2 ≤ m := by
  simp only [jumpBall, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private lemma jumpBall_zero : jumpBall 0 = {(0, 0)} := by
  ext p; simp only [mem_jumpBall_iff, Finset.mem_singleton, Prod.ext_iff]; omega

private lemma jumpLevel_zero : jumpLevel 0 = {(0, 0)} := by
  ext p; simp only [mem_jumpLevel_iff, Finset.mem_singleton, Prod.ext_iff]; omega

private lemma jumpBall_succ (m : ℕ) :
    jumpBall (m + 1) = jumpBall m ∪ jumpLevel (m + 1) := by
  ext p; simp only [Finset.mem_union, mem_jumpBall_iff, mem_jumpLevel_iff]; omega

private lemma disjoint_jumpBall_jumpLevel (m : ℕ) :
    Disjoint (jumpBall m) (jumpLevel (m + 1)) := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  rw [mem_jumpBall_iff] at hp1; rw [mem_jumpLevel_iff] at hp2; omega

private lemma jumpBall_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : jumpBall m₁ ⊆ jumpBall m₂ := by
  intro p hp; rw [mem_jumpBall_iff] at hp ⊢; omega

private lemma sum_jumpLevel_succ_birth (m : ℕ) (w g : ℕ × ℕ → ℝ) (a : ℝ) :
    ∑ p ∈ jumpLevel (m + 1),
      w p * (if 1 ≤ p.1 then ((p.1 - 1 : ℕ) : ℝ) * a * g (p.1 - 1, p.2) else 0) =
    ∑ q ∈ jumpLevel m, w (q.1 + 1, q.2) * (q.1 : ℝ) * a * g q := by
  have hfilter :
      ∑ p ∈ jumpLevel (m + 1),
        w p * (if 1 ≤ p.1 then ((p.1 - 1 : ℕ) : ℝ) * a * g (p.1 - 1, p.2) else 0) =
      ∑ p ∈ (jumpLevel (m + 1)).filter (fun p ↦ 1 ≤ p.1),
        w p * (((p.1 - 1 : ℕ) : ℝ) * a * g (p.1 - 1, p.2)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
  rw [hfilter]
  refine Finset.sum_nbij' (fun p ↦ (p.1 - 1, p.2)) (fun q ↦ (q.1 + 1, q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, mem_jumpLevel_iff] at hp ⊢; omega
  · intro q hq; simp only [Finset.mem_filter, mem_jumpLevel_iff] at hq ⊢; omega
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact Prod.ext (by simp; omega) rfl
  · intro q _; ext <;> simp
  · intro ⟨n, k⟩ hp
    simp only [Finset.mem_filter] at hp
    rw [(by omega : n - 1 + 1 = n)]; ring

private lemma sum_jumpLevel_succ_inact (m : ℕ) (w g : ℕ × ℕ → ℝ) (b : ℝ) :
    ∑ p ∈ jumpLevel (m + 1),
      w p * (if 1 ≤ p.2 then ((p.1 + 1 : ℕ) : ℝ) * b * g (p.1 + 1, p.2 - 1) else 0) =
    ∑ q ∈ jumpLevel m,
      (if 1 ≤ q.1 then w (q.1 - 1, q.2 + 1) * (q.1 : ℝ) * b * g q else 0) := by
  have hL :
      ∑ p ∈ jumpLevel (m + 1),
        w p * (if 1 ≤ p.2 then ((p.1 + 1 : ℕ) : ℝ) * b * g (p.1 + 1, p.2 - 1) else 0) =
      ∑ p ∈ (jumpLevel (m + 1)).filter (fun p ↦ 1 ≤ p.2),
        w p * (((p.1 + 1 : ℕ) : ℝ) * b * g (p.1 + 1, p.2 - 1)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
  rw [hL, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p ↦ (p.1 + 1, p.2 - 1)) (fun q ↦ (q.1 - 1, q.2 + 1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, mem_jumpLevel_iff] at hp ⊢; omega
  · intro q hq; simp only [Finset.mem_filter, mem_jumpLevel_iff] at hq ⊢; omega
  · intro p hp; simp only [Finset.mem_filter] at hp; exact Prod.ext (by simp) (by simp; omega)
  · intro q hq; simp only [Finset.mem_filter] at hq; exact Prod.ext (by simp; omega) (by simp)
  · intro ⟨n, k⟩ hp
    simp only [Finset.mem_filter] at hp
    simp only [Nat.add_sub_cancel, (by omega : k - 1 + 1 = k)]
    ring

private lemma weighted_kolmogorov_telescope (m : ℕ) (w g : ℕ × ℕ → ℝ) (a b : ℝ) :
    ∑ p ∈ jumpBall m,
      w p *
        ((if 1 ≤ p.1 then ((p.1 - 1 : ℕ) : ℝ) * a * g (p.1 - 1, p.2) else 0) +
         (if 1 ≤ p.2 then ((p.1 + 1 : ℕ) : ℝ) * b * g (p.1 + 1, p.2 - 1) else 0) -
         (p.1 : ℝ) * (a + b) * g p) =
    (if 1 ≤ m then
      ∑ q ∈ jumpBall (m - 1),
        ((w (q.1 + 1, q.2) - w q) * (q.1 : ℝ) * a +
         (if 1 ≤ q.1 then (w (q.1 - 1, q.2 + 1) - w q) * (q.1 : ℝ) * b else 0)) * g q
    else 0) -
    ∑ q ∈ jumpLevel m, w q * (q.1 : ℝ) * (a + b) * g q := by
  induction m with
  | zero => simp [jumpBall_zero, jumpLevel_zero]
  | succ m ih =>
    rw [jumpBall_succ, Finset.sum_union (disjoint_jumpBall_jumpLevel m), ih]
    have hsplit : ∀ p : ℕ × ℕ,
        w p *
          ((if 1 ≤ p.1 then ((p.1 - 1 : ℕ) : ℝ) * a * g (p.1 - 1, p.2) else 0) +
           (if 1 ≤ p.2 then ((p.1 + 1 : ℕ) : ℝ) * b * g (p.1 + 1, p.2 - 1) else 0) -
           (p.1 : ℝ) * (a + b) * g p) =
        w p * (if 1 ≤ p.1 then ((p.1 - 1 : ℕ) : ℝ) * a * g (p.1 - 1, p.2) else 0) +
        w p * (if 1 ≤ p.2 then ((p.1 + 1 : ℕ) : ℝ) * b * g (p.1 + 1, p.2 - 1) else 0) -
        w p * (p.1 : ℝ) * (a + b) * g p := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_jumpLevel_succ_birth, sum_jumpLevel_succ_inact]
    have hm_sum :
        (∑ q ∈ jumpLevel m, w (q.1 + 1, q.2) * (q.1 : ℝ) * a * g q) +
        (∑ q ∈ jumpLevel m,
          (if 1 ≤ q.1 then w (q.1 - 1, q.2 + 1) * (q.1 : ℝ) * b * g q else 0)) -
        (∑ q ∈ jumpLevel m, w q * (q.1 : ℝ) * (a + b) * g q) =
        ∑ q ∈ jumpLevel m,
          ((w (q.1 + 1, q.2) - w q) * (q.1 : ℝ) * a +
           (if 1 ≤ q.1 then (w (q.1 - 1, q.2 + 1) - w q) * (q.1 : ℝ) * b else 0)) * g q := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ⟨n, k⟩ _ ↦ ?_
      by_cases hn : 1 ≤ n
      · simp only [hn, ↓reduceIte]; ring
      · obtain rfl : n = 0 := by omega
        simp
    rcases m with _ | m'
    · have h0 : ¬ (1 ≤ 0) := by omega
      have h1 : (1 : ℕ) ≤ 0 + 1 := le_rfl
      rw [ite_eq_right_iff.mpr (fun hc ↦ (h0 hc).elim),
        ite_eq_left_iff.mpr (fun hc ↦ (hc h1).elim)]
      simp only [Nat.add_sub_cancel]
      rw [jumpLevel_zero] at hm_sum ⊢
      rw [jumpBall_zero]
      linarith
    · have h1 : 1 ≤ m' + 1 := by omega
      have h2 : 1 ≤ m' + 1 + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h1).elim),
        ite_eq_left_iff.mpr (fun hc ↦ (hc h2).elim)]
      simp only [Nat.add_sub_cancel]
      rw [jumpBall_succ m', Finset.sum_union (disjoint_jumpBall_jumpLevel m')]
      linarith

private lemma mul_pow_succ_sub_pow_le {A : ℝ} (hA : 1 ≤ A) (r : ℕ) :
    A * ((A + 1) ^ r - A ^ r) ≤ (r : ℝ) * (2 * A) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hA0 : 0 ≤ A := by linarith
    have h2A : A + 1 ≤ 2 * A := by linarith
    have hpow_nn : 0 ≤ A * ((A + 1) ^ r - A ^ r) :=
      mul_nonneg hA0 (sub_nonneg.mpr (pow_le_pow_left₀ hA0 (by linarith) r))
    have hAr_le : A ^ (r + 1) ≤ (2 * A) ^ (r + 1) :=
      pow_le_pow_left₀ hA0 (by linarith) (r + 1)
    calc
      A * ((A + 1) ^ (r + 1) - A ^ (r + 1))
        = (A + 1) * (A * ((A + 1) ^ r - A ^ r)) + A ^ (r + 1) := by ring
      _ ≤ (2 * A) * ((r : ℝ) * (2 * A) ^ r) + (2 * A) ^ (r + 1) := by gcongr
      _ = ((r + 1 : ℕ) : ℝ) * (2 * A) ^ (r + 1) := by push_cast; ring

private lemma birth_weight_diff_le (n k r : ℕ) :
    (((n + 1 + k + 1 : ℕ) : ℝ) ^ r - ((n + k + 1 : ℕ) : ℝ) ^ r) * (n : ℝ) ≤
      ((r : ℝ) * 2 ^ r) * ((n + k + 1 : ℕ) : ℝ) ^ r := by
  set A : ℝ := ((n + k + 1 : ℕ) : ℝ)
  have hA1 : 1 ≤ A := by simp only [A]; exact_mod_cast Nat.le_add_left 1 (n + k)
  have hnA : (n : ℝ) ≤ A := by simp only [A]; exact_mod_cast (by omega : n ≤ n + k + 1)
  have hA1_eq : ((n + 1 + k + 1 : ℕ) : ℝ) = A + 1 := by simp only [A]; push_cast; ring
  rw [hA1_eq]
  have hdiff_nn : 0 ≤ (A + 1) ^ r - A ^ r :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) r)
  calc
    ((A + 1) ^ r - A ^ r) * (n : ℝ)
      ≤ ((A + 1) ^ r - A ^ r) * A := mul_le_mul_of_nonneg_left hnA hdiff_nn
    _ = A * ((A + 1) ^ r - A ^ r) := mul_comm _ _
    _ ≤ (r : ℝ) * (2 * A) ^ r := mul_pow_succ_sub_pow_le hA1 r
    _ = ((r : ℝ) * 2 ^ r) * A ^ r := by rw [mul_pow]; ring

private lemma sum_jumpBall_pow_kolmogorovKernel_le {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j r : ℕ) {m : ℕ} (hm : j ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ∑ p ∈ jumpBall m, ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ r * kolmogorovKernel lam mu j t p.1 p.2 ≤
      ((j + 1 : ℕ) : ℝ) ^ r *
        Real.exp (((r : ℝ) * 2 ^ r) * ∫ s in (0 : ℝ)..t, lam s) := by
  let w : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ r
  let U : ℝ → ℝ := fun s ↦ ∑ p ∈ jumpBall m, w p * kolmogorovKernel lam mu j s p.1 p.2
  let c : ℝ := (r : ℝ) * 2 ^ r
  let E : ℝ → ℝ := fun s ↦ Real.exp (-c * ∫ u in (0 : ℝ)..s, lam u)
  have hderiv_EU : ∀ s : ℝ, ∃ d' : ℝ,
      s ∈ Set.Ici (0 : ℝ) → HasDerivWithinAt (fun u ↦ E u * U u) d' (Set.Ici 0) s ∧ d' ≤ 0 := by
    intro s
    by_cases hs : s ∈ Set.Ici (0 : ℝ)
    · have hd_U : HasDerivWithinAt U
          (∑ p ∈ jumpBall m,
            w p *
              ((if 1 ≤ p.1 then
                  ((p.1 - 1 : ℕ) : ℝ) * lam s * kolmogorovKernel lam mu j s (p.1 - 1) p.2 else 0) +
               (if 1 ≤ p.2 then
                  ((p.1 + 1 : ℕ) : ℝ) * mu s * kolmogorovKernel lam mu j s (p.1 + 1) (p.2 - 1)
                else 0) -
               (p.1 : ℝ) * (lam s + mu s) * kolmogorovKernel lam mu j s p.1 p.2))
          (Set.Ici 0) s :=
        HasDerivWithinAt.fun_sum fun p _ ↦
          (hasDerivWithinAt_kolmogorovKernel hlam hmu j p.1 p.2 hs).const_mul (w p)
      have hd_E : HasDerivWithinAt E (-c * lam s * E s) (Set.Ici 0) s := by
        convert ((hasDerivWithinAt_integral_Ici hlam hs).const_mul (-c)).exp using 1
        simp only [E]; ring
      refine ⟨_, fun _ ↦ ⟨hd_E.mul hd_U, ?_⟩⟩
      rw [weighted_kolmogorov_telescope m w (fun p ↦ kolmogorovKernel lam mu j s p.1 p.2)
        (lam s) (mu s)]
      have hbdry_nn : 0 ≤ ∑ q ∈ jumpLevel m,
          w q * (q.1 : ℝ) * (lam s + mu s) * kolmogorovKernel lam mu j s q.1 q.2 :=
        Finset.sum_nonneg fun q _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) r)
            (Nat.cast_nonneg _)) (add_nonneg (hlam_nn s hs) (hmu_nn s hs)))
            (kolmogorovKernel_nonneg hlam_nn hmu_nn j q.1 q.2 hs)
      have hin_le :
          (if 1 ≤ m then
            ∑ q ∈ jumpBall (m - 1),
              ((w (q.1 + 1, q.2) - w q) * (q.1 : ℝ) * lam s +
               (if 1 ≤ q.1 then (w (q.1 - 1, q.2 + 1) - w q) * (q.1 : ℝ) * mu s else 0)) *
                kolmogorovKernel lam mu j s q.1 q.2
          else 0) ≤ c * lam s * U s := by
        split_ifs with hm1
        · calc
            ∑ q ∈ jumpBall (m - 1),
              ((w (q.1 + 1, q.2) - w q) * (q.1 : ℝ) * lam s +
               (if 1 ≤ q.1 then (w (q.1 - 1, q.2 + 1) - w q) * (q.1 : ℝ) * mu s else 0)) *
                kolmogorovKernel lam mu j s q.1 q.2
              ≤ ∑ q ∈ jumpBall (m - 1),
                  (c * lam s * w q) * kolmogorovKernel lam mu j s q.1 q.2 := by
                refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right ?_
                  (kolmogorovKernel_nonneg hlam_nn hmu_nn j q.1 q.2 hs)
                have hinact_zero :
                    (if 1 ≤ q.1 then (w (q.1 - 1, q.2 + 1) - w q) * (q.1 : ℝ) * mu s else 0) =
                      0 := by
                  split_ifs with hq1
                  · have hw_eq : w (q.1 - 1, q.2 + 1) = w q := by
                      simp only [w]; congr 2; omega
                    simp [hw_eq]
                  · rfl
                rw [hinact_zero, add_zero]
                have h1 := mul_le_mul_of_nonneg_right (birth_weight_diff_le q.1 q.2 r)
                  (hlam_nn s hs)
                simpa only [w, c, mul_assoc, mul_comm, mul_left_comm] using h1
            _ ≤ ∑ q ∈ jumpBall m,
                  (c * lam s * w q) * kolmogorovKernel lam mu j s q.1 q.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (jumpBall_mono (by omega)) fun q _ _ ↦
                  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hlam_nn s hs))
                    (pow_nonneg (Nat.cast_nonneg _) r))
                    (kolmogorovKernel_nonneg hlam_nn hmu_nn j q.1 q.2 hs)
            _ = c * lam s * U s := by simp only [U, Finset.mul_sum, mul_assoc]
        · exact mul_nonneg (mul_nonneg (by positivity) (hlam_nn s hs))
            (Finset.sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) r)
              (kolmogorovKernel_nonneg hlam_nn hmu_nn j q.1 q.2 hs))
      have hE_pos : 0 < E s := Real.exp_pos _
      nlinarith
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose d' hd' using hderiv_EU
  have hanti := antitoneOn_Ici_of_hasDerivWithinAt_nonpos
    (fun s hs ↦ (hd' s hs).1) (fun s hs ↦ (hd' s hs).2)
  have hle : E t * U t ≤ E 0 * U 0 := hanti (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) ht ht
  have hE0 : E 0 = 1 := by simp [E]
  have hU0 : U 0 = ((j + 1 : ℕ) : ℝ) ^ r := by
    simp only [U, kolmogorovKernel_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (j, 0)]
    · simp [w]
    · intro p _ hp
      simp [show ¬ (p.1 = j ∧ p.2 = 0) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)]
    · exact fun hnot ↦ (hnot (by rw [mem_jumpBall_iff]; omega)).elim
  rw [hE0, one_mul, hU0] at hle
  calc
    U t = Real.exp (c * ∫ u in (0 : ℝ)..t, lam u) * (E t * U t) := by
      simp only [E, ← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (c * ∫ u in (0 : ℝ)..t, lam u) * ((j + 1 : ℕ) : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = ((j + 1 : ℕ) : ℝ) ^ r * Real.exp (c * ∫ u in (0 : ℝ)..t, lam u) := mul_comm _ _

private lemma sum_finset_pow_kolmogorovKernel_le {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j r : ℕ) {t : ℝ} (ht : 0 ≤ t) (F : Finset (ℕ × ℕ)) :
    ∑ p ∈ F, ((p.1 + p.2 : ℕ) : ℝ) ^ r * kolmogorovKernel lam mu j t p.1 p.2 ≤
      ((j + 1 : ℕ) : ℝ) ^ r *
        Real.exp (((r : ℝ) * 2 ^ r) * ∫ s in (0 : ℝ)..t, lam s) := by
  let m : ℕ := max j (F.sup (fun p ↦ p.1 + 2 * p.2))
  have hsub : F ⊆ jumpBall m := fun p hp ↦ by
    rw [mem_jumpBall_iff]
    exact le_trans (Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 + 2 * q.2) hp) (le_max_right _ _)
  calc
    ∑ p ∈ F, ((p.1 + p.2 : ℕ) : ℝ) ^ r * kolmogorovKernel lam mu j t p.1 p.2
      ≤ ∑ p ∈ jumpBall m,
          ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ r * kolmogorovKernel lam mu j t p.1 p.2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (pow_nonneg (Nat.cast_nonneg _) r)
            (kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 ht)).trans
          (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast Nat.le_succ (p.1 + p.2)) r)
            (kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 ht))
    _ ≤ ((j + 1 : ℕ) : ℝ) ^ r *
          Real.exp (((r : ℝ) * 2 ^ r) * ∫ s in (0 : ℝ)..t, lam s) :=
      sum_jumpBall_pow_kolmogorovKernel_le hlam hmu hlam_nn hmu_nn j r (le_max_left _ _) ht

/-- Summability of `(n + k)^r * kolmogorovKernel lam mu j t n k` over `(n, k) : ℕ × ℕ` for every
moment order `r : ℕ` and `t ≥ 0`. -/
theorem summable_pow_mul_kolmogorovKernel {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ r * kolmogorovKernel lam mu j t p.1 p.2) :=
  summable_of_sum_le
    (fun p ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) r)
      (kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 ht))
    (sum_finset_pow_kolmogorovKernel_le hlam hmu hlam_nn hmu_nn j r ht)

/-- Summability of `kolmogorovKernel lam mu j t` over `ℕ × ℕ` for all `t ≥ 0`. -/
theorem summable_kolmogorovKernel {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun p : ℕ × ℕ ↦ kolmogorovKernel lam mu j t p.1 p.2) := by
  simpa using summable_pow_mul_kolmogorovKernel hlam hmu hlam_nn hmu_nn j 0 ht

/-- **Non-explosion (conservation of total probability)**: for continuous nonnegative intensities
`lam` and `mu` on `[0, ∞)`, `∑' p : ℕ × ℕ, kolmogorovKernel lam mu j t p.1 p.2 = 1` for all
`t ≥ 0`. -/
theorem tsum_kolmogorovKernel_eq_one {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' p : ℕ × ℕ, kolmogorovKernel lam mu j t p.1 p.2) = 1 := by
  let S : ℕ → ℝ → ℝ := fun m s ↦ ∑ p ∈ jumpBall m, kolmogorovKernel lam mu j s p.1 p.2
  let R : ℕ → ℝ → ℝ := fun m s ↦
    ∑ q ∈ jumpLevel m, (q.1 : ℝ) * (lam s + mu s) * kolmogorovKernel lam mu j s q.1 q.2
  have hS0 : ∀ m ≥ j, S m 0 = 1 := fun m hm ↦ by
    simp only [S, kolmogorovKernel_zero]
    rw [Finset.sum_eq_single (j, 0)]
    · simp
    · intro p _ hp
      simp [show ¬ (p.1 = j ∧ p.2 = 0) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)]
    · exact fun hnot ↦ (hnot (by rw [mem_jumpBall_iff]; omega)).elim
  have hS_deriv : ∀ m : ℕ, ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (S m) (-R m s) (Set.Ici 0) s := by
    intro m s hs
    have hd : HasDerivWithinAt (S m)
        (∑ p ∈ jumpBall m,
          ((if 1 ≤ p.1 then
              ((p.1 - 1 : ℕ) : ℝ) * lam s * kolmogorovKernel lam mu j s (p.1 - 1) p.2 else 0) +
           (if 1 ≤ p.2 then
              ((p.1 + 1 : ℕ) : ℝ) * mu s * kolmogorovKernel lam mu j s (p.1 + 1) (p.2 - 1)
            else 0) -
           (p.1 : ℝ) * (lam s + mu s) * kolmogorovKernel lam mu j s p.1 p.2))
        (Set.Ici 0) s :=
      HasDerivWithinAt.fun_sum fun p _ ↦ hasDerivWithinAt_kolmogorovKernel hlam hmu j p.1 p.2 hs
    have htel := weighted_kolmogorov_telescope m (fun _ ↦ 1)
      (fun p ↦ kolmogorovKernel lam mu j s p.1 p.2) (lam s) (mu s)
    simp only [one_mul, sub_self, zero_mul, ite_self, add_zero, Finset.sum_const_zero,
      zero_sub] at htel
    rwa [htel] at hd
  have hR_cont : ∀ m : ℕ, ContinuousOn (R m) (Set.Ici 0) := fun m ↦
    continuousOn_finset_sum_real _ _ fun q _ ↦
      (continuousOn_const.mul (hlam.add hmu)).mul (continuousOn_kolmogorovKernel hlam hmu j q.1 q.2)
  have hS_ftc : ∀ m ≥ j, 1 - S m t = ∫ u in (0 : ℝ)..t, R m u := by
    intro m hm
    let g : ℝ → ℝ := fun s ↦ S m s + ∫ u in (0 : ℝ)..s, R m u
    have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      simpa [g] using (hS_deriv m s hs).fun_add (hasDerivWithinAt_integral_Ici (hR_cont m) hs)
    have hgt := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
    simp only [g, intervalIntegral.integral_same, add_zero, hS0 m hm] at hgt
    linarith
  have hsum_Summable := summable_kolmogorovKernel hlam hmu hlam_nn hmu_nn j ht
  have htsum_le_one : (∑' p : ℕ × ℕ, kolmogorovKernel lam mu j t p.1 p.2) ≤ 1 := by
    refine hsum_Summable.tsum_le_of_sum_le fun F ↦ ?_
    let m : ℕ := max j (F.sup (fun p ↦ p.1 + 2 * p.2))
    have hsub : F ⊆ jumpBall m := fun p hp ↦ by
      rw [mem_jumpBall_iff]
      exact le_trans (Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 + 2 * q.2) hp) (le_max_right _ _)
    have hR_nn : 0 ≤ ∫ u in (0 : ℝ)..t, R m u :=
      intervalIntegral.integral_nonneg ht fun u hu ↦
        Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (hlam_nn u hu.1) (hmu_nn u hu.1)))
          (kolmogorovKernel_nonneg hlam_nn hmu_nn j q.1 q.2 hu.1)
    have hSm_le1 : S m t ≤ 1 := by linarith [hS_ftc m (le_max_left _ _)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
      kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 ht).trans hSm_le1
  let Bnd : ℝ → ℝ := fun u ↦
    (lam u + mu u) * (((j + 1 : ℕ) : ℝ) * Real.exp (2 * ∫ s in (0 : ℝ)..u, lam s))
  have hBnd_cont : ContinuousOn Bnd (Set.Ici 0) :=
    (hlam.add hmu).mul (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul fun u hu ↦
        (hasDerivWithinAt_integral_Ici hlam hu).continuousWithinAt)))
  let C : ℝ := ∫ u in (0 : ℝ)..t, Bnd u
  have hone_le_tsum : 1 ≤ ∑' p : ℕ × ℕ, kolmogorovKernel lam mu j t p.1 p.2 := by
    by_contra! hlt
    set ε : ℝ := 1 - ∑' p : ℕ × ℕ, kolmogorovKernel lam mu j t p.1 p.2
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
    have hSm_le : ∀ m : ℕ, S m t ≤ ∑' p : ℕ × ℕ, kolmogorovKernel lam mu j t p.1 p.2 :=
      fun m ↦ hsum_Summable.sum_le_tsum (jumpBall m) fun p _ ↦
        kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 ht
    have hM_eps : (M : ℝ) * ε ≤ ∑ m ∈ Finset.Ico j (j + M), (1 - S m t) := calc
      (M : ℝ) * ε = ∑ _m ∈ Finset.Ico j (j + M), ε := by simp
      _ ≤ ∑ m ∈ Finset.Ico j (j + M), (1 - S m t) :=
        Finset.sum_le_sum fun m _ ↦ by linarith [hSm_le m]
    have hsum_R_le : ∀ u ∈ Set.Icc (0 : ℝ) t,
        (∑ m ∈ Finset.Ico j (j + M), R m u) ≤ Bnd u := by
      intro u hu
      have hdisj : (Finset.Ico j (j + M) : Set ℕ).PairwiseDisjoint jumpLevel := by
        intro m₁ _ m₂ _ hne
        change Disjoint (jumpLevel m₁) (jumpLevel m₂)
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rw [mem_jumpLevel_iff] at hp1 hp2; exact hne (hp1.symm.trans hp2)
      have hbiU_sub : (Finset.Ico j (j + M)).biUnion jumpLevel ⊆ jumpBall (j + M) := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hpm⟩
        rw [Finset.mem_Ico] at hm; rw [mem_jumpLevel_iff] at hpm; rw [mem_jumpBall_iff]; omega
      calc
        ∑ m ∈ Finset.Ico j (j + M), R m u
          = ∑ p ∈ (Finset.Ico j (j + M)).biUnion jumpLevel,
              (p.1 : ℝ) * (lam u + mu u) * kolmogorovKernel lam mu j u p.1 p.2 :=
            (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ p ∈ jumpBall (j + M),
              (lam u + mu u) *
                (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 * kolmogorovKernel lam mu j u p.1 p.2) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hbiU_sub fun p _ _ ↦
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (add_nonneg (hlam_nn u hu.1) (hmu_nn u hu.1)))
                (kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 hu.1)).trans
              (Finset.sum_le_sum fun p _ ↦ ?_)
            have hp_le : (p.1 : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 := by
              rw [pow_one]; exact_mod_cast (by omega : p.1 ≤ p.1 + p.2 + 1)
            have h1 := mul_le_mul_of_nonneg_right hp_le
              (mul_nonneg (add_nonneg (hlam_nn u hu.1) (hmu_nn u hu.1))
                (kolmogorovKernel_nonneg hlam_nn hmu_nn j p.1 p.2 hu.1))
            linarith
        _ = (lam u + mu u) *
              ∑ p ∈ jumpBall (j + M),
                ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 * kolmogorovKernel lam mu j u p.1 p.2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Bnd u := by
            have hjb := sum_jumpBall_pow_kolmogorovKernel_le hlam hmu hlam_nn hmu_nn
              j 1 (Nat.le_add_right j M) hu.1
            have hjb' : ∑ p ∈ jumpBall (j + M),
                ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 * kolmogorovKernel lam mu j u p.1 p.2 ≤
                ((j + 1 : ℕ) : ℝ) * Real.exp (2 * ∫ s in (0 : ℝ)..u, lam s) := by
              simpa using hjb
            simpa [Bnd] using
              mul_le_mul_of_nonneg_left hjb' (add_nonneg (hlam_nn u hu.1) (hmu_nn u hu.1))
    have hR_int : ∀ m ∈ Finset.Ico j (j + M), IntervalIntegrable (R m) volume 0 t :=
      fun m _ ↦ ((hR_cont m).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hsum_le_C : (∑ m ∈ Finset.Ico j (j + M), (1 - S m t)) ≤ C := by
      have hftc_sum :
          ∑ m ∈ Finset.Ico j (j + M), (1 - S m t) =
            ∑ m ∈ Finset.Ico j (j + M), ∫ u in (0 : ℝ)..t, R m u :=
        Finset.sum_congr rfl fun m hm ↦ hS_ftc m (Finset.mem_Ico.mp hm).1
      rw [hftc_sum, ← intervalIntegral_finset_sum_real _ _ hR_int]
      exact intervalIntegral.integral_mono_on ht (intervalIntegrable_finset_sum_real _ _ hR_int)
        ((hBnd_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht) hsum_R_le
    linarith [hM_eps.trans hsum_le_C, (div_lt_iff₀ hε).mp hM]
  exact le_antisymm htsum_le_one hone_le_tsum

/-- `HasSum` form of probability conservation for `kolmogorovKernel`. -/
theorem hasSum_kolmogorovKernel_eq_one {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun p : ℕ × ℕ ↦ kolmogorovKernel lam mu j t p.1 p.2) 1 := by
  rw [← tsum_kolmogorovKernel_eq_one hlam hmu hlam_nn hmu_nn j ht]
  exact (summable_kolmogorovKernel hlam hmu hlam_nn hmu_nn j ht).hasSum

/-- **Uniform all-order polynomial moment bounds**: for every `r : ℕ` and `T ≥ 0`, there exists
`C ≥ 0` such that `(n + k)^r * stateProb P X Y t n k` is summable and its total sum is at most
`C` uniformly for all `t ∈ [0, T]`. -/
theorem uniform_moment_bound_stateProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (r : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T,
      Summable (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ r * stateProb P X Y t p.1 p.2) ∧
      (∑' p : ℕ × ℕ, ((p.1 + p.2 : ℕ) : ℝ) ^ r * stateProb P X Y t p.1 p.2) ≤ C := by
  refine ⟨((j + 1 : ℕ) : ℝ) ^ r *
      Real.exp (((r : ℝ) * 2 ^ r) * ∫ s in (0 : ℝ)..T, lam s),
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) r) (Real.exp_pos _).le, ?_⟩
  intro t ht
  have heq : (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ r * stateProb P X Y t p.1 p.2) =
      fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ) ^ r * kolmogorovKernel lam mu j t p.1 p.2 := by
    ext p; rw [stateProb_eq_kolmogorovKernel P X Y hlam hmu j ht.1 p.1 p.2]
  rw [heq]
  have hsum := summable_pow_mul_kolmogorovKernel hlam hmu hlam_nn hmu_nn j r ht.1
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun F ↦ ?_⟩
  have hint_le : ∫ s in (0 : ℝ)..t, lam s ≤ ∫ s in (0 : ℝ)..T, lam s := by
    have hlam_int : IntervalIntegrable lam volume 0 T :=
      (hlam.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hlam_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht)))
      (hlam_int.mono_set (by
        rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hT]
        exact fun x hx ↦ ⟨ht.1.trans hx.1, hx.2⟩))
    have hrem_nn : 0 ≤ ∫ s in t..T, lam s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs ↦ hlam_nn s (ht.1.trans hs.1)
    linarith
  refine (sum_finset_pow_kolmogorovKernel_le hlam hmu hlam_nn hmu_nn j r ht.1 F).trans ?_
  have hc_nn : 0 ≤ (r : ℝ) * 2 ^ r := mul_nonneg (Nat.cast_nonneg r) (by positivity)
  gcongr

end KolmogorovKernel

end Papers.arxiv_2405_06123
