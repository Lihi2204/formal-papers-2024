module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.PricingNetwork
public import Papers.arxiv_2405_20912.PricingLabels
public import Papers.arxiv_2405_20912.PricingDominance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample Helpers and Bin-Dependent AMP Dominance Counterexample

Shared finite-distribution and label-construction helpers for pricing counterexamples and examples,
together with the two-step multi-bin counterexample proving that `DominatesAMP` fails multi-step
soundness when travel-time distributions vary across
time bins (`numBins = 2` equal-cardinality bins, strictly positive distinct-arc deterministic
travel times) from Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.halfDist`: uniform two-point `FinDist` on `{a, b}` (`a < b`) with
  support, CDF, quantile, median, map, and expectation lemmas.
- `Papers.arxiv_2405_20912.dominatesAMP_twoStep_counterexample_without_binInvariant`: two-step
  counterexample showing `DominatesAMP` fails multi-step soundness without bin-invariance.

## Source correspondence

- `sections/solution_approach.tex` (Section 5.2, `arXiv:2405.20912v6`).

## Formalization notes

None (the necessity of bin-invariance for multi-step AMP dominance is formalized in
`PricingDominance.dominatesAMP_suffix_of_binInvariant`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Common Helpers for Counterexamples and Concrete Examples -/

section CounterexampleHelpers

/-- Uniform two-point distribution assigning probability `1/2` to `a` and `1/2` to `b` (`a < b`). -/
noncomputable def halfDist (a b : ℕ) (hab : a < b) : FinDist :=
  FinDist.ofFinset {a, b} (fun n ↦ if n = a then (1 : ℝ) / 2 else if n = b then 1 / 2 else 0)
    (fun _ _ ↦ by split_ifs <;> norm_num) (by rw [Finset.sum_pair hab.ne]; norm_num)
    fun n hn ↦ by simp [show n ≠ a from fun h ↦ hn (by simp [h]),
      show n ≠ b from fun h ↦ hn (by simp [h])]

/-- Pointwise probability mass of `halfDist a b`. -/
lemma halfDist_prob {a b : ℕ} (hab : a < b) (n : ℕ) :
    (halfDist a b hab).prob n =
      if n = a then (1 : ℝ) / 2 else if n = b then 1 / 2 else 0 := FinDist.prob_ofFinset ..

/-- Support `{a, b}` of `halfDist a b`. -/
lemma halfDist_support {a b : ℕ} (hab : a < b) : (halfDist a b hab).support = {a, b} := by
  dsimp only [halfDist]; rw [FinDist.support_ofFinset]; ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, by rcases hk with rfl | rfl <;> [norm_num; simp [hab.ne.symm]]⟩⟩

/-- Minimum support point `a` of `halfDist a b`. -/
lemma halfDist_minSupport {a b : ℕ} (hab : a < b) : (halfDist a b hab).minSupport = a :=
  le_antisymm ((halfDist a b hab).minSupport_le (by rw [halfDist_support]; simp))
    (by have hm := (halfDist a b hab).minSupport_mem_support; rw [halfDist_support] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)

/-- Maximum support point `b` of `halfDist a b`. -/
lemma halfDist_maxSupport {a b : ℕ} (hab : a < b) : (halfDist a b hab).maxSupport = b :=
  le_antisymm (by have hm := (halfDist a b hab).maxSupport_mem_support; rw [halfDist_support] at hm
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
    ((halfDist a b hab).le_maxSupport (by rw [halfDist_support]; simp))

/-- Cumulative distribution function of `halfDist a b`. -/
lemma halfDist_cdf {a b : ℕ} (hab : a < b) (τ : ℕ) :
    (halfDist a b hab).cdf τ = if b ≤ τ then 1 else if a ≤ τ then (1 : ℝ) / 2 else 0 := by
  rw [FinDist.cdf_eq_expect_le, FinDist.expect_def, halfDist_support, Finset.sum_pair hab.ne,
    halfDist_prob, halfDist_prob]; simp only [hab.ne.symm, ↓reduceIte]
  by_cases hb : b ≤ τ
  · simp only [hb, hab.le.trans hb, ↓reduceIte]; norm_num
  · by_cases ha : a ≤ τ <;> simp only [hb, ha, ↓reduceIte] <;> norm_num

/-- Lower `1/2`-quantile of `halfDist a b` equals `a`. -/
lemma halfDist_quantile_half {a b : ℕ} (hab : a < b) :
    (halfDist a b hab).quantile (1 / 2) = a :=
  le_antisymm ((halfDist a b hab).quantile_le_of_le_cdf (by rw [halfDist_support]; simp)
    (by rw [halfDist_cdf]; split_ifs <;> [norm_num; norm_num; omega]))
    (by simpa [halfDist_minSupport] using (halfDist a b hab).minSupport_le_quantile (1 / 2))

/-- Median of `halfDist a b` equals `a`. -/
lemma halfDist_median {a b : ℕ} (hab : a < b) : (halfDist a b hab).median = a := by
  rw [FinDist.median_def, halfDist_quantile_half]

/-- Pushforward of `halfDist a b` along a strictly increasing pair `f a < f b`. -/
lemma halfDist_map_of_lt {a b : ℕ} (hab : a < b) {f : ℕ → ℕ} (hfab : f a < f b) :
    (halfDist a b hab).map f = halfDist (f a) (f b) hfab := by
  apply FinDist.ext_prob; intro n
  rw [FinDist.prob_map, halfDist_support, Finset.sum_pair hab.ne, halfDist_prob, halfDist_prob,
    halfDist_prob]; simp only [hab.ne.symm, ↓reduceIte]
  rcases eq_or_ne n (f a) with rfl | h1
  · simp [hfab.ne]
  · rcases eq_or_ne n (f b) with rfl | h2 <;> [simp [hfab.ne.symm]; simp [h1, h2]]

/-- Expectation under `halfDist a b`. -/
lemma halfDist_expect {a b : ℕ} (hab : a < b) (f : ℕ → ℝ) :
    (halfDist a b hab).expect f = (f a + f b) / 2 := by
  rw [FinDist.expect_def, halfDist_support, Finset.sum_pair hab.ne, halfDist_prob, halfDist_prob]
  simp only [hab.ne.symm, ↓reduceIte]; ring

/-- Convolution of a Dirac mass at `a` with `d` equals translation `d.map (a + ·)`. -/
lemma dirac_add_eq (a : ℕ) (d : FinDist) :
    (FinDist.dirac a).add d = d.map (fun t ↦ a + t) := by
  apply FinDist.ext_prob; intro z
  rw [FinDist.prob_add, FinDist.prob_map, FinDist.support_dirac, Finset.sum_singleton,
    FinDist.prob_dirac, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  by_cases haz : a ≤ z
  · simp only [haz, ↓reduceIte]; by_cases hm : z - a ∈ d.support
    · rw [Finset.sum_eq_single (z - a) (fun t _ ht ↦ by simp [show z ≠ a + t by omega])
        (fun h ↦ absurd hm h), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    · rw [d.prob_eq_zero_of_notMem_support hm]
      exact (Finset.sum_eq_zero fun t _ ↦ by
        simp [show z ≠ a + t from fun h ↦ hm (by rwa [show z - a = t by omega])]).symm
  · simp only [haz, ↓reduceIte]
    exact (Finset.sum_eq_zero fun t _ ↦ by simp [show z ≠ a + t by omega]).symm

/-- Pushforward of a Dirac mass at `a` along `f`. -/
lemma map_dirac (f : ℕ → ℕ) (a : ℕ) : (FinDist.dirac a).map f = FinDist.dirac (f a) := by
  apply FinDist.ext_prob; intro n; rw [FinDist.prob_map, FinDist.support_dirac]; simp

/-- Constant map pushforward yields a Dirac mass. -/
lemma map_eq_dirac {d : FinDist} {f : ℕ → ℕ} {c : ℕ} (h : ∀ a ∈ d.support, f a = c) :
    d.map f = FinDist.dirac c := by
  apply FinDist.ext_prob; intro n; rw [FinDist.prob_map, FinDist.prob_dirac]; split_ifs with hn
  · subst hn; rw [← d.sum_prob_eq_one]; exact Finset.sum_congr rfl fun a ha ↦ by simp [h a ha]
  · exact Finset.sum_eq_zero fun a ha ↦ by simp [show n ≠ f a from fun e ↦ hn (e.trans (h a ha))]

/-- Composition of `FinDist.map`. -/
lemma finDist_map_map (d : FinDist) (f g : ℕ → ℕ) : (d.map f).map g = d.map (g ∘ f) := by
  apply FinDist.ext; rw [FinDist.map_def, FinDist.map_def, FinDist.map_def]
  exact PMF.map_comp f d.pmf g

/-- Quantile of a Dirac mass at `a` equals `a`. -/
lemma quantile_dirac (a : ℕ) (q : ℝ) : (FinDist.dirac a).quantile q = a :=
  le_antisymm (by simpa using (FinDist.dirac a).quantile_le_maxSupport q)
    (by simpa using (FinDist.dirac a).minSupport_le_quantile q)

/-- Median of a Dirac mass at `a` equals `a`. -/
lemma median_dirac (a : ℕ) : (FinDist.dirac a).median = a := by
  rw [FinDist.median_def, quantile_dirac]

/-- Finish-time step distribution from two Dirac inputs. -/
lemma stepDist_dirac_dirac (a b es proc : ℕ) :
    FinDist.stepDist (FinDist.dirac a) (FinDist.dirac b) es proc =
      FinDist.dirac (max (a + b) es + proc) := by
  rw [FinDist.stepDist_eq_map_add, dirac_add_eq, map_dirac, map_dirac]

/-- Finish-time step distribution from a Dirac predecessor and `halfDist` travel time when `es ≤
tl + a`. -/
lemma stepDist_dirac_half {tl es proc a b : ℕ} (hab : a < b) (hle : es ≤ tl + a) :
    FinDist.stepDist (FinDist.dirac tl) (halfDist a b hab) es proc =
      halfDist (tl + a + proc) (tl + b + proc) (by omega) := by
  rw [FinDist.stepDist_eq_map_add, dirac_add_eq,
    halfDist_map_of_lt hab (by omega : tl + a < tl + b)]
  convert halfDist_map_of_lt (by omega : tl + a < tl + b)
    (f := fun arr ↦ max arr es + proc) (by omega) using 2 <;> omega

/-- Timing-state finish distribution after a Dirac-to-Dirac step. -/
lemma step_dirac_dist {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {st : StochasticTravelModel.PathTimingState P}
    {j : Fin P.numTasks} {a b : ℕ} (hd : st.dist = FinDist.dirac a)
    (htr : M.travelTimeDist (P.binOf a) st.loc (some j) = FinDist.dirac b) :
    (M.stepTimingState q st j).dist =
      FinDist.dirac (max (a + b) (P.earliestStart j) + P.procTime j q) := by
  rw [M.stepTimingState_def, hd, median_dirac, htr, stepDist_dirac_dirac]

/-- Quantile finish time after a Dirac-to-Dirac step. -/
lemma step_dirac_qTime {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {st : StochasticTravelModel.PathTimingState P}
    {j : Fin P.numTasks} {a b : ℕ} (hd : st.dist = FinDist.dirac a)
    (htr : M.travelTimeDist (P.binOf a) st.loc (some j) = FinDist.dirac b) :
    (M.stepTimingState q st j).qTime =
      max (st.qTime + b) (P.earliestStart j) + P.procTime j q := by
  rw [M.stepTimingState_def, hd, median_dirac, M.quantileTravelTime_def, htr, quantile_dirac]

/-- Maximum support and median of convolving two `halfDist` variables with `es = 0, proc = 1`. -/
lemma stepDist_half_half_props {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hle : a + d ≤ b + c) :
    let s := FinDist.stepDist (halfDist a b hab) (halfDist c d hcd) 0 1
    s.maxSupport ≤ b + d + 1 ∧ s.median = a + d + 1 := by
  intro s
  have hs : s = ((halfDist a b hab).add (halfDist c d hcd)).map (fun t ↦ t + 1) := by
    dsimp only [s]; rw [FinDist.stepDist_eq_map_add]; simp only [Nat.max_zero]
  have hcdf : ∀ τ, 1 ≤ τ → s.cdf τ =
      ((halfDist (a + c) (a + d) (by omega)).cdf (τ - 1) +
        (halfDist (b + c) (b + d) (by omega)).cdf (τ - 1)) / 2 := fun τ hτ ↦ by
    rw [hs, FinDist.cdf_map]
    have h1 : (((halfDist a b hab).add (halfDist c d hcd)).expect
        (fun x ↦ if x + 1 ≤ τ then (1 : ℝ) else 0)) =
        ((halfDist a b hab).add (halfDist c d hcd)).cdf (τ - 1) := by
      rw [FinDist.cdf_eq_expect_le]; congr 1; ext x; split_ifs <;> first | rfl | omega
    rw [h1, FinDist.cdf_add, halfDist_support, Finset.sum_pair hab.ne, halfDist_prob,
      halfDist_prob]
    simp only [hab.ne.symm, ↓reduceIte]
    have hf1 : (fun y ↦ a + y) = (a + ·) := rfl
    have hf2 : (fun y ↦ b + y) = (b + ·) := rfl
    rw [halfDist_map_of_lt hcd (by omega : a + c < a + d),
      halfDist_map_of_lt hcd (by omega : b + c < b + d)]; ring
  refine ⟨?_, ?_⟩
  · have hm := s.maxSupport_mem_support
    rw [hs, FinDist.support_map, FinDist.support_add, halfDist_support, halfDist_support,
      Finset.mem_image] at hm
    obtain ⟨w, harr, heq⟩ := hm; rw [Finset.mem_image₂] at harr
    obtain ⟨x, hx, y, hy, rfl⟩ := harr; rw [hs, ← heq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  · have hmem : a + d + 1 ∈ s.support := by
      rw [hs, FinDist.support_map, FinDist.support_add, halfDist_support, halfDist_support]
      exact Finset.mem_image.mpr ⟨a + d, Finset.mem_image₂.mpr ⟨a, by simp, d, by simp, rfl⟩, rfl⟩
    have hlo : s.cdf (a + d) < 1 / 2 := by
      rw [hcdf (a + d) (by omega), halfDist_cdf, halfDist_cdf]
      split_ifs <;> try omega
      norm_num
    have hhi : 1 / 2 ≤ s.cdf (a + d + 1) := by
      rw [hcdf (a + d + 1) (by omega), halfDist_cdf, halfDist_cdf,
        show a + d + 1 - 1 = a + d by omega]
      have h0 : 0 ≤ (halfDist (b + c) (b + d) (by omega)).cdf (a + d) :=
        FinDist.cdf_nonneg _ _
      split_ifs <;> linarith
    rw [FinDist.median_def]; refine le_antisymm (s.quantile_le_of_le_cdf hmem hhi) ?_
    by_contra hlt; have hq := s.le_cdf_quantile (q := 1 / 2) (by norm_num)
    have hm := s.cdf_monotone (show s.quantile (1 / 2) ≤ a + d by omega); linarith

/-- A Dirac mass at `a ≤ d.minSupport` dominates `d` in `FsdLe`. -/
lemma fsdLe_dirac_left {a : ℕ} {d : FinDist} (ha : a ≤ d.minSupport) :
    FinDist.FsdLe (FinDist.dirac a) d := (FinDist.fsdLe_def _ _).mpr fun τ ↦ by
  rw [FinDist.cdf_dirac]; split_ifs with h
  · exact d.cdf_le_one τ
  · rw [d.cdf_eq_zero_of_lt_minSupport (lt_of_lt_of_le (Nat.not_le.mp h) ha)]

/-- Both chance and extended time-window constraints hold when `d.maxSupport` meets both bounds. -/
lemma ce_step_of_maxSupport {P : TaskRoutingProblem} {j : Fin P.numTasks} {d : FinDist}
    (hlf : d.maxSupport ≤ P.latestFinish j) (hext : d.maxSupport ≤ P.extLatestFinish j) :
    SatisfiesChanceConstraint P j d ∧ SatisfiesExtTimeWindow P j d :=
  ⟨by rw [satisfiesChanceConstraint_def, d.cdf_eq_one_of_maxSupport_le hlf]; exact P.alpha_le_one,
   (satisfiesExtTimeWindow_iff_forall_support P j d).mpr fun _ ht ↦ (d.le_maxSupport ht).trans hext⟩

/-- A support point strictly above `extLatestFinish j` refutes `SatisfiesExtTimeWindow`. -/
lemma ce_not_ext_of_support {P : TaskRoutingProblem} {j : Fin P.numTasks} {d : FinDist}
    {t : ℕ} (ht : t ∈ d.support) (hlt : P.extLatestFinish j < t) :
    ¬ SatisfiesExtTimeWindow P j d := fun h ↦ by
  have := (satisfiesExtTimeWindow_iff_forall_support P j d).mp h t ht; omega

/-- Subset inclusion for a symmetric two-bin partition of `Finset.range (2 * N)`. -/
private lemma twoBin_subset {N : ℕ} (_ : 0 < N) (b : Fin 2) {t : ℕ}
    (ht : t ∈ if b.1 = 0 then Finset.Icc 0 (N - 1) else Finset.Icc N (2 * N - 1)) :
    t ∈ Finset.range (2 * N) := by
  rw [Finset.mem_range]; split_ifs at ht <;> rw [Finset.mem_Icc] at ht <;> omega

/-- Bin membership characterization for a symmetric two-bin partition of `Finset.range (2 * N)`. -/
lemma twoBin_mem_iff {N : ℕ} {t : ℕ} (ht : t ∈ Finset.range (2 * N)) (b : Fin 2) :
    (t ∈ if b.1 = 0 then Finset.Icc 0 (N - 1) else Finset.Icc N (2 * N - 1)) ↔
      (⟨if t ≤ N - 1 then 0 else 1, by split_ifs <;> omega⟩ : Fin 2) = b := by
  rw [Finset.mem_range] at ht; rw [Fin.ext_iff]; dsimp only
  split_ifs <;> simp only [Finset.mem_Icc] <;> omega

/-- Basis skill composition placing 1 worker at level `0`. -/
def ceS0 (K : ℕ) : Fin K → ℕ := fun k ↦ if k.1 = 0 then 1 else 0

/-- Basis skill composition placing 1 worker at level `1`. -/
def ceS1 (K : ℕ) : Fin K → ℕ := fun k ↦ if k.1 = 1 then 1 else 0

/-- Convenience feasibility helper for `initLabelDMP` via `maxSupport` bounds. -/
lemma ce_initDMP_feas (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (tl : ℕ) (j : Fin P.numTasks) (hq : q ∈ P.compatProfiles j) {d : FinDist}
    (hd : (initLabelDMP P M dual q s tl j).dist = d)
    (hhor : Finset.Icc tl (initLabelDMP P M dual q s tl j).qTime ⊆ P.horizon)
    (hlf : d.maxSupport ≤ P.latestFinish j) (hext : d.maxSupport ≤ P.extLatestFinish j) :
    IsFeasibleDMPLabel P M dual q s (initLabelDMP P M dual q s tl j) :=
  isFeasibleDMPLabel_initLabelDMP P M dual q s tl j hq
    (by rwa [← initLabelDMP_qTime P M dual q s tl j])
    (by dsimp only; rw [← initLabelDMP_dist P M dual q s tl j, hd]
        exact ce_step_of_maxSupport hlf hext)

/-- Convenience feasibility helper for single-step `IsFeasibleLabel` extension. -/
lemma ce_feas_extend (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (L L' : PricingLabel P) (j : Fin P.numTasks)
    (hL : IsFeasibleLabel P M q L) (hnot : j ∉ L.path) (hq : q ∈ P.compatProfiles j)
    (hleave : L'.leaveTime = L.leaveTime) (hlast : L'.lastTask = j)
    (hpath : L'.path = L.path ++ [j])
    (hdist : L'.dist = (M.stepTimingState q L.toTimingState j).dist)
    (hqT : L'.qTime = (M.stepTimingState q L.toTimingState j).qTime)
    (hperf : ∀ i, L'.perf i = if i = j then L.perf i - 1 else L.perf i)
    (hhor : Finset.Icc L.leaveTime L'.qTime ⊆ P.horizon)
    {d : FinDist} (hd : L'.dist = d)
    (hlf : d.maxSupport ≤ P.latestFinish j) (hext : d.maxSupport ≤ P.extLatestFinish j) :
    IsFeasibleLabel P M q L' :=
  isFeasibleLabel_extend P M q L L' j hL hnot hq hleave hlast hpath hdist hqT
    (fun i ↦ by rw [hperf i]; split_ifs <;> have := hL.perf_le_one i <;> omega)
    (fun i hi ↦ by rw [hperf i] at hi; rw [hpath, List.mem_append, List.mem_singleton]
                   split_ifs at hi with hij
                   · exact Or.inr hij
                   · exact Or.inl (hL.perf_eq_zero_mem i hi))
    (hqT ▸ hhor) (by dsimp only; rw [← hdist, hd]; exact ce_step_of_maxSupport hlf hext)

/-- Convenience feasibility helper for `extendLabelAMP`. -/
lemma ce_extendAMP_feas (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) {L : PricingLabel P} {j : Fin P.numTasks}
    (hL : IsFeasibleAMPLabel P M dual q L) (hnot : j ∉ L.path) (hq : q ∈ P.compatProfiles j)
    (hhor : Finset.Icc L.leaveTime (extendLabelAMP P M dual q L j).qTime ⊆ P.horizon)
    {d : FinDist} (hd : (extendLabelAMP P M dual q L j).dist = d)
    (hlf : d.maxSupport ≤ P.latestFinish j) (hext : d.maxSupport ≤ P.extLatestFinish j) :
    IsFeasibleAMPLabel P M dual q (extendLabelAMP P M dual q L j) :=
  (isFeasibleAMPLabel_def ..).mpr
    ⟨ce_feas_extend P M q L _ j hL.feasible hnot hq
      (extendLabelAMP_leaveTime ..) (extendLabelAMP_lastTask ..) (extendLabelAMP_path ..)
      (extendLabelAMP_dist ..) (extendLabelAMP_qTime ..) (extendLabelAMP_perf P M dual q L j)
      hhor hd hlf hext,
     by rw [extendLabelAMP_cost, extendLabelAMP_leaveTime, extendLabelAMP_path, hL.cost_eq,
          ← hL.feasible.eval_eq,
          ampPrefixWeight_append_singleton P M dual q L.leaveTime hL.feasible.path_ne_nil j]⟩

/-- Convenience feasibility helper for `extendLabelDMP`. -/
lemma ce_extendDMP_feas (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    {L : PricingLabel P} {j : Fin P.numTasks}
    (hL : IsFeasibleDMPLabel P M dual q s L) (hnot : j ∉ L.path) (hq : q ∈ P.compatProfiles j)
    (hhor : Finset.Icc L.leaveTime (extendLabelDMP P M dual q s L j).qTime ⊆ P.horizon)
    {d : FinDist} (hd : (extendLabelDMP P M dual q s L j).dist = d)
    (hlf : d.maxSupport ≤ P.latestFinish j) (hext : d.maxSupport ≤ P.extLatestFinish j) :
    IsFeasibleDMPLabel P M dual q s (extendLabelDMP P M dual q s L j) :=
  (isFeasibleDMPLabel_def ..).mpr
    ⟨ce_feas_extend P M q L _ j hL.feasible hnot hq
      (extendLabelDMP_leaveTime ..) (extendLabelDMP_lastTask ..) (extendLabelDMP_path ..)
      (extendLabelDMP_dist ..) (extendLabelDMP_qTime ..) (extendLabelDMP_perf P M dual q s L j)
      hhor hd hlf hext,
     by rw [extendLabelDMP_cost, extendLabelDMP_leaveTime, extendLabelDMP_path, hL.cost_eq,
          ← hL.feasible.eval_eq,
          dmpPrefixWeight_append_singleton P M dual q s L.leaveTime hL.feasible.path_ne_nil j]⟩

end CounterexampleHelpers

/-! ### Multi-Step Failure of AMP Dominance Without Bin-Invariance -/

section AMPFailureCounterexample

private noncomputable def ampCeProblem : TaskRoutingProblem where
  numTasks := 3; numSkills := 1; numProfiles := 1; numBins := 2
  supply _ := 1; supply_pos _ := Nat.zero_lt_one; req _ _ := 1; req_antitone _ _ _ _ := le_rfl
  compatProfiles _ := {0}; compatProfiles_nonempty _ := ⟨0, by simp⟩
  procTime _ _ := 1; procTime_pos _ _ := Nat.zero_lt_one
  earliestStart i := if i.1 = 0 then 3 else 0
  latestFinish i := if i.1 = 0 then 6 else if i.1 = 1 then 10 else 11
  extLatestFinish i := if i.1 = 0 then 6 else if i.1 = 1 then 10 else 11
  es_le_lf i := by fin_cases i <;> simp
  lf_le_ext i := by fin_cases i <;> simp
  weight _ := 1; weight_nonneg _ := zero_le_one; horizon := Finset.range 14
  binSet b := if b.1 = 0 then Finset.Icc 0 6 else Finset.Icc 7 13
  binOf t := ⟨if t ≤ 6 then 0 else 1, by split_ifs <;> omega⟩
  binSet_subset b _ ht := twoBin_subset (N := 7) (by decide) b ht
  mem_binSet_iff _ ht b := twoBin_mem_iff (N := 7) ht b
  minServiceLevel := 1 / 2; alpha_nonneg := (by norm_num); alpha_le_one := (by norm_num)
  workforceQuantile := 1 / 2; gamma_nonneg := (by norm_num); gamma_le_one := (by norm_num)

private abbrev ampCeT0 : Fin ampCeProblem.numTasks := ⟨0, by decide⟩
private abbrev ampCeT1 : Fin ampCeProblem.numTasks := ⟨1, by decide⟩
private abbrev ampCeT2 : Fin ampCeProblem.numTasks := ⟨2, by decide⟩
private abbrev ampCeProf : Fin ampCeProblem.numProfiles := ⟨0, by decide⟩

private noncomputable def ampCeTravel : StochasticTravelModel ampCeProblem where
  detTravelTime u v := if u = v then 0 else 1
  delayDist b u v :=
    if u = none ∧ v = some ampCeT0 then halfDist 0 2 (by decide)
    else if u = some ampCeT0 ∧ v = some ampCeT1 then halfDist 0 1 (by decide)
    else if b.1 = 0 ∧ u = some ampCeT1 ∧ v = some ampCeT2 then FinDist.dirac 5
    else FinDist.dirac 0

private noncomputable def ampCeDual : DualSolution ampCeProblem where
  mu _ := 0; delta _ _ := 0; mu_nonneg _ := le_rfl; delta_nonpos _ _ := le_rfl

private lemma ampCeTravel_depot_t0 (b : Fin ampCeProblem.numBins) :
    ampCeTravel.travelTimeDist b none (some ampCeT0) = halfDist 1 3 (by decide) := by
  rw [StochasticTravelModel.travelTimeDist_def,
    show ampCeTravel.delayDist b none (some ampCeT0) = halfDist 0 2 (by decide) by
      simp [ampCeTravel],
    show ampCeTravel.detTravelTime none (some ampCeT0) = 1 by simp [ampCeTravel]]
  exact halfDist_map_of_lt (by decide) (by decide)

private lemma ampCeTravel_t0_t1 (b : Fin ampCeProblem.numBins) :
    ampCeTravel.travelTimeDist b (some ampCeT0) (some ampCeT1) = halfDist 1 2 (by decide) := by
  have h01 : some ampCeT0 ≠ some ampCeT1 := by intro h; cases h
  rw [StochasticTravelModel.travelTimeDist_def,
    show ampCeTravel.delayDist b (some ampCeT0) (some ampCeT1) = halfDist 0 1 (by decide) by
      simp [ampCeTravel],
    show ampCeTravel.detTravelTime (some ampCeT0) (some ampCeT1) = 1 by simp [ampCeTravel, h01]]
  exact halfDist_map_of_lt (by decide) (by decide)

private lemma ampCeTravel_t1_t2 (b : Fin ampCeProblem.numBins) :
    ampCeTravel.travelTimeDist b (some ampCeT1) (some ampCeT2) =
      FinDist.dirac (if b.1 = 0 then 6 else 1) := by
  have h12 : some ampCeT1 ≠ some ampCeT2 := by intro h; cases h
  have h01 : ampCeT1 ≠ ampCeT0 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
  have hne : (⟨1, by decide⟩ : Fin ampCeProblem.numBins) ≠ 0 := by decide
  rw [StochasticTravelModel.travelTimeDist_def,
    show ampCeTravel.detTravelTime (some ampCeT1) (some ampCeT2) = 1 by simp [ampCeTravel, h12],
    show ampCeTravel.delayDist b (some ampCeT1) (some ampCeT2) =
      FinDist.dirac (if b.1 = 0 then 5 else 0) by fin_cases b <;> simp [ampCeTravel, h01, hne],
    map_dirac]; split_ifs <;> rfl

/-- Two-step counterexample showing `DominatesAMP` fails multi-step soundness without
bin-invariance (`numBins = 2` equal-cardinality bins, strictly positive distinct-arc
deterministic travel times). -/
theorem dominatesAMP_twoStep_counterexample_without_binInvariant :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (_ : ∀ u v, u ≠ v → 0 < M.detTravelTime u v)
      (dual : DualSolution P) (q : Fin P.numProfiles)
      (L₁ L₂ : PricingLabel P) (j₁ j₂ : Fin P.numTasks),
      P.numBins = 2 ∧
      (∀ b₁ b₂ : Fin P.numBins, (P.binSet b₁).card = (P.binSet b₂).card) ∧
      IsFeasibleAMPLabel P M dual q L₁ ∧ IsFeasibleAMPLabel P M dual q L₂ ∧
      HasSafePerf P M q L₁ ∧ HasSafePerf P M q L₂ ∧ DominatesAMP P q L₁ L₂ ∧
      IsFeasibleAMPSinkLabel P M dual q
        (closeLabelAMP P M dual q (extendLabelsAMP P M dual q L₂ [j₁, j₂])) ∧
      ¬ IsFeasibleLabel P M q (extendLabelsAMP P M dual q L₁ [j₁, j₂]) := by
  let L₁ := initLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf 0 ampCeT0
  let L₂ := initLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf 2 ampCeT0
  have hcompat : ∀ i, ampCeProf ∈ ampCeProblem.compatProfiles i := fun _ ↦
    Finset.mem_singleton.mpr (Fin.ext rfl)
  have hhor : ∀ {a b}, b ≤ 13 → Finset.Icc a b ⊆ ampCeProblem.horizon := fun hb τ hτ ↦ by
    rw [Finset.mem_Icc] at hτ; change τ ∈ Finset.range 14; rw [Finset.mem_range]; omega
  have hL1_d : L₁.dist = FinDist.dirac 4 := by
    rw [initLabelAMP_dist, StochasticTravelModel.stepTimingState_def,
      StochasticTravelModel.initTimingState_def, ampCeTravel_depot_t0, FinDist.stepDist_eq_map_add,
      dirac_add_eq, halfDist_map_of_lt (by decide) (by decide : 0 + 1 < 0 + 3)]
    exact map_eq_dirac fun a ha ↦ by
      rw [halfDist_support] at ha; rcases (by simpa using ha) with rfl | rfl <;> rfl
  have hL2_d : L₂.dist = halfDist 4 6 (by decide) := by
    rw [initLabelAMP_dist, StochasticTravelModel.stepTimingState_def,
      StochasticTravelModel.initTimingState_def, ampCeTravel_depot_t0]
    exact stepDist_dirac_half (by decide) (by decide)
  have hq0 : ∀ tl ≤ 2,
      (initLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf tl ampCeT0).qTime = 4 := by
    intro tl htl; rw [initLabelAMP_qTime, StochasticTravelModel.stepTimingState_def,
      StochasticTravelModel.initTimingState_def, StochasticTravelModel.quantileTravelTime_def]
    dsimp only; rw [ampCeTravel_depot_t0, show ampCeProblem.workforceQuantile = 1 / 2 from rfl,
      halfDist_quantile_half]; change max (tl + 1) 3 + 1 = 4; omega
  have hL1_f : IsFeasibleAMPLabel ampCeProblem ampCeTravel ampCeDual ampCeProf L₁ :=
    isFeasibleAMPLabel_initLabelAMP _ _ _ _ 0 ampCeT0 (hcompat _)
      (by rw [← initLabelAMP_qTime _ _ _ _ 0 ampCeT0, hq0 0 (by decide)]; exact hhor (by decide))
      (by dsimp only; rw [← initLabelAMP_dist, hL1_d]; exact ce_step_of_maxSupport
            (by rw [FinDist.maxSupport_dirac]; decide) (by rw [FinDist.maxSupport_dirac]; decide))
  have hL2_f : IsFeasibleAMPLabel ampCeProblem ampCeTravel ampCeDual ampCeProf L₂ :=
    isFeasibleAMPLabel_initLabelAMP _ _ _ _ 2 ampCeT0 (hcompat _)
      (by rw [← initLabelAMP_qTime _ _ _ _ 2 ampCeT0, hq0 2 (by decide)]; exact hhor (by decide))
      (by dsimp only; rw [← initLabelAMP_dist, hL2_d]; exact ce_step_of_maxSupport
            (by rw [halfDist_maxSupport]; decide) (by rw [halfDist_maxSupport]; decide))
  have hdom : DominatesAMP ampCeProblem ampCeProf L₁ L₂ := by
    have hepf0 : ampCeProblem.earliestPossibleFinish ampCeT0 = 4 := by
      rw [TaskRoutingProblem.earliestPossibleFinish_def]
      have hmin : (ampCeProblem.compatProfiles ampCeT0).inf'
          (ampCeProblem.compatProfiles_nonempty ampCeT0) (ampCeProblem.procTime ampCeT0) = 1 :=
        le_antisymm (Finset.inf'_le _ (hcompat ampCeT0)) (Finset.le_inf' _ _ fun q' hq' ↦ by
          have : q' = ampCeProf := Finset.mem_singleton.mp hq'
          rw [this]; rfl)
      rw [hmin]; rfl
    have hc1 : L₁.cost = 0 := by
      rw [initLabelAMP_cost, ampArcWeightStart_def, ← initLabelAMP_dist, hL1_d,
        taskExpectedCost_def, FinDist.expect_dirac, hepf0,
        ampCeProblem.delayPenalty_of_le (t := 4) ampCeT0 (by decide)]
      simp [labelWorkforcePenalty_def, ampCeDual, ampCeProblem]
    have hc2 : L₂.cost = 1 := by
      rw [initLabelAMP_cost, ampArcWeightStart_def, ← initLabelAMP_dist, hL2_d,
        taskExpectedCost_def, halfDist_expect, hepf0,
        ampCeProblem.delayPenalty_of_le (t := 4) ampCeT0 (by decide),
        ampCeProblem.delayPenalty_of_le (t := 6) ampCeT0 (by decide)]
      simp [labelWorkforcePenalty_def, ampCeDual, ampCeProblem]; norm_num
    refine (dominatesAMP_def ..).mpr
      ⟨by rw [initLabelAMP_lastTask, initLabelAMP_lastTask], by linarith,
      fun _ _ ↦ by simp [L₁, L₂],
      (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ _ ↦ by
        rw [hL1_d, hL2_d]
        exact (FinDist.fsdLe_def _ _).mp (fsdLe_dirac_left (by rw [halfDist_minSupport])) τ,
      by rw [hL1_d, hL2_d, median_dirac, halfDist_median],
      by rw [hq0 0 (by decide), hq0 2 (by decide)]⟩
  let L₁' := extendLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf L₁ ampCeT1
  let L₁'' := extendLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf L₁' ampCeT2
  have hL1'_d : L₁'.dist = halfDist 6 7 (by decide) := by
    rw [extendLabelAMP_dist, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, initLabelAMP_lastTask,
      ampCeTravel_t0_t1, hL1_d]; exact stepDist_dirac_half (by decide) (by decide)
  have hL1_fail : ¬ IsFeasibleLabel ampCeProblem ampCeTravel ampCeProf
      (extendLabelsAMP ampCeProblem ampCeTravel ampCeDual ampCeProf L₁ [ampCeT1, ampCeT2]) := by
    intro hf; simp only [extendLabelsAMP_cons, extendLabelsAMP_nil] at hf
    have hm := hf.maxSupport_le; rw [extendLabelAMP_lastTask] at hm
    have hmem : 14 ∈ L₁''.dist.support := by
      rw [extendLabelAMP_dist, StochasticTravelModel.stepTimingState_def,
        PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, extendLabelAMP_lastTask,
        hL1'_d, halfDist_median, show ampCeProblem.binOf 6 = ⟨0, by decide⟩ from rfl,
        ampCeTravel_t1_t2 ⟨0, by decide⟩, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        FinDist.stepDist_eq_map_add, FinDist.support_map, FinDist.support_add, halfDist_support,
        FinDist.support_dirac]
      exact Finset.mem_image.mpr ⟨7 + 6, Finset.mem_image₂.mpr ⟨7, by simp, 6, by simp, rfl⟩, rfl⟩
    exact absurd ((L₁''.dist.le_maxSupport hmem).trans hm)
      (by simp [show ampCeProblem.extLatestFinish ampCeT2 = 11 from rfl])
  let L₂' := extendLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf L₂ ampCeT1
  let L₂'' := extendLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf L₂' ampCeT2
  have hL2'_eq : L₂'.dist = FinDist.stepDist (halfDist 4 6 (by decide))
      (halfDist 1 2 (by decide)) 0 1 := by
    rw [extendLabelAMP_dist, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, initLabelAMP_lastTask,
      ampCeTravel_t0_t1, hL2_d]; rfl
  obtain ⟨hL2'_max, hL2'_med⟩ := stepDist_half_half_props (a := 4) (b := 6) (c := 1) (d := 2)
    (by decide) (by decide) (by decide)
  rw [← hL2'_eq] at hL2'_max hL2'_med
  have hL2'_q : L₂'.qTime = 6 := by
    rw [extendLabelAMP_qTime, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_qTime, PricingLabel.toTimingState_loc, hq0 2 (by decide),
      initLabelAMP_lastTask, StochasticTravelModel.quantileTravelTime_def, ampCeTravel_t0_t1,
      show ampCeProblem.workforceQuantile = 1 / 2 from rfl, halfDist_quantile_half]; decide
  have hL2'_f : IsFeasibleAMPLabel ampCeProblem ampCeTravel ampCeDual ampCeProf L₂' :=
    ce_extendAMP_feas _ _ _ _ hL2_f (by simp [L₂, show ampCeT1 ≠ ampCeT0 by decide]) (hcompat _)
      (by rw [initLabelAMP_leaveTime, hL2'_q]; exact hhor (by decide)) rfl
      (hL2'_max.trans (by decide)) (hL2'_max.trans (by decide))
  have hL2''_max : L₂''.dist.maxSupport ≤ 11 := by
    have heq : L₂''.dist = L₂'.dist.map (fun t ↦ t + 2) := by
      rw [extendLabelAMP_dist, StochasticTravelModel.stepTimingState_def,
        PricingLabel.toTimingState_dist, PricingLabel.toTimingState_loc, extendLabelAMP_lastTask,
        hL2'_med, show ampCeProblem.binOf 7 = ⟨1, by decide⟩ from rfl,
        ampCeTravel_t1_t2 ⟨1, by decide⟩, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        FinDist.stepDist_eq_map_add, FinDist.add_comm, dirac_add_eq, finDist_map_map]
      dsimp only
      refine congrArg (FinDist.map · L₂'.dist) ?_
      ext t; simp only [Function.comp_apply, ampCeProblem, OfNat.ofNat_ne_zero, ↓reduceIte]; omega
    rw [heq]; have hm := (L₂'.dist.map (fun t ↦ t + 2)).maxSupport_mem_support
    rw [FinDist.support_map, Finset.mem_image] at hm; obtain ⟨a, ha, heq2⟩ := hm
    rw [← heq2]; have := (L₂'.dist.le_maxSupport ha).trans hL2'_max; omega
  have hL2''_q : L₂''.qTime = 8 := by
    rw [extendLabelAMP_qTime, StochasticTravelModel.stepTimingState_def,
      PricingLabel.toTimingState_dist, PricingLabel.toTimingState_qTime,
      PricingLabel.toTimingState_loc, hL2'_q, extendLabelAMP_lastTask,
      StochasticTravelModel.quantileTravelTime_def, hL2'_med,
      show ampCeProblem.binOf 7 = ⟨1, by decide⟩ from rfl, ampCeTravel_t1_t2 ⟨1, by decide⟩,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), quantile_dirac]; decide
  have hL2''_f : IsFeasibleAMPLabel ampCeProblem ampCeTravel ampCeDual ampCeProf L₂'' :=
    ce_extendAMP_feas _ _ _ _ hL2'_f
      (by simp [L₂', L₂, show ampCeT2 ≠ ampCeT0 by decide, show ampCeT2 ≠ ampCeT1 by decide])
      (hcompat _)
      (by rw [extendLabelAMP_leaveTime, initLabelAMP_leaveTime, hL2''_q]; exact hhor (by decide))
      rfl (hL2''_max.trans (by decide)) (hL2''_max.trans (by decide))
  have hclose2 : IsFeasibleAMPSinkLabel ampCeProblem ampCeTravel ampCeDual ampCeProf
      (closeLabelAMP ampCeProblem ampCeTravel ampCeDual ampCeProf
        (extendLabelsAMP ampCeProblem ampCeTravel ampCeDual ampCeProf L₂ [ampCeT1, ampCeT2])) := by
    simp only [extendLabelsAMP_cons, extendLabelsAMP_nil]
    refine isFeasibleAMPSinkLabel_closeLabelAMP _ _ _ _ L₂'' hL2''_f ?_
    rw [StochasticTravelModel.quantileTravelTime_def, extendLabelAMP_lastTask,
      StochasticTravelModel.travelTimeDist_def,
      show ampCeTravel.delayDist (ampCeProblem.binOf L₂''.dist.median) (some ampCeT2) none =
        FinDist.dirac 0 by simp [ampCeTravel],
      show ampCeTravel.detTravelTime (some ampCeT2) none = 1 by simp [ampCeTravel], map_dirac,
      quantile_dirac, hL2''_q, extendLabelAMP_leaveTime, extendLabelAMP_leaveTime,
      initLabelAMP_leaveTime]; exact hhor (by decide)
  have hcard : ∀ b : Fin ampCeProblem.numBins, (ampCeProblem.binSet b).card = 7 := fun b ↦ by
    fin_cases b <;> decide
  exact ⟨ampCeProblem, ampCeTravel, fun u v huv ↦ by
      change 0 < if u = v then 0 else 1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]; exact Nat.zero_lt_one,
    ampCeDual, ampCeProf, L₁, L₂, ampCeT1, ampCeT2, rfl,
    fun b₁ b₂ ↦ (hcard b₁).trans (hcard b₂).symm, hL1_f, hL2_f,
    HasExactPerf.to_safe ((hasExactPerf_def _).mpr fun _ ↦ by simp [L₁]),
    HasExactPerf.to_safe ((hasExactPerf_def _).mpr fun _ ↦ by simp [L₂]), hdom, hclose2, hL1_fail⟩

end AMPFailureCounterexample

end Papers.arxiv_2405_20912
