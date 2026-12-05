module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BoundedDifferences
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2404_19081.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.McDiarmid.Independent
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Probability.Distributions.Hypergeometric.Complement
import TauCeti.Probability.Distributions.Hypergeometric.Moments

/-!
# Preliminaries, Concentration Inequalities, and Permutation Averaging

This module formalizes Section 2 (`main.tex:705-772`) of Flin and Mittal (`arXiv:2404.19081`),
together with the hypergeometric lower-tail Chernoff bound (Hoeffding 1963, Theorem 4, used in
`main.tex:1363-1373`), the adapted martingale Hoeffding bound for sequential coloring costs,
random-permutation predecessor-degree uniformity, and elementary analytic inequalities.

## Main results

* `Papers.arxiv_2404_19081.prop_avg`: Proposition 2.1 (`prop:avg`, `main.tex:709-730`),
  monotone prefix/total/suffix average inequalities.
* `Papers.arxiv_2404_19081.prop_chernoff_lower`,
  `Papers.arxiv_2404_19081.prop_chernoff_upper`: Proposition 2.2 (`prop:chernoff`,
  `main.tex:739-747`), multiplicative Chernoff bounds via `Cslib.Probability.PMF`.
* `Papers.arxiv_2404_19081.prop_hoeffding`: Proposition 2.3 (`prop:hoeffding`,
  `main.tex:751-756`), Hoeffding bound via `TauCeti.Probability.McDiarmid.Independent`.
* `Papers.arxiv_2404_19081.prop_bounded_diff`: Proposition 2.4 (`prop:bounded-diff`,
  `main.tex:760-771`), bounded differences inequality via `TauCeti.Probability.McDiarmid`.
* `Papers.arxiv_2404_19081.adapted_hoeffding_upper`: adapted martingale Hoeffding bound on
  finite product `PMF`s.
* `Papers.arxiv_2404_19081.hypergeometric_lower_tail`: lower-tail Chernoff bound for
  `TauCeti.Probability.hypergeometricMeasure` proved unconditionally via falling-factorial
  moments and Stirling numbers.
* `Papers.arxiv_2404_19081.sum_predDegree_perm_eq`: predecessor degree $d_v^\pi$ is uniformly
  distributed over $\{0, \ldots, d_v\}$ for a uniform permutation $\pi$.
-/

public section

namespace Papers.arxiv_2404_19081

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Proposition 2.1: Monotone Averages (`prop:avg`, `main.tex:709-730`) -/

/-- **Proposition 2.1 (`prop:avg`, `main.tex:709-730`)**: for a non-decreasing sequence
$a_0 \le \dots \le a_{m-1}$ with $m \ge 2$ and $1 \le j < m$, the average of the first $j$ terms
is at most the total average, which is at most the average of the remaining $m - j$ terms. -/
theorem prop_avg {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) {a : Fin m → ℝ} (ha : Monotone a) :
    (1 / (j : ℝ)) * (∑ k ∈ univ.filter (fun k : Fin m => k.1 < j), a k) ≤
      (1 / (m : ℝ)) * (∑ k : Fin m, a k) ∧
    (1 / (m : ℝ)) * (∑ k : Fin m, a k) ≤
      (1 / ((m - j : ℕ) : ℝ)) * (∑ k ∈ univ.filter (fun k : Fin m => j ≤ k.1), a k) := by
  set L := univ.filter (fun k : Fin m => k.1 < j)
  set R := univ.filter (fun k : Fin m => j ≤ k.1)
  have hLcard : L.card = j := by
    have hbij : L.card = (range j).card := by
      refine card_bij (fun k _ => k.1) (fun k hk => by simpa [L] using hk)
        (fun _ _ _ _ h => Fin.ext h) fun i hi => ?_
      have hij : i < j := mem_range.mp hi
      exact ⟨⟨i, hij.trans hjm⟩, by simp [L, hij], rfl⟩
    simpa using hbij
  have hRcard : R.card = m - j := by
    have hdisj : Disjoint L R := by
      rw [disjoint_left]
      intro k hkL hkR
      simp only [L, R, mem_filter, mem_univ, true_and] at hkL hkR
      omega
    have hunion : L ∪ R = univ := by
      ext k
      simp only [L, R, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    have hsum := card_union_of_disjoint hdisj
    rw [hunion, card_univ, Fintype.card_fin, hLcard] at hsum
    omega
  have hsplit : ∑ k : Fin m, a k = ∑ k ∈ L, a k + ∑ k ∈ R, a k := by
    rw [← sum_union]
    · congr 1
      ext k
      simp only [L, R, mem_union, mem_filter, mem_univ, true_and, true_iff]
      omega
    · rw [disjoint_left]
      intro k hkL hkR
      simp only [L, R, mem_filter, mem_univ, true_and] at hkL hkR
      omega
  have hjpos : (0 : ℝ) < j := by positivity
  have hmjpos : (0 : ℝ) < (m - j : ℕ) := by
    have : 0 < m - j := by omega
    positivity
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    positivity
  have hLR : (1 / (j : ℝ)) * (∑ k ∈ L, a k) ≤ (1 / ((m - j : ℕ) : ℝ)) * (∑ k ∈ R, a k) := by
    let p : Fin m := ⟨j - 1, by omega⟩
    let q : Fin m := ⟨j, hjm⟩
    have hpq : a p ≤ a q := ha (show p ≤ q by change j - 1 ≤ j; omega)
    have hLle : ∑ k ∈ L, a k ≤ j * a p := by
      calc ∑ k ∈ L, a k ≤ ∑ _k ∈ L, a p := sum_le_sum fun k hk => by
            have hk' : k.1 < j := (mem_filter.mp hk).2
            exact ha (show k ≤ p by change k.1 ≤ j - 1; omega)
        _ = j * a p := by rw [sum_const, hLcard, nsmul_eq_mul]
    have hRge : (m - j : ℕ) * a q ≤ ∑ k ∈ R, a k := by
      calc (m - j : ℕ) * a q = ∑ _k ∈ R, a q := by rw [sum_const, hRcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ R, a k := sum_le_sum fun k hk => by
            have hk' : j ≤ k.1 := (mem_filter.mp hk).2
            exact ha (show q ≤ k by change j ≤ k.1; omega)
    have h1 : (1 / (j : ℝ)) * (∑ k ∈ L, a k) ≤ a p := by
      rw [one_div, inv_mul_le_iff₀ hjpos]
      exact hLle
    have h2 : a q ≤ (1 / ((m - j : ℕ) : ℝ)) * (∑ k ∈ R, a k) := by
      rw [one_div, le_inv_mul_iff₀ hmjpos]
      exact hRge
    linarith
  have hmcast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm.le
  have hconv : (1 / (m : ℝ)) * (∑ k : Fin m, a k) =
      ((j : ℝ) / m) * ((1 / (j : ℝ)) * ∑ k ∈ L, a k) +
      (((m - j : ℕ) : ℝ) / m) * ((1 / ((m - j : ℕ) : ℝ)) * ∑ k ∈ R, a k) := by
    rw [hsplit]
    field_simp
  constructor <;> rw [hconv]
  · have hsum1 : ((j : ℝ) / m) + (((m - j : ℕ) : ℝ) / m) = 1 := by
      rw [hmcast]; field_simp; ring
    have hjm_eq : (j : ℝ) / m = 1 - ((m - j : ℕ) : ℝ) / m := by linarith
    have hcoef : (0 : ℝ) ≤ ((m - j : ℕ) : ℝ) / m := by positivity
    rw [hjm_eq]
    nlinarith
  · have hsum1 : ((j : ℝ) / m) + (((m - j : ℕ) : ℝ) / m) = 1 := by
      rw [hmcast]; field_simp; ring
    have hmj_eq : ((m - j : ℕ) : ℝ) / m = 1 - (j : ℝ) / m := by linarith
    have hcoef : (0 : ℝ) ≤ (j : ℝ) / m := by positivity
    rw [hmj_eq]
    nlinarith

/-- Prefix-average form of Proposition 2.1 on `Finset.range`: for `f` non-decreasing on
`{0, ..., m - 1}` and `1 ≤ r ≤ m`, the average of the first `r` terms is at most the average of
all `m` terms. -/
theorem prop_avg_range {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) {f : ℕ → ℝ}
    (hf : ∀ i j, i ≤ j → j < m → f i ≤ f j) :
    (1 / (r : ℝ)) * (∑ i ∈ range r, f i) ≤ (1 / (m : ℝ)) * (∑ i ∈ range m, f i) := by
  rcases eq_or_lt_of_le hrm with rfl | hlt
  · exact le_rfl
  · have havg := (prop_avg hr1 hlt (a := fun k : Fin m => f k.1)
      (fun x y hxy => hf x.1 y.1 hxy y.2)).1
    have hL : ∑ k ∈ univ.filter (fun k : Fin m => k.1 < r), f k.1 = ∑ i ∈ range r, f i := by
      refine sum_bij (fun k _ => k.1) (fun k hk => mem_range.mpr (mem_filter.mp hk).2)
        (fun _ _ _ _ h => Fin.ext h) (fun i hi => ?_) (fun _ _ => rfl)
      have hir : i < r := mem_range.mp hi
      exact ⟨⟨i, hir.trans hlt⟩, by simp [hir], rfl⟩
    have hTot : ∑ k : Fin m, f k.1 = ∑ i ∈ range m, f i := Fin.sum_univ_eq_sum_range f m
    rwa [hL, hTot] at havg

/-- Suffix-average form of Proposition 2.1 for antitone sequences on `{1, ..., m}`: if `f` is
non-increasing on `{1, ..., m}` and `1 ≤ r ≤ m`, the average of the last `r` values
`f (m + 1 - r), ..., f m` is at most the average of `f 1, ..., f m`. -/
theorem prop_avg_antitone_Icc {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) {f : ℕ → ℝ}
    (hf : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → f j ≤ f i) :
    (1 / (r : ℝ)) * (∑ i ∈ Icc (m + 1 - r) m, f i) ≤ (1 / (m : ℝ)) * (∑ i ∈ Icc 1 m, f i) := by
  have hmono : ∀ a b, a ≤ b → b < m → f (m - a) ≤ f (m - b) := fun a b hab hbm =>
    hf (m - b) (m - a) (by omega) (by omega) (by omega)
  have h := prop_avg_range hr1 hrm hmono
  have h1 : ∑ i ∈ range r, f (m - i) = ∑ i ∈ Icc (m + 1 - r) m, f i := by
    refine sum_bij (fun i _ => m - i) (fun i hi => ?_) (fun a ha b hb hab => ?_)
      (fun j hj => ?_) (fun _ _ => rfl)
    · have := mem_range.mp hi
      simp only [mem_Icc]; omega
    · have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      omega
    · have hj' := mem_Icc.mp hj
      exact ⟨m - j, mem_range.mpr (by omega), by omega⟩
  have h2 : ∑ i ∈ range m, f (m - i) = ∑ i ∈ Icc 1 m, f i := by
    refine sum_bij (fun i _ => m - i) (fun i hi => ?_) (fun a ha b hb hab => ?_)
      (fun j hj => ?_) (fun _ _ => rfl)
    · have := mem_range.mp hi
      simp only [mem_Icc]; omega
    · have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      omega
    · have hj' := mem_Icc.mp hj
      exact ⟨m - j, mem_range.mpr (by omega), by omega⟩
  rwa [h1, h2] at h

/-- Reverse-average form of Proposition 2.1 on `Finset.range`: for `f` non-increasing on
`{0, ..., m - 1}` and `1 ≤ r ≤ m`, the average of the first `r` terms is at least the average of
all `m` terms. -/
theorem prop_avg_antitone_range {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) {f : ℕ → ℝ}
    (hf : ∀ i j, i ≤ j → j < m → f j ≤ f i) :
    (1 / (m : ℝ)) * (∑ i ∈ range m, f i) ≤ (1 / (r : ℝ)) * (∑ i ∈ range r, f i) := by
  have h := prop_avg_range hr1 hrm (f := fun i => -f i) fun i j hij hjm =>
    neg_le_neg (hf i j hij hjm)
  simp only [sum_neg_distrib, mul_neg, neg_le_neg_iff] at h
  exact h

/-! ### Proposition 2.2: Multiplicative Chernoff Bounds (`prop:chernoff`, `main.tex:739-747`) -/

/-- **Proposition 2.2 (Chernoff lower tail, `prop:chernoff`, `main.tex:739-743`)**: for independent
random variables in `[0, 1]` and `ε ∈ (0, 1)`, the probability that their sum is strictly less than
`(1 - ε) * μ` is at most `exp (-ε² μ / 2)`. -/
theorem prop_chernoff_lower {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    let μ := ∑ i, ∑ a, (p i a).toReal * score i a
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | ∑ i, score i (x i) < (1 - ε) * μ}).toReal ≤
      Real.exp (-(ε ^ 2 * μ / 2)) := by
  intro μ
  have hsub : {x : ∀ i, α i | ∑ i, score i (x i) < (1 - ε) * μ} ⊆
      {x : ∀ i, α i | ∑ i, score i (x i) ≤ (1 - ε) * μ} := fun _ hx =>
    Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans
    (Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore le_rfl hε0.le)

/-- **Proposition 2.2 (Chernoff upper tail, `prop:chernoff`, `main.tex:744-746`)**: for independent
random variables in `[0, 1]` and `ε > 0`, the probability that their sum strictly exceeds
`(1 + ε) * μ` is at most `exp (-ε² μ / (2 + ε))`. -/
theorem prop_chernoff_upper {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {ε : ℝ} (hε0 : 0 < ε) :
    let μ := ∑ i, ∑ a, (p i a).toReal * score i a
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | (1 + ε) * μ < ∑ i, score i (x i)}).toReal ≤
      Real.exp (-(ε ^ 2 * μ / (2 + ε))) := by
  intro μ
  have hsub : {x : ∀ i, α i | (1 + ε) * μ < ∑ i, score i (x i)} ⊆
      {x : ∀ i, α i | (1 + ε) * μ ≤ ∑ i, score i (x i)} := fun _ hx =>
    Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans
    (Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score hscore le_rfl hε0.le)

/-! ### Propositions 2.3 & 2.4: Hoeffding and Bounded Differences (`main.tex:751-771`) -/

/-- **Proposition 2.4 (Bounded Differences, `prop:bounded-diff`, `main.tex:760-771`)**:
for independent coordinates `X i` and a measurable function `f` with coordinate oscillations bounded
by `d i ≥ 0`, the upper tail at deviation `t > 0` is at most `exp (-2 t² / ∑ i, d i ^ 2)`. -/
theorem prop_bounded_diff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {X : ∀ i, Ω → β i}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (f : (∀ i, β i) → ℝ) (hf : Measurable f)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hbd : ∀ (i : ι) (x x' : ∀ j, β j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ d i)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | (∫ ω', f (fun i => X i ω') ∂P) + t < f (fun i => X i ω)} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, d i ^ 2) := by
  have := hindep.isProbabilityMeasure
  let c : ι → ℝ≥0 := fun i => ⟨d i, hd i⟩
  have hsub : {ω | (∫ ω', f (fun i => X i ω') ∂P) + t < f (fun i => X i ω)} ⊆
      {ω | t ≤ f (fun i => X i ω) - ∫ ω', f (fun i => X i ω') ∂P} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  refine (measureReal_mono hsub).trans ?_
  have hmc := hindep.measureReal_sub_integral_ge_le_of_bounded_differences hX f hf c
    (fun i x x' hxx' => hbd i x x' hxx') ht.le
  have hsum : ∑ i : ι, (c i : ℝ) ^ 2 = ∑ i : ι, d i ^ 2 := rfl
  rwa [hsum] at hmc

/-- **Proposition 2.3 (Hoeffding Bound, `prop:hoeffding`, `main.tex:751-756`)**: for independent
real-valued random variables `X i` with `a i ≤ X i ω ≤ b i`, their sum exceeds its expectation by
more than `t > 0` with probability at most `exp (-2 t² / ∑ i, (b i - a i) ^ 2)`. -/
theorem prop_hoeffding {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, Measurable (X i)) (a b : Fin n → ℝ)
    (hab : ∀ i, a i ≤ b i) (hbound : ∀ i ω, a i ≤ X i ω ∧ X i ω ≤ b i)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | (∫ ω', (∑ i, X i ω') ∂P) + t < ∑ i, X i ω} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have := hindep.isProbabilityMeasure
  let clamp (i : Fin n) (x : ℝ) : ℝ := max (a i) (min (b i) x)
  let f : (Fin n → ℝ) → ℝ := fun v => ∑ i, clamp i (v i)
  have hf_meas : Measurable f := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.max (measurable_const.min (measurable_pi_apply i))
  have hclamp_eq (i : Fin n) (ω : Ω) : clamp i (X i ω) = X i ω := by
    simp only [clamp, min_eq_right (hbound i ω).2, max_eq_right (hbound i ω).1]
  have hf_eq (ω : Ω) : f (fun i => X i ω) = ∑ i, X i ω :=
    Finset.sum_congr rfl fun i _ => hclamp_eq i ω
  have hclamp_mem (i : Fin n) (x : ℝ) : a i ≤ clamp i x ∧ clamp i x ≤ b i :=
    ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩
  have hbd : ∀ (i : Fin n) (x x' : Fin n → ℝ), (∀ l, l ≠ i → x l = x' l) →
      |f x - f x'| ≤ b i - a i := by
    intro i x x' hxx'
    have hrest : ∑ l ∈ univ.erase i, clamp l (x l) = ∑ l ∈ univ.erase i, clamp l (x' l) :=
      sum_congr rfl fun l hl => by rw [hxx' l (mem_erase.mp hl).1]
    have hdiff : f x - f x' = clamp i (x i) - clamp i (x' i) := by
      simp only [f]
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), hrest]
      ring
    rw [hdiff, abs_sub_le_iff]
    have hx := hclamp_mem i (x i)
    have hx' := hclamp_mem i (x' i)
    constructor <;> linarith
  have h := prop_bounded_diff hindep (fun i => (hX i).aemeasurable) f hf_meas
    (fun i => b i - a i) (fun i => sub_nonneg.mpr (hab i)) hbd ht
  simpa only [hf_eq] using h

/-! ### Adapted Martingale Hoeffding Bound on Product PMFs -/

private theorem adapted_mgf_le :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
      (p : ∀ i, PMF (α i)) (C : Fin n → (∀ j, α j) → ℝ) (μ : Fin n → ℝ)
      {B : ℝ}, 0 ≤ B →
      (∀ (i : Fin n) (x y : ∀ j, α j), (∀ j, j ≤ i → x j = y j) → C i x = C i y) →
      (∀ (i : Fin n) (x : ∀ j, α j),
        (∀ j, x j ∈ (p j).support) → C i x ∈ Set.Icc 0 B) →
      (∀ (i : Fin n) (x : ∀ j, α j),
        (∀ j, x j ∈ (p j).support) →
        ∑ a : α i, (p i a).toReal * C i (Function.update x i a) ≤ μ i) →
      ∀ {lam : ℝ}, 0 ≤ lam →
      ∑ x, (Cslib.Probability.PMF.pi p x).toReal * Real.exp (lam * ∑ i, (C i x - μ i)) ≤
        Real.exp (n * lam ^ 2 * B ^ 2 / 8)
  | 0, _, _, p, _, _, _, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one,
        Nat.cast_zero, zero_mul, zero_div]
      exact (Cslib.Probability.PMF.sum_toReal (Cslib.Probability.PMF.pi p)).le
  | n + 1, α, _, p, C, μ, B, hB, hadapt, hbound, hmean, lam, hlam => by
      classical
      let pInit : ∀ j : Fin n, PMF (α j.castSucc) := fun j => p j.castSucc
      let a0 : α (Fin.last n) := (p (Fin.last n)).support_nonempty.some
      have ha0 : a0 ∈ (p (Fin.last n)).support := (p (Fin.last n)).support_nonempty.some_mem
      let CInit : ∀ j : Fin n, (∀ k : Fin n, α k.castSucc) → ℝ :=
        fun j x => C j.castSucc (Fin.snoc x a0)
      let μInit : Fin n → ℝ := fun j => μ j.castSucc
      have hsnoc_eq (x : ∀ k : Fin n, α k.castSucc) (a : α (Fin.last n)) (j : Fin n) :
          C j.castSucc (Fin.snoc x a) = CInit j x :=
        hadapt j.castSucc _ _ fun k hk => by
          have hklt : k.1 < n := lt_of_le_of_lt hk j.2
          have : k = (⟨k.1, hklt⟩ : Fin n).castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hsnoc_supp (x : ∀ k : Fin n, α k.castSucc) (hx : ∀ j, x j ∈ (pInit j).support)
          (a : α (Fin.last n)) (ha : a ∈ (p (Fin.last n)).support) :
          ∀ j : Fin (n + 1), Fin.snoc x a j ∈ (p j).support := by
        intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simpa [Fin.snoc_last] using ha
        · simpa [Fin.snoc_castSucc] using hx k
      have hIH : ∑ x, (Cslib.Probability.PMF.pi pInit x).toReal *
            Real.exp (lam * ∑ j : Fin n, (CInit j x - μInit j)) ≤
          Real.exp (n * lam ^ 2 * B ^ 2 / 8) := by
        refine adapted_mgf_le pInit CInit μInit hB
          (fun j x y hxy => hadapt j.castSucc _ _ fun k hk => by
            have hklt : k.1 < n := lt_of_le_of_lt hk j.2
            have : k = (⟨k.1, hklt⟩ : Fin n).castSucc := Fin.ext rfl
            rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hxy ⟨k.1, hklt⟩ (Fin.le_def.mpr hk))
          (fun j x hx => hbound j.castSucc (Fin.snoc x a0) (hsnoc_supp x hx a0 ha0))
          (fun j x hx => ?_) hlam
        have hupd (b : α j.castSucc) :
            CInit j (Function.update x j b) =
              C j.castSucc (Function.update (Fin.snoc x a0) j.castSucc b) := by
          refine hadapt j.castSucc _ _ fun k hk => ?_
          have hklt : k.1 < n := lt_of_le_of_lt hk j.2
          let k' : Fin n := ⟨k.1, hklt⟩
          have hk' : k = k'.castSucc := Fin.ext rfl
          rw [hk', Fin.snoc_castSucc]
          by_cases hkj : k' = j
          · subst hkj; simp
          · have hkj' : k'.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_inj.mp h)
            simp [Function.update_of_ne hkj, Function.update_of_ne hkj', Fin.snoc_castSucc]
        simp_rw [hupd]
        exact hmean j.castSucc (Fin.snoc x a0) (hsnoc_supp x hx a0 ha0)
      let e : (∀ j : Fin (n + 1), α j) ≃ (∀ j : Fin n, α j.castSucc) × α (Fin.last n) :=
        { toFun := fun x => (Fin.init x, x (Fin.last n))
          invFun := fun y => Fin.snoc y.1 y.2
          left_inv := fun x => Fin.snoc_init_self x
          right_inv := fun ⟨x, a⟩ => Prod.ext (Fin.init_snoc a x) (Fin.snoc_last a x) }
      have hpi_snoc (x : ∀ j : Fin n, α j.castSucc) (a : α (Fin.last n)) :
          (Cslib.Probability.PMF.pi p (Fin.snoc x a)).toReal =
            (Cslib.Probability.PMF.pi pInit x).toReal * (p (Fin.last n) a).toReal := by
        simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, ENNReal.toReal_mul, pInit]
      have hstep (x : ∀ j : Fin n, α j.castSucc)
          (hx : ∀ j, x j ∈ (pInit j).support) :
          ∑ a : α (Fin.last n), (p (Fin.last n) a).toReal *
              Real.exp (lam * (C (Fin.last n) (Fin.snoc x a) - μ (Fin.last n))) ≤
            Real.exp (lam ^ 2 * B ^ 2 / 8) := by
        let g : α (Fin.last n) → ℝ := fun a => C (Fin.last n) (Fin.snoc x a)
        have hg_mean : ∑ a : α (Fin.last n), (p (Fin.last n) a).toReal * g a ≤ μ (Fin.last n) := by
          have hupd (a : α (Fin.last n)) :
              Fin.snoc x a = Function.update (Fin.snoc x a0) (Fin.last n) a := by
            funext j
            refine Fin.lastCases ?_ (fun k => ?_) j
            · rw [Fin.snoc_last, Function.update_self]
            · rw [Function.update_of_ne (Fin.castSucc_ne_last k), Fin.snoc_castSucc,
                Fin.snoc_castSucc]
          have hmean' := hmean (Fin.last n) (Fin.snoc x a0) (hsnoc_supp x hx a0 ha0)
          refine (sum_congr rfl fun a _ => ?_).trans_le hmean'
          dsimp only [g]
          rw [hupd a]
        have hhoeff := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le (p (Fin.last n)) g
          (a := 0) (b := B)
          (fun a ha => hbound (Fin.last n) (Fin.snoc x a) (hsnoc_supp x hx a ha)) lam
        rw [sub_zero] at hhoeff
        refine (sum_le_sum fun a _ => ?_).trans hhoeff
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
        nlinarith
      calc ∑ x, (Cslib.Probability.PMF.pi p x).toReal * Real.exp (lam * ∑ i, (C i x - μ i))
          = ∑ y : (∀ j : Fin n, α j.castSucc) × α (Fin.last n),
              (Cslib.Probability.PMF.pi p (Fin.snoc y.1 y.2)).toReal *
                Real.exp (lam * ∑ i, (C i (Fin.snoc y.1 y.2) - μ i)) := by
            rw [← Fintype.sum_equiv e.symm]
            intro y; rfl
        _ = ∑ x : ∀ j : Fin n, α j.castSucc,
              (Cslib.Probability.PMF.pi pInit x).toReal *
                Real.exp (lam * ∑ j : Fin n, (CInit j x - μInit j)) *
                (∑ a : α (Fin.last n), (p (Fin.last n) a).toReal *
                  Real.exp (lam * (C (Fin.last n) (Fin.snoc x a) - μ (Fin.last n)))) := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [hpi_snoc, Fin.sum_univ_castSucc]
            simp_rw [hsnoc_eq]
            rw [mul_add, Real.exp_add]
            ring
        _ ≤ ∑ x : ∀ j : Fin n, α j.castSucc,
              (Cslib.Probability.PMF.pi pInit x).toReal *
                Real.exp (lam * ∑ j : Fin n, (CInit j x - μInit j)) *
                Real.exp (lam ^ 2 * B ^ 2 / 8) := by
            refine sum_le_sum fun x _ => ?_
            by_cases hx : ∀ j, x j ∈ (pInit j).support
            · exact mul_le_mul_of_nonneg_left (hstep x hx)
                (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
            · have hzero : Cslib.Probability.PMF.pi pInit x = 0 :=
                (Cslib.Probability.PMF.pi pInit).apply_eq_zero_iff x |>.mpr
                  (by rwa [Cslib.Probability.PMF.mem_support_pi_iff])
              simp [hzero]
        _ = (∑ x : ∀ j : Fin n, α j.castSucc,
              (Cslib.Probability.PMF.pi pInit x).toReal *
                Real.exp (lam * ∑ j : Fin n, (CInit j x - μInit j))) *
              Real.exp (lam ^ 2 * B ^ 2 / 8) := (sum_mul _ _ _).symm
        _ ≤ Real.exp (n * lam ^ 2 * B ^ 2 / 8) * Real.exp (lam ^ 2 * B ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right hIH (Real.exp_pos _).le
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * lam ^ 2 * B ^ 2 / 8) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

/-- **Adapted martingale Hoeffding bound** on finite product `PMF`s: if each step cost `C i x`
depends only on coordinates `j ≤ i`, lies in `[0, B]` on the support, and has conditional
expectation at most `μ i`, then `∑ i, C i x` exceeds `∑ i, μ i` by at least `t ≥ 0` with
probability at most `exp (-2 t² / (n B²))`. -/
theorem adapted_hoeffding_upper {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (C : ∀ _i : Fin n, (∀ j, α j) → ℝ) (μ : Fin n → ℝ)
    {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hadapt : ∀ (i : Fin n) (x y : ∀ j, α j), (∀ j, j ≤ i → x j = y j) → C i x = C i y)
    (hbound : ∀ (i : Fin n) (x : ∀ j, α j),
      (∀ j, x j ∈ (p j).support) → C i x ∈ Set.Icc 0 B)
    (hmean : ∀ (i : Fin n) (x : ∀ j, α j),
      (∀ j, x j ∈ (p j).support) →
      ∑ a : α i, (p i a).toReal * C i (Function.update x i a) ≤ μ i) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | (∑ i, μ i) + t ≤ ∑ i, C i x}).toReal ≤
      Real.exp (-2 * t ^ 2 / ((n : ℝ) * B ^ 2)) := by
  classical
  by_cases hden : (n : ℝ) * B ^ 2 = 0
  · rw [hden, div_zero, Real.exp_zero]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  have hden_pos : 0 < (n : ℝ) * B ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hden)
  set lam : ℝ := 4 * t / ((n : ℝ) * B ^ 2)
  have hlam : 0 ≤ lam := by positivity
  have hmgf := adapted_mgf_le p C μ hB hadapt hbound hmean hlam
  have hmarkov : ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | (∑ i, μ i) + t ≤ ∑ i, C i x}).toReal * Real.exp (lam * t) ≤
      ∑ x, (Cslib.Probability.PMF.pi p x).toReal * Real.exp (lam * ∑ i, (C i x - μ i)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, sum_mul]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : (∑ i, μ i) + t ≤ ∑ i, C i x
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      rw [sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith) hlam
    · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hstep : ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | (∑ i, μ i) + t ≤ ∑ i, C i x}).toReal ≤
      Real.exp (-(lam * t)) * Real.exp ((n : ℝ) * lam ^ 2 * B ^ 2 / 8) := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans hmgf
  refine hstep.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  simp only [lam]
  field_simp
  ring

/-! ### Hypergeometric Lower-Tail Chernoff Bound (Hoeffding 1963, Theorem 4) -/

private theorem descFactorial_div_le_pow {N K : ℕ} (hK : K ≤ N) (j : ℕ) :
    (K.descFactorial j : ℝ) / (N.descFactorial j : ℝ) ≤ ((K : ℝ) / (N : ℝ)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ']
    rcases eq_or_ne N 0 with rfl | hN0
    · have : K = 0 := Nat.le_zero.mp hK
      subst this; simp
    by_cases hj : j < N
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hNsub : (0 : ℝ) < (N - j : ℕ) := by
        have : 0 < N - j := by omega
        exact_mod_cast this
      have hfactor : ((K - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) ≤ (K : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ hNsub hNpos]
        by_cases hKj : j ≤ K
        · rw [Nat.cast_sub hKj, Nat.cast_sub hj.le]
          have hK_le : (K : ℝ) ≤ N := Nat.cast_le.mpr hK
          nlinarith
        · have hzero : K - j = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hKj)
          rw [hzero, Nat.cast_zero, zero_mul]
          positivity
      rw [mul_div_mul_comm]
      exact mul_le_mul hfactor ih (by positivity) (by positivity)
    · have hzero : N - j = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hj)
      rw [hzero, Nat.cast_zero, zero_mul, div_zero]
      positivity

private theorem choose_mul_descFactorial :
    ∀ {n k j : ℕ}, j ≤ k → k ≤ n →
      n.choose k * k.descFactorial j = n.descFactorial j * (n - j).choose (k - j)
  | _, _, 0, _, _ => by simp
  | n, k, j + 1, hjk, hkn => by
      have h1 := choose_mul_descFactorial (Nat.le_of_succ_le hjk) hkn
      have hstep : (n - j).choose (k - j) * (k - j) =
          (n - j) * (n - (j + 1)).choose (k - (j + 1)) := by
        have hksub : k - j = (k - (j + 1)) + 1 := by omega
        have hnsub : n - j = (n - (j + 1)) + 1 := by omega
        rw [hksub, hnsub, Nat.add_one_mul_choose_eq, mul_comm]
      calc n.choose k * k.descFactorial (j + 1)
          = n.choose k * k.descFactorial j * (k - j) := by
              rw [Nat.descFactorial_succ]; ring
        _ = n.descFactorial j * ((n - j).choose (k - j) * (k - j)) := by
              rw [h1, mul_assoc]
        _ = n.descFactorial j * ((n - j) * (n - (j + 1)).choose (k - (j + 1))) := by
              rw [hstep]
        _ = n.descFactorial (j + 1) * (n - (j + 1)).choose (k - (j + 1)) := by
              rw [Nat.descFactorial_succ]; ring

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun M => ∑ i ∈ s, f i M) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem hypergeometric_pow_le_binomial {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (m : ℕ) :
    ∫ k, ((k : ℝ) ^ m) ∂TauCeti.Probability.hypergeometricMeasure N K n ≤
      ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : ℝ) *
        (n.descFactorial j : ℝ) * ((K : ℝ) / (N : ℝ)) ^ j := by
  have hlaw : ∫ x, x ^ m ∂(TauCeti.Probability.hypergeometricMeasure N K n).map
      (Nat.cast : ℕ → ℝ) =
      ∫ k, ((k : ℝ) ^ m) ∂TauCeti.Probability.hypergeometricMeasure N K n :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hlaw, TauCeti.Probability.integral_pow_map_cast_hypergeometricMeasure hK hn m]
  refine sum_le_sum fun j _ => ?_
  rw [mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (descFactorial_div_le_pow hK j) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

private theorem binomial_pow_eq_stirling {n : ℕ} (q : ℝ) (m : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k : ℝ) ^ m =
      ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : ℝ) * (n.descFactorial j : ℝ) * q ^ j := by
  have h1 : ∀ k : ℕ, (k : ℝ) ^ m =
      ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : ℝ) * (k.descFactorial j : ℝ) := by
    intro k
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k m
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hinner : ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k.descFactorial j : ℝ) =
      (n.descFactorial j : ℝ) * q ^ j := by
    by_cases hjn : j ≤ n
    · have hterm (k : ℕ) (hk : k ∈ range (n + 1)) :
          (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k.descFactorial j : ℝ) =
            if j ≤ k then
              (n.descFactorial j : ℝ) * q ^ j *
                (((n - j).choose (k - j) : ℝ) * q ^ (k - j) * (1 - q) ^ ((n - j) - (k - j)))
            else 0 := by
        split_ifs with hjk
        · have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hcomb : (n.choose k * k.descFactorial j : ℕ) =
              n.descFactorial j * (n - j).choose (k - j) :=
            choose_mul_descFactorial hjk hkn
          have hcombR : (n.choose k : ℝ) * (k.descFactorial j : ℝ) =
              (n.descFactorial j : ℝ) * ((n - j).choose (k - j) : ℝ) := by exact_mod_cast hcomb
          have hpow : q ^ k = q ^ j * q ^ (k - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjk]
          have hsub : n - j - (k - j) = n - k := by omega
          rw [hpow, hsub]
          linear_combination q ^ j * q ^ (k - j) * (1 - q) ^ (n - k) * hcombR
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjk), Nat.cast_zero, mul_zero]
      have hsum_eq : ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k.descFactorial j : ℝ) =
          (n.descFactorial j : ℝ) * q ^ j *
            ∑ r ∈ range (n - j + 1),
              ((n - j).choose r : ℝ) * q ^ r * (1 - q) ^ ((n - j) - r) := by
        rw [sum_congr rfl hterm, ← sum_filter, ← mul_sum]
        congr 1
        refine sum_bij (fun k _ => k - j) (fun k hk => ?_) (fun a ha b hb hab => ?_)
          (fun r hr => ?_) (fun _ _ => rfl)
        · have hk' := mem_filter.mp hk
          have := mem_range.mp hk'.1
          exact mem_range.mpr (by omega)
        · have ha' := (mem_filter.mp ha).2
          have hb' := (mem_filter.mp hb).2
          omega
        · have hr' := mem_range.mp hr
          exact ⟨r + j, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
      rw [hsum_eq]
      have hbinom : ∑ r ∈ range (n - j + 1),
          ((n - j).choose r : ℝ) * q ^ r * (1 - q) ^ ((n - j) - r) = (q + (1 - q)) ^ (n - j) := by
        rw [add_pow]
        refine sum_congr rfl fun r _ => by ring
      rw [hbinom, add_sub_cancel, one_pow, mul_one]
    · have hjgt : n < j := Nat.lt_of_not_ge hjn
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjgt, Nat.cast_zero, zero_mul]
      refine sum_eq_zero fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt hkn hjgt), Nat.cast_zero, mul_zero]
  calc ∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) *
        ((Nat.stirlingSecond m j : ℝ) * (k.descFactorial j : ℝ))
      = (Nat.stirlingSecond m j : ℝ) * ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k.descFactorial j : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => by ring
    _ = (Nat.stirlingSecond m j : ℝ) * (n.descFactorial j : ℝ) * q ^ j := by
        rw [hinner]; ring

private theorem hypergeometric_mgf_pos_le {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ k, Real.exp (t * (k : ℝ)) ∂TauCeti.Probability.hypergeometricMeasure N K n ≤
      (1 + ((K : ℝ) / (N : ℝ)) * (Real.exp t - 1)) ^ n := by
  let q : ℝ := (K : ℝ) / (N : ℝ)
  have hbinom_exp : (1 + q * (Real.exp t - 1)) ^ n =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) *
        Real.exp (t * (k : ℝ)) := by
    have hrewrite : 1 + q * (Real.exp t - 1) = q * Real.exp t + (1 - q) := by ring
    rw [hrewrite, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]
    ring
  rw [hbinom_exp]
  have hsum_hyp : ∀ M : ℕ,
      ∑ m ∈ range M, (t ^ m / (m.factorial : ℝ)) *
        (∫ k, (k : ℝ) ^ m ∂TauCeti.Probability.hypergeometricMeasure N K n) ≤
      ∑ m ∈ range M, (t ^ m / (m.factorial : ℝ)) *
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k : ℝ) ^ m) := by
    intro M
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [binomial_pow_eq_stirling q m]
    exact hypergeometric_pow_le_binomial hK hn m
  have hlim_hyp : Filter.Tendsto
      (fun M : ℕ => ∑ m ∈ range M, (t ^ m / (m.factorial : ℝ)) *
        (∫ k, (k : ℝ) ^ m ∂TauCeti.Probability.hypergeometricMeasure N K n))
      Filter.atTop
      (nhds (∫ k, Real.exp (t * (k : ℝ)) ∂TauCeti.Probability.hypergeometricMeasure N K n)) := by
    have hrew : ∀ M : ℕ,
        ∑ m ∈ range M, (t ^ m / (m.factorial : ℝ)) *
          (∫ k, (k : ℝ) ^ m ∂TauCeti.Probability.hypergeometricMeasure N K n) =
        ∑ k ∈ range (n + 1), (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
          ∑ m ∈ range M, (t * (k : ℝ)) ^ m / (m.factorial : ℝ) := by
      intro M
      simp_rw [TauCeti.Probability.integral_hypergeometricMeasure _ hK, smul_eq_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      refine sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    simp_rw [hrew, TauCeti.Probability.integral_hypergeometricMeasure _ hK, smul_eq_mul]
    refine tendsto_sum_finset _ _ _ fun k _ => ?_
    refine Filter.Tendsto.const_mul _ ?_
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t * (k : ℝ))
    simpa only [Real.exp_eq_exp_ℝ] using hexp.tendsto_sum_nat
  have hlim_bin : Filter.Tendsto
      (fun M : ℕ => ∑ m ∈ range M, (t ^ m / (m.factorial : ℝ)) *
        (∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k : ℝ) ^ m))
      Filter.atTop
      (nhds (∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) *
        Real.exp (t * (k : ℝ)))) := by
    have hrew : ∀ M : ℕ,
        ∑ m ∈ range M, (t ^ m / (m.factorial : ℝ)) *
          (∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * (k : ℝ) ^ m) =
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) *
          ∑ m ∈ range M, (t * (k : ℝ)) ^ m / (m.factorial : ℝ) := by
      intro M
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      refine sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    simp_rw [hrew]
    refine tendsto_sum_finset _ _ _ fun k _ => ?_
    refine Filter.Tendsto.const_mul _ ?_
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t * (k : ℝ))
    simpa only [Real.exp_eq_exp_ℝ] using hexp.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto hlim_hyp hlim_bin (Filter.Eventually.of_forall hsum_hyp)

/-- **Hypergeometric lower-tail Chernoff bound** (Hoeffding 1963, Theorem 4; `main.tex:1363-1373`):
for `K ≤ N`, `n ≤ N`, `0 < N`, and `δ ≥ 0`, with mean `μ = n * K / N`, a hypergeometric draw
falls to at most `(1 - δ) * μ` with probability at most `exp (-δ² μ / 2)`. -/
theorem hypergeometric_lower_tail {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (hN : 0 < N)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let μ := (n : ℝ) * (K : ℝ) / (N : ℝ)
    (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  intro μ
  let ν := TauCeti.Probability.hypergeometricMeasure N K n
  have hmgf_neg : ∫ k, Real.exp (-δ * (k : ℝ)) ∂ν ≤
      Real.exp (μ * (Real.exp (-δ) - 1)) := by
    have hcomp := TauCeti.Probability.map_sub_hypergeometricMeasure (N := N) (K := K) (n := n) hK
    have hpos := hypergeometric_mgf_pos_le (Nat.sub_le N K) hn hδ
    have hint_eq : ∫ k, Real.exp (-δ * (k : ℝ)) ∂ν =
        Real.exp (-δ * (n : ℝ)) *
          ∫ k, Real.exp (δ * (k : ℝ)) ∂TauCeti.Probability.hypergeometricMeasure N (N - K) n := by
      rw [← hcomp, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
      rw [TauCeti.Probability.integral_hypergeometricMeasure _ hK,
        TauCeti.Probability.integral_hypergeometricMeasure _ hK]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simp only [smul_eq_mul, Nat.cast_sub hkn, ← Real.exp_add]
      congr 2
      ring
    rw [hint_eq]
    have hstep1 : Real.exp (-δ * (n : ℝ)) *
        (1 + (((N - K : ℕ) : ℝ) / (N : ℝ)) * (Real.exp δ - 1)) ^ n =
        (1 + ((K : ℝ) / (N : ℝ)) * (Real.exp (-δ) - 1)) ^ n := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [show -δ * (n : ℝ) = (n : ℝ) * (-δ) by ring, Real.exp_nat_mul, ← mul_pow]
      congr 1
      rw [Nat.cast_sub hK]
      have h1 : Real.exp (-δ) * Real.exp δ = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp
      linear_combination ((N : ℝ) - (K : ℝ)) * h1
    calc Real.exp (-δ * (n : ℝ)) *
            ∫ k, Real.exp (δ * (k : ℝ)) ∂TauCeti.Probability.hypergeometricMeasure N (N - K) n
        ≤ Real.exp (-δ * (n : ℝ)) *
            (1 + (((N - K : ℕ) : ℝ) / (N : ℝ)) * (Real.exp δ - 1)) ^ n :=
          mul_le_mul_of_nonneg_left hpos (Real.exp_pos _).le
      _ = (1 + ((K : ℝ) / (N : ℝ)) * (Real.exp (-δ) - 1)) ^ n := hstep1
      _ ≤ (Real.exp (((K : ℝ) / (N : ℝ)) * (Real.exp (-δ) - 1))) ^ n := by
          have hbase_nn : 0 ≤ 1 + ((K : ℝ) / (N : ℝ)) * (Real.exp (-δ) - 1) := by
            have hKN : (K : ℝ) / (N : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (Nat.cast_le.mpr hK) (Nat.cast_nonneg N)
            have hexp0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
            have hexp1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith
          have hbase_le : 1 + ((K : ℝ) / (N : ℝ)) * (Real.exp (-δ) - 1) ≤
              Real.exp (((K : ℝ) / (N : ℝ)) * (Real.exp (-δ) - 1)) := by
            have := Real.add_one_le_exp (((K : ℝ) / (N : ℝ)) * (Real.exp (-δ) - 1))
            linarith
          exact pow_le_pow_left₀ hbase_nn hbase_le n
      _ = Real.exp (μ * (Real.exp (-δ) - 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [μ]; ring
  have hmarkov : ν.real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} *
      Real.exp (-δ * ((1 - δ) * μ)) ≤ ∫ k, Real.exp (-δ * (k : ℝ)) ∂ν := by
    have : IsProbabilityMeasure ν :=
      TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
    have hmeas : MeasurableSet {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} := MeasurableSet.of_discrete
    have hint : Integrable (fun k : ℕ => Real.exp (-δ * (k : ℝ))) ν :=
      TauCeti.Probability.integrable_hypergeometricMeasure _ N K n
    have hle := setIntegral_le_integral hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (s := {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ})
    refine le_trans ?_ hle
    calc ν.real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} * Real.exp (-δ * ((1 - δ) * μ))
        = ∫ _k in {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ}, Real.exp (-δ * ((1 - δ) * μ)) ∂ν := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ k in {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ}, Real.exp (-δ * (k : ℝ)) ∂ν := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
            hint.integrableOn hmeas ?_
          intro k hk
          exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred_eq.mp hk])
  have htail : ν.real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} ≤
      Real.exp (δ * ((1 - δ) * μ) + μ * (Real.exp (-δ) - 1)) := by
    have hpos := Real.exp_pos (-δ * ((1 - δ) * μ))
    have h1 : ν.real {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} ≤
        Real.exp (μ * (Real.exp (-δ) - 1)) / Real.exp (-δ * ((1 - δ) * μ)) :=
      (le_div_iff₀ hpos).mpr (hmarkov.trans hmgf_neg)
    refine h1.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1; ring
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hμ0 : 0 ≤ μ := by positivity
  have hexp_bound : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 :=
    Real.exp_neg_le_one_sub_add_sq_div_two hδ
  nlinarith

/-! ### Random Permutation Predecessor-Degree Uniformity -/

/-- For any graph `G` on `Fin n`, any vertex `v`, and any real function `f : ℕ → ℝ`, the sum of
`f (predDegree G π v)` over all permutations `π : Equiv.Perm (Fin n)` equals
`(n! / (d_v + 1)) * ∑ i ∈ range (d_v + 1), f i`, stated here without division. -/
theorem sum_predDegree_perm_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (f : ℕ → ℝ) :
    (∑ π : Equiv.Perm (Fin n), f (predDegree G π v)) * (vertexDegree G v + 1 : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i ∈ range (vertexDegree G v + 1), f i := by
  classical
  let S : Finset (Fin n) := insert v (G.neighborFinset v)
  have hv_not : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hScard : S.card = vertexDegree G v + 1 := by
    rw [card_insert_of_notMem hv_not, vertexDegree_eq_degree, G.card_neighborFinset_eq_degree]
  let extend (σ : Equiv.Perm S) : Equiv.Perm (Fin n) :=
    Equiv.Perm.ofSubtype σ
  have hdouble_left :
      ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm S, f (predDegree G (π * extend σ) v) =
        (Fintype.card (Equiv.Perm S) : ℝ) * ∑ π : Equiv.Perm (Fin n), f (predDegree G π v) := by
    rw [sum_comm]
    have hinner (σ : Equiv.Perm S) :
        ∑ π : Equiv.Perm (Fin n), f (predDegree G (π * extend σ) v) =
          ∑ π : Equiv.Perm (Fin n), f (predDegree G π v) :=
      Fintype.sum_equiv (Equiv.mulRight (extend σ)) _ _ fun _ => rfl
    simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
  have hdouble_right :
      ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm S, f (predDegree G (π * extend σ) v) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ((vertexDegree G v).factorial : ℝ) *
          ∑ i ∈ range (vertexDegree G v + 1), f i := by
    have hfixed (π : Equiv.Perm (Fin n)) :
        ∑ σ : Equiv.Perm S, f (predDegree G (π * extend σ) v) =
          ((vertexDegree G v).factorial : ℝ) * ∑ i ∈ range (vertexDegree G v + 1), f i := by
      let rank (u : S) : ℕ := (S.filter fun w => π w < π u.1).card
      have hpred (σ : Equiv.Perm S) :
          predDegree G (π * extend σ) v = rank (σ ⟨v, mem_insert_self v _⟩) := by
        rw [predDegree_eq_card_filter]
        let u₀ : S := σ ⟨v, mem_insert_self v _⟩
        have hcoe_ext (x : S) : extend σ x.1 = (σ x).1 :=
          Equiv.Perm.ofSubtype_apply_coe σ x
        have hval : (π * extend σ) v = π u₀.1 := by
          change π (extend σ (⟨v, mem_insert_self v _⟩ : S).1) = π u₀.1
          rw [hcoe_ext]
        refine card_bij (fun w _ => extend σ w) (fun w hw => ?_)
          (fun _ _ _ _ h => (extend σ).injective h) (fun x hx => ?_)
        · have hw' := mem_filter.mp hw
          have hwS : w ∈ S := mem_insert_of_mem hw'.1
          have hmem : extend σ w ∈ S := by
            change extend σ (⟨w, hwS⟩ : S).1 ∈ S
            rw [hcoe_ext]
            exact (σ ⟨w, hwS⟩).2
          have hlt : π (extend σ w) < π u₀.1 := by
            simpa [Equiv.Perm.mul_apply, hval] using hw'.2
          exact mem_filter.mpr ⟨hmem, hlt⟩
        · have hx' := mem_filter.mp hx
          let w := (extend σ).symm x
          have hmem : w = (σ.symm ⟨x, hx'.1⟩ : Fin n) := by
            apply (extend σ).injective
            rw [Equiv.apply_symm_apply, hcoe_ext (σ.symm ⟨x, hx'.1⟩), Equiv.apply_symm_apply]
          have hwS : w ∈ S := by
            rw [hmem]
            exact (σ.symm ⟨x, hx'.1⟩).2
          have hw_ne_v : w ≠ v := by
            intro hEq
            have hxv : x = u₀.1 := by
              have h1 := congrArg (extend σ) hEq
              rw [Equiv.apply_symm_apply] at h1
              exact h1.trans (hcoe_ext ⟨v, mem_insert_self v _⟩)
            rw [hxv] at hx'
            exact lt_irrefl _ hx'.2
          have hwN : w ∈ G.neighborFinset v := (mem_insert.mp hwS).resolve_left hw_ne_v
          refine ⟨w, mem_filter.mpr ⟨hwN, ?_⟩, (extend σ).apply_symm_apply x⟩
          simpa [Equiv.Perm.mul_apply, hval, w] using hx'.2
      simp_rw [hpred]
      have hgroup : ∑ σ : Equiv.Perm S, f (rank (σ ⟨v, mem_insert_self v _⟩)) =
          ∑ u : S, ((Fintype.card S - 1).factorial : ℝ) * f (rank u) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := fun σ : Equiv.Perm S =>
          σ ⟨v, mem_insert_self v _⟩) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun u _ => ?_
        have hconst : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm S =>
            σ ⟨v, mem_insert_self v _⟩ = u), f (rank (σ ⟨v, mem_insert_self v _⟩)) =
            ((univ.filter (fun σ : Equiv.Perm S =>
              σ ⟨v, mem_insert_self v _⟩ = u)).card : ℝ) * f (rank u) := by
          rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul]
        rw [hconst]
        congr 1
        have hcard_eq : (univ.filter (fun σ : Equiv.Perm S =>
            σ ⟨v, mem_insert_self v _⟩ = u)).card = (Fintype.card S - 1).factorial := by
          let v₀ : S := ⟨v, mem_insert_self v _⟩
          have hbij : (univ.filter (fun σ : Equiv.Perm S => σ v₀ = u)).card =
              Fintype.card (Equiv.Perm {w : S // w ≠ v₀}) := by
            let t := Equiv.swap v₀ u
            let toSub : {σ : Equiv.Perm S // σ ∈ univ.filter (fun σ : Equiv.Perm S => σ v₀ = u)} →
                Equiv.Perm {w : S // w ≠ v₀} := fun ⟨σ, hσ⟩ =>
              { toFun := fun ⟨w, hw⟩ =>
                  ⟨(t * σ) w, by
                    intro hEq
                    have hσv : σ v₀ = u := (mem_filter.mp hσ).2
                    have h1 : (t * σ) v₀ = v₀ := by simp [Equiv.Perm.mul_apply, hσv, t]
                    exact hw ((t * σ).injective (hEq.trans h1.symm))⟩
                invFun := fun ⟨w, hw⟩ =>
                  ⟨(t * σ).symm w, by
                    intro hEq
                    have hσv : σ v₀ = u := (mem_filter.mp hσ).2
                    have h1 : (t * σ) v₀ = v₀ := by simp [Equiv.Perm.mul_apply, hσv, t]
                    have h2 := congrArg (t * σ) hEq
                    simp only [Equiv.apply_symm_apply, h1] at h2
                    exact hw h2⟩
                left_inv := fun ⟨w, _⟩ => Subtype.ext (Equiv.symm_apply_apply (t * σ) w)
                right_inv := fun ⟨w, _⟩ => Subtype.ext (Equiv.apply_symm_apply (t * σ) w) }
            let fromSub : Equiv.Perm {w : S // w ≠ v₀} →
                {σ : Equiv.Perm S // σ ∈ univ.filter (fun σ : Equiv.Perm S => σ v₀ = u)} := fun τ =>
              ⟨t * Equiv.Perm.ofSubtype τ, by
                simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply]
                have hfix : Equiv.Perm.ofSubtype τ v₀ = v₀ :=
                  Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)
                simp [hfix, t]⟩
            rw [← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := toSub
                invFun := fromSub
                left_inv := fun ⟨σ, hσ⟩ => by
                  apply Subtype.ext
                  apply Equiv.ext
                  intro w
                  have hσv : σ v₀ = u := (mem_filter.mp hσ).2
                  change (t * Equiv.Perm.ofSubtype (toSub ⟨σ, hσ⟩)) w = σ w
                  rw [Equiv.Perm.mul_apply]
                  by_cases hw : w = v₀
                  · subst hw
                    rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), hσv]
                    simp [t]
                  · have hcoe := Equiv.Perm.ofSubtype_apply_coe (toSub ⟨σ, hσ⟩) ⟨w, hw⟩
                    change t (Equiv.Perm.ofSubtype (toSub ⟨σ, hσ⟩)
                      (⟨w, hw⟩ : {z : S // z ≠ v₀}).1) = σ w
                    rw [hcoe]
                    simp [toSub, Equiv.Perm.mul_apply, t]
                right_inv := fun τ => by
                  apply Equiv.ext
                  intro ⟨w, hw⟩
                  apply Subtype.ext
                  change (t * (t * Equiv.Perm.ofSubtype τ)) w = (τ ⟨w, hw⟩).1
                  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
                  have hcoe : Equiv.Perm.ofSubtype τ (⟨w, hw⟩ : {z : S // z ≠ v₀}).1 =
                      (τ ⟨w, hw⟩).1 := Equiv.Perm.ofSubtype_apply_coe τ ⟨w, hw⟩
                  rw [hcoe]
                  simp [t] }
          rw [hbij, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        exact_mod_cast hcard_eq
      rw [hgroup, ← mul_sum]
      have hcardS : Fintype.card S = vertexDegree G v + 1 := by
        rw [Fintype.card_coe, hScard]
      rw [hcardS, Nat.add_sub_cancel]
      congr 1
      have hrank_bij : ∑ u : S, f (rank u) = ∑ i ∈ range (vertexDegree G v + 1), f i := by
        have hinj : Function.Injective rank := by
          intro a b hab
          by_contra hne
          have hne_val : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
          have hpi_ne : π a.1 ≠ π b.1 := fun h => hne_val (π.injective h)
          rcases lt_or_gt_of_ne hpi_ne with hlt | hgt
          · have hsub : S.filter (fun w => π w < π a.1) ⊂ S.filter (fun w => π w < π b.1) := by
              rw [ssubset_iff_of_subset]
              · exact ⟨a.1, mem_filter.mpr ⟨a.2, hlt⟩, by simp⟩
              · intro w hw
                exact mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.trans hlt⟩
            exact (card_lt_card hsub).ne hab
          · have hsub : S.filter (fun w => π w < π b.1) ⊂ S.filter (fun w => π w < π a.1) := by
              rw [ssubset_iff_of_subset]
              · exact ⟨b.1, mem_filter.mpr ⟨b.2, hgt⟩, by simp⟩
              · intro w hw
                exact mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.trans hgt⟩
            exact (card_lt_card hsub).ne hab.symm
        have hlt (u : S) : rank u < vertexDegree G v + 1 := by
          rw [← hScard]
          refine card_lt_card ?_
          rw [ssubset_iff_of_subset (filter_subset _ _)]
          exact ⟨u.1, u.2, by simp⟩
        refine sum_bij (fun u _ => rank u) (fun u _ => mem_range.mpr (hlt u))
          (fun _ _ _ _ h => hinj h) (fun i hi => ?_) (fun _ _ => rfl)
        have hsurj : (univ.image rank) = range (vertexDegree G v + 1) := by
          refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
          · obtain ⟨u, _, rfl⟩ := mem_image.mp hj
            exact mem_range.mpr (hlt u)
          · rw [card_image_of_injective _ hinj, card_univ, hcardS, card_range]
        have hi' : i ∈ univ.image rank := hsurj ▸ hi
        obtain ⟨u, _, rfl⟩ := mem_image.mp hi'
        exact ⟨u, mem_univ u, rfl⟩
      exact hrank_bij
    simp_rw [hfixed, sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  have hfact : (Fintype.card (Equiv.Perm S) : ℝ) =
      (vertexDegree G v + 1 : ℝ) * ((vertexDegree G v).factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_coe, hScard, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
  have hfact_pos : (0 : ℝ) < ((vertexDegree G v).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcomb := hdouble_left.symm.trans hdouble_right
  rw [hfact] at hcomb
  nlinarith

/-- Averaged version of `sum_predDegree_perm_eq`. -/
theorem avg_predDegree_perm_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (f : ℕ → ℝ) :
    (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        (∑ π : Equiv.Perm (Fin n), f (predDegree G π v)) =
      (1 / (vertexDegree G v + 1 : ℝ)) * ∑ i ∈ range (vertexDegree G v + 1), f i := by
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm]
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdeg_pos : (0 : ℝ) < (vertexDegree G v : ℝ) + 1 := by positivity
  have h := sum_predDegree_perm_eq G v f
  field_simp at h ⊢
  linarith

/-! ### Elementary Analytic Inequalities -/

/-- `log x ≤ x / e` for all `x > 0`. -/
theorem log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

/-- `log^2 x ≤ 5 √x` for all `x ≥ 1` (`main.tex:1227-1228`). -/
theorem log_sq_le_five_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 5 * Real.sqrt x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set t : ℝ := Real.sqrt (Real.sqrt x)
  have htpos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hxpos)
  have ht4 : t ^ 4 = x := by
    have h1 : t ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h1]
      _ = x := Real.sq_sqrt hxpos.le
  have hlog : Real.log x = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]; norm_num
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogt : Real.log t ≤ t / Real.exp 1 := log_le_div_exp_one htpos
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlog_le : Real.log x ≤ 2 * t := by
    have hdiv : t / Real.exp 1 ≤ t / 2 :=
      div_le_div_of_nonneg_left htpos.le zero_lt_two he
    linarith
  have ht2 : t ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  calc (Real.log x) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    _ = 4 * Real.sqrt x := by rw [mul_pow, ht2]; ring
    _ ≤ 5 * Real.sqrt x := by linarith [Real.sqrt_nonneg x]

/-- Telescoping bound `∑_{i=1}^m 1 / √i ≤ 2 √m` (`main.tex:1232-1237`). -/
theorem sum_inv_sqrt_le_two_mul_sqrt (m : ℕ) :
    ∑ i ∈ Icc 1 m, (Real.sqrt i)⁻¹ ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have hstep : (Real.sqrt (m + 1 : ℕ))⁻¹ ≤ 2 * (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) := by
      have hpos1 : 0 < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      have hle : Real.sqrt m ≤ Real.sqrt (m + 1 : ℕ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hsum_pos : 0 < Real.sqrt (m + 1 : ℕ) + Real.sqrt m := by linarith [Real.sqrt_nonneg m]
      have hdiff : (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) *
          (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) = 1 := by
        have h1 : Real.sqrt (m + 1 : ℕ) ^ 2 = (m : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      have hinv : (Real.sqrt (m + 1 : ℕ))⁻¹ ≤ 2 / (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hpos1 hsum_pos]
        linarith
      have heq : 2 / (Real.sqrt (m + 1 : ℕ) + Real.sqrt m) =
          2 * (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) := by
        rw [div_eq_iff hsum_pos.ne']
        linear_combination -2 * hdiff
      linarith
    linarith

/-- Average of `log^2((Δ + 1) / i)` over `i ∈ {1, ..., Δ + 1}` is bounded by `10` for all `Δ`
(`main.tex:1220-1239`). -/
theorem avg_log_sq_div_le_ten (Δ : ℕ) :
    (1 / ((Δ + 1 : ℕ) : ℝ)) *
      (∑ i ∈ Icc 1 (Δ + 1), (Real.log (((Δ + 1 : ℕ) : ℝ) / (i : ℝ))) ^ 2) ≤ 10 := by
  have hpos : (0 : ℝ) < (Δ + 1 : ℕ) := by positivity
  calc (1 / ((Δ + 1 : ℕ) : ℝ)) *
        (∑ i ∈ Icc 1 (Δ + 1), (Real.log (((Δ + 1 : ℕ) : ℝ) / (i : ℝ))) ^ 2)
      ≤ (1 / ((Δ + 1 : ℕ) : ℝ)) *
        (∑ i ∈ Icc 1 (Δ + 1), 5 * Real.sqrt (((Δ + 1 : ℕ) : ℝ) / (i : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
        have hi' := mem_Icc.mp hi
        have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
        have hge : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (i : ℝ) :=
          (one_le_div hipos).mpr (Nat.cast_le.mpr hi'.2)
        exact log_sq_le_five_mul_sqrt hge
    _ = (5 / Real.sqrt (Δ + 1 : ℕ)) * ∑ i ∈ Icc 1 (Δ + 1), (Real.sqrt i)⁻¹ := by
        have hsq : Real.sqrt (Δ + 1 : ℕ) ^ 2 = ((Δ + 1 : ℕ) : ℝ) := Real.sq_sqrt hpos.le
        have hsqrt_pos : 0 < Real.sqrt (Δ + 1 : ℕ) := Real.sqrt_pos.mpr hpos
        rw [mul_sum, mul_sum]
        have hcoeff : (1 / ((Δ + 1 : ℕ) : ℝ)) * (5 * Real.sqrt (Δ + 1 : ℕ)) =
            5 / Real.sqrt (Δ + 1 : ℕ) := by
          field_simp
          nlinarith [hsq]
        refine sum_congr rfl fun i _ => ?_
        rw [Real.sqrt_div hpos.le, div_eq_mul_inv]
        calc (1 / ((Δ + 1 : ℕ) : ℝ)) * (5 * (Real.sqrt (Δ + 1 : ℕ) * (Real.sqrt i)⁻¹))
            = ((1 / ((Δ + 1 : ℕ) : ℝ)) * (5 * Real.sqrt (Δ + 1 : ℕ))) * (Real.sqrt i)⁻¹ := by
              ring
          _ = 5 / Real.sqrt (Δ + 1 : ℕ) * (Real.sqrt i)⁻¹ := by rw [hcoeff]
    _ ≤ (5 / Real.sqrt (Δ + 1 : ℕ)) * (2 * Real.sqrt (Δ + 1 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_mul_sqrt (Δ + 1)) (by positivity)
    _ = 10 := by
        have hsqrt_pos : 0 < Real.sqrt (Δ + 1 : ℕ) := Real.sqrt_pos.mpr hpos
        field_simp
        norm_num

/-- `x ↦ (log (x + 3))²` is concave on `[0, ∞)` (since `3 > e` ensures its second derivative
`2(1 - log(x + 3)) / (x + 3)²` is nonpositive on `[0, ∞)`). -/
theorem concaveOn_log_add_three_sq :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x => (Real.log (x + 3)) ^ 2) := by
  have hpos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < x + 3 := fun x hx => by linarith [Set.mem_Ici.mp hx]
  have hderiv1 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => (Real.log (y + 3)) ^ 2)
        (2 * Real.log (x + 3) / (x + 3)) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => y + 3) 1 x := by
      simpa using (hasDerivAt_id x).add_const (3 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => Real.log (y + 3)) (1 / (x + 3)) x := by
      simpa [div_eq_mul_inv] using h1.log (hpos x hx).ne'
    have h3 := h2.pow 2
    convert h3 using 1; ring
  have hderiv2 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => 2 * Real.log (y + 3) / (y + 3))
        ((2 - 2 * Real.log (x + 3)) / (x + 3) ^ 2) x := fun x hx => by
    have hlin : HasDerivAt (fun y : ℝ => y + 3) 1 x := by
      simpa using (hasDerivAt_id x).add_const (3 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ => 2 * Real.log (y + 3)) (2 / (x + 3)) x := by
      simpa [div_eq_mul_inv] using (hlin.log (hpos x hx).ne').const_mul 2
    have hd := h1.div hlin (hpos x hx).ne'
    have hsimp : (2 / (x + 3) * (x + 3) - 2 * Real.log (x + 3) * 1) / (x + 3) ^ 2 =
        (2 - 2 * Real.log (x + 3)) / (x + 3) ^ 2 := by
      rw [div_mul_cancel₀ _ (hpos x hx).ne', mul_one]
    rw [hsimp] at hd
    exact hd
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
    ((ContinuousOn.log (by fun_prop) (fun x hx => (hpos x hx).ne')).pow 2)
    (fun x hx => (hderiv1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hderiv2 x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
  have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
  have h3e : Real.exp 1 ≤ x + 3 := by
    have := Real.exp_one_lt_d9
    linarith [Set.mem_Ici.mp hx']
  have hlog1 : (1 : ℝ) ≤ Real.log (x + 3) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h3e
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- Bound `⌈log₂ (m + 1)⌉ ≤ (2 / log 2) * log (m + 3)` for every `m : ℕ`. -/
theorem clog_two_succ_le_log_add_three (m : ℕ) :
    (Nat.clog 2 (m + 1) : ℝ) ≤ (2 / Real.log 2) * Real.log ((m : ℝ) + 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : Real.log 2 ≤ Real.log ((m : ℝ) + 3) :=
    Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rcases eq_or_ne (Nat.clog 2 (m + 1)) 0 with h0 | hne
  · rw [h0, Nat.cast_zero]
    have hlog3_nn : 0 ≤ Real.log ((m : ℝ) + 3) := by linarith
    positivity
  · have hpow : 2 ^ (Nat.clog 2 (m + 1) - 1) < m + 1 := by
      by_contra hle
      have hclog := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.le_of_not_lt hle)
      omega
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 (m + 1) - 1) < (m : ℝ) + 1 := by exact_mod_cast hpow
    have hlog_lt : ((Nat.clog 2 (m + 1) - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((m : ℝ) + 1) := by
      have := Real.log_lt_log (by positivity) hpowR
      rwa [Real.log_pow] at this
    have hsub : ((Nat.clog 2 (m + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (m + 1) : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hne)
    rw [hsub] at hlog_lt
    have hlog_le : Real.log ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    nlinarith

/-- Bound `⌈log₂ m⌉ ≤ (2 / log 2) * log (m + 3)` for every `m : ℕ`. -/
theorem clog_two_le_log_add_three (m : ℕ) :
    (Nat.clog 2 m : ℝ) ≤ (2 / Real.log 2) * Real.log ((m : ℝ) + 3) :=
  (Nat.cast_le.mpr (Nat.clog_mono_right 2 (Nat.le_succ m))).trans
    (clog_two_succ_le_log_add_three m)

/-- Elementary Stirling lower bound `(m / e)^m ≤ m!` for all `m : ℕ` (`main.tex:836`). -/
theorem factorial_ge_div_exp_pow (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self m))
  have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m := hterm.trans hsum
  have hfact_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_pos : (0 : ℝ) < Real.exp m := Real.exp_pos _
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfact_pos] at hle
  linarith

end Papers.arxiv_2404_19081
