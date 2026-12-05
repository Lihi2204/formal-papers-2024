module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Jastrząb, Frédéric Lardeux, Eric
   Monfroy, "Classifying Words with 3-sort Automata", arXiv:2401.01314,
   https://arxiv.org/abs/2401.01314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sigma
public import Papers.arxiv_2401_01314.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word Classifiers, Worked Example, and Evaluation Metrics (Sections 3.4 & 4)

This module formalizes the four probabilistic word classifiers (`C_MM`, `C_MA`, `C_SM`, `C_SA`),
their range and ordering theorems, the substochastic path-mass bound, the worked example on
`w = abb` (`main.tex:894-912`), and the accuracy / F1-score evaluation metrics (`main.tex:971-977`,
`1008`) from Jastrząb, Lardeux, and Monfroy, *Classifying Words with 3-sort Automata*
(`arXiv:2401.01314`).

## Main definitions

- `pathTransProd`, `pathTransSum`, `mulPathScore`, `sumPathScore`: multiplicative and scaled
  additive path scores along a physical path `NFA.Path`.
- `allPaths`, `maxScore`, `avgScore`, `scoreMM`, `scoreMA`, `scoreSM`, `scoreSA`: the four
  classifiers `C_MM`, `C_MA`, `C_SM`, `C_SA` and their positive/negative specializations
  (`main.tex:898-903`).
- `workedExampleNPFA`, `workedExampleWord`: a strictly stochastic 6-state `3_NPFA` realizing the
  exact two-path example for `w = abb` (`main.tex:905-912`).
- `ConfusionMatrix`, `accuracy`, `f1Score`, `precision`, `recallScore`: binary classification
  evaluation metrics (Equations (32)–(33), `main.tex:971-977, 1008`).

## Main results

- `mulPathScore_mem_Icc`, `sumPathScore_mem_Icc`, `mulPathScore_le_sumPathScore`: unit-interval
  bounds and pathwise dominance of scaled summation over multiplication.
- `scoreMM_mem_Icc`, `scoreMA_mem_Icc`, `scoreSM_mem_Icc`, `scoreSA_mem_Icc`: all four classifier
  scores lie in `[0, 1]`.
- `scoreMA_le_scoreMM`, `scoreSA_le_scoreSM`, `scoreMM_le_scoreSM`, `scoreMA_le_scoreSA`:
  exact ordering hierarchy among the four classifiers.
- `scoreMA_eq_scoreMM_of_card_eq_one`, `scoreSA_eq_scoreSM_of_card_eq_one`: collapse on words
  with a unique physical path.
- `sum_mulPathScore_le_one`: for any substochastic `3_NPFA`, the total multiplicative path score
  across all physical paths of any word `w` is at most `1`.
- `workedExampleNPFA_stochastic`, `workedExample_scores`, `workedExample_all_reject_and_margins`:
  exact rational verification of the worked example in `main.tex:905-912` (also serving as a
  concrete strictly-stochastic joint witness for `ThreeSortNPFA`).
- `ConfusionMatrix.f1Score_eq_harmonicMean_precision_recall`, `ConfusionMatrix.accuracy_eq_one_iff`,
  `ConfusionMatrix.f1Score_eq_one_iff`: harmonic-mean identity and optimality characterizations for
  Section 4 metrics.
-/

public section

namespace Papers.arxiv_2401_01314

universe u v

/-! ### Path Scores and Dominance (`main.tex:898-902`) -/

section PathScores

variable {α : Type u} {Q : Type v}

/-- Product of transition probabilities along a physical path `p`. -/
def pathTransProd {M : NFA α Q} (transP : Q → α → Q → ℝ) :
    ∀ {q₁ q₂ : Q} {w : List α}, M.Path q₁ q₂ w → ℝ
  | _, _, _, .nil _ => 1
  | _, _, _, .cons t s _ a _ _ rest => transP s a t * pathTransProd transP rest

/-- Sum of transition probabilities along a physical path `p`. -/
def pathTransSum {M : NFA α Q} (transP : Q → α → Q → ℝ) :
    ∀ {q₁ q₂ : Q} {w : List α}, M.Path q₁ q₂ w → ℝ
  | _, _, _, .nil _ => 0
  | _, _, _, .cons t s _ a _ _ rest => transP s a t + pathTransSum transP rest

@[simp]
theorem pathTransProd_nil {M : NFA α Q} (transP : Q → α → Q → ℝ) (q : Q) :
    pathTransProd (M := M) transP (NFA.Path.nil q) = 1 := by rfl

@[simp]
theorem pathTransProd_cons {M : NFA α Q} (transP : Q → α → Q → ℝ)
    {t s u : Q} {a : α} {x : List α} (ht : t ∈ M.step s a) (rest : M.Path t u x) :
    pathTransProd transP (NFA.Path.cons t s u a x ht rest) =
      transP s a t * pathTransProd transP rest := by rfl

@[simp]
theorem pathTransSum_nil {M : NFA α Q} (transP : Q → α → Q → ℝ) (q : Q) :
    pathTransSum (M := M) transP (NFA.Path.nil q) = 0 := by rfl

@[simp]
theorem pathTransSum_cons {M : NFA α Q} (transP : Q → α → Q → ℝ)
    {t s u : Q} {a : α} {x : List α} (ht : t ∈ M.step s a) (rest : M.Path t u x) :
    pathTransSum transP (NFA.Path.cons t s u a x ht rest) =
      transP s a t + pathTransSum transP rest := by rfl

/-- Multiplicative path score: product of transition probabilities times final-state probability
(`main.tex:898-899`). -/
def mulPathScore {M : NFA α Q} (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) : ℝ :=
  pathTransProd transP p * finalP q₂

/-- Scaled additive path score: sum of transition probabilities plus final-state probability,
divided by `|w| + 1` to scale into `[0, 1]` (`main.tex:900-901`). -/
noncomputable def sumPathScore {M : NFA α Q} (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) : ℝ :=
  (pathTransSum transP p + finalP q₂) / ((w.length : ℝ) + 1)

theorem pathTransProd_mem_Icc {M : NFA α Q} {transP : Q → α → Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) :
    0 ≤ pathTransProd transP p ∧ pathTransProd transP p ≤ 1 := by
  induction p with
  | nil _ => exact ⟨zero_le_one, le_rfl⟩
  | cons t s _ a _ _ rest ih =>
    rw [pathTransProd_cons]
    have hst := ht s a t
    exact ⟨mul_nonneg hst.1 ih.1, by nlinarith⟩

theorem pathTransSum_mem_Icc {M : NFA α Q} {transP : Q → α → Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) :
    0 ≤ pathTransSum transP p ∧ pathTransSum transP p ≤ (w.length : ℝ) := by
  induction p with
  | nil _ => simp
  | cons t s _ a x _ rest ih =>
    rw [pathTransSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hst := ht s a t
    exact ⟨add_nonneg hst.1 ih.1, by linarith⟩

/-- Multiplicative path scores lie in `[0, 1]`. -/
theorem mulPathScore_mem_Icc {M : NFA α Q} {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1)
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) :
    0 ≤ mulPathScore transP finalP p ∧ mulPathScore transP finalP p ≤ 1 := by
  have hp := pathTransProd_mem_Icc ht p
  have hfq := hf q₂
  unfold mulPathScore
  exact ⟨mul_nonneg hp.1 hfq.1, by nlinarith⟩

/-- Scaled additive path scores lie in `[0, 1]` (`main.tex:900-901`). -/
theorem sumPathScore_mem_Icc {M : NFA α Q} {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1)
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) :
    0 ≤ sumPathScore transP finalP p ∧ sumPathScore transP finalP p ≤ 1 := by
  have hs := pathTransSum_mem_Icc ht p
  have hfq := hf q₂
  have hden : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
  unfold sumPathScore
  exact ⟨div_nonneg (add_nonneg hs.1 hfq.1) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Along any physical path with probabilities in `[0, 1]`, the multiplicative path score never
exceeds the scaled additive path score. -/
theorem mulPathScore_le_sumPathScore {M : NFA α Q} {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1)
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) :
    mulPathScore transP finalP p ≤ sumPathScore transP finalP p := by
  have hden : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
  unfold mulPathScore sumPathScore
  rw [le_div_iff₀ hden]
  induction p with
  | nil s =>
    simp
  | cons t s u a x _ rest ih =>
    rw [pathTransProd_cons, pathTransSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hst := ht s a t
    have hrest := mulPathScore_mem_Icc ht hf rest
    unfold mulPathScore at hrest
    have hlen : (0 : ℝ) < (x.length : ℝ) + 1 := by positivity
    have ih' := ih hlen
    have h1 : transP s a t * (pathTransProd transP rest * finalP u) ≤ transP s a t := by
      nlinarith
    have hqn : 0 ≤ pathTransProd transP rest * finalP u * ((x.length : ℝ) + 1) :=
      mul_nonneg hrest.1 hlen.le
    have h2 : transP s a t * (pathTransProd transP rest * finalP u * ((x.length : ℝ) + 1)) ≤
        pathTransProd transP rest * finalP u * ((x.length : ℝ) + 1) := by
      nlinarith
    linarith

end PathScores

/-! ### The Four Classifiers `C_MM`, `C_MA`, `C_SM`, `C_SA` (`main.tex:894-903`) -/

section FourClassifiers

variable {α : Type u} {Q : Type v}

/-- All physical paths for word `w` starting at `q₀` and ending at any state `q₂ ∈ Q`. -/
def allPaths (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [hdec : ∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) :
    Finset (Σ q₂ : Q, (A.toNFA Set.univ).Path q₀ q₂ w) :=
  Finset.univ.sigma (fun q₂ ↦ @pathFinset _ _ (A.toNFA Set.univ) _ _ hdec q₀ q₂ w)

/-- Maximum of a real-valued score over a finite set (returning `0` on the empty set). -/
noncomputable def maxScore {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h f else 0

/-- Arithmetic mean of a real-valued score over a finite set (returning `0` on the empty set). -/
noncomputable def avgScore {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ x ∈ s, f x) / (s.card : ℝ)

theorem maxScore_mem_Icc {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ maxScore s f ∧ maxScore s f ≤ 1 := by
  unfold maxScore
  split_ifs with h
  · rcases h with ⟨x₀, hx₀⟩
    refine ⟨le_trans (hf x₀ hx₀).1 (Finset.le_sup' f hx₀), ?_⟩
    exact Finset.sup'_le _ _ fun x hx ↦ (hf x hx).2
  · exact ⟨le_rfl, zero_le_one⟩

theorem avgScore_mem_Icc {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avgScore s f ∧ avgScore s f ≤ 1 := by
  unfold avgScore
  by_cases h : s.Nonempty
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr h.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun x hx ↦ (hf x hx).1) hpos.le,
      (div_le_one hpos).mpr ?_⟩
    calc
      ∑ x ∈ s, f x ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ (hf x hx).2
      _ = (s.card : ℝ) := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem avgScore_le_maxScore {ι : Type*} {s : Finset ι} {f : ι → ℝ} :
    avgScore s f ≤ maxScore s f := by
  unfold avgScore maxScore
  split_ifs with h
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr h.card_pos
    rw [div_le_iff₀ hpos]
    calc
      ∑ x ∈ s, f x ≤ ∑ _x ∈ s, s.sup' h f := Finset.sum_le_sum fun x hx ↦ Finset.le_sup' f hx
      _ = s.sup' h f * (s.card : ℝ) := by simp [mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem maxScore_mono {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hfg : ∀ x ∈ s, f x ≤ g x) :
    maxScore s f ≤ maxScore s g := by
  unfold maxScore
  split_ifs with h
  · exact Finset.sup'_le h f fun x hx ↦ le_trans (hfg x hx) (Finset.le_sup' g hx)
  · exact le_rfl

theorem avgScore_mono {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hfg : ∀ x ∈ s, f x ≤ g x) :
    avgScore s f ≤ avgScore s g := by
  unfold avgScore
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hfg) (Nat.cast_nonneg _)

theorem avgScore_eq_maxScore_of_card_eq_one {ι : Type*} {s : Finset ι}
    (hcard : s.card = 1) (f : ι → ℝ) :
    avgScore s f = maxScore s f := by
  rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
  simp [avgScore, maxScore]

/-- Generic `C_MM` score: maximum over all physical paths of the multiplicative path score
(`main.tex:898`). -/
noncomputable def scoreMM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) : ℝ :=
  maxScore (allPaths A q₀ w) (fun p ↦ mulPathScore transP finalP p.2)

/-- Generic `C_MA` score: average over all physical paths of the multiplicative path score
(`main.tex:899`). -/
noncomputable def scoreMA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) : ℝ :=
  avgScore (allPaths A q₀ w) (fun p ↦ mulPathScore transP finalP p.2)

/-- Generic `C_SM` score: maximum over all physical paths of the scaled additive path score
(`main.tex:900`). -/
noncomputable def scoreSM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) : ℝ :=
  maxScore (allPaths A q₀ w) (fun p ↦ sumPathScore transP finalP p.2)

/-- Generic `C_SA` score: average over all physical paths of the scaled additive path score
(`main.tex:901`). -/
noncomputable def scoreSA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) : ℝ :=
  avgScore (allPaths A q₀ w) (fun p ↦ sumPathScore transP finalP p.2)

/-- Positive (`+`) and negative (`-`) scores and acceptance predicates (`pos > neg`,
`main.tex:903`) for each of the four classifiers. -/
noncomputable def posScoreMM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreMM A A.transPosProb A.finalPosProb q₀ w

/-- Negative score for `C_MM`. -/
noncomputable def negScoreMM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreMM A A.transNegProb A.finalNegProb q₀ w

/-- Positive score for `C_MA`. -/
noncomputable def posScoreMA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreMA A A.transPosProb A.finalPosProb q₀ w

/-- Negative score for `C_MA`. -/
noncomputable def negScoreMA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreMA A A.transNegProb A.finalNegProb q₀ w

/-- Positive score for `C_SM`. -/
noncomputable def posScoreSM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreSM A A.transPosProb A.finalPosProb q₀ w

/-- Negative score for `C_SM`. -/
noncomputable def negScoreSM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreSM A A.transNegProb A.finalNegProb q₀ w

/-- Positive score for `C_SA`. -/
noncomputable def posScoreSA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreSA A A.transPosProb A.finalPosProb q₀ w

/-- Negative score for `C_SA`. -/
noncomputable def negScoreSA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : ℝ :=
  scoreSA A A.transNegProb A.finalNegProb q₀ w

/-- Acceptance decision rule for `C_MM` (`pos > neg`, `main.tex:903`). -/
def classifiesPosMM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : Prop :=
  negScoreMM A q₀ w < posScoreMM A q₀ w

/-- Acceptance decision rule for `C_MA` (`pos > neg`, `main.tex:903`). -/
def classifiesPosMA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : Prop :=
  negScoreMA A q₀ w < posScoreMA A q₀ w

/-- Acceptance decision rule for `C_SM` (`pos > neg`, `main.tex:903`). -/
def classifiesPosSM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : Prop :=
  negScoreSM A q₀ w < posScoreSM A q₀ w

/-- Acceptance decision rule for `C_SA` (`pos > neg`, `main.tex:903`). -/
def classifiesPosSA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (w : List α) : Prop :=
  negScoreSA A q₀ w < posScoreSA A q₀ w

theorem scoreMM_mem_Icc (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1) (q₀ : Q) (w : List α) :
    0 ≤ scoreMM A transP finalP q₀ w ∧ scoreMM A transP finalP q₀ w ≤ 1 :=
  maxScore_mem_Icc fun p _ ↦ mulPathScore_mem_Icc ht hf p.2

theorem scoreMA_mem_Icc (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1) (q₀ : Q) (w : List α) :
    0 ≤ scoreMA A transP finalP q₀ w ∧ scoreMA A transP finalP q₀ w ≤ 1 :=
  avgScore_mem_Icc fun p _ ↦ mulPathScore_mem_Icc ht hf p.2

theorem scoreSM_mem_Icc (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1) (q₀ : Q) (w : List α) :
    0 ≤ scoreSM A transP finalP q₀ w ∧ scoreSM A transP finalP q₀ w ≤ 1 :=
  maxScore_mem_Icc fun p _ ↦ sumPathScore_mem_Icc ht hf p.2

theorem scoreSA_mem_Icc (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1) (q₀ : Q) (w : List α) :
    0 ≤ scoreSA A transP finalP q₀ w ∧ scoreSA A transP finalP q₀ w ≤ 1 :=
  avgScore_mem_Icc fun p _ ↦ sumPathScore_mem_Icc ht hf p.2

theorem scoreMA_le_scoreMM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) :
    scoreMA A transP finalP q₀ w ≤ scoreMM A transP finalP q₀ w :=
  avgScore_le_maxScore

theorem scoreSA_le_scoreSM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) :
    scoreSA A transP finalP q₀ w ≤ scoreSM A transP finalP q₀ w :=
  avgScore_le_maxScore

theorem scoreMM_le_scoreSM (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1) (q₀ : Q) (w : List α) :
    scoreMM A transP finalP q₀ w ≤ scoreSM A transP finalP q₀ w :=
  maxScore_mono fun p _ ↦ mulPathScore_le_sumPathScore ht hf p.2

theorem scoreMA_le_scoreSA (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] {transP : Q → α → Q → ℝ} {finalP : Q → ℝ}
    (ht : ∀ q s q', 0 ≤ transP q s q' ∧ transP q s q' ≤ 1)
    (hf : ∀ q, 0 ≤ finalP q ∧ finalP q ≤ 1) (q₀ : Q) (w : List α) :
    scoreMA A transP finalP q₀ w ≤ scoreSA A transP finalP q₀ w :=
  avgScore_mono fun p _ ↦ mulPathScore_le_sumPathScore ht hf p.2

theorem scoreMA_eq_scoreMM_of_card_eq_one (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) (hcard : (allPaths A q₀ w).card = 1) :
    scoreMA A transP finalP q₀ w = scoreMM A transP finalP q₀ w :=
  avgScore_eq_maxScore_of_card_eq_one hcard _

theorem scoreSA_eq_scoreSM_of_card_eq_one (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (transP : Q → α → Q → ℝ) (finalP : Q → ℝ)
    (q₀ : Q) (w : List α) (hcard : (allPaths A q₀ w).card = 1) :
    scoreSA A transP finalP q₀ w = scoreSM A transP finalP q₀ w :=
  avgScore_eq_maxScore_of_card_eq_one hcard _

/-- Total transition-product mass across all physical paths of a fixed word `w` in a
substochastic `3_NPFA` is at most `1`. -/
theorem sum_pathTransProd_le_one [Fintype α] (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [hdec : ∀ q s, DecidablePred (· ∈ A.step q s)] {transP : Q → α → Q → ℝ}
    (hnonneg : ∀ q s q', 0 ≤ transP q s q')
    (hsub : ∀ q : Q, ∑ q' : Q, ∑ s : α, transP q s q' ≤ 1) (q₀ : Q) (w : List α) :
    ∑ p ∈ allPaths A q₀ w, pathTransProd transP p.2 ≤ 1 := by
  induction w generalizing q₀ with
  | nil =>
    rw [allPaths, Finset.sum_sigma, Finset.sum_eq_single q₀]
    · rw [@pathFinset_nil_self _ _ (A.toNFA Set.univ) _ _ hdec q₀]
      simp
    · intro q₂ _ hne
      rw [@pathFinset_nil_of_ne _ _ (A.toNFA Set.univ) _ _ hdec q₀ q₂ (Ne.symm hne)]
      simp
    · intro hnot
      exact absurd (Finset.mem_univ q₀) hnot
  | cons a x ih =>
    rw [allPaths, Finset.sum_sigma]
    have hexpand :
        ∑ q₂ : Q, ∑ p ∈ @pathFinset _ _ (A.toNFA Set.univ) _ _ hdec q₀ q₂ (a :: x),
            pathTransProd transP p =
          ∑ t ∈ Finset.univ.filter (fun t ↦ t ∈ A.step q₀ a),
            transP q₀ a t * (∑ p ∈ allPaths A t x, pathTransProd transP p.2) := by
      have h1 : ∀ q₂ : Q,
          ∑ p ∈ @pathFinset _ _ (A.toNFA Set.univ) _ _ hdec q₀ q₂ (a :: x),
              pathTransProd transP p =
            ∑ t ∈ Finset.univ.filter (fun t ↦ t ∈ A.step q₀ a),
              transP q₀ a t *
                ∑ p ∈ @pathFinset _ _ (A.toNFA Set.univ) _ _ hdec t q₂ x,
                  pathTransProd transP p := by
        intro q₂
        rw [@sum_pathFinset_cons _ _ _ _ (A.toNFA Set.univ) _ _ hdec]
        simp_rw [pathTransProd_cons, ← Finset.mul_sum]
        exact Finset.sum_attach (Finset.univ.filter (fun t ↦ t ∈ A.step q₀ a))
          (fun t ↦ transP q₀ a t *
            ∑ p ∈ @pathFinset _ _ (A.toNFA Set.univ) _ _ hdec t q₂ x,
              pathTransProd transP p)
      rw [Finset.sum_congr rfl fun q₂ _ ↦ h1 q₂, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.mul_sum, allPaths, Finset.sum_sigma]
    rw [hexpand]
    calc
      ∑ t ∈ Finset.univ.filter (fun t ↦ t ∈ A.step q₀ a),
          transP q₀ a t * (∑ p ∈ allPaths A t x, pathTransProd transP p.2)
          ≤ ∑ t ∈ Finset.univ.filter (fun t ↦ t ∈ A.step q₀ a), transP q₀ a t := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hle := ih t
        have htn := hnonneg q₀ a t
        nlinarith
      _ ≤ ∑ t : Q, transP q₀ a t :=
        Finset.sum_le_univ_sum_of_nonneg fun t ↦ hnonneg q₀ a t
      _ ≤ ∑ t : Q, ∑ s : α, transP q₀ s t :=
        Finset.sum_le_sum fun t _ ↦
          Finset.single_le_sum (fun s _ ↦ hnonneg q₀ s t) (Finset.mem_univ a)
      _ ≤ 1 := hsub q₀

/-- **Substochastic Path-Mass Bound**: for any substochastic `3_NPFA` with probabilities in
`[0, 1]`, the sum of multiplicative path scores across all physical paths of any word `w` is at
most `1`. -/
theorem sum_mulPathScore_le_one [Fintype α] (A : ThreeSortNPFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (hunit : A.InUnitInterval)
    (hsub : A.IsSubstochastic) (q₀ : Q) (w : List α) :
    (∑ p ∈ allPaths A q₀ w, mulPathScore A.transPosProb A.finalPosProb p.2 ≤ 1) ∧
    (∑ p ∈ allPaths A q₀ w, mulPathScore A.transNegProb A.finalNegProb p.2 ≤ 1) := by
  rw [ThreeSortNPFA.inUnitInterval_iff] at hunit
  rw [ThreeSortNPFA.isSubstochastic_iff] at hsub
  rcases hunit with ⟨hfp, hfn, htp, htn⟩
  constructor
  · calc
      ∑ p ∈ allPaths A q₀ w, mulPathScore A.transPosProb A.finalPosProb p.2
          ≤ ∑ p ∈ allPaths A q₀ w, pathTransProd A.transPosProb p.2 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        unfold mulPathScore
        have hp := (pathTransProd_mem_Icc htp p.2).1
        have hf := (hfp p.1).2
        nlinarith
      _ ≤ 1 := sum_pathTransProd_le_one A (fun q s q' ↦ (htp q s q').1)
          (fun q ↦ by linarith [hsub.1 q, (hfp q).1]) q₀ w
  · calc
      ∑ p ∈ allPaths A q₀ w, mulPathScore A.transNegProb A.finalNegProb p.2
          ≤ ∑ p ∈ allPaths A q₀ w, pathTransProd A.transNegProb p.2 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        unfold mulPathScore
        have hp := (pathTransProd_mem_Icc htn p.2).1
        have hf := (hfn p.1).2
        nlinarith
      _ ≤ 1 := sum_pathTransProd_le_one A (fun q s q' ↦ (htn q s q').1)
          (fun q ↦ by linarith [hsub.2 q, (hfn q).1]) q₀ w

end FourClassifiers

/-! ### Worked Example Verification (`w = abb`, `main.tex:905-912`) -/

section WorkedExample

/-- Word `w = abb` encoded over `Fin 2` (`0 = a`, `1 = b`, `main.tex:905`). -/
def workedExampleWord : List (Fin 2) := [0, 1, 1]

/-- Strictly stochastic 6-state `3_NPFA` on `Fin 2` realizing the exact two-path worked example
for `w = abb` (`main.tex:905-912`):
- Path 1: `0 --a--> 1 --b--> 2 --b--> 3`, probs `(0.2, 0.5, 0.35, 0.6)` (`+`) and
  `(0.6, 0.5, 0.65, 0.4)` (`-`).
- Path 2: `0 --a--> 1 --b--> 4 --b--> 5`, probs `(0.2, 0.15, 0.55, 0.9)` (`+`) and
  `(0.6, 0.5, 0.5, 0.75)` (`-`).
Self-loops on `a = 0` at states `3` and `5` complete exact stochasticity (`sum = 1` at all 6
states) without introducing any additional paths for `abb`. -/
@[expose]
noncomputable def workedExampleNPFA : ThreeSortNPFA (Fin 2) (Fin 6) where
  step q s :=
    {q' | (q = 0 ∧ s = 0 ∧ q' = 1) ∨
          (q = 1 ∧ s = 1 ∧ q' = 2) ∨
          (q = 2 ∧ s = 1 ∧ q' = 3) ∨
          (q = 1 ∧ s = 1 ∧ q' = 4) ∨
          (q = 4 ∧ s = 1 ∧ q' = 5) ∨
          (q = 3 ∧ s = 0 ∧ q' = 3) ∨
          (q = 5 ∧ s = 0 ∧ q' = 5)}
  start := {0}
  finalPosProb q :=
    match q with
    | ⟨0, _⟩ => 4 / 5
    | ⟨1, _⟩ => 7 / 20
    | ⟨2, _⟩ => 13 / 20
    | ⟨3, _⟩ => 3 / 5
    | ⟨4, _⟩ => 9 / 20
    | ⟨5, _⟩ => 9 / 10
  finalNegProb q :=
    match q with
    | ⟨0, _⟩ => 2 / 5
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 7 / 20
    | ⟨3, _⟩ => 2 / 5
    | ⟨4, _⟩ => 1 / 2
    | ⟨5, _⟩ => 3 / 4
  transPosProb q s q' :=
    if q = 0 ∧ s = 0 ∧ q' = 1 then 1 / 5
    else if q = 1 ∧ s = 1 ∧ q' = 2 then 1 / 2
    else if q = 2 ∧ s = 1 ∧ q' = 3 then 7 / 20
    else if q = 1 ∧ s = 1 ∧ q' = 4 then 3 / 20
    else if q = 4 ∧ s = 1 ∧ q' = 5 then 11 / 20
    else if q = 3 ∧ s = 0 ∧ q' = 3 then 2 / 5
    else if q = 5 ∧ s = 0 ∧ q' = 5 then 1 / 10
    else 0
  transNegProb q s q' :=
    if q = 0 ∧ s = 0 ∧ q' = 1 then 3 / 5
    else if q = 1 ∧ s = 1 ∧ q' = 2 then 1 / 2
    else if q = 2 ∧ s = 1 ∧ q' = 3 then 13 / 20
    else if q = 1 ∧ s = 1 ∧ q' = 4 then 1 / 2
    else if q = 4 ∧ s = 1 ∧ q' = 5 then 1 / 2
    else if q = 3 ∧ s = 0 ∧ q' = 3 then 3 / 5
    else if q = 5 ∧ s = 0 ∧ q' = 5 then 1 / 4
    else 0

/-- Computable decidability of transitions for `workedExampleNPFA`. -/
scoped instance instDecStepWorked (q : Fin 6) (s : Fin 2) :
    DecidablePred (· ∈ workedExampleNPFA.step q s) := by
  intro q'
  change Decidable
    ((q = 0 ∧ s = 0 ∧ q' = 1) ∨ (q = 1 ∧ s = 1 ∧ q' = 2) ∨ (q = 2 ∧ s = 1 ∧ q' = 3) ∨
     (q = 1 ∧ s = 1 ∧ q' = 4) ∨ (q = 4 ∧ s = 1 ∧ q' = 5) ∨ (q = 3 ∧ s = 0 ∧ q' = 3) ∨
     (q = 5 ∧ s = 0 ∧ q' = 5))
  infer_instance

/-- `workedExampleNPFA` satisfies `InUnitInterval` and strict `IsStochastic` at all 6 states
(providing a concrete non-degenerate joint non-vacuity witness for `ThreeSortNPFA`). -/
theorem workedExampleNPFA_stochastic :
    workedExampleNPFA.InUnitInterval ∧ workedExampleNPFA.IsStochastic := by
  rw [ThreeSortNPFA.inUnitInterval_iff, ThreeSortNPFA.isStochastic_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q; fin_cases q <;> norm_num [workedExampleNPFA]
  · intro q; fin_cases q <;> norm_num [workedExampleNPFA]
  · intro q s q'; dsimp only [workedExampleNPFA]; split_ifs <;> norm_num
  · intro q s q'; dsimp only [workedExampleNPFA]; split_ifs <;> norm_num
  · intro q
    fin_cases q <;>
      simp only [workedExampleNPFA, Fin.sum_univ_six, Fin.sum_univ_two, Fin.isValue] <;>
      norm_num
  · intro q
    fin_cases q <;>
      simp only [workedExampleNPFA, Fin.sum_univ_six, Fin.sum_univ_two, Fin.isValue] <;>
      norm_num

private def workedPath1 :
    (workedExampleNPFA.toNFA Set.univ).Path 0 3 workedExampleWord :=
  NFA.Path.cons 1 0 3 0 [1, 1] (by simp [workedExampleNPFA])
    (NFA.Path.cons 2 1 3 1 [1] (by simp [workedExampleNPFA])
      (NFA.Path.cons 3 2 3 1 [] (by simp [workedExampleNPFA])
        (NFA.Path.nil 3)))

private def workedPath2 :
    (workedExampleNPFA.toNFA Set.univ).Path 0 5 workedExampleWord :=
  NFA.Path.cons 1 0 5 0 [1, 1] (by simp [workedExampleNPFA])
    (NFA.Path.cons 4 1 5 1 [1] (by simp [workedExampleNPFA])
      (NFA.Path.cons 5 4 5 1 [] (by simp [workedExampleNPFA])
        (NFA.Path.nil 5)))

private theorem workedPath_cases {q₂ : Fin 6}
    (p : (workedExampleNPFA.toNFA Set.univ).Path 0 q₂ workedExampleWord) :
    (⟨q₂, p⟩ : Σ q : Fin 6, (workedExampleNPFA.toNFA Set.univ).Path 0 q workedExampleWord) =
      ⟨3, workedPath1⟩ ∨
    (⟨q₂, p⟩ : Σ q : Fin 6, (workedExampleNPFA.toNFA Set.univ).Path 0 q workedExampleWord) =
      ⟨5, workedPath2⟩ := by
  cases p with
  | cons t₁ _ _ _ _ ht₁ p₁ =>
    have ht1 : t₁ = 1 := by
      simp only [ThreeSortNPFA.toNFA_step, workedExampleNPFA, Set.mem_ofPred_eq] at ht₁
      fin_cases t₁ <;> simp_all
    subst ht1
    cases p₁ with
    | cons t₂ _ _ _ _ ht₂ p₂ =>
      have ht2 : t₂ = 2 ∨ t₂ = 4 := by
        simp only [ThreeSortNPFA.toNFA_step, workedExampleNPFA, Set.mem_ofPred_eq] at ht₂
        fin_cases t₂ <;> simp_all
      rcases ht2 with rfl | rfl
      · cases p₂ with
        | cons t₃ _ _ _ _ ht₃ p₃ =>
          have ht3 : t₃ = 3 := by
            simp only [ThreeSortNPFA.toNFA_step, workedExampleNPFA, Set.mem_ofPred_eq] at ht₃
            fin_cases t₃ <;> simp_all
          subst ht3
          cases p₃ with
          | nil => exact Or.inl rfl
      · cases p₂ with
        | cons t₃ _ _ _ _ ht₃ p₃ =>
          have ht3 : t₃ = 5 := by
            simp only [ThreeSortNPFA.toNFA_step, workedExampleNPFA, Set.mem_ofPred_eq] at ht₃
            fin_cases t₃ <;> simp_all
          subst ht3
          cases p₃ with
          | nil => exact Or.inr rfl

private theorem maxScore_cons_singleton {ι : Type*} (a b : ι) (hab : a ∉ ({b} : Finset ι))
    (f : ι → ℝ) :
    maxScore (Finset.cons a {b} hab) f = max (f a) (f b) := by
  unfold maxScore
  simp only [Finset.cons_nonempty, ↓reduceDIte]
  rw [Finset.sup'_cons (Finset.singleton_nonempty b), Finset.sup'_singleton]

private theorem workedExample_allPaths_eq :
    allPaths workedExampleNPFA 0 workedExampleWord =
      Finset.cons ⟨3, workedPath1⟩ {⟨5, workedPath2⟩} (by simp) := by
  ext x
  simp only [allPaths, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_cons,
    Finset.mem_singleton]
  constructor
  · intro _
    rcases x with ⟨q₂, p⟩
    exact workedPath_cases p
  · rintro (rfl | rfl)
    · exact @mem_pathFinset _ _ (workedExampleNPFA.toNFA Set.univ) _ _ instDecStepWorked _ _ _
        workedPath1
    · exact @mem_pathFinset _ _ (workedExampleNPFA.toNFA Set.univ) _ _ instDecStepWorked _ _ _
        workedPath2

/-- Exact rational verification of all eight classifier scores in the worked example on `w = abb`
(`main.tex:905-911`):
- `C_MM`: `+ = 21/1000 = 0.021` (rounded `0.02`), `- = 9/80 = 0.1125` (rounded `0.11`),
- `C_MA`: `+ = 717/40000 = 0.017925` (rounded `0.02`), `- = 381/4000 = 0.09525` (rounded `0.10`),
- `C_SM`: `+ = 9/20 = 0.45`, `- = 47/80 = 0.5875` (rounded `0.59`),
- `C_SA`: `+ = 69/160 = 0.43125` (rounded `0.43`), `- = 9/16 = 0.5625` (rounded `0.56`). -/
theorem workedExample_scores :
    (allPaths workedExampleNPFA 0 workedExampleWord).card = 2 ∧
    posScoreMM workedExampleNPFA 0 workedExampleWord = 21 / 1000 ∧
    negScoreMM workedExampleNPFA 0 workedExampleWord = 9 / 80 ∧
    posScoreMA workedExampleNPFA 0 workedExampleWord = 717 / 40000 ∧
    negScoreMA workedExampleNPFA 0 workedExampleWord = 381 / 4000 ∧
    posScoreSM workedExampleNPFA 0 workedExampleWord = 9 / 20 ∧
    negScoreSM workedExampleNPFA 0 workedExampleWord = 47 / 80 ∧
    posScoreSA workedExampleNPFA 0 workedExampleWord = 69 / 160 ∧
    negScoreSA workedExampleNPFA 0 workedExampleWord = 9 / 16 := by
  have hall := workedExample_allPaths_eq
  have hm1p : mulPathScore workedExampleNPFA.transPosProb workedExampleNPFA.finalPosProb
      workedPath1 = 21 / 1000 := by
    dsimp [mulPathScore, workedPath1, pathTransProd, workedExampleNPFA]
    norm_num
  have hm2p : mulPathScore workedExampleNPFA.transPosProb workedExampleNPFA.finalPosProb
      workedPath2 = 297 / 20000 := by
    dsimp [mulPathScore, workedPath2, pathTransProd, workedExampleNPFA]
    norm_num
  have hm1n : mulPathScore workedExampleNPFA.transNegProb workedExampleNPFA.finalNegProb
      workedPath1 = 39 / 500 := by
    dsimp [mulPathScore, workedPath1, pathTransProd, workedExampleNPFA]
    norm_num
  have hm2n : mulPathScore workedExampleNPFA.transNegProb workedExampleNPFA.finalNegProb
      workedPath2 = 9 / 80 := by
    dsimp [mulPathScore, workedPath2, pathTransProd, workedExampleNPFA]
    norm_num
  have hs1p : sumPathScore workedExampleNPFA.transPosProb workedExampleNPFA.finalPosProb
      workedPath1 = 33 / 80 := by
    dsimp [sumPathScore, workedPath1, pathTransSum, workedExampleNPFA, workedExampleWord]
    norm_num
  have hs2p : sumPathScore workedExampleNPFA.transPosProb workedExampleNPFA.finalPosProb
      workedPath2 = 9 / 20 := by
    dsimp [sumPathScore, workedPath2, pathTransSum, workedExampleNPFA, workedExampleWord]
    norm_num
  have hs1n : sumPathScore workedExampleNPFA.transNegProb workedExampleNPFA.finalNegProb
      workedPath1 = 43 / 80 := by
    dsimp [sumPathScore, workedPath1, pathTransSum, workedExampleNPFA, workedExampleWord]
    norm_num
  have hs2n : sumPathScore workedExampleNPFA.transNegProb workedExampleNPFA.finalNegProb
      workedPath2 = 47 / 80 := by
    dsimp [sumPathScore, workedPath2, pathTransSum, workedExampleNPFA, workedExampleWord]
    norm_num
  have hcard : (allPaths workedExampleNPFA 0 workedExampleWord).card = 2 := by
    rw [hall, Finset.card_cons, Finset.card_singleton]
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [posScoreMM, scoreMM, hall, maxScore_cons_singleton, hm1p, hm2p]
    norm_num
  · simp only [negScoreMM, scoreMM, hall, maxScore_cons_singleton, hm1n, hm2n]
    norm_num
  · simp only [posScoreMA, scoreMA, avgScore, hall, Finset.sum_cons, Finset.sum_singleton,
      Finset.card_cons, Finset.card_singleton, hm1p, hm2p]
    norm_num
  · simp only [negScoreMA, scoreMA, avgScore, hall, Finset.sum_cons, Finset.sum_singleton,
      Finset.card_cons, Finset.card_singleton, hm1n, hm2n]
    norm_num
  · simp only [posScoreSM, scoreSM, hall, maxScore_cons_singleton, hs1p, hs2p]
    norm_num
  · simp only [negScoreSM, scoreSM, hall, maxScore_cons_singleton, hs1n, hs2n]
    norm_num
  · simp only [posScoreSA, scoreSA, avgScore, hall, Finset.sum_cons, Finset.sum_singleton,
      Finset.card_cons, Finset.card_singleton, hs1p, hs2p]
    norm_num
  · simp only [negScoreSA, scoreSA, avgScore, hall, Finset.sum_cons, Finset.sum_singleton,
      Finset.card_cons, Finset.card_singleton, hs1n, hs2n]
    norm_num

/-- All four classifiers reject `w = abb`, and the additive classifiers (`C_SM`, `C_SA`) produce
strictly larger classification margins than the multiplicative ones (`C_MM`, `C_MA`)
(`main.tex:912`). -/
theorem workedExample_all_reject_and_margins :
    ¬ classifiesPosMM workedExampleNPFA 0 workedExampleWord ∧
    ¬ classifiesPosMA workedExampleNPFA 0 workedExampleWord ∧
    ¬ classifiesPosSM workedExampleNPFA 0 workedExampleWord ∧
    ¬ classifiesPosSA workedExampleNPFA 0 workedExampleWord ∧
    (negScoreMM workedExampleNPFA 0 workedExampleWord -
      posScoreMM workedExampleNPFA 0 workedExampleWord) <
    (negScoreSM workedExampleNPFA 0 workedExampleWord -
      posScoreSM workedExampleNPFA 0 workedExampleWord) ∧
    (negScoreMA workedExampleNPFA 0 workedExampleWord -
      posScoreMA workedExampleNPFA 0 workedExampleWord) <
    (negScoreSA workedExampleNPFA 0 workedExampleWord -
      posScoreSA workedExampleNPFA 0 workedExampleWord) := by
  rcases workedExample_scores with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [classifiesPosMM, classifiesPosMA, classifiesPosSM, classifiesPosSA,
    h1, h2, h3, h4, h5, h6, h7, h8]
  norm_num

end WorkedExample

/-! ### Binary Classification Evaluation Metrics (Section 4, Eqs. (32)–(33), `main.tex:971-977`) -/

section EvaluationMetrics

/-- Binary classification confusion matrix `(TP, TN, FP, FN)` (`main.tex:977`). -/
@[ext]
structure ConfusionMatrix where
  /-- True positives `TP`. -/
  tp : ℕ
  /-- True negatives `TN`. -/
  tn : ℕ
  /-- False positives `FP`. -/
  fp : ℕ
  /-- False negatives `FN`. -/
  fn : ℕ

namespace ConfusionMatrix

/-- Accuracy `Acc = (TP + TN) / (TP + TN + FP + FN)` (Equation (32), `main.tex:972`). -/
@[expose]
noncomputable def accuracy (cm : ConfusionMatrix) : ℝ :=
  ((cm.tp + cm.tn : ℕ) : ℝ) / ((cm.tp + cm.tn + cm.fp + cm.fn : ℕ) : ℝ)

/-- F1-score `F1 = (2 · TP) / (2 · TP + FP + FN)` (Equation (33), `main.tex:975`). -/
@[expose]
noncomputable def f1Score (cm : ConfusionMatrix) : ℝ :=
  ((2 * cm.tp : ℕ) : ℝ) / ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ)

/-- Precision `TP / (TP + FP)`. -/
@[expose]
noncomputable def precision (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fp : ℕ) : ℝ)

/-- Recall `TP / (TP + FN)`. -/
@[expose]
noncomputable def recallScore (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fn : ℕ) : ℝ)

theorem accuracy_mem_Icc (cm : ConfusionMatrix) :
    0 ≤ cm.accuracy ∧ cm.accuracy ≤ 1 := by
  unfold accuracy
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (cm.tp + cm.tn + cm.fp + cm.fn) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast (by omega : cm.tp + cm.tn ≤ cm.tp + cm.tn + cm.fp + cm.fn)

theorem f1Score_mem_Icc (cm : ConfusionMatrix) :
    0 ≤ cm.f1Score ∧ cm.f1Score ≤ 1 := by
  unfold f1Score
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (2 * cm.tp + cm.fp + cm.fn) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast (by omega : 2 * cm.tp ≤ 2 * cm.tp + cm.fp + cm.fn)

/-- **Harmonic-Mean Identity (`main.tex:1008`)**: whenever `TP > 0`, the F1-score equals the
harmonic mean of precision and recall, `F1 = 2 · Prec · Rec / (Prec + Rec)`. -/
theorem f1Score_eq_harmonicMean_precision_recall (cm : ConfusionMatrix) (htp : 0 < cm.tp) :
    cm.f1Score = 2 * cm.precision * cm.recallScore / (cm.precision + cm.recallScore) := by
  unfold f1Score precision recallScore
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have htpR : (0 : ℝ) < (cm.tp : ℝ) := Nat.cast_pos.mpr htp
  have hfpR : (0 : ℝ) ≤ (cm.fp : ℝ) := Nat.cast_nonneg _
  have hfnR : (0 : ℝ) ≤ (cm.fn : ℝ) := Nat.cast_nonneg _
  have h1 : (cm.tp : ℝ) + (cm.fp : ℝ) ≠ 0 := by linarith
  have h2 : (cm.tp : ℝ) + (cm.fn : ℝ) ≠ 0 := by linarith
  have h3 : 2 * (cm.tp : ℝ) + (cm.fp : ℝ) + (cm.fn : ℝ) ≠ 0 := by linarith
  have h4 : (cm.tp : ℝ) / ((cm.tp : ℝ) + (cm.fp : ℝ)) +
      (cm.tp : ℝ) / ((cm.tp : ℝ) + (cm.fn : ℝ)) ≠ 0 := by
    have hp1 : 0 < (cm.tp : ℝ) / ((cm.tp : ℝ) + (cm.fp : ℝ)) := div_pos htpR (by linarith)
    have hp2 : 0 < (cm.tp : ℝ) / ((cm.tp : ℝ) + (cm.fn : ℝ)) := div_pos htpR (by linarith)
    linarith
  field_simp
  ring

theorem accuracy_eq_one_iff (cm : ConfusionMatrix) (htot : 0 < cm.tp + cm.tn + cm.fp + cm.fn) :
    cm.accuracy = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  unfold accuracy
  have hden : ((cm.tp + cm.tn + cm.fp + cm.fn : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr htot)
  rw [div_eq_one_iff_eq hden, Nat.cast_inj]
  omega

theorem f1Score_eq_one_iff (cm : ConfusionMatrix) (htp : 0 < cm.tp) :
    cm.f1Score = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  unfold f1Score
  have hden : ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (by omega))
  rw [div_eq_one_iff_eq hden, Nat.cast_inj]
  omega

end ConfusionMatrix

end EvaluationMetrics

end Papers.arxiv_2401_01314
