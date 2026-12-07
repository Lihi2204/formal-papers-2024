module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v3), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2410_03968.Defs

/-!
# Multi-Step and One-Step Decoding Game Formulation (`arXiv:2410.03968v3`)

This module defines the one-step optimality predicates, the $T$-step autoregressive Decoding
Game `(MDG)`, no-foresight and locally optimal strategies, and the standing assumptions,
regularization weights, and truncation thresholds of Section 3.

## Main declarations

- `Papers.arxiv_2410_03968.IsOptOneStepLogQ`, `Papers.arxiv_2410_03968.IsOptOneStepObjQ`,
  `Papers.arxiv_2410_03968.IsOptOneStepLogP`: one-step optimality predicates.
- `Papers.arxiv_2410_03968.MultiStepModel`, `Papers.arxiv_2410_03968.jointDist`,
  `Papers.arxiv_2410_03968.prefixDist`, `Papers.arxiv_2410_03968.multiStepNeighborhood`,
  `Papers.arxiv_2410_03968.multiStepCriterion`: $T$-step autoregressive decoding game carriers.
- `Papers.arxiv_2410_03968.HasNoForesight`,
  `Papers.arxiv_2410_03968.SatisfiesMultiStepBudget`,
  `Papers.arxiv_2410_03968.IsLocallyOptimalStrategy`,
  `Papers.arxiv_2410_03968.IsOptimalNatureResponse`: Section 2.3 strategy predicates.
- `Papers.arxiv_2410_03968.IsSortedPosSimplex`, `Papers.arxiv_2410_03968.SatisfiesLogBudget`,
  `Papers.arxiv_2410_03968.SatisfiesGenObjectiveAss`,
  `Papers.arxiv_2410_03968.activeThreshold`, `Papers.arxiv_2410_03968.logRegWeight`,
  `Papers.arxiv_2410_03968.genRegWeight`, `Papers.arxiv_2410_03968.genThresholdSum`,
  `Papers.arxiv_2410_03968.genSupportThreshold`, `Papers.arxiv_2410_03968.logSupportThreshold`,
  `Papers.arxiv_2410_03968.prefixNormalizedSimplex`,
  `Papers.arxiv_2410_03968.IsPrefixProportional`: Section 3 assumptions and closed-form carriers.

## Source correspondence

- `formulation.tex:7–92` (`\label{eq:decoding-game}`, Definition 2.1): multi-step formulation
  and no-foresight definitions.
- `theory.tex:5–91`:
  standing assumptions, regularization weights, and truncation cutoffs.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on non-degenerate denominators
under `SatisfiesGenObjectiveAss` (`theory.tex:73–88`).
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter Set
open scoped Topology

section OneStepOptPredicates

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that `qOpt` is an optimal Strategist distribution for `(ODG)`. -/
def IsOptOneStepLogQ (pHat : StdSimplex ℝ ι) (ε : ℝ) (qOpt : StdSimplex ℝ ι) : Prop :=
  ∀ q : StdSimplex ℝ ι, oneStepWorstCase q pHat ε ≤ oneStepWorstCase qOpt pHat ε

@[simp]
lemma isOptOneStepLogQ_iff (pHat : StdSimplex ℝ ι) (ε : ℝ) (qOpt : StdSimplex ℝ ι) :
    IsOptOneStepLogQ pHat ε qOpt ↔
      ∀ q : StdSimplex ℝ ι, oneStepWorstCase q pHat ε ≤ oneStepWorstCase qOpt pHat ε := by
  rfl

/-- Predicate asserting that `qOpt` is an optimal Strategist distribution for `(f-ODG)`. -/
def IsOptOneStepObjQ (f : ℝ → ℝ) (pHat : StdSimplex ℝ ι) (ε : ℝ)
    (qOpt : StdSimplex ℝ ι) : Prop :=
  ∀ q : StdSimplex ℝ ι, oneStepObjWorstCase f q pHat ε ≤ oneStepObjWorstCase f qOpt pHat ε

@[simp]
lemma isOptOneStepObjQ_iff (f : ℝ → ℝ) (pHat : StdSimplex ℝ ι) (ε : ℝ)
    (qOpt : StdSimplex ℝ ι) :
    IsOptOneStepObjQ f pHat ε qOpt ↔
      ∀ q : StdSimplex ℝ ι,
        oneStepObjWorstCase f q pHat ε ≤ oneStepObjWorstCase f qOpt pHat ε := by
  rfl

theorem isOptOneStepObjQ_log_iff (pHat : StdSimplex ℝ ι) (ε : ℝ) (qOpt : StdSimplex ℝ ι) :
    IsOptOneStepObjQ Real.log pHat ε qOpt ↔ IsOptOneStepLogQ pHat ε qOpt := by
  simp [IsOptOneStepObjQ, IsOptOneStepLogQ]

/-- Predicate asserting that `pOpt` is an optimal Nature response against `q` in `(ODG)`. -/
def IsOptOneStepLogP (q pHat : StdSimplex ℝ ι) (ε : ℝ) (pOpt : StdSimplex ℝ ι) : Prop :=
  pOpt ∈ tvBall pHat ε ∧ oneStepLogPayoff q pOpt = oneStepWorstCase q pHat ε

@[simp]
lemma isOptOneStepLogP_iff (q pHat : StdSimplex ℝ ι) (ε : ℝ) (pOpt : StdSimplex ℝ ι) :
    IsOptOneStepLogP q pHat ε pOpt ↔
      pOpt ∈ tvBall pHat ε ∧ oneStepLogPayoff q pOpt = oneStepWorstCase q pHat ε := by
  rfl

end OneStepOptPredicates

section MultiStepGame

/-- A $T$-step autoregressive language model or decoding policy over vocabulary `Fin d`,
assigning a conditional next-token distribution `P t x_{<t} ∈ StdSimplex ℝ (Fin d)` to each
step `t : Fin T` and prefix `x_{<t} : Fin t → Fin d` (`formulation.tex:27`). -/
abbrev MultiStepModel (T d : ℕ) : Type :=
  ∀ t : Fin T, (Fin t → Fin d) → StdSimplex ℝ (Fin d)

/-- Prefix $x_{<t} = (x_0, \dots, x_{t-1})$ of a length-$T$ token sequence
(`formulation.tex:3`). -/
def takePrefix {T d : ℕ} (x : Fin T → Fin d) (t : Fin T) : Fin t → Fin d :=
  fun s ↦ x ⟨s.val, lt_trans s.isLt t.isLt⟩

@[simp]
lemma takePrefix_apply {T d : ℕ} (x : Fin T → Fin d) (t : Fin T) (s : Fin t) :
    takePrefix x t s = x ⟨s.val, lt_trans s.isLt t.isLt⟩ := by
  rfl

private lemma sum_prod_chain_eq_one {d : ℕ} :
    ∀ (T : ℕ) (P : MultiStepModel T d),
      ∑ x : Fin T → Fin d, (∏ t : Fin T, (P t (takePrefix x t)).weights (x t)) = 1
  | 0, _ => by simp
  | n + 1, P => by
    let PInit : MultiStepModel n d := fun s y ↦ P s.castSucc y
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d)), Fintype.sum_prod_type]
    have hstep : ∀ (xInit : Fin n → Fin d) (lastTok : Fin d),
        (∏ t : Fin (n + 1),
          (P t (takePrefix (Fin.snoc (α := fun _ ↦ Fin d) xInit lastTok) t)).weights
            (Fin.snoc (α := fun _ ↦ Fin d) xInit lastTok t)) =
        (∏ s : Fin n, (PInit s (takePrefix xInit s)).weights (xInit s)) *
          (P (Fin.last n) xInit).weights lastTok := by
      intro xInit lastTok
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have hpref :
            takePrefix (Fin.snoc (α := fun _ ↦ Fin d) xInit lastTok) s.castSucc =
              takePrefix xInit s := by
          ext r
          simp only [takePrefix_apply]
          have hr : (⟨r.val, lt_trans r.isLt s.castSucc.isLt⟩ : Fin (n + 1)) =
              (⟨r.val, lt_trans r.isLt s.isLt⟩ : Fin n).castSucc := rfl
          rw [hr, Fin.snoc_castSucc]
        rw [hpref, Fin.snoc_castSucc]
      · have hpref :
            takePrefix (Fin.snoc (α := fun _ ↦ Fin d) xInit lastTok) (Fin.last n) = xInit := by
          ext r
          simp only [takePrefix_apply]
          have hr : (⟨r.val, lt_trans r.isLt (Fin.last n).isLt⟩ : Fin (n + 1)) =
              r.castSucc := rfl
          rw [hr, Fin.snoc_castSucc]
        rw [hpref, Fin.snoc_last]
    have hsnoc : ∀ p : Fin d × (Fin n → Fin d),
        Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin d) p =
          Fin.snoc (α := fun _ ↦ Fin d) p.2 p.1 := fun _ ↦ rfl
    rw [Finset.sum_comm]
    simp_rw [hsnoc, hstep, ← Finset.mul_sum, (P (Fin.last n) _).total_of_fintype, mul_one]
    exact sum_prod_chain_eq_one n PInit

/-- Joint sequence distribution on `Fin T → Fin d` induced by an autoregressive model `P` via
$\PP(x_1, \dots, x_T) = \prod_{t=1}^T p_t(x_{<t})_{x_t}$ (`formulation.tex:7–11`). -/
noncomputable def jointDist {T d : ℕ} (P : MultiStepModel T d) : StdSimplex ℝ (Fin T → Fin d) :=
  mkStdSimplex (fun x ↦ ∏ t : Fin T, (P t (takePrefix x t)).weights (x t))
    (fun _ ↦ Finset.prod_nonneg fun t _ ↦ (P t _).weights_nonneg _)
    (sum_prod_chain_eq_one T P)

lemma jointDist_def {T d : ℕ} (P : MultiStepModel T d) (x : Fin T → Fin d) :
    (jointDist P).weights x = ∏ t : Fin T, (P t (takePrefix x t)).weights (x t) := by
  simp [jointDist]

@[simp]
lemma jointDist_weights_apply {T d : ℕ} (P : MultiStepModel T d) (x : Fin T → Fin d) :
    (jointDist P).weights x = ∏ t : Fin T, (P t (takePrefix x t)).weights (x t) := by
  simp [jointDist]

/-- Restriction of a $T$-step model `P` to its first `k` steps (`MultiStepModel k d`). -/
def truncateModel {T d : ℕ} (P : MultiStepModel T d) (k : ℕ) (hk : k ≤ T) : MultiStepModel k d :=
  fun s y ↦ P ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ y

@[simp]
lemma truncateModel_apply {T d : ℕ} (P : MultiStepModel T d) (k : ℕ) (hk : k ≤ T)
    (s : Fin k) (y : Fin s → Fin d) :
    truncateModel P k hk s y = P ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ y := by
  rfl

/-- Marginal distribution of the prefix $X_{<t} \in \mathcal V^{t-1}$ under `P`. -/
noncomputable def prefixDist {T d : ℕ} (P : MultiStepModel T d) (t : Fin T) :
    StdSimplex ℝ (Fin t → Fin d) :=
  jointDist (truncateModel P t.val t.isLt.le)

lemma prefixDist_def {T d : ℕ} (P : MultiStepModel T d) (t : Fin T) :
    prefixDist P t = jointDist (truncateModel P t.val t.isLt.le) := by
  rfl

@[simp]
lemma prefixDist_weights_apply {T d : ℕ} (P : MultiStepModel T d) (t : Fin T)
    (y : Fin t → Fin d) :
    (prefixDist P t).weights y =
      ∏ s : Fin t, (P ⟨s.val, lt_trans s.isLt t.isLt⟩ (takePrefix y s)).weights (y s) := by
  simp [prefixDist]

/-- Multi-step log-likelihood criterion
$\mathcal L^T(\QQ, \PP) = \EE_{\QQ}[\log \PP(X_1, \dots, X_T \mid X_0)]$
(`formulation.tex:9, 15`). -/
noncomputable def multiStepCriterion {T d : ℕ} (Q P : MultiStepModel T d) : EReal :=
  oneStepLogPayoff (jointDist Q) (jointDist P)

lemma multiStepCriterion_def {T d : ℕ} (Q P : MultiStepModel T d) :
    multiStepCriterion Q P = oneStepLogPayoff (jointDist Q) (jointDist P) := by
  rfl

/-- Multi-step TV-sup neighborhood $N(\widehat\PP)$ (`formulation.tex:29`). -/
def multiStepNeighborhood {T d : ℕ} (pHat : MultiStepModel T d) (ε : ℝ) :
    Set (MultiStepModel T d) :=
  {P | ∀ (t : Fin T) (x : Fin t → Fin d), P t x ∈ tvBall (pHat t x) ε}

@[simp]
lemma mem_multiStepNeighborhood_iff {T d : ℕ} {P pHat : MultiStepModel T d} {ε : ℝ} :
    P ∈ multiStepNeighborhood pHat ε ↔
      ∀ (t : Fin T) (x : Fin t → Fin d), tvDist (P t x) (pHat t x) ≤ ε := by
  simp [multiStepNeighborhood]

/-- Definition 2.1 (`formulation.tex:87–89`): a decoding strategy mapping `pHat ↦ Q pHat` has
*no foresight* if step-$t$ transition probabilities depend only on `pHat` at steps $s \le t$. -/
def HasNoForesight {T d : ℕ} (Q : MultiStepModel T d → MultiStepModel T d) : Prop :=
  ∀ (t : Fin T) (x : Fin t → Fin d) (pHat₁ pHat₂ : MultiStepModel T d),
    (∀ (s : Fin T), s ≤ t → ∀ y : Fin s → Fin d, pHat₁ s y = pHat₂ s y) →
      Q pHat₁ t x = Q pHat₂ t x

@[simp]
lemma hasNoForesight_iff {T d : ℕ} (Q : MultiStepModel T d → MultiStepModel T d) :
    HasNoForesight Q ↔
      ∀ (t : Fin T) (x : Fin t → Fin d) (pHat₁ pHat₂ : MultiStepModel T d),
        (∀ (s : Fin T), s ≤ t → ∀ y : Fin s → Fin d, pHat₁ s y = pHat₂ s y) →
          Q pHat₁ t x = Q pHat₂ t x := by
  rfl

/-- Assumption 2.2 (`formulation.tex:90–92`):
$\epsilon < \|\hat{\bm p}_t(x_{<t})\|_\infty$ for all $t \le T$ and
$x_{<t} \in \mathcal V^{t-1}$. -/
def SatisfiesMultiStepBudget {T d : ℕ} (pHat : MultiStepModel T d) (ε : ℝ) : Prop :=
  ∀ (t : Fin T) (x : Fin t → Fin d), ε < ‖((pHat t x).weights : Fin d → ℝ)‖

@[simp]
lemma satisfiesMultiStepBudget_iff {T d : ℕ} (pHat : MultiStepModel T d) (ε : ℝ) :
    SatisfiesMultiStepBudget pHat ε ↔
      ∀ (t : Fin T) (x : Fin t → Fin d), ε < ‖((pHat t x).weights : Fin d → ℝ)‖ := by
  rfl

/-- Locally optimal multi-step decoding strategy $\widetilde\QQ(\widehat\PP)$ induced by solving
the one-step Decoding Game at every prefix (`formulation.tex:83`). -/
def IsLocallyOptimalStrategy {T d : ℕ} (qTilde : MultiStepModel T d → MultiStepModel T d)
    (ε : ℝ) : Prop :=
  ∀ (pHat : MultiStepModel T d) (t : Fin T) (x : Fin t → Fin d),
    IsOptOneStepLogQ (pHat t x) ε (qTilde pHat t x)

@[simp]
lemma isLocallyOptimalStrategy_iff {T d : ℕ} (qTilde : MultiStepModel T d → MultiStepModel T d)
    (ε : ℝ) :
    IsLocallyOptimalStrategy qTilde ε ↔
      ∀ (pHat : MultiStepModel T d) (t : Fin T) (x : Fin t → Fin d),
        IsOptOneStepLogQ (pHat t x) ε (qTilde pHat t x) := by
  rfl

/-- Optimal response operator $\PP^*(\widehat\PP, \QQ)$ of Nature against any fixed multi-step
distribution $\QQ$ (`formulation.tex:94`). -/
def IsOptimalNatureResponse {T d : ℕ}
    (pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d) (ε : ℝ) : Prop :=
  ∀ (pHat Q : MultiStepModel T d),
    pStar pHat Q ∈ multiStepNeighborhood pHat ε ∧
      ∀ P ∈ multiStepNeighborhood pHat ε,
        multiStepCriterion Q (pStar pHat Q) ≤ multiStepCriterion Q P

@[simp]
lemma isOptimalNatureResponse_iff {T d : ℕ}
    (pStar : MultiStepModel T d → MultiStepModel T d → MultiStepModel T d) (ε : ℝ) :
    IsOptimalNatureResponse pStar ε ↔
      ∀ (pHat Q : MultiStepModel T d),
        pStar pHat Q ∈ multiStepNeighborhood pHat ε ∧
          ∀ P ∈ multiStepNeighborhood pHat ε,
            multiStepCriterion Q (pStar pHat Q) ≤ multiStepCriterion Q P := by
  rfl

end MultiStepGame

section OneStepTheoryDefs

/-- Assumption 3.1 (`theory.tex:5–7`): strictly positive probabilities
sorted in non-increasing order $\hat p_1 \ge \hat p_2 \ge \dots \ge \hat p_d > 0$. -/
def IsSortedPosSimplex {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) : Prop :=
  (∀ i : Fin d, 0 < pHat.weights i) ∧ Antitone pHat.weights

@[simp]
lemma isSortedPosSimplex_iff {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) :
    IsSortedPosSimplex pHat ↔ (∀ i : Fin d, 0 < pHat.weights i) ∧ Antitone pHat.weights := by
  rfl

/-- Assumption 3.2 (`theory.tex:8–10`):
$\hat p_d \le \epsilon < \hat p_1$. -/
def SatisfiesLogBudget {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) : Prop :=
  pHat.weights (Fin.rev 0) ≤ ε ∧ ε < pHat.weights 0

@[simp]
lemma satisfiesLogBudget_iff {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    SatisfiesLogBudget pHat ε ↔ pHat.weights (Fin.rev 0) ≤ ε ∧ ε < pHat.weights 0 := by
  rfl

/-- Active index threshold $\hat\imath = \max\{i : \hat p_i > \epsilon\}$ (`theory.tex:17, 40`). -/
noncomputable def activeThreshold {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    Fin d :=
  if h : (Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i).Nonempty then
    (Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i).max' h
  else 0

lemma activeThreshold_def {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    activeThreshold pHat ε =
      if h : (Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i).Nonempty then
        (Finset.univ.filter fun i : Fin d ↦ ε < pHat.weights i).max' h
      else 0 := by
  rfl

/-- Implicit $\ell_\infty$-regularization weight
$\hat w_i = \frac{\epsilon}{\log(\hat p_i / (\hat p_i - \epsilon))}$ for the log-likelihood
Decoding Game (`theory.tex:17, 40`). -/
noncomputable def logRegWeight {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) (i : Fin d) : ℝ :=
  ε / Real.log (pHat.weights i / (pHat.weights i - ε))

lemma logRegWeight_def {d : ℕ} (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) (i : Fin d) :
    logRegWeight pHat ε i = ε / Real.log (pHat.weights i / (pHat.weights i - ε)) := by
  rfl

/-- General difference-quotient weight $\frac{\epsilon}{f(\hat p_i) - f(\hat p_i - \epsilon)}$
for the $f$-Decoding Game (`theory.tex:86`). -/
noncomputable def genRegWeight {d : ℕ} (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ)
    (i : Fin d) : ℝ :=
  ε / (f (pHat.weights i) - f (pHat.weights i - ε))

lemma genRegWeight_def {d : ℕ} (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) (i : Fin d) :
    genRegWeight f pHat ε i = ε / (f (pHat.weights i) - f (pHat.weights i - ε)) := by
  rfl

/-- Cumulative threshold sum
$S_I = \sum_{i < I} \frac{f(\hat p_i) - f(\hat p_I)}{f(\hat p_i) - f(\hat p_i - \epsilon)}$
(`theory.tex:83`). -/
noncomputable def genThresholdSum {d : ℕ} (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ)
    (I : Fin d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· < I),
    (f (pHat.weights i) - f (pHat.weights I)) / (f (pHat.weights i) - f (pHat.weights i - ε))

lemma genThresholdSum_def {d : ℕ} (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ)
    (I : Fin d) :
    genThresholdSum f pHat ε I =
      ∑ i ∈ Finset.univ.filter (· < I),
        (f (pHat.weights i) - f (pHat.weights I)) /
          (f (pHat.weights i) - f (pHat.weights i - ε)) := by
  rfl

@[simp]
lemma genThresholdSum_zero {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) :
    genThresholdSum f pHat ε 0 = 0 := by
  rw [genThresholdSum]
  convert Finset.sum_empty
  ext i
  simp

/-- Optimal support cutoff $\hat I = \max\{I : S_I \le 1,\; \hat p_I > \epsilon\}$ for the general
$f$-Decoding Game (`theory.tex:84`). -/
noncomputable def genSupportThreshold {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) : Fin d :=
  if h : (Finset.univ.filter fun I : Fin d ↦
      genThresholdSum f pHat ε I ≤ 1 ∧ ε < pHat.weights I).Nonempty then
    (Finset.univ.filter fun I : Fin d ↦
      genThresholdSum f pHat ε I ≤ 1 ∧ ε < pHat.weights I).max' h
  else 0

lemma genSupportThreshold_def {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) :
    genSupportThreshold f pHat ε =
      if h : (Finset.univ.filter fun I : Fin d ↦
          genThresholdSum f pHat ε I ≤ 1 ∧ ε < pHat.weights I).Nonempty then
        (Finset.univ.filter fun I : Fin d ↦
          genThresholdSum f pHat ε I ≤ 1 ∧ ε < pHat.weights I).max' h
      else 0 := by
  rfl

/-- Optimal support cutoff
$\hat I = \max\{I : \sum_{i < I} \hat w_i \log(\hat p_i / \hat p_I) \le \epsilon,\;
\hat p_I > \epsilon\}$ for the log-likelihood Decoding Game (`theory.tex:41`). -/
noncomputable def logSupportThreshold {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    Fin d :=
  if h : (Finset.univ.filter fun I : Fin d ↦
      (∑ i ∈ Finset.univ.filter (· < I),
        logRegWeight pHat ε i * Real.log (pHat.weights i / pHat.weights I)) ≤ ε ∧
        ε < pHat.weights I).Nonempty then
    (Finset.univ.filter fun I : Fin d ↦
      (∑ i ∈ Finset.univ.filter (· < I),
        logRegWeight pHat ε i * Real.log (pHat.weights i / pHat.weights I)) ≤ ε ∧
        ε < pHat.weights I).max' h
  else 0

lemma logSupportThreshold_def {d : ℕ} [NeZero d] (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    logSupportThreshold pHat ε =
      if h : (Finset.univ.filter fun I : Fin d ↦
          (∑ i ∈ Finset.univ.filter (· < I),
            logRegWeight pHat ε i * Real.log (pHat.weights i / pHat.weights I)) ≤ ε ∧
            ε < pHat.weights I).Nonempty then
        (Finset.univ.filter fun I : Fin d ↦
          (∑ i ∈ Finset.univ.filter (· < I),
            logRegWeight pHat ε i * Real.log (pHat.weights i / pHat.weights I)) ≤ ε ∧
            ε < pHat.weights I).max' h
      else 0 := by
  rfl

/-- Assumption 3.6 (`theory.tex:73–79`): $f$ is non-decreasing and
concave on $(0, \infty)$ and $(\epsilon, f)$ satisfies either regime (i) or regime (ii). -/
def SatisfiesGenObjectiveAss {d : ℕ} [NeZero d] (f : ℝ → ℝ) (pHat : StdSimplex ℝ (Fin d))
    (ε : ℝ) : Prop :=
  MonotoneOn f (Set.Ioi 0) ∧ ConcaveOn ℝ (Set.Ioi 0) f ∧
    ((pHat.weights (Fin.rev 0) ≤ ε ∧ ε < pHat.weights 0 ∧ Tendsto f (𝓝[>] 0) atBot) ∨
      (0 < ε ∧ ε < pHat.weights (Fin.rev 0) ∧
        1 ≤ ∑ i ∈ Finset.univ.filter (· < Fin.rev (0 : Fin d)),
          (f (pHat.weights i) - f (pHat.weights (Fin.rev 0) + ε)) /
            (f (pHat.weights i) - f (pHat.weights i - ε))))

lemma satisfiesGenObjectiveAss_def {d : ℕ} [NeZero d] (f : ℝ → ℝ)
    (pHat : StdSimplex ℝ (Fin d)) (ε : ℝ) :
    SatisfiesGenObjectiveAss f pHat ε ↔
      MonotoneOn f (Set.Ioi 0) ∧ ConcaveOn ℝ (Set.Ioi 0) f ∧
        ((pHat.weights (Fin.rev 0) ≤ ε ∧ ε < pHat.weights 0 ∧ Tendsto f (𝓝[>] 0) atBot) ∨
          (0 < ε ∧ ε < pHat.weights (Fin.rev 0) ∧
            1 ≤ ∑ i ∈ Finset.univ.filter (· < Fin.rev (0 : Fin d)),
              (f (pHat.weights i) - f (pHat.weights (Fin.rev 0) + ε)) /
                (f (pHat.weights i) - f (pHat.weights i - ε)))) := by
  rfl

/-- Tail-truncated normalized probability distribution in `StdSimplex ℝ (Fin d)` proportional to
positive weights `w i` on `{i : Fin d | i ≤ cutoff}` (`theory.tex:42, 45, 86, 90`). -/
noncomputable def prefixNormalizedSimplex {d : ℕ} (w : Fin d → ℝ) (cutoff : Fin d)
    (hw : ∀ i : Fin d, i ≤ cutoff → 0 < w i) : StdSimplex ℝ (Fin d) :=
  mkStdSimplex
    (fun i ↦ if i ≤ cutoff then w i / ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j else 0)
    (fun i ↦ by
      have hZ : 0 < ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j :=
        Finset.sum_pos (fun j hj ↦ hw j (Finset.mem_filter.mp hj).2)
          ⟨cutoff, Finset.mem_filter.mpr ⟨mem_univ cutoff, le_rfl⟩⟩
      by_cases hi : i ≤ cutoff
      · simp only [hi, ↓reduceIte]
        exact div_nonneg (hw i hi).le hZ.le
      · simp [hi])
    (by
      have hZ : 0 < ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j :=
        Finset.sum_pos (fun j hj ↦ hw j (Finset.mem_filter.mp hj).2)
          ⟨cutoff, Finset.mem_filter.mpr ⟨mem_univ cutoff, le_rfl⟩⟩
      rw [← Finset.sum_filter, ← Finset.sum_div, div_self hZ.ne'])

lemma prefixNormalizedSimplex_def {d : ℕ} (w : Fin d → ℝ) (cutoff : Fin d)
    (hw : ∀ i : Fin d, i ≤ cutoff → 0 < w i) (i : Fin d) :
    (prefixNormalizedSimplex w cutoff hw).weights i =
      if i ≤ cutoff then w i / ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j else 0 := by
  simp [prefixNormalizedSimplex]

@[simp]
lemma prefixNormalizedSimplex_weights_of_le {d : ℕ} (w : Fin d → ℝ) (cutoff : Fin d)
    (hw : ∀ i : Fin d, i ≤ cutoff → 0 < w i) {i : Fin d} (hi : i ≤ cutoff) :
    (prefixNormalizedSimplex w cutoff hw).weights i =
      w i / ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j := by
  simp [prefixNormalizedSimplex, hi]

@[simp]
lemma prefixNormalizedSimplex_weights_of_gt {d : ℕ} (w : Fin d → ℝ) (cutoff : Fin d)
    (hw : ∀ i : Fin d, i ≤ cutoff → 0 < w i) {i : Fin d} (hi : cutoff < i) :
    (prefixNormalizedSimplex w cutoff hw).weights i = 0 := by
  simp [prefixNormalizedSimplex, not_le.mpr hi]

/-- Elementwise proportionality $q_i \propto w_i \mathbf{1}_{(1 \le i \le \mathrm{cutoff})}$:
there exists a positive normalizing constant `c > 0` such that
`q.weights i = if i ≤ cutoff then c * w i else 0` for all `i : Fin d`. -/
def IsPrefixProportional {d : ℕ} (q : StdSimplex ℝ (Fin d)) (w : Fin d → ℝ) (cutoff : Fin d) :
    Prop :=
  ∃ c > (0 : ℝ), ∀ i : Fin d, q.weights i = if i ≤ cutoff then c * w i else 0

@[simp]
lemma isPrefixProportional_iff {d : ℕ} (q : StdSimplex ℝ (Fin d)) (w : Fin d → ℝ)
    (cutoff : Fin d) :
    IsPrefixProportional q w cutoff ↔
      ∃ c > (0 : ℝ), ∀ i : Fin d, q.weights i = if i ≤ cutoff then c * w i else 0 := by
  rfl

theorem prefixNormalizedSimplex_isPrefixProportional {d : ℕ} (w : Fin d → ℝ) (cutoff : Fin d)
    (hw : ∀ i : Fin d, i ≤ cutoff → 0 < w i) :
    IsPrefixProportional (prefixNormalizedSimplex w cutoff hw) w cutoff := by
  have hZ : 0 < ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j :=
    Finset.sum_pos (fun j hj ↦ hw j (Finset.mem_filter.mp hj).2)
      ⟨cutoff, Finset.mem_filter.mpr ⟨mem_univ cutoff, le_rfl⟩⟩
  refine ⟨(∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j)⁻¹, inv_pos.mpr hZ, fun i ↦ ?_⟩
  rw [prefixNormalizedSimplex_def]
  by_cases hi : i ≤ cutoff <;> simp [hi, div_eq_inv_mul]

theorem eq_prefixNormalizedSimplex_of_isPrefixProportional {d : ℕ} {q : StdSimplex ℝ (Fin d)}
    {w : Fin d → ℝ} {cutoff : Fin d} (hw : ∀ i : Fin d, i ≤ cutoff → 0 < w i)
    (hq : IsPrefixProportional q w cutoff) :
    q = prefixNormalizedSimplex w cutoff hw := by
  rcases hq with ⟨c, _, hc⟩
  have hsum : 1 = c * ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j := by
    calc
      1 = ∑ j : Fin d, q.weights j := q.total_of_fintype.symm
      _ = ∑ j : Fin d, if j ≤ cutoff then c * w j else 0 := by simp_rw [hc]
      _ = ∑ j ∈ Finset.univ.filter (· ≤ cutoff), c * w j := (Finset.sum_filter _ _).symm
      _ = c * ∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j := (Finset.mul_sum _ _ _).symm
  have hc_eq : c = (∑ j ∈ Finset.univ.filter (· ≤ cutoff), w j)⁻¹ :=
    eq_inv_of_mul_eq_one_left hsum.symm
  apply stdSimplex_ext
  intro i
  rw [hc i, prefixNormalizedSimplex_def, hc_eq]
  by_cases hi : i ≤ cutoff <;> simp [hi, div_eq_inv_mul]

end OneStepTheoryDefs

end Papers.arxiv_2410_03968
