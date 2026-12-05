module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Finkelshtein, Anatoliy Malyarenko,
   Yuliya Mishura, Kostiantyn Ralchenko, "Entropies of the Poisson distribution as functions of
   intensity: "normal" and "anomalous" behavior", arXiv:2411.16913,
   https://arxiv.org/abs/2411.16913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General Discrete Entropies and Positivity Bounds

Formalization of the preliminary definitions, mode bounds, positivity estimates, and parameter
upper bounds for six discrete entropy functionals (Shannon, Rényi, two generalized Rényi,
Tsallis, and Sharma--Mittal) on non-degenerate discrete probability distributions on $\mathbb{N}$
in `arXiv:2411.16913v1`, together with the canonical `PMF ℕ` bridge and the disproof of the
second generalized Rényi specialization identity. All results are proved under standard Lean
axioms.

## Main declarations

- `IsNonDegenDiscrete`, `IsNonDegenDiscrete.toPMF`, `ofPMF`, `isNonDegenDiscrete_ofPMF`,
  `ofPMF_toPMF`, `toPMF_ofPMF`, `discreteMode`.
- `discretePsi`, `shannonEntropy`, `renyiEntropy`, `genRenyiEntropyOne`, `genRenyiEntropyTwo`,
  `tsallisEntropy`, `sharmaMittalEntropy`.
- `pmfShannonEntropy_toPMF`, `shannonEntropy_eq_pmfShannonEntropy`, `pmfRenyiEntropy_toPMF`,
  `renyiEntropy_eq_pmfRenyiEntropy`, `renyiEntropy_eq_pmfRenyiEntropy_of_one_lt`.
- `IsNonDegenDiscrete.summable_rpow_of_one_lt`,
  `IsNonDegenDiscrete.summable_rpow_mul_log_of_one_lt`, `IsNonDegenDiscrete.discretePsi_strictAnti`,
  `IsNonDegenDiscrete.discretePsi_le_discreteMode_rpow`,
  `IsNonDegenDiscrete.discreteMode_rpow_le_discretePsi`,
  `IsNonDegenDiscrete.discretePsi_rpow_inv_one_sub_ge`.
- `genRenyiEntropyOne_one`, `genRenyiEntropyTwo_one_right`, `geomHalf`,
  `isNonDegenDiscrete_geomHalf`, `genRenyiEntropyTwo_two_one_geomHalf`,
  `genRenyiEntropyOne_two_geomHalf`, `disprove_genRenyiTwo_one_eq`.
- Positivity bounds (`neg_log_discreteMode_le_shannonEntropy`, `shannonEntropy_pos`,
  `neg_log_discreteMode_le_pmfShannonEntropy`, `neg_log_discreteMode_le_renyiEntropy`,
  `neg_log_discreteMode_le_pmfRenyiEntropy`, `neg_log_discreteMode_le_genRenyiEntropyOne`,
  `neg_log_discreteMode_le_genRenyiEntropyTwo`, `tsallisEntropy_ge_discreteMode_bound`,
  `sharmaMittalEntropy_ge_discreteMode_bound`) and upper bounds (`tsallisEntropy_lt_inv_sub_one`,
  `sharmaMittalEntropy_lt_inv_sub_one`).

## Source correspondence

In `entropies.tex`:
- `\label{eq:nondegen}`: `IsNonDegenDiscrete` and its accessor and `PMF ℕ` bridge lemmas.
- `\label{def:entropies}`: `shannonEntropy`, `renyiEntropy`, `genRenyiEntropyOne`,
  `genRenyiEntropyTwo`, `tsallisEntropy`, `sharmaMittalEntropy`.
- `\label{eq:SHhtroughGR}`: `genRenyiEntropyOne_one` (and `genRenyiEntropyTwo_one_right`).
- `\label{prop:positivity}` (`\label{trivial1}`--`\label{trivialSM}`): `discreteMode`,
  `discretePsi`, positivity theorems, and `ℝ≥0∞` PMF lower bounds.
- `\label{eq:upperT}`, `\label{eq:upperSM}`: `tsallisEntropy_lt_inv_sub_one`,
  `sharmaMittalEntropy_lt_inv_sub_one`.

## Formalization Notes

- In `entropies.tex` (`\label{sec:prelim}`, equation after
  `\label{eq:SHhtroughGR}`), the paper claims $H_{GR}(\alpha, 1, p) = H_{GR}(\alpha, p)$ for
  arbitrary non-degenerate discrete distributions. Instead $H_{GR}(\alpha, 1, p) = H_R(\alpha, p)$
  (`genRenyiEntropyTwo_one_right`), and for $\alpha = 2$ on the geometric distribution
  $p_i = 2^{-(i+1)}$ (`geomHalf`), $H_{GR}(2, 2^{-(\cdot+1)}) = \frac{4}{3}\log 2 < \log 3 =
  H_{GR}(2, 1, 2^{-(\cdot+1)})$ (`disprove_genRenyiTwo_one_eq`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Filter

namespace Papers.arxiv_2411_16913

/-! ### Non-degenerate discrete probability distributions and `PMF ℕ` bridge -/

section NonDegenDiscrete

/-- A non-degenerate discrete probability distribution on `ℕ`: every probability lies strictly
between `0` and `1`, and the probabilities sum to `1`. -/
def IsNonDegenDiscrete (p : ℕ → ℝ) : Prop :=
  (∀ i : ℕ, 0 < p i ∧ p i < 1) ∧ HasSum p 1

/-- Definitional unfolding of `IsNonDegenDiscrete`. -/
lemma isNonDegenDiscrete_def (p : ℕ → ℝ) :
    IsNonDegenDiscrete p = ((∀ i : ℕ, 0 < p i ∧ p i < 1) ∧ HasSum p 1) := rfl

@[simp, grind =]
lemma isNonDegenDiscrete_iff {p : ℕ → ℝ} :
    IsNonDegenDiscrete p ↔ (∀ i : ℕ, 0 < p i ∧ p i < 1) ∧ HasSum p 1 := Iff.rfl

lemma IsNonDegenDiscrete.pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) : 0 < p i :=
  (hp.1 i).1

lemma IsNonDegenDiscrete.lt_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) : p i < 1 :=
  (hp.1 i).2

lemma IsNonDegenDiscrete.nonneg {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) : 0 ≤ p i :=
  (hp.pos i).le

lemma IsNonDegenDiscrete.le_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) : p i ≤ 1 :=
  (hp.lt_one i).le

lemma IsNonDegenDiscrete.ne_zero {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) : p i ≠ 0 :=
  (hp.pos i).ne'

lemma IsNonDegenDiscrete.mem_Ioo {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) :
    p i ∈ Set.Ioo 0 1 := hp.1 i

lemma IsNonDegenDiscrete.hasSum {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) : HasSum p 1 := hp.2

lemma IsNonDegenDiscrete.summable {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) : Summable p :=
  hp.hasSum.summable

lemma IsNonDegenDiscrete.tsum_eq_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    ∑' i : ℕ, p i = 1 := hp.hasSum.tsum_eq

lemma IsNonDegenDiscrete.tendsto_zero {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    Tendsto p atTop (nhds 0) := by
  simpa [Nat.cofinite_eq_atTop] using hp.summable.tendsto_cofinite_zero

/-- Embedding a non-degenerate distribution into `ℝ≥0∞` yields a `HasSum` to `1`. -/
lemma IsNonDegenDiscrete.hasSum_ofReal {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    HasSum (fun i ↦ ENNReal.ofReal (p i)) 1 := by
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal (∑ i ∈ Finset.range n, p i)) atTop
      (nhds (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto 1).comp hp.hasSum.tendsto_sum_nat
  rw [ENNReal.ofReal_one] at h1
  refine h1.congr fun n ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp.nonneg i]

/-- Canonical `PMF ℕ` associated to a non-degenerate discrete distribution `p : ℕ → ℝ`. -/
def IsNonDegenDiscrete.toPMF {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) : PMF ℕ :=
  ⟨fun i ↦ ENNReal.ofReal (p i), hp.hasSum_ofReal⟩

/-- Definitional unfolding of `IsNonDegenDiscrete.toPMF`. -/
lemma IsNonDegenDiscrete.toPMF_def {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    (hp.toPMF : ℕ → ℝ≥0∞) = fun i ↦ ENNReal.ofReal (p i) := rfl

@[simp, grind =]
lemma IsNonDegenDiscrete.toPMF_apply {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) :
    hp.toPMF i = ENNReal.ofReal (p i) := rfl

@[grind =]
lemma IsNonDegenDiscrete.toReal_toPMF_apply {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) :
    (hp.toPMF i).toReal = p i :=
  ENNReal.toReal_ofReal (hp.nonneg i)

/-- Real-valued sequence associated to a probability mass function `q : PMF ℕ`. -/
def ofPMF (q : PMF ℕ) (i : ℕ) : ℝ := (q i).toReal

/-- Definitional unfolding of `ofPMF`. -/
lemma ofPMF_def (q : PMF ℕ) : ofPMF q = fun i ↦ (q i).toReal := rfl

@[simp, grind =]
lemma ofPMF_apply (q : PMF ℕ) (i : ℕ) : ofPMF q i = (q i).toReal := rfl

/-- Any probability mass function `q : PMF ℕ` with everywhere nonzero masses induces a
non-degenerate discrete distribution `ofPMF q`. -/
theorem isNonDegenDiscrete_ofPMF {q : PMF ℕ} (hq : ∀ i : ℕ, q i ≠ 0) :
    IsNonDegenDiscrete (ofPMF q) := by
  refine ⟨fun i ↦ ⟨ENNReal.toReal_pos (hq i) (q.apply_ne_top i), ?_⟩, ?_⟩
  · have hpair : q i + q (i + 1) ≤ 1 := by
      have hsub : ∑ j ∈ ({i, i + 1} : Finset ℕ), q j ≤ ∑' j : ℕ, q j :=
        sum_le_tsum ({i, i + 1} : Finset ℕ)
      rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self i)), q.tsum_coe] at hsub
      exact hsub
    have hlt1 : q i < 1 :=
      (lt_of_lt_of_le (ENNReal.lt_add_right (q.apply_ne_top i) (hq (i + 1))) hpair)
    simpa using (ENNReal.toReal_lt_toReal (q.apply_ne_top i) ENNReal.one_ne_top).mpr hlt1
  · have hsum_ne_top : (∑' i : ℕ, q i) ≠ ⊤ := q.tsum_coe ▸ ENNReal.one_ne_top
    have hs : Summable (fun i : ℕ ↦ (q i).toReal) :=
      ENNReal.summable_toReal hsum_ne_top
    refine hs.hasSum_iff.mpr ?_
    rw [← ENNReal.tsum_toReal_eq fun i ↦ q.apply_ne_top i, q.tsum_coe, ENNReal.toReal_one]

/-- Round-trip identity: `ofPMF` recovers `p` from `hp.toPMF`. -/
@[grind =]
theorem ofPMF_toPMF {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) : ofPMF hp.toPMF = p :=
  funext fun i ↦ hp.toReal_toPMF_apply i

/-- Round-trip identity: converting `ofPMF q` back via `.toPMF` recovers `q`. -/
theorem toPMF_ofPMF {q : PMF ℕ} (hq : ∀ i : ℕ, q i ≠ 0) :
    (isNonDegenDiscrete_ofPMF hq).toPMF = q :=
  PMF.ext fun i ↦ ENNReal.ofReal_toReal (q.apply_ne_top i)

end NonDegenDiscrete

/-! ### Mode of a non-degenerate distribution -/

section Mode

/-- Mode $\mu(p) = \sup_{i \ge 0} p_i$ of a sequence $p : \mathbb{N} \to \mathbb{R}$. -/
def discreteMode (p : ℕ → ℝ) : ℝ := ⨆ i : ℕ, p i

/-- Definitional unfolding of `discreteMode`. -/
lemma discreteMode_def (p : ℕ → ℝ) : discreteMode p = ⨆ i : ℕ, p i := rfl

private lemma isNonDegenDiscrete_bddAbove {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    BddAbove (Set.range p) :=
  ⟨1, fun _ ⟨i, hi⟩ ↦ hi ▸ hp.le_one i⟩

/-- Every non-degenerate discrete distribution attains its mode at some index $i_0 \in \mathbb{N}$.
-/
theorem IsNonDegenDiscrete.exists_eq_discreteMode {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    ∃ i₀ : ℕ, p i₀ = discreteMode p := by
  have hlt : ∀ᶠ i in atTop, p i < p 0 := hp.tendsto_zero.eventually (gt_mem_nhds (hp.pos 0))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (Finset.range (N + 1)) p hne
  have hle : ∀ i : ℕ, p i ≤ p i₀ := fun i ↦ by
    by_cases hi : i < N + 1
    · exact hi₀_max i (Finset.mem_range.mpr hi)
    · have hiN : N ≤ i := Nat.le_of_not_lt fun h ↦ hi (Nat.lt_succ_of_lt h)
      exact (hN i hiN).le.trans (hi₀_max 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  refine ⟨i₀, le_antisymm (le_ciSup (isNonDegenDiscrete_bddAbove hp) i₀) ?_⟩
  exact ciSup_le hle

/-- Every probability $p_i$ is bounded above by the mode $\mu(p)$. -/
lemma IsNonDegenDiscrete.le_discreteMode {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (i : ℕ) :
    p i ≤ discreteMode p :=
  le_ciSup (isNonDegenDiscrete_bddAbove hp) i

/-- The mode $\mu(p)$ of a non-degenerate discrete distribution is strictly positive. -/
lemma IsNonDegenDiscrete.discreteMode_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    0 < discreteMode p :=
  (hp.pos 0).trans_le (hp.le_discreteMode 0)

/-- The mode $\mu(p)$ of a non-degenerate discrete distribution is strictly less than $1$. -/
lemma IsNonDegenDiscrete.discreteMode_lt_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    discreteMode p < 1 := by
  obtain ⟨i₀, hi₀⟩ := hp.exists_eq_discreteMode
  exact hi₀ ▸ hp.lt_one i₀

/-- The mode $\mu(p)$ of a non-degenerate discrete distribution lies in $(0, 1)$. -/
lemma IsNonDegenDiscrete.discreteMode_mem_Ioo {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    discreteMode p ∈ Set.Ioo 0 1 :=
  ⟨hp.discreteMode_pos, hp.discreteMode_lt_one⟩

/-- For any non-degenerate discrete distribution $p$, $-\log \mu(p) > 0$. -/
lemma IsNonDegenDiscrete.neg_log_discreteMode_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    0 < -Real.log (discreteMode p) :=
  neg_pos.mpr (Real.log_neg hp.discreteMode_pos hp.discreteMode_lt_one)

end Mode

/-! ### Power-sum functional and six discrete entropies -/

section Entropies

/-- Power-sum functional $\psi(\alpha, p) = \sum_{i = 0}^\infty p_i^\alpha$. -/
def discretePsi (α : ℝ) (p : ℕ → ℝ) : ℝ := ∑' i : ℕ, p i ^ α

/-- Definitional unfolding of `discretePsi`. -/
lemma discretePsi_def (α : ℝ) (p : ℕ → ℝ) : discretePsi α p = ∑' i : ℕ, p i ^ α := rfl

/-- Discrete Shannon entropy $H_{SH}(p) = -\sum_{i = 0}^\infty p_i \log p_i$. -/
def shannonEntropy (p : ℕ → ℝ) : ℝ := -∑' i : ℕ, p i * Real.log (p i)

/-- Definitional unfolding of `shannonEntropy`. -/
lemma shannonEntropy_def (p : ℕ → ℝ) :
    shannonEntropy p = -∑' i : ℕ, p i * Real.log (p i) := rfl

/-- Alternative reciprocal-logarithm formula $H_{SH}(p) = \sum_{i = 0}^\infty p_i \log(1 / p_i)$
when the defining series is summable. -/
theorem shannonEntropy_eq_tsum_inv (p : ℕ → ℝ) (hs : Summable (fun i ↦ p i * Real.log (p i))) :
    shannonEntropy p = ∑' i : ℕ, p i * Real.log (1 / p i) := by
  rw [shannonEntropy_def, ← hs.hasSum.neg.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [one_div, Real.log_inv, mul_neg]

/-- Discrete Rényi entropy $H_R(\alpha, p) = \frac{1}{1 - \alpha} \log \psi(\alpha, p)$. -/
def renyiEntropy (α : ℝ) (p : ℕ → ℝ) : ℝ := (1 - α)⁻¹ * Real.log (discretePsi α p)

/-- Definitional unfolding of `renyiEntropy`. -/
lemma renyiEntropy_def (α : ℝ) (p : ℕ → ℝ) :
    renyiEntropy α p = (1 - α)⁻¹ * Real.log (discretePsi α p) := rfl

/-- One-parameter generalized Rényi entropy
$H_{GR}(\alpha, p) = -\frac{\sum_{i = 0}^\infty p_i^\alpha \log p_i}{\psi(\alpha, p)}$. -/
def genRenyiEntropyOne (α : ℝ) (p : ℕ → ℝ) : ℝ :=
  -(∑' i : ℕ, p i ^ α * Real.log (p i)) / discretePsi α p

/-- Definitional unfolding of `genRenyiEntropyOne`. -/
lemma genRenyiEntropyOne_def (α : ℝ) (p : ℕ → ℝ) :
    genRenyiEntropyOne α p = -(∑' i : ℕ, p i ^ α * Real.log (p i)) / discretePsi α p := rfl

/-- Alternative reciprocal-logarithm numerator formula for `genRenyiEntropyOne` when the
numerator series is summable. -/
theorem genRenyiEntropyOne_eq_div_inv (α : ℝ) (p : ℕ → ℝ)
    (hs : Summable (fun i ↦ p i ^ α * Real.log (p i))) :
    genRenyiEntropyOne α p = (∑' i : ℕ, p i ^ α * Real.log (1 / p i)) / discretePsi α p := by
  rw [genRenyiEntropyOne_def, ← hs.hasSum.neg.tsum_eq]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [one_div, Real.log_inv, mul_neg]

/-- Two-parameter generalized Rényi entropy
$H_{GR}(\alpha, \beta, p) =
\frac{1}{\beta - \alpha} \log \frac{\psi(\alpha, p)}{\psi(\beta, p)}$. -/
def genRenyiEntropyTwo (α β : ℝ) (p : ℕ → ℝ) : ℝ :=
  (β - α)⁻¹ * Real.log (discretePsi α p / discretePsi β p)

/-- Definitional unfolding of `genRenyiEntropyTwo`. -/
lemma genRenyiEntropyTwo_def (α β : ℝ) (p : ℕ → ℝ) :
    genRenyiEntropyTwo α β p = (β - α)⁻¹ * Real.log (discretePsi α p / discretePsi β p) := rfl

/-- Discrete Tsallis entropy $H_T(\alpha, p) = \frac{1}{1 - \alpha}(\psi(\alpha, p) - 1)$. -/
def tsallisEntropy (α : ℝ) (p : ℕ → ℝ) : ℝ := (1 - α)⁻¹ * (discretePsi α p - 1)

/-- Definitional unfolding of `tsallisEntropy`. -/
lemma tsallisEntropy_def (α : ℝ) (p : ℕ → ℝ) :
    tsallisEntropy α p = (1 - α)⁻¹ * (discretePsi α p - 1) := rfl

/-- Discrete Sharma--Mittal entropy
$H_{SM}(\alpha, \beta, p) =
\frac{1}{1 - \beta}(\psi(\alpha, p)^{\frac{1 - \beta}{1 - \alpha}} - 1)$. -/
def sharmaMittalEntropy (α β : ℝ) (p : ℕ → ℝ) : ℝ :=
  (1 - β)⁻¹ * (discretePsi α p ^ ((1 - β) / (1 - α)) - 1)

/-- Definitional unfolding of `sharmaMittalEntropy`. -/
lemma sharmaMittalEntropy_def (α β : ℝ) (p : ℕ → ℝ) :
    sharmaMittalEntropy α β p = (1 - β)⁻¹ * (discretePsi α p ^ ((1 - β) / (1 - α)) - 1) := rfl

end Entropies

/-! ### Summability and monotonicity properties of `discretePsi` -/

section DiscretePsiProperties

/-- For any non-degenerate distribution $p$ and $\alpha \le \beta$, summability of $p_i^\alpha$
implies summability of $p_i^\beta$. -/
theorem IsNonDegenDiscrete.summable_rpow_of_le {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hαβ : α ≤ β) (hsα : Summable (fun i ↦ p i ^ α)) :
    Summable (fun i ↦ p i ^ β) :=
  Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (hp.nonneg i) β)
    (fun i ↦ Real.rpow_le_rpow_of_exponent_ge (hp.pos i) (hp.le_one i) hαβ) hsα

/-- For any non-degenerate distribution $p$ and $\alpha > 1$, $\sum_i p_i^\alpha$ converges. -/
theorem IsNonDegenDiscrete.summable_rpow_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : Summable (fun i ↦ p i ^ α) :=
  hp.summable_rpow_of_le hα.le (by simpa using hp.summable)

/-- For any non-degenerate distribution $p$ and $\alpha > 1$, $\sum_i p_i^\alpha \log p_i$
converges. -/
theorem IsNonDegenDiscrete.summable_rpow_mul_log_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : Summable (fun i ↦ p i ^ α * Real.log (p i)) := by
  let ε : ℝ := (α - 1) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hα_sub : 1 < α - ε := by dsimp [ε]; linarith
  have hbound : ∀ i : ℕ, -(p i ^ α * Real.log (p i)) ≤ ε⁻¹ * p i ^ (α - ε) := fun i ↦ by
    have hpi_pos : 0 < p i := hp.pos i
    have hlog_inv : -Real.log (p i) = ε⁻¹ * Real.log (p i ^ (-ε)) := by
      rw [Real.log_rpow hpi_pos, neg_mul, ← mul_neg, ← mul_assoc,
        inv_mul_cancel₀ hε_pos.ne', one_mul]
    have hlog_le : Real.log (p i ^ (-ε)) ≤ p i ^ (-ε) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpi_pos (-ε))).trans (by linarith)
    have hmul : -Real.log (p i) ≤ ε⁻¹ * p i ^ (-ε) := by
      rw [hlog_inv]
      exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hε_pos.le)
    calc
      -(p i ^ α * Real.log (p i)) = p i ^ α * (-Real.log (p i)) := by ring
      _ ≤ p i ^ α * (ε⁻¹ * p i ^ (-ε)) :=
        mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hpi_pos.le α)
      _ = ε⁻¹ * (p i ^ α * p i ^ (-ε)) := by ring
      _ = ε⁻¹ * p i ^ (α - ε) := by rw [← Real.rpow_add hpi_pos, sub_eq_add_neg]
  have hneg_nn : ∀ i : ℕ, 0 ≤ -(p i ^ α * Real.log (p i)) := fun i ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hp.nonneg i) α)
      (Real.log_nonpos (hp.nonneg i) (hp.le_one i)))
  have hs_dom : Summable (fun i : ℕ ↦ ε⁻¹ * p i ^ (α - ε)) :=
    (hp.summable_rpow_of_one_lt hα_sub).mul_left ε⁻¹
  have hs_neg : Summable (fun i : ℕ ↦ -(p i ^ α * Real.log (p i))) :=
    Summable.of_nonneg_of_le hneg_nn hbound hs_dom
  simpa using hs_neg.neg

/-- For a non-degenerate distribution $p$, summability of $p_i^\alpha \log p_i$ implies
summability of $p_i^\alpha$. -/
theorem IsNonDegenDiscrete.summable_rpow_of_summable_rpow_mul_log {p : ℕ → ℝ}
    (hp : IsNonDegenDiscrete p) {α : ℝ} (hslog : Summable (fun i ↦ p i ^ α * Real.log (p i))) :
    Summable (fun i ↦ p i ^ α) := by
  let c : ℝ := -Real.log (discreteMode p)
  have hc_pos : 0 < c := hp.neg_log_discreteMode_pos
  have hbound : ∀ i : ℕ, p i ^ α ≤ c⁻¹ * -(p i ^ α * Real.log (p i)) := fun i ↦ by
    have hlog_le : c ≤ -Real.log (p i) :=
      neg_le_neg (Real.log_le_log (hp.pos i) (hp.le_discreteMode i))
    have hmul : p i ^ α * c ≤ -(p i ^ α * Real.log (p i)) := by
      calc
        p i ^ α * c ≤ p i ^ α * (-Real.log (p i)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (hp.nonneg i) α)
        _ = -(p i ^ α * Real.log (p i)) := by ring
    calc
      p i ^ α = c⁻¹ * (p i ^ α * c) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * -(p i ^ α * Real.log (p i)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
  exact Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (hp.nonneg i) α) hbound
    (hslog.neg.mul_left c⁻¹)

/-- When $\sum_i p_i^\alpha$ converges for a non-degenerate distribution $p$, $\psi(\alpha, p) > 0$.
-/
theorem IsNonDegenDiscrete.discretePsi_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) {α : ℝ}
    (hs : Summable (fun i ↦ p i ^ α)) : 0 < discretePsi α p :=
  (Real.rpow_pos_of_pos (hp.pos 0) α).trans_le
    (hs.le_tsum 0 fun i _ ↦ Real.rpow_nonneg (hp.nonneg i) α)

/-- For every non-degenerate discrete distribution $p$, $\psi(1, p) = 1$. -/
theorem IsNonDegenDiscrete.discretePsi_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    discretePsi 1 p = 1 := by
  simp [discretePsi_def, hp.tsum_eq_one]

/-- Strict antotonicity of $\alpha \mapsto \psi(\alpha, p)$ whenever $\alpha < \beta$ and
$\psi(\alpha, p)$ converges. -/
theorem IsNonDegenDiscrete.discretePsi_strictAnti {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hαβ : α < β) (hsα : Summable (fun i ↦ p i ^ α)) :
    discretePsi β p < discretePsi α p := by
  have hsβ : Summable (fun i ↦ p i ^ β) := hp.summable_rpow_of_le hαβ.le hsα
  have hle : ∀ i : ℕ, p i ^ β ≤ p i ^ α := fun i ↦
    Real.rpow_le_rpow_of_exponent_ge (hp.pos i) (hp.le_one i) hαβ.le
  have hlt0 : p 0 ^ β < p 0 ^ α :=
    Real.rpow_lt_rpow_of_exponent_gt (hp.pos 0) (hp.lt_one 0) hαβ
  exact hsβ.tsum_lt_tsum hle hlt0 hsα

/-- Mode upper bound on $\psi(\alpha, p)$ for $\alpha > 1$:
$\psi(\alpha, p) \le \mu(p)^{\alpha - 1}$. -/
theorem IsNonDegenDiscrete.discretePsi_le_discreteMode_rpow {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : discretePsi α p ≤ discreteMode p ^ (α - 1) := by
  have hsα : Summable (fun i ↦ p i ^ α) := hp.summable_rpow_of_one_lt hα
  have hs_rhs : Summable (fun i ↦ p i * discreteMode p ^ (α - 1)) :=
    hp.summable.mul_right (discreteMode p ^ (α - 1))
  have hterm : ∀ i : ℕ, p i ^ α ≤ p i * discreteMode p ^ (α - 1) := fun i ↦ by
    have hsplit : p i ^ α = p i * p i ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add (hp.pos i), Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hp.nonneg i) (hp.le_discreteMode i) (sub_nonneg.mpr hα.le))
      (hp.nonneg i)
  calc
    discretePsi α p = ∑' i : ℕ, p i ^ α := rfl
    _ ≤ ∑' i : ℕ, p i * discreteMode p ^ (α - 1) := hsα.tsum_le_tsum hterm hs_rhs
    _ = (∑' i : ℕ, p i) * discreteMode p ^ (α - 1) := tsum_mul_right
    _ = discreteMode p ^ (α - 1) := by rw [hp.tsum_eq_one, one_mul]

/-- Mode lower bound on $\psi(\alpha, p)$ for $\alpha < 1$ when $\psi(\alpha, p)$ converges:
$\mu(p)^{\alpha - 1} \le \psi(\alpha, p)$. -/
theorem IsNonDegenDiscrete.discreteMode_rpow_le_discretePsi {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα1 : α < 1) (hs : Summable (fun i ↦ p i ^ α)) :
    discreteMode p ^ (α - 1) ≤ discretePsi α p := by
  have hs_lhs : Summable (fun i ↦ p i * discreteMode p ^ (α - 1)) :=
    hp.summable.mul_right (discreteMode p ^ (α - 1))
  have hterm : ∀ i : ℕ, p i * discreteMode p ^ (α - 1) ≤ p i ^ α := fun i ↦ by
    have hsplit : p i ^ α = p i * p i ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add (hp.pos i), Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hp.pos i) (hp.le_discreteMode i) (sub_nonpos.mpr hα1.le))
      (hp.nonneg i)
  calc
    discreteMode p ^ (α - 1) = (∑' i : ℕ, p i) * discreteMode p ^ (α - 1) := by
      rw [hp.tsum_eq_one, one_mul]
    _ = ∑' i : ℕ, p i * discreteMode p ^ (α - 1) := tsum_mul_right.symm
    _ ≤ ∑' i : ℕ, p i ^ α := hs_lhs.tsum_le_tsum hterm hs

/-- Unified mode bound $\psi(\alpha, p)^{1/(1 - \alpha)} \ge \mu(p)^{-1}$ for $\alpha \ne 1$
when $\psi(\alpha, p)$ converges. -/
theorem IsNonDegenDiscrete.discretePsi_rpow_inv_one_sub_ge {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα1 : α ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    (discreteMode p)⁻¹ ≤ discretePsi α p ^ (1 - α)⁻¹ := by
  have hmode_pos : 0 < discreteMode p := hp.discreteMode_pos
  have hpow_eq : (discreteMode p ^ (α - 1)) ^ (1 - α)⁻¹ = (discreteMode p)⁻¹ := by
    rw [← Real.rpow_mul hmode_pos.le,
      show (α - 1) * (1 - α)⁻¹ = -1 by field_simp [sub_ne_zero.mpr hα1.symm]; ring,
      Real.rpow_neg_one]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hsub_pos : 0 < 1 - α := sub_pos.mpr hlt
    have hle := hp.discreteMode_rpow_le_discretePsi hlt hs
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmode_pos.le _) hle
      (inv_nonneg.mpr hsub_pos.le)
    rwa [hpow_eq] at hpow
  · have hsub_neg : 1 - α < 0 := sub_neg.mpr hgt
    have hle := hp.discretePsi_le_discreteMode_rpow hgt
    have hpow := Real.rpow_le_rpow_of_nonpos (hp.discretePsi_pos hs) hle
      (inv_nonpos.mpr hsub_neg.le)
    rwa [hpow_eq] at hpow

end DiscretePsiProperties

/-! ### Bridges to `pmfShannonEntropy` and `pmfRenyiEntropy` -/

section PMFEntropyBridge

/-- Extended Shannon entropy of `hp.toPMF` equals `ENNReal.ofReal (shannonEntropy p)` when the
Shannon series converges. -/
theorem pmfShannonEntropy_toPMF {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    (hs : Summable (fun i ↦ p i * Real.log (p i))) :
    InformationTheory.pmfShannonEntropy hp.toPMF = ENNReal.ofReal (shannonEntropy p) := by
  rw [InformationTheory.pmfShannonEntropy_def, shannonEntropy_def]
  have hneg : Summable (fun i : ℕ ↦ -(p i * Real.log (p i))) := hs.neg
  have hnn : ∀ i : ℕ, 0 ≤ -(p i * Real.log (p i)) := fun i ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp.nonneg i)
      (Real.log_nonpos (hp.nonneg i) (hp.le_one i)))
  calc
    ∑' i : ℕ, ENNReal.ofReal (-(hp.toPMF i).toReal * Real.log (hp.toPMF i).toReal) =
        ∑' i : ℕ, ENNReal.ofReal (-(p i * Real.log (p i))) := by
      refine tsum_congr fun i ↦ ?_
      rw [hp.toReal_toPMF_apply, neg_mul]
    _ = ENNReal.ofReal (∑' i : ℕ, -(p i * Real.log (p i))) :=
      (ENNReal.ofReal_tsum_of_nonneg hnn hneg).symm
    _ = ENNReal.ofReal (-∑' i : ℕ, p i * Real.log (p i)) := by rw [tsum_neg]

/-- Real-valued Shannon entropy `shannonEntropy p` equals `(pmfShannonEntropy hp.toPMF).toReal`
when the Shannon series converges. -/
theorem shannonEntropy_eq_pmfShannonEntropy {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    (hs : Summable (fun i ↦ p i * Real.log (p i))) :
    shannonEntropy p = (InformationTheory.pmfShannonEntropy hp.toPMF).toReal := by
  have hnn : 0 ≤ shannonEntropy p := by
    rw [shannonEntropy_def, ← hs.hasSum.neg.tsum_eq]
    exact tsum_nonneg fun i ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp.nonneg i)
      (Real.log_nonpos (hp.nonneg i) (hp.le_one i)))
  rw [pmfShannonEntropy_toPMF hp hs, ENNReal.toReal_ofReal hnn]

/-- Extended Rényi entropy of `hp.toPMF` equals `ENNReal.ofReal (renyiEntropy α p)` when
`α > 0`, `α ≠ 1`, and $\sum_i p_i^\alpha$ converges. -/
theorem pmfRenyiEntropy_toPMF {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) hp.toPMF =
      ENNReal.ofReal (renyiEntropy α p) := by
  have ha0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have ha1 : ENNReal.ofReal α ≠ 1 := fun h ↦ by
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal hα.le, ENNReal.toReal_one] at this
    exact hα1 this
  have hatop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  rw [InformationTheory.pmfRenyiEntropy_of_ne ha0 ha1 hatop, ENNReal.toReal_ofReal hα.le]
  have htsum_eq : ∑' i : ℕ, hp.toPMF i ^ α = ENNReal.ofReal (discretePsi α p) := by
    calc
      ∑' i : ℕ, hp.toPMF i ^ α = ∑' i : ℕ, ENNReal.ofReal (p i ^ α) := by
        refine tsum_congr fun i ↦ ?_
        rw [hp.toPMF_apply, ENNReal.ofReal_rpow_of_nonneg (hp.nonneg i) hα.le]
      _ = ENNReal.ofReal (discretePsi α p) := by
        rw [discretePsi_def,
          ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (hp.nonneg i) α) hs]
  have hpsi_pos : 0 < discretePsi α p := hp.discretePsi_pos hs
  rw [htsum_eq, ENNReal.log_ofReal_of_pos hpsi_pos, ← EReal.coe_mul, EReal.real_coe_toENNReal,
    renyiEntropy_def]

/-- Real-valued Rényi entropy `renyiEntropy α p` equals
`(pmfRenyiEntropy (ENNReal.ofReal α) hp.toPMF).toReal` when `α > 0`, `α ≠ 1`, and $\sum p_i^\alpha$
converges. -/
theorem renyiEntropy_eq_pmfRenyiEntropy {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    renyiEntropy α p = (InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) hp.toPMF).toReal := by
  have hnn : 0 ≤ renyiEntropy α p := by
    have hmode : 0 < -Real.log (discreteMode p) := hp.neg_log_discreteMode_pos
    have hpsi_pos : 0 < discretePsi α p := hp.discretePsi_pos hs
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hle := hp.discreteMode_rpow_le_discretePsi hlt hs
      have hlog : (α - 1) * Real.log (discreteMode p) ≤ Real.log (discretePsi α p) := by
        rw [← Real.log_rpow hp.discreteMode_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hp.discreteMode_pos _) hle
      have h1a : 0 < 1 - α := sub_pos.mpr hlt
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1a.le)
      have hid : (1 - α)⁻¹ * ((α - 1) * Real.log (discreteMode p)) =
          -Real.log (discreteMode p) := by
        field_simp [h1a.ne']; ring
      rw [hid] at hmul
      exact hmode.le.trans hmul
    · have hle := hp.discretePsi_le_discreteMode_rpow hgt
      have hlog : Real.log (discretePsi α p) ≤ (α - 1) * Real.log (discreteMode p) := by
        rw [← Real.log_rpow hp.discreteMode_pos]
        exact Real.log_le_log hpsi_pos hle
      have h1a : 1 - α < 0 := sub_neg.mpr hgt
      have hmul := mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr h1a.le)
      have hid : (1 - α)⁻¹ * ((α - 1) * Real.log (discreteMode p)) =
          -Real.log (discreteMode p) := by
        field_simp [h1a.ne]; ring
      rw [hid] at hmul
      exact hmode.le.trans hmul
  rw [pmfRenyiEntropy_toPMF hp hα hα1 hs, ENNReal.toReal_ofReal hnn]

/-- Automatic `pmfRenyiEntropy` bridge for $\alpha > 1$ without explicit summability hypothesis. -/
theorem renyiEntropy_eq_pmfRenyiEntropy_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) :
    renyiEntropy α p = (InformationTheory.pmfRenyiEntropy (ENNReal.ofReal α) hp.toPMF).toReal :=
  renyiEntropy_eq_pmfRenyiEntropy hp (zero_lt_one.trans hα) hα.ne'
    (hp.summable_rpow_of_one_lt hα)

end PMFEntropyBridge

/-! ### Specialization identities and counterexample to $H_{GR}(\alpha, 1, p) = H_{GR}(\alpha, p)$
-/

section SpecializationAndCounterexample

/-- For any non-degenerate discrete distribution $p$, $H_{GR}(1, p) = H_{SH}(p)$. -/
theorem genRenyiEntropyOne_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    genRenyiEntropyOne 1 p = shannonEntropy p := by
  rw [genRenyiEntropyOne_def, hp.discretePsi_one, div_one, shannonEntropy_def]
  simp [Real.rpow_one]

/-- For any non-degenerate discrete distribution $p$ and any $\alpha \in \mathbb{R}$ (in
particular $\alpha > 0$, $\alpha \ne 1$), $H_{GR}(\alpha, 1, p) = H_R(\alpha, p)$. -/
theorem genRenyiEntropyTwo_one_right {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (α : ℝ) :
    genRenyiEntropyTwo α 1 p = renyiEntropy α p := by
  rw [genRenyiEntropyTwo_def, hp.discretePsi_one, div_one, renyiEntropy_def]

/-- Geometric probability distribution $p_i = 2^{-(i+1)}$ on $\mathbb{N}$. -/
def geomHalf (i : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (i + 1)

/-- Definitional unfolding of `geomHalf`. -/
lemma geomHalf_def : geomHalf = fun i ↦ (2 : ℝ)⁻¹ ^ (i + 1) := rfl

@[simp, grind =]
lemma geomHalf_apply (i : ℕ) : geomHalf i = (2 : ℝ)⁻¹ ^ (i + 1) := rfl

/-- The geometric distribution `geomHalf` is non-degenerate. -/
theorem isNonDegenDiscrete_geomHalf : IsNonDegenDiscrete geomHalf := by
  refine ⟨fun i ↦ ⟨pow_pos (by norm_num) _, ?_⟩, ?_⟩
  · exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero i)
  · have hgeo : HasSum (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i) (1 - (2 : ℝ)⁻¹)⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul := hgeo.mul_left (2 : ℝ)⁻¹
    rw [show (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 by norm_num] at hmul
    refine hmul.congr_fun fun i ↦ ?_
    rw [geomHalf_apply, pow_succ']

private lemma discretePsi_two_geomHalf : discretePsi 2 geomHalf = (3 : ℝ)⁻¹ := by
  have hgeo : HasSum (fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ i) (1 - (4 : ℝ)⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul := hgeo.mul_left (4 : ℝ)⁻¹
  rw [show (4 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ = (3 : ℝ)⁻¹ by norm_num] at hmul
  have hpsi : HasSum (fun i : ℕ ↦ geomHalf i ^ (2 : ℝ)) (3 : ℝ)⁻¹ := by
    refine hmul.congr_fun fun i ↦ ?_
    rw [geomHalf_apply, Real.rpow_two, ← pow_mul, mul_comm (i + 1) 2, pow_mul,
      show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num, pow_succ']
  exact hpsi.tsum_eq

private lemma tsum_succ_mul_geometric_quarter :
    ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ (i + 1) = (4 / 9 : ℝ) := by
  let f : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ (i + 1)
  have hmul_log : ∀ i : ℕ, geomHalf i ^ (2 : ℝ) * Real.log (geomHalf i) =
      (-Real.log 2) * f i := fun i ↦ by
    have hpow : geomHalf i ^ (2 : ℝ) = (4 : ℝ)⁻¹ ^ (i + 1) := by
      rw [geomHalf_apply, Real.rpow_two, ← pow_mul, mul_comm (i + 1) 2, pow_mul,
        show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
    have hlog : Real.log (geomHalf i) = ((i + 1 : ℕ) : ℝ) * (-Real.log 2) := by
      rw [geomHalf_apply, Real.log_pow, Real.log_inv]
    rw [hpow, hlog]; ring
  have hs_log : Summable (fun i : ℕ ↦ geomHalf i ^ (2 : ℝ) * Real.log (geomHalf i)) :=
    isNonDegenDiscrete_geomHalf.summable_rpow_mul_log_of_one_lt (by norm_num)
  have hlog2_ne : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hs_f : Summable f := by
    have hs_mul : Summable (fun i : ℕ ↦ (-Real.log 2)⁻¹ * ((-Real.log 2) * f i)) :=
      (hs_log.congr fun i ↦ hmul_log i).mul_left (-Real.log 2)⁻¹
    refine hs_mul.congr fun i ↦ ?_
    field_simp [hlog2_ne]
  have hgeo : HasSum (fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ i) (1 - (4 : ℝ)⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeo2 : ∑' i : ℕ, (4 : ℝ)⁻¹ ^ (i + 2) = (1 / 12 : ℝ) := by
    have h := (hgeo.mul_left ((4 : ℝ)⁻¹ * (4 : ℝ)⁻¹)).tsum_eq
    have hval : (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ = (1 / 12 : ℝ) := by norm_num
    rw [hval] at h
    refine (tsum_congr fun i ↦ ?_).trans h
    rw [pow_succ', pow_succ', mul_assoc]
  have hshift : ∑' i : ℕ, f i = f 0 + ∑' i : ℕ, f (i + 1) := hs_f.tsum_eq_zero_add
  have hdecomp : ∑' i : ℕ, f (i + 1) = (4 : ℝ)⁻¹ * (∑' i : ℕ, f i) +
      ∑' i : ℕ, (4 : ℝ)⁻¹ ^ (i + 2) := by
    have hsplit : ∀ i : ℕ, f (i + 1) = (4 : ℝ)⁻¹ * f i + (4 : ℝ)⁻¹ ^ (i + 2) := fun i ↦ by
      dsimp [f]; push_cast; rw [pow_succ' ((4 : ℝ)⁻¹) (i + 1)]; ring
    have hs_geo2 : Summable (fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ (i + 2)) :=
      (hgeo.summable.mul_left ((4 : ℝ)⁻¹ * (4 : ℝ)⁻¹)).congr fun i ↦ by
        rw [pow_succ', pow_succ', mul_assoc]
    rw [tsum_congr hsplit, (hs_f.mul_left (4 : ℝ)⁻¹).tsum_add hs_geo2, tsum_mul_left]
  have hf0 : f 0 = (4 : ℝ)⁻¹ := by dsimp [f]; norm_num
  rw [hdecomp, hf0, hgeo2] at hshift
  change ∑' i : ℕ, f i = (4 / 9 : ℝ)
  linarith

/-- For the geometric distribution `geomHalf`, $H_{GR}(2, 1, p) = \log 3$. -/
theorem genRenyiEntropyTwo_two_one_geomHalf :
    genRenyiEntropyTwo 2 1 geomHalf = Real.log 3 := by
  rw [genRenyiEntropyTwo_def, isNonDegenDiscrete_geomHalf.discretePsi_one, div_one,
    discretePsi_two_geomHalf, Real.log_inv]
  norm_num

/-- For the geometric distribution `geomHalf`, $H_{GR}(2, p) = \frac{4}{3} \log 2$. -/
theorem genRenyiEntropyOne_two_geomHalf :
    genRenyiEntropyOne 2 geomHalf = (4 / 3 : ℝ) * Real.log 2 := by
  rw [genRenyiEntropyOne_def, discretePsi_two_geomHalf]
  have hnum : (∑' i : ℕ, geomHalf i ^ (2 : ℝ) * Real.log (geomHalf i)) =
      (-Real.log 2) * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ (i + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have hpow : geomHalf i ^ (2 : ℝ) = (4 : ℝ)⁻¹ ^ (i + 1) := by
      rw [geomHalf_apply, Real.rpow_two, ← pow_mul, mul_comm (i + 1) 2, pow_mul,
        show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
    have hlog : Real.log (geomHalf i) = ((i + 1 : ℕ) : ℝ) * (-Real.log 2) := by
      rw [geomHalf_apply, Real.log_pow, Real.log_inv]
    rw [hpow, hlog]; ring
  rw [hnum, tsum_succ_mul_geometric_quarter]
  ring

/-- On `geomHalf`, $H_{GR}(2, p) < H_{GR}(2, 1, p)$. -/
theorem genRenyiEntropyOne_two_geomHalf_lt_genRenyiEntropyTwo_two_one :
    genRenyiEntropyOne 2 geomHalf < genRenyiEntropyTwo 2 1 geomHalf := by
  rw [genRenyiEntropyOne_two_geomHalf, genRenyiEntropyTwo_two_one_geomHalf]
  have hlog : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Counterexample refuting the claim $H_{GR}(\alpha, 1, p) = H_{GR}(\alpha, p)$ for admissible
parameters $\alpha > 0, \alpha \ne 1$ and convergent discrete distributions $p$. -/
theorem disprove_genRenyiTwo_one_eq :
    ∃ (p : ℕ → ℝ) (α : ℝ),
      IsNonDegenDiscrete p ∧ 0 < α ∧ α ≠ 1 ∧
        Summable (fun i ↦ p i ^ α) ∧
        Summable (fun i ↦ p i ^ α * Real.log (p i)) ∧
        genRenyiEntropyTwo α 1 p ≠ genRenyiEntropyOne α p :=
  ⟨geomHalf, 2, isNonDegenDiscrete_geomHalf, by norm_num, by norm_num,
    isNonDegenDiscrete_geomHalf.summable_rpow_of_one_lt one_lt_two,
    isNonDegenDiscrete_geomHalf.summable_rpow_mul_log_of_one_lt one_lt_two,
    genRenyiEntropyOne_two_geomHalf_lt_genRenyiEntropyTwo_two_one.ne'⟩

end SpecializationAndCounterexample

/-! ### Strict positivity and mode lower bounds -/

section Positivity

/-- Shannon entropy satisfies $H_{SH}(p) \ge -\log \mu(p)$ when $\sum_i p_i \log p_i$ converges.
-/
theorem neg_log_discreteMode_le_shannonEntropy {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    (hs : Summable (fun i ↦ p i * Real.log (p i))) :
    -Real.log (discreteMode p) ≤ shannonEntropy p := by
  have hs_lhs : Summable (fun i : ℕ ↦ p i * (-Real.log (discreteMode p))) :=
    hp.summable.mul_right (-Real.log (discreteMode p))
  have hterm : ∀ i : ℕ, p i * (-Real.log (discreteMode p)) ≤ -(p i * Real.log (p i)) := fun i ↦ by
    have hlog : -Real.log (discreteMode p) ≤ -Real.log (p i) :=
      neg_le_neg (Real.log_le_log (hp.pos i) (hp.le_discreteMode i))
    calc
      p i * (-Real.log (discreteMode p)) ≤ p i * (-Real.log (p i)) :=
        mul_le_mul_of_nonneg_left hlog (hp.nonneg i)
      _ = -(p i * Real.log (p i)) := by ring
  calc
    -Real.log (discreteMode p) = (∑' i : ℕ, p i) * (-Real.log (discreteMode p)) := by
      rw [hp.tsum_eq_one, one_mul]
    _ = ∑' i : ℕ, p i * (-Real.log (discreteMode p)) := tsum_mul_right.symm
    _ ≤ ∑' i : ℕ, -(p i * Real.log (p i)) := hs_lhs.tsum_le_tsum hterm hs.neg
    _ = shannonEntropy p := by rw [shannonEntropy_def, tsum_neg]

/-- Shannon entropy is strictly positive when $\sum_i p_i \log p_i$ converges. -/
theorem shannonEntropy_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    (hs : Summable (fun i ↦ p i * Real.log (p i))) : 0 < shannonEntropy p :=
  hp.neg_log_discreteMode_pos.trans_le (neg_log_discreteMode_le_shannonEntropy hp hs)

/-- Unconditional `ℝ≥0∞` mode lower bound on `pmfShannonEntropy hp.toPMF` with no summability
assumption. -/
theorem neg_log_discreteMode_le_pmfShannonEntropy {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    ENNReal.ofReal (-Real.log (discreteMode p)) ≤
      InformationTheory.pmfShannonEntropy hp.toPMF := by
  rw [InformationTheory.pmfShannonEntropy_def]
  have hterm : ∀ i : ℕ, hp.toPMF i * ENNReal.ofReal (-Real.log (discreteMode p)) ≤
      ENNReal.ofReal (-(hp.toPMF i).toReal * Real.log (hp.toPMF i).toReal) := fun i ↦ by
    rw [hp.toReal_toPMF_apply, hp.toPMF_apply, ← ENNReal.ofReal_mul (hp.nonneg i)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : -Real.log (discreteMode p) ≤ -Real.log (p i) :=
      neg_le_neg (Real.log_le_log (hp.pos i) (hp.le_discreteMode i))
    calc
      p i * (-Real.log (discreteMode p)) ≤ p i * (-Real.log (p i)) :=
        mul_le_mul_of_nonneg_left hlog (hp.nonneg i)
      _ = -p i * Real.log (p i) := by ring
  calc
    ENNReal.ofReal (-Real.log (discreteMode p)) =
        (∑' i : ℕ, hp.toPMF i) * ENNReal.ofReal (-Real.log (discreteMode p)) := by
      rw [hp.toPMF.tsum_coe, one_mul]
    _ = ∑' i : ℕ, hp.toPMF i * ENNReal.ofReal (-Real.log (discreteMode p)) :=
      ENNReal.tsum_mul_right.symm
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (-(hp.toPMF i).toReal * Real.log (hp.toPMF i).toReal) :=
      tsum_le_tsum hterm

/-- Unconditional strict positivity of `pmfShannonEntropy hp.toPMF` in `ℝ≥0∞`. -/
theorem pmfShannonEntropy_toPMF_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) :
    0 < InformationTheory.pmfShannonEntropy hp.toPMF :=
  (ENNReal.ofReal_pos.mpr hp.neg_log_discreteMode_pos).trans_le
    (neg_log_discreteMode_le_pmfShannonEntropy hp)

/-- Rényi entropy satisfies $H_R(\alpha, p) \ge -\log \mu(p)$ for $\alpha \ne 1$ when
$\psi(\alpha, p)$ converges (in particular for $\alpha > 0$, $\alpha \ne 1$). -/
theorem neg_log_discreteMode_le_renyiEntropy {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα1 : α ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    -Real.log (discreteMode p) ≤ renyiEntropy α p := by
  have hpsi_pos : 0 < discretePsi α p := hp.discretePsi_pos hs
  rw [renyiEntropy_def]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hle := hp.discreteMode_rpow_le_discretePsi hlt hs
    have hlog : (α - 1) * Real.log (discreteMode p) ≤ Real.log (discretePsi α p) := by
      rw [← Real.log_rpow hp.discreteMode_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hp.discreteMode_pos _) hle
    have h1a : 0 < 1 - α := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1a.le)
    rwa [show (1 - α)⁻¹ * ((α - 1) * Real.log (discreteMode p)) = -Real.log (discreteMode p) by
      field_simp [h1a.ne']; ring] at hmul
  · have hle := hp.discretePsi_le_discreteMode_rpow hgt
    have hlog : Real.log (discretePsi α p) ≤ (α - 1) * Real.log (discreteMode p) := by
      rw [← Real.log_rpow hp.discreteMode_pos]
      exact Real.log_le_log hpsi_pos hle
    have h1a : 1 - α < 0 := sub_neg.mpr hgt
    have hmul := mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr h1a.le)
    rwa [show (1 - α)⁻¹ * ((α - 1) * Real.log (discreteMode p)) = -Real.log (discreteMode p) by
      field_simp [h1a.ne]; ring] at hmul

/-- Rényi entropy is strictly positive for $\alpha \ne 1$ when $\psi(\alpha, p)$ converges. -/
theorem renyiEntropy_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα1 : α ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    0 < renyiEntropy α p :=
  hp.neg_log_discreteMode_pos.trans_le (neg_log_discreteMode_le_renyiEntropy hp hα1 hs)

/-- Automatic mode lower bound on `renyiEntropy` for $\alpha > 1$ without summability
hypothesis. -/
theorem neg_log_discreteMode_le_renyiEntropy_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : -Real.log (discreteMode p) ≤ renyiEntropy α p :=
  neg_log_discreteMode_le_renyiEntropy hp hα.ne' (hp.summable_rpow_of_one_lt hα)

/-- Automatic strict positivity of `renyiEntropy` for $\alpha > 1$ without summability
hypothesis. -/
theorem renyiEntropy_pos_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : 0 < renyiEntropy α p :=
  hp.neg_log_discreteMode_pos.trans_le (neg_log_discreteMode_le_renyiEntropy_of_one_lt hp hα)

/-- Unconditional `ℝ≥0∞` mode lower bound on `pmfRenyiEntropy α hp.toPMF` for all
$\alpha \in [0, \infty]$ with no summability assumption. -/
theorem neg_log_discreteMode_le_pmfRenyiEntropy {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    (α : ℝ≥0∞) :
    ENNReal.ofReal (-Real.log (discreteMode p)) ≤
      InformationTheory.pmfRenyiEntropy α hp.toPMF := by
  have hiSup : (⨆ i : ℕ, hp.toPMF i) = ENNReal.ofReal (discreteMode p) := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup_of_le (hp.exists_eq_discreteMode.choose) ?_)
    · rw [hp.toPMF_apply]
      exact ENNReal.ofReal_le_ofReal (hp.le_discreteMode i)
    · rw [hp.toPMF_apply, hp.exists_eq_discreteMode.choose_spec]
  have hmin : InformationTheory.pmfMinEntropy hp.toPMF =
      ENNReal.ofReal (-Real.log (discreteMode p)) := by
    have hpos : ENNReal.ofReal (discreteMode p) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hp.discreteMode_pos).ne'
    rw [InformationTheory.pmfMinEntropy_def, hiSup,
      ENNReal.log_pos_real hpos ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.discreteMode_pos.le, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  calc
    ENNReal.ofReal (-Real.log (discreteMode p)) = InformationTheory.pmfMinEntropy hp.toPMF :=
      hmin.symm
    _ = InformationTheory.pmfRenyiEntropy ⊤ hp.toPMF :=
      (InformationTheory.pmfRenyiEntropy_top hp.toPMF).symm
    _ ≤ InformationTheory.pmfRenyiEntropy α hp.toPMF :=
      InformationTheory.pmfRenyiEntropy_anti hp.toPMF le_top

/-- Unconditional strict positivity of `pmfRenyiEntropy α hp.toPMF` in `ℝ≥0∞` for all
$\alpha \in [0, \infty]$. -/
theorem pmfRenyiEntropy_toPMF_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p) (α : ℝ≥0∞) :
    0 < InformationTheory.pmfRenyiEntropy α hp.toPMF :=
  (ENNReal.ofReal_pos.mpr hp.neg_log_discreteMode_pos).trans_le
    (neg_log_discreteMode_le_pmfRenyiEntropy hp α)

/-- Generalized Rényi entropy $H_{GR}(\alpha, p)$ satisfies $H_{GR}(\alpha, p) \ge -\log \mu(p)$
whenever $\sum_i p_i^\alpha \log p_i$ converges (in particular for $\alpha > 0$). -/
theorem neg_log_discreteMode_le_genRenyiEntropyOne {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    (α : ℝ) (hslog : Summable (fun i ↦ p i ^ α * Real.log (p i))) :
    -Real.log (discreteMode p) ≤ genRenyiEntropyOne α p := by
  have hs := hp.summable_rpow_of_summable_rpow_mul_log hslog
  have hpsi_pos : 0 < discretePsi α p := hp.discretePsi_pos hs
  have hterm : ∀ i : ℕ, p i ^ α * (-Real.log (discreteMode p)) ≤
      -(p i ^ α * Real.log (p i)) := fun i ↦ by
    have hlog : -Real.log (discreteMode p) ≤ -Real.log (p i) :=
      neg_le_neg (Real.log_le_log (hp.pos i) (hp.le_discreteMode i))
    calc
      p i ^ α * (-Real.log (discreteMode p)) ≤ p i ^ α * (-Real.log (p i)) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (hp.nonneg i) α)
      _ = -(p i ^ α * Real.log (p i)) := by ring
  have hsum : discretePsi α p * (-Real.log (discreteMode p)) ≤
      -∑' i : ℕ, p i ^ α * Real.log (p i) := by
    calc
      discretePsi α p * (-Real.log (discreteMode p)) =
          ∑' i : ℕ, p i ^ α * (-Real.log (discreteMode p)) := tsum_mul_right.symm
      _ ≤ ∑' i : ℕ, -(p i ^ α * Real.log (p i)) :=
        (hs.mul_right _).tsum_le_tsum hterm hslog.neg
      _ = -∑' i : ℕ, p i ^ α * Real.log (p i) := tsum_neg
  rw [genRenyiEntropyOne_def]
  exact (le_div_iff₀ hpsi_pos).mpr (by linarith)

/-- Strict positivity of $H_{GR}(\alpha, p)$ whenever $\sum_i p_i^\alpha \log p_i$ converges. -/
theorem genRenyiEntropyOne_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    (α : ℝ) (hslog : Summable (fun i ↦ p i ^ α * Real.log (p i))) :
    0 < genRenyiEntropyOne α p :=
  hp.neg_log_discreteMode_pos.trans_le (neg_log_discreteMode_le_genRenyiEntropyOne hp α hslog)

/-- Automatic mode lower bound on `genRenyiEntropyOne` for $\alpha > 1$ without explicit
summability hypothesis. -/
theorem neg_log_discreteMode_le_genRenyiEntropyOne_of_one_lt {p : ℕ → ℝ}
    (hp : IsNonDegenDiscrete p) {α : ℝ} (hα : 1 < α) :
    -Real.log (discreteMode p) ≤ genRenyiEntropyOne α p :=
  neg_log_discreteMode_le_genRenyiEntropyOne hp α (hp.summable_rpow_mul_log_of_one_lt hα)

/-- Automatic strict positivity of `genRenyiEntropyOne` for $\alpha > 1$ without explicit
summability hypothesis. -/
theorem genRenyiEntropyOne_pos_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : 0 < genRenyiEntropyOne α p :=
  hp.neg_log_discreteMode_pos.trans_le
    (neg_log_discreteMode_le_genRenyiEntropyOne_of_one_lt hp hα)

/-- Two-parameter generalized Rényi entropy $H_{GR}(\alpha, \beta, p)$ satisfies
$H_{GR}(\alpha, \beta, p) \ge -\log \mu(p)$ for $\alpha \ne \beta$ whenever $\psi(\alpha, p)$
and $\psi(\beta, p)$ converge (in particular for $\alpha, \beta > 0$, $\alpha \ne \beta$). -/
theorem neg_log_discreteMode_le_genRenyiEntropyTwo {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hne : α ≠ β)
    (hsα : Summable (fun i ↦ p i ^ α)) (hsβ : Summable (fun i ↦ p i ^ β)) :
    -Real.log (discreteMode p) ≤ genRenyiEntropyTwo α β p := by
  have hpsi_α : 0 < discretePsi α p := hp.discretePsi_pos hsα
  have hpsi_β : 0 < discretePsi β p := hp.discretePsi_pos hsβ
  have hmode_pos : 0 < discreteMode p := hp.discreteMode_pos
  have hsplit : ∀ i : ℕ, p i ^ α = p i ^ β * p i ^ (α - β) := fun i ↦ by
    rw [← Real.rpow_add (hp.pos i), add_sub_cancel]
  rw [genRenyiEntropyTwo_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hterm : ∀ i : ℕ, p i ^ β * discreteMode p ^ (α - β) ≤ p i ^ α := fun i ↦ by
      rw [hsplit i]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hp.pos i) (hp.le_discreteMode i) (sub_nonpos.mpr hlt.le))
        (Real.rpow_nonneg (hp.nonneg i) β)
    have hpsi_le : discretePsi β p * discreteMode p ^ (α - β) ≤ discretePsi α p := by
      calc
        discretePsi β p * discreteMode p ^ (α - β) =
            ∑' i : ℕ, p i ^ β * discreteMode p ^ (α - β) := tsum_mul_right.symm
        _ ≤ ∑' i : ℕ, p i ^ α := (hsβ.mul_right _).tsum_le_tsum hterm hsα
    have hdiv : discreteMode p ^ (α - β) ≤ discretePsi α p / discretePsi β p :=
      (le_div_iff₀ hpsi_β).mpr (by linarith)
    have hlog : (α - β) * Real.log (discreteMode p) ≤
        Real.log (discretePsi α p / discretePsi β p) := by
      rw [← Real.log_rpow hmode_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hmode_pos _) hdiv
    have hba : 0 < β - α := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hba.le)
    rwa [show (β - α)⁻¹ * ((α - β) * Real.log (discreteMode p)) = -Real.log (discreteMode p) by
      field_simp [hba.ne']; ring] at hmul
  · have hterm : ∀ i : ℕ, p i ^ α ≤ p i ^ β * discreteMode p ^ (α - β) := fun i ↦ by
      rw [hsplit i]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hp.nonneg i) (hp.le_discreteMode i) (sub_nonneg.mpr hgt.le))
        (Real.rpow_nonneg (hp.nonneg i) β)
    have hpsi_le : discretePsi α p ≤ discretePsi β p * discreteMode p ^ (α - β) := by
      calc
        discretePsi α p = ∑' i : ℕ, p i ^ α := rfl
        _ ≤ ∑' i : ℕ, p i ^ β * discreteMode p ^ (α - β) :=
          hsα.tsum_le_tsum hterm (hsβ.mul_right _)
        _ = discretePsi β p * discreteMode p ^ (α - β) := tsum_mul_right
    have hdiv : discretePsi α p / discretePsi β p ≤ discreteMode p ^ (α - β) :=
      (div_le_iff₀ hpsi_β).mpr (by linarith)
    have hlog : Real.log (discretePsi α p / discretePsi β p) ≤
        (α - β) * Real.log (discreteMode p) := by
      rw [← Real.log_rpow hmode_pos]
      exact Real.log_le_log (div_pos hpsi_α hpsi_β) hdiv
    have hba : β - α < 0 := sub_neg.mpr hgt
    have hmul := mul_le_mul_of_nonpos_left hlog (inv_nonpos.mpr hba.le)
    rwa [show (β - α)⁻¹ * ((α - β) * Real.log (discreteMode p)) = -Real.log (discreteMode p) by
      field_simp [hba.ne]; ring] at hmul

/-- Strict positivity of $H_{GR}(\alpha, \beta, p)$ for $\alpha \ne \beta$ when $\psi(\alpha, p)$
and $\psi(\beta, p)$ converge. -/
theorem genRenyiEntropyTwo_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hne : α ≠ β)
    (hsα : Summable (fun i ↦ p i ^ α)) (hsβ : Summable (fun i ↦ p i ^ β)) :
    0 < genRenyiEntropyTwo α β p :=
  hp.neg_log_discreteMode_pos.trans_le
    (neg_log_discreteMode_le_genRenyiEntropyTwo hp hne hsα hsβ)

/-- Automatic mode lower bound on `genRenyiEntropyTwo` when $\alpha, \beta > 1$ without explicit
summability hypotheses. -/
theorem neg_log_discreteMode_le_genRenyiEntropyTwo_of_one_lt {p : ℕ → ℝ}
    (hp : IsNonDegenDiscrete p) {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (hne : α ≠ β) :
    -Real.log (discreteMode p) ≤ genRenyiEntropyTwo α β p :=
  neg_log_discreteMode_le_genRenyiEntropyTwo hp hne
    (hp.summable_rpow_of_one_lt hα) (hp.summable_rpow_of_one_lt hβ)

/-- Automatic strict positivity of `genRenyiEntropyTwo` when $\alpha, \beta > 1$. -/
theorem genRenyiEntropyTwo_pos_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (hne : α ≠ β) : 0 < genRenyiEntropyTwo α β p :=
  hp.neg_log_discreteMode_pos.trans_le
    (neg_log_discreteMode_le_genRenyiEntropyTwo_of_one_lt hp hα hβ hne)

/-- Strict positivity of the Tsallis/Sharma--Mittal mode lower bound
$\frac{1}{1 - \gamma}(\mu(p)^{\gamma - 1} - 1) > 0$ for any $\gamma \ne 1$. -/
theorem inv_one_sub_mul_mode_rpow_sub_one_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {γ : ℝ} (hγ1 : γ ≠ 1) : 0 < (1 - γ)⁻¹ * (discreteMode p ^ (γ - 1) - 1) := by
  have hmode_pos : 0 < discreteMode p := hp.discreteMode_pos
  have hmode_lt : discreteMode p < 1 := hp.discreteMode_lt_one
  rcases lt_or_gt_of_ne hγ1 with hlt | hgt
  · have hpow : 1 < discreteMode p ^ (γ - 1) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hmode_pos hmode_lt (sub_neg.mpr hlt)
    exact mul_pos (inv_pos.mpr (sub_pos.mpr hlt)) (sub_pos.mpr hpow)
  · have hpow : discreteMode p ^ (γ - 1) < 1 :=
      Real.rpow_lt_one hmode_pos.le hmode_lt (sub_pos.mpr hgt)
    exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr (sub_neg.mpr hgt)) (sub_neg.mpr hpow)

/-- Tsallis entropy satisfies $H_T(\alpha, p) \ge \frac{1}{1 - \alpha}(\mu(p)^{\alpha - 1} - 1)$
for $\alpha \ne 1$ when $\psi(\alpha, p)$ converges (in particular for $\alpha > 0$,
$\alpha \ne 1$). -/
theorem tsallisEntropy_ge_discreteMode_bound {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα1 : α ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    (1 - α)⁻¹ * (discreteMode p ^ (α - 1) - 1) ≤ tsallisEntropy α p := by
  rw [tsallisEntropy_def]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hle := hp.discreteMode_rpow_le_discretePsi hlt hs
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle 1)
      (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
  · have hle := hp.discretePsi_le_discreteMode_rpow hgt
    exact mul_le_mul_of_nonpos_left (sub_le_sub_right hle 1)
      (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))

/-- Strict positivity of Tsallis entropy for $\alpha \ne 1$ when $\psi(\alpha, p)$ converges. -/
theorem tsallisEntropy_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα1 : α ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    0 < tsallisEntropy α p :=
  (inv_one_sub_mul_mode_rpow_sub_one_pos hp hα1).trans_le
    (tsallisEntropy_ge_discreteMode_bound hp hα1 hs)

/-- Automatic mode lower bound on `tsallisEntropy` for $\alpha > 1$ without explicit summability
hypothesis. -/
theorem tsallisEntropy_ge_discreteMode_bound_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) :
    (1 - α)⁻¹ * (discreteMode p ^ (α - 1) - 1) ≤ tsallisEntropy α p :=
  tsallisEntropy_ge_discreteMode_bound hp hα.ne' (hp.summable_rpow_of_one_lt hα)

/-- Automatic strict positivity of `tsallisEntropy` for $\alpha > 1$ without explicit summability
hypothesis. -/
theorem tsallisEntropy_pos_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : 0 < tsallisEntropy α p :=
  (inv_one_sub_mul_mode_rpow_sub_one_pos hp hα.ne').trans_le
    (tsallisEntropy_ge_discreteMode_bound_of_one_lt hp hα)

/-- Sharma--Mittal entropy satisfies
$H_{SM}(\alpha, \beta, p) \ge \frac{1}{1 - \beta}(\mu(p)^{\beta - 1} - 1)$ for $\alpha \ne 1$,
$\beta \ne 1$ when $\psi(\alpha, p)$ converges (in particular for $\alpha, \beta > 0$). -/
theorem sharmaMittalEntropy_ge_discreteMode_bound {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    (1 - β)⁻¹ * (discreteMode p ^ (β - 1) - 1) ≤ sharmaMittalEntropy α β p := by
  have hge := hp.discretePsi_rpow_inv_one_sub_ge hα1 hs
  have hmode_pos : 0 < discreteMode p := hp.discreteMode_pos
  have hinv_pos : 0 < (discreteMode p)⁻¹ := inv_pos.mpr hmode_pos
  have hpsi_pos : 0 < discretePsi α p := hp.discretePsi_pos hs
  have hlhs_eq : (discreteMode p)⁻¹ ^ (1 - β) = discreteMode p ^ (β - 1) := by
    rw [Real.inv_rpow hmode_pos.le, ← Real.rpow_neg hmode_pos.le, neg_sub]
  have hrhs_eq : (discretePsi α p ^ (1 - α)⁻¹) ^ (1 - β) =
      discretePsi α p ^ ((1 - β) / (1 - α)) := by
    rw [← Real.rpow_mul hpsi_pos.le, div_eq_mul_inv, mul_comm (1 - β) (1 - α)⁻¹]
  rw [sharmaMittalEntropy_def]
  rcases lt_or_gt_of_ne hβ1 with hlt | hgt
  · have hpow : discreteMode p ^ (β - 1) ≤ discretePsi α p ^ ((1 - β) / (1 - α)) := by
      rw [← hlhs_eq, ← hrhs_eq]
      exact Real.rpow_le_rpow hinv_pos.le hge (sub_nonneg.mpr hlt.le)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1)
      (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
  · have hpow : discretePsi α p ^ ((1 - β) / (1 - α)) ≤ discreteMode p ^ (β - 1) := by
      rw [← hlhs_eq, ← hrhs_eq]
      exact Real.rpow_le_rpow_of_nonpos hinv_pos hge (sub_nonpos.mpr hgt.le)
    exact mul_le_mul_of_nonpos_left (sub_le_sub_right hpow 1)
      (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))

/-- Strict positivity of Sharma--Mittal entropy for $\alpha \ne 1$, $\beta \ne 1$ when
$\psi(\alpha, p)$ converges. -/
theorem sharmaMittalEntropy_pos {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hα1 : α ≠ 1) (hβ1 : β ≠ 1) (hs : Summable (fun i ↦ p i ^ α)) :
    0 < sharmaMittalEntropy α β p :=
  (inv_one_sub_mul_mode_rpow_sub_one_pos hp hβ1).trans_le
    (sharmaMittalEntropy_ge_discreteMode_bound hp hα1 hβ1 hs)

/-- Automatic mode lower bound on `sharmaMittalEntropy` for $\alpha > 1$, $\beta \ne 1$ without
explicit summability hypothesis. -/
theorem sharmaMittalEntropy_ge_discreteMode_bound_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hα : 1 < α) (hβ1 : β ≠ 1) :
    (1 - β)⁻¹ * (discreteMode p ^ (β - 1) - 1) ≤ sharmaMittalEntropy α β p :=
  sharmaMittalEntropy_ge_discreteMode_bound hp hα.ne' hβ1 (hp.summable_rpow_of_one_lt hα)

/-- Automatic strict positivity of `sharmaMittalEntropy` for $\alpha > 1$, $\beta \ne 1$ without
explicit summability hypothesis. -/
theorem sharmaMittalEntropy_pos_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hα : 1 < α) (hβ1 : β ≠ 1) : 0 < sharmaMittalEntropy α β p :=
  (inv_one_sub_mul_mode_rpow_sub_one_pos hp hβ1).trans_le
    (sharmaMittalEntropy_ge_discreteMode_bound_of_one_lt hp hα hβ1)

end Positivity

/-! ### Parameter upper bounds for Tsallis and Sharma--Mittal entropies -/

section UpperBounds

/-- For $\alpha > 1$, $H_T(\alpha, p) < \frac{1}{\alpha - 1}$ unconditionally for every
non-degenerate discrete distribution $p$. -/
theorem tsallisEntropy_lt_inv_sub_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α : ℝ} (hα : 1 < α) : tsallisEntropy α p < (α - 1)⁻¹ := by
  have hsα : Summable (fun i ↦ p i ^ α) := hp.summable_rpow_of_one_lt hα
  have hpsi_pos : 0 < discretePsi α p := hp.discretePsi_pos hsα
  have hsub : 0 < α - 1 := sub_pos.mpr hα
  have hid : tsallisEntropy α p = (α - 1)⁻¹ * (1 - discretePsi α p) := by
    rw [tsallisEntropy_def, show 1 - α = -(α - 1) by ring, inv_neg, neg_mul, ← mul_neg, neg_sub]
  rw [hid]
  exact mul_lt_of_lt_one_right (inv_pos.mpr hsub) (by linarith)

/-- For $\beta > 1$ and $\alpha \in \mathbb{R}$ such that $\psi(\alpha, p)$ converges (in
particular $\alpha > 0$, $\alpha \ne 1$), $H_{SM}(\alpha, \beta, p) < \frac{1}{\beta - 1}$. -/
theorem sharmaMittalEntropy_lt_inv_sub_one {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hβ : 1 < β) (hs : Summable (fun i ↦ p i ^ α)) :
    sharmaMittalEntropy α β p < (β - 1)⁻¹ := by
  have hpsi_pos : 0 < discretePsi α p := hp.discretePsi_pos hs
  have hpow_pos : 0 < discretePsi α p ^ ((1 - β) / (1 - α)) :=
    Real.rpow_pos_of_pos hpsi_pos _
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  have hid : sharmaMittalEntropy α β p =
      (β - 1)⁻¹ * (1 - discretePsi α p ^ ((1 - β) / (1 - α))) := by
    rw [sharmaMittalEntropy_def, show 1 - β = -(β - 1) by ring, inv_neg, neg_mul,
      ← mul_neg, neg_sub]
  rw [hid]
  exact mul_lt_of_lt_one_right (inv_pos.mpr hsub) (by linarith)

/-- Automatic upper bound $H_{SM}(\alpha, \beta, p) < \frac{1}{\beta - 1}$ for $\alpha > 1$ and
$\beta > 1$ without explicit summability hypothesis. -/
theorem sharmaMittalEntropy_lt_inv_sub_one_of_one_lt {p : ℕ → ℝ} (hp : IsNonDegenDiscrete p)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) : sharmaMittalEntropy α β p < (β - 1)⁻¹ :=
  sharmaMittalEntropy_lt_inv_sub_one hp hβ (hp.summable_rpow_of_one_lt hα)

end UpperBounds

end Papers.arxiv_2411_16913

end
