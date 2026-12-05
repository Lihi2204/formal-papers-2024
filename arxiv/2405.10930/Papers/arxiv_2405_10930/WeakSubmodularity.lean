module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Submodular Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2405.10930 (v1), https://arxiv.org/abs/2405.10930. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10930.ObservationModel
public import PaperLib.Optimization.SubmodularityRatio.Closure
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Misclassification-Penalty Information Selection and Weak Submodularity

Formalizes the misclassification-penalty information selection problems (MCIS and MPIS), the
set-cover reformulation, and the weak-submodularity ratio bounds of Bhargav, Ghasemi, and
Sundaram, *"Submodular Information Selection for Hypothesis Testing with Misclassification
Penalties"* (`arXiv:2405.10930v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_10930.IsPenaltyMatrix`,
  `Papers.arxiv_2405_10930.HasDistinctRowPenalties`: row-stochastic zero-diagonal penalty
  matrices $\Xi$ and Assumption 2 (distinct row entries).
* `Papers.arxiv_2405_10930.maxMisclassPenalty`,
  `Papers.arxiv_2405_10930.maxPenaltyUtility`: worst-case misclassification penalty over
  $F_{\theta_p}(\mathcal{I})$ and complementary utility $f_{\theta_p}(\mathcal{I})$.
* `Papers.arxiv_2405_10930.sourceCost`, `Papers.arxiv_2405_10930.IsMCISFeasible`,
  `Papers.arxiv_2405_10930.IsMCISOptimal`,
  `Papers.arxiv_2405_10930.exists_mcisOptimal_of_feasible`,
  `Papers.arxiv_2405_10930.mcisTruncatedUtility`, `Papers.arxiv_2405_10930.mcisCoverObj`,
  `Papers.arxiv_2405_10930.isMCISFeasible_iff_mcisCoverObj_eq`: MCIS (Problem 1), truncated
  cover objective $z(\mathcal{I})$, and Lemma 2.
* `Papers.arxiv_2405_10930.mpisPenaltySum`, `Papers.arxiv_2405_10930.mpisUtility`,
  `Papers.arxiv_2405_10930.IsMPISFeasible`, `Papers.arxiv_2405_10930.IsMPISOptimal`,
  `Papers.arxiv_2405_10930.isMPISOptimal_iff_max_mpisUtility`,
  `Papers.arxiv_2405_10930.exists_mpisOptimal_of_nonneg_budget`: MPIS (Problem 2) and its
  utility-maximization equivalence.
* `Papers.arxiv_2405_10930.offDiagPairs`, `Papers.arxiv_2405_10930.penaltyFloor`,
  `Papers.arxiv_2405_10930.penaltyCeil`, `Papers.arxiv_2405_10930.penaltyRatio`,
  `Papers.arxiv_2405_10930.hasSubmodularityRatio_maxPenaltyUtility`,
  `Papers.arxiv_2405_10930.le_submodularityRatio_maxPenaltyUtility`,
  `Papers.arxiv_2405_10930.hasSubmodularityRatio_mcisCoverObj`,
  `hasSubmodularityRatio_mpisUtility`: repaired Lemma 1, subsingleton submodularity, and closure
  to $z$ and $\Lambda$.
* `Papers.arxiv_2405_10930.unrestricted_penalty_floor_eq_zero`,
  `Papers.arxiv_2405_10930.exists_isPenaltyMatrix_penaltyRatio_eq_one`,
  `Papers.arxiv_2405_10930.exists_mcis_mpis_weakSubmodular_witness`: sharpness and counterexample
  witnesses for penalty-gap definitions and joint feasibility.

## Source correspondence

* `main.tex`:
  - Penalty matrix (`main.tex:131`), Problem 1 / MCIS (`\label{prob:dsrc}`, `main.tex:193-203`).
  - $f_{\theta_p}$ (`main.tex:235`), Assumption 2 (`main.tex:239`), Lemma 1
    (`\label{lma:submod}`, `main.tex:240-246, 545-610`).
  - $f'_{\theta_p}$, $z$ (`\label{eq:zofn}`, `main.tex:272-279`), Lemma 2 (`\label{lma2}`,
    `main.tex:281-287, 611-617`).
  - Problem 2 / MPIS (`\label{prob:mpis}`, `main.tex:335-362`) and $\Lambda(\mathcal{I})$.

## Formalization Notes

* In `\label{eq:xifloor}` / `\label{eq:xifloor_1}` (`main.tex:243, 549`), the inner minimum for
  $\underline{\xi}$ omits $\theta_i \neq \theta_j$ (which evaluates to `0` on the diagonal);
  `penaltyFloor` restricts to `offDiagPairs Θ` under `[Nontrivial Θ]`. Moreover, `main.tex:608`
  writes strict inequalities `0 < \underline{\xi} < 1` and `0 < \overline{\xi} < 1`; for `|Θ| = 2`
  with off-diagonal `1`s, `\underline{\xi}_{\neq} = \overline{\xi} = 1` and `penaltyRatio = 1`,
  whereas `< 1` holds when `3 ≤ Fintype.card Θ`. For `[Subsingleton Θ]`, `maxPenaltyUtility`
  is constant, hence submodular with ratio `1`.
-/

public section

namespace Papers.arxiv_2405_10930

open Optimization
open scoped ENNReal

/-! ### Penalty Matrix and Row-Distinctness -/

section PenaltyMatrix

variable {Θ : Type*}

/-- A penalty matrix $\Xi = [\xi_{ij}]$ has entries in `[0, 1]`, row sums equal to `1`, and zero
diagonal ($\xi_{ii} = 0$). -/
def IsPenaltyMatrix [Fintype Θ] (Ξ : Matrix Θ Θ ℝ) : Prop :=
  (∀ i j, 0 ≤ Ξ i j ∧ Ξ i j ≤ 1) ∧ (∀ i, ∑ j : Θ, Ξ i j = 1) ∧ (∀ i, Ξ i i = 0)

/-- Definitional equality for `IsPenaltyMatrix`. -/
theorem isPenaltyMatrix_def [Fintype Θ] (Ξ : Matrix Θ Θ ℝ) :
    IsPenaltyMatrix Ξ =
      ((∀ i j, 0 ≤ Ξ i j ∧ Ξ i j ≤ 1) ∧ (∀ i, ∑ j : Θ, Ξ i j = 1) ∧ (∀ i, Ξ i i = 0)) := by
  rfl

/-- Characterization of `IsPenaltyMatrix`. -/
@[simp, grind =]
theorem isPenaltyMatrix_iff [Fintype Θ] {Ξ : Matrix Θ Θ ℝ} :
    IsPenaltyMatrix Ξ ↔
      (∀ i j, 0 ≤ Ξ i j ∧ Ξ i j ≤ 1) ∧ (∀ i, ∑ j : Θ, Ξ i j = 1) ∧ (∀ i, Ξ i i = 0) := by
  rfl

/-- Row-wise distinctness predicate: every row of the penalty matrix $\Xi$ has pairwise distinct
entries, $\xi_{pi} \neq \xi_{pj}$ for all $i \neq j$. -/
def HasDistinctRowPenalties (Ξ : Matrix Θ Θ ℝ) : Prop :=
  ∀ p i j : Θ, i ≠ j → Ξ p i ≠ Ξ p j

/-- Definitional equality for `HasDistinctRowPenalties`. -/
theorem hasDistinctRowPenalties_def (Ξ : Matrix Θ Θ ℝ) :
    HasDistinctRowPenalties Ξ = (∀ p i j : Θ, i ≠ j → Ξ p i ≠ Ξ p j) := by
  rfl

/-- Characterization of `HasDistinctRowPenalties`. -/
@[simp, grind =]
theorem hasDistinctRowPenalties_iff {Ξ : Matrix Θ Θ ℝ} :
    HasDistinctRowPenalties Ξ ↔ ∀ p i j : Θ, i ≠ j → Ξ p i ≠ Ξ p j := by
  rfl

end PenaltyMatrix

/-! ### Maximum Misclassification Penalty and Utility Functions -/

section MaxPenaltyUtility

variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Worst-case misclassification penalty
$\max_{\theta_i \in F_{\theta_p}(\mathcal{I})} \xi_{pi}$ for true hypothesis `θ_p` given
selected information sources `I`. -/
noncomputable def maxMisclassPenalty (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset D) : ℝ :=
  (obsEquivSet ℓ θ_p I).sup' (obsEquivSet_nonempty ℓ θ_p I) (fun θ_i ↦ Ξ θ_p θ_i)

/-- Definitional formula for `maxMisclassPenalty`. -/
theorem maxMisclassPenalty_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset D) :
    maxMisclassPenalty ℓ Ξ θ_p I =
      (obsEquivSet ℓ θ_p I).sup' (obsEquivSet_nonempty ℓ θ_p I) (fun θ_i ↦ Ξ θ_p θ_i) := by
  rfl

/-- Complementary maximum-penalty utility
$f_{\theta_p}(\mathcal{I}) = 1 - \max_{\theta_i \in F_{\theta_p}(\mathcal{I})} \xi_{pi}$. -/
noncomputable def maxPenaltyUtility (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset D) : ℝ :=
  1 - maxMisclassPenalty ℓ Ξ θ_p I

/-- Definitional formula for `maxPenaltyUtility`. -/
theorem maxPenaltyUtility_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset D) :
    maxPenaltyUtility ℓ Ξ θ_p I = 1 - maxMisclassPenalty ℓ Ξ θ_p I := by
  rfl

/-- Every observationally equivalent hypothesis `θ_i ∈ obsEquivSet ℓ θ_p I` has penalty at most
`maxMisclassPenalty ℓ Ξ θ_p I`. -/
theorem le_maxMisclassPenalty_of_mem {ℓ : (i : D) → Θ → PMF (O i)} {Ξ : Matrix Θ Θ ℝ}
    {θ_p θ_i : Θ} {I : Finset D} (hθ : θ_i ∈ obsEquivSet ℓ θ_p I) :
    Ξ θ_p θ_i ≤ maxMisclassPenalty ℓ Ξ θ_p I := by
  rw [maxMisclassPenalty_def]
  exact Finset.le_sup' (fun θ_j ↦ Ξ θ_p θ_j) hθ

/-- Some observationally equivalent hypothesis `θ_i ∈ obsEquivSet ℓ θ_p I` attains
`maxMisclassPenalty ℓ Ξ θ_p I`. -/
theorem exists_mem_eq_maxMisclassPenalty (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I : Finset D) :
    ∃ θ_i ∈ obsEquivSet ℓ θ_p I, maxMisclassPenalty ℓ Ξ θ_p I = Ξ θ_p θ_i := by
  rw [maxMisclassPenalty_def]
  exact Finset.exists_mem_eq_sup' (obsEquivSet_nonempty ℓ θ_p I) (fun θ_j ↦ Ξ θ_p θ_j)

/-- Upper-bound characterization for `maxMisclassPenalty ℓ Ξ θ_p I`. -/
theorem maxMisclassPenalty_le_iff {ℓ : (i : D) → Θ → PMF (O i)} {Ξ : Matrix Θ Θ ℝ}
    {θ_p : Θ} {I : Finset D} {r : ℝ} :
    maxMisclassPenalty ℓ Ξ θ_p I ≤ r ↔
      ∀ θ_i ∈ obsEquivSet ℓ θ_p I, Ξ θ_p θ_i ≤ r := by
  rw [maxMisclassPenalty_def]
  exact Finset.sup'_le_iff (obsEquivSet_nonempty ℓ θ_p I) (fun θ_i ↦ Ξ θ_p θ_i)

/-- Under positive source likelihoods, `maxMisclassPenalty ℓ Ξ θ_p` is antitone in the source set
`I`. -/
theorem maxMisclassPenalty_anti [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) :
    Antitone (maxMisclassPenalty ℓ Ξ θ_p) := by
  intro _ _ hIJ
  rw [maxMisclassPenalty_le_iff]
  exact fun _ hmem ↦ le_maxMisclassPenalty_of_mem (obsEquivSet_anti hℓ θ_p hIJ hmem)

/-- Under positive source likelihoods, `maxPenaltyUtility ℓ Ξ θ_p` is monotone non-decreasing in
`I`. -/
theorem maxPenaltyUtility_mono [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) :
    Monotone (maxPenaltyUtility ℓ Ξ θ_p) := by
  intro _ _ hIJ
  rw [maxPenaltyUtility_def, maxPenaltyUtility_def]
  exact sub_le_sub_left (maxMisclassPenalty_anti hℓ Ξ θ_p hIJ) 1

/-- For any penalty matrix `Ξ`, `maxMisclassPenalty ℓ Ξ θ_p I` is nonnegative. -/
theorem maxMisclassPenalty_nonneg (ℓ : (i : D) → Θ → PMF (O i)) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ) (I : Finset D) :
    0 ≤ maxMisclassPenalty ℓ Ξ θ_p I := by
  have h0 : Ξ θ_p θ_p = 0 := (isPenaltyMatrix_iff.mp hΞ).2.2 θ_p
  exact h0 ▸ le_maxMisclassPenalty_of_mem (self_mem_obsEquivSet ℓ θ_p I)

/-- For any penalty matrix `Ξ`, `maxMisclassPenalty ℓ Ξ θ_p I ≤ 1`. -/
theorem maxMisclassPenalty_le_one (ℓ : (i : D) → Θ → PMF (O i)) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ) (I : Finset D) :
    maxMisclassPenalty ℓ Ξ θ_p I ≤ 1 :=
  maxMisclassPenalty_le_iff.mpr fun θ_i _ ↦ ((isPenaltyMatrix_iff.mp hΞ).1 θ_p θ_i).2

/-- For any penalty matrix `Ξ`, `maxPenaltyUtility ℓ Ξ θ_p I` is nonnegative. -/
theorem maxPenaltyUtility_nonneg (ℓ : (i : D) → Θ → PMF (O i)) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ) (I : Finset D) :
    0 ≤ maxPenaltyUtility ℓ Ξ θ_p I := by
  rw [maxPenaltyUtility_def]
  exact sub_nonneg.mpr (maxMisclassPenalty_le_one ℓ hΞ θ_p I)

/-- For any penalty matrix `Ξ`, `maxPenaltyUtility ℓ Ξ θ_p I ≤ 1`. -/
theorem maxPenaltyUtility_le_one (ℓ : (i : D) → Θ → PMF (O i)) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : IsPenaltyMatrix Ξ) (θ_p : Θ) (I : Finset D) :
    maxPenaltyUtility ℓ Ξ θ_p I ≤ 1 := by
  rw [maxPenaltyUtility_def]
  exact sub_le_self 1 (maxMisclassPenalty_nonneg ℓ hΞ θ_p I)

/-- On `∅`, `maxMisclassPenalty` is the row maximum over all hypotheses `Θ`. -/
theorem maxMisclassPenalty_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) :
    maxMisclassPenalty ℓ Ξ θ_p ∅ =
      (Finset.univ : Finset Θ).sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (fun θ_i ↦ Ξ θ_p θ_i) := by
  rw [maxMisclassPenalty_def]
  exact Finset.sup'_congr (obsEquivSet_nonempty ℓ θ_p ∅) (obsEquivSet_empty ℓ θ_p) fun _ _ ↦ rfl

/-- On `∅`, `maxPenaltyUtility` equals `1` minus the row maximum over `Θ`. -/
theorem maxPenaltyUtility_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) :
    maxPenaltyUtility ℓ Ξ θ_p ∅ =
      1 - (Finset.univ : Finset Θ).sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (fun θ_i ↦ Ξ θ_p θ_i) := by
  rw [maxPenaltyUtility_def, maxMisclassPenalty_empty]

end MaxPenaltyUtility

/-! ### Minimum-Cost and Budgeted Information Selection Formulations -/

section MCISAndMPIS

/-- Total selection cost $c(\mathcal{I}) = \sum_{i \in \mathcal{I}} c_i$ of source subset `I`. -/
def sourceCost {D : Type*} (c : D → ℝ) (I : Finset D) : ℝ :=
  ∑ i ∈ I, c i

/-- Definitional formula for `sourceCost`. -/
theorem sourceCost_def {D : Type*} (c : D → ℝ) (I : Finset D) :
    sourceCost c I = ∑ i ∈ I, c i := by rfl

/-- The selection cost of the empty source set is `0`. -/
@[simp, grind =]
theorem sourceCost_empty {D : Type*} (c : D → ℝ) : sourceCost c ∅ = 0 := by
  simp [sourceCost_def]

/-- Cost of inserting a fresh source `i ∉ I` into `I`. -/
@[simp]
theorem sourceCost_insert {D : Type*} [DecidableEq D] (c : D → ℝ) {i : D} {I : Finset D}
    (hi : i ∉ I) : sourceCost c (insert i I) = c i + sourceCost c I := by
  simp [sourceCost_def, hi]

/-- Under nonnegative source costs, `sourceCost c` is monotone in the selected subset. -/
theorem sourceCost_mono_of_nonneg {D : Type*} {c : D → ℝ} (hc : ∀ i, 0 ≤ c i) :
    Monotone (sourceCost c) :=
  fun _ _ hIJ ↦ Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i _ _ ↦ hc i

variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Feasibility predicate for MCIS: for every hypothesis `θ_p`, the worst-case misclassification
penalty under `I` is bounded by `R θ_p`. -/
def IsMCISFeasible (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (I : Finset D) : Prop :=
  ∀ θ_p : Θ, maxMisclassPenalty ℓ Ξ θ_p I ≤ R θ_p

/-- Definitional equality for `IsMCISFeasible`. -/
theorem isMCISFeasible_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (I : Finset D) :
    IsMCISFeasible ℓ Ξ R I = (∀ θ_p : Θ, maxMisclassPenalty ℓ Ξ θ_p I ≤ R θ_p) := by rfl

/-- Characterization of `IsMCISFeasible`. -/
@[simp, grind =]
theorem isMCISFeasible_iff {ℓ : (i : D) → Θ → PMF (O i)} {Ξ : Matrix Θ Θ ℝ} {R : Θ → ℝ}
    {I : Finset D} :
    IsMCISFeasible ℓ Ξ R I ↔ ∀ θ_p : Θ, maxMisclassPenalty ℓ Ξ θ_p I ≤ R θ_p := by rfl

/-- Utility formulation of MCIS feasibility: `1 - R θ_p ≤ maxPenaltyUtility ℓ Ξ θ_p I` for
every `θ_p`. -/
theorem isMCISFeasible_iff_le_utility (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (R : Θ → ℝ) (I : Finset D) :
    IsMCISFeasible ℓ Ξ R I ↔ ∀ θ_p : Θ, 1 - R θ_p ≤ maxPenaltyUtility ℓ Ξ θ_p I := by
  refine forall_congr' fun θ_p ↦ ?_
  rw [maxPenaltyUtility_def]
  constructor <;> intro h <;> linarith

/-- Optimality predicate for MCIS: `I` is feasible and minimizes `sourceCost c`. -/
def IsMCISOptimal (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) (I : Finset D) : Prop :=
  IsMCISFeasible ℓ Ξ R I ∧
    ∀ J : Finset D, IsMCISFeasible ℓ Ξ R J → sourceCost c I ≤ sourceCost c J

/-- Definitional equality for `IsMCISOptimal`. -/
theorem isMCISOptimal_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) (I : Finset D) :
    IsMCISOptimal ℓ Ξ R c I =
      (IsMCISFeasible ℓ Ξ R I ∧
        ∀ J : Finset D, IsMCISFeasible ℓ Ξ R J → sourceCost c I ≤ sourceCost c J) := by rfl

/-- Characterization of `IsMCISOptimal`. -/
@[simp, grind =]
theorem isMCISOptimal_iff {ℓ : (i : D) → Θ → PMF (O i)} {Ξ : Matrix Θ Θ ℝ} {R : Θ → ℝ}
    {c : D → ℝ} {I : Finset D} :
    IsMCISOptimal ℓ Ξ R c I ↔
      IsMCISFeasible ℓ Ξ R I ∧
        ∀ J : Finset D, IsMCISFeasible ℓ Ξ R J → sourceCost c I ≤ sourceCost c J := by rfl

/-- On finite `D`, if `Finset.univ` is MCIS-feasible then an optimal MCIS solution exists. -/
theorem exists_mcisOptimal_of_feasible [Fintype D] {ℓ : (i : D) → Θ → PMF (O i)}
    {Ξ : Matrix Θ Θ ℝ} {R : Θ → ℝ} (c : D → ℝ)
    (huniv : IsMCISFeasible ℓ Ξ R Finset.univ) :
    ∃ I_opt : Finset D, IsMCISOptimal ℓ Ξ R c I_opt := by
  classical
  let feas : Finset (Finset D) := (Finset.univ : Finset D).powerset.filter (IsMCISFeasible ℓ Ξ R)
  have hne : feas.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), huniv⟩⟩
  obtain ⟨I_opt, hmem, hmin⟩ := Finset.exists_min_image feas (sourceCost c) hne
  exact ⟨I_opt, (Finset.mem_filter.mp hmem).2, fun J hJ ↦
    hmin J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ⟩)⟩

/-- Truncated hypothesis utility $f'_{\theta_p}(\mathcal{I}) = \min\{f_{\theta_p}(\mathcal{I}),
1 - R_{\theta_p}\}$ for the MCIS cover reduction. -/
noncomputable def mcisTruncatedUtility (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (R : Θ → ℝ) (θ_p : Θ) (I : Finset D) : ℝ :=
  min (maxPenaltyUtility ℓ Ξ θ_p I) (1 - R θ_p)

/-- Definitional formula for `mcisTruncatedUtility`. -/
theorem mcisTruncatedUtility_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (R : Θ → ℝ) (θ_p : Θ) (I : Finset D) :
    mcisTruncatedUtility ℓ Ξ R θ_p I = min (maxPenaltyUtility ℓ Ξ θ_p I) (1 - R θ_p) := by rfl

/-- Evaluation of `mcisTruncatedUtility` at the empty set `∅`. -/
theorem mcisTruncatedUtility_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ) (θ_p : Θ) :
    mcisTruncatedUtility ℓ Ξ R θ_p ∅ =
      min (1 - (Finset.univ : Finset Θ).sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (fun θ_i ↦ Ξ θ_p θ_i))
        (1 - R θ_p) := by
  rw [mcisTruncatedUtility_def, maxPenaltyUtility_empty]

/-- Under positive source likelihoods, `mcisTruncatedUtility ℓ Ξ R θ_p` is monotone non-decreasing
in `I`. -/
theorem mcisTruncatedUtility_mono [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ) (θ_p : Θ) :
    Monotone (mcisTruncatedUtility ℓ Ξ R θ_p) := by
  have heq : mcisTruncatedUtility ℓ Ξ R θ_p =
      fun S ↦ min (maxPenaltyUtility ℓ Ξ θ_p S) (1 - R θ_p) :=
    funext (mcisTruncatedUtility_def ℓ Ξ R θ_p)
  rw [heq]
  exact (maxPenaltyUtility_mono hℓ Ξ θ_p).min_const (1 - R θ_p)

/-- MCIS set-cover objective $z(\mathcal{I}) = \sum_{\theta_p \in \Theta}
f'_{\theta_p}(\mathcal{I})$. -/
noncomputable def mcisCoverObj (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (R : Θ → ℝ) (I : Finset D) : ℝ :=
  ∑ θ_p : Θ, mcisTruncatedUtility ℓ Ξ R θ_p I

/-- Definitional formula for `mcisCoverObj`. -/
theorem mcisCoverObj_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (R : Θ → ℝ) (I : Finset D) :
    mcisCoverObj ℓ Ξ R I = ∑ θ_p : Θ, mcisTruncatedUtility ℓ Ξ R θ_p I := by rfl

/-- Evaluation of `mcisCoverObj` at the empty set `∅`. -/
theorem mcisCoverObj_empty [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ) :
    mcisCoverObj ℓ Ξ R ∅ =
      ∑ θ_p : Θ, min
        (1 - (Finset.univ : Finset Θ).sup' ⟨θ_p, Finset.mem_univ θ_p⟩ (fun θ_i ↦ Ξ θ_p θ_i))
        (1 - R θ_p) := by
  rw [mcisCoverObj_def]
  exact Finset.sum_congr rfl fun θ_p _ ↦ mcisTruncatedUtility_empty ℓ Ξ R θ_p

/-- Under positive source likelihoods, `mcisCoverObj ℓ Ξ R` is monotone non-decreasing in `I`. -/
theorem mcisCoverObj_mono [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ) :
    Monotone (mcisCoverObj ℓ Ξ R) := by
  intro _ _ hIJ
  rw [mcisCoverObj_def, mcisCoverObj_def]
  exact Finset.sum_le_sum fun θ_p _ ↦ mcisTruncatedUtility_mono hℓ Ξ R θ_p hIJ

/-- Set-cover characterization of MCIS feasibility: assuming `Finset.univ` is MCIS-feasible, a
source subset `I` is MCIS-feasible if and only if
`mcisCoverObj ℓ Ξ R I = mcisCoverObj ℓ Ξ R Finset.univ`. -/
theorem isMCISFeasible_iff_mcisCoverObj_eq [Fintype D] {ℓ : (i : D) → Θ → PMF (O i)}
    {Ξ : Matrix Θ Θ ℝ} {R : Θ → ℝ} (huniv : IsMCISFeasible ℓ Ξ R Finset.univ)
    (I : Finset D) :
    IsMCISFeasible ℓ Ξ R I ↔ mcisCoverObj ℓ Ξ R I = mcisCoverObj ℓ Ξ R Finset.univ := by
  have huniv_util : ∀ θ_p : Θ, 1 - R θ_p ≤ maxPenaltyUtility ℓ Ξ θ_p Finset.univ :=
    (isMCISFeasible_iff_le_utility ℓ Ξ R Finset.univ).mp huniv
  have hcover_univ : mcisCoverObj ℓ Ξ R Finset.univ = ∑ θ_p : Θ, (1 - R θ_p) := by
    rw [mcisCoverObj_def]
    exact Finset.sum_congr rfl fun θ_p _ ↦ by
      rw [mcisTruncatedUtility_def, min_eq_right (huniv_util θ_p)]
  rw [hcover_univ, isMCISFeasible_iff_le_utility, mcisCoverObj_def]
  constructor
  · intro hI
    exact Finset.sum_congr rfl fun θ_p _ ↦ by
      rw [mcisTruncatedUtility_def, min_eq_right (hI θ_p)]
  · intro heq θ_p
    have hle : ∀ ψ ∈ (Finset.univ : Finset Θ),
        mcisTruncatedUtility ℓ Ξ R ψ I ≤ 1 - R ψ := fun ψ _ ↦ by
      rw [mcisTruncatedUtility_def]; exact min_le_right _ _
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq θ_p (Finset.mem_univ θ_p)
    rw [mcisTruncatedUtility_def] at hall
    exact hall ▸ min_le_left _ _

/-- MPIS objective $\sum_{\theta_p \in \Theta} \max_{\theta_j \in F_{\theta_p}(\mathcal{I})}
\xi_{pj}$ measuring total worst-case misclassification penalty across hypotheses. -/
noncomputable def mpisPenaltySum (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (I : Finset D) : ℝ :=
  ∑ θ_p : Θ, maxMisclassPenalty ℓ Ξ θ_p I

/-- Definitional formula for `mpisPenaltySum`. -/
theorem mpisPenaltySum_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (I : Finset D) :
    mpisPenaltySum ℓ Ξ I = ∑ θ_p : Θ, maxMisclassPenalty ℓ Ξ θ_p I := by rfl

/-- Equivalent MPIS maximization objective $\Lambda(\mathcal{I}) = \sum_{\theta_p \in \Theta}
f_{\theta_p}(\mathcal{I})$. -/
noncomputable def mpisUtility (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (I : Finset D) : ℝ :=
  ∑ θ_p : Θ, maxPenaltyUtility ℓ Ξ θ_p I

/-- Definitional formula for `mpisUtility`. -/
theorem mpisUtility_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (I : Finset D) :
    mpisUtility ℓ Ξ I = ∑ θ_p : Θ, maxPenaltyUtility ℓ Ξ θ_p I := by rfl

/-- Knapsack feasibility predicate for MPIS: `sourceCost c I ≤ K`. -/
def IsMPISFeasible (c : D → ℝ) (K : ℝ) (I : Finset D) : Prop :=
  sourceCost c I ≤ K

/-- Definitional equality for `IsMPISFeasible`. -/
theorem isMPISFeasible_def (c : D → ℝ) (K : ℝ) (I : Finset D) :
    IsMPISFeasible c K I = (sourceCost c I ≤ K) := by rfl

/-- Characterization of `IsMPISFeasible`. -/
@[simp, grind =]
theorem isMPISFeasible_iff {c : D → ℝ} {K : ℝ} {I : Finset D} :
    IsMPISFeasible c K I ↔ sourceCost c I ≤ K := by rfl

/-- Optimality predicate for MPIS: `I` meets the budget `K` and minimizes `mpisPenaltySum ℓ Ξ`
among all budget-feasible subsets. -/
def IsMPISOptimal (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) (K : ℝ)
    (I : Finset D) : Prop :=
  IsMPISFeasible c K I ∧
    ∀ J : Finset D, IsMPISFeasible c K J → mpisPenaltySum ℓ Ξ I ≤ mpisPenaltySum ℓ Ξ J

/-- Definitional equality for `IsMPISOptimal`. -/
theorem isMPISOptimal_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ)
    (K : ℝ) (I : Finset D) :
    IsMPISOptimal ℓ Ξ c K I =
      (IsMPISFeasible c K I ∧
        ∀ J : Finset D, IsMPISFeasible c K J → mpisPenaltySum ℓ Ξ I ≤ mpisPenaltySum ℓ Ξ J) := by
  rfl

/-- Characterization of `IsMPISOptimal`. -/
@[simp, grind =]
theorem isMPISOptimal_iff {ℓ : (i : D) → Θ → PMF (O i)} {Ξ : Matrix Θ Θ ℝ} {c : D → ℝ}
    {K : ℝ} {I : Finset D} :
    IsMPISOptimal ℓ Ξ c K I ↔
      IsMPISFeasible c K I ∧
        ∀ J : Finset D, IsMPISFeasible c K J → mpisPenaltySum ℓ Ξ I ≤ mpisPenaltySum ℓ Ξ J := by
  rfl

/-- Complement relation between `mpisUtility` and `mpisPenaltySum`:
$\Lambda(\mathcal{I}) = |\Theta| - \sum_{\theta_p \in \Theta}
\max_{\theta_j \in F_{\theta_p}(\mathcal{I})} \xi_{pj}$. -/
theorem mpisUtility_eq_card_sub_mpisPenaltySum (ℓ : (i : D) → Θ → PMF (O i))
    (Ξ : Matrix Θ Θ ℝ) (I : Finset D) :
    mpisUtility ℓ Ξ I = (Fintype.card Θ : ℝ) - mpisPenaltySum ℓ Ξ I := by
  rw [mpisUtility_def, mpisPenaltySum_def]
  simp_rw [maxPenaltyUtility_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Equivalence between minimizing `mpisPenaltySum` and maximizing `mpisUtility` ($\Lambda$) under
the knapsack constraint `sourceCost c I ≤ K`. -/
theorem isMPISOptimal_iff_max_mpisUtility (ℓ : (i : D) → Θ → PMF (O i))
    (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) (K : ℝ) (I : Finset D) :
    IsMPISOptimal ℓ Ξ c K I ↔
      IsMPISFeasible c K I ∧
        ∀ J : Finset D, IsMPISFeasible c K J → mpisUtility ℓ Ξ J ≤ mpisUtility ℓ Ξ I := by
  rw [isMPISOptimal_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦ ?_
  rw [mpisUtility_eq_card_sub_mpisPenaltySum, mpisUtility_eq_card_sub_mpisPenaltySum]
  constructor <;> intro h <;> linarith

/-- On finite `D`, if `0 ≤ K` then an optimal MPIS solution exists. -/
theorem exists_mpisOptimal_of_nonneg_budget [Finite D] (ℓ : (i : D) → Θ → PMF (O i))
    (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ I_opt : Finset D, IsMPISOptimal ℓ Ξ c K I_opt := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let feas : Finset (Finset D) := (Finset.univ : Finset D).powerset.filter (IsMPISFeasible c K)
  have h0 : IsMPISFeasible c K ∅ := by rw [isMPISFeasible_iff, sourceCost_empty]; exact hK
  have hne : feas.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), h0⟩⟩
  obtain ⟨I_opt, hmem, hmin⟩ := Finset.exists_min_image feas (mpisPenaltySum ℓ Ξ) hne
  exact ⟨I_opt, (Finset.mem_filter.mp hmem).2, fun J hJ ↦
    hmin J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ⟩)⟩

end MCISAndMPIS

/-! ### Off-Diagonal Penalty Ratio and Weak Submodularity Closures -/

section WeakSubmodularity

/-- Set of ordered off-diagonal pairs `(\theta_i, \theta_j)` with `\theta_i ≠ \theta_j`. -/
def offDiagPairs (Θ : Type*) [Fintype Θ] [DecidableEq Θ] : Finset (Θ × Θ) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Membership characterization for `offDiagPairs Θ`. -/
@[simp, grind =]
theorem mem_offDiagPairs_iff {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {p : Θ × Θ} :
    p ∈ offDiagPairs Θ ↔ p.1 ≠ p.2 := by
  simp [offDiagPairs]

/-- Whenever `Θ` is nontrivial, `offDiagPairs Θ` is nonempty. -/
theorem offDiagPairs_nonempty (Θ : Type*) [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] :
    (offDiagPairs Θ).Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Θ
  exact ⟨(a, b), mem_offDiagPairs_iff.mpr hab⟩

/-- Minimum off-diagonal penalty gap
$\underline{\xi}_{\neq} = \min_{\theta_p \in \Theta} \min_{\theta_i \neq \theta_j}
|\xi_{pi} - \xi_{pj}|$ over distinct pairs `θ_i ≠ θ_j`. -/
noncomputable def penaltyFloor {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (Ξ : Matrix Θ Θ ℝ) : ℝ :=
  ((Finset.univ : Finset Θ) ×ˢ offDiagPairs Θ).inf'
    (Finset.univ_nonempty.product (offDiagPairs_nonempty Θ))
    fun x ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2|

/-- Definitional formula for `penaltyFloor`. -/
theorem penaltyFloor_def {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (Ξ : Matrix Θ Θ ℝ) :
    penaltyFloor Ξ =
      ((Finset.univ : Finset Θ) ×ˢ offDiagPairs Θ).inf'
        (Finset.univ_nonempty.product (offDiagPairs_nonempty Θ))
        fun x ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2| := by rfl

/-- Every off-diagonal difference `|Ξ p i - Ξ p j|` (`i ≠ j`) is at least `penaltyFloor Ξ`. -/
theorem penaltyFloor_le {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (Ξ : Matrix Θ Θ ℝ) (p : Θ) {i j : Θ} (hij : i ≠ j) :
    penaltyFloor Ξ ≤ |Ξ p i - Ξ p j| := by
  rw [penaltyFloor_def]
  have hmem : (p, (i, j)) ∈ (Finset.univ : Finset Θ) ×ˢ offDiagPairs Θ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ p, (mem_offDiagPairs_iff (p := (i, j))).mpr hij⟩
  exact Finset.inf'_le (fun x : Θ × Θ × Θ ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2|) hmem

/-- Lower-bound characterization for `penaltyFloor`. -/
theorem le_penaltyFloor_iff {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {Ξ : Matrix Θ Θ ℝ} {r : ℝ} :
    r ≤ penaltyFloor Ξ ↔ ∀ p i j : Θ, i ≠ j → r ≤ |Ξ p i - Ξ p j| := by
  rw [penaltyFloor_def, Finset.le_inf'_iff]
  constructor
  · intro h p i j hij
    exact h (p, (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_univ p, (mem_offDiagPairs_iff (p := (i, j))).mpr hij⟩)
  · intro h x hx
    exact h x.1 x.2.1 x.2.2 (mem_offDiagPairs_iff.mp (Finset.mem_product.mp hx).2)

/-- Maximum row-wise entry gap
$\overline{\xi} = \max_{\theta_p \in \Theta} \max_{\theta_i, \theta_j \in \Theta}
|\xi_{pi} - \xi_{pj}|$. -/
noncomputable def penaltyCeil {Θ : Type*} [Fintype Θ] [Nonempty Θ] (Ξ : Matrix Θ Θ ℝ) : ℝ :=
  (Finset.univ : Finset (Θ × Θ × Θ)).sup' Finset.univ_nonempty
    fun x ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2|

/-- Definitional formula for `penaltyCeil`. -/
theorem penaltyCeil_def {Θ : Type*} [Fintype Θ] [Nonempty Θ] (Ξ : Matrix Θ Θ ℝ) :
    penaltyCeil Ξ =
      (Finset.univ : Finset (Θ × Θ × Θ)).sup' Finset.univ_nonempty
        fun x ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2| := by rfl

/-- Every within-row difference `|Ξ p i - Ξ p j|` is at most `penaltyCeil Ξ`. -/
theorem le_penaltyCeil {Θ : Type*} [Fintype Θ] [Nonempty Θ] (Ξ : Matrix Θ Θ ℝ) (p i j : Θ) :
    |Ξ p i - Ξ p j| ≤ penaltyCeil Ξ := by
  rw [penaltyCeil_def]
  exact Finset.le_sup' (fun x : Θ × Θ × Θ ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2|)
    (Finset.mem_univ (p, i, j))

/-- Upper-bound characterization for `penaltyCeil`. -/
theorem penaltyCeil_le_iff {Θ : Type*} [Fintype Θ] [Nonempty Θ] {Ξ : Matrix Θ Θ ℝ} {r : ℝ} :
    penaltyCeil Ξ ≤ r ↔ ∀ p i j : Θ, |Ξ p i - Ξ p j| ≤ r := by
  rw [penaltyCeil_def, Finset.sup'_le_iff]
  exact ⟨fun h p i j ↦ h (p, i, j) (Finset.mem_univ _), fun h x _ ↦ h x.1 x.2.1 x.2.2⟩

/-- Submodularity ratio lower bound $\underline{\xi}_{\neq} / \overline{\xi}$. -/
noncomputable def penaltyRatio {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (Ξ : Matrix Θ Θ ℝ) : ℝ :=
  penaltyFloor Ξ / penaltyCeil Ξ

/-- Definitional formula for `penaltyRatio`. -/
theorem penaltyRatio_def {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (Ξ : Matrix Θ Θ ℝ) :
    penaltyRatio Ξ = penaltyFloor Ξ / penaltyCeil Ξ := by rfl

/-- Under `HasDistinctRowPenalties Ξ` and `[Nontrivial Θ]`, `penaltyFloor Ξ` is strictly
positive. -/
theorem penaltyFloor_pos_of_distinct {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) :
    0 < penaltyFloor Ξ := by
  rw [penaltyFloor_def, Finset.lt_inf'_iff]
  intro x hx
  exact abs_pos.mpr (sub_ne_zero.mpr
    (hΞ x.1 x.2.1 x.2.2 (mem_offDiagPairs_iff.mp (Finset.mem_product.mp hx).2)))

/-- For any nontrivial finite type `Θ`, `penaltyFloor Ξ ≤ penaltyCeil Ξ`. -/
theorem penaltyFloor_le_penaltyCeil {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    (Ξ : Matrix Θ Θ ℝ) :
    penaltyFloor Ξ ≤ penaltyCeil Ξ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Θ
  exact (penaltyFloor_le Ξ a hab).trans (le_penaltyCeil Ξ a a b)

/-- Under `HasDistinctRowPenalties Ξ` and `[Nontrivial Θ]`, `penaltyCeil Ξ` is strictly
positive. -/
theorem penaltyCeil_pos_of_distinct {Θ : Type*} [Fintype Θ] [Nontrivial Θ]
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) :
    0 < penaltyCeil Ξ := by
  classical
  exact (penaltyFloor_pos_of_distinct hΞ).trans_le (penaltyFloor_le_penaltyCeil Ξ)

/-- Under `HasDistinctRowPenalties Ξ` and `[Nontrivial Θ]`, `penaltyRatio Ξ` is strictly
positive. -/
theorem penaltyRatio_pos {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) :
    0 < penaltyRatio Ξ :=
  div_pos (penaltyFloor_pos_of_distinct hΞ) (penaltyCeil_pos_of_distinct hΞ)

/-- Under `HasDistinctRowPenalties Ξ` and `[Nontrivial Θ]`, `penaltyRatio Ξ ≤ 1`. -/
theorem penaltyRatio_le_one {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) :
    penaltyRatio Ξ ≤ 1 :=
  (div_le_one (penaltyCeil_pos_of_distinct hΞ)).mpr (penaltyFloor_le_penaltyCeil Ξ)

/-- For any row-stochastic zero-diagonal penalty matrix `Ξ` with distinct row entries on
`[Nontrivial Θ]`, `penaltyCeil Ξ ≤ 1` and `penaltyRatio Ξ ≤ 1`. Equality `penaltyRatio Ξ = 1`
(with `penaltyCeil Ξ = 1`) occurs when `Fintype.card Θ = 2` and off-diagonal entries equal `1`. -/
theorem penaltyRatio_le_one_of_isPenaltyMatrix {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ)
    (hdist : HasDistinctRowPenalties Ξ) :
    penaltyCeil Ξ ≤ 1 ∧ penaltyRatio Ξ ≤ 1 := by
  refine ⟨penaltyCeil_le_iff.mpr fun p i j ↦ abs_le.mpr ?_, penaltyRatio_le_one hdist⟩
  have h1 := (isPenaltyMatrix_iff.mp hΞ).1
  exact ⟨by linarith [(h1 p i).1, (h1 p j).2], by linarith [(h1 p i).2, (h1 p j).1]⟩

/-- When `3 ≤ Fintype.card Θ`, any row-stochastic zero-diagonal penalty matrix with distinct row
entries satisfies `penaltyCeil Ξ < 1`. -/
theorem penaltyCeil_lt_one_of_three_le {Θ : Type*} [Fintype Θ] [Nontrivial Θ]
    (hcard : 3 ≤ Fintype.card Θ) {Ξ : Matrix Θ Θ ℝ} (hΞ : IsPenaltyMatrix Ξ)
    (hdist : HasDistinctRowPenalties Ξ) :
    penaltyCeil Ξ < 1 := by
  classical
  rw [penaltyCeil_def, Finset.sup'_lt_iff]
  intro x _
  have hlt1 : ∀ a : Θ, Ξ x.1 a < 1 := fun a ↦ by
    have hcard_lt : ({x.1, a} : Finset Θ).card < (Finset.univ : Finset Θ).card := by
      have h2 := Finset.card_le_two (a := x.1) (b := a)
      rw [Finset.card_univ]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hkp : k ≠ x.1 := fun h ↦ hk (h ▸ Finset.mem_insert_self _ _)
    have hka : k ≠ a := fun h ↦ hk (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    have hpar := isPenaltyMatrix_iff.mp hΞ
    have hkpos : 0 < Ξ x.1 k :=
      lt_of_le_of_ne (hpar.1 x.1 k).1 (Ne.symm (hpar.2.2 x.1 ▸ hdist x.1 k x.1 hkp))
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, k} : Finset Θ))
      fun b _ _ ↦ (hpar.1 x.1 b).1
    rw [Finset.sum_pair hka.symm, hpar.2.1 x.1] at hle
    linarith
  have hpar := isPenaltyMatrix_iff.mp hΞ
  exact abs_lt.mpr ⟨by linarith [(hpar.1 x.1 x.2.1).1, hlt1 x.2.2],
    by linarith [hlt1 x.2.1, (hpar.1 x.1 x.2.2).1]⟩

/-- Zero-marginal-return property: under positive source likelihoods and `HasDistinctRowPenalties`,
if the sum of singleton marginal returns of `maxPenaltyUtility ℓ Ξ θ_p` over `S` at `L` vanishes,
then the joint increment `contractSetFn (maxPenaltyUtility ℓ Ξ θ_p) L S` is `0`. -/
theorem contractSetFn_maxPenaltyUtility_eq_zero_of_sum_eq_zero {Θ D : Type*} [Fintype Θ]
    [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)] [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ}
    (hΞ : HasDistinctRowPenalties Ξ) (θ_p : Θ) {L S : Finset D} (_ : Disjoint L S)
    (hsum : ∑ a ∈ S, marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a L = 0) :
    contractSetFn (maxPenaltyUtility ℓ Ξ θ_p) L S = 0 := by
  have hmono := maxPenaltyUtility_mono hℓ Ξ θ_p
  have hm_zero := (Finset.sum_eq_zero_iff_of_nonneg
    fun a _ ↦ hmono.marginalReturn_nonneg a L).mp hsum
  obtain ⟨θ_q, hqL, hmaxL⟩ := exists_mem_eq_maxMisclassPenalty ℓ Ξ θ_p L
  have hq_each : ∀ a ∈ S, θ_q ∈ obsEquivSet ℓ θ_p {a} := fun a haS ↦ by
    have hma := hm_zero a haS
    rw [marginalReturn_def, maxPenaltyUtility_def, maxPenaltyUtility_def] at hma
    obtain ⟨θ_r, hr_ins, hmax_ins⟩ := exists_mem_eq_maxMisclassPenalty ℓ Ξ θ_p (insert a L)
    have hrq : θ_r = θ_q := by
      by_contra hne
      exact (hasDistinctRowPenalties_iff.mp hΞ) θ_p θ_r θ_q hne (by linarith)
    rw [hrq] at hr_ins
    exact (obsEquivSet_eq_biInter hℓ θ_p (insert a L) θ_q).mp hr_ins a
      (Finset.mem_insert_self a L)
  have hqSL : θ_q ∈ obsEquivSet ℓ θ_p (S ∪ L) := by
    rw [obsEquivSet_eq_biInter hℓ]
    intro i hi
    rcases Finset.mem_union.mp hi with hiS | hiL
    · exact hq_each i hiS
    · exact (obsEquivSet_eq_biInter hℓ θ_p L θ_q).mp hqL i hiL
  have hle1 : maxMisclassPenalty ℓ Ξ θ_p L ≤ maxMisclassPenalty ℓ Ξ θ_p (S ∪ L) :=
    hmaxL ▸ le_maxMisclassPenalty_of_mem hqSL
  have hle2 : maxMisclassPenalty ℓ Ξ θ_p (S ∪ L) ≤ maxMisclassPenalty ℓ Ξ θ_p L :=
    maxMisclassPenalty_anti hℓ Ξ θ_p Finset.subset_union_right
  rw [contractSetFn_def, maxPenaltyUtility_def, maxPenaltyUtility_def]
  linarith

/-- Global weak-submodularity bound for `maxPenaltyUtility`: under positive source likelihoods,
`HasDistinctRowPenalties Ξ`, and `[Nontrivial Θ]`, `maxPenaltyUtility ℓ Ξ θ_p` satisfies
`HasSubmodularityRatio` with parameter `penaltyRatio Ξ = penaltyFloor Ξ / penaltyCeil Ξ`. -/
theorem hasSubmodularityRatio_maxPenaltyUtility {Θ D : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) (θ_p : Θ) :
    HasSubmodularityRatio (maxPenaltyUtility ℓ Ξ θ_p) (penaltyRatio Ξ) := by
  intro L S hLS
  have hmono := maxPenaltyUtility_mono hℓ Ξ θ_p
  by_cases hsum0 : ∑ a ∈ S, marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a L = 0
  · rw [contractSetFn_maxPenaltyUtility_eq_zero_of_sum_eq_zero hℓ hΞ θ_p hLS hsum0, mul_zero,
      hsum0]
  · have hex : ∃ a ∈ S, marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a L ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hsum0 (Finset.sum_eq_zero hnot)
    obtain ⟨a₀, ha₀S, ha₀_ne⟩ := hex
    have ha₀_pos : 0 < marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a₀ L :=
      lt_of_le_of_ne (hmono.marginalReturn_nonneg a₀ L) (Ne.symm ha₀_ne)
    obtain ⟨θ_q, _, hmaxL⟩ := exists_mem_eq_maxMisclassPenalty ℓ Ξ θ_p L
    obtain ⟨θ_r, _, hmax_a₀⟩ := exists_mem_eq_maxMisclassPenalty ℓ Ξ θ_p (insert a₀ L)
    have ha₀_eq : marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a₀ L = Ξ θ_p θ_q - Ξ θ_p θ_r := by
      rw [marginalReturn_def, maxPenaltyUtility_def, maxPenaltyUtility_def, hmaxL, hmax_a₀]; ring
    have hqr_ne : θ_q ≠ θ_r := fun heq ↦ by rw [heq, sub_self] at ha₀_eq; linarith
    have hfloor_le : penaltyFloor Ξ ≤ ∑ a ∈ S, marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a L :=
      (penaltyFloor_le Ξ θ_p hqr_ne).trans
        ((by rw [ha₀_eq, abs_of_pos (ha₀_eq ▸ ha₀_pos)] :
            |Ξ θ_p θ_q - Ξ θ_p θ_r| = marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a₀ L).le.trans
          (Finset.single_le_sum (fun a _ ↦ hmono.marginalReturn_nonneg a L) ha₀S))
    obtain ⟨θ_s, _, hmaxSL⟩ := exists_mem_eq_maxMisclassPenalty ℓ Ξ θ_p (S ∪ L)
    have hcon_nonneg : 0 ≤ contractSetFn (maxPenaltyUtility ℓ Ξ θ_p) L S := by
      rw [contractSetFn_def]; exact sub_nonneg.mpr (hmono Finset.subset_union_right)
    have hcon_eq : contractSetFn (maxPenaltyUtility ℓ Ξ θ_p) L S = Ξ θ_p θ_q - Ξ θ_p θ_s := by
      rw [contractSetFn_def, maxPenaltyUtility_def, maxPenaltyUtility_def, hmaxL, hmaxSL]; ring
    have hdiff_nonneg : 0 ≤ Ξ θ_p θ_q - Ξ θ_p θ_s := by linarith
    have hcon_le : contractSetFn (maxPenaltyUtility ℓ Ξ θ_p) L S ≤ penaltyCeil Ξ := by
      calc
        contractSetFn (maxPenaltyUtility ℓ Ξ θ_p) L S
            = |Ξ θ_p θ_q - Ξ θ_p θ_s| := by rw [hcon_eq, abs_of_nonneg hdiff_nonneg]
        _ ≤ penaltyCeil Ξ := le_penaltyCeil Ξ θ_p θ_q θ_s
    calc
      penaltyRatio Ξ * contractSetFn (maxPenaltyUtility ℓ Ξ θ_p) L S
          ≤ penaltyRatio Ξ * penaltyCeil Ξ :=
            mul_le_mul_of_nonneg_left hcon_le (penaltyRatio_pos hΞ).le
      _ = penaltyFloor Ξ := by
            rw [penaltyRatio_def, div_mul_cancel₀ _ (penaltyCeil_pos_of_distinct hΞ).ne']
      _ ≤ ∑ a ∈ S, marginalReturn (maxPenaltyUtility ℓ Ξ θ_p) a L := hfloor_le

/-- Cardinality-indexed submodularity ratio lower bound: for every subset `U` and cardinality cap
`k`, `penaltyRatio Ξ ≤ submodularityRatio (maxPenaltyUtility ℓ Ξ θ_p) U k`. -/
theorem le_submodularityRatio_maxPenaltyUtility {Θ D : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] [Fintype D] [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) (θ_p : Θ)
    (U : Finset D) (k : ℕ) :
    penaltyRatio Ξ ≤ submodularityRatio (maxPenaltyUtility ℓ Ξ θ_p) U k :=
  (maxPenaltyUtility_mono hℓ Ξ θ_p).le_submodularityRatio_of_hasSubmodularityRatio
    (hasSubmodularityRatio_maxPenaltyUtility hℓ hΞ θ_p) (penaltyRatio_le_one hΞ) U k

/-- Degenerate `[Subsingleton Θ]` case: `maxPenaltyUtility ℓ Ξ θ_p` is constant, hence submodular
with global submodularity ratio `1`. -/
theorem maxPenaltyUtility_submodular_of_subsingleton {Θ D : Type*} [Fintype Θ] [Subsingleton Θ]
    [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (θ_p : Θ) :
    TauCeti.IsSubmodular (maxPenaltyUtility ℓ Ξ θ_p) ∧
      HasSubmodularityRatio (maxPenaltyUtility ℓ Ξ θ_p) 1 := by
  have hconst : maxPenaltyUtility ℓ Ξ θ_p = fun _ ↦ 1 - Ξ θ_p θ_p := by
    ext I
    obtain ⟨θ_i, _, hmax⟩ := exists_mem_eq_maxMisclassPenalty ℓ Ξ θ_p I
    rw [maxPenaltyUtility_def, hmax, Subsingleton.elim θ_i θ_p]
  rw [hconst]
  exact ⟨TauCeti.isSubmodular_const _, (TauCeti.isSubmodular_const _).hasSubmodularityRatio_one⟩

/-- Closure under truncation: `mcisTruncatedUtility ℓ Ξ R θ_p` satisfies `HasSubmodularityRatio`
with parameter `penaltyRatio Ξ`. -/
theorem hasSubmodularityRatio_mcisTruncatedUtility {Θ D : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) (R : Θ → ℝ) (θ_p : Θ) :
    HasSubmodularityRatio (mcisTruncatedUtility ℓ Ξ R θ_p) (penaltyRatio Ξ) := by
  have heq : mcisTruncatedUtility ℓ Ξ R θ_p =
      fun S ↦ min (maxPenaltyUtility ℓ Ξ θ_p S) (1 - R θ_p) :=
    funext (mcisTruncatedUtility_def ℓ Ξ R θ_p)
  rw [heq]
  exact (hasSubmodularityRatio_maxPenaltyUtility hℓ hΞ θ_p).min_const
    (maxPenaltyUtility_mono hℓ Ξ θ_p) (penaltyRatio_pos hΞ).le (penaltyRatio_le_one hΞ)
    (1 - R θ_p)

/-- Closure for MCIS cover objective: `mcisCoverObj ℓ Ξ R` satisfies `HasSubmodularityRatio`
with parameter `penaltyRatio Ξ`. -/
theorem hasSubmodularityRatio_mcisCoverObj {Θ D : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) (R : Θ → ℝ) :
    HasSubmodularityRatio (mcisCoverObj ℓ Ξ R) (penaltyRatio Ξ) := by
  have heq : mcisCoverObj ℓ Ξ R = fun S ↦ ∑ θ_p : Θ, mcisTruncatedUtility ℓ Ξ R θ_p S :=
    funext (mcisCoverObj_def ℓ Ξ R)
  rw [heq]
  exact HasSubmodularityRatio.sum (Finset.univ : Finset Θ)
    (fun θ_p S ↦ mcisTruncatedUtility ℓ Ξ R θ_p S)
    fun θ_p _ ↦ hasSubmodularityRatio_mcisTruncatedUtility hℓ hΞ R θ_p

/-- Lower bound on `submodularityRatio (mcisCoverObj ℓ Ξ R) U k` for all `U` and `k`. -/
theorem le_submodularityRatio_mcisCoverObj {Θ D : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] [Fintype D] [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) (R : Θ → ℝ)
    (U : Finset D) (k : ℕ) :
    penaltyRatio Ξ ≤ submodularityRatio (mcisCoverObj ℓ Ξ R) U k :=
  (mcisCoverObj_mono hℓ Ξ R).le_submodularityRatio_of_hasSubmodularityRatio
    (hasSubmodularityRatio_mcisCoverObj hℓ hΞ R) (penaltyRatio_le_one hΞ) U k

/-- Under positive source likelihoods, `mpisUtility ℓ Ξ` ($\Lambda$) is monotone non-decreasing in
`I`. -/
theorem mpisUtility_mono {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (Ξ : Matrix Θ Θ ℝ) :
    Monotone (mpisUtility ℓ Ξ) := by
  intro _ _ hIJ
  rw [mpisUtility_def, mpisUtility_def]
  exact Finset.sum_le_sum fun θ_p _ ↦ maxPenaltyUtility_mono hℓ Ξ θ_p hIJ

/-- Closure for MPIS utility objective $\Lambda$: `mpisUtility ℓ Ξ` satisfies
`HasSubmodularityRatio` with parameter `penaltyRatio Ξ`. -/
theorem hasSubmodularityRatio_mpisUtility {Θ D : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) :
    HasSubmodularityRatio (mpisUtility ℓ Ξ) (penaltyRatio Ξ) := by
  have heq : mpisUtility ℓ Ξ = fun S ↦ ∑ θ_p : Θ, maxPenaltyUtility ℓ Ξ θ_p S :=
    funext (mpisUtility_def ℓ Ξ)
  rw [heq]
  exact HasSubmodularityRatio.sum (Finset.univ : Finset Θ)
    (fun θ_p S ↦ maxPenaltyUtility ℓ Ξ θ_p S)
    fun θ_p _ ↦ hasSubmodularityRatio_maxPenaltyUtility hℓ hΞ θ_p

/-- Lower bound on `submodularityRatio (mpisUtility ℓ Ξ) U k` for all `U` and `k`. -/
theorem le_submodularityRatio_mpisUtility {Θ D : Type*} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] [Fintype D] [DecidableEq D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) (U : Finset D) (k : ℕ) :
    penaltyRatio Ξ ≤ submodularityRatio (mpisUtility ℓ Ξ) U k :=
  (mpisUtility_mono hℓ Ξ).le_submodularityRatio_of_hasSubmodularityRatio
    (hasSubmodularityRatio_mpisUtility hℓ hΞ) (penaltyRatio_le_one hΞ) U k

end WeakSubmodularity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def twoPointPMF (p : ℝ≥0∞) (hp : p ≤ 1) : PMF (Fin 2) :=
  ⟨fun x ↦ if x = 0 then p else 1 - p, by
    have hsum : ∑ x : Fin 2, (if x = 0 then p else 1 - p) = 1 := by
      rw [Fin.sum_univ_two]
      simp [add_tsub_cancel_of_le hp]
    simpa [hsum] using hasSum_fintype (fun x : Fin 2 ↦ if x = 0 then p else 1 - p)⟩

private lemma twoPointPMF_apply (p : ℝ≥0∞) (hp : p ≤ 1) (x : Fin 2) :
    twoPointPMF p hp x = if x = 0 then p else 1 - p :=
  rfl

/-- For any nonempty finite hypothesis type `Θ` and any matrix `Ξ : Matrix Θ Θ ℝ` (even when
`IsPenaltyMatrix Ξ ∧ HasDistinctRowPenalties Ξ`), minimizing `|Ξ p i - Ξ p j|` over all triples
`(p, i, j) ∈ Θ × Θ × Θ` without restricting to `i ≠ j` evaluates to `0` on the diagonal `i = j`. -/
theorem unrestricted_penalty_floor_eq_zero {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    (Ξ : Matrix Θ Θ ℝ) :
    (Finset.univ : Finset (Θ × Θ × Θ)).inf' Finset.univ_nonempty
      (fun x ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2|) = 0 := by
  obtain ⟨p⟩ := ‹Nonempty Θ›
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (fun x : Θ × Θ × Θ ↦ |Ξ x.1 x.2.1 - Ξ x.1 x.2.2|)
      (Finset.mem_univ (p, p, p))).trans (by simp)
  · rw [Finset.le_inf'_iff]
    exact fun x _ ↦ abs_nonneg _

/-- Equality witness on `Fin 2`: there exists a row-stochastic zero-diagonal penalty matrix with
distinct row entries satisfying `penaltyFloor Ξ = 1`, `penaltyCeil Ξ = 1`, and
`penaltyRatio Ξ = 1`. -/
theorem exists_isPenaltyMatrix_penaltyRatio_eq_one :
    ∃ Ξ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPenaltyMatrix Ξ ∧ HasDistinctRowPenalties Ξ ∧
        penaltyFloor Ξ = 1 ∧ penaltyCeil Ξ = 1 ∧ penaltyRatio Ξ = 1 := by
  let Ξ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hfloor : penaltyFloor Ξ = 1 := by
    refine le_antisymm ?_ ?_
    · exact (penaltyFloor_le Ξ 0 (i := 0) (j := 1) (by decide)).trans (by simp [Ξ])
    · rw [le_penaltyFloor_iff]
      intro p i j hij
      fin_cases p <;> fin_cases i <;> fin_cases j <;> simp_all [Ξ]
  have hceil : penaltyCeil Ξ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [penaltyCeil_le_iff]
      intro p i j
      fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [Ξ]
    · exact (by simp [Ξ] : (1 : ℝ) ≤ |Ξ 0 0 - Ξ 0 1|).trans (le_penaltyCeil Ξ 0 0 1)
  refine ⟨Ξ, ?_, ?_, hfloor, hceil, ?_⟩
  · refine isPenaltyMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Ξ]
    · fin_cases i <;> simp [Ξ, Fin.sum_univ_two]
    · simp [Ξ]
  · intro p i j hij
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp_all [Ξ]
  · rw [penaltyRatio_def, hfloor, hceil, div_one]

/-- Non-degenerate `Fin 3` joint non-vacuity witness: positive source likelihoods on `Fin 2`, a
row-stochastic zero-diagonal penalty matrix with distinct row entries satisfying
`penaltyRatio Ξ < 1`, and feasible MCIS/MPIS parameters. -/
theorem exists_mcis_mpis_weakSubmodular_witness :
    ∃ (Ξ : Matrix (Fin 3) (Fin 3) ℝ) (ℓ : (i : Fin 2) → Fin 3 → PMF (Fin 2)) (R : Fin 3 → ℝ),
      IsPenaltyMatrix Ξ ∧ HasDistinctRowPenalties Ξ ∧
        (∀ i θ x, 0 < (ℓ i θ x).toReal) ∧
        (∀ θ, 0 ≤ R θ ∧ R θ ≤ 1) ∧
        IsMCISFeasible ℓ Ξ R Finset.univ ∧
        0 < penaltyRatio Ξ ∧ penaltyRatio Ξ < 1 := by
  let Ξ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 1 / 3 else 2 / 3
  let ℓ : (i : Fin 2) → Fin 3 → PMF (Fin 2) := fun _ _ ↦
    twoPointPMF (1 / 2 : ℝ≥0∞) (by norm_num)
  have hΞ : IsPenaltyMatrix Ξ := by
    refine isPenaltyMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Ξ] <;> norm_num
    · fin_cases i <;> simp [Ξ, Fin.sum_univ_three] <;> norm_num
    · simp [Ξ]
  have hdist : HasDistinctRowPenalties Ξ := by
    intro p i j hij
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp_all [Ξ] <;> norm_num
  have hℓ : ∀ (i : Fin 2) (θ : Fin 3) (x : Fin 2), 0 < (ℓ i θ x).toReal := by
    intro i θ x
    fin_cases x <;> simp [ℓ, twoPointPMF_apply]
  have hfloor : penaltyFloor Ξ ≤ 1 / 3 :=
    (penaltyFloor_le Ξ 0 (i := 0) (j := 1) (by decide)).trans (by simp [Ξ])
  have hceil : 2 / 3 ≤ penaltyCeil Ξ :=
    (by simp [Ξ]; norm_num : (2 / 3 : ℝ) ≤ |Ξ 0 0 - Ξ 0 2|).trans (le_penaltyCeil Ξ 0 0 2)
  have hrat_lt : penaltyRatio Ξ < 1 := by
    rw [penaltyRatio_def, div_lt_one (penaltyCeil_pos_of_distinct hdist)]
    linarith
  refine ⟨Ξ, ℓ, fun _ ↦ 1, hΞ, hdist, hℓ, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun θ_p ↦ maxMisclassPenalty_le_one ℓ hΞ θ_p Finset.univ,
    penaltyRatio_pos hdist, hrat_lt⟩

end Witnesses

end Papers.arxiv_2405_10930
