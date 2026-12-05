module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin
Schmidt, "Mixed-Integer Linear Optimization for Cardinality-Constrained Random
Forests", arXiv:2405.09832 (2024-05-16), https://arxiv.org/abs/2405.09832.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2405_09832/README.md. -/

public import Papers.arxiv_2405_09832.Preprocessing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branching Priorities and `p-C^2RF` Algorithm

Formalization of Section 4 of Burgard, Pinheiro, and Schmidt (`arXiv:2405.09832`):

1. **Branching priorities**: mean tree vote `treeVoteMean`, branching score `branchingScore`,
   and 1-based sorting rank `branchingPriority`, including bounds `[0, 1]`, unanimity
   characterization, rank bounds `[1, |ι|]`, strict monotonicity, and tie invariance.
2. **Two-stage quotient compression and reduced MILP**: simultaneous column (point) and row
   (tree) equivalence-class compression with multiplicity weights `w`, `v`, fixed variable sets
   `KPos`, `KNeg`, partition identities (`fixedPosWeight_eq_card`, `fixedNegWeight_eq_card`,
   `fixedPosWeight_add_fixedNegWeight_add_free`), reduced MILP feasibility/optimality
   (`IsFeasibleReducedC2RF`, `IsOptimalReducedC2RF`), and lifting maps (`expandRowWeights`,
   `liftColBinary`).
3. **Exact equivalence of repaired Algorithm 1**: exact feasibility and optimality equivalence
   between `(P1)` and Algorithm 1 under the repaired residual target
   `repairedLambdaBar lam beta = max 0 (lam - beta)` and deviation bound `repairedEtaBar`,
   covering both `beta ≤ lam` and `lam < beta`.
4. **Counterexample for printed `algorithm.tex:31` and intended-domain witness**: a concrete
   standing-assumption counterexample showing that `printedLambdaBar lam beta = min 0 (lam - beta)`
   yields an optimal reduced solution whose lift is infeasible for `(P1)`, together with a
   non-degenerate witness exercising column compression, row compression, variable fixing, and
   branching priorities simultaneously.

## Main declarations

- **Branching priorities**: `treeVoteMean`, `branchingScore`, `branchingPriority`,
  `branchingScore_nonneg`, `branchingScore_le_one`, `branchingScore_eq_one_of_unanimous`,
  `branchingScore_eq_of_treeCol_eq`, `one_le_branchingPriority`, `branchingPriority_le_card`,
  `branchingPriority_strictMono_of_lt`, `branchingPriority_congr_of_eq`.
- **Two-stage quotient compression**: `fixedPosWeight`, `fixedNegWeight`, `sum_colWeights_eq`,
  `sum_rowWeights_eq`, `fixedPosWeight_eq_card`, `fixedNegWeight_eq_card`,
  `fixedPosWeight_add_fixedNegWeight_add_free`, `compressedVote`, `IsFeasibleReducedC2RF`,
  `IsOptimalReducedC2RF`, `expandRowWeights`, `liftColBinary`.
- **Repaired Algorithm 1 equivalence**: `repairedLambdaBar`, `repairedEtaBar`,
  `IsFeasibleReducedC2RF.isFeasibleC2RF_of_le`, `IsFeasibleC2RF.exists_isFeasibleReducedC2RF_of_le`,
  `isFeasibleC2RF_iff_exists_isFeasibleReducedC2RF_of_le`,
  `isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_le`,
  `isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_gt`.
- **Counterexample and witness**: `printedLambdaBar`, `printedEtaBar`,
  `exists_counterexample_printed_algorithm1`, `exists_pc2rf_nontrivial_witness`.

## Source correspondence

Corresponds to `branching-prio.tex`,
`algorithm.tex`, and
`preprocessing.tex` (lines 271–281).

## Formalization Notes

In `algorithm.tex` line 31, Step `\label{algo:step18}` prints
`\bar{\lambda} = \min\{0, \lambda - \beta\}`, whereas `preprocessing.tex` lines 271–281
specify `\bar{\lambda} = 0` when `\beta \geq \lambda` and `\bar{\lambda} = \lambda - \beta`
when `\beta < \lambda`, i.e. `\bar{\lambda} = \max\{0, \lambda - \beta\}`. Theorem
`exists_counterexample_printed_algorithm1` establishes that the printed `\min` formula fails
even on a `1 × 1` sign-entry matrix with `0 < \ell < u` and `\lambda = 1`.
-/

public section

namespace Papers.arxiv_2405_09832

open Optimization

/-! ### Branching priorities -/

section BranchingPriorities

/-- Mean tree vote `(∑ j, R j i) / t` of unlabeled point `i` across all `t` trees. -/
@[expose] noncomputable def treeVoteMean {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) : ℝ :=
  majorityVoteScore R i / (t : ℝ)

lemma treeVoteMean_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    treeVoteMean R i = majorityVoteScore R i / (t : ℝ) := rfl

@[simp, grind =]
lemma treeVoteMean_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    treeVoteMean R i = majorityVoteScore R i / (t : ℝ) := rfl

/-- Branching score `θ_i = |mean(r_i)|` measuring the absolute margin of agreement among trees
on unlabeled point `i`. -/
@[expose] noncomputable def branchingScore {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ)
    (i : Fin m) : ℝ :=
  |treeVoteMean R i|

lemma branchingScore_def {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    branchingScore R i = |treeVoteMean R i| := rfl

@[simp, grind =]
lemma branchingScore_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    branchingScore R i = |treeVoteMean R i| := rfl

/-- 1-based branching priority `ξ_i = 1 + |{k : θ_k < θ_i}|`, giving the position of `θ_i` in
the increasingly sorted scores `θ`. -/
@[expose] noncomputable def branchingPriority {ι : Type*} [Fintype ι] (θ : ι → ℝ) (i : ι) : ℕ :=
  1 + (@Finset.filter ι (fun k ↦ θ k < θ i) (Classical.decPred _) Finset.univ).card

lemma branchingPriority_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) (i : ι) :
    branchingPriority θ i =
      1 + (@Finset.filter ι (fun k ↦ θ k < θ i) (Classical.decPred _) Finset.univ).card := rfl

@[simp, grind =]
lemma branchingPriority_apply {ι : Type*} [Fintype ι] (θ : ι → ℝ) (i : ι) :
    branchingPriority θ i =
      1 + (@Finset.filter ι (fun k ↦ θ k < θ i) (Classical.decPred _) Finset.univ).card := rfl

/-- The branching score `branchingScore R i` is always nonnegative. -/
theorem branchingScore_nonneg {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    0 ≤ branchingScore R i :=
  abs_nonneg _

/-- For every sign-entry tree classification matrix `R`, `branchingScore R i ≤ 1`. -/
theorem branchingScore_le_one {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    (hR : IsSignMatrix R) (i : Fin m) :
    branchingScore R i ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [branchingScore_apply, treeVoteMean_apply]
  · have htPos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hAbsScore : |majorityVoteScore R i| ≤ (t : ℝ) := by
      rw [majorityVoteScore_apply]
      calc
        |∑ j : Fin t, R j i| ≤ ∑ j : Fin t, |R j i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _j : Fin t, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hR.abs_eq_one j i
        _ = (t : ℝ) := by simp
    rw [branchingScore_apply, treeVoteMean_apply, abs_div, Nat.abs_cast, div_le_one htPos]
    exact hAbsScore

/-- When `0 < t` and all trees assign the same sign (`+1` or `-1`) to point `i`,
`branchingScore R i = 1`. -/
theorem branchingScore_eq_one_of_unanimous {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    {i : Fin m} (ht : 0 < t)
    (hUnan : (∀ j : Fin t, R j i = 1) ∨ (∀ j : Fin t, R j i = -1)) :
    branchingScore R i = 1 := by
  have htNe : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [branchingScore_apply, treeVoteMean_apply, majorityVoteScore_apply]
  rcases hUnan with hPos | hNeg
  · have hSum : ∑ j : Fin t, R j i = (t : ℝ) :=
      (Finset.sum_congr rfl fun j _ ↦ hPos j).trans (by simp)
    rw [hSum, div_self htNe, abs_one]
  · have hSum : ∑ j : Fin t, R j i = -(t : ℝ) :=
      (Finset.sum_congr rfl fun j _ ↦ hNeg j).trans (by simp)
    rw [hSum, neg_div, div_self htNe, abs_neg, abs_one]

/-- Points with identical classification columns share the same branching score. -/
theorem branchingScore_eq_of_treeCol_eq {t m₁ m₂ : ℕ}
    {R₁ : Matrix (Fin t) (Fin m₁) ℝ} {R₂ : Matrix (Fin t) (Fin m₂) ℝ}
    {i₁ : Fin m₁} {i₂ : Fin m₂} (hCol : treeCol R₁ i₁ = treeCol R₂ i₂) :
    branchingScore R₁ i₁ = branchingScore R₂ i₂ := by
  have hScores : majorityVoteScore R₁ i₁ = majorityVoteScore R₂ i₂ := by
    simp only [majorityVoteScore_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrFun hCol j
  simp only [branchingScore_apply, treeVoteMean_apply, hScores]

/-- Every branching priority `branchingPriority θ i` is at least `1`. -/
theorem one_le_branchingPriority {ι : Type*} [Fintype ι] (θ : ι → ℝ) (i : ι) :
    1 ≤ branchingPriority θ i :=
  Nat.le_add_right 1 _

/-- Every branching priority `branchingPriority θ i` is at most `Fintype.card ι`. -/
theorem branchingPriority_le_card {ι : Type*} [Fintype ι] (θ : ι → ℝ) (i : ι) :
    branchingPriority θ i ≤ Fintype.card ι := by
  classical
  let s : Finset ι := @Finset.filter ι (fun k ↦ θ k < θ i) (Classical.decPred _) Finset.univ
  have hSub : s ⊆ Finset.univ.erase i := by
    intro k hk
    have hkLt : θ k < θ i := (Finset.mem_filter.mp hk).2
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ k⟩
    rw [hEq] at hkLt
    exact lt_irrefl _ hkLt
  have hCardErase : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hPosCard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hCardLe : s.card ≤ Fintype.card ι - 1 := (Finset.card_le_card hSub).trans hCardErase.le
  rw [branchingPriority_apply]
  change 1 + s.card ≤ Fintype.card ι
  omega

/-- Strict monotonicity of branching priority:
`θ i < θ k → branchingPriority θ i < branchingPriority θ k`. -/
theorem branchingPriority_strictMono_of_lt {ι : Type*} [Fintype ι] (θ : ι → ℝ) {i k : ι}
    (hik : θ i < θ k) :
    branchingPriority θ i < branchingPriority θ k := by
  let si : Finset ι := @Finset.filter ι (fun r ↦ θ r < θ i) (Classical.decPred _) Finset.univ
  let sk : Finset ι := @Finset.filter ι (fun r ↦ θ r < θ k) (Classical.decPred _) Finset.univ
  have hSSub : si ⊂ sk := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦ ?_, fun hEq ↦ ?_⟩
    · have hrLt : θ r < θ i := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrLt.trans hik⟩
    · have hiMem : i ∈ sk := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩
      rw [← hEq] at hiMem
      exact lt_irrefl _ (Finset.mem_filter.mp hiMem).2
  rw [branchingPriority_apply, branchingPriority_apply]
  exact Nat.add_lt_add_left (Finset.card_lt_card hSSub) 1

/-- Equal branching scores yield equal branching priorities. -/
theorem branchingPriority_congr_of_eq {ι : Type*} [Fintype ι] (θ : ι → ℝ) {i k : ι}
    (hik : θ i = θ k) :
    branchingPriority θ i = branchingPriority θ k := by
  simp only [branchingPriority_apply, hik]

end BranchingPriorities

/-! ### Two-stage quotient compression and reduced MILP -/

section QuotientCompression

/-- Total multiplicity `β = ∑ k ∈ KPos, w k` of compressed columns fixed to `1`. -/
@[expose] def fixedPosWeight {h : ℕ} (w : Fin h → ℕ) (KPos : Finset (Fin h)) : ℕ :=
  ∑ k ∈ KPos, w k

lemma fixedPosWeight_def {h : ℕ} (w : Fin h → ℕ) (KPos : Finset (Fin h)) :
    fixedPosWeight w KPos = ∑ k ∈ KPos, w k := rfl

@[simp, grind =]
lemma fixedPosWeight_apply {h : ℕ} (w : Fin h → ℕ) (KPos : Finset (Fin h)) :
    fixedPosWeight w KPos = ∑ k ∈ KPos, w k := rfl

/-- Total multiplicity `γ = ∑ k ∈ KNeg, w k` of compressed columns fixed to `0`. -/
@[expose] def fixedNegWeight {h : ℕ} (w : Fin h → ℕ) (KNeg : Finset (Fin h)) : ℕ :=
  ∑ k ∈ KNeg, w k

lemma fixedNegWeight_def {h : ℕ} (w : Fin h → ℕ) (KNeg : Finset (Fin h)) :
    fixedNegWeight w KNeg = ∑ k ∈ KNeg, w k := rfl

@[simp, grind =]
lemma fixedNegWeight_apply {h : ℕ} (w : Fin h → ℕ) (KNeg : Finset (Fin h)) :
    fixedNegWeight w KNeg = ∑ k ∈ KNeg, w k := rfl

private lemma card_filter_eq_sum_weight {m h : ℕ} (colClass : Fin m → Fin h) (w : Fin h → ℕ)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (P : Fin m → Prop) [DecidablePred P] (Q : Fin h → Prop) [DecidablePred Q]
    (hPQ : ∀ i : Fin m, P i ↔ Q (colClass i)) :
    (Finset.univ.filter P).card = ∑ k ∈ Finset.univ.filter Q, w k := by
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := colClass)
    (fun _ _ ↦ Finset.mem_univ _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hQk : Q k
  · simp only [hQk, ↓reduceIte, hw k]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hik⟩ ↦ hik, fun hik ↦ ⟨(hPQ i).mpr (hik ▸ hQk), hik⟩⟩
  · simp only [hQk, ↓reduceIte, Finset.card_eq_zero]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hPi, hik⟩
    exact hQk (hik ▸ (hPQ i).mp hPi)

private lemma sum_comp_eq_sum_weight_mul {a b : ℕ} (f : Fin a → Fin b) (w : Fin b → ℕ)
    (hw : ∀ y : Fin b, w y = (Finset.univ.filter fun x ↦ f x = y).card) (g : Fin b → ℝ) :
    ∑ x : Fin a, g (f x) = ∑ y : Fin b, (w y : ℝ) * g y := by
  have hFiber : ∑ y : Fin b, ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), g (f x) =
      ∑ x ∈ Finset.univ, g (f x) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [← hFiber]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hConst : ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), g (f x) =
      ∑ _x ∈ Finset.univ.filter (fun x ↦ f x = y), g y :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hConst, Finset.sum_const, nsmul_eq_mul, hw y]

/-- The column multiplicities `w : Fin h → ℕ` sum to the total number of unlabeled points `m`. -/
theorem sum_colWeights_eq {m h : ℕ} (colClass : Fin m → Fin h) (w : Fin h → ℕ)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card) :
    ∑ k : Fin h, w k = m := by
  have hCard := card_filter_eq_sum_weight colClass w hw (fun _ ↦ True) (fun _ ↦ True)
    (fun _ ↦ Iff.rfl)
  simpa using hCard.symm

/-- The row multiplicities `v : Fin q → ℕ` sum to the total number of decision trees `t`. -/
theorem sum_rowWeights_eq {t q : ℕ} (rowClass : Fin t → Fin q) (v : Fin q → ℕ)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card) :
    ∑ g : Fin q, v g = t :=
  sum_colWeights_eq rowClass v hv

/-- Points with identical classification columns have equal lower variable-fixing scores. -/
theorem varFixLowerScore_eq_of_treeCol_eq {t m₁ m₂ : ℕ}
    {R₁ : Matrix (Fin t) (Fin m₁) ℝ} {R₂ : Matrix (Fin t) (Fin m₂) ℝ}
    (ℓ u : ℝ) {i₁ : Fin m₁} {i₂ : Fin m₂} (hCol : treeCol R₁ i₁ = treeCol R₂ i₂) :
    varFixLowerScore R₁ ℓ u i₁ = varFixLowerScore R₂ ℓ u i₂ := by
  have hNeg : negTreeSet R₁ i₁ = negTreeSet R₂ i₂ := by
    ext j; simp only [mem_negTreeSet_iff]
    rw [show R₁ j i₁ = treeCol R₁ i₁ j from rfl, hCol]
  have hPos : posTreeSet R₁ i₁ = posTreeSet R₂ i₂ := by
    ext j; simp only [mem_posTreeSet_iff]
    rw [show R₁ j i₁ = treeCol R₁ i₁ j from rfl, hCol]
  simp only [varFixLowerScore_apply, hNeg, hPos]

/-- Points with identical classification columns have equal upper variable-fixing scores. -/
theorem varFixUpperScore_eq_of_treeCol_eq {t m₁ m₂ : ℕ}
    {R₁ : Matrix (Fin t) (Fin m₁) ℝ} {R₂ : Matrix (Fin t) (Fin m₂) ℝ}
    (ℓ u : ℝ) {i₁ : Fin m₁} {i₂ : Fin m₂} (hCol : treeCol R₁ i₁ = treeCol R₂ i₂) :
    varFixUpperScore R₁ ℓ u i₁ = varFixUpperScore R₂ ℓ u i₂ := by
  have hNeg : negTreeSet R₁ i₁ = negTreeSet R₂ i₂ := by
    ext j; simp only [mem_negTreeSet_iff]
    rw [show R₁ j i₁ = treeCol R₁ i₁ j from rfl, hCol]
  have hPos : posTreeSet R₁ i₁ = posTreeSet R₂ i₂ := by
    ext j; simp only [mem_posTreeSet_iff]
    rw [show R₁ j i₁ = treeCol R₁ i₁ j from rfl, hCol]
  simp only [varFixUpperScore_apply, hNeg, hPos]

/-- The compressed positive-fixed weight `β = fixedPosWeight w (fixedPosSet Rbar ℓ u)` equals
`(fixedPosSet R ℓ u).card`. -/
theorem fixedPosWeight_eq_card {t m h : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {colClass : Fin m → Fin h} (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    {w : Fin h → ℕ} (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (ℓ u : ℝ) :
    fixedPosWeight w (fixedPosSet Rbar ℓ u) = (fixedPosSet R ℓ u).card := by
  classical
  have hFilterEq : fixedPosSet R ℓ u =
      Finset.univ.filter fun i : Fin m ↦ 1 ≤ varFixLowerScore R ℓ u i := by ext i; simp
  have hBarEq : fixedPosSet Rbar ℓ u =
      Finset.univ.filter fun k : Fin h ↦ 1 ≤ varFixLowerScore Rbar ℓ u k := by ext k; simp
  rw [fixedPosWeight_apply, hBarEq, hFilterEq]
  exact (card_filter_eq_sum_weight colClass w hw _ _ fun i ↦ by
    rw [varFixLowerScore_eq_of_treeCol_eq ℓ u (hCol i)]).symm

/-- The compressed negative-fixed weight `γ = fixedNegWeight w (fixedNegSet Rbar ℓ u)` equals
`(fixedNegSet R ℓ u).card`. -/
theorem fixedNegWeight_eq_card {t m h : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {colClass : Fin m → Fin h} (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    {w : Fin h → ℕ} (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (ℓ u : ℝ) :
    fixedNegWeight w (fixedNegSet Rbar ℓ u) = (fixedNegSet R ℓ u).card := by
  classical
  have hFilterEq : fixedNegSet R ℓ u =
      Finset.univ.filter fun i : Fin m ↦ varFixUpperScore R ℓ u i ≤ -1 := by ext i; simp
  have hBarEq : fixedNegSet Rbar ℓ u =
      Finset.univ.filter fun k : Fin h ↦ varFixUpperScore Rbar ℓ u k ≤ -1 := by ext k; simp
  rw [fixedNegWeight_apply, hBarEq, hFilterEq]
  exact (card_filter_eq_sum_weight colClass w hw _ _ fun i ↦ by
    rw [varFixUpperScore_eq_of_treeCol_eq ℓ u (hCol i)]).symm

/-- Partition identity on compressed column weights: when `ℓ ≤ u`,
`β + γ + ∑ k ∈ freeCols, w k = m` for `KPos = fixedPosSet Rbar ℓ u` and
`KNeg = fixedNegSet Rbar ℓ u`. -/
theorem fixedPosWeight_add_fixedNegWeight_add_free {t m h : ℕ}
    (Rbar : Matrix (Fin t) (Fin h) ℝ) {colClass : Fin m → Fin h} {w : Fin h → ℕ}
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    {ℓ u : ℝ} (hℓu : ℓ ≤ u) :
    fixedPosWeight w (fixedPosSet Rbar ℓ u) + fixedNegWeight w (fixedNegSet Rbar ℓ u) +
      ∑ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u), w k = m := by
  have hDisj := disjoint_fixedPosSet_fixedNegSet Rbar hℓu
  rw [fixedPosWeight_apply, fixedNegWeight_apply, ← Finset.sum_union hDisj,
    add_comm (∑ k ∈ fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u, w k),
    Finset.sum_sdiff (Finset.subset_univ _), sum_colWeights_eq colClass w hw]

/-- Compressed weighted vote `∑ g, α g * (v g * S g k)` on compressed column `k`. -/
@[expose] def compressedVote {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (α : Fin q → ℝ) (k : Fin h) : ℝ :=
  ∑ g : Fin q, α g * ((v g : ℝ) * S g k)

lemma compressedVote_def {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (α : Fin q → ℝ) (k : Fin h) :
    compressedVote v S α k = ∑ g : Fin q, α g * ((v g : ℝ) * S g k) := rfl

@[simp, grind =]
lemma compressedVote_apply {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (α : Fin q → ℝ) (k : Fin h) :
    compressedVote v S α k = ∑ g : Fin q, α g * ((v g : ℝ) * S g k) := rfl

/-- Feasibility predicate for the reduced MILP in Step `\label{algo:step18}` of Algorithm 1
(`p-C^2RF`). -/
@[expose] def IsFeasibleReducedC2RF {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (w : Fin h → ℕ) (KPos KNeg : Finset (Fin h)) (lamBar etaBar ℓ u M : ℝ)
    (α : Fin q → ℝ) (η : ℝ) (zRed : Fin h → ℝ) : Prop :=
  (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), compressedVote v S α k ≤ -1 + zRed k * M) ∧
    (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), 1 - (1 - zRed k) * M ≤ compressedVote v S α k) ∧
    (lamBar - η ≤ ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k ∧
      ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k ≤ lamBar + η) ∧
    (∀ g : Fin q, ℓ ≤ α g ∧ α g ≤ u) ∧
    (0 ≤ η ∧ η ≤ etaBar) ∧
    (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), IsBinary (zRed k))

lemma isFeasibleReducedC2RF_def {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (w : Fin h → ℕ) (KPos KNeg : Finset (Fin h)) (lamBar etaBar ℓ u M : ℝ)
    (α : Fin q → ℝ) (η : ℝ) (zRed : Fin h → ℝ) :
    IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α η zRed =
      ((∀ k ∈ Finset.univ \ (KPos ∪ KNeg), compressedVote v S α k ≤ -1 + zRed k * M) ∧
        (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), 1 - (1 - zRed k) * M ≤ compressedVote v S α k) ∧
        (lamBar - η ≤ ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k ∧
          ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k ≤ lamBar + η) ∧
        (∀ g : Fin q, ℓ ≤ α g ∧ α g ≤ u) ∧
        (0 ≤ η ∧ η ≤ etaBar) ∧
        (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), IsBinary (zRed k))) := rfl

@[simp, grind =]
lemma isFeasibleReducedC2RF_iff {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (w : Fin h → ℕ) (KPos KNeg : Finset (Fin h)) (lamBar etaBar ℓ u M : ℝ)
    (α : Fin q → ℝ) (η : ℝ) (zRed : Fin h → ℝ) :
    IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α η zRed ↔
      (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), compressedVote v S α k ≤ -1 + zRed k * M) ∧
        (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), 1 - (1 - zRed k) * M ≤ compressedVote v S α k) ∧
        (lamBar - η ≤ ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k ∧
          ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k ≤ lamBar + η) ∧
        (∀ g : Fin q, ℓ ≤ α g ∧ α g ≤ u) ∧
        (0 ≤ η ∧ η ≤ etaBar) ∧
        (∀ k ∈ Finset.univ \ (KPos ∪ KNeg), IsBinary (zRed k)) := Iff.rfl

/-- Optimality predicate for the reduced MILP in Step `\label{algo:step18}` of Algorithm 1. -/
@[expose] def IsOptimalReducedC2RF {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (w : Fin h → ℕ) (KPos KNeg : Finset (Fin h)) (lamBar etaBar ℓ u M : ℝ)
    (α : Fin q → ℝ) (η : ℝ) (zRed : Fin h → ℝ) : Prop :=
  IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α η zRed ∧
    ∀ α' η' zRed', IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α' η' zRed' → η ≤ η'

lemma isOptimalReducedC2RF_def {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (w : Fin h → ℕ) (KPos KNeg : Finset (Fin h)) (lamBar etaBar ℓ u M : ℝ)
    (α : Fin q → ℝ) (η : ℝ) (zRed : Fin h → ℝ) :
    IsOptimalReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α η zRed =
      (IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α η zRed ∧
        ∀ α' η' zRed',
          IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α' η' zRed' → η ≤ η') := rfl

@[simp, grind =]
lemma isOptimalReducedC2RF_iff {q h : ℕ} (v : Fin q → ℕ) (S : Matrix (Fin q) (Fin h) ℝ)
    (w : Fin h → ℕ) (KPos KNeg : Finset (Fin h)) (lamBar etaBar ℓ u M : ℝ)
    (α : Fin q → ℝ) (η : ℝ) (zRed : Fin h → ℝ) :
    IsOptimalReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α η zRed ↔
      IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α η zRed ∧
        ∀ α' η' zRed',
          IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M α' η' zRed' → η ≤ η' := Iff.rfl

/-- Lift reduced tree weights `α : Fin q → ℝ` back to full tree weights `Fin t → ℝ` along
`rowClass : Fin t → Fin q`. -/
@[expose] def expandRowWeights {t q : ℕ} (rowClass : Fin t → Fin q) (α : Fin q → ℝ)
    (j : Fin t) : ℝ :=
  α (rowClass j)

lemma expandRowWeights_def {t q : ℕ} (rowClass : Fin t → Fin q) (α : Fin q → ℝ) (j : Fin t) :
    expandRowWeights rowClass α j = α (rowClass j) := rfl

@[simp, grind =]
lemma expandRowWeights_apply {t q : ℕ} (rowClass : Fin t → Fin q) (α : Fin q → ℝ) (j : Fin t) :
    expandRowWeights rowClass α j = α (rowClass j) := rfl

/-- Lift reduced free binary variables `zRed : Fin h → ℝ` back to full binary decisions
`Fin m → ℝ` by setting `1` on `KPos`, `0` on `KNeg`, and `zRed (colClass i)` otherwise. -/
@[expose] def liftColBinary {m h : ℕ} (colClass : Fin m → Fin h) (KPos KNeg : Finset (Fin h))
    (zRed : Fin h → ℝ) (i : Fin m) : ℝ :=
  if colClass i ∈ KPos then 1 else if colClass i ∈ KNeg then 0 else zRed (colClass i)

lemma liftColBinary_def {m h : ℕ} (colClass : Fin m → Fin h) (KPos KNeg : Finset (Fin h))
    (zRed : Fin h → ℝ) (i : Fin m) :
    liftColBinary colClass KPos KNeg zRed i =
      if colClass i ∈ KPos then 1 else if colClass i ∈ KNeg then 0 else zRed (colClass i) := rfl

@[simp, grind =]
lemma liftColBinary_apply {m h : ℕ} (colClass : Fin m → Fin h) (KPos KNeg : Finset (Fin h))
    (zRed : Fin h → ℝ) (i : Fin m) :
    liftColBinary colClass KPos KNeg zRed i =
      if colClass i ∈ KPos then 1 else if colClass i ∈ KNeg then 0 else zRed (colClass i) := rfl

end QuotientCompression

/-! ### Exact equivalence of repaired Algorithm 1 -/

section RepairedAlgorithm

/-- Repaired residual positive-class target `\bar{\lambda} = \max\{0, \lambda - \beta\}`
(`0` when `beta ≥ lam`, `lam - beta` when `beta < lam`). -/
@[expose] def repairedLambdaBar (lam beta : ℕ) : ℝ :=
  max 0 ((lam : ℝ) - (beta : ℝ))

lemma repairedLambdaBar_def (lam beta : ℕ) :
    repairedLambdaBar lam beta = max 0 ((lam : ℝ) - (beta : ℝ)) := rfl

@[simp, grind =]
lemma repairedLambdaBar_apply (lam beta : ℕ) :
    repairedLambdaBar lam beta = max 0 ((lam : ℝ) - (beta : ℝ)) := rfl

/-- When `beta ≤ lam`, `repairedLambdaBar lam beta = lam - beta`. -/
theorem repairedLambdaBar_of_le {lam beta : ℕ} (h : beta ≤ lam) :
    repairedLambdaBar lam beta = (lam : ℝ) - (beta : ℝ) := by
  have hLe : (beta : ℝ) ≤ (lam : ℝ) := Nat.cast_le.mpr h
  rw [repairedLambdaBar_apply, max_eq_right (by linarith)]

/-- When `lam < beta`, `repairedLambdaBar lam beta = 0`. -/
theorem repairedLambdaBar_of_gt {lam beta : ℕ} (h : lam < beta) :
    repairedLambdaBar lam beta = 0 := by
  have hLt : (lam : ℝ) < (beta : ℝ) := Nat.cast_lt.mpr h
  rw [repairedLambdaBar_apply, max_eq_left (by linarith)]

/-- Repaired deviation upper bound
`\bar{\eta} = \max\{\bar{\lambda}, m - \beta - \gamma - \bar{\lambda}\}`. -/
@[expose] def repairedEtaBar (m lam beta gamma : ℕ) : ℝ :=
  max (repairedLambdaBar lam beta)
    ((m : ℝ) - (beta : ℝ) - (gamma : ℝ) - repairedLambdaBar lam beta)

lemma repairedEtaBar_def (m lam beta gamma : ℕ) :
    repairedEtaBar m lam beta gamma =
      max (repairedLambdaBar lam beta)
        ((m : ℝ) - (beta : ℝ) - (gamma : ℝ) - repairedLambdaBar lam beta) := rfl

@[simp, grind =]
lemma repairedEtaBar_apply (m lam beta gamma : ℕ) :
    repairedEtaBar m lam beta gamma =
      max (repairedLambdaBar lam beta)
        ((m : ℝ) - (beta : ℝ) - (gamma : ℝ) - repairedLambdaBar lam beta) := rfl

/-- `repairedEtaBar m lam beta gamma` is nonnegative. -/
theorem repairedEtaBar_nonneg (m lam beta gamma : ℕ) :
    0 ≤ repairedEtaBar m lam beta gamma :=
  (le_max_left 0 _).trans (le_max_left _ _)

/-- When `beta ≤ lam` and `beta + gamma ≤ m`,
`repairedEtaBar m lam beta gamma ≤ etaUpperBound m lam`. -/
theorem repairedEtaBar_le_etaUpperBound {m lam beta gamma : ℕ}
    (hBeta : beta ≤ lam) (hSum : beta + gamma ≤ m) :
    repairedEtaBar m lam beta gamma ≤ etaUpperBound m lam := by
  have hBetaCast : (beta : ℝ) ≤ (lam : ℝ) := Nat.cast_le.mpr hBeta
  have hGammaCast : (0 : ℝ) ≤ (gamma : ℝ) := Nat.cast_nonneg gamma
  have hSumCast : (beta : ℝ) + (gamma : ℝ) ≤ (m : ℝ) := by exact_mod_cast hSum
  rw [repairedEtaBar_apply, repairedLambdaBar_of_le hBeta, etaUpperBound_apply]
  exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_right (by linarith))

private lemma dotProduct_expandRowWeights_eq_compressedVote {t m h q : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {v : Fin q → ℕ}
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    (αRed : Fin q → ℝ) (i : Fin m) :
    dotProduct (expandRowWeights rowClass αRed) (treeCol R i) =
      compressedVote v S αRed (colClass i) := by
  have hEntries : ∀ j : Fin t,
      expandRowWeights rowClass αRed j * treeCol R i j =
        αRed (rowClass j) * S (rowClass j) (colClass i) := by
    intro j
    have hEntry : R j i = S (rowClass j) (colClass i) := by
      rw [show R j i = treeCol R i j from rfl, hCol i]
      exact hRow j (colClass i)
    change expandRowWeights rowClass αRed j * R j i = _
    simp only [expandRowWeights_apply, hEntry]
  change ∑ j : Fin t, expandRowWeights rowClass αRed j * treeCol R i j = _
  rw [Finset.sum_congr rfl fun j _ ↦ hEntries j,
    sum_comp_eq_sum_weight_mul rowClass v hv (fun g ↦ αRed g * S g (colClass i)),
    compressedVote_apply]
  refine Finset.sum_congr rfl fun g _ ↦ by ring

private lemma sum_liftColBinary_eq {m h : ℕ}
    {colClass : Fin m → Fin h} {w : Fin h → ℕ}
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    {KPos KNeg : Finset (Fin h)} (hDisj : Disjoint KPos KNeg) (zRed : Fin h → ℝ) :
    ∑ i : Fin m, liftColBinary colClass KPos KNeg zRed i =
      (fixedPosWeight w KPos : ℝ) +
        ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k := by
  let f : Fin h → ℝ := fun k ↦ if k ∈ KPos then 1 else if k ∈ KNeg then 0 else zRed k
  have hComp : ∑ i : Fin m, liftColBinary colClass KPos KNeg zRed i =
      ∑ i : Fin m, f (colClass i) := Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hComp, sum_comp_eq_sum_weight_mul colClass w hw f,
    ← Finset.sum_sdiff (Finset.subset_univ (KPos ∪ KNeg)), Finset.sum_union hDisj]
  have hPos : ∑ k ∈ KPos, (w k : ℝ) * f k = (fixedPosWeight w KPos : ℝ) := by
    rw [fixedPosWeight_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [f, hk]
  have hNeg : ∑ k ∈ KNeg, (w k : ℝ) * f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [f, hk, Finset.disjoint_right.mp hDisj hk]
  have hFree : ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * f k =
      ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkNot : k ∉ KPos ∪ KNeg := (Finset.mem_sdiff.mp hk).2
    dsimp only [f]
    split_ifs with hPos hNeg
    · exact absurd (Finset.mem_union_left _ hPos) hkNot
    · exact absurd (Finset.mem_union_right _ hNeg) hkNot
    · rfl
  rw [hPos, hNeg, hFree]
  ring

private lemma liftColBinary_isBinaryVec {m h : ℕ}
    (colClass : Fin m → Fin h) (KPos KNeg : Finset (Fin h)) {zRed : Fin h → ℝ}
    (hzRed : ∀ k ∈ Finset.univ \ (KPos ∪ KNeg), IsBinary (zRed k)) :
    IsBinaryVec (liftColBinary colClass KPos KNeg zRed) := by
  intro i
  rw [liftColBinary_apply]
  split_ifs with hPos hNeg
  · exact isBinary_one
  · exact isBinary_zero
  · exact hzRed (colClass i) (by simp [hPos, hNeg])

private lemma lifted_margins_of_reduced {t m h q : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {v : Fin q → ℕ}
    (hR : IsSignMatrix R)
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    {ℓ u M : ℝ} (hℓ : 0 ≤ ℓ) (hM : validBigM t u ≤ M)
    {αRed : Fin q → ℝ} (hAlphaRed : ∀ g : Fin q, ℓ ≤ αRed g ∧ αRed g ≤ u)
    {zRed : Fin h → ℝ}
    (hUpRed : ∀ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u),
      compressedVote v S αRed k ≤ -1 + zRed k * M)
    (hLoRed : ∀ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u),
      1 - (1 - zRed k) * M ≤ compressedVote v S αRed k) :
    (∀ i : Fin m, dotProduct (expandRowWeights rowClass αRed) (treeCol R i) ≤
        -1 + liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed i * M) ∧
      (∀ i : Fin m,
        1 - (1 - liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed i) * M ≤
          dotProduct (expandRowWeights rowClass αRed) (treeCol R i)) := by
  have hAlpha : ∀ j : Fin t,
      ℓ ≤ expandRowWeights rowClass αRed j ∧ expandRowWeights rowClass αRed j ≤ u :=
    fun j ↦ hAlphaRed (rowClass j)
  rw [validBigM_apply] at hM
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [liftColBinary_apply]
    split_ifs with hPos hNeg
    · have hHi := dotProduct_treeCol_le_mul hR hℓ hAlpha i; linarith
    · rw [mem_fixedNegSet_iff, ← varFixUpperScore_eq_of_treeCol_eq ℓ u (hCol i)] at hNeg
      have hUp := (hR.dotProduct_le_varFixUpperScore hAlpha i).trans hNeg; linarith
    · rw [dotProduct_expandRowWeights_eq_compressedVote hCol hRow hv αRed i]
      exact hUpRed (colClass i) (by simp [hPos, hNeg])
  · rw [liftColBinary_apply]
    split_ifs with hPos hNeg
    · rw [mem_fixedPosSet_iff, ← varFixLowerScore_eq_of_treeCol_eq ℓ u (hCol i)] at hPos
      have hLo := hPos.trans (hR.varFixLowerScore_le_dotProduct hAlpha i); linarith
    · have hLo := neg_mul_le_dotProduct_treeCol hR hℓ hAlpha i; linarith
    · rw [dotProduct_expandRowWeights_eq_compressedVote hCol hRow hv αRed i]
      exact hLoRed (colClass i) (by simp [hPos, hNeg])

private lemma free_weighted_sum_bounds {t m h : ℕ}
    (Rbar : Matrix (Fin t) (Fin h) ℝ) {colClass : Fin m → Fin h} {w : Fin h → ℕ}
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    {ℓ u : ℝ} (hℓu : ℓ ≤ u) {zRed : Fin h → ℝ}
    (hzRed : ∀ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u), IsBinary (zRed k)) :
    0 ≤ ∑ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u), (w k : ℝ) * zRed k ∧
      ∑ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u), (w k : ℝ) * zRed k ≤
        (m : ℝ) - (fixedPosWeight w (fixedPosSet Rbar ℓ u) : ℝ) -
          (fixedNegWeight w (fixedNegSet Rbar ℓ u) : ℝ) := by
  let freeCols := Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u)
  refine ⟨Finset.sum_nonneg fun k hk ↦ mul_nonneg (Nat.cast_nonneg _) (hzRed k hk).nonneg, ?_⟩
  have hLeSum : ∑ k ∈ freeCols, (w k : ℝ) * zRed k ≤ ∑ k ∈ freeCols, (w k : ℝ) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    simpa using mul_le_mul_of_nonneg_left (hzRed k hk).le_one (Nat.cast_nonneg (w k))
  have hPartCast : (fixedPosWeight w (fixedPosSet Rbar ℓ u) : ℝ) +
      (fixedNegWeight w (fixedNegSet Rbar ℓ u) : ℝ) +
      ∑ k ∈ freeCols, (w k : ℝ) = (m : ℝ) := by
    exact_mod_cast fixedPosWeight_add_fixedNegWeight_add_free Rbar hw hℓu
  linarith

private lemma abs_free_sum_sub_le_repairedEtaBar {t m h lam : ℕ}
    (Rbar : Matrix (Fin t) (Fin h) ℝ) {colClass : Fin m → Fin h} {w : Fin h → ℕ}
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    {ℓ u : ℝ} (hℓu : ℓ ≤ u) {zRed : Fin h → ℝ}
    (hzRed : ∀ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u), IsBinary (zRed k)) :
    |(∑ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u), (w k : ℝ) * zRed k) -
        repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))| ≤
      repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
        (fixedNegWeight w (fixedNegSet Rbar ℓ u)) := by
  rcases free_weighted_sum_bounds Rbar hw hℓu hzRed with ⟨hZero, hUpper⟩
  have hLamNonneg : 0 ≤ repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)) :=
    le_max_left 0 _
  have hLeft : repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)) ≤
      repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
        (fixedNegWeight w (fixedNegSet Rbar ℓ u)) :=
    le_max_left _ _
  have hRight : (m : ℝ) - (fixedPosWeight w (fixedPosSet Rbar ℓ u) : ℝ) -
      (fixedNegWeight w (fixedNegSet Rbar ℓ u) : ℝ) -
      repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)) ≤
      repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
        (fixedNegWeight w (fixedNegSet Rbar ℓ u)) :=
    le_max_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma project_reduced_vars {t m h q lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {w : Fin h → ℕ} {v : Fin q → ℕ}
    (hR : IsSignMatrix R)
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (hwPos : ∀ k : Fin h, 0 < w k)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    (hvPos : ∀ g : Fin q, 0 < v g)
    {ℓ u M : ℝ} (hℓu : ℓ ≤ u)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (hFeas : IsFeasibleC2RF R lam ℓ u M α η z) :
    ∃ (αRed : Fin q → ℝ) (zRed : Fin h → ℝ),
      z = liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed ∧
      (∀ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u),
        compressedVote v S αRed k ≤ -1 + zRed k * M) ∧
      (∀ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u),
        1 - (1 - zRed k) * M ≤ compressedVote v S αRed k) ∧
      (∀ g : Fin q, ℓ ≤ αRed g ∧ αRed g ≤ u) ∧
      (∀ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u), IsBinary (zRed k)) ∧
      ∑ i : Fin m, z i = (fixedPosWeight w (fixedPosSet Rbar ℓ u) : ℝ) +
        ∑ k ∈ Finset.univ \ (fixedPosSet Rbar ℓ u ∪ fixedNegSet Rbar ℓ u),
          (w k : ℝ) * zRed k := by
  classical
  let αRed : Fin q → ℝ := fun g ↦
    (∑ j ∈ Finset.univ.filter (fun j ↦ rowClass j = g), α j) / (v g : ℝ)
  have hNonemptyCol : ∀ k : Fin h, (Finset.univ.filter fun i : Fin m ↦ colClass i = k).Nonempty :=
    fun k ↦ Finset.card_pos.mp (by rw [← hw k]; exact hwPos k)
  let repCol : Fin h → Fin m := fun k ↦ (hNonemptyCol k).choose
  have hRepCol : ∀ k : Fin h, colClass (repCol k) = k :=
    fun k ↦ (Finset.mem_filter.mp (hNonemptyCol k).choose_spec).2
  let zRed : Fin h → ℝ := fun k ↦ z (repCol k)
  have hZConst : ∀ i : Fin m, z i = zRed (colClass i) := fun i ↦
    hFeas.eq_of_treeCol_eq (by rw [hCol i, hCol (repCol (colClass i)), hRepCol (colClass i)])
  have hVoteEq : ∀ i : Fin m,
      compressedVote v S αRed (colClass i) = dotProduct α (treeCol R i) := by
    intro i
    rw [compressedVote_apply]
    have hTerm : ∀ g : Fin q, αRed g * ((v g : ℝ) * S g (colClass i)) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ rowClass j = g), α j * R j i := by
      intro g
      have hvNe : (v g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hvPos g).ne'
      dsimp only [αRed]
      rw [← mul_assoc, div_mul_cancel₀ _ hvNe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjg : rowClass j = g := (Finset.mem_filter.mp hj).2
      have hEntry : R j i = S g (colClass i) := by
        rw [show R j i = treeCol R i j from rfl, hCol i]
        change Rbar j (colClass i) = S g (colClass i)
        rw [hRow j (colClass i), hjg]
      rw [hEntry]
    rw [Finset.sum_congr rfl fun g _ ↦ hTerm g]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ α j * R j i)
  have hZLifted :
      z = liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed := by
    ext i
    rw [liftColBinary_apply]
    split_ifs with hPos hNeg
    · rw [mem_fixedPosSet_iff, ← varFixLowerScore_eq_of_treeCol_eq ℓ u (hCol i)] at hPos
      exact hFeas.eq_one_of_one_le_varFixLowerScore hR hPos
    · rw [mem_fixedNegSet_iff, ← varFixUpperScore_eq_of_treeCol_eq ℓ u (hCol i)] at hNeg
      exact hFeas.eq_zero_of_varFixUpperScore_le_neg_one hR hNeg
    · exact hZConst i
  refine ⟨αRed, zRed, hZLifted, ?_, ?_, ?_, fun k _ ↦ hFeas.isBinaryVec (repCol k), ?_⟩
  · intro k _
    have hUp := hFeas.upper_margin (repCol k)
    rw [← hVoteEq (repCol k), hRepCol k] at hUp
    exact hUp
  · intro k _
    have hLo := hFeas.lower_margin (repCol k)
    rw [← hVoteEq (repCol k), hRepCol k] at hLo
    exact hLo
  · intro g
    have hvPosR : (0 : ℝ) < (v g : ℝ) := Nat.cast_pos.mpr (hvPos g)
    have hLoSum : ℓ * (v g : ℝ) ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ rowClass j = g), α j :=
      (by simp [hv g, mul_comm] :
        ℓ * (v g : ℝ) = ∑ _j ∈ Finset.univ.filter (fun j ↦ rowClass j = g), ℓ).trans_le
        (Finset.sum_le_sum fun j _ ↦ (hFeas.weight_bounds j).1)
    have hHiSum : ∑ j ∈ Finset.univ.filter (fun j ↦ rowClass j = g), α j ≤ u * (v g : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ (hFeas.weight_bounds j).2).trans
        (by simp [hv g, mul_comm])
    exact ⟨(le_div_iff₀ hvPosR).mpr hLoSum, (div_le_iff₀ hvPosR).mpr hHiSum⟩
  · conv_lhs => rw [hZLifted]
    exact sum_liftColBinary_eq hw (disjoint_fixedPosSet_fixedNegSet Rbar hℓu) zRed

/-- Lifting a feasible solution of repaired Algorithm 1 when `beta ≤ lam` produces a feasible
solution of `(P1)`. -/
theorem IsFeasibleReducedC2RF.isFeasibleC2RF_of_le {t m h q lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {w : Fin h → ℕ} {v : Fin q → ℕ}
    (hR : IsSignMatrix R)
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    {ℓ u M : ℝ} (hℓ : 0 ≤ ℓ) (hℓu : ℓ ≤ u) (hM : validBigM t u ≤ M)
    (hBeta : fixedPosWeight w (fixedPosSet Rbar ℓ u) ≤ lam)
    {αRed : Fin q → ℝ} {η : ℝ} {zRed : Fin h → ℝ}
    (hFeas : IsFeasibleReducedC2RF v S w (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u)
      (repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)))
      (repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
        (fixedNegWeight w (fixedNegSet Rbar ℓ u)))
      ℓ u M αRed η zRed) :
    IsFeasibleC2RF R lam ℓ u M (expandRowWeights rowClass αRed) η
      (liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed) := by
  rcases hFeas with ⟨hUpRed, hLoRed, hCardRed, hAlphaRed, hEtaRed, hBinRed⟩
  rcases lifted_margins_of_reduced hR hCol hRow hv hℓ hM hAlphaRed hUpRed hLoRed with ⟨hUp, hLo⟩
  have hSum := sum_liftColBinary_eq hw (disjoint_fixedPosSet_fixedNegSet Rbar hℓu) zRed
  have hBetaGammaLe :
      fixedPosWeight w (fixedPosSet Rbar ℓ u) + fixedNegWeight w (fixedNegSet Rbar ℓ u) ≤ m := by
    rw [fixedPosWeight_eq_card hCol hw ℓ u, fixedNegWeight_eq_card hCol hw ℓ u]
    exact card_fixedPosSet_add_card_fixedNegSet_le R hℓu
  refine ⟨hUp, hLo, ?_, fun j ↦ hAlphaRed (rowClass j),
    ⟨hEtaRed.1, hEtaRed.2.trans (repairedEtaBar_le_etaUpperBound hBeta hBetaGammaLe)⟩,
    liftColBinary_isBinaryVec colClass _ _ hBinRed⟩
  rw [repairedLambdaBar_of_le hBeta] at hCardRed
  exact ⟨by linarith [hCardRed.1], by linarith [hCardRed.2]⟩

/-- Projecting a feasible solution `(α, η, z)` of `(P1)` with `η ≤ repairedEtaBar` onto the
two-stage quotient produces a feasible solution `(αRed, η, zRed)` of repaired Algorithm 1 when
`beta ≤ lam`. -/
theorem IsFeasibleC2RF.exists_isFeasibleReducedC2RF_of_le {t m h q lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {w : Fin h → ℕ} {v : Fin q → ℕ}
    (hR : IsSignMatrix R)
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (hwPos : ∀ k : Fin h, 0 < w k)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    (hvPos : ∀ g : Fin q, 0 < v g)
    {ℓ u M : ℝ} (hℓu : ℓ ≤ u)
    (hBeta : fixedPosWeight w (fixedPosSet Rbar ℓ u) ≤ lam)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (hFeas : IsFeasibleC2RF R lam ℓ u M α η z)
    (hEta : η ≤ repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
      (fixedNegWeight w (fixedNegSet Rbar ℓ u))) :
    ∃ (αRed : Fin q → ℝ) (zRed : Fin h → ℝ),
      z = liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed ∧
      IsFeasibleReducedC2RF v S w (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u)
        (repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)))
        (repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
          (fixedNegWeight w (fixedNegSet Rbar ℓ u)))
        ℓ u M αRed η zRed := by
  rcases project_reduced_vars hR hCol hRow hw hwPos hv hvPos hℓu hFeas with
    ⟨αRed, zRed, hZLifted, hUpRed, hLoRed, hAlphaRed, hBinRed, hSumEq⟩
  rcases hFeas.card_bounds with ⟨hCardLo, hCardHi⟩
  refine ⟨αRed, zRed, hZLifted, hUpRed, hLoRed, ?_, hAlphaRed, ⟨hFeas.eta_bounds.1, hEta⟩, hBinRed⟩
  rw [repairedLambdaBar_of_le hBeta]
  exact ⟨by linarith, by linarith⟩

/-- Exact feasibility equivalence between `(P1)` (with `η ≤ repairedEtaBar`) and repaired
Algorithm 1 when `beta ≤ lam`. -/
theorem isFeasibleC2RF_iff_exists_isFeasibleReducedC2RF_of_le {t m h q lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {w : Fin h → ℕ} {v : Fin q → ℕ}
    (hR : IsSignMatrix R)
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (hwPos : ∀ k : Fin h, 0 < w k)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    (hvPos : ∀ g : Fin q, 0 < v g)
    {ℓ u M : ℝ} (hℓ : 0 ≤ ℓ) (hℓu : ℓ ≤ u) (hM : validBigM t u ≤ M)
    (hBeta : fixedPosWeight w (fixedPosSet Rbar ℓ u) ≤ lam)
    (η : ℝ) (z : Fin m → ℝ) :
    (∃ α : Fin t → ℝ, IsFeasibleC2RF R lam ℓ u M α η z ∧
        η ≤ repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
          (fixedNegWeight w (fixedNegSet Rbar ℓ u))) ↔
      ∃ (αRed : Fin q → ℝ) (zRed : Fin h → ℝ),
        z = liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed ∧
        IsFeasibleReducedC2RF v S w (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u)
          (repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)))
          (repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
            (fixedNegWeight w (fixedNegSet Rbar ℓ u)))
          ℓ u M αRed η zRed := by
  constructor
  · rintro ⟨_, hFeas, hEta⟩
    exact hFeas.exists_isFeasibleReducedC2RF_of_le hR hCol hRow hw hwPos hv hvPos hℓu hBeta hEta
  · rintro ⟨αRed, zRed, rfl, hFeasRed⟩
    exact ⟨expandRowWeights rowClass αRed,
      hFeasRed.isFeasibleC2RF_of_le hR hCol hRow hw hv hℓ hℓu hM hBeta, hFeasRed.2.2.2.2.1.2⟩

/-- Exact optimal solution equivalence between `(P1)` and repaired Algorithm 1 when
`beta ≤ lam`. -/
theorem isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_le {t m h q lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {w : Fin h → ℕ} {v : Fin q → ℕ}
    (hR : IsSignMatrix R)
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (hwPos : ∀ k : Fin h, 0 < w k)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    (hvPos : ∀ g : Fin q, 0 < v g)
    {ℓ u M : ℝ} (hℓ : 0 ≤ ℓ) (hℓu : ℓ ≤ u) (hM : validBigM t u ≤ M)
    (hBeta : fixedPosWeight w (fixedPosSet Rbar ℓ u) ≤ lam)
    (η : ℝ) (z : Fin m → ℝ) :
    (∃ α : Fin t → ℝ, IsOptimalC2RF R lam ℓ u M α η z) ↔
      ∃ (αRed : Fin q → ℝ) (zRed : Fin h → ℝ),
        z = liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed ∧
        IsOptimalReducedC2RF v S w (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u)
          (repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)))
          (repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
            (fixedNegWeight w (fixedNegSet Rbar ℓ u)))
          ℓ u M αRed η zRed := by
  let KPos := fixedPosSet Rbar ℓ u
  let KNeg := fixedNegSet Rbar ℓ u
  let lamBar := repairedLambdaBar lam (fixedPosWeight w KPos)
  let etaBar := repairedEtaBar m lam (fixedPosWeight w KPos) (fixedNegWeight w KNeg)
  constructor
  · rintro ⟨α, hOpt⟩
    rcases project_reduced_vars hR hCol hRow hw hwPos hv hvPos hℓu hOpt.1 with
      ⟨αRed, zRed, _, hUpRed, hLoRed, hAlphaRed, hBinRed, _⟩
    let η0 : ℝ :=
      |(∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k) - lamBar|
    have hη0Le : η0 ≤ etaBar := abs_free_sum_sub_le_repairedEtaBar Rbar hw hℓu hBinRed
    have hη0Abs := abs_le.mp (le_rfl :
      |(∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k) - lamBar| ≤ η0)
    have hFeas0 : IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M αRed η0 zRed :=
      ⟨hUpRed, hLoRed, ⟨by linarith [hη0Abs.1], by linarith [hη0Abs.2]⟩,
        hAlphaRed, ⟨abs_nonneg _, hη0Le⟩, hBinRed⟩
    have hEtaLeBar : η ≤ etaBar :=
      (hOpt.2 _ η0 _ (hFeas0.isFeasibleC2RF_of_le hR hCol hRow hw hv hℓ hℓu hM hBeta)).trans hη0Le
    rcases hOpt.1.exists_isFeasibleReducedC2RF_of_le hR hCol hRow hw hwPos hv hvPos hℓu hBeta
      hEtaLeBar with ⟨αRed', zRed', hZ', hFeasRed'⟩
    refine ⟨αRed', zRed', hZ', hFeasRed', fun α'' η'' zRed'' hFeas'' ↦ ?_⟩
    exact hOpt.2 _ η'' _ (hFeas''.isFeasibleC2RF_of_le hR hCol hRow hw hv hℓ hℓu hM hBeta)
  · rintro ⟨αRed, zRed, rfl, hOptRed⟩
    refine ⟨expandRowWeights rowClass αRed,
      hOptRed.1.isFeasibleC2RF_of_le hR hCol hRow hw hv hℓ hℓu hM hBeta,
      fun α' η' z' hFeas' ↦ ?_⟩
    rcases project_reduced_vars hR hCol hRow hw hwPos hv hvPos hℓu hFeas' with
      ⟨αRed', zRed', _, hUp', hLo', hAlpha', hBin', hSum'⟩
    let η'' : ℝ := min η' etaBar
    have hAbs' : |(∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed' k) - lamBar| ≤ η' := by
      rcases hFeas'.card_bounds with ⟨hCardLo, hCardHi⟩
      have hLamBar : lamBar = (lam : ℝ) - (fixedPosWeight w (fixedPosSet Rbar ℓ u) : ℝ) :=
        repairedLambdaBar_of_le hBeta
      exact abs_le.mpr ⟨by rw [hLamBar]; linarith, by rw [hLamBar]; linarith⟩
    have hAbs'' := abs_le.mp (le_min hAbs' (abs_free_sum_sub_le_repairedEtaBar Rbar hw hℓu hBin'))
    have hFeas'' : IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M αRed' η'' zRed' :=
      ⟨hUp', hLo', ⟨by linarith [hAbs''.1], by linarith [hAbs''.2]⟩,
        hAlpha', ⟨le_min hFeas'.eta_bounds.1 (repairedEtaBar_nonneg _ _ _ _), min_le_right _ _⟩,
        hBin'⟩
    exact (hOptRed.2 αRed' η'' zRed' hFeas'').trans (min_le_left _ _)

/-- When `lam < beta` (`beta = (fixedPosSet R ℓ u).card > lam`), every feasible solution
`(α, η, z)` of `(P1)` satisfies `η ≥ beta - lam`. -/
theorem eta_ge_sub_of_isFeasibleC2RF_of_gt {t m lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
    (hR : IsSignMatrix R) (hℓu : ℓ ≤ u)
    (hGt : lam < (fixedPosSet R ℓ u).card)
    {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}
    (hFeas : IsFeasibleC2RF R lam ℓ u M α η z) :
    ((fixedPosSet R ℓ u).card : ℝ) - (lam : ℝ) ≤ η := by
  have hPart := hFeas.sum_z_eq_card_fixedPosSet_add_free hR hℓu
  have hFreeNonneg :
      0 ≤ ∑ i ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u), z i :=
    Finset.sum_nonneg fun i _ ↦ (hFeas.isBinaryVec i).nonneg
  have hCardHi := hFeas.card_bounds.2
  have hGtCast : (lam : ℝ) < ((fixedPosSet R ℓ u).card : ℝ) := Nat.cast_lt.mpr hGt
  linarith

/-- Exact optimal solution equivalence between `(P1)` and repaired Algorithm 1 when
`lam < beta`: `η = (beta - lam) + ηRed` for an optimal `(αRed, ηRed, zRed)` of the reduced
MILP with `repairedLambdaBar lam beta = 0`. -/
theorem isOptimalC2RF_iff_exists_isOptimalReducedC2RF_of_gt {t m h q lam : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} {Rbar : Matrix (Fin t) (Fin h) ℝ}
    {S : Matrix (Fin q) (Fin h) ℝ} {colClass : Fin m → Fin h} {rowClass : Fin t → Fin q}
    {w : Fin h → ℕ} {v : Fin q → ℕ}
    (hR : IsSignMatrix R)
    (hCol : ∀ i : Fin m, treeCol R i = treeCol Rbar (colClass i))
    (hRow : ∀ j : Fin t, ∀ k : Fin h, Rbar j k = S (rowClass j) k)
    (hw : ∀ k : Fin h, w k = (Finset.univ.filter fun i ↦ colClass i = k).card)
    (hwPos : ∀ k : Fin h, 0 < w k)
    (hv : ∀ g : Fin q, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card)
    (hvPos : ∀ g : Fin q, 0 < v g)
    {ℓ u M : ℝ} (hℓ : 0 ≤ ℓ) (hℓu : ℓ ≤ u) (hM : validBigM t u ≤ M)
    (hGt : lam < fixedPosWeight w (fixedPosSet Rbar ℓ u))
    (η : ℝ) (z : Fin m → ℝ) :
    (∃ α : Fin t → ℝ, IsOptimalC2RF R lam ℓ u M α η z) ↔
      ∃ (αRed : Fin q → ℝ) (ηRed : ℝ) (zRed : Fin h → ℝ),
        z = liftColBinary colClass (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u) zRed ∧
        η = ((fixedPosWeight w (fixedPosSet Rbar ℓ u) : ℝ) - (lam : ℝ)) + ηRed ∧
        IsOptimalReducedC2RF v S w (fixedPosSet Rbar ℓ u) (fixedNegSet Rbar ℓ u)
          (repairedLambdaBar lam (fixedPosWeight w (fixedPosSet Rbar ℓ u)))
          (repairedEtaBar m lam (fixedPosWeight w (fixedPosSet Rbar ℓ u))
            (fixedNegWeight w (fixedNegSet Rbar ℓ u)))
          ℓ u M αRed ηRed zRed := by
  let KPos := fixedPosSet Rbar ℓ u
  let KNeg := fixedNegSet Rbar ℓ u
  let beta := fixedPosWeight w KPos
  let gamma := fixedNegWeight w KNeg
  let lamBar := repairedLambdaBar lam beta
  let etaBar := repairedEtaBar m lam beta gamma
  have hBetaPos : beta = (fixedPosSet R ℓ u).card := fixedPosWeight_eq_card hCol hw ℓ u
  have hGammaNeg : gamma = (fixedNegSet R ℓ u).card := fixedNegWeight_eq_card hCol hw ℓ u
  have hBetaGammaLe : beta + gamma ≤ m := by
    rw [hBetaPos, hGammaNeg]; exact card_fixedPosSet_add_card_fixedNegSet_le R hℓu
  have hGtCast : (lam : ℝ) < (beta : ℝ) := Nat.cast_lt.mpr hGt
  have hLamZero : lamBar = 0 := repairedLambdaBar_of_gt hGt
  have hEtaBarEq : etaBar = (m : ℝ) - (beta : ℝ) - (gamma : ℝ) := by
    change repairedEtaBar m lam beta gamma = _
    rw [repairedEtaBar_apply]
    change max lamBar ((m : ℝ) - (beta : ℝ) - (gamma : ℝ) - lamBar) = _
    rw [hLamZero, sub_zero]
    have hDiffNonneg : 0 ≤ (m : ℝ) - (beta : ℝ) - (gamma : ℝ) := by
      have : (beta : ℝ) + (gamma : ℝ) ≤ (m : ℝ) := by exact_mod_cast hBetaGammaLe
      linarith
    exact max_eq_right hDiffNonneg
  have hLiftFeas : ∀ {αRed : Fin q → ℝ} {ηRed : ℝ} {zRed : Fin h → ℝ},
      IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M αRed ηRed zRed →
      IsFeasibleC2RF R lam ℓ u M (expandRowWeights rowClass αRed)
        (((beta : ℝ) - (lam : ℝ)) + ηRed) (liftColBinary colClass KPos KNeg zRed) := by
    intro αRed ηRed zRed hFeasRed
    rcases hFeasRed with ⟨hUpRed, hLoRed, hCardRed, hAlphaRed, hEtaRed, hBinRed⟩
    rcases lifted_margins_of_reduced hR hCol hRow hv hℓ hM hAlphaRed hUpRed hLoRed with ⟨hUp, hLo⟩
    have hSum := sum_liftColBinary_eq hw (disjoint_fixedPosSet_fixedNegSet Rbar hℓu) zRed
    rw [hLamZero] at hCardRed
    rw [hEtaBarEq] at hEtaRed
    have hEtaUpper : ((beta : ℝ) - (lam : ℝ)) + ηRed ≤ etaUpperBound m lam := by
      rw [etaUpperBound_apply]
      have hGammaNonneg : (0 : ℝ) ≤ (gamma : ℝ) := Nat.cast_nonneg gamma
      exact le_max_of_le_right (by linarith [hEtaRed.2])
    refine ⟨hUp, hLo, ?_, fun j ↦ hAlphaRed (rowClass j),
      ⟨by linarith [hEtaRed.1], hEtaUpper⟩,
      liftColBinary_isBinaryVec colClass _ _ hBinRed⟩
    exact ⟨by linarith [hCardRed.1], by linarith [hCardRed.2]⟩
  constructor
  · rintro ⟨α, hOpt⟩
    rcases project_reduced_vars hR hCol hRow hw hwPos hv hvPos hℓu hOpt.1 with
      ⟨αRed, zRed, hZLifted, hUpRed, hLoRed, hAlphaRed, hBinRed, hSumEq⟩
    have hEtaGe : (beta : ℝ) - (lam : ℝ) ≤ η := by
      rw [hBetaPos]
      exact eta_ge_sub_of_isFeasibleC2RF_of_gt hR hℓu (hBetaPos ▸ hGt) hOpt.1
    let ηRed : ℝ := η - ((beta : ℝ) - (lam : ℝ))
    let η0 : ℝ := ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed k
    have hη0Bounds := free_weighted_sum_bounds Rbar hw hℓu hBinRed
    have hFeas0 : IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M αRed η0 zRed := by
      refine ⟨hUpRed, hLoRed, ?_, hAlphaRed, ⟨hη0Bounds.1, ?_⟩, hBinRed⟩
      · rw [hLamZero]; exact ⟨by linarith [hη0Bounds.1], by linarith⟩
      · rw [hEtaBarEq]; exact hη0Bounds.2
    have hEtaLe0 : η ≤ ((beta : ℝ) - (lam : ℝ)) + η0 := hOpt.2 _ _ _ (hLiftFeas hFeas0)
    have hFeasRed : IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M αRed ηRed zRed := by
      refine ⟨hUpRed, hLoRed, ?_, hAlphaRed, ⟨sub_nonneg.mpr hEtaGe, ?_⟩, hBinRed⟩
      · rcases hOpt.1.card_bounds with ⟨_, hCardHi⟩
        rw [hLamZero]
        exact ⟨by linarith [hη0Bounds.1], by linarith⟩
      · rw [hEtaBarEq]; have := hη0Bounds.2; linarith
    refine ⟨αRed, ηRed, zRed, hZLifted, by ring, hFeasRed, fun α'' η'' zRed'' hFeas'' ↦ ?_⟩
    have hOptLe := hOpt.2 _ _ _ (hLiftFeas hFeas'')
    linarith
  · rintro ⟨αRed, ηRed, zRed, rfl, rfl, hOptRed⟩
    refine ⟨expandRowWeights rowClass αRed, hLiftFeas hOptRed.1, fun α' η' z' hFeas' ↦ ?_⟩
    rcases project_reduced_vars hR hCol hRow hw hwPos hv hvPos hℓu hFeas' with
      ⟨αRed', zRed', _, hUp', hLo', hAlpha', hBin', hSum'⟩
    have hEta'Ge : (beta : ℝ) - (lam : ℝ) ≤ η' := by
      rw [hBetaPos]
      exact eta_ge_sub_of_isFeasibleC2RF_of_gt hR hℓu (hBetaPos ▸ hGt) hFeas'
    let ηRed'' : ℝ := min (η' - ((beta : ℝ) - (lam : ℝ))) etaBar
    have hFreeBounds := free_weighted_sum_bounds Rbar hw hℓu hBin'
    have hFreeLeEta' : ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed' k ≤
        η' - ((beta : ℝ) - (lam : ℝ)) := by
      rcases hFeas'.card_bounds with ⟨_, hCardHi⟩; linarith
    have hFreeLeBar : ∑ k ∈ Finset.univ \ (KPos ∪ KNeg), (w k : ℝ) * zRed' k ≤ etaBar := by
      rw [hEtaBarEq]; exact hFreeBounds.2
    have hηRed''Nonneg : 0 ≤ ηRed'' :=
      le_min (sub_nonneg.mpr hEta'Ge) (repairedEtaBar_nonneg _ _ _ _)
    have hFeasRed'' :
        IsFeasibleReducedC2RF v S w KPos KNeg lamBar etaBar ℓ u M αRed' ηRed'' zRed' := by
      refine ⟨hUp', hLo', ?_, hAlpha', ⟨hηRed''Nonneg, min_le_right _ _⟩, hBin'⟩
      rw [hLamZero]
      exact ⟨by linarith [hFreeBounds.1, hηRed''Nonneg],
        by linarith [le_min hFreeLeEta' hFreeLeBar]⟩
    have hLe := le_trans (hOptRed.2 αRed' ηRed'' zRed' hFeasRed'') (min_le_left _ _)
    linarith

/-- When `lam < beta` (`repairedLambdaBar lam beta = 0`) and `ηRed = 0`, every remaining free
compressed column variable `zRed k` must vanish (`zRed k = 0`), matching `preprocessing.tex`
lines 271–274. -/
theorem eq_zero_of_mem_freeCols_of_gt {q h lam : ℕ}
    {v : Fin q → ℕ} {S : Matrix (Fin q) (Fin h) ℝ} {w : Fin h → ℕ}
    (hwPos : ∀ k : Fin h, 0 < w k)
    {KPos KNeg : Finset (Fin h)} {beta : ℕ} (hGt : lam < beta)
    {etaBar ℓ u M : ℝ} {αRed : Fin q → ℝ} {zRed : Fin h → ℝ}
    (hFeas : IsFeasibleReducedC2RF v S w KPos KNeg (repairedLambdaBar lam beta) etaBar ℓ u M
      αRed 0 zRed)
    {k : Fin h} (hk : k ∈ Finset.univ \ (KPos ∪ KNeg)) :
    zRed k = 0 := by
  rcases hFeas with ⟨_, _, hCard, _, _, hBin⟩
  rw [repairedLambdaBar_of_gt hGt, add_zero] at hCard
  have hNonneg : ∀ r ∈ Finset.univ \ (KPos ∪ KNeg), 0 ≤ (w r : ℝ) * zRed r :=
    fun r hr ↦ mul_nonneg (Nat.cast_nonneg _) (hBin r hr).nonneg
  have hSumZero : ∑ r ∈ Finset.univ \ (KPos ∪ KNeg), (w r : ℝ) * zRed r = 0 :=
    le_antisymm hCard.2 (Finset.sum_nonneg hNonneg)
  have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSumZero k hk
  exact (mul_eq_zero.mp hTermZero).resolve_left (Nat.cast_ne_zero.mpr (hwPos k).ne')

end RepairedAlgorithm

/-! ### Standing-assumption counterexample for printed `algorithm.tex:31` -/

section PrintedAlgorithmCounterexample

/-- Residual target `\bar{\lambda} = \min\{0, \lambda - \beta\}` as printed in
`algorithm.tex` line 31. -/
@[expose] def printedLambdaBar (lam beta : ℕ) : ℝ :=
  min 0 ((lam : ℝ) - (beta : ℝ))

lemma printedLambdaBar_def (lam beta : ℕ) :
    printedLambdaBar lam beta = min 0 ((lam : ℝ) - (beta : ℝ)) := rfl

@[simp, grind =]
lemma printedLambdaBar_apply (lam beta : ℕ) :
    printedLambdaBar lam beta = min 0 ((lam : ℝ) - (beta : ℝ)) := rfl

/-- Deviation upper bound `\bar{\eta}` computed from `printedLambdaBar` in `algorithm.tex`
lines 31–33. -/
@[expose] def printedEtaBar (m lam beta gamma : ℕ) : ℝ :=
  max (printedLambdaBar lam beta)
    ((m : ℝ) - (beta : ℝ) - (gamma : ℝ) - printedLambdaBar lam beta)

lemma printedEtaBar_def (m lam beta gamma : ℕ) :
    printedEtaBar m lam beta gamma =
      max (printedLambdaBar lam beta)
        ((m : ℝ) - (beta : ℝ) - (gamma : ℝ) - printedLambdaBar lam beta) := rfl

@[simp, grind =]
lemma printedEtaBar_apply (m lam beta gamma : ℕ) :
    printedEtaBar m lam beta gamma =
      max (printedLambdaBar lam beta)
        ((m : ℝ) - (beta : ℝ) - (gamma : ℝ) - printedLambdaBar lam beta) := rfl

/-- Standing-assumption counterexample for `algorithm.tex` line 31 (`printedLambdaBar`):
on the `1 × 1` sign-entry matrix `R = [-1]` with `lam = 1`, `ℓ = 1 / 2`, `u = 2`, and
`M = validBigM 1 2 = 3`, neither column is fixed (`beta = 0, gamma = 0`), so
`printedLambdaBar 1 0 = 0` and `(αRed = fun _ ↦ 1, ηRed = 0, zRed = fun _ ↦ 0)` is optimal for
the printed Algorithm 1 MILP with objective `0`, yet its lifted point `(α, 0, z)` is infeasible
for `(P1)` and `(P1)` attains optimal objective `η* = 1`, matching repaired Algorithm 1. -/
theorem exists_counterexample_printed_algorithm1 :
    ∃ (R : Matrix (Fin 1) (Fin 1) ℝ) (v w : Fin 1 → ℕ)
      (αRed : Fin 1 → ℝ) (zRed : Fin 1 → ℝ),
      IsSignMatrix R ∧
      (∀ k : Fin 1, 0 < w k) ∧
      (∀ g : Fin 1, 0 < v g) ∧
      fixedPosSet R (1 / 2) 2 = ∅ ∧
      fixedNegSet R (1 / 2) 2 = ∅ ∧
      printedLambdaBar 1 0 = 0 ∧
      repairedLambdaBar 1 0 = 1 ∧
      IsOptimalReducedC2RF v R w (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2)
        (printedLambdaBar 1 0) (printedEtaBar 1 1 0 0) (1 / 2) 2 (validBigM 1 2)
        αRed 0 zRed ∧
      ¬ IsFeasibleC2RF R 1 (1 / 2) 2 (validBigM 1 2)
        (expandRowWeights id αRed) 0
        (liftColBinary id (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2) zRed) ∧
      (∀ α' η' z', IsFeasibleC2RF R 1 (1 / 2) 2 (validBigM 1 2) α' η' z' → 1 ≤ η') ∧
      IsOptimalC2RF R 1 (1 / 2) 2 (validBigM 1 2)
        (expandRowWeights id αRed) 1
        (liftColBinary id (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2) zRed) ∧
      IsOptimalReducedC2RF v R w (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2)
        (repairedLambdaBar 1 0) (repairedEtaBar 1 1 0 0) (1 / 2) 2 (validBigM 1 2)
        αRed 1 zRed := by
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
  let v : Fin 1 → ℕ := fun _ ↦ 1
  let w : Fin 1 → ℕ := fun _ ↦ 1
  let αRed : Fin 1 → ℝ := fun _ ↦ 1
  let zRed : Fin 1 → ℝ := fun _ ↦ 0
  have hNeg : negTreeSet R 0 = Finset.univ := by
    ext j; fin_cases j; simp [mem_negTreeSet_iff, R]
  have hPos : posTreeSet R 0 = ∅ := by
    ext j; fin_cases j; simp [mem_posTreeSet_iff, R]; norm_num
  have hKPos : fixedPosSet R (1 / 2) 2 = ∅ := by
    ext i; fin_cases i
    simp [mem_fixedPosSet_iff, varFixLowerScore_apply, hNeg, hPos]; norm_num
  have hKNeg : fixedNegSet R (1 / 2) 2 = ∅ := by
    ext i; fin_cases i
    simp [mem_fixedNegSet_iff, varFixUpperScore_apply, hNeg, hPos]; norm_num
  have hPrintLam : printedLambdaBar 1 0 = 0 := by norm_num [printedLambdaBar_apply]
  have hRepLam : repairedLambdaBar 1 0 = 1 := by norm_num [repairedLambdaBar_apply]
  have hPrintEta : printedEtaBar 1 1 0 0 = 1 := by norm_num [printedEtaBar_apply, hPrintLam]
  have hRepEta : repairedEtaBar 1 1 0 0 = 1 := by norm_num [repairedEtaBar_apply, hRepLam]
  have hPrintOpt : IsOptimalReducedC2RF v R w (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2)
      (printedLambdaBar 1 0) (printedEtaBar 1 1 0 0) (1 / 2) 2 (validBigM 1 2) αRed 0 zRed := by
    rw [hKPos, hKNeg, hPrintLam, hPrintEta]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ hFeas' ↦ hFeas'.2.2.2.2.1.1⟩
    · intro k _; fin_cases k
      simp [compressedVote_apply, validBigM_apply, R, v, αRed, zRed]
    · intro k _; fin_cases k
      simp [compressedVote_apply, validBigM_apply, R, v, αRed, zRed]
    · simp [w, zRed]
    · intro g; fin_cases g; norm_num [αRed]
    · norm_num
    · intro k _; fin_cases k; exact isBinary_zero
  have hNotFeas : ¬ IsFeasibleC2RF R 1 (1 / 2) 2 (validBigM 1 2)
      (expandRowWeights id αRed) 0
      (liftColBinary id (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2) zRed) := by
    intro hFeas
    have hCard := hFeas.card_bounds.1
    rw [hKPos, hKNeg] at hCard
    simp [liftColBinary_apply, zRed] at hCard
    linarith
  have hLowerAll : ∀ α' η' z', IsFeasibleC2RF R 1 (1 / 2) 2 (validBigM 1 2) α' η' z' → 1 ≤ η' := by
    intro α' η' z' hFeas'
    have hNotOne : z' 0 ≠ 1 := by
      intro hz1
      have hGeOne := (hFeas'.eq_one_iff_one_le 0).mp hz1
      have hAlphaLo := (hFeas'.weight_bounds 0).1
      change ∑ j : Fin 1, α' j * R j 0 ≥ 1 at hGeOne
      simp only [Fin.sum_univ_one, R, Matrix.of_apply] at hGeOne
      linarith
    have hz0 : z' 0 = 0 := (hFeas'.isBinaryVec 0).resolve_right hNotOne
    have hCardLo := hFeas'.card_bounds.1
    simp only [Fin.sum_univ_one, hz0, Nat.cast_one] at hCardLo
    linarith
  have hFullFeas : IsFeasibleC2RF R 1 (1 / 2) 2 (validBigM 1 2)
      (expandRowWeights id αRed) 1
      (liftColBinary id (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2) zRed) := by
    rw [hKPos, hKNeg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      change ∑ j : Fin 1, expandRowWeights id αRed j * R j 0 ≤ _
      simp [expandRowWeights_apply, liftColBinary_apply, validBigM_apply, R, αRed, zRed]
    · intro i; fin_cases i
      change _ ≤ ∑ j : Fin 1, expandRowWeights id αRed j * R j 0
      simp [expandRowWeights_apply, liftColBinary_apply, validBigM_apply, R, αRed, zRed]
    · simp [liftColBinary_apply, zRed]
    · intro j; fin_cases j; norm_num [expandRowWeights_apply, αRed]
    · simp [etaUpperBound_apply]
    · intro i; fin_cases i; simp [liftColBinary_apply, zRed]
  have hRepOpt : IsOptimalReducedC2RF v R w (fixedPosSet R (1 / 2) 2) (fixedNegSet R (1 / 2) 2)
      (repairedLambdaBar 1 0) (repairedEtaBar 1 1 0 0) (1 / 2) 2 (validBigM 1 2) αRed 1 zRed := by
    rw [hKPos, hKNeg, hRepLam, hRepEta]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun α' η' zRed' hFeas' ↦ ?_⟩
    · intro k _; fin_cases k
      simp [compressedVote_apply, validBigM_apply, R, v, αRed, zRed]
    · intro k _; fin_cases k
      simp [compressedVote_apply, validBigM_apply, R, v, αRed, zRed]
    · simp [w, zRed]
    · intro g; fin_cases g; norm_num [αRed]
    · norm_num
    · intro k _; fin_cases k; exact isBinary_zero
    · have hNotOne : zRed' 0 ≠ 1 := by
        intro hz1
        have hLo := hFeas'.2.1 0 (by simp)
        have hAlphaLo := (hFeas'.2.2.2.1 0).1
        simp only [compressedVote_apply, Fin.sum_univ_one, R, Matrix.of_apply, v,
          Nat.cast_one, hz1] at hLo
        linarith
      have hz0 : zRed' 0 = 0 := (hFeas'.2.2.2.2.2 0 (by simp)).resolve_right hNotOne
      have hCardLo := hFeas'.2.2.1.1
      simp only [Finset.union_empty, Finset.sdiff_empty, Fin.sum_univ_one, w,
        Nat.cast_one, one_mul, hz0] at hCardLo
      linarith
  exact ⟨R, v, w, αRed, zRed, fun _ _ ↦ Or.inl rfl, fun _ ↦ Nat.zero_lt_one,
    fun _ ↦ Nat.zero_lt_one, hKPos, hKNeg, hPrintLam, hRepLam, hPrintOpt, hNotFeas,
    hLowerAll, ⟨hFullFeas, hLowerAll⟩, hRepOpt⟩

end PrintedAlgorithmCounterexample

/-! ### Non-degenerate intended-domain witness -/

section NonVacuityWitness

/-- Non-degenerate intended-domain witness on a `4 × 5` sign-entry matrix compressed to an
irreducible `3 × 4` quotient (`lam = 3`, `ℓ = 1 / 2`, `u = 2`, `M = validBigM 4 2 = 9`),
simultaneously exercising nontrivial column compression, nontrivial row compression, positive and
negative variable fixing, strictly ordered branching priorities on free compressed columns, and
exact optimality in both repaired Algorithm 1 and `(P1)`. -/
theorem exists_pc2rf_nontrivial_witness :
    ∃ (R : Matrix (Fin 4) (Fin 5) ℝ) (Rbar : Matrix (Fin 4) (Fin 4) ℝ)
      (S : Matrix (Fin 3) (Fin 4) ℝ) (colClass : Fin 5 → Fin 4) (rowClass : Fin 4 → Fin 3)
      (w : Fin 4 → ℕ) (v : Fin 3 → ℕ) (αRed : Fin 3 → ℝ) (zRed : Fin 4 → ℝ),
      IsSignMatrix R ∧
      Function.Injective (treeCol Rbar) ∧
      Function.Injective S ∧
      (∀ i : Fin 5, treeCol R i = treeCol Rbar (colClass i)) ∧
      (∀ j : Fin 4, ∀ k : Fin 4, Rbar j k = S (rowClass j) k) ∧
      (∀ k : Fin 4, w k = (Finset.univ.filter fun i ↦ colClass i = k).card) ∧
      (∀ g : Fin 3, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card) ∧
      1 < w 2 ∧
      1 < v 0 ∧
      0 ∈ fixedPosSet Rbar (1 / 2) 2 ∧
      1 ∈ fixedNegSet Rbar (1 / 2) 2 ∧
      2 ∈ Finset.univ \ (fixedPosSet Rbar (1 / 2) 2 ∪ fixedNegSet Rbar (1 / 2) 2) ∧
      3 ∈ Finset.univ \ (fixedPosSet Rbar (1 / 2) 2 ∪ fixedNegSet Rbar (1 / 2) 2) ∧
      branchingPriority (branchingScore Rbar) 3 < branchingPriority (branchingScore Rbar) 2 ∧
      IsOptimalReducedC2RF v S w (fixedPosSet Rbar (1 / 2) 2) (fixedNegSet Rbar (1 / 2) 2)
        (repairedLambdaBar 3 (fixedPosWeight w (fixedPosSet Rbar (1 / 2) 2)))
        (repairedEtaBar 5 3 (fixedPosWeight w (fixedPosSet Rbar (1 / 2) 2))
          (fixedNegWeight w (fixedNegSet Rbar (1 / 2) 2)))
        (1 / 2) 2 (validBigM 4 2) αRed 0 zRed ∧
      IsOptimalC2RF R 3 (1 / 2) 2 (validBigM 4 2)
        (expandRowWeights rowClass αRed) 0
        (liftColBinary colClass (fixedPosSet Rbar (1 / 2) 2) (fixedNegSet Rbar (1 / 2) 2)
          zRed) := by
  let S : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of ![![1, -1,  1,  1],
                ![1, -1,  1, -1],
                ![1, -1, -1, -1]]
  let rowClass : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let colClass : Fin 5 → Fin 4 := ![0, 1, 2, 2, 3]
  let Rbar : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j k ↦ S (rowClass j) k
  let R : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun j i ↦ Rbar j (colClass i)
  let w : Fin 4 → ℕ := ![1, 1, 2, 1]
  let v : Fin 3 → ℕ := ![2, 1, 1]
  let αRed : Fin 3 → ℝ := ![1, 1, 2]
  let zRed : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hR : IsSignMatrix R := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [R, Rbar, S, rowClass, colClass]
  have hInjCol : Function.Injective (treeCol Rbar) := by
    intro k₁ k₂ hEq
    have h0 : Rbar 0 k₁ = Rbar 0 k₂ := congrFun hEq 0
    have h2 : Rbar 2 k₁ = Rbar 2 k₂ := congrFun hEq 2
    have h3 : Rbar 3 k₁ = Rbar 3 k₂ := congrFun hEq 3
    fin_cases k₁ <;> fin_cases k₂ <;>
      first | rfl | (exfalso; norm_num [Rbar, S, rowClass] at *)
  have hInjRow : Function.Injective S := by
    intro g₁ g₂ hEq
    have h2 := congrFun hEq 2
    have h3 := congrFun hEq 3
    fin_cases g₁ <;> fin_cases g₂ <;>
      first | rfl | (exfalso; norm_num [S] at *)
  have hw : ∀ k : Fin 4, w k = (Finset.univ.filter fun i ↦ colClass i = k).card := by
    intro k; fin_cases k <;> decide
  have hv : ∀ g : Fin 3, v g = (Finset.univ.filter fun j ↦ rowClass j = g).card := by
    intro g; fin_cases g <;> decide
  have hNeg0 : negTreeSet Rbar 0 = ∅ := by
    ext j; fin_cases j <;>
      (simp only [mem_negTreeSet_iff, Finset.notMem_empty, iff_false]; norm_num [Rbar, S, rowClass])
  have hPos0 : posTreeSet Rbar 0 = Finset.univ := by
    ext j; fin_cases j <;>
      (simp only [mem_posTreeSet_iff, Finset.mem_univ, iff_true]; norm_num [Rbar, S, rowClass])
  have hNeg1 : negTreeSet Rbar 1 = Finset.univ := by
    ext j; fin_cases j <;>
      (simp only [mem_negTreeSet_iff, Finset.mem_univ, iff_true]; norm_num [Rbar, S, rowClass])
  have hPos1 : posTreeSet Rbar 1 = ∅ := by
    ext j; fin_cases j <;>
      (simp only [mem_posTreeSet_iff, Finset.notMem_empty, iff_false]; norm_num [Rbar, S, rowClass])
  have hNeg2 : negTreeSet Rbar 2 = {3} := by
    ext j; fin_cases j <;>
      (simp only [mem_negTreeSet_iff, Finset.mem_singleton]; norm_num [Rbar, S, rowClass])
  have hPos2 : posTreeSet Rbar 2 = {0, 1, 2} := by
    ext j; fin_cases j <;>
      (simp only [mem_posTreeSet_iff, Finset.mem_insert, Finset.mem_singleton];
       norm_num [Rbar, S, rowClass])
  have hNeg3 : negTreeSet Rbar 3 = {2, 3} := by
    ext j; fin_cases j <;>
      (simp only [mem_negTreeSet_iff, Finset.mem_insert, Finset.mem_singleton];
       norm_num [Rbar, S, rowClass])
  have hPos3 : posTreeSet Rbar 3 = {0, 1} := by
    ext j; fin_cases j <;>
      (simp only [mem_posTreeSet_iff, Finset.mem_insert, Finset.mem_singleton];
       norm_num [Rbar, S, rowClass])
  have hKPos : fixedPosSet Rbar (1 / 2) 2 = {0} := by
    have h0 : 0 ∈ fixedPosSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedPosSet_iff, varFixLowerScore_apply, hNeg0, hPos0]; norm_num
    have h1 : 1 ∉ fixedPosSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedPosSet_iff, varFixLowerScore_apply, hNeg1, hPos1]; norm_num
    have h2 : 2 ∉ fixedPosSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedPosSet_iff, varFixLowerScore_apply, hNeg2, hPos2]; norm_num
    have h3 : 3 ∉ fixedPosSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedPosSet_iff, varFixLowerScore_apply, hNeg3, hPos3]; norm_num
    ext k; fin_cases k
    · exact iff_of_true h0 (Finset.mem_singleton.mpr rfl)
    · exact iff_of_false h1 (by decide)
    · exact iff_of_false h2 (by decide)
    · exact iff_of_false h3 (by decide)
  have hKNeg : fixedNegSet Rbar (1 / 2) 2 = {1} := by
    have h0 : 0 ∉ fixedNegSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedNegSet_iff, varFixUpperScore_apply, hNeg0, hPos0]; norm_num
    have h1 : 1 ∈ fixedNegSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedNegSet_iff, varFixUpperScore_apply, hNeg1, hPos1]; norm_num
    have h2 : 2 ∉ fixedNegSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedNegSet_iff, varFixUpperScore_apply, hNeg2, hPos2]; norm_num
    have h3 : 3 ∉ fixedNegSet Rbar (1 / 2) 2 := by
      simp only [mem_fixedNegSet_iff, varFixUpperScore_apply, hNeg3, hPos3]; norm_num
    ext k; fin_cases k
    · exact iff_of_false h0 (by decide)
    · exact iff_of_true h1 (Finset.mem_singleton.mpr rfl)
    · exact iff_of_false h2 (by decide)
    · exact iff_of_false h3 (by decide)
  have hTheta2 : branchingScore Rbar 2 = 1 / 2 := by
    simp only [branchingScore_apply, treeVoteMean_apply, majorityVoteScore_apply,
      Fin.sum_univ_four, Rbar, Matrix.of_apply, S, rowClass, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hTheta3 : branchingScore Rbar 3 = 0 := by
    simp only [branchingScore_apply, treeVoteMean_apply, majorityVoteScore_apply,
      Fin.sum_univ_four, Rbar, Matrix.of_apply, S, rowClass, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hPrio :
      branchingPriority (branchingScore Rbar) 3 < branchingPriority (branchingScore Rbar) 2 :=
    branchingPriority_strictMono_of_lt _ (by linarith)
  have hBeta : fixedPosWeight w (fixedPosSet Rbar (1 / 2) 2) = 1 := by
    rw [hKPos, fixedPosWeight_apply, Finset.sum_singleton]; rfl
  have hGamma : fixedNegWeight w (fixedNegSet Rbar (1 / 2) 2) = 1 := by
    rw [hKNeg, fixedNegWeight_apply, Finset.sum_singleton]; rfl
  have hLamBar : repairedLambdaBar 3 (fixedPosWeight w (fixedPosSet Rbar (1 / 2) 2)) = 2 := by
    rw [hBeta]; norm_num [repairedLambdaBar_apply]
  have hEtaBar : repairedEtaBar 5 3 (fixedPosWeight w (fixedPosSet Rbar (1 / 2) 2))
      (fixedNegWeight w (fixedNegSet Rbar (1 / 2) 2)) = 2 := by
    rw [hBeta, hGamma]; norm_num [repairedEtaBar_apply, repairedLambdaBar_apply]
  have hOptRed : IsOptimalReducedC2RF v S w (fixedPosSet Rbar (1 / 2) 2)
      (fixedNegSet Rbar (1 / 2) 2)
      (repairedLambdaBar 3 (fixedPosWeight w (fixedPosSet Rbar (1 / 2) 2)))
      (repairedEtaBar 5 3 (fixedPosWeight w (fixedPosSet Rbar (1 / 2) 2))
        (fixedNegWeight w (fixedNegSet Rbar (1 / 2) 2)))
      (1 / 2) 2 (validBigM 4 2) αRed 0 zRed := by
    rw [hLamBar, hEtaBar, hKPos, hKNeg]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ hFeas' ↦ hFeas'.2.2.2.2.1.1⟩
    · intro k hk
      fin_cases k <;> simp at hk
      · simp [compressedVote_apply, Fin.sum_univ_three, validBigM_apply, S, v, αRed, zRed]
        norm_num
      · simp [compressedVote_apply, Fin.sum_univ_three, validBigM_apply, S, v, αRed, zRed]
    · intro k hk
      fin_cases k <;> simp at hk
      · simp [compressedVote_apply, Fin.sum_univ_three, validBigM_apply, S, v, αRed, zRed]
      · simp [compressedVote_apply, Fin.sum_univ_three, validBigM_apply, S, v, αRed, zRed]
        norm_num
    · have hFreeSet : (Finset.univ \ ({0} ∪ {1}) : Finset (Fin 4)) = {2, 3} := by decide
      rw [hFreeSet]; simp [w, zRed]
    · intro g; fin_cases g <;> norm_num [αRed]
    · norm_num
    · intro k hk
      fin_cases k <;> simp at hk
      · exact isBinary_one
      · exact isBinary_zero
  have hOptFull : IsOptimalC2RF R 3 (1 / 2) 2 (validBigM 4 2)
      (expandRowWeights rowClass αRed) 0
      (liftColBinary colClass (fixedPosSet Rbar (1 / 2) 2) (fixedNegSet Rbar (1 / 2) 2)
        zRed) := by
    refine ⟨IsFeasibleReducedC2RF.isFeasibleC2RF_of_le (R := R) (Rbar := Rbar) (S := S)
      (colClass := colClass) (rowClass := rowClass) (w := w) (v := v)
      (ℓ := 1 / 2) (u := 2) (M := validBigM 4 2) hR
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) hw hv (by norm_num) (by norm_num) le_rfl
      (by rw [hBeta]; decide) hOptRed.1, ?_⟩
    intro _ η' _ hFeas'
    exact hFeas'.eta_bounds.1
  refine ⟨R, Rbar, S, colClass, rowClass, w, v, αRed, zRed,
    hR, hInjCol, hInjRow, fun _ ↦ rfl, fun _ _ ↦ rfl, hw, hv,
    by decide, by decide, ?_, ?_, ?_, ?_, hPrio, hOptRed, hOptFull⟩
  · rw [hKPos]; simp
  · rw [hKNeg]; simp
  · rw [hKPos, hKNeg]; decide
  · rw [hKPos, hKNeg]; decide

end NonVacuityWitness

end Papers.arxiv_2405_09832
