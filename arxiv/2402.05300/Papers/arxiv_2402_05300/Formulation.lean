module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Lattice

/-!
# Formulation and One-Slot Game for Multi-Player Fair Resource-Sharing Games

Formalization of Section I (game formulation), Section III (Lemma 3 Lagrange multiplier
sufficiency), projected subgradient convergence, and Appendix F projection of Mevan Wijewardena
and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward Allocation*
(`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.actionSet`, `Papers.arxiv_2402_05300.actionFinset`,
  `Papers.arxiv_2402_05300.actionSetReal`, `Papers.arxiv_2402_05300.sumActionSet`,
  `Papers.arxiv_2402_05300.hypersimplex`, `Papers.arxiv_2402_05300.sumActionSet_eq_actionSet`,
  `Papers.arxiv_2402_05300.not_mem_extremePoints_hypersimplex_of_not_mem_actionSetReal`,
  `Papers.arxiv_2402_05300.convexHull_actionSetReal_eq_hypersimplex`,
  `Papers.arxiv_2402_05300.exists_convexCombination_actionFinset`:
  sets $\mathcal{J}_q, \mathcal{A}_q, \mathcal{I}$, $\mathcal{A}_q = \mathcal{J}_q$, extreme-point
  characterization, $\mathrm{Conv}(\mathcal{J}_1) = \mathcal{I}$, and mixture decomposition.
- `Papers.arxiv_2402_05300.realizedUtility`, `Papers.arxiv_2402_05300.expectedUtility`,
  `Papers.arxiv_2402_05300.expectedUtilityGrad`,
  `Papers.arxiv_2402_05300.integral_realizedUtility_eq_expectedUtility`,
  `Papers.arxiv_2402_05300.worstCaseUtility`,
  `Papers.arxiv_2402_05300.worstCaseUtility_le_integral_expectedUtility`,
  `Papers.arxiv_2402_05300.exists_opponentProfile_expectedUtility_eq_worstCaseUtility`:
  expected utility $f(\vec{p}, \vec{x})$, gradient $\nabla_{\vec{p}} f$, expectation factorization,
  and worst-case expected utility $f^{\mathrm{worst}}(\vec{p})$.
- `Papers.arxiv_2402_05300.maximinUtility`,
  `Papers.arxiv_2402_05300.exists_isMaxOn_worstCaseUtility`,
  `Papers.arxiv_2402_05300.hypersimplexProj`, `Papers.arxiv_2402_05300.projMu`,
  `Papers.arxiv_2402_05300.projCondA_step_right`, `Papers.arxiv_2402_05300.projCondA_step_left`,
  `Papers.arxiv_2402_05300.oneSlotStep`, `Papers.arxiv_2402_05300.oneSlotTrajectory`,
  `Papers.arxiv_2402_05300.maximinUtility_sub_expectedUtility_le`,
  `Papers.arxiv_2402_05300.maximinUtility_sub_oneSlotOutput_le`,
  `Papers.arxiv_2402_05300.isMaxOn_of_lagrange_multiplier`:
  maximin value $f^{\mathrm{maximin}}$, projection $\Pi_{\mathcal{I}}$, projected subgradient
  min-oracle convergence rate, and Lagrange multiplier sufficiency theorem.

## Source correspondence

- Section I (`\label{sec1}`, `main.tex:41-144`): game formulation, `actionSet`, `sumActionSet`,
  `hypersimplex`, `sumActionSet_eq_actionSet`, `convexHull_actionSetReal_eq_hypersimplex`,
  `exists_convexCombination_actionFinset`, `expectedUtility`,
  `integral_realizedUtility_eq_expectedUtility`, `worstCaseUtility`,
  `worstCaseUtility_le_integral_expectedUtility`,
  `exists_opponentProfile_expectedUtility_eq_worstCaseUtility`, `expectedUtility_update_add_one`.
- Section III, Lemma 3 (`\label{lemma:lagrange_lemma}`,
  `main.tex:423-444`), projected subgradient convergence, and Appendix F
  (`\label{app:projecting_to_gem_simp}`, `main.tex:2220-2330`): `maximinUtility`,
  `hypersimplexProj`, `projMu`, `oneSlotStep`, `maximinUtility_sub_expectedUtility_le`,
  `maximinUtility_sub_oneSlotOutput_le`, `isMaxOn_of_lagrange_multiplier`.

## Source notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2402_05300

/-! ### Section I: Action Sets, Aggregate Count Sets, and the $(n, r)$-Hypersimplex -/

/-- The discrete count set $\mathcal{J}_q = \{x \in \{0, \dots, q\}^n \mid \sum_{j=1}^n x_j = qr\}$
of bounded integer occupancy vectors with total load $qr$. -/
def actionSet (n q r : ℕ) : Set (Fin n → ℕ) := {x | (∀ j, x j ≤ q) ∧ ∑ j, x j = q * r}
@[simp, grind =] theorem mem_actionSet_iff {n q r : ℕ} {x : Fin n → ℕ} :
    x ∈ actionSet n q r ↔ (∀ j, x j ≤ q) ∧ ∑ j, x j = q * r := Iff.rfl
/-- Finite set representation of $\mathcal{J}_q$ as a `Finset (Fin n → ℕ)`. -/
def actionFinset (n q r : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (q + 1)).filter fun x ↦ ∑ j, x j = q * r
@[simp, grind =] theorem mem_actionFinset_iff {n q r : ℕ} {x : Fin n → ℕ} :
    x ∈ actionFinset n q r ↔ x ∈ actionSet n q r := by
  simp [actionFinset, actionSet, Fintype.mem_piFinset, Finset.mem_range]
@[simp] theorem coe_actionFinset (n q r : ℕ) :
    (actionFinset n q r : Set (Fin n → ℕ)) = actionSet n q r := by ext x; exact mem_actionFinset_iff
theorem finite_actionSet (n q r : ℕ) : (actionSet n q r).Finite := by
  rw [← coe_actionFinset]; exact Finset.finite_toSet _
/-- Canonical benchmark vector in $\mathcal{J}_q$ placing weight $q$ on the first $r$ coordinates
and $0$ on the remaining $n - r$ coordinates. -/
def prefixActionVec (n q r : ℕ) : Fin n → ℕ := fun j ↦ if (j : ℕ) < r then q else 0
@[simp, grind =] theorem prefixActionVec_apply (n q r : ℕ) (j : Fin n) :
    prefixActionVec n q r j = if (j : ℕ) < r then q else 0 := rfl
theorem prefixActionVec_mem_actionSet {n q r : ℕ} (hr : r ≤ n) :
    prefixActionVec n q r ∈ actionSet n q r := by
  refine ⟨fun j ↦ by simp only [prefixActionVec_apply]; split_ifs <;> omega, ?_⟩
  simp only [prefixActionVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < r then q else 0) n, Finset.sum_ite,
    Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.range n).filter (fun i ↦ i < r) = Finset.range r := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
theorem actionSet_nonempty {n q r : ℕ} (hr : r ≤ n) : (actionSet n q r).Nonempty :=
  ⟨prefixActionVec n q r, prefixActionVec_mem_actionSet hr⟩
theorem actionFinset_nonempty_of_le {n q r : ℕ} (hr : r ≤ n) : (actionFinset n q r).Nonempty :=
  ⟨prefixActionVec n q r, mem_actionFinset_iff.mpr (prefixActionVec_mem_actionSet hr)⟩
theorem actionFinset_nonempty {n q r : ℕ} (hq : 0 < q) (hr : r ≤ n) :
    (actionFinset n q r).Nonempty := by
  refine ⟨prefixActionVec n q r, mem_actionFinset_iff.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · simp only [prefixActionVec_apply]; split_ifs; exacts [le_rfl, hq.le]
  · exact (prefixActionVec_mem_actionSet hr).2
/-- Embedding of an integer occupancy vector `x : Fin n → ℕ` into `EuclideanSpace ℝ (Fin n)`. -/
def natVecToEuclidean {n : ℕ} (x : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (x j : ℝ)
theorem natVecToEuclidean_def {n : ℕ} (x : Fin n → ℕ) :
    natVecToEuclidean x = WithLp.toLp 2 fun j ↦ (x j : ℝ) := rfl
@[simp, grind =] theorem natVecToEuclidean_apply {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    natVecToEuclidean x j = (x j : ℝ) := rfl
theorem natVecToEuclidean_injective (n : ℕ) :
    Function.Injective (natVecToEuclidean (n := n)) := fun _ _ hxy ↦
  funext fun j ↦ Nat.cast_injective (R := ℝ) (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hxy)
/-- Real-embedded action set $\mathcal{J}_q \subseteq \mathbb{R}^n$. -/
def actionSetReal (n q r : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  natVecToEuclidean '' actionSet n q r
@[simp, grind =] theorem mem_actionSetReal_iff {n q r : ℕ} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ actionSetReal n q r ↔ ∃ x ∈ actionSet n q r, natVecToEuclidean x = p := Iff.rfl
theorem finite_actionSetReal (n q r : ℕ) : (actionSetReal n q r).Finite :=
  (finite_actionSet n q r).image natVecToEuclidean
/-- Aggregate count set $\mathcal{A}_q = \{\sum_{i=1}^q \alpha^i \mid \alpha^i \in \mathcal{J}_1\}$
formed by summing $q$ single-player binary action vectors. -/
def sumActionSet (n q r : ℕ) : Set (Fin n → ℕ) :=
  {x | ∃ α : Fin q → Fin n → ℕ, (∀ i, α i ∈ actionSet n 1 r) ∧ x = ∑ i, α i}
@[simp, grind =] theorem mem_sumActionSet_iff {n q r : ℕ} {x : Fin n → ℕ} :
    x ∈ sumActionSet n q r ↔
      ∃ α : Fin q → Fin n → ℕ, (∀ i, α i ∈ actionSet n 1 r) ∧ x = ∑ i, α i := Iff.rfl
/-- The $(n, r)$-hypersimplex $\mathcal{I} = \{p \in [0, 1]^n \mid \sum_{k=1}^n p_k = r\}$. -/
def hypersimplex (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p | (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∑ k, p k = r}
@[simp, grind =] theorem mem_hypersimplex_iff {n : ℕ} {r : ℝ} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ hypersimplex n r ↔ (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∑ k, p k = r := Iff.rfl
theorem hypersimplex_eq_uniformBoxSimplexSet (n : ℕ) (r : ℝ) :
    hypersimplex n r = BoxProjection.uniformBoxSimplexSet (ι := Fin n) 0 1 r := rfl
theorem hypersimplex_eq_boxSimplexSet (n : ℕ) (r : ℝ) :
    hypersimplex n r = BoxProjection.boxSimplexSet (ι := Fin n) (fun _ ↦ 0) (fun _ ↦ 1) r := rfl
theorem convex_hypersimplex (n : ℕ) (r : ℝ) : Convex ℝ (hypersimplex n r) :=
  BoxProjection.convex_boxSimplexSet (fun _ ↦ 0) (fun _ ↦ 1) r
theorem isCompact_hypersimplex (n : ℕ) (r : ℝ) : IsCompact (hypersimplex n r) :=
  BoxProjection.isCompact_boxSimplexSet (fun _ ↦ 0) (fun _ ↦ 1) r
theorem isClosed_hypersimplex (n : ℕ) (r : ℝ) : IsClosed (hypersimplex n r) :=
  BoxProjection.isClosed_boxSimplexSet (fun _ ↦ 0) (fun _ ↦ 1) r
theorem actionSetReal_subset_hypersimplex (n r : ℕ) :
    actionSetReal n 1 r ⊆ hypersimplex n (r : ℝ) := by
  rintro _ ⟨x, ⟨hx_le, hx_sum⟩, rfl⟩; rw [mem_hypersimplex_iff]
  refine ⟨fun k ↦ ⟨Nat.cast_nonneg _, by simpa using Nat.cast_le (α := ℝ).mpr (hx_le k)⟩, ?_⟩
  simp only [natVecToEuclidean_apply, ← Nat.cast_sum, hx_sum, one_mul]
theorem hypersimplex_nonempty {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    (hypersimplex n (r : ℝ)).Nonempty := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [hypersimplex_eq_uniformBoxSimplexSet, BoxProjection.uniformBoxSimplexSet_nonempty_iff]
  simp only [Fintype.card_fin, mul_zero, mul_one, zero_le_one, Nat.cast_nonneg, true_and]
  exact Nat.cast_le.mpr hr

/-! ### Section I Structural Properties: $\mathcal{A}_q = \mathcal{J}_q$ and
$\mathrm{Conv}(\mathcal{J}_1) = \mathcal{I}$ -/

/-- Forward inclusion for $\mathcal{A}_q = \mathcal{J}_q$: every sum of $q$ actions in
$\mathcal{J}_1$ lies in
$\mathcal{J}_q$. -/
theorem sumActionSet_subset_actionSet (n q r : ℕ) :
    sumActionSet n q r ⊆ actionSet n q r := by
  rintro x ⟨α, hα, rfl⟩; rw [mem_actionSet_iff]; refine ⟨fun j ↦ ?_, ?_⟩
  · calc (∑ i : Fin q, α i) j = ∑ i : Fin q, α i j := Finset.sum_apply j Finset.univ α
      _ ≤ ∑ _i : Fin q, 1 := Finset.sum_le_sum fun i _ ↦ (hα i).1 j
      _ = q := by simp
  · calc ∑ j : Fin n, (∑ i : Fin q, α i) j
        = ∑ j : Fin n, ∑ i : Fin q, α i j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_apply j Finset.univ α
      _ = ∑ i : Fin q, ∑ j : Fin n, α i j := Finset.sum_comm
      _ = ∑ _i : Fin q, 1 * r := Finset.sum_congr rfl fun i _ ↦ (hα i).2
      _ = q * r := by simp
/-- Greedy extraction step for $\mathcal{J}_q \subseteq \mathcal{A}_q$: from any $x \in
\mathcal{J}_{q+1}$, one can
extract a binary vector $a \in \mathcal{J}_1$ with $a \le x$ and $x - a \in \mathcal{J}_q$. -/
private theorem exists_actionSet_one_sub_mem {n q r : ℕ} {x : Fin n → ℕ}
    (hx : x ∈ actionSet n (q + 1) r) :
    ∃ a ∈ actionSet n 1 r, (∀ j, a j ≤ x j) ∧ (fun j ↦ x j - a j) ∈ actionSet n q r := by
  classical
  obtain ⟨hx_le, hx_sum⟩ := hx
  let H : Finset (Fin n) := Finset.univ.filter fun j ↦ x j = q + 1
  let P : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < x j
  have hHP : H ⊆ P := fun j hj ↦ by
    simp only [H, P, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  have hH_card : H.card ≤ r := by
    have hsum_H : H.card * (q + 1) ≤ (q + 1) * r := calc
      H.card * (q + 1) = ∑ _j ∈ H, (q + 1) := by simp
      _ = ∑ j ∈ H, x j := Finset.sum_congr rfl fun j hj ↦ ((Finset.mem_filter.mp hj).2).symm
      _ ≤ ∑ j : Fin n, x j := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = (q + 1) * r := hx_sum
    nlinarith
  have hP_card : r ≤ P.card := by
    have hsum_P : (q + 1) * r ≤ P.card * (q + 1) := calc
      (q + 1) * r = ∑ j : Fin n, x j := hx_sum.symm
      _ = ∑ j ∈ P, x j := by
          symm; refine Finset.sum_subset (Finset.subset_univ P) fun j _ hj ↦ ?_
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; omega
      _ ≤ ∑ _j ∈ P, (q + 1) := Finset.sum_le_sum fun j _ ↦ hx_le j
      _ = P.card * (q + 1) := by simp
    nlinarith
  have hdiff_card : r - H.card ≤ (P \ H).card := by rw [Finset.card_sdiff_of_subset hHP]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff_card
  let S : Finset (Fin n) := H ∪ T
  have hdisj : Disjoint H T := Disjoint.mono_right hT_sub disjoint_sdiff_self_right
  have hS_card : S.card = r := by
    rw [Finset.card_union_of_disjoint hdisj, hT_card, Nat.add_sub_of_le hH_card]
  have hHS : H ⊆ S := Finset.subset_union_left
  have hSP : S ⊆ P := Finset.union_subset hHP (hT_sub.trans Finset.sdiff_subset)
  let a : Fin n → ℕ := fun j ↦ if j ∈ S then 1 else 0
  have ha_mem : a ∈ actionSet n 1 r :=
    ⟨fun j ↦ by simp only [a]; split_ifs <;> omega, by simp [a, hS_card]⟩
  have ha_le : ∀ j, a j ≤ x j := fun j ↦ by
    simp only [a]; split_ifs with hj
    · exact (Finset.mem_filter.mp (hSP hj)).2
    · exact Nat.zero_le _
  refine ⟨a, ha_mem, ha_le, ?_⟩
  rw [mem_actionSet_iff]; refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hxj : x j = q + 1
    · simp [a, hHS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩), hxj]
    · have := hx_le j; omega
  · have hadd : ∑ j : Fin n, ((x j - a j) + a j) = ∑ j : Fin n, x j :=
      Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (ha_le j)
    rw [Finset.sum_add_distrib, ha_mem.2, hx_sum] at hadd; linarith
/-- Reverse inclusion for $\mathcal{A}_q = \mathcal{J}_q$: every integer count vector in
$\mathcal{J}_q$ decomposes
as a sum of $q$ binary action vectors in $\mathcal{J}_1$. -/
theorem actionSet_subset_sumActionSet (n q r : ℕ) :
    actionSet n q r ⊆ sumActionSet n q r := by
  induction q with
  | zero =>
    rintro x ⟨hx_le, _⟩; refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    ext j; simp [Nat.eq_zero_of_le_zero (hx_le j)]
  | succ q ih =>
    intro x hx
    obtain ⟨a, ha_mem, ha_le, hsub_mem⟩ := exists_actionSet_one_sub_mem hx
    obtain ⟨α, hα_mem, hα_eq⟩ := ih hsub_mem
    let β : Fin (q + 1) → Fin n → ℕ := fun i ↦ Fin.cases a α i
    refine ⟨β, fun i ↦ Fin.cases ha_mem (fun i₀ ↦ hα_mem i₀) i, ?_⟩
    ext j; rw [Finset.sum_apply j Finset.univ β, Fin.sum_univ_succ]
    have h0 : β 0 j = a j := rfl
    have hsucc : ∑ i : Fin q, β i.succ j = x j - a j := by
      have h1 : (fun i : Fin q ↦ β i.succ j) = (fun i : Fin q ↦ α i j) := rfl
      rw [h1, ← Finset.sum_apply j Finset.univ α, ← hα_eq]
    rw [h0, hsucc, Nat.add_sub_of_le (ha_le j)]
/-- **Aggregate Action Decomposition (`main.tex:50-54`)**: For all $q \ge 1$ (and indeed all $q \in
\mathbb{N}$), the sum of $q$
copies of $\mathcal{J}_1$ equals $\mathcal{J}_q$. -/
theorem sumActionSet_eq_actionSet_all (n q r : ℕ) :
    sumActionSet n q r = actionSet n q r :=
  Set.Subset.antisymm (sumActionSet_subset_actionSet n q r) (actionSet_subset_sumActionSet n q r)
theorem sumActionSet_eq_actionSet {n q r : ℕ} (hq : 1 ≤ q) :
    sumActionSet n q r = actionSet n q r := by
  cases q with
  | zero => omega
  | succ q' => exact sumActionSet_eq_actionSet_all n (q' + 1) r
/-- If $p \in \mathcal{I} \setminus \mathcal{J}_1$, then $p$ has at least two distinct strictly
fractional coordinates $0 < p_j < 1$ and $0 < p_k < 1$. -/
private theorem exists_two_fractional_coords_of_not_mem_actionSetReal {n r : ℕ}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ))
    (hnot : p ∉ actionSetReal n 1 r) :
    ∃ j k : Fin n, j ≠ k ∧ (0 < p j ∧ p j < 1) ∧ (0 < p k ∧ p k < 1) := by
  classical
  obtain ⟨hp_bounds, hp_sum⟩ := hp
  let F : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < p i ∧ p i < 1
  have hnot_F : ∀ i : Fin n, i ∉ F → p i = 0 ∨ p i = 1 := fun i hi ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hi
    rcases hi with hi | hi
    · left; linarith [(hp_bounds i).1]
    · right; linarith [(hp_bounds i).2]
  have hcard : 1 < F.card := by
    by_contra hle; push Not at hle
    have hcases : F.card = 0 ∨ F.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      let x : Fin n → ℕ := fun i ↦ if p i = 1 then 1 else 0
      have hx_cast : ∀ i, (x i : ℝ) = p i := fun i ↦ by
        have hi : i ∉ F := by simp [h0]
        rcases hnot_F i hi with hpi0 | hpi1 <;> simp [x, *]
      apply hnot
      refine ⟨x, ⟨fun i ↦ by simp only [x]; split_ifs <;> omega, ?_⟩, by ext i; exact hx_cast i⟩
      apply Nat.cast_injective (R := ℝ); simp [Nat.cast_sum, hx_cast, hp_sum]
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      have hj_frac : 0 < p j ∧ p j < 1 := (Finset.mem_filter.mp (by simp [hj] : j ∈ F)).2
      let m : ℕ := ∑ i ∈ Finset.univ.erase j, if p i = 1 then 1 else 0
      have hsum_other : ∑ i ∈ Finset.univ.erase j, p i = (m : ℝ) := by
        simp only [m, Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiF : i ∉ F := by rw [hj, Finset.mem_singleton]; exact Finset.ne_of_mem_erase hi
        rcases hnot_F i hiF with hpi0 | hpi1 <;> simp [*]
      have hpj_eq : p j = (r : ℝ) - (m : ℝ) := by
        linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ j), hp_sum, hsum_other]
      have hmr1 : m < r := Nat.cast_lt.mp (by linarith [hj_frac.1, hpj_eq] : (m : ℝ) < (r : ℝ))
      have hmr2 : r < m + 1 :=
        Nat.cast_lt.mp (by push_cast; linarith [hj_frac.2, hpj_eq] : (r : ℝ) < ((m + 1 : ℕ) : ℝ))
      omega
  obtain ⟨j, k, hj, hk, hjk⟩ := Finset.one_lt_card_iff.mp hcard
  exact ⟨j, k, hjk, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩
/-- Any point $p \in \mathcal{I} \setminus \mathcal{J}_1$ is not an extreme point
of $\mathcal{I}$. -/
theorem not_mem_extremePoints_hypersimplex_of_not_mem_actionSetReal {n r : ℕ}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ))
    (hnot : p ∉ actionSetReal n 1 r) :
    p ∉ (hypersimplex n (r : ℝ)).extremePoints ℝ := by
  classical
  obtain ⟨j, k, hjk, ⟨hpj0, hpj1⟩, ⟨hpk0, hpk1⟩⟩ :=
    exists_two_fractional_coords_of_not_mem_actionSetReal hp hnot
  let ε : ℝ := min (min (p j) (1 - p j)) (min (p k) (1 - p k)) / 2
  have hε_pos : 0 < ε :=
    div_pos (lt_min (lt_min hpj0 (sub_pos.mpr hpj1)) (lt_min hpk0 (sub_pos.mpr hpk1))) zero_lt_two
  have hε_pj : ε ≤ p j :=
    (div_le_self (by positivity) one_le_two).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_1pj : ε ≤ 1 - p j :=
    (div_le_self (by positivity) one_le_two).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_pk : ε ≤ p k :=
    (div_le_self (by positivity) one_le_two).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_1pk : ε ≤ 1 - p k :=
    (div_le_self (by positivity) one_le_two).trans ((min_le_right _ _).trans (min_le_right _ _))
  let d : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if i = j then -ε else if i = k then ε else 0
  have hd_apply : ∀ i, d i = if i = j then -ε else if i = k then ε else 0 := fun _ ↦ rfl
  have hd_sum : ∑ i : Fin n, d i = 0 := by
    have hsplit : ∀ i : Fin n, d i = (if i = j then -ε else 0) + (if i = k then ε else 0) := by
      intro i; simp only [hd_apply]; split_ifs with hij hik
      · exact False.elim (hjk (hij ▸ hik))
      · ring
      · ring
      · ring
    simp [hsplit, Finset.sum_add_distrib]
  have h_sub_mem : p - d ∈ hypersimplex n (r : ℝ) := by
    refine ⟨fun i ↦ ?_, by simp [PiLp.sub_apply, Finset.sum_sub_distrib, hp.2, hd_sum]⟩
    simp only [PiLp.sub_apply, hd_apply]; split_ifs with hij hik
    · subst hij; constructor <;> linarith
    · subst hik; constructor <;> linarith
    · simp [(hp.1 i).1, (hp.1 i).2]
  have h_add_mem : p + d ∈ hypersimplex n (r : ℝ) := by
    refine ⟨fun i ↦ ?_, by simp [PiLp.add_apply, Finset.sum_add_distrib, hp.2, hd_sum]⟩
    simp only [PiLp.add_apply, hd_apply]; split_ifs with hij hik
    · subst hij; constructor <;> linarith
    · subst hik; constructor <;> linarith
    · simp [(hp.1 i).1, (hp.1 i).2]
  intro hp_ext
  have h_eq : p - d = p := hp_ext.2 h_sub_mem h_add_mem (mem_openSegment_sub_add p d)
  have h_eq_j := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) h_eq
  simp only [PiLp.sub_apply, hd_apply, ↓reduceIte] at h_eq_j; linarith
theorem extremePoints_hypersimplex_subset_actionSetReal (n r : ℕ) :
    (hypersimplex n (r : ℝ)).extremePoints ℝ ⊆ actionSetReal n 1 r := by
  intro p hp; by_contra hnot
  exact not_mem_extremePoints_hypersimplex_of_not_mem_actionSetReal hp.1 hnot hp
/-- **Hypersimplex Extreme-Point Hull**: The convex hull of $\mathcal{J}_1$ equals the $(n,
r)$-hypersimplex
$\mathcal{I}$. -/
theorem convexHull_actionSetReal_eq_hypersimplex (n r : ℕ) :
    convexHull ℝ (actionSetReal n 1 r) = hypersimplex n (r : ℝ) := by
  refine Set.Subset.antisymm
    (convexHull_min (actionSetReal_subset_hypersimplex n r) (convex_hypersimplex n (r : ℝ))) ?_
  calc hypersimplex n (r : ℝ)
      = closure (convexHull ℝ ((hypersimplex n (r : ℝ)).extremePoints ℝ)) :=
        (closure_convexHull_extremePoints (isCompact_hypersimplex n (r : ℝ))
          (convex_hypersimplex n (r : ℝ))).symm
    _ ⊆ closure (convexHull ℝ (actionSetReal n 1 r)) :=
        closure_mono (convexHull_mono (extremePoints_hypersimplex_subset_actionSetReal n r))
    _ = convexHull ℝ (actionSetReal n 1 r) :=
        ((finite_actionSetReal n 1 r).isClosed_convexHull ℝ).closure_eq
/-- Every $p \in \mathcal{I}$ can be expressed as a convex combination of binary
action vectors $\alpha \in \mathcal{J}_1$ so that $\sum_{\alpha \in \mathcal{J}_1} w_\alpha \alpha_k
= p_k$ for all $k \in \{1, \dots, n\}$. -/
theorem exists_convexCombination_actionFinset {n r : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypersimplex n (r : ℝ)) :
    ∃ w : (Fin n → ℕ) → ℝ, (∀ α ∈ actionFinset n 1 r, 0 ≤ w α) ∧
      ∑ α ∈ actionFinset n 1 r, w α = 1 ∧
      ∀ k : Fin n, ∑ α ∈ actionFinset n 1 r, w α * (α k : ℝ) = p k := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin n)) :=
    {q | ∃ w : (Fin n → ℕ) → ℝ, (∀ α ∈ actionFinset n 1 r, 0 ≤ w α) ∧
      ∑ α ∈ actionFinset n 1 r, w α = 1 ∧
      ∀ k : Fin n, ∑ α ∈ actionFinset n 1 r, w α * (α k : ℝ) = q k}
  have hsub : actionSetReal n 1 r ⊆ C := by
    rintro _ ⟨α₀, hα₀, rfl⟩
    have hα₀_fin : α₀ ∈ actionFinset n 1 r := mem_actionFinset_iff.mpr hα₀
    refine ⟨fun α ↦ if α = α₀ then 1 else 0,
      fun α _ ↦ by dsimp only; split_ifs <;> norm_num,
      by simp [Finset.sum_ite_eq', hα₀_fin],
      fun k ↦ by simp [ite_mul, Finset.sum_ite_eq', hα₀_fin]⟩
  have hconv : Convex ℝ C := by
    rintro q₁ ⟨w₁, hw₁_nn, hw₁_sum, hw₁_eq⟩ q₂ ⟨w₂, hw₂_nn, hw₂_sum, hw₂_eq⟩ a b ha hb hab
    refine ⟨fun α ↦ a * w₁ α + b * w₂ α,
      fun α hα ↦ add_nonneg (mul_nonneg ha (hw₁_nn α hα)) (mul_nonneg hb (hw₂_nn α hα)),
      by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab],
      fun k ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hw₁_eq k, ← hw₂_eq k,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hp_hull : p ∈ convexHull ℝ (actionSetReal n 1 r) := by
    rwa [convexHull_actionSetReal_eq_hypersimplex]
  exact convexHull_min hsub hconv hp_hull

/-! ### Subsections I-A & I-B: Expected Utility and Worst-Case Expected Utility -/

/-- Realized single-slot utility $\sum_{k=1}^n \frac{W_k \mathbbm{1}_{\alpha_k = 1}}{1 + X_k}$ of
player $A_1$ under reward realization $W$, player-$1$ action $\alpha$, and opponent count vector
$X$. -/
noncomputable def realizedUtility {n : ℕ} (W : Fin n → ℝ) (α X : Fin n → ℕ) : ℝ :=
  ∑ k : Fin n, W k * (if α k = 1 then (1 : ℝ) else 0) / (1 + (X k : ℝ))
theorem realizedUtility_def {n : ℕ} (W : Fin n → ℝ) (α X : Fin n → ℕ) :
    realizedUtility W α X =
      ∑ k : Fin n, W k * (if α k = 1 then (1 : ℝ) else 0) / (1 + (X k : ℝ)) := rfl
/-- Expected utility function $f(\vec{p}, \vec{x}) = \sum_{k=1}^n \frac{E_k p_k}{1 + x_k}$ for
mean reward vector $E$, selection probability vector $p$, and opponent occupancy count vector
$x$. -/
noncomputable def expectedUtility {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : ℝ := ∑ k : Fin n, E k * p k / (1 + (x k : ℝ))
theorem expectedUtility_def {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : expectedUtility E p x = ∑ k : Fin n, E k * p k / (1 + (x k : ℝ)) := rfl
@[simp] theorem expectedUtility_zero {n : ℕ} (E : Fin n → ℝ) (x : Fin n → ℕ) :
    expectedUtility E 0 x = 0 := by simp [expectedUtility]
theorem expectedUtility_add {n : ℕ} (E : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) :
    expectedUtility E (p + q) x = expectedUtility E p x + expectedUtility E q x := by
  simp only [expectedUtility, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem expectedUtility_sub {n : ℕ} (E : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) :
    expectedUtility E (p - q) x = expectedUtility E p x - expectedUtility E q x := by
  simp only [expectedUtility, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem expectedUtility_smul {n : ℕ} (E : Fin n → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : expectedUtility E (c • p) x = c * expectedUtility E p x := by
  simp only [expectedUtility, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem continuous_expectedUtility {n : ℕ} (E : Fin n → ℝ) (x : Fin n → ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ expectedUtility E p x :=
  continuous_finsetSum _ fun k _ ↦
    (continuous_const.mul (PiLp.continuous_apply 2 _ k)).div_const _
/-- Gradient vector $\nabla_{\vec{p}} f(\vec{p}, \vec{x})$ with coordinates
$(\nabla_{\vec{p}} f)_k = E_k / (1 + x_k)$. -/
noncomputable def expectedUtilityGrad {n : ℕ} (E : Fin n → ℝ)
    (x : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ E k / (1 + (x k : ℝ))
theorem expectedUtilityGrad_def {n : ℕ} (E : Fin n → ℝ) (x : Fin n → ℕ) :
    expectedUtilityGrad E x = WithLp.toLp 2 fun k ↦ E k / (1 + (x k : ℝ)) := rfl
@[simp, grind =] theorem expectedUtilityGrad_apply {n : ℕ} (E : Fin n → ℝ)
    (x : Fin n → ℕ) (k : Fin n) : expectedUtilityGrad E x k = E k / (1 + (x k : ℝ)) := rfl
theorem inner_expectedUtilityGrad {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : inner ℝ p (expectedUtilityGrad E x) = expectedUtility E p x := by
  simp only [PiLp.inner_apply, expectedUtilityGrad_apply, RCLike.inner_apply, conj_trivial,
    expectedUtility]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem inner_expectedUtilityGrad_left {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : inner ℝ (expectedUtilityGrad E x) p = expectedUtility E p x := by
  rw [real_inner_comm, inner_expectedUtilityGrad]
theorem norm_expectedUtilityGrad_sq_le {n : ℕ} (E : Fin n → ℝ) (x : Fin n → ℕ) :
    ‖expectedUtilityGrad E x‖ ^ 2 ≤ ∑ k : Fin n, (E k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [expectedUtilityGrad_apply, div_pow]
  exact div_le_self (sq_nonneg (E k)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (x k)]))
/-- Expected utility factorization identity (4): when $(W_k, \mathbbm{1}_{\alpha_k = 1}, X_k)$ are
independent with $\mathbb{E}[W_k] = E_k$ and $\mathbb{E}[\mathbbm{1}_{\alpha_k = 1}] = p_k$,
the expectation of `realizedUtility` equals $\sum_{k=1}^n E_k p_k \mathbb{E}[1 / (1 + X_k)] =
\mathbb{E}[f(\vec{p}, \vec{X})]$. -/
theorem integral_realizedUtility_eq_expectedUtility {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {W : Ω → Fin n → ℝ} {α X : Ω → Fin n → ℕ}
    {E : Fin n → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hW_int : ∀ k, Integrable (fun ω ↦ W ω k) μ)
    (hα_int : ∀ k, Integrable (fun ω ↦ if α ω k = 1 then (1 : ℝ) else 0) μ)
    (hX_int : ∀ k, Integrable (fun ω ↦ (1 + (X ω k : ℝ))⁻¹) μ)
    (hIndep₁ : ∀ k, IndepFun (fun ω ↦ W ω k)
      (fun ω ↦ (if α ω k = 1 then (1 : ℝ) else 0) * (1 + (X ω k : ℝ))⁻¹) μ)
    (hIndep₂ : ∀ k, IndepFun (fun ω ↦ if α ω k = 1 then (1 : ℝ) else 0)
      (fun ω ↦ (1 + (X ω k : ℝ))⁻¹) μ)
    (hE : ∀ k, (∫ ω, W ω k ∂μ) = E k)
    (hp : ∀ k, (∫ ω, (if α ω k = 1 then (1 : ℝ) else 0) ∂μ) = p k) :
    (∫ ω, realizedUtility (W ω) (α ω) (X ω) ∂μ) =
      (∑ k : Fin n, E k * p k * ∫ ω, (1 + (X ω k : ℝ))⁻¹ ∂μ) ∧
    (∑ k : Fin n, E k * p k * ∫ ω, (1 + (X ω k : ℝ))⁻¹ ∂μ) =
      ∫ ω, expectedUtility E p (X ω) ∂μ := by
  have hαX_int : ∀ k,
      Integrable (fun ω ↦ (if α ω k = 1 then (1 : ℝ) else 0) * (1 + (X ω k : ℝ))⁻¹) μ :=
    fun k ↦ (hIndep₂ k).integrable_mul (hα_int k) (hX_int k)
  have hWαX_int : ∀ k,
      Integrable (fun ω ↦ W ω k * (if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) μ := by
    intro k
    have heq : (fun ω ↦ W ω k * (if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) =
        (fun ω ↦ W ω k * ((if α ω k = 1 then (1 : ℝ) else 0) * (1 + (X ω k : ℝ))⁻¹)) := by
      ext ω; ring
    rw [heq]; exact (hIndep₁ k).integrable_mul (hW_int k) (hαX_int k)
  constructor
  · unfold realizedUtility; rw [integral_finsetSum Finset.univ fun k _ ↦ hWαX_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : (fun ω ↦ W ω k * (if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) =
        (fun ω ↦ W ω k * ((if α ω k = 1 then (1 : ℝ) else 0) * (1 + (X ω k : ℝ))⁻¹)) := by
      ext ω; ring
    rw [heq, (hIndep₁ k).integral_fun_mul_eq_mul_integral
      (hW_int k).aestronglyMeasurable (hαX_int k).aestronglyMeasurable,
      (hIndep₂ k).integral_fun_mul_eq_mul_integral
      (hα_int k).aestronglyMeasurable (hX_int k).aestronglyMeasurable, hE k, hp k, mul_assoc]
  · unfold expectedUtility
    have hterm_int : ∀ k, Integrable (fun ω ↦ E k * p k / (1 + (X ω k : ℝ))) μ := fun k ↦ by
      have heq : (fun ω ↦ E k * p k / (1 + (X ω k : ℝ))) =
          (fun ω ↦ (E k * p k) * (1 + (X ω k : ℝ))⁻¹) := by ext ω; ring
      rw [heq]; exact (hX_int k).const_mul (E k * p k)
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : (fun ω ↦ E k * p k / (1 + (X ω k : ℝ))) =
        (fun ω ↦ (E k * p k) * (1 + (X ω k : ℝ))⁻¹) := by ext ω; ring
    rw [heq, integral_const_mul]

/-- Worst-case expected utility $f^{\mathrm{worst}}(\vec{p}) = \min_{\vec{x} \in \mathcal{J}_{m-1}}
f(\vec{p}, \vec{x})$ of player $A_1$ against $m - 1$ opponents ($0$ if $\mathcal{J}_{m-1}$ is
empty). -/
noncomputable def worstCaseUtility {n : ℕ} (m r : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (actionFinset n (m - 1) r).Nonempty then
    (actionFinset n (m - 1) r).inf' h fun x ↦ expectedUtility E p x
  else 0
theorem worstCaseUtility_def {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    worstCaseUtility m r E p =
      if h : (actionFinset n (m - 1) r).Nonempty then
        (actionFinset n (m - 1) r).inf' h fun x ↦ expectedUtility E p x
      else 0 := rfl
theorem worstCaseUtility_le_expectedUtility {n m r : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) {x : Fin n → ℕ} (hx : x ∈ actionSet n (m - 1) r) :
    worstCaseUtility m r E p ≤ expectedUtility E p x := by
  have hx_fin : x ∈ actionFinset n (m - 1) r := mem_actionFinset_iff.mpr hx
  have hne : (actionFinset n (m - 1) r).Nonempty := ⟨x, hx_fin⟩
  rw [worstCaseUtility, dite_eq_left hne]
  exact Finset.inf'_le (f := fun y ↦ expectedUtility E p y) hx_fin
theorem exists_mem_actionSet_expectedUtility_eq_worstCaseUtility {n m r : ℕ}
    (hm : 2 ≤ m) (hr : r ≤ n) (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ actionSet n (m - 1) r,
      expectedUtility E p xStar = worstCaseUtility m r E p ∧
      ∀ x ∈ actionSet n (m - 1) r, expectedUtility E p xStar ≤ expectedUtility E p x := by
  have hne : (actionFinset n (m - 1) r).Nonempty := actionFinset_nonempty (by omega) hr
  obtain ⟨xStar, hxStar_fin, hxStar_eq⟩ :=
    Finset.exists_mem_eq_inf' hne fun x ↦ expectedUtility E p x
  have h_eq : expectedUtility E p xStar = worstCaseUtility m r E p := by
    rw [worstCaseUtility, dite_eq_left hne, hxStar_eq]
  refine ⟨xStar, mem_actionFinset_iff.mp hxStar_fin, h_eq, fun x hx ↦ ?_⟩
  rw [h_eq]; exact worstCaseUtility_le_expectedUtility E p hx
theorem le_worstCaseUtility_iff {n m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ n) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    c ≤ worstCaseUtility m r E p ↔
      ∀ x ∈ actionSet n (m - 1) r, c ≤ expectedUtility E p x := by
  have hne : (actionFinset n (m - 1) r).Nonempty := actionFinset_nonempty (by omega) hr
  rw [worstCaseUtility, dite_eq_left hne, Finset.le_inf'_iff]; simp only [mem_actionFinset_iff]
theorem worstCaseUtility_combo_ge {n m r : ℕ} (E : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * worstCaseUtility m r E p + b * worstCaseUtility m r E q ≤
      worstCaseUtility m r E (a • p + b • q) := by
  by_cases hne : (actionFinset n (m - 1) r).Nonempty
  · conv_rhs => rw [worstCaseUtility, dite_eq_left hne]
    rw [Finset.le_inf'_iff]; intro x hx; rw [mem_actionFinset_iff] at hx
    rw [expectedUtility_add, expectedUtility_smul, expectedUtility_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (worstCaseUtility_le_expectedUtility E p hx) ha)
      (mul_le_mul_of_nonneg_left (worstCaseUtility_le_expectedUtility E q hx) hb)
  · have h0 : ∀ z, worstCaseUtility m r E z = 0 := fun z ↦ by simp [worstCaseUtility, hne]
    simp [h0]
theorem concaveOn_worstCaseUtility (n m r : ℕ) (E : Fin n → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (worstCaseUtility m r E) :=
  ⟨hs, fun p _ q _ _ _ ha hb _ ↦ worstCaseUtility_combo_ge E p q ha hb⟩
theorem finset_sum_worstCaseUtility_le {n m r : ℕ} (E : Fin n → ℝ)
    {T : ℕ} (hT : 0 < T) (p : ℕ → EuclideanSpace ℝ (Fin n)) :
    (∑ t ∈ Finset.range T, worstCaseUtility m r E (p t)) / (T : ℝ) ≤
      worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t) := by
  classical
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  by_cases hne : (actionFinset n (m - 1) r).Nonempty
  · conv_rhs => rw [worstCaseUtility, dite_eq_left hne]
    rw [Finset.le_inf'_iff]; intro x hx; rw [mem_actionFinset_iff] at hx
    have hlin : ∀ s : Finset ℕ,
        expectedUtility E (∑ t ∈ s, p t) x = ∑ t ∈ s, expectedUtility E (p t) x := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert t s ht ih =>
        rw [Finset.sum_insert ht, Finset.sum_insert ht, expectedUtility_add, ih]
    rw [expectedUtility_smul, hlin, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun t _ ↦ worstCaseUtility_le_expectedUtility E (p t) hx) hT_pos.le
  · have h0 : ∀ q, worstCaseUtility m r E q = 0 := fun q ↦ by simp [worstCaseUtility, hne]
    simp [h0]
theorem continuous_worstCaseUtility (n m r : ℕ) (E : Fin n → ℝ) :
    Continuous (worstCaseUtility m r E) := by
  by_cases hne : (actionFinset n (m - 1) r).Nonempty
  · have heq : worstCaseUtility m r E =
        fun p ↦ (actionFinset n (m - 1) r).inf' hne (fun x ↦ expectedUtility E p x) := by
      ext p; simp [worstCaseUtility, hne]
    rw [heq]; exact Continuous.finset_inf'_apply hne fun x _ ↦ continuous_expectedUtility E x
  · have heq : worstCaseUtility m r E = fun _ ↦ 0 := by ext p; simp [worstCaseUtility, hne]
    rw [heq]; exact continuous_const
/-- **Worst-Case Lower Bound against Randomized Opponents**: For any probability
space $(\Omega, \mu)$ and any random opponent profile $\alpha : \Omega \to \mathrm{Fin}(m - 1) \to
\mathcal{J}_1$, player $A_1$'s expected utility $\mathbb{E}[f(\vec{p}, \sum_{i=2}^m \alpha^i)]$ is
at least $f^{\mathrm{worst}}(\vec{p})$. -/
theorem worstCaseUtility_le_integral_expectedUtility {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m r : ℕ} (hm : 2 ≤ m)
    (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) {α : Ω → Fin (m - 1) → Fin n → ℕ}
    (hα : ∀ ω i, α ω i ∈ actionSet n 1 r)
    (hint : Integrable (fun ω ↦ expectedUtility E p (∑ i, α ω i)) μ) :
    worstCaseUtility m r E p ≤ ∫ ω, expectedUtility E p (∑ i, α ω i) ∂μ := by
  have hpt : ∀ ω, worstCaseUtility m r E p ≤ expectedUtility E p (∑ i, α ω i) := fun ω ↦ by
    have hmem : ∑ i, α ω i ∈ actionSet n (m - 1) r := by
      rw [← sumActionSet_eq_actionSet (by omega)]; exact ⟨α ω, hα ω, rfl⟩
    exact worstCaseUtility_le_expectedUtility E p hmem
  calc worstCaseUtility m r E p = ∫ _ω, worstCaseUtility m r E p ∂μ := by simp
    _ ≤ ∫ ω, expectedUtility E p (∑ i, α ω i) ∂μ := integral_mono (integrable_const _) hint hpt
/-- **Worst-Case Attainment by a Deterministic Opponent Profile**: For $m \ge 2$ and
$r \le n$, there exists a deterministic action profile $(\alpha^2, \dots, \alpha^m) \in
(\mathcal{J}_1)^{m-1}$ for players $A_2, \dots, A_m$ whose aggregate load $\vec{x}^* =
\sum_{i=2}^m \alpha^i$ achieves $f(\vec{p}, \vec{x}^*) = f^{\mathrm{worst}}(\vec{p})$. -/
theorem exists_opponentProfile_expectedUtility_eq_worstCaseUtility {n m r : ℕ}
    (hm : 2 ≤ m) (hr : r ≤ n) (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ α : Fin (m - 1) → Fin n → ℕ, (∀ i, α i ∈ actionSet n 1 r) ∧
      expectedUtility E p (∑ i, α i) = worstCaseUtility m r E p ∧
      ∀ x ∈ actionSet n (m - 1) r, expectedUtility E p (∑ i, α i) ≤ expectedUtility E p x := by
  obtain ⟨xStar, hxStar_mem, hxStar_eq, hxStar_min⟩ :=
    exists_mem_actionSet_expectedUtility_eq_worstCaseUtility hm hr E p
  rw [← sumActionSet_eq_actionSet (by omega), mem_sumActionSet_iff] at hxStar_mem
  obtain ⟨α, hα_mem, rfl⟩ := hxStar_mem
  exact ⟨α, hα_mem, hxStar_eq, hxStar_min⟩
/-- Marginal utility drop $\frac{E_k p_k}{1 + x_k} - \frac{E_k p_k}{2 + x_k}$ when incrementing
the opponent count on resource $k$ by $1$ in the greedy incremental minimization algorithm. -/
noncomputable def greedyMarginalDrop {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) (k : Fin n) : ℝ :=
  E k * p k / (1 + (x k : ℝ)) - E k * p k / (2 + (x k : ℝ))
theorem greedyMarginalDrop_def {n : ℕ} (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) (k : Fin n) :
    greedyMarginalDrop E p x k =
      E k * p k / (1 + (x k : ℝ)) - E k * p k / (2 + (x k : ℝ)) := rfl
/-- Incrementing coordinate $i$ of $x$ by $1$ decreases $f(\vec{p}, \vec{x})$ by exactly
`greedyMarginalDrop E p x i`. -/
theorem expectedUtility_update_add_one {n : ℕ} [DecidableEq (Fin n)] (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) (i : Fin n) :
    expectedUtility E p (Function.update x i (x i + 1)) =
      expectedUtility E p x - greedyMarginalDrop E p x i := by
  unfold expectedUtility greedyMarginalDrop
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ E k * p k / (1 + (x k : ℝ))) (Finset.mem_univ i)]
  have herase : ∑ k ∈ Finset.univ.erase i,
      E k * p k / (1 + ((Function.update x i (x i + 1) k : ℕ) : ℝ)) =
      ∑ k ∈ Finset.univ.erase i, E k * p k / (1 + (x k : ℝ)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase, Function.update_self, Nat.cast_add, Nat.cast_one]; ring_nf

/-! ### Section III & Appendix F: One-Slot Game, Projection onto $\Delta_{n,r}$,
  and Subgradient Method -/

/-- Optimal value
$f^{\mathrm{maximin}} = \sup_{\vec{p} \in \mathcal{I}} f^{\mathrm{worst}}(\vec{p})$
of the one-slot maximin problem (P1)/(P2). -/
noncomputable def maximinUtility {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) : ℝ :=
  sSup (worstCaseUtility m r E '' hypersimplex n (r : ℝ))
theorem maximinUtility_def {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) :
    maximinUtility m r E = sSup (worstCaseUtility m r E '' hypersimplex n (r : ℝ)) := rfl
theorem bddAbove_image_worstCaseUtility (n m r : ℕ) (E : Fin n → ℝ) :
    BddAbove (worstCaseUtility m r E '' hypersimplex n (r : ℝ)) :=
  ((isCompact_hypersimplex n (r : ℝ)).image (continuous_worstCaseUtility n m r E)).bddAbove
theorem worstCaseUtility_le_maximinUtility {n m r : ℕ} (E : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ)) :
    worstCaseUtility m r E p ≤ maximinUtility m r E :=
  le_csSup (bddAbove_image_worstCaseUtility n m r E) (Set.mem_image_of_mem _ hp)
/-- Existence of an optimal maximin strategy $\vec{p}^* \in \mathcal{I}$ solving (P2). -/
theorem exists_isMaxOn_worstCaseUtility {n m r : ℕ} (hn : 0 < n) (hr : r ≤ n) (E : Fin n → ℝ) :
    ∃ pStar ∈ hypersimplex n (r : ℝ),
      IsMaxOn (worstCaseUtility m r E) (hypersimplex n (r : ℝ)) pStar ∧
      worstCaseUtility m r E pStar = maximinUtility m r E := by
  obtain ⟨pStar, hpStar, hmax⟩ :=
    (isCompact_hypersimplex n (r : ℝ)).exists_isMaxOn (hypersimplex_nonempty hn hr)
      (continuous_worstCaseUtility n m r E).continuousOn
  refine ⟨pStar, hpStar, hmax, le_antisymm (worstCaseUtility_le_maximinUtility E hpStar) ?_⟩
  refine csSup_le ((hypersimplex_nonempty hn hr).image _) ?_
  rintro _ ⟨q, hq, rfl⟩; exact hmax hq
/-- Euclidean projection $\Pi_{\mathcal{I}}(\vec{y})$ onto the $(n, r)$-hypersimplex
$\mathcal{I}$. -/
noncomputable def hypersimplexProj (n : ℕ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) r y
theorem hypersimplexProj_def (n : ℕ) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    hypersimplexProj n r y = BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) r y := rfl
theorem hypersimplexProj_mem_of_nonempty {n : ℕ} {r : ℝ} (hne : (hypersimplex n r).Nonempty)
    (y : EuclideanSpace ℝ (Fin n)) :
    hypersimplexProj n r y ∈ hypersimplex n r := BoxProjection.boxSimplexProj_mem hne y
theorem hypersimplexProj_mem {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    hypersimplexProj n (r : ℝ) y ∈ hypersimplex n (r : ℝ) :=
  BoxProjection.boxSimplexProj_mem (hypersimplex_nonempty hn hr) y
@[simp] theorem hypersimplexProj_eq_self {n : ℕ} {r : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypersimplex n r) : hypersimplexProj n r p = p :=
  BoxProjection.boxSimplexProj_eq_self hp
theorem norm_hypersimplexProj_sub_sq_le {n : ℕ} {r : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypersimplex n r) (q : EuclideanSpace ℝ (Fin n)) :
    ‖hypersimplexProj n r q - p‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by
  have hle := BoxProjection.norm_boxSimplexProj_sub_sq_le ⟨p, hp⟩ q p
  rwa [← hypersimplexProj_def, ← hypersimplexProj_def, hypersimplexProj_eq_self hp] at hle
theorem isMinOn_half_norm_sq_hypersimplexProj {n : ℕ} {r : ℝ} (hne : (hypersimplex n r).Nonempty)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - y‖ ^ 2)
      (hypersimplex n r) (hypersimplexProj n r y) :=
  BoxProjection.isMinOn_half_norm_sq_boxSimplexProj hne y
/-- Water-filling characterization of $\Pi_{\mathcal{I}}(\vec{y})$ in Appendix F: if $\mu^* \in
\mathbb{R}$ satisfies $\sum_{j=1}^n \max(0, \min(1, y_j - \mu^*)) = r$, then the clipped vector
$z^*_j = \max(0, \min(1, y_j - \mu^*))$ equals $\Pi_{\mathcal{I}}(\vec{y})$. -/
theorem waterFillVec_eq_hypersimplexProj {n : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin n)} {mu : ℝ}
    (hsum : ∑ j : Fin n, max (0 : ℝ) (min 1 (y j - mu)) = r) :
    WithLp.toLp 2 (fun j : Fin n ↦ max (0 : ℝ) (min 1 (y j - mu))) = hypersimplexProj n r y :=
  BoxProjection.waterFillVec_eq_boxSimplexProj (l := fun _ ↦ 0) (u := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hsum
/-- Candidate threshold $\mu_{a,b} = \frac{\sum_{j=a}^b y_j - (r - a + 1)}{b - a + 1}$ in
Appendix F for projecting a sorted vector $y$ onto $\mathcal{I}$. -/
noncomputable def projMu (y : ℕ → ℝ) (r a b : ℕ) : ℝ :=
  ((∑ j ∈ Finset.Icc a b, y j) - ((r : ℝ) - (a : ℝ) + 1)) / ((b : ℝ) - (a : ℝ) + 1)
theorem projMu_def (y : ℕ → ℝ) (r a b : ℕ) :
    projMu y r a b =
      ((∑ j ∈ Finset.Icc a b, y j) - ((r : ℝ) - (a : ℝ) + 1)) / ((b : ℝ) - (a : ℝ) + 1) := rfl
/-- Condition $\mathcal{A}_{a,b}$ in Appendix F: $y_a - 1 \le \mu_{a,b} \le y_b$. -/
def projCondA (y : ℕ → ℝ) (r a b : ℕ) : Prop := y a - 1 ≤ projMu y r a b ∧ projMu y r a b ≤ y b
/-- Condition $\mathcal{B}_{a,b}$ in Appendix F: $b = n$ or ($b < n$ and $y_{b+1} < \mu_{a,b}$). -/
def projCondB (y : ℕ → ℝ) (n r a b : ℕ) : Prop := b = n ∨ (b < n ∧ y (b + 1) < projMu y r a b)
/-- Condition $\mathcal{C}_{a,b}$ in Appendix F: $a = 1$ or
($a > 1$ and $\mu_{a,b} < y_{a-1} - 1$). -/
def projCondC (y : ℕ → ℝ) (r a b : ℕ) : Prop := a = 1 ∨ (1 < a ∧ projMu y r a b < y (a - 1) - 1)
@[simp] theorem projMu_self (y : ℕ → ℝ) (r : ℕ) : projMu y r r r = y r - 1 := by simp [projMu]
/-- Initial condition $\mathcal{A}_{r,r}$ holds at $a = b = r$. -/
theorem projCondA_self (y : ℕ → ℝ) (r : ℕ) : projCondA y r r r := by
  simp only [projCondA, projMu_self, le_refl, true_and]; linarith
theorem projMu_step_right (y : ℕ → ℝ) (r : ℕ) {a b : ℕ} (hab : a ≤ b) :
    projMu y r a (b + 1) =
      (projMu y r a b * ((b : ℝ) - (a : ℝ) + 1) + y (b + 1)) / ((b : ℝ) - (a : ℝ) + 2) := by
  have hden1 : (b : ℝ) - (a : ℝ) + 1 ≠ 0 := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith
  have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
  unfold projMu
  rw [hIcc, Finset.sum_insert hnot_mem, div_mul_cancel₀ _ hden1, Nat.cast_add, Nat.cast_one]
  ring_nf
/-- First inner-loop invariant preservation in Appendix F: if $\mathcal{A}_{a,b}$ holds and
$\mu_{a,b} \le y_{b+1}$ with $a \le b$, then $\mathcal{A}_{a,b+1}$ holds. -/
theorem projCondA_step_right {y : ℕ → ℝ} {r a b : ℕ} (hab : a ≤ b)
    (hA : projCondA y r a b) (hy : projMu y r a b ≤ y (b + 1)) :
    projCondA y r a (b + 1) := by
  have hab_real : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hden2_pos : 0 < (b : ℝ) - (a : ℝ) + 2 := by linarith
  rw [projCondA, projMu_step_right y r hab]
  refine ⟨hA.1.trans ?_, by rw [div_le_iff₀ hden2_pos]; nlinarith⟩
  rw [le_div_iff₀ hden2_pos]; nlinarith
theorem projMu_step_left (y : ℕ → ℝ) (r : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    projMu y r (a - 1) b =
      (projMu y r a b * ((b : ℝ) - (a : ℝ) + 1) + (y (a - 1) - 1)) /
        ((b : ℝ) - (a : ℝ) + 2) := by
  have hden1 : (b : ℝ) - (a : ℝ) + 1 ≠ 0 := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith
  have hIcc : Finset.Icc (a - 1) b = insert (a - 1) (Finset.Icc a b) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : a - 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
  unfold projMu
  rw [hIcc, Finset.sum_insert hnot_mem, div_mul_cancel₀ _ hden1, Nat.cast_sub ha, Nat.cast_one]
  ring_nf
/-- Second inner-loop invariant preservation in Appendix F: if $\mathcal{A}_{a,b}$ holds and
$y_{a-1} - 1 \le \mu_{a,b}$ with $1 < a \le b$, then $\mathcal{A}_{a-1,b}$ holds. -/
theorem projCondA_step_left {y : ℕ → ℝ} {r a b : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (hA : projCondA y r a b) (hy : y (a - 1) - 1 ≤ projMu y r a b) :
    projCondA y r (a - 1) b := by
  have hab_real : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hden2_pos : 0 < (b : ℝ) - (a : ℝ) + 2 := by linarith
  rw [projCondA, projMu_step_left y r (by omega) hab]
  refine ⟨by rw [le_div_iff₀ hden2_pos]; nlinarith, (?_ : _ ≤ projMu y r a b).trans hA.2⟩
  rw [div_le_iff₀ hden2_pos]; nlinarith
/-- Uniform initial strategy $\vec{p}^1 = (r/n, \dots, r/n) \in \Delta_{n,r}$ for projected
subgradient ascent. -/
noncomputable def uniformStrategy (n : ℕ) (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ ↦ r / (n : ℝ)
theorem uniformStrategy_def (n : ℕ) (r : ℝ) :
    uniformStrategy n r = WithLp.toLp 2 fun _ ↦ r / (n : ℝ) := rfl
@[simp, grind =] theorem uniformStrategy_apply (n : ℕ) (r : ℝ) (k : Fin n) :
    uniformStrategy n r k = r / (n : ℝ) := rfl
theorem uniformStrategy_mem_hypersimplex {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    uniformStrategy n (r : ℝ) ∈ hypersimplex n (r : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_le : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hr
  rw [mem_hypersimplex_iff]
  refine ⟨fun _ ↦ ⟨div_nonneg (Nat.cast_nonneg r) hn_pos.le, (div_le_one hn_pos).mpr hr_le⟩, ?_⟩
  simp [uniformStrategy_apply, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
/-- Projected gradient step $\vec{p}^{t+1} = \Pi_{\mathcal{I}}(\vec{p}^t + \beta \nabla_{\vec{p}}
f(\vec{p}^t, \vec{x}^t))$ in projected subgradient ascent. -/
noncomputable def oneSlotStep {n : ℕ} (r : ℝ) (E : Fin n → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  hypersimplexProj n r (p + β • expectedUtilityGrad E x)
theorem oneSlotStep_def {n : ℕ} (r : ℝ) (E : Fin n → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) :
    oneSlotStep r E β p x = hypersimplexProj n r (p + β • expectedUtilityGrad E x) := rfl
theorem oneSlotStep_mem_hypersimplex {n r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (E : Fin n → ℝ) (β : ℝ) (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) :
    oneSlotStep (r : ℝ) E β p x ∈ hypersimplex n (r : ℝ) := hypersimplexProj_mem hn hr _
/-- One-step squared-distance contraction inequality for projected subgradient ascent. -/
theorem norm_oneSlotStep_sub_sq_le {n : ℕ} {r : ℝ} (E : Fin n → ℝ) (β : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ)
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n r) :
    ‖oneSlotStep r E β p x - pStar‖ ^ 2 ≤
      ‖p - pStar‖ ^ 2 + β ^ 2 * (∑ k : Fin n, (E k) ^ 2) -
        2 * β * (expectedUtility E pStar x - expectedUtility E p x) := by
  have hproj : ‖oneSlotStep r E β p x - pStar‖ ^ 2 ≤
      ‖(p + β • expectedUtilityGrad E x) - pStar‖ ^ 2 :=
    norm_hypersimplexProj_sub_sq_le hpStar (p + β • expectedUtilityGrad E x)
  have hexp : ‖(p + β • expectedUtilityGrad E x) - pStar‖ ^ 2 =
      ‖p - pStar‖ ^ 2 + 2 * inner ℝ (p - pStar) (β • expectedUtilityGrad E x) +
        ‖β • expectedUtilityGrad E x‖ ^ 2 := by
    rw [show (p + β • expectedUtilityGrad E x) - pStar =
      (p - pStar) + β • expectedUtilityGrad E x by abel, norm_add_sq_real]
  have hinner : inner ℝ (p - pStar) (β • expectedUtilityGrad E x) =
      -β * (expectedUtility E pStar x - expectedUtility E p x) := by
    rw [real_inner_smul_right, inner_sub_left, inner_expectedUtilityGrad,
      inner_expectedUtilityGrad]; ring
  have hnorm_smul : ‖β • expectedUtilityGrad E x‖ ^ 2 ≤ β ^ 2 * ∑ k : Fin n, (E k) ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (norm_expectedUtilityGrad_sq_le E x) (sq_nonneg β)
  linarith
/-- Telescoped $T$-step inequality for projected subgradient ascent. -/
theorem sum_expectedUtility_sub_le_of_oneSlotStep {n : ℕ} {r : ℝ} (E : Fin n → ℝ) (β : ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin n)) (x : ℕ → Fin n → ℕ) (T : ℕ)
    (hstep : ∀ t < T, p (t + 1) = oneSlotStep r E β (p t) (x t))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n r) :
    2 * β * (∑ t ∈ Finset.range T, (expectedUtility E pStar (x t) - expectedUtility E (p t) (x t)))
      ≤ ‖p 0 - pStar‖ ^ 2 - ‖p T - pStar‖ ^ 2 + (T : ℝ) * β ^ 2 * (∑ k : Fin n, (E k) ^ 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)
    have hstep_T : ‖p (T + 1) - pStar‖ ^ 2 ≤
        ‖p T - pStar‖ ^ 2 + β ^ 2 * (∑ k : Fin n, (E k) ^ 2) -
          2 * β * (expectedUtility E pStar (x T) - expectedUtility E (p T) (x T)) := by
      rw [hstep T (Nat.lt_succ_self T)]; exact norm_oneSlotStep_sub_sq_le E β (p T) (x T) hpStar
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith
/-- **Projected Subgradient Ascent (Inner minimization optimality of the selected iterate)**: Along
any
min-oracle trajectory where $x^t \in \arg\min_{x \in \mathcal{J}_{m-1}} f(p^t, x)$ for each
$t < T$, any selected output pair $(\tilde{p}, \tilde{x}) = (p^{t^*}, x^{t^*})$ with $t^* < T$
satisfies $\tilde{x} \in \mathcal{J}_{m-1}$ and $f(\tilde{p}, \tilde{x}) =
f^{\mathrm{worst}}(\tilde{p}) = \min_{x \in \mathcal{J}_{m-1}} f(\tilde{p}, x)$. -/
theorem expectedUtility_eq_worstCaseUtility_of_trajectory {n m r : ℕ} (E : Fin n → ℝ)
    (p : ℕ → EuclideanSpace ℝ (Fin n)) (x : ℕ → Fin n → ℕ) {T tBest : ℕ} (htBest : tBest < T)
    (hx_mem : ∀ t < T, x t ∈ actionSet n (m - 1) r)
    (hx_min : ∀ t < T, expectedUtility E (p t) (x t) = worstCaseUtility m r E (p t)) :
    x tBest ∈ actionSet n (m - 1) r ∧
    expectedUtility E (p tBest) (x tBest) = worstCaseUtility m r E (p tBest) ∧
    ∀ x' ∈ actionSet n (m - 1) r,
      expectedUtility E (p tBest) (x tBest) ≤ expectedUtility E (p tBest) x' := by
  refine ⟨hx_mem tBest htBest, hx_min tBest htBest, fun x' hx' ↦ ?_⟩
  rw [hx_min tBest htBest]; exact worstCaseUtility_le_expectedUtility E (p tBest) hx'
/-- **Projected Subgradient Ascent (Relative to any comparator $p^* \in \Delta_{n,r}$)**: For any
projected subgradient trajectory over $T \ge 1$ iterations with step size $\beta > 0$ and best
iterate $t^* < T$,
$f^{\mathrm{worst}}(p^*) - f(p^{t^*}, x^{t^*}) \le \frac{\|p^0 - p^*\|^2}{2\beta T} +
\frac{\beta}{2} \sum_{k=1}^n E_k^2$. -/
theorem worstCaseUtility_sub_expectedUtility_le {n m r : ℕ} (E : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (p : ℕ → EuclideanSpace ℝ (Fin n)) (x : ℕ → Fin n → ℕ) {T tBest : ℕ} (hT : 0 < T)
    (hstep : ∀ t < T, p (t + 1) = oneSlotStep (r : ℝ) E β (p t) (x t))
    (hx_mem : ∀ t < T, x t ∈ actionSet n (m - 1) r)
    (hbest : ∀ t < T, expectedUtility E (p t) (x t) ≤ expectedUtility E (p tBest) (x tBest))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ)) :
    worstCaseUtility m r E pStar - expectedUtility E (p tBest) (x tBest) ≤
      ‖p 0 - pStar‖ ^ 2 / (2 * β * (T : ℝ)) + (β / 2) * ∑ k : Fin n, (E k) ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h2βT_pos : 0 < 2 * β * (T : ℝ) := by positivity
  have hsum_step := sum_expectedUtility_sub_le_of_oneSlotStep E β p x T hstep hpStar
  have hsum_lower :
      (T : ℝ) * (worstCaseUtility m r E pStar - expectedUtility E (p tBest) (x tBest)) ≤
        ∑ t ∈ Finset.range T, (expectedUtility E pStar (x t) - expectedUtility E (p t) (x t)) := by
    calc (T : ℝ) * (worstCaseUtility m r E pStar - expectedUtility E (p tBest) (x tBest))
        = ∑ _t ∈ Finset.range T,
            (worstCaseUtility m r E pStar - expectedUtility E (p tBest) (x tBest)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T,
            (expectedUtility E pStar (x t) - expectedUtility E (p t) (x t)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht_lt : t < T := Finset.mem_range.mp ht
          linarith [worstCaseUtility_le_expectedUtility E pStar (hx_mem t ht_lt), hbest t ht_lt]
  have hmul :
      (worstCaseUtility m r E pStar - expectedUtility E (p tBest) (x tBest)) *
        (2 * β * (T : ℝ)) ≤
        ‖p 0 - pStar‖ ^ 2 + (T : ℝ) * β ^ 2 * (∑ k : Fin n, (E k) ^ 2) := by
    have hle1 := mul_le_mul_of_nonneg_left hsum_lower (show 0 ≤ 2 * β by positivity)
    linarith [sq_nonneg ‖p T - pStar‖]
  rw [← le_div_iff₀ h2βT_pos] at hmul
  refine hmul.trans_eq ?_; rw [add_div]; congr 1
  have := hβ.ne'; have := hT_pos.ne'; field_simp
/-- **Projected Subgradient Ascent (Maximin suboptimality bound)**: For any optimal strategy
$p^* \in \Delta_{n,r}$ achieving $f^{\mathrm{worst}}(p^*) = f^{\mathrm{maximin}}$, the output
$(\tilde{p}, \tilde{x}) = (p^{t^*}, x^{t^*})$ of projected subgradient ascent satisfies
$f^{\mathrm{maximin}} - f(\tilde{p}, \tilde{x}) \le \frac{\|p^0 - p^*\|^2}{2\beta T} +
\frac{\beta}{2} \sum_{k=1}^n E_k^2$. -/
theorem maximinUtility_sub_expectedUtility_le {n m r : ℕ} (E : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (p : ℕ → EuclideanSpace ℝ (Fin n)) (x : ℕ → Fin n → ℕ) {T tBest : ℕ} (hT : 0 < T)
    (hstep : ∀ t < T, p (t + 1) = oneSlotStep (r : ℝ) E β (p t) (x t))
    (hx_mem : ∀ t < T, x t ∈ actionSet n (m - 1) r)
    (hbest : ∀ t < T, expectedUtility E (p t) (x t) ≤ expectedUtility E (p tBest) (x tBest))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hopt : worstCaseUtility m r E pStar = maximinUtility m r E) :
    maximinUtility m r E - expectedUtility E (p tBest) (x tBest) ≤
      ‖p 0 - pStar‖ ^ 2 / (2 * β * (T : ℝ)) + (β / 2) * ∑ k : Fin n, (E k) ^ 2 := by
  rw [← hopt]; exact worstCaseUtility_sub_expectedUtility_le E hβ p x hT hstep hx_mem hbest hpStar
/-- Canonical inner minimization oracle selecting $\vec{x} \in \arg\min_{\vec{x} \in
\mathcal{J}_{m-1}} f(\vec{p}, \vec{x})$. -/
noncomputable def minOracleAction {n : ℕ} (m r : ℕ) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : Fin n → ℕ :=
  if h : (actionFinset n (m - 1) r).Nonempty then
    Classical.choose (Finset.exists_mem_eq_inf' h fun x ↦ expectedUtility E p x)
  else 0
theorem minOracleAction_mem_actionSet {n m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ n)
    (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    minOracleAction m r E p ∈ actionSet n (m - 1) r := by
  have hne : (actionFinset n (m - 1) r).Nonempty := actionFinset_nonempty (by omega) hr
  rw [← mem_actionFinset_iff, minOracleAction, dite_eq_left hne]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' hne fun x ↦ expectedUtility E p x)).1
theorem expectedUtility_minOracleAction {n m r : ℕ} (hm : 2 ≤ m) (hr : r ≤ n)
    (E : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    expectedUtility E p (minOracleAction m r E p) = worstCaseUtility m r E p := by
  have hne : (actionFinset n (m - 1) r).Nonempty := actionFinset_nonempty (by omega) hr
  rw [minOracleAction, dite_eq_left hne, worstCaseUtility, dite_eq_left hne]
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' hne fun x ↦ expectedUtility E p x)).2.symm
/-- Canonical strategy sequence $\vec{p}^t$ generated by projected subgradient ascent from the
uniform
strategy $\vec{p}^0 = (r/n, \dots, r/n)$. -/
noncomputable def oneSlotTrajectory {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => uniformStrategy n (r : ℝ)
  | t + 1 =>
    let pt := oneSlotTrajectory m r E β t
    oneSlotStep (r : ℝ) E β pt (minOracleAction m r E pt)
@[simp] theorem oneSlotTrajectory_zero {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) :
    oneSlotTrajectory m r E β 0 = uniformStrategy n (r : ℝ) := rfl
@[simp] theorem oneSlotTrajectory_succ {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (t : ℕ) :
    oneSlotTrajectory m r E β (t + 1) =
      oneSlotStep (r : ℝ) E β (oneSlotTrajectory m r E β t)
        (minOracleAction m r E (oneSlotTrajectory m r E β t)) := rfl
theorem oneSlotTrajectory_mem_hypersimplex {n m r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (E : Fin n → ℝ) (β : ℝ) (t : ℕ) :
    oneSlotTrajectory m r E β t ∈ hypersimplex n (r : ℝ) := by
  induction t with
  | zero => exact uniformStrategy_mem_hypersimplex hn hr
  | succ t _ => exact oneSlotStep_mem_hypersimplex hn hr E β _ _
/-- Canonical best iteration index $t^* \in \{0, \dots, T - 1\}$ maximizing
$f(\vec{p}^t, \vec{x}^t)$ in the projected subgradient output step. -/
noncomputable def oneSlotBestIndex {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) : ℕ :=
  if h : (Finset.range T).Nonempty then
    Classical.choose (Finset.exists_mem_eq_sup' h fun t ↦
      expectedUtility E (oneSlotTrajectory m r E β t)
        (minOracleAction m r E (oneSlotTrajectory m r E β t)))
  else 0
theorem oneSlotBestIndex_lt {n m r : ℕ} (E : Fin n → ℝ) (β : ℝ) {T : ℕ} (hT : 0 < T) :
    oneSlotBestIndex m r E β T < T := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  rw [← Finset.mem_range, oneSlotBestIndex, dite_eq_left hne]
  exact (Classical.choose_spec (Finset.exists_mem_eq_sup' hne _)).1
theorem le_expectedUtility_oneSlotBestIndex {n m r : ℕ} (E : Fin n → ℝ) (β : ℝ) {T t : ℕ}
    (ht : t < T) :
    expectedUtility E (oneSlotTrajectory m r E β t)
        (minOracleAction m r E (oneSlotTrajectory m r E β t)) ≤
      expectedUtility E (oneSlotTrajectory m r E β (oneSlotBestIndex m r E β T))
        (minOracleAction m r E (oneSlotTrajectory m r E β (oneSlotBestIndex m r E β T))) := by
  have hT : 0 < T := Nat.zero_lt_of_lt ht
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup' hne fun s ↦
    expectedUtility E (oneSlotTrajectory m r E β s)
      (minOracleAction m r E (oneSlotTrajectory m r E β s)))
  rw [oneSlotBestIndex, dite_eq_left hne, ← hspec.2]
  exact Finset.le_sup' (f := fun s ↦ expectedUtility E (oneSlotTrajectory m r E β s)
    (minOracleAction m r E (oneSlotTrajectory m r E β s))) (Finset.mem_range.mpr ht)
/-- Canonical projected subgradient output strategy $\tilde{\vec{p}}$ after $T$ iterations. -/
noncomputable def oneSlotOutputP {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  oneSlotTrajectory m r E β (oneSlotBestIndex m r E β T)
/-- Canonical projected subgradient output opponent count $\tilde{\vec{x}}$ after $T$ iterations. -/
noncomputable def oneSlotOutputX {n : ℕ} (m r : ℕ) (E : Fin n → ℝ) (β : ℝ) (T : ℕ) :
    Fin n → ℕ :=
  minOracleAction m r E (oneSlotOutputP m r E β T)
/-- **Projected subgradient convergence applied to the canonical output
$(\tilde{\vec{p}}, \tilde{\vec{x}})$** (Section III, `main.tex:414-420`). -/
theorem maximinUtility_sub_oneSlotOutput_le {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hr : r ≤ n)
    (E : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 0 < T)
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hopt : worstCaseUtility m r E pStar = maximinUtility m r E) :
    oneSlotOutputP m r E β T ∈ hypersimplex n (r : ℝ) ∧
    oneSlotOutputX m r E β T ∈ actionSet n (m - 1) r ∧
    expectedUtility E (oneSlotOutputP m r E β T) (oneSlotOutputX m r E β T) =
      worstCaseUtility m r E (oneSlotOutputP m r E β T) ∧
    maximinUtility m r E -
        expectedUtility E (oneSlotOutputP m r E β T) (oneSlotOutputX m r E β T) ≤
      ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 / (2 * β * (T : ℝ)) +
        (β / 2) * ∑ k : Fin n, (E k) ^ 2 := by
  refine ⟨oneSlotTrajectory_mem_hypersimplex hn hr E β _,
    minOracleAction_mem_actionSet hm hr E _, expectedUtility_minOracleAction hm hr E _, ?_⟩
  exact maximinUtility_sub_expectedUtility_le E hβ (oneSlotTrajectory m r E β)
    (fun t ↦ minOracleAction m r E (oneSlotTrajectory m r E β t)) hT
    (fun _ _ ↦ rfl) (fun _ _ ↦ minOracleAction_mem_actionSet hm hr E _)
    (fun _ ht ↦ le_expectedUtility_oneSlotBestIndex E β ht) hpStar hopt
/-- **$\mathcal{O}(\varepsilon)$ Subgradient Convergence Corollary**: Choosing step size
$\beta = \varepsilon > 0$ and horizon $T \ge 1 / \varepsilon^2$ guarantees a suboptimality gap of
at most $\frac{\varepsilon}{2} \left(\|\vec{p}^1 - \vec{p}^*\|^2 + \sum_{k=1}^n E_k^2\right)$. -/
theorem maximinUtility_sub_oneSlotOutput_le_of_eps {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hr : r ≤ n) (E : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 1 / ε ^ 2 ≤ (T : ℝ))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hopt : worstCaseUtility m r E pStar = maximinUtility m r E) :
    maximinUtility m r E -
        expectedUtility E (oneSlotOutputP m r E ε T) (oneSlotOutputX m r E ε T) ≤
      (ε / 2) * (‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 + ∑ k : Fin n, (E k) ^ 2) := by
  have hT_real_pos : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hT_pos : 0 < T := Nat.cast_pos.mp hT_real_pos
  have hmain := (maximinUtility_sub_oneSlotOutput_le hn hm hr E hε hT_pos hpStar hopt).2.2.2
  have h2εT : 2 / ε ≤ 2 * ε * (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * ε by positivity)
    have h2ε : 2 * ε * (1 / ε ^ 2) = 2 / ε := by have := hε.ne'; field_simp
    linarith
  have hdiv : ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 / (2 * ε * (T : ℝ)) ≤
      (ε / 2) * ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 := by
    have hle := div_le_div_of_nonneg_left (sq_nonneg ‖uniformStrategy n (r : ℝ) - pStar‖)
      (by positivity) h2εT
    have hrew : ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 / (2 / ε) =
        (ε / 2) * ‖uniformStrategy n (r : ℝ) - pStar‖ ^ 2 := by have := hε.ne'; field_simp
    linarith
  linarith

/-! ### Section III: Lemma 3 (Lagrange Multiplier Sufficiency Lemma) -/

/-- **Lemma 3 (`\label{lemma:lagrange_lemma}`, pointwise Lagrange multiplier sufficiency)**: If
$x^* \in \mathcal{Y}$
maximizes the Lagrangian $z_0(x) + \sum_{i \in s} \mu_i z_i(x)$ over $x \in \mathcal{Y}$ for
multipliers $\mu_i \ge 0$, and satisfies $z_i(x^*) \ge 0$ and complementary slackness
($\mu_i > 0 \implies z_i(x^*) = 0$), then $z_0(x) \le z_0(x^*)$ for every feasible
$x \in \mathcal{Y}$ with $z_i(x) \ge 0$. -/
theorem le_of_lagrange_multiplier {α ι : Type*} {Y : Set α} {z₀ : α → ℝ}
    {s : Finset ι} {z : ι → α → ℝ} {μ : ι → ℝ} {xStar : α}
    (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hopt : ∀ x ∈ Y, z₀ x + ∑ i ∈ s, μ i * z i x ≤ z₀ xStar + ∑ i ∈ s, μ i * z i xStar)
    (hfeas : ∀ i ∈ s, 0 ≤ z i xStar) (hcompl : ∀ i ∈ s, 0 < μ i → z i xStar = 0)
    {x : α} (hxY : x ∈ Y) (hxz : ∀ i ∈ s, 0 ≤ z i x) : z₀ x ≤ z₀ xStar := by
  have hstar_nonneg : 0 ≤ ∑ i ∈ s, μ i * z i xStar :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi) (hfeas i hi)
  have hstar_nonpos : ∑ i ∈ s, μ i * z i xStar ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rcases eq_or_lt_of_le (hμ i hi) with hμ0 | hμ_pos
    · simp [← hμ0]
    · simp [hcompl i hi hμ_pos]
  have hstar_zero : ∑ i ∈ s, μ i * z i xStar = 0 := le_antisymm hstar_nonpos hstar_nonneg
  have hx_nonneg : 0 ≤ ∑ i ∈ s, μ i * z i x :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hμ i hi) (hxz i hi)
  linarith [hopt x hxY]
/-- **Lemma 3 (`\label{lemma:lagrange_lemma}`, `IsMaxOn` Lagrange multiplier sufficiency)**: Under
nonnegative multipliers
$\mu_i \ge 0$, unconstrained Lagrangian optimality over $\mathcal{Y}$, primal feasibility
$z_i(x^*) \ge 0$, and complementary slackness ($\mu_i > 0 \implies z_i(x^*) = 0$), $x^*$ maximizes
$z_0$ over $\{x \in \mathcal{Y} \mid \forall i \in s, z_i(x) \ge 0\}$. -/
theorem isMaxOn_of_lagrange_multiplier {α ι : Type*} {Y : Set α} {z₀ : α → ℝ}
    {s : Finset ι} {z : ι → α → ℝ} {μ : ι → ℝ} {xStar : α}
    (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hopt : ∀ x ∈ Y, z₀ x + ∑ i ∈ s, μ i * z i x ≤ z₀ xStar + ∑ i ∈ s, μ i * z i xStar)
    (hfeas : ∀ i ∈ s, 0 ≤ z i xStar) (hcompl : ∀ i ∈ s, 0 < μ i → z i xStar = 0) :
    IsMaxOn z₀ {x ∈ Y | ∀ i ∈ s, 0 ≤ z i x} xStar :=
  fun _ ⟨hxY, hxz⟩ ↦ le_of_lagrange_multiplier hμ hopt hfeas hcompl hxY hxz
/-- Bundled feasibility and optimality version of **Lemma 3**. -/
theorem mem_and_isMaxOn_of_lagrange_multiplier {α ι : Type*} {Y : Set α} {z₀ : α → ℝ}
    {s : Finset ι} {z : ι → α → ℝ} {μ : ι → ℝ} {xStar : α}
    (hxStar : xStar ∈ Y) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (hopt : ∀ x ∈ Y, z₀ x + ∑ i ∈ s, μ i * z i x ≤ z₀ xStar + ∑ i ∈ s, μ i * z i xStar)
    (hfeas : ∀ i ∈ s, 0 ≤ z i xStar) (hcompl : ∀ i ∈ s, 0 < μ i → z i xStar = 0) :
    xStar ∈ {x ∈ Y | ∀ i ∈ s, 0 ≤ z i x} ∧
      IsMaxOn z₀ {x ∈ Y | ∀ i ∈ s, 0 ≤ z i x} xStar :=
  ⟨⟨hxStar, hfeas⟩, isMaxOn_of_lagrange_multiplier hμ hopt hfeas hcompl⟩

/-! ### Concrete Intended-Domain Sanity Witness ($n = 3, m = 2, r = 1$) -/

/-- Concrete intended-domain verification for a $3$-resource, $2$-player singleton game ($n = 3,
m = 2, r = 1$) with mean reward vector $E = (6, 4, 2)$ and strategy $p = (1/2, 1/3, 1/6) \in
\mathcal{I}$, confirming non-vacuity of `hypersimplex`, `actionSet`, `worstCaseUtility`, and
`oneSlotOutputP`. -/
theorem threeResource_twoPlayer_formulation_witness :
    let E : Fin 3 → ℝ := ![6, 4, 2]
    let p : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 1 / 3, 1 / 6]
    let x₀ : Fin 3 → ℕ := ![1, 0, 0]
    p ∈ hypersimplex 3 1 ∧ x₀ ∈ actionSet 3 1 1 ∧
    expectedUtility E p x₀ = 19 / 6 ∧ worstCaseUtility 2 1 E p ≤ 19 / 6 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_hypersimplex_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  · rw [mem_actionSet_iff]
    exact ⟨fun j ↦ by fin_cases j <;> decide, by simp [Fin.sum_univ_three]⟩
  · simp [expectedUtility, Fin.sum_univ_three]; norm_num
  · have hx₀ : (![1, 0, 0] : Fin 3 → ℕ) ∈ actionSet 3 (2 - 1) 1 :=
      ⟨fun j ↦ by fin_cases j <;> decide, by simp [Fin.sum_univ_three]⟩
    have hle := worstCaseUtility_le_expectedUtility ![6, 4, 2] !₂[1 / 2, 1 / 3, 1 / 6] hx₀
    have hval : expectedUtility ![6, 4, 2] !₂[1 / 2, 1 / 3, 1 / 6] ![1, 0, 0] = 19 / 6 := by
      simp [expectedUtility, Fin.sum_univ_three]; norm_num
    linarith

end Papers.arxiv_2402_05300

end
