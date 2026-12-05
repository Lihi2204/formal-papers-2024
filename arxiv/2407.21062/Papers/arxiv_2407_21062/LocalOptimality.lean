module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahram Alidaee, Haibo Wang, Lutfu Sua, Wade
   Liu, "Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models",
   arXiv:2407.21062, https://arxiv.org/abs/2407.21062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21062.ClosedFormFlips

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Optimality Necessary Conditions and Candidate-Set Reduction (`arXiv:2407.21062`, Section 3)

Formalizes all theoretical results of Section 3 of Bahram Alidaee, Haibo Wang, Lutfu S. Sua,
and Wade W. Liu, *Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models*
(`arXiv:2407.21062`).

## Main results

- `lemma1_oneFlip_deriv_nonpos`: Lemma 1 / Eq. (11) (`paper.md:107–114`).
- `lemma2_rFlip_quadTerm_le_threshold`: Lemma 2 / Eq. (12) (`paper.md:116–123`).
- `theorem1_improving_rFlip_iff`, `theorem1_nondecreasing_rFlip_iff`: Theorem 1 / Eqs. (13)
  and (15) (`paper.md:125–139`).
- `proposition1_improving_rFlip_sum_abs_lt`: Proposition 1 / Eqs. (16)–(17) (`paper.md:141–155`).
- `isRFlipLocalOpt_of_forall_not_theorem1`, `isRFlipLocalOpt_of_forall_not_proposition1`,
  `isGlobalOpt_of_forall_not_theorem1`, `isGlobalOpt_of_forall_not_proposition1`: corollaries
  of Theorem 1 and Proposition 1 (`paper.md:157–159`).
- `example1_fourFlip_all_nonempty_subsets`: Example 1 (`paper.md:162`), all 15 nonempty subsets
  of an improving 4-flip satisfy the fixed-threshold `M_4` bound.
- `lemma3_subset_strategy1Set_lt_threshold`, `eq21_prefix_candidate_lt_threshold`,
  `prefixAbsDerivSum_le_sum_of_monotone`, `isRFlipLocalOpt_of_strategy1Cutoff_lt`:
  Strategy 1 and Lemma 3 (Eqs. 18–21, `paper.md:163–191`).
- `corollary1_improving_rFlip_mem_abs_lt`, `corollary1_improving_rFlip_subset_strategy2Set`,
  `isRFlipLocalOpt_of_card_strategy2Set_lt`: Strategy 2 and Corollary 1
  (Eq. 22, `paper.md:192–203`).
-/

public section

namespace Papers.arxiv_2407_21062

/-! ### Lemma 1 and Lemma 2 (Eqs. 11 & 12) -/

/-- **Lemma 1 / Equation (11)** (`paper.md:107–114`): for a 1-flip locally optimal solution `x`,
`(x'_i - x_i) E(x_i) ≤ 0` for every coordinate `i`. -/
theorem lemma1_oneFlip_deriv_nonpos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) (i : Fin n) :
    flipDelta (x i) * quboDeriv Q x i ≤ 0 :=
  (isOneFlipLocalOpt_iff_flipDelta_mul_nonpos hQ x).mp hx i

/-- Key sign identity from the proof of Theorem 1 (`paper.md:133`): when `x` is 1-flip locally
optimal, `-(x'_i - x_i) E(x_i) = |E(x_i)|` for every `i`. -/
theorem neg_flipDelta_mul_deriv_eq_abs {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) (i : Fin n) :
    -(flipDelta (x i) * quboDeriv Q x i) = |quboDeriv Q x i| := by
  have hle : flipDelta (x i) * quboDeriv Q x i ≤ 0 := lemma1_oneFlip_deriv_nonpos hQ hx i
  calc
    -(flipDelta (x i) * quboDeriv Q x i)
      = |flipDelta (x i) * quboDeriv Q x i| := (abs_of_nonpos hle).symm
    _ = |flipDelta (x i)| * |quboDeriv Q x i| := abs_mul _ _
    _ = |quboDeriv Q x i| := by rw [abs_flipDelta, one_mul]

/-- **Lemma 2 / Equation (12)** (`paper.md:116–123`): for any binary solution `x` and subset `S`
of cardinality `r`, the pairwise `r`-flip quadratic interaction term is bounded above by
`M = φ * C(r, 2)`. -/
theorem lemma2_rFlip_quadTerm_le_threshold {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) {r : ℕ} {S : Finset (Fin n)} (hS : S.card = r) :
    rFlipQuadTerm Q x S ≤ rFlipThreshold Q r := by
  rw [rFlipQuadTerm_eq, rFlipThreshold_eq]
  have hterm :
      ∀ p ∈ orderedPairs S,
        flipDelta (x p.1) * flipDelta (x p.2) * Q p.1 p.2 ≤ maxAbsCoeff Q := by
    intro p _
    calc
      flipDelta (x p.1) * flipDelta (x p.2) * Q p.1 p.2
        ≤ |flipDelta (x p.1) * flipDelta (x p.2) * Q p.1 p.2| := le_abs_self _
      _ = |flipDelta (x p.1) * flipDelta (x p.2)| * |Q p.1 p.2| := abs_mul _ _
      _ = |Q p.1 p.2| := by rw [abs_flipDelta_mul, one_mul]
      _ ≤ maxAbsCoeff Q := abs_entry_le_maxAbsCoeff Q p.1 p.2
  calc
    (∑ p ∈ orderedPairs S, flipDelta (x p.1) * flipDelta (x p.2) * Q p.1 p.2)
      ≤ ∑ _p ∈ orderedPairs S, maxAbsCoeff Q := Finset.sum_le_sum hterm
    _ = ((orderedPairs S).card : ℝ) * maxAbsCoeff Q := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = maxAbsCoeff Q * (Nat.choose r 2 : ℝ) := by
        rw [card_orderedPairs, hS, mul_comm]

/-! ### Theorem 1 and Proposition 1 (Eqs. 13–17) -/

/-- At a 1-flip locally optimal solution `x`, the objective change of any flip set `S` is
`Δf = ∑_{i,j ∈ S, i < j} (x'_i - x_i)(x'_j - x_j) q_{i,j} - ∑_{i ∈ S} |E(x_i)|`. -/
theorem rFlip_change_eq_quad_sub_sum_abs {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) (S : Finset (Fin n)) :
    quboObj Q (flipSet x S) - quboObj Q x =
      rFlipQuadTerm Q x S - ∑ i ∈ S, |quboDeriv Q x i| := by
  rw [eq7_rFlip_change hQ x S]
  have hsum : (∑ i ∈ S, flipDelta (x i) * quboDeriv Q x i) = -∑ i ∈ S, |quboDeriv Q x i| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg := neg_flipDelta_mul_deriv_eq_abs hQ hx i
    linarith
  rw [hsum]
  ring

/-- **Theorem 1, strict-inequality characterization (Eq. 15 / proof of Theorem 1)**
(`paper.md:125–139`): when `x` is 1-flip locally optimal and `|S| = r`, `S` is a strictly
improving `r`-flip (`Δf > 0`) iff
`∑_{i ∈ S} |E(x_i)| < ∑_{i,j ∈ S, i < j} (x'_i - x_i)(x'_j - x_j) q_{i,j}`.
(Note: Eq. 13 printed `≤` in the theorem display while Eq. 15 and the proof establish strict `<`;
see `theorem1_nondecreasing_rFlip_iff` and `README.md ## Formalization Notes`.) -/
theorem theorem1_improving_rFlip_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) {r : ℕ} {S : Finset (Fin n)}
    (hS : S.card = r) :
    IsImprovingRFlip Q r x S ↔ (∑ i ∈ S, |quboDeriv Q x i|) < rFlipQuadTerm Q x S := by
  rw [isImprovingRFlip_iff, and_iff_right hS, ← sub_pos, rFlip_change_eq_quad_sub_sum_abs hQ hx S,
    sub_pos]

/-- **Theorem 1, non-strict inequality (literal Eq. 13)** (`paper.md:128`): when `x` is 1-flip
locally optimal, the non-strict inequality `∑_{i ∈ S} |E(x_i)| ≤ rFlipQuadTerm Q x S`
characterizes non-decreasing moves `f(x') ≥ f(x)`. -/
theorem theorem1_nondecreasing_rFlip_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) (S : Finset (Fin n)) :
    quboObj Q x ≤ quboObj Q (flipSet x S) ↔
      (∑ i ∈ S, |quboDeriv Q x i|) ≤ rFlipQuadTerm Q x S := by
  rw [← sub_nonneg, rFlip_change_eq_quad_sub_sum_abs hQ hx S, sub_nonneg]

/-- **Proposition 1 / Equations (16)–(17)** (`paper.md:141–155`): if `x` is 1-flip locally optimal
and `S` (`|S| = r`) is an improving `r`-flip, then `∑_{i ∈ S} |E(x_i)| < M = φ * C(r, 2)`. -/
theorem proposition1_improving_rFlip_sum_abs_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) {r : ℕ}
    {S : Finset (Fin n)} (himp : IsImprovingRFlip Q r x S) :
    (∑ i ∈ S, |quboDeriv Q x i|) < rFlipThreshold Q r := by
  have hS : S.card = r := (isImprovingRFlip_iff Q r x S).mp himp |>.1
  have hlt : (∑ i ∈ S, |quboDeriv Q x i|) < rFlipQuadTerm Q x S :=
    (theorem1_improving_rFlip_iff hQ hx hS).mp himp
  exact lt_of_lt_of_le hlt (lemma2_rFlip_quadTerm_le_threshold Q x hS)

/-! ### Corollaries of Theorem 1 and Proposition 1 (`paper.md:157–159`) -/

/-- **Corollary of Theorem 1 (`r`-flip local optimality)** (`paper.md:157`): if `x` is 1-flip
locally optimal and no `r`-element subset `S` satisfies strict Eq. (15), then `x` is `r`-flip
locally optimal. -/
theorem isRFlipLocalOpt_of_forall_not_theorem1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) (r : ℕ)
    (hno : ∀ S : Finset (Fin n), S.card = r →
      ¬ ((∑ i ∈ S, |quboDeriv Q x i|) < rFlipQuadTerm Q x S)) :
    IsRFlipLocalOpt Q r x := by
  rw [isRFlipLocalOpt_iff_not_exists_improving]
  intro S himp
  have hS : S.card = r := (isImprovingRFlip_iff Q r x S).mp himp |>.1
  exact hno S hS ((theorem1_improving_rFlip_iff hQ hx hS).mp himp)

/-- **Corollary of Proposition 1 (`r`-flip local optimality)** (`paper.md:158`): if `x` is 1-flip
locally optimal and no `r`-element subset `S` satisfies `∑_{i ∈ S} |E(x_i)| < M`, then `x` is
`r`-flip locally optimal. -/
theorem isRFlipLocalOpt_of_forall_not_proposition1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) (r : ℕ)
    (hno : ∀ S : Finset (Fin n), S.card = r →
      ¬ ((∑ i ∈ S, |quboDeriv Q x i|) < rFlipThreshold Q r)) :
    IsRFlipLocalOpt Q r x := by
  rw [isRFlipLocalOpt_iff_not_exists_improving]
  intro S himp
  have hS : S.card = r := (isImprovingRFlip_iff Q r x S).mp himp |>.1
  exact hno S hS (proposition1_improving_rFlip_sum_abs_lt hQ hx himp)

/-- **Corollary of Theorem 1 (all-`r` and global optimality)** (`paper.md:157–158`): if `x` is
1-flip locally optimal and no subset `S` satisfies strict Eq. (15), then `x` is `r`-flip locally
optimal for all `r ≤ n` and globally optimal over `{0, 1}^n`. -/
theorem isGlobalOpt_of_forall_not_theorem1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x)
    (hno : ∀ S : Finset (Fin n), ¬ ((∑ i ∈ S, |quboDeriv Q x i|) < rFlipQuadTerm Q x S)) :
    IsGlobalOpt Q x := by
  rw [isGlobalOpt_iff_forall_rFlipLocalOpt]
  intro r _
  exact isRFlipLocalOpt_of_forall_not_theorem1 hQ hx r (fun S _ ↦ hno S)

/-- **Corollary of Proposition 1 (all-`r` and global optimality)** (`paper.md:158`): if `x` is
1-flip locally optimal and no subset `S` satisfies `∑_{i ∈ S} |E(x_i)| < M_{|S|}`, then `x` is
globally optimal over `{0, 1}^n`. -/
theorem isGlobalOpt_of_forall_not_proposition1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x)
    (hno : ∀ S : Finset (Fin n), ¬ ((∑ i ∈ S, |quboDeriv Q x i|) < rFlipThreshold Q S.card)) :
    IsGlobalOpt Q x := by
  rw [isGlobalOpt_iff_forall_rFlipLocalOpt]
  intro r _
  exact isRFlipLocalOpt_of_forall_not_proposition1 hQ hx r (fun S hS ↦ hS ▸ hno S)

/-! ### Example 1 (`paper.md:162`) -/

/-- Any subset `T ⊆ S` of an improving `r`-flip `S` inherits the fixed-threshold inequality
`∑_{i ∈ T} |E(x_i)| < M_r`. -/
theorem sum_abs_deriv_subset_lt_of_improving_rFlip {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) {r : ℕ}
    {S T : Finset (Fin n)} (himp : IsImprovingRFlip Q r x S) (hTS : T ⊆ S) :
    (∑ i ∈ T, |quboDeriv Q x i|) < rFlipThreshold Q r := by
  have hle : (∑ i ∈ T, |quboDeriv Q x i|) ≤ ∑ i ∈ S, |quboDeriv Q x i| :=
    Finset.sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ ↦ abs_nonneg _)
  exact lt_of_le_of_lt hle (proposition1_improving_rFlip_sum_abs_lt hQ hx himp)

/-- **Example 1** (`paper.md:162`): if `x` is 1-flip locally optimal and `S` (`|S| = 4`) is an
improving 4-flip, then all `2^4 - 1 = 15` nonempty subsets `T ⊆ S` satisfy the fixed-threshold
inequality `∑_{i ∈ T} |E(x_i)| < M_4`. (See `Witnesses.lean` and
`README.md ## Formalization Notes` for a counterexample showing the parenthetical per-subset
threshold `M_{|T|}` fails on proper subsets.) -/
theorem example1_fourFlip_all_nonempty_subsets {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x)
    {S : Finset (Fin n)} (himp : IsImprovingRFlip Q 4 x S) :
    (S.powerset.erase ∅).card = 15 ∧
      ∀ T ∈ S.powerset.erase ∅, (∑ i ∈ T, |quboDeriv Q x i|) < rFlipThreshold Q 4 := by
  have hS : S.card = 4 := (isImprovingRFlip_iff Q 4 x S).mp himp |>.1
  constructor
  · rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset, hS]
    rfl
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
    exact sum_abs_deriv_subset_lt_of_improving_rFlip hQ hx himp hTS

/-! ### Strategy 1 and Lemma 3 (Eqs. 18–21, `paper.md:163–191`) -/

/-- **Lemma 3** (`paper.md:179–180`): when `0 < M`, every subset `S ⊆ D(n)` of the Strategy 1
candidate set satisfies the Proposition 1 necessary condition `∑_{i ∈ S} |E(x_i)| < M`. -/
theorem lemma3_subset_strategy1Set_lt_threshold {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) (r : ℕ) (hM : 0 < rFlipThreshold Q r)
    {S : Finset (Fin n)} (hS : S ⊆ strategy1Set Q x π r) :
    (∑ i ∈ S, |quboDeriv Q x i|) < rFlipThreshold Q r := by
  have hle : (∑ i ∈ S, |quboDeriv Q x i|) ≤ ∑ i ∈ strategy1Set Q x π r, |quboDeriv Q x i| :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ abs_nonneg _)
  rw [sum_abs_deriv_strategy1Set] at hle
  exact lt_of_le_of_lt hle (prefixAbsDerivSum_strategy1Cutoff_lt Q x π r hM)

/-- **Lemma 3 (positive-cutoff form)** (`paper.md:171–180`): whenever Strategy 1 selects a
nonempty cutoff `K > 0` (matching the paper's `k = 1, …, n`), every subset `S ⊆ D(n)` satisfies
`∑_{i ∈ S} |E(x_i)| < M` without needing an explicit `0 < M` hypothesis. -/
theorem lemma3_subset_strategy1Set_lt_threshold_of_cutoff_pos {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) (r : ℕ)
    (hK : 0 < strategy1Cutoff Q x π r) {S : Finset (Fin n)} (hS : S ⊆ strategy1Set Q x π r) :
    (∑ i ∈ S, |quboDeriv Q x i|) < rFlipThreshold Q r := by
  have hle : (∑ i ∈ S, |quboDeriv Q x i|) ≤ ∑ i ∈ strategy1Set Q x π r, |quboDeriv Q x i| :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ abs_nonneg _)
  rw [sum_abs_deriv_strategy1Set] at hle
  exact lt_of_le_of_lt hle (prefixAbsDerivSum_strategy1Cutoff_lt_of_pos Q x π r hK)

/-- **Equation (21)** (`paper.md:187`): every prefix candidate `{π(0), …, π(m - 1)}` with
`m ≤ K` is contained in `D(n)` and satisfies Proposition 1's threshold condition when `0 < M`. -/
theorem eq21_prefix_candidate_lt_threshold {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) (r : ℕ) (hM : 0 < rFlipThreshold Q r)
    {m : ℕ} (hm : m ≤ strategy1Cutoff Q x π r) :
    prefixCandidateSet π m ⊆ strategy1Set Q x π r ∧
      (∑ i ∈ prefixCandidateSet π m, |quboDeriv Q x i|) < rFlipThreshold Q r := by
  have hsub : prefixCandidateSet π m ⊆ strategy1Set Q x π r := by
    intro j hj
    rw [mem_prefixCandidateSet_iff] at hj
    rw [mem_strategy1Set_iff]
    exact lt_of_lt_of_le hj hm
  exact ⟨hsub, lemma3_subset_strategy1Set_lt_threshold Q x π r hM hsub⟩

/-- Helper: any strictly monotone map `Fin r → Fin n` satisfies `k ≤ e k` on values. -/
private theorem val_le_strictMono_fin {r n : ℕ} (e : Fin r ↪o Fin n) (k : Fin r) :
    (k : ℕ) ≤ (e k : ℕ) := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm' : m < r := Nat.lt_of_succ_lt hm
    have hstep : (e ⟨m, hm'⟩ : ℕ) < (e ⟨m + 1, hm⟩ : ℕ) :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hih : m ≤ (e ⟨m, hm'⟩ : ℕ) := ih hm'
    change m + 1 ≤ (e ⟨m + 1, hm⟩ : ℕ)
    omega

/-- **Sorting optimality of Strategy 1** (`paper.md:181–183`): when `π` sorts `|E(x_i)|` in
non-decreasing order (Eq. 18), the first `r` sorted absolute derivatives minimize
`∑_{i ∈ S} |E(x_i)|` over all `r`-element subsets `S`. -/
theorem prefixAbsDerivSum_le_sum_of_monotone {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) {π : Equiv.Perm (Fin n)}
    (hπ : Monotone (fun i ↦ |quboDeriv Q x (π i)|)) {r : ℕ} {S : Finset (Fin n)}
    (hS : S.card = r) :
    prefixAbsDerivSum Q x π r ≤ ∑ i ∈ S, |quboDeriv Q x i| := by
  let T : Finset (Fin n) := S.image π.symm
  have hTcard : T.card = r := by
    rw [Finset.card_image_of_injective _ π.symm.injective, hS]
  have hrn : r ≤ n := by
    rw [← hS]
    simpa using Finset.card_le_univ S
  let e : Fin r ↪o Fin n := T.orderEmbOfFin hTcard
  have hSsum : (∑ i ∈ S, |quboDeriv Q x i|) = ∑ k : Fin r, |quboDeriv Q x (π (e k))| := by
    have hTsum : (∑ i ∈ S, |quboDeriv Q x i|) = ∑ j ∈ T, |quboDeriv Q x (π j)| := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ π.symm.injective h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [π.apply_symm_apply]
    rw [hTsum]
    have hrange : T = Finset.univ.image e := by
      ext j
      simp only [e, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact Set.mem_range.mp ((Finset.range_orderEmbOfFin T hTcard).symm ▸ hj)
      · rintro ⟨k, rfl⟩
        exact Finset.orderEmbOfFin_mem T hTcard k
    rw [hrange, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  have hpref :
      prefixAbsDerivSum Q x π r =
        ∑ k : Fin r, |quboDeriv Q x (π ⟨k.1, lt_of_lt_of_le k.2 hrn⟩)| := by
    rw [prefixAbsDerivSum_eq]
    have hfilt :
        Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r) =
          Finset.univ.image (fun k : Fin r ↦ (⟨k.1, lt_of_lt_of_le k.2 hrn⟩ : Fin n)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.2
    rw [hfilt, Finset.sum_image]
    intro a _ b _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  rw [hpref, hSsum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact hπ (show (⟨k.1, lt_of_lt_of_le k.2 hrn⟩ : Fin n) ≤ e k from val_le_strictMono_fin e k)

/-- **Strategy 1 pruning optimality criterion**: if `x` is 1-flip locally optimal, `π` sorts
`|E(x_i)|` non-decreasingly, and `K < r`, then `x` is guaranteed `r`-flip locally optimal. -/
theorem isRFlipLocalOpt_of_strategy1Cutoff_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x)
    {π : Equiv.Perm (Fin n)} (hπ : Monotone (fun i ↦ |quboDeriv Q x (π i)|))
    {r : ℕ} (hKr : strategy1Cutoff Q x π r < r) :
    IsRFlipLocalOpt Q r x := by
  refine isRFlipLocalOpt_of_forall_not_proposition1 hQ hx r fun S hS hlt ↦ ?_
  have hrn : r ≤ n := by
    rw [← hS]
    simpa using Finset.card_le_univ S
  have hpref : prefixAbsDerivSum Q x π r < rFlipThreshold Q r :=
    lt_of_le_of_lt (prefixAbsDerivSum_le_sum_of_monotone Q x hπ hS) hlt
  have hle : r ≤ strategy1Cutoff Q x π r := le_strategy1Cutoff Q x π r hrn hpref
  omega

/-- When `0 < M`, the Strategy 1 candidate set `D(n)` is always a subset of the Strategy 2
candidate set `D(1)`. -/
theorem strategy1Set_subset_strategy2Set {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) (r : ℕ) (hM : 0 < rFlipThreshold Q r) :
    strategy1Set Q x π r ⊆ strategy2Set Q x r := by
  intro i hi
  rw [mem_strategy2Set_iff]
  have hsub : ({i} : Finset (Fin n)) ⊆ strategy1Set Q x π r := Finset.singleton_subset_iff.mpr hi
  simpa using lemma3_subset_strategy1Set_lt_threshold Q x π r hM hsub

/-! ### Strategy 2 and Corollary 1 (Eq. 22, `paper.md:192–203`) -/

/-- **Corollary 1** (`paper.md:201`): if `x` is 1-flip locally optimal and `S` (`|S| = r`) is
an improving `r`-flip, then every individual element `i ∈ S` satisfies `|E(x_i)| < M`. -/
theorem corollary1_improving_rFlip_mem_abs_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) {r : ℕ}
    {S : Finset (Fin n)} (himp : IsImprovingRFlip Q r x S) {i : Fin n} (hi : i ∈ S) :
    |quboDeriv Q x i| < rFlipThreshold Q r := by
  have hsub : ({i} : Finset (Fin n)) ⊆ S := Finset.singleton_subset_iff.mpr hi
  simpa using sum_abs_deriv_subset_lt_of_improving_rFlip hQ hx himp hsub

/-- **Strategy 2 inclusion (Corollary 1 / Eq. 22)** (`paper.md:197–201`): every improving
`r`-flip subset `S` from a 1-flip local optimum `x` is contained in `D(1) = {i : |E(x_i)| < M}`. -/
theorem corollary1_improving_rFlip_subset_strategy2Set {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) {r : ℕ}
    {S : Finset (Fin n)} (himp : IsImprovingRFlip Q r x S) :
    S ⊆ strategy2Set Q x r := by
  intro i hi
  rw [mem_strategy2Set_iff]
  exact corollary1_improving_rFlip_mem_abs_lt hQ hx himp hi

/-- **Strategy 2 pruning optimality criterion**: if `x` is 1-flip locally optimal and
`|D(1)| < r`, then `x` is guaranteed `r`-flip locally optimal. -/
theorem isRFlipLocalOpt_of_card_strategy2Set_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {x : Fin n → Bool} (hx : IsOneFlipLocalOpt Q x) {r : ℕ}
    (hcard : (strategy2Set Q x r).card < r) :
    IsRFlipLocalOpt Q r x := by
  rw [isRFlipLocalOpt_iff_not_exists_improving]
  intro S himp
  have hS : S.card = r := (isImprovingRFlip_iff Q r x S).mp himp |>.1
  have hsub : S ⊆ strategy2Set Q x r := corollary1_improving_rFlip_subset_strategy2Set hQ hx himp
  have hle : S.card ≤ (strategy2Set Q x r).card := Finset.card_le_card hsub
  omega

end Papers.arxiv_2407_21062

end
