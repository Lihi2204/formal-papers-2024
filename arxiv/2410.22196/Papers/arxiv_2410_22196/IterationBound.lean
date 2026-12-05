module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v1),
https://arxiv.org/abs/2410.22196v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_22196.LLLAlgorithm
public import Papers.arxiv_2410_22196.RatExecution
public import Papers.arxiv_2410_22196.SizeBitBounds
public import Papers.arxiv_2410_22196.ShortestVector
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# LLL Iteration Bounds, Rational Termination, and End-to-End Applications

Size integrality and strict swap decrement along `Papers.arxiv_2410_22196.lllTrace`, cumulative
swap-count bounds, the consecutive non-swap bound, active iteration bounds, unconditional
termination and polynomial `O(k⁴)` / `O(k⁵)` stopping-time bounds (both explicit uniform constants
and `Asymptotics.IsBigO`) for integer and rational lattice bases, the end-to-end shortest-vector
lower bound on `Papers.arxiv_2410_22196.lllOutput`, and the 12-step certified execution trace for
the `√2 ≈ 1.414` minimal-polynomial search lattice from Sections 4, 5, and 6.1 of Alex Kalbach and
Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction* (`arXiv:2410.22196v1`).

## Main declarations

- **Size along `lllTrace`, swap counter, and logarithmic swap bounds**:
  `Papers.arxiv_2410_22196.basisSize_lllTrace_exists_pos_nat`,
  `Papers.arxiv_2410_22196.one_le_basisSize_lllTrace`,
  `Papers.arxiv_2410_22196.basisSize_lllStep_lt_of_didSwap`,
  `Papers.arxiv_2410_22196.lllSwapCount`, `Papers.arxiv_2410_22196.lllSwapCount_mono`,
  `Papers.arxiv_2410_22196.lllSwapCount_smul`,
  `Papers.arxiv_2410_22196.basisSize_lllTrace_le_pow_mul`,
  `Papers.arxiv_2410_22196.basisSize_lllTrace_lt_pow_mul_of_pos`,
  `Papers.arxiv_2410_22196.lllSwapCount_lt_log_basisSize_of_pos`,
  `Papers.arxiv_2410_22196.lllSwapCount_le_log_basisSize`,
  `Papers.arxiv_2410_22196.lllSwapCount_le_floor_log_basisSize`.
- **Consecutive non-swap bound, active iteration bounds, and integer termination**:
  `Papers.arxiv_2410_22196.not_forall_active_not_didSwap`,
  `Papers.arxiv_2410_22196.one_add_le_lllTrace_idx_add_two_mul_swapCount`,
  `Papers.arxiv_2410_22196.lllTrace_idx_le_max`,
  `Papers.arxiv_2410_22196.active_steps_le_add_two_mul_swapCount`,
  `Papers.arxiv_2410_22196.active_steps_le_mul_succ_swapCount`,
  `Papers.arxiv_2410_22196.lllTerminates_of_isIntBasis`,
  `Papers.arxiv_2410_22196.lllStopTime_le_of_isIntBasis`,
  `Papers.arxiv_2410_22196.lllStopTime_le_mul_succ_of_isIntBasis`,
  `Papers.arxiv_2410_22196.lllStopTime_le_poly_of_isBitBoundedInt`,
  `Papers.arxiv_2410_22196.isBigO_lllStopTime_int`.
- **Unconditional rational termination, output specification, and `O(k⁵)` iteration bound**:
  `Papers.arxiv_2410_22196.lllTerminates_of_isRatBasis`,
  `Papers.arxiv_2410_22196.lllOutput_spec_of_isRatBasis`,
  `Papers.arxiv_2410_22196.lllStopTime_le_poly_of_isBitBoundedRat`,
  `Papers.arxiv_2410_22196.isBigO_lllStopTime_rat`.
- **End-to-end shortest-vector lower bound and `√2 ≈ 1.414` certified LLL trace**:
  `Papers.arxiv_2410_22196.rpow_mul_first_norm_lllOutput_le_shortestVector`,
  `Papers.arxiv_2410_22196.lllTerminates_sqrtTwoApproxBasis`,
  `Papers.arxiv_2410_22196.lllStopTime_sqrtTwoApproxBasis`,
  `Papers.arxiv_2410_22196.lllOutput_sqrtTwoApproxBasis`.

## Source correspondence

Corresponds to Sections 4, 5, and 6.1 of `main.tex`
(`arXiv:2410.22196v1`):
- Section 4, Lemma 4.4 (`main.tex:525-531`): `basisSize_lllTrace_exists_pos_nat`,
  `one_le_basisSize_lllTrace`.
- Section 4, Lemma 4.6 and logarithmic swap bound along `lllTrace` (`main.tex:542-575`):
  `basisSize_lllStep_lt_of_didSwap`, `lllSwapCount`, `basisSize_lllTrace_le_pow_mul`,
  `basisSize_lllTrace_lt_pow_mul_of_pos`, `lllSwapCount_lt_log_basisSize_of_pos`,
  `lllSwapCount_le_log_basisSize`, `lllSwapCount_le_floor_log_basisSize`.
- Section 4, consecutive non-swap bound, `O(n log S(B))` iteration bound, integer termination, and
  `O(k⁴)` bit-bounded integer iteration bound (`main.tex:576-606`):
  `not_forall_active_not_didSwap`, `active_steps_le_add_two_mul_swapCount`,
  `active_steps_le_mul_succ_swapCount`, `lllTerminates_of_isIntBasis`,
  `lllStopTime_le_of_isIntBasis`, `lllStopTime_le_mul_succ_of_isIntBasis`,
  `lllStopTime_le_poly_of_isBitBoundedInt`, `isBigO_lllStopTime_int`.
- Section 4, rational denominator clearing, `O(k⁵)` rational iteration bound, and Theorem 4.9
  termination and output correctness (`main.tex:608-638`): `lllTerminates_of_isRatBasis`,
  `lllOutput_spec_of_isRatBasis`, `lllStopTime_le_poly_of_isBitBoundedRat`,
  `isBigO_lllStopTime_rat`.
- Section 5, Theorem 5.2 end-to-end shortest-vector bound via LLL (`main.tex:664-689`):
  `rpow_mul_first_norm_lllOutput_le_shortestVector`.
- Section 6.1, worked `√2 ≈ 1.414` LLL execution trace (`main.tex:697-723`):
  `lllTerminates_sqrtTwoApproxBasis`, `lllStopTime_sqrtTwoApproxBasis`,
  `lllOutput_sqrtTwoApproxBasis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22196

open ZLattice

/-! ## Size Along `lllTrace`, Swap Counter, and Logarithmic Swap Bounds -/

section SwapCountInner

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Number of swap iterations occurring among the first `t` steps `0, …, t - 1` of `lllTrace δ B`.
-/
noncomputable def lllSwapCount (δ : ℝ) (B : Fin n → E) (t : ℕ) : ℕ := by
  classical exact ((Finset.range t).filter fun r ↦ lllDidSwap δ (lllTrace δ B r)).card

/-- Characterization of `lllSwapCount` as the cardinality of swap steps in `Finset.range t`. -/
theorem lllSwapCount_def (δ : ℝ) (B : Fin n → E) (t : ℕ)
    [DecidablePred fun r ↦ lllDidSwap δ (lllTrace δ B r)] :
    lllSwapCount δ B t = ((Finset.range t).filter fun r ↦ lllDidSwap δ (lllTrace δ B r)).card := by
  unfold lllSwapCount
  congr 1
  exact Finset.filter_congr_decidable _ _ (Classical.decPred _)

/-- Initially at step `0`, zero swaps have occurred along `lllTrace δ B`. -/
@[simp, grind =]
theorem lllSwapCount_zero (δ : ℝ) (B : Fin n → E) : lllSwapCount δ B 0 = 0 := by
  classical
  simp only [lllSwapCount_def, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

/-- When step `t` performs a swap, `lllSwapCount δ B (t + 1)` increments by `1`. -/
theorem lllSwapCount_succ_of_didSwap {δ : ℝ} {B : Fin n → E} {t : ℕ}
    (hswap : lllDidSwap δ (lllTrace δ B t)) :
    lllSwapCount δ B (t + 1) = lllSwapCount δ B t + 1 := by
  classical
  rw [lllSwapCount_def, lllSwapCount_def, Finset.range_add_one, Finset.filter_insert]
  simp only [hswap, ↓reduceIte, Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and,
    not_false_eq_true, Finset.card_insert_of_notMem]

/-- When step `t` does not perform a swap, `lllSwapCount δ B (t + 1)` equals `lllSwapCount δ B t`.
-/
theorem lllSwapCount_succ_of_not_didSwap {δ : ℝ} {B : Fin n → E} {t : ℕ}
    (hnswap : ¬ lllDidSwap δ (lllTrace δ B t)) :
    lllSwapCount δ B (t + 1) = lllSwapCount δ B t := by
  classical
  rw [lllSwapCount_def, lllSwapCount_def, Finset.range_add_one, Finset.filter_insert]
  simp only [hnswap, ↓reduceIte]

/-- The cumulative swap count `lllSwapCount δ B` is monotone in the step index `t`. -/
theorem lllSwapCount_mono (δ : ℝ) (B : Fin n → E) : Monotone (lllSwapCount δ B) := by
  intro t₁ t₂ hle
  classical
  rw [lllSwapCount_def, lllSwapCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))

/-- Scaling the input basis `B` by any nonzero real scalar `c` leaves `lllSwapCount` unchanged. -/
theorem lllSwapCount_smul {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    lllSwapCount δ (c • B) t = lllSwapCount δ B t := by
  classical
  rw [lllSwapCount_def, lllSwapCount_def]
  congr 1
  refine Finset.filter_congr fun r _ ↦ ?_
  have hst : lllTrace δ (c • B) r = ⟨c • (lllTrace δ B r).basis, (lllTrace δ B r).idx⟩ :=
    LLLState.ext (lllTrace_basis_smul hc δ B r) (lllTrace_idx_smul hc δ B r)
  rw [hst, lllDidSwap_smul_iff hc]

end SwapCountInner

section TraceSizeBounds

variable {n k : ℕ}

/-- Along `lllTrace δ B`, the prefix-determinant basis size `basisSize` of an `ℝ`-linearly
independent integer-coordinate basis `B` is always a strictly positive natural number cast to `ℝ`.
-/
theorem basisSize_lllTrace_exists_pos_nat {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) (δ : ℝ) (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ basisSize (lllTrace δ B t).basis = (m : ℝ) :=
  (hInt.lllTrace δ t).exists_pos_nat_basisSize ((linearIndependent_lllTrace_iff δ t).mpr hB)

/-- Along `lllTrace δ B`, every basis starting from an `ℝ`-linearly independent integer-coordinate
basis `B` satisfies `1 ≤ basisSize (lllTrace δ B t).basis`. -/
theorem one_le_basisSize_lllTrace {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) (δ : ℝ) (t : ℕ) :
    1 ≤ basisSize (lllTrace δ B t).basis :=
  (hInt.lllTrace δ t).one_le_basisSize ((linearIndependent_lllTrace_iff δ t).mpr hB)

/-- On any swapping iteration along `lllTrace δ B` from an `ℝ`-linearly independent basis `B`,
`basisSize` strictly decreases below `δ` times its previous value. -/
theorem basisSize_lllStep_lt_of_didSwap {δ : ℝ} {B : Fin n → EuclideanSpace ℝ (Fin k)} {t : ℕ}
    (hB : LinearIndependent ℝ B) (hswap : lllDidSwap δ (lllTrace δ B t)) :
    basisSize (lllTrace δ B (t + 1)).basis < δ * basisSize (lllTrace δ B t).basis := by
  set s := lllTrace δ B t
  obtain ⟨h1, hn, hnot⟩ := (lllDidSwap_iff δ s).mp hswap
  let r : Fin n := ⟨s.idx - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.idx 1) hn⟩
  have hr : r.1 + 1 < n := by dsimp [r]; omega
  have hri : (⟨r.1 + 1, hr⟩ : Fin n) = ⟨s.idx, hn⟩ := Fin.ext (by dsimp [r]; omega)
  let B' := lllReduceStep s.basis ⟨s.idx, hn⟩
  have hB' : LinearIndependent ℝ B' :=
    (linearIndependent_lllReduceStep_iff ⟨s.idx, hn⟩).mpr
      ((linearIndependent_lllTrace_iff δ t).mpr hB)
  have hfail : ‖gsoVec B' ⟨r.1 + 1, hr⟩‖ ^ 2 <
      (δ - gsoMu B' ⟨r.1 + 1, hr⟩ r ^ 2) * ‖gsoVec B' r‖ ^ 2 := by
    rw [hri]
    exact lt_of_not_ge ((lllOrderingCond_iff δ B' ⟨s.idx, hn⟩ h1).not.mp hnot)
  rw [lllTrace_succ, lllStep_of_didSwap hswap]
  change basisSize (B' ∘ Equiv.swap r ⟨s.idx, hswap.idx_lt⟩) < δ * basisSize s.basis
  rw [show (⟨s.idx, hswap.idx_lt⟩ : Fin n) = ⟨r.1 + 1, hr⟩ from hri.symm,
    ← basisSize_lllReduceStep s.basis ⟨s.idx, hn⟩]
  exact basisSize_swap_lt_mul hB' hr hfail

/-- For `0 ≤ δ` and an `ℝ`-linearly independent basis `B`, after `t` steps of `lllTrace δ B` the
size `basisSize` is at most `δ ^ lllSwapCount δ B t * basisSize B`. -/
theorem basisSize_lllTrace_le_pow_mul {δ : ℝ} (hδ : 0 ≤ δ)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hB : LinearIndependent ℝ B) (t : ℕ) :
    basisSize (lllTrace δ B t).basis ≤ δ ^ lllSwapCount δ B t * basisSize B := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hswap : lllDidSwap δ (lllTrace δ B t)
    · rw [lllSwapCount_succ_of_didSwap hswap, pow_succ', mul_assoc]
      exact (basisSize_lllStep_lt_of_didSwap hB hswap).le.trans
        (mul_le_mul_of_nonneg_left ih hδ)
    · rw [lllSwapCount_succ_of_not_didSwap hswap, basisSize_lllStep_eq_of_not_didSwap hswap]
      exact ih

/-- For `0 < δ` and an `ℝ`-linearly independent basis `B`, whenever at least one swap has occurred
before step `t` (`0 < lllSwapCount δ B t`), `basisSize (lllTrace δ B t).basis` is strictly less than
`δ ^ lllSwapCount δ B t * basisSize B`. -/
theorem basisSize_lllTrace_lt_pow_mul_of_pos {δ : ℝ} (hδ : 0 < δ)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hB : LinearIndependent ℝ B) {t : ℕ}
    (hpos : 0 < lllSwapCount δ B t) :
    basisSize (lllTrace δ B t).basis < δ ^ lllSwapCount δ B t * basisSize B := by
  induction t with
  | zero => simp at hpos
  | succ t ih =>
    by_cases hswap : lllDidSwap δ (lllTrace δ B t)
    · rw [lllSwapCount_succ_of_didSwap hswap, pow_succ', mul_assoc]
      exact (basisSize_lllStep_lt_of_didSwap hB hswap).trans_le
        (mul_le_mul_of_nonneg_left (basisSize_lllTrace_le_pow_mul hδ.le hB t) hδ.le)
    · rw [lllSwapCount_succ_of_not_didSwap hswap] at hpos ⊢
      rw [basisSize_lllStep_eq_of_not_didSwap hswap]
      exact ih hpos

/-- For an `ℝ`-linearly independent integer-coordinate basis `B` and `0 < δ < 1`, whenever at least
one swap has occurred before step `t`, `lllSwapCount δ B t < Real.logb (1 / δ) (basisSize B)`. -/
theorem lllSwapCount_lt_log_basisSize_of_pos {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {t : ℕ} (hpos : 0 < lllSwapCount δ B t) :
    (lllSwapCount δ B t : ℝ) < Real.logb (1 / δ) (basisSize B) :=
  swaps_lt_log_basisSize (hInt.lllTrace δ t) ((linearIndependent_lllTrace_iff δ t).mpr hB)
    hδ0 hδ1 (basisSize_lllTrace_lt_pow_mul_of_pos hδ0 hB hpos)

/-- For an `ℝ`-linearly independent integer-coordinate basis `B` and `0 < δ < 1`, at every step `t`
the cumulative swap count satisfies `lllSwapCount δ B t ≤ Real.logb (1 / δ) (basisSize B)`. -/
theorem lllSwapCount_le_log_basisSize {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (t : ℕ) : (lllSwapCount δ B t : ℝ) ≤ Real.logb (1 / δ) (basisSize B) := by
  rcases Nat.eq_zero_or_pos (lllSwapCount δ B t) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact Real.logb_nonneg ((one_lt_div hδ0).mpr hδ1) (hInt.one_le_basisSize hB)
  · exact (lllSwapCount_lt_log_basisSize_of_pos hInt hB hδ0 hδ1 hpos).le

/-- Natural-number floor form of the swap-count upper bound along `lllTrace δ B` on an
`ℝ`-linearly independent integer-coordinate basis `B` (`0 < δ < 1`). -/
theorem lllSwapCount_le_floor_log_basisSize {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (t : ℕ) : lllSwapCount δ B t ≤ ⌊Real.logb (1 / δ) (basisSize B)⌋₊ :=
  Nat.le_floor (lllSwapCount_le_log_basisSize hInt hB hδ0 hδ1 t)

end TraceSizeBounds

/-! ## Consecutive Non-Swap Bound, Active Iteration Bounds, and Integer Termination -/

section ActiveStepBounds

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `1 ≤ n`, `lllTrace δ B` cannot execute `n` consecutive active non-swapping iterations
starting from any step `t₀` without reaching `n ≤ idx` and terminating. -/
theorem not_forall_active_not_didSwap (hn : 1 ≤ n) (δ : ℝ) (B : Fin n → E) (t₀ : ℕ) :
    ¬ ∀ m < n, (lllTrace δ B (t₀ + m)).idx < n ∧ ¬ lllDidSwap δ (lllTrace δ B (t₀ + m)) := by
  intro h
  have hadd : ∀ m ≤ n, (lllTrace δ B (t₀ + m)).idx = (lllTrace δ B t₀).idx + m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : m < n := Nat.lt_of_succ_le hm
      rw [← Nat.add_assoc, lllTrace_idx_succ_of_not_didSwap (h m hlt).1 (h m hlt).2,
        ih (Nat.le_of_lt hlt), Nat.add_assoc]
  have hlt := (h (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)).1
  have h1 := one_le_lllTrace_idx δ B t₀
  have heq := hadd (n - 1) (Nat.sub_le n 1)
  omega

/-- While all steps prior to `t` are active (`idx < n`), `1 + t` is bounded above by
`(lllTrace δ B t).idx + 2 * lllSwapCount δ B t`. -/
theorem one_add_le_lllTrace_idx_add_two_mul_swapCount {δ : ℝ} {B : Fin n → E} {t : ℕ}
    (hact : ∀ r < t, (lllTrace δ B r).idx < n) :
    1 + t ≤ (lllTrace δ B t).idx + 2 * lllSwapCount δ B t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih fun r hr ↦ hact r (Nat.lt_succ_of_lt hr)
    have ht : (lllTrace δ B t).idx < n := hact t (Nat.lt_succ_self t)
    have h1 := one_le_lllTrace_idx δ B t
    by_cases hswap : lllDidSwap δ (lllTrace δ B t)
    · rw [lllTrace_idx_succ_of_didSwap hswap, lllSwapCount_succ_of_didSwap hswap]
      omega
    · rw [lllTrace_idx_succ_of_not_didSwap ht hswap, lllSwapCount_succ_of_not_didSwap hswap]
      omega

/-- At every step `t`, the loop index `(lllTrace δ B t).idx` is bounded above by `max 1 n`. -/
theorem lllTrace_idx_le_max (δ : ℝ) (B : Fin n → E) (t : ℕ) :
    (lllTrace δ B t).idx ≤ max 1 n := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hn : (lllTrace δ B t).idx < n
    · by_cases hswap : lllDidSwap δ (lllTrace δ B t)
      · rw [lllTrace_idx_succ_of_didSwap hswap]
        omega
      · rw [lllTrace_idx_succ_of_not_didSwap hn hswap]
        omega
    · rw [lllTrace_succ, lllStep_of_not_lt (not_lt.mp hn)]
      exact ih

/-- Any number `t` of consecutive active steps from the initial state satisfies
`t ≤ (n - 1) + 2 * lllSwapCount δ B t`. -/
theorem active_steps_le_add_two_mul_swapCount {δ : ℝ} {B : Fin n → E} {t : ℕ}
    (hact : ∀ r < t, (lllTrace δ B r).idx < n) :
    t ≤ (n - 1) + 2 * lllSwapCount δ B t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · exact absurd (hact 0 ht) (Nat.not_lt_zero _)
  · have hpot := one_add_le_lllTrace_idx_add_two_mul_swapCount hact
    have hmax := lllTrace_idx_le_max δ B t
    omega

/-- For `1 ≤ n`, any number `t` of consecutive active steps from the initial state satisfies
`t ≤ n * (lllSwapCount δ B t + 1)`. -/
theorem active_steps_le_mul_succ_swapCount {δ : ℝ} {B : Fin n → E} {t : ℕ} (hn : 1 ≤ n)
    (hact : ∀ r < t, (lllTrace δ B r).idx < n) :
    t ≤ n * (lllSwapCount δ B t + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · exact absurd (hact 0 ht) (not_lt_of_ge (one_le_lllTrace_idx δ B 0))
  · have hstep := active_steps_le_add_two_mul_swapCount hact
    have hmul : 2 * lllSwapCount δ B t ≤ n * lllSwapCount δ B t := Nat.mul_le_mul_right _ hn2
    calc t ≤ (n - 1) + 2 * lllSwapCount δ B t := hstep
      _ ≤ n + n * lllSwapCount δ B t := Nat.add_le_add (Nat.sub_le n 1) hmul
      _ = n * (lllSwapCount δ B t + 1) := by ring

end ActiveStepBounds

section IntTermination

/-- For every `δ ∈ (1 / 4, 1)` and every `ℝ`-linearly independent integer-coordinate basis `B` in
`ℝ^k`, the LLL algorithm terminates. -/
theorem lllTerminates_of_isIntBasis {n k : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) :
    LLLTerminates δ B := by
  by_contra hnot
  rw [lllTerminates_iff] at hnot
  push Not at hnot
  let T : ℕ := (n - 1) + 2 * ⌊Real.logb (1 / δ) (basisSize B)⌋₊ + 1
  have hact : ∀ r < T, (lllTrace δ B r).idx < n := fun r _ ↦ hnot r
  have hT := active_steps_le_add_two_mul_swapCount hact
  have hsw := lllSwapCount_le_floor_log_basisSize hInt hB (by linarith [hδ.1]) hδ.2 T
  omega

/-- Explicit upper bound `(n - 1) + 2 * ⌊log_{1/δ} S(B)⌋₊` on `lllStopTime` for an `ℝ`-linearly
independent integer-coordinate basis `B` and `δ ∈ (1 / 4, 1)`. -/
theorem lllStopTime_le_of_isIntBasis {n k : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) :
    lllStopTime δ B (lllTerminates_of_isIntBasis hδ hInt hB) ≤
      (n - 1) + 2 * ⌊Real.logb (1 / δ) (basisSize B)⌋₊ := by
  let hT := lllTerminates_of_isIntBasis hδ hInt hB
  have hact : ∀ r < lllStopTime δ B hT, (lllTrace δ B r).idx < n :=
    fun _ hr ↦ lllTrace_idx_lt_of_lt_stopTime hr
  have hstep := active_steps_le_add_two_mul_swapCount hact
  have hsw := lllSwapCount_le_floor_log_basisSize hInt hB (by linarith [hδ.1]) hδ.2
    (lllStopTime δ B hT)
  omega

/-- Multiplicative `n * (⌊log_{1/δ} S(B)⌋₊ + 1)` upper bound on `lllStopTime` for a nonempty
(`1 ≤ n`) `ℝ`-linearly independent integer-coordinate basis `B` and `δ ∈ (1 / 4, 1)`. -/
theorem lllStopTime_le_mul_succ_of_isIntBasis {n k : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hn : 1 ≤ n) (hInt : IsIntBasis B)
    (hB : LinearIndependent ℝ B) :
    lllStopTime δ B (lllTerminates_of_isIntBasis hδ hInt hB) ≤
      n * (⌊Real.logb (1 / δ) (basisSize B)⌋₊ + 1) := by
  let hT := lllTerminates_of_isIntBasis hδ hInt hB
  have hact : ∀ r < lllStopTime δ B hT, (lllTrace δ B r).idx < n :=
    fun _ hr ↦ lllTrace_idx_lt_of_lt_stopTime hr
  have hstep := active_steps_le_mul_succ_swapCount hn hact
  have hsw := lllSwapCount_le_floor_log_basisSize hInt hB (by linarith [hδ.1]) hδ.2
    (lllStopTime δ B hT)
  exact hstep.trans (Nat.mul_le_mul_left n (Nat.add_le_add_right hsw 1))

/-- Uniform `O(k⁴)` polynomial iteration bound for `c`-bit integer bases: for every
`δ ∈ (1 / 4, 1)` and bit bound `c`, there exists `C > 0` such that on every `ℝ`-linearly
independent `c`-bit integer basis `B : Fin n → EuclideanSpace ℝ (Fin k)` in ambient dimension
`1 ≤ k`, `lllStopTime` is at most `C * k ^ 4`. -/
theorem lllStopTime_le_poly_of_isBitBoundedInt {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {B : Fin n → EuclideanSpace ℝ (Fin k)}
      (hB_bit : IsBitBoundedInt c B) (hB : LinearIndependent ℝ B),
      lllStopTime δ B (lllTerminates_of_isIntBasis hδ hB_bit.isIntBasis hB) ≤ C * k ^ 4 := by
  let L : ℕ := ⌈Real.logb (1 / δ) 2⌉₊
  refine ⟨1 + 4 * (2 * c + 1) * L, by positivity, ?_⟩
  intro n k hk B hB_bit hB
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : lllStopTime δ B (lllTerminates_of_isIntBasis hδ hB_bit.isIntBasis hB) ≤ 0 :=
      lllStopTime_le_of_idx_ge _ (t := 0) (Nat.zero_le _)
    omega
  · have hnk : n ≤ k := rank_le_dim_of_linearIndependent hB
    have hb : 1 < 1 / δ := (one_lt_div (by linarith [hδ.1])).mpr hδ.2
    have hlog := logb_basisSize_le_of_isBitBoundedInt hB_bit hB hn hk hb
    have hn2 : n ^ 2 + n ≤ 2 * k ^ 2 := by nlinarith
    have hck : 2 * c + k - 1 ≤ (2 * c + 1) * k := (Nat.sub_le _ 1).trans (by nlinarith)
    have hlog_le : Real.logb (1 / δ) (basisSize B) ≤ ((2 * (2 * c + 1) * L * k ^ 3 : ℕ) : ℝ) := by
      calc Real.logb (1 / δ) (basisSize B)
          ≤ ((n ^ 2 + n : ℕ) : ℝ) * ((2 * c + k - 1 : ℕ) : ℝ) * Real.logb (1 / δ) 2 := hlog
        _ ≤ ((2 * k ^ 2 : ℕ) : ℝ) * (((2 * c + 1) * k : ℕ) : ℝ) * (L : ℝ) :=
            mul_le_mul (mul_le_mul (by exact_mod_cast hn2) (by exact_mod_cast hck)
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.le_ceil _)
              (Real.logb_nonneg hb (by norm_num)) (by positivity)
        _ = ((2 * (2 * c + 1) * L * k ^ 3 : ℕ) : ℝ) := by push_cast; ring
    have hfl : ⌊Real.logb (1 / δ) (basisSize B)⌋₊ ≤ 2 * (2 * c + 1) * L * k ^ 3 :=
      (Nat.floor_mono hlog_le).trans_eq (Nat.floor_natCast _)
    have hstop := lllStopTime_le_of_isIntBasis hδ hB_bit.isIntBasis hB
    have hk14 : k ≤ k ^ 4 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 4)
    have hk34 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right hk (by decide : 3 ≤ 4)
    calc lllStopTime δ B (lllTerminates_of_isIntBasis hδ hB_bit.isIntBasis hB)
        ≤ (n - 1) + 2 * ⌊Real.logb (1 / δ) (basisSize B)⌋₊ := hstop
      _ ≤ k + 2 * (2 * (2 * c + 1) * L * k ^ 3) :=
          Nat.add_le_add ((Nat.sub_le n 1).trans hnk) (Nat.mul_le_mul_left 2 hfl)
      _ ≤ k ^ 4 + 4 * (2 * c + 1) * L * k ^ 4 := by
          rw [show 2 * (2 * (2 * c + 1) * L * k ^ 3) = 4 * (2 * c + 1) * L * k ^ 3 by ring]
          exact Nat.add_le_add hk14 (Nat.mul_le_mul_left _ hk34)
      _ = (1 + 4 * (2 * c + 1) * L) * k ^ 4 := by ring

/-- Asymptotic `O(k⁴)` stopping-time bound along `Filter.atTop` for any sequence of `ℝ`-linearly
independent `c`-bit integer bases `B k : Fin (n k) → EuclideanSpace ℝ (Fin k)`. -/
theorem isBigO_lllStopTime_int {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ)
    {n : ℕ → ℕ} {B : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin k)}
    (hB_bit : ∀ k, IsBitBoundedInt c (B k)) (hB : ∀ k, LinearIndependent ℝ (B k)) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ (lllStopTime δ (B k)
        (lllTerminates_of_isIntBasis hδ (hB_bit k).isIntBasis (hB k)) : ℝ))
      (fun k : ℕ ↦ ((k ^ 4 : ℕ) : ℝ)) := by
  obtain ⟨C, _, hC⟩ := lllStopTime_le_poly_of_isBitBoundedInt hδ c
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hC hk (hB_bit k) (hB k))

end IntTermination

/-! ## Unconditional Rational Termination, Output Specification, and `O(k⁵)` Bound -/

section RatTermination

private lemma linearIndependent_smul_of_ne_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) {B : Fin n → E}
    (hB : LinearIndependent ℝ B) : LinearIndependent ℝ (c • B) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro a ha
  have hsum : c • ∑ i : Fin n, a i • B i = 0 := by
    rw [Finset.smul_sum]
    simpa only [Pi.smul_apply, smul_comm c] using ha
  exact hB a ((smul_eq_zero.mp hsum).resolve_left hc)

/-- For every `δ ∈ (1 / 4, 1)` and every `ℝ`-linearly independent rational-coordinate basis `B` in
`ℝ^k`, the LLL algorithm terminates. -/
theorem lllTerminates_of_isRatBasis {n k : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hRat : IsRatBasis B) (hB : LinearIndependent ℝ B) :
    LLLTerminates δ B := by
  obtain ⟨Q, rfl⟩ := exists_ratMatrix_of_isRatBasis hRat
  have hd : (ratBasisDenomLCM Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q).ne'
  have hInt : IsIntBasis ((ratBasisDenomLCM Q : ℝ) • ratBasisToReal Q) :=
    isIntBasis_ratBasisDenomLCM_smul_of_eq Q (ratBasisToReal_apply Q)
  exact (lllTerminates_smul_iff hd δ (ratBasisToReal Q)).mp
    (lllTerminates_of_isIntBasis hδ hInt (linearIndependent_smul_of_ne_zero hd hB))

/-- On any `ℝ`-linearly independent rational-coordinate basis `B` in `ℝ^k` with `δ ∈ (1 / 4, 1)`,
the LLL algorithm terminates and `lllOutput` is a `δ`-LLL reduced, `ℝ`-linearly independent
rational-coordinate basis generating `latticeOf B`. -/
theorem lllOutput_spec_of_isRatBasis {n k : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hRat : IsRatBasis B) (hB : LinearIndependent ℝ B) :
    let hT := lllTerminates_of_isRatBasis hδ hRat hB
    IsDeltaLLLReduced δ (lllOutput δ B hT) ∧
      latticeOf (lllOutput δ B hT) = latticeOf B ∧
      LinearIndependent ℝ (lllOutput δ B hT) ∧
      IsRatBasis (lllOutput δ B hT) :=
  let hT := lllTerminates_of_isRatBasis hδ hRat hB
  ⟨isDeltaLLLReduced_lllOutput hδ B hT, latticeOf_lllOutput δ B hT,
    (linearIndependent_lllOutput_iff δ hT).mpr hB, hRat.lllOutput δ hT⟩

/-- Uniform `O(k⁵)` polynomial iteration bound for `c`-bit rational bases: for every
`δ ∈ (1 / 4, 1)` and bit bound `c`, there exists `C > 0` such that on every `c`-bit rational table
`Q : Fin n → Fin k → ℚ` in ambient dimension `1 ≤ k` with `ℝ`-linearly independent
`ratBasisToReal Q`, `lllStopTime` is at most `C * k ^ 5`. -/
theorem lllStopTime_le_poly_of_isBitBoundedRat {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {Q : Fin n → Fin k → ℚ},
      IsBitBoundedRat c Q → ∀ (hli : LinearIndependent ℝ (ratBasisToReal Q)),
      lllStopTime δ (ratBasisToReal Q)
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q) hli) ≤ C * k ^ 5 := by
  let L : ℕ := ⌈Real.logb (1 / δ) 2⌉₊
  refine ⟨1 + 4 * (4 * c + 1) * L, by positivity, ?_⟩
  intro n k hk Q hQ hli
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : lllStopTime δ (ratBasisToReal Q)
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q) hli) ≤ 0 :=
      lllStopTime_le_of_idx_ge _ (t := 0) (Nat.zero_le _)
    omega
  · let d : ℕ := ratBasisDenomLCM Q
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q).ne'
    have hInt_d : IsIntBasis ((d : ℝ) • ratBasisToReal Q) :=
      isIntBasis_ratBasisDenomLCM_smul_of_eq Q (ratBasisToReal_apply Q)
    have hli_d : LinearIndependent ℝ ((d : ℝ) • ratBasisToReal Q) :=
      linearIndependent_smul_of_ne_zero hd hli
    have hnk : n ≤ k := rank_le_dim_of_linearIndependent hli
    have hb : 1 < 1 / δ := (one_lt_div (by linarith [hδ.1])).mpr hδ.2
    have hlog := logb_basisSize_ratBasisDenomLCM_smul_le hQ (ratBasisToReal_apply Q) hli hn hk hb
    have hn2 : n ^ 2 + n ≤ 2 * k ^ 2 := by nlinarith
    have hcnk : c * n * k ≤ c * k ^ 2 := by
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul_right k (Nat.mul_le_mul_left c hnk)
    have hck2 : c ≤ c * k ^ 2 := Nat.le_mul_of_pos_right c (pow_pos hk 2)
    have hk2 : k ≤ k ^ 2 := by nlinarith
    have hck : 2 * (c * n * k + c) + k - 1 ≤ (4 * c + 1) * k ^ 2 :=
      (Nat.sub_le _ 1).trans (by linarith)
    have hlog_le :
        Real.logb (1 / δ) (basisSize ((d : ℝ) • ratBasisToReal Q)) ≤
          ((2 * (4 * c + 1) * L * k ^ 4 : ℕ) : ℝ) := by
      calc Real.logb (1 / δ) (basisSize ((d : ℝ) • ratBasisToReal Q))
          ≤ ((n ^ 2 + n : ℕ) : ℝ) * ((2 * (c * n * k + c) + k - 1 : ℕ) : ℝ) *
              Real.logb (1 / δ) 2 := hlog
        _ ≤ ((2 * k ^ 2 : ℕ) : ℝ) * (((4 * c + 1) * k ^ 2 : ℕ) : ℝ) * (L : ℝ) :=
            mul_le_mul (mul_le_mul (by exact_mod_cast hn2) (by exact_mod_cast hck)
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.le_ceil _)
              (Real.logb_nonneg hb (by norm_num)) (by positivity)
        _ = ((2 * (4 * c + 1) * L * k ^ 4 : ℕ) : ℝ) := by push_cast; ring
    have hfl :
        ⌊Real.logb (1 / δ) (basisSize ((d : ℝ) • ratBasisToReal Q))⌋₊ ≤
          2 * (4 * c + 1) * L * k ^ 4 :=
      (Nat.floor_mono hlog_le).trans_eq (Nat.floor_natCast _)
    have hstop_eq :
        lllStopTime δ (ratBasisToReal Q)
          (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q) hli) =
        lllStopTime δ ((d : ℝ) • ratBasisToReal Q)
          (lllTerminates_of_isIntBasis hδ hInt_d hli_d) :=
      (lllStopTime_smul hd δ (ratBasisToReal Q)
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q) hli)).symm
    have hstop := lllStopTime_le_of_isIntBasis hδ hInt_d hli_d
    have hk15 : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 5)
    have hk45 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by decide : 4 ≤ 5)
    rw [hstop_eq]
    calc lllStopTime δ ((d : ℝ) • ratBasisToReal Q) (lllTerminates_of_isIntBasis hδ hInt_d hli_d)
        ≤ (n - 1) + 2 * ⌊Real.logb (1 / δ) (basisSize ((d : ℝ) • ratBasisToReal Q))⌋₊ := hstop
      _ ≤ k + 2 * (2 * (4 * c + 1) * L * k ^ 4) :=
          Nat.add_le_add ((Nat.sub_le n 1).trans hnk) (Nat.mul_le_mul_left 2 hfl)
      _ ≤ k ^ 5 + 4 * (4 * c + 1) * L * k ^ 5 := by
          rw [show 2 * (2 * (4 * c + 1) * L * k ^ 4) = 4 * (4 * c + 1) * L * k ^ 4 by ring]
          exact Nat.add_le_add hk15 (Nat.mul_le_mul_left _ hk45)
      _ = (1 + 4 * (4 * c + 1) * L) * k ^ 5 := by ring

/-- Asymptotic `O(k⁵)` stopping-time bound along `Filter.atTop` for any sequence of `c`-bit
rational bases `Q k : Fin (n k) → Fin k → ℚ` with `ℝ`-linearly independent `ratBasisToReal (Q k)`.
-/
theorem isBigO_lllStopTime_rat {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ)
    {n : ℕ → ℕ} {Q : ∀ k, Fin (n k) → Fin k → ℚ}
    (hQ : ∀ k, IsBitBoundedRat c (Q k))
    (hli : ∀ k, LinearIndependent ℝ (ratBasisToReal (Q k))) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ (lllStopTime δ (ratBasisToReal (Q k))
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal (Q k)) (hli k)) : ℝ))
      (fun k : ℕ ↦ ((k ^ 5 : ℕ) : ℝ)) := by
  obtain ⟨C, _, hC⟩ := lllStopTime_le_poly_of_isBitBoundedRat hδ c
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hC hk (hQ k) (hli k))

end RatTermination

/-! ## End-to-End Shortest-Vector Bound and Certified `√2 ≈ 1.414` LLL Trace -/

section ApplicationsAndTrace

/-- End-to-end shortest-vector lower bound via LLL reduction: for `δ ∈ (1 / 4, 1)` and any nonempty
(`0 < n`) `ℝ`-linearly independent rational-coordinate basis `B` in `ℝ^k`, the first vector of
`lllOutput` satisfies
`(δ - 1 / 4) ^ ((n - 1) / 2) * ‖lllOutput δ B … ⟨0, hn⟩‖ ≤ ‖shortestVector B hB hn‖`. -/
theorem rpow_mul_first_norm_lllOutput_le_shortestVector {n k : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (1 / 4) 1) (hn : 0 < n) {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hRat : IsRatBasis B) (hB : LinearIndependent ℝ B) :
    (δ - 1 / 4) ^ (((n - 1 : ℕ) : ℝ) / 2) *
      ‖lllOutput δ B (lllTerminates_of_isRatBasis hδ hRat hB) ⟨0, hn⟩‖ ≤
      ‖shortestVector B hB hn‖ := by
  obtain ⟨hred, hlat, hB_out, _⟩ := lllOutput_spec_of_isRatBasis hδ hRat hB
  rw [← shortestVector_norm_eq_of_latticeOf_eq hB_out hn hB hn hlat]
  exact hred.rpow_mul_first_norm_le_shortestVector hB_out hn

private def sqrtTwoApproxBasisRat (j : Fin 3) : Fin 4 → ℚ :=
  if j = 0 then ![1, 0, 0, 499849 / 250]
  else if j = 1 then ![0, 1, 0, 1414]
  else ![0, 0, 1, 1000]

private def sqrtTwoReducedBasisRat (j : Fin 3) : Fin 4 → ℚ :=
  if j = 0 then ![-1, 0, 2, 151 / 250]
  else if j = 1 then ![10, -12, -3, 649 / 25]
  else ![-15, 29, -11, 753 / 50]

private lemma sqrtTwoApproxBasis_eq_ratBasisToReal :
    sqrtTwoApproxBasis = ratBasisToReal sqrtTwoApproxBasisRat := by
  ext j r
  rw [sqrtTwoApproxBasis_def, ratBasisToReal_apply]
  refine Fin.lastCases ?_ (fun s ↦ ?_) r
  · rw [minpolySearchBasis_last]
    fin_cases j <;> norm_num [sqrtTwoApproxBasisRat]
  · rw [minpolySearchBasis_castSucc]
    fin_cases j <;> fin_cases s <;> norm_num [sqrtTwoApproxBasisRat]

private lemma sqrtTwoReducedBasis_eq_ratBasisToReal :
    sqrtTwoReducedBasis = ratBasisToReal sqrtTwoReducedBasisRat := by
  ext j r
  rw [sqrtTwoReducedBasis_apply, ratBasisToReal_apply]
  fin_cases j <;> fin_cases r <;> norm_num [sqrtTwoReducedBasisRat]

private lemma three_fourths_ratCast : ((3 / 4 : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num

private lemma lllRatTrace_sqrtTwoApproxBasis_twelve_idx :
    3 ≤ (lllRatTrace (3 / 4) sqrtTwoApproxBasisRat 12).idx := by decide +kernel

/-- The LLL algorithm with parameter `δ = 3 / 4` terminates on `sqrtTwoApproxBasis`. -/
theorem lllTerminates_sqrtTwoApproxBasis : LLLTerminates (3 / 4) sqrtTwoApproxBasis := by
  rw [sqrtTwoApproxBasis_eq_ratBasisToReal, ← three_fourths_ratCast]
  exact lllTerminates_ratBasisToReal_of_le lllRatTrace_sqrtTwoApproxBasis_twelve_idx

/-- The LLL algorithm with parameter `δ = 3 / 4` terminates on `sqrtTwoApproxBasis` in `12` steps.
-/
theorem lllStopTime_sqrtTwoApproxBasis :
    lllStopTime (3 / 4) sqrtTwoApproxBasis lllTerminates_sqrtTwoApproxBasis = 12 := by
  have hlt : ∀ t : Fin 12, (lllRatTrace (3 / 4) sqrtTwoApproxBasisRat t.1).idx < 3 := by
    decide +kernel
  rw [lllStopTime_eq_iff]
  refine ⟨?_, fun t ↦ ?_⟩ <;>
    rw [sqrtTwoApproxBasis_eq_ratBasisToReal, ← three_fourths_ratCast, lllTrace_ratBasisToReal]
  exacts [lllRatTrace_sqrtTwoApproxBasis_twelve_idx, hlt t]

/-- Running `3 / 4`-LLL on `sqrtTwoApproxBasis` outputs `sqrtTwoReducedBasis`. -/
theorem lllOutput_sqrtTwoApproxBasis :
    lllOutput (3 / 4) sqrtTwoApproxBasis lllTerminates_sqrtTwoApproxBasis =
      sqrtTwoReducedBasis := by
  have hb : (lllRatTrace (3 / 4) sqrtTwoApproxBasisRat 12).basis = sqrtTwoReducedBasisRat := by
    ext j r
    fin_cases j <;> fin_cases r <;> decide +kernel
  rw [lllOutput_eq_trace_of_idx_ge (T := 12), sqrtTwoApproxBasis_eq_ratBasisToReal,
    ← three_fourths_ratCast, lllTrace_ratBasisToReal, hb, sqrtTwoReducedBasis_eq_ratBasisToReal]
  rw [sqrtTwoApproxBasis_eq_ratBasisToReal, ← three_fourths_ratCast, lllTrace_ratBasisToReal]
  exact lllRatTrace_sqrtTwoApproxBasis_twelve_idx

end ApplicationsAndTrace

end Papers.arxiv_2410_22196
