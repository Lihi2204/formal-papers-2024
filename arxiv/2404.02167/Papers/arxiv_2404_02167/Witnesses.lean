module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Wang, "A remark on conditional entropy", arXiv:2404.02167v1,
https://arxiv.org/abs/2404.02167v1. Original paper copyright (c) 2024 Adam Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2404_02167.ConditionalEntropy

/-!
# Concrete Witnesses and Sharpness Counterexamples for Time-Reversal Conditional Entropy

Explicit finite-state witnesses demonstrating intended-domain non-vacuity and sharpness for the
time-reversal conditional entropy results in Adam Wang, *A remark on conditional entropy*
(`arXiv:2404.02167v1`, `diren.tex`):

1. **Asymmetric 2-state stationary chain ($X = \mathrm{Fin}\,2$, context length $n = 1$)**:
   a non-degenerate asymmetric Markov chain `(asymTwoCond, asymTwoMarg)` and sequence `asymTwoSeq`
   exhibiting a strictly non-zero boundary discrepancy $\log(3/7) - \log(4/7) \ne 0$ bounded by
   `processEntropyBound asymTwoMarg`.
2. **Non-reversible 3-state cyclic Markov chain ($X = \mathrm{Fin}\,3$, context length $n = 1$)**:
   a genuinely non-reversible kernel `cycleThreeCond` (`revCondDist cycleThreeCond cycleThreeMarg
   ≠ cycleThreeCond`) whose forward and backward sequence conditional entropies still coincide on
   `cycleThreeSeq`.
3. **Second-order stationary process ($X = \mathrm{Fin}\,2$, context length $n = 2$, $N = 5$)**:
   a stationary $2$-context process `(orderTwoCond, orderTwoMarg)` genuinely depending on both
   context coordinates, instantiated on `orderTwoSeq` to yield boundary discrepancy
   $\log(1/7) - \log(2/7)$.
4. **Two-model cross-entropy and mismatched-feature witnesses**:
   a symmetric model pair `(symmFwdModel, symmBwdModel)` distinct from
   `(asymTwoCond, revCondDist asymTwoCond asymTwoMarg)` satisfying the context-weighted symmetry
   equation with `asymTwoMarg`, alongside a mismatched pair `(mismatchFwd, mismatchBwd)` and
   sequence `mismatchSeq` having zero average cross-entropy discrepancy $\Delta H = 0$ despite
   breaking the tuple-level symmetry relation.
5. **Non-stationary sharpness counterexamples**:
   a non-stationary marginal `nonstatMarg` on $\mathrm{Fin}\,2$ for which the unnormalized
   Bayes formula `revCondDist asymTwoCond nonstatMarg` fails to define a probability distribution
   at context `fun _ ↦ 1`, and its row-normalized conditional kernel
   `normRevCond asymTwoCond nonstatMarg` violates the boundary log-marginal identity on
   `asymTwoSeq`.

## Main declarations

- **Asymmetric 2-state stationary chain**: `asymTwoCond`, `asymTwoMarg`, `asymTwoSeq`,
  `isProbDist_asymTwoCond`, `isProbDist_asymTwoMarg`, `isStationaryContext_asymTwo`,
  `asymTwoSeq_window_pos`, `witness_asymTwo_entropy_sub`, `witness_asymTwo_entropy_ne`,
  `witness_asymTwo_bound`.
- **Non-reversible 3-state cyclic Markov chain**: `cycleThreeCond`, `cycleThreeMarg`,
  `cycleThreeSeq`, `isProbDist_cycleThreeCond`, `isProbDist_cycleThreeMarg`,
  `isStationaryContext_cycleThree`, `revCondDist_cycleThree_ne`, `cycleThreeSeq_window_pos`,
  `witness_cycleThree_nonreversible_eq`.
- **Higher-order $n = 2$ stationary process**: `orderTwoCond`, `orderTwoMarg`, `orderTwoSeq`,
  `isProbDist_orderTwoCond`, `isProbDist_orderTwoMarg`, `isStationaryContext_orderTwo`,
  `orderTwoCond_depends_on_fst`, `orderTwoSeq_window_pos`, `witness_orderTwo_entropy_sub`.
- **Two-model symmetric and mismatched-feature witnesses**: `symmFwdModel`, `symmBwdModel`,
  `isProbDist_symmFwdModel`, `isProbDist_symmBwdModel`, `symmFwdModel_ne_asymTwoCond`,
  `symmModels_symm_flux`, `witness_twoModel_symm_sub`, `mismatchFwd`, `mismatchBwd`, `mismatchSeq`,
  `isProbDist_mismatchFwd`, `isProbDist_mismatchBwd`, `witness_twoModel_mismatch_zero_diff`.
- **Non-stationary sharpness counterexamples**: `nonstatMarg`, `isProbDist_nonstatMarg`,
  `normRevCond`, `isProbDist_normRevCond`, `witness_nonstationary_sharpness`.

## Source correspondence

Corresponds to the main theorem, boundary discrepancy remark, two-model symmetry equation, and
feature-mismatch discussion in Section 1 of `diren.tex`
(`arXiv:2404.02167v1`, lines 73–136).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace InformationTheory.SequenceEntropy

/-! ### Private finite-tuple evaluation helpers -/

private lemma finOne_fun_eq_const {X : Type*} (u : Fin 1 → X) :
    u = fun _ ↦ u 0 :=
  funext fun i ↦ by rw [Fin.eq_zero i]

private lemma finTwo_fun_eq {X : Type*} (u : Fin 2 → X) :
    u = ![u 0, u 1] := by
  ext i
  fin_cases i <;> rfl

private lemma forall_finOne_finTwo {P : (Fin 1 → Fin 2) → Prop}
    (h0 : P (fun _ ↦ 0)) (h1 : P (fun _ ↦ 1)) : ∀ u : Fin 1 → Fin 2, P u := by
  intro u
  rw [finOne_fun_eq_const u]
  generalize hx : u 0 = x
  fin_cases x
  · exact h0
  · exact h1

private lemma forall_finOne_finThree {P : (Fin 1 → Fin 3) → Prop}
    (h0 : P (fun _ ↦ 0)) (h1 : P (fun _ ↦ 1)) (h2 : P (fun _ ↦ 2)) :
    ∀ u : Fin 1 → Fin 3, P u := by
  intro u
  rw [finOne_fun_eq_const u]
  generalize hx : u 0 = x
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

private lemma forall_finTwo_finTwo {P : (Fin 2 → Fin 2) → Prop}
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1]) :
    ∀ u : Fin 2 → Fin 2, P u := by
  intro u
  rw [finTwo_fun_eq u]
  generalize hx0 : u 0 = x0
  generalize hx1 : u 1 = x1
  fin_cases x0 <;> fin_cases x1
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma sum_finOne_finTwo (f : (Fin 1 → Fin 2) → ℝ) :
    ∑ u : Fin 1 → Fin 2, f u = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm f, Fin.sum_univ_two]
  rfl

private lemma sum_finOne_finThree (f : (Fin 1 → Fin 3) → ℝ) :
    ∑ u : Fin 1 → Fin 3, f u = f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm f, Fin.sum_univ_three]
  rfl

private lemma sum_finTwo_finTwo (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ u : Fin 2 → Fin 2, f u = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun u ↦ (u 0, u 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun u ↦ (finTwo_fun_eq u).symm }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  dsimp [e]
  ring

private lemma init_finTwo_vec {X : Type*} (a b : X) :
    Fin.init ![a, b] = fun _ ↦ a := by
  ext i
  rw [Fin.eq_zero i]
  rfl

private lemma init_finThree_vec {X : Type*} (a b c : X) :
    Fin.init ![a, b, c] = ![a, b] := by
  ext i
  fin_cases i <;> rfl

private lemma cons_finOne_const {X : Type*} (s₀ a : X) :
    Fin.cons s₀ (fun _ : Fin 1 ↦ a) = ![s₀, a] := by
  ext i
  fin_cases i <;> rfl

private lemma cons_finTwo_vec {X : Type*} (s₀ a b : X) :
    Fin.cons s₀ ![a, b] = ![s₀, a, b] := by
  ext i
  fin_cases i <;> rfl

private lemma revSeq_finOne_const {X : Type*} (a : X) :
    revSeq (fun _ : Fin 1 ↦ a) = fun _ ↦ a := by
  ext i
  simp [revSeq_apply]

private lemma revSeq_finTwo_vec {X : Type*} (a b : X) :
    revSeq ![a, b] = ![b, a] := by
  ext i
  fin_cases i <;> simp [revSeq_apply]

private lemma revSeq_snoc_finOne {X : Type*} (a b : X) :
    revSeq (Fin.snoc (fun _ : Fin 1 ↦ a) b) = ![b, a] := by
  rw [revSeq_snoc, revSeq_finOne_const]
  ext i
  fin_cases i <;> rfl

private lemma seqWindow_finOne_eq {N : ℕ} {X : Type*} (S : Fin N → X)
    (t : Fin (N + 1 - 1)) :
    seqWindow S 1 t = fun _ ↦ S ⟨t.val, by omega⟩ := by
  ext i
  simp [seqWindow_apply]

private lemma seqCondEntropy_finFour_finOne {X : Type*}
    (M : (Fin 1 → X) → (X → ℝ)) (S : Fin 4 → X) :
    seqCondEntropy M S =
      -(Real.log (M (fun _ ↦ S 0) (S 1)) +
        Real.log (M (fun _ ↦ S 1) (S 2)) +
        Real.log (M (fun _ ↦ S 2) (S 3))) := by
  rw [seqCondEntropy_def, Fin.sum_univ_three]
  simp_rw [init_seqWindow_succ, seqWindow_finOne_eq, seqWindow_apply]
  rfl

private lemma seqCondEntropy_finFive_finOne {X : Type*}
    (M : (Fin 1 → X) → (X → ℝ)) (S : Fin 5 → X) :
    seqCondEntropy M S =
      -(Real.log (M (fun _ ↦ S 0) (S 1)) +
        Real.log (M (fun _ ↦ S 1) (S 2)) +
        Real.log (M (fun _ ↦ S 2) (S 3)) +
        Real.log (M (fun _ ↦ S 3) (S 4))) := by
  rw [seqCondEntropy_def, Fin.sum_univ_four]
  simp_rw [init_seqWindow_succ, seqWindow_finOne_eq, seqWindow_apply]
  rfl

/-! ### 1. Asymmetric 2-state stationary chain (`X = Fin 2`, `n = 1`) -/

/-- Asymmetric 1-context conditional transition kernel on `Fin 2`: from context `0`, transitions to
`(0, 1)` with probabilities `(1 / 3, 2 / 3)`; from context `1`, transitions uniformly
`(1 / 2, 1 / 2)`. -/
noncomputable def asymTwoCond (u : Fin 1 → Fin 2) (s : Fin 2) : ℝ :=
  if u 0 = 0 then (if s = 0 then 1 / 3 else 2 / 3) else (1 / 2 : ℝ)

/-- Definitional unfolding of `asymTwoCond`. -/
lemma asymTwoCond_def (u : Fin 1 → Fin 2) (s : Fin 2) :
    asymTwoCond u s =
      if u 0 = 0 then (if s = 0 then 1 / 3 else 2 / 3) else (1 / 2 : ℝ) := rfl

/-- Pointwise evaluation of `asymTwoCond`. -/
@[simp, grind =]
lemma asymTwoCond_apply (u : Fin 1 → Fin 2) (s : Fin 2) :
    asymTwoCond u s =
      if u 0 = 0 then (if s = 0 then 1 / 3 else 2 / 3) else (1 / 2 : ℝ) := rfl

/-- Unique stationary 1-tuple marginal distribution `(3 / 7, 4 / 7)` for `asymTwoCond`. -/
noncomputable def asymTwoMarg (u : Fin 1 → Fin 2) : ℝ :=
  if u 0 = 0 then 3 / 7 else 4 / 7

/-- Definitional unfolding of `asymTwoMarg`. -/
lemma asymTwoMarg_def (u : Fin 1 → Fin 2) :
    asymTwoMarg u = if u 0 = 0 then 3 / 7 else 4 / 7 := rfl

/-- Pointwise evaluation of `asymTwoMarg`. -/
@[simp, grind =]
lemma asymTwoMarg_apply (u : Fin 1 → Fin 2) :
    asymTwoMarg u = if u 0 = 0 then 3 / 7 else 4 / 7 := rfl

/-- Sample length-4 binary sequence `![0, 0, 1, 1]` with distinct initial and terminal symbols. -/
def asymTwoSeq : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Definitional unfolding of `asymTwoSeq`. -/
lemma asymTwoSeq_def : asymTwoSeq = ![0, 0, 1, 1] := rfl

/-- Coordinate evaluation of `asymTwoSeq`. -/
@[simp, grind =]
lemma asymTwoSeq_apply (i : Fin 4) :
    asymTwoSeq i = (![0, 0, 1, 1] : Fin 4 → Fin 2) i := rfl

/-- For every context `u`, `asymTwoCond u` is a probability distribution on `Fin 2`. -/
theorem isProbDist_asymTwoCond : ∀ u : Fin 1 → Fin 2, IsProbDist (asymTwoCond u) := by
  refine forall_finOne_finTwo ?_ ?_ <;>
  · rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num

/-- `asymTwoMarg` is a probability distribution on `Fin 1 → Fin 2`. -/
theorem isProbDist_asymTwoMarg : IsProbDist asymTwoMarg := by
  rw [isProbDist_iff, sum_finOne_finTwo]
  refine ⟨forall_finOne_finTwo (by norm_num) (by norm_num), by norm_num⟩

/-- `asymTwoMarg` is stationary with respect to `asymTwoCond`. -/
theorem isStationaryContext_asymTwo : IsStationaryContext asymTwoCond asymTwoMarg := by
  rw [isStationaryContext_iff]
  refine forall_finOne_finTwo ?_ ?_ <;>
  · rw [Fin.sum_univ_two, cons_finOne_const, cons_finOne_const, jointDist_apply, jointDist_apply,
      init_finTwo_vec, init_finTwo_vec]
    norm_num

/-- Every 2-window of `asymTwoSeq` has strictly positive joint probability under
`(asymTwoCond, asymTwoMarg)`. -/
theorem asymTwoSeq_window_pos :
    ∀ t : Fin (4 + 1 - (1 + 1)),
      0 < jointDist asymTwoCond asymTwoMarg (seqWindow asymTwoSeq (1 + 1) t) := by
  intro t
  fin_cases t
  · have hw : seqWindow asymTwoSeq (1 + 1) ⟨0, by omega⟩ = ![0, 0] := by
      ext i; fin_cases i <;> simp [seqWindow_apply]
    rw [hw, jointDist_apply, init_finTwo_vec]
    norm_num
  · have hw : seqWindow asymTwoSeq (1 + 1) ⟨1, by omega⟩ = ![0, 1] := by
      ext i; fin_cases i <;> simp [seqWindow_apply]
    rw [hw, jointDist_apply, init_finTwo_vec]
    norm_num
  · have hw : seqWindow asymTwoSeq (1 + 1) ⟨2, by omega⟩ = ![1, 1] := by
      ext i; fin_cases i <;> simp [seqWindow_apply]
    rw [hw, jointDist_apply, init_finTwo_vec]
    norm_num

private lemma firstTuple_asymTwoSeq :
    firstTuple (by omega : 1 ≤ 4) asymTwoSeq = fun _ ↦ 0 := by
  ext i
  rw [Fin.eq_zero i]
  simp [firstTuple_apply]

private lemma lastTuple_asymTwoSeq :
    lastTuple (by omega : 1 ≤ 4) asymTwoSeq = fun _ ↦ 1 := by
  ext i
  rw [Fin.eq_zero i]
  simp [lastTuple_apply]

/-- Forward minus backward conditional entropy on `asymTwoSeq` evaluates to
$\log(3 / 7) - \log(4 / 7)$. -/
theorem witness_asymTwo_entropy_sub :
    seqCondEntropy asymTwoCond asymTwoSeq -
        seqCondEntropy (revCondDist asymTwoCond asymTwoMarg) (revSeq asymTwoSeq) =
      Real.log (3 / 7) - Real.log (4 / 7) := by
  have hsub := seqCondEntropy_sub_revSeq (by omega : 1 + 1 ≤ 4) asymTwoCond
    isProbDist_asymTwoCond asymTwoMarg isProbDist_asymTwoMarg
    isStationaryContext_asymTwo asymTwoSeq asymTwoSeq_window_pos
  rw [firstTuple_asymTwoSeq, lastTuple_asymTwoSeq] at hsub
  simpa using hsub

/-- Non-coincidence witness: forward conditional entropy of `asymTwoSeq` differs strictly from the
backward conditional entropy of `revSeq asymTwoSeq`. -/
theorem witness_asymTwo_entropy_ne :
    seqCondEntropy asymTwoCond asymTwoSeq ≠
      seqCondEntropy (revCondDist asymTwoCond asymTwoMarg) (revSeq asymTwoSeq) := by
  rw [← sub_ne_zero, witness_asymTwo_entropy_sub, sub_ne_zero]
  exact (Real.log_lt_log (by norm_num) (by norm_num : (3 / 7 : ℝ) < 4 / 7)).ne

/-- Process boundary bound instantiated on `(asymTwoCond, asymTwoMarg, asymTwoSeq)`. -/
theorem witness_asymTwo_bound :
    seqCondEntropy asymTwoCond asymTwoSeq -
        seqCondEntropy (revCondDist asymTwoCond asymTwoMarg) (revSeq asymTwoSeq) ≤
      processEntropyBound asymTwoMarg :=
  seqCondEntropy_sub_revSeq_le (by omega : 1 + 1 ≤ 4) asymTwoCond
    isProbDist_asymTwoCond asymTwoMarg isProbDist_asymTwoMarg
    isStationaryContext_asymTwo asymTwoSeq asymTwoSeq_window_pos

/-! ### 2. Non-reversible 3-state cyclic Markov chain (`X = Fin 3`, `n = 1`) -/

/-- Non-reversible 3-state cyclic conditional kernel on `Fin 3` with probabilities
`(1 / 6, 1 / 2, 1 / 3)` at `(u 0, u 0 + 1, u 0 + 2)`. -/
noncomputable def cycleThreeCond (u : Fin 1 → Fin 3) (s : Fin 3) : ℝ :=
  if s = u 0 then 1 / 6 else if s = u 0 + 1 then 1 / 2 else 1 / 3

/-- Definitional unfolding of `cycleThreeCond`. -/
lemma cycleThreeCond_def (u : Fin 1 → Fin 3) (s : Fin 3) :
    cycleThreeCond u s =
      if s = u 0 then 1 / 6 else if s = u 0 + 1 then 1 / 2 else 1 / 3 := rfl

/-- Pointwise evaluation of `cycleThreeCond`. -/
@[simp, grind =]
lemma cycleThreeCond_apply (u : Fin 1 → Fin 3) (s : Fin 3) :
    cycleThreeCond u s =
      if s = u 0 then 1 / 6 else if s = u 0 + 1 then 1 / 2 else 1 / 3 := rfl

/-- Uniform stationary 1-tuple marginal distribution `1 / 3` on `Fin 1 → Fin 3`. -/
noncomputable def cycleThreeMarg (_ : Fin 1 → Fin 3) : ℝ := 1 / 3

/-- Definitional unfolding of `cycleThreeMarg`. -/
lemma cycleThreeMarg_def (u : Fin 1 → Fin 3) :
    cycleThreeMarg u = 1 / 3 := rfl

/-- Pointwise evaluation of `cycleThreeMarg`. -/
@[simp, grind =]
lemma cycleThreeMarg_apply (u : Fin 1 → Fin 3) :
    cycleThreeMarg u = 1 / 3 := rfl

/-- Sample length-5 sequence `![0, 1, 2, 0, 2]` over `Fin 3`. -/
def cycleThreeSeq : Fin 5 → Fin 3 := ![0, 1, 2, 0, 2]

/-- Definitional unfolding of `cycleThreeSeq`. -/
lemma cycleThreeSeq_def : cycleThreeSeq = ![0, 1, 2, 0, 2] := rfl

/-- Coordinate evaluation of `cycleThreeSeq`. -/
@[simp, grind =]
lemma cycleThreeSeq_apply (i : Fin 5) :
    cycleThreeSeq i = (![0, 1, 2, 0, 2] : Fin 5 → Fin 3) i := rfl

/-- For every context `u`, `cycleThreeCond u` is a probability distribution on `Fin 3`. -/
theorem isProbDist_cycleThreeCond : ∀ u : Fin 1 → Fin 3, IsProbDist (cycleThreeCond u) := by
  refine forall_finOne_finThree ?_ ?_ ?_ <;>
  · rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num

/-- `cycleThreeMarg` is a probability distribution on `Fin 1 → Fin 3`. -/
theorem isProbDist_cycleThreeMarg : IsProbDist cycleThreeMarg := by
  rw [isProbDist_iff, sum_finOne_finThree]
  exact ⟨fun _ ↦ by norm_num, by norm_num⟩

/-- Uniform marginal `cycleThreeMarg` is stationary for `cycleThreeCond`. -/
theorem isStationaryContext_cycleThree : IsStationaryContext cycleThreeCond cycleThreeMarg := by
  rw [isStationaryContext_iff]
  refine forall_finOne_finThree ?_ ?_ ?_ <;>
  · rw [Fin.sum_univ_three, cons_finOne_const, cons_finOne_const, cons_finOne_const,
      jointDist_apply, jointDist_apply, jointDist_apply,
      init_finTwo_vec, init_finTwo_vec, init_finTwo_vec]
    norm_num

/-- Non-reversibility witness: `revCondDist cycleThreeCond cycleThreeMarg` differs from
`cycleThreeCond` (giving `1 / 3` rather than `1 / 2` on transition `0 ↦ 1`). -/
theorem revCondDist_cycleThree_ne :
    revCondDist cycleThreeCond cycleThreeMarg ≠ cycleThreeCond := by
  intro heq
  have h01 := congrArg (fun M : (Fin 1 → Fin 3) → (Fin 3 → ℝ) ↦ M (fun _ ↦ 0) 1) heq
  have hpos : 0 < cycleThreeMarg (revSeq (fun _ : Fin 1 ↦ (0 : Fin 3))) := by norm_num
  rw [revCondDist_of_pos hpos 1, revSeq_snoc_finOne, jointDist_apply, init_finTwo_vec] at h01
  norm_num at h01

/-- Every 2-window of `cycleThreeSeq` has strictly positive joint probability under
`(cycleThreeCond, cycleThreeMarg)`. -/
theorem cycleThreeSeq_window_pos :
    ∀ t : Fin (5 + 1 - (1 + 1)),
      0 < jointDist cycleThreeCond cycleThreeMarg (seqWindow cycleThreeSeq (1 + 1) t) := by
  intro t
  rw [jointDist_apply, cycleThreeMarg_apply]
  refine mul_pos (by norm_num) ?_
  dsimp only [cycleThreeCond]
  split_ifs <;> norm_num

/-- Exact entropy equality despite non-reversibility: for `cycleThreeSeq`, the forward conditional
entropy under `cycleThreeCond` equals the backward conditional entropy under
`revCondDist cycleThreeCond cycleThreeMarg`. -/
theorem witness_cycleThree_nonreversible_eq :
    seqCondEntropy cycleThreeCond cycleThreeSeq =
      seqCondEntropy (revCondDist cycleThreeCond cycleThreeMarg) (revSeq cycleThreeSeq) := by
  have hsub := seqCondEntropy_sub_revSeq (by omega : 1 + 1 ≤ 5) cycleThreeCond
    isProbDist_cycleThreeCond cycleThreeMarg isProbDist_cycleThreeMarg
    isStationaryContext_cycleThree cycleThreeSeq cycleThreeSeq_window_pos
  rw [cycleThreeMarg_apply, cycleThreeMarg_apply, sub_self] at hsub
  exact sub_eq_zero.mp hsub

/-! ### 3. Higher-order context length `n = 2` stationary process (`X = Fin 2`, `n = 2`, `N = 5`) -/

/-- Second-order ($n = 2$) conditional kernel on `Fin 2`:
- from `![0, 0]` or `![1, 0]`, transitions to `(0, 1)` with probabilities `(1 / 3, 2 / 3)`;
- from `![0, 1]`, transitions to `(0, 1)` with probabilities `(1 / 4, 3 / 4)`;
- from `![1, 1]`, transitions to `(0, 1)` with probabilities `(3 / 4, 1 / 4)`. -/
noncomputable def orderTwoCond (u : Fin 2 → Fin 2) (s : Fin 2) : ℝ :=
  if u 1 = 0 then (if s = 0 then 1 / 3 else 2 / 3)
  else if u 0 = 0 then (if s = 0 then 1 / 4 else 3 / 4)
  else (if s = 0 then 3 / 4 else 1 / 4)

/-- Definitional unfolding of `orderTwoCond`. -/
lemma orderTwoCond_def (u : Fin 2 → Fin 2) (s : Fin 2) :
    orderTwoCond u s =
      if u 1 = 0 then (if s = 0 then 1 / 3 else 2 / 3)
      else if u 0 = 0 then (if s = 0 then 1 / 4 else 3 / 4)
      else (if s = 0 then 3 / 4 else 1 / 4) := rfl

/-- Pointwise evaluation of `orderTwoCond`. -/
@[simp, grind =]
lemma orderTwoCond_apply (u : Fin 2 → Fin 2) (s : Fin 2) :
    orderTwoCond u s =
      if u 1 = 0 then (if s = 0 then 1 / 3 else 2 / 3)
      else if u 0 = 0 then (if s = 0 then 1 / 4 else 3 / 4)
      else (if s = 0 then 3 / 4 else 1 / 4) := rfl

/-- Stationary 2-tuple context marginal `(1 / 7, 2 / 7, 2 / 7, 2 / 7)` on `![0, 0], ![0, 1],
![1, 0], ![1, 1]` for `orderTwoCond`. -/
noncomputable def orderTwoMarg (u : Fin 2 → Fin 2) : ℝ :=
  if u 0 = 0 ∧ u 1 = 0 then 1 / 7 else 2 / 7

/-- Definitional unfolding of `orderTwoMarg`. -/
lemma orderTwoMarg_def (u : Fin 2 → Fin 2) :
    orderTwoMarg u = if u 0 = 0 ∧ u 1 = 0 then 1 / 7 else 2 / 7 := rfl

/-- Pointwise evaluation of `orderTwoMarg`. -/
@[simp, grind =]
lemma orderTwoMarg_apply (u : Fin 2 → Fin 2) :
    orderTwoMarg u = if u 0 = 0 ∧ u 1 = 0 then 1 / 7 else 2 / 7 := rfl

/-- Length-5 binary sequence `![0, 0, 1, 1, 0]` with initial 2-tuple `![0, 0]` and terminal
2-tuple `![1, 0]`. -/
def orderTwoSeq : Fin 5 → Fin 2 := ![0, 0, 1, 1, 0]

/-- Definitional unfolding of `orderTwoSeq`. -/
lemma orderTwoSeq_def : orderTwoSeq = ![0, 0, 1, 1, 0] := rfl

/-- Coordinate evaluation of `orderTwoSeq`. -/
@[simp, grind =]
lemma orderTwoSeq_apply (i : Fin 5) :
    orderTwoSeq i = (![0, 0, 1, 1, 0] : Fin 5 → Fin 2) i := rfl

/-- For every 2-context `u`, `orderTwoCond u` is a probability distribution on `Fin 2`. -/
theorem isProbDist_orderTwoCond : ∀ u : Fin 2 → Fin 2, IsProbDist (orderTwoCond u) := by
  refine forall_finTwo_finTwo ?_ ?_ ?_ ?_ <;>
  · rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num

/-- `orderTwoMarg` is a probability distribution on `Fin 2 → Fin 2`. -/
theorem isProbDist_orderTwoMarg : IsProbDist orderTwoMarg := by
  rw [isProbDist_iff, sum_finTwo_finTwo]
  refine ⟨forall_finTwo_finTwo (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by norm_num⟩

/-- `orderTwoMarg` is stationary with respect to the 2-context kernel `orderTwoCond`. -/
theorem isStationaryContext_orderTwo : IsStationaryContext orderTwoCond orderTwoMarg := by
  rw [isStationaryContext_iff]
  refine forall_finTwo_finTwo ?_ ?_ ?_ ?_ <;>
  · rw [Fin.sum_univ_two, cons_finTwo_vec, cons_finTwo_vec, jointDist_apply, jointDist_apply,
      init_finThree_vec, init_finThree_vec]
    norm_num

/-- Genuine order-2 context dependence: `orderTwoCond` distinguishes `![0, 1]` from `![1, 1]`. -/
theorem orderTwoCond_depends_on_fst :
    orderTwoCond ![0, 1] 0 ≠ orderTwoCond ![1, 1] 0 := by
  norm_num

/-- Every 3-window of `orderTwoSeq` has strictly positive joint probability under
`(orderTwoCond, orderTwoMarg)`. -/
theorem orderTwoSeq_window_pos :
    ∀ t : Fin (5 + 1 - (2 + 1)),
      0 < jointDist orderTwoCond orderTwoMarg (seqWindow orderTwoSeq (2 + 1) t) := by
  intro t
  rw [jointDist_apply]
  refine mul_pos ?_ ?_
  · dsimp only [orderTwoMarg]
    split_ifs <;> norm_num
  · dsimp only [orderTwoCond]
    split_ifs <;> norm_num

private lemma firstTuple_orderTwoSeq :
    firstTuple (by omega : 2 ≤ 5) orderTwoSeq = ![0, 0] := by
  ext i
  fin_cases i <;> simp [firstTuple_apply]

private lemma lastTuple_orderTwoSeq :
    lastTuple (by omega : 2 ≤ 5) orderTwoSeq = ![1, 0] := by
  ext i
  fin_cases i <;> simp [lastTuple_apply]

/-- Second-order ($n = 2$) instantiation of `seqCondEntropy_sub_revSeq` on `orderTwoSeq`,
yielding boundary discrepancy $\log(1 / 7) - \log(2 / 7)$. -/
theorem witness_orderTwo_entropy_sub :
    seqCondEntropy orderTwoCond orderTwoSeq -
        seqCondEntropy (revCondDist orderTwoCond orderTwoMarg) (revSeq orderTwoSeq) =
      Real.log (1 / 7) - Real.log (2 / 7) := by
  have hsub := seqCondEntropy_sub_revSeq (by omega : 2 + 1 ≤ 5) orderTwoCond
    isProbDist_orderTwoCond orderTwoMarg isProbDist_orderTwoMarg
    isStationaryContext_orderTwo orderTwoSeq orderTwoSeq_window_pos
  rw [firstTuple_orderTwoSeq, lastTuple_orderTwoSeq] at hsub
  simpa using hsub

/-! ### 4. Two-model cross-entropy and mismatched-feature witnesses (`diren.tex` lines 120–136) -/

/-- Forward model `symmFwdModel` on `Fin 2` (distinct from `asymTwoCond`) paired with
`symmBwdModel` and `asymTwoMarg`. -/
noncomputable def symmFwdModel (u : Fin 1 → Fin 2) (s : Fin 2) : ℝ :=
  if u 0 = 0 then (if s = 0 then 2 / 3 else 1 / 3)
  else (if s = 0 then 1 / 4 else 3 / 4)

/-- Definitional unfolding of `symmFwdModel`. -/
lemma symmFwdModel_def (u : Fin 1 → Fin 2) (s : Fin 2) :
    symmFwdModel u s =
      if u 0 = 0 then (if s = 0 then 2 / 3 else 1 / 3)
      else (if s = 0 then 1 / 4 else 3 / 4) := rfl

/-- Pointwise evaluation of `symmFwdModel`. -/
@[simp, grind =]
lemma symmFwdModel_apply (u : Fin 1 → Fin 2) (s : Fin 2) :
    symmFwdModel u s =
      if u 0 = 0 then (if s = 0 then 2 / 3 else 1 / 3)
      else (if s = 0 then 1 / 4 else 3 / 4) := rfl

/-- Backward model `symmBwdModel` on `Fin 2` satisfying context-weighted flux symmetry with
`symmFwdModel` and `asymTwoMarg`. -/
noncomputable def symmBwdModel (u : Fin 1 → Fin 2) (s : Fin 2) : ℝ :=
  if u 0 = 0 then (if s = 0 then 2 / 3 else 1 / 3)
  else (if s = 0 then 1 / 4 else 3 / 4)

/-- Definitional unfolding of `symmBwdModel`. -/
lemma symmBwdModel_def (u : Fin 1 → Fin 2) (s : Fin 2) :
    symmBwdModel u s =
      if u 0 = 0 then (if s = 0 then 2 / 3 else 1 / 3)
      else (if s = 0 then 1 / 4 else 3 / 4) := rfl

/-- Pointwise evaluation of `symmBwdModel`. -/
@[simp, grind =]
lemma symmBwdModel_apply (u : Fin 1 → Fin 2) (s : Fin 2) :
    symmBwdModel u s =
      if u 0 = 0 then (if s = 0 then 2 / 3 else 1 / 3)
      else (if s = 0 then 1 / 4 else 3 / 4) := rfl

/-- For every context `u`, `symmFwdModel u` is a probability distribution on `Fin 2`. -/
theorem isProbDist_symmFwdModel : ∀ u : Fin 1 → Fin 2, IsProbDist (symmFwdModel u) := by
  refine forall_finOne_finTwo ?_ ?_ <;>
  · rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num

/-- For every context `u`, `symmBwdModel u` is a probability distribution on `Fin 2`. -/
theorem isProbDist_symmBwdModel : ∀ u : Fin 1 → Fin 2, IsProbDist (symmBwdModel u) :=
  isProbDist_symmFwdModel

/-- `symmFwdModel` is genuinely distinct from `asymTwoCond`. -/
theorem symmFwdModel_ne_asymTwoCond : symmFwdModel ≠ asymTwoCond := by
  intro heq
  have h00 := congrArg (fun M : (Fin 1 → Fin 2) → (Fin 2 → ℝ) ↦ M (fun _ ↦ 0) 0) heq
  norm_num at h00

/-- Context-weighted symmetry relation linking `(symmFwdModel, symmBwdModel)` with `asymTwoMarg` on
all 2-tuples `w`. -/
theorem symmModels_symm_flux :
    ∀ w : Fin (1 + 1) → Fin 2,
      symmFwdModel (Fin.init w) (w (Fin.last 1)) * asymTwoMarg (Fin.init w) =
        symmBwdModel (Fin.init (revSeq w)) (revSeq w (Fin.last 1)) *
          revMarginal asymTwoMarg (Fin.init (revSeq w)) := by
  refine forall_finTwo_finTwo ?_ ?_ ?_ ?_ <;>
  · simp_rw [revSeq_finTwo_vec, init_finTwo_vec, revMarginal_apply, revSeq_finOne_const]
    norm_num

/-- Two-model symmetric cross-entropy instantiation on `(symmFwdModel, symmBwdModel, asymTwoMarg)`
and `asymTwoSeq`, yielding $\log(3 / 7) - \log(4 / 7)$. -/
theorem witness_twoModel_symm_sub :
    seqCondEntropy symmFwdModel asymTwoSeq -
        seqCondEntropy symmBwdModel (revSeq asymTwoSeq) =
      Real.log (3 / 7) - Real.log (4 / 7) := by
  have hpos : ∀ t : Fin (4 + 1 - (1 + 1)),
      0 < symmFwdModel (Fin.init (seqWindow asymTwoSeq (1 + 1) t))
          (seqWindow asymTwoSeq (1 + 1) t (Fin.last 1)) ∧
        0 < asymTwoMarg (Fin.init (seqWindow asymTwoSeq (1 + 1) t)) := by
    intro t
    refine ⟨?_, ?_⟩
    · dsimp only [symmFwdModel]
      split_ifs <;> norm_num
    · dsimp only [asymTwoMarg]
      split_ifs <;> norm_num
  have hsub := seqCondEntropy_twoModel_sub_revSeq_of_symm (by omega : 1 + 1 ≤ 4)
    symmFwdModel symmBwdModel asymTwoMarg symmModels_symm_flux
    (fun u s ↦ (isProbDist_symmBwdModel u).nonneg s) isProbDist_asymTwoMarg.nonneg
    asymTwoSeq hpos
  rw [firstTuple_asymTwoSeq, lastTuple_asymTwoSeq] at hsub
  simpa using hsub

/-- Forward model `mismatchFwd` on `Fin 2` with transition probabilities
`(1 / 5, 4 / 5)` from `0` and `(3 / 5, 2 / 5)` from `1`. -/
noncomputable def mismatchFwd (u : Fin 1 → Fin 2) (s : Fin 2) : ℝ :=
  if u 0 = 0 then (if s = 0 then 1 / 5 else 4 / 5)
  else (if s = 0 then 3 / 5 else 2 / 5)

/-- Definitional unfolding of `mismatchFwd`. -/
lemma mismatchFwd_def (u : Fin 1 → Fin 2) (s : Fin 2) :
    mismatchFwd u s =
      if u 0 = 0 then (if s = 0 then 1 / 5 else 4 / 5)
      else (if s = 0 then 3 / 5 else 2 / 5) := rfl

/-- Pointwise evaluation of `mismatchFwd`. -/
@[simp, grind =]
lemma mismatchFwd_apply (u : Fin 1 → Fin 2) (s : Fin 2) :
    mismatchFwd u s =
      if u 0 = 0 then (if s = 0 then 1 / 5 else 4 / 5)
      else (if s = 0 then 3 / 5 else 2 / 5) := rfl

/-- Backward model `mismatchBwd` on `Fin 2` with transition probabilities
`(2 / 5, 3 / 5)` from `0` and `(4 / 5, 1 / 5)` from `1`. -/
noncomputable def mismatchBwd (u : Fin 1 → Fin 2) (s : Fin 2) : ℝ :=
  if u 0 = 0 then (if s = 0 then 2 / 5 else 3 / 5)
  else (if s = 0 then 4 / 5 else 1 / 5)

/-- Definitional unfolding of `mismatchBwd`. -/
lemma mismatchBwd_def (u : Fin 1 → Fin 2) (s : Fin 2) :
    mismatchBwd u s =
      if u 0 = 0 then (if s = 0 then 2 / 5 else 3 / 5)
      else (if s = 0 then 4 / 5 else 1 / 5) := rfl

/-- Pointwise evaluation of `mismatchBwd`. -/
@[simp, grind =]
lemma mismatchBwd_apply (u : Fin 1 → Fin 2) (s : Fin 2) :
    mismatchBwd u s =
      if u 0 = 0 then (if s = 0 then 2 / 5 else 3 / 5)
      else (if s = 0 then 4 / 5 else 1 / 5) := rfl

/-- Length-5 binary sequence `![0, 0, 1, 1, 0]` visiting all four 2-tuples once each. -/
def mismatchSeq : Fin 5 → Fin 2 := ![0, 0, 1, 1, 0]

/-- Definitional unfolding of `mismatchSeq`. -/
lemma mismatchSeq_def : mismatchSeq = ![0, 0, 1, 1, 0] := rfl

/-- Coordinate evaluation of `mismatchSeq`. -/
@[simp, grind =]
lemma mismatchSeq_apply (i : Fin 5) :
    mismatchSeq i = (![0, 0, 1, 1, 0] : Fin 5 → Fin 2) i := rfl

/-- For every context `u`, `mismatchFwd u` is a probability distribution on `Fin 2`. -/
theorem isProbDist_mismatchFwd : ∀ u : Fin 1 → Fin 2, IsProbDist (mismatchFwd u) := by
  refine forall_finOne_finTwo ?_ ?_ <;>
  · rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num

/-- For every context `u`, `mismatchBwd u` is a probability distribution on `Fin 2`. -/
theorem isProbDist_mismatchBwd : ∀ u : Fin 1 → Fin 2, IsProbDist (mismatchBwd u) := by
  refine forall_finOne_finTwo ?_ ?_ <;>
  · rw [isProbDist_iff, Fin.sum_univ_two]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num

/-- Feature-mismatch zero-discrepancy witness: `(mismatchFwd, mismatchBwd)` achieves zero average
cross-entropy discrepancy $\Delta H = 0$ on `mismatchSeq` even though the tuple-level symmetry
relation with `asymTwoMarg` fails. -/
theorem witness_twoModel_mismatch_zero_diff :
    avgSeqCondEntropy mismatchFwd mismatchSeq -
        avgSeqCondEntropy mismatchBwd (revSeq mismatchSeq) = 0 ∧
      ¬ (∀ w : Fin (1 + 1) → Fin 2,
        mismatchFwd (Fin.init w) (w (Fin.last 1)) * asymTwoMarg (Fin.init w) =
          mismatchBwd (Fin.init (revSeq w)) (revSeq w (Fin.last 1)) *
            revMarginal asymTwoMarg (Fin.init (revSeq w))) := by
  refine ⟨?_, ?_⟩
  · have hfwd : seqCondEntropy mismatchFwd mismatchSeq =
        -(Real.log (1 / 5) + Real.log (4 / 5) + Real.log (2 / 5) + Real.log (3 / 5)) := by
      rw [seqCondEntropy_finFive_finOne]
      simp
    have hbwd : seqCondEntropy mismatchBwd (revSeq mismatchSeq) =
        -(Real.log (3 / 5) + Real.log (1 / 5) + Real.log (4 / 5) + Real.log (2 / 5)) := by
      rw [seqCondEntropy_finFive_finOne]
      simp [revSeq_apply]
    have hseq : seqCondEntropy mismatchFwd mismatchSeq =
        seqCondEntropy mismatchBwd (revSeq mismatchSeq) := by
      rw [hfwd, hbwd]
      ring
    rw [avgSeqCondEntropy_def, avgSeqCondEntropy_def, hseq, sub_self]
  · intro hsym
    have h00 := hsym ![0, 0]
    rw [init_finTwo_vec, revSeq_finTwo_vec, init_finTwo_vec, revMarginal_apply,
      revSeq_finOne_const] at h00
    norm_num at h00

/-! ### 5. Sharpness counterexamples for non-stationary marginals -/

/-- Non-stationary 1-tuple marginal distribution `(1 / 4, 3 / 4)` on `Fin 1 → Fin 2`. -/
noncomputable def nonstatMarg (u : Fin 1 → Fin 2) : ℝ :=
  if u 0 = 0 then 1 / 4 else 3 / 4

/-- Definitional unfolding of `nonstatMarg`. -/
lemma nonstatMarg_def (u : Fin 1 → Fin 2) :
    nonstatMarg u = if u 0 = 0 then 1 / 4 else 3 / 4 := rfl

/-- Pointwise evaluation of `nonstatMarg`. -/
@[simp, grind =]
lemma nonstatMarg_apply (u : Fin 1 → Fin 2) :
    nonstatMarg u = if u 0 = 0 then 1 / 4 else 3 / 4 := rfl

/-- `nonstatMarg` is a probability distribution on `Fin 1 → Fin 2`. -/
theorem isProbDist_nonstatMarg : IsProbDist nonstatMarg := by
  rw [isProbDist_iff, sum_finOne_finTwo]
  refine ⟨forall_finOne_finTwo (by norm_num) (by norm_num), by norm_num⟩

/-- Row-normalized reverse conditional distribution obtained by normalizing
`revCondDist pCond pMarg u` over `s : X`. -/
noncomputable def normRevCond {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ)
    (u : Fin n → X) (s : X) : ℝ :=
  revCondDist pCond pMarg u s / ∑ s' : X, revCondDist pCond pMarg u s'

/-- Definitional unfolding of `normRevCond`. -/
lemma normRevCond_def {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ)
    (u : Fin n → X) (s : X) :
    normRevCond pCond pMarg u s =
      revCondDist pCond pMarg u s / ∑ s' : X, revCondDist pCond pMarg u s' := rfl

/-- Pointwise evaluation of `normRevCond`. -/
@[simp, grind =]
lemma normRevCond_apply {n : ℕ} {X : Type*} [Fintype X]
    (pCond : (Fin n → X) → (X → ℝ)) (pMarg : (Fin n → X) → ℝ)
    (u : Fin n → X) (s : X) :
    normRevCond pCond pMarg u s =
      revCondDist pCond pMarg u s / ∑ s' : X, revCondDist pCond pMarg u s' := rfl

private lemma revCondDist_asymTwo_nonstat_zero :
    revCondDist asymTwoCond nonstatMarg (fun _ ↦ 0) = ![1 / 3, 3 / 2] := by
  have hpos : 0 < nonstatMarg (revSeq (fun _ : Fin 1 ↦ (0 : Fin 2))) := by norm_num
  ext s
  rw [revCondDist_of_pos hpos s]
  fin_cases s
  · have hsnoc : revSeq (Fin.snoc (fun _ : Fin 1 ↦ (0 : Fin 2)) 0) = ![0, 0] :=
      revSeq_snoc_finOne 0 0
    change jointDist asymTwoCond nonstatMarg (revSeq (Fin.snoc (fun _ : Fin 1 ↦ 0) 0)) /
      nonstatMarg (revSeq fun _ : Fin 1 ↦ 0) = 1 / 3
    rw [hsnoc, jointDist_apply, init_finTwo_vec]
    norm_num
  · have hsnoc : revSeq (Fin.snoc (fun _ : Fin 1 ↦ (0 : Fin 2)) 1) = ![1, 0] :=
      revSeq_snoc_finOne 0 1
    change jointDist asymTwoCond nonstatMarg (revSeq (Fin.snoc (fun _ : Fin 1 ↦ 0) 1)) /
      nonstatMarg (revSeq fun _ : Fin 1 ↦ 0) = 3 / 2
    rw [hsnoc, jointDist_apply, init_finTwo_vec]
    norm_num

private lemma revCondDist_asymTwo_nonstat_one :
    revCondDist asymTwoCond nonstatMarg (fun _ ↦ 1) = ![2 / 9, 1 / 2] := by
  have hpos : 0 < nonstatMarg (revSeq (fun _ : Fin 1 ↦ (1 : Fin 2))) := by norm_num
  ext s
  rw [revCondDist_of_pos hpos s]
  fin_cases s
  · have hsnoc : revSeq (Fin.snoc (fun _ : Fin 1 ↦ (1 : Fin 2)) 0) = ![0, 1] :=
      revSeq_snoc_finOne 1 0
    change jointDist asymTwoCond nonstatMarg (revSeq (Fin.snoc (fun _ : Fin 1 ↦ 1) 0)) /
      nonstatMarg (revSeq fun _ : Fin 1 ↦ 1) = 2 / 9
    rw [hsnoc, jointDist_apply, init_finTwo_vec]
    norm_num
  · have hsnoc : revSeq (Fin.snoc (fun _ : Fin 1 ↦ (1 : Fin 2)) 1) = ![1, 1] :=
      revSeq_snoc_finOne 1 1
    change jointDist asymTwoCond nonstatMarg (revSeq (Fin.snoc (fun _ : Fin 1 ↦ 1) 1)) /
      nonstatMarg (revSeq fun _ : Fin 1 ↦ 1) = 1 / 2
    rw [hsnoc, jointDist_apply, init_finTwo_vec]
    norm_num

/-- For every context `u`, the row-normalized reverse kernel `normRevCond asymTwoCond nonstatMarg u`
is a genuine probability distribution on `Fin 2`. -/
theorem isProbDist_normRevCond :
    ∀ u : Fin 1 → Fin 2, IsProbDist (normRevCond asymTwoCond nonstatMarg u) := by
  refine forall_finOne_finTwo ?_ ?_
  · rw [isProbDist_iff, Fin.sum_univ_two]
    simp only [normRevCond_apply, Fin.sum_univ_two, revCondDist_asymTwo_nonstat_zero]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num
  · rw [isProbDist_iff, Fin.sum_univ_two]
    simp only [normRevCond_apply, Fin.sum_univ_two, revCondDist_asymTwo_nonstat_one]
    refine ⟨fun s ↦ ?_, by norm_num⟩
    fin_cases s <;> norm_num

/-- Sharpness counterexample for stationarity: for the non-stationary marginal `nonstatMarg`,
1. `¬ IsStationaryContext asymTwoCond nonstatMarg`,
2. the unnormalized Bayes formula `revCondDist asymTwoCond nonstatMarg (fun _ ↦ 1)` fails to be
   a probability distribution (summing to `13 / 18 ≠ 1`), and
3. normalizing it to the genuine conditional distribution `normRevCond asymTwoCond nonstatMarg`
   violates the boundary log-marginal identity on `asymTwoSeq`. -/
theorem witness_nonstationary_sharpness :
    ¬ IsStationaryContext asymTwoCond nonstatMarg ∧
      ¬ IsProbDist (revCondDist asymTwoCond nonstatMarg (fun _ ↦ 1)) ∧
      (∀ u : Fin 1 → Fin 2, IsProbDist (normRevCond asymTwoCond nonstatMarg u)) ∧
      seqCondEntropy asymTwoCond asymTwoSeq -
          seqCondEntropy (normRevCond asymTwoCond nonstatMarg) (revSeq asymTwoSeq) ≠
        Real.log (nonstatMarg (firstTuple (by omega : 1 ≤ 4) asymTwoSeq)) -
          Real.log (nonstatMarg (lastTuple (by omega : 1 ≤ 4) asymTwoSeq)) := by
  refine ⟨?_, ?_, isProbDist_normRevCond, ?_⟩
  · intro hstat
    have h0 := isStationaryContext_iff.mp hstat (fun _ ↦ 0)
    rw [Fin.sum_univ_two, cons_finOne_const, cons_finOne_const, jointDist_apply, jointDist_apply,
      init_finTwo_vec, init_finTwo_vec] at h0
    norm_num at h0
  · rw [isProbDist_iff, not_and_or]
    right
    rw [Fin.sum_univ_two, revCondDist_asymTwo_nonstat_one]
    norm_num
  · have hfwd : seqCondEntropy asymTwoCond asymTwoSeq = -Real.log (1 / 9) := by
      rw [seqCondEntropy_finFour_finOne]
      have harg : asymTwoCond (fun _ ↦ asymTwoSeq 0) (asymTwoSeq 1) = 1 / 3 ∧
          asymTwoCond (fun _ ↦ asymTwoSeq 1) (asymTwoSeq 2) = 2 / 3 ∧
          asymTwoCond (fun _ ↦ asymTwoSeq 2) (asymTwoSeq 3) = 1 / 2 := by
        refine ⟨by norm_num, by norm_num, by norm_num⟩
      rw [harg.1, harg.2.1, harg.2.2,
        ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hbwd : seqCondEntropy (normRevCond asymTwoCond nonstatMarg) (revSeq asymTwoSeq) =
        -Real.log (72 / 1859) := by
      rw [seqCondEntropy_finFour_finOne]
      have h0 : (fun _ : Fin 1 ↦ revSeq asymTwoSeq 0) = fun _ ↦ 1 := by
        ext i; simp [revSeq_apply]
      have h1 : (fun _ : Fin 1 ↦ revSeq asymTwoSeq 1) = fun _ ↦ 1 := by
        ext i; simp [revSeq_apply]
      have h2 : (fun _ : Fin 1 ↦ revSeq asymTwoSeq 2) = fun _ ↦ 0 := by
        ext i; simp [revSeq_apply]
      have s1 : revSeq asymTwoSeq 1 = 1 := by simp [revSeq_apply]
      have s2 : revSeq asymTwoSeq 2 = 0 := by simp [revSeq_apply]
      have s3 : revSeq asymTwoSeq 3 = 0 := by simp [revSeq_apply]
      rw [h0, h1, h2, s1, s2, s3]
      simp only [normRevCond_apply, Fin.sum_univ_two,
        revCondDist_asymTwo_nonstat_zero, revCondDist_asymTwo_nonstat_one]
      have hprod : ((![2 / 9, 1 / 2] : Fin 2 → ℝ) 1 /
            ((![2 / 9, 1 / 2] : Fin 2 → ℝ) 0 + (![2 / 9, 1 / 2] : Fin 2 → ℝ) 1)) *
          ((![2 / 9, 1 / 2] : Fin 2 → ℝ) 0 /
            ((![2 / 9, 1 / 2] : Fin 2 → ℝ) 0 + (![2 / 9, 1 / 2] : Fin 2 → ℝ) 1)) *
          ((![1 / 3, 3 / 2] : Fin 2 → ℝ) 0 /
            ((![1 / 3, 3 / 2] : Fin 2 → ℝ) 0 + (![1 / 3, 3 / 2] : Fin 2 → ℝ) 1)) =
          72 / 1859 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      rw [← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num), hprod]
    have hrhs : Real.log (nonstatMarg (firstTuple (by omega : 1 ≤ 4) asymTwoSeq)) -
        Real.log (nonstatMarg (lastTuple (by omega : 1 ≤ 4) asymTwoSeq)) = Real.log (1 / 3) := by
      rw [firstTuple_asymTwoSeq, lastTuple_asymTwoSeq]
      norm_num [← Real.log_div]
    rw [hfwd, hbwd, hrhs]
    have hlhs : -Real.log (1 / 9) - -Real.log (72 / 1859) = Real.log (648 / 1859) := by
      rw [neg_sub_neg, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hlhs]
    exact (Real.log_lt_log (by norm_num) (by norm_num : (1 / 3 : ℝ) < 648 / 1859)).ne'

end InformationTheory.SequenceEntropy
