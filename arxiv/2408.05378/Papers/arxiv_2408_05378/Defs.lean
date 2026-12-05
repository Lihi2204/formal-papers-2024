module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgis Kemeklis, "Fertility Numbers of
   Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps", arXiv:2408.05378 (v1),
   https://arxiv.org/abs/2408.05378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import PaperLib.Combinatorics.PermutationPattern.ConsecutiveStackSort

/-!
# Preliminaries, `CRO`, Stack Combination, and Section 2 Examples (`arXiv:2408.05378v1`, Section 2)

Formalizes the preliminary definitions, concrete examples, and Figure 1–2 execution traces from
Section 2 (`nutsandbolts.tex`) and Figure 1
(`introduction.tex`) of Jurgis Kemeklis, *Fertility Numbers of Consecutive $S_3$
Pattern-Avoiding Stack-Sorting maps* (`arXiv:2408.05378v1`).

## Main declarations

- **Permutation operations and singleton-pattern $\mathrm{SC}_\sigma$ wrappers**:
  `permRev`, `permComp`, `permInd`, `permPos1`, `scMap`, `fertility`, `IsFertilityNumber`.
- **Consecutive-relative-order pop count (`CRO`), stack combination, and pop-indexed states**:
  `stackCombination`, `croAux`, `listCroCount`, `croCount`, `stateAfterPops`, `runState`.
- **Section 2 examples and Figures 1–2**:
  `standardization_4829_example`, `rev_3412_example`, `comp_123_example`, `ind_51243_example`,
  `fig1_sc213_52413_example`, `cro_sc213_52413_example`, `fig2_combination_example`,
  `fertility_1243_perm213_example`.

## Source correspondence

Corresponds to `introduction.tex` and
`nutsandbolts.tex` in
`arXiv:2408.05378v1`:
- `nutsandbolts.tex:5-11`: `Equiv.Perm (Fin n)` / `IsOrderIsomorphic`,
  `standardization_4829_example`.
- `nutsandbolts.tex:12-17`: `permRev`, `rev_3412_example`.
- `nutsandbolts.tex:18-23`: `permComp`, `comp_123_example`.
- `nutsandbolts.tex:25-30`: `permInd`, `permPos1`, `ind_51243_example`.
- `nutsandbolts.tex:32-37` & `introduction.tex:21-94`:
  `listCroCount`, `croCount`, `fig1_sc213_52413_example`, `cro_sc213_52413_example`.
- `nutsandbolts.tex:38-55`: `stackCombination`, `fig2_combination_example`.
- `nutsandbolts.tex:56-61`: `fertility`, `IsFertilityNumber`, `fertility_1243_perm213_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05378

/-! ### 1. Reversal, complement, index, $\mathrm{SC}_\sigma$, and fertility on $S_n$ -/

/-- Reversal $\mathrm{rev}(\pi) = \pi_n \cdots \pi_1$ of a permutation `π : Equiv.Perm (Fin n)`
(`nutsandbolts.tex:12-14`), realized as right multiplication by `Fin.revPerm`. -/
@[expose] def permRev {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π * Fin.revPerm

theorem permRev_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permRev π = π * Fin.revPerm := by rfl

@[simp] theorem permRev_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permRev π i = π i.rev := by rfl

@[simp] theorem permRev_permRev {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permRev (permRev π) = π := by
  ext i
  simp

@[simp] theorem toWord_permRev {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permRev π).toWord = π.toWord.reverse :=
  Equiv.Perm.toWord_mul_revPerm π

/-- Complement $\mathrm{comp}(\pi) = (n + 1 - \pi_1)\cdots(n + 1 - \pi_n)$ of a permutation
`π : Equiv.Perm (Fin n)` (`nutsandbolts.tex:18-20`), realized in `0`-indexed `Fin n` as left
multiplication by `Fin.revPerm`. -/
@[expose] def permComp {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * π

theorem permComp_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permComp π = Fin.revPerm * π := by rfl

@[simp] theorem permComp_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permComp π i = (π i).rev := by rfl

@[simp] theorem permComp_permComp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permComp (permComp π) = π := by
  ext i
  simp

theorem permComp_injective (n : ℕ) : Function.Injective (permComp (n := n)) :=
  fun _ _ h ↦ by simpa using congrArg permComp h

@[simp] theorem toWord_permComp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permComp π).toWord = π.toWord.map Fin.rev := by
  simp [permComp_def, Equiv.Perm.toWord_def, List.map_map, Function.comp_def]

/-- Zero-indexed position $\mathrm{ind}_\pi(x) \in \mathrm{Fin}\,n$ of a value `x : Fin n` in the
one-line word of `π : Equiv.Perm (Fin n)`, i.e. `π⁻¹(x)` (`nutsandbolts.tex:25-27`). -/
@[expose] def permInd {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  π.symm x

theorem permInd_def {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    permInd π x = π.symm x := by rfl

@[simp] theorem perm_apply_permInd {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    π (permInd π x) = x :=
  π.apply_symm_apply x

@[simp] theorem permInd_perm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permInd π (π i) = i :=
  π.symm_apply_apply i

theorem permInd_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (x i : Fin n) :
    permInd π x = i ↔ π i = x := by
  rw [permInd_def, Equiv.symm_apply_eq, eq_comm]

/-- One-indexed position $\mathrm{ind}_\pi(x) \in \{1, \dots, n\}$ matching the paper's `1`-based
indexing convention (`nutsandbolts.tex:25-27`). -/
@[expose] def permPos1 {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  (permInd π x).val + 1

@[simp] theorem permPos1_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    permPos1 π x = (π.symm x).val + 1 := by rfl

/-- Singleton-pattern consecutive stack-sorting operator $\mathrm{SC}_\sigma(\tau)$ on
`Equiv.Perm (Fin n)` (`introduction.tex:7`). -/
@[expose] def scMap (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  τ.consecutiveStackSort {σ}

theorem scMap_def (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    scMap σ τ = τ.consecutiveStackSort {σ} := by rfl

@[simp] theorem toWord_scMap (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (scMap σ τ).toWord = τ.toWord.consecutiveStackSort {σ} :=
  τ.toWord_consecutiveStackSort {σ}

/-- Fertility $|\mathrm{SC}_\sigma^{-1}(\pi)|$ of `π : Equiv.Perm (Fin n)` under
$\mathrm{SC}_\sigma$ (`nutsandbolts.tex:56-58`). -/
@[expose] def fertility (σ : PatternPerm) {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  π.consecutiveFertility {σ}

theorem fertility_def (σ : PatternPerm) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fertility σ π = π.consecutiveFertility {σ} := by rfl

theorem fertility_eq_card_filter (σ : PatternPerm) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    fertility σ π = (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ scMap σ τ = π).card := by
  rfl

/-- A number `f : ℕ` is a fertility number for $\mathrm{SC}_\sigma$ (`introduction.tex:12-15`) if
there exists a positive length `n ≥ 1` and a permutation `π : Equiv.Perm (Fin n)` whose fertility
under $\mathrm{SC}_\sigma$ equals `f`. -/
def IsFertilityNumber (σ : PatternPerm) (f : ℕ) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ π : Equiv.Perm (Fin n), fertility σ π = f

@[simp] theorem isFertilityNumber_iff (σ : PatternPerm) (f : ℕ) :
    IsFertilityNumber σ f ↔ ∃ (n : ℕ), 0 < n ∧ ∃ π : Equiv.Perm (Fin n), fertility σ π = f := by
  rfl

/-- Equivalent `PatternPerm` formulation of `IsFertilityNumber`: some nonempty pattern permutation
has `{σ}`-consecutive fertility equal to `f`. -/
theorem isFertilityNumber_iff_exists_patternPerm (σ : PatternPerm) (f : ℕ) :
    IsFertilityNumber σ f ↔ ∃ π : PatternPerm, π.perm.consecutiveFertility {σ} = f := by
  refine ⟨fun ⟨n, hn, π, hπ⟩ ↦ ⟨PatternPerm.ofPerm hn π, hπ⟩,
    fun ⟨π, hπ⟩ ↦ ⟨π.size, π.size_pos, π.perm, hπ⟩⟩

/-! ### 2. `CRO`, stack-input combination, and pop-indexed state transition -/

section StackCombination

variable {α : Type*}

/-- Combination of the stack `stack` (stored top-to-bottom) and remaining input `inp`
(`nutsandbolts.tex:38-40`): pushing the remaining entries of `inp` onto `stack` yields
`inp.reverse ++ stack` top-to-bottom, which read bottom-to-top equals `stack.reverse ++ inp`. -/
@[expose] def stackCombination (stack inp : List α) : List α :=
  stack.reverse ++ inp

theorem stackCombination_def (stack inp : List α) :
    stackCombination stack inp = stack.reverse ++ inp := by rfl

/-- Equivalent characterization matching `nutsandbolts.tex:38-40` verbatim: pushing `inp` onto
`stack` (`inp.reverse ++ stack`) and reading bottom-to-top (`reverse`) gives `stackCombination`. -/
theorem reverse_pushAll_eq_stackCombination (stack inp : List α) :
    (inp.reverse ++ stack).reverse = stackCombination stack inp := by
  simp [stackCombination]

@[simp] theorem stackCombination_nil_left (inp : List α) :
    stackCombination [] inp = inp := by rfl

@[simp] theorem stackCombination_nil_right (stack : List α) :
    stackCombination stack [] = stack.reverse := by
  simp [stackCombination]

end StackCombination

section TraceDefs

variable {α : Type*} [LinearOrder α]

/-- Fuel-bounded auxiliary counter for consecutive-relative-order (`CRO`) pops. -/
@[expose] def croStepAux (σ : PatternPerm) : ℕ → List α → List α → ℕ
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | f + 1, x :: xs, [] => croStepAux σ f xs [x]
  | f + 1, x :: xs, a :: s =>
    if List.HasConsecutiveTop σ x (a :: s) then 1 + croStepAux σ f (x :: xs) s
    else croStepAux σ f xs (x :: a :: s)

/-- Remaining consecutive-relative-order (`CRO`) pops from `(inp, stack)`. -/
@[expose] def croAux (σ : PatternPerm) (inp stack : List α) : ℕ :=
  croStepAux σ (2 * inp.length + stack.length) inp stack

@[simp] theorem croAux_nil (σ : PatternPerm) (stack : List α) :
    croAux σ ([] : List α) stack = 0 := by
  cases stack <;> rfl

@[simp] theorem croAux_cons_nil (σ : PatternPerm) (x : α) (xs : List α) :
    croAux σ (x :: xs) [] = croAux σ xs [x] := by
  unfold croAux
  have hlen : 2 * (x :: xs).length + ([] : List α).length =
      (2 * xs.length + [x].length) + 1 := by simp; omega
  rw [hlen]; rfl

theorem croAux_cons_cons_pos (σ : PatternPerm) {x a : α} {xs s : List α}
    (h : List.HasConsecutiveTop σ x (a :: s)) :
    croAux σ (x :: xs) (a :: s) = 1 + croAux σ (x :: xs) s := by
  unfold croAux
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * (x :: xs).length + s.length) + 1 := by simp; omega
  rw [hlen]
  simp [croStepAux, h]

theorem croAux_cons_cons_neg (σ : PatternPerm) {x a : α} {xs s : List α}
    (h : ¬ List.HasConsecutiveTop σ x (a :: s)) :
    croAux σ (x :: xs) (a :: s) = croAux σ xs (x :: a :: s) := by
  unfold croAux
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * xs.length + (x :: a :: s).length) + 1 := by simp; omega
  rw [hlen]
  simp [croStepAux, h]

/-- Number $\mathrm{CRO}(\mathrm{SC}_\sigma(l))$ of pops triggered by consecutive relative order
being `σ` during the execution of `l.consecutiveStackSort {σ}` (`nutsandbolts.tex:32-34`). -/
@[expose] def listCroCount (σ : PatternPerm) (l : List α) : ℕ :=
  croAux σ l []

theorem listCroCount_def (σ : PatternPerm) (l : List α) :
    listCroCount σ l = croAux σ l [] := by rfl

@[simp] theorem listCroCount_nil (σ : PatternPerm) :
    listCroCount σ ([] : List α) = 0 := by rfl

@[simp] theorem listCroCount_singleton (σ : PatternPerm) (x : α) :
    listCroCount σ [x] = 0 := by rfl

/-- Number $\mathrm{CRO}(\mathrm{SC}_\sigma(\tau))$ of consecutive-relative-order pops on a
permutation `τ : Equiv.Perm (Fin n)` (`nutsandbolts.tex:32-34`). -/
@[expose] def croCount (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) : ℕ :=
  listCroCount σ τ.toWord

theorem croCount_def (σ : PatternPerm) {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    croCount σ τ = listCroCount σ τ.toWord := by rfl

/-- Fuel-bounded machine state after `k` pops under $\mathrm{SC}_{\{\sigma\}}$. -/
@[expose] def stateAfterPopsAux (σ : PatternPerm) :
    ℕ → ℕ → List α → List α → List α → List α × List α × List α
  | _, 0, inp, stack, outRev => (inp, stack, outRev)
  | 0, _ + 1, inp, stack, outRev => (inp, stack, outRev)
  | _ + 1, _ + 1, [], [], outRev => ([], [], outRev)
  | f + 1, k + 1, [], a :: s, outRev => stateAfterPopsAux σ f k [] s (a :: outRev)
  | f + 1, k + 1, x :: xs, [], outRev => stateAfterPopsAux σ f (k + 1) xs [x] outRev
  | f + 1, k + 1, x :: xs, a :: s, outRev =>
    if List.HasConsecutiveTop σ x (a :: s) then stateAfterPopsAux σ f k (x :: xs) s (a :: outRev)
    else stateAfterPopsAux σ f (k + 1) xs (x :: a :: s) outRev

/-- Machine state `(inp', stack', outRev')` immediately after `k` pops starting from
`(inp, stack, outRev)` under $\mathrm{SC}_{\{\sigma\}}$. -/
@[expose] def stateAfterPops (σ : PatternPerm) (k : ℕ) (inp stack outRev : List α) :
    List α × List α × List α :=
  stateAfterPopsAux σ (2 * inp.length + stack.length) k inp stack outRev

@[simp] theorem stateAfterPops_zero (σ : PatternPerm) (inp stack outRev : List α) :
    stateAfterPops σ 0 inp stack outRev = (inp, stack, outRev) := by
  cases ht : 2 * inp.length + stack.length <;> simp [stateAfterPops, ht, stateAfterPopsAux]

@[simp] theorem stateAfterPops_nil_nil (σ : PatternPerm) (k : ℕ) (outRev : List α) :
    stateAfterPops σ k ([] : List α) [] outRev = ([], [], outRev) := by
  cases k <;> rfl

@[simp] theorem stateAfterPops_succ_nil_cons (σ : PatternPerm) (k : ℕ) (a : α)
    (s outRev : List α) :
    stateAfterPops σ (k + 1) [] (a :: s) outRev = stateAfterPops σ k [] s (a :: outRev) := by
  unfold stateAfterPops
  have hlen : 2 * ([] : List α).length + (a :: s).length =
      (2 * ([] : List α).length + s.length) + 1 := by simp
  rw [hlen]; rfl

@[simp] theorem stateAfterPops_succ_cons_nil (σ : PatternPerm) (k : ℕ) (x : α)
    (xs outRev : List α) :
    stateAfterPops σ (k + 1) (x :: xs) [] outRev = stateAfterPops σ (k + 1) xs [x] outRev := by
  unfold stateAfterPops
  have hlen : 2 * (x :: xs).length + ([] : List α).length =
      (2 * xs.length + [x].length) + 1 := by simp; omega
  rw [hlen]; rfl

theorem stateAfterPops_succ_cons_cons_pos (σ : PatternPerm) (k : ℕ) {x a : α}
    {xs s outRev : List α} (h : List.HasConsecutiveTop σ x (a :: s)) :
    stateAfterPops σ (k + 1) (x :: xs) (a :: s) outRev =
      stateAfterPops σ k (x :: xs) s (a :: outRev) := by
  unfold stateAfterPops
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * (x :: xs).length + s.length) + 1 := by simp; omega
  rw [hlen]
  simp [stateAfterPopsAux, h]

theorem stateAfterPops_succ_cons_cons_neg (σ : PatternPerm) (k : ℕ) {x a : α}
    {xs s outRev : List α} (h : ¬ List.HasConsecutiveTop σ x (a :: s)) :
    stateAfterPops σ (k + 1) (x :: xs) (a :: s) outRev =
      stateAfterPops σ (k + 1) xs (x :: a :: s) outRev := by
  unfold stateAfterPops
  have hlen : 2 * (x :: xs).length + (a :: s).length =
      (2 * xs.length + (x :: a :: s).length) + 1 := by simp; omega
  rw [hlen]
  simp [stateAfterPopsAux, h]

/-- Full execution output from an arbitrary machine state `(inp, stack, outRev)` under `{σ}`. -/
def runState (σ : PatternPerm) (inp stack outRev : List α) : List α :=
  (List.consecutiveStackSortAux {σ} (2 * inp.length + stack.length)
    (inp, stack, outRev)).2.2.reverse

theorem runState_def (σ : PatternPerm) (inp stack outRev : List α) :
    runState σ inp stack outRev =
      (List.consecutiveStackSortAux {σ} (2 * inp.length + stack.length)
        (inp, stack, outRev)).2.2.reverse := by rfl

theorem runState_init (σ : PatternPerm) (l : List α) :
    runState σ l [] [] = l.consecutiveStackSort {σ} := by
  simp [runState, List.consecutiveStackSort_def]

end TraceDefs

/-! ### 3. Section 2 examples and Figures 1–2 (`nutsandbolts.tex` & `introduction.tex`) -/

/-- Example (`nutsandbolts.tex:10`): the sequence `[4, 8, 2, 9]` has relative order /
standardization `2314`. -/
theorem standardization_4829_example :
    PatternPerm.ofTuple (by decide : 0 < 4) (![4, 8, 2, 9] : Fin 4 → ℕ) (by decide) =
      PatternPerm.perm2314 := by
  decide

/-- Example (`nutsandbolts.tex:15-17`): $\mathrm{rev}(3412) = 2143$. -/
theorem rev_3412_example :
    PatternPerm.ofPerm (by decide) (permRev PatternPerm.perm3412.perm) =
      PatternPerm.perm2143 := by
  decide

/-- Example (`nutsandbolts.tex:21-23`): $\mathrm{comp}(123) = 321$. -/
theorem comp_123_example :
    PatternPerm.ofPerm (by decide) (permComp PatternPerm.perm123.perm) =
      PatternPerm.perm321 := by
  decide

/-- Example (`nutsandbolts.tex:28-30`): for $\pi = 51243$ (`0`-indexed `[4, 0, 1, 3, 2]`),
$\mathrm{ind}_\pi(2) = 3$ (`1`-indexed position of value `2`, i.e. `1 : Fin 5`). -/
theorem ind_51243_example :
    let w : List (Fin 5) := [4, 0, 1, 3, 2]
    have hw : w.Perm (List.finRange 5) := by decide
    permPos1 (Equiv.Perm.ofWord w hw) 1 = 3 := by
  decide

/-- Figure 1 (`introduction.tex:21-94`): $\mathrm{SC}_{213}(52413) = 21345$. -/
theorem fig1_sc213_52413_example :
    ([5, 2, 4, 1, 3] : List ℕ).consecutiveStackSort {PatternPerm.perm213} = [2, 1, 3, 4, 5] := by
  decide

/-- Example (`nutsandbolts.tex:35-37`): $\mathrm{CRO}(\mathrm{SC}_{213}(52413)) = 2$. -/
theorem cro_sc213_52413_example :
    listCroCount PatternPerm.perm213 ([5, 2, 4, 1, 3] : List ℕ) = 2 := by
  decide

/-- Example & Figure 2 (`nutsandbolts.tex:41-55`): after the `2` consecutive-order
pops of $\mathrm{SC}_{213}(52413)$ (step 6 of the trace, with remaining input `[3]`, stack `[4, 5]`
top-to-bottom, and reversed output `[1, 2]`), the combination of stack and input is `543`. -/
theorem fig2_combination_example :
    stateAfterPops PatternPerm.perm213 2 ([5, 2, 4, 1, 3] : List ℕ) [] [] =
      ([3], [4, 5], [1, 2]) ∧
      stackCombination ([4, 5] : List ℕ) [3] = [5, 4, 3] := by
  decide

/-- Example (`nutsandbolts.tex:59-61`): the fertility of $\pi = 1243$ with $\sigma = 213$ is `2`. -/
theorem fertility_1243_perm213_example :
    fertility PatternPerm.perm213 PatternPerm.perm1243.perm = 2 := by
  decide

end Papers.arxiv_2408_05378
