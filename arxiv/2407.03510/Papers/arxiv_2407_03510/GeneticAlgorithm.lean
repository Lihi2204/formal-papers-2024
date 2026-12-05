module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Nikolay Poluyanenko,
   Emanuele Frontoni, Marco Arnesano, Oleksii Smirnov, "Evolutionary Approach to S-box
   Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers", arXiv:2407.03510,
   https://arxiv.org/abs/2407.03510. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03510.AlgebraicImmunity
public import Papers.arxiv_2407_03510.MutationAndWHS

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modified Genetic Algorithm, Elitism Invariants, and Hill-Climbing Equivalence

Formalizes the modified genetic algorithm for S-box generation from Section 4.1
(`paper.md:217-247`), the evaluation-budget metric `K_Sbox` from Section 4.5 (`paper.md:285-299`),
and the structural equivalence to stochastic hill climbing at `K_pop = 1` from Section 5.2
(`paper.md:311-319`) of `arXiv:2407.03510`.

## Main definitions

- `Papers.arxiv_2407_03510.sboxBetter`: lexicographic fitness preorder prioritizing higher
  nonlinearity `NL(S)` and lower WHS objective `WHS(S; X, R)` (`paper.md:246`).
- `Papers.arxiv_2407_03510.eliteSelect`: top-`K_pop` elite selection (`paper.md:222, 246`).
- `Papers.arxiv_2407_03510.GAResult`, `Papers.arxiv_2407_03510.modifiedGA`: exact execution
  model of the paper's modified genetic algorithm (`paper.md:217-238`).
- `Papers.arxiv_2407_03510.stochasticHillClimb`: `(1 + K_mut)`-stochastic hill climber on the
  swap-mutation neighborhood (`paper.md:313`).

## Main results

- `Papers.arxiv_2407_03510.modifiedGA_sound`: any returned S-box `S*` satisfies
  `targetNL ≤ nonlinearity S*`.
- `Papers.arxiv_2407_03510.modifiedGA_bijective` and
  `Papers.arxiv_2407_03510.modifiedGA_isBalanced`: bijectivity and balancedness are preserved
  across every generation and on the returned S-box (`paper.md:242, 250`).
- `Papers.arxiv_2407_03510.modifiedGA_best_monotone`: elitism guarantees the best fitness in the
  population never degrades across generations.
- `Papers.arxiv_2407_03510.modifiedGA_evalCount_le` and
  `Papers.arxiv_2407_03510.modifiedGA_evalCount_eq_of_none`: exact bounds on the evaluation count
  `K_Sbox` (`paper.md:285, 298`).
- `Papers.arxiv_2407_03510.modifiedGA_kPop_one_eq_hillClimb`: proves that at `K_pop = 1` the
  modified genetic algorithm produces the exact same output and evaluation count as
  `stochasticHillClimb` (`paper.md:311-319`).
- `Papers.arxiv_2407_03510.modifiedGA_cubic3_witness` and
  `Papers.arxiv_2407_03510.paper_eight_by_eight_witness`: unconditional non-degenerate witnesses
  on `3 × 3` and `8 × 8` S-boxes.
-/

public section

namespace Papers.arxiv_2407_03510

/-! ### 1. Lexicographic Fitness Preorder and Elite Selection (`paper.md:246`) -/

/-- Lexicographic fitness preorder on S-boxes (`paper.md:246`): `S₁` ranks at least as well as
`S₂` iff `NL(S₁) > NL(S₂)`, or `NL(S₁) = NL(S₂)` and `WHS(S₁; X, R) ≤ WHS(S₂; X, R)`. -/
def sboxBetter {n m : ℕ} (X R : ℝ) (S₁ S₂ : SBox n m) : Prop :=
  nonlinearity S₂ < nonlinearity S₁ ∨
    (nonlinearity S₁ = nonlinearity S₂ ∧ whsObjective S₁ X R ≤ whsObjective S₂ X R)

/-- `sboxBetter` is reflexive. -/
theorem sboxBetter_refl {n m : ℕ} (X R : ℝ) (S : SBox n m) : sboxBetter X R S S :=
  Or.inr ⟨rfl, le_rfl⟩

/-- `sboxBetter` is transitive. -/
theorem sboxBetter_trans {n m : ℕ} (X R : ℝ) {S₁ S₂ S₃ : SBox n m}
    (h₁₂ : sboxBetter X R S₁ S₂) (h₂₃ : sboxBetter X R S₂ S₃) :
    sboxBetter X R S₁ S₃ := by
  rcases h₁₂ with hlt₁₂ | ⟨heq₁₂, hw₁₂⟩ <;> rcases h₂₃ with hlt₂₃ | ⟨heq₂₃, hw₂₃⟩
  · exact Or.inl (hlt₂₃.trans hlt₁₂)
  · exact Or.inl (heq₂₃ ▸ hlt₁₂)
  · exact Or.inl (heq₁₂.symm ▸ hlt₂₃)
  · exact Or.inr ⟨heq₁₂.trans heq₂₃, hw₁₂.trans hw₂₃⟩

/-- `sboxBetter` is total. -/
theorem sboxBetter_total {n m : ℕ} (X R : ℝ) (S₁ S₂ : SBox n m) :
    sboxBetter X R S₁ S₂ ∨ sboxBetter X R S₂ S₁ := by
  rcases lt_trichotomy (nonlinearity S₁) (nonlinearity S₂) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total (whsObjective S₁ X R) (whsObjective S₂ X R) with hw | hw
    · exact Or.inl (Or.inr ⟨heq, hw⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hw⟩)
  · exact Or.inl (Or.inl hgt)

/-- Boolean decision procedure for `sboxBetter` (classical, since `nonlinearity` and `whsObjective`
are real-valued). -/
private noncomputable def betterBool {n m : ℕ} (X R : ℝ) (S₁ S₂ : SBox n m) : Bool :=
  @decide (sboxBetter X R S₁ S₂) (Classical.propDecidable _)

private theorem betterBool_eq_true_iff {n m : ℕ} (X R : ℝ) (S₁ S₂ : SBox n m) :
    betterBool X R S₁ S₂ = true ↔ sboxBetter X R S₁ S₂ := by
  unfold betterBool
  simp

private theorem betterBool_eq_false_imp {n m : ℕ} (X R : ℝ) {S₁ S₂ : SBox n m}
    (h : betterBool X R S₁ S₂ = false) : sboxBetter X R S₂ S₁ := by
  have hnot : ¬ sboxBetter X R S₁ S₂ := by
    intro hb
    have ht := (betterBool_eq_true_iff X R S₁ S₂).mpr hb
    rw [h] at ht
    exact Bool.false_ne_true ht
  exact (sboxBetter_total X R S₁ S₂).resolve_left hnot

/-- Ordered insertion into a fitness-sorted population list. -/
private noncomputable def insertByBetter {n m : ℕ} (X R : ℝ) (S : SBox n m) :
    List (SBox n m) → List (SBox n m)
  | [] => [S]
  | x :: xs => if betterBool X R S x then S :: x :: xs else x :: insertByBetter X R S xs

/-- Insertion sort of a population by `sboxBetter` (best individuals first). -/
noncomputable def sortByBetter {n m : ℕ} (X R : ℝ) : List (SBox n m) → List (SBox n m)
  | [] => []
  | S :: xs => insertByBetter X R S (sortByBetter X R xs)

private theorem insertByBetter_perm {n m : ℕ} (X R : ℝ) (S : SBox n m) (l : List (SBox n m)) :
    (insertByBetter X R S l).Perm (S :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [insertByBetter]
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap S x xs)

/-- `sortByBetter X R pop` is a permutation of `pop`. -/
theorem sortByBetter_perm {n m : ℕ} (X R : ℝ) (pop : List (SBox n m)) :
    (sortByBetter X R pop).Perm pop := by
  induction pop with
  | nil => exact List.Perm.refl _
  | cons S xs ih =>
    exact (insertByBetter_perm X R S _).trans (ih.cons S)

private theorem insertByBetter_pairwise {n m : ℕ} (X R : ℝ) (S : SBox n m)
    {l : List (SBox n m)} (hl : l.Pairwise (sboxBetter X R)) :
    (insertByBetter X R S l).Pairwise (sboxBetter X R) := by
  induction l with
  | nil => simp [insertByBetter]
  | cons x xs ih =>
    simp only [insertByBetter]
    cases hb : betterBool X R S x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hxS : sboxBetter X R x S := betterBool_eq_false_imp X R hb
      rw [List.pairwise_cons] at hl
      refine ⟨fun y hy ↦ ?_, ih hl.2⟩
      rcases List.mem_cons.mp ((insertByBetter_perm X R S xs).subset hy) with rfl | hyxs
      · exact hxS
      · exact hl.1 y hyxs
    · simp only [↓reduceIte, List.pairwise_cons]
      have hSx : sboxBetter X R S x := (betterBool_eq_true_iff X R S x).mp hb
      rw [List.pairwise_cons] at hl
      refine ⟨fun y hy ↦ ?_, hl.1, hl.2⟩
      rcases List.mem_cons.mp hy with rfl | hyxs
      · exact hSx
      · exact sboxBetter_trans X R hSx (hl.1 y hyxs)

/-- `sortByBetter X R pop` is sorted in descending fitness order (`sboxBetter`). -/
theorem sortByBetter_pairwise {n m : ℕ} (X R : ℝ) (pop : List (SBox n m)) :
    (sortByBetter X R pop).Pairwise (sboxBetter X R) := by
  induction pop with
  | nil => simp [sortByBetter]
  | cons S xs ih => exact insertByBetter_pairwise X R S ih

/-- Elite selection keeping the top `kPop` S-boxes ranked by `sboxBetter` (`paper.md:222, 246`). -/
noncomputable def eliteSelect {n m : ℕ} (X R : ℝ) (kPop : ℕ) (pop : List (SBox n m)) :
    List (SBox n m) :=
  (sortByBetter X R pop).take kPop

/-- Length of `eliteSelect X R kPop pop` is `min kPop pop.length`. -/
theorem eliteSelect_length {n m : ℕ} (X R : ℝ) (kPop : ℕ) (pop : List (SBox n m)) :
    (eliteSelect X R kPop pop).length = min kPop pop.length := by
  rw [eliteSelect, List.length_take, (sortByBetter_perm X R pop).length_eq]

/-- Every individual selected by `eliteSelect` belonged to the input population. -/
theorem mem_eliteSelect_imp {n m : ℕ} (X R : ℝ) (kPop : ℕ) {pop : List (SBox n m)}
    {S : SBox n m} (hS : S ∈ eliteSelect X R kPop pop) : S ∈ pop :=
  (sortByBetter_perm X R pop).subset (List.mem_of_mem_take hS)

/-- If `1 ≤ kPop` and `pop ≠ []`, then `eliteSelect` retains a champion that ranks at least as well
as every element of `pop`. -/
theorem exists_mem_eliteSelect_best {n m : ℕ} (X R : ℝ) {kPop : ℕ} (hk : 1 ≤ kPop)
    {pop : List (SBox n m)} (hpop : pop ≠ []) :
    ∃ S_best ∈ eliteSelect X R kPop pop, ∀ S ∈ pop, sboxBetter X R S_best S := by
  have hne : sortByBetter X R pop ≠ [] := by
    intro h0
    have := (sortByBetter_perm X R pop).length_eq
    rw [h0, List.length_nil] at this
    exact hpop (List.eq_nil_of_length_eq_zero this.symm)
  cases hs : sortByBetter X R pop with
  | nil => exact absurd hs hne
  | cons best rest =>
    refine ⟨best, ?_, ?_⟩
    · rw [eliteSelect, hs]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
      simp [Nat.add_comm]
    · intro S hS
      have hmem : S ∈ best :: rest := hs ▸ (sortByBetter_perm X R pop).symm.subset hS
      rcases List.mem_cons.mp hmem with rfl | hSrest
      · exact sboxBetter_refl X R S
      · have hpw := sortByBetter_pairwise X R pop
        rw [hs, List.pairwise_cons] at hpw
        exact hpw.1 S hSrest

/-- Single-champion right-fold selector on a nonempty list `S :: rest`. -/
noncomputable def bestOfFoldr {n m : ℕ} (X R : ℝ) : SBox n m → List (SBox n m) → SBox n m
  | S, [] => S
  | S, x :: xs =>
      let h := bestOfFoldr X R x xs
      if betterBool X R S h then S else h

/-- The champion selected by `bestOfFoldr` matches `eliteSelect X R 1` identically. -/
theorem eliteSelect_one_eq_bestOfFoldr {n m : ℕ} (X R : ℝ) (S : SBox n m)
    (rest : List (SBox n m)) :
    eliteSelect X R 1 (S :: rest) = [bestOfFoldr X R S rest] := by
  suffices h : ∀ (x : SBox n m) (xs : List (SBox n m)),
      ∃ tl, sortByBetter X R (x :: xs) = bestOfFoldr X R x xs :: tl by
    obtain ⟨tl, htl⟩ := h S rest
    rw [eliteSelect, htl]
    rfl
  intro x xs
  induction xs generalizing x with
  | nil =>
    exact ⟨[], by rfl⟩
  | cons y ys ih =>
    obtain ⟨tl, htl⟩ := ih y
    change ∃ tl', insertByBetter X R x (sortByBetter X R (y :: ys)) =
      (if betterBool X R x (bestOfFoldr X R y ys) then x else bestOfFoldr X R y ys) :: tl'
    rw [htl]
    simp only [insertByBetter]
    cases betterBool X R x (bestOfFoldr X R y ys)
    · exact ⟨insertByBetter X R x tl, by simp⟩
    · exact ⟨bestOfFoldr X R y ys :: tl, by simp⟩

/-! ### 2. Modified Genetic Algorithm (`paper.md:217-247`) -/

/-- Execution output of the modified genetic algorithm (`paper.md:217-238, 285`). -/
@[ext]
structure GAResult (n m : ℕ) where
  /-- Returned S-box meeting `NL ≥ targetNL`, or `none` (`0` in `paper.md:237`). -/
  output : Option (SBox n m)
  /-- Population at termination. -/
  finalPop : List (SBox n m)
  /-- Number `K_Sbox` of candidate S-boxes generated and evaluated (`paper.md:285`). -/
  evalCount : ℕ

/-- Inner mutation loop (`k = 0, ..., kMut - 1`) for one parent S-box `S` (`paper.md:225-234`). -/
noncomputable def mutateParent {n m : ℕ} (targetNL : ℝ) (S : SBox n m)
    (swaps : ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (kStart kRem : ℕ) → List (SBox n m) → ℕ → GAResult n m
  | _, 0, pop, evals => ⟨none, pop, evals⟩
  | k, kRem + 1, pop, evals =>
      let ij := swaps k
      let S' := swapMutate S ij.1 ij.2
      let evals' := evals + 1
      if @decide (targetNL ≤ nonlinearity S') (Classical.propDecidable _) then
        ⟨some S', pop, evals'⟩
      else
        mutateParent targetNL S swaps (k + 1) kRem (pop ++ [S']) evals'

/-- Population loop (`p = 0, ..., elites.length - 1`) over selected elites (`paper.md:223-235`). -/
noncomputable def mutateElites {n m : ℕ} (targetNL : ℝ) (kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (pStart : ℕ) → List (SBox n m) → List (SBox n m) → ℕ → GAResult n m
  | _, [], pop, evals => ⟨none, pop, evals⟩
  | p, S :: rest, pop, evals =>
      let res := mutateParent targetNL S (swaps p) 0 kMut pop evals
      match res.output with
      | some Sstar => ⟨some Sstar, res.finalPop, res.evalCount⟩
      | none => mutateElites targetNL kMut swaps (p + 1) rest res.finalPop res.evalCount

/-- One full generation of the modified genetic algorithm (`paper.md:222-235`). -/
noncomputable def gaGeneration {n m : ℕ} (X R targetNL : ℝ) (kPop kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (pop : List (SBox n m)) (evals : ℕ) : GAResult n m :=
  let elites := eliteSelect X R kPop pop
  mutateElites targetNL kMut swaps 0 elites elites evals

/-- Outer iteration loop (`t = 0, ..., kIter - 1`) of the modified genetic algorithm
(`paper.md:217-238`). -/
noncomputable def modifiedGALoop {n m : ℕ} (X R targetNL : ℝ) (kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (tStart tRem : ℕ) → List (SBox n m) → ℕ → GAResult n m
  | _, 0, pop, evals => ⟨none, pop, evals⟩
  | t, tRem + 1, pop, evals =>
      let res := gaGeneration X R targetNL kPop kMut (swaps t) pop evals
      match res.output with
      | some Sstar => ⟨some Sstar, res.finalPop, res.evalCount⟩
      | none => modifiedGALoop X R targetNL kPop kMut swaps (t + 1) tRem res.finalPop res.evalCount

/-- The modified genetic algorithm for S-box generation (`paper.md:217-238`). -/
noncomputable def modifiedGA {n m : ℕ} (X R targetNL : ℝ) (kIter kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (pop₀ : List (SBox n m)) : GAResult n m :=
  modifiedGALoop X R targetNL kPop kMut swaps 0 kIter pop₀ 0

/-! ### 3. Soundness, Bijectivity, Balancedness, Elitism Monotonicity, and Budget Bounds -/

private theorem mutateParent_sound {n m : ℕ} (targetNL : ℝ) (S : SBox n m)
    (swaps : ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (kStart kRem : ℕ)
    (pop : List (SBox n m)) (evals : ℕ) {S_out : SBox n m}
    (h : (mutateParent targetNL S swaps kStart kRem pop evals).output = some S_out) :
    targetNL ≤ nonlinearity S_out := by
  induction kRem generalizing kStart pop evals with
  | zero => simp [mutateParent] at h
  | succ r ih =>
    simp only [mutateParent] at h
    split at h
    · rename_i hdec
      simp only [Option.some.injEq] at h
      subst h
      exact of_decide_eq_true hdec
    · exact ih (kStart + 1) (pop ++ [swapMutate S (swaps kStart).1 (swaps kStart).2]) (evals + 1) h

private theorem mutateElites_sound {n m : ℕ} (targetNL : ℝ) (kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (pStart : ℕ)
    (elites pop : List (SBox n m)) (evals : ℕ) {S_out : SBox n m}
    (h : (mutateElites targetNL kMut swaps pStart elites pop evals).output = some S_out) :
    targetNL ≤ nonlinearity S_out := by
  induction elites generalizing pStart pop evals with
  | nil => simp [mutateElites] at h
  | cons S rest ih =>
    simp only [mutateElites] at h
    cases hout : (mutateParent targetNL S (swaps pStart) 0 kMut pop evals).output with
    | none =>
      rw [hout] at h
      exact ih (pStart + 1) _ _ h
    | some Sstar =>
      rw [hout] at h
      simp only [Option.some.injEq] at h
      subst h
      exact mutateParent_sound targetNL S (swaps pStart) 0 kMut pop evals hout

/-- **Soundness of the Modified Genetic Algorithm**: whenever `modifiedGA` returns `some S*`,
`S*` meets the target nonlinearity threshold `targetNL ≤ nonlinearity S*` (`paper.md:231-232`). -/
theorem modifiedGA_sound {n m : ℕ} (X R targetNL : ℝ) (kIter kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (pop₀ : List (SBox n m)) {S_out : SBox n m}
    (h : (modifiedGA X R targetNL kIter kPop kMut swaps pop₀).output = some S_out) :
    targetNL ≤ nonlinearity S_out := by
  unfold modifiedGA at h
  suffices ∀ (tStart tRem : ℕ) (pop : List (SBox n m)) (evals : ℕ),
      (modifiedGALoop X R targetNL kPop kMut swaps tStart tRem pop evals).output = some S_out →
        targetNL ≤ nonlinearity S_out from this 0 kIter pop₀ 0 h
  intro tStart tRem
  induction tRem generalizing tStart with
  | zero =>
    intro pop evals h0
    simp [modifiedGALoop] at h0
  | succ r ih =>
    intro pop evals h1
    simp only [modifiedGALoop] at h1
    cases hout : (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).output with
    | none =>
      rw [hout] at h1
      exact ih (tStart + 1) _ _ h1
    | some Sstar =>
      rw [hout] at h1
      simp only [Option.some.injEq] at h1
      subst h1
      exact mutateElites_sound targetNL kMut (swaps tStart) 0 _ _ evals hout

/-- Generic invariant-preservation theorem for any swap-invariant S-box predicate `P` (covering
both `Function.Bijective` and `IsBalanced`). -/
theorem modifiedGA_preserves_swapInvariant {n m : ℕ} (P : SBox n m → Prop)
    (hP : ∀ (S : SBox n m) (i j : Fin n → ZMod 2), P S → P (swapMutate S i j))
    (X R targetNL : ℝ) (kIter kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    {pop₀ : List (SBox n m)} (hpop₀ : ∀ S ∈ pop₀, P S) :
    let res := modifiedGA X R targetNL kIter kPop kMut swaps pop₀
    (∀ S ∈ res.finalPop, P S) ∧ (∀ S_out, res.output = some S_out → P S_out) := by
  have hmut : ∀ (S : SBox n m) (hS : P S)
      (sw : ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (kStart kRem : ℕ)
      (pop : List (SBox n m)) (evals : ℕ),
      (∀ T ∈ pop, P T) →
      (∀ T ∈ (mutateParent targetNL S sw kStart kRem pop evals).finalPop, P T) ∧
        (∀ S_out, (mutateParent targetNL S sw kStart kRem pop evals).output = some S_out →
          P S_out) := by
    intro S hS sw kStart kRem
    induction kRem generalizing kStart with
    | zero =>
      intro pop evals hpop
      exact ⟨hpop, fun _ h ↦ by simp [mutateParent] at h⟩
    | succ r ih =>
      intro pop evals hpop
      simp only [mutateParent]
      split
      · refine ⟨hpop, fun S_out h ↦ ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        exact hP S _ _ hS
      · refine ih (kStart + 1) _ (evals + 1) fun T hT ↦ ?_
        rcases List.mem_append.mp hT with hTpop | hTnew
        · exact hpop T hTpop
        · rw [List.mem_singleton.mp hTnew]
          exact hP S _ _ hS
  have helites : ∀ (sw : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (pStart : ℕ)
      (elites pop : List (SBox n m)) (evals : ℕ),
      (∀ S ∈ elites, P S) → (∀ S ∈ pop, P S) →
      (∀ T ∈ (mutateElites targetNL kMut sw pStart elites pop evals).finalPop, P T) ∧
        (∀ S_out, (mutateElites targetNL kMut sw pStart elites pop evals).output = some S_out →
          P S_out) := by
    intro sw pStart elites
    induction elites generalizing pStart with
    | nil =>
      intro pop evals _ hpop
      exact ⟨hpop, fun _ h ↦ by simp [mutateElites] at h⟩
    | cons S rest ih =>
      intro pop evals hel hpop
      have hS : P S := hel S (List.mem_cons_self ..)
      have hrest : ∀ T ∈ rest, P T := fun T hT ↦ hel T (List.mem_cons_of_mem S hT)
      have h1 := hmut S hS (sw pStart) 0 kMut pop evals hpop
      simp only [mutateElites]
      cases hout : (mutateParent targetNL S (sw pStart) 0 kMut pop evals).output with
      | none =>
        exact ih (pStart + 1) _ _ hrest h1.1
      | some Sstar =>
        refine ⟨h1.1, fun S_out h ↦ ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        exact h1.2 Sstar hout
  suffices ∀ (tStart tRem : ℕ) (pop : List (SBox n m)) (evals : ℕ),
      (∀ S ∈ pop, P S) →
      (∀ T ∈ (modifiedGALoop X R targetNL kPop kMut swaps tStart tRem pop evals).finalPop, P T) ∧
        (∀ S_out,
          (modifiedGALoop X R targetNL kPop kMut swaps tStart tRem pop evals).output = some S_out →
          P S_out) from this 0 kIter pop₀ 0 hpop₀
  intro tStart tRem
  induction tRem generalizing tStart with
  | zero =>
    intro pop evals hpop
    exact ⟨hpop, fun _ h ↦ by simp [modifiedGALoop] at h⟩
  | succ r ih =>
    intro pop evals hpop
    have hel : ∀ S ∈ eliteSelect X R kPop pop, P S :=
      fun S hS ↦ hpop S (mem_eliteSelect_imp X R kPop hS)
    have hgen := helites (swaps tStart) 0 (eliteSelect X R kPop pop) (eliteSelect X R kPop pop)
      evals hel hel
    simp only [modifiedGALoop, gaGeneration]
    cases hout : (mutateElites targetNL kMut (swaps tStart) 0 (eliteSelect X R kPop pop)
        (eliteSelect X R kPop pop) evals).output with
    | none =>
      exact ih (tStart + 1) _ _ hgen.1
    | some Sstar =>
      refine ⟨hgen.1, fun S_out h ↦ ?_⟩
      simp only [Option.some.injEq] at h
      subst h
      exact hgen.2 Sstar hout

/-- **Bijectivity Preservation (`paper.md:242, 250`)**: starting from a population of bijective
`n × n` S-boxes (e.g. generated by Fisher-Yates), every individual in `finalPop` and any returned
S-box `some S*` is bijective. -/
theorem modifiedGA_bijective {n : ℕ} (X R targetNL : ℝ) (kIter kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    {pop₀ : List (SBox n n)} (hbij : ∀ S ∈ pop₀, Function.Bijective S) :
    let res := modifiedGA X R targetNL kIter kPop kMut swaps pop₀
    (∀ S ∈ res.finalPop, Function.Bijective S) ∧
      (∀ S_out, res.output = some S_out → Function.Bijective S_out) :=
  modifiedGA_preserves_swapInvariant Function.Bijective
    (fun S i j h ↦ (swapMutate_bijective_iff S i j).mpr h)
    X R targetNL kIter kPop kMut swaps hbij

/-- **Balancedness Preservation**: starting from balanced `n × m` S-boxes, every individual in
`finalPop` and any returned S-box `some S*` is balanced. -/
theorem modifiedGA_isBalanced {n m : ℕ} (X R targetNL : ℝ) (kIter kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    {pop₀ : List (SBox n m)} (hbal : ∀ S ∈ pop₀, IsBalanced S) :
    let res := modifiedGA X R targetNL kIter kPop kMut swaps pop₀
    (∀ S ∈ res.finalPop, IsBalanced S) ∧
      (∀ S_out, res.output = some S_out → IsBalanced S_out) :=
  modifiedGA_preserves_swapInvariant IsBalanced
    (fun S i j h ↦ (swapMutate_isBalanced_iff S i j).mpr h)
    X R targetNL kIter kPop kMut swaps hbal

private theorem mutateParent_subset {n m : ℕ} (targetNL : ℝ) (S : SBox n m)
    (swaps : ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (kStart kRem : ℕ)
    (pop : List (SBox n m)) (evals : ℕ) :
    ∀ T ∈ pop, T ∈ (mutateParent targetNL S swaps kStart kRem pop evals).finalPop := by
  induction kRem generalizing kStart pop evals with
  | zero => intro T hT; exact hT
  | succ r ih =>
    intro T hT
    simp only [mutateParent]
    split
    · exact hT
    · exact ih (kStart + 1) _ (evals + 1) T (List.mem_append_left _ hT)

private theorem mutateElites_subset {n m : ℕ} (targetNL : ℝ) (kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (pStart : ℕ)
    (elites pop : List (SBox n m)) (evals : ℕ) :
    ∀ T ∈ pop, T ∈ (mutateElites targetNL kMut swaps pStart elites pop evals).finalPop := by
  induction elites generalizing pStart pop evals with
  | nil => intro T hT; exact hT
  | cons S rest ih =>
    intro T hT
    have h1 := mutateParent_subset targetNL S (swaps pStart) 0 kMut pop evals T hT
    simp only [mutateElites]
    cases (mutateParent targetNL S (swaps pStart) 0 kMut pop evals).output with
    | none => exact ih (pStart + 1) _ _ T h1
    | some _ => exact h1

/-- **Elitism Monotonicity Theorem**: when `1 ≤ kPop` and `pop₀ ≠ []`, the final population of
`modifiedGA` always contains an individual ranking at least as well as every individual in `pop₀`
under the lexicographic `(NL, -WHS)` fitness preorder. -/
theorem modifiedGA_best_monotone {n m : ℕ} (X R targetNL : ℝ) (kIter : ℕ)
    {kPop : ℕ} (hk : 1 ≤ kPop) (kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    {pop₀ : List (SBox n m)} (hpop₀ : pop₀ ≠ []) :
    ∃ S_best ∈ (modifiedGA X R targetNL kIter kPop kMut swaps pop₀).finalPop,
      ∀ S ∈ pop₀, sboxBetter X R S_best S := by
  suffices ∀ (tStart tRem : ℕ) (pop : List (SBox n m)) (evals : ℕ), pop ≠ [] →
      ∃ S_best ∈ (modifiedGALoop X R targetNL kPop kMut swaps tStart tRem pop evals).finalPop,
        ∀ S ∈ pop, sboxBetter X R S_best S from this 0 kIter pop₀ 0 hpop₀
  intro tStart tRem
  induction tRem generalizing tStart with
  | zero =>
    intro pop evals hpop
    obtain ⟨S_best, hmem, hbest⟩ := exists_mem_eliteSelect_best X R hk hpop
    exact ⟨S_best, mem_eliteSelect_imp X R kPop hmem, hbest⟩
  | succ r ih =>
    intro pop evals hpop
    obtain ⟨S_el, hSel_mem, hSel_best⟩ := exists_mem_eliteSelect_best X R hk hpop
    have hSel_gen :
        S_el ∈ (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).finalPop :=
      mutateElites_subset targetNL kMut (swaps tStart) 0 _ _ evals S_el hSel_mem
    simp only [modifiedGALoop]
    cases hout : (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).output with
    | some _ =>
      exact ⟨S_el, hSel_gen, hSel_best⟩
    | none =>
      have hne_gen : (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).finalPop ≠ [] :=
        List.ne_nil_of_mem hSel_gen
      obtain ⟨S_final, hSfinal_mem, hSfinal_best⟩ :=
        ih (tStart + 1) _ (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).evalCount
          hne_gen
      exact ⟨S_final, hSfinal_mem, fun S hS ↦
        sboxBetter_trans X R (hSfinal_best S_el hSel_gen) (hSel_best S hS)⟩

private theorem mutateParent_evalCount_le {n m : ℕ} (targetNL : ℝ) (S : SBox n m)
    (swaps : ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (kStart kRem : ℕ)
    (pop : List (SBox n m)) (evals : ℕ) :
    (mutateParent targetNL S swaps kStart kRem pop evals).evalCount ≤ evals + kRem := by
  induction kRem generalizing kStart pop evals with
  | zero => simp [mutateParent]
  | succ r ih =>
    simp only [mutateParent]
    split
    · simp only; omega
    · have h := ih (kStart + 1)
        (pop ++ [swapMutate S (swaps kStart).1 (swaps kStart).2]) (evals + 1)
      omega

private theorem mutateParent_evalCount_eq_of_none {n m : ℕ} (targetNL : ℝ) (S : SBox n m)
    (swaps : ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (kStart kRem : ℕ)
    (pop : List (SBox n m)) (evals : ℕ)
    (h : (mutateParent targetNL S swaps kStart kRem pop evals).output = none) :
    (mutateParent targetNL S swaps kStart kRem pop evals).evalCount = evals + kRem := by
  induction kRem generalizing kStart pop evals with
  | zero => simp [mutateParent]
  | succ r ih =>
    simp only [mutateParent] at h ⊢
    split at h
    · simp at h
    · rename_i hdec
      rw [ite_eq_right hdec]
      have h1 := ih (kStart + 1) _ (evals + 1) h
      omega

private theorem mutateParent_length_ge {n m : ℕ} (targetNL : ℝ) (S : SBox n m)
    (swaps : ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (kStart kRem : ℕ)
    (pop : List (SBox n m)) (evals : ℕ) :
    pop.length ≤ (mutateParent targetNL S swaps kStart kRem pop evals).finalPop.length := by
  induction kRem generalizing kStart pop evals with
  | zero => exact le_rfl
  | succ r ih =>
    simp only [mutateParent]
    split
    · exact le_rfl
    · have h := ih (kStart + 1)
        (pop ++ [swapMutate S (swaps kStart).1 (swaps kStart).2]) (evals + 1)
      simp only [List.length_append, List.length_singleton] at h
      omega

private theorem mutateElites_evalCount_le {n m : ℕ} (targetNL : ℝ) (kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (pStart : ℕ)
    (elites pop : List (SBox n m)) (evals : ℕ) :
    (mutateElites targetNL kMut swaps pStart elites pop evals).evalCount ≤
      evals + elites.length * kMut := by
  induction elites generalizing pStart pop evals with
  | nil => simp [mutateElites]
  | cons S rest ih =>
    have h1 := mutateParent_evalCount_le targetNL S (swaps pStart) 0 kMut pop evals
    simp only [mutateElites, List.length_cons]
    cases (mutateParent targetNL S (swaps pStart) 0 kMut pop evals).output with
    | some _ =>
      simp only
      have hmul : kMut ≤ (rest.length + 1) * kMut := by
        rw [Nat.add_mul, one_mul]
        exact Nat.le_add_left _ _
      omega
    | none =>
      simp only
      have h2 := ih (pStart + 1)
        (mutateParent targetNL S (swaps pStart) 0 kMut pop evals).finalPop
        (mutateParent targetNL S (swaps pStart) 0 kMut pop evals).evalCount
      rw [Nat.add_mul, one_mul]
      omega

private theorem mutateElites_evalCount_eq_of_none {n m : ℕ} (targetNL : ℝ) (kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (pStart : ℕ)
    (elites pop : List (SBox n m)) (evals : ℕ)
    (h : (mutateElites targetNL kMut swaps pStart elites pop evals).output = none) :
    (mutateElites targetNL kMut swaps pStart elites pop evals).evalCount =
      evals + elites.length * kMut := by
  induction elites generalizing pStart pop evals with
  | nil => simp [mutateElites]
  | cons S rest ih =>
    simp only [mutateElites, List.length_cons] at h ⊢
    cases hout : (mutateParent targetNL S (swaps pStart) 0 kMut pop evals).output with
    | some _ =>
      rw [hout] at h
      simp at h
    | none =>
      rw [hout] at h
      simp only at h ⊢
      have h1 := mutateParent_evalCount_eq_of_none targetNL S (swaps pStart) 0 kMut pop evals hout
      have h2 := ih (pStart + 1) _ _ h
      rw [h2, h1, Nat.add_mul, one_mul]
      omega

private theorem mutateElites_length_ge {n m : ℕ} (targetNL : ℝ) (kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) (pStart : ℕ)
    (elites pop : List (SBox n m)) (evals : ℕ) :
    pop.length ≤ (mutateElites targetNL kMut swaps pStart elites pop evals).finalPop.length := by
  induction elites generalizing pStart pop evals with
  | nil => exact le_rfl
  | cons S rest ih =>
    have h1 := mutateParent_length_ge targetNL S (swaps pStart) 0 kMut pop evals
    simp only [mutateElites]
    cases (mutateParent targetNL S (swaps pStart) 0 kMut pop evals).output with
    | some _ => exact h1
    | none => exact h1.trans (ih (pStart + 1) _ _)

/-- **Evaluation Budget Bound (`K_Sbox ≤ K_iter * K_pop * K_mut`, `paper.md:285, 298`)**: across
`kIter` generations with population cap `kPop` and `kMut` mutations per parent, at most
`kIter * kPop * kMut` candidate S-boxes are evaluated. -/
theorem modifiedGA_evalCount_le {n m : ℕ} (X R targetNL : ℝ) (kIter kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (pop₀ : List (SBox n m)) :
    (modifiedGA X R targetNL kIter kPop kMut swaps pop₀).evalCount ≤ kIter * kPop * kMut := by
  suffices ∀ (tStart tRem : ℕ) (pop : List (SBox n m)) (evals : ℕ),
      (modifiedGALoop X R targetNL kPop kMut swaps tStart tRem pop evals).evalCount ≤
        evals + tRem * kPop * kMut by
    simpa [modifiedGA] using this 0 kIter pop₀ 0
  intro tStart tRem
  induction tRem generalizing tStart with
  | zero =>
    intro pop evals
    simp [modifiedGALoop]
  | succ r ih =>
    intro pop evals
    have hgen_le : (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).evalCount ≤
        evals + kPop * kMut := by
      have h1 := mutateElites_evalCount_le targetNL kMut (swaps tStart) 0
        (eliteSelect X R kPop pop) (eliteSelect X R kPop pop) evals
      have hlen : (eliteSelect X R kPop pop).length ≤ kPop := by
        rw [eliteSelect_length]
        exact min_le_left _ _
      have hmul : (eliteSelect X R kPop pop).length * kMut ≤ kPop * kMut :=
        Nat.mul_le_mul_right kMut hlen
      exact h1.trans (Nat.add_le_add_left hmul evals)
    simp only [modifiedGALoop]
    cases (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).output with
    | some _ =>
      have hmul : kPop * kMut ≤ (r + 1) * kPop * kMut := by
        rw [Nat.add_mul, one_mul, Nat.add_mul]
        exact Nat.le_add_left _ _
      exact hgen_le.trans (Nat.add_le_add_left hmul evals)
    | none =>
      simp only
      have h2 := ih (tStart + 1)
        (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).finalPop
        (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).evalCount
      have hring : evals + kPop * kMut + r * kPop * kMut = evals + (r + 1) * kPop * kMut := by
        ring
      omega

/-- **Exact Failure Evaluation Count (`paper.md:285, 298`)**: when the initial population has at
least `kPop` individuals and the algorithm exhausts all `kIter` generations without reaching
`targetNL`, it performs exactly `K_Sbox = kIter * kPop * kMut` S-box evaluations. -/
theorem modifiedGA_evalCount_eq_of_none {n m : ℕ} (X R targetNL : ℝ) (kIter kPop kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    {pop₀ : List (SBox n m)} (hlen : kPop ≤ pop₀.length)
    (hnone : (modifiedGA X R targetNL kIter kPop kMut swaps pop₀).output = none) :
    (modifiedGA X R targetNL kIter kPop kMut swaps pop₀).evalCount = kIter * kPop * kMut := by
  suffices ∀ (tStart tRem : ℕ) (pop : List (SBox n m)) (evals : ℕ),
      kPop ≤ pop.length →
      (modifiedGALoop X R targetNL kPop kMut swaps tStart tRem pop evals).output = none →
      (modifiedGALoop X R targetNL kPop kMut swaps tStart tRem pop evals).evalCount =
        evals + tRem * kPop * kMut by
    simpa [modifiedGA] using this 0 kIter pop₀ 0 hlen hnone
  intro tStart tRem
  induction tRem generalizing tStart with
  | zero =>
    intro pop evals _ _
    simp [modifiedGALoop]
  | succ r ih =>
    intro pop evals hpop h
    simp only [modifiedGALoop] at h ⊢
    cases hout : (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).output with
    | some _ =>
      rw [hout] at h
      simp at h
    | none =>
      rw [hout] at h
      simp only at h ⊢
      have hel_len : (eliteSelect X R kPop pop).length = kPop := by
        rw [eliteSelect_length, min_eq_left hpop]
      have hgen_eval :
          (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).evalCount =
            evals + kPop * kMut := by
        have h1 := mutateElites_evalCount_eq_of_none targetNL kMut (swaps tStart) 0
          (eliteSelect X R kPop pop) (eliteSelect X R kPop pop) evals hout
        simpa [gaGeneration, hel_len] using h1
      have hgen_len : kPop ≤
          (gaGeneration X R targetNL kPop kMut (swaps tStart) pop evals).finalPop.length :=
        le_of_eq_of_le hel_len.symm (mutateElites_length_ge targetNL kMut (swaps tStart) 0
          (eliteSelect X R kPop pop) (eliteSelect X R kPop pop) evals)
      have h2 := ih (tStart + 1) _ _ hgen_len h
      rw [h2, hgen_eval]
      ring

/-! ### 4. Equivalence to `(1 + K_mut)`-Hill Climbing at `K_pop = 1` (`paper.md:311-319`) -/

/-- `(1 + K_mut)`-stochastic hill climber (`paper.md:313`): keeps one incumbent S-box `S_cur`,
generates `kMut` single-swap neighbors per iteration, returns early if any neighbor achieves
`NL ≥ targetNL`, and otherwise promotes the fittest individual among `S_cur` and its `kMut`
neighbors. -/
noncomputable def hillClimbLoop {n m : ℕ} (X R targetNL : ℝ) (kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (tStart tRem : ℕ) → SBox n m → ℕ → Option (SBox n m) × ℕ
  | _, 0, _, evals => (none, evals)
  | t, tRem + 1, S_cur, evals =>
      let res := mutateParent targetNL S_cur (swaps t) 0 kMut [S_cur] evals
      match res.output with
      | some Sstar => (some Sstar, res.evalCount)
      | none =>
          match res.finalPop with
          | [] => (none, res.evalCount)
          | S₀ :: rest =>
              hillClimbLoop X R targetNL kMut swaps (t + 1) tRem
                (bestOfFoldr X R S₀ rest) res.evalCount

/-- `(1 + K_mut)`-stochastic hill climber starting from `S₀`. -/
noncomputable def stochasticHillClimb {n m : ℕ} (X R targetNL : ℝ) (kIter kMut : ℕ)
    (swaps : ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (S₀ : SBox n m) : Option (SBox n m) × ℕ :=
  hillClimbLoop X R targetNL kMut swaps 0 kIter S₀ 0

/-- **Structural Equivalence at `K_pop = 1` (`paper.md:311-319`)**: when `K_pop = 1` and the
initial population is a singleton `[S₀]`, the modified genetic algorithm produces the exact same
output S-box and exact same evaluation count `K_Sbox` as `(1 + K_mut)`-stochastic hill climbing. -/
theorem modifiedGA_kPop_one_eq_hillClimb {n m : ℕ} (X R targetNL : ℝ) (kIter kMut : ℕ)
    (swaps : ℕ → ℕ → ℕ → (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (S₀ : SBox n m) :
    let res := modifiedGA X R targetNL kIter 1 kMut swaps [S₀]
    (res.output, res.evalCount) =
      stochasticHillClimb X R targetNL kIter kMut (fun t k ↦ swaps t 0 k) S₀ := by
  suffices ∀ (tStart tRem : ℕ) (S_cur : SBox n m) (rest : List (SBox n m)) (evals : ℕ),
      let res := modifiedGALoop X R targetNL 1 kMut swaps tStart tRem (S_cur :: rest) evals
      (res.output, res.evalCount) =
        hillClimbLoop X R targetNL kMut (fun t k ↦ swaps t 0 k) tStart tRem
          (bestOfFoldr X R S_cur rest) evals by
    simpa [modifiedGA, stochasticHillClimb, bestOfFoldr] using this 0 kIter S₀ [] 0
  intro tStart tRem
  induction tRem generalizing tStart with
  | zero =>
    intro S_cur rest evals
    rfl
  | succ r ih =>
    intro S_cur rest evals
    let S_best := bestOfFoldr X R S_cur rest
    have hel : eliteSelect X R 1 (S_cur :: rest) = [S_best] :=
      eliteSelect_one_eq_bestOfFoldr X R S_cur rest
    have hgen : gaGeneration X R targetNL 1 kMut (swaps tStart) (S_cur :: rest) evals =
        mutateParent targetNL S_best (swaps tStart 0) 0 kMut [S_best] evals := by
      simp only [gaGeneration, hel, mutateElites]
      cases hout : (mutateParent targetNL S_best (swaps tStart 0) 0 kMut [S_best] evals).output with
      | some Sstar =>
        apply GAResult.ext
        · exact hout.symm
        · rfl
        · rfl
      | none =>
        apply GAResult.ext
        · exact hout.symm
        · rfl
        · rfl
    simp only [modifiedGALoop, hillClimbLoop, hgen]
    cases hout : (mutateParent targetNL S_best (swaps tStart 0) 0 kMut [S_best] evals).output with
    | some Sstar => rfl
    | none =>
      have hne :
          (mutateParent targetNL S_best (swaps tStart 0) 0 kMut [S_best] evals).finalPop ≠ [] := by
        intro hnil
        have hlen := mutateParent_length_ge targetNL S_best (swaps tStart 0) 0 kMut [S_best] evals
        rw [hnil, List.length_nil, List.length_singleton] at hlen
        omega
      cases hpop :
          (mutateParent targetNL S_best (swaps tStart 0) 0 kMut [S_best] evals).finalPop with
      | nil => exact absurd hpop hne
      | cons S₁ rest₁ =>
        exact ih (tStart + 1) S₁ rest₁ _

/-! ### 5. Unconditional Non-Degenerate Joint Witnesses (`3 × 3` and `8 × 8`) -/

/-- Unconditional concrete witness on `3 × 3` S-boxes: starting from the bijective S-box
`swapMutate cubicSBox3 0 (fun _ ↦ 1)` (distinct from `cubicSBox3`), `modifiedGA` finds a bijective
`3 × 3` S-box achieving optimal nonlinearity `2`, APN differential uniformity `2`, and algebraic
immunity `2` in `1` evaluation. -/
theorem modifiedGA_cubic3_witness :
    ∃ (pop₀ : List (SBox 3 3)) (swaps : ℕ → ℕ → ℕ → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
      (S_out : SBox 3 3),
      (∀ S ∈ pop₀, Function.Bijective S) ∧
      (modifiedGA 0 12 2 1 1 1 swaps pop₀).output = some S_out ∧
      (modifiedGA 0 12 2 1 1 1 swaps pop₀).evalCount = 1 ∧
      Function.Bijective S_out ∧
      2 ≤ nonlinearity S_out ∧
      differentialUniformity S_out = 2 ∧
      algebraicImmunity S_out = 2 := by
  let S₀ : SBox 3 3 := swapMutate cubicSBox3 0 (fun _ ↦ 1)
  let swaps : ℕ → ℕ → ℕ → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) := fun _ _ _ ↦ (0, fun _ ↦ 1)
  refine ⟨[S₀], swaps, cubicSBox3, ?_, ?_, ?_, cubicSBox3_bijective, ?_,
    cubicSBox3_differentialUniformity, cubicSBox3_algebraicImmunity⟩
  · intro S hS
    rw [List.mem_singleton.mp hS]
    exact (swapMutate_bijective_iff cubicSBox3 0 (fun _ ↦ 1)).mpr cubicSBox3_bijective
  · have hswap : swapMutate S₀ 0 (fun _ ↦ 1) = cubicSBox3 := swapMutate_involutive _ _ _
    have hnl : (2 : ℝ) ≤ nonlinearity cubicSBox3 := by rw [cubicSBox3_nonlinearity]
    have hdec : @decide ((2 : ℝ) ≤ nonlinearity cubicSBox3) (Classical.propDecidable _) = true :=
      decide_eq_true hnl
    simp [modifiedGA, modifiedGALoop, gaGeneration, eliteSelect, sortByBetter, insertByBetter,
      mutateElites, mutateParent, swaps, hswap, hdec]
  · have hswap : swapMutate S₀ 0 (fun _ ↦ 1) = cubicSBox3 := swapMutate_involutive _ _ _
    have hnl : (2 : ℝ) ≤ nonlinearity cubicSBox3 := by rw [cubicSBox3_nonlinearity]
    have hdec : @decide ((2 : ℝ) ≤ nonlinearity cubicSBox3) (Classical.propDecidable _) = true :=
      decide_eq_true hnl
    simp [modifiedGA, modifiedGALoop, gaGeneration, eliteSelect, sortByBetter, insertByBetter,
      mutateElites, mutateParent, swaps, hswap, hdec]
  · rw [cubicSBox3_nonlinearity]

/-- Unconditional intended-domain witness in the paper's `8 × 8` S-box regime (`GaloisField 2 8`
inversion S-box, `X = 0, R = 12`): exhibits a concrete bijective, balanced `8 × 8` S-box satisfying
`δ(S) ≤ 4`, `AI(S) ≤ 2`, `NL(S) ≤ 118`, and `0 ≤ whsPaperObjective S`. -/
theorem paper_eight_by_eight_witness :
    ∃ S : SBox 8 8,
      Function.Bijective S ∧
      IsBalanced S ∧
      differentialUniformity S ≤ 4 ∧
      algebraicImmunity S ≤ 2 ∧
      nonlinearity S ≤ 118 ∧
      0 ≤ whsPaperObjective S := by
  obtain ⟨e⟩ := exists_galoisField_linearEquiv 8 (by decide)
  exact ⟨invSBox e, invSBox_bijective e, invSBox_isBalanced e,
    invSBox_differentialUniformity_le_four e,
    invSBox_algebraicImmunity_le_two e,
    nonlinearity_le_118_of_isBalanced_eight (invSBox_isBalanced e),
    by rw [whsPaperObjective_eq]; exact whsObjective_nonneg (invSBox e) 0 12⟩

end Papers.arxiv_2407_03510

end
