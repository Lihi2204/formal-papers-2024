module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_08379.Defs
public import Papers.arxiv_2405_08379.MatrixSymmetries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregated Reflection Inequalities and Generalized Lexicographic Reduction

This module formalizes the simultaneous full-reflection linear inequality, its incompatibility
with lexicographic symmetry breaking, and the generalized linear-time lexicographic bound-reduction
algorithm for arbitrary signed permutations from Section 6.5 of Christopher Hojny,
*"Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Full-variable reflection & aggregated weight inequality** (`Papers.arxiv_2405_08379`):
  `fullReflection`, `reflAction_fullReflection_apply`, `reflAction_fullReflection`,
  `sum_fullRefl_ge_iff`, `exists_fullRefl_sum_ge`, `exists_lexGe_fullRefl_not_sum_ge`,
  `sum_ge_of_binary_lexGe_fullRefl_of_le_two`, `exists_lexGe_fullRefl_zero_not_sum_ge`.
- **Generalized lexicographic reduction for signed permutations** (`Papers.arxiv_2405_08379`):
  `reflLowerBound`, `reflUpperBound`, `reflLowerBound_le_reflAction`,
  `reflAction_le_reflUpperBound`, `ge_reflAction_of_prefix_eq_of_lexGe`,
  `lexReduction_infeasible_of_lt`, `lexReduction_strict_of_lt`, `BoundsForceEq`,
  `boundsForceEq_sound`, `lexReductionStepBounds`, `lexReduction_step_bounds`,
  `lexReduction_step_tight`, `lexReduction`, `lexReduction_sound`, `lexReduction_infeasible`,
  `lexReduction_fullReflection_two_tightens`.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 6.5 (`\label{sec:furthertechniques}`, Equation (5) `\label{eq:simpleRefl}`,
  lines 2719–2760): `fullReflection`, `reflAction_fullReflection_apply`, `sum_fullRefl_ge_iff`,
  `exists_fullRefl_sum_ge`, `exists_lexGe_fullRefl_not_sum_ge`,
  `sum_ge_of_binary_lexGe_fullRefl_of_le_two`, `exists_lexGe_fullRefl_zero_not_sum_ge`.
- Section 6.5 generalized lexicographic reduction (lines 2763–2808): `reflLowerBound`,
  `reflUpperBound`, `reflLowerBound_le_reflAction`, `reflAction_le_reflUpperBound`,
  `ge_reflAction_of_prefix_eq_of_lexGe`, `lexReduction_infeasible_of_lt`,
  `lexReduction_strict_of_lt`, `BoundsForceEq`, `lexReductionStepBounds`,
  `lexReduction_step_bounds`, `lexReduction_step_tight`, `lexReduction`, `lexReduction_sound`,
  `lexReduction_infeasible`, `lexReduction_fullReflection_two_tightens`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08379

section FullReflectionInequality

/-- The signed permutation `γ⋆` reflecting every coordinate simultaneously (`γ⋆(i) = -i`). -/
def fullReflection (n : ℕ) : SignedPerm n := ⟨1, fun _ ↦ true⟩

lemma fullReflection_def (n : ℕ) : fullReflection n = ⟨1, fun _ ↦ true⟩ := by rfl
@[simp, grind =] lemma fullReflection_perm (n : ℕ) : (fullReflection n).perm = 1 := by rfl
@[simp, grind =] lemma fullReflection_sign (n : ℕ) (k : Fin n) :
    (fullReflection n).sign k = true := by rfl

/-- `fullReflection n` is its own inverse in `SignedPerm n`. -/
@[simp, grind =] theorem fullReflection_inv (n : ℕ) :
    (fullReflection n)⁻¹ = fullReflection n := by ext k <;> simp

/-- `fullReflection n` is an involution in `SignedPerm n`. -/
@[simp, grind =] theorem fullReflection_mul_self (n : ℕ) :
    fullReflection n * fullReflection n = 1 := by ext k <;> simp

/-- Coordinatewise evaluation of `reflAction ξ (fullReflection n) x` yields `2 * ξ i - x i`. -/
@[grind =] theorem reflAction_fullReflection_apply {n : ℕ} (ξ x : Fin n → ℝ) (i : Fin n) :
    reflAction ξ (fullReflection n) x i = 2 * ξ i - x i := by
  rw [reflAction_apply]; simp only [fullReflection_inv, fullReflection_sign, ↓reduceIte,
    fullReflection_perm, Equiv.Perm.one_apply]; ring

/-- Function-level formula `reflAction ξ (fullReflection n) x = fun i ↦ 2 * ξ i - x i`. -/
theorem reflAction_fullReflection {n : ℕ} (ξ x : Fin n → ℝ) :
    reflAction ξ (fullReflection n) x = fun i ↦ 2 * ξ i - x i :=
  funext (reflAction_fullReflection_apply ξ x)

/-- Comparing the coordinate sum of `x` with the coordinate sum of its full reflection
`reflAction ξ (fullReflection n) x` is equivalent to `∑ i, ξ i ≤ ∑ i, x i`. -/
theorem sum_fullRefl_ge_iff {n : ℕ} (ξ x : Fin n → ℝ) :
    ∑ i : Fin n, reflAction ξ (fullReflection n) x i ≤ ∑ i : Fin n, x i ↔
      ∑ i : Fin n, ξ i ≤ ∑ i : Fin n, x i := by
  have hsum : ∑ i : Fin n, reflAction ξ (fullReflection n) x i =
      2 * ∑ i : Fin n, ξ i - ∑ i : Fin n, x i := by
    simp only [reflAction_fullReflection_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum]; constructor <;> intro h <;> linarith

/-- For every vector `x` and center `ξ`, either `x` or its full reflection
`reflAction ξ (fullReflection n) x` has coordinate sum at least `∑ i, ξ i`. -/
theorem exists_fullRefl_sum_ge {n : ℕ} (ξ x : Fin n → ℝ) :
    (∑ i : Fin n, ξ i ≤ ∑ i : Fin n, x i) ∨
      (∑ i : Fin n, ξ i ≤ ∑ i : Fin n, reflAction ξ (fullReflection n) x i) := by
  have hsum : ∑ i : Fin n, reflAction ξ (fullReflection n) x i =
      2 * ∑ i : Fin n, ξ i - ∑ i : Fin n, x i := by
    simp only [reflAction_fullReflection_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum]
  rcases le_or_gt (∑ i : Fin n, ξ i) (∑ i : Fin n, x i) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- For `3 ≤ n` on the binary domain `{0, 1}^n` with reflection center `ξ ≡ 1 / 2`, the first
unit vector `e^1 = (1, 0, ..., 0)` satisfies `LexGe e^1 (reflAction ξ (fullReflection n) e^1)`
while strictly violating the aggregated weight inequality `∑ i, ξ i ≤ ∑ i, e^1 i`. -/
theorem exists_lexGe_fullRefl_not_sum_ge {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : Fin n → ℝ,
      (∀ i, x i = 0 ∨ x i = 1) ∧ x = (fun i ↦ if i.val = 0 then (1 : ℝ) else 0) ∧
      LexGe x (reflAction (fun _ ↦ 1 / 2) (fullReflection n) x) ∧
      ∑ i : Fin n, x i < ∑ _i : Fin n, (1 / 2 : ℝ) := by
  let e1 : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else 0; have hn0 : 0 < n := by omega
  refine ⟨e1, fun i ↦ by by_cases h : i.val = 0 <;> simp [e1, h], rfl,
    lexGe_of_lexGt (lexGt_iff.mpr
      ⟨⟨0, hn0⟩, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by norm_num [e1]⟩), ?_⟩
  have hsum_e1 : ∑ i : Fin n, e1 i = 1 := by
    have heq : (∑ i : Fin n, e1 i) = ∑ i ∈ ({⟨0, hn0⟩} : Finset (Fin n)), e1 i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hne : i.val ≠ 0 := fun hv ↦ hi (Finset.mem_singleton.mpr (Fin.ext hv))
        simp [e1, hne]).symm
    rw [heq, Finset.sum_singleton]; simp [e1]
  have hsum_half : (∑ _i : Fin n, (1 / 2 : ℝ)) = (n : ℝ) * (1 / 2 : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_e1, hsum_half]; linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

/-- Sharpness of the threshold `3 ≤ n` on `{0, 1}^n`: when `n ≤ 2`, every binary vector
`x : Fin n → ℝ` satisfying `LexGe x (reflAction (fun _ ↦ 1 / 2) (fullReflection n) x)` also
satisfies `∑ _i, (1 / 2) ≤ ∑ i, x i`. -/
theorem sum_ge_of_binary_lexGe_fullRefl_of_le_two {n : ℕ} (hn : n ≤ 2) {x : Fin n → ℝ}
    (hbin : ∀ i, x i = 0 ∨ x i = 1)
    (hlex : LexGe x (reflAction (fun _ ↦ 1 / 2) (fullReflection n) x)) :
    ∑ _i : Fin n, (1 / 2 : ℝ) ≤ ∑ i : Fin n, x i := by
  match n with
  | 0 => simp
  | 1 =>
    have h0 := lexGe_zero_le (by decide : 0 < 1) hlex
    simp only [reflAction_fullReflection_apply, Fin.sum_univ_one] at h0 ⊢
    change 2 * (1 / 2) - x 0 ≤ x 0 at h0; linarith
  | 2 =>
    have h0 := lexGe_zero_le (by decide : 0 < 2) hlex
    simp only [reflAction_fullReflection_apply] at h0
    have hx0 : x ⟨0, by decide⟩ = 1 := by rcases hbin ⟨0, by decide⟩ with h | h <;> linarith
    have hx1 : 0 ≤ x ⟨1, by decide⟩ := by rcases hbin ⟨1, by decide⟩ with h | h <;> linarith
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change (1 / 2 : ℝ) + 1 / 2 ≤ x ⟨0, by decide⟩ + x ⟨1, by decide⟩; linarith
  | _ + 3 => omega

/-- Origin-centered incompatibility for `2 ≤ n`: there exists `x : Fin n → ℝ` satisfying
`LexGe x (reflAction 0 (fullReflection n) x)` while `∑ i, x i < 0`. -/
theorem exists_lexGe_fullRefl_zero_not_sum_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, LexGe x (reflAction 0 (fullReflection n) x) ∧ ∑ i : Fin n, x i < 0 := by
  let v : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -2 else 0
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  refine ⟨v, lexGe_of_lexGt (lexGt_iff.mpr
    ⟨⟨0, hn0⟩, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by norm_num [v]⟩), ?_⟩
  let S : Finset (Fin n) := {⟨0, hn0⟩, ⟨1, hn1⟩}
  have hsub : (∑ i : Fin n, v i) = ∑ i ∈ S, v i :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      have h0 : i.val ≠ 0 := fun hv ↦
        hi (Finset.mem_insert.mpr (Or.inl (Fin.ext (hv : i.val = (⟨0, hn0⟩ : Fin n).val))))
      have h1 : i.val ≠ 1 := fun hv ↦
        hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (Fin.ext (hv : i.val = (⟨1, hn1⟩ : Fin n).val)))))
      simp [v, h0, h1]).symm
  rw [hsub, Finset.sum_pair (ne_of_lt (Fin.lt_def.mpr Nat.zero_lt_one))]; norm_num [v]

end FullReflectionInequality

section LexicographicReduction

/-- Coordinatewise lower bound on `reflAction ξ γ x i` induced by box bounds `l ≤ x ≤ u`. -/
def reflLowerBound {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n) (l u : Fin n → ℝ) (i : Fin n) : ℝ :=
  if γ⁻¹.sign i then ξ i - (u (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))
  else ξ i + (l (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))

lemma reflLowerBound_def {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n) (l u : Fin n → ℝ)
    (i : Fin n) : reflLowerBound ξ γ l u i =
      if γ⁻¹.sign i then ξ i - (u (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))
      else ξ i + (l (γ⁻¹.perm i) - ξ (γ⁻¹.perm i)) := by rfl

/-- Coordinatewise upper bound on `reflAction ξ γ x i` induced by box bounds `l ≤ x ≤ u`. -/
def reflUpperBound {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n) (l u : Fin n → ℝ) (i : Fin n) : ℝ :=
  if γ⁻¹.sign i then ξ i - (l (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))
  else ξ i + (u (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))

lemma reflUpperBound_def {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n) (l u : Fin n → ℝ)
    (i : Fin n) : reflUpperBound ξ γ l u i =
      if γ⁻¹.sign i then ξ i - (l (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))
      else ξ i + (u (γ⁻¹.perm i) - ξ (γ⁻¹.perm i)) := by rfl

/-- Soundness of `reflLowerBound`: `reflLowerBound ξ γ l u i ≤ reflAction ξ γ x i` whenever
`l (γ⁻¹.perm i) ≤ x (γ⁻¹.perm i) ≤ u (γ⁻¹.perm i)`. -/
theorem reflLowerBound_le_reflAction {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} {i : Fin n}
    (hx : l (γ⁻¹.perm i) ≤ x (γ⁻¹.perm i) ∧ x (γ⁻¹.perm i) ≤ u (γ⁻¹.perm i)) :
    reflLowerBound ξ γ l u i ≤ reflAction ξ γ x i := by
  rw [reflLowerBound_def, reflAction_apply]
  cases γ⁻¹.sign i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- Soundness of `reflUpperBound`: `reflAction ξ γ x i ≤ reflUpperBound ξ γ l u i` whenever
`l (γ⁻¹.perm i) ≤ x (γ⁻¹.perm i) ≤ u (γ⁻¹.perm i)`. -/
theorem reflAction_le_reflUpperBound {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} {i : Fin n}
    (hx : l (γ⁻¹.perm i) ≤ x (γ⁻¹.perm i) ∧ x (γ⁻¹.perm i) ≤ u (γ⁻¹.perm i)) :
    reflAction ξ γ x i ≤ reflUpperBound ξ γ l u i := by
  rw [reflUpperBound_def, reflAction_apply]
  cases γ⁻¹.sign i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- Prefix-agreement observation for lexicographic reduction: if `x j = reflAction ξ γ x j` for
all `j < i` and `LexGe x (reflAction ξ γ x)`, then `reflAction ξ γ x i ≤ x i`. -/
theorem ge_reflAction_of_prefix_eq_of_lexGe {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {x : Fin n → ℝ} {i : Fin n} (hpref : ∀ j : Fin n, j < i → x j = reflAction ξ γ x j)
    (hlex : LexGe x (reflAction ξ γ x)) : reflAction ξ γ x i ≤ x i :=
  lexGe_iff_forall_le.mp hlex i hpref

/-- Infeasibility criterion for lexicographic reduction: if `x ∈ [l, u]` agrees with
`reflAction ξ γ x` on `< i` and the variable bounds force `x i < reflAction ξ γ x i`, then `x`
cannot satisfy `LexGe x (reflAction ξ γ x)`. -/
theorem lexReduction_infeasible_of_lt {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} {i : Fin n} (hx : ∀ k, l k ≤ x k ∧ x k ≤ u k)
    (hpref : ∀ j : Fin n, j < i → x j = reflAction ξ γ x j)
    (hlt : u i < reflLowerBound ξ γ l u i ∨
      (γ⁻¹.perm i = i ∧ γ⁻¹.sign i = true ∧ u i < ξ i)) :
    ¬ LexGe x (reflAction ξ γ x) := by
  intro hlex; have hge := ge_reflAction_of_prefix_eq_of_lexGe hpref hlex
  rcases hlt with h | ⟨hp, hs, hξ⟩
  · linarith [reflLowerBound_le_reflAction (ξ := ξ) (γ := γ) (hx (γ⁻¹.perm i)), (hx i).2]
  · rw [reflAction_apply, hp, hs] at hge; simp only [↓reduceIte] at hge; linarith [(hx i).2]

/-- Early-termination criterion for lexicographic reduction: if `x ∈ [l, u]` agrees with
`reflAction ξ γ x` on `< i` and the variable bounds force `reflAction ξ γ x i < x i`, then `x`
strictly satisfies `LexGt x (reflAction ξ γ x)`. -/
theorem lexReduction_strict_of_lt {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} {i : Fin n} (hx : ∀ k, l k ≤ x k ∧ x k ≤ u k)
    (hpref : ∀ j : Fin n, j < i → x j = reflAction ξ γ x j)
    (hlt : reflUpperBound ξ γ l u i < l i ∨
      (γ⁻¹.perm i = i ∧ γ⁻¹.sign i = true ∧ ξ i < l i)) :
    LexGt x (reflAction ξ γ x) := by
  rw [lexGt_iff]; refine ⟨i, hpref, ?_⟩
  rcases hlt with h | ⟨hp, hs, hξ⟩
  · linarith [reflAction_le_reflUpperBound (ξ := ξ) (γ := γ) (hx (γ⁻¹.perm i)), (hx i).1]
  · rw [reflAction_apply, hp, hs]; simp only [↓reduceIte]; linarith [(hx i).1]

/-- Bound-based sufficient condition guaranteeing `x j = reflAction ξ γ x j` for every
`x ∈ [l, u]`. -/
def BoundsForceEq {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n) (l u : Fin n → ℝ) (j : Fin n) :
    Prop :=
  (γ⁻¹.perm j = j ∧ γ⁻¹.sign j = false) ∨
    (l j = u j ∧ reflLowerBound ξ γ l u j = u j ∧ reflUpperBound ξ γ l u j = l j)

lemma boundsForceEq_def {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n) (l u : Fin n → ℝ)
    (j : Fin n) : BoundsForceEq ξ γ l u j =
      ((γ⁻¹.perm j = j ∧ γ⁻¹.sign j = false) ∨
        (l j = u j ∧ reflLowerBound ξ γ l u j = u j ∧ reflUpperBound ξ γ l u j = l j)) := by rfl

/-- Classical decidability instance for `BoundsForceEq`. -/
noncomputable instance instDecidableBoundsForceEq {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n)
    (l u : Fin n → ℝ) (j : Fin n) : Decidable (BoundsForceEq ξ γ l u j) :=
  inferInstanceAs (Decidable ((γ⁻¹.perm j = j ∧ γ⁻¹.sign j = false) ∨
    (l j = u j ∧ reflLowerBound ξ γ l u j = u j ∧ reflUpperBound ξ γ l u j = l j)))

/-- If `BoundsForceEq ξ γ l u j` holds, then every `x ∈ [l, u]` satisfies
`x j = reflAction ξ γ x j`. -/
theorem boundsForceEq_sound {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} {j : Fin n} (hx : ∀ k, l k ≤ x k ∧ x k ≤ u k)
    (hbf : BoundsForceEq ξ γ l u j) : x j = reflAction ξ γ x j := by
  rcases hbf with ⟨hp, hs⟩ | ⟨hlu, hlb, hub⟩
  · rw [reflAction_apply, hp, hs]; simp
  · have hxj : x j = l j := le_antisymm ((hx j).2.trans_eq hlu.symm) (hx j).1
    have hlb_le := reflLowerBound_le_reflAction (ξ := ξ) (γ := γ) (hx (γ⁻¹.perm j))
    have hub_ge := reflAction_le_reflUpperBound (ξ := ξ) (γ := γ) (hx (γ⁻¹.perm j))
    rw [hlb, ← hlu] at hlb_le; rw [hub] at hub_ge; rw [hxj]; exact (le_antisymm hub_ge hlb_le).symm

private lemma boundsForceEq_of_tighten {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l₁ u₁ l₂ u₂ x : Fin n → ℝ} {j : Fin n}
    (hx₁ : ∀ k, l₁ k ≤ x k ∧ x k ≤ u₁ k) (hx₂ : ∀ k, l₂ k ≤ x k ∧ x k ≤ u₂ k)
    (hmono : ∀ k, l₁ k ≤ l₂ k ∧ u₂ k ≤ u₁ k) (hbf : BoundsForceEq ξ γ l₁ u₁ j) :
    BoundsForceEq ξ γ l₂ u₂ j := by
  rcases hbf with ⟨hp, hs⟩ | ⟨hlu, hlb, hub⟩
  · exact Or.inl ⟨hp, hs⟩
  · have hlu₂ : l₂ j = u₂ j := by linarith [(hx₂ j).1, (hx₂ j).2, (hmono j).1, (hmono j).2]
    have hlb_le := reflLowerBound_le_reflAction (ξ := ξ) (γ := γ) (hx₂ (γ⁻¹.perm j))
    have hub_ge := reflAction_le_reflUpperBound (ξ := ξ) (γ := γ) (hx₂ (γ⁻¹.perm j))
    have hperm := hmono (γ⁻¹.perm j)
    have hlb_mono : reflLowerBound ξ γ l₁ u₁ j ≤ reflLowerBound ξ γ l₂ u₂ j := by
      rw [reflLowerBound_def, reflLowerBound_def]
      cases γ⁻¹.sign j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    have hub_mono : reflUpperBound ξ γ l₂ u₂ j ≤ reflUpperBound ξ γ l₁ u₁ j := by
      rw [reflUpperBound_def, reflUpperBound_def]
      cases γ⁻¹.sign j <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    have hx_eq : reflAction ξ γ x j = x j :=
      (boundsForceEq_sound hx₁ (Or.inr ⟨hlu, hlb, hub⟩)).symm
    exact Or.inr ⟨hlu₂, by linarith [(hx₂ j).1, (hx₂ j).2, (hmono j).1, (hmono j).2],
      by linarith [(hx₂ j).1, (hx₂ j).2, (hmono j).1, (hmono j).2]⟩

private noncomputable def lexReductionStepL1 {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n)
    (l u : Fin n → ℝ) (i k : Fin n) : ℝ :=
  if k = i then
    max (l i) (if γ⁻¹.perm i = i ∧ γ⁻¹.sign i = true then ξ i else reflLowerBound ξ γ l u i)
  else l k

/-- Single-coordinate bound tightening operator for lexicographic reduction at coordinate `i`:
strengthens `l i` using `reflLowerBound` (or `ξ i` when `γ⁻¹(i) = -i`) and strengthens the
corresponding bound on `γ⁻¹.perm i` induced by `x i ≤ u i`. -/
noncomputable def lexReductionStepBounds {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n)
    (l u : Fin n → ℝ) (i : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  let j := γ⁻¹.perm i; let l₁ := lexReductionStepL1 ξ γ l u i
  (fun k ↦ if γ⁻¹.sign i = true ∧ k = j then max (l₁ k) (ξ j - (u i - ξ i)) else l₁ k,
   fun k ↦ if γ⁻¹.sign i = false ∧ k = j then min (u k) (ξ j + (u i - ξ i)) else u k)

/-- Soundness and monotonicity of `lexReductionStepBounds`: whenever `x ∈ [l, u]` satisfies
`reflAction ξ γ x i ≤ x i`, the tightened bounds `(l', u')` satisfy `l ≤ l' ≤ x ≤ u' ≤ u` as
well as `reflLowerBound ξ γ l u i ≤ l' i`. -/
theorem lexReduction_step_bounds {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} {i : Fin n}
    (hx : ∀ k, l k ≤ x k ∧ x k ≤ u k) (hstep : reflAction ξ γ x i ≤ x i) :
    let (l', u') := lexReductionStepBounds ξ γ l u i
    (∀ k, l' k ≤ x k ∧ x k ≤ u' k) ∧
      (∀ k, l k ≤ l' k ∧ u' k ≤ u k) ∧ reflLowerBound ξ γ l u i ≤ l' i := by
  have hl₁_mono : ∀ k, l k ≤ lexReductionStepL1 ξ γ l u i k := fun k ↦ by
    dsimp only [lexReductionStepL1]; by_cases hk : k = i
    · subst hk; simp only [↓reduceIte]; exact le_max_left _ _
    · simp only [hk, ↓reduceIte]; exact le_rfl
  have hl₁_le_x : ∀ k, lexReductionStepL1 ξ γ l u i k ≤ x k := fun k ↦ by
    dsimp only [lexReductionStepL1]; split_ifs with hk hself
    · subst hk; rw [max_le_iff]; refine ⟨(hx k).1, ?_⟩
      rw [reflAction_apply, hself.1, hself.2] at hstep; simp only [↓reduceIte] at hstep; linarith
    · subst hk; exact max_le (hx k).1
        ((reflLowerBound_le_reflAction (ξ := ξ) (γ := γ) (hx (γ⁻¹.perm k))).trans hstep)
    · exact (hx k).1
  dsimp only [lexReductionStepBounds]
  refine ⟨fun k ↦ ⟨?_, ?_⟩, fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · split_ifs with hsk
    · rcases hsk with ⟨hs, rfl⟩; rw [max_le_iff]; refine ⟨hl₁_le_x _, ?_⟩
      rw [reflAction_apply, hs] at hstep; simp only [↓reduceIte] at hstep; linarith [(hx i).2]
    · exact hl₁_le_x k
  · split_ifs with hsk
    · rcases hsk with ⟨hs, rfl⟩; rw [le_min_iff]; refine ⟨(hx _).2, ?_⟩
      rw [reflAction_apply, hs] at hstep; simp only [↓reduceIte, Bool.false_eq_true] at hstep
      linarith [(hx i).2]
    · exact (hx k).2
  · split_ifs <;> [exact (hl₁_mono k).trans (le_max_left _ _); exact hl₁_mono k]
  · split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  · have hlb_le_l₁ : reflLowerBound ξ γ l u i ≤ lexReductionStepL1 ξ γ l u i i := by
      dsimp only [lexReductionStepL1]; simp only [↓reduceIte]; refine le_trans ?_ (le_max_right _ _)
      split_ifs with hself
      · rw [reflLowerBound_def, hself.1, hself.2]; simp only [↓reduceIte]
        rw [reflAction_apply, hself.1, hself.2] at hstep; simp only [↓reduceIte] at hstep
        linarith [(hx i).2]
      · exact le_rfl
    split_ifs <;> [exact hlb_le_l₁.trans (le_max_left _ _); exact hlb_le_l₁]

/-- Componentwise tightness of `lexReductionStepBounds`: whenever `l ≤ u` and
`reflLowerBound ξ γ l u i ≤ u i`, every coordinate's updated lower bound `l' k` and upper bound
`u' k` in `(l', u') := lexReductionStepBounds ξ γ l u i` is attained by a vector `x ∈ [l, u]`
satisfying `reflAction ξ γ x i ≤ x i`. -/
theorem lexReduction_step_tight {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u : Fin n → ℝ} {i : Fin n} (hlu : ∀ m, l m ≤ u m)
    (hfeas : reflLowerBound ξ γ l u i ≤ u i) (k : Fin n) :
    let (l', u') := lexReductionStepBounds ξ γ l u i
    (∃ x : Fin n → ℝ, (∀ m, l m ≤ x m ∧ x m ≤ u m) ∧ reflAction ξ γ x i ≤ x i ∧ x k = l' k) ∧
    (∃ x : Fin n → ℝ, (∀ m, l m ≤ x m ∧ x m ≤ u m) ∧ reflAction ξ γ x i ≤ x i ∧ x k = u' k) := by
  dsimp only; let lu' := lexReductionStepBounds ξ γ l u i
  change (∃ x, (∀ m, l m ≤ x m ∧ x m ≤ u m) ∧ reflAction ξ γ x i ≤ x i ∧ x k = lu'.1 k) ∧
    (∃ x, (∀ m, l m ≤ x m ∧ x m ≤ u m) ∧ reflAction ξ γ x i ≤ x i ∧ x k = lu'.2 k)
  cases hs : γ⁻¹.sign i
  · have hfeas' : ξ i + (l (γ⁻¹.perm i) - ξ (γ⁻¹.perm i)) ≤ u i := by
      simpa [reflLowerBound_def, hs] using hfeas
    refine ⟨⟨lu'.1, fun m ↦ ?_, ?_, rfl⟩, ⟨lu'.2, fun m ↦ ?_, ?_, rfl⟩⟩
    · dsimp only [lu', lexReductionStepBounds, lexReductionStepL1]
      simp only [hs, Bool.false_eq_true, false_and, ↓reduceIte, and_false, reflLowerBound_def]
      split_ifs with hm
      · subst hm; exact ⟨le_max_left _ _, max_le (hlu m) hfeas'⟩
      · exact ⟨le_rfl, hlu m⟩
    · rw [reflAction_apply, hs]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      dsimp only [lu', lexReductionStepBounds, lexReductionStepL1]
      simp only [hs, Bool.false_eq_true, false_and, ↓reduceIte, and_false, reflLowerBound_def]
      by_cases hji : γ⁻¹.perm i = i
      · rw [hji]; simp only [↓reduceIte]; linarith [le_max_left (l i) (ξ i + (l i - ξ i))]
      · simp only [hji, ↓reduceIte, le_max_right]
    · dsimp only [lu', lexReductionStepBounds]; simp only [hs, true_and]; split_ifs with hm
      · subst hm; exact ⟨le_min (hlu _) (by linarith), min_le_left _ _⟩
      · exact ⟨hlu m, le_rfl⟩
    · rw [reflAction_apply, hs]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      dsimp only [lu', lexReductionStepBounds]; simp only [hs, true_and]
      by_cases hji : γ⁻¹.perm i = i
      · rw [hji]; simp
      · simp only [Ne.symm hji, ↓reduceIte]
        linarith [min_le_right (u (γ⁻¹.perm i)) (ξ (γ⁻¹.perm i) + (u i - ξ i))]
  · by_cases hji : γ⁻¹.perm i = i
    · have hξu : ξ i ≤ u i := by
        rw [reflLowerBound_def, hji, hs] at hfeas; simp only [↓reduceIte] at hfeas; linarith
      refine ⟨⟨lu'.1, fun m ↦ ?_, ?_, rfl⟩, ⟨lu'.2, fun m ↦ ?_, ?_, rfl⟩⟩
      · dsimp only [lu', lexReductionStepBounds, lexReductionStepL1]
        simp only [hs, true_and, hji, and_self]; split_ifs with hm
        · subst hm; exact ⟨(le_max_left _ _).trans (le_max_left _ _),
            max_le (max_le (hlu m) hξu) (by linarith)⟩
        · exact ⟨le_rfl, hlu m⟩
      · rw [reflAction_apply, hji, hs]; dsimp only [lu', lexReductionStepBounds, lexReductionStepL1]
        simp only [hs, hji, and_self, ↓reduceIte]
        linarith [(le_max_right (l i) (ξ i)).trans
          (le_max_left (max (l i) (ξ i)) (ξ i - (u i - ξ i)))]
      · dsimp only [lu', lexReductionStepBounds]
        simp only [hs, Bool.true_eq_false, false_and, ↓reduceIte]; exact ⟨hlu m, le_rfl⟩
      · rw [reflAction_apply, hji, hs]; dsimp only [lu', lexReductionStepBounds]
        simp only [hs, Bool.true_eq_false, false_and, ↓reduceIte]; linarith
    · have hfeas' : ξ i - (u (γ⁻¹.perm i) - ξ (γ⁻¹.perm i)) ≤ u i := by
        simpa [reflLowerBound_def, hs] using hfeas
      have hl'_i : lu'.1 i = max (l i) (ξ i - (u (γ⁻¹.perm i) - ξ (γ⁻¹.perm i))) := by
        dsimp only [lu', lexReductionStepBounds, lexReductionStepL1]
        simp only [hs, true_and, Ne.symm hji, ↓reduceIte, hji, false_and, reflLowerBound_def]
      have hl'_j : lu'.1 (γ⁻¹.perm i) = max (l (γ⁻¹.perm i)) (ξ (γ⁻¹.perm i) - (u i - ξ i)) := by
        dsimp only [lu', lexReductionStepBounds, lexReductionStepL1]
        simp only [hs, true_and, ↓reduceIte, hji]
      have hl'_other : ∀ m, m ≠ i → m ≠ γ⁻¹.perm i → lu'.1 m = l m := fun m hmi hmj ↦ by
        dsimp only [lu', lexReductionStepBounds, lexReductionStepL1]
        simp only [hs, true_and, hmj, ↓reduceIte, hmi]
      have hu'_eq : ∀ m, lu'.2 m = u m := fun m ↦ by
        dsimp only [lu', lexReductionStepBounds]
        simp only [hs, Bool.true_eq_false, false_and, ↓reduceIte]
      let x₁ : Fin n → ℝ := fun m ↦ if m = γ⁻¹.perm i then u m else lu'.1 m
      let x₂ : Fin n → ℝ := fun m ↦ if m = γ⁻¹.perm i then lu'.1 m else u m
      have hx₁_mem : ∀ m, l m ≤ x₁ m ∧ x₁ m ≤ u m := fun m ↦ by
        dsimp only [x₁]; split_ifs with hmj
        · exact ⟨hlu m, le_rfl⟩
        · by_cases hmi : m = i
          · subst hmi; rw [hl'_i]; exact ⟨le_max_left _ _, max_le (hlu m) hfeas'⟩
          · rw [hl'_other m hmi hmj]; exact ⟨le_rfl, hlu m⟩
      have hx₁_step : reflAction ξ γ x₁ i ≤ x₁ i := by
        rw [reflAction_apply, hs]; simp only [x₁, Ne.symm hji, ↓reduceIte, hl'_i]
        linarith [le_max_right (l i) (ξ i - (u (γ⁻¹.perm i) - ξ (γ⁻¹.perm i)))]
      have hx₂_mem : ∀ m, l m ≤ x₂ m ∧ x₂ m ≤ u m := fun m ↦ by
        dsimp only [x₂]; split_ifs with hmj
        · subst hmj; rw [hl'_j]; exact ⟨le_max_left _ _, max_le (hlu _) (by linarith)⟩
        · exact ⟨hlu m, le_rfl⟩
      have hx₂_step : reflAction ξ γ x₂ i ≤ x₂ i := by
        rw [reflAction_apply, hs]; simp only [x₂, Ne.symm hji, ↓reduceIte, hl'_j]
        linarith [le_max_right (l (γ⁻¹.perm i)) (ξ (γ⁻¹.perm i) - (u i - ξ i))]
      by_cases hkj : k = γ⁻¹.perm i
      · subst hkj
        exact ⟨⟨x₂, hx₂_mem, hx₂_step, by simp only [x₂, ↓reduceIte]⟩,
          ⟨x₁, hx₁_mem, hx₁_step, by rw [hu'_eq]; simp only [x₁, ↓reduceIte]⟩⟩
      · exact ⟨⟨x₁, hx₁_mem, hx₁_step, by simp only [x₁, hkj, ↓reduceIte]⟩,
          ⟨x₂, hx₂_mem, hx₂_step, by rw [hu'_eq]; simp only [x₂, hkj, ↓reduceIte]⟩⟩

private noncomputable def lexReductionLoop {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ) → Option (Bool × (Fin n → ℝ) × (Fin n → ℝ))
  | 0, lu => some (true, lu.1, lu.2)
  | k + 1, lu =>
    match lexReductionLoop ξ γ k lu with
    | none => none
    | some (false, l, u) => some (false, l, u)
    | some (true, l, u) =>
      if hk : k < n then
        let i : Fin n := ⟨k, hk⟩
        if u i < reflLowerBound ξ γ l u i ∨
            (γ⁻¹.perm i = i ∧ γ⁻¹.sign i = true ∧ u i < ξ i) then none
        else if reflUpperBound ξ γ l u i < l i ∨
            (γ⁻¹.perm i = i ∧ γ⁻¹.sign i = true ∧ ξ i < l i) then some (false, l, u)
        else
          let lu' := lexReductionStepBounds ξ γ l u i
          if ∃ m : Fin n, lu'.2 m < lu'.1 m then none
          else some (decide (BoundsForceEq ξ γ lu'.1 lu'.2 i), lu'.1, lu'.2)
      else some (false, l, u)

/-- Linear-time lexicographic reduction algorithm for a signed permutation `γ` centered at `ξ`
on initial variable bounds `(l, u)`. Returns `none` when infeasibility with respect to
`x ≥_lex reflAction ξ γ x` is detected, or `some (l', u')` with tightened valid bounds. -/
noncomputable def lexReduction {n : ℕ} (ξ : Fin n → ℝ) (γ : SignedPerm n)
    (l u : Fin n → ℝ) : Option ((Fin n → ℝ) × (Fin n → ℝ)) :=
  match lexReductionLoop ξ γ n (l, u) with
  | none => none
  | some (_, l', u') => some (l', u')

private theorem lexReductionLoop_sound {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} (hx : ∀ k, l k ≤ x k ∧ x k ≤ u k)
    (hlex : LexGe x (reflAction ξ γ x)) (m : ℕ) :
    match lexReductionLoop ξ γ m (l, u) with
    | none => False
    | some (false, l', u') =>
        (∀ k, l' k ≤ x k ∧ x k ≤ u' k) ∧ (∀ k, l k ≤ l' k ∧ u' k ≤ u k)
    | some (true, l', u') =>
        (∀ k, l' k ≤ x k ∧ x k ≤ u' k) ∧ (∀ k, l k ≤ l' k ∧ u' k ≤ u k) ∧
        (∀ j : Fin n, j.val < m → BoundsForceEq ξ γ l' u' j) := by
  induction m with
  | zero =>
    simp only [lexReductionLoop]
    exact ⟨hx, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    simp only [lexReductionLoop]; cases hst : lexReductionLoop ξ γ m (l, u) with
    | none => rw [hst] at ih; exact ih
    | some st =>
      rcases st with ⟨act, l₁, u₁⟩; cases act
      · rw [hst] at ih; exact ih
      · rw [hst] at ih; obtain ⟨hx₁, hmono₁, hbf₁⟩ := ih
        by_cases hm : m < n
        · simp only [hm, ↓reduceDIte]; let i : Fin n := ⟨m, hm⟩
          have hpref : ∀ j : Fin n, j < i → x j = reflAction ξ γ x j := fun j hj ↦
            boundsForceEq_sound hx₁ (hbf₁ j hj)
          split_ifs with hinf hstop hno
          · exact absurd hlex (lexReduction_infeasible_of_lt hx₁ hpref hinf)
          · exact ⟨hx₁, hmono₁⟩
          · obtain ⟨hx₂, _, _⟩ :=
              lexReduction_step_bounds hx₁ (ge_reflAction_of_prefix_eq_of_lexGe hpref hlex)
            obtain ⟨r, hr⟩ := hno; exact not_lt_of_ge ((hx₂ r).1.trans (hx₂ r).2) hr
          · obtain ⟨hx₂, hmono₂, _⟩ :=
              lexReduction_step_bounds hx₁ (ge_reflAction_of_prefix_eq_of_lexGe hpref hlex)
            have hmono_full : ∀ k, l k ≤ (lexReductionStepBounds ξ γ l₁ u₁ i).1 k ∧
                (lexReductionStepBounds ξ γ l₁ u₁ i).2 k ≤ u k := fun k ↦
              ⟨(hmono₁ k).1.trans (hmono₂ k).1, (hmono₂ k).2.trans (hmono₁ k).2⟩
            by_cases hbf_i : BoundsForceEq ξ γ
                (lexReductionStepBounds ξ γ l₁ u₁ i).1 (lexReductionStepBounds ξ γ l₁ u₁ i).2 i
            · rw [decide_eq_true hbf_i]; refine ⟨hx₂, hmono_full, fun j hj ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
              · exact boundsForceEq_of_tighten hx₁ hx₂ hmono₂ (hbf₁ j hj_lt)
              · obtain rfl : j = i := Fin.ext hj_eq; exact hbf_i
            · rw [decide_eq_false hbf_i]; exact ⟨hx₂, hmono_full⟩
        · simp only [hm, ↓reduceDIte]; exact ⟨hx₁, hmono₁⟩

/-- Soundness of `lexReduction`: for every `x ∈ [l, u]` satisfying `LexGe x (reflAction ξ γ x)`,
`lexReduction ξ γ l u` does not report infeasibility and produces tightened bounds `(l', u')`
satisfying `l ≤ l' ≤ x ≤ u' ≤ u`. -/
theorem lexReduction_sound {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u x : Fin n → ℝ} (hx : ∀ k, l k ≤ x k ∧ x k ≤ u k)
    (hlex : LexGe x (reflAction ξ γ x)) :
    ∃ l' u', lexReduction ξ γ l u = some (l', u') ∧
      (∀ k, l' k ≤ x k ∧ x k ≤ u' k) ∧ (∀ k, l k ≤ l' k ∧ u' k ≤ u k) := by
  have hsound := lexReductionLoop_sound hx hlex n; dsimp only [lexReduction]
  cases hloop : lexReductionLoop ξ γ n (l, u) with
  | none => rw [hloop] at hsound; exact absurd hsound id
  | some st =>
    rcases st with ⟨act, l', u'⟩; cases act <;> rw [hloop] at hsound
    · exact ⟨l', u', rfl, hsound⟩
    · exact ⟨l', u', rfl, hsound.1, hsound.2.1⟩

/-- If `lexReduction ξ γ l u` returns `none`, then no `x ∈ [l, u]` satisfies
`LexGe x (reflAction ξ γ x)`. -/
theorem lexReduction_infeasible {n : ℕ} {ξ : Fin n → ℝ} {γ : SignedPerm n}
    {l u : Fin n → ℝ} (hnone : lexReduction ξ γ l u = none) :
    ¬ ∃ x : Fin n → ℝ, (∀ k, l k ≤ x k ∧ x k ≤ u k) ∧ LexGe x (reflAction ξ γ x) := by
  rintro ⟨x, hx, hlex⟩; obtain ⟨_, _, hsome, _⟩ := lexReduction_sound hx hlex; simp [hnone] at hsome

/-- Concrete strict bound-tightening witness: on `[-1, 1]^2` with origin center `0` and
`fullReflection 2`, `lexReduction` returns tightened bounds `(l', u')` raising `l' 0` strictly
from `-1` to `0` while keeping `l' 1 = -1` and `u' = (1, 1)`. -/
theorem lexReduction_fullReflection_two_tightens :
    ∃ l' u' : Fin 2 → ℝ,
      lexReduction 0 (fullReflection 2) (fun _ ↦ -1) (fun _ ↦ 1) = some (l', u') ∧
      l' 0 = 0 ∧ l' 1 = -1 ∧ u' 0 = 1 ∧ u' 1 = 1 ∧ (-1 : ℝ) < l' 0 := by
  let lu₁ := lexReductionStepBounds (0 : Fin 2 → ℝ) (fullReflection 2) (fun _ ↦ -1) (fun _ ↦ 1) 0
  have hl0 : lu₁.1 0 = 0 := by
    dsimp only [lu₁, lexReductionStepBounds, lexReductionStepL1]; norm_num
  have hl1 : lu₁.1 1 = -1 := by
    dsimp only [lu₁, lexReductionStepBounds, lexReductionStepL1]
    simp [show (1 : Fin 2) ≠ 0 by decide]
  have hu : ∀ m : Fin 2, lu₁.2 m = 1 := fun m ↦ by dsimp only [lu₁, lexReductionStepBounds]; simp
  have hno_empty : ¬ ∃ m : Fin 2, lu₁.2 m < lu₁.1 m := by
    rintro ⟨m, hm⟩; fin_cases m
    · change lu₁.2 0 < lu₁.1 0 at hm; rw [hl0, hu 0] at hm; norm_num at hm
    · change lu₁.2 1 < lu₁.1 1 at hm; rw [hl1, hu 1] at hm; norm_num at hm
  have hnot_bf : ¬ BoundsForceEq 0 (fullReflection 2) lu₁.1 lu₁.2 0 := by
    rw [boundsForceEq_def]; rintro (⟨_, hs⟩ | ⟨hlu_eq, _, _⟩)
    · simp at hs
    · rw [hl0, hu 0] at hlu_eq; norm_num at hlu_eq
  have hstep1 : lexReductionLoop 0 (fullReflection 2) 1 (fun _ ↦ -1, fun _ ↦ 1) =
      some (false, lu₁.1, lu₁.2) := by
    dsimp only [lexReductionLoop]; simp only [show (0 : ℕ) < 2 by decide, ↓reduceDIte]
    split_ifs with h1 h2 h3
    · exfalso; rcases h1 with h1 | ⟨_, _, h1⟩ <;> norm_num [reflLowerBound_def] at h1
    · exfalso; rcases h2 with h2 | ⟨_, _, h2⟩ <;> norm_num [reflUpperBound_def] at h2
    · exact absurd h3 hno_empty
    · change some (decide (BoundsForceEq 0 (fullReflection 2) lu₁.1 lu₁.2 0), lu₁.1, lu₁.2) = _
      rw [decide_eq_false hnot_bf]
  have hstep2 : lexReductionLoop 0 (fullReflection 2) 2 (fun _ ↦ -1, fun _ ↦ 1) =
      some (false, lu₁.1, lu₁.2) := by rw [lexReductionLoop.eq_2, hstep1]
  exact ⟨lu₁.1, lu₁.2, by dsimp only [lexReduction]; rw [hstep2], hl0, hl1, hu 0, hu 1, by linarith⟩

end LexicographicReduction

end Papers.arxiv_2405_08379
