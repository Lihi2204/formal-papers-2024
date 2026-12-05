module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.CuttingPlanes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Binary Conflict Analysis Examples 2 and 3

This module formalizes Examples 2 and 3 (and Figure 2) from Section 6 (`chapters/mixedbinary.tex`)
of `arXiv:2410.15110v2`:

- Example 2 (`\label{ex:mbp-reason-reduction}`, Figure 2 / `\label{fig:mbp-reason-reduction}`):
  the constraint system `{ex2C1, ..., ex2C5}`, the propagation trace reaching `ex2LocalPre`, the
  failure of naive resolution `ex2C2.add ex2C3` (`ex2_propagation_and_naive_resolution`), and the
  mixed-integer hull obstruction showing that no cut valid on `{ex2C2, ex2C3}` separates
  `ex2LocalPre` (`ex2_no_valid_separating_cut`).
- Example 3 (`ex3Step1`, `ex3Reduced`, `ex3_reduced_binary_and_propagates`): eliminating `y₁, y₂`
  via `C₁` and `C₅` produces a purely binary reason constraint whose reduction resolves with
  `ex2C3` to an infeasible constraint in `ex2LocalPre`.

## Main declarations

- `Papers.«arxiv-2410.15110».ex2BinVars`, `Papers.«arxiv-2410.15110».ex2C1`,
  `Papers.«arxiv-2410.15110».ex2C2`, `Papers.«arxiv-2410.15110».ex2C3`,
  `Papers.«arxiv-2410.15110».ex2C4`, `Papers.«arxiv-2410.15110».ex2C5`,
  `Papers.«arxiv-2410.15110».ex2LocalPre`, `Papers.«arxiv-2410.15110».ex2LocalPost`.
- `Papers.«arxiv-2410.15110».ex2_propagation_and_naive_resolution`,
  `Papers.«arxiv-2410.15110».ex2_no_valid_separating_cut`.
- `Papers.«arxiv-2410.15110».ex3Step1`, `Papers.«arxiv-2410.15110».ex3Reduced`,
  `Papers.«arxiv-2410.15110».ex3_reduced_binary_and_propagates`.

## Source correspondence

Compiled source in `chapters/mixedbinary.tex`
(`arXiv:2410.15110v2`):

- `\label{ex:mbp-reason-reduction}`, `\label{fig:mbp-reason-reduction}` (lines 16–50):
  `ex2BinVars`, `ex2ℓG`, `ex2ℓG_def`, `ex2uG`, `ex2uG_def`, `ex2C1`–`ex2C5`, `ex2LocalPre`,
  `ex2LocalPost`, `ex2p1`, `ex2p2`, `ex2pMid`, `ex2_propagation_and_naive_resolution`,
  `ex2_no_valid_separating_cut`.
- Example 3 (lines 177–186): `ex3Step1`, `ex3Reduced`, `ex3_reduced_binary_and_propagates`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma termMaxAct_eq_zero_of_neg_zero {b : ℝ} {l u : EReal}
    (hb : b < 0) (hl : l = 0) (hu : 0 ≤ u) : termMaxAct b l u = 0 := by
  rw [termMaxAct_of_neg hb (by rw [hl]; exact hu), hl]; simp

private lemma termMaxAct_eq_zero_of_pos_zero {b : ℝ} {l u : EReal}
    (hb : 0 < b) (hl : l ≤ 0) (hu : u = 0) : termMaxAct b l u = 0 := by
  rw [termMaxAct_of_pos hb (by rw [hu]; exact hl), hu]; simp

private lemma mem_localBox_coe_bounds {n : Type*} {ρ : NodeState n} {x : n → ℝ}
    (hx : x ∈ ρ.localBox) (j : n) (l u : ℝ)
    (hℓ : ρ.ℓ j = (l : EReal)) (hu : ρ.u j = (u : EReal)) : l ≤ x j ∧ x j ≤ u :=
  ⟨EReal.coe_le_coe_iff.mp (hℓ ▸ ((NodeState.mem_localBox_iff.mp hx) j).1),
   EReal.coe_le_coe_iff.mp (hu ▸ ((NodeState.mem_localBox_iff.mp hx) j).2)⟩

private lemma isFeasible_of_satisfies {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) {x : n → ℝ}
    (hx : x ∈ ρ.localBox) (hsat : C.Satisfies x) : IsFeasible C ρ := by
  by_contra h
  exact (isInfeasible_iff_forall_not_satisfies hbox).mp (not_isFeasible_iff.mp h) x hx hsat

private lemma convex_halfspace {n : Type*} [Fintype n] (C : LinearConstraint n) :
    Convex ℝ C.halfspace := by
  rintro x hx y hy a b ha hb hab
  rw [LinearConstraint.mem_halfspace_iff, LinearConstraint.satisfies_iff] at hx hy ⊢
  have hdot : C.a ⬝ᵥ (a • x + b • y) = a * (C.a ⬝ᵥ x) + b * (C.a ⬝ᵥ y) := by
    simp [dotProduct, mul_add, mul_left_comm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdot, show C.rhs = (a + b) * C.rhs by rw [hab, one_mul]]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private lemma not_int_of_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ¬ ∃ z : ℤ, (z : ℝ) = x := by
  rintro ⟨z, hz⟩
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hz.symm ▸ h0
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hz.symm ▸ h1
  omega

/-- Binary-variable index set `{0, 1, 2}` (`x₁, x₂, x₃`) for Examples 2 and 3. -/
def ex2BinVars : Set (Fin 5) := {0, 1, 2}

@[simp] lemma mem_ex2BinVars_iff {j : Fin 5} :
    j ∈ ex2BinVars ↔ j = 0 ∨ j = 1 ∨ j = 2 := by simp [ex2BinVars]

/-- Global lower bounds `(0, 0, 0, 0, -1)` for Examples 2 and 3 (`mixedbinary.tex:29`). -/
noncomputable def ex2ℓG : Fin 5 → EReal := ![0, 0, 0, 0, ((-1 : ℝ) : EReal)]
/-- Global upper bounds `(1, 1, 1, 1, 1)` for Examples 2 and 3 (`mixedbinary.tex:29`). -/
noncomputable def ex2uG : Fin 5 → EReal := ![1, 1, 1, 1, 1]

lemma ex2ℓG_def : ex2ℓG = ![0, 0, 0, 0, ((-1 : ℝ) : EReal)] := by rfl
lemma ex2uG_def : ex2uG = ![1, 1, 1, 1, 1] := by rfl

/-- Constraint `C₁ : -2 x₁ - 4 y₁ - 2 y₂ ≥ -3` (`mixedbinary.tex:20`). -/
def ex2C1 : LinearConstraint (Fin 5) := ⟨![-2, 0, 0, -4, -2], -3⟩
/-- Constraint `C₂ : 20 x₁ + 5 y₁ - y₂ ≥ 4` (`mixedbinary.tex:21`). -/
def ex2C2 : LinearConstraint (Fin 5) := ⟨![20, 0, 0, 5, -1], 4⟩
/-- Constraint `C₃ : -20 x₁ + 5 y₁ - 10 y₂ ≥ -16` (`mixedbinary.tex:22`). -/
def ex2C3 : LinearConstraint (Fin 5) := ⟨![-20, 0, 0, 5, -10], -16⟩
/-- Constraint `C₄ : -x₂ - y₂ ≥ 0` (`mixedbinary.tex:26`). -/
def ex2C4 : LinearConstraint (Fin 5) := ⟨![0, -1, 0, 0, -1], 0⟩
/-- Constraint `C₅ : -x₃ + y₂ ≥ 0` (`mixedbinary.tex:27`). -/
def ex2C5 : LinearConstraint (Fin 5) := ⟨![0, 0, -1, 0, 1], 0⟩

lemma ex2C1_def : ex2C1 = ⟨![-2, 0, 0, -4, -2], -3⟩ := by rfl
lemma ex2C2_def : ex2C2 = ⟨![20, 0, 0, 5, -1], 4⟩ := by rfl
lemma ex2C3_def : ex2C3 = ⟨![-20, 0, 0, 5, -10], -16⟩ := by rfl
lemma ex2C4_def : ex2C4 = ⟨![0, -1, 0, 0, -1], 0⟩ := by rfl
lemma ex2C5_def : ex2C5 = ⟨![0, 0, -1, 0, 1], 0⟩ := by rfl

/-- Local state before `C₂` propagates `x₁ ≥ 1` in Example 2 (`mixedbinary.tex:30-32`). -/
noncomputable def ex2LocalPre : NodeState (Fin 5) :=
  NodeState.ofBounds ![0, 0, 0, 0, 0] ![1, 0, 0, ((3 / 4 : ℝ) : EReal), 0]

/-- Local state after `C₂` propagates `x₁ ≥ 1` in Example 2 (`mixedbinary.tex:31-32`). -/
noncomputable def ex2LocalPost : NodeState (Fin 5) :=
  NodeState.ofBounds ![1, 0, 0, 0, 0] ![1, 0, 0, ((3 / 4 : ℝ) : EReal), 0]

lemma ex2LocalPre_def :
    ex2LocalPre = NodeState.ofBounds ![0, 0, 0, 0, 0] ![1, 0, 0, ((3 / 4 : ℝ) : EReal), 0] := by
  rfl
lemma ex2LocalPost_def :
    ex2LocalPost = NodeState.ofBounds ![1, 0, 0, 0, 0] ![1, 0, 0, ((3 / 4 : ℝ) : EReal), 0] := by
  rfl

/-- Mixed-integer feasible point `p₁ = (1, 0, 0, 0, -2/5)` of `{C₂, C₃}` (`mixedbinary.tex:36`). -/
noncomputable def ex2p1 : Fin 5 → ℝ := ![1, 0, 0, 0, -2 / 5]
/-- Mixed-integer feasible point `p₂ = (0, 0, 0, 22/25, 2/5)` (`mixedbinary.tex:36`). -/
noncomputable def ex2p2 : Fin 5 → ℝ := ![0, 0, 0, 22 / 25, 2 / 5]
/-- Midpoint `p^{0.5} = (1/2, 0, 0, 11/25, 0)` (`mixedbinary.tex:40-42`). -/
noncomputable def ex2pMid : Fin 5 → ℝ := ![1 / 2, 0, 0, 11 / 25, 0]

private lemma ex2p1_def : ex2p1 = ![1, 0, 0, 0, -2 / 5] := by rfl
private lemma ex2p2_def : ex2p2 = ![0, 0, 0, 22 / 25, 2 / 5] := by rfl
private lemma ex2pMid_def : ex2pMid = ![1 / 2, 0, 0, 11 / 25, 0] := by rfl

private lemma ex2LocalPre_isExtendedBox : IsExtendedBox ex2LocalPre.ℓ ex2LocalPre.u := by
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [ex2LocalPre, h1b]; norm_num

private lemma ex2LocalPost_isExtendedBox : IsExtendedBox ex2LocalPost.ℓ ex2LocalPost.u := by
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
  rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [ex2LocalPost, h1b, h1t]; norm_num

private lemma erase_zero_fin5 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide

/-- Verification of Example 2's propagation chain, conflict, and naive-resolution failure
(`mixedbinary.tex:29-33`): after branching `x₂ = 0`, `ex2C4` deduces `y₂ ≤ 0`, `ex2C5` deduces
`x₃ = 0` and `y₂ ≥ 0`, and `ex2C1` deduces `y₁ ≤ 3/4` to reach `ex2LocalPre`; then `ex2C2`
non-tightly propagates `x₁ ≥ 1` (`propBound = 1/80`), `ex2C3` is infeasible in `ex2LocalPost`,
yet `ex2C2.add ex2C3` is feasible in `ex2LocalPre`. -/
theorem ex2_propagation_and_naive_resolution :
    deducedUpper ex2BinVars ex2C4
      (NodeState.ofBounds ![0, 0, 0, 0, ((-1 : ℝ) : EReal)] ![1, 0, 1, 1, 1]) 4 = 0 ∧
    deducedUpper ex2BinVars ex2C5
      (NodeState.ofBounds ![0, 0, 0, 0, ((-1 : ℝ) : EReal)] ![1, 0, 1, 1, 0]) 2 = 0 ∧
    deducedLower ex2BinVars ex2C5
      (NodeState.ofBounds ![0, 0, 0, 0, ((-1 : ℝ) : EReal)] ![1, 0, 0, 1, 0]) 4 = 0 ∧
    deducedUpper ex2BinVars ex2C1
      (NodeState.ofBounds ![0, 0, 0, 0, 0] ![1, 0, 0, 1, 0]) 3 = ((3 / 4 : ℝ) : EReal) ∧
    propBound ex2C2 ex2LocalPre 0 = 1 / 80 ∧
    PropagatesStep ex2BinVars ex2C2 ex2LocalPre ex2LocalPost 0 ∧
    ¬ IsTightProp ex2BinVars ex2C2 ex2LocalPre 0 ∧
    IsInfeasible ex2C3 ex2LocalPost ∧ IsFeasible (ex2C2.add ex2C3) ex2LocalPre := by
  have hm10 : ((-1 : ℝ) : EReal) ≤ 0 := by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  have hd4 : deducedUpper ex2BinVars ex2C4
      (NodeState.ofBounds ![0, 0, 0, 0, ((-1 : ℝ) : EReal)] ![1, 0, 1, 1, 1]) 4 = 0 := by
    rw [deducedUpper_of_notMem _ _ (by simp [ex2BinVars]), propBound_def, resMaxAct_eq_sum_erase,
      Finset.sum_eq_zero fun j hj ↦ by
        fin_cases j
        · simp [ex2C4]
        · exact termMaxAct_eq_zero_of_neg_zero (by simp [ex2C4]) (by simp) (by simp)
        · simp [ex2C4]
        · simp [ex2C4]
        · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)]
    simp [ex2C4]
  have hd5a : deducedUpper ex2BinVars ex2C5
      (NodeState.ofBounds ![0, 0, 0, 0, ((-1 : ℝ) : EReal)] ![1, 0, 1, 1, 0]) 2 = 0 := by
    rw [deducedUpper_of_mem _ _ (by simp [ex2BinVars]), propBound_def, resMaxAct_eq_sum_erase,
      Finset.sum_eq_zero fun j hj ↦ by
        fin_cases j
        · simp [ex2C5]
        · simp [ex2C5]
        · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)
        · simp [ex2C5]
        · exact termMaxAct_eq_zero_of_pos_zero (by simp [ex2C5]) (by simp) (by simp)]
    simp [ex2C5]
  have hd5b : deducedLower ex2BinVars ex2C5
      (NodeState.ofBounds ![0, 0, 0, 0, ((-1 : ℝ) : EReal)] ![1, 0, 0, 1, 0]) 4 = 0 := by
    rw [deducedLower_of_notMem _ _ (by simp [ex2BinVars]), propBound_def, resMaxAct_eq_sum_erase,
      Finset.sum_eq_zero fun j hj ↦ by
        fin_cases j
        · simp [ex2C5]
        · simp [ex2C5]
        · exact termMaxAct_eq_zero_of_neg_zero (by simp [ex2C5]) (by simp) (by simp)
        · simp [ex2C5]
        · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)]
    simp [ex2C5]
  have hd1 : deducedUpper ex2BinVars ex2C1
      (NodeState.ofBounds ![0, 0, 0, 0, 0] ![1, 0, 0, 1, 0]) 3 = ((3 / 4 : ℝ) : EReal) := by
    rw [deducedUpper_of_notMem _ _ (by simp [ex2BinVars]), propBound_def, resMaxAct_eq_sum_erase,
      Finset.sum_eq_zero fun j hj ↦ by
        fin_cases j
        · exact termMaxAct_eq_zero_of_neg_zero (by simp [ex2C1]) (by simp) (by simp)
        · simp [ex2C1]
        · simp [ex2C1]
        · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)
        · exact termMaxAct_eq_zero_of_neg_zero (by simp [ex2C1]) (by simp) (by simp)]
    simp [ex2C1]
  have hresC2 : resMaxAct ex2C2 ex2LocalPre 0 = ((15 / 4 : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, erase_zero_fin5]
    simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))), Finset.sum_singleton]
    have ht1 : termMaxAct (ex2C2.a 1) (ex2LocalPre.ℓ 1) (ex2LocalPre.u 1) = 0 := by simp [ex2C2]
    have ht2 : termMaxAct (ex2C2.a 2) (ex2LocalPre.ℓ 2) (ex2LocalPre.u 2) = 0 := by simp [ex2C2]
    have ht3 : termMaxAct (ex2C2.a 3) (ex2LocalPre.ℓ 3) (ex2LocalPre.u 3) =
        ((15 / 4 : ℝ) : EReal) := by
      rw [termMaxAct_of_pos (by simp [ex2C2]) (by simp [ex2LocalPre]; norm_num)]
      have heq : ex2C2.a 3 = 5 ∧ ex2LocalPre.u 3 = ((3 / 4 : ℝ) : EReal) := by
        simp [ex2C2, ex2LocalPre]
      rw [heq.1, heq.2, ← EReal.coe_mul]; congr 1; norm_num
    have ht4 : termMaxAct (ex2C2.a 4) (ex2LocalPre.ℓ 4) (ex2LocalPre.u 4) = 0 :=
      termMaxAct_eq_zero_of_neg_zero (by simp [ex2C2]) (by simp [ex2LocalPre])
        (by simp [ex2LocalPre])
    rw [ht1, ht2, ht3, ht4]
    simp
  have hpb : propBound ex2C2 ex2LocalPre 0 = 1 / 80 := by
    rw [propBound_def, hresC2, EReal.toReal_coe]; simp [ex2C2]; norm_num
  have hded : deducedLower ex2BinVars ex2C2 ex2LocalPre 0 = 1 := by
    rw [deducedLower_of_mem _ _ (by simp [ex2BinVars]), hpb]
    exact_mod_cast (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(1 / 80 : ℝ)⌉ = 1)
  refine ⟨hd4, hd5a, hd5b, hd1, hpb, ?_, ?_, ?_, ?_⟩
  · rw [propagatesStep_iff]
    refine ⟨ex2LocalPre_isExtendedBox, ex2LocalPost_isExtendedBox, ?_, ?_, ?_, Or.inl ?_⟩
    · refine isFeasible_of_satisfies ex2LocalPre_isExtendedBox (x := ![1, 0, 0, 0, 0]) ?_ ?_
      · rw [NodeState.mem_localBox_iff]; intro j; fin_cases j <;> simp [ex2LocalPre]; norm_num
      · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C2]; norm_num
    · rw [hresC2]; exact EReal.coe_lt_top _
    · intro j hj; fin_cases j <;> simp_all [ex2LocalPre, ex2LocalPost]
    · refine ⟨by simp [ex2C2], by rw [hded]; simp [ex2LocalPre],
        by rw [hded]; simp [ex2LocalPost], by simp [ex2LocalPre, ex2LocalPost]⟩
  · rw [isTightProp_iff, hpb]; rintro (hnot | ⟨z, hz⟩)
    · exact hnot (by simp [ex2BinVars])
    · exact not_int_of_Ioo (by norm_num) (by norm_num) ⟨z, hz⟩
  · rw [isInfeasible_iff_forall_not_satisfies ex2LocalPost_isExtendedBox]
    intro x hx hsat
    have hx0 :=
      (mem_localBox_coe_bounds hx 0 1 1 (by simp [ex2LocalPost]) (by simp [ex2LocalPost])).1
    have hx3 :=
      (mem_localBox_coe_bounds hx 3 0 (3 / 4) (by simp [ex2LocalPost]) (by simp [ex2LocalPost])).2
    have hx4 :=
      mem_localBox_coe_bounds hx 4 0 0 (by simp [ex2LocalPost]) (by simp [ex2LocalPost])
    rw [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five] at hsat
    simp only [ex2C3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsat
    linarith [hx4.1, hx4.2]
  · refine isFeasible_of_satisfies ex2LocalPre_isExtendedBox (x := (0 : Fin 5 → ℝ)) ?_ ?_
    · rw [NodeState.mem_localBox_iff]; intro j; fin_cases j <;> simp [ex2LocalPre]; norm_num
    · simp [LinearConstraint.satisfies_iff, dotProduct, ex2C2, ex2C3]; norm_num

/-- Mixed-integer hull obstruction for Example 2 (`\label{ex:mbp-reason-reduction}`, Figure 2,
`mixedbinary.tex:34-43`): `ex2pMid` belongs to both the mixed-integer hull of
`ex2C2.halfspace ∩ ex2C3.halfspace ∩ boundBox ex2ℓG ex2uG` and `ex2LocalPre.localBox`, so no
linear inequality valid on the mixed-binary feasible points of `{C₂, C₃}` is infeasible in
`ex2LocalPre`. -/
theorem ex2_no_valid_separating_cut :
    ex2pMid ∈ mixedIntegerHull ex2BinVars
        (ex2C2.halfspace ∩ ex2C3.halfspace ∩ boundBox ex2ℓG ex2uG) ∩ ex2LocalPre.localBox ∧
    ∀ C_learn : LinearConstraint (Fin 5),
      (∀ x ∈ (ex2C2.halfspace ∩ ex2C3.halfspace ∩ boundBox ex2ℓG ex2uG) ∩
          mixedIntPoints ex2BinVars, C_learn.Satisfies x) →
      ¬ IsInfeasible C_learn ex2LocalPre := by
  have hp1_mem : ex2p1 ∈ (ex2C2.halfspace ∩ ex2C3.halfspace ∩ boundBox ex2ℓG ex2uG) ∩
      mixedIntPoints ex2BinVars :=
    ⟨⟨⟨by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C2, ex2p1]
          norm_num,
       by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C3, ex2p1]
          norm_num⟩,
      mem_boundBox_iff.mpr fun j ↦ by
        fin_cases j
        · simp [ex2ℓG, ex2uG, ex2p1]
        · simp [ex2ℓG, ex2uG, ex2p1]
        · simp [ex2ℓG, ex2uG, ex2p1]
        · simp [ex2ℓG, ex2uG, ex2p1]
        · simp only [Fin.reduceFinMk, ex2ℓG, ex2uG, ex2p1, Matrix.cons_val,
            ← EReal.coe_one, EReal.coe_le_coe_iff]
          norm_num⟩,
     mem_mixedIntPoints_iff.mpr fun j hj ↦ by
       rcases mem_ex2BinVars_iff.mp hj with rfl | rfl | rfl
       · exact ⟨1, by simp [ex2p1]⟩
       · exact ⟨0, by simp [ex2p1]⟩
       · exact ⟨0, by simp [ex2p1]⟩⟩
  have hp2_mem : ex2p2 ∈ (ex2C2.halfspace ∩ ex2C3.halfspace ∩ boundBox ex2ℓG ex2uG) ∩
      mixedIntPoints ex2BinVars :=
    ⟨⟨⟨by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C2, ex2p2]
          norm_num,
       by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C3, ex2p2]
          norm_num⟩,
      mem_boundBox_iff.mpr fun j ↦ by
        fin_cases j
        · simp [ex2ℓG, ex2uG, ex2p2]
        · simp [ex2ℓG, ex2uG, ex2p2]
        · simp [ex2ℓG, ex2uG, ex2p2]
        · simp only [Fin.reduceFinMk, ex2ℓG, ex2uG, ex2p2, Matrix.cons_val,
            ← EReal.coe_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]
          norm_num
        · simp only [Fin.reduceFinMk, ex2ℓG, ex2uG, ex2p2, Matrix.cons_val,
            ← EReal.coe_one, EReal.coe_le_coe_iff]
          norm_num⟩,
     mem_mixedIntPoints_iff.mpr fun j hj ↦ by
       rcases mem_ex2BinVars_iff.mp hj with rfl | rfl | rfl <;> exact ⟨0, by simp [ex2p2]⟩⟩
  have hmid_hull : ex2pMid ∈ mixedIntegerHull ex2BinVars
      (ex2C2.halfspace ∩ ex2C3.halfspace ∩ boundBox ex2ℓG ex2uG) := by
    have hmid_eq : (1 / 2 : ℝ) • ex2p1 + (1 / 2 : ℝ) • ex2p2 = ex2pMid := by
      ext j; fin_cases j <;> simp [ex2p1, ex2p2, ex2pMid] <;> norm_num
    rw [← hmid_eq]
    exact convex_mixedIntegerHull ex2BinVars _
      (inter_mixedIntPoints_subset_mixedIntegerHull _ _ hp1_mem)
      (inter_mixedIntPoints_subset_mixedIntegerHull _ _ hp2_mem)
      (by norm_num) (by norm_num) (by norm_num)
  have hmid_loc : ex2pMid ∈ ex2LocalPre.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j
    fin_cases j <;> simp [ex2LocalPre, ex2pMid] <;> norm_cast <;> norm_num
  refine ⟨⟨hmid_hull, hmid_loc⟩, fun C_learn hvalid hinf ↦ ?_⟩
  have hsub : mixedIntegerHull ex2BinVars
      (ex2C2.halfspace ∩ ex2C3.halfspace ∩ boundBox ex2ℓG ex2uG) ⊆ C_learn.halfspace :=
    convexHull_min (fun x hx ↦ LinearConstraint.mem_halfspace_iff.mpr (hvalid x hx))
      (convex_halfspace C_learn)
  exact (isInfeasible_iff_forall_not_satisfies ex2LocalPre_isExtendedBox).mp hinf
    ex2pMid hmid_loc (LinearConstraint.mem_halfspace_iff.mp (hsub hmid_hull))

/-- Example 3, Step 1 (`mixedbinary.tex:180-181`): `C₂ + 1.25 • C₁` (`17.5 x₁ - 3.5 y₂ ≥ 0.25`). -/
noncomputable def ex3Step1 : LinearConstraint (Fin 5) := ex2C2.add (ex2C1.scale (5 / 4))
/-- Example 3, Step 2 (`mixedbinary.tex:182-184`): `(C₂ + 1.25 • C₁) + 3.5 • C₅`
(`17.5 x₁ - 3.5 x₃ ≥ 0.25`). -/
noncomputable def ex3Reduced : LinearConstraint (Fin 5) := ex3Step1.add (ex2C5.scale (7 / 2))

lemma ex3Step1_def : ex3Step1 = ex2C2.add (ex2C1.scale (5 / 4)) := by rfl
lemma ex3Reduced_def : ex3Reduced = ex3Step1.add (ex2C5.scale (7 / 2)) := by rfl

/-- Verification of Example 3 (`mixedbinary.tex:177-186`): `ex3Reduced` equals
`17.5 x₁ - 3.5 x₃ ≥ 0.25`, is valid on all solutions of `{C₁, C₂, C₅}`, is supported purely on
`ex2BinVars`, propagates `x₁` non-tightly (`propBound = 1/70`), and weakening `x₃` + Chvátal–Gomory
rounding gives `x₁ ≥ 1` whose resolution with `ex2C3` is infeasible in `ex2LocalPre`. -/
theorem ex3_reduced_binary_and_propagates :
    ex3Step1 = ⟨![35 / 2, 0, 0, 0, -7 / 2], 1 / 4⟩ ∧
    ex3Reduced = ⟨![35 / 2, 0, -7 / 2, 0, 0], 1 / 4⟩ ∧
    (∀ j ∉ ex2BinVars, ex3Reduced.a j = 0) ∧
    (∀ x, ex2C1.Satisfies x → ex2C2.Satisfies x → ex2C5.Satisfies x → ex3Reduced.Satisfies x) ∧
    propBound ex3Reduced ex2LocalPre 0 = 1 / 70 ∧
    IsInfeasible
      (resolve (cgCut {0} ((weaken ex2ℓG ex2uG ex3Reduced 2).scale (2 / 35))) ex2C3 0)
      ex2LocalPre := by
  have hs1 : ex3Step1 = ⟨![35 / 2, 0, 0, 0, -7 / 2], 1 / 4⟩ := by
    ext j; · fin_cases j <;> simp [ex3Step1, ex2C2, ex2C1] <;> norm_num
    · simp [ex3Step1, ex2C2, ex2C1]; norm_num
  have hs2 : ex3Reduced = ⟨![35 / 2, 0, -7 / 2, 0, 0], 1 / 4⟩ := by
    ext j; · fin_cases j <;> simp [ex3Reduced, hs1, ex2C5] <;> norm_num
    · simp [ex3Reduced, hs1, ex2C5]
  refine ⟨hs1, hs2, fun j hj ↦ by rw [hs2]; fin_cases j <;> simp_all [ex2BinVars], ?_, ?_, ?_⟩
  · intro x h1 h2 h5; rw [LinearConstraint.satisfies_iff] at h1 h2 h5 ⊢
    simp only [dotProduct, Fin.sum_univ_five, ex2C1, ex2C2, ex2C5, hs2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h5 ⊢; linarith
  · rw [propBound_def, hs2, resMaxAct_eq_sum_erase, Finset.sum_eq_zero fun j hj ↦ by
      fin_cases j
      · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)
      · simp
      · exact termMaxAct_eq_zero_of_neg_zero
          (by simp only [Fin.reduceFinMk, Matrix.cons_val]; norm_num)
          (by simp [ex2LocalPre]) (by simp [ex2LocalPre])
      · simp
      · simp]
    simp; norm_num
  · let C_cut := cgCut {0} ((weaken ex2ℓG ex2uG ex3Reduced 2).scale (2 / 35))
    have hcut : C_cut = ⟨![1, 0, 0, 0, 0], 1⟩ := by
      have ht2 : termMaxAct (ex3Reduced.a 2) (ex2ℓG 2) (ex2uG 2) = 0 := by
        rw [hs2]; exact termMaxAct_eq_zero_of_neg_zero (by simp; norm_num)
          (by simp [ex2ℓG]) (by simp [ex2uG])
      ext j
      · fin_cases j
        · change (cgCut {0} ((weaken ex2ℓG ex2uG ex3Reduced 2).scale (2 / 35))).a 0 = 1
          rw [cgCut_a_of_mem _ (Finset.mem_singleton_self 0), LinearConstraint.scale_a,
            weaken_a_of_ne ex2ℓG ex2uG ex3Reduced (by decide : (0 : Fin 5) ≠ 2), hs2]
          exact_mod_cast (by norm_num : ⌈(2 / 35 : ℝ) * (35 / 2)⌉ = 1)
        all_goals exact cgCut_a_of_notMem _ (by decide)
      · change (cgCut {0} ((weaken ex2ℓG ex2uG ex3Reduced 2).scale (2 / 35))).rhs = 1
        rw [cgCut_rhs, LinearConstraint.scale_rhs, weaken_rhs, ht2, EReal.toReal_zero, sub_zero,
          hs2]
        exact_mod_cast
          (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(2 / 35 : ℝ) * (1 / 4)⌉ = 1)
    rw [show cgCut {0} ((weaken ex2ℓG ex2uG ex3Reduced 2).scale (2 / 35)) = C_cut from rfl, hcut,
      isInfeasible_iff_forall_not_satisfies ex2LocalPre_isExtendedBox]
    intro x hx hsat
    have hx3 :=
      (mem_localBox_coe_bounds hx 3 0 (3 / 4) (by simp [ex2LocalPre]) (by simp [ex2LocalPre])).2
    have hx4 :=
      mem_localBox_coe_bounds hx 4 0 0 (by simp [ex2LocalPre]) (by simp [ex2LocalPre])
    rw [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five] at hsat
    simp only [resolve_a, resolve_rhs, ex2C3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hsat
    norm_num [le_antisymm hx4.2 hx4.1] at hsat; linarith

end Papers.arxiv_2410_15110
