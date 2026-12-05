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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conflict Analysis for General Mixed-Integer Programs

This module formalizes Section 7 (`chapters/generalmip.tex`) of `arXiv:2410.15110v2`:

- Non-existence of valid separating linear cuts for general integer variables under non-global
  local bounds (`fig3_no_valid_separating_cut`, formalizing Figure 3 /
  `\label{fig:general-integer-cut-not-possible}` — note that while the caption in
  `generalmip.tex:59` writes `(2, 0.5)`, the TikZ plot at `generalmip.tex:56` and the linear
  constraint `x₁ - 4 x₂ ≥ 1` place the maximal fractional local vertex at `(3, 0.5)`, and both
  `(3, 1/2)` and `(2, 1/4)` lie inside the integer hull).
- Endpoint bound-fixing reason reduction (`boundFixingReduce`,
  `boundFixingReduce_propagates_tightly`), formalizing the Jovanović–de Moura sufficiency condition
  when all non-pivot variables are either at global bounds or fixed to integral global endpoints.
- Non-linearity of general-integer conflict bound disjunctions (`bound_disjunction_not_linear`),
  formalizing Achterberg's observation that general integer bound-change disjunctions cannot in
  general be represented as a single linear inequality.

## Main declarations

- `Papers.«arxiv-2410.15110».fig3ℓG`, `Papers.«arxiv-2410.15110».fig3uG`,
  `Papers.«arxiv-2410.15110».fig3Local`, `Papers.«arxiv-2410.15110».fig3Reason`,
  `Papers.«arxiv-2410.15110».fig3_no_valid_separating_cut`.
- `Papers.«arxiv-2410.15110».boundFixingReduce`,
  `Papers.«arxiv-2410.15110».boundFixingReduce_propagates_tightly`.
- `Papers.«arxiv-2410.15110».bound_disjunction_not_linear`.

## Source correspondence

Compiled source in `chapters/generalmip.tex`
(`arXiv:2410.15110v2`):

- `\label{fig:general-integer-cut-not-possible}` (lines 18–61): `fig3ℓG`, `fig3uG`, `fig3Local`,
  `fig3Reason`, `fig3_no_valid_separating_cut`.
- Endpoint bound-fixing approach (lines 63–67): `boundFixingReduce`,
  `boundFixingReduce_propagates_tightly`.
- Conflict bound-disjunction non-linearity (lines 69–75): `bound_disjunction_not_linear`.

## Formalization notes

None in this module (the Figure 3 caption's `(2, 0.5)` for TikZ vertex `(3, 0.5)` is a minor
typographical slip; `fig3_no_valid_separating_cut` covers both fractional vertices `(3, 1/2)` and
`(2, 1/4)`).
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma sum_ereal_ne_bot {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize f a = x at hfa ⊢; generalize (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (hfa rfl)
    | coe _ =>
      induction y using EReal.rec with
      | bot => exact False.elim (hft rfl)
      | coe _ => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hft]; exact top_ne_bot

private lemma term_ne_top_of_sum_ne_top {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hsum : ∑ i ∈ s, f i ≠ ⊤) {j : α} (hj : j ∈ s) : f j ≠ ⊤ := by
  classical
  intro htop; refine hsum ?_; rw [← Finset.add_sum_erase s f hj, htop]
  exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun k hk ↦ hnb k (Finset.mem_of_mem_erase hk))

private lemma sum_ereal_toReal_eq {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hnt : ∑ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  have hE : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun j hj ↦
      (EReal.coe_toReal (term_ne_top_of_sum_ne_top hnb hnt hj) (hnb j hj)).symm
  rw [hE, EReal.toReal_coe]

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

/-! ### Figure 3: Non-integer vertices with no valid separating linear cut -/

/-- Global lower bounds `(1, 0)` for Figure 3 (`\label{fig:general-integer-cut-not-possible}`). -/
noncomputable def fig3ℓG : Fin 2 → EReal := ![((1 : ℝ) : EReal), ((0 : ℝ) : EReal)]
/-- Global upper bounds `(5, 1)` for Figure 3 (`generalmip.tex:30-47`). -/
noncomputable def fig3uG : Fin 2 → EReal := ![((5 : ℝ) : EReal), ((1 : ℝ) : EReal)]
/-- Local state `[2, 3] × [0, 1]` of Figure 3 (`generalmip.tex:37-40`). -/
noncomputable def fig3Local : NodeState (Fin 2) :=
  NodeState.ofBounds ![((2 : ℝ) : EReal), ((0 : ℝ) : EReal)]
    ![((3 : ℝ) : EReal), ((1 : ℝ) : EReal)]
/-- Reason constraint `x₀ - 4 x₁ ≥ 1` of Figure 3 (`generalmip.tex:31-33`). -/
def fig3Reason : LinearConstraint (Fin 2) := ⟨![1, -4], 1⟩

private lemma fig3ℓG_def : fig3ℓG = ![((1 : ℝ) : EReal), ((0 : ℝ) : EReal)] := by rfl
private lemma fig3uG_def : fig3uG = ![((5 : ℝ) : EReal), ((1 : ℝ) : EReal)] := by rfl
lemma fig3Local_def : fig3Local = NodeState.ofBounds
    ![((2 : ℝ) : EReal), ((0 : ℝ) : EReal)] ![((3 : ℝ) : EReal), ((1 : ℝ) : EReal)] := by rfl
lemma fig3Reason_def : fig3Reason = ⟨![1, -4], 1⟩ := by rfl

/-- Figure 3 (`\label{fig:general-integer-cut-not-possible}`, `generalmip.tex:18-61`): `fig3Reason`
propagates `x₁` non-tightly in `fig3Local` (`propBound = 1/2`, `deducedUpper = 0`), while both
fractional local vertices `(3, 1/2)` and `(2, 1/4)` lie inside
`integerHull (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) ∩ fig3Local.localBox`; consequently,
no linear inequality valid on all globally feasible integer points can cut off `(3, 1/2)` or render
`fig3Local` infeasible. -/
theorem fig3_no_valid_separating_cut :
    propBound fig3Reason fig3Local 1 = 1 / 2 ∧
    deducedUpper Set.univ fig3Reason fig3Local 1 = 0 ∧
    ¬ IsTightProp Set.univ fig3Reason fig3Local 1 ∧
    ![3, (1 / 2 : ℝ)] ∈
      integerHull (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) ∩ fig3Local.localBox ∧
    ![2, (1 / 4 : ℝ)] ∈
      integerHull (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) ∩ fig3Local.localBox ∧
    ∀ C_cut : LinearConstraint (Fin 2),
      (∀ x ∈ (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) ∩ intPoints (Fin 2),
        C_cut.Satisfies x) →
      C_cut.Satisfies ![3, (1 / 2 : ℝ)] ∧ ¬ IsInfeasible C_cut fig3Local := by
  have hbox : IsExtendedBox fig3Local.ℓ fig3Local.u := by
    rw [isExtendedBox_iff, fig3Local, NodeState.ofBounds_ℓ, NodeState.ofBounds_u]; intro j
    fin_cases j
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 2, EReal.coe_ne_bot 3⟩
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 0, EReal.coe_ne_bot 1⟩
  have hres : resMaxAct fig3Reason fig3Local 1 = ((3 : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, (by decide : (Finset.univ.erase (1 : Fin 2)) = {0}),
      Finset.sum_singleton, termMaxAct_of_pos (by simp [fig3Reason])
        (by simpa [fig3Local] using EReal.coe_le_coe_iff.mpr (by norm_num : (2 : ℝ) ≤ 3))]
    simp [fig3Reason, fig3Local]
  have hpb : propBound fig3Reason fig3Local 1 = 1 / 2 := by
    rw [propBound_def, hres, EReal.toReal_coe]; simp [fig3Reason]; norm_num
  have hded : deducedUpper Set.univ fig3Reason fig3Local 1 = 0 := by
    rw [deducedUpper_of_mem _ _ (Set.mem_univ 1), hpb]
    exact_mod_cast (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌊(1 / 2 : ℝ)⌋ = 0)
  have hp1 : (![1, 0] : Fin 2 → ℝ) ∈
      (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) ∩ intPoints (Fin 2) :=
    ⟨⟨by simp [LinearConstraint.satisfies_iff, dotProduct, fig3Reason],
      mem_boundBox_iff.mpr fun j ↦ by fin_cases j <;> simp [fig3ℓG, fig3uG]; norm_cast⟩,
     mem_intPoints_iff.mpr fun i ↦ by fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]⟩
  have hp2 : (![5, 1] : Fin 2 → ℝ) ∈
      (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) ∩ intPoints (Fin 2) :=
    ⟨⟨by simp [LinearConstraint.satisfies_iff, dotProduct, fig3Reason]; norm_num,
      mem_boundBox_iff.mpr fun j ↦ by fin_cases j <;> simp [fig3ℓG, fig3uG]; norm_cast⟩,
     mem_intPoints_iff.mpr fun i ↦ by fin_cases i <;> [exact ⟨5, by simp⟩; exact ⟨1, by simp⟩]⟩
  have hv1_hull : ![3, (1 / 2 : ℝ)] ∈
      integerHull (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) := by
    have heq : (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![5, 1] : Fin 2 → ℝ) =
        ![3, (1 / 2 : ℝ)] := by ext i; fin_cases i <;> simp; norm_num
    exact heq ▸ convex_integerHull _
      (inter_intPoints_subset_integerHull _ hp1) (inter_intPoints_subset_integerHull _ hp2)
      (by norm_num) (by norm_num) (by norm_num)
  have hv2_hull : ![2, (1 / 4 : ℝ)] ∈
      integerHull (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) := by
    have heq : (3 / 4 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 4 : ℝ) • (![5, 1] : Fin 2 → ℝ) =
        ![2, (1 / 4 : ℝ)] := by ext i; fin_cases i <;> simp; norm_num
    exact heq ▸ convex_integerHull _
      (inter_intPoints_subset_integerHull _ hp1) (inter_intPoints_subset_integerHull _ hp2)
      (by norm_num) (by norm_num) (by norm_num)
  have hv1_loc : ![3, (1 / 2 : ℝ)] ∈ fig3Local.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j
    fin_cases j <;> simp [fig3Local] <;> norm_cast; norm_num
  have hv2_loc : ![2, (1 / 4 : ℝ)] ∈ fig3Local.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j
    fin_cases j <;> simp [fig3Local] <;> norm_cast; norm_num
  refine ⟨hpb, hded, ?_, ⟨hv1_hull, hv1_loc⟩, ⟨hv2_hull, hv2_loc⟩, fun C_cut hvalid ↦ ?_⟩
  · rw [isTightProp_iff, hpb]; rintro (hnot | ⟨z, hz⟩)
    · exact hnot (Set.mem_univ 1)
    · exact not_int_of_Ioo (by norm_num) (by norm_num) ⟨z, hz⟩
  · have hsub : integerHull (fig3Reason.halfspace ∩ boundBox fig3ℓG fig3uG) ⊆ C_cut.halfspace :=
      convexHull_min (fun x hx ↦ LinearConstraint.mem_halfspace_iff.mpr (hvalid x hx))
        (convex_halfspace C_cut)
    have hsat1 := LinearConstraint.mem_halfspace_iff.mp (hsub hv1_hull)
    exact ⟨hsat1, fun hinf ↦ (isInfeasible_iff_forall_not_satisfies hbox).mp hinf _ hv1_loc hsat1⟩

/-! ### Global-endpoint bound fixing and non-linearity of conflict bound disjunctions -/

/-- General-integer reason reduction under global-endpoint variable fixings (`generalmip.tex:63-67`,
Jovanović–de Moura): weakens relaxable coordinates `j ≠ r`, shifts coordinates fixed to `ℓG j` or
`uG j`, and applies integer ceiling rounding relative to `0 < C.a r`. -/
noncomputable def boundFixingReduce {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (C : LinearConstraint n) (ρ : NodeState n) (r : n) : LinearConstraint n where
  a := fun j ↦
    @ite ℝ (j = r) (Classical.propDecidable _) 1
      (@ite ℝ (IsRelaxable C ℓG uG ρ j) (Classical.propDecidable _) 0
        (@ite ℝ (0 < C.a j) (Classical.propDecidable _)
          (⌈C.a j / C.a r⌉ : ℝ) (-(⌈(-C.a j) / C.a r⌉ : ℝ))))
  rhs := (⌈propBound C ρ r⌉ : ℝ) +
    ∑ j ∈ @Finset.erase n (Classical.decEq n) Finset.univ r,
      @ite ℝ (IsRelaxable C ℓG uG ρ j) (Classical.propDecidable _) 0
        (@ite ℝ (0 < C.a j) (Classical.propDecidable _)
          ((⌈C.a j / C.a r⌉ : ℝ) * (ℓG j).toReal)
          (-(⌈(-C.a j) / C.a r⌉ : ℝ) * (uG j).toReal))

@[simp] lemma boundFixingReduce_a_self {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (C : LinearConstraint n) (ρ : NodeState n) (r : n) :
    (boundFixingReduce ℓG uG C ρ r).a r = 1 := by simp [boundFixingReduce]

lemma boundFixingReduce_a_of_ne {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (C : LinearConstraint n) (ρ : NodeState n) {r j : n} (hj : j ≠ r) :
    (boundFixingReduce ℓG uG C ρ r).a j =
      @ite ℝ (IsRelaxable C ℓG uG ρ j) (Classical.propDecidable _) 0
        (@ite ℝ (0 < C.a j) (Classical.propDecidable _)
          (⌈C.a j / C.a r⌉ : ℝ) (-(⌈(-C.a j) / C.a r⌉ : ℝ))) := by
  simp only [boundFixingReduce, hj, ↓reduceIte]

lemma boundFixingReduce_rhs {n : Type*} [Fintype n] (ℓG uG : n → EReal)
    (C : LinearConstraint n) (ρ : NodeState n) (r : n) :
    (boundFixingReduce ℓG uG C ρ r).rhs = (⌈propBound C ρ r⌉ : ℝ) +
      ∑ j ∈ @Finset.erase n (Classical.decEq n) Finset.univ r,
        @ite ℝ (IsRelaxable C ℓG uG ρ j) (Classical.propDecidable _) 0
          (@ite ℝ (0 < C.a j) (Classical.propDecidable _)
            ((⌈C.a j / C.a r⌉ : ℝ) * (ℓG j).toReal)
            (-(⌈(-C.a j) / C.a r⌉ : ℝ) * (uG j).toReal)) := by rfl

/-- Sufficiency of endpoint bound fixings (`generalmip.tex:63-67`): when every coordinate `j ≠ r` in
`ρ` is either at its global bounds or fixed to an integral global endpoint (`ℓG j` or `uG j`) and
`0 < C.a r`, `boundFixingReduce ℓG uG C ρ r` is valid on all globally feasible integer points and
propagates `x_r` tightly (`propBound = ⌈propBound C ρ r⌉ ∈ ℤ`). -/
theorem boundFixingReduce_propagates_tightly {n : Type*} [Fintype n] {ℓG uG : n → EReal}
    {C : LinearConstraint n} {ρ : NodeState n} {r : n}
    (hbox : IsExtendedBox ρ.ℓ ρ.u) (ha_r : 0 < C.a r) (hres : resMaxAct C ρ r < ⊤)
    (hEndpts : ∀ j ≠ r,
      (ρ.ℓ j = ℓG j ∧ ρ.u j = uG j) ∨
      (ρ.ℓ j = ℓG j ∧ ρ.u j = ℓG j ∧ ∃ z : ℤ, ((z : ℝ) : EReal) = ℓG j) ∨
      (ρ.ℓ j = uG j ∧ ρ.u j = uG j ∧ ∃ z : ℤ, ((z : ℝ) : EReal) = uG j)) :
    (∀ x ∈ boundBox ℓG uG ∩ intPoints n, C.Satisfies x →
      (boundFixingReduce ℓG uG C ρ r).Satisfies x) ∧
    propBound (boundFixingReduce ℓG uG C ρ r) ρ r = (⌈propBound C ρ r⌉ : ℝ) ∧
    IsTightProp Set.univ (boundFixingReduce ℓG uG C ρ r) ρ r := by
  classical
  let E := Finset.univ.erase r; let C_red := boundFixingReduce ℓG uG C ρ r
  let s : n → ℝ := fun j ↦
    if IsRelaxable C ℓG uG ρ j then 0
    else if 0 < C.a j then (⌈C.a j / C.a r⌉ : ℝ) * (ℓG j).toReal
    else -(⌈(-C.a j) / C.a r⌉ : ℝ) * (uG j).toReal
  have hnb : ∀ j ∈ E, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := fun j _ ↦ by
    rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl, hu⟩; exact termMaxAct_ne_bot _ hlu hl hu
  have hres_nt : ∑ j ∈ E, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊤ := by
    rw [← resMaxAct_eq_sum_erase]; exact ne_of_lt hres
  have hfix : ∀ j ∈ E, ¬ IsRelaxable C ℓG uG ρ j →
      ∃ z c_int : ℤ, ρ.ℓ j = ((z : ℝ) : EReal) ∧ ρ.u j = ((z : ℝ) : EReal) ∧
        C_red.a j = (c_int : ℝ) ∧ s j = (c_int : ℝ) * (z : ℝ) ∧
        ∀ x ∈ boundBox ℓG uG,
          (C.a j * x j - (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)).toReal) / C.a r ≤
            (c_int : ℝ) * (x j - (z : ℝ)) := by
    intro j hj hrel; have hjr := Finset.ne_of_mem_erase hj
    by_cases hpos : 0 < C.a j
    · have hcase : ρ.ℓ j = ℓG j ∧ ρ.u j = ℓG j ∧ ∃ z : ℤ, ((z : ℝ) : EReal) = ℓG j := by
        rcases hEndpts j hjr with ⟨_, hu⟩ | hf | ⟨_, hu, _⟩
        · exact False.elim (hrel (isRelaxable_iff.mpr (Or.inr (Or.inl ⟨hpos, hu⟩))))
        · exact hf
        · exact False.elim (hrel (isRelaxable_iff.mpr (Or.inr (Or.inl ⟨hpos, hu⟩))))
      rcases hcase with ⟨hℓ, hu, z, hz⟩
      refine ⟨z, ⌈C.a j / C.a r⌉, hℓ.trans hz.symm, hu.trans hz.symm, ?_, ?_, fun x hx ↦ ?_⟩
      · simp only [C_red, boundFixingReduce, hjr, hrel, hpos, ↓reduceIte]
      · simp only [s, hrel, hpos, ↓reduceIte, ← hz, EReal.toReal_coe]
      · have hzx : (z : ℝ) ≤ x j := EReal.coe_le_coe_iff.mp (hz ▸ ((mem_boundBox_iff.mp hx) j).1)
        rw [hℓ, hu, ← hz, termMaxAct_def, ← EReal.coe_mul, max_self, EReal.toReal_coe,
          show (C.a j * x j - C.a j * z) / C.a r = (C.a j / C.a r) * (x j - z) by ring]
        exact mul_le_mul_of_nonneg_right (Int.le_ceil _) (sub_nonneg.mpr hzx)
    · have hneg := lt_of_le_of_ne (not_lt.mp hpos) fun h0 ↦ hrel (isRelaxable_iff.mpr (Or.inl h0))
      have hcase : ρ.ℓ j = uG j ∧ ρ.u j = uG j ∧ ∃ z : ℤ, ((z : ℝ) : EReal) = uG j := by
        rcases hEndpts j hjr with ⟨hℓ, _⟩ | ⟨hℓ, _, _⟩ | hf
        · exact False.elim (hrel (isRelaxable_iff.mpr (Or.inr (Or.inr ⟨hneg, hℓ⟩))))
        · exact False.elim (hrel (isRelaxable_iff.mpr (Or.inr (Or.inr ⟨hneg, hℓ⟩))))
        · exact hf
      rcases hcase with ⟨hℓ, hu, z, hz⟩
      refine ⟨z, -⌈(-C.a j) / C.a r⌉, hℓ.trans hz.symm, hu.trans hz.symm, ?_, ?_, fun x hx ↦ ?_⟩
      · simp only [C_red, boundFixingReduce, hjr, hrel, hpos, ↓reduceIte, Int.cast_neg]
      · simp only [s, hrel, hpos, ↓reduceIte, ← hz, EReal.toReal_coe, Int.cast_neg]
      · have hxz : x j ≤ (z : ℝ) := EReal.coe_le_coe_iff.mp (hz ▸ ((mem_boundBox_iff.mp hx) j).2)
        rw [hℓ, hu, ← hz, termMaxAct_def, ← EReal.coe_mul, max_self, EReal.toReal_coe, Int.cast_neg,
          show (C.a j * x j - C.a j * z) / C.a r = ((-C.a j) / C.a r) * (z - x j) by ring,
          show -(⌈(-C.a j) / C.a r⌉ : ℝ) * (x j - z) = (⌈(-C.a j) / C.a r⌉ : ℝ) * (z - x j) by ring]
        exact mul_le_mul_of_nonneg_right (Int.le_ceil _) (sub_nonneg.mpr hxz)
  have hterm_red : ∀ j ∈ E, termMaxAct (C_red.a j) (ρ.ℓ j) (ρ.u j) = ((s j : ℝ) : EReal) := by
    intro j hj; have hjr := Finset.ne_of_mem_erase hj
    by_cases hrel : IsRelaxable C ℓG uG ρ j
    · simp only [C_red, boundFixingReduce, hjr, hrel, ↓reduceIte, s, termMaxAct_zero]
      exact EReal.coe_zero.symm
    · rcases hfix j hj hrel with ⟨z, c_int, hℓ, hu, ha_eq, hs_eq, _⟩
      rw [hℓ, hu, ha_eq, hs_eq, termMaxAct_def, ← EReal.coe_mul, max_self]
  have hrhs_eq : C_red.rhs = (⌈propBound C ρ r⌉ : ℝ) + ∑ j ∈ E, s j :=
    boundFixingReduce_rhs ℓG uG C ρ r
  have hpb_red : propBound C_red ρ r = (⌈propBound C ρ r⌉ : ℝ) := by
    have hres_red : resMaxAct C_red ρ r = ((∑ j ∈ E, s j : ℝ) : EReal) := by
      rw [resMaxAct_eq_sum_erase, ereal_coe_finset_sum]; exact Finset.sum_congr rfl hterm_red
    rw [propBound_def, hres_red, EReal.toReal_coe, boundFixingReduce_a_self, div_one, hrhs_eq]
    ring
  refine ⟨fun x ⟨hx_box, hx_int⟩ hsat ↦ ?_, hpb_red,
    isTightProp_iff.mpr (Or.inr ⟨⌈propBound C ρ r⌉, hpb_red.symm⟩)⟩
  have hcoord : ∀ j ∈ E, ∃ m : ℤ, (m : ℝ) = C_red.a j * x j - s j ∧
      (C.a j * x j - (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)).toReal) / C.a r ≤ m := by
    intro j hj; have hjr := Finset.ne_of_mem_erase hj
    have htj_nt := term_ne_top_of_sum_ne_top hnb hres_nt hj
    rcases isExtendedBox_iff.mp hbox j with ⟨hlu_j, hl_nt, hu_nb⟩
    rcases mem_intPoints_iff.mp hx_int j with ⟨xj_z, hxj_z⟩
    by_cases hrel : IsRelaxable C ℓG uG ρ j
    · refine ⟨0, ?_, ?_⟩
      · simp only [C_red, boundFixingReduce, hjr, hrel, ↓reduceIte, s, zero_mul, sub_zero,
          Int.cast_zero]
      · rw [Int.cast_zero, div_nonpos_iff]; refine Or.inr ⟨sub_nonpos.mpr ?_, le_of_lt ha_r⟩
        rcases isRelaxable_iff.mp hrel with h0 | ⟨hpos, hu⟩ | ⟨hneg, hℓ⟩
        · simp [h0]
        · have hut : ρ.u j ≠ ⊤ := fun ht ↦ htj_nt (by
            rw [termMaxAct_of_pos hpos hlu_j, ht, EReal.mul_top_of_pos (by exact_mod_cast hpos)])
          have hxu : x j ≤ (ρ.u j).toReal := EReal.coe_le_coe_iff.mp
            ((EReal.coe_toReal hut hu_nb).symm ▸ hu.symm ▸ ((mem_boundBox_iff.mp hx_box) j).2)
          rw [termMaxAct_of_pos hpos hlu_j, ← EReal.coe_toReal hut hu_nb, ← EReal.coe_mul,
            EReal.toReal_coe]
          exact mul_le_mul_of_nonneg_left hxu (le_of_lt hpos)
        · have hlb : ρ.ℓ j ≠ ⊥ := fun hb ↦ htj_nt (by
            rw [termMaxAct_of_neg hneg hlu_j, hb, EReal.mul_bot_of_neg (by exact_mod_cast hneg)])
          have hlx : (ρ.ℓ j).toReal ≤ x j := EReal.coe_le_coe_iff.mp
            ((EReal.coe_toReal hl_nt hlb).symm ▸ hℓ.symm ▸ ((mem_boundBox_iff.mp hx_box) j).1)
          rw [termMaxAct_of_neg hneg hlu_j, ← EReal.coe_toReal hl_nt hlb, ← EReal.coe_mul,
            EReal.toReal_coe]
          exact mul_le_mul_of_nonpos_left hlx (le_of_lt hneg)
    · rcases hfix j hj hrel with ⟨z, c_int, _, _, ha_eq, hs_eq, hineq⟩
      refine ⟨c_int * (xj_z - z), ?_, ?_⟩
      · rw [ha_eq, hs_eq, ← hxj_z, Int.cast_mul, Int.cast_sub]; ring
      · rw [Int.cast_mul, Int.cast_sub, hxj_z]; exact hineq x hx_box
  choose m hm_eq hm_ge using fun j (hj : j ∈ E) ↦ hcoord j hj
  rcases mem_intPoints_iff.mp hx_int r with ⟨xr_z, hxr_z⟩
  let M : ℤ := xr_z + ∑ j ∈ E.attach, m j.1 j.2
  have hM_real : (M : ℝ) = x r + ∑ j ∈ E, (C_red.a j * x j - s j) := by
    simp only [M, Int.cast_add, Int.cast_sum, hxr_z, ← Finset.sum_attach E]
    exact congrArg (x r + ·) (Finset.sum_congr rfl fun j _ ↦ hm_eq j.1 j.2)
  have hpb_le_M : propBound C ρ r ≤ (M : ℝ) := by
    have hsum_ge :
        ∑ j ∈ E, (C.a j * x j - (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)).toReal) / C.a r ≤
          ∑ j ∈ E, (C_red.a j * x j - s j) :=
      Finset.sum_le_sum fun j hj ↦ (hm_eq j hj) ▸ hm_ge j hj
    have hres_real : (resMaxAct C ρ r).toReal =
        ∑ j ∈ E, (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)).toReal := by
      rw [resMaxAct_eq_sum_erase]; exact sum_ereal_toReal_eq hnb hres_nt
    have hdot_C : C.rhs ≤ C.a r * x r + ∑ j ∈ E, C.a j * x j := by
      have hd : C.a ⬝ᵥ x = C.a r * x r + ∑ j ∈ E, C.a j * x j := by
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      linarith [LinearConstraint.satisfies_iff.mp hsat]
    have hdiv : propBound C ρ r ≤
        x r + ∑ j ∈ E, (C.a j * x j - (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)).toReal) / C.a r := by
      rw [propBound_def, ← Finset.sum_div, Finset.sum_sub_distrib, ← hres_real]
      have hmul : C.rhs - (resMaxAct C ρ r).toReal ≤
          C.a r * x r + (∑ j ∈ E, C.a j * x j - (resMaxAct C ρ r).toReal) := by linarith
      have hid : (C.a r * x r + (∑ j ∈ E, C.a j * x j - (resMaxAct C ρ r).toReal)) / C.a r =
          x r + (∑ j ∈ E, C.a j * x j - (resMaxAct C ρ r).toReal) / C.a r := by
        field_simp [ne_of_gt ha_r]
      exact hid ▸ div_le_div_of_nonneg_right hmul (le_of_lt ha_r)
    linarith [hM_real]
  have hceil_le : (⌈propBound C ρ r⌉ : ℝ) ≤ x r + ∑ j ∈ E, C_red.a j * x j - ∑ j ∈ E, s j := by
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    exact hM_real ▸ Int.cast_le.mpr (Int.ceil_le.mpr hpb_le_M)
  rw [LinearConstraint.satisfies_iff, hrhs_eq, dotProduct,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
    show C_red.a r = 1 from boundFixingReduce_a_self ℓG uG C ρ r, one_mul]
  linarith

/-- Non-linearity of general-integer conflict bound disjunctions (`generalmip.tex:69-75`): on the
integer domain `G = {1, 2, 3, 4, 5} ⊆ ℝ¹`, the conflict disjunction `{x ∈ G | x 0 ≤ 1 ∨ 4 ≤ x 0}`
cannot be represented as `G ∩ C.halfspace` for any single `LinearConstraint (Fin 1)`. -/
theorem bound_disjunction_not_linear :
    let G : Set (Fin 1 → ℝ) :=
      boundBox ![((1 : ℝ) : EReal)] ![((5 : ℝ) : EReal)] ∩ intPoints (Fin 1)
    ¬ ∃ C : LinearConstraint (Fin 1), {x ∈ G | x 0 ≤ 1 ∨ 4 ≤ x 0} = G ∩ C.halfspace := by
  intro G ⟨C, hEq⟩
  have hmemG : ∀ z : ℤ, 1 ≤ z → z ≤ 5 → (![(z : ℝ)] : Fin 1 → ℝ) ∈ G := fun z h1 h5 ↦
    ⟨mem_boundBox_iff.mpr fun i ↦ by
      fin_cases i
      exact ⟨EReal.coe_le_coe_iff.mpr (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast h1),
        EReal.coe_le_coe_iff.mpr (show (z : ℝ) ≤ 5 by exact_mod_cast h5)⟩,
     mem_intPoints_iff.mpr fun i ↦ by fin_cases i; exact ⟨z, by simp⟩⟩
  have hx1 : (![(1 : ℝ)] : Fin 1 → ℝ) ∈ C.halfspace := by
    have hmem : (![(1 : ℝ)] : Fin 1 → ℝ) ∈ {x ∈ G | x 0 ≤ 1 ∨ 4 ≤ x 0} :=
      ⟨by simpa using hmemG 1 (by omega) (by omega), Or.inl (by simp)⟩
    rw [hEq] at hmem; exact hmem.2
  have hx4 : (![(4 : ℝ)] : Fin 1 → ℝ) ∈ C.halfspace := by
    have hmem : (![(4 : ℝ)] : Fin 1 → ℝ) ∈ {x ∈ G | x 0 ≤ 1 ∨ 4 ≤ x 0} :=
      ⟨by simpa using hmemG 4 (by omega) (by omega), Or.inr (by simp)⟩
    rw [hEq] at hmem; exact hmem.2
  have hx2_half : (![(2 : ℝ)] : Fin 1 → ℝ) ∈ C.halfspace := by
    have hcomb : (2 / 3 : ℝ) • (![(1 : ℝ)] : Fin 1 → ℝ) +
        (1 / 3 : ℝ) • (![(4 : ℝ)] : Fin 1 → ℝ) = ![(2 : ℝ)] := by
      ext i; fin_cases i; simp; norm_num
    exact hcomb ▸ convex_halfspace C hx1 hx4 (by norm_num) (by norm_num) (by norm_num)
  have hx2_disj : (![(2 : ℝ)] : Fin 1 → ℝ) ∈ {x ∈ G | x 0 ≤ 1 ∨ 4 ≤ x 0} := by
    rw [hEq]; exact ⟨by simpa using hmemG 2 (by omega) (by omega), hx2_half⟩
  rcases hx2_disj.2 with hle | hge
  · simp at hle
  · norm_num at hge

end Papers.arxiv_2410_15110
