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

public import Papers.arxiv_2410_15110.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Infeasibility Equivalence, Variable Relaxability, and Bound Propagation

This module formalizes the geometric local-infeasibility characterization, variable relaxability,
and linear constraint bound propagation of Sections 2.1 and 2.2 of `arXiv:2410.15110v2`:

- Exact equivalence `isInfeasible_iff_forall_not_satisfies` between `maxAct C ρ < C.rhs` and
  emptiness of `{x ∈ ρ.localBox | C.Satisfies x}` over any nonempty extended-real box (including
  `±∞` bounds).
- Coordinatewise relaxability `IsRelaxable`, non-relaxability `IsNonRelaxable`, the set of
  non-relaxable continuous variables `nonRelaxableContVars`, single-term invariance
  `isRelaxable_iff_termMaxAct_eq`, and whole-constraint activity invariance
  `isRelaxable_iff_maxAct_relax_eq` under `resMaxAct C ρ j < ⊤`.
- Bound-strengthening propagation (`propBound`, `propBound_eq_ub_add_div`,
  `propBound_eq_lb_add_div`), unrounded and integer-rounded validity (`le_of_satisfies_of_pos`,
  `ceil_le_of_satisfies_of_pos`, `ge_of_satisfies_of_neg`, `floor_ge_of_satisfies_of_neg`), and
  tight propagation (`IsTightProp`, `PropagatesStep`, `PropagatesTightlyStep`).

## Main declarations

- `Papers.«arxiv-2410.15110».isInfeasible_iff_forall_not_satisfies`: local infeasibility iff no
  solution exists in `ρ.localBox`.
- `Papers.«arxiv-2410.15110».IsRelaxable`, `Papers.«arxiv-2410.15110».IsNonRelaxable`,
  `Papers.«arxiv-2410.15110».nonRelaxableContVars`,
  `Papers.«arxiv-2410.15110».isRelaxable_iff_maxAct_relax_eq`: variable relaxability and activity
  invariance.
- `Papers.«arxiv-2410.15110».propBound`, `Papers.«arxiv-2410.15110».IsTightProp`,
  `Papers.«arxiv-2410.15110».PropagatesStep`, `Papers.«arxiv-2410.15110».PropagatesTightlyStep`:
  bound propagation and tight propagation.

## Source correspondence

Compiled source in `chapters/preliminaries.tex`
(`arXiv:2410.15110v2`):

- `\label{sec:notation}` (lines 134–154): `isInfeasible_iff_forall_not_satisfies`, `IsRelaxable`,
  `IsNonRelaxable`, `nonRelaxableContVars`, `isRelaxable_iff_termMaxAct_eq`,
  `isRelaxable_iff_maxAct_relax_eq`.
- `\label{eq:actprop}`, `\label{eq:proplb}` (lines 155–205): `propBound`,
  `propBound_eq_ub_add_div`, `propBound_eq_lb_add_div`, `le_of_satisfies_of_pos`,
  `ceil_le_of_satisfies_of_pos`, `ge_of_satisfies_of_neg`, `floor_ge_of_satisfies_of_neg`,
  `IsTightProp`, `deducedLower`, `deducedUpper`, `PropagatesStep`, `PropagatesTightlyStep`.

## Formalization notes

In `chapters/preliminaries.tex` lines 139–144, equivalence between whole-constraint maximal-activity
invariance under relaxing coordinate `j` to `(ℓ_j, u_j)` and the coordinatewise condition
`a_j = 0 ∨ (a_j > 0 ∧ u_j^ρ = u_j) ∨ (a_j < 0 ∧ ℓ_j^ρ = ℓ_j)` requires finite residual maximal
activity `resMaxAct C ρ j < ⊤` (`isRelaxable_iff_maxAct_relax_eq`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

/-! ### Private `EReal` summation helpers -/

private lemma ereal_add_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact False.elim (hx rfl)
  | coe rx =>
    induction y using EReal.rec with
    | bot => exact False.elim (hy rfl)
    | coe ry => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_add_top]; exact top_ne_bot
  | top => rw [EReal.top_add_of_ne_bot hy]; exact top_ne_bot

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_ereal_eq_top_iff {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nb : ∑ i ∈ s, f i ≠ ⊥ := sum_ereal_ne_bot s hfs
    rw [Finset.sum_insert ha]
    constructor
    · intro htop
      by_cases hatop : f a = ⊤
      · exact ⟨a, Finset.mem_insert_self a s, hatop⟩
      · by_cases hstop : ∑ i ∈ s, f i = ⊤
        · rcases (ih hfs).mp hstop with ⟨i, hi, hitop⟩
          exact ⟨i, Finset.mem_insert_of_mem hi, hitop⟩
        · lift f a to ℝ using ⟨hatop, hfa⟩ with ra hra
          lift (∑ i ∈ s, f i) to ℝ using ⟨hstop, hsum_nb⟩ with rs hrs
          rw [← EReal.coe_add] at htop
          exact False.elim (EReal.coe_ne_top _ htop)
    · rintro ⟨i, hi, hitop⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hitop, EReal.top_add_of_ne_bot hsum_nb]
      · rw [(ih hfs).mpr ⟨i, his, hitop⟩, EReal.add_top_of_ne_bot hfa]

/-! ### Exact characterization of local infeasibility -/

/-- Exact characterization of local infeasibility: when `IsExtendedBox ρ.ℓ ρ.u` holds,
`IsInfeasible C ρ` holds if and only if no `x ∈ ρ.localBox` satisfies `C`. -/
theorem isInfeasible_iff_forall_not_satisfies {n : Type*} [Fintype n]
    {C : LinearConstraint n} {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) :
    IsInfeasible C ρ ↔ ∀ x ∈ ρ.localBox, ¬ C.Satisfies x := by
  classical
  have hnb : ∀ j ∈ (Finset.univ : Finset n), termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := by
    intro j _
    rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl, hu⟩
    exact termMaxAct_ne_bot (C.a j) hlu hl hu
  constructor
  · intro hinf x hx hsat
    have hle : ((C.rhs : ℝ) : EReal) ≤ ((C.a ⬝ᵥ x : ℝ) : EReal) := by
      exact_mod_cast LinearConstraint.satisfies_iff.mp hsat
    exact not_lt_of_ge (le_trans hle (dotProduct_le_maxAct C hx)) (isInfeasible_iff.mp hinf)
  · intro hnone
    rw [isInfeasible_iff]
    by_contra hge
    have hfeas : (C.rhs : EReal) ≤ maxAct C ρ := not_lt.mp hge
    by_cases htop : maxAct C ρ = ⊤
    · rw [maxAct_def, sum_ereal_eq_top_iff Finset.univ hnb] at htop
      rcases htop with ⟨j₀, _, hj₀⟩
      rcases boundBox_nonempty_iff.mpr hbox with ⟨x₀, hx₀⟩
      rcases isExtendedBox_iff.mp hbox j₀ with ⟨hlu₀, hl₀, hu₀⟩
      let Srest : ℝ := ∑ j ∈ Finset.univ.erase j₀, C.a j * x₀ j
      rcases lt_trichotomy (C.a j₀) 0 with ha | ha0 | ha
      · rw [termMaxAct_of_neg ha hlu₀] at hj₀
        have hlbot : ρ.ℓ j₀ = ⊥ := by
          by_contra hne
          lift (ρ.ℓ j₀) to ℝ using ⟨hl₀, hne⟩ with lr hlr
          rw [← EReal.coe_mul] at hj₀
          exact EReal.coe_ne_top _ hj₀
        rcases eq_top_or_lt_top (ρ.u j₀) with hutop | hutop
        · let v : ℝ := (C.rhs - Srest) / C.a j₀
          let x : n → ℝ := Function.update x₀ j₀ v
          have hxmem : x ∈ ρ.localBox := by
            rw [NodeState.mem_localBox_iff]
            intro j
            by_cases hj : j = j₀
            · subst hj; simp [x, hlbot, hutop]
            · simpa [x, hj] using (mem_boundBox_iff.mp hx₀) j
          refine hnone x hxmem ?_
          rw [LinearConstraint.satisfies_iff, dotProduct,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          have herase : ∑ j ∈ Finset.univ.erase j₀, C.a j * x j = Srest :=
            Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj]
          rw [herase]
          simp only [x, Function.update_self, v]
          rw [mul_div_cancel₀ _ (ne_of_lt ha)]
          linarith
        · lift (ρ.u j₀) to ℝ using ⟨ne_of_lt hutop, hu₀⟩ with ur hur
          let v : ℝ := min ur ((C.rhs - Srest) / C.a j₀)
          let x : n → ℝ := Function.update x₀ j₀ v
          have hxmem : x ∈ ρ.localBox := by
            rw [NodeState.mem_localBox_iff]
            intro j
            by_cases hj : j = j₀
            · subst hj
              rw [hlbot, ← hur]
              simp only [x, Function.update_self, bot_le, true_and, EReal.coe_le_coe_iff]
              exact min_le_left _ _
            · simpa [x, hj] using (mem_boundBox_iff.mp hx₀) j
          refine hnone x hxmem ?_
          rw [LinearConstraint.satisfies_iff, dotProduct,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          have herase : ∑ j ∈ Finset.univ.erase j₀, C.a j * x j = Srest :=
            Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj]
          rw [herase]
          simp only [x, Function.update_self]
          have hvle : v ≤ (C.rhs - Srest) / C.a j₀ := min_le_right _ _
          have hmul : C.rhs - Srest ≤ C.a j₀ * v := by
            have h1 := mul_le_mul_of_nonpos_left hvle (le_of_lt ha)
            rwa [mul_div_cancel₀ _ (ne_of_lt ha)] at h1
          linarith
      · simp [ha0] at hj₀
      · rw [termMaxAct_of_pos ha hlu₀] at hj₀
        have hutop : ρ.u j₀ = ⊤ := by
          by_contra hne
          lift (ρ.u j₀) to ℝ using ⟨hne, hu₀⟩ with ur hur
          rw [← EReal.coe_mul] at hj₀
          exact EReal.coe_ne_top _ hj₀
        rcases eq_bot_or_bot_lt (ρ.ℓ j₀) with hlbot | hlbot
        · let v : ℝ := (C.rhs - Srest) / C.a j₀
          let x : n → ℝ := Function.update x₀ j₀ v
          have hxmem : x ∈ ρ.localBox := by
            rw [NodeState.mem_localBox_iff]
            intro j
            by_cases hj : j = j₀
            · subst hj; simp [x, hlbot, hutop]
            · simpa [x, hj] using (mem_boundBox_iff.mp hx₀) j
          refine hnone x hxmem ?_
          rw [LinearConstraint.satisfies_iff, dotProduct,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          have herase : ∑ j ∈ Finset.univ.erase j₀, C.a j * x j = Srest :=
            Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj]
          rw [herase]
          simp only [x, Function.update_self, v]
          rw [mul_div_cancel₀ _ (ne_of_gt ha)]
          linarith
        · lift (ρ.ℓ j₀) to ℝ using ⟨hl₀, ne_of_gt hlbot⟩ with lr hlr
          let v : ℝ := max lr ((C.rhs - Srest) / C.a j₀)
          let x : n → ℝ := Function.update x₀ j₀ v
          have hxmem : x ∈ ρ.localBox := by
            rw [NodeState.mem_localBox_iff]
            intro j
            by_cases hj : j = j₀
            · subst hj
              rw [hutop, ← hlr]
              simp only [x, Function.update_self, le_top, and_true, EReal.coe_le_coe_iff]
              exact le_max_left _ _
            · simpa [x, hj] using (mem_boundBox_iff.mp hx₀) j
          refine hnone x hxmem ?_
          rw [LinearConstraint.satisfies_iff, dotProduct,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          have herase : ∑ j ∈ Finset.univ.erase j₀, C.a j * x j = Srest :=
            Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj]
          rw [herase]
          simp only [x, Function.update_self]
          have hvge : (C.rhs - Srest) / C.a j₀ ≤ v := le_max_right _ _
          have hmul : C.rhs - Srest ≤ C.a j₀ * v := by
            have h1 := mul_le_mul_of_nonneg_left hvge (le_of_lt ha)
            rwa [mul_div_cancel₀ _ (ne_of_gt ha)] at h1
          linarith
    · have hnot_top : ∀ j, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊤ := fun j hjt ↦
        htop (by
          rw [maxAct_def]
          exact (sum_ereal_eq_top_iff Finset.univ hnb).mpr ⟨j, Finset.mem_univ j, hjt⟩)
      have hex : ∀ j, ∃ v : ℝ, (ρ.ℓ j ≤ (v : EReal) ∧ (v : EReal) ≤ ρ.u j) ∧
          ((C.a j * v : ℝ) : EReal) = termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) := by
        intro j
        rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl, hu⟩
        rcases lt_trichotomy (C.a j) 0 with ha | ha0 | ha
        · have hlt := hnot_top j
          rw [termMaxAct_of_neg ha hlu] at hlt ⊢
          have hlbot : ρ.ℓ j ≠ ⊥ := by
            intro hb; rw [hb, EReal.mul_bot_of_neg (by exact_mod_cast ha)] at hlt; exact hlt rfl
          lift (ρ.ℓ j) to ℝ using ⟨hl, hlbot⟩ with lr hlr
          exact ⟨lr, ⟨le_rfl, hlu⟩, by rw [EReal.coe_mul]⟩
        · rcases nonempty_extendedScalarInterval_iff.mpr ⟨hlu, hl, hu⟩ with ⟨v, hv⟩
          exact ⟨v, mem_extendedScalarInterval_iff.mp hv, by simp [ha0]⟩
        · have hlt := hnot_top j
          rw [termMaxAct_of_pos ha hlu] at hlt ⊢
          have hutop : ρ.u j ≠ ⊤ := by
            intro ht; rw [ht, EReal.mul_top_of_pos (by exact_mod_cast ha)] at hlt; exact hlt rfl
          lift (ρ.u j) to ℝ using ⟨hutop, hu⟩ with ur hur
          exact ⟨ur, ⟨hlu, le_rfl⟩, by rw [EReal.coe_mul]⟩
      let x : n → ℝ := fun j ↦ (hex j).choose
      have hxmem : x ∈ ρ.localBox := by
        rw [NodeState.mem_localBox_iff]
        exact fun j ↦ (hex j).choose_spec.1
      have hsum_eq : ((C.a ⬝ᵥ x : ℝ) : EReal) = maxAct C ρ := by
        rw [dotProduct, ereal_coe_finset_sum, maxAct_def]
        exact Finset.sum_congr rfl fun j _ ↦ (hex j).choose_spec.2
      have hsat : C.Satisfies x := by
        rw [LinearConstraint.satisfies_iff]
        rw [← hsum_eq] at hfeas
        exact_mod_cast hfeas
      exact hnone x hxmem hsat

/-! ### Relaxable and non-relaxable variables -/

/-- State obtained from `ρ` by relaxing coordinate `j` to its global bounds `(ℓG j, uG j)`. -/
noncomputable def NodeState.relaxCoord {n : Type*} (ℓG uG : n → EReal) (ρ : NodeState n)
    (j : n) : NodeState n where
  ℓ := @Function.update n (fun _ ↦ EReal) (Classical.decEq n) ρ.ℓ j (ℓG j)
  u := @Function.update n (fun _ ↦ EReal) (Classical.decEq n) ρ.u j (uG j)
  varidx := ρ.varidx
  reason := ρ.reason

@[simp] lemma NodeState.relaxCoord_ℓ_self {n : Type*} (ℓG uG : n → EReal) (ρ : NodeState n)
    (j : n) : (ρ.relaxCoord ℓG uG j).ℓ j = ℓG j := by simp [NodeState.relaxCoord]

@[simp] lemma NodeState.relaxCoord_u_self {n : Type*} (ℓG uG : n → EReal) (ρ : NodeState n)
    (j : n) : (ρ.relaxCoord ℓG uG j).u j = uG j := by simp [NodeState.relaxCoord]

@[simp] lemma NodeState.relaxCoord_ℓ_of_ne {n : Type*} (ℓG uG : n → EReal) (ρ : NodeState n)
    {k j : n} (h : k ≠ j) : (ρ.relaxCoord ℓG uG j).ℓ k = ρ.ℓ k := by
  simp [NodeState.relaxCoord, h]

@[simp] lemma NodeState.relaxCoord_u_of_ne {n : Type*} (ℓG uG : n → EReal) (ρ : NodeState n)
    {k j : n} (h : k ≠ j) : (ρ.relaxCoord ℓG uG j).u k = ρ.u k := by
  simp [NodeState.relaxCoord, h]

/-- Coordinatewise relaxability of variable `j` for constraint `C` under state `ρ` relative to
global bounds `(ℓG, uG)`: `C.a j = 0 ∨ (0 < C.a j ∧ ρ.u j = uG j) ∨ (C.a j < 0 ∧ ρ.ℓ j = ℓG j)`. -/
def IsRelaxable {n : Type*} (C : LinearConstraint n) (ℓG uG : n → EReal)
    (ρ : NodeState n) (j : n) : Prop :=
  C.a j = 0 ∨ (0 < C.a j ∧ ρ.u j = uG j) ∨ (C.a j < 0 ∧ ρ.ℓ j = ℓG j)

/-- Non-relaxability of variable `j` for constraint `C` under state `ρ`. -/
def IsNonRelaxable {n : Type*} (C : LinearConstraint n) (ℓG uG : n → EReal)
    (ρ : NodeState n) (j : n) : Prop :=
  ¬ IsRelaxable C ℓG uG ρ j

@[simp]
lemma isRelaxable_iff {n : Type*} {C : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ : NodeState n} {j : n} :
    IsRelaxable C ℓG uG ρ j ↔
      C.a j = 0 ∨ (0 < C.a j ∧ ρ.u j = uG j) ∨ (C.a j < 0 ∧ ρ.ℓ j = ℓG j) := by
  rfl

lemma isNonRelaxable_iff {n : Type*} {C : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ : NodeState n} {j : n} :
    IsNonRelaxable C ℓG uG ρ j ↔ ¬ IsRelaxable C ℓG uG ρ j := by
  rfl

/-- Set of non-relaxable continuous variables `nr(C, ρ)` (`j ∉ I` and `IsNonRelaxable`). -/
noncomputable def nonRelaxableContVars {n : Type*} [Fintype n] (I : Set n) (C : LinearConstraint n)
    (ℓG uG : n → EReal) (ρ : NodeState n) : Finset n :=
  @Finset.filter n (fun j ↦ j ∉ I ∧ IsNonRelaxable C ℓG uG ρ j)
    (Classical.decPred _) Finset.univ

@[simp]
lemma mem_nonRelaxableContVars_iff {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    {ℓG uG : n → EReal} {ρ : NodeState n} {j : n} :
    j ∈ nonRelaxableContVars I C ℓG uG ρ ↔ j ∉ I ∧ IsNonRelaxable C ℓG uG ρ j := by
  simp [nonRelaxableContVars]

/-- Single-term equivalence: for valid nested intervals `ℓG j ≤ ρ.ℓ j ≤ ρ.u j ≤ uG j`,
`termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) = termMaxAct (C.a j) (ℓG j) (uG j)` iff `IsRelaxable`. -/
theorem isRelaxable_iff_termMaxAct_eq {n : Type*} {C : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ : NodeState n} {j : n} (hℓ : ℓG j ≤ ρ.ℓ j) (hlu : ρ.ℓ j ≤ ρ.u j) (hu : ρ.u j ≤ uG j)
    (hl_nt : ρ.ℓ j ≠ ⊤) (hu_nb : ρ.u j ≠ ⊥) :
    IsRelaxable C ℓG uG ρ j ↔
      termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) = termMaxAct (C.a j) (ℓG j) (uG j) := by
  have hluG : ℓG j ≤ uG j := le_trans hℓ (le_trans hlu hu)
  rcases lt_trichotomy (C.a j) 0 with ha | ha0 | ha
  · rw [termMaxAct_of_neg ha hlu, termMaxAct_of_neg ha hluG]
    constructor
    · rintro (h0 | ⟨hp, _⟩ | ⟨_, heq⟩)
      · linarith
      · linarith
      · rw [heq]
    · intro heq
      refine Or.inr (Or.inr ⟨ha, ?_⟩)
      by_cases hlG_bot : ℓG j = ⊥
      · rw [hlG_bot, EReal.mul_bot_of_neg (by exact_mod_cast ha)] at heq
        have hl_bot : ρ.ℓ j = ⊥ := by
          by_contra hne_bot
          lift (ρ.ℓ j) to ℝ using ⟨hl_nt, hne_bot⟩ with lr hlr
          rw [← EReal.coe_mul] at heq
          exact EReal.coe_ne_top _ heq
        rw [hl_bot, hlG_bot]
      · have hl_nb : ρ.ℓ j ≠ ⊥ := fun hb ↦ hlG_bot (le_bot_iff.mp (hb ▸ hℓ))
        lift (ℓG j) to ℝ using ⟨ne_top_of_le_ne_top hl_nt hℓ, hlG_bot⟩ with lGr hlGr
        lift (ρ.ℓ j) to ℝ using ⟨hl_nt, hl_nb⟩ with lr hlr
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at heq
        exact congrArg Real.toEReal (mul_left_cancel₀ (ne_of_lt ha) heq)
  · simp [IsRelaxable, ha0]
  · rw [termMaxAct_of_pos ha hlu, termMaxAct_of_pos ha hluG]
    constructor
    · rintro (h0 | ⟨_, heq⟩ | ⟨hn, _⟩)
      · linarith
      · rw [heq]
      · linarith
    · intro heq
      refine Or.inr (Or.inl ⟨ha, ?_⟩)
      by_cases huG_top : uG j = ⊤
      · rw [huG_top, EReal.mul_top_of_pos (by exact_mod_cast ha)] at heq
        have hu_top : ρ.u j = ⊤ := by
          by_contra hne_top
          lift (ρ.u j) to ℝ using ⟨hne_top, hu_nb⟩ with ur hur
          rw [← EReal.coe_mul] at heq
          exact EReal.coe_ne_top _ heq
        rw [hu_top, huG_top]
      · have huG_nb : uG j ≠ ⊥ := fun hb ↦ hu_nb (le_bot_iff.mp (hb ▸ hu))
        lift (uG j) to ℝ using ⟨huG_top, huG_nb⟩ with uGr huGr
        lift (ρ.u j) to ℝ using ⟨ne_top_of_le_ne_top huG_top hu, hu_nb⟩ with ur hur
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at heq
        exact congrArg Real.toEReal (mul_left_cancel₀ (ne_of_gt ha) heq)

/-- Whole-constraint equivalence (`preliminaries.tex:139-144` repaired): when
`IsExtendedBox ρ.ℓ ρ.u`, `ℓG ≤ ρ.ℓ ≤ ρ.u ≤ uG`, and `resMaxAct C ρ j < ⊤`,
`maxAct C (ρ.relaxCoord ℓG uG j) = maxAct C ρ` holds if and only if `IsRelaxable C ℓG uG ρ j`. -/
theorem isRelaxable_iff_maxAct_relax_eq {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ℓG uG : n → EReal} {ρ : NodeState n} {j : n}
    (hbox : IsExtendedBox ρ.ℓ ρ.u) (hℓ : ℓG j ≤ ρ.ℓ j) (hu : ρ.u j ≤ uG j)
    (hres : resMaxAct C ρ j < ⊤) :
    IsRelaxable C ℓG uG ρ j ↔ maxAct C (ρ.relaxCoord ℓG uG j) = maxAct C ρ := by
  classical
  rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl_nt, hu_nb⟩
  rw [isRelaxable_iff_termMaxAct_eq hℓ hlu hu hl_nt hu_nb]
  have hres_eq : resMaxAct C (ρ.relaxCoord ℓG uG j) j = resMaxAct C ρ j := by
    simp only [resMaxAct_def, NodeState.relaxCoord]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Function.update_of_ne hkj]
  have hres_nb : resMaxAct C ρ j ≠ ⊥ := by
    rw [resMaxAct_def]
    refine sum_ereal_ne_bot _ fun k _ ↦ ?_
    rcases isExtendedBox_iff.mp hbox k with ⟨hluk, hlk, huk⟩
    exact termMaxAct_ne_bot (C.a k) hluk hlk huk
  lift (resMaxAct C ρ j) to ℝ using ⟨ne_of_lt hres, hres_nb⟩ with Rr hRr
  rw [maxAct_eq_term_add_resMaxAct C (ρ.relaxCoord ℓG uG j) j,
    maxAct_eq_term_add_resMaxAct C ρ j, hres_eq, ← hRr]
  have hrel_self : (ρ.relaxCoord ℓG uG j).ℓ j = ℓG j ∧ (ρ.relaxCoord ℓG uG j).u j = uG j := by
    simp [NodeState.relaxCoord]
  rw [hrel_self.1, hrel_self.2]
  constructor
  · intro heq; rw [heq]
  · intro hadd
    have ht1_nb : termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := termMaxAct_ne_bot _ hlu hl_nt hu_nb
    have ht2_nb : termMaxAct (C.a j) (ℓG j) (uG j) ≠ ⊥ :=
      termMaxAct_ne_bot _ (le_trans hℓ (le_trans hlu hu))
        (ne_top_of_le_ne_top hl_nt hℓ) (fun hb ↦ hu_nb (le_bot_iff.mp (hb ▸ hu)))
    by_cases ht2 : termMaxAct (C.a j) (ℓG j) (uG j) = ⊤
    · rw [ht2, EReal.top_add_of_ne_bot (EReal.coe_ne_bot Rr)] at hadd
      have ht1 : termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) = ⊤ := by
        by_contra hne
        lift (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)) to ℝ using ⟨hne, ht1_nb⟩ with tr htr
        rw [← EReal.coe_add] at hadd
        exact EReal.coe_ne_top _ hadd.symm
      rw [ht1, ht2]
    · have ht1 : termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊤ := by
        intro ht
        rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot Rr)] at hadd
        lift (termMaxAct (C.a j) (ℓG j) (uG j)) to ℝ using ⟨ht2, ht2_nb⟩ with t2r ht2r
        rw [← EReal.coe_add] at hadd
        exact EReal.coe_ne_top _ hadd
      lift (termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j)) to ℝ using ⟨ht1, ht1_nb⟩ with t1r ht1r
      lift (termMaxAct (C.a j) (ℓG j) (uG j)) to ℝ using ⟨ht2, ht2_nb⟩ with t2r ht2r
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hadd
      exact congrArg Real.toEReal (by linarith : t1r = t2r)

/-! ### Linear constraint bound propagation -/

/-- Unrounded bound `(C.rhs - (resMaxAct C ρ r).toReal) / C.a r` propagated by constraint `C` on
variable `r` in state `ρ`. -/
noncomputable def propBound {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : ℝ :=
  (C.rhs - (resMaxAct C ρ r).toReal) / C.a r

lemma propBound_def {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    propBound C ρ r = (C.rhs - (resMaxAct C ρ r).toReal) / C.a r := by
  rfl

/-- Formula (`eq:proplb`): when `0 < C.a r`, `IsExtendedBox ρ.ℓ ρ.u`, and `maxAct C ρ < ⊤`,
`propBound C ρ r = (ρ.u r).toReal + (C.rhs - (maxAct C ρ).toReal) / C.a r`. -/
theorem propBound_eq_ub_add_div {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (ha : 0 < C.a r)
    (hfin : maxAct C ρ < ⊤) :
    propBound C ρ r = (ρ.u r).toReal + (C.rhs - (maxAct C ρ).toReal) / C.a r := by
  rcases isExtendedBox_iff.mp hbox r with ⟨hlu, _, hu_nb⟩
  have hnb : ∀ j ∈ (Finset.univ : Finset n), termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := by
    intro j _
    rcases isExtendedBox_iff.mp hbox j with ⟨hluj, hlj, huj⟩
    exact termMaxAct_ne_bot (C.a j) hluj hlj huj
  have hnot_top : ∀ j, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊤ := fun j hjt ↦
    ne_of_lt hfin (by
      rw [maxAct_def]
      exact (sum_ereal_eq_top_iff Finset.univ hnb).mpr ⟨j, Finset.mem_univ j, hjt⟩)
  have htr : termMaxAct (C.a r) (ρ.ℓ r) (ρ.u r) = (C.a r : EReal) * ρ.u r :=
    termMaxAct_of_pos ha hlu
  have hu_nt : ρ.u r ≠ ⊤ := by
    intro ht
    apply hnot_top r
    rw [htr, ht, EReal.mul_top_of_pos (by exact_mod_cast ha)]
  lift (ρ.u r) to ℝ using ⟨hu_nt, hu_nb⟩ with ur hur
  have hres_nb : resMaxAct C ρ r ≠ ⊥ := by
    rw [resMaxAct_def]; exact sum_ereal_ne_bot _ fun j _ ↦ hnb j (Finset.mem_univ j)
  have hres_nt : resMaxAct C ρ r ≠ ⊤ := by
    intro ht
    apply ne_of_lt hfin
    rw [maxAct_eq_term_add_resMaxAct C ρ r, ht, EReal.add_top_of_ne_bot (hnb r (Finset.mem_univ r))]
  lift (resMaxAct C ρ r) to ℝ using ⟨hres_nt, hres_nb⟩ with Rr hRr
  have hmax : maxAct C ρ = ((C.a r * ur + Rr : ℝ) : EReal) := by
    rw [maxAct_eq_term_add_resMaxAct C ρ r, ← hur, htr, ← hRr, ← EReal.coe_mul, ← EReal.coe_add]
  rw [propBound, ← hRr, hmax]
  simp only [EReal.toReal_coe]
  field_simp [ne_of_gt ha]
  ring

/-- Symmetric upper-bound formula (`preliminaries.tex:190`): when `C.a r < 0`,
`IsExtendedBox ρ.ℓ ρ.u`, and `maxAct C ρ < ⊤`,
`propBound C ρ r = (ρ.ℓ r).toReal + (C.rhs - (maxAct C ρ).toReal) / C.a r`. -/
theorem propBound_eq_lb_add_div {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (ha : C.a r < 0)
    (hfin : maxAct C ρ < ⊤) :
    propBound C ρ r = (ρ.ℓ r).toReal + (C.rhs - (maxAct C ρ).toReal) / C.a r := by
  rcases isExtendedBox_iff.mp hbox r with ⟨hlu, hl_nt, _⟩
  have hnb : ∀ j ∈ (Finset.univ : Finset n), termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := by
    intro j _
    rcases isExtendedBox_iff.mp hbox j with ⟨hluj, hlj, huj⟩
    exact termMaxAct_ne_bot (C.a j) hluj hlj huj
  have hnot_top : ∀ j, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊤ := fun j hjt ↦
    ne_of_lt hfin (by
      rw [maxAct_def]
      exact (sum_ereal_eq_top_iff Finset.univ hnb).mpr ⟨j, Finset.mem_univ j, hjt⟩)
  have htr : termMaxAct (C.a r) (ρ.ℓ r) (ρ.u r) = (C.a r : EReal) * ρ.ℓ r :=
    termMaxAct_of_neg ha hlu
  have hl_nb : ρ.ℓ r ≠ ⊥ := by
    intro hb
    apply hnot_top r
    rw [htr, hb, EReal.mul_bot_of_neg (by exact_mod_cast ha)]
  lift (ρ.ℓ r) to ℝ using ⟨hl_nt, hl_nb⟩ with lr hlr
  have hres_nb : resMaxAct C ρ r ≠ ⊥ := by
    rw [resMaxAct_def]; exact sum_ereal_ne_bot _ fun j _ ↦ hnb j (Finset.mem_univ j)
  have hres_nt : resMaxAct C ρ r ≠ ⊤ := by
    intro ht
    apply ne_of_lt hfin
    rw [maxAct_eq_term_add_resMaxAct C ρ r, ht, EReal.add_top_of_ne_bot (hnb r (Finset.mem_univ r))]
  lift (resMaxAct C ρ r) to ℝ using ⟨hres_nt, hres_nb⟩ with Rr hRr
  have hmax : maxAct C ρ = ((C.a r * lr + Rr : ℝ) : EReal) := by
    rw [maxAct_eq_term_add_resMaxAct C ρ r, ← hlr, htr, ← hRr, ← EReal.coe_mul, ← EReal.coe_add]
  rw [propBound, ← hRr, hmax]
  simp only [EReal.toReal_coe]
  field_simp [ne_of_lt ha]
  ring

/-- Soundness of lower-bound propagation (`eq:actprop`–`eq:proplb`): if `0 < C.a r`,
`resMaxAct C ρ r < ⊤`, `x ∈ ρ.localBox`, and `C.Satisfies x`, then `propBound C ρ r ≤ x r`. -/
theorem le_of_satisfies_of_pos {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (ha : 0 < C.a r) (hres : resMaxAct C ρ r < ⊤)
    {x : n → ℝ} (hx : x ∈ ρ.localBox) (hsat : C.Satisfies x) :
    propBound C ρ r ≤ x r := by
  classical
  have hxj : ∀ j, x j ∈ extendedScalarInterval (ρ.ℓ j) (ρ.u j) := fun j ↦
    mem_extendedScalarInterval_iff.mpr ((NodeState.mem_localBox_iff.mp hx) j)
  have hnb : ∀ j ∈ Finset.univ.erase r, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := by
    intro j _
    rcases nonempty_extendedScalarInterval_iff.mp ⟨x j, hxj j⟩ with ⟨hlu, hl, hu⟩
    exact termMaxAct_ne_bot (C.a j) hlu hl hu
  have hres_nb : resMaxAct C ρ r ≠ ⊥ := by rw [resMaxAct_def]; exact sum_ereal_ne_bot _ hnb
  have hsum_le : ((∑ j ∈ Finset.univ.erase r, C.a j * x j : ℝ) : EReal) ≤ resMaxAct C ρ r := by
    rw [ereal_coe_finset_sum, resMaxAct_def]
    convert Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase r) ↦
      coe_mul_le_termMaxAct (C.a j) (hxj j)
  lift (resMaxAct C ρ r) to ℝ using ⟨ne_of_lt hres, hres_nb⟩ with Rr hRr
  have hsum_leR : ∑ j ∈ Finset.univ.erase r, C.a j * x j ≤ Rr := by exact_mod_cast hsum_le
  have hsat' : C.rhs ≤ C.a ⬝ᵥ x := LinearConstraint.satisfies_iff.mp hsat
  have hdot : C.a ⬝ᵥ x = C.a r * x r + ∑ j ∈ Finset.univ.erase r, C.a j * x j := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hmul : C.rhs - Rr ≤ C.a r * x r := by linarith
  rw [propBound, ← hRr, EReal.toReal_coe, div_le_iff₀ ha]
  linarith

/-- Integer-rounded lower-bound validity (`preliminaries.tex:193-194`): if additionally
`x ∈ mixedIntPoints I` and `r ∈ I`, then `(⌈propBound C ρ r⌉ : ℝ) ≤ x r`. -/
theorem ceil_le_of_satisfies_of_pos {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hrI : r ∈ I) (ha : 0 < C.a r) (hres : resMaxAct C ρ r < ⊤)
    {x : n → ℝ} (hx : x ∈ ρ.localBox) (hxI : x ∈ mixedIntPoints I) (hsat : C.Satisfies x) :
    (⌈propBound C ρ r⌉ : ℝ) ≤ x r := by
  have hle := le_of_satisfies_of_pos ha hres hx hsat
  rcases mem_mixedIntPoints_iff.mp hxI r hrI with ⟨z, hz⟩
  rw [← hz] at hle ⊢
  exact_mod_cast Int.ceil_le.mpr hle

/-- Soundness of upper-bound propagation: if `C.a r < 0`, `resMaxAct C ρ r < ⊤`, `x ∈ ρ.localBox`,
and `C.Satisfies x`, then `x r ≤ propBound C ρ r`. -/
theorem ge_of_satisfies_of_neg {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (ha : C.a r < 0) (hres : resMaxAct C ρ r < ⊤)
    {x : n → ℝ} (hx : x ∈ ρ.localBox) (hsat : C.Satisfies x) :
    x r ≤ propBound C ρ r := by
  classical
  have hxj : ∀ j, x j ∈ extendedScalarInterval (ρ.ℓ j) (ρ.u j) := fun j ↦
    mem_extendedScalarInterval_iff.mpr ((NodeState.mem_localBox_iff.mp hx) j)
  have hnb : ∀ j ∈ Finset.univ.erase r, termMaxAct (C.a j) (ρ.ℓ j) (ρ.u j) ≠ ⊥ := by
    intro j _
    rcases nonempty_extendedScalarInterval_iff.mp ⟨x j, hxj j⟩ with ⟨hlu, hl, hu⟩
    exact termMaxAct_ne_bot (C.a j) hlu hl hu
  have hres_nb : resMaxAct C ρ r ≠ ⊥ := by rw [resMaxAct_def]; exact sum_ereal_ne_bot _ hnb
  have hsum_le : ((∑ j ∈ Finset.univ.erase r, C.a j * x j : ℝ) : EReal) ≤ resMaxAct C ρ r := by
    rw [ereal_coe_finset_sum, resMaxAct_def]
    convert Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase r) ↦
      coe_mul_le_termMaxAct (C.a j) (hxj j)
  lift (resMaxAct C ρ r) to ℝ using ⟨ne_of_lt hres, hres_nb⟩ with Rr hRr
  have hsum_leR : ∑ j ∈ Finset.univ.erase r, C.a j * x j ≤ Rr := by exact_mod_cast hsum_le
  have hsat' : C.rhs ≤ C.a ⬝ᵥ x := LinearConstraint.satisfies_iff.mp hsat
  have hdot : C.a ⬝ᵥ x = C.a r * x r + ∑ j ∈ Finset.univ.erase r, C.a j * x j := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hmul : C.rhs - Rr ≤ C.a r * x r := by linarith
  rw [propBound, ← hRr, EReal.toReal_coe, le_div_iff_of_neg ha]
  linarith

/-- Integer-rounded upper-bound validity: if additionally `x ∈ mixedIntPoints I` and `r ∈ I`, then
`x r ≤ (⌊propBound C ρ r⌋ : ℝ)`. -/
theorem floor_ge_of_satisfies_of_neg {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hrI : r ∈ I) (ha : C.a r < 0) (hres : resMaxAct C ρ r < ⊤)
    {x : n → ℝ} (hx : x ∈ ρ.localBox) (hxI : x ∈ mixedIntPoints I) (hsat : C.Satisfies x) :
    x r ≤ (⌊propBound C ρ r⌋ : ℝ) := by
  have hle := ge_of_satisfies_of_neg ha hres hx hsat
  rcases mem_mixedIntPoints_iff.mp hxI r hrI with ⟨z, hz⟩
  rw [← hz] at hle ⊢
  exact_mod_cast Int.le_floor.mpr hle

/-- Tightness predicate (`preliminaries.tex:196-205`): propagation of `r` by `C` in `ρ` is *tight*
if either `r ∉ I` (continuous variable) or `propBound C ρ r` is already an integer. -/
def IsTightProp {n : Type*} [Fintype n] (I : Set n) (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : Prop :=
  r ∉ I ∨ ∃ z : ℤ, (z : ℝ) = propBound C ρ r

@[simp]
lemma isTightProp_iff {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} :
    IsTightProp I C ρ r ↔ r ∉ I ∨ ∃ z : ℤ, (z : ℝ) = propBound C ρ r := by
  rfl

/-- Effective (possibly integer-rounded) lower bound deduced on `r` when `0 < C.a r`. -/
noncomputable def deducedLower {n : Type*} [Fintype n] (I : Set n) (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : ℝ :=
  @ite ℝ (r ∈ I) (Classical.propDecidable (r ∈ I)) (⌈propBound C ρ r⌉ : ℝ) (propBound C ρ r)

/-- Effective (possibly integer-rounded) upper bound deduced on `r` when `C.a r < 0`. -/
noncomputable def deducedUpper {n : Type*} [Fintype n] (I : Set n) (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : ℝ :=
  @ite ℝ (r ∈ I) (Classical.propDecidable (r ∈ I)) (⌊propBound C ρ r⌋ : ℝ) (propBound C ρ r)

@[simp]
lemma deducedLower_of_mem {n : Type*} [Fintype n] {I : Set n} (C : LinearConstraint n)
    (ρ : NodeState n) {r : n} (hr : r ∈ I) :
    deducedLower I C ρ r = (⌈propBound C ρ r⌉ : ℝ) := by
  simp [deducedLower, hr]

@[simp]
lemma deducedLower_of_notMem {n : Type*} [Fintype n] {I : Set n} (C : LinearConstraint n)
    (ρ : NodeState n) {r : n} (hr : r ∉ I) :
    deducedLower I C ρ r = propBound C ρ r := by
  simp [deducedLower, hr]

@[simp]
lemma deducedUpper_of_mem {n : Type*} [Fintype n] {I : Set n} (C : LinearConstraint n)
    (ρ : NodeState n) {r : n} (hr : r ∈ I) :
    deducedUpper I C ρ r = (⌊propBound C ρ r⌋ : ℝ) := by
  simp [deducedUpper, hr]

@[simp]
lemma deducedUpper_of_notMem {n : Type*} [Fintype n] {I : Set n} (C : LinearConstraint n)
    (ρ : NodeState n) {r : n} (hr : r ∉ I) :
    deducedUpper I C ρ r = propBound C ρ r := by
  simp [deducedUpper, hr]

/-- Under `IsTightProp I C ρ r`, integer rounding is redundant: `deducedLower` and `deducedUpper`
both equal `propBound C ρ r`. -/
theorem deducedLower_eq_propBound_of_tight {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρ : NodeState n} {r : n} (ht : IsTightProp I C ρ r) :
    deducedLower I C ρ r = propBound C ρ r := by
  rcases ht with hnotI | ⟨z, hz⟩
  · simp [hnotI]
  · by_cases hrI : r ∈ I
    · simp [hrI, ← hz]
    · simp [hrI]

/-- Under `IsTightProp I C ρ r`, `deducedUpper I C ρ r = propBound C ρ r`. -/
theorem deducedUpper_eq_propBound_of_tight {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρ : NodeState n} {r : n} (ht : IsTightProp I C ρ r) :
    deducedUpper I C ρ r = propBound C ρ r := by
  rcases ht with hnotI | ⟨z, hz⟩
  · simp [hnotI]
  · by_cases hrI : r ∈ I
    · simp [hrI, ← hz]
    · simp [hrI]

/-- State transition `ρPre → ρPost` in which feasible constraint `C` propagates variable `r`
(tightening `ρPre.ℓ r` to `deducedLower` when `0 < C.a r`, or `ρPre.u r` to `deducedUpper` when
`C.a r < 0`, while keeping all `j ≠ r` unchanged and `ρPost` nonempty). -/
def PropagatesStep {n : Type*} [Fintype n] (I : Set n) (C : LinearConstraint n)
    (ρPre ρPost : NodeState n) (r : n) : Prop :=
  IsExtendedBox ρPre.ℓ ρPre.u ∧
  IsExtendedBox ρPost.ℓ ρPost.u ∧
  IsFeasible C ρPre ∧
  resMaxAct C ρPre r < ⊤ ∧
  (∀ j ≠ r, ρPost.ℓ j = ρPre.ℓ j ∧ ρPost.u j = ρPre.u j) ∧
  ((0 < C.a r ∧ ρPre.ℓ r < (deducedLower I C ρPre r : EReal) ∧
      ρPost.ℓ r = (deducedLower I C ρPre r : EReal) ∧ ρPost.u r = ρPre.u r) ∨
   (C.a r < 0 ∧ (deducedUpper I C ρPre r : EReal) < ρPre.u r ∧
      ρPost.u r = (deducedUpper I C ρPre r : EReal) ∧ ρPost.ℓ r = ρPre.ℓ r))

@[simp]
lemma propagatesStep_iff {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} :
    PropagatesStep I C ρPre ρPost r ↔
      IsExtendedBox ρPre.ℓ ρPre.u ∧
      IsExtendedBox ρPost.ℓ ρPost.u ∧
      IsFeasible C ρPre ∧
      resMaxAct C ρPre r < ⊤ ∧
      (∀ j ≠ r, ρPost.ℓ j = ρPre.ℓ j ∧ ρPost.u j = ρPre.u j) ∧
      ((0 < C.a r ∧ ρPre.ℓ r < (deducedLower I C ρPre r : EReal) ∧
          ρPost.ℓ r = (deducedLower I C ρPre r : EReal) ∧ ρPost.u r = ρPre.u r) ∨
       (C.a r < 0 ∧ (deducedUpper I C ρPre r : EReal) < ρPre.u r ∧
          ρPost.u r = (deducedUpper I C ρPre r : EReal) ∧ ρPost.ℓ r = ρPre.ℓ r)) := by
  rfl

/-- Tight propagation step: `PropagatesStep I C ρPre ρPost r` together with `IsTightProp`. -/
def PropagatesTightlyStep {n : Type*} [Fintype n] (I : Set n) (C : LinearConstraint n)
    (ρPre ρPost : NodeState n) (r : n) : Prop :=
  PropagatesStep I C ρPre ρPost r ∧ IsTightProp I C ρPre r

@[simp]
lemma propagatesTightlyStep_iff {n : Type*} [Fintype n] {I : Set n} {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} :
    PropagatesTightlyStep I C ρPre ρPost r ↔
      PropagatesStep I C ρPre ρPost r ∧ IsTightProp I C ρPre r := by
  rfl

end Papers.arxiv_2410_15110
