module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Navid Talebanfard,
   "Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions",
   arXiv:2403.02275, https://arxiv.org/abs/2403.02275. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02275.LiveForced
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Regularization Phase Infrastructure: Minimally Forced Assignments & Claim 23

Provides the formula-assignment construction (`σ_i` loop, `new1.tex:496-529`) and consistency
theorem (**Claim 23**, `clm:consistent`, `new1.tex:514-516, 729-755`) used in the proof of the
Regularization Lemma (`arXiv:2403.02275`):

* `restrict_eq_restrict_filter_vars` and `isForced_restrict_of_all_forced` (multi-element
  Lemma 19 Part 2).
* `LinearSystem.IsMinForced`: minimally forced formulas (`new1.tex:498`), `isMinForced_valid_top`
  (via Lemma 20), and composition law `restrict_restrict_of_subset_minForced`.
* **Claim 23 (`clm:consistent`)**: `restrict_consistent_of_extends`.
* `buildSigma_exists`: terminating two-phase construction of `σ_i` from `σ_{i-1}`, `ρ_i`, and the
  level-`< i` subformulas of `Π` (also establishing **Claim 24**, `new1.tex:522-529`).
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib.Logic.PL Finset FormulaAssignment

section FilterAndPropagation

variable {L V : Type*}

/-- Filter the pairs of a `FormulaAssignment` by an arbitrary predicate `P`. -/
@[expose] def FormulaAssignment.filter [DecidableEq V] (σ : FormulaAssignment V)
    (P : MFormula V × Bool → Prop) [DecidablePred P] : FormulaAssignment V where
  pairs := σ.pairs.filter P
  functional := fun C a b ha hb =>
    σ.functional C a b (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1
  normal_dom := fun p hp => σ.normal_dom p (Finset.mem_filter.1 hp).1
  valid_top := fun p hp => σ.valid_top p (Finset.mem_filter.1 hp).1

/-- Only pairs `(E, β) ∈ σ.pairs` with `E.vars ⊆ W` affect `restrict σ C` whenever `C.vars ⊆ W`. -/
theorem restrict_eq_restrict_filter_vars [DecidableEq V] (σ : FormulaAssignment V)
    (W : Finset V) {C : MFormula V} (hCW : C.vars ⊆ W) :
    restrict σ C = restrict (σ.filter fun p => p.1.vars ⊆ W) C := by
  classical
  match C with
  | .const b => rw [restrict_const, restrict_const]
  | .var v =>
    have hvW : v ∈ W := hCW (by simp)
    have hiff : ∀ b, (MFormula.var v, b) ∈ (σ.filter fun p => p.1.vars ⊆ W).pairs ↔
        (MFormula.var v, b) ∈ σ.pairs := by
      intro b
      simp only [FormulaAssignment.filter, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ u hu; simp only [MFormula.vars_var, Finset.mem_singleton] at hu; exact hu ▸ hvW
    by_cases hex : ∃ b, (MFormula.var v, b) ∈ σ.pairs
    · obtain ⟨b, hb⟩ := hex
      rw [restrict_var_of_mem σ hb, restrict_var_of_mem _ ((hiff b).2 hb)]
    · push Not at hex
      rw [restrict_var_of_notMem σ hex, restrict_var_of_notMem _ (fun b h => hex b ((hiff b).1 h))]
  | .neg a =>
    rw [restrict_neg, restrict_neg]
    exact congrArg MFormula.mkNeg
      (restrict_eq_restrict_filter_vars σ W (by simpa using hCW))
  | .disj cs =>
    rw [restrict_disj_eq, restrict_disj_eq]
    have himg : cs.toFinset.image (restrict σ) =
        cs.toFinset.image (restrict (σ.filter fun p => p.1.vars ⊆ W)) := by
      refine Finset.image_congr fun c hc => ?_
      have hcW : c.vars ⊆ W := fun v hv =>
        hCW (MFormula.mem_vars_disj.2 ⟨c, List.mem_toFinset.1 hc, hv⟩)
      exact restrict_eq_restrict_filter_vars σ W hcW
    rw [himg]
    have hc'W : (MFormula.mkOr (cs.toFinset.image
        (restrict (σ.filter fun p => p.1.vars ⊆ W)))).vars ⊆ W := by
      refine (MFormula.vars_mkOr_subset _).trans ?_
      intro v hv
      obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
      exact hCW (MFormula.mem_vars_disj.2
        ⟨c, List.mem_toFinset.1 hc, vars_restrict_subset _ c hvs⟩)
    generalize MFormula.mkOr (cs.toFinset.image (restrict (σ.filter fun p => p.1.vars ⊆ W))) = c'
      at hc'W ⊢
    cases c' with
    | const _ | var _ | neg _ => rfl
    | disj us =>
      dsimp only [applyWeakening]
      have hiff : (∃ ds, (MFormula.disj ds, true) ∈ σ.pairs ∧ ds.toFinset ⊆ us.toFinset) ↔
          (∃ ds, (MFormula.disj ds, true) ∈ (σ.filter fun p => p.1.vars ⊆ W).pairs ∧
            ds.toFinset ⊆ us.toFinset) := by
        constructor
        · rintro ⟨ds, hds, hsub⟩
          refine ⟨ds, Finset.mem_filter.2 ⟨hds, ?_⟩, hsub⟩
          intro v hv
          obtain ⟨d, hd, hvd⟩ := MFormula.mem_vars_disj.1 hv
          exact hc'W (MFormula.mem_vars_disj.2
            ⟨d, List.mem_toFinset.1 (hsub (List.mem_toFinset.2 hd)), hvd⟩)
        · rintro ⟨ds, hds, hsub⟩
          exact ⟨ds, (Finset.mem_filter.1 hds).1, hsub⟩
      by_cases h : ∃ ds, (MFormula.disj ds, true) ∈ σ.pairs ∧ ds.toFinset ⊆ us.toFinset
      · simp only [h, hiff.1 h, ↓reduceIte]
      · simp only [h, (mt hiff.2) h, ↓reduceIte]
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem (List.mem_toFinset.1 hc)
    simp_wf; omega

/-- Unrestricted multi-element version of **Lemma 19, Part 2**: if `C` is forced to `α` w.r.t.
an `(r, Δ, c)`-weakly expanding linear system `S` (`#C.vars ≤ c * r / 2`) and every `(D, β) ∈ σ`
is forced to `β` w.r.t. `S`, then `restrict σ C` is forced to `α` w.r.t. `S`. -/
theorem isForced_restrict_of_all_forced [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {C : MFormula V} (hCw : (#C.vars : ℝ) ≤ c * r / 2) {α : Bool}
    (hforced : S.IsForced r C α)
    {σ : FormulaAssignment V} (hσ : ∀ p ∈ σ.pairs, S.IsForced r p.1 p.2) :
    S.IsForced r (restrict σ C) α := by
  classical
  rw [restrict_eq_restrict_filter_vars σ C.vars Subset.rfl]
  exact isForced_restrict_formulaAssignment hS hc hr hCw hforced fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, hσ p (Finset.mem_filter.1 hp).1⟩

/-- Every child of a normal `disj cs` restricted by `σ` that yields `disj us` comes from some
`c ∈ cs`. -/
theorem mem_disj_restrict_exists_child [DecidableEq V] (σ : FormulaAssignment V)
    {cs us : List (MFormula V)} (hC : (MFormula.disj cs).IsNormal)
    (heq : restrict σ (.disj cs) = .disj us) {u : MFormula V} (hu : u ∈ us) :
    ∃ c ∈ cs, restrict σ c = u := by
  rw [restrict_disj_eq] at heq
  have hsub := biUnion_disjuncts_image_restrict_subset σ fun c hc => (hC.disj_mem hc).2
  set S := cs.toFinset.image (restrict σ)
  have hSnorm : ∀ s ∈ S, s.IsNormal := by
    intro s hs; obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict σ c
  cases hc' : MFormula.mkOr S with
  | const _ | var _ | neg _ => rw [hc'] at heq; dsimp only [applyWeakening] at heq; simp at heq
  | disj vs =>
    rw [hc'] at heq
    dsimp only [applyWeakening] at heq
    by_cases hwk : ∃ ds, (MFormula.disj ds, true) ∈ σ.pairs ∧ ds.toFinset ⊆ vs.toFinset
    · simp only [hwk, ↓reduceIte] at heq; simp at heq
    · simp only [hwk, ↓reduceIte] at heq
      have hvsu : vs = us := MFormula.disj.inj heq
      subst hvsu
      have hnt : MFormula.const true ∉ S.biUnion MFormula.disjuncts := by
        intro ht
        have h1 : MFormula.mkOr S = .const true := by
          exact MFormula.mkOr_eq_const_true ht
        rw [hc'] at h1; simp at h1
      have hdisj := MFormula.disjuncts_mkOr_of_not_mem hSnorm hnt
      rw [hc', MFormula.disjuncts_disj] at hdisj
      have huS : u ∈ S := hsub (hdisj ▸ List.mem_toFinset.2 hu)
      obtain ⟨c, hc, hcu⟩ := Finset.mem_image.1 huS
      exact ⟨c, List.mem_toFinset.1 hc, hcu⟩

end FilterAndPropagation

/-! ### Minimally forced formulas and composition of minimally forced assignments -/

section MinForced

variable {L V : Type*}

/-- Every subformula of a non-constant normal formula is normal and non-constant. -/
theorem isNormal_and_not_const_of_mem_subformulas [DecidableEq V] {X Y : MFormula V}
    (hX : X.IsNormal) (hnc : X.isConst = false) (hY : Y ∈ X.subformulas) :
    Y.IsNormal ∧ Y.isConst = false := by
  match X with
  | .const _ => simp at hnc
  | .var v =>
    simp only [MFormula.subformulas_var, Finset.mem_singleton] at hY
    subst hY; exact ⟨hX, rfl⟩
  | .neg a =>
    rw [MFormula.subformulas_neg] at hY
    rcases Finset.mem_insert.1 hY with rfl | hYa
    · exact ⟨hX, rfl⟩
    · exact isNormal_and_not_const_of_mem_subformulas hX.neg_left hX.neg_not_const hYa
  | .disj cs =>
    rcases MFormula.mem_subformulas_disj.1 hY with rfl | ⟨c, hc, hYc⟩
    · exact ⟨hX, rfl⟩
    · have hcn := (hX.disj_mem hc).1
      have hcat := (hX.disj_mem hc).2
      have hcnc : c.isConst = false := by
        cases c <;> simp at hcat ⊢
      exact isNormal_and_not_const_of_mem_subformulas hcn hcnc hYc
termination_by sizeOf X
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf; omega

/-- Every subformula `Y ∈ X.subformulas` has `Y.size ≤ X.size`, and strictly `<` if `Y ≠ X`. -/
theorem size_le_and_lt_of_mem_subformulas [DecidableEq V] {X Y : MFormula V}
    (hY : Y ∈ X.subformulas) : Y.size ≤ X.size ∧ (Y ≠ X → Y.size < X.size) := by
  match X with
  | .const _ =>
    simp only [MFormula.subformulas_const, Finset.mem_singleton] at hY
    subst hY; exact ⟨le_rfl, fun h => absurd rfl h⟩
  | .var _ =>
    simp only [MFormula.subformulas_var, Finset.mem_singleton] at hY
    subst hY; exact ⟨le_rfl, fun h => absurd rfl h⟩
  | .neg a =>
    rw [MFormula.subformulas_neg] at hY
    rcases Finset.mem_insert.1 hY with rfl | hYa
    · exact ⟨le_rfl, fun h => absurd rfl h⟩
    · have hle := (size_le_and_lt_of_mem_subformulas hYa).1
      have hsz : (MFormula.neg a).size = 1 + a.size := by simp
      exact ⟨by omega, fun _ => by omega⟩
  | .disj cs =>
    rcases MFormula.mem_subformulas_disj.1 hY with rfl | ⟨c, hc, hYc⟩
    · exact ⟨le_rfl, fun h => absurd rfl h⟩
    · have hle := (size_le_and_lt_of_mem_subformulas hYc).1
      have hcs_le : c.size ≤ (cs.map MFormula.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hc)
      have hsz : (MFormula.disj cs).size = 1 + (cs.map MFormula.size).sum := by simp
      exact ⟨by omega, fun _ => by omega⟩
termination_by sizeOf X
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc
    simp_wf; omega

/-- A non-constant normal formula `D` is **minimally forced to `α` w.r.t. `S`** (`new1.tex:498`)
if `D` is forced to `α` w.r.t. `S` and no proper subformula of `D` is forced to either value. -/
@[expose] def LinearSystem.IsMinForced [Finite L] [Fintype V] [DecidableEq V]
    (S : LinearSystem L V) (r : ℝ) (D : MFormula V) (α : Bool) : Prop :=
  D.IsNormal ∧ D.isConst = false ∧ S.IsForced r D α ∧
    ∀ E ∈ D.subformulas, E ≠ D → ∀ β : Bool, ¬ S.IsForced r E β

/-- Every non-constant forced normal formula contains a minimally forced subformula. -/
theorem exists_minForced_subformula [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r : ℝ} :
    ∀ (k : ℕ) {C : MFormula V} {α : Bool},
      C.size = k → C.IsNormal → C.isConst = false → S.IsForced r C α →
      ∃ D ∈ C.subformulas, ∃ β : Bool, S.IsMinForced r D β := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C α hCk hC hnc hforced
    by_cases hmin : ∀ E ∈ C.subformulas, E ≠ C → ∀ β : Bool, ¬ S.IsForced r E β
    · exact ⟨C, C.self_mem_subformulas, α, hC, hnc, hforced, hmin⟩
    · push Not at hmin
      obtain ⟨E, hEC, hEne, β, hEforced⟩ := hmin
      have ⟨hEnorm, hEnc⟩ := isNormal_and_not_const_of_mem_subformulas hC hnc hEC
      have hElt : E.size < k := hCk ▸ (size_le_and_lt_of_mem_subformulas hEC).2 hEne
      obtain ⟨D, hDE, γ, hDmin⟩ := ih E.size hElt rfl hEnorm hEnc hEforced
      exact ⟨D, MFormula.subformulas_trans hDE hEC, γ, hDmin⟩

/-- By Lemma 20, every minimally forced formula satisfies `FormulaAssignment.valid_top`
(`new1.tex:510`): it is either a variable or a disjunction forced to `true`. -/
theorem isMinForced_valid_top [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {D : MFormula V} {α : Bool} (hDw : (#D.vars : ℝ) ≤ c * r / 2)
    (hmin : S.IsMinForced r D α) :
    (∃ v, D = .var v) ∨ (∃ cs, D = .disj cs ∧ α = true) := by
  rcases hmin with ⟨hDn, hDnc, hDf, hprop⟩
  cases D with
  | const _ => simp at hDnc
  | var v => exact Or.inl ⟨v, rfl⟩
  | neg a =>
    exfalso
    have ha_mem : a ∈ (MFormula.neg a).subformulas := by
      rw [MFormula.subformulas_neg]; exact Finset.mem_insert_of_mem a.self_mem_subformulas
    have ha_ne : a ≠ MFormula.neg a := by
      intro heq
      have hsz := congrArg MFormula.size heq
      simp at hsz
    exact hprop a ha_mem ha_ne (!α) ((isForced_neg_iff S r a α).1 hDf)
  | disj cs =>
    right
    refine ⟨cs, rfl, ?_⟩
    cases α with
    | true => rfl
    | false =>
      exfalso
      have hlen := hDn.disj_len
      cases cs with
      | nil => simp at hlen
      | cons d rest =>
        have hd_mem : d ∈ (MFormula.disj (d :: rest)).subformulas :=
          MFormula.mem_subformulas_disj.2 (Or.inr ⟨d, List.mem_cons_self, d.self_mem_subformulas⟩)
        have hd_ne : d ≠ MFormula.disj (d :: rest) := by
          intro heq
          have hsz := congrArg MFormula.size heq
          simp [List.map_cons, List.sum_cons] at hsz; omega
        exact hprop d hd_mem hd_ne false
          (isForced_false_of_mem_disj hS hc hr hDw hDf List.mem_cons_self)

/-- Insert a minimally forced pair `(D, α)` into a formula assignment `μ` whose existing pairs are
forced w.r.t. `S`. -/
noncomputable def insertMinForced [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    (μ : FormulaAssignment V)
    (hμ : ∀ p ∈ μ.pairs, (#p.1.vars : ℝ) ≤ c * r / 2 ∧ S.IsForced r p.1 p.2)
    {D : MFormula V} {α : Bool} (hDw : (#D.vars : ℝ) ≤ c * r / 2)
    (hmin : S.IsMinForced r D α) : FormulaAssignment V where
  pairs := insert (D, α) μ.pairs
  functional := by
    intro C a b ha hb
    have hfa : (#C.vars : ℝ) ≤ c * r / 2 ∧ S.IsForced r C a := by
      rcases Finset.mem_insert.1 ha with h1 | h2
      · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; exact ⟨hDw, hmin.2.2.1⟩
      · exact hμ (C, a) h2
    have hfb : (#C.vars : ℝ) ≤ c * r / 2 ∧ S.IsForced r C b := by
      rcases Finset.mem_insert.1 hb with h1 | h2
      · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; exact ⟨hDw, hmin.2.2.1⟩
      · exact hμ (C, b) h2
    cases a <;> cases b
    · rfl
    · exact absurd ⟨hfa.2, hfb.2⟩ (not_isForced_both hS hc hr hfa.1)
    · exact absurd ⟨hfb.2, hfa.2⟩ (not_isForced_both hS hc hr hfa.1)
    · rfl
  normal_dom := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · exact hmin.1
    · exact μ.normal_dom p hp'
  valid_top := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · exact isMinForced_valid_top hS hc hr hDw hmin
    · exact μ.valid_top p hp'

/-- If a normal formula `X` (`#X.vars ≤ c * r / 2`) has NO forced subformula w.r.t. `S`, then
restricting `X` by ANY formula assignment `μ` whose pairs are forced w.r.t. `S` leaves `X`
unchanged! -/
theorem restrict_eq_self_of_no_forced_subformula [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {μ : FormulaAssignment V} (hμ : ∀ p ∈ μ.pairs, S.IsForced r p.1 p.2)
    {X : MFormula V} (hXn : X.IsNormal) (hXw : (#X.vars : ℝ) ≤ c * r / 2)
    (hnof : ∀ Y ∈ X.subformulas, ∀ β : Bool, ¬ S.IsForced r Y β) :
    restrict μ X = X := by
  match X with
  | .const b =>
    exfalso; exact hnof (.const b)
      (MFormula.self_mem_subformulas _) b (fun _ _ => by simp)
  | .var v =>
    apply restrict_var_of_notMem
    intro b hb
    exact hnof (.var v) (MFormula.self_mem_subformulas _) b (hμ (.var v, b) hb)
  | .neg a =>
    have ha_nof : ∀ Y ∈ a.subformulas, ∀ β : Bool, ¬ S.IsForced r Y β := fun Y hY =>
      hnof Y (by rw [MFormula.subformulas_neg]; exact Finset.mem_insert_of_mem hY)
    have ha_eq : restrict μ a = a :=
      restrict_eq_self_of_no_forced_subformula hS hc hr hμ hXn.neg_left
        (by simpa using hXw) ha_nof
    rw [restrict_neg, ha_eq]
    have hnc := hXn.neg_not_const
    cases a <;> simp at hnc ⊢
  | .disj cs =>
    have hall : ∀ c' ∈ cs, restrict μ c' = c' := by
      intro c' hc'
      have hc'_sub : c'.vars ⊆ (MFormula.disj cs).vars := fun v hv =>
        MFormula.mem_vars_disj.2 ⟨c', hc', hv⟩
      have hc'_w : (#c'.vars : ℝ) ≤ c * r / 2 :=
        (Nat.cast_le.2 (Finset.card_le_card hc'_sub)).trans hXw
      have hc'_nof : ∀ Y ∈ c'.subformulas, ∀ β : Bool, ¬ S.IsForced r Y β := fun Y hY =>
        hnof Y (MFormula.mem_subformulas_disj.2 (Or.inr ⟨c', hc', hY⟩))
      exact restrict_eq_self_of_no_forced_subformula hS hc hr hμ (hXn.disj_mem hc').1 hc'_w hc'_nof
    have himg : cs.toFinset.image (restrict μ) = cs.toFinset := by
      ext x; simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨c', hc', rfl⟩; rwa [hall c' hc']
      · intro hx; exact ⟨x, hx, hall x hx⟩
    have hbi : cs.toFinset.biUnion MFormula.disjuncts =
        ({MFormula.disj cs} : Finset _).biUnion MFormula.disjuncts := by
      ext u
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_singleton, exists_eq_left,
        MFormula.disjuncts_disj]
      constructor
      · rintro ⟨c', hc', huc⟩
        have hat := (hXn.disj_mem hc').2
        cases c' with
        | const _ | disj _ => simp at hat
        | var _ | neg _ => exact Finset.mem_singleton.1 huc ▸ hc'
      · intro hu
        refine ⟨u, hu, ?_⟩
        have hat := (hXn.disj_mem hu).2
        cases u <;> simp at hat ⊢
    have hmk : MFormula.mkOr (cs.toFinset.image (restrict μ)) = .disj cs := by
      rw [himg, MFormula.mkOr_eq_of_biUnion_eq hbi, MFormula.mkOr_singleton hXn]
    rw [restrict_disj_eq, hmk]
    dsimp only [applyWeakening]
    have hnowk : ¬ ∃ ds, (MFormula.disj ds, true) ∈ μ.pairs ∧ ds.toFinset ⊆ cs.toFinset := by
      rintro ⟨ds, hds_mem, hds_sub⟩
      apply hnof (.disj cs) (MFormula.self_mem_subformulas _) true
      intro x hxCl
      have hds_vars : (MFormula.disj ds).vars ⊆ (MFormula.disj cs).vars := by
        intro v hv
        obtain ⟨d, hd, hvd⟩ := MFormula.mem_vars_disj.1 hv
        exact MFormula.mem_vars_disj.2 ⟨d, List.mem_toFinset.1 (hds_sub (List.mem_toFinset.2 hd)),
          hvd⟩
      have hcl_sub := hS.closure_mono hc hr hXw hds_vars
      have hds_ev : (MFormula.disj ds).eval x = true :=
        hμ (.disj ds, true) hds_mem x fun i hi => hxCl i (hcl_sub hi)
      simp only [MFormula.eval_disj, List.any_eq_true] at hds_ev ⊢
      obtain ⟨d, hd, hdev⟩ := hds_ev
      exact ⟨d, List.mem_toFinset.1 (hds_sub (List.mem_toFinset.2 hd)), hdev⟩
    simp only [hnowk, ↓reduceIte]
termination_by sizeOf X
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc'
    simp_wf; omega

/-- **Composition law for minimally forced formula assignments**: if `μ₁.pairs ⊆ μ₂.pairs`, every
pair in `μ₁` is minimally forced (width `≤ c * r / 2`), and every pair in `μ₂` is forced w.r.t.
`S`, then `(C|_{μ₁})|_{μ₂} = C|_{μ₂}` for EVERY normal formula `C`! -/
theorem restrict_restrict_of_subset_minForced [Finite L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {μ₁ μ₂ : FormulaAssignment V} (hsub : μ₁.pairs ⊆ μ₂.pairs)
    (hμ₁ : ∀ p ∈ μ₁.pairs, (#p.1.vars : ℝ) ≤ c * r / 2 ∧ S.IsMinForced r p.1 p.2)
    (hμ₂ : ∀ p ∈ μ₂.pairs, S.IsForced r p.1 p.2)
    {C : MFormula V} (hC : C.IsNormal) :
    restrict μ₂ (restrict μ₁ C) = restrict μ₂ C := by
  match C with
  | .const b => rw [restrict_const, restrict_const]
  | .var v =>
    by_cases hex : ∃ b, (MFormula.var v, b) ∈ μ₁.pairs
    · obtain ⟨b, hb⟩ := hex
      rw [restrict_var_of_mem μ₁ hb, restrict_const, restrict_var_of_mem μ₂ (hsub hb)]
    · push Not at hex
      rw [restrict_var_of_notMem μ₁ hex]
  | .neg a =>
    rw [restrict_neg, restrict_neg, restrict_mkNeg]
    exact congrArg MFormula.mkNeg
      (restrict_restrict_of_subset_minForced hS hc hr hsub hμ₁ hμ₂ hC.neg_left)
  | .disj cs =>
    have hIH : ∀ c' ∈ cs, restrict μ₂ (restrict μ₁ c') = restrict μ₂ c' := fun c' hc' =>
      restrict_restrict_of_subset_minForced hS hc hr hsub hμ₁ hμ₂ (hC.disj_mem hc').1
    set S₁ := cs.toFinset.image (restrict μ₁)
    set S₂ := cs.toFinset.image (restrict μ₂)
    have hS₁norm : ∀ s ∈ S₁, s.IsNormal := by
      intro s hs; obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict μ₁ c'
    have hS₂norm : ∀ s ∈ S₂, s.IsNormal := by
      intro s hs; obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict μ₂ c'
    have himg : S₁.image (restrict μ₂) = S₂ := by
      ext x; simp only [S₁, S₂, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨c', hc', rfl⟩, rfl⟩; exact ⟨c', hc', (hIH c' hc').symm⟩
      · rintro ⟨c', hc', rfl⟩; exact ⟨restrict μ₁ c', ⟨c', hc', rfl⟩, hIH c' hc'⟩
    have hmk_eq : restrict μ₂ (MFormula.mkOr S₁) = restrict μ₂ (MFormula.mkOr S₂) := by
      rw [restrict_mkOr μ₂ hS₁norm, himg]
    have hRHS_eq : restrict μ₂ (.disj cs) = restrict μ₂ (MFormula.mkOr S₂) := by
      rw [restrict_disj_eq]
      have hfix : ∀ u ∈ (MFormula.mkOr S₂).disjuncts, u ≠ .const true → restrict μ₂ u = u := by
        intro u hu hne
        by_cases ht : MFormula.const true ∈ S₂.biUnion MFormula.disjuncts
        · have h1 : MFormula.mkOr S₂ = .const true := by
            exact MFormula.mkOr_eq_const_true ht
          rw [h1, MFormula.disjuncts_const_true, Finset.mem_singleton] at hu; exact absurd hu hne
        · rw [MFormula.disjuncts_mkOr_of_not_mem hS₂norm ht] at hu
          obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
          obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hs
          exact restrict_disjunct_fixed μ₂ hus hne
      cases hE : MFormula.mkOr S₂ with
      | const b => dsimp only [applyWeakening]; rw [restrict_const]
      | var v =>
        dsimp only [applyWeakening]
        exact (hfix _ (by rw [hE]; simp) (by simp)).symm
      | neg a =>
        dsimp only [applyWeakening]
        exact (hfix _ (by rw [hE]; simp) (by simp)).symm
      | disj us =>
        have hEn : (MFormula.disj us).IsNormal := hE ▸ MFormula.isNormal_mkOr hS₂norm
        have hfix' : ∀ u ∈ (MFormula.disj us).disjuncts, u ≠ .const true → restrict μ₂ u = u :=
          hE ▸ hfix
        have himg_us : us.toFinset.image (restrict μ₂) = us.toFinset := by
          ext u; simp only [Finset.mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have hne : a ≠ .const true := fun h => by
              have := (hEn.disj_mem (List.mem_toFinset.1 ha)).2
              simp [h] at this
            rwa [hfix' a (by simpa using ha) hne]
          · intro hu
            have hne : u ≠ .const true := fun h => by
              have := (hEn.disj_mem (List.mem_toFinset.1 hu)).2
              simp [h] at this
            exact ⟨u, hu, hfix' u (by simpa using hu) hne⟩
        have hbi_us : us.toFinset.biUnion MFormula.disjuncts =
            ({MFormula.disj us} : Finset _).biUnion MFormula.disjuncts := by
          ext u
          simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_singleton, exists_eq_left,
            MFormula.disjuncts_disj]
          constructor
          · rintro ⟨a, ha, hua⟩
            have hat := (hEn.disj_mem ha).2
            cases a with
            | const _ | disj _ => simp at hat
            | var _ | neg _ => exact Finset.mem_singleton.1 hua ▸ ha
          · intro hu
            refine ⟨u, hu, ?_⟩
            have hat := (hEn.disj_mem hu).2
            cases u <;> simp at hat ⊢
        have hmk_us : MFormula.mkOr (us.toFinset.image (restrict μ₂)) = .disj us := by
          rw [himg_us, MFormula.mkOr_eq_of_biUnion_eq hbi_us, MFormula.mkOr_singleton hEn]
        conv_rhs => rw [restrict_disj_eq, hmk_us]
    rw [hRHS_eq, ← hmk_eq, restrict_disj_eq]
    cases hE₁ : MFormula.mkOr S₁ with
    | const _ | var _ | neg _ => rfl
    | disj us =>
      dsimp only [applyWeakening]
      split_ifs with hwk
      · obtain ⟨ds, hds_mem, hds_sub⟩ := hwk
        rw [restrict_const]
        -- Show `restrict μ₂ (disj us) = const true` using `(disj ds, true) ∈ μ₂.pairs` and the fact
        -- that every `d ∈ ds` is fixed by `μ₂` (being a proper subformula of minimally forced `disj
        -- ds`)!
        have ⟨hds_w, hds_min⟩ := hμ₁ (.disj ds, true) hds_mem
        have hds_fix : ∀ d ∈ ds, restrict μ₂ d = d := by
          intro d hd
          have hd_sub : d.vars ⊆ (MFormula.disj ds).vars := fun v hv =>
            MFormula.mem_vars_disj.2 ⟨d, hd, hv⟩
          have hd_w : (#d.vars : ℝ) ≤ c * r / 2 :=
            (Nat.cast_le.2 (Finset.card_le_card hd_sub)).trans hds_w
          have hd_nof : ∀ Y ∈ d.subformulas, ∀ β : Bool, ¬ S.IsForced r Y β := by
            intro Y hY
            have hY_in : Y ∈ (MFormula.disj ds).subformulas :=
              MFormula.mem_subformulas_disj.2 (Or.inr ⟨d, hd, hY⟩)
            have hY_ne : Y ≠ MFormula.disj ds := by
              intro heq
              have hsz1 := (size_le_and_lt_of_mem_subformulas hY).1
              have hsz2 : d.size ≤ (ds.map MFormula.size).sum :=
                List.le_sum_of_mem (List.mem_map_of_mem hd)
              have hsz3 : (MFormula.disj ds).size = 1 + (ds.map MFormula.size).sum := by
                simp
              rw [heq] at hsz1; omega
            exact hds_min.2.2.2 Y hY_in hY_ne
          exact restrict_eq_self_of_no_forced_subformula hS hc hr hμ₂
            (hds_min.1.disj_mem hd).1 hd_w hd_nof
        have hds_res : restrict μ₂ (.disj ds) = .const true := by
          have himg_ds : ds.toFinset.image (restrict μ₂) = ds.toFinset := by
            ext x; simp only [Finset.mem_image, List.mem_toFinset]
            constructor
            · rintro ⟨d, hd, rfl⟩; rwa [hds_fix d hd]
            · intro hx; exact ⟨x, hx, hds_fix x hx⟩
          have hbi_ds : ds.toFinset.biUnion MFormula.disjuncts =
              ({MFormula.disj ds} : Finset _).biUnion MFormula.disjuncts := by
            ext u
            simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_singleton, exists_eq_left,
              MFormula.disjuncts_disj]
            constructor
            · rintro ⟨d, hd, hud⟩
              have hat := (hds_min.1.disj_mem hd).2
              cases d with
              | const _ | disj _ => simp at hat
              | var _ | neg _ => exact Finset.mem_singleton.1 hud ▸ hd
            · intro hu
              refine ⟨u, hu, ?_⟩
              have hat := (hds_min.1.disj_mem hu).2
              cases u <;> simp at hat ⊢
          have hmk_ds : MFormula.mkOr (ds.toFinset.image (restrict μ₂)) = .disj ds := by
            rw [himg_ds, MFormula.mkOr_eq_of_biUnion_eq hbi_ds, MFormula.mkOr_singleton hds_min.1]
          rw [restrict_disj_eq, hmk_ds]; dsimp only [applyWeakening]
          have hcond : ∃ ds', (MFormula.disj ds', true) ∈ μ₂.pairs ∧ ds'.toFinset ⊆ ds.toFinset :=
            ⟨ds, hsub hds_mem, Subset.rfl⟩
          simp only [hcond, ↓reduceIte]
        have hE₁norm : (MFormula.disj us).IsNormal := hE₁ ▸ MFormula.isNormal_mkOr hS₁norm
        have hmk2_eq : MFormula.mkOr2 (.disj ds) (.disj us) = .disj us := by
          have hbi : ({MFormula.disj ds, MFormula.disj us} : Finset _).biUnion MFormula.disjuncts =
              ({MFormula.disj us} : Finset _).biUnion MFormula.disjuncts := by
            simp only [Finset.biUnion_insert, Finset.singleton_biUnion, MFormula.disjuncts_disj,
              Finset.union_eq_right]
            exact hds_sub
          rw [MFormula.mkOr2_eq_mkOr, MFormula.mkOr_eq_of_biUnion_eq hbi,
            MFormula.mkOr_singleton hE₁norm]
        symm
        rw [← hmk2_eq, restrict_mkOr2 μ₂ hds_min.1 hE₁norm, hds_res,
          MFormula.mkOr2_const_true_left, restrict_const]
      · rfl
termination_by sizeOf C
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc'
    simp_wf; omega

/-! ### Claim 23 (`clm:consistent`, `new1.tex:514-516, 729-755`) -/

/-- **Claim 23 (`clm:consistent`)**: If `ρ₂` extends `ρ₁` and `σ₂` is consistent with `σ₁` on
`ρ₂` (i.e., `∀ (E, β) ∈ σ₁, E|_{ρ₂}|_{σ₂} = const β`), then for EVERY normal formula `D`,
`D|_{ρ₁}|_{σ₁}|_{ρ₂}|_{σ₂} = D|_{ρ₂}|_{σ₂}`! -/
theorem restrict_consistent_of_extends [DecidableEq V]
    {ρ₁ ρ₂ : VarAssign V} (hext : ρ₂.Extends ρ₁)
    {σ₁ σ₂ : FormulaAssignment V}
    (hcons : ∀ p ∈ σ₁.pairs, restrict σ₂ (ρ₂.restrictFormula p.1) = .const p.2)
    {D : MFormula V} (hD : D.IsNormal) :
    restrict σ₂ (ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula D))) =
      restrict σ₂ (ρ₂.restrictFormula D) := by
  have hnodisj : ∀ ds, (MFormula.disj ds, true) ∉ ρ₂.toFormulaAssignment.pairs := by
    intro ds hmem
    obtain ⟨⟨v, b⟩, -, heq⟩ := Finset.mem_image.1 hmem; simp at heq
  have hvar_mkOr : ∀ S : Finset (MFormula V), (∀ s ∈ S, s.IsNormal) →
      ρ₂.restrictFormula (MFormula.mkOr S) = MFormula.mkOr (S.image ρ₂.restrictFormula) := by
    intro S hSn
    rw [VarAssign.restrictFormula_eq, restrict_mkOr ρ₂.toFormulaAssignment hSn]
    have hS'n : ∀ s ∈ S.image ρ₂.restrictFormula, s.IsNormal := by
      intro s hs; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict _ a
    have hfix : ∀ u ∈ (MFormula.mkOr (S.image ρ₂.restrictFormula)).disjuncts,
        u ≠ .const true → restrict ρ₂.toFormulaAssignment u = u := by
      intro u hu hne
      by_cases ht : MFormula.const true ∈ (S.image ρ₂.restrictFormula).biUnion MFormula.disjuncts
      · have h1 : MFormula.mkOr (S.image ρ₂.restrictFormula) = .const true := by
          exact MFormula.mkOr_eq_const_true ht
        rw [h1, MFormula.disjuncts_const_true, Finset.mem_singleton] at hu; exact absurd hu hne
      · rw [MFormula.disjuncts_mkOr_of_not_mem hS'n ht] at hu
        obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
        exact restrict_disjunct_fixed _ hus hne
    rcases restrict_eq_self_or_weakening_of_disjuncts_fixed ρ₂.toFormulaAssignment
        (MFormula.isNormal_mkOr hS'n) hfix with heq | ⟨-, ds, -, hds, -⟩
    · exact heq
    · exact absurd hds (hnodisj ds)
  match D with
  | .const b => simp [VarAssign.restrictFormula_eq, restrict_const]
  | .var v =>
    by_cases h1 : v ∈ ρ₁.dom
    · have h2 : v ∈ ρ₂.dom := hext.1 h1
      have hm1 : (MFormula.var v, ρ₁.val v) ∈ ρ₁.toFormulaAssignment.pairs :=
        Finset.mem_image.2 ⟨(v, ρ₁.val v), Finset.mem_image.2 ⟨v, h1, rfl⟩, rfl⟩
      have hm2 : (MFormula.var v, ρ₂.val v) ∈ ρ₂.toFormulaAssignment.pairs :=
        Finset.mem_image.2 ⟨(v, ρ₂.val v), Finset.mem_image.2 ⟨v, h2, rfl⟩, rfl⟩
      simp only [VarAssign.restrictFormula_eq, restrict_var_of_mem _ hm1, restrict_var_of_mem _ hm2,
        restrict_const, hext.2 v h1]
    · have hnot1 : ∀ b, (MFormula.var v, b) ∉ ρ₁.toFormulaAssignment.pairs := by
        intro b hm
        obtain ⟨⟨u, b'⟩, hub, heq⟩ := Finset.mem_image.1 hm
        obtain ⟨w, hw, heq'⟩ := Finset.mem_image.1 hub
        simp only [Prod.mk.injEq, MFormula.var.injEq] at heq heq'
        exact h1 (heq'.1.trans heq.1 ▸ hw)
      rw [show ρ₁.restrictFormula (.var v) = .var v from restrict_var_of_notMem _ hnot1]
      by_cases hex : ∃ b, (MFormula.var v, b) ∈ σ₁.pairs
      · obtain ⟨b, hb⟩ := hex
        rw [restrict_var_of_mem σ₁ hb, VarAssign.restrictFormula_eq, restrict_const, restrict_const]
        exact (hcons (.var v, b) hb).symm
      · push Not at hex
        rw [restrict_var_of_notMem σ₁ hex]
  | .neg a =>
    simp only [VarAssign.restrictFormula_eq, restrict_neg, restrict_mkNeg]
    exact congrArg MFormula.mkNeg
      (restrict_consistent_of_extends hext hcons hD.neg_left)
  | .disj cs =>
    have hIH : ∀ c' ∈ cs,
        restrict σ₂ (ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula c'))) =
          restrict σ₂ (ρ₂.restrictFormula c') := fun c' hc' =>
      restrict_consistent_of_extends hext hcons (hD.disj_mem hc').1
    -- Express `ρ₁.restrictFormula (.disj cs)` and `ρ₂.restrictFormula (.disj cs)` cleanly.
    have hdisj_ρ : ∀ (ρ : VarAssign V) (ls : List (MFormula V)),
        (∀ ds, (MFormula.disj ds, true) ∉ ρ.toFormulaAssignment.pairs) →
        ρ.restrictFormula (.disj ls) = MFormula.mkOr (ls.toFinset.image ρ.restrictFormula) := by
      intro ρ ls hnd
      rw [VarAssign.restrictFormula_eq, restrict_disj_eq]
      change applyWeakening ρ.toFormulaAssignment
        (MFormula.mkOr (ls.toFinset.image ρ.restrictFormula)) = _
      generalize MFormula.mkOr (ls.toFinset.image ρ.restrictFormula) = c'
      cases c' with
      | const _ | var _ | neg _ => rfl
      | disj us =>
        dsimp only [applyWeakening]
        have hnowk : ¬ ∃ ds, (MFormula.disj ds, true) ∈ ρ.toFormulaAssignment.pairs ∧
            ds.toFinset ⊆ us.toFinset := by
          rintro ⟨ds, hds, -⟩; exact hnd ds hds
        simp only [hnowk, ↓reduceIte]
    have hnodisj1 : ∀ ds, (MFormula.disj ds, true) ∉ ρ₁.toFormulaAssignment.pairs := by
      intro ds hmem
      obtain ⟨⟨v, b⟩, -, heq⟩ := Finset.mem_image.1 hmem; simp at heq
    have hρ1 : ρ₁.restrictFormula (.disj cs) =
        MFormula.mkOr (cs.toFinset.image ρ₁.restrictFormula) := hdisj_ρ ρ₁ cs hnodisj1
    have hρ2 : ρ₂.restrictFormula (.disj cs) =
        MFormula.mkOr (cs.toFinset.image ρ₂.restrictFormula) := hdisj_ρ ρ₂ cs hnodisj
    set S₁ := cs.toFinset.image fun c' => restrict σ₁ (ρ₁.restrictFormula c')
    have hS₁norm : ∀ s ∈ S₁, s.IsNormal := by
      intro s hs; obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict _ _
    have hE_eq : restrict σ₂ (ρ₂.restrictFormula (MFormula.mkOr S₁)) =
        restrict σ₂ (ρ₂.restrictFormula (.disj cs)) := by
      rw [hvar_mkOr S₁ hS₁norm, hρ2]
      have hS₁ρ2_norm : ∀ s ∈ S₁.image ρ₂.restrictFormula, s.IsNormal := by
        intro s hs; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict _ a
      have hS2_norm : ∀ s ∈ cs.toFinset.image ρ₂.restrictFormula, s.IsNormal := by
        intro s hs; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict _ a
      rw [restrict_mkOr σ₂ hS₁ρ2_norm, restrict_mkOr σ₂ hS2_norm]
      congr 1; congr 1
      ext x; simp only [S₁, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨_, ⟨c', hc', rfl⟩, rfl⟩, rfl⟩
        exact ⟨ρ₂.restrictFormula c', ⟨c', hc', rfl⟩, (hIH c' hc').symm⟩
      · rintro ⟨_, ⟨c', hc', rfl⟩, rfl⟩
        exact ⟨ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula c')),
          ⟨restrict σ₁ (ρ₁.restrictFormula c'), ⟨c', hc', rfl⟩, rfl⟩, hIH c' hc'⟩
    have hσ1_eq : restrict σ₁ (ρ₁.restrictFormula (.disj cs)) = restrict σ₁ (MFormula.mkOr S₁) := by
      rw [hρ1]
      have hnorm : ∀ s ∈ cs.toFinset.image ρ₁.restrictFormula, s.IsNormal := by
        intro s hs; obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hs; exact isNormal_restrict _ c'
      rw [restrict_mkOr σ₁ hnorm]
      congr 1; congr 1
      ext x; simp only [S₁, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨c', hc', rfl⟩, rfl⟩; exact ⟨c', hc', rfl⟩
      · rintro ⟨c', hc', rfl⟩; exact ⟨ρ₁.restrictFormula c', ⟨c', hc', rfl⟩, rfl⟩
    rw [hσ1_eq]
    have hfix1 : ∀ u ∈ (MFormula.mkOr S₁).disjuncts, u ≠ .const true → restrict σ₁ u = u := by
      intro u hu hne
      by_cases ht : MFormula.const true ∈ S₁.biUnion MFormula.disjuncts
      · have h1 : MFormula.mkOr S₁ = .const true := by
          exact MFormula.mkOr_eq_const_true ht
        rw [h1, MFormula.disjuncts_const_true, Finset.mem_singleton] at hu; exact absurd hu hne
      · rw [MFormula.disjuncts_mkOr_of_not_mem hS₁norm ht] at hu
        obtain ⟨s, hs, hus⟩ := Finset.mem_biUnion.1 hu
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hs
        exact restrict_disjunct_fixed σ₁ hus hne
    rcases restrict_eq_self_or_weakening_of_disjuncts_fixed σ₁ (MFormula.isNormal_mkOr hS₁norm)
        hfix1 with heq | ⟨ht1, ds, us, hds_mem, hEus, hds_sub⟩
    · rw [heq, hE_eq]
    · rw [ht1, VarAssign.restrictFormula_eq, restrict_const, restrict_const]
      symm
      rw [← hE_eq, hEus]
      have hds_norm : (MFormula.disj ds).IsNormal := σ₁.normal_dom (.disj ds, true) hds_mem
      have hus_norm : (MFormula.disj us).IsNormal := hEus ▸ MFormula.isNormal_mkOr hS₁norm
      have hmk2_eq : MFormula.mkOr2 (.disj ds) (.disj us) = .disj us := by
        have hbi : ({MFormula.disj ds, MFormula.disj us} : Finset _).biUnion MFormula.disjuncts =
            ({MFormula.disj us} : Finset _).biUnion MFormula.disjuncts := by
          simp only [Finset.biUnion_insert, Finset.singleton_biUnion, MFormula.disjuncts_disj,
            Finset.union_eq_right]
          exact hds_sub
        rw [MFormula.mkOr2_eq_mkOr, MFormula.mkOr_eq_of_biUnion_eq hbi,
          MFormula.mkOr_singleton hus_norm]
      have hρ2_mk2 : ρ₂.restrictFormula (MFormula.mkOr2 (.disj ds) (.disj us)) =
          MFormula.mkOr2 (ρ₂.restrictFormula (.disj ds)) (ρ₂.restrictFormula (.disj us)) := by
        rw [MFormula.mkOr2_eq_mkOr, hvar_mkOr {MFormula.disj ds, MFormula.disj us} (fun s hs => by
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact hds_norm
          · exact Finset.mem_singleton.1 hs ▸ hus_norm)]
        have himg : ({MFormula.disj ds, MFormula.disj us} : Finset _).image ρ₂.restrictFormula =
            {ρ₂.restrictFormula (.disj ds), ρ₂.restrictFormula (.disj us)} := by ext x; simp
        rw [himg]; rfl
      rw [← hmk2_eq, hρ2_mk2,
        @restrict_mkOr2 V _ σ₂ (ρ₂.restrictFormula (.disj ds)) (ρ₂.restrictFormula (.disj us))
          (isNormal_restrict _ _) (isNormal_restrict _ _),
        hcons (.disj ds, true) hds_mem, MFormula.mkOr2_const_true_left, restrict_const]
termination_by sizeOf D
decreasing_by
  · simp_wf
  · have hlt := List.sizeOf_lt_of_mem hc'
    simp_wf; omega

/-! ### Terminating two-phase construction of `σ_i` (`new1.tex:498-529`) -/

/-- Phase A loop: starting from `μ` (all pairs minimally forced w.r.t. `S'`, width `≤ W`, disjoint
from `domρ`), eliminate all non-constant formulas in `ℬ₀|_μ` so every `(E, β) ∈ ℬ₀` evaluates to
`const β` under the resulting `σ_A`. -/
private theorem buildSigma_phaseA [Finite L] [Fintype V] [DecidableEq V]
    {S' : LinearSystem L V} {r c' : ℝ} {Δ W : ℕ}
    (hS' : S'.IsWeaklyExpanding r Δ c') (hc' : 0 < c') (hr : 0 ≤ r)
    (hW : (W : ℝ) ≤ c' * r / 2) (domρ : Finset V)
    (ℬ₀ : Finset (MFormula V × Bool))
    (hℬ₀ : ∀ p ∈ ℬ₀, p.1.IsNormal ∧ #p.1.vars ≤ W ∧ Disjoint p.1.vars domρ ∧
      S'.IsForced r p.1 p.2) :
    ∀ (sz : ℕ) (μ : FormulaAssignment V),
      (∑ p ∈ ℬ₀, (restrict μ p.1).size) = sz →
      (∀ p ∈ μ.pairs, #p.1.vars ≤ W ∧ Disjoint p.1.vars domρ ∧ S'.IsMinForced r p.1 p.2) →
      ∃ σA : FormulaAssignment V,
        μ.pairs ⊆ σA.pairs ∧
        (∀ p ∈ σA.pairs, #p.1.vars ≤ W ∧ Disjoint p.1.vars domρ ∧ S'.IsMinForced r p.1 p.2) ∧
        (∀ p ∈ ℬ₀, restrict σA p.1 = .const p.2) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro μ hsz hμ
    have hμ_forced : ∀ p ∈ μ.pairs, (#p.1.vars : ℝ) ≤ c' * r / 2 ∧ S'.IsForced r p.1 p.2 :=
      fun p hp => ⟨(Nat.cast_le.2 (hμ p hp).1).trans hW, (hμ p hp).2.2.2.2.1⟩
    by_cases hall : ∀ p ∈ ℬ₀, (restrict μ p.1).isConst = true
    · refine ⟨μ, Subset.rfl, hμ, fun p hp => ?_⟩
      have hfc : S'.IsForced r (restrict μ p.1) p.2 :=
        isForced_restrict_of_all_forced hS' hc' hr
          ((Nat.cast_le.2 (hℬ₀ p hp).2.1).trans hW) (hℬ₀ p hp).2.2.2
          (fun q hq => (hμ_forced q hq).2)
      have hc := hall p hp
      cases hres : restrict μ p.1 with
      | const b =>
        rw [hres] at hfc
        have hsat : S'.IsSatisfiableOn (S'.incidenceGraph.closure r (MFormula.const b).vars) :=
          S'.isSatisfiableOn_of_le hS' hc'
            ((BipartiteRel.IsWeakExpander.card_le_half_of_isContained hS' hc'
              (by simp only [MFormula.vars_const, Finset.card_empty, Nat.cast_zero]; positivity)
              (S'.incidenceGraph.isClosure_closure hr _).1).trans (by linarith))
        obtain ⟨x, hx⟩ := hsat
        have hbeq : b = p.2 := by simpa using hfc x hx
        rw [hbeq]
      | var _ | neg _ | disj _ => simp [hres] at hc
    · push Not at hall
      obtain ⟨p₀, hp₀, hp₀nc⟩ := hall
      have hp₀nc' : (restrict μ p₀.1).isConst = false := Bool.eq_false_iff.2 hp₀nc
      have hfc₀ : S'.IsForced r (restrict μ p₀.1) p₀.2 :=
        isForced_restrict_of_all_forced hS' hc' hr
          ((Nat.cast_le.2 (hℬ₀ p₀ hp₀).2.1).trans hW) (hℬ₀ p₀ hp₀).2.2.2
          (fun q hq => (hμ_forced q hq).2)
      obtain ⟨D, hDsub, α, hDmin⟩ := exists_minForced_subformula _ rfl
        (isNormal_restrict μ p₀.1) hp₀nc' hfc₀
      have hDvars_sub : D.vars ⊆ p₀.1.vars :=
        (MFormula.vars_subset_of_mem_subformulas hDsub).trans (vars_restrict_subset μ p₀.1)
      have hDw : #D.vars ≤ W := (Finset.card_le_card hDvars_sub).trans (hℬ₀ p₀ hp₀).2.1
      have hDdisj : Disjoint D.vars domρ := Disjoint.mono_left hDvars_sub (hℬ₀ p₀ hp₀).2.2.1
      let μ' := insertMinForced hS' hc' hr μ hμ_forced ((Nat.cast_le.2 hDw).trans hW) hDmin
      have hsub_μ : μ.pairs ⊆ μ'.pairs := Finset.subset_insert _ _
      have hμ' : ∀ p ∈ μ'.pairs, #p.1.vars ≤ W ∧ Disjoint p.1.vars domρ ∧
        S'.IsMinForced r p.1 p.2 := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · exact ⟨hDw, hDdisj, hDmin⟩
        · exact hμ p hp'
      have hcomp : ∀ p ∈ ℬ₀, restrict μ' p.1 = restrict μ' (restrict μ p.1) := fun p hp =>
        (restrict_restrict_of_subset_minForced hS' hc' hr hsub_μ
          (fun q hq => ⟨(Nat.cast_le.2 (hμ q hq).1).trans hW, (hμ q hq).2.2⟩)
          (fun q hq => (hμ' q hq).2.2.2.2.1) (hℬ₀ p hp).1).symm
      have hlt_p₀ : (restrict μ' p₀.1).size < (restrict μ p₀.1).size := by
        rw [hcomp p₀ hp₀]
        exact size_restrict_lt_of_mem_subformulas μ' (isNormal_restrict μ p₀.1)
          (Finset.mem_insert_self _ _) hDsub
      have hsz_lt : (∑ p ∈ ℬ₀, (restrict μ' p.1).size) < sz := by
        rw [← hsz]
        refine Finset.sum_lt_sum (fun p hp => ?_) ⟨p₀, hp₀, hlt_p₀⟩
        rw [hcomp p hp]
        exact (size_restrict_le_and_lt μ' (isNormal_restrict μ p.1)).1
      obtain ⟨σA, hσA_sub, hσA_inv, hσA_cons⟩ := ih _ hsz_lt μ' rfl hμ'
      exact ⟨σA, hsub_μ.trans hσA_sub, hσA_inv, hσA_cons⟩

/-- Phase B loop: starting from `μ` extending `σA` (so consistency with `σ_{i-1}` and width `≤ W`
on all `D ∈ ℱ` already hold via Claim 23!), eliminate all forced subformulas of `ℱ|_{ρ_i}|_μ`. -/
private theorem buildSigma_phaseB [Finite L] [Fintype V] [DecidableEq V]
    {S' : LinearSystem L V} {r c' : ℝ} {Δ W : ℕ}
    (hS' : S'.IsWeaklyExpanding r Δ c') (hc' : 0 < c') (hr : 0 ≤ r)
    (hW : (W : ℝ) ≤ c' * r / 2)
    {ρ₁ ρ₂ : VarAssign V} (hext : ρ₂.Extends ρ₁)
    {σ₁ : FormulaAssignment V}
    (ℱ : Finset (MFormula V))
    (hℱ : ∀ D ∈ ℱ, D.IsNormal ∧ #(restrict σ₁ (ρ₁.restrictFormula D)).vars ≤ W) :
    ∀ (sz : ℕ) (μ : FormulaAssignment V),
      (∑ D ∈ ℱ, (restrict μ (ρ₂.restrictFormula D)).size) = sz →
      (∀ p ∈ μ.pairs, #p.1.vars ≤ W ∧ Disjoint p.1.vars ρ₂.dom ∧ S'.IsMinForced r p.1 p.2) →
      (∀ p ∈ σ₁.pairs, restrict μ (ρ₂.restrictFormula p.1) = .const p.2) →
      ∃ σ₂ : FormulaAssignment V,
        μ.pairs ⊆ σ₂.pairs ∧
        (∀ p ∈ σ₂.pairs, #p.1.vars ≤ W ∧ Disjoint p.1.vars ρ₂.dom ∧ S'.IsMinForced r p.1 p.2) ∧
        (∀ p ∈ σ₁.pairs, restrict σ₂ (ρ₂.restrictFormula p.1) = .const p.2) ∧
        (∀ D ∈ ℱ, ∀ x ∈ (restrict σ₂ (ρ₂.restrictFormula D)).subformulas,
          x.isConst = false → S'.IsLive r x) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro μ hsz hμ hcons
    have hμ_forced : ∀ p ∈ μ.pairs, (#p.1.vars : ℝ) ≤ c' * r / 2 ∧ S'.IsForced r p.1 p.2 :=
      fun p hp => ⟨(Nat.cast_le.2 (hμ p hp).1).trans hW, (hμ p hp).2.2.2.2.1⟩
    by_cases hall : ∀ D ∈ ℱ, ∀ x ∈ (restrict μ (ρ₂.restrictFormula D)).subformulas,
        x.isConst = false → S'.IsLive r x
    · exact ⟨μ, Subset.rfl, hμ, hcons, hall⟩
    · push Not at hall
      obtain ⟨D₀, hD₀, x₀, hx₀sub, hx₀nc, hx₀notLive⟩ := hall
      have ⟨α₀, hx₀forced⟩ : ∃ α : Bool, S'.IsForced r x₀ α := by
        simp only [LinearSystem.isLive_iff, not_and_or, not_not] at hx₀notLive
        rcases hx₀notLive with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      have hx₀norm := (isNormal_and_not_const_of_mem_subformulas
        (isNormal_restrict μ (ρ₂.restrictFormula D₀))
        (by
          cases hres : restrict μ (ρ₂.restrictFormula D₀) with
          | const b =>
            rw [hres, MFormula.subformulas_const, Finset.mem_singleton] at hx₀sub
            subst hx₀sub; simp at hx₀nc
          | var _ | neg _ | disj _ => rfl) hx₀sub).1
      obtain ⟨E, hEsub, α, hEmin⟩ := exists_minForced_subformula _ rfl hx₀norm hx₀nc hx₀forced
      have hE_in_D₀ : E ∈ (restrict μ (ρ₂.restrictFormula D₀)).subformulas :=
        MFormula.subformulas_trans hEsub hx₀sub
      -- By Claim 23, `D₀|_{ρ₂}|_μ = D₀|_{ρ₁}|_{σ₁}|_{ρ₂}|_μ`, so `#E.vars ≤ W`!
      have hD₀_cons : restrict μ (ρ₂.restrictFormula D₀) =
          restrict μ (ρ₂.restrictFormula (restrict σ₁ (ρ₁.restrictFormula D₀))) :=
        (restrict_consistent_of_extends hext hcons (hℱ D₀ hD₀).1).symm
      have hEw : #E.vars ≤ W := by
        have h1 : E.vars ⊆ (restrict μ (ρ₂.restrictFormula D₀)).vars :=
          MFormula.vars_subset_of_mem_subformulas hE_in_D₀
        have h2 : (restrict μ (ρ₂.restrictFormula D₀)).vars ⊆
            (restrict σ₁ (ρ₁.restrictFormula D₀)).vars := by
          rw [hD₀_cons]
          exact (vars_restrict_subset μ _).trans (vars_restrict_subset _ _)
        exact (Finset.card_le_card (h1.trans h2)).trans (hℱ D₀ hD₀).2
      have hEdisj : Disjoint E.vars ρ₂.dom := by
        have h1 : E.vars ⊆ (restrict μ (ρ₂.restrictFormula D₀)).vars :=
          MFormula.vars_subset_of_mem_subformulas hE_in_D₀
        have h2 : (restrict μ (ρ₂.restrictFormula D₀)).vars ⊆ D₀.vars \ ρ₂.dom :=
          (vars_restrict_subset μ _).trans (VarAssign.vars_restrictFormula_subset ρ₂ D₀)
        exact Finset.disjoint_left.2 fun v hv => (Finset.mem_sdiff.1 (h2 (h1 hv))).2
      let μ' := insertMinForced hS' hc' hr μ hμ_forced ((Nat.cast_le.2 hEw).trans hW) hEmin
      have hsub_μ : μ.pairs ⊆ μ'.pairs := Finset.subset_insert _ _
      have hμ' : ∀ p ∈ μ'.pairs, #p.1.vars ≤ W ∧ Disjoint p.1.vars ρ₂.dom ∧
        S'.IsMinForced r p.1 p.2 := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp'
        · exact ⟨hEw, hEdisj, hEmin⟩
        · exact hμ p hp'
      have hcomp : ∀ X : MFormula V, X.IsNormal → restrict μ' X = restrict μ' (restrict μ X) :=
        fun X hX => (restrict_restrict_of_subset_minForced hS' hc' hr hsub_μ
          (fun q hq => ⟨(Nat.cast_le.2 (hμ q hq).1).trans hW, (hμ q hq).2.2⟩)
          (fun q hq => (hμ' q hq).2.2.2.2.1) hX).symm
      have hcons' : ∀ p ∈ σ₁.pairs, restrict μ' (ρ₂.restrictFormula p.1) = .const p.2 := by
        intro p hp
        rw [hcomp (ρ₂.restrictFormula p.1) (isNormal_restrict _ _), hcons p hp, restrict_const]
      have hlt_D₀ : (restrict μ' (ρ₂.restrictFormula D₀)).size <
          (restrict μ (ρ₂.restrictFormula D₀)).size := by
        rw [hcomp (ρ₂.restrictFormula D₀) (isNormal_restrict _ _)]
        exact size_restrict_lt_of_mem_subformulas μ' (isNormal_restrict _ _)
          (Finset.mem_insert_self _ _) hE_in_D₀
      have hsz_lt : (∑ D ∈ ℱ, (restrict μ' (ρ₂.restrictFormula D)).size) < sz := by
        rw [← hsz]
        refine Finset.sum_lt_sum (fun D _ => ?_) ⟨D₀, hD₀, hlt_D₀⟩
        rw [hcomp (ρ₂.restrictFormula D) (isNormal_restrict _ _)]
        exact (size_restrict_le_and_lt μ' (isNormal_restrict _ _)).1
      obtain ⟨σ₂, hσ₂_sub, hσ₂_inv, hσ₂_cons, hσ₂_live⟩ := ih _ hsz_lt μ' rfl hμ' hcons'
      exact ⟨σ₂, hsub_μ.trans hσ₂_sub, hσ₂_inv, hσ₂_cons, hσ₂_live⟩

/-- **Combined `σ_i` builder** (`new1.tex:498-529`): runs Phase A (making `σ_i` consistent with
`σ_{i-1}` on `ρ_i`) followed by Phase B (eliminating all forced subformulas on `ℱ`), yielding `σ_i`
satisfying consistency (Claim 23), width bound `≤ W` (Claim 24), disjointness from `ρ_i.dom`,
and liveness of all non-constant subformulas of `ℱ|_{ρ_i}|_{σ_i}`. -/
theorem buildSigma_exists [Finite L] [Fintype V] [DecidableEq V]
    {S' : LinearSystem L V} {r c' : ℝ} {Δ W : ℕ}
    (hS' : S'.IsWeaklyExpanding r Δ c') (hc' : 0 < c') (hr : 0 ≤ r)
    (hW : (W : ℝ) ≤ c' * r / 2)
    {ρ₁ ρ₂ : VarAssign V} (hext : ρ₂.Extends ρ₁)
    {σ₁ : FormulaAssignment V}
    (hσ₁_forced : ∀ p ∈ σ₁.pairs, #p.1.vars ≤ W ∧ S'.IsForced r (ρ₂.restrictFormula p.1) p.2)
    (ℱ : Finset (MFormula V))
    (hℱ : ∀ D ∈ ℱ, D.IsNormal ∧ #(restrict σ₁ (ρ₁.restrictFormula D)).vars ≤ W) :
    ∃ σ₂ : FormulaAssignment V,
      (∀ p ∈ σ₂.pairs, #p.1.vars ≤ W ∧ Disjoint p.1.vars ρ₂.dom ∧ S'.IsMinForced r p.1 p.2) ∧
      (∀ p ∈ σ₁.pairs, restrict σ₂ (ρ₂.restrictFormula p.1) = .const p.2) ∧
      (∀ D ∈ ℱ, ∀ x ∈ (restrict σ₂ (ρ₂.restrictFormula D)).subformulas,
        x.isConst = false → S'.IsLive r x) := by
  classical
  let ℬ₀ : Finset (MFormula V × Bool) := σ₁.pairs.image fun p => (ρ₂.restrictFormula p.1, p.2)
  have hℬ₀ : ∀ p ∈ ℬ₀, p.1.IsNormal ∧ #p.1.vars ≤ W ∧ Disjoint p.1.vars ρ₂.dom ∧
      S'.IsForced r p.1 p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨isNormal_restrict _ q.1, ?_, ?_, (hσ₁_forced q hq).2⟩
    · exact (Finset.card_le_card (vars_restrict_subset _ q.1)).trans (hσ₁_forced q hq).1
    · exact Finset.disjoint_left.2 fun v hv =>
        (Finset.mem_sdiff.1 (VarAssign.vars_restrictFormula_subset ρ₂ q.1 hv)).2
  obtain ⟨σA, -, hσA_inv, hσA_cons⟩ :=
    buildSigma_phaseA hS' hc' hr hW ρ₂.dom ℬ₀ hℬ₀ _ ⟨∅, by simp, by simp, by simp⟩ rfl (by simp)
  have hconsA : ∀ p ∈ σ₁.pairs, restrict σA (ρ₂.restrictFormula p.1) = .const p.2 := fun p hp =>
    hσA_cons (ρ₂.restrictFormula p.1, p.2) (Finset.mem_image.2 ⟨p, hp, rfl⟩)
  obtain ⟨σ₂, -, hσ₂_inv, hσ₂_cons, hσ₂_live⟩ :=
    buildSigma_phaseB hS' hc' hr hW hext ℱ hℱ _ σA rfl hσA_inv hconsA
  exact ⟨σ₂, hσ₂_inv, hσ₂_cons, hσ₂_live⟩

end MinForced

end Papers.arxiv_2403_02275
