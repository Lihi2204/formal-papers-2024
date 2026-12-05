module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Max Sandström, Jonni
   Virtema, "A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL",
   arXiv:2406.04833, https://arxiv.org/abs/2406.04833. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04833.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Boolean Closures and Prenex Normal Form for `HyperLTL`

This module proves:

- Disjunctive normal forms for `PosBoolClosure` and `BoolClosure` (`main.tex:1126-1139`).
- Capture-avoiding bound-variable renaming and prenex pullout for `HyperLTL` and
  `∀*HyperLTL` over an infinite supply of trace variables `[Infinite V]`.
- **Proposition 2** (`prop:pbcforallhyltl=hyltl`, `main.tex:1168-1215`):
  - `pbc_forallStarHyperLTL_equiv_sentences`: `PBC(∀*HyperLTL) ≡ ∀*HyperLTL` on closed
    sentences over **all** teams `T` (including `T = ∅`).
  - `pbc_forallStarHyperLTL_equiv_nonempty`: `PBC(∀*HyperLTL) ≡ ∀*HyperLTL` on arbitrary
    (possibly open) formulae over all **nonempty** teams `T`.
  - `not_pbc_forallStarHyperLTL_le_open_emptyTeam`: counterexample showing that for open
    formulae over possibly empty teams, `(∀π. a_π) ∧ a_π ∈ PBC(∀*HyperLTL)` has no
    equivalent `HyperLTL` formula (pinpointing the tacit assumption in `main.tex:1193`).
- **Proposition 3** (`main.tex:1269-1271`):
  - `bc_hyperLTL_equiv_sentences`: `BC(HyperLTL) ≡ HyperLTL` on closed sentences over all
    teams `T`.
  - `bc_hyperLTL_equiv_nonempty`: `BC(HyperLTL) ≡ HyperLTL` on arbitrary (possibly open)
    formulae over all nonempty teams `T`.
  - `not_bc_hyperLTL_le_open_emptyTeam`: counterexample for open formulae over possibly empty
    teams.

## Main results

- `PosBoolClosure.exists_dnf`, `BoolClosure.exists_dnf`
- `pbc_forallStarHyperLTL_equiv_sentences`, `pbc_forallStarHyperLTL_equiv_nonempty`
- `bc_hyperLTL_equiv_sentences`, `bc_hyperLTL_equiv_nonempty`
- `not_pbc_forallStarHyperLTL_le_open_emptyTeam`, `not_bc_hyperLTL_le_open_emptyTeam`
-/

public section

namespace Papers.arxiv_2406_04833

universe u v w

/-! ## Disjunctive Normal Forms for `PosBoolClosure` and `BoolClosure` -/

namespace PosBoolClosure

variable {L : Type w}

/-- Every formula in `PosBoolClosure L` is equivalent to a finite nonempty disjunction of
finite nonempty conjunctions of base atoms from the formula (`main.tex:1132-1138`). -/
theorem exists_dnf {P : L → Prop} (Φ : PosBoolClosure L) (hP : Φ.AllAtoms P) :
    ∃ dnf : List (List L),
      dnf ≠ [] ∧
      (∀ cl ∈ dnf, cl ≠ [] ∧ ∀ φ ∈ cl, P φ) ∧
      ∀ sat : L → Prop, Φ.eval sat ↔ ∃ cl ∈ dnf, ∀ φ ∈ cl, sat φ := by
  induction Φ with
  | atom φ =>
      rw [allAtoms_atom] at hP
      refine ⟨[[φ]], List.cons_ne_nil _ _, ?_, fun sat ↦ ?_⟩
      · intro cl hcl
        rw [List.mem_singleton.mp hcl]
        exact ⟨List.cons_ne_nil _ _, fun ψ hψ ↦ List.mem_singleton.mp hψ ▸ hP⟩
      · simp
  | or Φ Ψ ihΦ ihΨ =>
      rw [allAtoms_or_iff] at hP
      obtain ⟨d₁, hne₁, hP₁, hev₁⟩ := ihΦ hP.1
      obtain ⟨d₂, _, hP₂, hev₂⟩ := ihΨ hP.2
      refine ⟨d₁ ++ d₂, List.append_ne_nil_of_left_ne_nil hne₁ d₂, ?_, fun sat ↦ ?_⟩
      · intro cl hcl
        rcases List.mem_append.mp hcl with h₁ | h₂
        · exact hP₁ cl h₁
        · exact hP₂ cl h₂
      · rw [eval_or, hev₁ sat, hev₂ sat]
        simp only [List.mem_append]
        constructor
        · rintro (⟨cl, hcl, hs⟩ | ⟨cl, hcl, hs⟩)
          · exact ⟨cl, Or.inl hcl, hs⟩
          · exact ⟨cl, Or.inr hcl, hs⟩
        · rintro ⟨cl, hcl | hcl, hs⟩
          · exact Or.inl ⟨cl, hcl, hs⟩
          · exact Or.inr ⟨cl, hcl, hs⟩
  | and Φ Ψ ihΦ ihΨ =>
      rw [allAtoms_and_iff] at hP
      obtain ⟨d₁, hne₁, hP₁, hev₁⟩ := ihΦ hP.1
      obtain ⟨d₂, hne₂, hP₂, hev₂⟩ := ihΨ hP.2
      let prod := d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ c₁ ++ c₂
      have hne : prod ≠ [] := by
        cases d₁ with
        | nil => exact False.elim (hne₁ rfl)
        | cons c₁ t₁ =>
            cases d₂ with
            | nil => exact False.elim (hne₂ rfl)
            | cons c₂ t₂ => simp [prod]
      refine ⟨prod, hne, ?_, fun sat ↦ ?_⟩
      · intro cl hcl
        simp only [prod, List.mem_flatMap, List.mem_map] at hcl
        obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hcl
        refine ⟨List.append_ne_nil_of_left_ne_nil (hP₁ c₁ hc₁).1 c₂, fun φ hφ ↦ ?_⟩
        rcases List.mem_append.mp hφ with h₁ | h₂
        · exact (hP₁ c₁ hc₁).2 φ h₁
        · exact (hP₂ c₂ hc₂).2 φ h₂
      · rw [eval_and, hev₁ sat, hev₂ sat]
        simp only [prod, List.mem_flatMap, List.mem_map]
        constructor
        · rintro ⟨⟨c₁, hc₁, hs₁⟩, ⟨c₂, hc₂, hs₂⟩⟩
          refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun φ hφ ↦ ?_⟩
          rcases List.mem_append.mp hφ with h₁ | h₂
          · exact hs₁ φ h₁
          · exact hs₂ φ h₂
        · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hs⟩
          exact ⟨⟨c₁, hc₁, fun φ hφ ↦ hs φ (List.mem_append_left _ hφ)⟩,
            ⟨c₂, hc₂, fun φ hφ ↦ hs φ (List.mem_append_right _ hφ)⟩⟩

end PosBoolClosure

namespace BoolClosure

variable {L : Type w}

/-- Push negation down to signed base atoms `(Bool × L)` (where `true` is positive and
`false` is negated) to obtain an equivalent `PosBoolClosure (Bool × L)`. -/
private def toSignedPos (pol : Bool) : BoolClosure L → PosBoolClosure (Bool × L)
  | atom φ => .atom (pol, φ)
  | neg Φ => toSignedPos (!pol) Φ
  | and Φ Ψ =>
      if pol then .and (toSignedPos true Φ) (toSignedPos true Ψ)
      else .or (toSignedPos false Φ) (toSignedPos false Ψ)
  | or Φ Ψ =>
      if pol then .or (toSignedPos true Φ) (toSignedPos true Ψ)
      else .and (toSignedPos false Φ) (toSignedPos false Ψ)

private theorem allAtoms_toSignedPos {P : L → Prop} (pol : Bool) {Φ : BoolClosure L}
    (hP : Φ.AllAtoms P) : (toSignedPos pol Φ).AllAtoms (fun x ↦ P x.2) := by
  induction Φ generalizing pol with
  | atom φ => exact (PosBoolClosure.allAtoms_atom _ _).mpr ((allAtoms_atom P φ).mp hP)
  | neg Φ ih => exact ih (!pol) ((allAtoms_neg_iff P Φ).mp hP)
  | and Φ Ψ ihΦ ihΨ =>
      obtain ⟨h₁, h₂⟩ := (allAtoms_and_iff P Φ Ψ).mp hP
      cases pol
      · exact (PosBoolClosure.allAtoms_or_iff _ _ _).mpr ⟨ihΦ false h₁, ihΨ false h₂⟩
      · exact (PosBoolClosure.allAtoms_and_iff _ _ _).mpr ⟨ihΦ true h₁, ihΨ true h₂⟩
  | or Φ Ψ ihΦ ihΨ =>
      obtain ⟨h₁, h₂⟩ := (allAtoms_or_iff P Φ Ψ).mp hP
      cases pol
      · exact (PosBoolClosure.allAtoms_and_iff _ _ _).mpr ⟨ihΦ false h₁, ihΨ false h₂⟩
      · exact (PosBoolClosure.allAtoms_or_iff _ _ _).mpr ⟨ihΦ true h₁, ihΨ true h₂⟩

private theorem eval_toSignedPos (sat : L → Prop) (pol : Bool) (Φ : BoolClosure L) :
    (toSignedPos pol Φ).eval (fun x ↦ if x.1 then sat x.2 else ¬ sat x.2) ↔
      if pol then Φ.eval sat else ¬ Φ.eval sat := by
  induction Φ generalizing pol with
  | atom φ =>
      cases pol <;> simp [toSignedPos]
  | neg Φ ih =>
      cases pol
      · simpa [toSignedPos] using ih true
      · simpa [toSignedPos] using ih false
  | and Φ Ψ ihΦ ihΨ =>
      cases pol
      · simp only [toSignedPos, Bool.false_eq_true, ↓reduceIte, PosBoolClosure.eval_or,
          ihΦ false, ihΨ false, eval_and]
        tauto
      · simp only [toSignedPos, ↓reduceIte, PosBoolClosure.eval_and, ihΦ true, ihΨ true, eval_and]
  | or Φ Ψ ihΦ ihΨ =>
      cases pol
      · simp only [toSignedPos, Bool.false_eq_true, ↓reduceIte, PosBoolClosure.eval_and,
          ihΦ false, ihΨ false, eval_or]
        tauto
      · simp only [toSignedPos, ↓reduceIte, PosBoolClosure.eval_or, ihΦ true, ihΨ true, eval_or]

/-- Every formula in `BoolClosure L` is equivalent to a finite nonempty disjunction of
finite nonempty conjunctions of possibly negated base atoms (`main.tex:1126-1131`). -/
theorem exists_dnf {P : L → Prop} (Φ : BoolClosure L) (hP : Φ.AllAtoms P) :
    ∃ dnf : List (List (Bool × L)),
      dnf ≠ [] ∧
      (∀ cl ∈ dnf, cl ≠ [] ∧ ∀ lit ∈ cl, P lit.2) ∧
      ∀ sat : L → Prop,
        Φ.eval sat ↔ ∃ cl ∈ dnf, ∀ lit ∈ cl, if lit.1 then sat lit.2 else ¬ sat lit.2 := by
  obtain ⟨dnf, hne, hclauses, hev⟩ :=
    PosBoolClosure.exists_dnf (toSignedPos true Φ) (allAtoms_toSignedPos true hP)
  refine ⟨dnf, hne, hclauses, fun sat ↦ ?_⟩
  have h1 := eval_toSignedPos sat true Φ
  simp only [↓reduceIte] at h1
  rw [← h1, hev]

end BoolClosure

/-! ## Capture-Avoiding Variable Substitution and Prenex Pullout for `HyperLTL` -/

namespace HyperLTL

variable {AP : Type u} {V : Type v}

/-- Quantifier prefix depth of a `HyperLTL` formula. -/
private def qDepth : HyperLTL AP V → ℕ
  | qf _ => 0
  | existsTrace _ ψ => ψ.qDepth + 1
  | forallTrace _ ψ => ψ.qDepth + 1

/-- Substitute every free occurrence of `x` by `y` inside a `HyperLTL` formula. -/
private noncomputable def substVar (x y : V) : HyperLTL AP V → HyperLTL AP V
  | qf φ => qf (φ.rename fun v ↦ by classical exact if v = x then y else v)
  | existsTrace π ψ => by
      classical
      exact if π = x then existsTrace π ψ else existsTrace π (substVar x y ψ)
  | forallTrace π ψ => by
      classical
      exact if π = x then forallTrace π ψ else forallTrace π (substVar x y ψ)

private theorem qDepth_substVar (x y : V) (ψ : HyperLTL AP V) :
    (substVar x y ψ).qDepth = ψ.qDepth := by
  induction ψ with
  | qf _ => rfl
  | existsTrace π ψ ih =>
      classical
      simp only [substVar]
      split_ifs
      · rfl
      · simp [qDepth, ih]
  | forallTrace π ψ ih =>
      classical
      simp only [substVar]
      split_ifs
      · rfl
      · simp [qDepth, ih]

private theorem isUniversal_substVar (x y : V) {ψ : HyperLTL AP V} (h : ψ.IsUniversal) :
    (substVar x y ψ).IsUniversal := by
  induction ψ with
  | qf _ => exact isUniversal_qf _
  | existsTrace π ψ => exact False.elim (not_isUniversal_existsTrace π ψ h)
  | forallTrace π ψ ih =>
      classical
      rw [isUniversal_forallTrace_iff] at h
      simp only [substVar]
      split_ifs
      · exact isUniversal_forallTrace_iff _ _ |>.mpr h
      · exact isUniversal_forallTrace_iff _ _ |>.mpr (ih h)

private theorem freeVars_substVar_subset (x y : V) (ψ : HyperLTL AP V) :
    (substVar x y ψ).freeVars ⊆ insert y (ψ.freeVars \ {x}) := by
  induction ψ with
  | qf φ =>
      classical
      intro v hv
      simp only [substVar, freeVars_qf, HyperLTLQF.freeVars_rename] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      by_cases hwx : w = x
      · simp [hwx]
      · simp only [hwx, ↓reduceIte]
        exact Or.inr ⟨by rw [freeVars_qf]; exact hw, hwx⟩
  | existsTrace π ψ ih =>
      classical
      simp only [substVar]
      split_ifs with hπx
      · subst hπx
        intro v hv
        rw [freeVars_existsTrace] at hv
        exact Or.inr ⟨by rw [freeVars_existsTrace]; exact hv, hv.2⟩
      · intro v hv
        rw [freeVars_existsTrace] at hv
        rcases ih hv.1 with rfl | ⟨hw, hwx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨by rw [freeVars_existsTrace]; exact ⟨hw, hv.2⟩, hwx⟩
  | forallTrace π ψ ih =>
      classical
      simp only [substVar]
      split_ifs with hπx
      · subst hπx
        intro v hv
        rw [freeVars_forallTrace] at hv
        exact Or.inr ⟨by rw [freeVars_forallTrace]; exact hv, hv.2⟩
      · intro v hv
        rw [freeVars_forallTrace] at hv
        rcases ih hv.1 with rfl | ⟨hw, hwx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨by rw [freeVars_forallTrace]; exact ⟨hw, hv.2⟩, hwx⟩

private theorem sat_substVar (x y : V) (T : Team AP) (ρ : TraceAssign AP V)
    {ψ : HyperLTL AP V} (hy : y ∉ ψ.allVars) :
    (substVar x y ψ).sat T ρ ↔ ψ.sat T (ρ.update x (ρ y)) := by
  induction ψ generalizing ρ with
  | qf φ =>
      classical
      rw [substVar, sat_qf_iff, sat_qf_iff, HyperLTLQF.sat_rename]
      have hfun : (ρ ∘ fun v ↦ if v = x then y else v) = ρ.update x (ρ y) := by
        funext v
        by_cases hvx : v = x
        · subst hvx; simp
        · simp [TraceAssign.update_ne _ hvx, hvx]
      rw [hfun]
  | existsTrace π ψ ih =>
      classical
      rw [allVars_existsTrace, Set.mem_insert_iff, not_or] at hy
      simp only [substVar]
      split_ifs with hπx
      · subst hπx
        apply sat_congr_freeVars
        intro v hv
        rw [freeVars_existsTrace] at hv
        exact (TraceAssign.update_ne ρ hv.2 _).symm
      · simp only [sat_existsTrace_iff]
        apply exists_congr
        intro t
        apply and_congr_right
        intro _
        rw [ih (ρ.update π t) hy.2, TraceAssign.update_ne ρ hy.1 t,
          TraceAssign.update_comm ρ hπx t (ρ y)]
  | forallTrace π ψ ih =>
      classical
      rw [allVars_forallTrace, Set.mem_insert_iff, not_or] at hy
      simp only [substVar]
      split_ifs with hπx
      · subst hπx
        apply sat_congr_freeVars
        intro v hv
        rw [freeVars_forallTrace] at hv
        exact (TraceAssign.update_ne ρ hv.2 _).symm
      · simp only [sat_forallTrace_iff]
        apply forall_congr'
        intro t
        apply imp_congr_right
        intro _
        rw [ih (ρ.update π t) hy.2, TraceAssign.update_ne ρ hy.1 t,
          TraceAssign.update_comm ρ hπx t (ρ y)]

/-- Alpha-renaming for `forallTrace`: for any `y ∉ ψ.allVars`,
`∀y. ψ[π ↦ y]` is semantically equivalent to `∀π. ψ`. -/
private theorem sat_alpha_forallTrace {π y : V} {ψ : HyperLTL AP V} (hy : y ∉ ψ.allVars)
    (T : Team AP) (ρ : TraceAssign AP V) :
    (forallTrace y (substVar π y ψ)).sat T ρ ↔ (forallTrace π ψ).sat T ρ := by
  simp only [sat_forallTrace_iff]
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  rw [sat_substVar π y T (ρ.update y t) hy, TraceAssign.update_same]
  apply sat_congr_freeVars
  intro v hv
  by_cases hvπ : v = π
  · subst hvπ; simp
  · have hvy : v ≠ y := fun h ↦ hy (h ▸ ψ.freeVars_subset_allVars hv)
    rw [TraceAssign.update_ne _ hvπ, TraceAssign.update_ne _ hvy, TraceAssign.update_ne _ hvπ]

/-- Alpha-renaming for `existsTrace`: for any `y ∉ ψ.allVars`,
`∃y. ψ[π ↦ y]` is semantically equivalent to `∃π. ψ`. -/
private theorem sat_alpha_existsTrace {π y : V} {ψ : HyperLTL AP V} (hy : y ∉ ψ.allVars)
    (T : Team AP) (ρ : TraceAssign AP V) :
    (existsTrace y (substVar π y ψ)).sat T ρ ↔ (existsTrace π ψ).sat T ρ := by
  simp only [sat_existsTrace_iff]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  rw [sat_substVar π y T (ρ.update y t) hy, TraceAssign.update_same]
  apply sat_congr_freeVars
  intro v hv
  by_cases hvπ : v = π
  · subst hvπ; simp
  · have hvy : v ≠ y := fun h ↦ hy (h ▸ ψ.freeVars_subset_allVars hv)
    rw [TraceAssign.update_ne _ hvπ, TraceAssign.update_ne _ hvy, TraceAssign.update_ne _ hvπ]

/-- Fresh variable outside a finite set of variables in an infinite type `V`. -/
private theorem exists_fresh_var [Infinite V] {s : Set V} (hs : s.Finite) : ∃ y : V, y ∉ s := by
  classical
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset hs.toFinset
  exact ⟨y, fun h ↦ hy (hs.mem_toFinset.mpr h)⟩

/-- Core prenex binary-combination lemma over **nonempty** teams `T`: combines two
`HyperLTL` formulae via `∧` (`isAnd = true`) or `∨` (`isAnd = false`), preserving
`IsUniversal` and free-variable inclusion. -/
private theorem exists_prenex_binop_nonempty [Infinite V] (isAnd : Bool) :
    ∀ (n : ℕ) (ψ₁ ψ₂ : HyperLTL AP V), ψ₁.qDepth + ψ₂.qDepth ≤ n →
      ∃ χ : HyperLTL AP V,
        (ψ₁.IsUniversal → ψ₂.IsUniversal → χ.IsUniversal) ∧
        χ.freeVars ⊆ ψ₁.freeVars ∪ ψ₂.freeVars ∧
        ∀ (T : Team AP), T.Nonempty → ∀ (ρ : TraceAssign AP V),
          χ.sat T ρ ↔
            if isAnd then ψ₁.sat T ρ ∧ ψ₂.sat T ρ else ψ₁.sat T ρ ∨ ψ₂.sat T ρ
  | 0, ψ₁, ψ₂, hn => by
      cases ψ₁ with
      | qf φ₁ =>
          cases ψ₂ with
          | qf φ₂ =>
              refine ⟨qf (if isAnd then φ₁.and φ₂ else φ₁.or φ₂),
                fun _ _ ↦ isUniversal_qf _, ?_, fun T _ ρ ↦ ?_⟩
              · cases isAnd <;> simp
              · cases isAnd
                · simp [HyperLTLQF.sat_or_iff]
                · simp [HyperLTLQF.sat_and_iff]
          | existsTrace _ _ => simp [qDepth] at hn
          | forallTrace _ _ => simp [qDepth] at hn
      | existsTrace _ _ => simp [qDepth] at hn
      | forallTrace _ _ => simp [qDepth] at hn
  | n + 1, ψ₁, ψ₂, hn => by
      cases ψ₁ with
      | forallTrace π₁ ψ₁' =>
          obtain ⟨y, hy⟩ := exists_fresh_var (ψ₁'.allVars_finite.union ψ₂.allVars_finite)
          have hy₁ : y ∉ ψ₁'.allVars := fun h ↦ hy (Or.inl h)
          have hy₂ : y ∉ ψ₂.allVars := fun h ↦ hy (Or.inr h)
          have hdep : (substVar π₁ y ψ₁').qDepth + ψ₂.qDepth ≤ n := by
            rw [qDepth_substVar]; simp [qDepth] at hn; omega
          obtain ⟨χ', huniv', hfv', hsat'⟩ :=
            exists_prenex_binop_nonempty isAnd n (substVar π₁ y ψ₁') ψ₂ hdep
          refine ⟨forallTrace y χ', ?_, ?_, fun T hT ρ ↦ ?_⟩
          · intro hu₁ hu₂
            rw [isUniversal_forallTrace_iff] at hu₁ ⊢
            exact huniv' (isUniversal_substVar π₁ y hu₁) hu₂
          · intro v hv
            rw [freeVars_forallTrace] at hv
            rcases hfv' hv.1 with h₁ | h₂
            · rcases freeVars_substVar_subset π₁ y ψ₁' h₁ with rfl | hmem
              · exact False.elim (hv.2 rfl)
              · exact Or.inl (by rw [freeVars_forallTrace]; exact hmem)
            · exact Or.inr h₂
          · rw [sat_forallTrace_iff]
            have hstep : ∀ t ∈ T, χ'.sat T (ρ.update y t) ↔
                if isAnd then (substVar π₁ y ψ₁').sat T (ρ.update y t) ∧ ψ₂.sat T ρ
                else (substVar π₁ y ψ₁').sat T (ρ.update y t) ∨ ψ₂.sat T ρ := by
              intro t _
              rw [hsat' T hT (ρ.update y t)]
              have h₂ : ψ₂.sat T (ρ.update y t) ↔ ψ₂.sat T ρ :=
                sat_congr_freeVars fun v hv ↦
                  TraceAssign.update_ne ρ
                    (by intro hvy; subst hvy; exact hy₂ (ψ₂.freeVars_subset_allVars hv)) t
              rw [h₂]
            rw [forall₂_congr hstep]
            have halpha := sat_alpha_forallTrace (π := π₁) hy₁ T ρ
            rw [sat_forallTrace_iff] at halpha
            cases isAnd
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← halpha]
              constructor
              · intro hall
                by_cases h₂ : ψ₂.sat T ρ
                · exact Or.inr h₂
                · exact Or.inl fun t ht ↦ (hall t ht).resolve_right h₂
              · rintro (h₁ | h₂) t ht
                · exact Or.inl (h₁ t ht)
                · exact Or.inr h₂
            · simp only [↓reduceIte]
              rw [← halpha]
              constructor
              · intro hall
                obtain ⟨t₀, ht₀⟩ := hT
                exact ⟨fun t ht ↦ (hall t ht).1, (hall t₀ ht₀).2⟩
              · rintro ⟨h₁, h₂⟩ t ht
                exact ⟨h₁ t ht, h₂⟩
      | existsTrace π₁ ψ₁' =>
          obtain ⟨y, hy⟩ := exists_fresh_var (ψ₁'.allVars_finite.union ψ₂.allVars_finite)
          have hy₁ : y ∉ ψ₁'.allVars := fun h ↦ hy (Or.inl h)
          have hy₂ : y ∉ ψ₂.allVars := fun h ↦ hy (Or.inr h)
          have hdep : (substVar π₁ y ψ₁').qDepth + ψ₂.qDepth ≤ n := by
            rw [qDepth_substVar]; simp [qDepth] at hn; omega
          obtain ⟨χ', _, hfv', hsat'⟩ :=
            exists_prenex_binop_nonempty isAnd n (substVar π₁ y ψ₁') ψ₂ hdep
          refine ⟨existsTrace y χ', fun hu₁ _ ↦ False.elim (not_isUniversal_existsTrace _ _ hu₁),
            ?_, fun T hT ρ ↦ ?_⟩
          · intro v hv
            rw [freeVars_existsTrace] at hv
            rcases hfv' hv.1 with h₁ | h₂
            · rcases freeVars_substVar_subset π₁ y ψ₁' h₁ with rfl | hmem
              · exact False.elim (hv.2 rfl)
              · exact Or.inl (by rw [freeVars_existsTrace]; exact hmem)
            · exact Or.inr h₂
          · rw [sat_existsTrace_iff]
            have hstep : ∀ t ∈ T, χ'.sat T (ρ.update y t) ↔
                if isAnd then (substVar π₁ y ψ₁').sat T (ρ.update y t) ∧ ψ₂.sat T ρ
                else (substVar π₁ y ψ₁').sat T (ρ.update y t) ∨ ψ₂.sat T ρ := by
              intro t _
              rw [hsat' T hT (ρ.update y t)]
              have h₂ : ψ₂.sat T (ρ.update y t) ↔ ψ₂.sat T ρ :=
                sat_congr_freeVars fun v hv ↦
                  TraceAssign.update_ne ρ
                    (by intro hvy; subst hvy; exact hy₂ (ψ₂.freeVars_subset_allVars hv)) t
              rw [h₂]
            have hex : (∃ t ∈ T, χ'.sat T (ρ.update y t)) ↔
                ∃ t ∈ T, if isAnd then (substVar π₁ y ψ₁').sat T (ρ.update y t) ∧ ψ₂.sat T ρ
                else (substVar π₁ y ψ₁').sat T (ρ.update y t) ∨ ψ₂.sat T ρ :=
              exists_congr fun t ↦ and_congr_right (hstep t)
            rw [hex]
            have halpha := sat_alpha_existsTrace (π := π₁) hy₁ T ρ
            rw [sat_existsTrace_iff] at halpha
            cases isAnd
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← halpha]
              constructor
              · rintro ⟨t, ht, h₁ | h₂⟩
                · exact Or.inl ⟨t, ht, h₁⟩
                · exact Or.inr h₂
              · rintro (⟨t, ht, h₁⟩ | h₂)
                · exact ⟨t, ht, Or.inl h₁⟩
                · obtain ⟨t₀, ht₀⟩ := hT
                  exact ⟨t₀, ht₀, Or.inr h₂⟩
            · simp only [↓reduceIte]
              rw [← halpha]
              constructor
              · rintro ⟨t, ht, h₁, h₂⟩
                exact ⟨⟨t, ht, h₁⟩, h₂⟩
              · rintro ⟨⟨t, ht, h₁⟩, h₂⟩
                exact ⟨t, ht, h₁, h₂⟩
      | qf φ₁ =>
          cases ψ₂ with
          | qf φ₂ =>
              refine ⟨qf (if isAnd then φ₁.and φ₂ else φ₁.or φ₂),
                fun _ _ ↦ isUniversal_qf _, ?_, fun T _ ρ ↦ ?_⟩
              · cases isAnd <;> simp
              · cases isAnd
                · simp [HyperLTLQF.sat_or_iff]
                · simp [HyperLTLQF.sat_and_iff]
          | forallTrace π₂ ψ₂' =>
              obtain ⟨y, hy⟩ := exists_fresh_var (φ₁.freeVars_finite.union ψ₂'.allVars_finite)
              have hy₁ : y ∉ φ₁.freeVars := fun h ↦ hy (Or.inl h)
              have hy₂ : y ∉ ψ₂'.allVars := fun h ↦ hy (Or.inr h)
              have hdep : (qf φ₁).qDepth + (substVar π₂ y ψ₂').qDepth ≤ n := by
                rw [qDepth_substVar]; simp only [qDepth] at hn ⊢; omega
              obtain ⟨χ', huniv', hfv', hsat'⟩ :=
                exists_prenex_binop_nonempty isAnd n (qf φ₁) (substVar π₂ y ψ₂') hdep
              refine ⟨forallTrace y χ', ?_, ?_, fun T hT ρ ↦ ?_⟩
              · intro hu₁ hu₂
                rw [isUniversal_forallTrace_iff] at hu₂ ⊢
                exact huniv' hu₁ (isUniversal_substVar π₂ y hu₂)
              · intro v hv
                rw [freeVars_forallTrace] at hv
                rcases hfv' hv.1 with h₁ | h₂
                · exact Or.inl h₁
                · rcases freeVars_substVar_subset π₂ y ψ₂' h₂ with rfl | hmem
                  · exact False.elim (hv.2 rfl)
                  · exact Or.inr (by rw [freeVars_forallTrace]; exact hmem)
              · rw [sat_forallTrace_iff]
                have hstep : ∀ t ∈ T, χ'.sat T (ρ.update y t) ↔
                    if isAnd then (qf φ₁).sat T ρ ∧ (substVar π₂ y ψ₂').sat T (ρ.update y t)
                    else (qf φ₁).sat T ρ ∨ (substVar π₂ y ψ₂').sat T (ρ.update y t) := by
                  intro t _
                  rw [hsat' T hT (ρ.update y t)]
                  have h₁ : (qf φ₁).sat T (ρ.update y t) ↔ (qf φ₁).sat T ρ :=
                    sat_congr_freeVars fun v hv ↦
                      TraceAssign.update_ne ρ
                        (by intro hvy; subst hvy; exact hy₁ (freeVars_qf φ₁ ▸ hv)) t
                  rw [h₁]
                rw [forall₂_congr hstep]
                have halpha := sat_alpha_forallTrace (π := π₂) hy₂ T ρ
                rw [sat_forallTrace_iff] at halpha
                cases isAnd
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [← halpha]
                  constructor
                  · intro hall
                    by_cases h₁ : (qf φ₁).sat T ρ
                    · exact Or.inl h₁
                    · exact Or.inr fun t ht ↦ (hall t ht).resolve_left h₁
                  · rintro (h₁ | h₂) t ht
                    · exact Or.inl h₁
                    · exact Or.inr (h₂ t ht)
                · simp only [↓reduceIte]
                  rw [← halpha]
                  constructor
                  · intro hall
                    obtain ⟨t₀, ht₀⟩ := hT
                    exact ⟨(hall t₀ ht₀).1, fun t ht ↦ (hall t ht).2⟩
                  · rintro ⟨h₁, h₂⟩ t ht
                    exact ⟨h₁, h₂ t ht⟩
          | existsTrace π₂ ψ₂' =>
              obtain ⟨y, hy⟩ := exists_fresh_var (φ₁.freeVars_finite.union ψ₂'.allVars_finite)
              have hy₁ : y ∉ φ₁.freeVars := fun h ↦ hy (Or.inl h)
              have hy₂ : y ∉ ψ₂'.allVars := fun h ↦ hy (Or.inr h)
              have hdep : (qf φ₁).qDepth + (substVar π₂ y ψ₂').qDepth ≤ n := by
                rw [qDepth_substVar]; simp only [qDepth] at hn ⊢; omega
              obtain ⟨χ', _, hfv', hsat'⟩ :=
                exists_prenex_binop_nonempty isAnd n (qf φ₁) (substVar π₂ y ψ₂') hdep
              refine ⟨existsTrace y χ',
                fun _ hu₂ ↦ False.elim (not_isUniversal_existsTrace _ _ hu₂),
                ?_, fun T hT ρ ↦ ?_⟩
              · intro v hv
                rw [freeVars_existsTrace] at hv
                rcases hfv' hv.1 with h₁ | h₂
                · exact Or.inl h₁
                · rcases freeVars_substVar_subset π₂ y ψ₂' h₂ with rfl | hmem
                  · exact False.elim (hv.2 rfl)
                  · exact Or.inr (by rw [freeVars_existsTrace]; exact hmem)
              · rw [sat_existsTrace_iff]
                have hstep : ∀ t ∈ T, χ'.sat T (ρ.update y t) ↔
                    if isAnd then (qf φ₁).sat T ρ ∧ (substVar π₂ y ψ₂').sat T (ρ.update y t)
                    else (qf φ₁).sat T ρ ∨ (substVar π₂ y ψ₂').sat T (ρ.update y t) := by
                  intro t _
                  rw [hsat' T hT (ρ.update y t)]
                  have h₁ : (qf φ₁).sat T (ρ.update y t) ↔ (qf φ₁).sat T ρ :=
                    sat_congr_freeVars fun v hv ↦
                      TraceAssign.update_ne ρ
                        (by intro hvy; subst hvy; exact hy₁ (freeVars_qf φ₁ ▸ hv)) t
                  rw [h₁]
                have hex : (∃ t ∈ T, χ'.sat T (ρ.update y t)) ↔
                    ∃ t ∈ T,
                      if isAnd then (qf φ₁).sat T ρ ∧ (substVar π₂ y ψ₂').sat T (ρ.update y t)
                      else (qf φ₁).sat T ρ ∨ (substVar π₂ y ψ₂').sat T (ρ.update y t) :=
                  exists_congr fun t ↦ and_congr_right (hstep t)
                rw [hex]
                have halpha := sat_alpha_existsTrace (π := π₂) hy₂ T ρ
                rw [sat_existsTrace_iff] at halpha
                cases isAnd
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [← halpha]
                  constructor
                  · rintro ⟨t, ht, h₁ | h₂⟩
                    · exact Or.inl h₁
                    · exact Or.inr ⟨t, ht, h₂⟩
                  · rintro (h₁ | ⟨t, ht, h₂⟩)
                    · obtain ⟨t₀, ht₀⟩ := hT
                      exact ⟨t₀, ht₀, Or.inl h₁⟩
                    · exact ⟨t, ht, Or.inr h₂⟩
                · simp only [↓reduceIte]
                  rw [← halpha]
                  constructor
                  · rintro ⟨t, ht, h₁, h₂⟩
                    exact ⟨h₁, ⟨t, ht, h₂⟩⟩
                  · rintro ⟨h₁, ⟨t, ht, h₂⟩⟩
                    exact ⟨t, ht, h₁, h₂⟩

/-- Combining two closed `HyperLTL` sentences via conjunction into a single closed `HyperLTL`
sentence equivalent over **all** teams `T` (including `T = ∅`), preserving `IsUniversal`. -/
private theorem exists_closed_and [Infinite V] {ψ₁ ψ₂ : HyperLTL AP V}
    (hc₁ : ψ₁.IsClosed) (hc₂ : ψ₂.IsClosed) :
    ∃ χ : HyperLTL AP V,
      χ.IsClosed ∧
      (ψ₁.IsUniversal → ψ₂.IsUniversal → χ.IsUniversal) ∧
      ∀ T : Team AP, χ.satSentence T ↔ ψ₁.satSentence T ∧ ψ₂.satSentence T := by
  have hclose : ∀ {χ : HyperLTL AP V}, χ.freeVars ⊆ ψ₁.freeVars ∪ ψ₂.freeVars → χ.IsClosed := by
    intro χ hsub
    rw [isClosed_iff] at hc₁ hc₂ ⊢
    rw [hc₁, hc₂, Set.empty_union] at hsub
    exact Set.subset_empty_iff.mp hsub
  cases ψ₁ with
  | qf φ₁ => exact False.elim (not_isClosed_qf φ₁ hc₁)
  | existsTrace π₁ ψ₁' =>
      obtain ⟨y, hy⟩ := exists_fresh_var (ψ₁'.allVars_finite.union ψ₂.allVars_finite)
      have hy₁ : y ∉ ψ₁'.allVars := fun h ↦ hy (Or.inl h)
      have hy₂ : y ∉ ψ₂.allVars := fun h ↦ hy (Or.inr h)
      obtain ⟨χ', _, hfv', hsat'⟩ :=
        exists_prenex_binop_nonempty true _ (substVar π₁ y ψ₁') ψ₂ le_rfl
      refine ⟨existsTrace y χ', ?_,
        fun hu₁ _ ↦ False.elim (not_isUniversal_existsTrace _ _ hu₁), fun T ↦ ?_⟩
      · apply hclose
        intro v hv
        rw [freeVars_existsTrace] at hv
        rcases hfv' hv.1 with h₁ | h₂
        · rcases freeVars_substVar_subset π₁ y ψ₁' h₁ with rfl | hmem
          · exact False.elim (hv.2 rfl)
          · exact Or.inl (by rw [freeVars_existsTrace]; exact hmem)
        · exact Or.inr h₂
      · rw [satSentence_iff, satSentence_iff (ψ := existsTrace π₁ ψ₁'), sat_existsTrace_iff]
        have halpha := sat_alpha_existsTrace (π := π₁) hy₁ T (TraceAssign.empty AP V)
        rw [sat_existsTrace_iff] at halpha
        rw [← halpha]
        constructor
        · rintro ⟨t, ht, hχ'⟩
          have hTne : T.Nonempty := ⟨t, ht⟩
          have hpair := (hsat' T hTne ((TraceAssign.empty AP V).update y t)).mp hχ'
          simp only [↓reduceIte] at hpair
          have h₂ := (sat_iff_satSentence_of_isClosed hc₂ ((TraceAssign.empty AP V).update y t)).mp
            hpair.2
          exact ⟨⟨t, ht, hpair.1⟩, h₂⟩
        · rintro ⟨⟨t, ht, h₁⟩, h₂⟩
          have hTne : T.Nonempty := ⟨t, ht⟩
          refine ⟨t, ht, (hsat' T hTne ((TraceAssign.empty AP V).update y t)).mpr ?_⟩
          simp only [↓reduceIte]
          exact ⟨h₁, (sat_iff_satSentence_of_isClosed hc₂ _).mpr h₂⟩
  | forallTrace π₁ ψ₁' =>
      cases ψ₂ with
      | qf φ₂ => exact False.elim (not_isClosed_qf φ₂ hc₂)
      | existsTrace π₂ ψ₂' =>
          obtain ⟨y, hy⟩ :=
            exists_fresh_var ((forallTrace π₁ ψ₁').allVars_finite.union ψ₂'.allVars_finite)
          have hy₂ : y ∉ ψ₂'.allVars := fun h ↦ hy (Or.inr h)
          obtain ⟨χ', _, hfv', hsat'⟩ :=
            exists_prenex_binop_nonempty true _ (forallTrace π₁ ψ₁') (substVar π₂ y ψ₂') le_rfl
          refine ⟨existsTrace y χ', ?_,
            fun _ hu₂ ↦ False.elim (not_isUniversal_existsTrace _ _ hu₂), fun T ↦ ?_⟩
          · apply hclose
            intro v hv
            rw [freeVars_existsTrace] at hv
            rcases hfv' hv.1 with h₁ | h₂
            · exact Or.inl h₁
            · rcases freeVars_substVar_subset π₂ y ψ₂' h₂ with rfl | hmem
              · exact False.elim (hv.2 rfl)
              · exact Or.inr (by rw [freeVars_existsTrace]; exact hmem)
          · rw [satSentence_iff, satSentence_iff (ψ := existsTrace π₂ ψ₂'), sat_existsTrace_iff]
            have halpha := sat_alpha_existsTrace (π := π₂) hy₂ T (TraceAssign.empty AP V)
            rw [sat_existsTrace_iff] at halpha
            rw [← halpha]
            constructor
            · rintro ⟨t, ht, hχ'⟩
              have hTne : T.Nonempty := ⟨t, ht⟩
              have hpair := (hsat' T hTne ((TraceAssign.empty AP V).update y t)).mp hχ'
              simp only [↓reduceIte] at hpair
              have h₁ :=
                (sat_iff_satSentence_of_isClosed hc₁ ((TraceAssign.empty AP V).update y t)).mp
                  hpair.1
              exact ⟨h₁, ⟨t, ht, hpair.2⟩⟩
            · rintro ⟨h₁, ⟨t, ht, h₂⟩⟩
              have hTne : T.Nonempty := ⟨t, ht⟩
              refine ⟨t, ht, (hsat' T hTne ((TraceAssign.empty AP V).update y t)).mpr ?_⟩
              simp only [↓reduceIte]
              exact ⟨(sat_iff_satSentence_of_isClosed hc₁ _).mpr h₁, h₂⟩
      | forallTrace π₂ ψ₂' =>
          obtain ⟨y, hy⟩ :=
            exists_fresh_var (ψ₁'.allVars_finite.union (forallTrace π₂ ψ₂').allVars_finite)
          have hy₁ : y ∉ ψ₁'.allVars := fun h ↦ hy (Or.inl h)
          obtain ⟨χ', huniv', hfv', hsat'⟩ :=
            exists_prenex_binop_nonempty true _ (substVar π₁ y ψ₁') (forallTrace π₂ ψ₂') le_rfl
          refine ⟨forallTrace y χ', ?_, ?_, fun T ↦ ?_⟩
          · apply hclose
            intro v hv
            rw [freeVars_forallTrace] at hv
            rcases hfv' hv.1 with h₁ | h₂
            · rcases freeVars_substVar_subset π₁ y ψ₁' h₁ with rfl | hmem
              · exact False.elim (hv.2 rfl)
              · exact Or.inl (by rw [freeVars_forallTrace]; exact hmem)
            · exact Or.inr h₂
          · intro hu₁ hu₂
            rw [isUniversal_forallTrace_iff] at hu₁ ⊢
            exact huniv' (isUniversal_substVar π₁ y hu₁) hu₂
          · rw [satSentence_iff, satSentence_iff (ψ := forallTrace π₁ ψ₁'), sat_forallTrace_iff]
            have halpha := sat_alpha_forallTrace (π := π₁) hy₁ T (TraceAssign.empty AP V)
            rw [sat_forallTrace_iff] at halpha
            rw [← halpha]
            constructor
            · intro hall
              refine ⟨fun t ht ↦ ?_, ?_⟩
              · have hpair := (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mp (hall t ht)
                simp only [↓reduceIte] at hpair
                exact hpair.1
              · by_cases hTne : T.Nonempty
                · obtain ⟨t₀, ht₀⟩ := hTne
                  have hpair :=
                    (hsat' T ⟨t₀, ht₀⟩ ((TraceAssign.empty AP V).update y t₀)).mp (hall t₀ ht₀)
                  simp only [↓reduceIte] at hpair
                  exact (sat_iff_satSentence_of_isClosed hc₂ _).mp hpair.2
                · rw [satSentence_iff, sat_forallTrace_iff]
                  intro t ht
                  exact False.elim (hTne ⟨t, ht⟩)
            · rintro ⟨h₁, h₂⟩ t ht
              refine (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mpr ?_
              simp only [↓reduceIte]
              exact ⟨h₁ t ht, (sat_iff_satSentence_of_isClosed hc₂ _).mpr h₂⟩

/-- Combining two closed `HyperLTL` sentences via disjunction into a single closed `HyperLTL`
sentence equivalent over **all** teams `T` (including `T = ∅`), preserving `IsUniversal`. -/
private theorem exists_closed_or [Infinite V] {ψ₁ ψ₂ : HyperLTL AP V}
    (hc₁ : ψ₁.IsClosed) (hc₂ : ψ₂.IsClosed) :
    ∃ χ : HyperLTL AP V,
      χ.IsClosed ∧
      (ψ₁.IsUniversal → ψ₂.IsUniversal → χ.IsUniversal) ∧
      ∀ T : Team AP, χ.satSentence T ↔ ψ₁.satSentence T ∨ ψ₂.satSentence T := by
  have hclose : ∀ {χ : HyperLTL AP V}, χ.freeVars ⊆ ψ₁.freeVars ∪ ψ₂.freeVars → χ.IsClosed := by
    intro χ hsub
    rw [isClosed_iff] at hc₁ hc₂ ⊢
    rw [hc₁, hc₂, Set.empty_union] at hsub
    exact Set.subset_empty_iff.mp hsub
  cases ψ₁ with
  | qf φ₁ => exact False.elim (not_isClosed_qf φ₁ hc₁)
  | forallTrace π₁ ψ₁' =>
      obtain ⟨y, hy⟩ := exists_fresh_var (ψ₁'.allVars_finite.union ψ₂.allVars_finite)
      have hy₁ : y ∉ ψ₁'.allVars := fun h ↦ hy (Or.inl h)
      obtain ⟨χ', huniv', hfv', hsat'⟩ :=
        exists_prenex_binop_nonempty false _ (substVar π₁ y ψ₁') ψ₂ le_rfl
      refine ⟨forallTrace y χ', ?_, ?_, fun T ↦ ?_⟩
      · apply hclose
        intro v hv
        rw [freeVars_forallTrace] at hv
        rcases hfv' hv.1 with h₁ | h₂
        · rcases freeVars_substVar_subset π₁ y ψ₁' h₁ with rfl | hmem
          · exact False.elim (hv.2 rfl)
          · exact Or.inl (by rw [freeVars_forallTrace]; exact hmem)
        · exact Or.inr h₂
      · intro hu₁ hu₂
        rw [isUniversal_forallTrace_iff] at hu₁ ⊢
        exact huniv' (isUniversal_substVar π₁ y hu₁) hu₂
      · rw [satSentence_iff, satSentence_iff (ψ := forallTrace π₁ ψ₁'), sat_forallTrace_iff]
        have halpha := sat_alpha_forallTrace (π := π₁) hy₁ T (TraceAssign.empty AP V)
        rw [sat_forallTrace_iff] at halpha
        rw [← halpha]
        constructor
        · intro hall
          by_cases h₂ : ψ₂.satSentence T
          · exact Or.inr h₂
          · left
            intro t ht
            have hor := (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mp (hall t ht)
            simp only [Bool.false_eq_true, ↓reduceIte] at hor
            exact hor.resolve_right fun h ↦ h₂ ((sat_iff_satSentence_of_isClosed hc₂ _).mp h)
        · rintro (h₁ | h₂) t ht
          · refine (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mpr ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Or.inl (h₁ t ht)
          · refine (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mpr ?_
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Or.inr ((sat_iff_satSentence_of_isClosed hc₂ _).mpr h₂)
  | existsTrace π₁ ψ₁' =>
      cases ψ₂ with
      | qf φ₂ => exact False.elim (not_isClosed_qf φ₂ hc₂)
      | forallTrace π₂ ψ₂' =>
          obtain ⟨y, hy⟩ :=
            exists_fresh_var ((existsTrace π₁ ψ₁').allVars_finite.union ψ₂'.allVars_finite)
          have hy₂ : y ∉ ψ₂'.allVars := fun h ↦ hy (Or.inr h)
          obtain ⟨χ', _, hfv', hsat'⟩ :=
            exists_prenex_binop_nonempty false _ (existsTrace π₁ ψ₁') (substVar π₂ y ψ₂') le_rfl
          refine ⟨forallTrace y χ', ?_,
            fun hu₁ _ ↦ False.elim (not_isUniversal_existsTrace _ _ hu₁), fun T ↦ ?_⟩
          · apply hclose
            intro v hv
            rw [freeVars_forallTrace] at hv
            rcases hfv' hv.1 with h₁ | h₂
            · exact Or.inl h₁
            · rcases freeVars_substVar_subset π₂ y ψ₂' h₂ with rfl | hmem
              · exact False.elim (hv.2 rfl)
              · exact Or.inr (by rw [freeVars_forallTrace]; exact hmem)
          · rw [satSentence_iff, satSentence_iff (ψ := forallTrace π₂ ψ₂'), sat_forallTrace_iff]
            have halpha := sat_alpha_forallTrace (π := π₂) hy₂ T (TraceAssign.empty AP V)
            rw [sat_forallTrace_iff] at halpha
            rw [← halpha]
            constructor
            · intro hall
              by_cases h₁ : (existsTrace π₁ ψ₁').satSentence T
              · exact Or.inl h₁
              · right
                intro t ht
                have hor := (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mp (hall t ht)
                simp only [Bool.false_eq_true, ↓reduceIte] at hor
                exact hor.resolve_left fun h ↦ h₁ ((sat_iff_satSentence_of_isClosed hc₁ _).mp h)
            · rintro (h₁ | h₂) t ht
              · refine (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mpr ?_
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inl ((sat_iff_satSentence_of_isClosed hc₁ _).mpr h₁)
              · refine (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mpr ?_
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inr (h₂ t ht)
      | existsTrace π₂ ψ₂' =>
          obtain ⟨y, hy⟩ :=
            exists_fresh_var (ψ₁'.allVars_finite.union (existsTrace π₂ ψ₂').allVars_finite)
          have hy₁ : y ∉ ψ₁'.allVars := fun h ↦ hy (Or.inl h)
          obtain ⟨χ', _, hfv', hsat'⟩ :=
            exists_prenex_binop_nonempty false _ (substVar π₁ y ψ₁') (existsTrace π₂ ψ₂') le_rfl
          refine ⟨existsTrace y χ', ?_,
            fun hu₁ _ ↦ False.elim (not_isUniversal_existsTrace _ _ hu₁), fun T ↦ ?_⟩
          · apply hclose
            intro v hv
            rw [freeVars_existsTrace] at hv
            rcases hfv' hv.1 with h₁ | h₂
            · rcases freeVars_substVar_subset π₁ y ψ₁' h₁ with rfl | hmem
              · exact False.elim (hv.2 rfl)
              · exact Or.inl (by rw [freeVars_existsTrace]; exact hmem)
            · exact Or.inr h₂
          · rw [satSentence_iff, satSentence_iff (ψ := existsTrace π₁ ψ₁'), sat_existsTrace_iff]
            have halpha := sat_alpha_existsTrace (π := π₁) hy₁ T (TraceAssign.empty AP V)
            rw [sat_existsTrace_iff] at halpha
            rw [← halpha]
            constructor
            · rintro ⟨t, ht, hχ'⟩
              have hor := (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mp hχ'
              simp only [Bool.false_eq_true, ↓reduceIte] at hor
              rcases hor with h₁ | h₂
              · exact Or.inl ⟨t, ht, h₁⟩
              · exact Or.inr ((sat_iff_satSentence_of_isClosed hc₂ _).mp h₂)
            · rintro (⟨t, ht, h₁⟩ | h₂)
              · refine ⟨t, ht, (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mpr ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inl h₁
              · rw [satSentence_iff, sat_existsTrace_iff] at h₂
                obtain ⟨t, ht, h₂'⟩ := h₂
                have h₂sat : (existsTrace π₂ ψ₂').satSentence T :=
                  (satSentence_iff T _).mpr ((sat_existsTrace_iff T _ π₂ ψ₂').mpr ⟨t, ht, h₂'⟩)
                refine ⟨t, ht, (hsat' T ⟨t, ht⟩ ((TraceAssign.empty AP V).update y t)).mpr ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inr ((sat_iff_satSentence_of_isClosed hc₂ _).mpr h₂sat)

/-! ## Propositions 2 and 3: Sharp Repairs and Counterexamples -/

/-- Proposition 2 (sentence formulation, `prop:pbcforallhyltl=hyltl`, `main.tex:1168-1215`):
over **all** teams `T` (including `T = ∅`), the positive Boolean closure of closed
`∀*HyperLTL` sentences is expressively equivalent to closed `∀*HyperLTL` sentences. -/
theorem pbc_forallStarHyperLTL_equiv_sentences [Infinite V] :
    LogicEquiv (Team AP)
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      (fun T ψ ↦ ψ.satSentence T)
      (PosBoolClosure.AllAtoms fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsUniversal)
      (fun ψ : HyperLTL AP V ↦ ψ.IsClosed ∧ ψ.IsUniversal) := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · intro Φ hΦ
    induction Φ with
    | atom ψ =>
        exact ⟨ψ, (PosBoolClosure.allAtoms_atom _ ψ).mp hΦ,
          fun _ ↦ PosBoolClosure.eval_atom _ _⟩
    | and Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (PosBoolClosure.allAtoms_and_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, ⟨hc₁, hu₁⟩, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, ⟨hc₂, hu₂⟩, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, hcχ, huχ, heqχ⟩ := exists_closed_and hc₁ hc₂
        refine ⟨χ, ⟨hcχ, huχ hu₁ hu₂⟩, fun T ↦ ?_⟩
        rw [PosBoolClosure.eval_and, heq₁ T, heq₂ T, heqχ T]
    | or Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (PosBoolClosure.allAtoms_or_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, ⟨hc₁, hu₁⟩, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, ⟨hc₂, hu₂⟩, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, hcχ, huχ, heqχ⟩ := exists_closed_or hc₁ hc₂
        refine ⟨χ, ⟨hcχ, huχ hu₁ hu₂⟩, fun T ↦ ?_⟩
        rw [PosBoolClosure.eval_or, heq₁ T, heq₂ T, heqχ T]
  · intro ψ hψ
    exact ⟨PosBoolClosure.atom ψ, (PosBoolClosure.allAtoms_atom _ ψ).mpr hψ,
      fun _ ↦ (PosBoolClosure.eval_atom _ _).symm⟩

/-- Proposition 2 (nonempty-team open-formula formulation, `prop:pbcforallhyltl=hyltl`,
`main.tex:1168-1215`): over all **nonempty** teams `T` and arbitrary trace assignments `ρ`,
`PBC(∀*HyperLTL) ≡ ∀*HyperLTL` even for open formulae. -/
theorem pbc_forallStarHyperLTL_equiv_nonempty [Infinite V] :
    LogicEquiv ({ T : Team AP // T.Nonempty } × TraceAssign AP V)
      (fun m Φ ↦ Φ.eval (fun ψ ↦ ψ.sat m.1.val m.2))
      (fun m ψ ↦ ψ.sat m.1.val m.2)
      (PosBoolClosure.AllAtoms (fun ψ : HyperLTL AP V ↦ ψ.IsUniversal))
      (fun ψ : HyperLTL AP V ↦ ψ.IsUniversal) := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · intro Φ hΦ
    induction Φ with
    | atom ψ =>
        exact ⟨ψ, (PosBoolClosure.allAtoms_atom _ ψ).mp hΦ,
          fun _ ↦ PosBoolClosure.eval_atom _ _⟩
    | and Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (PosBoolClosure.allAtoms_and_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, hu₁, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, hu₂, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, huχ, _, hsatχ⟩ := exists_prenex_binop_nonempty true _ ψ₁ ψ₂ le_rfl
        refine ⟨χ, huχ hu₁ hu₂, fun m ↦ ?_⟩
        rw [PosBoolClosure.eval_and, heq₁ m, heq₂ m, hsatχ m.1.val m.1.property m.2]
        simp
    | or Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (PosBoolClosure.allAtoms_or_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, hu₁, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, hu₂, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, huχ, _, hsatχ⟩ := exists_prenex_binop_nonempty false _ ψ₁ ψ₂ le_rfl
        refine ⟨χ, huχ hu₁ hu₂, fun m ↦ ?_⟩
        rw [PosBoolClosure.eval_or, heq₁ m, heq₂ m, hsatχ m.1.val m.1.property m.2]
        simp
  · intro ψ hψ
    exact ⟨PosBoolClosure.atom ψ, (PosBoolClosure.allAtoms_atom _ ψ).mpr hψ,
      fun _ ↦ (PosBoolClosure.eval_atom _ _).symm⟩

/-- Proposition 3 (sentence formulation, `main.tex:1269-1271`): over **all** teams `T`
(including `T = ∅`), the Boolean closure of closed `HyperLTL` sentences is expressively
equivalent to closed `HyperLTL` sentences. -/
theorem bc_hyperLTL_equiv_sentences [Infinite V] :
    LogicEquiv (Team AP)
      (fun T Φ ↦ Φ.eval (fun ψ ↦ ψ.satSentence T))
      (fun T ψ ↦ ψ.satSentence T)
      (BoolClosure.AllAtoms (fun ψ : HyperLTL AP V ↦ ψ.IsClosed))
      (fun ψ : HyperLTL AP V ↦ ψ.IsClosed) := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · intro Φ hΦ
    induction Φ with
    | atom ψ =>
        exact ⟨ψ, (BoolClosure.allAtoms_atom _ ψ).mp hΦ,
          fun _ ↦ BoolClosure.eval_atom _ _⟩
    | neg Φ ih =>
        obtain ⟨ψ, hc, heq⟩ := ih ((BoolClosure.allAtoms_neg_iff _ Φ).mp hΦ)
        refine ⟨ψ.dual, hc.dual, fun T ↦ ?_⟩
        rw [BoolClosure.eval_neg, heq T, satSentence_iff, satSentence_iff, sat_dual]
    | and Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_and_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, hc₁, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, hc₂, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, hcχ, _, heqχ⟩ := exists_closed_and hc₁ hc₂
        refine ⟨χ, hcχ, fun T ↦ ?_⟩
        rw [BoolClosure.eval_and, heq₁ T, heq₂ T, heqχ T]
    | or Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_or_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, hc₁, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, hc₂, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, hcχ, _, heqχ⟩ := exists_closed_or hc₁ hc₂
        refine ⟨χ, hcχ, fun T ↦ ?_⟩
        rw [BoolClosure.eval_or, heq₁ T, heq₂ T, heqχ T]
  · intro ψ hψ
    exact ⟨BoolClosure.atom ψ, (BoolClosure.allAtoms_atom _ ψ).mpr hψ,
      fun _ ↦ (BoolClosure.eval_atom _ _).symm⟩

/-- Proposition 3 (nonempty-team open-formula formulation, `main.tex:1269-1271`): over all
**nonempty** teams `T` and arbitrary trace assignments `ρ`, `BC(HyperLTL) ≡ HyperLTL` even
for open formulae. -/
theorem bc_hyperLTL_equiv_nonempty [Infinite V] :
    LogicEquiv ({ T : Team AP // T.Nonempty } × TraceAssign AP V)
      (fun m Φ ↦ Φ.eval (fun ψ ↦ ψ.sat m.1.val m.2))
      (fun m ψ ↦ ψ.sat m.1.val m.2)
      (BoolClosure.AllAtoms (fun _ : HyperLTL AP V ↦ True))
      (fun _ : HyperLTL AP V ↦ True) := by
  rw [logicEquiv_iff, logicLe_iff, logicLe_iff]
  constructor
  · intro Φ hΦ
    induction Φ with
    | atom ψ =>
        exact ⟨ψ, trivial, fun _ ↦ BoolClosure.eval_atom _ _⟩
    | neg Φ ih =>
        obtain ⟨ψ, _, heq⟩ := ih ((BoolClosure.allAtoms_neg_iff _ Φ).mp hΦ)
        refine ⟨ψ.dual, trivial, fun m ↦ ?_⟩
        rw [BoolClosure.eval_neg, heq m, sat_dual]
    | and Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_and_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, _, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, _, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, _, _, hsatχ⟩ := exists_prenex_binop_nonempty true _ ψ₁ ψ₂ le_rfl
        refine ⟨χ, trivial, fun m ↦ ?_⟩
        rw [BoolClosure.eval_and, heq₁ m, heq₂ m, hsatχ m.1.val m.1.property m.2]
        simp
    | or Φ Ψ ihΦ ihΨ =>
        obtain ⟨h₁, h₂⟩ := (BoolClosure.allAtoms_or_iff _ Φ Ψ).mp hΦ
        obtain ⟨ψ₁, _, heq₁⟩ := ihΦ h₁
        obtain ⟨ψ₂, _, heq₂⟩ := ihΨ h₂
        obtain ⟨χ, _, _, hsatχ⟩ := exists_prenex_binop_nonempty false _ ψ₁ ψ₂ le_rfl
        refine ⟨χ, trivial, fun m ↦ ?_⟩
        rw [BoolClosure.eval_or, heq₁ m, heq₂ m, hsatχ m.1.val m.1.property m.2]
        simp
  · intro ψ _
    exact ⟨BoolClosure.atom ψ, (BoolClosure.allAtoms_atom _ ψ).mpr trivial,
      fun _ ↦ (BoolClosure.eval_atom _ _).symm⟩

/-- Counterexample showing why open formulae over possibly empty teams break both
Proposition 2 (`prop:pbcforallhyltl=hyltl`, `main.tex:1168-1215`) and Proposition 3
(`main.tex:1269-1271`): the `PBC(∀*HyperLTL)` formula `(∀π. a_π) ∧ a_π` is not equivalent to
any `HyperLTL` formula over all `(T, ρ)` pairs when `T = ∅` is permitted. -/
theorem not_pbc_forallStarHyperLTL_le_open_emptyTeam [Nonempty AP] [Nonempty V] :
    ¬ LogicLe (Team AP × TraceAssign AP V)
        (fun m Φ ↦ Φ.eval (fun ψ ↦ ψ.sat m.1 m.2))
        (fun m ψ ↦ ψ.sat m.1 m.2)
        (PosBoolClosure.AllAtoms (fun ψ : HyperLTL AP V ↦ ψ.IsUniversal))
        (fun _ : HyperLTL AP V ↦ True) := by
  rw [logicLe_iff]
  intro hle
  obtain ⟨a⟩ := ‹Nonempty AP›
  obtain ⟨π⟩ := ‹Nonempty V›
  let Φ : PosBoolClosure (HyperLTL AP V) :=
    PosBoolClosure.and (.atom (.forallTrace π (.qf (.atom a π)))) (.atom (.qf (.atom a π)))
  have hΦ : Φ.AllAtoms (fun ψ : HyperLTL AP V ↦ ψ.IsUniversal) :=
    (PosBoolClosure.allAtoms_and_iff _ _ _).mpr
      ⟨(PosBoolClosure.allAtoms_atom _ _).mpr
          ((isUniversal_forallTrace_iff π _).mpr (isUniversal_qf _)),
        (PosBoolClosure.allAtoms_atom _ _).mpr (isUniversal_qf _)⟩
  obtain ⟨χ, _, heq⟩ := hle Φ hΦ
  let tPos : Trace AP := Cslib.ωSequence.const {a}
  let tNeg : Trace AP := Cslib.ωSequence.const ∅
  let ρPos : TraceAssign AP V := fun _ ↦ tPos
  let ρNeg : TraceAssign AP V := fun _ ↦ tNeg
  cases χ with
  | qf φ =>
      have h1 : Φ.eval (fun ψ ↦ ψ.sat {tPos} ρPos) := by
        rw [PosBoolClosure.eval_and, PosBoolClosure.eval_atom, PosBoolClosure.eval_atom,
          sat_forallTrace_iff, sat_qf_iff, HyperLTLQF.sat_atom_iff]
        refine ⟨fun t ht ↦ ?_, Set.mem_singleton a⟩
        rw [Set.mem_singleton_iff.mp ht, sat_qf_iff, HyperLTLQF.sat_atom_iff,
          TraceAssign.update_same]
        exact Set.mem_singleton a
      have h2 : ¬ Φ.eval (fun ψ ↦ ψ.sat {tNeg} ρPos) := by
        rw [PosBoolClosure.eval_and, PosBoolClosure.eval_atom, sat_forallTrace_iff]
        rintro ⟨hall, _⟩
        have hmem := hall tNeg (Set.mem_singleton tNeg)
        rw [sat_qf_iff, HyperLTLQF.sat_atom_iff, TraceAssign.update_same] at hmem
        exact Set.notMem_empty a hmem
      have hφ1 : φ.sat ρPos := (sat_qf_iff {tPos} ρPos φ).mp ((heq ({tPos}, ρPos)).mp h1)
      exact h2 ((heq ({tNeg}, ρPos)).mpr ((sat_qf_iff {tNeg} ρPos φ).mpr hφ1))
  | forallTrace v χ' =>
      have hχ : (forallTrace v χ').sat ∅ ρNeg :=
        (sat_forallTrace_iff ∅ ρNeg v χ').mpr fun _ ht ↦ False.elim ht
      have hΦneg := (heq (∅, ρNeg)).mpr hχ
      rw [PosBoolClosure.eval_and, PosBoolClosure.eval_atom, PosBoolClosure.eval_atom,
        sat_qf_iff, HyperLTLQF.sat_atom_iff] at hΦneg
      exact Set.notMem_empty a hΦneg.2
  | existsTrace v χ' =>
      have hΦpos : Φ.eval (fun ψ ↦ ψ.sat ∅ ρPos) := by
        rw [PosBoolClosure.eval_and, PosBoolClosure.eval_atom, PosBoolClosure.eval_atom,
          sat_forallTrace_iff, sat_qf_iff, HyperLTLQF.sat_atom_iff]
        exact ⟨fun _ ht ↦ False.elim ht, Set.mem_singleton a⟩
      obtain ⟨_, ht, _⟩ := (sat_existsTrace_iff ∅ ρPos v χ').mp ((heq (∅, ρPos)).mp hΦpos)
      exact False.elim ht

/-- Counterexample for the open-formula all-teams reading of Proposition 3
(`main.tex:1269-1271`): `BC(HyperLTL)` is not contained in `HyperLTL` over arbitrary
(possibly empty) teams and open formulae. -/
theorem not_bc_hyperLTL_le_open_emptyTeam [Nonempty AP] [Nonempty V] :
    ¬ LogicLe (Team AP × TraceAssign AP V)
        (fun m Φ ↦ Φ.eval (fun ψ ↦ ψ.sat m.1 m.2))
        (fun m ψ ↦ ψ.sat m.1 m.2)
        (BoolClosure.AllAtoms (fun _ : HyperLTL AP V ↦ True))
        (fun _ : HyperLTL AP V ↦ True) := by
  rw [logicLe_iff]
  intro hle
  apply not_pbc_forallStarHyperLTL_le_open_emptyTeam (AP := AP) (V := V)
  rw [logicLe_iff]
  intro Φ hΦ
  have hall : (BoolClosure.ofPos Φ).AllAtoms (fun _ : HyperLTL AP V ↦ True) :=
    BoolClosure.allAtoms_ofPos.mpr (hΦ.mono fun _ _ ↦ trivial)
  obtain ⟨χ, _, heq⟩ := hle (BoolClosure.ofPos Φ) hall
  refine ⟨χ, trivial, fun m ↦ ?_⟩
  rw [← BoolClosure.eval_ofPos]
  exact heq m

end HyperLTL

end Papers.arxiv_2406_04833
