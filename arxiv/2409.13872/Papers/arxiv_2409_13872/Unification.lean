module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Liam Verter, Tomas Petricek, "Don't
   Call Us, We'll Call You: Towards Mixed-Initiative Interactive Proof Assistants for
   Programming Language Theory", arXiv:2409.13872, https://arxiv.org/abs/2409.13872. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics

/-!
# First-Order Term Unification with Rigid and Flexible Variables (Section 3)

Implements Robinson's first-order term unification algorithm with occurs check over
`FirstOrder.Language.Term (α ⊕ ℕ)`, where `Sum.inl a` represents a rigid eigen-variable and
`Sum.inr x` represents a flexible unification metavariable as used in the search strategy of
Section 3 (`main.tex:486–508`) of Verter and Petricek (`arXiv:2409.13872`).

## Main definitions

- `Papers.arxiv_2409_13872.Subst`: triangular substitution list mapping metavariables to terms.
- `Papers.arxiv_2409_13872.applySubst`: applies a substitution to a term, preserving rigid
  variables.
- `Papers.arxiv_2409_13872.unifyFuel`: fuel-bounded first-order unification with occurs check.
- `Papers.arxiv_2409_13872.groundTerm`: grounds all unification metavariables into rigid terms.

## Main results

- `Papers.arxiv_2409_13872.unifyFuel_sound`: every returned substitution unifies all input
  term equations.
- `Papers.arxiv_2409_13872.unifyFuel_mgu`: every returned substitution is a most general
  unifier (any unifier factors through it).
- `Papers.arxiv_2409_13872.unifyFuel_rigid_func_none`: rigid eigen-variables cannot unify
  with function applications (the mechanism causing search to halt on `S(m₁), S(m₂)` in
  Section 2.4).
-/

public section

namespace Papers.arxiv_2409_13872

open FirstOrder FirstOrder.Language

section Unification

universe u v w

variable {L : Language.{u, v}} {α : Type w}

/-- Substitution composition lemma for `FirstOrder.Language.Term.subst`. -/
theorem term_subst_comp {β γ : Type*} (t : L.Term α) (f : α → L.Term β) (g : β → L.Term γ) :
    (t.subst f).subst g = t.subst (fun a => (f a).subst g) := by
  induction t with
  | var a => rfl
  | func fn ts ih =>
      simp only [Term.subst]
      congr 1
      funext i
      exact ih i

/-- Identity substitution on `FirstOrder.Language.Term`. -/
theorem term_subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t with
  | var a => rfl
  | func fn ts ih =>
      simp only [Term.subst]
      congr 1
      funext i
      exact ih i

/-- `Term.relabel` agrees with `Term.subst` composed with `Term.var`. -/
theorem term_relabel_eq_subst {β : Type*} (f : α → β) (t : L.Term α) :
    t.relabel f = t.subst (fun a => Term.var (f a)) := by
  induction t with
  | var a => rfl
  | func fn ts ih =>
      simp only [Term.relabel, Term.subst]
      congr 1
      funext i
      exact ih i

/-- Computable occurs check for flexible metavariable `x : ℕ` in a term over `α ⊕ ℕ`. -/
@[expose] def metaOccurs (x : ℕ) : L.Term (α ⊕ ℕ) → Bool
  | .var (.inl _) => false
  | .var (.inr y) => y == x
  | .func (l := l) _ ts => (List.finRange l).any fun i => metaOccurs x (ts i)

@[simp]
theorem metaOccurs_var_inl (x : ℕ) (a : α) :
    metaOccurs (L := L) x (.var (.inl a)) = false := rfl

@[simp]
theorem metaOccurs_var_inr (x y : ℕ) :
    metaOccurs (L := L) (α := α) x (.var (.inr y)) = (y == x) := rfl

@[simp]
theorem metaOccurs_func {l : ℕ} (x : ℕ) (f : L.Functions l) (ts : Fin l → L.Term (α ⊕ ℕ)) :
    metaOccurs x (.func f ts) = (List.finRange l).any (fun i => metaOccurs x (ts i)) := rfl

/-- Computable occurrence check for rigid variable `a : α` in a term over `α ⊕ ℕ`. -/
@[expose] def rigidOccurs [DecidableEq α] (a : α) : L.Term (α ⊕ ℕ) → Bool
  | .var (.inl b) => decide (b = a)
  | .var (.inr _) => false
  | .func (l := l) _ ts => (List.finRange l).any fun i => rigidOccurs a (ts i)

@[simp]
theorem rigidOccurs_var_inl [DecidableEq α] (a b : α) :
    rigidOccurs (L := L) a (.var (.inl b)) = decide (b = a) := rfl

@[simp]
theorem rigidOccurs_var_inr [DecidableEq α] (a : α) (y : ℕ) :
    rigidOccurs (L := L) a (.var (.inr y)) = false := rfl

@[simp]
theorem rigidOccurs_func [DecidableEq α] {l : ℕ} (a : α) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ ℕ)) :
    rigidOccurs a (.func f ts) = (List.finRange l).any (fun i => rigidOccurs a (ts i)) := rfl

/-- Computable maximum metavariable index bound (returns a number strictly greater than every
metavariable occurring in the term). -/
@[expose] def nextMetaOfTerm : L.Term (α ⊕ ℕ) → ℕ
  | .var (.inl _) => 0
  | .var (.inr y) => y + 1
  | .func (l := l) _ ts =>
      (List.finRange l).foldl (fun acc i => max acc (nextMetaOfTerm (ts i))) 0

/-- Single-metavariable substitution replacing `.var (.inr x)` by `s`, fixing rigid variables. -/
@[expose] def applySingle (x : ℕ) (s : L.Term (α ⊕ ℕ)) (t : L.Term (α ⊕ ℕ)) :
    L.Term (α ⊕ ℕ) :=
  t.subst fun
    | .inl a => .var (.inl a)
    | .inr y => if y = x then s else .var (.inr y)

@[simp]
theorem applySingle_var_inl (x : ℕ) (s : L.Term (α ⊕ ℕ)) (a : α) :
    applySingle x s (.var (.inl a)) = .var (.inl a) := rfl

@[simp]
theorem applySingle_var_inr_self (x : ℕ) (s : L.Term (α ⊕ ℕ)) :
    applySingle x s (.var (.inr x)) = s := by
  simp [applySingle]

theorem applySingle_var_inr_of_ne {x y : ℕ} (h : y ≠ x) (s : L.Term (α ⊕ ℕ)) :
    applySingle x s (.var (.inr y)) = .var (.inr y) := by
  simp [applySingle, h]

@[simp]
theorem applySingle_func {l : ℕ} (x : ℕ) (s : L.Term (α ⊕ ℕ)) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ ℕ)) :
    applySingle x s (.func f ts) = .func f (fun i => applySingle x s (ts i)) := rfl

/-- If metavariable `x` does not occur in `t`, then `applySingle x s t = t`. -/
theorem applySingle_of_metaOccurs_false {x : ℕ} {s t : L.Term (α ⊕ ℕ)}
    (h : metaOccurs x t = false) : applySingle x s t = t := by
  induction t with
  | var v =>
      cases v with
      | inl a => rfl
      | inr y =>
          simp only [metaOccurs, beq_eq_false_iff_ne] at h
          simp [applySingle, h]
  | func f ts ih =>
      simp only [metaOccurs, List.any_eq_false] at h
      simp only [applySingle_func]
      congr 1
      funext i
      exact ih i (by simpa using h i (List.mem_finRange i))

/-- A triangular first-order substitution over metavariables `ℕ`. -/
abbrev Subst (L : Language.{u, v}) (α : Type w) := List (ℕ × L.Term (α ⊕ ℕ))

/-- Sequentially applies a triangular substitution `σ` to a term. -/
@[expose] def applySubst : Subst L α → L.Term (α ⊕ ℕ) → L.Term (α ⊕ ℕ)
  | [], t => t
  | (x, s) :: σ, t => applySubst σ (applySingle x s t)

@[simp]
theorem applySubst_nil (t : L.Term (α ⊕ ℕ)) : applySubst [] t = t := rfl

@[simp]
theorem applySubst_cons (x : ℕ) (s : L.Term (α ⊕ ℕ)) (σ : Subst L α) (t : L.Term (α ⊕ ℕ)) :
    applySubst ((x, s) :: σ) t = applySubst σ (applySingle x s t) := rfl

@[simp]
theorem applySubst_append (σ₁ σ₂ : Subst L α) (t : L.Term (α ⊕ ℕ)) :
    applySubst (σ₁ ++ σ₂) t = applySubst σ₂ (applySubst σ₁ t) := by
  induction σ₁ generalizing t with
  | nil => rfl
  | cons p σ₁ ih =>
      cases p with
      | mk x s => exact ih (applySingle x s t)

@[simp]
theorem applySubst_var_inl (σ : Subst L α) (a : α) :
    applySubst σ (.var (.inl a)) = .var (.inl a) := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
      cases p with
      | mk x s => exact ih

@[simp]
theorem applySubst_func {l : ℕ} (σ : Subst L α) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ ℕ)) :
    applySubst σ (.func f ts) = .func f (fun i => applySubst σ (ts i)) := by
  induction σ generalizing ts with
  | nil => rfl
  | cons p σ ih =>
      cases p with
      | mk x s => exact ih (fun i => applySingle x s (ts i))

/-- Simultaneous metavariable substitution fixing rigid variables. -/
@[expose] def substMeta (τ : ℕ → L.Term (α ⊕ ℕ)) (t : L.Term (α ⊕ ℕ)) : L.Term (α ⊕ ℕ) :=
  t.subst (Sum.elim (fun a => .var (.inl a)) τ)

@[simp]
theorem substMeta_var_inl (τ : ℕ → L.Term (α ⊕ ℕ)) (a : α) :
    substMeta τ (.var (.inl a)) = .var (.inl a) := rfl

@[simp]
theorem substMeta_var_inr (τ : ℕ → L.Term (α ⊕ ℕ)) (x : ℕ) :
    substMeta τ (.var (.inr x)) = τ x := rfl

@[simp]
theorem substMeta_func {l : ℕ} (τ : ℕ → L.Term (α ⊕ ℕ)) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ ℕ)) :
    substMeta τ (.func f ts) = .func f (fun i => substMeta τ (ts i)) := rfl

/-- `substMeta` expressed directly via `FirstOrder.Language.Term.subst`. -/
theorem substMeta_eq_subst (τ : ℕ → L.Term (α ⊕ ℕ)) (t : L.Term (α ⊕ ℕ)) :
    substMeta τ t = t.subst (Sum.elim (fun a => .var (.inl a)) τ) := rfl

/-- Triangular substitution acts as a simultaneous substitution on metavariables. -/
theorem applySubst_eq_substMeta (σ : Subst L α) (t : L.Term (α ⊕ ℕ)) :
    applySubst σ t = substMeta (fun x => applySubst σ (.var (.inr x))) t := by
  induction σ generalizing t with
  | nil =>
      symm
      have hfn :
          Sum.elim (fun a : α => (Term.var (Sum.inl a) : L.Term (α ⊕ ℕ)))
            (fun x : ℕ => Term.var (Sum.inr x)) = Term.var := by
        funext v
        cases v <;> rfl
      simp only [substMeta, applySubst_nil, hfn]
      exact term_subst_var t
  | cons p σ ih =>
      cases p with
      | mk x s =>
          rw [applySubst_cons, ih (applySingle x s t)]
          simp only [substMeta, applySingle, term_subst_comp]
          congr 1
          funext v
          cases v with
          | inl a => simp
          | inr y =>
              by_cases hy : y = x
              · subst hy
                simp [applySubst_cons, ih s, substMeta]
              · simp [hy, applySubst_cons, applySingle_var_inr_of_ne hy]

/-- Grounds all unification metavariables via `g : ℕ → L.Term α`. -/
@[expose] def groundTerm (g : ℕ → L.Term α) (t : L.Term (α ⊕ ℕ)) : L.Term α :=
  t.subst (Sum.elim Term.var g)

@[simp]
theorem groundTerm_var_inl (g : ℕ → L.Term α) (a : α) :
    groundTerm g (.var (.inl a)) = .var a := rfl

@[simp]
theorem groundTerm_var_inr (g : ℕ → L.Term α) (x : ℕ) :
    groundTerm g (.var (.inr x)) = g x := rfl

@[simp]
theorem groundTerm_func {l : ℕ} (g : ℕ → L.Term α) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ ℕ)) :
    groundTerm g (.func f ts) = .func f (fun i => groundTerm g (ts i)) := rfl

/-- Grounding after `applySubst σ` equals grounding directly with the composed map. -/
theorem groundTerm_applySubst (g : ℕ → L.Term α) (σ : Subst L α) (t : L.Term (α ⊕ ℕ)) :
    groundTerm g (applySubst σ t) =
      groundTerm (fun x => groundTerm g (applySubst σ (.var (.inr x)))) t := by
  rw [applySubst_eq_substMeta]
  simp only [groundTerm, substMeta, term_subst_comp]
  congr 1
  funext v
  cases v <;> rfl

/-- Semantic realization of `groundTerm g t` in any `L`-structure `M`. -/
theorem realize_groundTerm {M : Type*} [L.Structure M] (v : α → M)
    (g : ℕ → L.Term α) (t : L.Term (α ⊕ ℕ)) :
    (groundTerm g t).realize v = t.realize (Sum.elim v (fun x => (g x).realize v)) := by
  simp only [groundTerm, Term.realize_subst]
  congr 1
  funext a
  cases a <;> rfl

/-- If `rigidOccurs a t = false`, then `a` is not in `t.varFinsetLeft`. -/
theorem not_mem_varFinsetLeft_of_rigidOccurs_false [DecidableEq α] {a : α}
    {t : L.Term (α ⊕ ℕ)} (h : rigidOccurs a t = false) :
    a ∉ t.varFinsetLeft := by
  induction t with
  | var v =>
      cases v with
      | inl b =>
          simp only [rigidOccurs, decide_eq_false_iff_not] at h
          simp [Term.varFinsetLeft, Ne.symm h]
      | inr _ => simp [Term.varFinsetLeft]
  | func f ts ih =>
      simp only [rigidOccurs, List.any_eq_false] at h
      simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      intro i
      exact ih i (by simpa using h i (List.mem_finRange i))

/-- If `a` does not occur rigidly in `t` and does not occur in any `g x` for metavariables `x`
occurring in `t`, then `a ∉ (groundTerm g t).varFinset`. -/
theorem not_mem_varFinset_groundTerm [DecidableEq α] {a : α} {g : ℕ → L.Term α}
    {t : L.Term (α ⊕ ℕ)} (hrig : rigidOccurs a t = false)
    (hg : ∀ x, metaOccurs x t = true → a ∉ (g x).varFinset) :
    a ∉ (groundTerm g t).varFinset := by
  induction t with
  | var v =>
      cases v with
      | inl b =>
          simp only [rigidOccurs, decide_eq_false_iff_not] at hrig
          simp [groundTerm, Term.varFinset, Ne.symm hrig]
      | inr x =>
          exact hg x (by simp [metaOccurs])
  | func f ts ih =>
      simp only [rigidOccurs, List.any_eq_false] at hrig
      simp only [groundTerm_func, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
        not_exists]
      intro i
      refine ih i (by simpa using hrig i (List.mem_finRange i)) ?_
      intro x hx
      refine hg x ?_
      simp only [metaOccurs, List.any_eq_true]
      exact ⟨i, List.mem_finRange i, hx⟩

/-- Fuel-bounded Robinson first-order unification over `L.Term (α ⊕ ℕ)` with occurs check. -/
@[expose] def unifyFuel [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] :
    ℕ → List (L.Term (α ⊕ ℕ) × L.Term (α ⊕ ℕ)) → Option (Subst L α)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, (t₁, t₂) :: rest =>
      if t₁ = t₂ then
        unifyFuel fuel rest
      else
        match t₁, t₂ with
        | .var (.inr x), s =>
            if metaOccurs x s then none
            else
              let rest' := rest.map fun p => (applySingle x s p.1, applySingle x s p.2)
              match unifyFuel fuel rest' with
              | none => none
              | some σ => some ((x, s) :: σ)
        | s, .var (.inr x) =>
            if metaOccurs x s then none
            else
              let rest' := rest.map fun p => (applySingle x s p.1, applySingle x s p.2)
              match unifyFuel fuel rest' with
              | none => none
              | some σ => some ((x, s) :: σ)
        | .func (l := l₁) f₁ ts₁, .func (l := l₂) f₂ ts₂ =>
            if h : l₁ = l₂ then
              if h ▸ f₁ = f₂ then
                let argEqs := (List.finRange l₁).map fun i => (ts₁ i, ts₂ (Fin.cast h i))
                unifyFuel fuel (argEqs ++ rest)
              else none
            else none
        | _, _ => none

/-- Unify a single pair of terms with fuel `fuel`. -/
@[expose] def unifyTerm [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (fuel : ℕ) (t₁ t₂ : L.Term (α ⊕ ℕ)) : Option (Subst L α) :=
  unifyFuel fuel [(t₁, t₂)]

/-- Zero-fuel unification always returns `none`. -/
@[simp]
theorem unifyFuel_zero [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (eqs : List (L.Term (α ⊕ ℕ) × L.Term (α ⊕ ℕ))) :
    unifyFuel 0 eqs = none := rfl

/-- Empty equation list with positive fuel succeeds with the empty substitution. -/
@[simp]
theorem unifyFuel_succ_nil [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] (fuel : ℕ) :
    unifyFuel (L := L) (α := α) (fuel + 1) [] = some [] := rfl

/-- Step characterization of `unifyFuel` on a nonempty equation list. -/
theorem unifyFuel_succ_cons [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (fuel : ℕ) (t₁ t₂ : L.Term (α ⊕ ℕ)) (rest : List (L.Term (α ⊕ ℕ) × L.Term (α ⊕ ℕ))) :
    unifyFuel (fuel + 1) ((t₁, t₂) :: rest) =
      if t₁ = t₂ then unifyFuel fuel rest
      else match t₁, t₂ with
        | .var (.inr x), s =>
            if metaOccurs x s then none
            else match unifyFuel fuel
                (rest.map fun p => (applySingle x s p.1, applySingle x s p.2)) with
              | none => none
              | some σ => some ((x, s) :: σ)
        | s, .var (.inr x) =>
            if metaOccurs x s then none
            else match unifyFuel fuel
                (rest.map fun p => (applySingle x s p.1, applySingle x s p.2)) with
              | none => none
              | some σ => some ((x, s) :: σ)
        | .func (l := l₁) f₁ ts₁, .func (l := l₂) f₂ ts₂ =>
            if h : l₁ = l₂ then
              if h ▸ f₁ = f₂ then
                unifyFuel fuel
                  (((List.finRange l₁).map fun i => (ts₁ i, ts₂ (Fin.cast h i))) ++ rest)
              else none
            else none
        | _, _ => none := rfl

/-- **Soundness of Robinson unification**: every substitution returned by `unifyFuel` unifies
every equation in the input list. -/
theorem unifyFuel_sound [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] :
    ∀ {fuel : ℕ} {eqs : List (L.Term (α ⊕ ℕ) × L.Term (α ⊕ ℕ))} {σ : Subst L α},
      unifyFuel fuel eqs = some σ →
        ∀ p ∈ eqs, applySubst σ p.1 = applySubst σ p.2
  | 0, _, _, h => by simp [unifyFuel] at h
  | _ + 1, [], _, _ => by
      intro _ hp
      cases hp
  | fuel + 1, (t₁, t₂) :: rest, σ, h => by
      simp only [unifyFuel] at h
      split_ifs at h with heq
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact congrArg (applySubst σ) heq
        · exact unifyFuel_sound h p hmem
      · cases t₁ with
        | var v₁ =>
            cases v₁ with
            | inl a =>
                cases t₂ with
                | var v₂ =>
                    cases v₂ with
                    | inl b => simp at h
                    | inr x =>
                        dsimp only at h
                        split_ifs at h with hocc
                        cases hrec : unifyFuel fuel
                            (rest.map fun p => (applySingle x (.var (.inl a)) p.1,
                              applySingle x (.var (.inl a)) p.2)) with
                        | none => simp [hrec] at h
                        | some σ' =>
                            simp only [hrec, Option.some.injEq] at h
                            subst h
                            intro p hp
                            rcases List.mem_cons.mp hp with rfl | hmem
                            · simp [applySubst_cons, applySingle_var_inr_self]
                            · exact unifyFuel_sound hrec _
                                (List.mem_map.mpr ⟨p, hmem, rfl⟩)
                | func f₂ ts₂ => simp at h
            | inr x =>
                dsimp only at h
                split_ifs at h with hocc
                cases hrec : unifyFuel fuel
                    (rest.map fun p => (applySingle x t₂ p.1, applySingle x t₂ p.2)) with
                | none => simp [hrec] at h
                | some σ' =>
                    simp only [hrec, Option.some.injEq] at h
                    subst h
                    have hocc' : metaOccurs x t₂ = false := Bool.eq_false_iff.mpr hocc
                    intro p hp
                    rcases List.mem_cons.mp hp with rfl | hmem
                    · simp [applySubst_cons, applySingle_var_inr_self,
                        applySingle_of_metaOccurs_false hocc']
                    · exact unifyFuel_sound hrec _ (List.mem_map.mpr ⟨p, hmem, rfl⟩)
        | @func l₁ f₁ ts₁ =>
            cases t₂ with
            | var v₂ =>
                cases v₂ with
                | inl b => simp at h
                | inr x =>
                    dsimp only at h
                    split_ifs at h with hocc
                    cases hrec : unifyFuel fuel
                        (rest.map fun p =>
                          (applySingle x (.func f₁ ts₁) p.1,
                            applySingle x (.func f₁ ts₁) p.2)) with
                    | none => simp [hrec] at h
                    | some σ' =>
                        simp only [hrec, Option.some.injEq] at h
                        subst h
                        have hocc' : metaOccurs x (.func f₁ ts₁) = false :=
                          Bool.eq_false_iff.mpr hocc
                        intro p hp
                        rcases List.mem_cons.mp hp with rfl | hmem
                        · rw [applySubst_cons, applySubst_cons,
                            applySingle_of_metaOccurs_false hocc', applySingle_var_inr_self]
                        · exact unifyFuel_sound hrec _ (List.mem_map.mpr ⟨p, hmem, rfl⟩)
            | @func l₂ f₂ ts₂ =>
                dsimp only at h
                split_ifs at h with hl hf
                subst hl
                subst hf
                have hih := unifyFuel_sound h
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · simp only [applySubst_func]
                  congr 1
                  funext i
                  exact hih (ts₁ i, ts₂ i)
                    (List.mem_append_left rest
                      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
                · exact hih p (List.mem_append_right _ hmem)

/-- Helper: if `τ x = substMeta τ s`, then `substMeta τ` absorbs `applySingle x s`. -/
private theorem substMeta_applySingle_eq {τ : ℕ → L.Term (α ⊕ ℕ)} {x : ℕ}
    {s : L.Term (α ⊕ ℕ)} (h : τ x = substMeta τ s) (t : L.Term (α ⊕ ℕ)) :
    substMeta τ (applySingle x s t) = substMeta τ t := by
  simp only [substMeta, applySingle, term_subst_comp]
  congr 1
  funext v
  cases v with
  | inl a => rfl
  | inr y =>
      by_cases hy : y = x
      · subst hy
        simpa [substMeta] using h.symm
      · simp [hy]

/-- **Most-General Unifier (MGU) property**: any simultaneous unifier `τ` of `eqs` factors
through the substitution `σ` returned by `unifyFuel`. -/
theorem unifyFuel_mgu [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] :
    ∀ {fuel : ℕ} {eqs : List (L.Term (α ⊕ ℕ) × L.Term (α ⊕ ℕ))} {σ : Subst L α}
      {τ : ℕ → L.Term (α ⊕ ℕ)},
      unifyFuel fuel eqs = some σ →
      (∀ p ∈ eqs, substMeta τ p.1 = substMeta τ p.2) →
        ∀ t : L.Term (α ⊕ ℕ), substMeta τ (applySubst σ t) = substMeta τ t
  | 0, _, _, _, h, _ => by simp [unifyFuel] at h
  | _ + 1, [], σ, τ, h, _ => by
      simp only [unifyFuel, Option.some.injEq] at h
      subst h
      intro t
      rfl
  | fuel + 1, (t₁, t₂) :: rest, σ, τ, h, hunif => by
      have hhead : substMeta τ t₁ = substMeta τ t₂ := hunif _ (List.mem_cons_self)
      have hrest : ∀ p ∈ rest, substMeta τ p.1 = substMeta τ p.2 :=
        fun p hp => hunif p (List.mem_cons_of_mem _ hp)
      simp only [unifyFuel] at h
      split_ifs at h with heq
      · exact unifyFuel_mgu h hrest
      · cases t₁ with
        | var v₁ =>
            cases v₁ with
            | inl a =>
                cases t₂ with
                | var v₂ =>
                    cases v₂ with
                    | inl b => simp at h
                    | inr x =>
                        dsimp only at h
                        split_ifs at h with hocc
                        cases hrec : unifyFuel fuel
                            (rest.map fun p => (applySingle x (.var (.inl a)) p.1,
                              applySingle x (.var (.inl a)) p.2)) with
                        | none => simp [hrec] at h
                        | some σ' =>
                            simp only [hrec, Option.some.injEq] at h
                            subst h
                            have htx : τ x = substMeta τ (.var (.inl a)) := hhead.symm
                            have hrest' : ∀ p ∈ rest.map (fun p =>
                                (applySingle x (.var (.inl a)) p.1,
                                  applySingle x (.var (.inl a)) p.2)),
                                substMeta τ p.1 = substMeta τ p.2 := by
                              intro p hp
                              rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                              rw [substMeta_applySingle_eq htx, substMeta_applySingle_eq htx]
                              exact hrest q hq
                            intro t
                            rw [applySubst_cons, unifyFuel_mgu hrec hrest',
                              substMeta_applySingle_eq htx]
                | func f₂ ts₂ => simp at h
            | inr x =>
                dsimp only at h
                split_ifs at h with hocc
                cases hrec : unifyFuel fuel
                    (rest.map fun p => (applySingle x t₂ p.1, applySingle x t₂ p.2)) with
                | none => simp [hrec] at h
                | some σ' =>
                    simp only [hrec, Option.some.injEq] at h
                    subst h
                    have htx : τ x = substMeta τ t₂ := hhead
                    have hrest' : ∀ p ∈ rest.map (fun p =>
                        (applySingle x t₂ p.1, applySingle x t₂ p.2)),
                        substMeta τ p.1 = substMeta τ p.2 := by
                      intro p hp
                      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                      rw [substMeta_applySingle_eq htx, substMeta_applySingle_eq htx]
                      exact hrest q hq
                    intro t
                    rw [applySubst_cons, unifyFuel_mgu hrec hrest',
                      substMeta_applySingle_eq htx]
        | @func l₁ f₁ ts₁ =>
            cases t₂ with
            | var v₂ =>
                cases v₂ with
                | inl b => simp at h
                | inr x =>
                    dsimp only at h
                    split_ifs at h with hocc
                    cases hrec : unifyFuel fuel
                        (rest.map fun p =>
                          (applySingle x (.func f₁ ts₁) p.1,
                            applySingle x (.func f₁ ts₁) p.2)) with
                    | none => simp [hrec] at h
                    | some σ' =>
                        simp only [hrec, Option.some.injEq] at h
                        subst h
                        have htx : τ x = substMeta τ (.func f₁ ts₁) := hhead.symm
                        have hrest' : ∀ p ∈ rest.map (fun p =>
                            (applySingle x (.func f₁ ts₁) p.1,
                              applySingle x (.func f₁ ts₁) p.2)),
                            substMeta τ p.1 = substMeta τ p.2 := by
                          intro p hp
                          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                          rw [substMeta_applySingle_eq htx, substMeta_applySingle_eq htx]
                          exact hrest q hq
                        intro t
                        rw [applySubst_cons, unifyFuel_mgu hrec hrest',
                          substMeta_applySingle_eq htx]
            | @func l₂ f₂ ts₂ =>
                dsimp only at h
                split_ifs at h with hl hf
                subst hl
                subst hf
                have hargs : ∀ i : Fin l₁, substMeta τ (ts₁ i) = substMeta τ (ts₂ i) := by
                  simp only [substMeta_func] at hhead
                  have hinj := Term.func.inj hhead
                  exact congrFun (eq_of_heq hinj.2.2)
                have hcomb : ∀ p ∈ ((List.finRange l₁).map fun i => (ts₁ i, ts₂ i)) ++ rest,
                    substMeta τ p.1 = substMeta τ p.2 := by
                  intro p hp
                  rcases List.mem_append.mp hp with h1 | h2
                  · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
                    exact hargs i
                  · exact hrest p h2
                exact unifyFuel_mgu h hcomb

/-- Soundness of single-pair unification `unifyTerm`. -/
theorem unifyTerm_sound [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {fuel : ℕ} {t₁ t₂ : L.Term (α ⊕ ℕ)} {σ : Subst L α}
    (h : unifyTerm fuel t₁ t₂ = some σ) :
    applySubst σ t₁ = applySubst σ t₂ :=
  unifyFuel_sound h (t₁, t₂) List.mem_cons_self

/-- Most-general unifier property of single-pair unification `unifyTerm`. -/
theorem unifyTerm_mgu [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {fuel : ℕ} {t₁ t₂ : L.Term (α ⊕ ℕ)} {σ : Subst L α} {τ : ℕ → L.Term (α ⊕ ℕ)}
    (h : unifyTerm fuel t₁ t₂ = some σ) (hunif : substMeta τ t₁ = substMeta τ t₂) :
    ∀ t : L.Term (α ⊕ ℕ), substMeta τ (applySubst σ t) = substMeta τ t :=
  unifyFuel_mgu h (by simpa using hunif)

/-- Rigid variables cannot unify with function applications for any fuel bound. -/
theorem unifyFuel_rigid_func_none [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {l : ℕ} (a : α) (f : L.Functions l) (ts : Fin l → L.Term (α ⊕ ℕ))
    (rest : List (L.Term (α ⊕ ℕ) × L.Term (α ⊕ ℕ))) :
    ∀ fuel : ℕ, unifyFuel fuel ((.var (.inl a), .func f ts) :: rest) = none
  | 0 => rfl
  | _ + 1 => by simp [unifyFuel]

/-- Function applications cannot unify with rigid variables for any fuel bound. -/
theorem unifyFuel_func_rigid_none [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term (α ⊕ ℕ)) (a : α)
    (rest : List (L.Term (α ⊕ ℕ) × L.Term (α ⊕ ℕ))) :
    ∀ fuel : ℕ, unifyFuel fuel ((.func f ts, .var (.inl a)) :: rest) = none
  | 0 => rfl
  | _ + 1 => by simp [unifyFuel]

/-- Occurs-check rejection: unifying `x` with a proper term containing `x` fails for all fuel. -/
theorem unifyTerm_occurs_none [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {x : ℕ} {s : L.Term (α ⊕ ℕ)} (hne : .var (.inr x) ≠ s)
    (hocc : metaOccurs x s = true) :
    ∀ fuel : ℕ, unifyTerm fuel (.var (.inr x)) s = none
  | 0 => rfl
  | _ + 1 => by simp [unifyTerm, unifyFuel, hne, hocc]

end Unification

end Papers.arxiv_2409_13872
