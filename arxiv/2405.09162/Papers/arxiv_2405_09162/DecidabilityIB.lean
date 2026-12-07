module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v3),
   https://arxiv.org/abs/2405.09162v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.CompletenessIB
public import Mathlib.Logic.Encodable.Basic

/-!
# Decidability of `TAB_IB` (`IB(@)`)

Computable fresh-nominal generation (`freshNom`), computable single-step rule selection
(`nextIBStep`), well-foundedness of the active `TAB_IB` transition relation derived from
`hasTermination_IB`, and a computable terminating tableau decision procedure (`decideIB`) yielding
`DecidablePred` procedures for `IsProvableIB`, `IsOrthoValid`, and `IsSimpleGraphValid`.

## Main declarations

- `Papers.arxiv_2405_09162.ReachableIB`: branch states reachable from a fresh root
  `BranchState.root i₀ φ₀` via finite sequences of `ActiveStep IBStep` transitions.
- `Papers.arxiv_2405_09162.freshNom`, `Papers.arxiv_2405_09162.freshNom_not_mem`: computable
  fresh-nominal finder via `Encodable` enumeration.
- `Papers.arxiv_2405_09162.nextIBStep`,
  `Papers.arxiv_2405_09162.activeStep_of_nextIBStep`,
  `Papers.arxiv_2405_09162.closed_or_saturated_of_nextIBStep_none`: computable single-step rule
  selector for $\mathbf{TAB}_{\mathbf{IB}}$ and its soundness and completeness.
- `Papers.arxiv_2405_09162.decideIB`,
  `Papers.arxiv_2405_09162.decideIB_eq_true_iff_isProvableIB`,
  `Papers.arxiv_2405_09162.decideIB_eq_true_iff_isOrthoValid`,
  `Papers.arxiv_2405_09162.decideIB_eq_true_iff_isSimpleGraphValid`: computable terminating
  tableau decision procedure and its equivalence with `IsProvableIB`, `IsOrthoValid`, and
  `IsSimpleGraphValid`.
- `Papers.arxiv_2405_09162.decidableIsProvableIB`,
  `Papers.arxiv_2405_09162.decidableIsOrthoValid`,
  `Papers.arxiv_2405_09162.decidableIsSimpleGraphValid`: computable `DecidablePred` procedures
  for provability in $\mathbf{TAB}_{\mathbf{IB}}$, orthomodel validity, and undirected-graph
  validity.

## Source correspondence

- `main.tex` (`\label{subseccomp}`, Corollary `cordecidable`,
  lines 856–862): `freshNom`, `nextIBStep`, `decideIB`, `decideIB_eq_true_iff_isProvableIB`,
  `decideIB_eq_true_iff_isOrthoValid`,
  `Papers.arxiv_2405_09162.decideIB_eq_true_iff_isSimpleGraphValid`,
  `decidableIsProvableIB`, `decidableIsOrthoValid`, `decidableIsSimpleGraphValid`.

## Formalization notes

None in this module. (The completeness direction relies on the general `boxSym` rule of `IBStep`
via `branchModel_satisfies_rootFormula` and `bulldozeModel_satisfies_iff`; see
`Papers/arxiv_2405_09162/README.md` (`## Formalization Notes`).)
-/

public section

namespace Papers.arxiv_2405_09162

universe u v w

section Decidability

variable {P : Type u} {N : Type v}

/-- Predicate defining a branch state reachable from some fresh root `BranchState.root i₀ φ₀`
via a finite sequence of `ActiveStep IBStep` transitions. -/
inductive ReachableIB : BranchState P N → Prop
  /-- A fresh root branch state `BranchState.root i₀ φ₀` (with `i₀` not occurring in `φ₀`) is
  reachable. -/
  | root (i₀ : N) (φ₀ : HybridFormula P N) (hnot : ¬ HybridFormula.OccursIn i₀ φ₀) :
      ReachableIB (BranchState.root i₀ φ₀)
  /-- Any child state `s' ∈ children` produced by an active `IBStep` from a reachable state `s`
  is reachable. -/
  | step {s s' : BranchState P N} {children : List (BranchState P N)} :
      ReachableIB s → ActiveStep IBStep s children → s' ∈ children → ReachableIB s'

private theorem ReachableIB.reachableInv {s : BranchState P N} (h : ReachableIB s) :
    ReachableInv s := by
  induction h with
  | root i₀ φ₀ _ => exact ReachableInv.root i₀ φ₀
  | step _ hact hs' ih => exact ih.of_ibStep hact.2.1 hs'

private def isFreshCode [DecidableEq N] [Encodable N] (l : List N) (n : ℕ) : Bool :=
  match Encodable.decode (α := N) n with
  | some x => !decide (x ∈ l)
  | none => false

private theorem isFreshCode_exists [DecidableEq N] [Infinite N] [Encodable N] (l : List N) :
    ∃ n : ℕ, isFreshCode l n = true := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset l.toFinset
  have hnot : x ∉ l := fun hmem ↦ hx (List.mem_toFinset.mpr hmem)
  exact ⟨Encodable.encode x, by simp [isFreshCode, Encodable.encodek, hnot]⟩

private theorem isFreshCode_isSome [DecidableEq N] [Encodable N] {l : List N} {n : ℕ}
    (h : isFreshCode l n = true) : (Encodable.decode (α := N) n).isSome := by
  cases hd : Encodable.decode (α := N) n with
  | none => simp [isFreshCode, hd] at h
  | some _ => rfl

private theorem get_not_mem_of_isFreshCode [DecidableEq N] [Encodable N] {l : List N} {n : ℕ}
    (h : isFreshCode l n = true) :
    (Encodable.decode (α := N) n).get (isFreshCode_isSome h) ∉ l := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (isFreshCode_isSome h)
  have hget : (Encodable.decode (α := N) n).get (isFreshCode_isSome h) = x := by simp [hx]
  rw [hget]
  simpa [isFreshCode, hx] using h

/-- Computable finder producing a fresh nominal not occurring in `l : List N` via `Nat.find` on
the `Encodable` enumeration of `N`. -/
def freshNom [DecidableEq N] [Encodable N] [Infinite N] (l : List N) : N :=
  (Encodable.decode (α := N) (Nat.find (isFreshCode_exists (N := N) l))).get
    (isFreshCode_isSome (Nat.find_spec (isFreshCode_exists (N := N) l)))

/-- `freshNom l` never belongs to `l`. -/
theorem freshNom_not_mem [DecidableEq N] [Encodable N] [Infinite N] (l : List N) :
    freshNom l ∉ l :=
  get_not_mem_of_isFreshCode (Nat.find_spec (isFreshCode_exists (N := N) l))

private def firstSome {α β : Type*} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as => match f a with
    | some b => some b
    | none => firstSome f as

private theorem firstSome_eq_some {α β : Type*} {f : α → Option β} {l : List α} {b : β}
    (h : firstSome f l = some b) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    dsimp only [firstSome] at h
    cases hx : f x with
    | some b' => rw [hx] at h; injection h with h; subst h; exact ⟨x, List.mem_cons_self, hx⟩
    | none => rw [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, List.mem_cons_of_mem x ha, hfa⟩

private theorem firstSome_eq_none {α β : Type*} {f : α → Option β} {l : List α}
    (h : firstSome f l = none) : ∀ a ∈ l, f a = none := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    dsimp only [firstSome] at h
    cases hx : f x with
    | some _ => rw [hx] at h; cases h
    | none =>
      rw [hx] at h; intro a ha
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact hx
      · exact ih h a hxs

private def orOpt {α : Type*} (x y : Option α) : Option α :=
  match x with
  | some a => some a
  | none => y

private theorem orOpt_eq_some {α : Type*} {x y : Option α} {a : α} (h : orOpt x y = some a) :
    x = some a ∨ y = some a := by
  cases x <;> [exact Or.inr h; exact Or.inl h]

private theorem orOpt_eq_none {α : Type*} {x y : Option α} (h : orOpt x y = none) :
    x = none ∧ y = none := by
  cases x with
  | some _ => cases h
  | none => exact ⟨rfl, h⟩

private def stepIfNew (s : BranchState P N) (children : List (BranchState P N))
    [DecidableEq P] [DecidableEq N] : Option (List (BranchState P N)) :=
  if children.all (fun s' ↦ s'.items.any (fun it ↦ !decide (it ∈ s.items))) then some children
  else none

private theorem stepIfNew_eq_some_iff [DecidableEq P] [DecidableEq N] {s : BranchState P N}
    {children : List (BranchState P N)} :
    stepIfNew s children = some children ↔ AddsNewItem s children := by
  dsimp only [stepIfNew]; rw [addsNewItem_def]
  split_ifs with h
  · simpa only [true_iff, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] using h
  · simp only [false_iff]; intro hnew
    exact h (by simpa only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] using hnew)

private theorem stepIfNew_eq_some_children [DecidableEq P] [DecidableEq N] {s : BranchState P N}
    {children out : List (BranchState P N)} (h : stepIfNew s children = some out) :
    out = children ∧ AddsNewItem s children := by
  have heq : out = children := by
    dsimp only [stepIfNew] at h; split_ifs at h; exact (Option.some.inj h).symm
  exact ⟨heq, stepIfNew_eq_some_iff.mp (heq ▸ h)⟩

private theorem mem_of_stepIfNew_append_none [DecidableEq P] [DecidableEq N]
    {s : BranchState P N} {xs : List (BranchItem P N)} {ns : List N} {it : BranchItem P N}
    (h : stepIfNew s [s.appendItems xs ns] = none) (hit : it ∈ xs) : it ∈ s.items := by
  by_contra hnot
  have hnew : AddsNewItem s [s.appendItems xs ns] := by
    intro s' hs'; rw [List.mem_singleton] at hs'; subst hs'
    exact ⟨it, by simp [hit], hnot⟩
  rw [stepIfNew_eq_some_iff.mpr hnew] at h; cases h

private def tryItemStep [DecidableEq P] [DecidableEq N] (s : BranchState P N)
    (it : BranchItem P N) : Option (List (BranchState P N)) :=
  match it.formula with
  | .neg (.neg φ) => stepIfNew s [s.appendItems [⟨it.nom, φ, false⟩]]
  | .and φ ψ => stepIfNew s [s.appendItems [⟨it.nom, φ, false⟩, ⟨it.nom, ψ, false⟩]]
  | .neg (.and φ ψ) =>
    stepIfNew s [s.appendItems [⟨it.nom, φ.neg, false⟩], s.appendItems [⟨it.nom, ψ.neg, false⟩]]
  | .at j φ => stepIfNew s [s.appendItems [⟨j, φ, false⟩]]
  | .neg (.at j φ) => stepIfNew s [s.appendItems [⟨j, φ.neg, false⟩]]
  | .neg (.dia φ) =>
    orOpt
      (firstSome (fun it₂ ↦
        match it₂.formula with
        | .dia (.nom j) =>
          if it₂.nom = it.nom then stepIfNew s [s.appendItems [⟨j, φ.neg, false⟩]] else none
        | _ => none) s.items)
      (firstSome (fun it₂ ↦
        match it₂.formula with
        | .dia (.nom j) =>
          if j = it.nom then stepIfNew s [s.appendItems [⟨it₂.nom, φ.neg, false⟩]] else none
        | _ => none) s.items)
  | .nom j =>
    firstSome (fun it₁ ↦
      if it₁.nom = it.nom ∧ it₁.isAcc = false then
        stepIfNew s [s.appendItems [⟨j, it₁.formula, false⟩]]
      else none) s.items
  | _ => none

private theorem tryItemStep_sound [DecidableEq P] [DecidableEq N] {s : BranchState P N}
    {it : BranchItem P N} {children : List (BranchState P N)} (hit : it ∈ s.items)
    (hres : tryItemStep s it = some children) :
    IBStep s children ∧ AddsNewItem s children := by
  cases it with | mk i φ b =>
  dsimp only [tryItemStep] at hres
  cases φ with
  | var _ => cases hres
  | nom j =>
    obtain ⟨⟨n₁, f₁, b₁⟩, hmem₁, hstep₁⟩ := firstSome_eq_some hres
    dsimp only at hstep₁; split_ifs at hstep₁ with hcond
    · obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hstep₁
      obtain ⟨rfl, rfl⟩ := hcond
      exact ⟨IBStep.common (CommonRuleStep.idRule hmem₁ hit), hnew⟩
  | neg ψ =>
    cases ψ with
    | var _ => cases hres
    | nom _ => cases hres
    | neg χ =>
      obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hres
      exact ⟨IBStep.common (CommonRuleStep.negNeg hit), hnew⟩
    | and χ₁ χ₂ =>
      obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hres
      exact ⟨IBStep.common (CommonRuleStep.negAnd hit), hnew⟩
    | dia χ =>
      dsimp only at hres
      rcases orOpt_eq_some hres with h1 | h2
      · obtain ⟨⟨n₂, f₂, b₂⟩, hmem₂, hstep₂⟩ := firstSome_eq_some h1
        cases f₂ with
        | dia θ => cases θ with
          | nom j =>
            dsimp only at hstep₂; split_ifs at hstep₂ with hnom
            · subst hnom; obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hstep₂
              exact ⟨IBStep.common (CommonRuleStep.negDia hit hmem₂), hnew⟩
          | _ => cases hstep₂
        | _ => cases hstep₂
      · obtain ⟨⟨n₂, f₂, b₂⟩, hmem₂, hstep₂⟩ := firstSome_eq_some h2
        cases f₂ with
        | dia θ => cases θ with
          | nom j =>
            dsimp only at hstep₂; split_ifs at hstep₂ with hnom
            · subst hnom; obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hstep₂
              exact ⟨IBStep.boxSym hit hmem₂, hnew⟩
          | _ => cases hstep₂
        | _ => cases hstep₂
    | «at» j χ =>
      obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hres
      exact ⟨IBStep.common (CommonRuleStep.negAt hit), hnew⟩
  | and ψ₁ ψ₂ =>
    obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hres
    exact ⟨IBStep.common (CommonRuleStep.andRule hit), hnew⟩
  | dia _ => cases hres
  | «at» j ψ =>
    obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hres
    exact ⟨IBStep.common (CommonRuleStep.atRule hit), hnew⟩

private def hasDiaWitness [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N)
    (φ : HybridFormula P N) : Bool :=
  s.items.any fun it₁ ↦
    it₁.nom == i && it₁.isAcc &&
      match it₁.formula with
      | .dia (.nom j') => decide (⟨j', φ, false⟩ ∈ s.items)
      | _ => false

private theorem hasDiaWitness_eq_false_iff [DecidableEq P] [DecidableEq N]
    {s : BranchState P N} {i : N} {φ : HybridFormula P N} :
    hasDiaWitness s i φ = false ↔
      ¬ ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items := by
  dsimp only [hasDiaWitness]
  rw [List.any_eq_false]
  constructor
  · rintro h ⟨j', h1, h2⟩
    have := h ⟨i, .dia (.nom j'), true⟩ h1
    simp [h2] at this
  · rintro hnot ⟨n, θ, b⟩ hit₁
    cases b with
    | false => simp
    | true =>
      cases θ with
      | dia ψ =>
        cases ψ with
        | nom j' =>
          by_cases hni : n = i
          · subst hni; simp [show ⟨j', φ, false⟩ ∉ s.items from fun hj' ↦ hnot ⟨j', hit₁, hj'⟩]
          · simp [hni]
        | _ => simp
      | _ => simp

private def tryDiaIBStep [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    (s : BranchState P N) (it : BranchItem P N) : Option (List (BranchState P N)) :=
  match it.formula, it.isAcc with
  | .dia φ, false =>
    if IsQuasiUrfather s it.nom ∧ hasDiaWitness s it.nom φ = false then
      let j := freshNom (s.introList ++ s.items.map BranchItem.nom)
      stepIfNew s [s.appendItems [⟨it.nom, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j]]
    else none
  | _, _ => none

private theorem tryDiaIBStep_sound [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    {s : BranchState P N} {it : BranchItem P N} {children : List (BranchState P N)}
    (hit : it ∈ s.items) (hres : tryDiaIBStep s it = some children) :
    IBStep s children ∧ AddsNewItem s children := by
  cases it with | mk i θ b =>
  dsimp only [tryDiaIBStep] at hres
  cases θ with
  | dia φ =>
    cases b with
    | false =>
      dsimp only at hres
      split_ifs at hres with hcond
      · obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hres
        have hfresh := freshNom_not_mem (s.introList ++ s.items.map BranchItem.nom)
        have hj : freshNom (s.introList ++ s.items.map BranchItem.nom) ∉ s.introList := fun hm ↦
          hfresh (List.mem_append_left _ hm)
        exact ⟨IBStep.diaIB hit hcond.1 hj (hasDiaWitness_eq_false_iff.mp hcond.2), hnew⟩
    | true => cases hres
  | _ => cases hres

/-- Computable single-step rule selector for $\mathbf{TAB}_{\mathbf{IB}}$: returns `none` iff
`s` is closed or `IB`-saturated, and otherwise returns `some children` for a non-redundant
`IBStep s children`. -/
def nextIBStep [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    (s : BranchState P N) : Option (List (BranchState P N)) :=
  if IsClosedState s then none
  else
    orOpt
      (firstSome (fun i ↦
        orOpt
          (stepIfNew s [s.appendItems [⟨i, .nom i, false⟩]])
          (stepIfNew s [s.appendItems [⟨i, (HybridFormula.nom i).dia.neg, false⟩]])) s.introList)
      (orOpt
        (firstSome (fun it ↦ tryItemStep s it) s.items)
        (firstSome (fun it ↦ tryDiaIBStep s it) s.items))

/-- Whenever `nextIBStep s = some children`, `ActiveStep IBStep s children` holds. -/
theorem activeStep_of_nextIBStep [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    {s : BranchState P N} {children : List (BranchState P N)}
    (h : nextIBStep s = some children) : ActiveStep IBStep s children := by
  dsimp only [nextIBStep] at h
  split_ifs at h with hcl
  rcases orOpt_eq_some h with h1 | h23
  · obtain ⟨i, hi, hi_step⟩ := firstSome_eq_some h1
    rcases orOpt_eq_some hi_step with href | hirest
    · obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children href; exact ⟨hcl, IBStep.ref hi, hnew⟩
    · obtain ⟨rfl, hnew⟩ := stepIfNew_eq_some_children hirest; exact ⟨hcl, IBStep.irest hi, hnew⟩
  · rcases orOpt_eq_some h23 with h2 | h3
    · obtain ⟨_, hit, hres⟩ := firstSome_eq_some h2
      obtain ⟨hst, hnew⟩ := tryItemStep_sound hit hres; exact ⟨hcl, hst, hnew⟩
    · obtain ⟨_, hit, hres⟩ := firstSome_eq_some h3
      obtain ⟨hst, hnew⟩ := tryDiaIBStep_sound hit hres; exact ⟨hcl, hst, hnew⟩

/-- Whenever `nextIBStep s = none`, the state `s` is either closed or `IB`-saturated. -/
theorem closed_or_saturated_of_nextIBStep_none [DecidableEq P] [DecidableEq N] [Encodable N]
    [Infinite N] {s : BranchState P N} (h : nextIBStep s = none) :
    IsClosedState s ∨ IsSaturatedIB s := by
  dsimp only [nextIBStep] at h
  split_ifs at h with hcl
  · exact Or.inl hcl
  · right
    obtain ⟨h1_opt, h23_opt⟩ := orOpt_eq_none h
    obtain ⟨h2_opt, h3_opt⟩ := orOpt_eq_none h23_opt
    have h1 := firstSome_eq_none h1_opt
    have h2 := firstSome_eq_none h2_opt
    have h3 := firstSome_eq_none h3_opt
    rw [isSaturatedIB_def, isSaturatedCommon_def]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact fun i φ b hmem ↦ mem_of_stepIfNew_append_none (h2 ⟨i, φ.neg.neg, b⟩ hmem) (by simp)
    · intro i φ ψ b hmem
      have hnone := h2 ⟨i, φ.and ψ, b⟩ hmem
      exact ⟨mem_of_stepIfNew_append_none hnone (by simp),
        mem_of_stepIfNew_append_none hnone (by simp)⟩
    · intro i φ ψ b hmem
      have hnone := h2 ⟨i, (φ.and ψ).neg, b⟩ hmem
      dsimp only [tryItemStep] at hnone
      by_contra hnot; rw [not_or] at hnot
      have hnew : AddsNewItem s
          [s.appendItems [⟨i, φ.neg, false⟩], s.appendItems [⟨i, ψ.neg, false⟩]] := by
        intro s' hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl
        · exact ⟨⟨i, φ.neg, false⟩, by simp, hnot.1⟩
        · exact ⟨⟨i, ψ.neg, false⟩, by simp, hnot.2⟩
      rw [stepIfNew_eq_some_iff.mpr hnew] at hnone; cases hnone
    · intro i j φ b₁ b₂ hmem₁ hmem₂
      have hnone₂ := firstSome_eq_none (orOpt_eq_none (h2 ⟨i, φ.dia.neg, b₁⟩ hmem₁)).1
        ⟨i, .dia (.nom j), b₂⟩ hmem₂
      dsimp only at hnone₂
      rw [ite_eq_left_iff.mpr fun hneq ↦ absurd rfl hneq] at hnone₂
      exact mem_of_stepIfNew_append_none hnone₂ (by simp)
    · exact fun i j φ b hmem ↦ mem_of_stepIfNew_append_none (h2 ⟨i, .at j φ, b⟩ hmem) (by simp)
    · exact fun i j φ b hmem ↦
        mem_of_stepIfNew_append_none (h2 ⟨i, (HybridFormula.at j φ).neg, b⟩ hmem) (by simp)
    · intro i j φ b₂ hmem₁ hmem₂
      have hnone₁ := firstSome_eq_none (h2 ⟨i, .nom j, b₂⟩ hmem₂) ⟨i, φ, false⟩ hmem₁
      dsimp only at hnone₁
      rw [ite_eq_left_iff.mpr fun hneq ↦ absurd ⟨rfl, rfl⟩ hneq] at hnone₁
      exact mem_of_stepIfNew_append_none hnone₁ (by simp)
    · exact fun i hi ↦ mem_of_stepIfNew_append_none (orOpt_eq_none (h1 i hi)).1 (by simp)
    · exact fun i hi ↦ mem_of_stepIfNew_append_none (orOpt_eq_none (h1 i hi)).2 (by simp)
    · intro i j ψ b₁ b₂ hmem₁ hmem₂
      have hnone₂ := firstSome_eq_none (orOpt_eq_none (h2 ⟨i, ψ.dia.neg, b₁⟩ hmem₁)).2
        ⟨j, .dia (.nom i), b₂⟩ hmem₂
      dsimp only at hnone₂
      rw [ite_eq_left_iff.mpr fun hneq ↦ absurd rfl hneq] at hnone₂
      exact mem_of_stepIfNew_append_none hnone₂ (by simp)
    · intro i φ hmem hq
      have hnone := h3 ⟨i, .dia φ, false⟩ hmem
      dsimp only [tryDiaIBStep] at hnone
      by_contra hnot
      rw [ite_eq_left_iff.mpr fun hneq ↦ absurd ⟨hq, hasDiaWitness_eq_false_iff.mpr hnot⟩ hneq]
        at hnone
      let j := freshNom (s.introList ++ s.items.map BranchItem.nom)
      have hmem_j : ⟨j, φ, false⟩ ∈ s.items :=
        mem_of_stepIfNew_append_none hnone (it := ⟨j, φ, false⟩) (by simp [j])
      exact freshNom_not_mem (s.introList ++ s.items.map BranchItem.nom)
        (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem_j, rfl⟩))

private def ActiveIBRel (s' s : {x : BranchState P N // ReachableIB x}) : Prop :=
  ∃ children, ActiveStep IBStep s.1 children ∧ s'.1 ∈ children

private theorem exists_finite_chain_from_root {s : BranchState P N} (h : ReachableIB s) :
    ∃ (i₀ : N) (φ₀ : HybridFormula P N) (k : ℕ) (st : Fin (k + 1) → BranchState P N),
      ¬ HybridFormula.OccursIn i₀ φ₀ ∧
      st 0 = BranchState.root i₀ φ₀ ∧
      st ⟨k, Nat.lt_succ_self k⟩ = s ∧
      ∀ m : Fin k, ∃ children, ActiveStep IBStep (st m.castSucc) children ∧
        st m.succ ∈ children := by
  induction h with
  | root i₀ φ₀ hnot =>
    exact ⟨i₀, φ₀, 0, fun _ ↦ BranchState.root i₀ φ₀, hnot, rfl, rfl, fun m ↦ Fin.elim0 m⟩
  | @step s s' children _ hact hs' ih =>
    obtain ⟨i₀, φ₀, k, st, hnot, h0, hk, hsteps⟩ := ih
    let st' : Fin (k + 2) → BranchState P N := fun m ↦
      if hm : m.1 ≤ k then st ⟨m.1, Nat.lt_succ_of_le hm⟩ else s'
    refine ⟨i₀, φ₀, k + 1, st', hnot, by simp [st', h0], by simp [st'], fun m ↦ ?_⟩
    by_cases hm : m.1 < k
    · have h1 : m.1 ≤ k := Nat.le_of_lt hm
      have heq1 : st' m.castSucc = st ⟨m.1, Nat.lt_succ_of_le h1⟩ := by simp [st', h1]
      have heq2 : st' m.succ = st ⟨m.1 + 1, Nat.lt_succ_of_le hm⟩ := by simp [st', hm]
      rw [heq1, heq2]; exact hsteps ⟨m.1, hm⟩
    · have hmk : m.1 = k := by omega
      have h1 : m.castSucc.1 ≤ k := by simp [Fin.val_castSucc]; omega
      have heq1 : st' m.castSucc = s := by
        simp only [st', h1, ↓reduceDIte]
        have hfin : (⟨m.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) =
            ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp [Fin.val_castSucc, hmk])
        rw [hfin, hk]
      have heq2 : st' m.succ = s' := by simp [st', hm]
      rw [heq1, heq2]; exact ⟨children, hact, hs'⟩

private noncomputable def chainNodeAt (seq : ℕ → BranchState P N)
    (ch : ℕ → List (BranchState P N)) (idx : ℕ → ℕ) :
    ℕ → List ℕ → Option (BranchState P N)
  | n, [] => some (seq n)
  | n, c :: rest =>
    if c = idx n then chainNodeAt seq ch idx (n + 1) rest
    else match (ch n)[c]? with
      | none => none
      | some s' => greedyNodeFrom IBStep s' rest

private theorem chainNodeAt_none_append (seq : ℕ → BranchState P N)
    (ch : ℕ → List (BranchState P N)) (idx : ℕ → ℕ) (n : ℕ) (p : List ℕ) (d : ℕ)
    (hp : chainNodeAt seq ch idx n p = none) :
    chainNodeAt seq ch idx n (p ++ [d]) = none := by
  induction p generalizing n with
  | nil => simp [chainNodeAt] at hp
  | cons c rest ih =>
    simp only [chainNodeAt, List.cons_append] at hp ⊢
    split_ifs at hp ⊢
    · exact ih (n + 1) hp
    · cases hget : (ch n)[c]? with
      | none => rfl
      | some s' => rw [hget] at hp; exact greedyNodeFrom_none_append IBStep s' rest d hp

private theorem chainNodeAt_step (seq : ℕ → BranchState P N)
    (ch : ℕ → List (BranchState P N)) (idx : ℕ → ℕ)
    (hact : ∀ n : ℕ, ActiveStep IBStep (seq n) (ch n))
    (hidx : ∀ n : ℕ, (ch n)[idx n]? = some (seq (n + 1)))
    (n : ℕ) (p : List ℕ) (s : BranchState P N) (hs : chainNodeAt seq ch idx n p = some s) :
    ((∀ d : ℕ, chainNodeAt seq ch idx n (p ++ [d]) = none) ∧
      (IsClosedState s ∨ ¬ ∃ children, IBStep s children ∧ AddsNewItem s children)) ∨
    (∃ children : List (BranchState P N), ActiveStep IBStep s children ∧
      ∀ d : ℕ, chainNodeAt seq ch idx n (p ++ [d]) = children[d]?) := by
  induction p generalizing n with
  | nil =>
    simp only [chainNodeAt, Option.some.injEq] at hs; subst hs
    refine Or.inr ⟨ch n, hact n, fun d ↦ ?_⟩
    simp only [List.nil_append, chainNodeAt]
    split_ifs with hd
    · subst hd; exact (hidx n).symm
    · cases (ch n)[d]? <;> rfl
  | cons c rest ih =>
    simp only [chainNodeAt] at hs
    split_ifs at hs with hc
    · rcases ih (n + 1) hs with ⟨hnone, hh⟩ | ⟨children, hact', hch⟩
      · exact Or.inl ⟨fun d ↦ by
          simp only [List.cons_append, chainNodeAt, hc, ↓reduceIte]; exact hnone d, hh⟩
      · exact Or.inr ⟨children, hact', fun d ↦ by
          simp only [List.cons_append, chainNodeAt, hc, ↓reduceIte]; exact hch d⟩
    · cases hget : (ch n)[c]? with
      | none => rw [hget] at hs; cases hs
      | some s' =>
        rw [hget] at hs
        rcases greedyNodeFrom_step IBStep s' rest s hs with
            ⟨hnone, hh⟩ | ⟨children, hact', hch⟩
        · exact Or.inl ⟨fun d ↦ by
            simp only [List.cons_append, chainNodeAt, hc, ↓reduceIte, hget]; exact hnone d, hh⟩
        · exact Or.inr ⟨children, hact', fun d ↦ by
            simp only [List.cons_append, chainNodeAt, hc, ↓reduceIte, hget]; exact hch d⟩

private theorem chainNodeAt_spine (seq : ℕ → BranchState P N)
    (ch : ℕ → List (BranchState P N)) (idx : ℕ → ℕ) (n m : ℕ) :
    chainNodeAt seq ch idx n ((List.range m).map (fun j ↦ idx (n + j))) = some (seq (n + m)) := by
  induction m generalizing n with
  | zero => simp [chainNodeAt]
  | succ m ih =>
    have hmap : (List.range (m + 1)).map (fun j ↦ idx (n + j)) =
        idx n :: (List.range m).map (fun j ↦ idx ((n + 1) + j)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      dsimp only [Function.comp_apply]
      congr 1; omega
    rw [hmap, chainNodeAt, ite_eq_left_iff.mpr fun hneq ↦ absurd rfl hneq]
    have hadd : n + 1 + m = n + (m + 1) := by omega
    simpa [hadd] using ih (n + 1)

private theorem not_exists_infinite_activeIBChain :
    ¬ ∃ f : ℕ → {x : BranchState P N // ReachableIB x},
      ∀ n : ℕ, ActiveIBRel (f (n + 1)) (f n) := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨i₀, φ₀, k, st, hnot, h0, hk, hsteps⟩ := exists_finite_chain_from_root (f 0).2
  let seq : ℕ → BranchState P N := fun n ↦
    if hn : n ≤ k then st ⟨n, Nat.lt_succ_of_le hn⟩ else (f (n - k)).1
  have hseq0 : seq 0 = BranchState.root i₀ φ₀ := by simp [seq, h0]
  have hseq_step : ∀ n : ℕ, ∃ children, ActiveStep IBStep (seq n) children ∧
      seq (n + 1) ∈ children := by
    intro n
    by_cases hn : n < k
    · have hs1 : seq n = st ⟨n, Nat.lt_succ_of_le (Nat.le_of_lt hn)⟩ := by
        simp [seq, Nat.le_of_lt hn]
      have hs2 : seq (n + 1) = st ⟨n + 1, Nat.lt_succ_of_le hn⟩ := by simp [seq, hn]
      rw [hs1, hs2]; exact hsteps ⟨n, hn⟩
    · have hn1_gt : ¬ n + 1 ≤ k := by omega
      have hs1 : seq n = (f (n - k)).1 := by
        by_cases hnk : n = k
        · subst hnk; simp [seq, hk]
        · simp [seq, show ¬ n ≤ k by omega]
      have hs2 : seq (n + 1) = (f (n - k + 1)).1 := by
        simp [seq, hn1_gt, show n + 1 - k = n - k + 1 by omega]
      rw [hs1, hs2]; exact hf (n - k)
  choose ch hact_seq hmem_seq using hseq_step
  have hidx_ex : ∀ n : ℕ, ∃ idx : ℕ, (ch n)[idx]? = some (seq (n + 1)) := fun n ↦
    List.mem_iff_getElem?.mp (hmem_seq n)
  choose idx hidx using hidx_ex
  let T : Tableau P N IBStep :=
    { rootNom := i₀
      rootFormula := φ₀
      rootNom_not_occursIn := hnot
      nodeAt := chainNodeAt seq ch idx 0
      nodeAt_nil := by simp [chainNodeAt, hseq0]
      nodeAt_none_append := chainNodeAt_none_append seq ch idx 0
      nodeAt_step := chainNodeAt_step seq ch idx hact_seq hidx 0 }
  let spine : ℕ → List ℕ := fun m ↦ (List.range m).map idx
  have hspine_succ : ∀ m : ℕ, spine (m + 1) = spine m ++ [idx m] := fun m ↦ by
    simp [spine, List.range_succ]
  have hspine_len : ∀ m : ℕ, (spine m).length = m := fun m ↦ by simp [spine]
  have hspine_at : ∀ m : ℕ, T.nodeAt (spine m) = some (seq m) := fun m ↦ by
    simpa [T, spine] using chainNodeAt_spine seq ch idx 0 m
  have hspine_mono : ∀ {a b : ℕ}, a ≤ b → spine a <+: spine b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih =>
      rw [← Nat.add_assoc, hspine_succ]
      exact ih.trans (List.prefix_append _ _)
  have hspine_pref : ∀ {p : List ℕ} {m : ℕ}, p <+: spine m → ∃ r : ℕ, spine r = p := by
    intro p m hpref
    induction m with
    | zero =>
      simp only [spine, List.range_zero, List.map_nil, List.prefix_nil] at hpref
      exact ⟨0, hpref.symm⟩
    | succ m ih =>
      rw [hspine_succ] at hpref
      by_cases hlen : p.length ≤ m
      · apply ih
        obtain ⟨t, ht⟩ := hpref
        have htake : p = (spine m ++ [idx m]).take p.length := by rw [← ht, List.take_left]
        rw [List.take_append_of_le_length (by simpa [hspine_len] using hlen)] at htake
        rw [htake]; exact List.take_prefix _ _
      · have heq_len : p.length = (spine m ++ [idx m]).length := by
          have := hpref.length_le
          simp only [List.length_append, hspine_len, List.length_singleton] at this ⊢
          omega
        exact ⟨m + 1, by rw [hspine_succ]; exact (hpref.eq_of_length heq_len).symm⟩
  let Θ : TableauBranch T :=
    { addrs := Set.range spine
      nil_mem := ⟨0, rfl⟩
      mem_isSome := by rintro _ ⟨m, rfl⟩; simp [hspine_at m]
      prefix_closed := by rintro p _ hpref ⟨m, rfl⟩; exact hspine_pref hpref
      chain := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        rcases le_total a b with hab | hba
        · exact Or.inl (hspine_mono hab)
        · exact Or.inr (hspine_mono hba)
      maximal := by rintro _ ⟨m, rfl⟩ _; exact ⟨idx m, m + 1, hspine_succ m⟩ }
  have hspine_inj : Function.Injective spine := by
    intro a b hab
    simpa [hspine_len] using congrArg List.length hab
  exact (Set.infinite_range_of_injective hspine_inj) (hasTermination_IB T Θ)

private theorem activeIBRel_wf : WellFounded (ActiveIBRel (P := P) (N := N)) :=
  wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ ↦
    not_exists_infinite_activeIBChain ⟨f, hf⟩⟩

private def decideState [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    (s : {x : BranchState P N // ReachableIB x}) : Bool :=
  activeIBRel_wf.fix (fun s rec ↦
    match h : nextIBStep s.1 with
    | none => decide (IsClosedState s.1)
    | some children =>
      children.attach.all fun ⟨s', hs'⟩ ↦
        rec ⟨s', ReachableIB.step s.2 (activeStep_of_nextIBStep h) hs'⟩
          ⟨children, activeStep_of_nextIBStep h, hs'⟩) s

private theorem decideState_eq_of_none [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    {s : {x : BranchState P N // ReachableIB x}} (h : nextIBStep s.1 = none) :
    decideState s = decide (IsClosedState s.1) := by
  rw [decideState, WellFounded.fix_eq]
  split
  · rfl
  · rename_i _ h'; rw [h] at h'; cases h'

private theorem decideState_eq_of_some [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    {s : {x : BranchState P N // ReachableIB x}} {children : List (BranchState P N)}
    (h : nextIBStep s.1 = some children) :
    decideState s =
      children.attach.all fun ⟨s', hs'⟩ ↦
        decideState ⟨s', ReachableIB.step s.2 (activeStep_of_nextIBStep h) hs'⟩ := by
  rw [decideState, WellFounded.fix_eq]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i ch' h'; rw [h] at h'; injection h' with h'; subst h'; rfl

private theorem exists_finTableau_of_decideState_eq_true
    [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    (s : {x : BranchState P N // ReachableIB x}) (h : decideState s = true) :
    ∃ ft : FinTableau P N IBStep s.1, ft.AllClosed := by
  induction s using activeIBRel_wf.induction with
  | h s ih =>
    cases hstep : nextIBStep s.1 with
    | none =>
      have hcl : IsClosedState s.1 := of_decide_eq_true (decideState_eq_of_none hstep ▸ h)
      exact ⟨FinTableau.leaf (Or.inl hcl), hcl⟩
    | some children =>
      rw [decideState_eq_of_some hstep, List.all_eq_true] at h
      have hact : ActiveStep IBStep s.1 children := activeStep_of_nextIBStep hstep
      have hsub_ex : ∀ c : Fin children.length,
          ∃ ft : FinTableau P N IBStep children[c], ft.AllClosed := fun c ↦
        ih ⟨children[c], ReachableIB.step s.2 hact (List.getElem_mem c.2)⟩
          ⟨children, hact, List.getElem_mem c.2⟩
          (h ⟨children[c], List.getElem_mem c.2⟩ (List.mem_attach _ _))
      choose sub hsub using hsub_ex
      exact ⟨FinTableau.node hact sub, hsub⟩

private theorem exists_open_saturated_of_decideState_eq_false
    [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    (s : {x : BranchState P N // ReachableIB x}) (h : decideState s = false) :
    ∃ s' : BranchState P N, ReachableIB s' ∧ IsOpenState s' ∧ IsSaturatedIB s' ∧
      s'.rootFormula = s.1.rootFormula := by
  induction s using activeIBRel_wf.induction with
  | h s ih =>
    cases hstep : nextIBStep s.1 with
    | none =>
      have hopen : IsOpenState s.1 :=
        isOpenState_iff.mpr (of_decide_eq_false (decideState_eq_of_none hstep ▸ h))
      exact ⟨s.1, s.2, hopen,
        (closed_or_saturated_of_nextIBStep_none hstep).resolve_left (isOpenState_iff.mp hopen), rfl⟩
    | some children =>
      rw [decideState_eq_of_some hstep, List.all_eq_false] at h
      obtain ⟨⟨s₁, hs₁⟩, _, hfalse⟩ := h
      have hact : ActiveStep IBStep s.1 children := activeStep_of_nextIBStep hstep
      obtain ⟨s', hreach', hopen', hsat', hrf'⟩ :=
        ih ⟨s₁, ReachableIB.step s.2 hact hs₁⟩ ⟨children, hact, hs₁⟩ (Bool.eq_false_iff.mpr hfalse)
      exact ⟨s', hreach', hopen', hsat', hrf'.trans ((IBStep.children_spec hact.2.1).2 s₁ hs₁).2.1⟩

/-- Computable tableau-based decision procedure for $\mathbf{IB(@)}$: selects a fresh root
nominal not occurring in $\neg \varphi$ and searches the terminating $\mathbf{TAB}_{\mathbf{IB}}$
tableau for closure. -/
def decideIB [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    (φ : HybridFormula P N) : Bool :=
  let i₀ := freshNom (formulaNominalsList φ.neg)
  have hnot : ¬ HybridFormula.OccursIn i₀ φ.neg := fun hocc ↦
    freshNom_not_mem (formulaNominalsList φ.neg) (mem_formulaNominalsList_iff.mpr hocc)
  decideState ⟨BranchState.root i₀ φ.neg, ReachableIB.root i₀ φ.neg hnot⟩

private theorem not_isOrthoValid_of_decideIB_eq_false
    [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N]
    {φ : HybridFormula P N} (hfalse : decideIB φ = false) :
    ¬ IsOrthoValid.{u, v, w} φ := by
  dsimp only [decideIB] at hfalse
  obtain ⟨s', hreach', hopen', hsat', hrf'⟩ :=
    exists_open_saturated_of_decideState_eq_false _ hfalse
  have hinv : ReachableInv s' := hreach'.reachableInv
  let M₀ := branchModel hinv
  let MB := bulldozeModel M₀
  have : Nonempty (BulldozeWorld (UrfatherWorld s') M₀.R) := ⟨toBulldoze (rootUrfather hinv)⟩
  have hsat_root : M₀.Satisfies (rootUrfather hinv) s'.rootFormula :=
    branchModel_satisfies_rootFormula hinv hopen' hsat'
  have hsat_bulldoze : MB.Satisfies (toBulldoze (rootUrfather hinv)) s'.rootFormula :=
    (bulldozeModel_satisfies_iff hinv hopen' hsat'
      (HybridFormula.isSubformula_self s'.rootFormula).isQuasiSubformula).mp hsat_root
  have hrf_root : (BranchState.root (freshNom (formulaNominalsList φ.neg)) φ.neg).rootFormula =
      φ.neg := rfl
  rw [hrf', hrf_root, HybridModel.satisfies_neg] at hsat_bulldoze
  exact not_isOrthoValid_of_finite_countermodel.{u, v, w} MB
    (bulldozeModel_isOrthomodel (branchModel_isSymm hinv)) hsat_bulldoze

/-- `decideIB φ = true` iff `φ` is provable in $\mathbf{TAB}_{\mathbf{IB}}$. -/
theorem decideIB_eq_true_iff_isProvableIB [DecidableEq P] [DecidableEq N] [Encodable N]
    [Infinite N] (φ : HybridFormula P N) :
    decideIB φ = true ↔ IsProvableIB φ := by
  constructor
  · intro htrue
    dsimp only [decideIB] at htrue
    let i₀ := freshNom (formulaNominalsList φ.neg)
    have hnot : ¬ HybridFormula.OccursIn i₀ φ.neg := fun hocc ↦
      freshNom_not_mem (formulaNominalsList φ.neg) (mem_formulaNominalsList_iff.mpr hocc)
    obtain ⟨ft, hcl⟩ := exists_finTableau_of_decideState_eq_true
      ⟨BranchState.root i₀ φ.neg, ReachableIB.root i₀ φ.neg hnot⟩ htrue
    rw [isProvableIB_def]
    exact ⟨i₀, ft.toTableau hnot, rfl, rfl, ft.toTableau_isClosed hnot hcl⟩
  · intro hprov
    cases h : decideIB φ with
    | true => rfl
    | false =>
      exact absurd (soundness_IB.{u, v, v} hprov) (not_isOrthoValid_of_decideIB_eq_false h)

/-- `decideIB φ = true` iff `φ` is valid over all orthomodels in `Type w`. -/
theorem decideIB_eq_true_iff_isOrthoValid [DecidableEq P] [DecidableEq N] [Encodable N]
    [Infinite N] (φ : HybridFormula P N) :
    decideIB φ = true ↔ IsOrthoValid.{u, v, w} φ :=
  (decideIB_eq_true_iff_isProvableIB φ).trans (isOrthoValid_iff_isProvableIB.{u, v, w} φ).symm

/-- `decideIB φ = true` iff `φ` is valid over all undirected graphs (`SimpleGraph`) in `Type w`. -/
theorem decideIB_eq_true_iff_isSimpleGraphValid [DecidableEq P] [DecidableEq N] [Encodable N]
    [Infinite N] (φ : HybridFormula P N) :
    decideIB φ = true ↔ IsSimpleGraphValid.{u, v, w} φ :=
  (decideIB_eq_true_iff_isOrthoValid.{u, v, w} φ).trans
    (isOrthoValid_iff_isSimpleGraphValid.{u, v, w} φ)

/-- Computable decision procedure for provability in $\mathbf{TAB}_{\mathbf{IB}}$. -/
@[instance_reducible]
def decidableIsProvableIB [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N] :
    DecidablePred (IsProvableIB (P := P) (N := N)) := fun φ ↦
  decidable_of_iff (decideIB φ = true) (decideIB_eq_true_iff_isProvableIB φ)

/-- Computable decision procedure for validity across all orthomodels in `Type w`. -/
@[instance_reducible]
def decidableIsOrthoValid [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N] :
    DecidablePred (IsOrthoValid.{u, v, w} (P := P) (N := N)) := fun φ ↦
  decidable_of_iff (decideIB φ = true) (decideIB_eq_true_iff_isOrthoValid.{u, v, w} φ)

/-- Computable decision procedure for validity across all undirected graphs (`SimpleGraph`) in
`Type w`. -/
@[instance_reducible]
def decidableIsSimpleGraphValid [DecidableEq P] [DecidableEq N] [Encodable N] [Infinite N] :
    DecidablePred (IsSimpleGraphValid.{u, v, w} (P := P) (N := N)) := fun φ ↦
  decidable_of_iff (decideIB φ = true) (decideIB_eq_true_iff_isSimpleGraphValid.{u, v, w} φ)

end Decidability

end Papers.arxiv_2405_09162
