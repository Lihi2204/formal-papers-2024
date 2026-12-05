module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.RankedTree
public import Papers.arxiv_2401_06596.TreeMSO

/-!
# MSO Encodings of Labeled Paths and Finite Ranked Trees

Formalizes the MSO formulas `φ_path(x)` and `φ_tr(X)` from Section 4 (`main.tex:655-660`) of
Christof Löding and Wolfgang Thomas, *On the Boolean Closure of Deterministic Top-Down Tree
Automata* (`arXiv:2401.06596`), together with the iterated second-order quantifier helpers needed
by `KBoolDecidable.lean`.

## Main definitions

- `gammaList`: enumeration of `PathSym α r = α ⊕ Fin r` from a list enumerating `α`.
- `endsWith`, `isSingletonWord`, `hasChildIn`, `phiPrefClosureDef`: MSO formula combinators over
  `PathSym α r`.
- `exSOIter`, `appendSets`, `soStateIdx`, `soOuterIdx`: iterated second-order quantification.
- `phiPath`: MSO formula `φ_path(x)` characterizing valid labeled paths (`main.tex:656`).
- `phiTree`: MSO formula `φ_tr(X)` characterizing sets `X = t.paths hr` of finite ranked trees
  (`main.tex:658-660`), including root uniqueness and second-order well-foundedness.

## Main results

- `phiPath_realize_iff`: `phiPath` characterizes `IsLabeledPath rank hr`.
- `phiTree_realize_iff`: `phiTree` characterizes `{t.paths hr | t : RankedTree rank}`.
-/

namespace Papers.arxiv_2401_06596

public section

/-! ### Helper lemmas for `bigOr`/`bigAnd` over mapped lists and `Fin.cons` -/

/-- Realization of `MSOFormula.bigOr` over a mapped list. -/
theorem MSOFormula.realize_bigOr_map {Γ ι : Type*} {m k : ℕ} (l : List ι)
    (f : ι → MSOFormula Γ m k) (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.bigOr (l.map f)).Realize xs Xs ↔ ∃ a ∈ l, (f a).Realize xs Xs := by
  rw [MSOFormula.realize_bigOr]
  simp only [List.mem_map, exists_exists_and_eq_and]

/-- Realization of `MSOFormula.bigAnd` over a mapped list. -/
theorem MSOFormula.realize_bigAnd_map {Γ ι : Type*} {m k : ℕ} (l : List ι)
    (f : ι → MSOFormula Γ m k) (xs : Fin m → List Γ) (Xs : Fin k → Set (List Γ)) :
    (MSOFormula.bigAnd (l.map f)).Realize xs Xs ↔ ∀ a ∈ l, (f a).Realize xs Xs := by
  rw [MSOFormula.realize_bigAnd]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private theorem fin_cons_two {α : Type*} {n : ℕ} (a b c : α) (f : Fin n → α) :
    @Fin.cons (n + 2) (fun _ => α) a
      (@Fin.cons (n + 1) (fun _ => α) b (@Fin.cons n (fun _ => α) c f))
      (2 : Fin (n + 3)) = c :=
  rfl

/-! ### Enumerations and MSO combinators over `PathSym α r` -/

/-- Complete list of symbols in `PathSym α r = α ⊕ Fin r` built from an enumeration `αList` of `α`.
-/
def gammaList {α : Type*} (αList : List α) (r : ℕ) : List (PathSym α r) :=
  αList.map Sum.inl ++ (List.finRange r).map Sum.inr

/-- Every `γ : PathSym α r` occurs in `gammaList αList r` when `αList` enumerates `α`. -/
theorem mem_gammaList {α : Type*} {αList : List α} (hα : ∀ a : α, a ∈ αList) {r : ℕ}
    (γ : PathSym α r) : γ ∈ gammaList αList r := by
  dsimp only [gammaList]
  rw [List.mem_append, List.mem_map, List.mem_map]
  cases γ with
  | inl a => exact Or.inl ⟨a, hα a, rfl⟩
  | inr d => exact Or.inr ⟨d, List.mem_finRange d, rfl⟩

/-- MSO formula expressing that node `x_i` ends with letter `γ`, i.e. `∃ z, x_i = z ++ [γ]`. -/
def endsWith {α : Type*} {r m k : ℕ} (γ : PathSym α r) (i : Fin m) :
    MSOFormula (PathSym α r) m k :=
  MSOFormula.exFO (MSOFormula.succ γ 0 i.succ)

/-- Semantics of `endsWith`. -/
theorem realize_endsWith {α : Type*} {r m k : ℕ} (γ : PathSym α r) (i : Fin m)
    (xs : Fin m → List (PathSym α r)) (Xs : Fin k → Set (List (PathSym α r))) :
    (endsWith γ i).Realize xs Xs ↔ ∃ z : List (PathSym α r), xs i = z ++ [γ] := by
  simp [endsWith]

/-- MSO formula expressing that node `x_i` equals the length-1 word `[γ]`. -/
def isSingletonWord {α : Type*} {r m k : ℕ} (αList : List α) (γ : PathSym α r)
    (i : Fin m) : MSOFormula (PathSym α r) m k :=
  MSOFormula.exFO ((MSOFormula.isRootList (gammaList αList r) 0).and (MSOFormula.succ γ 0 i.succ))

/-- Semantics of `isSingletonWord`. -/
theorem realize_isSingletonWord {α : Type*} {r m k : ℕ} {αList : List α}
    (hα : ∀ a : α, a ∈ αList) (γ : PathSym α r) (i : Fin m)
    (xs : Fin m → List (PathSym α r)) (Xs : Fin k → Set (List (PathSym α r))) :
    (isSingletonWord αList γ i).Realize xs Xs ↔ xs i = [γ] := by
  simp only [isSingletonWord, MSOFormula.realize_exFO, MSOFormula.realize_and,
    MSOFormula.isRootList_realize (mem_gammaList hα), MSOFormula.realize_succ,
    Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨z, rfl, h⟩; exact h
  · intro h; exact ⟨[], rfl, h⟩

/-- MSO formula expressing `xs i ++ [γ] ∈ Xs X`. -/
def hasChildIn {α : Type*} {r m k : ℕ} (γ : PathSym α r) (i : Fin m) (X : Fin k) :
    MSOFormula (PathSym α r) m k :=
  MSOFormula.exFO ((MSOFormula.succ γ i.succ 0).and (MSOFormula.mem 0 X))

/-- Semantics of `hasChildIn`. -/
theorem realize_hasChildIn {α : Type*} {r m k : ℕ} (γ : PathSym α r) (i : Fin m)
    (X : Fin k) (xs : Fin m → List (PathSym α r)) (Xs : Fin k → Set (List (PathSym α r))) :
    (hasChildIn γ i X).Realize xs Xs ↔ xs i ++ [γ] ∈ Xs X := by
  simp only [hasChildIn, MSOFormula.realize_exFO, MSOFormula.realize_and,
    MSOFormula.realize_succ, MSOFormula.realize_mem, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨z, rfl, hz⟩; exact hz
  · intro h; exact ⟨xs i ++ [γ], rfl, h⟩

/-- Prefix-closure defining formula `∀ u, u ∈ X' ↔ ∃ w, w ∈ X ∧ u <+: w` with `X' = 0, X = 1`. -/
def phiPrefClosureDef {α : Type*} (αList : List α) (r : ℕ) :
    MSOFormula (PathSym α r) 0 2 :=
  MSOFormula.allFO <|
    (MSOFormula.mem 0 0).iff <|
      MSOFormula.exFO <|
        (MSOFormula.mem 0 1).and (MSOFormula.prefixFormulaList (gammaList αList r) 1 0)

/-- Semantics of `phiPrefClosureDef`. -/
theorem realize_phiPrefClosureDef {α : Type*} {r : ℕ} {αList : List α}
    (hα : ∀ a : α, a ∈ αList) (X' X : Set (List (PathSym α r))) :
    (phiPrefClosureDef αList r).Realize Fin.elim0 (Fin.cons X' (Fin.cons X Fin.elim0)) ↔
      ∀ u, u ∈ X' ↔ ∃ w ∈ X, u <+: w := by
  simp only [phiPrefClosureDef, MSOFormula.realize_allFO, MSOFormula.realize_iff,
    MSOFormula.realize_mem, MSOFormula.realize_exFO, MSOFormula.realize_and,
    MSOFormula.prefixFormulaList_realize (mem_gammaList hα), Fin.cons_zero, Fin.cons_one]

/-- Iterated existential second-order quantification binding `m` fresh set variables. -/
def exSOIter {Γ : Type*} : ∀ (m : ℕ) {n k : ℕ},
    MSOFormula Γ n (k + m) → MSOFormula Γ n k
  | 0, _, _, φ => φ
  | m + 1, _, _, φ => exSOIter m φ.exSO

/-- Concatenate `m` newly bound set variables in front of `k` outer set variables. -/
def appendSets {Γ : Type*} : ∀ {m k : ℕ},
    (Fin m → Set (List Γ)) → (Fin k → Set (List Γ)) → (Fin (k + m) → Set (List Γ))
  | 0, _, _, Xs => Xs
  | _ + 1, _, Zs, Xs => Fin.cons (Zs 0) (appendSets (fun i => Zs i.succ) Xs)

/-- Index of the `q`-th newly quantified set variable inside `k + m`. -/
def soStateIdx {m : ℕ} (k : ℕ) (q : Fin m) : Fin (k + m) :=
  ⟨q.val, by omega⟩

/-- Index of the `j`-th outer set variable inside `k + m`. -/
def soOuterIdx {k : ℕ} (m : ℕ) (j : Fin k) : Fin (k + m) :=
  ⟨m + j.val, by omega⟩

/-- Lookup lemma for `appendSets` at a newly quantified variable index. -/
theorem appendSets_stateIdx {Γ : Type*} :
    ∀ {m k : ℕ} (Zs : Fin m → Set (List Γ)) (Xs : Fin k → Set (List Γ)) (q : Fin m),
      appendSets Zs Xs (soStateIdx k q) = Zs q
  | 0, _, _, _, q => Fin.elim0 q
  | _ + 1, k, Zs, Xs, q => by
      refine Fin.cases ?_ ?_ q
      · rfl
      · intro q'
        change appendSets (fun i => Zs i.succ) Xs (soStateIdx k q') = Zs q'.succ
        exact appendSets_stateIdx (fun i => Zs i.succ) Xs q'

/-- Lookup lemma for `appendSets` at an outer variable index. -/
theorem appendSets_outerIdx {Γ : Type*} :
    ∀ {m k : ℕ} (Zs : Fin m → Set (List Γ)) (Xs : Fin k → Set (List Γ)) (j : Fin k),
      appendSets Zs Xs (soOuterIdx m j) = Xs j
  | 0, _, _, Xs, j => by
      change Xs ⟨0 + j.val, _⟩ = Xs j
      congr 1; apply Fin.ext; simp
  | m + 1, k, Zs, Xs, j => by
      have hidx : soOuterIdx (m + 1) j = (soOuterIdx m j).succ := by
        apply Fin.ext; simp [soOuterIdx]; omega
      rw [hidx]
      dsimp only [appendSets]
      rw [Fin.cons_succ]
      exact appendSets_outerIdx (fun i => Zs i.succ) Xs j

/-- Semantics of `exSOIter`. -/
theorem realize_exSOIter {Γ : Type*} :
    ∀ (m : ℕ) {n k : ℕ} (φ : MSOFormula Γ n (k + m))
      (xs : Fin n → List Γ) (Xs : Fin k → Set (List Γ)),
      (exSOIter m φ).Realize xs Xs ↔
        ∃ Zs : Fin m → Set (List Γ), φ.Realize xs (appendSets Zs Xs)
  | 0, _, _, φ, xs, Xs => by
      dsimp only [exSOIter]
      constructor
      · intro h; exact ⟨Fin.elim0, h⟩
      · rintro ⟨_, h⟩; exact h
  | m + 1, _, _, φ, xs, Xs => by
      dsimp only [exSOIter]
      rw [realize_exSOIter m φ.exSO xs Xs]
      simp only [MSOFormula.realize_exSO]
      constructor
      · rintro ⟨Zs', Z₀, h⟩
        refine ⟨Fin.cons Z₀ Zs', ?_⟩
        have hEq : appendSets (Fin.cons Z₀ Zs') Xs = Fin.cons Z₀ (appendSets Zs' Xs) := by
          dsimp only [appendSets]; simp
        rwa [hEq]
      · rintro ⟨Zs, h⟩
        exact ⟨fun i => Zs i.succ, Zs 0, h⟩

/-! ### `phiPath`: MSO characterization of valid labeled paths (`main.tex:656`) -/

/-- MSO formula `φ_path(x)` (`main.tex:656`) expressing that node `x` of the infinite `Γ`-tree is
a valid labeled path in `IsLabeledPath rank hr`. -/
def phiPath {α : Type*} (rank : α → ℕ) {r : ℕ} (αList : List α) :
    MSOFormula (PathSym α r) 1 0 :=
  let γL := gammaList αList r
  let cNotRoot : MSOFormula (PathSym α r) 1 0 := (MSOFormula.isRootList γL 0).not
  let cEndsLeaf : MSOFormula (PathSym α r) 1 0 :=
    MSOFormula.bigOr ((αList.filter fun a => decide (rank a = 0)).map fun a =>
      endsWith (Sum.inl a) 0)
  let cPref : MSOFormula (PathSym α r) 1 0 :=
    MSOFormula.allFO <| MSOFormula.allFO <|
      MSOFormula.imp
        ((MSOFormula.prefixFormulaList γL 0 2).and (MSOFormula.anySuccList γL 1 0))
        (((MSOFormula.isRootList γL 1).imp
            (MSOFormula.bigOr (αList.map fun a => MSOFormula.succ (Sum.inl a) 1 0))).and <|
         (MSOFormula.bigAnd (αList.map fun a =>
            (endsWith (Sum.inl a) 1).imp
              (MSOFormula.bigOr (((List.finRange r).filter fun d => decide (d.val < rank a)).map
                fun d => MSOFormula.succ (Sum.inr d) 1 0)))).and <|
         (MSOFormula.finAnd fun d : Fin r =>
            (endsWith (Sum.inr d) 1).imp
              (MSOFormula.bigOr (αList.map fun b => MSOFormula.succ (Sum.inl b) 1 0))))
  cNotRoot.and (cEndsLeaf.and cPref)

private theorem isLabeledPath_ends_leaf {α : Type*} {rank : α → ℕ} {r : ℕ}
    {hr : ∀ a, rank a ≤ r} {w : List (PathSym α r)} (hw : IsLabeledPath rank hr w) :
    ∃ (a : α) (z : List (PathSym α r)), rank a = 0 ∧ w = z ++ [Sum.inl a] := by
  induction hw with
  | leaf a ha => exact ⟨a, [], ha, rfl⟩
  | step a d _ _ ih =>
    rcases ih with ⟨b, z, hb, rfl⟩
    exact ⟨b, Sum.inl a :: Sum.inr d :: z, hb, rfl⟩

private theorem isLabeledPath_prefix_step {α : Type*} {rank : α → ℕ} {r : ℕ}
    {hr : ∀ a, rank a ≤ r} {w : List (PathSym α r)} (hw : IsLabeledPath rank hr w) :
    ∀ {y : List (PathSym α r)} {γ : PathSym α r}, y ++ [γ] <+: w →
      (y = [] → ∃ a : α, γ = Sum.inl a) ∧
      (∀ (a : α) (p : List (PathSym α r)), y = p ++ [Sum.inl a] →
        ∃ d : Fin r, d.val < rank a ∧ γ = Sum.inr d) ∧
      (∀ (d : Fin r) (p : List (PathSym α r)), y = p ++ [Sum.inr d] →
        ∃ b : α, γ = Sum.inl b) := by
  induction hw with
  | leaf a ha =>
    intro y γ hpre
    rcases hpre with ⟨rest, hrest⟩
    cases y with
    | nil =>
      simp only [List.nil_append, List.cons_append] at hrest
      injection hrest with h1 _
      refine ⟨fun _ => ⟨a, h1⟩, fun _ p hp => ?_, fun _ p hp => ?_⟩
      · exact (List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _) hp.symm).elim
      · exact (List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _) hp.symm).elim
    | cons x y' =>
      have hlen : (x :: y' ++ [γ]).length ≤ ([Sum.inl a] : List (PathSym α r)).length := by
        rw [← hrest]; simp
      simp at hlen
  | step a d hd hπ ih =>
    intro y γ hpre
    cases y with
    | nil =>
      rcases hpre with ⟨rest, hrest⟩
      simp only [List.nil_append, List.cons_append] at hrest
      injection hrest with h1 _
      refine ⟨fun _ => ⟨a, h1⟩, fun _ p hp => ?_, fun _ p hp => ?_⟩
      · exact (List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _) hp.symm).elim
      · exact (List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _) hp.symm).elim
    | cons x₁ y₁ =>
      rcases hpre with ⟨rest, hrest⟩
      simp only [List.cons_append] at hrest
      injection hrest with hx₁ hrest₁
      subst hx₁
      cases y₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append] at hrest₁
        injection hrest₁ with hγ _
        refine ⟨fun h => (List.cons_ne_nil _ _ h).elim, fun a' p hp => ?_, fun d' p hp => ?_⟩
        · cases p with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, Sum.inl.injEq, and_true] at hp
            subst hp
            exact ⟨d, hd, hγ⟩
          | cons _ _ =>
            have hlen := congrArg List.length hp; simp at hlen
        · cases p with
          | nil => simp at hp
          | cons _ _ => have hlen := congrArg List.length hp; simp at hlen
      | cons x₂ y₂ =>
        simp only [List.cons_append] at hrest₁
        injection hrest₁ with hx₂ hrest₂
        subst hx₂
        have hpre' : y₂ ++ [γ] <+: _ := ⟨rest, hrest₂⟩
        have hih := ih hpre'
        refine ⟨fun h => (List.cons_ne_nil _ _ h).elim, fun a' p hp => ?_, fun d' p hp => ?_⟩
        · cases p with
          | nil => have hlen := congrArg List.length hp; simp at hlen
          | cons _ p₁ =>
            cases p₁ with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
              exact (Sum.inl_ne_inr hp.2.1.symm).elim
            | cons _ p₂ =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact hih.2.1 a' p₂ hp.2.2
        · cases p with
          | nil => have hlen := congrArg List.length hp; simp at hlen
          | cons _ p₁ =>
            cases p₁ with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
              exact hih.1 hp.2.2
            | cons _ p₂ =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact hih.2.2 d' p₂ hp.2.2

/-- Correctness of `phiPath`: when `αList` enumerates `α`, `phiPath` holds on `w` iff
`IsLabeledPath rank hr w`. -/
theorem phiPath_realize_iff {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {αList : List α} (hα : ∀ a : α, a ∈ αList) (w : List (PathSym α r)) :
    (phiPath (r := r) rank αList).Realize (Fin.cons w Fin.elim0) Fin.elim0 ↔
      IsLabeledPath rank hr w := by
  have hγ := mem_gammaList (r := r) hα
  dsimp only [phiPath]
  simp only [MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.isRootList_realize hγ, MSOFormula.realize_bigOr_map, MSOFormula.realize_bigAnd_map,
    MSOFormula.realize_finAnd, MSOFormula.realize_allFO, MSOFormula.realize_imp,
    MSOFormula.prefixFormulaList_realize hγ, MSOFormula.realize_anySuccList,
    realize_endsWith, MSOFormula.realize_succ, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and, Fin.cons_zero, Fin.cons_one, fin_cons_two]
  constructor
  · intro ⟨hne, hleaf, hpref⟩
    have hrec : ∀ (n : ℕ) (u : List (PathSym α r)), u.length = n →
        u ≠ [] →
        (∃ a : α, rank a = 0 ∧ ∃ z, u = z ++ [Sum.inl a]) →
        (∀ y γ, y ++ [γ] <+: u →
          (y = [] → ∃ a : α, γ = Sum.inl a) ∧
          (∀ a p, y = p ++ [Sum.inl a] → ∃ d : Fin r, d.val < rank a ∧ γ = Sum.inr d) ∧
          (∀ d p, y = p ++ [Sum.inr d] → ∃ b : α, γ = Sum.inl b)) →
        IsLabeledPath rank hr u := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro u hlen hu_ne hu_leaf hu_pref
        cases u with
        | nil => exact (hu_ne rfl).elim
        | cons γ₀ rest =>
          have h0 := (hu_pref [] γ₀ ⟨rest, rfl⟩).1 rfl
          rcases h0 with ⟨a, rfl⟩
          cases rest with
          | nil =>
            rcases hu_leaf with ⟨a', ha', z, hz⟩
            cases z with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, Sum.inl.injEq, and_true] at hz
              subst hz
              exact .leaf a ha'
            | cons _ _ =>
              have hl := congrArg List.length hz; simp at hl
          | cons γ₁ rest' =>
            have h1 := (hu_pref [Sum.inl a] γ₁ ⟨rest', rfl⟩).2.1 a [] rfl
            rcases h1 with ⟨d, hd, rfl⟩
            have hrest'_ne : rest' ≠ [] := by
              intro hnil; subst hnil
              rcases hu_leaf with ⟨a', _, z, hz⟩
              have hlast := congrArg List.getLast? hz
              simp at hlast
            have hrest'_leaf : ∃ b : α, rank b = 0 ∧ ∃ z, rest' = z ++ [Sum.inl b] := by
              rcases hu_leaf with ⟨b, hb, z, hz⟩
              cases z with
              | nil => have hl := congrArg List.length hz; simp at hl
              | cons x₁ z₁ =>
                cases z₁ with
                | nil =>
                  have hl : rest' = [] := by
                    have h := congrArg List.length hz
                    simp only [List.length_cons, List.length_append, List.length_nil] at h
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  exact (hrest'_ne hl).elim
                | cons x₂ z₂ =>
                  simp only [List.cons_append, List.cons.injEq] at hz
                  exact ⟨b, hb, z₂, hz.2.2⟩
            have hrest'_pref : ∀ y γ, y ++ [γ] <+: rest' →
                (y = [] → ∃ b : α, γ = Sum.inl b) ∧
                (∀ b p, y = p ++ [Sum.inl b] → ∃ d' : Fin r, d'.val < rank b ∧ γ = Sum.inr d') ∧
                (∀ d' p, y = p ++ [Sum.inr d'] → ∃ b : α, γ = Sum.inl b) := by
              intro y γ hpy
              have hpy' : (Sum.inl a :: Sum.inr d :: y) ++ [γ] <+:
                  Sum.inl a :: Sum.inr d :: rest' := by
                rcases hpy with ⟨t, ht⟩
                exact ⟨t, by simpa using congrArg (fun l => Sum.inl a :: Sum.inr d :: l) ht⟩
              have hstep := hu_pref (Sum.inl a :: Sum.inr d :: y) γ hpy'
              refine ⟨fun hy => ?_, fun b p hp => ?_, fun d' p hp => ?_⟩
              · subst hy
                exact hstep.2.2 d [Sum.inl a] rfl
              · exact hstep.2.1 b (Sum.inl a :: Sum.inr d :: p) (by simp [hp])
              · exact hstep.2.2 d' (Sum.inl a :: Sum.inr d :: p) (by simp [hp])
            have hlt : rest'.length < n := by
              simp only [List.length_cons] at hlen
              omega
            exact .step a d hd (ih rest'.length hlt rest' rfl hrest'_ne hrest'_leaf hrest'_pref)
    refine hrec w.length w rfl hne ?_ ?_
    · rcases hleaf with ⟨a, ⟨_, ha⟩, z, hz⟩
      exact ⟨a, ha, z, hz⟩
    · intro y γ hpre
      have hst := hpref y (y ++ [γ]) ⟨hpre, γ, hγ γ, rfl⟩
      refine ⟨fun hy => ?_, fun a p hp => ?_, fun d p hp => ?_⟩
      · rcases hst.1 hy with ⟨a, _, heq⟩
        exact ⟨a, (List.cons.inj (List.append_cancel_left heq)).1⟩
      · rcases hst.2.1 a (hα a) ⟨p, hp⟩ with ⟨d, hd, heq⟩
        exact ⟨d, hd, (List.cons.inj (List.append_cancel_left heq)).1⟩
      · rcases hst.2.2 d ⟨p, hp⟩ with ⟨b, _, heq⟩
        exact ⟨b, (List.cons.inj (List.append_cancel_left heq)).1⟩
  · intro hw
    rcases isLabeledPath_ends_leaf hw with ⟨a₀, z₀, ha₀, hz₀⟩
    refine ⟨?_, ⟨a₀, ⟨hα a₀, ha₀⟩, z₀, hz₀⟩, ?_⟩
    · intro hnil; rw [hnil] at hz₀
      exact List.append_ne_nil_of_right_ne_nil z₀ (List.cons_ne_nil _ _) hz₀.symm
    · rintro y z ⟨hpre, γ, _, rfl⟩
      have hst := isLabeledPath_prefix_step hw hpre
      refine ⟨fun hy => ?_, fun a _ ⟨p, hp⟩ => ?_, fun d ⟨p, hp⟩ => ?_⟩
      · rcases hst.1 hy with ⟨a, rfl⟩
        exact ⟨a, hα a, rfl⟩
      · rcases hst.2.1 a p hp with ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩
      · rcases hst.2.2 d p hp with ⟨b, rfl⟩
        exact ⟨b, hα b, rfl⟩

/-! ### `phiTree`: MSO characterization of finite ranked tree encodings (`main.tex:658-660`) -/

/-- MSO formula `φ_tr(X)` (`main.tex:658-660`) expressing that `X ⊆ Γ*` equals `t.paths hr` for
some finite ranked tree `t : RankedTree rank`. -/
def phiTree {α : Type*} (rank : α → ℕ) {r : ℕ} (αList : List α) :
    MSOFormula (PathSym α r) 0 1 :=
  let γL := gammaList αList r
  let cNonempty : MSOFormula (PathSym α r) 0 2 := MSOFormula.nonemptySO 1
  let cAllPaths : MSOFormula (PathSym α r) 0 2 :=
    MSOFormula.allFO <|
      (MSOFormula.mem 0 1).imp ((phiPath (r := r) rank αList).mapVars id Fin.elim0)
  let cRootUniq : MSOFormula (PathSym α r) 0 2 :=
    MSOFormula.allFO <| MSOFormula.allFO <|
      ((MSOFormula.mem 1 0).and
        (MSOFormula.bigOr (αList.map fun a => isSingletonWord αList (Sum.inl a) 1))).imp <|
      ((MSOFormula.mem 0 0).and
        (MSOFormula.bigOr (αList.map fun b => isSingletonWord αList (Sum.inl b) 0))).imp <|
      MSOFormula.eq 1 0
  let cSymChildren : MSOFormula (PathSym α r) 0 2 :=
    MSOFormula.allFO <|
      (MSOFormula.mem 0 0).imp <|
        MSOFormula.bigAnd (αList.map fun a =>
          (endsWith (Sum.inl a) 0).imp <|
            MSOFormula.finAnd fun d : Fin r =>
              if d.val < rank a then hasChildIn (Sum.inr d) 0 0
              else (hasChildIn (Sum.inr d) 0 0).not)
  let cDirChildren : MSOFormula (PathSym α r) 0 2 :=
    MSOFormula.allFO <|
      (MSOFormula.mem 0 0).imp <|
        MSOFormula.finAnd fun d : Fin r =>
          (endsWith (Sum.inr d) 0).imp <|
            MSOFormula.exFO <|
              ((MSOFormula.bigOr (αList.map fun b => MSOFormula.succ (Sum.inl b) 1 0)).and
                (MSOFormula.mem 0 0)).and <|
              MSOFormula.allFO <|
                ((MSOFormula.bigOr (αList.map fun b' => MSOFormula.succ (Sum.inl b') 2 0)).and
                  (MSOFormula.mem 0 0)).imp (MSOFormula.eq 0 1)
  let cWellFounded : MSOFormula (PathSym α r) 0 2 :=
    MSOFormula.allSO <|
      ((MSOFormula.subsetSO 0 1).and (MSOFormula.nonemptySO 0)).imp <|
        MSOFormula.exFO <|
          (MSOFormula.mem 0 0).and <|
            MSOFormula.not <|
              MSOFormula.exFO <|
                (MSOFormula.mem 0 0).and (MSOFormula.anySuccList γL 1 0)
  MSOFormula.exSO <|
    (phiPrefClosureDef αList r).and <|
    cNonempty.and <| cAllPaths.and <| cRootUniq.and <|
    cSymChildren.and <| cDirChildren.and cWellFounded

private def RankedTree.maxPathLen {α : Type*} {rank : α → ℕ} : RankedTree rank → ℕ
  | .node _ ch =>
      1 + ((List.finRange _).map fun i => 1 + (ch i).maxPathLen).foldr max 0

private theorem foldr_max_ge {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem RankedTree.paths_length_le {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) (t : RankedTree rank) {w : List (PathSym α r)}
    (hw : w ∈ t.paths hr) : w.length ≤ t.maxPathLen := by
  induction t generalizing w with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [paths_node_zero hr a ha] at hw
      rw [Set.mem_singleton_iff.mp hw]
      simp [maxPathLen]
    · rw [paths_node_ne_zero hr a ha] at hw
      rcases Set.mem_iUnion.mp hw with ⟨i, π, hπ, rfl⟩
      have hsub := ih i hπ
      have hmem : 1 + (ch i).maxPathLen ∈
          ((List.finRange (rank a)).map fun j => 1 + (ch j).maxPathLen) :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hge := foldr_max_ge hmem
      simp only [List.length_cons, maxPathLen]
      omega

private theorem prefixClosure_paths_step {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) (t : RankedTree rank) :
    let X' : Set (List (PathSym α r)) := {u | ∃ w ∈ t.paths hr, u <+: w}
    (∀ u ∈ X', ∀ a : α, (∃ p, u = p ++ [Sum.inl a]) → ∀ d : Fin r,
      u ++ [Sum.inr d] ∈ X' ↔ d.val < rank a) ∧
    (∀ u ∈ X', ∀ d : Fin r, (∃ p, u = p ++ [Sum.inr d]) →
      ∃! b : α, u ++ [Sum.inl b] ∈ X') := by
  induction t with
  | node a₀ ch ih =>
    intro X'
    constructor
    · intro u hu a ⟨p, hp⟩ d
      rcases hu with ⟨w, hw, hpre⟩
      by_cases ha₀ : rank a₀ = 0
      · rw [RankedTree.paths_node_zero hr a₀ ha₀] at hw
        rw [Set.mem_singleton_iff.mp hw] at hpre
        have ha_eq : a = a₀ := by
          rcases hpre with ⟨rest, hrest⟩
          rw [hp] at hrest
          cases p with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq, Sum.inl.injEq] at hrest
            exact hrest.1
          | cons _ _ => have hl := congrArg List.length hrest; simp at hl
        subst ha_eq
        simp only [ha₀, Nat.not_lt_zero, iff_false]
        rintro ⟨w', hw', hpre'⟩
        rw [RankedTree.paths_node_zero hr a ha₀] at hw'
        rw [Set.mem_singleton_iff.mp hw'] at hpre'
        have hl := hpre'.length_le; rw [hp] at hl; simp at hl
      · rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw
        rcases Set.mem_iUnion.mp hw with ⟨i₀, π₀, hπ₀, rfl⟩
        cases p with
        | nil =>
          simp only [List.nil_append] at hp
          subst hp
          rcases hpre with ⟨rest, hrest⟩
          simp only [List.cons_append, List.cons.injEq, Sum.inl.injEq] at hrest
          have ha_eq : a = a₀ := hrest.1
          subst ha_eq
          constructor
          · rintro ⟨w', hw', hpre'⟩
            rw [RankedTree.paths_node_ne_zero hr a ha₀] at hw'
            rcases Set.mem_iUnion.mp hw' with ⟨j, π', _, rfl⟩
            rcases hpre' with ⟨t', ht'⟩
            simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inr.injEq] at ht'
            have hdv : d.val = j.val := congrArg Fin.val ht'.2.1
            rw [hdv]; exact j.isLt
          · intro hd
            let j : Fin (rank a) := ⟨d.val, hd⟩
            rcases (ch j).paths_nonempty hr with ⟨π', hπ'⟩
            refine ⟨Sum.inl a :: Sum.inr d :: π', ?_, ⟨π', rfl⟩⟩
            rw [RankedTree.paths_node_ne_zero hr a ha₀]
            exact Set.mem_iUnion.mpr ⟨j, π', hπ', rfl⟩
        | cons x₁ p₁ =>
          cases p₁ with
          | nil =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
            exact (Sum.inl_ne_inr hrest.2.1).elim
          | cons x₂ p₂ =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.cons.injEq] at hrest
            rcases hrest with ⟨rfl, rfl, hrest'⟩
            have hu' : p₂ ++ [Sum.inl a] ∈ {u | ∃ w ∈ (ch i₀).paths hr, u <+: w} :=
              ⟨π₀, hπ₀, ⟨rest, hrest'⟩⟩
            have hih := (ih i₀).1 (p₂ ++ [Sum.inl a]) hu' a ⟨p₂, rfl⟩ d
            rw [← hih]
            constructor
            · rintro ⟨w', hw', hpre'⟩
              rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw'
              rcases Set.mem_iUnion.mp hw' with ⟨j, π', hπ', rfl⟩
              rw [hp] at hpre'
              rcases hpre' with ⟨t', ht'⟩
              simp only [List.cons_append, List.cons.injEq, Sum.inr.injEq] at ht'
              have hj : j = i₀ := Fin.ext (congrArg Fin.val ht'.2.1).symm
              subst hj
              exact ⟨π', hπ', ⟨t', by simpa using ht'.2.2⟩⟩
            · rintro ⟨π', hπ', ⟨t', ht'⟩⟩
              refine ⟨Sum.inl a₀ :: Sum.inr ⟨i₀.val, lt_of_lt_of_le i₀.isLt (hr a₀)⟩ :: π', ?_, ?_⟩
              · rw [RankedTree.paths_node_ne_zero hr a₀ ha₀]
                exact Set.mem_iUnion.mpr ⟨i₀, π', hπ', rfl⟩
              · exact ⟨t', by rw [hp]; simpa using ht'⟩
    · intro u hu d ⟨p, hp⟩
      rcases hu with ⟨w, hw, hpre⟩
      by_cases ha₀ : rank a₀ = 0
      · rw [RankedTree.paths_node_zero hr a₀ ha₀] at hw
        rw [Set.mem_singleton_iff.mp hw, hp] at hpre
        rcases hpre with ⟨rest, hrest⟩
        cases p with
        | nil => simp at hrest
        | cons _ _ => have hl := congrArg List.length hrest; simp at hl
      · rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw
        rcases Set.mem_iUnion.mp hw with ⟨i₀, π₀, hπ₀, rfl⟩
        cases p with
        | nil =>
          rw [hp] at hpre
          rcases hpre with ⟨rest, hrest⟩
          simp at hrest
        | cons x₁ p₁ =>
          cases p₁ with
          | nil =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inr.injEq] at hrest
            rcases hrest with ⟨rfl, hd_eq, _⟩
            refine ⟨(ch i₀).rootLabel, ?_, ?_⟩
            · rcases (ch i₀).paths_nonempty hr with ⟨π', hπ'⟩
              rcases (ch i₀).head_eq_of_mem_paths hr hπ' with ⟨tl, htl⟩
              refine ⟨Sum.inl a₀ :: Sum.inr d :: π', ?_, ⟨tl, ?_⟩⟩
              · rw [RankedTree.paths_node_ne_zero hr a₀ ha₀]
                exact Set.mem_iUnion.mpr ⟨i₀, π', hπ', by rw [hd_eq]⟩
              · rw [hp, htl]; simp
            · intro b ⟨w', hw', hpre'⟩
              rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw'
              rcases Set.mem_iUnion.mp hw' with ⟨j, π', hπ', rfl⟩
              rcases (ch j).head_eq_of_mem_paths hr hπ' with ⟨tl, htl⟩
              rw [hp, htl] at hpre'
              rcases hpre' with ⟨t', ht'⟩
              simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inr.injEq,
                Sum.inl.injEq] at ht'
              have hj : j = i₀ := Fin.ext (by
                have h1 := congrArg Fin.val ht'.2.1
                have h2 := congrArg Fin.val hd_eq
                exact h1.symm.trans h2)
              subst hj
              exact ht'.2.2.1
          | cons x₂ p₂ =>
            rw [hp] at hpre
            rcases hpre with ⟨rest, hrest⟩
            simp only [List.cons_append, List.cons.injEq] at hrest
            rcases hrest with ⟨rfl, rfl, hrest'⟩
            have hu' : p₂ ++ [Sum.inr d] ∈ {u | ∃ w ∈ (ch i₀).paths hr, u <+: w} :=
              ⟨π₀, hπ₀, ⟨rest, hrest'⟩⟩
            rcases (ih i₀).2 (p₂ ++ [Sum.inr d]) hu' d ⟨p₂, rfl⟩ with ⟨b₀, hb₀, huniq⟩
            refine ⟨b₀, ?_, ?_⟩
            · rcases hb₀ with ⟨π', hπ', ⟨t', ht'⟩⟩
              refine ⟨Sum.inl a₀ :: Sum.inr ⟨i₀.val, lt_of_lt_of_le i₀.isLt (hr a₀)⟩ :: π', ?_, ?_⟩
              · rw [RankedTree.paths_node_ne_zero hr a₀ ha₀]
                exact Set.mem_iUnion.mpr ⟨i₀, π', hπ', rfl⟩
              · exact ⟨t', by rw [hp]; simpa using ht'⟩
            · intro b ⟨w', hw', hpre'⟩
              apply huniq
              rw [RankedTree.paths_node_ne_zero hr a₀ ha₀] at hw'
              rcases Set.mem_iUnion.mp hw' with ⟨j, π', hπ', rfl⟩
              rw [hp] at hpre'
              rcases hpre' with ⟨t', ht'⟩
              simp only [List.cons_append, List.cons.injEq, Sum.inr.injEq] at ht'
              have hj : j = i₀ := Fin.ext (congrArg Fin.val ht'.2.1).symm
              subst hj
              exact ⟨π', hπ', ⟨t', by simpa using ht'.2.2⟩⟩

/-- Two-step child relation on `X'` (from a symbol-ending node to a child symbol-ending node). -/
private def Step2 {α : Type*} {r : ℕ} (X' : Set (List (PathSym α r)))
    (v w : {u : List (PathSym α r) // u ∈ X'}) : Prop :=
  ∃ (d : Fin r) (b : α), w.1 ++ [Sum.inr d] ∈ X' ∧ v.1 = w.1 ++ [Sum.inr d] ++ [Sum.inl b]

private theorem wellFounded_step2 {α : Type*} {r : ℕ} {X' : Set (List (PathSym α r))}
    (hwf : ∀ Z : Set (List (PathSym α r)), Z ⊆ X' → Z.Nonempty →
      ∃ z ∈ Z, ∀ z' ∈ Z, ∀ γ : PathSym α r, z' ≠ z ++ [γ]) :
    WellFounded (Step2 X') := by
  let R1 : {u : List (PathSym α r) // u ∈ X'} → {u : List (PathSym α r) // u ∈ X'} → Prop :=
    fun v w => ∃ γ : PathSym α r, v.1 = w.1 ++ [γ]
  have hWF1 : WellFounded R1 := by
    refine ⟨fun x => ?_⟩
    by_contra hnot
    let Z : Set (List (PathSym α r)) := {u | ∃ hu : u ∈ X', ¬ Acc R1 ⟨u, hu⟩}
    have hZsub : Z ⊆ X' := fun _ ⟨hu, _⟩ => hu
    have hZne : Z.Nonempty := ⟨x.1, x.2, hnot⟩
    rcases hwf Z hZsub hZne with ⟨z, ⟨hzX', hzNot⟩, hzMax⟩
    apply hzNot
    refine Acc.intro _ fun y hy => ?_
    by_contra hyNot
    rcases hy with ⟨γ, hγ⟩
    exact hzMax y.1 ⟨y.2, hyNot⟩ γ hγ
  refine Subrelation.wf (r := Relation.TransGen R1) ?_ hWF1.transGen
  rintro v w ⟨d, b, hmid, hEq⟩
  let mid : {u : List (PathSym α r) // u ∈ X'} := ⟨w.1 ++ [Sum.inr d], hmid⟩
  have h1 : R1 v mid := ⟨Sum.inl b, hEq⟩
  have h2 : R1 mid w := ⟨Sum.inr d, rfl⟩
  exact Relation.TransGen.tail (Relation.TransGen.single h1) h2

/-- Construct a finite `RankedTree rank` by single-step recursion on `Acc (Step2 X')`. -/
private noncomputable def buildTreeFromPrefix {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) {X' : Set (List (PathSym α r))}
    (hSym : ∀ u ∈ X', ∀ a : α, (∃ p, u = p ++ [Sum.inl a]) → ∀ d : Fin r,
      u ++ [Sum.inr d] ∈ X' ↔ d.val < rank a)
    (hDir : ∀ u ∈ X', ∀ d : Fin r, (∃ p, u = p ++ [Sum.inr d]) →
      ∃! b : α, u ++ [Sum.inl b] ∈ X')
    (u : {u : List (PathSym α r) // u ∈ X'}) (hAcc : Acc (Step2 X') u) :
    (a : α) → (∃ p, u.1 = p ++ [Sum.inl a]) → RankedTree rank :=
  Acc.rec
    (motive := fun (u : {u : List (PathSym α r) // u ∈ X'}) _ =>
      (a : α) → (∃ p, u.1 = p ++ [Sum.inl a]) → RankedTree rank)
    (fun (u : {u : List (PathSym α r) // u ∈ X'}) _ ih a ha =>
      RankedTree.node a fun i =>
        let d : Fin r := ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩
        let hu1 : u.1 ++ [Sum.inr d] ∈ X' := (hSym u.1 u.2 a ha d).mpr i.isLt
        let hEx := hDir (u.1 ++ [Sum.inr d]) hu1 d ⟨u.1, rfl⟩
        let b := hEx.choose
        let u2 : {u : List (PathSym α r) // u ∈ X'} :=
          ⟨(u.1 ++ [Sum.inr d]) ++ [Sum.inl b], hEx.choose_spec.1⟩
        ih u2 ⟨d, b, hu1, rfl⟩ b ⟨u.1 ++ [Sum.inr d], rfl⟩)
    hAcc

private theorem buildTreeFromPrefix_rootLabel {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) {X' : Set (List (PathSym α r))}
    (hSym : ∀ u ∈ X', ∀ a : α, (∃ p, u = p ++ [Sum.inl a]) → ∀ d : Fin r,
      u ++ [Sum.inr d] ∈ X' ↔ d.val < rank a)
    (hDir : ∀ u ∈ X', ∀ d : Fin r, (∃ p, u = p ++ [Sum.inr d]) →
      ∃! b : α, u ++ [Sum.inl b] ∈ X')
    (u : {u : List (PathSym α r) // u ∈ X'}) (hAcc : Acc (Step2 X') u)
    (a : α) (ha : ∃ p, u.1 = p ++ [Sum.inl a]) :
    (buildTreeFromPrefix hr hSym hDir u hAcc a ha).rootLabel = a := by
  cases hAcc
  exact RankedTree.rootLabel_node a _

private theorem buildTreeFromPrefix_paths {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) {X X' : Set (List (PathSym α r))}
    (hPaths : ∀ w ∈ X, IsLabeledPath rank hr w)
    (hPref : ∀ u, u ∈ X' ↔ ∃ w ∈ X, u <+: w)
    (hSym : ∀ u ∈ X', ∀ a : α, (∃ p, u = p ++ [Sum.inl a]) → ∀ d : Fin r,
      u ++ [Sum.inr d] ∈ X' ↔ d.val < rank a)
    (hDir : ∀ u ∈ X', ∀ d : Fin r, (∃ p, u = p ++ [Sum.inr d]) →
      ∃! b : α, u ++ [Sum.inl b] ∈ X')
    (u : {u : List (PathSym α r) // u ∈ X'}) (hAcc : Acc (Step2 X') u) :
    ∀ (a : α) (ha : ∃ p, u.1 = p ++ [Sum.inl a]) (tail : List (PathSym α r)),
      u.1 ++ tail ∈ X ↔
        Sum.inl a :: tail ∈ (buildTreeFromPrefix hr hSym hDir u hAcc a ha).paths hr := by
  induction hAcc with
  | intro u hStep ih =>
    intro a ha tail
    rcases ha with ⟨p, hp⟩
    by_cases hra : rank a = 0
    · have htree : (buildTreeFromPrefix hr hSym hDir u (Acc.intro u hStep) a ⟨p, hp⟩).paths hr =
          {[Sum.inl a]} := by
        dsimp only [buildTreeFromPrefix]
        exact RankedTree.paths_node_zero hr a hra _
      rw [htree, Set.mem_singleton_iff]
      constructor
      · intro hmem
        cases tail with
        | nil => rfl
        | cons γ rest =>
          have hstep := (isLabeledPath_prefix_step (hPaths _ hmem)
            (y := u.1) (γ := γ) ⟨rest, by simp⟩).2.1 a p hp
          rcases hstep with ⟨d, hd, _⟩
          omega
      · intro heq
        injection heq with _ htail
        subst htail
        simp only [List.append_nil]
        rcases (hPref u.1).mp u.2 with ⟨w, hw, ⟨rest, hrest⟩⟩
        cases rest with
        | nil => simpa [← hrest] using hw
        | cons γ rest' =>
          have hstep := (isLabeledPath_prefix_step (hPaths w hw)
            (y := u.1) (γ := γ) ⟨rest', by simp [← hrest]⟩).2.1 a p hp
          rcases hstep with ⟨d, hd, _⟩
          omega
    · have htree : (buildTreeFromPrefix hr hSym hDir u (Acc.intro u hStep) a ⟨p, hp⟩).paths hr =
          ⋃ i : Fin (rank a),
            (fun π => Sum.inl a :: Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩ :: π) ''
              (buildTreeFromPrefix hr hSym hDir
                ⟨(u.1 ++ [Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩]) ++
                  [Sum.inl (hDir _ ((hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt) _ ⟨u.1, rfl⟩).choose],
                  (hDir _ ((hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt) _ ⟨u.1, rfl⟩).choose_spec.1⟩
                (hStep _ ⟨⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩,
                  (hDir _ ((hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt) _ ⟨u.1, rfl⟩).choose,
                  (hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt, rfl⟩)
                (hDir _ ((hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt) _ ⟨u.1, rfl⟩).choose
                ⟨_, rfl⟩).paths hr := by
        dsimp only [buildTreeFromPrefix]
        exact RankedTree.paths_node_ne_zero hr a hra _
      rw [htree, Set.mem_iUnion]
      constructor
      · intro hmem
        cases tail with
        | nil =>
          simp only [List.append_nil] at hmem
          rcases isLabeledPath_ends_leaf (hPaths _ hmem) with ⟨a', z', ha', hz'⟩
          rw [hp] at hz'
          have hlast := congrArg List.getLast? hz'
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.some.injEq, Sum.inl.injEq] at hlast
          exact (hra (hlast ▸ ha')).elim
        | cons γ₁ rest₁ =>
          have hstep1 := (isLabeledPath_prefix_step (hPaths _ hmem)
            (y := u.1) (γ := γ₁) ⟨rest₁, by simp⟩).2.1 a p hp
          rcases hstep1 with ⟨d, hd, rfl⟩
          cases rest₁ with
          | nil =>
            rcases isLabeledPath_ends_leaf (hPaths _ hmem) with ⟨a', z', _, hz'⟩
            have hlast := congrArg List.getLast? hz'
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq] at hlast
            exact (Sum.inr_ne_inl hlast).elim
          | cons γ₂ tail' =>
            have hstep2 := (isLabeledPath_prefix_step (hPaths _ hmem)
              (y := u.1 ++ [Sum.inr d]) (γ := γ₂) ⟨tail', by simp⟩).2.2 d u.1 rfl
            rcases hstep2 with ⟨b, rfl⟩
            let i : Fin (rank a) := ⟨d.val, hd⟩
            have hd_eq : (⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩ : Fin r) = d := Fin.ext rfl
            have hu1 : u.1 ++ [Sum.inr d] ∈ X' := (hSym u.1 u.2 a ⟨p, hp⟩ d).mpr hd
            have hEx := hDir (u.1 ++ [Sum.inr d]) hu1 d ⟨u.1, rfl⟩
            have hb_mem : (u.1 ++ [Sum.inr d]) ++ [Sum.inl b] ∈ X' :=
              (hPref _).mpr ⟨u.1 ++ Sum.inr d :: Sum.inl b :: tail', hmem, ⟨tail', by simp⟩⟩
            have hb_eq : b = hEx.choose := hEx.choose_spec.2 b hb_mem
            subst hb_eq
            refine ⟨i, Sum.inl hEx.choose :: tail', ?_, by simp [hd_eq]⟩
            let u2 : {u : List (PathSym α r) // u ∈ X'} :=
              ⟨(u.1 ++ [Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩]) ++
                [Sum.inl (hDir _ ((hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt) _ ⟨u.1, rfl⟩).choose],
                (hDir _ ((hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt) _ ⟨u.1, rfl⟩).choose_spec.1⟩
            have hmem' : u2.1 ++ tail' ∈ X := by
              dsimp only [u2]
              simpa [hd_eq] using hmem
            exact (ih u2 ⟨⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩, _,
              (hSym u.1 u.2 a ⟨p, hp⟩ _).mpr i.isLt, rfl⟩ _ ⟨_, rfl⟩ tail').mp hmem'
      · rintro ⟨i, π, hπ, heq⟩
        injection heq with _ htail
        subst htail
        let d : Fin r := ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩
        let hu1 : u.1 ++ [Sum.inr d] ∈ X' := (hSym u.1 u.2 a ⟨p, hp⟩ d).mpr i.isLt
        let hEx := hDir (u.1 ++ [Sum.inr d]) hu1 d ⟨u.1, rfl⟩
        rcases RankedTree.head_eq_of_mem_paths hr hπ with ⟨tail', hπ_eq⟩
        rw [buildTreeFromPrefix_rootLabel] at hπ_eq
        subst hπ_eq
        let u2 : {u : List (PathSym α r) // u ∈ X'} :=
          ⟨(u.1 ++ [Sum.inr d]) ++ [Sum.inl hEx.choose], hEx.choose_spec.1⟩
        have hmem' := (ih u2 ⟨d, hEx.choose, hu1, rfl⟩ hEx.choose ⟨_, rfl⟩ tail').mpr hπ
        simpa [u2] using hmem'

/-- Correctness of `phiTree` (`main.tex:658-660`): when `αList` enumerates `α`, `phiTree` holds on
`X` iff `X = t.paths hr` for some finite ranked tree `t : RankedTree rank`. -/
theorem phiTree_realize_iff {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {αList : List α} (hα : ∀ a : α, a ∈ αList) (X : Set (List (PathSym α r))) :
    (phiTree (r := r) rank αList).Realize Fin.elim0 (Fin.cons X Fin.elim0) ↔
      ∃ t : RankedTree rank, X = t.paths hr := by
  have hγ := mem_gammaList (r := r) hα
  dsimp only [phiTree]
  simp only [MSOFormula.realize_exSO, MSOFormula.realize_and, realize_phiPrefClosureDef hα,
    MSOFormula.realize_nonemptySO, MSOFormula.realize_allFO, MSOFormula.realize_imp,
    MSOFormula.realize_mem, MSOFormula.mapVars_realize, MSOFormula.realize_bigOr_map,
    MSOFormula.realize_bigAnd_map, MSOFormula.realize_finAnd, MSOFormula.realize_exFO,
    MSOFormula.realize_allSO, MSOFormula.realize_subsetSO, MSOFormula.realize_not,
    MSOFormula.realize_anySuccList, MSOFormula.realize_eq, MSOFormula.realize_succ,
    realize_endsWith, realize_isSingletonWord hα, Fin.cons_zero, Fin.cons_one, fin_cons_two]
  constructor
  · rintro ⟨X', hPref, hNe, hAllPaths, hRootUniq, hSymRaw, hDirRaw, hWFRaw⟩
    have hPaths : ∀ w ∈ X, IsLabeledPath rank hr w := by
      intro w hw
      have hp := hAllPaths w hw
      have hcomp : Fin.cons w Fin.elim0 ∘ id = Fin.cons w Fin.elim0 := rfl
      have hcomp2 : (Fin.cons X' (Fin.cons X Fin.elim0)) ∘ Fin.elim0 = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [hcomp, hcomp2, phiPath_realize_iff hr hα] at hp
      exact hp
    have hSym : ∀ u ∈ X', ∀ a : α, (∃ p, u = p ++ [Sum.inl a]) → ∀ d : Fin r,
        u ++ [Sum.inr d] ∈ X' ↔ d.val < rank a := by
      intro u hu a ha d
      have h1 := hSymRaw u hu a (hα a) ha d
      by_cases hd : d.val < rank a
      · simp only [hd, ↓reduceIte, iff_true] at h1 ⊢
        simpa [realize_hasChildIn] using h1
      · simp only [hd, ↓reduceIte, iff_false] at h1 ⊢
        simpa [MSOFormula.realize_not, realize_hasChildIn] using h1
    have hDir : ∀ u ∈ X', ∀ d : Fin r, (∃ p, u = p ++ [Sum.inr d]) →
        ∃! b : α, u ++ [Sum.inl b] ∈ X' := by
      intro u hu d hd
      rcases hDirRaw u hu d hd with ⟨w, ⟨⟨b, _, rfl⟩, hwX'⟩, huniq⟩
      refine ⟨b, hwX', fun b' hb' => ?_⟩
      have heq := huniq (u ++ [Sum.inl b']) ⟨⟨b', hα b', rfl⟩, hb'⟩
      exact Sum.inl.inj (List.cons.inj (List.append_cancel_left heq)).1
    have hWF : WellFounded (Step2 X') := by
      refine wellFounded_step2 fun Z hZsub hZne => ?_
      rcases hWFRaw Z ⟨hZsub, hZne⟩ with ⟨z, hzZ, hzMax⟩
      exact ⟨z, hzZ, fun z' hz' γ hγeq => hzMax ⟨z', hz', γ, hγ γ, hγeq⟩⟩
    rcases hNe with ⟨w₀, hw₀⟩
    have h0 := (isLabeledPath_prefix_step (hPaths w₀ hw₀) (y := []) (γ := w₀.head (by
      cases hPaths w₀ hw₀ <;> simp)) (by
      cases w₀ with
      | nil => cases hPaths [] hw₀
      | cons x xs => exact ⟨xs, rfl⟩)).1 rfl
    rcases h0 with ⟨a₀, ha₀_head⟩
    have ha₀_mem : [Sum.inl a₀] ∈ X' := by
      refine (hPref _).mpr ⟨w₀, hw₀, ?_⟩
      cases w₀ with
      | nil => cases hPaths [] hw₀
      | cons x xs =>
        simp only [List.head_cons] at ha₀_head
        rw [ha₀_head]
        exact ⟨xs, rfl⟩
    let u₀ : {u : List (PathSym α r) // u ∈ X'} := ⟨[Sum.inl a₀], ha₀_mem⟩
    let t : RankedTree rank := buildTreeFromPrefix hr hSym hDir u₀ (hWF.apply u₀) a₀ ⟨[], rfl⟩
    refine ⟨t, ?_⟩
    ext w
    constructor
    · intro hw
      have hhead : ∃ b tl, w = Sum.inl b :: tl := by
        cases hPaths w hw with
        | leaf b _ => exact ⟨b, [], rfl⟩
        | step b _ _ _ => exact ⟨b, _, rfl⟩
      rcases hhead with ⟨b, tl, rfl⟩
      have hb_mem : [Sum.inl b] ∈ X' := (hPref _).mpr ⟨_, hw, ⟨tl, rfl⟩⟩
      have heq_root : [Sum.inl a₀] = [Sum.inl b] :=
        hRootUniq [Sum.inl a₀] [Sum.inl b]
          ⟨ha₀_mem, a₀, hα a₀, rfl⟩ ⟨hb_mem, b, hα b, rfl⟩
      have hba : b = a₀ := (Sum.inl.inj (List.cons.inj heq_root).1).symm
      subst b
      exact (buildTreeFromPrefix_paths hr hPaths hPref hSym hDir u₀ (hWF.apply u₀) a₀
        ⟨[], rfl⟩ tl).mp hw
    · intro hw
      rcases t.head_eq_of_mem_paths hr hw with ⟨tl, htl⟩
      rw [buildTreeFromPrefix_rootLabel] at htl
      subst htl
      exact (buildTreeFromPrefix_paths hr hPaths hPref hSym hDir u₀ (hWF.apply u₀) a₀
        ⟨[], rfl⟩ tl).mpr hw
  · rintro ⟨t, rfl⟩
    let X' : Set (List (PathSym α r)) := {u | ∃ w ∈ t.paths hr, u <+: w}
    have hStep := prefixClosure_paths_step hr t
    refine ⟨X', fun _ => Iff.rfl, t.paths_nonempty hr, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have hcomp : Fin.cons w Fin.elim0 ∘ id = Fin.cons w Fin.elim0 := rfl
      have hcomp2 : (Fin.cons X' (Fin.cons (t.paths hr) Fin.elim0)) ∘ Fin.elim0 = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [hcomp, hcomp2, phiPath_realize_iff hr hα]
      exact t.isLabeledPath_of_mem_paths hr hw
    · rintro u v ⟨huX', a, _, rfl⟩ ⟨hvX', b, _, rfl⟩
      rcases huX' with ⟨w₁, hw₁, ⟨tl₁, htl₁⟩⟩
      rcases hvX' with ⟨w₂, hw₂, ⟨tl₂, htl₂⟩⟩
      rcases t.head_eq_of_mem_paths hr hw₁ with ⟨r₁, hr₁⟩
      rcases t.head_eq_of_mem_paths hr hw₂ with ⟨r₂, hr₂⟩
      rw [hr₁] at htl₁; rw [hr₂] at htl₂
      have ha : a = t.rootLabel := Sum.inl.inj (List.cons.inj htl₁).1
      have hb : b = t.rootLabel := Sum.inl.inj (List.cons.inj htl₂).1
      rw [ha, hb]
    · intro u hu a _ ha d
      have hiff := hStep.1 u hu a ha d
      by_cases hd : d.val < rank a
      · simp only [hd, ↓reduceIte, realize_hasChildIn]
        exact hiff.mpr hd
      · simp only [hd, ↓reduceIte, MSOFormula.realize_not, realize_hasChildIn]
        exact fun h => hd (hiff.mp h)
    · intro u hu d hd
      rcases hStep.2 u hu d hd with ⟨b, hb, huniq⟩
      refine ⟨u ++ [Sum.inl b], ⟨⟨b, hα b, rfl⟩, hb⟩, ?_⟩
      rintro w ⟨⟨b', _, rfl⟩, hw⟩
      rw [huniq b' hw]
    · intro Z ⟨hZsub, hZne⟩
      have hbdd : ∀ z ∈ Z, z.length ≤ t.maxPathLen := by
        intro z hz
        rcases hZsub hz with ⟨w, hw, hpre⟩
        exact hpre.length_le.trans (t.paths_length_le hr hw)
      let S : Set ℕ := {k | ∃ z ∈ Z, z.length = k}
      have hSne : S.Nonempty := by
        rcases hZne with ⟨z, hz⟩
        exact ⟨z.length, z, hz, rfl⟩
      have hSbdd : BddAbove S := ⟨t.maxPathLen, fun k ⟨z, hz, hk⟩ => hk ▸ hbdd z hz⟩
      let m := sSup S
      have hm_mem : m ∈ S := Nat.sSup_mem hSne hSbdd
      rcases hm_mem with ⟨z, hzZ, hzlen⟩
      refine ⟨z, hzZ, ?_⟩
      rintro ⟨z', hz'Z, γ, _, hEq⟩
      have hle : z'.length ≤ m := le_csSup hSbdd ⟨z', hz'Z, rfl⟩
      rw [hEq, List.length_append, List.length_singleton, hzlen] at hle
      omega

end

end Papers.arxiv_2401_06596
