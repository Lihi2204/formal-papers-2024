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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# DTDA with Set Acceptance, Boolean Closure, and `k`-Boolean Characterization

This module formalizes Section 3 (Remarks 2–3, Propositions 4–5, finite/cofinite corollaries, and
proper inclusion of `DTDA` in `Bool(T(DTDA))`) and Lemma 7 of Section 4 of
Christof Löding and Wolfgang Thomas, *On the Boolean Closure of Deterministic Top-Down Tree
Automata* (`arXiv:2401.06596`). All results in Section 3 are proved for arbitrary ranked alphabets,
generalizing the binary-alphabet simplification adopted in the source exposition.

## Main definitions

- `SetDTDA`, `IsSetDTDARecognizable`, `setDTDATreeLangs`: deterministic top-down tree automata
  with set acceptance.
- `BoolClosure`, `KBoolClosure`: the Boolean closure `Bool(C)` and bounded `k`-Boolean closure
  `k-Bool(C)` of a family `C` of sets.

## Main results

- `IsDTDARecognizable.isSetDTDARecognizable`: every DTDA can be presented
  as a DTDA with set acceptance.
- `exists_dtda_singleton_accept_singleton` & `exists_setDTDA_singleton_accept_singleton`: every
  singleton tree language is recognized by a DTDA with singleton acceptance set and by a `SetDTDA`
  with a singleton family of a singleton.
- `IsSetDTDARecognizable.compl`, `IsSetDTDARecognizable.union`,
  `IsSetDTDARecognizable.boolClosure`: closure of `SetDTDA`-recognizable tree
  languages under Boolean operations.
- `isSetDTDARecognizable_iff_boolClosure`: characterization of
  `Bool(T(DTDA))` via DTDA with set acceptance.
- `mem_kBoolClosure_dtda_iff_exists_regular_separating_paths`:
  path-separation characterization of `k-Bool(T(DTDA))`.
-/

public section

namespace Papers.arxiv_2401_06596

/-! ### DTDA with set acceptance (`SetDTDA`) -/

/-- A deterministic top-down tree automaton with set acceptance `A = (Q, q₀, δ, F)` over
`(α, rank)`, where `acceptFamily ⊆ 2^Q` specifies the admissible outer-frontier state sets. -/
@[ext]
structure SetDTDA {α : Type*} (rank : α → ℕ) (Q : Type*) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Leaf transition function `δ₀ : Q × α₀ → Q`. -/
  deltaLeaf : Q → α → Q
  /-- Inner-node transition function `δᵢ : Q × αᵢ → Qⁱ`. -/
  deltaNode : Q → (a : α) → Fin (rank a) → Q
  /-- Accepting family `F ⊆ 2^Q` of state sets. -/
  acceptFamily : Set (Set Q)

/-- The set `δ_A(q, t) ⊆ Q` of states reached at the outer frontier of `t` starting from `q`. -/
def SetDTDA.runStateSet {α : Type*} {rank : α → ℕ} {Q : Type*} (A : SetDTDA rank Q) :
    Q → RankedTree rank → Set Q
  | q, .node a ch =>
      if rank a = 0 then {A.deltaLeaf q a}
      else ⋃ i : Fin (rank a), A.runStateSet (A.deltaNode q a i) (ch i)

/-- Equation lemma for `SetDTDA.runStateSet` at a leaf symbol (`rank a = 0`). -/
@[simp]
theorem SetDTDA.runStateSet_node_zero {α : Type*} {rank : α → ℕ} {Q : Type*}
    (A : SetDTDA rank Q) (q : Q) (a : α) (ha : rank a = 0)
    (ch : Fin (rank a) → RankedTree rank) :
    A.runStateSet q (.node a ch) = {A.deltaLeaf q a} := by
  simp [runStateSet, ha]

/-- Equation lemma for `SetDTDA.runStateSet` at an inner symbol (`rank a ≠ 0`). -/
theorem SetDTDA.runStateSet_node_ne_zero {α : Type*} {rank : α → ℕ} {Q : Type*}
    (A : SetDTDA rank Q) (q : Q) (a : α) (ha : rank a ≠ 0)
    (ch : Fin (rank a) → RankedTree rank) :
    A.runStateSet q (.node a ch) =
      ⋃ i : Fin (rank a), A.runStateSet (A.deltaNode q a i) (ch i) := by
  simp [runStateSet, ha]

/-- Acceptance predicate of a `SetDTDA`: `δ_A(q₀, t) ∈ F`. -/
def SetDTDA.Accepts {α : Type*} {rank : α → ℕ} {Q : Type*} (A : SetDTDA rank Q)
    (t : RankedTree rank) : Prop :=
  A.runStateSet A.start t ∈ A.acceptFamily

/-- The tree language `T(A)` recognized by a `SetDTDA`. -/
def SetDTDA.language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : SetDTDA rank Q) :
    Set (RankedTree rank) :=
  {t | A.Accepts t}

/-- Membership in `A.language`. -/
@[simp]
theorem SetDTDA.mem_language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : SetDTDA rank Q)
    (t : RankedTree rank) : t ∈ A.language ↔ A.runStateSet A.start t ∈ A.acceptFamily := by
  rfl

/-- Reindex the state space of a `SetDTDA` along an equivalence `e : Q ≃ Q'`. -/
def SetDTDA.reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : SetDTDA rank Q) : SetDTDA rank Q' where
  start := e A.start
  deltaLeaf q a := e (A.deltaLeaf (e.symm q) a)
  deltaNode q a i := e (A.deltaNode (e.symm q) a i)
  acceptFamily := (fun S => e '' S) '' A.acceptFamily

/-- `SetDTDA.reindex` commutes with `runStateSet`. -/
theorem SetDTDA.runStateSet_reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : SetDTDA rank Q) (q : Q) (t : RankedTree rank) :
    (A.reindex e).runStateSet (e q) t = e '' A.runStateSet q t := by
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · simp [runStateSet, reindex, ha]
    · rw [runStateSet_node_ne_zero _ _ a ha, runStateSet_node_ne_zero _ _ a ha]
      have hstep : ∀ i : Fin (rank a),
          (A.reindex e).runStateSet ((A.reindex e).deltaNode (e q) a i) (ch i) =
            e '' A.runStateSet (A.deltaNode q a i) (ch i) := by
        intro i
        have hd : (A.reindex e).deltaNode (e q) a i = e (A.deltaNode q a i) := by
          simp [reindex]
        rw [hd]
        exact ih i (A.deltaNode q a i)
      simp_rw [hstep, Set.image_iUnion]

/-- `SetDTDA.reindex` preserves the recognized tree language. -/
theorem SetDTDA.language_reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : SetDTDA rank Q) : (A.reindex e).language = A.language := by
  ext t
  rw [mem_language, mem_language]
  have hstart : (A.reindex e).start = e A.start := rfl
  have hfam : (A.reindex e).acceptFamily = (fun S => e '' S) '' A.acceptFamily := rfl
  rw [hstart, hfam, A.runStateSet_reindex e A.start t]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨S, hS, hEq⟩
    have hS' : S = A.runStateSet A.start t := Set.image_injective.mpr e.injective hEq
    exact hS' ▸ hS
  · intro h
    exact ⟨A.runStateSet A.start t, h, rfl⟩

/-- The class of tree languages recognized by finite DTDA with set acceptance. -/
def IsSetDTDARecognizable {α : Type*} (rank : α → ℕ) (T : Set (RankedTree rank)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : SetDTDA rank Q), A.language = T

/-- Characterization of `IsSetDTDARecognizable`. -/
theorem isSetDTDARecognizable_iff {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)} :
    IsSetDTDARecognizable rank T ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : SetDTDA rank Q), A.language = T := by
  rfl

/-- The set of all `SetDTDA`-recognizable tree languages over `(α, rank)`. -/
def setDTDATreeLangs {α : Type*} (rank : α → ℕ) : Set (Set (RankedTree rank)) :=
  {T | IsSetDTDARecognizable rank T}

/-- Membership in `setDTDATreeLangs`. -/
@[simp]
theorem mem_setDTDATreeLangs {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)} :
    T ∈ setDTDATreeLangs rank ↔ IsSetDTDARecognizable rank T := by
  rfl

/-- Universe-polymorphic constructor for `IsSetDTDARecognizable`. -/
theorem isSetDTDARecognizable_of_finite_states {α : Type*} {rank : α → ℕ} {Q : Type*} [Finite Q]
    (A : SetDTDA rank Q) : IsSetDTDARecognizable rank A.language := by
  let _ := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q), A.language_reindex _⟩

/-! ### Remark 2: embedding `DTDA` into `SetDTDA` -/

/-- Present a standard `DTDA` as a `SetDTDA` with acceptance family `{R | R ⊆ A.accept}`. -/
def DTDA.toSetDTDA {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q) :
    SetDTDA rank Q where
  start := A.start
  deltaLeaf := A.deltaLeaf
  deltaNode := A.deltaNode
  acceptFamily := {R | R ⊆ A.accept}

/-- `A.toSetDTDA` computes the exact same outer-frontier state sets as `A`. -/
theorem DTDA.toSetDTDA_runStateSet {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q)
    (q : Q) (t : RankedTree rank) :
    A.toSetDTDA.runStateSet q t = A.runStateSet q t := by
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [SetDTDA.runStateSet_node_zero _ _ a ha, DTDA.runStateSet_node_zero _ _ a ha]
      rfl
    · rw [SetDTDA.runStateSet_node_ne_zero _ _ a ha, DTDA.runStateSet_node_ne_zero _ _ a ha]
      exact Set.iUnion_congr fun i => ih i (A.deltaNode q a i)

/-- **Remark 2**: each `DTDA` is equivalent to a `SetDTDA`. -/
theorem DTDA.toSetDTDA_language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q) :
    A.toSetDTDA.language = A.language := by
  ext t
  rw [SetDTDA.mem_language, DTDA.mem_language]
  have hstart : A.toSetDTDA.start = A.start := rfl
  rw [hstart, A.toSetDTDA_runStateSet]
  rfl

/-- Every DTDA-recognizable tree language is recognized by a DTDA with set acceptance. -/
theorem IsDTDARecognizable.isSetDTDARecognizable {α : Type*} {rank : α → ℕ}
    {T : Set (RankedTree rank)} (hT : IsDTDARecognizable rank T) :
    IsSetDTDARecognizable rank T := by
  rcases isDTDARecognizable_iff.mp hT with ⟨Q, _, A, rfl⟩
  exact isSetDTDARecognizable_iff.mpr ⟨Q, inferInstance, A.toSetDTDA, A.toSetDTDA_language⟩

/-! ### Remark 3: singleton tree languages -/

section Singleton

/-- Finite set of 0-based tree positions in `t`. -/
private def posFinset {α : Type*} {rank : α → ℕ} : RankedTree rank → Finset (List ℕ)
  | .node a ch =>
      insert [] (Finset.univ.biUnion fun i : Fin (rank a) =>
        (posFinset (ch i)).image (fun u => i.val :: u))

/-- Subtree of `t` at 0-based position `u`, or `none` if `u` is out of bounds. -/
private def subtreeAt {α : Type*} {rank : α → ℕ} :
    RankedTree rank → List ℕ → Option (RankedTree rank)
  | t, [] => some t
  | .node a ch, d :: u =>
      if h : d < rank a then subtreeAt (ch ⟨d, h⟩) u else none

private theorem mem_posFinset_iff_isSome_subtreeAt {α : Type*} {rank : α → ℕ}
    (t : RankedTree rank) (u : List ℕ) :
    u ∈ posFinset t ↔ (subtreeAt t u).isSome := by
  induction t generalizing u with
  | node a ch ih =>
    cases u with
    | nil => simp [posFinset, subtreeAt]
    | cons d v =>
      simp only [posFinset, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, subtreeAt]
      constructor
      · rintro ⟨i, w, hw, heq⟩
        injection heq with hd hv
        subst hd hv
        split_ifs with hlt
        · have hi : (⟨i.val, hlt⟩ : Fin (rank a)) = i := Fin.ext rfl
          rw [hi]
          exact (ih i w).mp hw
        · exact absurd i.isLt hlt
      · intro h
        split_ifs at h with hd
        · exact ⟨⟨d, hd⟩, v, (ih ⟨d, hd⟩ v).mpr h, rfl⟩
        · simp at h

private theorem subtreeAt_append_singleton {α : Type*} {rank : α → ℕ}
    {t : RankedTree rank} {u : List ℕ} {a : α} {ch : Fin (rank a) → RankedTree rank}
    (hu : subtreeAt t u = some (.node a ch)) (i : Fin (rank a)) :
    subtreeAt t (u ++ [i.val]) = some (ch i) := by
  induction t generalizing u with
  | node b ch' ih =>
    cases u with
    | nil =>
      simp only [subtreeAt, Option.some.injEq] at hu
      cases hu
      simp [subtreeAt, i.isLt]
    | cons d v =>
      simp only [List.cons_append, subtreeAt] at hu ⊢
      split_ifs at hu with hd
      simp only [hd, ↓reduceDIte]
      exact ih ⟨d, hd⟩ hu

private theorem nil_mem_posFinset {α : Type*} {rank : α → ℕ} (t : RankedTree rank) :
    [] ∈ posFinset t := by
  rw [mem_posFinset_iff_isSome_subtreeAt]
  simp [subtreeAt]

/-- State space of the singleton automaton for a tree `t`: one state per position of `t`, plus
accepting state `qPlus` and rejecting sink `qMinus`. -/
private abbrev SingState {α : Type*} {rank : α → ℕ} (t : RankedTree rank) : Type :=
  Option (Option {u : List ℕ // u ∈ posFinset t})

private def qPos {α : Type*} {rank : α → ℕ} {t : RankedTree rank}
    (u : {u : List ℕ // u ∈ posFinset t}) : SingState t :=
  some (some u)

private def qPlus {α : Type*} {rank : α → ℕ} {t : RankedTree rank} : SingState t :=
  some none

private def qMinus {α : Type*} {rank : α → ℕ} {t : RankedTree rank} : SingState t :=
  none

/-- The singleton `DTDA` for a tree `t`, with singleton acceptance set `{qPlus}`. -/
private noncomputable def singletonDTDA {α : Type*} {rank : α → ℕ} (t : RankedTree rank) :
    DTDA rank (SingState t) where
  start := qPos ⟨[], nil_mem_posFinset t⟩
  accept := {qPlus}
  deltaLeaf s a := by
    classical
    exact match s with
    | some (some u) =>
        match subtreeAt t u.1 with
        | some (.node b _) => if a = b then qPlus else qMinus
        | none => qMinus
    | _ => qMinus
  deltaNode s a i := by
    classical
    exact match s with
    | some (some u) =>
        match hsub : subtreeAt t u.1 with
        | some (.node b ch) =>
            if hab : a = b then
              let i' : Fin (rank b) := hab ▸ i
              have hmem : u.1 ++ [i'.val] ∈ posFinset t := by
                rw [mem_posFinset_iff_isSome_subtreeAt, subtreeAt_append_singleton hsub i']
                rfl
              qPos ⟨u.1 ++ [i'.val], hmem⟩
            else qMinus
        | none => qMinus
    | _ => qMinus

private theorem singletonDTDA_runStateSet_qMinus {α : Type*} {rank : α → ℕ}
    (t s : RankedTree rank) :
    (singletonDTDA t).runStateSet qMinus s = {qMinus} := by
  induction s with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [DTDA.runStateSet_node_zero _ _ a ha]
      rfl
    · rw [DTDA.runStateSet_node_ne_zero _ _ a ha]
      have hne : Nonempty (Fin (rank a)) := ⟨⟨0, Nat.pos_of_ne_zero ha⟩⟩
      have hstep : ∀ i : Fin (rank a), (singletonDTDA t).deltaNode qMinus a i = qMinus :=
        fun _ => rfl
      simp_rw [hstep, ih]
      exact Set.iUnion_const {qMinus}

private theorem singletonDTDA_runStateSet_self {α : Type*} {rank : α → ℕ}
    (t : RankedTree rank) :
    ∀ (s : RankedTree rank) (u : {u : List ℕ // u ∈ posFinset t}),
      subtreeAt t u.1 = some s →
      (singletonDTDA t).runStateSet (qPos u) s = {qPlus} := by
  intro s
  induction s with
  | node a ch ih =>
    intro u hsub
    by_cases ha : rank a = 0
    · rw [DTDA.runStateSet_node_zero _ _ a ha]
      classical
      have hleaf : (singletonDTDA t).deltaLeaf (qPos u) a = qPlus := by
        simp [singletonDTDA, qPos, hsub]
      rw [hleaf]
    · rw [DTDA.runStateSet_node_ne_zero _ _ a ha]
      have hne : Nonempty (Fin (rank a)) := ⟨⟨0, Nat.pos_of_ne_zero ha⟩⟩
      have hchild : ∀ i : Fin (rank a),
          (singletonDTDA t).runStateSet ((singletonDTDA t).deltaNode (qPos u) a i) (ch i) =
            {qPlus} := by
        intro i
        have hmem : u.1 ++ [i.val] ∈ posFinset t := by
          rw [mem_posFinset_iff_isSome_subtreeAt, subtreeAt_append_singleton hsub i]
          rfl
        have hdelta : (singletonDTDA t).deltaNode (qPos u) a i = qPos ⟨u.1 ++ [i.val], hmem⟩ := by
          classical
          change (match h : subtreeAt t u.1 with
            | some (.node b ch) =>
                if hab : a = b then qPos ⟨u.1 ++ [(hab ▸ i : Fin (rank b)).val], _⟩ else qMinus
            | none => qMinus) = qPos ⟨u.1 ++ [i.val], hmem⟩
          split
          · next b ch' hEq =>
            have hsame : RankedTree.node b ch' = RankedTree.node a ch :=
              Option.some.inj (hEq.symm.trans hsub)
            cases hsame
            simp [qPos]
          · next hEq =>
            rw [hsub] at hEq
            cases hEq
        rw [hdelta]
        exact ih i ⟨u.1 ++ [i.val], hmem⟩ (subtreeAt_append_singleton hsub i)
      simp_rw [hchild]
      exact Set.iUnion_const {qPlus}

private theorem singletonDTDA_qMinus_mem_of_ne {α : Type*} {rank : α → ℕ}
    (t : RankedTree rank) :
    ∀ (s' s : RankedTree rank) (u : {u : List ℕ // u ∈ posFinset t}),
      subtreeAt t u.1 = some s → s' ≠ s →
      qMinus ∈ (singletonDTDA t).runStateSet (qPos u) s' := by
  intro s'
  induction s' with
  | node a' ch' ih =>
    intro s u hsub hne
    cases s with
    | node a ch =>
      by_cases hab : a' = a
      · subst hab
        have hne_ch : ∃ i : Fin (rank a'), ch' i ≠ ch i := by
          by_contra hall
          push Not at hall
          apply hne
          congr 1
          funext i
          exact hall i
        rcases hne_ch with ⟨i, hi⟩
        have hrank : rank a' ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
        rw [DTDA.runStateSet_node_ne_zero _ _ a' hrank]
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        have hmem : u.1 ++ [i.val] ∈ posFinset t := by
          rw [mem_posFinset_iff_isSome_subtreeAt, subtreeAt_append_singleton hsub i]
          rfl
        have hdelta : (singletonDTDA t).deltaNode (qPos u) a' i =
            qPos ⟨u.1 ++ [i.val], hmem⟩ := by
          classical
          change (match h : subtreeAt t u.1 with
            | some (.node b ch) =>
                if hEq : a' = b then qPos ⟨u.1 ++ [(hEq ▸ i : Fin (rank b)).val], _⟩ else qMinus
            | none => qMinus) = qPos ⟨u.1 ++ [i.val], hmem⟩
          split
          · next b ch₀ hEq =>
            have hsame : RankedTree.node b ch₀ = RankedTree.node a' ch :=
              Option.some.inj (hEq.symm.trans hsub)
            cases hsame
            simp [qPos]
          · next hEq =>
            rw [hsub] at hEq
            cases hEq
        rw [hdelta]
        exact ih i (ch i) ⟨u.1 ++ [i.val], hmem⟩ (subtreeAt_append_singleton hsub i) hi
      · by_cases ha' : rank a' = 0
        · rw [DTDA.runStateSet_node_zero _ _ a' ha']
          classical
          have hleaf : (singletonDTDA t).deltaLeaf (qPos u) a' = qMinus := by
            simp [singletonDTDA, qPos, hsub, hab]
          rw [hleaf]
          rfl
        · rw [DTDA.runStateSet_node_ne_zero _ _ a' ha']
          let i0 : Fin (rank a') := ⟨0, Nat.pos_of_ne_zero ha'⟩
          refine Set.mem_iUnion.mpr ⟨i0, ?_⟩
          have hdelta : (singletonDTDA t).deltaNode (qPos u) a' i0 = qMinus := by
            classical
            change (match h : subtreeAt t u.1 with
              | some (.node b ch) =>
                  if hEq : a' = b then qPos ⟨u.1 ++ [(hEq ▸ i0 : Fin (rank b)).val], _⟩
                  else qMinus
              | none => qMinus) = qMinus
            split
            · next b ch₀ hEq =>
              have hsame : RankedTree.node b ch₀ = RankedTree.node a ch :=
                Option.some.inj (hEq.symm.trans hsub)
              cases hsame
              simp [hab]
            · rfl
          rw [hdelta, singletonDTDA_runStateSet_qMinus]
          rfl

end Singleton

private theorem setDTDA_runStateSet_eq_dtda {α : Type*} {rank : α → ℕ} {Q : Type*}
    (A : SetDTDA rank Q) (B : DTDA rank Q)
    (hleaf : A.deltaLeaf = B.deltaLeaf) (hnode : A.deltaNode = B.deltaNode)
    (q : Q) (t : RankedTree rank) :
    A.runStateSet q t = B.runStateSet q t := by
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [SetDTDA.runStateSet_node_zero _ _ a ha, DTDA.runStateSet_node_zero _ _ a ha, hleaf]
    · rw [SetDTDA.runStateSet_node_ne_zero _ _ a ha, DTDA.runStateSet_node_ne_zero _ _ a ha]
      refine Set.iUnion_congr fun i => ?_
      rw [hnode]
      exact ih i (B.deltaNode q a i)

/-- **Remark 3, part 1**: every singleton tree language `{t}` is recognized by a
finite `DTDA` whose acceptance component is a singleton `{q₊}`. -/
theorem exists_dtda_singleton_accept_singleton {α : Type*} {rank : α → ℕ}
    (t : RankedTree rank) :
    ∃ (Q : Type) (_ : Fintype Q) (A : DTDA rank Q) (qPlus_ : Q),
      A.accept = {qPlus_} ∧ A.language = {t} := by
  refine ⟨SingState t, inferInstance, singletonDTDA t, qPlus, rfl, ?_⟩
  ext s
  rw [DTDA.mem_language]
  simp only [Set.mem_singleton_iff]
  have hroot : subtreeAt t ([] : List ℕ) = some t := by simp [subtreeAt]
  constructor
  · intro hacc
    by_contra hne
    have hqm : qMinus ∈ (singletonDTDA t).runStateSet (singletonDTDA t).start s :=
      singletonDTDA_qMinus_mem_of_ne t s t ⟨[], nil_mem_posFinset t⟩ hroot hne
    have hmem : qMinus ∈ ({qPlus} : Set (SingState t)) := hacc hqm
    simp [qMinus, qPlus] at hmem
  · intro hst
    rw [hst]
    have hrun := singletonDTDA_runStateSet_self t t ⟨[], nil_mem_posFinset t⟩ hroot
    change (singletonDTDA t).runStateSet (qPos ⟨[], nil_mem_posFinset t⟩) t ⊆ {qPlus}
    rw [hrun]

/-- **Remark 3, part 2**: every singleton tree language `{t}` is recognized by a
finite `SetDTDA` whose acceptance component is a singleton family `{{q₊}}`. -/
theorem exists_setDTDA_singleton_accept_singleton {α : Type*} {rank : α → ℕ}
    (t : RankedTree rank) :
    ∃ (Q : Type) (_ : Fintype Q) (A : SetDTDA rank Q) (qPlus_ : Q),
      A.acceptFamily = {{qPlus_}} ∧ A.language = {t} := by
  let A0 := singletonDTDA t
  let A : SetDTDA rank (SingState t) := {
    start := A0.start
    deltaLeaf := A0.deltaLeaf
    deltaNode := A0.deltaNode
    acceptFamily := {{qPlus}}
  }
  have hrun_eq : ∀ q s, A.runStateSet q s = A0.runStateSet q s :=
    fun q s => setDTDA_runStateSet_eq_dtda A A0 rfl rfl q s
  have hroot : subtreeAt t ([] : List ℕ) = some t := by simp [subtreeAt]
  refine ⟨SingState t, inferInstance, A, qPlus, rfl, ?_⟩
  ext s
  rw [SetDTDA.mem_language]
  have hstart : A.start = A0.start := rfl
  have hfam : A.acceptFamily = {{qPlus}} := rfl
  rw [hstart, hfam, hrun_eq]
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hacc
    by_contra hne
    have hqm : qMinus ∈ A0.runStateSet A0.start s :=
      singletonDTDA_qMinus_mem_of_ne t s t ⟨[], nil_mem_posFinset t⟩ hroot hne
    rw [hacc] at hqm
    simp [qMinus, qPlus] at hqm
  · intro hst
    rw [hst]
    exact singletonDTDA_runStateSet_self t t ⟨[], nil_mem_posFinset t⟩ hroot

/-- Every singleton tree language is DTDA-recognizable. -/
theorem isDTDARecognizable_singleton {α : Type*} {rank : α → ℕ} (t : RankedTree rank) :
    IsDTDARecognizable rank {t} := by
  rcases exists_dtda_singleton_accept_singleton t with ⟨Q, _, A, _, _, hlang⟩
  exact isDTDARecognizable_iff.mpr ⟨Q, inferInstance, A, hlang⟩

/-! ### Boolean closure and `k`-Boolean closure -/

/-- The Boolean closure `Bool(C)` of a family `C` of sets: the smallest family containing `C`
and `∅` that is closed under complement and binary union. -/
inductive BoolClosure {α : Type*} (𝒞 : Set (Set α)) : Set α → Prop
  | empty : BoolClosure 𝒞 ∅
  | base {T : Set α} : T ∈ 𝒞 → BoolClosure 𝒞 T
  | compl {T : Set α} : BoolClosure 𝒞 T → BoolClosure 𝒞 Tᶜ
  | union {T₁ T₂ : Set α} : BoolClosure 𝒞 T₁ → BoolClosure 𝒞 T₂ → BoolClosure 𝒞 (T₁ ∪ T₂)

/-- `BoolClosure 𝒞` contains `Set.univ`. -/
theorem BoolClosure.univ {α : Type*} {𝒞 : Set (Set α)} : BoolClosure 𝒞 Set.univ := by
  rw [← Set.compl_empty]
  exact .compl .empty

/-- `BoolClosure 𝒞` is closed under binary intersection. -/
theorem BoolClosure.inter {α : Type*} {𝒞 : Set (Set α)} {T₁ T₂ : Set α}
    (h₁ : BoolClosure 𝒞 T₁) (h₂ : BoolClosure 𝒞 T₂) : BoolClosure 𝒞 (T₁ ∩ T₂) := by
  have heq : T₁ ∩ T₂ = (T₁ᶜ ∪ T₂ᶜ)ᶜ := by
    ext x
    simp
  rw [heq]
  exact .compl (.union (.compl h₁) (.compl h₂))

/-- `BoolClosure 𝒞` is closed under set difference. -/
theorem BoolClosure.sdiff {α : Type*} {𝒞 : Set (Set α)} {T₁ T₂ : Set α}
    (h₁ : BoolClosure 𝒞 T₁) (h₂ : BoolClosure 𝒞 T₂) : BoolClosure 𝒞 (T₁ \ T₂) :=
  h₁.inter h₂.compl

/-- `BoolClosure 𝒞` is monotone in the generating family `𝒞`. -/
theorem BoolClosure.mono {α : Type*} {𝒞₁ 𝒞₂ : Set (Set α)} (h : 𝒞₁ ⊆ 𝒞₂) {T : Set α}
    (hT : BoolClosure 𝒞₁ T) : BoolClosure 𝒞₂ T := by
  induction hT with
  | empty => exact .empty
  | base hmem => exact .base (h hmem)
  | compl _ ih => exact .compl ih
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂

/-- `BoolClosure 𝒞` is closed under finite indexed unions. -/
theorem BoolClosure.biUnion_finset {α ι : Type*} {𝒞 : Set (Set α)} (s : Finset ι)
    (f : ι → Set α) (hf : ∀ i ∈ s, BoolClosure 𝒞 (f i)) :
    BoolClosure 𝒞 (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact .empty
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x
      simp
    rw [heq]
    exact .union (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `BoolClosure 𝒞` is closed under finite indexed intersections. -/
theorem BoolClosure.biInter_finset {α ι : Type*} {𝒞 : Set (Set α)} (s : Finset ι)
    (f : ι → Set α) (hf : ∀ i ∈ s, BoolClosure 𝒞 (f i)) :
    BoolClosure 𝒞 (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact .univ
  | insert a s ha ih =>
    have heq : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
      ext x
      simp
    rw [heq]
    exact .inter (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The class `k-Bool(C)` of Boolean combinations of at most `k` sets from `C`. -/
def KBoolClosure {α : Type*} (k : ℕ) (𝒞 : Set (Set α)) : Set (Set α) :=
  {T | ∃ f : Fin k → Set α, (∀ i, f i ∈ 𝒞) ∧ BoolClosure (Set.range f) T}

/-- Characterization of membership in `KBoolClosure`. -/
theorem mem_kBoolClosure_iff {α : Type*} {k : ℕ} {𝒞 : Set (Set α)} {T : Set α} :
    T ∈ KBoolClosure k 𝒞 ↔
      ∃ f : Fin k → Set α, (∀ i, f i ∈ 𝒞) ∧ BoolClosure (Set.range f) T := by
  rfl

/-- Every member of `k-Bool(C)` belongs to `Bool(C)`. -/
theorem KBoolClosure.subset_boolClosure {α : Type*} {k : ℕ} {𝒞 : Set (Set α)}
    {T : Set α} (hT : T ∈ KBoolClosure k 𝒞) : BoolClosure 𝒞 T := by
  rcases hT with ⟨f, hf, hbool⟩
  exact hbool.mono (by rintro _ ⟨i, rfl⟩; exact hf i)

/-! ### Proposition 4: Boolean closure of `SetDTDA` -/

/-- Complement automaton of a `SetDTDA`: replaces `acceptFamily` by its complement. -/
def SetDTDA.compl {α : Type*} {rank : α → ℕ} {Q : Type*} (A : SetDTDA rank Q) :
    SetDTDA rank Q where
  start := A.start
  deltaLeaf := A.deltaLeaf
  deltaNode := A.deltaNode
  acceptFamily := A.acceptFamilyᶜ

/-- `A.compl` computes the same outer-frontier state sets as `A`. -/
theorem SetDTDA.compl_runStateSet {α : Type*} {rank : α → ℕ} {Q : Type*} (A : SetDTDA rank Q)
    (q : Q) (t : RankedTree rank) :
    A.compl.runStateSet q t = A.runStateSet q t := by
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [runStateSet_node_zero _ _ a ha, runStateSet_node_zero _ _ a ha]
      rfl
    · rw [runStateSet_node_ne_zero _ _ a ha, runStateSet_node_ne_zero _ _ a ha]
      exact Set.iUnion_congr fun i => ih i (A.deltaNode q a i)

/-- `A.compl` recognizes `A.languageᶜ`. -/
theorem SetDTDA.compl_language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : SetDTDA rank Q) :
    A.compl.language = A.languageᶜ := by
  ext t
  rw [mem_language, Set.mem_compl_iff, mem_language]
  have hstart : A.compl.start = A.start := rfl
  have hfam : A.compl.acceptFamily = A.acceptFamilyᶜ := rfl
  rw [hstart, hfam, compl_runStateSet]
  rfl

/-- Product automaton of two `SetDTDA`s recognizing the union of their languages. -/
def SetDTDA.union {α : Type*} {rank : α → ℕ} {Q₁ Q₂ : Type*}
    (A₁ : SetDTDA rank Q₁) (A₂ : SetDTDA rank Q₂) : SetDTDA rank (Q₁ × Q₂) where
  start := (A₁.start, A₂.start)
  deltaLeaf pq a := (A₁.deltaLeaf pq.1 a, A₂.deltaLeaf pq.2 a)
  deltaNode pq a i := (A₁.deltaNode pq.1 a i, A₂.deltaNode pq.2 a i)
  acceptFamily := {R | Prod.fst '' R ∈ A₁.acceptFamily ∨ Prod.snd '' R ∈ A₂.acceptFamily}

/-- First projection of the product automaton's outer-frontier state set. -/
theorem SetDTDA.fst_image_union_runStateSet {α : Type*} {rank : α → ℕ} {Q₁ Q₂ : Type*}
    (A₁ : SetDTDA rank Q₁) (A₂ : SetDTDA rank Q₂) (p : Q₁) (q : Q₂) (t : RankedTree rank) :
    Prod.fst '' (A₁.union A₂).runStateSet (p, q) t = A₁.runStateSet p t := by
  induction t generalizing p q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [runStateSet_node_zero _ _ a ha, runStateSet_node_zero _ _ a ha]
      simp [union]
    · rw [runStateSet_node_ne_zero _ _ a ha, runStateSet_node_ne_zero _ _ a ha, Set.image_iUnion]
      exact Set.iUnion_congr fun i => ih i (A₁.deltaNode p a i) (A₂.deltaNode q a i)

/-- Second projection of the product automaton's outer-frontier state set. -/
theorem SetDTDA.snd_image_union_runStateSet {α : Type*} {rank : α → ℕ} {Q₁ Q₂ : Type*}
    (A₁ : SetDTDA rank Q₁) (A₂ : SetDTDA rank Q₂) (p : Q₁) (q : Q₂) (t : RankedTree rank) :
    Prod.snd '' (A₁.union A₂).runStateSet (p, q) t = A₂.runStateSet q t := by
  induction t generalizing p q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [runStateSet_node_zero _ _ a ha, runStateSet_node_zero _ _ a ha]
      simp [union]
    · rw [runStateSet_node_ne_zero _ _ a ha, runStateSet_node_ne_zero _ _ a ha, Set.image_iUnion]
      exact Set.iUnion_congr fun i => ih i (A₁.deltaNode p a i) (A₂.deltaNode q a i)

/-- `A₁.union A₂` recognizes `A₁.language ∪ A₂.language`. -/
theorem SetDTDA.union_language {α : Type*} {rank : α → ℕ} {Q₁ Q₂ : Type*}
    (A₁ : SetDTDA rank Q₁) (A₂ : SetDTDA rank Q₂) :
    (A₁.union A₂).language = A₁.language ∪ A₂.language := by
  ext t
  rw [mem_language, Set.mem_union, mem_language, mem_language]
  have hstart : (A₁.union A₂).start = (A₁.start, A₂.start) := rfl
  have hfam : (A₁.union A₂).acceptFamily =
      {R | Prod.fst '' R ∈ A₁.acceptFamily ∨ Prod.snd '' R ∈ A₂.acceptFamily} := rfl
  rw [hstart, hfam, Set.mem_ofPred_eq, fst_image_union_runStateSet, snd_image_union_runStateSet]

/-- `SetDTDA`-recognizable tree languages are closed under complement. -/
theorem IsSetDTDARecognizable.compl {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)}
    (hT : IsSetDTDARecognizable rank T) : IsSetDTDARecognizable rank Tᶜ := by
  rcases hT with ⟨Q, _, A, rfl⟩
  exact ⟨Q, inferInstance, A.compl, A.compl_language⟩

/-- `SetDTDA`-recognizable tree languages are closed under union. -/
theorem IsSetDTDARecognizable.union {α : Type*} {rank : α → ℕ} {T₁ T₂ : Set (RankedTree rank)}
    (h₁ : IsSetDTDARecognizable rank T₁) (h₂ : IsSetDTDARecognizable rank T₂) :
    IsSetDTDARecognizable rank (T₁ ∪ T₂) := by
  rcases h₁ with ⟨Q₁, _, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, _, A₂, rfl⟩
  exact ⟨Q₁ × Q₂, inferInstance, A₁.union A₂, A₁.union_language A₂⟩

/-- `SetDTDA`-recognizable tree languages are closed under intersection. -/
theorem IsSetDTDARecognizable.inter {α : Type*} {rank : α → ℕ} {T₁ T₂ : Set (RankedTree rank)}
    (h₁ : IsSetDTDARecognizable rank T₁) (h₂ : IsSetDTDARecognizable rank T₂) :
    IsSetDTDARecognizable rank (T₁ ∩ T₂) := by
  have heq : T₁ ∩ T₂ = (T₁ᶜ ∪ T₂ᶜ)ᶜ := by ext x; simp
  rw [heq]
  exact (h₁.compl.union h₂.compl).compl

/-- **Proposition 4**: the class of tree languages recognized by DTDA with set
acceptance is closed under all Boolean operations. -/
theorem IsSetDTDARecognizable.boolClosure {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)}
    (hT : BoolClosure (setDTDATreeLangs rank) T) : IsSetDTDARecognizable rank T := by
  induction hT with
  | empty => exact (isDTDARecognizable_empty rank).isSetDTDARecognizable
  | base h => exact mem_setDTDATreeLangs.mp h
  | compl _ ih => exact ih.compl
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂

/-- Consequence of Remark 3 and Proposition 4 (`main.tex:434-436`): every finite tree language is
recognized by a `SetDTDA`. -/
theorem isSetDTDARecognizable_of_finite {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)}
    (hT : T.Finite) : IsSetDTDARecognizable rank T := by
  refine IsSetDTDARecognizable.boolClosure ?_
  have heq : T = ⋃ t ∈ hT.toFinset, ({t} : Set (RankedTree rank)) := by
    ext x
    simp
  rw [heq]
  exact BoolClosure.biUnion_finset hT.toFinset (fun t => {t}) fun t _ =>
    .base (mem_setDTDATreeLangs.mpr (isDTDARecognizable_singleton t).isSetDTDARecognizable)

/-- Consequence of Remark 3 and Proposition 4 (`main.tex:435`): every co-finite tree language is
recognized by a `SetDTDA`. -/
theorem isSetDTDARecognizable_of_cofinite {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)}
    (hT : Tᶜ.Finite) : IsSetDTDARecognizable rank T := by
  rw [← compl_compl T]
  exact (isSetDTDARecognizable_of_finite hT).compl

/-! ### Proposition 5: characterization of `Bool(T(DTDA))` -/

/-- **Proposition 5**: a tree language `T` over `(α, rank)` is recognized by a
finite DTDA with set acceptance iff `T ∈ Bool(T(DTDA))`. -/
theorem isSetDTDARecognizable_iff_boolClosure {α : Type*} {rank : α → ℕ}
    (T : Set (RankedTree rank)) :
    IsSetDTDARecognizable rank T ↔ BoolClosure (dtdaTreeLangs rank) T := by
  classical
  constructor
  · rintro ⟨Q, hfin, A, rfl⟩
    let fam : Finset (Finset Q) :=
      Finset.univ.filter fun F : Finset Q => (F : Set Q) ∈ A.acceptFamily
    have hlang : A.language = ⋃ F ∈ fam,
        ({t | A.runStateSet A.start t ⊆ (F : Set Q)} ∩
          ⋂ q ∈ F, ({t | A.runStateSet A.start t ⊆ ({q} : Set Q)ᶜ})ᶜ) := by
      ext t
      rw [SetDTDA.mem_language]
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and, fam]
      constructor
      · intro hacc
        let Rfin : Finset Q := (A.runStateSet A.start t).toFinset
        have hRcoe : (Rfin : Set Q) = A.runStateSet A.start t := Set.coe_toFinset _
        refine ⟨Rfin, hRcoe ▸ hacc, hRcoe ▸ subset_rfl, ?_⟩
        intro q hq hsub
        have hq' : q ∈ A.runStateSet A.start t := hRcoe ▸ hq
        exact hsub hq' rfl
      · rintro ⟨F, hF, hsub, hsup⟩
        have heq : A.runStateSet A.start t = (F : Set Q) := by
          apply Set.Subset.antisymm hsub
          intro q hq
          by_contra hnot
          apply hsup q hq
          intro r hr hreq
          exact hnot (hreq ▸ hr)
        exact heq ▸ hF
    rw [hlang]
    refine BoolClosure.biUnion_finset fam _ fun F _ => ?_
    have hpos : IsDTDARecognizable rank {t | A.runStateSet A.start t ⊆ (F : Set Q)} := by
      let B : DTDA rank Q := ⟨A.start, A.deltaLeaf, A.deltaNode, (F : Set Q)⟩
      refine isDTDARecognizable_iff.mpr ⟨Q, hfin, B, ?_⟩
      ext t
      rw [DTDA.mem_language, Set.mem_ofPred_eq]
      have hrun : B.runStateSet B.start t = A.runStateSet A.start t :=
        (setDTDA_runStateSet_eq_dtda A B rfl rfl A.start t).symm
      rw [hrun]
    refine BoolClosure.inter (.base (mem_dtdaTreeLangs.mpr hpos)) ?_
    refine BoolClosure.biInter_finset F _ fun q _ => ?_
    refine BoolClosure.compl (.base (mem_dtdaTreeLangs.mpr ?_))
    let Bq : DTDA rank Q := ⟨A.start, A.deltaLeaf, A.deltaNode, ({q} : Set Q)ᶜ⟩
    refine isDTDARecognizable_iff.mpr ⟨Q, hfin, Bq, ?_⟩
    ext t
    rw [DTDA.mem_language, Set.mem_ofPred_eq]
    have hrun : Bq.runStateSet Bq.start t = A.runStateSet A.start t :=
      (setDTDA_runStateSet_eq_dtda A Bq rfl rfl A.start t).symm
    rw [hrun]
  · intro h
    exact IsSetDTDARecognizable.boolClosure
      (h.mono fun _ hT => mem_setDTDATreeLangs.mpr (mem_dtdaTreeLangs.mp hT).isSetDTDARecognizable)

/-! ### Simple witness `T₀ = {f(a,b), f(b,a)}` (`main.tex:130-133, 436-438`) -/

/-- Minimal ranked alphabet `{f, a, b}` with `|f| = 2`, `|a| = |b| = 0` for the example
`T₀ = {f(a,b), f(b,a)}`. -/
inductive SimpleBinSym : Type
  | f | a | b
  deriving DecidableEq

/-- Rank function for `SimpleBinSym`: `|f| = 2`, `|a| = |b| = 0`. -/
@[expose]
def simpleBinRank : SimpleBinSym → ℕ
  | .f => 2
  | .a => 0
  | .b => 0

/-- The two-element tree language `T₀ = {f(a,b), f(b,a)}` from Section 1 and Section 3. -/
def simpleTwoTreeLang : Set (RankedTree simpleBinRank) :=
  {.node .f (fun i => if i.val = 0 then .node .a Fin.elim0 else .node .b Fin.elim0),
   .node .f (fun i => if i.val = 0 then .node .b Fin.elim0 else .node .a Fin.elim0)}

/-- `T₀ = {f(a,b), f(b,a)}` is not DTDA-recognizable, whereas it is `SetDTDA`-recognizable,
witnessing the strict inclusion `T(DTDA) ⊂ Bool(T(DTDA))`. -/
theorem not_isDTDARecognizable_simpleTwoTreeLang :
    ¬ IsDTDARecognizable simpleBinRank simpleTwoTreeLang := by
  intro h
  rcases isDTDARecognizable_iff.mp h with ⟨Q, _, A, hlang⟩
  let ta : RankedTree simpleBinRank := .node .a Fin.elim0
  let tb : RankedTree simpleBinRank := .node .b Fin.elim0
  let tab : RankedTree simpleBinRank := .node .f (fun i => if i.val = 0 then ta else tb)
  let tba : RankedTree simpleBinRank := .node .f (fun i => if i.val = 0 then tb else ta)
  let taa : RankedTree simpleBinRank := .node .f (fun i => if i.val = 0 then ta else ta)
  have hab : tab ∈ A.language := hlang.symm ▸ (Or.inl rfl : tab ∈ simpleTwoTreeLang)
  have hba : tba ∈ A.language := hlang.symm ▸ (Or.inr rfl : tba ∈ simpleTwoTreeLang)
  have haa : taa ∈ A.language := by
    rw [DTDA.mem_language] at hab hba ⊢
    dsimp only [tab, tba, taa] at hab hba ⊢
    rw [DTDA.runStateSet_node_ne_zero A A.start .f (by decide)] at hab hba ⊢
    rw [Set.iUnion_subset_iff] at hab hba ⊢
    intro i
    have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
      rcases i with ⟨v, hv⟩
      change v < 2 at hv
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl
    · simpa using hab ⟨0, by decide⟩
    · simpa using hba ⟨1, by decide⟩
  rw [hlang] at haa
  rcases haa with h1 | h2
  · have hroot := congrArg
      (fun t => match t with
        | .node .f ch => match ch ⟨1, by decide⟩ with | .node s _ => s
        | _ => .f) h1
    simp [taa, ta] at hroot
  · have h2' : taa = tba := h2
    have hroot := congrArg
      (fun t => match t with
        | .node .f ch => match ch ⟨0, by decide⟩ with | .node s _ => s
        | _ => .f) h2'
    simp [taa, tba, ta, tb] at hroot

/-- `T₀ = {f(a,b), f(b,a)}` belongs to `Bool(T(DTDA))` (and hence is `SetDTDA`-recognizable). -/
theorem isSetDTDARecognizable_simpleTwoTreeLang :
    IsSetDTDARecognizable simpleBinRank simpleTwoTreeLang := by
  refine isSetDTDARecognizable_of_finite ?_
  exact (Set.finite_singleton _).insert _

/-! ### Lemma 7: path-separation characterization of `k-Bool(T(DTDA))` -/

/-- Separating characterization of membership in `BoolClosure (Set.range f)` for a finite family
`f : Fin k → Set α`. -/
theorem mem_boolClosure_range_iff_separating {α : Type*} {k : ℕ}
    (f : Fin k → Set α) (T : Set α) :
    BoolClosure (Set.range f) T ↔
      ∀ x y, x ∈ T → y ∉ T → ∃ i : Fin k, (x ∈ f i ↔ y ∉ f i) := by
  classical
  constructor
  · intro hT
    induction hT with
    | empty => intro x _ hx; exact False.elim hx
    | base hmem =>
      rcases hmem with ⟨i, rfl⟩
      intro x y hx hy
      exact ⟨i, iff_of_true hx hy⟩
    | compl _ ih =>
      intro x y hx hy
      have hy' : y ∈ _ := not_not.mp hy
      rcases ih y x hy' hx with ⟨i, hi⟩
      refine ⟨i, ⟨fun hxf hyf => hi.mp hyf hxf, fun hnyf => ?_⟩⟩
      by_contra hnxf
      exact hnyf (hi.mpr hnxf)
    | union _ _ ih₁ ih₂ =>
      intro x y hx hy
      rw [Set.mem_union] at hx hy
      push Not at hy
      rcases hx with hx₁ | hx₂
      · exact ih₁ x y hx₁ hy.1
      · exact ih₂ x y hx₂ hy.2
  · intro hsep
    let cell (v : Fin k → Bool) : Set α :=
      ⋂ i ∈ (Finset.univ : Finset (Fin k)), if v i then f i else (f i)ᶜ
    let good : Finset (Fin k → Bool) := Finset.univ.filter fun v => cell v ⊆ T
    have hEq : T = ⋃ v ∈ good, cell v := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, good]
      constructor
      · intro hx
        let vx : Fin k → Bool := fun i => decide (x ∈ f i)
        refine ⟨vx, ?_, ?_⟩
        · intro y hy
          by_contra hny
          rcases hsep x y hx hny with ⟨i, hi⟩
          have hyi : y ∈ if vx i then f i else (f i)ᶜ :=
            Set.mem_iInter₂.mp hy i (Finset.mem_univ i)
          by_cases hxi : x ∈ f i
          · simp only [vx, decide_eq_true_eq, hxi, ↓reduceIte] at hyi
            exact hi.mp hxi hyi
          · simp only [vx, decide_eq_true_eq, hxi, ↓reduceIte, Set.mem_compl_iff] at hyi
            exact hxi (hi.mpr hyi)
        · refine Set.mem_iInter₂.mpr fun i _ => ?_
          by_cases hxi : x ∈ f i <;> simp [vx, hxi]
      · rintro ⟨v, hsub, hx⟩
        exact hsub hx
    rw [hEq]
    refine BoolClosure.biUnion_finset good cell fun v _ => ?_
    refine BoolClosure.biInter_finset Finset.univ _ fun i _ => ?_
    cases hvi : v i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact .compl (.base ⟨i, rfl⟩)
    · simp only [↓reduceIte]
      exact .base ⟨i, rfl⟩

/-- **Lemma 7**: a tree language `T` over a finite ranked alphabet
`(α, rank)` belongs to `k-Bool(T(DTDA))` iff there exist regular path languages
`P₁, ..., Pₖ ⊆ Γ*` separating every `t ∈ T` from every `t' ∉ T` via `paths(·) ⊆ Pᵢ`. -/
theorem mem_kBoolClosure_dtda_iff_exists_regular_separating_paths {α : Type*} [Finite α]
    {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) (k : ℕ) (T : Set (RankedTree rank)) :
    T ∈ KBoolClosure k (dtdaTreeLangs rank) ↔
      ∃ P : Fin k → Language (PathSym α r),
        (∀ i, (P i).IsRegular) ∧
        ∀ t t' : RankedTree rank, t ∈ T → t' ∉ T →
          ∃ i : Fin k, (t.paths hr ⊆ (P i : Set _) ↔ ¬ t'.paths hr ⊆ (P i : Set _)) := by
  constructor
  · rintro ⟨f, hf, hbool⟩
    have hreg : ∀ i : Fin k, ∃ P : Language (PathSym α r),
        P.IsRegular ∧ f i = treesOfPaths hr (P : Set _) :=
      fun i => (isDTDARecognizable_iff_exists_regular_lang hr (f i)).mp
        (mem_dtdaTreeLangs.mp (hf i))
    choose P hPreg hfeq using hreg
    refine ⟨P, hPreg, ?_⟩
    have hsep := (mem_boolClosure_range_iff_separating f T).mp hbool
    intro t t' ht ht'
    rcases hsep t t' ht ht' with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hfeq i, mem_treesOfPaths_language, mem_treesOfPaths_language] at hi
    exact hi
  · rintro ⟨P, hPreg, hsep⟩
    let f : Fin k → Set (RankedTree rank) := fun i => treesOfPaths hr (P i : Set _)
    refine ⟨f, ?_, ?_⟩
    · intro i
      exact mem_dtdaTreeLangs.mpr
        ((isDTDARecognizable_iff_exists_regular_lang hr (f i)).mpr ⟨P i, hPreg i, rfl⟩)
    · rw [mem_boolClosure_range_iff_separating]
      intro t t' ht ht'
      rcases hsep t t' ht ht' with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      simp only [f, mem_treesOfPaths_language]
      exact hi

end Papers.arxiv_2401_06596
