module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Kim, "Program Synthesis is
   $\Sigma_3^0$-Complete", arXiv:2405.16997, https://arxiv.org/abs/2405.16997. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16997.BinaryTree

/-!
# Gödel-$\beta$ Value-Tree Verification (`4-2semantics.tex`, `4-3loops.tex`)

This module implements primitive-recursive Gödel-$\beta$ decoding and local parent-child
verification of 2-nested sequence value trees (`ValidValTree`) for `IMP` statements,
bridging `Papers.arxiv_2405_16997.BinaryTree` (`ValidValTree`, `levelOrderNode`) and
`Papers.arxiv_2405_16997.Synthesis` (`realizable_iff_firstOrder_beta`).

## Main definitions

* `Papers.arxiv_2405_16997.decodeNestedNodeVal`, `checkValTreeNode`, `checkValTreeBetaOn`,
  `checkValTreeBeta`, `checkSemBeta`, `checkBinSemBeta`.

## Main results

* `Papers.arxiv_2405_16997.validValTree_of_checkValTreeBetaOn`,
  `validValTree_of_checkSemBeta`.
* `Papers.arxiv_2405_16997.primrec_checkSemBeta`.
* `Papers.arxiv_2405_16997.evalStmt_iff_exists_checkSemBeta`, `checkBinSemBeta_eq_true_iff`.
-/

public section

open Encodable Denumerable

namespace Papers.arxiv_2405_16997

/-- Decode a natural number as a 2-nested sequence value node `NestedNodeVal`. -/
@[expose]
def decodeNestedNodeVal (n : ℕ) : NestedNodeVal :=
  (decode (α := NestedNodeVal) n).getD []

/-- `decodeNestedNodeVal` is left-inverse to `encode`. -/
theorem decodeNestedNodeVal_encode (runs : NestedNodeVal) :
    decodeNestedNodeVal (encode runs) = runs := by
  simp [decodeNestedNodeVal]

/-- `decodeNestedNodeVal` is primitive recursive. -/
theorem primrec_decodeNestedNodeVal : Primrec decodeNestedNodeVal :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-- Local parent-child check (`4-3loops.tex:138-155`) for a `Stmt` node's `NestedNodeVal`
against its left (`runs₁`) and right (`runs₂`) child `NestedNodeVal`s. -/
@[expose]
def checkValTreeNode (s : Stmt) (runs runs₁ runs₂ : NestedNodeVal) : Bool :=
  match s with
  | .assign v e =>
    runs.all fun seq ↦
      decide (seq.length = 2) &&
      decide (seq[1]?.getD State.empty =
        (seq[0]?.getD State.empty).set v (evalAExp (seq[0]?.getD State.empty) e))
  | .seq _ _ =>
    runs.all fun seq ↦
      decide (seq.length = 2) &&
      let σ := seq[0]?.getD State.empty
      let π := seq[1]?.getD State.empty
      runs₁.any fun seq₁ ↦
        runs₂.any fun seq₂ ↦
          decide (seq₁.head? = some σ ∧ seq₁.getLast? = seq₂.head? ∧
            seq₁.getLast?.isSome ∧ seq₂.getLast? = some π)
  | .ifThen b _ =>
    runs.all fun seq ↦
      decide (seq.length = 2) &&
      let σ := seq[0]?.getD State.empty
      let π := seq[1]?.getD State.empty
      if evalBExp σ b then
        runs₂.any fun cseq ↦ decide (cseq.head? = some σ ∧ cseq.getLast? = some π)
      else
        decide (π = σ)
  | .whileDo b _ =>
    runs.all fun seq ↦
      decide (1 ≤ seq.length) &&
      (if seq.getLast?.isSome then !(evalBExp (seq.getLast?.getD State.empty) b) else false) &&
      ((List.range (seq.length - 1)).all fun j ↦
        let σj := seq[j]?.getD State.empty
        let σj1 := seq[j + 1]?.getD State.empty
        evalBExp σj b &&
        runs₂.any fun cseq ↦ decide (cseq.head? = some σj ∧ cseq.getLast? = some σj1))

/-- Recursive verification of a value-tree assignment `vals : ℕ → NestedNodeVal` for `s`
at 0-based binary heap index `i` (children `2 * i + 1`, `2 * i + 2`). -/
@[expose]
def checkValTreeBetaOn (vals : ℕ → NestedNodeVal) : Stmt → ℕ → Bool
  | .assign v e, i =>
    checkValTreeNode (.assign v e) (vals i) [] []
  | .seq s₁ s₂, i =>
    checkValTreeNode (.seq s₁ s₂) (vals i) (vals (2 * i + 1)) (vals (2 * i + 2)) &&
    checkValTreeBetaOn vals s₁ (2 * i + 1) &&
    checkValTreeBetaOn vals s₂ (2 * i + 2)
  | .ifThen b s, i =>
    checkValTreeNode (.ifThen b s) (vals i) [] (vals (2 * i + 2)) &&
    checkValTreeBetaOn vals s (2 * i + 2)
  | .whileDo b s, i =>
    checkValTreeNode (.whileDo b s) (vals i) [] (vals (2 * i + 2)) &&
    checkValTreeBetaOn vals s (2 * i + 2)

/-- Verify every node of the Gödel-$\beta$-encoded 2-nested sequence value tree `(av, bv)`
for statement `s` starting at heap index `i`. -/
@[expose]
def checkValTreeBeta (av bv : ℕ) (s : Stmt) (i : ℕ) : Bool :=
  checkValTreeBetaOn (fun k ↦ decodeNestedNodeVal (godelBeta av bv k)) s i

/-- Primitive-recursive Gödel-$\beta$ verification predicate (`Eq:sem-def` + `4-3loops.tex`):
given `(s, σ, π, av, bv)`, decodes the 2-nested sequence value tree from `(av, bv)` via
`godelBeta` at binary heap indices `0, 2*i+1, 2*i+2`, checks all local `ValidValTree` parent-child
invariants (`checkValTreeBeta`), and checks that the root node witnesses `σ → π`. -/
def checkSemBeta (s : Stmt) (σ π : State) (av bv : ℕ) : Bool :=
  let rootRuns := decodeNestedNodeVal (godelBeta av bv 0)
  checkValTreeBeta av bv s 0 &&
  rootRuns.any fun seq ↦ decide (seq.head? = some σ ∧ seq.getLast? = some π)

/-- Soundness of `checkValTreeBetaOn` with respect to `ValidValTree`. -/
theorem validValTree_of_checkValTreeBetaOn {vals : ℕ → NestedNodeVal} :
    ∀ {s : Stmt} {i : ℕ}, checkValTreeBetaOn vals s i = true → ValidValTree s (vals i)
  | .assign v e, i, h => by
    simp only [checkValTreeBetaOn, checkValTreeNode, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    refine ValidValTree.assign v e (vals i) fun seq hseq ↦ ?_
    obtain ⟨hlen, heq⟩ := h seq hseq
    rcases seq with _ | ⟨σ, _ | ⟨π, _ | _⟩⟩ <;> simp at hlen
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at heq
    exact ⟨σ, by simp [heq]⟩
  | .seq s₁ s₂, i, h => by
    simp only [checkValTreeBetaOn, checkValTreeNode, Bool.and_eq_true, List.all_eq_true,
      List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hnode, h1⟩, h2⟩
    refine ValidValTree.seq (validValTree_of_checkValTreeBetaOn h1)
      (validValTree_of_checkValTreeBetaOn h2) fun seq hseq ↦ ?_
    obtain ⟨hlen, seq₁, hseq₁, seq₂, hseq₂, hh1, hmid, hsome, hl2⟩ := hnode seq hseq
    rcases seq with _ | ⟨σ, _ | ⟨π, _ | _⟩⟩ <;> simp at hlen
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hh1 hl2
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨σ, τ, π, rfl, ⟨seq₁, hseq₁, hh1, hτ⟩, ⟨seq₂, hseq₂, hmid.symm.trans hτ, hl2⟩⟩
  | .ifThen b s, i, h => by
    simp only [checkValTreeBetaOn, checkValTreeNode, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨hnode, hs⟩
    refine ValidValTree.ifThen (validValTree_of_checkValTreeBetaOn hs) fun seq hseq ↦ ?_
    have hseq' := hnode seq hseq
    simp only [decide_eq_true_eq] at hseq'
    obtain ⟨hlen, hbr⟩ := hseq'
    rcases seq with _ | ⟨σ, _ | ⟨π, _ | _⟩⟩ <;> simp at hlen
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hbr
    refine ⟨σ, π, rfl, ?_⟩
    cases hb : evalBExp σ b with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
      exact Or.inl ⟨rfl, hbr⟩
    | true =>
      simp only [hb, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hbr
      exact Or.inr ⟨rfl, hbr⟩
  | .whileDo b s, i, h => by
    simp only [checkValTreeBetaOn, checkValTreeNode, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨hnode, hs⟩
    refine ValidValTree.whileDo (validValTree_of_checkValTreeBetaOn hs) fun seq hseq ↦ ?_
    have hseq' := hnode seq hseq
    simp only [decide_eq_true_eq] at hseq'
    obtain ⟨⟨hlen, hlast⟩, hsteps⟩ := hseq'
    refine ⟨hlen, fun last hl ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [hl, Option.isSome_some, ↓reduceIte, Option.getD_some,
        Bool.not_eq_true'] at hlast
      exact hlast
    · have hjr : j ∈ List.range (seq.length - 1) := List.mem_range.2 (by omega)
      have hst := hsteps j hjr
      simp only [List.any_eq_true, decide_eq_true_eq] at hst
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj] at hst
      exact hst

/-- Any `(av, bv)` accepted by `checkSemBeta s σ π av bv` decodes to a `ValidValTree` at the
root witnessing `σ → π`. -/
theorem validValTree_of_checkSemBeta {s : Stmt} {σ π : State} {av bv : ℕ}
    (h : checkSemBeta s σ π av bv = true) :
    ValidValTree s (decodeNestedNodeVal (godelBeta av bv 0)) ∧
      ∃ seq ∈ decodeNestedNodeVal (godelBeta av bv 0),
        seq.head? = some σ ∧ seq.getLast? = some π := by
  simp only [checkSemBeta, checkValTreeBeta, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  exact ⟨validValTree_of_checkValTreeBetaOn
    (vals := fun k ↦ decodeNestedNodeVal (godelBeta av bv k)) h.1, h.2⟩

private theorem primrec_list_any_bt {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (l a).any (p a)) := by
  have heq : (fun a ↦ (l a).any (p a)) = fun a ↦ (l a).foldl (fun acc b ↦ acc || p a b) false := by
    funext a
    suffices ∀ (xs : List β) (init : Bool),
        xs.foldl (fun acc b ↦ acc || p a b) init = (init || xs.any (p a)) by
      simpa using (this (l a) false).symm
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, Bool.or_assoc]
  rw [heq]
  exact Primrec.list_foldl hl (Primrec.const false)
    ((Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)

private theorem primrec_list_all_bt {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun a ↦ (l a).all (p a)) := by
  have heq : (fun a ↦ (l a).all (p a)) = fun a ↦ (l a).foldl (fun acc b ↦ acc && p a b) true := by
    funext a
    suffices ∀ (xs : List β) (init : Bool),
        xs.foldl (fun acc b ↦ acc && p a b) init = (init && xs.all (p a)) by
      simpa using (this (l a) true).symm
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp [ih, Bool.and_assoc]
  rw [heq]
  exact Primrec.list_foldl hl (Primrec.const true)
    ((Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)

private theorem primrec_list_head? {α : Type*} [Primcodable α] :
    Primrec (List.head? : List α → Option α) :=
  (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)).of_eq fun l ↦ by cases l <;> rfl

private theorem primrec_list_getLast? {α : Type*} [Primcodable α] :
    Primrec (List.getLast? : List α → Option α) := by
  have hne : ∀ (xs : List α) (a : α),
      xs.foldl (fun _ x ↦ some x) (some a) = (a :: xs).getLast? := by
    intro xs
    induction xs with
    | nil => intro a; rfl
    | cons b bs ih =>
      intro a
      simpa [List.foldl_cons] using ih b
  have hfold : ∀ (l : List α), l.foldl (fun _ x ↦ some x) (none : Option α) = l.getLast? := by
    intro l
    cases l with
    | nil => rfl
    | cons a as => simpa [List.foldl_cons] using hne as a
  exact (Primrec.list_foldl Primrec.id (Primrec.const (none : Option α))
    ((Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)).to₂)).of_eq hfold

private theorem primrec_checkValTreeNode :
    Primrec (fun p : (Stmt × NestedNodeVal) × (NestedNodeVal × NestedNodeVal) ↦
      checkValTreeNode p.1.1 p.1.2 p.2.1 p.2.2) := by
  let SArg := (Stmt × NestedNodeVal) × (NestedNodeVal × NestedNodeVal)
  let hruns : Primrec (fun p : SArg ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  let hruns1 : Primrec (fun p : SArg ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  let hruns2 : Primrec (fun p : SArg ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  let henc : Primrec (fun p : SArg ↦ encodeStmt p.1.1) :=
    Primrec.encode.comp (Primrec.fst.comp Primrec.fst)
  let hq : Primrec (fun p : SArg ↦ encodeStmt p.1.1 / 4) :=
    Primrec.nat_div.comp henc (Primrec.const 4)
  let hr : Primrec (fun p : SArg ↦ encodeStmt p.1.1 % 4) :=
    Primrec.nat_mod.comp henc (Primrec.const 4)
  let hv : Primrec (fun p : SArg ↦ (encodeStmt p.1.1 / 4).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  let he : Primrec (fun p : SArg ↦ decodeAExp (encodeStmt p.1.1 / 4).unpair.2) :=
    (Primrec.ofNat (α := AExp)).comp (Primrec.snd.comp (Primrec.unpair.comp hq))
  let hb : Primrec (fun p : SArg ↦ decodeBExp (encodeStmt p.1.1 / 4).unpair.1) :=
    (Primrec.ofNat (α := BExp)).comp hv
  have h0 : Primrec (fun p : SArg ↦
      p.1.2.all fun seq ↦ decide (seq.length = 2) &&
        decide (seq[1]?.getD State.empty =
          (seq[0]?.getD State.empty).set (encodeStmt p.1.1 / 4).unpair.1
            (evalAExp (seq[0]?.getD State.empty)
              (decodeAExp (encodeStmt p.1.1 / 4).unpair.2)))) := by
    refine primrec_list_all_bt hruns ?_
    change Primrec (fun u : SArg × List State ↦ decide (u.2.length = 2) &&
      decide (u.2[1]?.getD State.empty =
        (u.2[0]?.getD State.empty).set (encodeStmt u.1.1.1 / 4).unpair.1
          (evalAExp (u.2[0]?.getD State.empty)
            (decodeAExp (encodeStmt u.1.1.1 / 4).unpair.2))))
    have hs0 : Primrec (fun u : SArg × List State ↦ u.2[0]?.getD State.empty) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
        (Primrec.const State.empty)
    have hs1 : Primrec (fun u : SArg × List State ↦ u.2[1]?.getD State.empty) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 1))
        (Primrec.const State.empty)
    have hlen : Primrec (fun u : SArg × List State ↦ decide (u.2.length = 2)) :=
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2)).decide
    have hset : Primrec (fun u : SArg × List State ↦
        (u.2[0]?.getD State.empty).set (encodeStmt u.1.1.1 / 4).unpair.1
          (evalAExp (u.2[0]?.getD State.empty)
            (decodeAExp (encodeStmt u.1.1.1 / 4).unpair.2))) :=
      primrec_state_set.comp ((hs0.pair (hv.comp Primrec.fst)).pair
        (primrec_evalAExp.comp hs0 (he.comp Primrec.fst)))
    exact Primrec.and.comp hlen (Primrec.eq.comp hs1 hset).decide
  have h1 : Primrec (fun p : SArg ↦
      p.1.2.all fun seq ↦ decide (seq.length = 2) &&
        p.2.1.any fun seq₁ ↦ p.2.2.any fun seq₂ ↦
          decide (seq₁.head? = some (seq[0]?.getD State.empty) ∧
            seq₁.getLast? = seq₂.head? ∧ seq₁.getLast?.isSome ∧
            seq₂.getLast? = some (seq[1]?.getD State.empty))) := by
    refine primrec_list_all_bt hruns ?_
    change Primrec (fun u : SArg × List State ↦ decide (u.2.length = 2) &&
      u.1.2.1.any fun seq₁ ↦ u.1.2.2.any fun seq₂ ↦
        decide (seq₁.head? = some (u.2[0]?.getD State.empty) ∧
          seq₁.getLast? = seq₂.head? ∧ seq₁.getLast?.isSome ∧
          seq₂.getLast? = some (u.2[1]?.getD State.empty)))
    have hlen : Primrec (fun u : SArg × List State ↦ decide (u.2.length = 2)) :=
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2)).decide
    have hany1 : Primrec (fun u : SArg × List State ↦
        u.1.2.1.any fun seq₁ ↦ u.1.2.2.any fun seq₂ ↦
          decide (seq₁.head? = some (u.2[0]?.getD State.empty) ∧
            seq₁.getLast? = seq₂.head? ∧ seq₁.getLast?.isSome ∧
            seq₂.getLast? = some (u.2[1]?.getD State.empty))) := by
      refine primrec_list_any_bt (hruns1.comp Primrec.fst) ?_
      change Primrec (fun v : (SArg × List State) × List State ↦
        v.1.1.2.2.any fun seq₂ ↦
          decide (v.2.head? = some (v.1.2[0]?.getD State.empty) ∧
            v.2.getLast? = seq₂.head? ∧ v.2.getLast?.isSome ∧
            seq₂.getLast? = some (v.1.2[1]?.getD State.empty)))
      refine primrec_list_any_bt (hruns2.comp (Primrec.fst.comp Primrec.fst)) ?_
      change Primrec (fun z : ((SArg × List State) × List State) × List State ↦
        decide (z.1.2.head? = some (z.1.1.2[0]?.getD State.empty) ∧
          z.1.2.getLast? = z.2.head? ∧ z.1.2.getLast?.isSome ∧
          z.2.getLast? = some (z.1.1.2[1]?.getD State.empty)))
      have hseq : Primrec (fun z : ((SArg × List State) × List State) × List State ↦ z.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hseq1 : Primrec (fun z : ((SArg × List State) × List State) × List State ↦ z.1.2) :=
        Primrec.snd.comp Primrec.fst
      have hseq2 : Primrec (fun z : ((SArg × List State) × List State) × List State ↦ z.2) :=
        Primrec.snd
      have hs0 := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hseq (Primrec.const 0)) (Primrec.const State.empty)
      have hs1 := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hseq (Primrec.const 1)) (Primrec.const State.empty)
      have c1 := (Primrec.eq.comp (primrec_list_head?.comp hseq1)
        (Primrec.option_some.comp hs0)).decide
      have c2 := (Primrec.eq.comp (primrec_list_getLast?.comp hseq1)
        (primrec_list_head?.comp hseq2)).decide
      have c3 := Primrec.option_isSome.comp (primrec_list_getLast?.comp hseq1)
      have c4 := (Primrec.eq.comp (primrec_list_getLast?.comp hseq2)
        (Primrec.option_some.comp hs1)).decide
      have hsome : ∀ l : List State, l.getLast?.isSome = !decide (l = []) := by
        intro l; cases l <;> simp
      exact (Primrec.and.comp c1 (Primrec.and.comp c2 (Primrec.and.comp c3 c4))).of_eq fun z ↦ by
        simp only [hsome]
        cases decide (z.1.2 = []) <;> simp
    exact Primrec.and.comp hlen hany1
  have h2 : Primrec (fun p : SArg ↦
      p.1.2.all fun seq ↦ decide (seq.length = 2) &&
        if evalBExp (seq[0]?.getD State.empty) (decodeBExp (encodeStmt p.1.1 / 4).unpair.1) then
          p.2.2.any fun cseq ↦
            decide (cseq.head? = some (seq[0]?.getD State.empty) ∧
              cseq.getLast? = some (seq[1]?.getD State.empty))
        else decide (seq[1]?.getD State.empty = seq[0]?.getD State.empty)) := by
    refine primrec_list_all_bt hruns ?_
    change Primrec (fun u : SArg × List State ↦ decide (u.2.length = 2) &&
      if evalBExp (u.2[0]?.getD State.empty) (decodeBExp (encodeStmt u.1.1.1 / 4).unpair.1) then
        u.1.2.2.any fun cseq ↦
          decide (cseq.head? = some (u.2[0]?.getD State.empty) ∧
            cseq.getLast? = some (u.2[1]?.getD State.empty))
      else decide (u.2[1]?.getD State.empty = u.2[0]?.getD State.empty))
    have hlen : Primrec (fun u : SArg × List State ↦ decide (u.2.length = 2)) :=
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2)).decide
    have hs0 : Primrec (fun u : SArg × List State ↦ u.2[0]?.getD State.empty) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
        (Primrec.const State.empty)
    have hs1 : Primrec (fun u : SArg × List State ↦ u.2[1]?.getD State.empty) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 1))
        (Primrec.const State.empty)
    have hevb := primrec_evalBExp.comp hs0 (hb.comp Primrec.fst)
    have hany : Primrec (fun u : SArg × List State ↦
        u.1.2.2.any fun cseq ↦
          decide (cseq.head? = some (u.2[0]?.getD State.empty) ∧
            cseq.getLast? = some (u.2[1]?.getD State.empty))) := by
      refine primrec_list_any_bt (hruns2.comp Primrec.fst) ?_
      change Primrec (fun v : (SArg × List State) × List State ↦
        decide (v.2.head? = some (v.1.2[0]?.getD State.empty) ∧
          v.2.getLast? = some (v.1.2[1]?.getD State.empty)))
      have hs0' : Primrec (fun v : (SArg × List State) × List State ↦
          v.1.2[0]?.getD State.empty) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
          (Primrec.const State.empty)
      have hs1' : Primrec (fun v : (SArg × List State) × List State ↦
          v.1.2[1]?.getD State.empty) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
          (Primrec.const State.empty)
      have c1 := (Primrec.eq.comp (primrec_list_head?.comp Primrec.snd)
        (Primrec.option_some.comp hs0')).decide
      have c2 := (Primrec.eq.comp (primrec_list_getLast?.comp Primrec.snd)
        (Primrec.option_some.comp hs1')).decide
      exact (Primrec.and.comp c1 c2).of_eq fun _ ↦ (Bool.decide_and _ _).symm
    have hite : Primrec (fun u : SArg × List State ↦
        if evalBExp (u.2[0]?.getD State.empty) (decodeBExp (encodeStmt u.1.1.1 / 4).unpair.1) then
          u.1.2.2.any fun cseq ↦
            decide (cseq.head? = some (u.2[0]?.getD State.empty) ∧
              cseq.getLast? = some (u.2[1]?.getD State.empty))
        else decide (u.2[1]?.getD State.empty = u.2[0]?.getD State.empty)) := by
      refine (Primrec.ite (Primrec.eq.comp hevb (Primrec.const true)) hany
        (Primrec.eq.comp hs1 hs0).decide).of_eq fun u ↦ ?_
      cases evalBExp (u.2[0]?.getD State.empty)
          (decodeBExp (encodeStmt u.1.1.1 / 4).unpair.1) <;> simp
    exact Primrec.and.comp hlen hite
  have h3 : Primrec (fun p : SArg ↦
      p.1.2.all fun seq ↦
        decide (1 ≤ seq.length) &&
        (if seq.getLast?.isSome then
          !(evalBExp (seq.getLast?.getD State.empty) (decodeBExp (encodeStmt p.1.1 / 4).unpair.1))
        else false) &&
        ((List.range (seq.length - 1)).all fun j ↦
          evalBExp (seq[j]?.getD State.empty) (decodeBExp (encodeStmt p.1.1 / 4).unpair.1) &&
          p.2.2.any fun cseq ↦
            decide (cseq.head? = some (seq[j]?.getD State.empty) ∧
              cseq.getLast? = some (seq[j + 1]?.getD State.empty)))) := by
    refine primrec_list_all_bt hruns ?_
    change Primrec (fun u : SArg × List State ↦
      decide (1 ≤ u.2.length) &&
      (if u.2.getLast?.isSome then
        !(evalBExp (u.2.getLast?.getD State.empty) (decodeBExp (encodeStmt u.1.1.1 / 4).unpair.1))
      else false) &&
      ((List.range (u.2.length - 1)).all fun j ↦
        evalBExp (u.2[j]?.getD State.empty) (decodeBExp (encodeStmt u.1.1.1 / 4).unpair.1) &&
        u.1.2.2.any fun cseq ↦
          decide (cseq.head? = some (u.2[j]?.getD State.empty) ∧
            cseq.getLast? = some (u.2[j + 1]?.getD State.empty))))
    have hlen : Primrec (fun u : SArg × List State ↦ decide (1 ≤ u.2.length)) :=
      (Primrec.nat_le.comp (Primrec.const 1) (Primrec.list_length.comp Primrec.snd)).decide
    have hlast : Primrec (fun u : SArg × List State ↦ u.2.getLast?) :=
      primrec_list_getLast?.comp Primrec.snd
    have hlastb : Primrec (fun u : SArg × List State ↦
        if u.2.getLast?.isSome then
          !(evalBExp (u.2.getLast?.getD State.empty) (decodeBExp (encodeStmt u.1.1.1 / 4).unpair.1))
        else false) := by
      refine (Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp hlast) (Primrec.const true))
        (Primrec.not.comp (primrec_evalBExp.comp
          (Primrec.option_getD.comp hlast (Primrec.const State.empty)) (hb.comp Primrec.fst)))
        (Primrec.const false)).of_eq fun u ↦ ?_
      cases u.2.getLast?.isSome <;> simp
    have hrange : Primrec (fun u : SArg × List State ↦ List.range (u.2.length - 1)) :=
      Primrec.list_range.comp (Primrec.pred.comp (Primrec.list_length.comp Primrec.snd))
    have hall : Primrec (fun u : SArg × List State ↦
        (List.range (u.2.length - 1)).all fun j ↦
          evalBExp (u.2[j]?.getD State.empty) (decodeBExp (encodeStmt u.1.1.1 / 4).unpair.1) &&
          u.1.2.2.any fun cseq ↦
            decide (cseq.head? = some (u.2[j]?.getD State.empty) ∧
              cseq.getLast? = some (u.2[j + 1]?.getD State.empty))) := by
      refine primrec_list_all_bt hrange ?_
      change Primrec (fun z : (SArg × List State) × ℕ ↦
        evalBExp (z.1.2[z.2]?.getD State.empty) (decodeBExp (encodeStmt z.1.1.1.1 / 4).unpair.1) &&
        z.1.1.2.2.any fun cseq ↦
          decide (cseq.head? = some (z.1.2[z.2]?.getD State.empty) ∧
            cseq.getLast? = some (z.1.2[z.2 + 1]?.getD State.empty)))
      have hseqj : Primrec (fun z : (SArg × List State) × ℕ ↦ z.1.2[z.2]?.getD State.empty) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const State.empty)
      have hevb := primrec_evalBExp.comp hseqj (hb.comp (Primrec.fst.comp Primrec.fst))
      have hany : Primrec (fun z : (SArg × List State) × ℕ ↦
          z.1.1.2.2.any fun cseq ↦
            decide (cseq.head? = some (z.1.2[z.2]?.getD State.empty) ∧
              cseq.getLast? = some (z.1.2[z.2 + 1]?.getD State.empty))) := by
        refine primrec_list_any_bt (hruns2.comp (Primrec.fst.comp Primrec.fst)) ?_
        change Primrec (fun w : ((SArg × List State) × ℕ) × List State ↦
          decide (w.2.head? = some (w.1.1.2[w.1.2]?.getD State.empty) ∧
            w.2.getLast? = some (w.1.1.2[w.1.2 + 1]?.getD State.empty)))
        have hzseq : Primrec (fun w : ((SArg × List State) × ℕ) × List State ↦ w.1.1.2) :=
          Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
        have hzj : Primrec (fun w : ((SArg × List State) × ℕ) × List State ↦ w.1.2) :=
          Primrec.snd.comp Primrec.fst
        have hsj := Primrec.option_getD.comp
          (Primrec.list_getElem?.comp hzseq hzj) (Primrec.const State.empty)
        have hsj1 := Primrec.option_getD.comp
          (Primrec.list_getElem?.comp hzseq (Primrec.succ.comp hzj)) (Primrec.const State.empty)
        have c1 := (Primrec.eq.comp (primrec_list_head?.comp Primrec.snd)
          (Primrec.option_some.comp hsj)).decide
        have c2 := (Primrec.eq.comp (primrec_list_getLast?.comp Primrec.snd)
          (Primrec.option_some.comp hsj1)).decide
        exact (Primrec.and.comp c1 c2).of_eq fun _ ↦ (Bool.decide_and _ _).symm
      exact Primrec.and.comp hevb hany
    exact Primrec.and.comp (Primrec.and.comp hlen hlastb) hall
  refine (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) h0
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) h1
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) h2 h3))).of_eq fun p ↦ ?_
  rcases p with ⟨⟨s, runs⟩, ⟨runs1, runs2⟩⟩
  cases s with
  | assign v e =>
    have hq' : encodeStmt (.assign v e) / 4 = Nat.pair v (encodeAExp e) := by
      simp [encodeStmt_assign]
    have hr' : encodeStmt (.assign v e) % 4 = 0 := by simp [encodeStmt_assign]
    simp [checkValTreeNode, hq', hr', decodeAExp_encodeAExp]
  | seq s₁ s₂ =>
    have hr' : encodeStmt (.seq s₁ s₂) % 4 = 1 := by simp [encodeStmt_seq]
    simp [checkValTreeNode, hr']
  | ifThen b s =>
    have hq' : encodeStmt (.ifThen b s) / 4 = Nat.pair (encodeBExp b) (encodeStmt s) := by
      simp [encodeStmt_ifThen]; omega
    have hr' : encodeStmt (.ifThen b s) % 4 = 2 := by simp [encodeStmt_ifThen]
    simp [checkValTreeNode, hq', hr', decodeBExp_encodeBExp]
  | whileDo b s =>
    have hq' : encodeStmt (.whileDo b s) / 4 = Nat.pair (encodeBExp b) (encodeStmt s) := by
      simp [encodeStmt_whileDo]; omega
    have hr' : encodeStmt (.whileDo b s) % 4 = 3 := by simp [encodeStmt_whileDo]
    simp [checkValTreeNode, hq', hr', decodeBExp_encodeBExp]

private def stmtNodes : Stmt → ℕ
  | .assign _ _ => 1
  | .seq s₁ s₂ => 1 + stmtNodes s₁ + stmtNodes s₂
  | .ifThen _ s => 1 + stmtNodes s
  | .whileDo _ s => 1 + stmtNodes s

private theorem add_le_natPair (a b : ℕ) : a + b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · have := Nat.le_mul_self b; omega
  · have := Nat.le_mul_self a; omega

private theorem stmtNodes_le_two_encodeStmt_succ (s : Stmt) :
    stmtNodes s ≤ 2 * encodeStmt s + 1 := by
  induction s with
  | assign _ _ => simp [stmtNodes]
  | seq s₁ s₂ ih1 ih2 =>
    have hp := add_le_natPair (encodeStmt s₁) (encodeStmt s₂)
    simp only [stmtNodes, encodeStmt_seq]; omega
  | ifThen b s ih =>
    have hp := add_le_natPair (encodeBExp b) (encodeStmt s)
    simp only [stmtNodes, encodeStmt_ifThen]; omega
  | whileDo b s ih =>
    have hp := add_le_natPair (encodeBExp b) (encodeStmt s)
    simp only [stmtNodes, encodeStmt_whileDo]; omega

private def stepCheck (av bv : ℕ) (stk : List (Stmt × ℕ)) : Option (List (Stmt × ℕ)) :=
  match stk with
  | [] => some []
  | (s, i) :: rest =>
    let runs := decodeNestedNodeVal (godelBeta av bv i)
    let runs₁ := decodeNestedNodeVal (godelBeta av bv (2 * i + 1))
    let runs₂ := decodeNestedNodeVal (godelBeta av bv (2 * i + 2))
    if checkValTreeNode s runs runs₁ runs₂ then
      match s with
      | .assign _ _ => some rest
      | .seq s₁ s₂ => some ((s₁, 2 * i + 1) :: (s₂, 2 * i + 2) :: rest)
      | .ifThen _ s' => some ((s', 2 * i + 2) :: rest)
      | .whileDo _ s' => some ((s', 2 * i + 2) :: rest)
    else none

private def runCheck (av bv : ℕ) (steps : ℕ) (stk : List (Stmt × ℕ)) :
    Option (List (Stmt × ℕ)) :=
  steps.rec (some stk) fun _ ih ↦ ih.bind (stepCheck av bv)

private theorem primrec_checkValTreeBeta :
    Primrec (fun p : (ℕ × ℕ) × (Stmt × ℕ) ↦ checkValTreeBeta p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hstep : Primrec (fun p : (ℕ × ℕ) × List (Stmt × ℕ) ↦ stepCheck p.1.1 p.1.2 p.2) := by
    have hcons : Primrec₂ (fun (p : (ℕ × ℕ) × List (Stmt × ℕ))
        (hd : (Stmt × ℕ) × List (Stmt × ℕ)) ↦
        let ab := p.1
        let s := hd.1.1
        let i := hd.1.2
        let rest := hd.2
        let runs := decodeNestedNodeVal (godelBeta ab.1 ab.2 i)
        let runs₁ := decodeNestedNodeVal (godelBeta ab.1 ab.2 (2 * i + 1))
        let runs₂ := decodeNestedNodeVal (godelBeta ab.1 ab.2 (2 * i + 2))
        let q := encode s / 4
        if checkValTreeNode s runs runs₁ runs₂ then
          if encode s % 4 = 0 then some rest
          else if encode s % 4 = 1 then
            some ((ofNat Stmt q.unpair.1, 2 * i + 1) ::
              (ofNat Stmt q.unpair.2, 2 * i + 2) :: rest)
          else some ((ofNat Stmt q.unpair.2, 2 * i + 2) :: rest)
        else (none : Option (List (Stmt × ℕ)))) := by
      change Primrec (fun u : ((ℕ × ℕ) × List (Stmt × ℕ)) × ((Stmt × ℕ) × List (Stmt × ℕ)) ↦
        let ab := u.1.1
        let s := u.2.1.1
        let i := u.2.1.2
        let rest := u.2.2
        let runs := decodeNestedNodeVal (godelBeta ab.1 ab.2 i)
        let runs₁ := decodeNestedNodeVal (godelBeta ab.1 ab.2 (2 * i + 1))
        let runs₂ := decodeNestedNodeVal (godelBeta ab.1 ab.2 (2 * i + 2))
        let q := encode s / 4
        if checkValTreeNode s runs runs₁ runs₂ then
          if encode s % 4 = 0 then some rest
          else if encode s % 4 = 1 then
            some ((ofNat Stmt q.unpair.1, 2 * i + 1) ::
              (ofNat Stmt q.unpair.2, 2 * i + 2) :: rest)
          else some ((ofNat Stmt q.unpair.2, 2 * i + 2) :: rest)
        else (none : Option (List (Stmt × ℕ))))
      have hab : Primrec (fun u : ((ℕ × ℕ) × List (Stmt × ℕ)) ×
          ((Stmt × ℕ) × List (Stmt × ℕ)) ↦ u.1.1) := Primrec.fst.comp Primrec.fst
      have hs : Primrec (fun u : ((ℕ × ℕ) × List (Stmt × ℕ)) ×
          ((Stmt × ℕ) × List (Stmt × ℕ)) ↦ u.2.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
      have hi : Primrec (fun u : ((ℕ × ℕ) × List (Stmt × ℕ)) ×
          ((Stmt × ℕ) × List (Stmt × ℕ)) ↦ u.2.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
      have hrest : Primrec (fun u : ((ℕ × ℕ) × List (Stmt × ℕ)) ×
          ((Stmt × ℕ) × List (Stmt × ℕ)) ↦ u.2.2) := Primrec.snd.comp Primrec.snd
      have hi1 := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hi)
      have hi2 := Primrec.succ.comp hi1
      have hval0 := primrec_decodeNestedNodeVal.comp (primrec_godelBeta.comp (hab.pair hi))
      have hval1 := primrec_decodeNestedNodeVal.comp (primrec_godelBeta.comp (hab.pair hi1))
      have hval2 := primrec_decodeNestedNodeVal.comp (primrec_godelBeta.comp (hab.pair hi2))
      have hchk := primrec_checkValTreeNode.comp ((hs.pair hval0).pair (hval1.pair hval2))
      have hq := Primrec.nat_div.comp (Primrec.encode.comp hs) (Primrec.const 4)
      have hr := Primrec.nat_mod.comp (Primrec.encode.comp hs) (Primrec.const 4)
      have hs1 := (Primrec.ofNat (α := Stmt)).comp (Primrec.fst.comp (Primrec.unpair.comp hq))
      have hs2 := (Primrec.ofNat (α := Stmt)).comp (Primrec.snd.comp (Primrec.unpair.comp hq))
      have hbr1 := Primrec.option_some.comp
        (Primrec.list_cons.comp (hs1.pair hi1) (Primrec.list_cons.comp (hs2.pair hi2) hrest))
      have hbr2 := Primrec.option_some.comp (Primrec.list_cons.comp (hs2.pair hi2) hrest)
      have hinner := Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
        (Primrec.option_some.comp hrest)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hbr1 hbr2)
      exact Primrec.ite (Primrec.eq.comp hchk (Primrec.const true)) hinner (Primrec.const none)
        |>.of_eq fun u ↦ by
          by_cases hc : checkValTreeNode u.2.1.1
            (decodeNestedNodeVal (godelBeta u.1.1.1 u.1.1.2 u.2.1.2))
            (decodeNestedNodeVal (godelBeta u.1.1.1 u.1.1.2 (2 * u.2.1.2 + 1)))
            (decodeNestedNodeVal (godelBeta u.1.1.1 u.1.1.2 (2 * u.2.1.2 + 2))) = true
          · simp [hc]
          · simp [hc]
    refine (Primrec.list_casesOn Primrec.snd
      (Primrec.const (some ([] : List (Stmt × ℕ)))) hcons).of_eq fun ⟨ab, stk⟩ ↦ ?_
    cases stk with
    | nil => rfl
    | cons hd rest =>
      rcases hd with ⟨s, i⟩
      by_cases hc : checkValTreeNode s (decodeNestedNodeVal (godelBeta ab.1 ab.2 i))
          (decodeNestedNodeVal (godelBeta ab.1 ab.2 (2 * i + 1)))
          (decodeNestedNodeVal (godelBeta ab.1 ab.2 (2 * i + 2))) = true
      · simp only [stepCheck, hc, ↓reduceIte]
        cases s with
        | assign v e =>
          have hr : encode (Stmt.assign v e) % 4 = 0 := by
            change encodeStmt (.assign v e) % 4 = 0
            simp [encodeStmt_assign]
          simp [hr]
        | seq s₁ s₂ =>
          have hq : encode (Stmt.seq s₁ s₂) / 4 = Nat.pair (encode s₁) (encode s₂) := by
            change encodeStmt (.seq s₁ s₂) / 4 = Nat.pair (encodeStmt s₁) (encodeStmt s₂)
            simp [encodeStmt_seq]; omega
          have hr : encode (Stmt.seq s₁ s₂) % 4 = 1 := by
            change encodeStmt (.seq s₁ s₂) % 4 = 1
            simp [encodeStmt_seq]
          simp [hq, hr, ofNat_encode]
        | ifThen b s' =>
          have hq : encode (Stmt.ifThen b s') / 4 = Nat.pair (encodeBExp b) (encode s') := by
            change encodeStmt (.ifThen b s') / 4 = Nat.pair (encodeBExp b) (encodeStmt s')
            simp [encodeStmt_ifThen]; omega
          have hr : encode (Stmt.ifThen b s') % 4 = 2 := by
            change encodeStmt (.ifThen b s') % 4 = 2
            simp [encodeStmt_ifThen]
          simp [hq, hr, ofNat_encode]
        | whileDo b s' =>
          have hq : encode (Stmt.whileDo b s') / 4 = Nat.pair (encodeBExp b) (encode s') := by
            change encodeStmt (.whileDo b s') / 4 = Nat.pair (encodeBExp b) (encodeStmt s')
            simp [encodeStmt_whileDo]; omega
          have hr : encode (Stmt.whileDo b s') % 4 = 3 := by
            change encodeStmt (.whileDo b s') % 4 = 3
            simp [encodeStmt_whileDo]
          simp [hq, hr, ofNat_encode]
      · simp [stepCheck, hc]
  have hrun :
      Primrec (fun p : (ℕ × ℕ) × ℕ × List (Stmt × ℕ) ↦ runCheck p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hstep' : Primrec₂ (fun (u : (ℕ × ℕ) × List (Stmt × ℕ))
        (q : ℕ × Option (List (Stmt × ℕ))) ↦ q.2.bind (stepCheck u.1.1 u.1.2)) := by
      change Primrec (fun z : ((ℕ × ℕ) × List (Stmt × ℕ)) × (ℕ × Option (List (Stmt × ℕ))) ↦
        z.2.2.bind (stepCheck z.1.1.1 z.1.1.2))
      refine Primrec.option_bind (Primrec.snd.comp Primrec.snd) ?_
      change Primrec (fun w : (((ℕ × ℕ) × List (Stmt × ℕ)) × (ℕ × Option (List (Stmt × ℕ)))) ×
          List (Stmt × ℕ) ↦ stepCheck w.1.1.1.1 w.1.1.1.2 w.2)
      exact hstep.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
    have hbase : Primrec (fun u : (ℕ × ℕ) × List (Stmt × ℕ) ↦ some u.2) :=
      Primrec.option_some.comp Primrec.snd
    exact (Primrec.nat_rec hbase hstep' |>.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)).of_eq fun ⟨ab, steps, stk⟩ ↦ by
        induction steps with
        | zero => rfl
        | succ n ih => exact congrArg (fun o ↦ o.bind (stepCheck ab.1 ab.2)) ih
  have hrun_add : ∀ av bv a b stk,
      runCheck av bv (a + b) stk = (runCheck av bv a stk).bind (runCheck av bv b) := by
    intro av bv a b stk
    induction b generalizing stk with
    | zero => cases runCheck av bv a stk <;> rfl
    | succ m ih =>
      have : a + (m + 1) = (a + m) + 1 := by omega
      rw [this]
      change (runCheck av bv (a + m) stk).bind (stepCheck av bv) = _
      rw [ih]
      cases runCheck av bv a stk <;> rfl
  have hrun_nil : ∀ av bv m, runCheck av bv m [] = some [] := by
    intro av bv m; induction m with
    | zero => rfl
    | succ k ih => change (runCheck av bv k []).bind (stepCheck av bv) = _; rw [ih]; rfl
  have hnode_assign : ∀ v e r r₁ r₂,
      checkValTreeNode (.assign v e) r r₁ r₂ = checkValTreeNode (.assign v e) r [] [] :=
    fun _ _ _ _ _ ↦ rfl
  have hnode_if : ∀ b s r r₁ r₂,
      checkValTreeNode (.ifThen b s) r r₁ r₂ = checkValTreeNode (.ifThen b s) r [] r₂ :=
    fun _ _ _ _ _ ↦ rfl
  have hnode_while : ∀ b s r r₁ r₂,
      checkValTreeNode (.whileDo b s) r r₁ r₂ = checkValTreeNode (.whileDo b s) r [] r₂ :=
    fun _ _ _ _ _ ↦ rfl
  have hspec : ∀ (av bv : ℕ) (s : Stmt) (i : ℕ) (rest : List (Stmt × ℕ)),
      (checkValTreeBeta av bv s i = true →
        runCheck av bv (stmtNodes s) ((s, i) :: rest) = some rest) ∧
      (checkValTreeBeta av bv s i = false →
        runCheck av bv (stmtNodes s) ((s, i) :: rest) = none) := by
    intro av bv s
    induction s with
    | assign v e =>
      intro i rest
      have hstep1 : ∀ stk, runCheck av bv 1 stk = stepCheck av bv stk := fun _ ↦ rfl
      simp only [checkValTreeBeta, checkValTreeBetaOn, stmtNodes]
      rw [hstep1]
      simp only [stepCheck, hnode_assign]
      cases checkValTreeNode (.assign v e) (decodeNestedNodeVal (godelBeta av bv i)) [] [] <;>
        simp
    | seq s₁ s₂ ih1 ih2 =>
      intro i rest
      have hstep1 : ∀ stk, runCheck av bv 1 stk = stepCheck av bv stk := fun _ ↦ rfl
      have h1 : runCheck av bv (1 + stmtNodes s₁ + stmtNodes s₂) ((.seq s₁ s₂, i) :: rest) =
          (stepCheck av bv ((.seq s₁ s₂, i) :: rest)).bind (fun stk ↦
            (runCheck av bv (stmtNodes s₁) stk).bind (runCheck av bv (stmtNodes s₂))) := by
        rw [add_assoc 1 (stmtNodes s₁) (stmtNodes s₂),
          hrun_add av bv 1 (stmtNodes s₁ + stmtNodes s₂), hstep1]
        cases stepCheck av bv ((.seq s₁ s₂, i) :: rest) with
        | none => rfl
        | some stk => exact hrun_add av bv (stmtNodes s₁) (stmtNodes s₂) stk
      simp only [checkValTreeBeta, checkValTreeBetaOn, stmtNodes]
      rw [h1]
      cases hc : checkValTreeNode (.seq s₁ s₂) (decodeNestedNodeVal (godelBeta av bv i))
          (decodeNestedNodeVal (godelBeta av bv (2 * i + 1)))
          (decodeNestedNodeVal (godelBeta av bv (2 * i + 2))) with
      | false =>
        constructor
        · intro hf; simp at hf
        · intro _; simp [stepCheck, hc]
      | true =>
        simp only [stepCheck, hc, ↓reduceIte, Option.bind_some, Bool.true_and]
        cases hc1 : checkValTreeBeta av bv s₁ (2 * i + 1) with
        | false =>
          have h1f := (ih1 (2 * i + 1) ((s₂, 2 * i + 2) :: rest)).2 hc1
          simp only [checkValTreeBeta] at hc1
          simp only [hc1, Bool.false_and, Bool.false_eq_true, IsEmpty.forall_iff, h1f,
            Option.bind_none, implies_true, and_self]
        | true =>
          have h1t := (ih1 (2 * i + 1) ((s₂, 2 * i + 2) :: rest)).1 hc1
          simp only [checkValTreeBeta] at hc1
          simp only [hc1, Bool.true_and, h1t, Option.bind_some]
          exact ih2 (2 * i + 2) rest
    | ifThen b s ih =>
      intro i rest
      have hstep1 : ∀ stk, runCheck av bv 1 stk = stepCheck av bv stk := fun _ ↦ rfl
      simp only [checkValTreeBeta, checkValTreeBetaOn, stmtNodes]
      rw [hrun_add av bv 1 (stmtNodes s), hstep1]
      simp only [stepCheck, hnode_if]
      cases hc : checkValTreeNode (.ifThen b s) (decodeNestedNodeVal (godelBeta av bv i)) []
          (decodeNestedNodeVal (godelBeta av bv (2 * i + 2))) with
      | false =>
        constructor
        · intro hf; simp at hf
        · intro _; simp
      | true =>
        simp only [↓reduceIte, Option.bind_some, Bool.true_and]
        exact ih (2 * i + 2) rest
    | whileDo b s ih =>
      intro i rest
      have hstep1 : ∀ stk, runCheck av bv 1 stk = stepCheck av bv stk := fun _ ↦ rfl
      simp only [checkValTreeBeta, checkValTreeBetaOn, stmtNodes]
      rw [hrun_add av bv 1 (stmtNodes s), hstep1]
      simp only [stepCheck, hnode_while]
      cases hc : checkValTreeNode (.whileDo b s) (decodeNestedNodeVal (godelBeta av bv i)) []
          (decodeNestedNodeVal (godelBeta av bv (2 * i + 2))) with
      | false =>
        constructor
        · intro hf; simp at hf
        · intro _; simp
      | true =>
        simp only [↓reduceIte, Option.bind_some, Bool.true_and]
        exact ih (2 * i + 2) rest
  have hsteps : Primrec (fun p : (ℕ × ℕ) × (Stmt × ℕ) ↦ 2 * encodeStmt p.2.1 + 1) :=
    Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
  have hstk : Primrec (fun p : (ℕ × ℕ) × (Stmt × ℕ) ↦ [p.2]) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.const [])
  refine (Primrec.option_isSome.comp
    (hrun.comp (Primrec.fst.pair (hsteps.pair hstk)))).of_eq fun ⟨⟨av, bv⟩, s, i⟩ ↦ ?_
  have hle : stmtNodes s ≤ 2 * encodeStmt s + 1 := stmtNodes_le_two_encodeStmt_succ s
  have hdiff : 2 * encodeStmt s + 1 = stmtNodes s + (2 * encodeStmt s + 1 - stmtNodes s) := by
    omega
  rw [hdiff, hrun_add]
  cases hc : checkValTreeBeta av bv s i with
  | true =>
    rw [(hspec av bv s i []).1 hc, Option.bind_some, hrun_nil]
    rfl
  | false =>
    rw [(hspec av bv s i []).2 hc]
    rfl

/-- Primitive recursiveness of `checkSemBeta`. -/
theorem primrec_checkSemBeta :
    Primrec (fun p : ((Stmt × State) × State) × (ℕ × ℕ) ↦
      checkSemBeta p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  let SArg := ((Stmt × State) × State) × (ℕ × ℕ)
  have hs : Primrec (fun p : SArg ↦ p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hσ : Primrec (fun p : SArg ↦ p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hπ : Primrec (fun p : SArg ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hab : Primrec (fun p : SArg ↦ p.2) := Primrec.snd
  have htree := primrec_checkValTreeBeta.comp (hab.pair (hs.pair (Primrec.const 0)))
  have hroot := primrec_decodeNestedNodeVal.comp
    (primrec_godelBeta.comp (hab.pair (Primrec.const 0)))
  have hany : Primrec (fun p : SArg ↦
      (decodeNestedNodeVal (godelBeta p.2.1 p.2.2 0)).any fun seq ↦
        decide (seq.head? = some p.1.1.2 ∧ seq.getLast? = some p.1.2)) := by
    refine primrec_list_any_bt hroot ?_
    change Primrec (fun u : SArg × List State ↦
      decide (u.2.head? = some u.1.1.1.2 ∧ u.2.getLast? = some u.1.1.2))
    have c1 := (Primrec.eq.comp (primrec_list_head?.comp Primrec.snd)
      (Primrec.option_some.comp (hσ.comp Primrec.fst))).decide
    have c2 := (Primrec.eq.comp (primrec_list_getLast?.comp Primrec.snd)
      (Primrec.option_some.comp (hπ.comp Primrec.fst))).decide
    exact (Primrec.and.comp c1 c2).of_eq fun _ ↦ (Bool.decide_and _ _).symm
  exact Primrec.and.comp htree hany

private def inHeapSubtree (r : ℕ) : ℕ → Bool
  | 0 => r == 0
  | k + 1 => if k + 1 == r then true else if k + 1 < r then false else inHeapSubtree r (k / 2)
termination_by k => k

private theorem inHeapSubtree_self (r : ℕ) : inHeapSubtree r r = true := by
  cases r <;> simp [inHeapSubtree]

private theorem inHeapSubtree_lt {r k : ℕ} (h : k < r) : inHeapSubtree r k = false := by
  cases k with
  | zero => simp [inHeapSubtree]; omega
  | succ m =>
    rw [inHeapSubtree]
    have hne : (m + 1 == r) = false := beq_false_of_ne (by omega)
    simp [hne, h]

private theorem inHeapSubtree_ge {r k : ℕ} (h : inHeapSubtree r k = true) : r ≤ k := by
  by_contra hlt
  have := inHeapSubtree_lt (Nat.lt_of_not_le hlt)
  simp [h] at this

private theorem inHeapSubtree_disjoint (i : ℕ) :
    ∀ k, ¬(inHeapSubtree (2 * i + 1) k = true ∧ inHeapSubtree (2 * i + 2) k = true) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ⟨h1, h2⟩
    have hge1 := inHeapSubtree_ge h1
    have hge2 := inHeapSubtree_ge h2
    cases k with
    | zero => omega
    | succ m =>
      by_cases hm2 : m + 1 = 2 * i + 2
      · rw [hm2, inHeapSubtree] at h1
        have hne : (2 * i + 2 == 2 * i + 1) = false := by simp
        have hlt : ¬(2 * i + 2 < 2 * i + 1) := by omega
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt, hdiv] at h1
        have := inHeapSubtree_ge h1; omega
      · rw [inHeapSubtree] at h1 h2
        have hne1 : (m + 1 == 2 * i + 1) = false := beq_false_of_ne (by omega)
        have hne2 : (m + 1 == 2 * i + 2) = false := beq_false_of_ne hm2
        have hlt1 : ¬(m + 1 < 2 * i + 1) := by omega
        have hlt2 : ¬(m + 1 < 2 * i + 2) := by omega
        simp only [hne1, hlt1, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [hne2, hlt2, Bool.false_eq_true, ↓reduceIte] at h2
        exact ih (m / 2) (by omega) ⟨h1, h2⟩

private theorem inHeapSubtree_left {i k : ℕ} (hk : inHeapSubtree (2 * i + 1) k = true) :
    inHeapSubtree i k = true := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hge := inHeapSubtree_ge hk
    cases k with
    | zero => omega
    | succ m =>
      by_cases hm : m + 1 = 2 * i + 1
      · have hm' : m = 2 * i := by omega
        rw [hm', inHeapSubtree]
        simp only [beq_false_of_ne (by omega : 2 * i + 1 ≠ i), Bool.false_eq_true, ↓reduceIte,
          eq_false (by omega : ¬(2 * i + 1 < i)), (by omega : 2 * i / 2 = i), inHeapSubtree_self]
      · rw [inHeapSubtree] at hk ⊢
        simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte,
          eq_false (by omega : ¬(m + 1 < 2 * i + 1))] at hk
        simp only [beq_false_of_ne (by omega : m + 1 ≠ i), Bool.false_eq_true, ↓reduceIte,
          eq_false (by omega : ¬(m + 1 < i))]
        exact ih (m / 2) (by omega) hk

private theorem inHeapSubtree_right {i k : ℕ} (hk : inHeapSubtree (2 * i + 2) k = true) :
    inHeapSubtree i k = true := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hge := inHeapSubtree_ge hk
    cases k with
    | zero => omega
    | succ m =>
      by_cases hm : m + 1 = 2 * i + 2
      · have hm' : m = 2 * i + 1 := by omega
        rw [hm', inHeapSubtree]
        simp only [beq_false_of_ne (by omega : 2 * i + 1 + 1 ≠ i), Bool.false_eq_true, ↓reduceIte,
          eq_false (by omega : ¬(2 * i + 1 + 1 < i)), (by omega : (2 * i + 1) / 2 = i),
          inHeapSubtree_self]
      · rw [inHeapSubtree] at hk ⊢
        simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte,
          eq_false (by omega : ¬(m + 1 < 2 * i + 2))] at hk
        simp only [beq_false_of_ne (by omega : m + 1 ≠ i), Bool.false_eq_true, ↓reduceIte,
          eq_false (by omega : ¬(m + 1 < i))]
        exact ih (m / 2) (by omega) hk

private theorem checkValTreeBetaOn_congr {vals₁ vals₂ : ℕ → NestedNodeVal} :
    ∀ {s : Stmt} {i : ℕ},
      (∀ k, inHeapSubtree i k = true → vals₁ k = vals₂ k) →
      checkValTreeBetaOn vals₁ s i = checkValTreeBetaOn vals₂ s i
  | .assign v e, i, h => by
    simp only [checkValTreeBetaOn, h i (inHeapSubtree_self i)]
  | .seq s₁ s₂, i, h => by
    have hi : vals₁ i = vals₂ i := h i (inHeapSubtree_self i)
    have h1 := h (2 * i + 1) (inHeapSubtree_left (inHeapSubtree_self _))
    have h2 := h (2 * i + 2) (inHeapSubtree_right (inHeapSubtree_self _))
    have ih1 := checkValTreeBetaOn_congr (s := s₁) (i := 2 * i + 1)
      fun k hk ↦ h k (inHeapSubtree_left hk)
    have ih2 := checkValTreeBetaOn_congr (s := s₂) (i := 2 * i + 2)
      fun k hk ↦ h k (inHeapSubtree_right hk)
    simp only [checkValTreeBetaOn, hi, h1, h2, ih1, ih2]
  | .ifThen b s, i, h => by
    have hi := h i (inHeapSubtree_self i)
    have h2 := h (2 * i + 2) (inHeapSubtree_right (inHeapSubtree_self _))
    have ih := checkValTreeBetaOn_congr (s := s) (i := 2 * i + 2)
      fun k hk ↦ h k (inHeapSubtree_right hk)
    simp only [checkValTreeBetaOn, hi, h2, ih]
  | .whileDo b s, i, h => by
    have hi := h i (inHeapSubtree_self i)
    have h2 := h (2 * i + 2) (inHeapSubtree_right (inHeapSubtree_self _))
    have ih := checkValTreeBetaOn_congr (s := s) (i := 2 * i + 2)
      fun k hk ↦ h k (inHeapSubtree_right hk)
    simp only [checkValTreeBetaOn, hi, h2, ih]

private theorem checkValTreeBetaOn_congr_lt {vals₁ vals₂ : ℕ → NestedNodeVal} :
    ∀ {s : Stmt} {i : ℕ},
      (∀ k < (i + 2) * 2 ^ s.height, vals₁ k = vals₂ k) →
      checkValTreeBetaOn vals₁ s i = checkValTreeBetaOn vals₂ s i
  | .assign v e, i, h => by
    have hi : i < (i + 2) * 2 ^ (Stmt.assign v e).height :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    simp only [checkValTreeBetaOn, h i hi]
  | .seq s₁ s₂, i, h => by
    have h1pow : 2 ^ (s₁.height + 1) ≤ 2 ^ (Stmt.seq s₁ s₂).height := by
      rw [stmt_height_seq]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2pow : 2 ^ (s₂.height + 1) ≤ 2 ^ (Stmt.seq s₁ s₂).height := by
      rw [stmt_height_seq]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlt1 : (2 * i + 1 + 2) * 2 ^ s₁.height ≤ (i + 2) * 2 ^ (Stmt.seq s₁ s₂).height := by
      calc (2 * i + 1 + 2) * 2 ^ s₁.height
        _ ≤ (2 * (i + 2)) * 2 ^ s₁.height := Nat.mul_le_mul_right _ (by omega)
        _ = (i + 2) * (2 ^ s₁.height * 2) := by
          rw [Nat.mul_comm 2 (i + 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s₁.height)]
        _ = (i + 2) * 2 ^ (s₁.height + 1) := by rw [← Nat.pow_succ]
        _ ≤ (i + 2) * 2 ^ (Stmt.seq s₁ s₂).height := Nat.mul_le_mul_left _ h1pow
    have hlt2 : (2 * i + 2 + 2) * 2 ^ s₂.height ≤ (i + 2) * 2 ^ (Stmt.seq s₁ s₂).height := by
      calc (2 * i + 2 + 2) * 2 ^ s₂.height
        _ = (2 * (i + 2)) * 2 ^ s₂.height := by rw [show 2 * i + 2 + 2 = 2 * (i + 2) by omega]
        _ = (i + 2) * (2 ^ s₂.height * 2) := by
          rw [Nat.mul_comm 2 (i + 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s₂.height)]
        _ = (i + 2) * 2 ^ (s₂.height + 1) := by rw [← Nat.pow_succ]
        _ ≤ (i + 2) * 2 ^ (Stmt.seq s₁ s₂).height := Nat.mul_le_mul_left _ h2pow
    have hi : vals₁ i = vals₂ i :=
      h i (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    have h1 := h (2 * i + 1) (lt_of_lt_of_le (lt_of_lt_of_le (by omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) hlt1)
    have h2 := h (2 * i + 2) (lt_of_lt_of_le (lt_of_lt_of_le (by omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) hlt2)
    have ih1 := checkValTreeBetaOn_congr_lt (s := s₁) (i := 2 * i + 1)
      fun k hk ↦ h k (lt_of_lt_of_le hk hlt1)
    have ih2 := checkValTreeBetaOn_congr_lt (s := s₂) (i := 2 * i + 2)
      fun k hk ↦ h k (lt_of_lt_of_le hk hlt2)
    simp only [checkValTreeBetaOn, hi, h1, h2, ih1, ih2]
  | .ifThen b s, i, h => by
    have h2pow : 2 ^ (s.height + 1) ≤ 2 ^ (Stmt.ifThen b s).height := by
      rw [stmt_height_ifThen]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlt2 : (2 * i + 2 + 2) * 2 ^ s.height ≤ (i + 2) * 2 ^ (Stmt.ifThen b s).height := by
      calc (2 * i + 2 + 2) * 2 ^ s.height
        _ = (2 * (i + 2)) * 2 ^ s.height := by rw [show 2 * i + 2 + 2 = 2 * (i + 2) by omega]
        _ = (i + 2) * (2 ^ s.height * 2) := by
          rw [Nat.mul_comm 2 (i + 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s.height)]
        _ = (i + 2) * 2 ^ (s.height + 1) := by rw [← Nat.pow_succ]
        _ ≤ (i + 2) * 2 ^ (Stmt.ifThen b s).height := Nat.mul_le_mul_left _ h2pow
    have hi : vals₁ i = vals₂ i :=
      h i (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    have h2 := h (2 * i + 2) (lt_of_lt_of_le (lt_of_lt_of_le (by omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) hlt2)
    have ih := checkValTreeBetaOn_congr_lt (s := s) (i := 2 * i + 2)
      fun k hk ↦ h k (lt_of_lt_of_le hk hlt2)
    simp only [checkValTreeBetaOn, hi, h2, ih]
  | .whileDo b s, i, h => by
    have h2pow : 2 ^ (s.height + 1) ≤ 2 ^ (Stmt.whileDo b s).height := by
      rw [stmt_height_whileDo]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlt2 : (2 * i + 2 + 2) * 2 ^ s.height ≤ (i + 2) * 2 ^ (Stmt.whileDo b s).height := by
      calc (2 * i + 2 + 2) * 2 ^ s.height
        _ = (2 * (i + 2)) * 2 ^ s.height := by rw [show 2 * i + 2 + 2 = 2 * (i + 2) by omega]
        _ = (i + 2) * (2 ^ s.height * 2) := by
          rw [Nat.mul_comm 2 (i + 2), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s.height)]
        _ = (i + 2) * 2 ^ (s.height + 1) := by rw [← Nat.pow_succ]
        _ ≤ (i + 2) * 2 ^ (Stmt.whileDo b s).height := Nat.mul_le_mul_left _ h2pow
    have hi : vals₁ i = vals₂ i :=
      h i (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    have h2 := h (2 * i + 2) (lt_of_lt_of_le (lt_of_lt_of_le (by omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) hlt2)
    have ih := checkValTreeBetaOn_congr_lt (s := s) (i := 2 * i + 2)
      fun k hk ↦ h k (lt_of_lt_of_le hk hlt2)
    simp only [checkValTreeBetaOn, hi, h2, ih]

private theorem exists_checkValTreeBetaOn_of_batch (s : Stmt) :
    ∀ (batch : List (State × State)),
      (∀ p ∈ batch, EvalStmt s p.1 p.2) →
      ∀ i : ℕ, ∃ vals : ℕ → NestedNodeVal,
        checkValTreeBetaOn vals s i = true ∧
        ∀ p ∈ batch, ∃ seq ∈ vals i, seq.head? = some p.1 ∧ seq.getLast? = some p.2 := by
  induction s with
  | assign v e =>
    intro batch hbatch i
    refine ⟨fun _ ↦ batch.map fun p ↦ [p.1, p.2], ?_, fun p hp ↦
      ⟨[p.1, p.2], List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl⟩⟩
    simp only [checkValTreeBetaOn, checkValTreeNode, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    intro seq hseq
    obtain ⟨⟨σ, π⟩, hmem, rfl⟩ := List.mem_map.1 hseq
    have hev : EvalStmt (.assign v e) σ π := hbatch (σ, π) hmem
    cases hev
    simp
  | seq s₁ s₂ ih1 ih2 =>
    intro batch hbatch i
    have hex : ∀ p : State × State, p ∈ batch → ∃ τ, EvalStmt s₁ p.1 τ ∧ EvalStmt s₂ τ p.2 := by
      rintro ⟨σ, π⟩ hp
      have hev : EvalStmt (.seq s₁ s₂) σ π := hbatch (σ, π) hp
      cases hev with | seq h1 h2 => exact ⟨_, h1, h2⟩
    let b1 := batch.attach.map fun ⟨p, hp⟩ ↦ (p.1, Classical.choose (hex p hp))
    let b2 := batch.attach.map fun ⟨p, hp⟩ ↦ (Classical.choose (hex p hp), p.2)
    have hb1 : ∀ q ∈ b1, EvalStmt s₁ q.1 q.2 := by
      intro q hq; obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hq
      exact (Classical.choose_spec (hex p hp)).1
    have hb2 : ∀ q ∈ b2, EvalStmt s₂ q.1 q.2 := by
      intro q hq; obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hq
      exact (Classical.choose_spec (hex p hp)).2
    obtain ⟨vals₁, hv1, hr1⟩ := ih1 b1 hb1 (2 * i + 1)
    obtain ⟨vals₂, hv2, hr2⟩ := ih2 b2 hb2 (2 * i + 2)
    let runs : NestedNodeVal := batch.map fun p ↦ [p.1, p.2]
    let vals : ℕ → NestedNodeVal := fun k ↦
      if k = i then runs else if inHeapSubtree (2 * i + 1) k then vals₁ k else vals₂ k
    have hvi : vals i = runs := by simp [vals]
    have hv_left : vals (2 * i + 1) = vals₁ (2 * i + 1) := by
      have hne : 2 * i + 1 ≠ i := by omega
      simp only [vals, hne, ↓reduceIte, inHeapSubtree_self]
    have hv_right : vals (2 * i + 2) = vals₂ (2 * i + 2) := by
      have hne1 : 2 * i + 2 ≠ i := by omega
      have hne : inHeapSubtree (2 * i + 1) (2 * i + 2) = false := by
        by_contra hc
        exact inHeapSubtree_disjoint i (2 * i + 2) ⟨Bool.eq_true_of_not_eq_false hc,
          inHeapSubtree_self _⟩
      simp only [vals, hne1, ↓reduceIte, hne, Bool.false_eq_true]
    have hcv1 : checkValTreeBetaOn vals s₁ (2 * i + 1) = true := by
      rw [checkValTreeBetaOn_congr (s := s₁) (i := 2 * i + 1) (vals₂ := vals₁)]
      · exact hv1
      · intro k hk
        have hne : k ≠ i := by have := inHeapSubtree_ge hk; omega
        simp only [vals, hne, ↓reduceIte, hk]
    have hcv2 : checkValTreeBetaOn vals s₂ (2 * i + 2) = true := by
      rw [checkValTreeBetaOn_congr (s := s₂) (i := 2 * i + 2) (vals₂ := vals₂)]
      · exact hv2
      · intro k hk
        have hne : k ≠ i := by have := inHeapSubtree_ge hk; omega
        have hnot : inHeapSubtree (2 * i + 1) k = false := by
          by_contra hc
          exact inHeapSubtree_disjoint i k ⟨Bool.eq_true_of_not_eq_false hc, hk⟩
        simp only [vals, hne, ↓reduceIte, hnot, Bool.false_eq_true]
    refine ⟨vals, ?_, fun p hp ↦ ?_⟩
    · simp only [checkValTreeBetaOn, hcv1, hcv2, Bool.and_true]
      simp only [checkValTreeNode, hvi, hv_left, hv_right, List.all_eq_true, Bool.and_eq_true,
        List.any_eq_true, decide_eq_true_eq]
      intro seq hseq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hseq
      refine ⟨rfl, ?_⟩
      obtain ⟨seq₁, hseq₁, hh1, hl1⟩ := hr1 (p.1, Classical.choose (hex p hp))
        (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩)
      obtain ⟨seq₂, hseq₂, hh2, hl2⟩ := hr2 (Classical.choose (hex p hp), p.2)
        (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩)
      exact ⟨seq₁, hseq₁, seq₂, hseq₂, by simpa using hh1, by simp [hl1, hh2],
        by simp [hl1], by simpa using hl2⟩
    · rw [hvi]
      exact ⟨[p.1, p.2], List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl⟩
  | ifThen b s ih =>
    intro batch hbatch i
    let trueBatch := batch.filter fun p ↦ evalBExp p.1 b
    have htb : ∀ p ∈ trueBatch, EvalStmt s p.1 p.2 := by
      rintro ⟨σ, π⟩ hp
      obtain ⟨hp', hb⟩ := List.mem_filter.1 hp
      have hev : EvalStmt (.ifThen b s) σ π := hbatch (σ, π) hp'
      cases hev with
      | ifTrue _ hs => exact hs
      | ifFalse hbf => simp [hbf] at hb
    obtain ⟨cVals, hcv, hcspec⟩ := ih trueBatch htb (2 * i + 2)
    let runs : NestedNodeVal := batch.map fun p ↦ [p.1, p.2]
    let vals : ℕ → NestedNodeVal := fun k ↦ if k = i then runs else cVals k
    have hvi : vals i = runs := by simp [vals]
    have hv2 : vals (2 * i + 2) = cVals (2 * i + 2) := by
      have hne : 2 * i + 2 ≠ i := by omega
      simp only [vals, hne, ↓reduceIte]
    have hcv' : checkValTreeBetaOn vals s (2 * i + 2) = true := by
      rw [checkValTreeBetaOn_congr (s := s) (i := 2 * i + 2) (vals₂ := cVals)]
      · exact hcv
      · intro k hk
        have hne : k ≠ i := by have := inHeapSubtree_ge hk; omega
        simp only [vals, hne, ↓reduceIte]
    refine ⟨vals, ?_, fun p hp ↦ ?_⟩
    · simp only [checkValTreeBetaOn, hcv', Bool.and_true]
      simp only [checkValTreeNode, hvi, hv2, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      intro seq hseq
      obtain ⟨⟨σ, π⟩, hmem, rfl⟩ := List.mem_map.1 hseq
      refine ⟨rfl, ?_⟩
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      cases hb : evalBExp σ b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        have hev : EvalStmt (.ifThen b s) σ π := hbatch (σ, π) hmem
        cases hev with
        | ifFalse _ => rfl
        | ifTrue hbt _ => simp [hbt] at hb
      | true =>
        simp only [↓reduceIte, List.any_eq_true, decide_eq_true_eq]
        exact hcspec (σ, π) (List.mem_filter.2 ⟨hmem, hb⟩)
    · rw [hvi]
      exact ⟨[p.1, p.2], List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl⟩
  | whileDo b s ih =>
    intro batch hbatch i
    have hexSeq : ∀ p : State × State, p ∈ batch →
        ∃ seq : List State,
          seq.length ≥ 1 ∧ seq.head? = some p.1 ∧ seq.getLast? = some p.2 ∧
          evalBExp p.2 b = false ∧
          ∀ (j : ℕ) (hj : j + 1 < seq.length),
            evalBExp (seq[j]'(by omega)) b = true ∧
            EvalStmt s (seq[j]'(by omega)) (seq[j + 1]'hj) := by
      intro p hp
      obtain ⟨k, states, h0, hk, hstep, hfalse⟩ :=
        evalStmt_while_iff_exists_seq.1 (hbatch p hp)
      let seq := List.ofFn states
      refine ⟨seq, by simp [seq], ?_, ?_, hfalse, ?_⟩
      · have hlen : 0 < seq.length := by simp [seq]
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
        have : seq[0] = states 0 := List.getElem_ofFn ..
        rw [this, h0]
      · have hlen : k < seq.length := by simp [seq]
        rw [List.getLast?_eq_getElem?, show seq.length - 1 = k by simp [seq],
          List.getElem?_eq_getElem hlen]
        have : seq[k] = states ⟨k, Nat.lt_succ_self k⟩ := List.getElem_ofFn ..
        rw [this, hk]
      · intro j hj
        have hjk : j < k := by simp [seq] at hj; omega
        have h1 : seq[j] = states ⟨j, by omega⟩ := List.getElem_ofFn ..
        have h2 : seq[j + 1] = states ⟨j + 1, by omega⟩ := List.getElem_ofFn ..
        rw [h1, h2]
        exact hstep ⟨j, hjk⟩
    let runs : NestedNodeVal := batch.attach.map fun x ↦ Classical.choose (hexSeq x.1 x.2)
    let pairsOf : List State → List (State × State) := fun seq ↦
      (List.range (seq.length - 1)).attach.map fun (x : {j // j ∈ List.range (seq.length - 1)}) ↦
        have hj' : x.1 + 1 < seq.length := by
          have := List.mem_range.1 x.2; omega
        (seq[x.1]'(by omega), seq[x.1 + 1]'hj')
    let childBatch : List (State × State) := runs.flatMap pairsOf
    have hcb : ∀ q ∈ childBatch, EvalStmt s q.1 q.2 := by
      intro q hq
      obtain ⟨seq, hseq, hqp⟩ := List.mem_flatMap.1 hq
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hseq
      obtain ⟨⟨j, hj⟩, -, rfl⟩ := List.mem_map.1 hqp
      dsimp only at hj ⊢
      have hj' : j + 1 < (Classical.choose (hexSeq p hp)).length := by
        have := List.mem_range.1 hj; omega
      exact ((Classical.choose_spec (hexSeq p hp)).2.2.2.2 j hj').2
    obtain ⟨cVals, hcv, hcspec⟩ := ih childBatch hcb (2 * i + 2)
    let vals : ℕ → NestedNodeVal := fun k ↦ if k = i then runs else cVals k
    have hvi : vals i = runs := by simp [vals]
    have hv2 : vals (2 * i + 2) = cVals (2 * i + 2) := by
      have hne : 2 * i + 2 ≠ i := by omega
      simp only [vals, hne, ↓reduceIte]
    have hcv' : checkValTreeBetaOn vals s (2 * i + 2) = true := by
      rw [checkValTreeBetaOn_congr (s := s) (i := 2 * i + 2) (vals₂ := cVals)]
      · exact hcv
      · intro k hk
        have hne : k ≠ i := by have := inHeapSubtree_ge hk; omega
        simp only [vals, hne, ↓reduceIte]
    refine ⟨vals, ?_, fun p hp ↦ ?_⟩
    · simp only [checkValTreeBetaOn, hcv', Bool.and_true]
      simp only [checkValTreeNode, hvi, hv2, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      intro seq hseq
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 hseq
      dsimp only
      set s₀ := Classical.choose (hexSeq p hp)
      have hspec := Classical.choose_spec (hexSeq p hp)
      refine ⟨⟨hspec.1, ?_⟩, ?_⟩
      · rw [show s₀.getLast? = some p.2 from hspec.2.2.1]
        simp [hspec.2.2.2.1]
      · intro j hj
        have hj' : j + 1 < s₀.length := by have := List.mem_range.1 hj; omega
        simp only [List.any_eq_true, decide_eq_true_eq]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj']
        simp only [Option.getD_some]
        refine ⟨(hspec.2.2.2.2 j hj').1, ?_⟩
        have hmem_p : (s₀[j]'(by omega), s₀[j + 1]'hj') ∈ childBatch := by
          refine List.mem_flatMap.2 ⟨s₀,
            List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, ?_⟩
          refine List.mem_map.2 ⟨⟨j, List.mem_range.2 (by omega)⟩, List.mem_attach _ _, rfl⟩
        exact hcspec _ hmem_p
    · rw [hvi]
      have hspec := Classical.choose_spec (hexSeq p hp)
      exact ⟨Classical.choose (hexSeq p hp),
        List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, hspec.2.1, hspec.2.2.1⟩

/-- Equivalence between `EvalStmt` and existence of Gödel-$\beta$-encoded 2-nested sequence
value-tree witnesses `(av, bv)` (`Eq:sem-def`, `4-3loops.tex:138-155`). -/
theorem evalStmt_iff_exists_checkSemBeta (s : Stmt) (σ π : State) :
    EvalStmt s σ π ↔ ∃ av bv : ℕ, checkSemBeta s σ π av bv = true := by
  constructor
  · intro hev
    obtain ⟨vals, hv, hroot⟩ :=
      exists_checkValTreeBetaOn_of_batch s [(σ, π)] (by simpa using hev) 0
    let seqEncs : List ℕ := (List.range (2 ^ (s.height + 1))).map fun k ↦ encode (vals k)
    obtain ⟨av, bv, hbeta⟩ := godel_beta_lemma seqEncs
    have hdec : ∀ k < (0 + 2) * 2 ^ s.height,
        decodeNestedNodeVal (godelBeta av bv k) = vals k := by
      intro k hk
      have hk' : k < seqEncs.length := by
        simpa [seqEncs, Nat.pow_succ, Nat.mul_comm] using hk
      have hbk := hbeta k hk'
      simp only [seqEncs, List.getElem_map, List.getElem_range] at hbk
      simp [hbk, decodeNestedNodeVal_encode]
    have htree : checkValTreeBeta av bv s 0 = true := by
      rw [checkValTreeBeta, checkValTreeBetaOn_congr_lt hdec]
      exact hv
    have hroot0 : decodeNestedNodeVal (godelBeta av bv 0) = vals 0 :=
      hdec 0 (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    obtain ⟨seq, hseq, hh, hl⟩ := hroot (σ, π) (by simp)
    refine ⟨av, bv, ?_⟩
    simp only [checkSemBeta, htree, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
    exact ⟨seq, hroot0.symm ▸ hseq, hh, hl⟩
  · rintro ⟨av, bv, hchk⟩
    obtain ⟨hvt, seq, hseq, hh, hl⟩ := validValTree_of_checkSemBeta hchk
    exact evalStmt_of_validValTree hvt seq hseq σ π hh hl

/-- Combined complete-binary-form Gödel-$\beta$ semantic verifier (`Eq:sem-def`,
`4-2semantics.tex:186-237`, `4-3loops.tex:138-162`): decodes the height-`h` complete binary
syntax tree from `(ap, bp)` via `decodeBinTermBeta`, strips dummy nodes to a statement `f`,
and verifies the Gödel-$\beta$-encoded 2-nested sequence value tree `(av, bv)` via
`checkSemBeta`. -/
def checkBinSemBeta (h ap bp : ℕ) (σ π : State) (av bv : ℕ) : Bool :=
  match (decodeBinTermBeta h ap bp).bind stripStmt with
  | some f => checkSemBeta f σ π av bv
  | none => false

/-- Characterization of `checkBinSemBeta h ap bp σ π av bv = true`. -/
theorem checkBinSemBeta_eq_true_iff {h ap bp : ℕ} {σ π : State} {av bv : ℕ} :
    checkBinSemBeta h ap bp σ π av bv = true ↔
      ∃ f : Stmt, (decodeBinTermBeta h ap bp).bind stripStmt = some f ∧
        checkSemBeta f σ π av bv = true := by
  unfold checkBinSemBeta
  cases (decodeBinTermBeta h ap bp).bind stripStmt with
  | none => simp
  | some f => simp

end Papers.arxiv_2405_16997
