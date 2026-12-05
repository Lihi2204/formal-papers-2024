module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Broadcast CONGEST Model and Composable Primitives

Broadcast CONGEST protocols on `Cslib.Distributed.LocalGraph.BroadcastProtocol` with explicit
`O(log n)`-bit `BitVec` message alphabets, sequential composition preserving the message alphabet,
2-round degree exchange, and deterministic multi-phase list streaming.

## Main definitions

* `Papers.arxiv_2412_11195.Decision`, `DecidesHFree`: binary decision outputs and distributed
  `H`-freeness decision specification.
* `Papers.arxiv_2412_11195.CongestMsg`, `congestBitWidth`, `CongestMsg.encode`,
  `CongestMsg.decode`: fixed-format message alphabet and exact `O(log n)`-bit `BitVec` encoding.
* `Papers.arxiv_2412_11195.mapMsg`, `idProtocol`, `seqSameMsg`: message-preserving protocol
  combinators on `Cslib.Distributed.LocalGraph.BroadcastProtocol`.
* `Papers.arxiv_2412_11195.degreeExchangeProtocol`: 2-round protocol recovering each vertex's
  degree and neighbor `(id, degree)` table from unique vertex IDs.
* `Papers.arxiv_2412_11195.singleStreamPhase`, `phasedStreamProtocol`, `evalPhases`: reusable
  multi-phase list-streaming combinator over `CongestMsg`.

## Main results

* `Papers.arxiv_2412_11195.CongestMsg.decode_encode`, `congestBitWidth_poly_le`: exact
  round-trip decoding and `(2c + 2) * (Nat.log 2 n + 1)` bit-width bound for ID range `n ^ c`.
* `Papers.arxiv_2412_11195.degreeExchangeProtocol_run`: exact execution of 2-round degree
  exchange.
* `Papers.arxiv_2412_11195.phasedStreamProtocol_run`: exact execution of multi-phase streaming
  protocols.
-/

public section

namespace Papers.arxiv_2412_11195

open Cslib.Distributed.LocalGraph
open SimpleGraph

/-! ### Decision outputs and `H`-freeness specification -/

/-- Binary decision output of a distributed subgraph-detection protocol. -/
inductive Decision : Type
  | accept
  | reject
  deriving DecidableEq, Repr

/-- A distributed decision output `out : V → Decision` decides `H`-freeness on `G` if `G` is
`H`-free if and only if every vertex outputs `Decision.accept`. -/
def DecidesHFree {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (out : V → Decision) : Prop :=
  H.Free G ↔ ∀ v : V, out v = Decision.accept

theorem decidesHFree_iff_contained {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (out : V → Decision) :
    DecidesHFree H G out ↔ (H ⊑ G ↔ ∃ v : V, out v = Decision.reject) := by
  unfold DecidesHFree SimpleGraph.Free
  have hne : (¬ ∀ v : V, out v = Decision.accept) ↔ ∃ v : V, out v = Decision.reject := by
    push Not
    refine exists_congr fun v => ?_
    cases out v <;> simp
  constructor
  · intro h
    rw [← hne]
    exact not_not.symm.trans h.not
  · intro h
    rw [← not_iff_not, not_not, hne]
    exact h

/-! ### Message-preserving combinators on `BroadcastProtocol` -/

/-- Retype the message alphabet of a `BroadcastProtocol` via an encoder/decoder pair. -/
@[expose] def mapMsg {I S M M' O : Type*} (P : BroadcastProtocol I S M O)
    (enc : M → M') (dec : M' → Option M) : BroadcastProtocol I S M' O where
  init := P.init
  send r s := enc (P.send r s)
  recv r s ms := P.recv r s (ms.filterMap dec)
  output := P.output

theorem mapMsg_state {V I S M M' O : Type*} (P : BroadcastProtocol I S M O)
    (enc : M → M') (dec : M' → Option M) (hdec : ∀ m, dec (enc m) = some m)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) :
    (mapMsg P enc dec).state G x r = P.state G x r := by
  funext u
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change P.recv r ((mapMsg P enc dec).state G x r u)
      ((((G.neighborFinset u).val.map fun w =>
        enc (P.send r ((mapMsg P enc dec).state G x r w))).filterMap dec)) = _
    rw [ih u, Multiset.filterMap_map]
    have hcomp : (dec ∘ fun w => enc (P.send r ((mapMsg P enc dec).state G x r w))) =
        some ∘ fun w => P.send r (P.state G x r w) := by
      funext w
      simp [Function.comp, hdec, ih w]
    rw [hcomp, Multiset.filterMap_eq_map]

theorem mapMsg_run {V I S M M' O : Type*} (P : BroadcastProtocol I S M O)
    (enc : M → M') (dec : M' → Option M) (hdec : ∀ m, dec (enc m) = some m)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (u : V) :
    (mapMsg P enc dec).run G x r u = P.run G x r u := by
  rw [BroadcastProtocol.run, mapMsg_state P enc dec hdec G x r]
  rfl

/-- Zero-round identity broadcast protocol passing its input unchanged to its output. -/
@[expose] def idProtocol (S M : Type*) (defaultMsg : M) : BroadcastProtocol S S M S where
  init s := s
  send _ _ := defaultMsg
  recv _ s _ := s
  output s := s

theorem idProtocol_run {V S M : Type*} (defaultMsg : M) (G : SimpleGraph V) [G.LocallyFinite]
    (x : V → S) (u : V) :
    (idProtocol S M defaultMsg).run G x 0 u = x u :=
  rfl

/-- Sequential composition of broadcast protocols sharing a single fixed message alphabet `M`. -/
@[expose] def seqSameMsg {I S₁ O₁ S₂ O₂ M : Type*}
    (A : BroadcastProtocol I S₁ M O₁) (t : ℕ)
    (B : BroadcastProtocol O₁ S₂ M O₂) :
    BroadcastProtocol I (S₁ × S₂) M O₂ where
  init x :=
    let s₁ := A.init x
    (s₁, B.init (A.output s₁))
  send r p :=
    if r < t then A.send r p.1 else B.send (r - t) p.2
  recv r p ms :=
    if r < t then
      let s₁' := A.recv r p.1 ms
      (s₁', B.init (A.output s₁'))
    else
      (p.1, B.recv (r - t) p.2 ms)
  output p := B.output p.2

private theorem seqSameMsg_state_le {V I S₁ O₁ S₂ O₂ M : Type*}
    (A : BroadcastProtocol I S₁ M O₁) {t : ℕ}
    (B : BroadcastProtocol O₁ S₂ M O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    {s : ℕ} (hs : s ≤ t) (u : V) :
    (seqSameMsg A t B).state G x s u =
      (A.state G x s u, B.init (A.output (A.state G x s u))) := by
  induction s generalizing u with
  | zero => rfl
  | succ s ih =>
    have hlt : s < t := by omega
    have hmap :
        ((G.neighborFinset u).val.map fun w =>
          (seqSameMsg A t B).send s ((seqSameMsg A t B).state G x s w)) =
        (G.neighborFinset u).val.map fun w => A.send s (A.state G x s w) := by
      refine Multiset.map_congr rfl fun w _ => ?_
      rw [ih (by omega) w]
      simp only [seqSameMsg, hlt, ↓reduceIte]
    rw [BroadcastProtocol.state_succ, ih (by omega) u]
    change (if s < t then
        let s₁' := A.recv s (A.state G x s u)
          ((G.neighborFinset u).val.map fun w =>
            (seqSameMsg A t B).send s ((seqSameMsg A t B).state G x s w))
        (s₁', B.init (A.output s₁'))
      else _) = _
    simp only [hlt, ↓reduceIte, hmap, ← BroadcastProtocol.state_succ]

/-- Running `seqSameMsg A t B` for `t + r` rounds equals running `B` for `r` rounds on the
round-`t` outputs of `A`. -/
theorem seqSameMsg_run {V I S₁ O₁ S₂ O₂ M : Type*}
    (A : BroadcastProtocol I S₁ M O₁) (t : ℕ)
    (B : BroadcastProtocol O₁ S₂ M O₂) (G : SimpleGraph V) [G.LocallyFinite] (x : V → I)
    (r : ℕ) (u : V) :
    (seqSameMsg A t B).run G x (t + r) u = B.run G (A.run G x t) r u := by
  suffices h : ∀ v, (seqSameMsg A t B).state G x (t + r) v =
      (A.state G x t v, B.state G (A.run G x t) r v) from
    congrArg (B.output ∘ Prod.snd) (h u)
  induction r with
  | zero =>
    intro v
    rw [Nat.add_zero, seqSameMsg_state_le A B G x le_rfl v]
    rfl
  | succ r ih =>
    intro v
    have hlt : ¬ t + r < t := by omega
    have hmap :
        ((G.neighborFinset v).val.map fun w =>
          (seqSameMsg A t B).send (t + r) ((seqSameMsg A t B).state G x (t + r) w)) =
        (G.neighborFinset v).val.map fun w => B.send r (B.state G (A.run G x t) r w) := by
      refine Multiset.map_congr rfl fun w _ => ?_
      rw [ih w]
      simp only [seqSameMsg, hlt, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ, ih v]
    change (if t + r < t then _ else
      (A.state G x t v, B.recv (t + r - t) (B.state G (A.run G x t) r v)
        ((G.neighborFinset v).val.map fun w =>
          (seqSameMsg A t B).send (t + r) ((seqSameMsg A t B).state G x (t + r) w)))) = _
    simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left, hmap, ← BroadcastProtocol.state_succ]

/-! ### `O(log n)`-bit Broadcast CONGEST message alphabet -/

/-- Fixed-format message alphabet for Broadcast CONGEST protocols with vertex IDs in `Fin B` and
vertex count `n`: empty message, sender ID, `(sender ID, degree)`, or `(sender ID, payload ID)`. -/
inductive CongestMsg (B n : ℕ) : Type
  | empty
  | idMsg (sender : Fin B)
  | degMsg (sender : Fin B) (deg : Fin (n + 1))
  | pairMsg (sender : Fin B) (payload : Fin B)
  deriving DecidableEq

/-- Bit width of one field (`Fin B` or `Fin (n + 1)`) in `CongestMsg B n`. -/
def fieldBits (B n : ℕ) : ℕ :=
  Nat.clog 2 (max B (n + 1))

/-- Bit width of `CongestMsg B n` encoded as a `BitVec`: 2 tag bits plus two `fieldBits` fields. -/
def congestBitWidth (B n : ℕ) : ℕ :=
  2 + 2 * fieldBits B n

private def encodeTriple (w tag x y : ℕ) : ℕ :=
  tag + 4 * (x + 2 ^ w * y)

/-- Encode a `CongestMsg B n` as a `BitVec (congestBitWidth B n)`. -/
def CongestMsg.encode {B n : ℕ} (m : CongestMsg B n) : BitVec (congestBitWidth B n) :=
  let w := fieldBits B n
  let code :=
    match m with
    | .empty => encodeTriple w 0 0 0
    | .idMsg s => encodeTriple w 1 s.val 0
    | .degMsg s d => encodeTriple w 2 s.val d.val
    | .pairMsg s p => encodeTriple w 3 s.val p.val
  BitVec.ofNat (congestBitWidth B n) code

private def decodeNat (B n k : ℕ) : Option (CongestMsg B n) :=
  let w := fieldBits B n
  let tag := k % 4
  let rest := k / 4
  let x := rest % 2 ^ w
  let y := rest / 2 ^ w
  match tag with
  | 0 => some .empty
  | 1 => if hx : x < B then some (.idMsg ⟨x, hx⟩) else none
  | 2 => if h : x < B ∧ y < n + 1 then some (.degMsg ⟨x, h.1⟩ ⟨y, h.2⟩) else none
  | 3 => if h : x < B ∧ y < B then some (.pairMsg ⟨x, h.1⟩ ⟨y, h.2⟩) else none
  | _ => none

/-- Decode a `BitVec (congestBitWidth B n)` back into `Option (CongestMsg B n)`. -/
def CongestMsg.decode {B n : ℕ} (bv : BitVec (congestBitWidth B n)) : Option (CongestMsg B n) :=
  decodeNat B n bv.toNat

private theorem encodeTriple_lt {w tag x y : ℕ} (ht : tag < 4) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    encodeTriple w tag x y < 2 ^ (2 + 2 * w) := by
  unfold encodeTriple
  have h1 : x + 2 ^ w * y < 2 ^ w * 2 ^ w := by
    have hmul : 2 ^ w * y + 2 ^ w ≤ 2 ^ w * 2 ^ w := by
      calc 2 ^ w * y + 2 ^ w = 2 ^ w * (y + 1) := by ring
        _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ (by omega)
    omega
  have hpow : 2 ^ (2 + 2 * w) = 4 * (2 ^ w * 2 ^ w) := by
    rw [pow_add, show 2 * w = w + w by omega, pow_add]
    norm_num
  omega

private theorem encodeTriple_recover {w tag x y : ℕ} (ht : tag < 4) (hx : x < 2 ^ w) :
    let code := encodeTriple w tag x y
    code % 4 = tag ∧ (code / 4) % 2 ^ w = x ∧ (code / 4) / 2 ^ w = y := by
  dsimp only [encodeTriple]
  have hmod4 : (tag + 4 * (x + 2 ^ w * y)) % 4 = tag := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hdiv4 : (tag + 4 * (x + 2 ^ w * y)) / 4 = x + 2 ^ w * y := by
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < 4), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  refine ⟨hmod4, ?_, ?_⟩
  · rw [hdiv4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [hdiv4, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]

theorem CongestMsg.decode_encode {B n : ℕ} (m : CongestMsg B n) :
    CongestMsg.decode (CongestMsg.encode m) = some m := by
  have hpow : max B (n + 1) ≤ 2 ^ fieldBits B n :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp le_rfl
  have hB : B ≤ 2 ^ fieldBits B n := (le_max_left B (n + 1)).trans hpow
  have hn : n + 1 ≤ 2 ^ fieldBits B n := (le_max_right B (n + 1)).trans hpow
  have hpos : 0 < 2 ^ fieldBits B n := Nat.two_pow_pos _
  cases m with
  | empty =>
    have hlt := encodeTriple_lt (w := fieldBits B n) (tag := 0) (by omega) hpos hpos
    have ⟨h1, _, _⟩ := encodeTriple_recover (w := fieldBits B n) (tag := 0) (x := 0) (y := 0)
      (by omega) hpos
    rw [CongestMsg.decode, CongestMsg.encode]
    change decodeNat B n (BitVec.ofNat (2 + 2 * fieldBits B n) _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    dsimp only [decodeNat]
    rw [h1]
    rfl
  | idMsg s =>
    have hs : s.val < 2 ^ fieldBits B n := lt_of_lt_of_le s.isLt hB
    have hlt := encodeTriple_lt (w := fieldBits B n) (tag := 1) (by omega) hs hpos
    have ⟨h1, h2, _⟩ := encodeTriple_recover (w := fieldBits B n) (tag := 1) (x := s.val) (y := 0)
      (by omega) hs
    rw [CongestMsg.decode, CongestMsg.encode]
    change decodeNat B n (BitVec.ofNat (2 + 2 * fieldBits B n) _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    dsimp only [decodeNat]
    rw [h1]
    simp [h2, s.isLt]
  | degMsg s d =>
    have hs : s.val < 2 ^ fieldBits B n := lt_of_lt_of_le s.isLt hB
    have hd : d.val < 2 ^ fieldBits B n := lt_of_lt_of_le d.isLt hn
    have hlt := encodeTriple_lt (w := fieldBits B n) (tag := 2) (by omega) hs hd
    have ⟨h1, h2, h3⟩ := encodeTriple_recover (w := fieldBits B n) (tag := 2)
      (x := s.val) (y := d.val) (by omega) hs
    rw [CongestMsg.decode, CongestMsg.encode]
    change decodeNat B n (BitVec.ofNat (2 + 2 * fieldBits B n) _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    dsimp only [decodeNat]
    rw [h1]
    simp [h2, h3, s.isLt, d.isLt]
  | pairMsg s p =>
    have hs : s.val < 2 ^ fieldBits B n := lt_of_lt_of_le s.isLt hB
    have hp : p.val < 2 ^ fieldBits B n := lt_of_lt_of_le p.isLt hB
    have hlt := encodeTriple_lt (w := fieldBits B n) (tag := 3) (by omega) hs hp
    have ⟨h1, h2, h3⟩ := encodeTriple_recover (w := fieldBits B n) (tag := 3)
      (x := s.val) (y := p.val) (by omega) hs
    rw [CongestMsg.decode, CongestMsg.encode]
    change decodeNat B n (BitVec.ofNat (2 + 2 * fieldBits B n) _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    dsimp only [decodeNat]
    rw [h1]
    simp [h2, h3, s.isLt, p.isLt]

/-- For polynomial ID range `B = n ^ c` (`c ≥ 1`, `n ≥ 1`), every `CongestMsg (n ^ c) n` fits in
`(2 * c + 2) * (Nat.log 2 n + 1)` bits (`O(log n)` bits). -/
theorem congestBitWidth_poly_le {c n : ℕ} (hc : 1 ≤ c) :
    congestBitWidth (n ^ c) n ≤ (2 * c + 2) * (Nat.log 2 n + 1) := by
  have hlog : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hmax : max (n ^ c) (n + 1) ≤ (n + 1) ^ c := by
    apply max_le
    · exact Nat.pow_le_pow_left (Nat.le_succ n) c
    · calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ c := Nat.pow_le_pow_right (by omega) hc
  have hpow : max (n ^ c) (n + 1) ≤ 2 ^ (c * (Nat.log 2 n + 1)) := by
    calc max (n ^ c) (n + 1)
        ≤ (n + 1) ^ c := hmax
      _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ c := Nat.pow_le_pow_left hlog c
      _ = 2 ^ ((Nat.log 2 n + 1) * c) := (pow_mul _ _ _).symm
      _ = 2 ^ (c * (Nat.log 2 n + 1)) := by rw [Nat.mul_comm]
  have hfb : fieldBits (n ^ c) n ≤ c * (Nat.log 2 n + 1) :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hpow
  unfold congestBitWidth
  have h1 : 1 ≤ Nat.log 2 n + 1 := by omega
  nlinarith

/-! ### 2-round degree exchange primitive -/

/-- Local neighborhood degree information gathered by `degreeExchangeProtocol` in 2 rounds. -/
@[ext] structure DegreeInfo (B : ℕ) where
  /-- Node's own unique identifier. -/
  myId : Fin B
  /-- Node's own degree in `G`. -/
  myDeg : ℕ
  /-- Set of neighbor identifiers in `G`. -/
  nbrIds : Finset (Fin B)
  /-- Set of `(neighbor ID, neighbor degree)` pairs in `G`. -/
  nbrInfo : Finset (Fin B × ℕ)
  deriving DecidableEq

/-- Two-round Broadcast CONGEST protocol in which every node broadcasts its own ID in round 0
(learning its neighbor IDs and its own degree) and broadcasts `(id, degree)` in round 1 (learning
all neighbor degrees). -/
def degreeExchangeProtocol (B n : ℕ) :
    BroadcastProtocol (Fin B) (DegreeInfo B) (CongestMsg B n) (DegreeInfo B) where
  init id := { myId := id, myDeg := 0, nbrIds := ∅, nbrInfo := ∅ }
  send r st :=
    if r = 0 then
      CongestMsg.idMsg st.myId
    else if r = 1 then
      if h : st.myDeg < n + 1 then
        CongestMsg.degMsg st.myId ⟨st.myDeg, h⟩
      else
        CongestMsg.empty
    else
      CongestMsg.empty
  recv r st ms :=
    if r = 0 then
      let ids := ms.toFinset.biUnion fun m =>
        match m with
        | .idMsg s => {s}
        | _ => ∅
      { st with nbrIds := ids, myDeg := ids.card }
    else if r = 1 then
      let info := ms.toFinset.biUnion fun m =>
        match m with
        | .degMsg s d => {(s, d.val)}
        | _ => ∅
      { st with nbrInfo := info }
    else
      st
  output st := st

theorem degreeExchangeProtocol_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B n : ℕ} (hn : Fintype.card V = n)
    (id : V → Fin B) (hid : Function.Injective id) (u : V) :
    (degreeExchangeProtocol B n).run G id 2 u =
      { myId := id u
        myDeg := G.degree u
        nbrIds := (G.neighborFinset u).image id
        nbrInfo := (G.neighborFinset u).image fun w => (id w, G.degree w) } := by
  have hst1 : ∀ v : V, (degreeExchangeProtocol B n).state G id 1 v =
      { myId := id v
        myDeg := G.degree v
        nbrIds := (G.neighborFinset v).image id
        nbrInfo := ∅ } := by
    intro v
    rw [BroadcastProtocol.state_succ]
    have hids : (((G.neighborFinset v).val.map fun w =>
        (degreeExchangeProtocol B n).send 0
          ((degreeExchangeProtocol B n).state G id 0 w)).toFinset.biUnion
        fun m => match m with | .idMsg s => {s} | _ => ∅) = (G.neighborFinset v).image id := by
      ext s
      simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_map,
        Finset.mem_val, Finset.mem_image, BroadcastProtocol.state_zero,
        degreeExchangeProtocol, ↓reduceIte]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hs⟩
        rw [Finset.mem_singleton] at hs
        exact ⟨w, hw, hs.symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨CongestMsg.idMsg (id w), ⟨w, hw, rfl⟩, Finset.mem_singleton_self _⟩
    change ({ myId := id v, myDeg := _, nbrIds := _, nbrInfo := ∅ } : DegreeInfo B) = _
    rw [hids, Finset.card_image_of_injective _ hid, SimpleGraph.card_neighborFinset_eq_degree]
  rw [BroadcastProtocol.run, BroadcastProtocol.state_succ]
  change (degreeExchangeProtocol B n).recv 1 ((degreeExchangeProtocol B n).state G id 1 u)
    ((G.neighborFinset u).val.map fun w =>
      (degreeExchangeProtocol B n).send 1 ((degreeExchangeProtocol B n).state G id 1 w)) = _
  have hinfo : (((G.neighborFinset u).val.map fun w =>
      (degreeExchangeProtocol B n).send 1
        ((degreeExchangeProtocol B n).state G id 1 w)).toFinset.biUnion
      fun m => match m with | .degMsg s d => {(s, d.val)} | _ => ∅) =
      (G.neighborFinset u).image fun w => (id w, G.degree w) := by
    ext p
    simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_map,
      Finset.mem_val, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, hp⟩
      rw [hst1 w] at hp
      have hdeg : G.degree w < n + 1 := by
        have := G.degree_lt_card_verts w
        omega
      simp only [degreeExchangeProtocol, one_ne_zero, ↓reduceIte, hdeg, ↓reduceDIte,
        Finset.mem_singleton] at hp
      exact ⟨w, hw, hp.symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hdeg : G.degree w < n + 1 := by
        have := G.degree_lt_card_verts w
        omega
      refine ⟨CongestMsg.degMsg (id w) ⟨G.degree w, hdeg⟩, ⟨w, hw, ?_⟩, Finset.mem_singleton_self _⟩
      rw [hst1 w]
      simp only [degreeExchangeProtocol, one_ne_zero, ↓reduceIte, hdeg, ↓reduceDIte]
  change { (degreeExchangeProtocol B n).state G id 1 u with
    nbrInfo := (((G.neighborFinset u).val.map fun w =>
      (degreeExchangeProtocol B n).send 1
        ((degreeExchangeProtocol B n).state G id 1 w)).toFinset.biUnion
      fun m => match m with | .degMsg s d => {(s, d.val)} | _ => ∅) } = _
  rw [hst1 u, hinfo]

/-! ### Reusable multi-phase list-streaming combinator -/

/-- Extract all payloads broadcast with sender `sid` in a multiset of `CongestMsg`. -/
def valsAt {B n : ℕ} (ms : Multiset (CongestMsg B n)) (sid : Fin B) : Finset (Fin B) :=
  ms.toFinset.biUnion fun m =>
    match m with
    | .pairMsg s x => if s = sid then {x} else ∅
    | _ => ∅

theorem mem_valsAt {B n : ℕ} {ms : Multiset (CongestMsg B n)} {sid x : Fin B} :
    x ∈ valsAt ms sid ↔ CongestMsg.pairMsg sid x ∈ ms := by
  unfold valsAt
  simp only [Finset.mem_biUnion, Multiset.mem_toFinset]
  constructor
  · rintro ⟨m, hm, hx⟩
    cases m with
    | empty => simp at hx
    | idMsg _ => simp at hx
    | degMsg _ _ => simp at hx
    | pairMsg s y =>
      dsimp only at hx
      split_ifs at hx with hs
      · rw [Finset.mem_singleton] at hx
        subst hs; subst hx; exact hm
      · simp at hx
  · intro hm
    exact ⟨CongestMsg.pairMsg sid x, hm, by simp⟩

/-- Local state during one deterministic list-streaming phase of length `len`. -/
structure StreamPhaseState (B : ℕ) (S : Type) where
  /-- Outer state preserved through the phase. -/
  base : S
  /-- Cached node identifier `getId base`. -/
  myId : Fin B
  /-- Cached list of fixed-length ID lists to stream. -/
  myLists : List (List (Fin B))
  /-- Prefixes currently being assembled in the active slot. -/
  active : Finset (Fin B × List (Fin B))
  /-- Completed `(sender ID, list)` pairs accumulated across finished slots. -/
  acc : Finset (Fin B × List (Fin B))

/-- Single Broadcast CONGEST streaming phase: in `L * len` rounds (`1 ≤ len`), each node `u`
streams up to `L` lists of `Fin B` of exact length `len` (one vertex ID per round via
`CongestMsg.pairMsg`), and applies `update` to the accumulated `(sender ID, list)` pairs. -/
def singleStreamPhase (B n len : ℕ) (S : Type)
    (getId : S → Fin B) (prepare : S → List (List (Fin B)))
    (update : S → Finset (Fin B × List (Fin B)) → S) :
    BroadcastProtocol S (StreamPhaseState B S) (CongestMsg B n) S where
  init s :=
    { base := s
      myId := getId s
      myLists := prepare s
      active := ∅
      acc := ∅ }
  send r st :=
    let slot := r / len
    let pos := r % len
    match (st.myLists[slot]?).bind (fun lst => lst[pos]?) with
    | some x => CongestMsg.pairMsg st.myId x
    | none => CongestMsg.empty
  recv r st ms :=
    let pos := r % len
    let nextActive : Finset (Fin B × List (Fin B)) :=
      if pos = 0 then
        ms.toFinset.biUnion fun m =>
          match m with
          | .pairMsg s x => {(s, [x])}
          | _ => ∅
      else
        st.active.biUnion fun p =>
          (valsAt ms p.1).image fun x => (p.1, p.2 ++ [x])
    if pos + 1 = len then
      { st with active := ∅, acc := st.acc ∪ nextActive }
    else
      { st with active := nextActive }
  output st := update st.base st.acc

private theorem singleStreamPhase_static {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B n len : ℕ) (S : Type) (getId : S → Fin B)
    (prepare : S → List (List (Fin B)))
    (update : S → Finset (Fin B × List (Fin B)) → S)
    (x : V → S) (r : ℕ) (u : V) :
    let st := (singleStreamPhase B n len S getId prepare update).state G x r u
    st.base = x u ∧ st.myId = getId (x u) ∧ st.myLists = prepare (x u) := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    rcases ih with ⟨h1, h2, h3⟩
    rw [BroadcastProtocol.state_succ]
    dsimp only [singleStreamPhase]
    split_ifs <;> exact ⟨h1, h2, h3⟩

private theorem list_take_succ_of_getElem? {α : Type*} (l : List α) {i : ℕ} {a : α}
    (h : l[i]? = some a) : l.take (i + 1) = l.take i ++ [a] := by
  have hi : i < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  rw [List.getElem?_eq_getElem hi] at h
  have ha : l[i] = a := Option.some.inj h
  rw [List.take_succ_eq_append_getElem hi, ha]

theorem singleStreamPhase_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {B n L len : ℕ} (hlen : 1 ≤ len) {S : Type}
    (getId : S → Fin B) (prepare : S → List (List (Fin B)))
    (update : S → Finset (Fin B × List (Fin B)) → S)
    (x : V → S) (hid : Function.Injective fun u => getId (x u))
    (hL : ∀ u : V, (prepare (x u)).length ≤ L)
    (hEach : ∀ u : V, ∀ lst ∈ prepare (x u), lst.length = len) (u : V) :
    (singleStreamPhase B n len S getId prepare update).run G x (L * len) u =
      update (x u)
        ((G.neighborFinset u).biUnion fun w =>
          (prepare (x w)).toFinset.image fun lst => (getId (x w), lst)) := by
  let P := singleStreamPhase B n len S getId prepare update
  let slotAcc (slot : ℕ) (v : V) : Finset (Fin B × List (Fin B)) :=
    (G.neighborFinset v).biUnion fun w =>
      ((prepare (x w)).take slot).toFinset.image fun lst => (getId (x w), lst)
  let slotPrefix (slot t : ℕ) (v : V) : Finset (Fin B × List (Fin B)) :=
    (G.neighborFinset v).biUnion fun w =>
      match (prepare (x w))[slot]? with
      | some lst => {(getId (x w), lst.take t)}
      | none => ∅
  have hslot_step : ∀ slot : ℕ, ∀ v : V,
      (P.state G x (slot * len) v).active = ∅ ∧
      (P.state G x (slot * len) v).acc = slotAcc slot v := by
    intro slot
    induction slot with
    | zero =>
      intro v
      rw [Nat.zero_mul]
      refine ⟨rfl, ?_⟩
      ext p
      simp [P, singleStreamPhase, slotAcc]
    | succ slot ih =>
      intro v
      have hinner : ∀ t : ℕ, t ≤ len →
          (t < len →
            (P.state G x (slot * len + t) v).active =
              (if t = 0 then ∅ else slotPrefix slot t v) ∧
            (P.state G x (slot * len + t) v).acc = slotAcc slot v) ∧
          (t = len →
            (P.state G x (slot * len + t) v).active = ∅ ∧
            (P.state G x (slot * len + t) v).acc =
              slotAcc slot v ∪ slotPrefix slot len v) := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨fun _ => ?_, fun h => by omega⟩
          simpa using ih v
        | succ t iht =>
          have htlt : t < len := by omega
          rcases (iht (by omega)).1 htlt with ⟨hact_t, hacc_t⟩
          have hdiv : (slot * len + t) / len = slot := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt htlt,
              Nat.zero_add]
          have hmod : (slot * len + t) % len = t := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htlt]
          let ms := (G.neighborFinset v).val.map fun w =>
            P.send (slot * len + t) (P.state G x (slot * len + t) w)
          have hpair_iff : ∀ s a, CongestMsg.pairMsg s a ∈ ms ↔
              ∃ w ∈ G.neighborFinset v, getId (x w) = s ∧
                ∃ lst, (prepare (x w))[slot]? = some lst ∧ lst[t]? = some a := by
            intro s a
            simp only [ms, Multiset.mem_map, Finset.mem_val]
            constructor
            · rintro ⟨w, hw, hm⟩
              have hstat := singleStreamPhase_static G B n len S getId prepare update x
                (slot * len + t) w
              change (match ((P.state G x (slot * len + t) w).myLists[(slot * len + t) / len]?).bind
                  (fun lst => lst[(slot * len + t) % len]?) with
                | some y => CongestMsg.pairMsg (P.state G x (slot * len + t) w).myId y
                | none => CongestMsg.empty) = CongestMsg.pairMsg s a at hm
              dsimp only [P] at hm
              rw [hdiv, hmod, hstat.2.1, hstat.2.2] at hm
              cases hget : (prepare (x w))[slot]? with
              | none => simp [hget] at hm
              | some lst =>
                rw [hget] at hm
                cases hpos : lst[t]? with
                | none => simp [hpos] at hm
                | some b =>
                  simp only [Option.bind_some, hpos, CongestMsg.pairMsg.injEq] at hm
                  exact ⟨w, hw, hm.1, lst, hget, by rw [hpos, hm.2]⟩
            · rintro ⟨w, hw, hs, lst, hget, hpos⟩
              refine ⟨w, hw, ?_⟩
              have hstat := singleStreamPhase_static G B n len S getId prepare update x
                (slot * len + t) w
              change (match ((P.state G x (slot * len + t) w).myLists[(slot * len + t) / len]?).bind
                  (fun lst => lst[(slot * len + t) % len]?) with
                | some y => CongestMsg.pairMsg (P.state G x (slot * len + t) w).myId y
                | none => CongestMsg.empty) = CongestMsg.pairMsg s a
              dsimp only [P]
              rw [hdiv, hmod, hstat.2.1, hstat.2.2, hget, Option.bind_some, hpos, hs]
          let nextAct : Finset (Fin B × List (Fin B)) :=
            if t = 0 then
              ms.toFinset.biUnion fun m =>
                match m with
                | .pairMsg s a => {(s, [a])}
                | _ => ∅
            else
              (P.state G x (slot * len + t) v).active.biUnion fun p =>
                (valsAt ms p.1).image fun a => (p.1, p.2 ++ [a])
          have hnext : nextAct = slotPrefix slot (t + 1) v := by
            by_cases ht0 : t = 0
            · subst ht0
              ext ⟨s, l⟩
              simp only [nextAct, ↓reduceIte, Finset.mem_biUnion, Multiset.mem_toFinset, slotPrefix]
              constructor
              · rintro ⟨m, hm, hmem⟩
                cases m with
                | empty => simp at hmem
                | idMsg _ => simp at hmem
                | degMsg _ _ => simp at hmem
                | pairMsg s' a =>
                  rw [Finset.mem_singleton, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩
                  rcases (hpair_iff s a).mp hm with ⟨w, hw, rfl, lst, hget, hpos⟩
                  refine ⟨w, hw, ?_⟩
                  rw [hget, Finset.mem_singleton, Prod.mk.injEq]
                  refine ⟨rfl, ?_⟩
                  have htk := list_take_succ_of_getElem? lst hpos
                  simpa using htk.symm
              · rintro ⟨w, hw, hmem⟩
                cases hget : (prepare (x w))[slot]? with
                | none => simp [hget] at hmem
                | some lst =>
                  rw [hget, Finset.mem_singleton, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩
                  have hlen_lst : lst.length = len :=
                    hEach w lst (List.mem_of_getElem? hget)
                  have hpos : lst[0]? = some lst[0] := List.getElem?_eq_getElem (by omega)
                  have hm := (hpair_iff (getId (x w)) lst[0]).mpr
                    ⟨w, hw, rfl, lst, hget, hpos⟩
                  refine ⟨CongestMsg.pairMsg (getId (x w)) lst[0], hm, ?_⟩
                  rw [Finset.mem_singleton, Prod.mk.injEq]
                  refine ⟨rfl, ?_⟩
                  have htk := list_take_succ_of_getElem? lst hpos
                  simpa using htk
            · ext ⟨s, l⟩
              simp only [nextAct, ht0, ↓reduceIte, hact_t, slotPrefix, Finset.mem_biUnion,
                Finset.mem_image, mem_valsAt]
              constructor
              · rintro ⟨⟨s', pref⟩, ⟨w, hw, hmem⟩, a, hm, hEq⟩
                rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                cases hget : (prepare (x w))[slot]? with
                | none => simp [hget] at hmem
                | some lst =>
                  rw [hget, Finset.mem_singleton, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩
                  rcases (hpair_iff (getId (x w)) a).mp hm with ⟨w', _, hidEq, lst', hget', hpos'⟩
                  have hww : w' = w := hid hidEq
                  subst hww
                  rw [hget] at hget'
                  cases hget'
                  refine ⟨w', hw, ?_⟩
                  rw [hget, Finset.mem_singleton, Prod.mk.injEq]
                  exact ⟨rfl, (list_take_succ_of_getElem? lst hpos').symm⟩
              · rintro ⟨w, hw, hmem⟩
                cases hget : (prepare (x w))[slot]? with
                | none => simp [hget] at hmem
                | some lst =>
                  rw [hget, Finset.mem_singleton, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩
                  have hlen_lst : lst.length = len :=
                    hEach w lst (List.mem_of_getElem? hget)
                  have hpos : lst[t]? = some lst[t] := List.getElem?_eq_getElem (by omega)
                  have hm := (hpair_iff (getId (x w)) lst[t]).mpr
                    ⟨w, hw, rfl, lst, hget, hpos⟩
                  refine ⟨(getId (x w), lst.take t), ⟨w, hw, ?_⟩, lst[t], hm, ?_⟩
                  · rw [hget]; exact Finset.mem_singleton_self _
                  · rw [Prod.mk.injEq]
                    exact ⟨rfl, (list_take_succ_of_getElem? lst hpos).symm⟩
          have hstep : P.state G x (slot * len + (t + 1)) v =
              if t + 1 = len then
                { P.state G x (slot * len + t) v with
                  active := ∅
                  acc := (P.state G x (slot * len + t) v).acc ∪ nextAct }
              else
                { P.state G x (slot * len + t) v with active := nextAct } := by
            rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
            dsimp only [P, singleStreamPhase, nextAct, ms]
            rw [hmod]
          rw [hstep, hnext, hacc_t]
          constructor
          · intro hlt
            have hne : t + 1 ≠ len := by omega
            simp [hne, hacc_t]
          · intro heq
            simp [heq]
      have hfin := (hinner len le_rfl).2 rfl
      have hmul : (slot + 1) * len = slot * len + len := by ring
      rw [hmul, hfin.1, hfin.2]
      refine ⟨rfl, ?_⟩
      ext ⟨s, l⟩
      simp only [Finset.mem_union, slotAcc, slotPrefix, Finset.mem_biUnion, Finset.mem_image,
        List.mem_toFinset]
      constructor
      · rintro (⟨w, hw, lst, hmem, hEq⟩ | ⟨w, hw, hmem⟩)
        · refine ⟨w, hw, lst, ?_, hEq⟩
          have hsub : (prepare (x w)).take slot <+: (prepare (x w)).take (slot + 1) := by
            have hle : slot ≤ slot + 1 := Nat.le_succ slot
            rw [show (prepare (x w)).take slot = ((prepare (x w)).take (slot + 1)).take slot by
              rw [List.take_take, Nat.min_eq_left hle]]
            exact List.take_prefix _ _
          exact hsub.subset hmem
        · cases hget : (prepare (x w))[slot]? with
          | none => simp [hget] at hmem
          | some lst =>
            rw [hget, Finset.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            have hlen_lst : lst.length = len := hEach w lst (List.mem_of_getElem? hget)
            refine ⟨w, hw, lst, ?_, ?_⟩
            · rw [list_take_succ_of_getElem? _ hget]
              simp
            · rw [List.take_of_length_le (le_of_eq hlen_lst)]
      · rintro ⟨w, hw, lst, hmem, hEq⟩
        cases hget : (prepare (x w))[slot]? with
        | none =>
          have hlen_le : (prepare (x w)).length ≤ slot := by
            by_contra hlt
            rw [List.getElem?_eq_getElem (by omega)] at hget
            cases hget
          have htk : (prepare (x w)).take (slot + 1) = (prepare (x w)).take slot := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le hlen_le]
          rw [htk] at hmem
          exact Or.inl ⟨w, hw, lst, hmem, hEq⟩
        | some lst0 =>
          rw [list_take_succ_of_getElem? _ hget, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | rfl
          · exact Or.inl ⟨w, hw, lst, hmem, hEq⟩
          · refine Or.inr ⟨w, hw, ?_⟩
            rw [hget, Finset.mem_singleton]
            have hlen_lst : lst.length = len := hEach w lst (List.mem_of_getElem? hget)
            rw [List.take_of_length_le (le_of_eq hlen_lst)]
            exact hEq.symm
  have hstat := singleStreamPhase_static G B n len S getId prepare update x (L * len) u
  have hfin := (hslot_step L u).2
  rw [BroadcastProtocol.run]
  change update (P.state G x (L * len) u).base (P.state G x (L * len) u).acc = _
  rw [hstat.1, hfin]
  congr 1
  refine Finset.biUnion_congr rfl fun w _ => ?_
  rw [List.take_of_length_le (hL w)]

/-- Recursive state type for `phasedStreamProtocol`. -/
@[expose] def PhasedState (B : ℕ) (S : Type) : ℕ → Type
  | 0 => S
  | m + 1 => PhasedState B S m × StreamPhaseState B S

/-- Total round count of `m` streaming phases with slot counts `L p` and list lengths `len p`. -/
def phasedStreamRounds (L len : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ Finset.range m, L p * len p

theorem phasedStreamRounds_eq (L len : ℕ → ℕ) (m : ℕ) :
    phasedStreamRounds L len m = ∑ p ∈ Finset.range m, L p * len p := by
  unfold phasedStreamRounds; rfl

/-- Multi-phase Broadcast CONGEST streaming protocol executing phases `0, …, m - 1` sequentially
over the fixed message alphabet `CongestMsg B n`. -/
@[expose] def phasedStreamProtocol (B n : ℕ) (S : Type) (L len : ℕ → ℕ)
    (getId : S → Fin B) (prepare : ℕ → S → List (List (Fin B)))
    (update : ℕ → S → Finset (Fin B × List (Fin B)) → S) :
    (m : ℕ) → BroadcastProtocol S (PhasedState B S m) (CongestMsg B n) S
  | 0 => idProtocol S (CongestMsg B n) .empty
  | m + 1 =>
    seqSameMsg (phasedStreamProtocol B n S L len getId prepare update m)
      (phasedStreamRounds L len m)
      (singleStreamPhase B n (len m) S getId (prepare m) (update m))

/-- Pure denotational semantics of `m` phases of `phasedStreamProtocol` on graph `G`. -/
def evalPhases {V : Type*} [Fintype V] {B : ℕ} {S : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (getId : S → Fin B) (prepare : ℕ → S → List (List (Fin B)))
    (update : ℕ → S → Finset (Fin B × List (Fin B)) → S)
    (x : V → S) : ℕ → V → S
  | 0, u => x u
  | m + 1, u =>
    let prev := evalPhases G getId prepare update x m
    update m (prev u)
      ((G.neighborFinset u).biUnion fun w =>
        (prepare m (prev w)).toFinset.image fun lst => (getId (prev w), lst))

theorem evalPhases_zero {V : Type*} [Fintype V] {B : ℕ} {S : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (getId : S → Fin B) (prepare : ℕ → S → List (List (Fin B)))
    (update : ℕ → S → Finset (Fin B × List (Fin B)) → S) (x : V → S) (u : V) :
    evalPhases G getId prepare update x 0 u = x u := by
  unfold evalPhases; rfl

theorem evalPhases_succ {V : Type*} [Fintype V] {B : ℕ} {S : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (getId : S → Fin B) (prepare : ℕ → S → List (List (Fin B)))
    (update : ℕ → S → Finset (Fin B × List (Fin B)) → S) (x : V → S) (m : ℕ) (u : V) :
    evalPhases G getId prepare update x (m + 1) u =
      update m (evalPhases G getId prepare update x m u)
        ((G.neighborFinset u).biUnion fun w =>
          (prepare m (evalPhases G getId prepare update x m w)).toFinset.image fun lst =>
            (getId (evalPhases G getId prepare update x m w), lst)) := by
  rw [evalPhases]

theorem evalPhases_getId {V : Type*} [Fintype V] {B : ℕ} {S : Type}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (getId : S → Fin B) (prepare : ℕ → S → List (List (Fin B)))
    (update : ℕ → S → Finset (Fin B × List (Fin B)) → S)
    (hId : ∀ p s rec, getId (update p s rec) = getId s)
    (x : V → S) (m : ℕ) (u : V) :
    getId (evalPhases G getId prepare update x m u) = getId (x u) := by
  induction m with
  | zero => rw [evalPhases_zero]
  | succ m ih =>
    rw [evalPhases_succ, hId, ih]

theorem phasedStreamProtocol_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {B n : ℕ} {S : Type} (L len : ℕ → ℕ)
    (getId : S → Fin B) (prepare : ℕ → S → List (List (Fin B)))
    (update : ℕ → S → Finset (Fin B × List (Fin B)) → S)
    (hId : ∀ p s rec, getId (update p s rec) = getId s)
    (x : V → S) (hid : Function.Injective fun u => getId (x u)) (m : ℕ)
    (hlen : ∀ p < m, 1 ≤ len p)
    (hL : ∀ p < m, ∀ u : V, (prepare p (evalPhases G getId prepare update x p u)).length ≤ L p)
    (hEach : ∀ p < m, ∀ u : V,
      ∀ lst ∈ prepare p (evalPhases G getId prepare update x p u), lst.length = len p) (u : V) :
    (phasedStreamProtocol B n S L len getId prepare update m).run G x
        (phasedStreamRounds L len m) u =
      evalPhases G getId prepare update x m u := by
  induction m generalizing u with
  | zero =>
    have h0 : phasedStreamRounds L len 0 = 0 := by simp [phasedStreamRounds]
    rw [h0, evalPhases_zero]
    exact idProtocol_run CongestMsg.empty G x u
  | succ m ih =>
    have hrounds : phasedStreamRounds L len (m + 1) =
        phasedStreamRounds L len m + L m * len m := by
      unfold phasedStreamRounds
      exact Finset.sum_range_succ (fun p => L p * len p) m
    rw [hrounds]
    change (seqSameMsg (phasedStreamProtocol B n S L len getId prepare update m)
      (phasedStreamRounds L len m)
      (singleStreamPhase B n (len m) S getId (prepare m) (update m))).run G x
      (phasedStreamRounds L len m + L m * len m) u = _
    rw [seqSameMsg_run]
    have hprev : (phasedStreamProtocol B n S L len getId prepare update m).run G x
        (phasedStreamRounds L len m) = evalPhases G getId prepare update x m := by
      funext w
      exact ih (fun p hp => hlen p (by omega))
        (fun p hp => hL p (by omega)) (fun p hp => hEach p (by omega)) w
    rw [hprev, evalPhases_succ]
    have hid' : Function.Injective fun w => getId (evalPhases G getId prepare update x m w) := by
      intro w1 w2 hEq
      dsimp only at hEq
      rw [evalPhases_getId G getId prepare update hId x m w1,
        evalPhases_getId G getId prepare update hId x m w2] at hEq
      exact hid hEq
    exact singleStreamPhase_run G (hlen m (Nat.lt_succ_self m)) getId (prepare m) (update m)
      (evalPhases G getId prepare update x m) hid'
      (hL m (Nat.lt_succ_self m)) (hEach m (Nat.lt_succ_self m)) u

end Papers.arxiv_2412_11195
