module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.BatchedSubPermScan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Sorting-Free Constant-Round Block Start/Size Broadcast Protocol

Given any `BlockPartition n` whose blocks are all nonempty (`1 ≤ P.sizes[t]`), and given the block
identifier `(P.blockOf x).val` distributed across `m` machines in `distArray b`, this module
computes `(P.blockStart (P.blockOf x), P.sizes[(P.blockOf x).val])` for every slot `x : Fin n` in
`4 * L + 16` deterministic MPC rounds without sorting (using only two neighbor/boundary scatters
and two `fwSegmentedFillWVec` scans).

## Main definitions

- `blockBoundsRounds`, `blockBoundsSpace`: exact round and local space bounds.
- `blockBoundsProto`: `(4 * L + 16)`-round protocol computing `(blockStart, blockSize)` for every
  slot of a nonempty-block `BlockPartition n`.

## Main results

- `blockPartition_isStart_iff`, `blockPartition_isEnd_iff`, `blockStart_injective_of_pos`:
  boundary characterizations of nonempty-block partitions.
- `blockBounds_correct_and_space`: exact correctness and local space bound for `blockBoundsProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section BlockBoundaryAlgebra

/-- In a `BlockPartition n` with nonempty blocks, distinct blocks have distinct `blockStart`s. -/
theorem blockStart_injective_of_pos {n : ℕ} (P : BlockPartition n)
    (hpos : ∀ t : Fin P.sizes.length, 1 ≤ P.sizes[t.val]'t.isLt)
    {t₁ t₂ : Fin P.sizes.length} (h : P.blockStart t₁ = P.blockStart t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have h1 := P.blockStart_add_le_of_lt hlt; have h2 := hpos t₁; omega
  · rfl
  · have h1 := P.blockStart_add_le_of_lt hgt; have h2 := hpos t₂; omega

/-- In a `BlockPartition n` with nonempty blocks, the number of blocks is at most `n`. -/
theorem blockPartition_sizes_length_le {n : ℕ} (P : BlockPartition n)
    (hpos : ∀ t : Fin P.sizes.length, 1 ≤ P.sizes[t.val]'t.isLt) :
    P.sizes.length ≤ n := by
  have haux : ∀ l : List ℕ, (∀ i : Fin l.length, 1 ≤ l[i.val]'i.isLt) → l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have h0 : 1 ≤ a := hl ⟨0, Nat.zero_lt_succ _⟩
      have h1 := ih fun i ↦ hl ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      omega
  exact (haux P.sizes hpos).trans (le_of_eq P.hsum)

/-- A slot `x : Fin n` is a block start (`x.val = P.blockStart (P.blockOf x)`) iff either `x = 0`
or the predecessor slot `x - 1` lies in a different block. -/
theorem blockPartition_isStart_iff {n : ℕ} (P : BlockPartition n) (x : Fin n) :
    (x.val = 0 ∨ ∃ h : 0 < x.val, P.blockOf ⟨x.val - 1, by omega⟩ ≠ P.blockOf x) ↔
      x.val = P.blockStart (P.blockOf x) := by
  have hx := P.blockOf_spec x
  constructor
  · rintro (h0 | ⟨hpos, hne⟩)
    · omega
    · by_contra hgt
      have hle : P.blockStart (P.blockOf x) ≤ x.val - 1 := by omega
      have hlt : x.val - 1 < P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] := by omega
      have hEq : P.blockOf ⟨x.val - 1, by omega⟩ = P.blockOf x :=
        (P.existsUnique_block ⟨x.val - 1, by omega⟩).unique
          ⟨(P.blockOf_spec _).1, (P.blockOf_spec _).2.1⟩ ⟨hle, hlt⟩
      exact hne hEq
  · intro hst
    by_cases h0 : x.val = 0
    · exact Or.inl h0
    · refine Or.inr ⟨by omega, fun hEq ↦ ?_⟩
      have hprev := (P.blockOf_spec ⟨x.val - 1, by omega⟩).1
      rw [hEq] at hprev
      dsimp only at hprev
      omega

/-- A slot `x : Fin n` is a block end (`x.val + 1 = P.blockStart t + P.sizes[t]`) iff either
`x.val + 1 = n` or the successor slot `x + 1` lies in a different block. -/
theorem blockPartition_isEnd_iff {n : ℕ} (P : BlockPartition n) (x : Fin n) :
    (x.val + 1 = n ∨ ∃ h : x.val + 1 < n, P.blockOf ⟨x.val + 1, h⟩ ≠ P.blockOf x) ↔
      x.val + 1 = P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt := by
  have hx := P.blockOf_spec x
  have hle_n := P.blockStart_add_size_le (P.blockOf x)
  constructor
  · rintro (hn | ⟨hlt, hne⟩)
    · omega
    · by_contra hne_end
      have h1 : P.blockStart (P.blockOf x) ≤ x.val + 1 := by omega
      have h2 : x.val + 1 < P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] := by omega
      have hEq : P.blockOf ⟨x.val + 1, hlt⟩ = P.blockOf x :=
        (P.existsUnique_block ⟨x.val + 1, hlt⟩).unique
          ⟨(P.blockOf_spec _).1, (P.blockOf_spec _).2.1⟩ ⟨h1, h2⟩
      exact hne hEq
  · intro hend
    by_cases hn : x.val + 1 = n
    · exact Or.inl hn
    · refine Or.inr ⟨by omega, fun hEq ↦ ?_⟩
      have hnext := (P.blockOf_spec ⟨x.val + 1, by omega⟩).2.1
      have hst : P.blockStart (P.blockOf ⟨x.val + 1, by omega⟩) = P.blockStart (P.blockOf x) :=
        congrArg P.blockStart hEq
      have hsz : P.sizes[(P.blockOf ⟨x.val + 1, by omega⟩).val] = P.sizes[(P.blockOf x).val] := by
        simp [hEq]
      dsimp only at hnext
      omega

end BlockBoundaryAlgebra

section BlockBoundsProtocol

/-- Exact round count of `blockBoundsProto`. -/
@[expose] def blockBoundsRounds (L : ℕ) : ℕ :=
  4 * L + 16

/-- Exact local per-machine space bound of `blockBoundsProto`. -/
@[expose] def blockBoundsSpace (B L b : ℕ) : ℕ :=
  2 * (9 * ((L + 1) * B + 1 + b) + 4 * b) + 12 * b + 16

/-- Equational formula for `blockBoundsSpace`. -/
theorem blockBoundsSpace_eq (B L b : ℕ) :
    blockBoundsSpace B L b = 2 * (9 * ((L + 1) * B + 1 + b) + 4 * b) + 12 * b + 16 := by rfl

private def bbPhase1Proto (n m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p0 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 3) fun u mem ↦
    (mem.zipIdx).flatMap fun p ↦
      let x := u.val * b + p.2
      let blk := p.1
      let mSelf : List (Fin m × WVec w 3) :=
        [(u, wvec3 (encodeNatWord w 2) (encodeNatWord w p.2) blk)]
      let mNext : List (Fin m × WVec w 3) :=
        if h : x + 1 < n ∧ (x + 1) / b < m then
          [(⟨(x + 1) / b, h.2⟩,
            wvec3 (encodeNatWord w 0) (encodeNatWord w ((x + 1) % b)) blk)]
        else []
      let mPrev : List (Fin m × WVec w 3) :=
        if h : 0 < x ∧ (x - 1) / b < m then
          [(⟨(x - 1) / b, h.2⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w ((x - 1) % b)) blk)]
        else []
      mSelf ++ mNext ++ mPrev
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let res := (List.finRange (min b (n - u.val * b))).map fun off ↦
      let x := u.val * b + off.val
      let blk : ℕ := match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 2 ∧ (v.toList.getD 1 z).val = off.val) with
        | some v => (v.toList.getD 2 z).val | none => 0
      let isStart : Bool :=
        if x = 0 then true
        else match msgs.find? fun v ↦
            decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
          | some v => (v.toList.getD 2 z).val != blk | none => true
      let isEnd : Bool :=
        if x + 1 = n then true
        else match msgs.find? fun v ↦
            decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
          | some v => (v.toList.getD 2 z).val != blk | none => true
      let opt : Option (WVec w 1) :=
        if isStart then some (wvec1 (encodeNatWord w x)) else none
      let flg : WVec w 2 :=
        wvec2 (encodeNatWord w (if isStart then 1 else 0))
          (encodeNatWord w (if isEnd then 1 else 0))
      (opt, flg)
    packPair w ((res.map Prod.fst).flatMap (optWVecEnc w 1))
      ((res.map Prod.snd).flatMap WVec.toList)
  let p2 := (fwSegmentedFillWVec 1 m B L w).withSaved (2 * L + 4)
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fillW, flgW) := unpackPair mem
    let opts := decodeStream 2 (by decide) (optWVecDec w 1) fillW
    let flgs := decodeStream 2 (by decide) (WVec.ofList? 2) flgW
    ((flgs.zip opts).map fun p ↦
      let offW := match p.2 with | some v => v.toList.getD 0 z | none => z
      wvec3 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) offW).flatMap WVec.toList
  p0.seq 1 (p1.seq 1 (p2.seq (2 * L + 6) p3))

private def bbPhase2Proto (n m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p4 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 3) fun u mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    (vs.zipIdx).flatMap fun p ↦
      let x := u.val * b + p.2
      let isS := (p.1.toList.getD 0 z).val
      let isE := (p.1.toList.getD 1 z).val
      let off := (p.1.toList.getD 2 z).val
      let m0 : List (Fin m × WVec w 3) :=
        if isS = 1 then
          [(u, wvec3 (encodeNatWord w 0) (encodeNatWord w p.2) (encodeNatWord w x))]
        else []
      let m1 : List (Fin m × WVec w 3) :=
        if h : isE = 1 ∧ off / b < m then
          [(⟨off / b, h.2⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w (off % b))
              (encodeNatWord w (x + 1 - off)))]
        else []
      m0 ++ m1
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let opts := (List.finRange (min b (n - u.val * b))).map fun off ↦
      let x := u.val * b + off.val
      match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
      | some _ =>
          match msgs.find? fun v ↦
              decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
          | some vsz => some (wvec2 (encodeNatWord w x) (vsz.toList.getD 2 z))
          | none => none
      | none => none
    opts.flatMap (optWVecEnc w 2)
  let p6 := fwSegmentedFillWVec 2 m B L w
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let opts := decodeStream 3 (by decide) (optWVecDec w 2) mem
    (opts.map fun o ↦ match o with | some v => v | none => WVec.zero w 2).flatMap WVec.toList
  p4.seq 1 (p5.seq 1 (p6.seq (2 * L + 4) p7))

/-- Sorting-free `(4 * L + 16)`-round deterministic MPC protocol computing
`wvec2 (P.blockStart (P.blockOf x)) (P.sizes[(P.blockOf x).val])` for every slot `x : Fin n` of
any nonempty-block `BlockPartition n` from `distArray b` of `(P.blockOf x).val`. -/
def blockBoundsProto (n m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  (bbPhase1Proto n m b B L w).seq (2 * L + 9) (bbPhase2Proto n m b B L w)

private lemma list_flatMap_filterMap_eq {α β γ : Type} (l : List α) (p : α → Option β)
    (g : β → List γ) :
    (l.filterMap p).flatMap g = l.flatMap fun x ↦ match p x with | some a => g a | none => [] := by
  induction l with
  | nil => simp
  | cons x t ih => rw [List.filterMap_cons, List.flatMap_cons]; cases p x <;> simp [ih]

private lemma list_sum_map_le_const {α : Type} (l : List α) (f : α → ℕ) (c : ℕ)
    (hf : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    rw [Nat.mul_add, Nat.mul_one]; omega

private lemma length_flatMap_optWVecEnc {w k : ℕ} (l : List (Option (WVec w k))) :
    (l.flatMap (optWVecEnc w k)).length = (k + 1) * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, optWVecEnc_length, ih, List.length_cons]; ring

private lemma decodeStream_optWVecEnc {w k : ℕ} (h1 : 1 < 2 ^ w) (l : List (Option (WVec w k))) :
    decodeStream (k + 1) (Nat.succ_pos k) (optWVecDec w k) (l.flatMap (optWVecEnc w k)) = l :=
  decodeStream_flatMap_enc_of_good (k + 1) (Nat.succ_pos k) (fun _ ↦ True)
    (optWVecEnc w k) (optWVecDec w k) (optWVecEnc_length w k)
    (fun o _ ↦ optWVecDec_optWVecEnc h1 o) l (fun _ _ ↦ trivial)

private lemma bbPhase1_correct_and_space {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : blockBoundsSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n) (hpos : ∀ t : Fin P.sizes.length, 1 ≤ P.sizes[t.val]'t.isLt) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun x : Fin n ↦ encodeNatWord w (P.blockOf x).val) u
    let mid : Fin n → WVec w 3 := fun x ↦
      wvec3 (encodeNatWord w (if x.val = P.blockStart (P.blockOf x) then 1 else 0))
        (encodeNatWord w (if x.val + 1 =
            P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt then
          1 else 0))
        (encodeNatWord w (P.blockStart (P.blockOf x)))
    (∀ u : Fin m, (bbPhase1Proto n m b B L w).run init (2 * L + 9) u =
      (distArray b mid u).flatMap WVec.toList) ∧
    (bbPhase1Proto n m b B L w).RespectsSpace init (2 * L + 9) (blockBoundsSpace B L b) := by
  intro init mid
  let z := encodeNatWord w 0
  let S := blockBoundsSpace B L b
  have h1 : 1 < 2 ^ w := by omega
  have hdiv_lt : ∀ x : Fin n, x.val / b < m := fun x ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le x.isLt hn)
  have hmod_w : ∀ x : Fin n, x.val % b < 2 ^ w := fun x ↦
    lt_trans (lt_of_le_of_lt (Nat.mod_le x.val b) x.isLt) (by omega)
  have hblk_w : ∀ x : Fin n, (P.blockOf x).val < 2 ^ w := fun x ↦
    lt_trans (lt_of_lt_of_le (P.blockOf x).isLt (blockPartition_sizes_length_le P hpos)) (by omega)
  let emit0 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    (mem.zipIdx).flatMap fun p ↦
      let x := u.val * b + p.2
      let blk := p.1
      let mSelf : List (Fin m × WVec w 3) :=
        [(u, wvec3 (encodeNatWord w 2) (encodeNatWord w p.2) blk)]
      let mNext : List (Fin m × WVec w 3) :=
        if h : x + 1 < n ∧ (x + 1) / b < m then
          [(⟨(x + 1) / b, h.2⟩,
            wvec3 (encodeNatWord w 0) (encodeNatWord w ((x + 1) % b)) blk)]
        else []
      let mPrev : List (Fin m × WVec w 3) :=
        if h : 0 < x ∧ (x - 1) / b < m then
          [(⟨(x - 1) / b, h.2⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w ((x - 1) % b)) blk)]
        else []
      mSelf ++ mNext ++ mPrev
  let p0 := routeWVecMap emit0
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let res := (List.finRange (min b (n - u.val * b))).map fun off ↦
      let x := u.val * b + off.val
      let blk : ℕ := match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 2 ∧ (v.toList.getD 1 z).val = off.val) with
        | some v => (v.toList.getD 2 z).val | none => 0
      let isStart : Bool :=
        if x = 0 then true
        else match msgs.find? fun v ↦
            decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
          | some v => (v.toList.getD 2 z).val != blk | none => true
      let isEnd : Bool :=
        if x + 1 = n then true
        else match msgs.find? fun v ↦
            decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
          | some v => (v.toList.getD 2 z).val != blk | none => true
      let opt : Option (WVec w 1) :=
        if isStart then some (wvec1 (encodeNatWord w x)) else none
      let flg : WVec w 2 :=
        wvec2 (encodeNatWord w (if isStart then 1 else 0))
          (encodeNatWord w (if isEnd then 1 else 0))
      (opt, flg)
    packPair w ((res.map Prod.fst).flatMap (optWVecEnc w 1))
      ((res.map Prod.snd).flatMap WVec.toList)
  let p2 := (fwSegmentedFillWVec 1 m B L w).withSaved (2 * L + 4)
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fillW, flgW) := unpackPair mem
    let opts := decodeStream 2 (by decide) (optWVecDec w 1) fillW
    let flgs := decodeStream 2 (by decide) (WVec.ofList? 2) flgW
    ((flgs.zip opts).map fun p ↦
      let offW := match p.2 with | some v => v.toList.getD 0 z | none => z
      wvec3 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) offW).flatMap WVec.toList
  let msgOf : Fin n → List (Fin m × WVec w 3) := fun x ↦
    let blk := encodeNatWord w (P.blockOf x).val
    [(⟨x.val / b, hdiv_lt x⟩, wvec3 (encodeNatWord w 2) (encodeNatWord w (x.val % b)) blk)] ++
    (if h : x.val + 1 < n then
      [(⟨(x.val + 1) / b, hdiv_lt ⟨x.val + 1, h⟩⟩,
        wvec3 (encodeNatWord w 0) (encodeNatWord w ((x.val + 1) % b)) blk)]
    else []) ++
    (if h : 0 < x.val then
      [(⟨(x.val - 1) / b, hdiv_lt ⟨x.val - 1, by omega⟩⟩,
        wvec3 (encodeNatWord w 1) (encodeNatWord w ((x.val - 1) % b)) blk)]
    else [])
  have hemit0 : ∀ u : Fin m, emit0 u (init u) = (distArray b msgOf u).flatMap id := fun u ↦ by
    dsimp only [emit0, init]
    rw [distArray_zipIdx hb, distArray_eq_filterMap, list_flatMap_filterMap_eq,
      list_flatMap_filterMap_eq]
    refine List.flatMap_congr fun x _ ↦ ?_
    by_cases hdiv : x.val / b = u.val
    · have hidx : u.val * b + x.val % b = x.val := by
        rw [← hdiv]; exact Nat.div_add_mod' x.val b
      simp only [hdiv, ↓reduceIte, hidx, id_eq, msgOf]
      congr 1
      · congr 1
        by_cases hlt : x.val + 1 < n
        · have hd' : (x.val + 1) / b < m := hdiv_lt ⟨x.val + 1, hlt⟩
          simp only [hlt, hd', and_self, ↓reduceDIte]
        · simp only [hlt, false_and, ↓reduceDIte]
      · by_cases hp : 0 < x.val
        · have hd' : (x.val - 1) / b < m := hdiv_lt ⟨x.val - 1, by omega⟩
          simp only [hp, hd', and_self, ↓reduceDIte]
        · simp only [hp, false_and, ↓reduceDIte]
    · simp [hdiv]
  have hemit0_len : ∀ u : Fin m, (emit0 u (init u)).length ≤ 3 * b := fun u ↦ by
    rw [hemit0 u, List.length_flatMap]
    have hle := list_sum_map_le_const (distArray b msgOf u) (fun x ↦ (id x).length) 3 fun x hx ↦ by
      rw [distArray_eq_filterMap, List.mem_filterMap] at hx
      rcases hx with ⟨y, _, hEq⟩; split_ifs at hEq
      simp only [Option.some.injEq] at hEq; subst hEq
      simp only [id_eq, msgOf, List.length_append]
      split_ifs <;> simp
    have hda := distArray_length_le hb msgOf u
    omega
  let recv0 : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit0 u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv0_eq : ∀ v : Fin m, recv0 v = (List.finRange n).flatMap fun x ↦
      (msgOf x).filterMap fun p ↦ if p.1 = v then some p.2 else none := fun v ↦ by
    dsimp only [recv0]; simp_rw [hemit0]
    rw [← List.filterMap_flatMap, ← List.flatMap_assoc,
      distArray_flatMap_eq hb hn, List.ofFn_eq_map, List.flatMap_map, List.filterMap_flatMap]
    rfl
  have hrecv0_mem : ∀ (v : Fin m) (q : WVec w 3), q ∈ recv0 v ↔
      (∃ x : Fin n, x.val / b = v.val ∧
        q = wvec3 (encodeNatWord w 2) (encodeNatWord w (x.val % b))
          (encodeNatWord w (P.blockOf x).val)) ∨
      (∃ x : Fin n, x.val + 1 < n ∧ (x.val + 1) / b = v.val ∧
        q = wvec3 (encodeNatWord w 0) (encodeNatWord w ((x.val + 1) % b))
          (encodeNatWord w (P.blockOf x).val)) ∨
      (∃ x : Fin n, 0 < x.val ∧ (x.val - 1) / b = v.val ∧
        q = wvec3 (encodeNatWord w 1) (encodeNatWord w ((x.val - 1) % b))
          (encodeNatWord w (P.blockOf x).val)) := fun v q ↦ by
    rw [hrecv0_eq v, List.mem_flatMap]
    constructor
    · rintro ⟨x, _, hq⟩
      rw [List.mem_filterMap] at hq
      rcases hq with ⟨p, hp, hpv⟩
      split_ifs at hpv with hEq
      simp only [Option.some.injEq] at hpv; subst hpv
      dsimp only [msgOf] at hp
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hp
      rcases hp with (rfl | hnext) | hprev
      · exact Or.inl ⟨x, congrArg Fin.val hEq, rfl⟩
      · split_ifs at hnext with hlt
        · rw [List.mem_singleton] at hnext; subst hnext
          exact Or.inr (Or.inl ⟨x, hlt, congrArg Fin.val hEq, rfl⟩)
        · cases hnext
      · split_ifs at hprev with hp'
        · rw [List.mem_singleton] at hprev; subst hprev
          exact Or.inr (Or.inr ⟨x, hp', congrArg Fin.val hEq, rfl⟩)
        · cases hprev
    · rintro (⟨x, hdiv, rfl⟩ | ⟨x, hlt, hdiv, rfl⟩ | ⟨x, hp', hdiv, rfl⟩)
      · refine ⟨x, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        have hv : (⟨x.val / b, hdiv_lt x⟩ : Fin m) = v := Fin.ext hdiv
        exact ⟨((⟨x.val / b, hdiv_lt x⟩ : Fin m),
            wvec3 (encodeNatWord w 2) (encodeNatWord w (x.val % b))
              (encodeNatWord w (P.blockOf x).val)),
          by dsimp only [msgOf]; simp, by simp [hv]⟩
      · refine ⟨x, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        have hv : (⟨(x.val + 1) / b, hdiv_lt ⟨x.val + 1, hlt⟩⟩ : Fin m) = v := Fin.ext hdiv
        exact ⟨((⟨(x.val + 1) / b, hdiv_lt ⟨x.val + 1, hlt⟩⟩ : Fin m),
            wvec3 (encodeNatWord w 0) (encodeNatWord w ((x.val + 1) % b))
              (encodeNatWord w (P.blockOf x).val)),
          by dsimp only [msgOf]; simp [hlt], by simp [hv]⟩
      · refine ⟨x, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        have hv : (⟨(x.val - 1) / b, hdiv_lt ⟨x.val - 1, by omega⟩⟩ : Fin m) = v := Fin.ext hdiv
        exact ⟨((⟨(x.val - 1) / b, hdiv_lt ⟨x.val - 1, by omega⟩⟩ : Fin m),
            wvec3 (encodeNatWord w 1) (encodeNatWord w ((x.val - 1) % b))
              (encodeNatWord w (P.blockOf x).val)),
          by dsimp only [msgOf]; simp [hp'], by simp [hv]⟩
  have hrecv0_len : ∀ v : Fin m, (recv0 v).length ≤ 3 * b := fun v ↦ by
    rw [hrecv0_eq v]
    let f2 : Fin n → Option (Fin b) := fun x ↦
      if x.val / b = v.val then some ⟨x.val % b, Nat.mod_lt _ hb⟩ else none
    let f0 : Fin n → Option (Fin b) := fun x ↦
      if x.val + 1 < n ∧ (x.val + 1) / b = v.val then
        some ⟨(x.val + 1) % b, Nat.mod_lt _ hb⟩ else none
    let f1 : Fin n → Option (Fin b) := fun x ↦
      if 0 < x.val ∧ (x.val - 1) / b = v.val then
        some ⟨(x.val - 1) % b, Nat.mod_lt _ hb⟩ else none
    have hsplit : ((List.finRange n).flatMap fun x ↦
        (msgOf x).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
        ((List.finRange n).filterMap f2).length +
        ((List.finRange n).filterMap f0).length +
        ((List.finRange n).filterMap f1).length := by
      have haux : ∀ l : List (Fin n),
          (l.flatMap fun x ↦
            (msgOf x).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
          (l.filterMap f2).length + (l.filterMap f0).length + (l.filterMap f1).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons x tl ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.filterMap_cons, List.filterMap_cons,
            List.filterMap_cons]
          dsimp only [msgOf, f2, f0, f1]
          rw [List.filterMap_append, List.filterMap_append, List.length_append, List.length_append]
          have hA : ([(⟨x.val / b, hdiv_lt x⟩, wvec3 (encodeNatWord w 2)
              (encodeNatWord w (x.val % b)) (encodeNatWord w (P.blockOf x).val))].filterMap
                fun p ↦ if p.1 = v then some p.2 else none).length =
              if x.val / b = v.val then 1 else 0 := by
            simp only [List.filterMap_cons, List.filterMap_nil, Fin.ext_iff]; split_ifs <;> rfl
          have hB : ((if h : x.val + 1 < n then
              [(⟨(x.val + 1) / b, hdiv_lt ⟨x.val + 1, h⟩⟩, wvec3 (encodeNatWord w 0)
                (encodeNatWord w ((x.val + 1) % b)) (encodeNatWord w (P.blockOf x).val))]
              else []).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
              if x.val + 1 < n ∧ (x.val + 1) / b = v.val then 1 else 0 := by
            by_cases hlt : x.val + 1 < n
            · simp only [hlt, ↓reduceDIte, true_and, List.filterMap_cons, List.filterMap_nil,
                Fin.ext_iff]; split_ifs <;> rfl
            · simp [hlt]
          have hC : ((if h : 0 < x.val then
              [(⟨(x.val - 1) / b, hdiv_lt ⟨x.val - 1, by omega⟩⟩, wvec3 (encodeNatWord w 1)
                (encodeNatWord w ((x.val - 1) % b)) (encodeNatWord w (P.blockOf x).val))]
              else []).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
              if 0 < x.val ∧ (x.val - 1) / b = v.val then 1 else 0 := by
            by_cases hp' : 0 < x.val
            · simp only [hp', ↓reduceDIte, true_and, List.filterMap_cons, List.filterMap_nil,
                Fin.ext_iff]; split_ifs <;> rfl
            · simp [hp']
          rw [hA, hB, hC]; split_ifs <;> simp <;> omega
      exact haux (List.finRange n)
    have hnd2 : ((List.finRange n).filterMap f2).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y _ hx hy; dsimp only [f2] at hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hm : x.val % b = y.val % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      exact Fin.ext (by rw [← Nat.div_add_mod' x.val b, ← Nat.div_add_mod' y.val b, h1, h2, hm])
    have hnd0 : ((List.finRange n).filterMap f0).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y _ hx hy; dsimp only [f0] at hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hm : (x.val + 1) % b = (y.val + 1) % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      have hEq : x.val + 1 = y.val + 1 := by
        rw [← Nat.div_add_mod' (x.val + 1) b, ← Nat.div_add_mod' (y.val + 1) b, h1.2, h2.2, hm]
      exact Fin.ext (by omega)
    have hnd1 : ((List.finRange n).filterMap f1).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y _ hx hy; dsimp only [f1] at hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hm : (x.val - 1) % b = (y.val - 1) % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      have hEq : x.val - 1 = y.val - 1 := by
        rw [← Nat.div_add_mod' (x.val - 1) b, ← Nat.div_add_mod' (y.val - 1) b, h1.2, h2.2, hm]
      exact Fin.ext (by have := h1.1; have := h2.1; omega)
    have hb2 : ((List.finRange n).filterMap f2).length ≤ b := by
      rw [← List.toFinset_card_of_nodup hnd2]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hb0 : ((List.finRange n).filterMap f0).length ≤ b := by
      rw [← List.toFinset_card_of_nodup hnd0]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hb1 : ((List.finRange n).filterMap f1).length ≤ b := by
      rw [← List.toFinset_card_of_nodup hnd1]; exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  have hp0_run : p0.run init 1 = fun v ↦ (recv0 v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit0 init v
  have hp0_sp : p0.RespectsSpace init 1 S :=
    routeWVecMap_respectsSpace emit0 init S
      (fun u ↦ by
        dsimp only [init, S, blockBoundsSpace]
        have := distArray_length_le hb (fun x : Fin n ↦ encodeNatWord w (P.blockOf x).val) u; omega)
      (fun u ↦ by dsimp only [S, blockBoundsSpace]; have := hemit0_len u; omega)
      (fun v ↦ by
        change 3 * (recv0 v).length ≤ S; dsimp only [S, blockBoundsSpace]
        have := hrecv0_len v; omega)
  let opt1F : Fin n → Option (WVec w 1) := fun x ↦
    if x.val = P.blockStart (P.blockOf x) then some (wvec1 (encodeNatWord w x.val)) else none
  let flg2F : Fin n → WVec w 2 := fun x ↦
    wvec2 (encodeNatWord w (if x.val = P.blockStart (P.blockOf x) then 1 else 0))
      (encodeNatWord w (if x.val + 1 =
        P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt then 1 else 0))
  let opt1W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b opt1F u).flatMap (optWVecEnc w 1)
  let flg2W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b flg2F u).flatMap WVec.toList
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (opt1W u) (flg2W u)
  have hfind2 : ∀ (u : Fin m) (x : Fin n), x.val / b = u.val →
      ∃ v, (recv0 u).find? (fun v ↦
          decide ((v.toList.getD 0 z).val = 2 ∧ (v.toList.getD 1 z).val = x.val % b)) = some v ∧
        (v.toList.getD 2 z).val = (P.blockOf x).val := fun u x hdiv ↦ by
    cases hf : (recv0 u).find? (fun v ↦
        decide ((v.toList.getD 0 z).val = 2 ∧ (v.toList.getD 1 z).val = x.val % b)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf
      have hmem : wvec3 (encodeNatWord w 2) (encodeNatWord w (x.val % b))
          (encodeNatWord w (P.blockOf x).val) ∈ recv0 u :=
        (hrecv0_mem u _).mpr (Or.inl ⟨x, hdiv, rfl⟩)
      have hfalse := hnone _ hmem
      rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val h2, encodeNatWord_val (hmod_w x)] at hfalse
      simp at hfalse
    | some v =>
      have hv_mem := List.mem_of_find?_eq_some hf
      have hv_p : (v.toList.getD 0 z).val = 2 ∧ (v.toList.getD 1 z).val = x.val % b := by
        simpa using List.find?_some hf
      rcases (hrecv0_mem u v).mp hv_mem with ⟨y, hdiv', rfl⟩ | ⟨y, _, _, rfl⟩ | ⟨y, _, _, rfl⟩
      · simp only [wvec3_getD_1, encodeNatWord_val (hmod_w y)] at hv_p
        have hy : y = x := Fin.ext (by
          rw [← Nat.div_add_mod' y.val b, ← Nat.div_add_mod' x.val b, hdiv', hdiv, hv_p.2])
        subst hy; exact ⟨_, rfl, by rw [wvec3_getD_2, encodeNatWord_val (hblk_w y)]⟩
      · simp only [wvec3_getD_0, encodeNatWord_val (by omega : 0 < 2 ^ w)] at hv_p; omega
      · simp only [wvec3_getD_0, encodeNatWord_val h1] at hv_p; omega
  have hfind0 : ∀ (u : Fin m) (x : Fin n) (hx0 : 0 < x.val), x.val / b = u.val →
      ∃ v, (recv0 u).find? (fun v ↦
          decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = x.val % b)) = some v ∧
        (v.toList.getD 2 z).val = (P.blockOf ⟨x.val - 1, by omega⟩).val := fun u x hx0 hdiv ↦ by
    cases hf : (recv0 u).find? (fun v ↦
        decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = x.val % b)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf
      let xp : Fin n := ⟨x.val - 1, by omega⟩
      have hxp1 : xp.val + 1 = x.val := by dsimp only [xp]; omega
      have hmem : wvec3 (encodeNatWord w 0) (encodeNatWord w (x.val % b))
          (encodeNatWord w (P.blockOf xp).val) ∈ recv0 u :=
        (hrecv0_mem u _).mpr (Or.inr (Or.inl ⟨xp, by omega, by rwa [hxp1], by rw [hxp1]⟩))
      have hfalse := hnone _ hmem
      rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val (by omega : 0 < 2 ^ w),
        encodeNatWord_val (hmod_w x)] at hfalse
      simp at hfalse
    | some v =>
      have hv_mem := List.mem_of_find?_eq_some hf
      have hv_p : (v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = x.val % b := by
        simpa using List.find?_some hf
      rcases (hrecv0_mem u v).mp hv_mem with ⟨y, _, rfl⟩ | ⟨y, hlt, hdiv', rfl⟩ | ⟨y, _, _, rfl⟩
      · simp only [wvec3_getD_0, encodeNatWord_val h2] at hv_p; omega
      · simp only [wvec3_getD_1, encodeNatWord_val (hmod_w ⟨y.val + 1, hlt⟩)] at hv_p
        have h1' : y.val + 1 = x.val := by
          rw [← Nat.div_add_mod' (y.val + 1) b, ← Nat.div_add_mod' x.val b, hdiv', hdiv, hv_p.2]
        have hy : y = ⟨x.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨_, rfl, by rw [wvec3_getD_2, encodeNatWord_val (hblk_w y), hy]⟩
      · simp only [wvec3_getD_0, encodeNatWord_val h1] at hv_p; omega
  have hfind1 : ∀ (u : Fin m) (x : Fin n) (hxn : x.val + 1 < n), x.val / b = u.val →
      ∃ v, (recv0 u).find? (fun v ↦
          decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = x.val % b)) = some v ∧
        (v.toList.getD 2 z).val = (P.blockOf ⟨x.val + 1, hxn⟩).val := fun u x hxn hdiv ↦ by
    cases hf : (recv0 u).find? (fun v ↦
        decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = x.val % b)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf
      let xn : Fin n := ⟨x.val + 1, hxn⟩
      have hxn1 : xn.val - 1 = x.val := by dsimp only [xn]; omega
      have hmem : wvec3 (encodeNatWord w 1) (encodeNatWord w (x.val % b))
          (encodeNatWord w (P.blockOf xn).val) ∈ recv0 u :=
        (hrecv0_mem u _).mpr (Or.inr (Or.inr ⟨xn, by dsimp only [xn]; omega,
          by rwa [hxn1], by rw [hxn1]⟩))
      have hfalse := hnone _ hmem
      rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val h1, encodeNatWord_val (hmod_w x)] at hfalse
      simp at hfalse
    | some v =>
      have hv_mem := List.mem_of_find?_eq_some hf
      have hv_p : (v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = x.val % b := by
        simpa using List.find?_some hf
      rcases (hrecv0_mem u v).mp hv_mem with ⟨y, _, rfl⟩ | ⟨y, _, _, rfl⟩ | ⟨y, hp', hdiv', rfl⟩
      · simp only [wvec3_getD_0, encodeNatWord_val h2] at hv_p; omega
      · simp only [wvec3_getD_0, encodeNatWord_val (by omega : 0 < 2 ^ w)] at hv_p; omega
      · simp only [wvec3_getD_1, encodeNatWord_val (hmod_w ⟨y.val - 1, by omega⟩)] at hv_p
        have h1' : y.val - 1 = x.val := by
          rw [← Nat.div_add_mod' (y.val - 1) b, ← Nat.div_add_mod' x.val b, hdiv', hdiv, hv_p.2]
        have hy : y = ⟨x.val + 1, hxn⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨_, rfl, by rw [wvec3_getD_2, encodeNatWord_val (hblk_w y), hy]⟩
  have hp1_run : p1.run (fun v ↦ (recv0 v).flatMap WVec.toList) 1 = st1 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only [st1, opt1W, flg2W]
    have hpair : ((List.finRange (min b (n - u.val * b))).map fun off ↦
        let x := u.val * b + off.val
        let blk := match (recv0 u).find? fun v ↦
            decide ((v.toList.getD 0 z).val = 2 ∧ (v.toList.getD 1 z).val = off.val) with
          | some v => (v.toList.getD 2 z).val | none => 0
        let isStart : Bool :=
          if x = 0 then true
          else match (recv0 u).find? fun v ↦
              decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
            | some v => (v.toList.getD 2 z).val != blk | none => true
        let isEnd : Bool :=
          if x + 1 = n then true
          else match (recv0 u).find? fun v ↦
              decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
            | some v => (v.toList.getD 2 z).val != blk | none => true
        ((if isStart then some (wvec1 (encodeNatWord w x)) else none),
          wvec2 (encodeNatWord w (if isStart then 1 else 0))
            (encodeNatWord w (if isEnd then 1 else 0)))) =
      (List.finRange (min b (n - u.val * b))).map fun off ↦
        let x : Fin n := ⟨u.val * b + off.val, by have := off.isLt; omega⟩
        (opt1F x, flg2F x) := by
      refine List.map_congr_left fun off _ ↦ ?_
      have hoff_lt : off.val < b := lt_of_lt_of_le off.isLt (min_le_left ..)
      let x : Fin n := ⟨u.val * b + off.val, by have := off.isLt; omega⟩
      have hmul : u.val * b + off.val = b * u.val + off.val := by ring
      have hdiv_x : x.val / b = u.val := by
        change (u.val * b + off.val) / b = u.val
        rw [hmul, Nat.mul_add_div hb, Nat.div_eq_of_lt hoff_lt, add_zero]
      have hmod_x : x.val % b = off.val := by
        change (u.val * b + off.val) % b = off.val
        rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
      rcases hfind2 u x hdiv_x with ⟨v2, hfv2, hv2⟩
      rw [hmod_x] at hfv2
      have hS_eq : (if x.val = 0 then true
          else match (recv0 u).find? fun v ↦
              decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
            | some v => (v.toList.getD 2 z).val != (P.blockOf x).val | none => true) =
          decide (x.val = P.blockStart (P.blockOf x)) := by
        by_cases hx0 : x.val = 0
        · have hst : x.val = P.blockStart (P.blockOf x) :=
            (blockPartition_isStart_iff P x).mp (Or.inl hx0)
          rw [← hst]; simp [hx0]
        · rcases hfind0 u x (by omega) hdiv_x with ⟨v0, hfv0, hv0⟩
          rw [hmod_x] at hfv0
          simp only [hx0, ↓reduceIte, hfv0, hv0]
          rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq,
            ← blockPartition_isStart_iff P x]
          constructor
          · intro hne; exact Or.inr ⟨by omega, fun h ↦ hne (congrArg Fin.val h)⟩
          · rintro (h0 | ⟨_, hne⟩)
            · exact absurd h0 hx0
            · exact fun h ↦ hne (Fin.ext h)
      have hE_eq : (if x.val + 1 = n then true
          else match (recv0 u).find? fun v ↦
              decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
            | some v => (v.toList.getD 2 z).val != (P.blockOf x).val | none => true) =
          decide (x.val + 1 =
            P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt) := by
        by_cases hxn : x.val + 1 = n
        · have hend : x.val + 1 = P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] :=
            (blockPartition_isEnd_iff P x).mp (Or.inl hxn)
          rw [← hend]; simp [hxn]
        · rcases hfind1 u x (by omega) hdiv_x with ⟨v1, hfv1, hv1⟩
          rw [hmod_x] at hfv1
          simp only [hxn, ↓reduceIte, hfv1, hv1]
          rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq,
            ← blockPartition_isEnd_iff P x]
          constructor
          · intro hne; exact Or.inr ⟨by omega, fun h ↦ hne (congrArg Fin.val h)⟩
          · rintro (hn' | ⟨_, hne⟩)
            · exact absurd hn' hxn
            · exact fun h ↦ hne (Fin.ext h)
      dsimp only []
      simp only [hfv2, hv2]
      change ((if _ then some (wvec1 (encodeNatWord w x.val)) else none),
          wvec2 (encodeNatWord w (if _ then 1 else 0)) (encodeNatWord w (if _ then 1 else 0))) = _
      rw [hS_eq, hE_eq]
      dsimp only [opt1F, flg2F]
      simp only [decide_eq_true_eq]
      rfl
    have hda_eq : ∀ {α : Type} (f : Fin n → α),
        ((List.finRange (min b (n - u.val * b))).map fun off ↦
          f ⟨u.val * b + off.val, by have := off.isLt; omega⟩) = distArray b f u := fun f ↦ by
      refine List.ext_getElem
        (by rw [List.length_map, List.length_finRange, distArray_length_min hb])
        fun i h1' h2' ↦ ?_
      simp [distArray_eq_drop_take hb]
    rw [hpair, List.map_map, List.map_map]
    congr 1
    · congr 1; exact hda_eq opt1F
    · congr 1; exact hda_eq flg2F
  have hflg2_len : ∀ u : Fin m, (flg2W u).length ≤ 2 * b := fun u ↦ by
    dsimp only [flg2W]; rw [length_flatMap_wvec]; have := distArray_length_le hb flg2F u; omega
  have hp1_sp : p1.RespectsSpace (fun v ↦ (recv0 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [length_flatMap_wvec]; dsimp only [S, blockBoundsSpace]; have := hrecv0_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1, opt1W, S, blockBoundsSpace]
        rw [packPair_length, length_flatMap_optWVecEnc]
        have := distArray_length_le hb opt1F u; have := hflg2_len u; omega)
  have hfill1 := fwSegmentedFillWVec_correct_and_space (k := 1) (m := m) (B := B) (L := L)
    (b := b) (w := w) hB hL hmL h2 hL_w hB_w (distArray b opt1F) (distArray_length_le hb opt1F)
  have hfill1_sp_w : (2 * 1 + 5) * ((L + 1) * B + 1 + b) < 2 ^ w := by
    dsimp only [S, blockBoundsSpace] at hS_w; omega
  have hp2_res := MPCProtocol.withSaved_run_and_space h1 hfill1_sp_w hfill1.2 hflg2_len
  let fill1F : Fin n → Option (WVec w 1) := fun x ↦
    some (wvec1 (encodeNatWord w (P.blockStart (P.blockOf x))))
  let fill1W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b fill1F u).flatMap (optWVecEnc w 1)
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (fill1W u) (flg2W u)
  have hp2_run : p2.run st1 (2 * L + 6) = st2 := funext fun u ↦ by
    have h := hp2_res.1 u
    rw [hfill1.1 u] at h
    have hsf := distArray_segmentedFill_eq (k := 1) hb hn P
      (fun t ↦ wvec1 (encodeNatWord w (P.blockStart t))) u
    have hopt_eq : opt1F = fun x ↦
        if x.val = P.blockStart (P.blockOf x) then
          some (wvec1 (encodeNatWord w (P.blockStart (P.blockOf x))))
        else none := funext fun x ↦ by
      dsimp only [opt1F]; split_ifs with hst
      · rw [hst]
      · rfl
    dsimp only [st2, fill1W, fill1F]
    rw [show 2 * L + 6 = 2 * L + 4 + 2 from by omega, h, ← List.flatMap_map, hopt_eq, hsf]
  have hp2_sp : p2.RespectsSpace st1 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hp2_res.2 (by dsimp only [S, blockBoundsSpace]; omega)
  have hp3_run : p3.run st2 1 = fun u ↦ (distArray b mid u).flatMap WVec.toList := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st2, fill1W, flg2W]
    have hlt : ((distArray b fill1F u).flatMap (optWVecEnc w 1)).length < 2 ^ w := by
      rw [length_flatMap_optWVecEnc]; have := distArray_length_le hb fill1F u
      dsimp only [S, blockBoundsSpace] at hS_w; omega
    rw [unpackPair_packPair hlt, decodeStream_optWVecEnc h1, decodeStream_wvec (by decide)]
    congr 1
    refine List.ext_getElem (by
        rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
          distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn, flg2F, fill1F, mid]
    rw [wvec2_getD_0, wvec2_getD_1, wvec1_toList]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  have hp3_sp : p3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st2, fill1W, S, blockBoundsSpace]
        rw [packPair_length, length_flatMap_optWVecEnc]
        have := distArray_length_le hb fill1F u; have := hflg2_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb mid u
        dsimp only [S, blockBoundsSpace]; omega)
  have hR : 2 * L + 9 = 1 + (1 + ((2 * L + 6) + 1)) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold bbPhase1Proto
    change (p0.seq 1 (p1.seq 1 (p2.seq (2 * L + 6) p3))).run init _ u = _
    rw [MPCProtocol.run_seq, hp0_run, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run,
      hp3_run]
  · rw [hR]; unfold bbPhase1Proto
    change (p0.seq 1 (p1.seq 1 (p2.seq (2 * L + 6) p3))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp0_sp ?_; rw [hp0_run]
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    exact hp3_sp

private lemma bbPhase2_correct_and_space {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n) (hpos : ∀ t : Fin P.sizes.length, 1 ≤ P.sizes[t.val]'t.isLt) :
    let mid : Fin n → WVec w 3 := fun x ↦
      wvec3 (encodeNatWord w (if x.val = P.blockStart (P.blockOf x) then 1 else 0))
        (encodeNatWord w (if x.val + 1 =
            P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt then
          1 else 0))
        (encodeNatWord w (P.blockStart (P.blockOf x)))
    let outVec : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b mid u).flatMap WVec.toList
    (∀ u : Fin m, (bbPhase2Proto n m b B L w).run init (2 * L + 7) u =
      (distArray b outVec u).flatMap WVec.toList) ∧
    (bbPhase2Proto n m b B L w).RespectsSpace init (2 * L + 7) (blockBoundsSpace B L b) := by
  intro mid outVec init
  let z := encodeNatWord w 0
  let S := blockBoundsSpace B L b
  have h1 : 1 < 2 ^ w := by omega
  have hdiv_lt : ∀ k : ℕ, k < n → k / b < m := fun k hk ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le hk hn)
  have hmod_w : ∀ x : Fin n, x.val % b < 2 ^ w := fun x ↦
    lt_trans (lt_of_le_of_lt (Nat.mod_le x.val b) x.isLt) (by omega)
  let emit4 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    (vs.zipIdx).flatMap fun p ↦
      let x := u.val * b + p.2
      let isS := (p.1.toList.getD 0 z).val
      let isE := (p.1.toList.getD 1 z).val
      let off := (p.1.toList.getD 2 z).val
      let m0 : List (Fin m × WVec w 3) :=
        if isS = 1 then
          [(u, wvec3 (encodeNatWord w 0) (encodeNatWord w p.2) (encodeNatWord w x))]
        else []
      let m1 : List (Fin m × WVec w 3) :=
        if h : isE = 1 ∧ off / b < m then
          [(⟨off / b, h.2⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w (off % b))
              (encodeNatWord w (x + 1 - off)))]
        else []
      m0 ++ m1
  let p4 := routeWVecMap emit4
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let opts := (List.finRange (min b (n - u.val * b))).map fun off ↦
      let x := u.val * b + off.val
      match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
      | some _ =>
          match msgs.find? fun v ↦
              decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
          | some vsz => some (wvec2 (encodeNatWord w x) (vsz.toList.getD 2 z))
          | none => none
      | none => none
    opts.flatMap (optWVecEnc w 2)
  let p6 := fwSegmentedFillWVec 2 m B L w
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let opts := decodeStream 3 (by decide) (optWVecDec w 2) mem
    (opts.map fun o ↦ match o with | some v => v | none => WVec.zero w 2).flatMap WVec.toList
  let msgOf : Fin n → List (Fin m × WVec w 3) := fun x ↦
    let off := P.blockStart (P.blockOf x)
    (if x.val = off then
      [(⟨x.val / b, hdiv_lt x.val x.isLt⟩,
        wvec3 (encodeNatWord w 0) (encodeNatWord w (x.val % b)) (encodeNatWord w x.val))]
    else []) ++
    (if x.val + 1 = off + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt then
      [(⟨off / b, hdiv_lt off (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩,
        wvec3 (encodeNatWord w 1) (encodeNatWord w (off % b))
          (encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt)))]
    else [])
  have hemit4 : ∀ u : Fin m, emit4 u (init u) = (distArray b msgOf u).flatMap id := fun u ↦ by
    dsimp only [emit4, init]
    rw [decodeStream_wvec (by decide), distArray_zipIdx hb, distArray_eq_filterMap,
      list_flatMap_filterMap_eq, list_flatMap_filterMap_eq]
    refine List.flatMap_congr fun x _ ↦ ?_
    by_cases hdiv : x.val / b = u.val
    · have hidx : u.val * b + x.val % b = x.val := by
        rw [← hdiv]; exact Nat.div_add_mod' x.val b
      have hoff_lt : P.blockStart (P.blockOf x) < n :=
        lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt
      have hoff_w : P.blockStart (P.blockOf x) < 2 ^ w := lt_trans hoff_lt (by omega)
      have hite_w : ∀ q : Prop, [Decidable q] → (if q then (1 : ℕ) else 0) < 2 ^ w := fun q _ ↦ by
        split_ifs <;> omega
      simp only [hdiv, ↓reduceIte, hidx, mid, wvec3_getD_0, wvec3_getD_1, wvec3_getD_2,
        encodeNatWord_val (hite_w _), encodeNatWord_val hoff_w, id_eq, msgOf]
      congr 1
      · by_cases hst : x.val = P.blockStart (P.blockOf x) <;> simp [hst]
      · by_cases hend : x.val + 1 =
            P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt
        · have hd' : P.blockStart (P.blockOf x) / b < m := hdiv_lt _ hoff_lt
          simp only [hend, ↓reduceIte, hd', and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
        · simp [hend]
    · simp [hdiv]
  have hemit4_len : ∀ u : Fin m, (emit4 u (init u)).length ≤ 2 * b := fun u ↦ by
    rw [hemit4 u, List.length_flatMap]
    have hle := list_sum_map_le_const (distArray b msgOf u) (fun x ↦ (id x).length) 2 fun x hx ↦ by
      rw [distArray_eq_filterMap, List.mem_filterMap] at hx
      rcases hx with ⟨y, _, hEq⟩; split_ifs at hEq
      simp only [Option.some.injEq] at hEq; subst hEq
      simp only [id_eq, msgOf, List.length_append]
      split_ifs <;> simp
    have hda := distArray_length_le hb msgOf u
    omega
  let recv4 : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit4 u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv4_eq : ∀ v : Fin m, recv4 v = (List.finRange n).flatMap fun x ↦
      (msgOf x).filterMap fun p ↦ if p.1 = v then some p.2 else none := fun v ↦ by
    dsimp only [recv4]; simp_rw [hemit4]
    rw [← List.filterMap_flatMap, ← List.flatMap_assoc,
      distArray_flatMap_eq hb hn, List.ofFn_eq_map, List.flatMap_map, List.filterMap_flatMap]
    rfl
  have hrecv4_mem : ∀ (v : Fin m) (q : WVec w 3), q ∈ recv4 v ↔
      (∃ x : Fin n, x.val = P.blockStart (P.blockOf x) ∧ x.val / b = v.val ∧
        q = wvec3 (encodeNatWord w 0) (encodeNatWord w (x.val % b)) (encodeNatWord w x.val)) ∨
      (∃ x : Fin n,
        x.val + 1 = P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt ∧
        P.blockStart (P.blockOf x) / b = v.val ∧
        q = wvec3 (encodeNatWord w 1) (encodeNatWord w (P.blockStart (P.blockOf x) % b))
          (encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt))) := fun v q ↦ by
    rw [hrecv4_eq v, List.mem_flatMap]
    constructor
    · rintro ⟨x, _, hq⟩
      rw [List.mem_filterMap] at hq
      rcases hq with ⟨p, hp, hpv⟩
      split_ifs at hpv with hEq
      simp only [Option.some.injEq] at hpv; subst hpv
      dsimp only [msgOf] at hp
      rw [List.mem_append] at hp
      rcases hp with h0 | h1'
      · split_ifs at h0 with hst
        · rw [List.mem_singleton] at h0; subst h0
          exact Or.inl ⟨x, hst, congrArg Fin.val hEq, rfl⟩
        · cases h0
      · split_ifs at h1' with hend
        · rw [List.mem_singleton] at h1'; subst h1'
          exact Or.inr ⟨x, hend, congrArg Fin.val hEq, rfl⟩
        · cases h1'
    · rintro (⟨x, hst, hdiv, rfl⟩ | ⟨x, hend, hdiv, rfl⟩)
      · refine ⟨x, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        have hv : (⟨x.val / b, hdiv_lt x.val x.isLt⟩ : Fin m) = v := Fin.ext hdiv
        exact ⟨((⟨x.val / b, hdiv_lt x.val x.isLt⟩ : Fin m),
            wvec3 (encodeNatWord w 0) (encodeNatWord w (x.val % b)) (encodeNatWord w x.val)),
          by dsimp only [msgOf]; simp [hst], by simp [hv]⟩
      · refine ⟨x, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        have hv : (⟨P.blockStart (P.blockOf x) / b,
            hdiv_lt _ (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩ : Fin m) = v := Fin.ext hdiv
        exact ⟨((⟨P.blockStart (P.blockOf x) / b,
              hdiv_lt _ (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩ : Fin m),
            wvec3 (encodeNatWord w 1) (encodeNatWord w (P.blockStart (P.blockOf x) % b))
              (encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt))),
          by dsimp only [msgOf]; simp [hend], by simp [hv]⟩
  have hrecv4_len : ∀ v : Fin m, (recv4 v).length ≤ 2 * b := fun v ↦ by
    rw [hrecv4_eq v]
    let f0 : Fin n → Option (Fin b) := fun x ↦
      if x.val = P.blockStart (P.blockOf x) ∧ x.val / b = v.val then
        some ⟨x.val % b, Nat.mod_lt _ hb⟩ else none
    let f1 : Fin n → Option (Fin b) := fun x ↦
      if x.val + 1 = P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt ∧
          P.blockStart (P.blockOf x) / b = v.val then
        some ⟨P.blockStart (P.blockOf x) % b, Nat.mod_lt _ hb⟩ else none
    have hsplit : ((List.finRange n).flatMap fun x ↦
        (msgOf x).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
        ((List.finRange n).filterMap f0).length + ((List.finRange n).filterMap f1).length := by
      have haux : ∀ l : List (Fin n),
          (l.flatMap fun x ↦
            (msgOf x).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
          (l.filterMap f0).length + (l.filterMap f1).length := fun l ↦ by
        induction l with
        | nil => simp
        | cons x tl ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.filterMap_cons, List.filterMap_cons]
          dsimp only [msgOf, f0, f1]
          rw [List.filterMap_append, List.length_append]
          have hA : ((if x.val = P.blockStart (P.blockOf x) then
              [(⟨x.val / b, hdiv_lt x.val x.isLt⟩, wvec3 (encodeNatWord w 0)
                (encodeNatWord w (x.val % b)) (encodeNatWord w x.val))]
              else []).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
              if x.val = P.blockStart (P.blockOf x) ∧ x.val / b = v.val then 1 else 0 := by
            by_cases hst : x.val = P.blockStart (P.blockOf x)
            · simp only [hst, ↓reduceIte, true_and, List.filterMap_cons, List.filterMap_nil,
                Fin.ext_iff]; split_ifs <;> rfl
            · simp [hst]
          have hB : ((if x.val + 1 =
                P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt then
              [(⟨P.blockStart (P.blockOf x) / b,
                  hdiv_lt _ (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt)⟩,
                wvec3 (encodeNatWord w 1) (encodeNatWord w (P.blockStart (P.blockOf x) % b))
                  (encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt)))]
              else []).filterMap fun p ↦ if p.1 = v then some p.2 else none).length =
              if x.val + 1 =
                  P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt ∧
                P.blockStart (P.blockOf x) / b = v.val then 1 else 0 := by
            by_cases hend : x.val + 1 =
                P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt
            · simp only [hend, ↓reduceIte, true_and, List.filterMap_cons, List.filterMap_nil,
                Fin.ext_iff]; split_ifs <;> rfl
            · simp [hend]
          rw [hA, hB]; split_ifs <;> simp <;> omega
      exact haux (List.finRange n)
    have hnd0 : ((List.finRange n).filterMap f0).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y _ hx hy; dsimp only [f0] at hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hm : x.val % b = y.val % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      exact Fin.ext (by rw [← Nat.div_add_mod' x.val b, ← Nat.div_add_mod' y.val b, h1.2, h2.2, hm])
    have hnd1 : ((List.finRange n).filterMap f1).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y _ hx hy; dsimp only [f1] at hx hy
      split_ifs at hx with h1 <;> [skip; cases hx]
      split_ifs at hy with h2 <;> [skip; cases hy]
      have hm : P.blockStart (P.blockOf x) % b = P.blockStart (P.blockOf y) % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      have hst : P.blockStart (P.blockOf x) = P.blockStart (P.blockOf y) := by
        rw [← Nat.div_add_mod' (P.blockStart (P.blockOf x)) b,
          ← Nat.div_add_mod' (P.blockStart (P.blockOf y)) b, h1.2, h2.2, hm]
      have hblk : P.blockOf x = P.blockOf y := blockStart_injective_of_pos P hpos hst
      have hsz : P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt =
          P.sizes[(P.blockOf y).val]'(P.blockOf y).isLt := by simp [hblk]
      exact Fin.ext (by have := h1.1; have := h2.1; omega)
    have hb0 : ((List.finRange n).filterMap f0).length ≤ b := by
      rw [← List.toFinset_card_of_nodup hnd0]; exact le_trans (Finset.card_le_univ _) (by simp)
    have hb1 : ((List.finRange n).filterMap f1).length ≤ b := by
      rw [← List.toFinset_card_of_nodup hnd1]; exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  have hp4_run : p4.run init 1 = fun v ↦ (recv4 v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit4 init v
  have hp4_sp : p4.RespectsSpace init 1 S :=
    routeWVecMap_respectsSpace emit4 init S
      (fun u ↦ by
        dsimp only [init, S, blockBoundsSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb mid u; omega)
      (fun u ↦ by dsimp only [S, blockBoundsSpace]; have := hemit4_len u; omega)
      (fun v ↦ by
        change 3 * (recv4 v).length ≤ S; dsimp only [S, blockBoundsSpace]
        have := hrecv4_len v; omega)
  let opt2F : Fin n → Option (WVec w 2) := fun x ↦
    if x.val = P.blockStart (P.blockOf x) then some (outVec x) else none
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b opt2F u).flatMap (optWVecEnc w 2)
  have hp5_run : p5.run (fun v ↦ (recv4 v).flatMap WVec.toList) 1 = st5 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only [st5]; congr 1
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    have hi_min : i < min b (n - u.val * b) := by simpa using h1'
    have hi_b : i < b := lt_of_lt_of_le hi_min (min_le_left ..)
    let x : Fin n := ⟨u.val * b + i, by omega⟩
    have hdiv_x : x.val / b = u.val := by
      dsimp only [x]; rw [mul_comm u.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt hi_b]; omega
    have hmod_x : x.val % b = i := by
      dsimp only [x]; rw [mul_comm u.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_b]
    rw [List.getElem_map, List.getElem_finRange]
    have hdt : (distArray b opt2F u)[i]'h2' = opt2F x := by simp [distArray_eq_drop_take hb, x]
    rw [hdt]; dsimp only [opt2F]
    by_cases hst : x.val = P.blockStart (P.blockOf x)
    · simp only [hst, ↓reduceIte]
      have h0_some : ∃ v0, (recv4 u).find? (fun v ↦
          decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = i)) = some v0 := by
        cases hf : (recv4 u).find? (fun v ↦
            decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = i)) with
        | some v0 => exact ⟨v0, rfl⟩
        | none =>
          have hnone := List.find?_eq_none.mp hf
          have hmem : wvec3 (encodeNatWord w 0) (encodeNatWord w (x.val % b))
              (encodeNatWord w x.val) ∈ recv4 u :=
            (hrecv4_mem u _).mpr (Or.inl ⟨x, hst, hdiv_x, rfl⟩)
          have hfalse := hnone _ hmem
          rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val (by omega : 0 < 2 ^ w),
            encodeNatWord_val (hmod_w x), hmod_x] at hfalse
          simp at hfalse
      rcases h0_some with ⟨v0, hfv0⟩
      have h1_some : ∃ v1, (recv4 u).find? (fun v ↦
          decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = i)) = some v1 ∧
          v1.toList.getD 2 z = encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt) := by
        cases hf : (recv4 u).find? (fun v ↦
            decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = i)) with
        | none =>
          have hnone := List.find?_eq_none.mp hf
          let t := P.blockOf x
          have hsz_pos : 1 ≤ P.sizes[t.val]'t.isLt := hpos t
          have hle_n := P.blockStart_add_size_le t
          let xEnd : Fin n := ⟨P.blockStart t + P.sizes[t.val]'t.isLt - 1, by omega⟩
          have hblk_end : P.blockOf xEnd = t := by
            have h1'' : P.blockStart t ≤ xEnd.val := by dsimp only [xEnd]; omega
            have h2'' : xEnd.val < P.blockStart t + P.sizes[t.val]'t.isLt := by
              dsimp only [xEnd]; omega
            exact (P.existsUnique_block xEnd).unique
              ⟨(P.blockOf_spec xEnd).1, (P.blockOf_spec xEnd).2.1⟩ ⟨h1'', h2''⟩
          have hend : xEnd.val + 1 =
              P.blockStart (P.blockOf xEnd) +
                P.sizes[(P.blockOf xEnd).val]'(P.blockOf xEnd).isLt := by
            have hst' : P.blockStart (P.blockOf xEnd) = P.blockStart t :=
              congrArg P.blockStart hblk_end
            have hsz' : P.sizes[(P.blockOf xEnd).val]'(P.blockOf xEnd).isLt =
                P.sizes[t.val]'t.isLt := by
              simp [hblk_end]
            have hxEnd : xEnd.val = P.blockStart t + P.sizes[t.val]'t.isLt - 1 := rfl
            omega
          have hdiv_end : P.blockStart (P.blockOf xEnd) / b = u.val := by
            rw [hblk_end, ← hst]; exact hdiv_x
          have hmem : wvec3 (encodeNatWord w 1)
              (encodeNatWord w (P.blockStart (P.blockOf xEnd) % b))
              (encodeNatWord w (P.sizes[(P.blockOf xEnd).val]'(P.blockOf xEnd).isLt)) ∈ recv4 u :=
            (hrecv4_mem u _).mpr (Or.inr ⟨xEnd, hend, hdiv_end, rfl⟩)
          have hfalse := hnone _ hmem
          have hmod_end : P.blockStart (P.blockOf xEnd) % b = i := by
            rw [hblk_end, ← hst]; exact hmod_x
          have hmod_end_w : P.blockStart (P.blockOf xEnd) % b < 2 ^ w := by
            rw [hblk_end, ← hst]; exact hmod_w x
          rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val h1, encodeNatWord_val hmod_end_w,
            hmod_end] at hfalse
          simp at hfalse
        | some v1 =>
          have hv1_mem := List.mem_of_find?_eq_some hf
          have hv1_p : (v1.toList.getD 0 z).val = 1 ∧ (v1.toList.getD 1 z).val = i := by
            simpa using List.find?_some hf
          rcases (hrecv4_mem u v1).mp hv1_mem with ⟨y, _, _, rfl⟩ | ⟨y, _, hdiv', rfl⟩
          · simp only [wvec3_getD_0, encodeNatWord_val (by omega : 0 < 2 ^ w)] at hv1_p; omega
          · have hy_lt : P.blockStart (P.blockOf y) < n :=
              lt_of_le_of_lt (P.blockOf_spec y).1 y.isLt
            have hy_mod_w : P.blockStart (P.blockOf y) % b < 2 ^ w :=
              lt_trans (lt_of_le_of_lt (Nat.mod_le _ b) hy_lt) (by omega)
            simp only [wvec3_getD_1, encodeNatWord_val hy_mod_w] at hv1_p
            have hst_eq : P.blockStart (P.blockOf y) = P.blockStart (P.blockOf x) := by
              rw [← hst, ← Nat.div_add_mod' (P.blockStart (P.blockOf y)) b, hdiv', hv1_p.2]
            have hblk_eq : P.blockOf y = P.blockOf x := blockStart_injective_of_pos P hpos hst_eq
            have hsz_eq : P.sizes[(P.blockOf y).val]'(P.blockOf y).isLt =
                P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt := by simp [hblk_eq]
            exact ⟨_, rfl, by rw [wvec3_getD_2, hsz_eq]⟩
      rcases h1_some with ⟨v1, hfv1, hv1⟩
      simp only [Fin.val_cast]
      rw [hfv0, hfv1]
      dsimp only []
      rw [hv1]
      change some (wvec2 (encodeNatWord w x.val) _) = some (outVec x)
      dsimp only [outVec]; rw [hst]
    · simp only [hst, ↓reduceIte]
      have h0_none : (recv4 u).find? (fun v ↦
          decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = i)) = none := by
        rw [List.find?_eq_none]
        intro v hv
        rcases (hrecv4_mem u v).mp hv with ⟨y, hst', hdiv', rfl⟩ | ⟨y, _, _, rfl⟩
        · simp only [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val (by omega : 0 < 2 ^ w),
            encodeNatWord_val (hmod_w y), true_and, decide_eq_true_eq]
          intro hm
          have hy : y = x := Fin.ext (by rw [← Nat.div_add_mod' y.val b, hdiv', hm])
          subst hy; exact hst hst'
        · rw [wvec3_getD_0, encodeNatWord_val h1]; simp
      simp only [Fin.val_cast]
      rw [h0_none]
  have hp5_sp : p5.RespectsSpace (fun v ↦ (recv4 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [length_flatMap_wvec]; dsimp only [S, blockBoundsSpace]; have := hrecv4_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st5, S, blockBoundsSpace]; rw [length_flatMap_optWVecEnc]
        have := distArray_length_le hb opt2F u; omega)
  have hfill2 := fwSegmentedFillWVec_correct_and_space (k := 2) (m := m) (B := B) (L := L)
    (b := b) (w := w) hB hL hmL h2 hL_w hB_w (distArray b opt2F) (distArray_length_le hb opt2F)
  let fill2F : Fin n → Option (WVec w 2) := fun x ↦ some (outVec x)
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b fill2F u).flatMap (optWVecEnc w 2)
  have hp6_run : p6.run st5 (2 * L + 4) = st6 := funext fun u ↦ by
    rw [hfill2.1 u]
    have hsf := distArray_segmentedFill_eq (k := 2) hb hn P
      (fun t ↦ wvec2 (encodeNatWord w (P.blockStart t))
        (encodeNatWord w (P.sizes[t.val]'t.isLt))) u
    have hopt_eq : opt2F = fun x ↦
        if x.val = P.blockStart (P.blockOf x) then
          some (wvec2 (encodeNatWord w (P.blockStart (P.blockOf x)))
            (encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt)))
        else none := funext fun x ↦ rfl
    dsimp only [st6, fill2F, outVec]
    rw [← List.flatMap_map, hopt_eq, hsf]
  have hp6_sp : p6.RespectsSpace st5 (2 * L + 4) S :=
    MPCProtocol.respectsSpace_mono hfill2.2 (by dsimp only [S, blockBoundsSpace]; omega)
  have hp7_run : p7.run st6 1 = fun u ↦ (distArray b outVec u).flatMap WVec.toList :=
    funext fun u ↦ by
      rw [MPCProtocol.run_localStep]; dsimp only [st6]
      rw [decodeStream_optWVecEnc h1]; congr 1
      refine List.ext_getElem
        (by rw [List.length_map, distArray_length_min hb, distArray_length_min hb])
        fun i h1' h2' ↦ ?_
      simp [distArray_eq_drop_take hb, fill2F]
  have hp7_sp : p7.RespectsSpace st6 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st6, S, blockBoundsSpace]; rw [length_flatMap_optWVecEnc]
        have := distArray_length_le hb fill2F u; omega)
      (fun u ↦ by
        have h' := congrFun hp7_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb outVec u
        dsimp only [S, blockBoundsSpace]; omega)
  have hR : 2 * L + 7 = 1 + (1 + ((2 * L + 4) + 1)) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold bbPhase2Proto
    change (p4.seq 1 (p5.seq 1 (p6.seq (2 * L + 4) p7))).run init _ u = _
    rw [MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run, MPCProtocol.run_seq, hp6_run,
      hp7_run]
  · rw [hR]; unfold bbPhase2Proto
    change (p4.seq 1 (p5.seq 1 (p6.seq (2 * L + 4) p7))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    refine MPCProtocol.respectsSpace_seq hp5_sp ?_; rw [hp5_run]
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_; rw [hp6_run]
    exact hp7_sp

/-- Exact correctness and local space bound for `blockBoundsProto`. -/
theorem blockBounds_correct_and_space {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : blockBoundsSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n) (hpos : ∀ t : Fin P.sizes.length, 1 ≤ P.sizes[t.val]'t.isLt) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun x : Fin n ↦ encodeNatWord w (P.blockOf x).val) u
    let outVec : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w (P.sizes[(P.blockOf x).val]'(P.blockOf x).isLt))
    (∀ u : Fin m, (blockBoundsProto n m b B L w).run init (blockBoundsRounds L) u =
      (distArray b outVec u).flatMap WVec.toList) ∧
    (blockBoundsProto n m b B L w).RespectsSpace init (blockBoundsRounds L)
      (blockBoundsSpace B L b) := by
  intro init outVec
  have h1 := bbPhase1_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hS_w hn_w P hpos
  have h2' := bbPhase2_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hn_w P hpos
  have hR : blockBoundsRounds L = (2 * L + 9) + (2 * L + 7) := by
    unfold blockBoundsRounds; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold blockBoundsProto
    rw [MPCProtocol.run_seq, funext h1.1]; exact h2'.1 u
  · rw [hR]; unfold blockBoundsProto
    refine MPCProtocol.respectsSpace_seq h1.2 ?_; rw [funext h1.1]; exact h2'.2

end BlockBoundsProtocol

end Papers.arxiv_2404_13486
