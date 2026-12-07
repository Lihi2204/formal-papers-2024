module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Types

/-!
# Kernel-Checkable Data Structures and Pure Soundness Lemmas ($d = 4$)

This module provides the small computable tree, walk-verification, and row-packing primitives used
by `Papers.arxiv_2406_00401.BaseCaseData` and `Papers.arxiv_2406_00401.BaseCase`, together
with their pure combinatorial soundness theorems proved under standard Lean axioms.

## Source correspondence

- `main.tex`:
  - Section 3.2 and Appendix A.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00401

section DataStructures

/-- Packed witness entry `(start, v1, v77, v78, x, y, moves)`. -/
abbrev WitnessEntry := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- A binary tree storing witness entries indexed by bit-decomposition. -/
inductive WTree (α : Type*) where
  | empty : WTree α
  | leaf : α → WTree α
  | node : WTree α → WTree α → WTree α

/-- Lookup in `WTree` using the low bits of `idx`. -/
def WTree.get {α : Type*} : Nat → WTree α → Option α
  | _, .empty => none
  | _, .leaf a => some a
  | idx, .node l r => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

/-- Universal predicate check over all leaves of `WTree`. -/
def WTree.all {α : Type*} (p : α → Bool) : WTree α → Bool
  | .empty => true
  | .leaf a => p a
  | .node l r => l.all p && r.all p

/-- Static binary trie mapping 16-bit normalized config codes to witness indices. -/
inductive HintTrie where
  | empty : HintTrie
  | leaf : Nat → HintTrie
  | node : HintTrie → HintTrie → HintTrie

/-- Lookup a witness index in `HintTrie` along `d` low bits of `k`. -/
def HintTrie.get : Nat → Nat → HintTrie → Nat
  | 0, _, .leaf v => v
  | d + 1, k, .node l r => if k % 2 == 0 then l.get d (k / 2) else r.get d (k / 2)
  | _, _, _ => 0

/-- A 3-branch node for base-3 digit tries. -/
structure Tri (α : Type*) where
  /-- Branch for digit `0`. -/
  b0 : α
  /-- Branch for digit `1`. -/
  b1 : α
  /-- Branch for digit `2`. -/
  b2 : α

/-- Lookup in `Tri α` at digit `d`. -/
def Tri.get {α : Type*} (t : Tri α) : Nat → α
  | 0 => t.b0
  | 1 => t.b1
  | _ => t.b2

/-- Update in `Tri α` at digit `d`. -/
def Tri.set {α : Type*} (t : Tri α) (v : α) : Nat → Tri α
  | 0 => { t with b0 := v }
  | 1 => { t with b1 := v }
  | _ => { t with b2 := v }

/-- Four-level base-3 boolean trie storing a subset of `Fin 81`. -/
abbrev Trie4 := Tri (Tri (Tri (Tri Bool)))

/-- The empty `Trie4` (`false` at all 81 leaves). -/
def Trie4.empty : Trie4 :=
  let t1 : Tri Bool := ⟨false, false, false⟩
  let t2 : Tri (Tri Bool) := ⟨t1, t1, t1⟩
  let t3 : Tri (Tri (Tri Bool)) := ⟨t2, t2, t2⟩
  ⟨t3, t3, t3⟩

/-- Lookup vertex id `v` (`< 81`) in `Trie4`. -/
def Trie4.get (t : Trie4) (v : Nat) : Bool :=
  Tri.get (Tri.get (Tri.get (Tri.get t (v / 27)) ((v / 9) % 3)) ((v / 3) % 3)) (v % 3)

/-- Mark vertex id `v` (`< 81`) as `true` in `Trie4`. -/
def Trie4.set (t : Trie4) (v : Nat) : Trie4 :=
  let d0 := v / 27
  let d1 := (v / 9) % 3
  let d2 := (v / 3) % 3
  let d3 := v % 3
  let t1 := Tri.get t d0
  let t2 := Tri.get t1 d1
  let t3 := Tri.get t2 d2
  Tri.set t (Tri.set t1 (Tri.set t2 (Tri.set t3 true d3) d2) d1) d0

end DataStructures

section ComputableCheckers

/-- Stride of coordinate `dir ∈ {0, 1, 2, 3}` in big-endian base-3 vertex codes. -/
def coordStride : Nat → Nat
  | 0 => 27
  | 1 => 9
  | 2 => 3
  | _ => 1

/-- Advance one hyperedge step `(dir, bit)` from vertex code `cur < 81`, returning `(u1, u2)`. -/
def stepEdge (cur m : Nat) : Nat × Nat :=
  let dir := m / 2
  let bit := m % 2
  let s := coordStride dir
  let digit := (cur / s) % 3
  let base := cur - digit * s
  let d1 := match bit with | 0 => (digit + 1) % 3 | _ => (digit + 2) % 3
  let d2 := match bit with | 0 => (digit + 2) % 3 | _ => (digit + 1) % 3
  (base + d1 * s, base + d2 * s)

/-- Unpack and check `n` consecutive hyperedge steps from `cur`, building the vertex list. -/
def walkSpec : Nat → Nat → Nat → Trie4 → Option (List Nat × Trie4)
  | 0, cur, _, t => some ([cur], t)
  | n + 1, cur, m, t =>
    let (u1, u2) := stepEdge cur (m % 8)
    if t.get u1 then none
    else
      let t1 := t.set u1
      if t1.get u2 then none
      else
        match walkSpec n u2 (m / 8) (t1.set u2) with
        | none => none
        | some (rest, t') => some (cur :: u1 :: rest, t')

/-- Tail-recursive verifier for `n` consecutive hyperedge steps without building a vertex list. -/
def walkCheck : Nat → Nat → Nat → Trie4 → Option (Nat × Trie4)
  | 0, cur, _, t => some (cur, t)
  | n + 1, cur, m, t =>
    let (u1, u2) := stepEdge cur (m % 8)
    if t.get u1 then none
    else
      let t1 := t.set u1
      if t1.get u2 then none
      else walkCheck n u2 (m / 8) (t1.set u2)

/-- Fast 13-step block verifier for `walkCheck 39`. -/
def walkCheck39 (cur m : Nat) (t : Trie4) : Option (Nat × Trie4) :=
  match walkCheck 13 cur m t with
  | none => none
  | some (c1, t1) =>
    match walkCheck 13 c1 (m / 2 ^ 39) t1 with
    | none => none
    | some (c2, t2) => walkCheck 13 c2 (m / 2 ^ 78) t2

/-- Advance `n` hyperedge steps without `Trie4`, returning `(prev_mid, last)`. -/
def fastWalkEnds : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, prev1, cur, _ => (prev1, cur)
  | n + 1, _, cur, m =>
    let (u1, u2) := stepEdge cur (m % 8)
    fastWalkEnds n u1 u2 (m / 8)

/-- Fast 13-step block evaluator for `fastWalkEnds 39`. -/
def fastWalkEnds39 (cur m : Nat) : Nat × Nat :=
  let (p1, c1) := fastWalkEnds 13 0 cur m
  let (p2, c2) := fastWalkEnds 13 p1 c1 (m / 2 ^ 39)
  fastWalkEnds 13 p2 c2 (m / 2 ^ 78)

/-- Check whether a packed witness entry defines a valid 39-edge almost-Hamilton loose path in
`Q3 4` omitting `{x, y}` and matching `(v1, v77, v78)`. -/
def witnessValid (w : WitnessEntry) : Bool :=
  let (start, v1, v77, v78, x, y, moves) := w
  if !(start < 81 && x < 81 && y < 81 && x != y) then false
  else if v1 != (stepEdge start (moves % 8)).1 then false
  else if (v77, v78) != fastWalkEnds39 start moves then false
  else
    match walkCheck39 start moves (Trie4.empty.set start) with
    | none => false
    | some (_, t') => !(t'.get x) && !(t'.get y)

/-- Order-preserving index `0..13` of the first-traversal normalization of row `(a, b, x, y)`. -/
def ftIdx (a b x y : Nat) : Nat :=
  let f1 := if b == a then 0 else 1
  let f2 := if x == a then 0 else if x == b then f1 else f1 + 1
  let f3 :=
    if y == a then 0 else if y == b then f1 else if y == x then f2
    else if f1 == 0 && f2 == 0 then 1 else 2
  if f1 == 0 then
    if f2 == 0 then f3 else 2 + f3
  else
    if f2 == 0 then 5 + f3 else if f2 == 1 then 8 + f3 else 11 + f3

/-- Canonical 4-tuple `(a, b, x, y)` of row index `idx ∈ 0..13`. -/
def canonRow : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | 1 => (0, 0, 0, 1)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 1, 1)
  | 4 => (0, 0, 1, 2)
  | 5 => (0, 1, 0, 0)
  | 6 => (0, 1, 0, 1)
  | 7 => (0, 1, 0, 2)
  | 8 => (0, 1, 1, 0)
  | 9 => (0, 1, 1, 1)
  | 10 => (0, 1, 1, 2)
  | 11 => (0, 1, 2, 0)
  | 12 => (0, 1, 2, 1)
  | _ => (0, 1, 2, 2)

/-- Compare-and-swap on a pair of natural numbers. -/
def cmpSwap (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

/-- Five-comparator sorting network on 4 natural numbers. -/
def sort4 (x0 x1 x2 x3 : Nat) : Nat × Nat × Nat × Nat :=
  let (a0, a2) := cmpSwap x0 x2
  let (a1, a3) := cmpSwap x1 x3
  let (b0, b1) := cmpSwap a0 a1
  let (b2, b3) := cmpSwap a2 a3
  let (c1, c2) := cmpSwap b1 b2
  (b0, c1, c2, b3)

/-- Pack 4 row indices (`0..13`) into a 16-bit integer. -/
def pack4 (p0 p1 p2 p3 : Nat) : Nat :=
  ((p0 * 16 + p1) * 16 + p2) * 16 + p3

/-- Half-normalization 16-bit code for 4 vertex codes `a, b, x, y < 81`. -/
def fastHalfCode (a b x y : Nat) : Nat :=
  let k0 := ftIdx (a / 27) (b / 27) (x / 27) (y / 27)
  let k1 := ftIdx ((a / 9) % 3) ((b / 9) % 3) ((x / 9) % 3) ((y / 9) % 3)
  let k2 := ftIdx ((a / 3) % 3) ((b / 3) % 3) ((x / 3) % 3) ((y / 3) % 3)
  let k3 := ftIdx (a % 3) (b % 3) (x % 3) (y % 3)
  let (s0, s1, s2, s3) := sort4 k0 k1 k2 k3
  pack4 s0 s1 s2 s3

/-- Full normalization 16-bit code for 4 vertex codes `a, b, x, y < 81`. -/
def fastNormCode (a b x y : Nat) : Nat :=
  min (fastHalfCode a b x y) (fastHalfCode a b y x)

/-- Check whether `code` equals one of the 8 normalized 16-bit codes covered by `w`. -/
def witnessCoversCode (w : WitnessEntry) (code : Nat) : Bool :=
  let (v0, v1, v77, v78, x, y, _) := w
  fastNormCode v0 v78 x y == code ||
    fastNormCode v1 v78 x y == code ||
    fastNormCode v0 v77 x y == code ||
    fastNormCode v1 v77 x y == code ||
    fastNormCode v78 v0 x y == code ||
    fastNormCode v78 v1 x y == code ||
    fastNormCode v77 v0 x y == code ||
    fastNormCode v77 v1 x y == code

/-- 16-bit code of `cfgA`. -/
def codeA : Nat := pack4 10 10 12 12
/-- 16-bit code of `cfgB`. -/
def codeB : Nat := pack4 7 7 11 11
/-- 16-bit code of `cfgC`. -/
def codeC : Nat := pack4 4 4 4 6
/-- 16-bit code of `cfgD`. -/
def codeD : Nat := pack4 3 3 6 6

/-- Check one monotone 4-tuple `(i0, i1, i2, i3)` of row indices (`0 ≤ i0 ≤ i1 ≤ i2 ≤ i3 < 14`).
-/
def checkMonoTuple (wTree : WTree WitnessEntry) (hTrie : HintTrie) (i0 i1 i2 i3 : Nat) : Bool :=
  let (a0, b0, x0, y0) := canonRow i0
  let (a1, b1, x1, y1) := canonRow i1
  let (a2, b2, x2, y2) := canonRow i2
  let (a3, b3, x3, y3) := canonRow i3
  let a := 27 * a0 + 9 * a1 + 3 * a2 + a3
  let b := 27 * b0 + 9 * b1 + 3 * b2 + b3
  let x := 27 * x0 + 9 * x1 + 3 * x2 + x3
  let y := 27 * y0 + 9 * y1 + 3 * y2 + y3
  let code := pack4 i0 i1 i2 i3
  if a != b && a != x && a != y && b != x && b != y && x != y &&
      fastNormCode a b x y == code then
    if code == codeA || code == codeB || code == codeC || code == codeD then true
    else
      let widx := hTrie.get 16 code
      match wTree.get widx with
      | none => false
      | some w => witnessCoversCode w code
  else true

/-- Check all monotone 4-tuples with fixed first row index `i0`. -/
def checkMonoForI0 (wTree : WTree WitnessEntry) (hTrie : HintTrie) (i0 : Nat) : Bool :=
  ((List.range 14).drop i0).all fun i1 ↦
    ((List.range 14).drop i1).all fun i2 ↦
      ((List.range 14).drop i2).all fun i3 ↦
        checkMonoTuple wTree hTrie i0 i1 i2 i3

end ComputableCheckers

end Papers.arxiv_2406_00401

end

public section

namespace Papers.arxiv_2406_00401

section PureSoundness

theorem Tri.get_set {α : Type*} (t : Tri α) (v : α) {d₁ d₂ : Nat}
    (h1 : d₁ < 3) (h2 : d₂ < 3) :
    (t.set v d₁).get d₂ = if d₁ = d₂ then v else t.get d₂ := by
  interval_cases d₁ <;> interval_cases d₂ <;> rfl

private lemma tri_get_const {α : Type*} (b : α) (x : Nat) :
    (Tri.mk b b b).get x = b := by
  cases x with
  | zero => rfl
  | succ x => cases x <;> rfl

theorem Trie4.get_empty (v : Nat) : Trie4.empty.get v = false := by
  simp only [Trie4.get, Trie4.empty, tri_get_const]

theorem Trie4.get_set (t : Trie4) {v₁ v₂ : Nat} (h1 : v₁ < 81) (h2 : v₂ < 81) :
    (t.set v₁).get v₂ = (decide (v₁ = v₂) || t.get v₂) := by
  simp only [Trie4.get, Trie4.set]
  have h01 : v₁ / 27 < 3 := by omega
  have h02 : v₂ / 27 < 3 := by omega
  have h11 : (v₁ / 9) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h12 : (v₂ / 9) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h21 : (v₁ / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h22 : (v₂ / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h31 : v₁ % 3 < 3 := Nat.mod_lt _ (by decide)
  have h32 : v₂ % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [Tri.get_set _ _ h01 h02]
  by_cases d0 : v₁ / 27 = v₂ / 27
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h d0).elim), Tri.get_set _ _ h11 h12]
    by_cases d1 : (v₁ / 9) % 3 = (v₂ / 9) % 3
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h d1).elim), Tri.get_set _ _ h21 h22]
      by_cases d2 : (v₁ / 3) % 3 = (v₂ / 3) % 3
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h d2).elim), Tri.get_set _ _ h31 h32]
        by_cases d3 : v₁ % 3 = v₂ % 3
        · have heq : v₁ = v₂ := by omega
          simp [heq]
        · have hne : v₁ ≠ v₂ := by omega
          simp [d0, d1, d2, d3, hne]
      · have hne : v₁ ≠ v₂ := by omega
        simp [d0, d1, d2, hne]
    · have hne : v₁ ≠ v₂ := by omega
      simp [d0, d1, hne]
  · have hne : v₁ ≠ v₂ := by omega
    simp [d0, hne]

theorem WTree.all_get {α : Type*} {p : α → Bool} {t : WTree α}
    (hall : t.all p = true) {idx : Nat} {a : α} (hget : t.get idx = some a) :
    p a = true := by
  induction t generalizing idx with
  | empty => simp [WTree.get] at hget
  | leaf b =>
    simp only [WTree.get, Option.some.injEq] at hget
    subst hget
    simpa [WTree.all] using hall
  | node l r ihl ihr =>
    simp only [WTree.all, Bool.and_eq_true] at hall
    simp only [WTree.get] at hget
    split_ifs at hget
    · exact ihl hall.1 hget
    · exact ihr hall.2 hget

@[simp] theorem WTree.all_empty {α : Type*} (p : α → Bool) :
    (WTree.empty : WTree α).all p = true := by rfl

@[simp] theorem WTree.all_leaf {α : Type*} (p : α → Bool) (a : α) :
    (WTree.leaf a).all p = p a := by rfl

@[simp] theorem WTree.all_node {α : Type*} (p : α → Bool) (l r : WTree α) :
    (WTree.node l r).all p = (l.all p && r.all p) := by rfl

theorem stepEdge_lt {cur m : Nat} (hcur : cur < 81) :
    (stepEdge cur m).1 < 81 ∧ (stepEdge cur m).2 < 81 := by
  simp only [stepEdge]
  rcases Nat.lt_trichotomy (m / 2) 1 with h0 | h1 | hgt
  · have hm0 : m / 2 = 0 := by omega
    rw [hm0]; dsimp only [coordStride]
    cases hbit : m % 2 <;> simp <;> omega
  · rw [h1]; dsimp only [coordStride]
    cases hbit : m % 2 <;> simp <;> omega
  · by_cases h2 : m / 2 = 2
    · rw [h2]; dsimp only [coordStride]
      cases hbit : m % 2 <;> simp <;> omega
    · obtain ⟨k, hk⟩ : ∃ k, m / 2 = k + 3 := ⟨m / 2 - 3, by omega⟩
      rw [hk]; dsimp only [coordStride]
      cases hbit : m % 2 <;> simp <;> omega

theorem walkCheck_add (n₁ n₂ cur m : Nat) (t : Trie4) :
    walkCheck (n₁ + n₂) cur m t =
      match walkCheck n₁ cur m t with
      | none => none
      | some (c1, t1) => walkCheck n₂ c1 (m / 2 ^ (3 * n₁)) t1 := by
  induction n₁ generalizing cur m t with
  | zero => simp [walkCheck]
  | succ k ih =>
    rw [Nat.succ_add, walkCheck, walkCheck]
    dsimp only
    split_ifs with h1 h2
    · rfl
    · rfl
    · rw [ih]
      have hdiv : (m / 8) / 2 ^ (3 * k) = m / 2 ^ (3 * (k + 1)) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_add, mul_one, pow_add, mul_comm (2 ^ (3 * k)) (2 ^ 3)]
        rfl
      rw [hdiv]

theorem walkCheck39_eq (cur m : Nat) (t : Trie4) :
    walkCheck39 cur m t = walkCheck 39 cur m t := by
  rw [walkCheck39]
  have h1 := walkCheck_add 13 26 cur m t
  rw [show (13 + 26 : Nat) = 39 by rfl] at h1
  rw [h1]
  cases h13 : walkCheck 13 cur m t with
  | none => rfl
  | some p =>
    rcases p with ⟨c1, t1⟩
    have h2 := walkCheck_add 13 13 c1 (m / 2 ^ 39) t1
    rw [show (13 + 13 : Nat) = 26 by rfl] at h2
    simp only [show 3 * 13 = 39 by rfl] at h2 ⊢
    rw [h2]
    cases h26 : walkCheck 13 c1 (m / 2 ^ 39) t1 with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨c2, t2⟩
      simp only [Nat.div_div_eq_div_mul]
      rw [show 2 ^ 39 * 2 ^ 39 = 2 ^ 78 by decide]

theorem fastWalkEnds_add (n₁ n₂ p cur m : Nat) :
    fastWalkEnds (n₁ + n₂) p cur m =
      let r := fastWalkEnds n₁ p cur m
      fastWalkEnds n₂ r.1 r.2 (m / 2 ^ (3 * n₁)) := by
  induction n₁ generalizing p cur m with
  | zero => simp [fastWalkEnds]
  | succ k ih =>
    rw [Nat.succ_add, fastWalkEnds, fastWalkEnds]
    dsimp only
    rw [ih]
    have hdiv : (m / 8) / 2 ^ (3 * k) = m / 2 ^ (3 * (k + 1)) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_add, mul_one, pow_add, mul_comm (2 ^ (3 * k)) (2 ^ 3)]
      rfl
    rw [hdiv]

theorem fastWalkEnds39_eq (cur m : Nat) :
    fastWalkEnds39 cur m = fastWalkEnds 39 0 cur m := by
  rw [fastWalkEnds39]
  have h1 := fastWalkEnds_add 13 26 0 cur m
  rw [show (13 + 26 : Nat) = 39 by rfl, show 3 * 13 = 39 by rfl] at h1
  have h2 := fastWalkEnds_add 13 13 (fastWalkEnds 13 0 cur m).1
    (fastWalkEnds 13 0 cur m).2 (m / 2 ^ 39)
  rw [show (13 + 13 : Nat) = 26 by rfl, show 3 * 13 = 39 by rfl] at h2
  dsimp only at h1 h2
  rw [h1, h2]
  simp only [Nat.div_div_eq_div_mul]
  rw [show 2 ^ 39 * 2 ^ 39 = 2 ^ 78 by decide]

theorem walkCheck_to_walkSpec :
    ∀ (n cur m : Nat) (t : Trie4) (cEnd : Nat) (t' : Trie4),
      walkCheck n cur m t = some (cEnd, t') →
      ∃ vs : List Nat, walkSpec n cur m t = some (vs, t') ∧
        vs.getLast? = some cEnd := by
  intro n
  induction n with
  | zero =>
    intro cur m t cEnd t' h
    simp only [walkCheck, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hce, rfl⟩
    subst hce
    exact ⟨[cur], rfl, rfl⟩
  | succ k ih =>
    intro cur m t cEnd t' h
    simp only [walkCheck] at h
    split_ifs at h with h1 h2
    obtain ⟨vs, hws, hlast⟩ := ih _ (m / 8) _ cEnd t' h
    refine ⟨cur :: (stepEdge cur (m % 8)).1 :: vs, ?_, ?_⟩
    · simp only [walkSpec, h1, Bool.false_eq_true, ↓reduceIte, h2, hws]
    · cases vs with
      | nil => simp at hlast
      | cons v vs' => simpa [List.getLast?] using hlast

private lemma walkSpec_succ_eq_some {k cur m : Nat} {t : Trie4} {vs : List Nat} {t' : Trie4}
    (hws : walkSpec (k + 1) cur m t = some (vs, t')) :
    let u1 := (stepEdge cur (m % 8)).1
    let u2 := (stepEdge cur (m % 8)).2
    t.get u1 = false ∧ (t.set u1).get u2 = false ∧
      ∃ tail, walkSpec k u2 (m / 8) ((t.set u1).set u2) = some (tail, t') ∧
        vs = cur :: u1 :: tail := by
  simp only [walkSpec] at hws
  split_ifs at hws with h1 h2
  cases hsub : walkSpec k (stepEdge cur (m % 8)).2 (m / 8)
      ((t.set (stepEdge cur (m % 8)).1).set (stepEdge cur (m % 8)).2) with
  | none => rw [hsub] at hws; simp at hws
  | some p =>
    rw [hsub] at hws
    simp only [Option.some.injEq, Prod.mk.injEq] at hws
    rcases hws with ⟨rfl, rfl⟩
    exact ⟨Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, p.1, hsub, rfl⟩

theorem walkSpec_props :
    ∀ (n cur m : Nat) (t : Trie4) (vs : List Nat) (t' : Trie4),
      cur < 81 → t.get cur = true →
      walkSpec n cur m t = some (vs, t') →
      vs.length = 2 * n + 1 ∧
        vs.head? = some cur ∧
        (∃ tail, vs = cur :: tail ∧ ∀ v ∈ tail, v < 81 ∧ t.get v = false) ∧
        vs.Nodup ∧
        (∀ v < 81, t'.get v = true ↔ t.get v = true ∨ v ∈ vs) := by
  intro n
  induction n with
  | zero =>
    intro cur m t vs t' hcur ht hws
    simp only [walkSpec, Option.some.injEq, Prod.mk.injEq] at hws
    rcases hws with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ⟨[], rfl, fun _ h ↦ by simp at h⟩, List.nodup_singleton _, ?_⟩
    intro v _
    simp only [List.mem_singleton]
    exact ⟨fun h ↦ Or.inl h, by rintro (h | rfl) <;> assumption⟩
  | succ k ih =>
    intro cur m t vs t' hcur ht hws
    obtain ⟨hu1_false, hu2_t1_false, rest, hsub, rfl⟩ := walkSpec_succ_eq_some hws
    have hlt1 : (stepEdge cur (m % 8)).1 < 81 := (stepEdge_lt hcur).1
    have hlt2 : (stepEdge cur (m % 8)).2 < 81 := (stepEdge_lt hcur).2
    let u1 := (stepEdge cur (m % 8)).1
    let u2 := (stepEdge cur (m % 8)).2
    let t1 := t.set u1
    let t2 := t1.set u2
    have ht1u1 : t1.get u1 = true := by
      rw [show t1 = t.set u1 from rfl, Trie4.get_set t hlt1 hlt1]; simp
    have ht2u2 : t2.get u2 = true := by
      rw [show t2 = t1.set u2 from rfl, Trie4.get_set t1 hlt2 hlt2]; simp
    have ht2u1 : t2.get u1 = true := by
      rw [show t2 = t1.set u2 from rfl, Trie4.get_set t1 hlt2 hlt1, ht1u1]; simp
    obtain ⟨hlen, hhead, ⟨restTail, hrestEq, hrestProp⟩, hnodup, ht'⟩ :=
      ih u2 (m / 8) t2 rest t' hlt2 ht2u2 hsub
    have hu1_ne_u2 : u1 ≠ u2 := by
      intro heq
      have : t1.get u2 = true := by rw [← heq]; exact ht1u1
      rw [hu2_t1_false] at this
      contradiction
    have hu2_false : t.get u2 = false := by
      have h' : (t.set u1).get u2 = false := hu2_t1_false
      rw [Trie4.get_set t hlt1 hlt2] at h'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
      exact h'.2
    have hcur_ne_u1 : cur ≠ u1 := by
      intro heq; rw [heq, hu1_false] at ht; contradiction
    have hcur_ne_u2 : cur ≠ u2 := by
      intro heq; rw [heq, hu2_false] at ht; contradiction
    have hu1_notin : u1 ∉ rest := by
      rw [hrestEq, List.mem_cons]
      rintro (heq | hmem)
      · exact hu1_ne_u2 heq
      · have := (hrestProp u1 hmem).2
        rw [ht2u1] at this; contradiction
    have hcur_notin : cur ∉ u1 :: rest := by
      rw [List.mem_cons]
      rintro (heq | hmem)
      · exact hcur_ne_u1 heq
      · rw [hrestEq, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · exact hcur_ne_u2 heq
        · have h2f := (hrestProp cur hmem').2
          have ht2cur : t2.get cur = true := by
            rw [show t2 = t1.set u2 from rfl, Trie4.get_set t1 hlt2 hcur,
              show t1 = t.set u1 from rfl, Trie4.get_set t hlt1 hcur, ht]
            simp
          rw [ht2cur] at h2f; contradiction
    refine ⟨by simp only [List.length_cons, hlen]; omega, rfl, ⟨u1 :: rest, rfl, ?_⟩, ?_, ?_⟩
    · intro v hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hmem
      · exact ⟨hlt1, hu1_false⟩
      · rw [hrestEq, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact ⟨hlt2, hu2_false⟩
        · obtain ⟨hvlt, hvf⟩ := hrestProp v hmem'
          refine ⟨hvlt, ?_⟩
          rw [show t2 = t1.set u2 from rfl, Trie4.get_set t1 hlt2 hvlt,
            show t1 = t.set u1 from rfl, Trie4.get_set t hlt1 hvlt] at hvf
          simp only [Bool.or_eq_false_iff] at hvf
          exact hvf.2.2
    · exact List.nodup_cons.mpr ⟨hcur_notin, List.nodup_cons.mpr ⟨hu1_notin, hnodup⟩⟩
    · intro v hv
      rw [ht' v hv]
      rw [show t2 = t1.set u2 from rfl, Trie4.get_set t1 hlt2 hv,
        show t1 = t.set u1 from rfl, Trie4.get_set t hlt1 hv]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc]
      have h_u2_in : u2 ∈ rest := by rw [hrestEq]; exact List.mem_cons_self
      constructor
      · rintro (hvu2 | hvu1 | htv | hvp)
        · exact Or.inr (Or.inr (Or.inr (hvu2 ▸ h_u2_in)))
        · exact Or.inr (Or.inr (Or.inl hvu1.symm))
        · exact Or.inl htv
        · exact Or.inr (Or.inr (Or.inr hvp))
      · rintro (htv | hvc | hvu1 | hvp)
        · exact Or.inr (Or.inr (Or.inl htv))
        · exact Or.inr (Or.inr (Or.inl (hvc ▸ ht)))
        · exact Or.inr (Or.inl hvu1.symm)
        · exact Or.inr (Or.inr (Or.inr hvp))

theorem walkSpec_fastEnds (n p cur m : Nat) (t : Trie4) (vs : List Nat) (t' : Trie4)
    (hn : 0 < n) (hws : walkSpec n cur m t = some (vs, t')) :
    vs[1]? = some (stepEdge cur (m % 8)).1 ∧
      vs[2 * n - 1]? = some (fastWalkEnds n p cur m).1 ∧
      vs[2 * n]? = some (fastWalkEnds n p cur m).2 := by
  induction n generalizing p cur m t vs t' with
  | zero => omega
  | succ k ih =>
    obtain ⟨_, _, rest, hsub, rfl⟩ := walkSpec_succ_eq_some hws
    cases k with
    | zero =>
      simp only [walkSpec, Option.some.injEq] at hsub
      rcases hsub with ⟨rfl, _⟩
      simp [fastWalkEnds]
    | succ k' =>
      obtain ⟨_, ih1, ih2⟩ := ih (stepEdge cur (m % 8)).1
        (stepEdge cur (m % 8)).2 (m / 8) _ rest t' (Nat.succ_pos _) hsub
      refine ⟨rfl, ?_, ?_⟩
      · have heq : 2 * (k' + 2) - 1 = 2 * (k' + 1) - 1 + 2 := by omega
        rw [heq]
        simpa [fastWalkEnds] using ih1
      · have heq : 2 * (k' + 2) = 2 * (k' + 1) + 2 := by omega
        rw [heq]
        simpa [fastWalkEnds] using ih2

private lemma walkSpec_head? (n cur m : Nat) (t : Trie4) (vs : List Nat) (t' : Trie4)
    (hws : walkSpec n cur m t = some (vs, t')) : vs.head? = some cur := by
  cases n with
  | zero =>
    simp only [walkSpec, Option.some.injEq, Prod.mk.injEq] at hws
    rcases hws with ⟨rfl, _⟩; rfl
  | succ k =>
    obtain ⟨_, _, _, _, rfl⟩ := walkSpec_succ_eq_some hws
    rfl

theorem walkSpec_edge_step :
    ∀ (n cur m : Nat) (t : Trie4) (vs : List Nat) (t' : Trie4) (j : Nat),
      j < n → walkSpec n cur m t = some (vs, t') →
      ∃ u₀ u₁ u₂,
        vs[2 * j]? = some u₀ ∧
        vs[2 * j + 1]? = some u₁ ∧
        vs[2 * j + 2]? = some u₂ ∧
        (u₁, u₂) = stepEdge u₀ ((m / 2 ^ (3 * j)) % 8) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ k ih =>
    intro cur m t vs t' j hj hws
    obtain ⟨_, _, rest, hsub, rfl⟩ := walkSpec_succ_eq_some hws
    cases j with
    | zero =>
      refine ⟨cur, (stepEdge cur (m % 8)).1, (stepEdge cur (m % 8)).2, rfl, rfl, ?_, by simp⟩
      have hhd := walkSpec_head? k _ _ _ rest t' hsub
      cases hpair : rest with
      | nil => simp [hpair] at hhd
      | cons v vs' =>
        simp only [hpair, List.head?_cons, Option.some.injEq] at hhd
        subst hhd; rfl
    | succ j' =>
      obtain ⟨u₀, u₁, u₂, h0, h1', h2', hstep⟩ :=
        ih (stepEdge cur (m % 8)).2 (m / 8) _ rest t' j' (by omega) hsub
      refine ⟨u₀, u₁, u₂, ?_, ?_, ?_, ?_⟩
      · simpa [show 2 * (j' + 1) = 2 * j' + 2 by omega] using h0
      · simpa [show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega] using h1'
      · simpa [show 2 * (j' + 1) + 2 = (2 * j' + 2) + 2 by omega] using h2'
      · have hdiv : (m / 8) / 2 ^ (3 * j') = m / 2 ^ (3 * (j' + 1)) := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_add, mul_one, pow_add,
            mul_comm (2 ^ (3 * j')) (2 ^ 3)]
          rfl
        rwa [hdiv] at hstep

theorem sort4_perm_count (x0 x1 x2 x3 v : Nat) :
    let (s0, s1, s2, s3) := sort4 x0 x1 x2 x3
    (if s0 < v then 1 else 0) + (if s1 < v then 1 else 0) +
      (if s2 < v then 1 else 0) + (if s3 < v then 1 else 0) =
    (if x0 < v then 1 else 0) + (if x1 < v then 1 else 0) +
      (if x2 < v then 1 else 0) + (if x3 < v then 1 else 0) := by
  simp only [sort4, cmpSwap]
  split_ifs <;> omega

theorem sort4_mono (x0 x1 x2 x3 : Nat) :
    let (s0, s1, s2, s3) := sort4 x0 x1 x2 x3
    s0 ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ s3 := by
  simp only [sort4, cmpSwap]
  split_ifs <;> omega

private lemma mem_drop_range14 {k r : Nat} (hkr : k ≤ r) (hr : r < 14) :
    r ∈ (List.range 14).drop k := by
  have hlen : r - k < ((List.range 14).drop k).length := by
    rw [List.length_drop, List.length_range]; omega
  have hget : ((List.range 14).drop k)[r - k] = r := by
    rw [List.getElem_drop, List.getElem_range]
    omega
  exact hget ▸ List.getElem_mem hlen

theorem checkMonoTuple_of_all (wTree : WTree WitnessEntry) (hTrie : HintTrie)
    (hall : (List.range 14).all (checkMonoForI0 wTree hTrie) = true)
    {i0 i1 i2 i3 : Nat} (h01 : i0 ≤ i1) (h12 : i1 ≤ i2) (h23 : i2 ≤ i3) (h3 : i3 < 14) :
    checkMonoTuple wTree hTrie i0 i1 i2 i3 = true := by
  have h0 : i0 ∈ List.range 14 := List.mem_range.mpr (by omega)
  have hf0 := List.all_eq_true.mp hall i0 h0
  rw [checkMonoForI0, List.all_eq_true] at hf0
  have hf1 := hf0 i1 (mem_drop_range14 h01 (by omega))
  rw [List.all_eq_true] at hf1
  have hf2 := hf1 i2 (mem_drop_range14 h12 (by omega))
  rw [List.all_eq_true] at hf2
  exact hf2 i3 (mem_drop_range14 h23 h3)

lemma coordStride_zero : coordStride 0 = 27 := by rfl
lemma coordStride_one : coordStride 1 = 9 := by rfl
lemma coordStride_two : coordStride 2 = 3 := by rfl
lemma coordStride_three_add (k : Nat) : coordStride (k + 3) = 1 := by rfl

lemma stepEdge_def (cur m : Nat) :
    stepEdge cur m =
      let dir := m / 2
      let bit := m % 2
      let s := coordStride dir
      let digit := (cur / s) % 3
      let base := cur - digit * s
      let d1 := match bit with | 0 => (digit + 1) % 3 | _ => (digit + 2) % 3
      let d2 := match bit with | 0 => (digit + 2) % 3 | _ => (digit + 1) % 3
      (base + d1 * s, base + d2 * s) := by rfl

lemma witnessValid_def (v0 v1 v77 v78 x y moves : Nat) :
    witnessValid (v0, v1, v77, v78, x, y, moves) =
      if !(v0 < 81 && x < 81 && y < 81 && x != y) then false
      else if v1 != (stepEdge v0 (moves % 8)).1 then false
      else if (v77, v78) != fastWalkEnds39 v0 moves then false
      else
        match walkCheck39 v0 moves (Trie4.empty.set v0) with
        | none => false
        | some (_, t') => !(t'.get x) && !(t'.get y) := by rfl

lemma pack4_def (p0 p1 p2 p3 : Nat) :
    pack4 p0 p1 p2 p3 = ((p0 * 16 + p1) * 16 + p2) * 16 + p3 := by rfl

lemma fastHalfCode_def (a b x y : Nat) :
    fastHalfCode a b x y =
      let k0 := ftIdx (a / 27) (b / 27) (x / 27) (y / 27)
      let k1 := ftIdx ((a / 9) % 3) ((b / 9) % 3) ((x / 9) % 3) ((y / 9) % 3)
      let k2 := ftIdx ((a / 3) % 3) ((b / 3) % 3) ((x / 3) % 3) ((y / 3) % 3)
      let k3 := ftIdx (a % 3) (b % 3) (x % 3) (y % 3)
      let (s0, s1, s2, s3) := sort4 k0 k1 k2 k3
      pack4 s0 s1 s2 s3 := by rfl

lemma fastNormCode_def (a b x y : Nat) :
    fastNormCode a b x y = min (fastHalfCode a b x y) (fastHalfCode a b y x) := by rfl

lemma witnessCoversCode_def (v0 v1 v77 v78 x y moves code : Nat) :
    witnessCoversCode (v0, v1, v77, v78, x, y, moves) code =
      (fastNormCode v0 v78 x y == code ||
        fastNormCode v1 v78 x y == code ||
        fastNormCode v0 v77 x y == code ||
        fastNormCode v1 v77 x y == code ||
        fastNormCode v78 v0 x y == code ||
        fastNormCode v78 v1 x y == code ||
        fastNormCode v77 v0 x y == code ||
        fastNormCode v77 v1 x y == code) := by rfl

lemma codeA_def : codeA = pack4 10 10 12 12 := by rfl
lemma codeB_def : codeB = pack4 7 7 11 11 := by rfl
lemma codeC_def : codeC = pack4 4 4 4 6 := by rfl
lemma codeD_def : codeD = pack4 3 3 6 6 := by rfl

lemma canonRow_lt3 (idx : Nat) :
    (canonRow idx).1 < 3 ∧ (canonRow idx).2.1 < 3 ∧
      (canonRow idx).2.2.1 < 3 ∧ (canonRow idx).2.2.2 < 3 := by
  rcases Nat.lt_or_ge idx 14 with h | h
  · interval_cases idx <;> decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    change 0 < 3 ∧ 1 < 3 ∧ 2 < 3 ∧ 2 < 3
    decide

lemma checkMonoTuple_def (wTree : WTree WitnessEntry) (hTrie : HintTrie)
    (i0 i1 i2 i3 : Nat) :
    checkMonoTuple wTree hTrie i0 i1 i2 i3 =
      let (a0, b0, x0, y0) := canonRow i0
      let (a1, b1, x1, y1) := canonRow i1
      let (a2, b2, x2, y2) := canonRow i2
      let (a3, b3, x3, y3) := canonRow i3
      let a := 27 * a0 + 9 * a1 + 3 * a2 + a3
      let b := 27 * b0 + 9 * b1 + 3 * b2 + b3
      let x := 27 * x0 + 9 * x1 + 3 * x2 + x3
      let y := 27 * y0 + 9 * y1 + 3 * y2 + y3
      let code := pack4 i0 i1 i2 i3
      if a != b && a != x && a != y && b != x && b != y && x != y &&
          fastNormCode a b x y == code then
        if code == codeA || code == codeB || code == codeC || code == codeD then true
        else
          let widx := hTrie.get 16 code
          match wTree.get widx with
          | none => false
          | some w => witnessCoversCode w code
      else true := by rfl

end PureSoundness

end Papers.arxiv_2406_00401
