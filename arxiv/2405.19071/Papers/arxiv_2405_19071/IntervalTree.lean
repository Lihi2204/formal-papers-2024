module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Granularity-`14` Ceiling-Interval Strategy Tables

This module formalizes under standard Lean axioms the binary search tree verifier, `14`-bit offline
packing reachability mask transitions, certified strategy tables `ceilingTree4` and `ceilingTree6`,
and discrete transition-closure lemmas used to construct the `5 / 4`-competitive two-algorithm
mixture in Lhomme, Catusse, and Brauner (`arXiv:2405.19071v1`).

## Main declarations

* `Papers.arxiv_2405_19071.CeilingBST`, `Papers.arxiv_2405_19071.checkNode4`,
  `Papers.arxiv_2405_19071.checkNode6`: binary search tree lookup and transition verifiers for
  canonical `4`-tuple and `6`-tuple ceiling-load states at granularity `14`.
* `Papers.arxiv_2405_19071.ceilingTree4`, `Papers.arxiv_2405_19071.ceilingTree6`,
  `Papers.arxiv_2405_19071.ceilingTree4_ok`, `Papers.arxiv_2405_19071.ceilingTree6_ok`,
  `Papers.arxiv_2405_19071.ceilingTree6_contains_root`: certified strategy tables and boolean
  inductive-closure certificates (`u0 + v0 ≤ 35`, where `35 / (2 * 14) = 5 / 4`).
* `Papers.arxiv_2405_19071.tree_inv_implies_cap_aux`,
  `Papers.arxiv_2405_19071.checkNode4_step_ok`, `Papers.arxiv_2405_19071.checkNode6_step_ok`:
  soundness of certified node lookups and one-step ceiling transitions.

## Source correspondence

* Section 4.2 (`source_2.tex`, lines 672–775): ceiling-interval load abstraction, canonical symmetry
  reduction at mixing weight `p = 1 / 2`, partial-information `4`-tuple pruning, and dynamic
  programming offline feasibility check.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_19071


/-- Natural-key binary search tree storing packed `28`-bit move tables. -/
inductive CeilingBST : Type where
  /-- Empty binary search tree. -/
  | nil : CeilingBST
  /-- Internal node with `key`, packed move table `mvs`, and left/right children `l`, `r`. -/
  | node (key mvs : ℕ) (l r : CeilingBST) : CeilingBST

/-- Binary search lookup returning `some mvs` when `k` matches a node key along the search path. -/
def CeilingBST.lookup : CeilingBST → ℕ → Option ℕ
  | .nil, _ => none
  | .node key mvs l r, k =>
    match Nat.ble key k with
    | false => l.lookup k
    | true =>
      match Nat.ble k key with
      | true => some mvs
      | false => r.lookup k

/-- Boolean membership lookup in a `CeilingBST`. -/
def CeilingBST.contains : CeilingBST → ℕ → Bool
  | .nil, _ => false
  | .node key _ l r, k =>
    match Nat.ble key k with
    | false => l.contains k
    | true =>
      match Nat.ble k key with
      | true => true
      | false => r.contains k

/-- Universal boolean check over every `(key, mvs)` node stored in a `CeilingBST`. -/
def CeilingBST.allNodes (p : ℕ → ℕ → Bool) : CeilingBST → Bool
  | .nil => true
  | .node key mvs l r => p key mvs && l.allNodes p && r.allNodes p

/-- `contains` agrees with `Option.isSome` of `lookup` on every `CeilingBST`. -/
theorem CeilingBST.contains_eq_isSome_lookup (t : CeilingBST) (k : ℕ) :
    t.contains k = (t.lookup k).isSome := by
  induction t with
  | nil => rfl
  | node key _ l r ihl ihr =>
    simp only [CeilingBST.contains, CeilingBST.lookup]
    cases Nat.ble key k
    · exact ihl
    · cases Nat.ble k key
      · exact ihr
      · rfl

/-- Every key-value pair returned by `lookup` satisfies any predicate verified by `allNodes`. -/
theorem CeilingBST.allNodes_of_lookup {p : ℕ → ℕ → Bool} {t : CeilingBST}
    (ht : t.allNodes p = true) {k mvs : ℕ} (hl : t.lookup k = some mvs) :
    p k mvs = true := by
  induction t with
  | nil => simp [CeilingBST.lookup] at hl
  | node key m l r ihl ihr =>
    simp only [CeilingBST.allNodes, Bool.and_eq_true] at ht
    simp only [CeilingBST.lookup] at hl
    cases h1 : Nat.ble key k
    · rw [h1] at hl
      exact ihl ht.1.2 hl
    · rw [h1] at hl
      cases h2 : Nat.ble k key
      · rw [h2] at hl
        exact ihr ht.2 hl
      · rw [h2] at hl
        have hk : k = key := Nat.le_antisymm (Nat.ble_eq.mp h2) (Nat.ble_eq.mp h1)
        have hm : m = mvs := Option.some.inj hl
        rw [hk, ← hm]
        exact ht.1.1

/-- Primitive boolean-branching maximum of two natural numbers. -/
def maxB (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

/-- Primitive boolean-branching minimum of two natural numbers. -/
def minB (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

/-- Non-increasing pair `(max x y, min x y)` of two natural numbers. -/
def sort2 (x y : ℕ) : ℕ × ℕ :=
  match Nat.ble y x with | true => (x, y) | false => (y, x)

/-- Lexicographic `≤` comparison on pairs of natural numbers. -/
def lexLe (p q : ℕ × ℕ) : Bool :=
  match Nat.ble q.1 p.1 with
  | false => true
  | true => Nat.beq p.1 q.1 && Nat.ble p.2 q.2

/-- Canonical symmetry-reduced `4`-tuple of two bin-ceiling pairs under `p = 1 / 2`. -/
def canon4 (a0 a1 b0 b1 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let pa := sort2 a0 a1
  let pb := sort2 b0 b1
  match lexLe pb pa with
  | true => (pa.1, pa.2, pb.1, pb.2)
  | false => (pb.1, pb.2, pa.1, pa.2)

/-- Partial-information `4`-tuple ceiling-interval consistency filter. -/
def valid4Pos (a0 a1 b0 b1 : ℕ) : Bool :=
  Nat.ble 1 (a0 + a1) && Nat.ble 1 (b0 + b1) &&
    Nat.ble (maxB ((a0 - 1) + (a1 - 1)) ((b0 - 1) + (b1 - 1)) + 1)
      (minB 28 (minB (a0 + a1) (b0 + b1)))

/-- Ceiling-interval consistency filter incorporating cumulative floor weight `sumw`. -/
def valid6Pos (a0 a1 b0 b1 sumw : ℕ) : Bool :=
  Nat.ble 1 (a0 + a1) && Nat.ble 1 (b0 + b1) &&
    Nat.ble (maxB sumw (maxB ((a0 - 1) + (a1 - 1)) ((b0 - 1) + (b1 - 1))) + 1)
      (minB 28 (minB (a0 + a1) (b0 + b1)))

/-- Tests bit `s` of a natural-number bitmask `mask`. -/
def hasBit (mask s : ℕ) : Bool :=
  Nat.beq ((mask / 2 ^ s) % 2) 1

/-- Recursive `k`-bit subset-sum transition mask constructor. -/
def buildMaskAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | s + 1, sumw2, mask, w =>
    let rest := buildMaskAux s sumw2 mask w
    let okRange := Nat.ble sumw2 26 && Nat.ble (sumw2 - 13) s
    let okBit := hasBit mask s || (Nat.ble w s && hasBit mask (s - w))
    match okRange && okBit with
    | true => rest + 2 ^ s
    | false => rest

/-- Updates the `14`-bit offline bin-`0` floor-weight reachability mask after item floor `w`. -/
def nextMask (sumw mask w : ℕ) : ℕ :=
  buildMaskAux 14 (sumw + w) mask w

/-- Possible post-placement ceiling-load pairs when placing ceiling `c` via move `mv`. -/
def stepPair (x0 x1 c mv : ℕ) : List (ℕ × ℕ) :=
  match Nat.beq mv 0 with
  | true =>
    match Nat.beq x0 0 with
    | true => [(c, x1)]
    | false => [(x0 + c - 1, x1), (x0 + c, x1)]
  | false =>
    match Nat.beq x1 0 with
    | true => [(x0, c)]
    | false => [(x0, x1 + c - 1), (x0, x1 + c)]

/-- Packs a `4`-tuple `(u0, u1, v0, v1)` (`< 64` each) into a `24`-bit natural key. -/
def pack4 (u0 u1 v0 v1 : ℕ) : ℕ :=
  u0 * 262144 + u1 * 4096 + v0 * 64 + v1

/-- Unpacks a `24`-bit natural key into `(u0, u1, v0, v1)`. -/
def unpack4 (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (k / 262144, (k / 4096) % 64, (k / 64) % 64, k % 64)

/-- Packs `(u0, u1, v0, v1, sumw, mask)` into a `43`-bit natural key. -/
def pack6 (u0 u1 v0 v1 sumw mask : ℕ) : ℕ :=
  u0 * 137438953472 + u1 * 2147483648 + v0 * 33554432 +
    v1 * 524288 + sumw * 16384 + mask

/-- Unpacks a `43`-bit natural key into `(u0, u1, v0, v1, sumw, mask)`. -/
def unpack6 (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (k / 137438953472, (k / 2147483648) % 64, (k / 33554432) % 64,
   (k / 524288) % 64, (k / 16384) % 32, k % 16384)

/-- Extracts the pair of bin-placement moves `(m1, m2) ∈ {0, 1}²` for item ceiling `c`. -/
def getMoveAt (mvs c : ℕ) : ℕ × ℕ :=
  let mv := (mvs / 4 ^ (c - 1)) % 4
  (mv / 2, mv % 2)

/-- Enumeration `[1, ..., 14]` of positive granularity-`14` item ceilings. -/
def cList14 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

/-- Certifies that a `4`-tuple node satisfies `u0 + v0 ≤ 35` and closes all valid transitions. -/
def checkNode4 (t4 : CeilingBST) (key mvs : ℕ) : Bool :=
  let (u0, u1, v0, v1) := unpack4 key
  Nat.ble (u0 + v0) 35 && Nat.ble u1 u0 && Nat.ble v1 v0 &&
    cList14.all fun c ↦
      let (m1, m2) := getMoveAt mvs c
      (stepPair u0 u1 c m1).all fun p1 ↦
        (stepPair v0 v1 c m2).all fun p2 ↦
          match valid4Pos p1.1 p1.2 p2.1 p2.2 with
          | true =>
            let nc := canon4 p1.1 p1.2 p2.1 p2.2
            t4.contains (pack4 nc.1 nc.2.1 nc.2.2.1 nc.2.2.2)
          | false => true

/-- Single-item transition check for a `6`-tuple node under updated bitmask `nmask`. -/
def checkNode6Item (t4 t6 : CeilingBST) (u0 u1 v0 v1 sumw mvs c nmask : ℕ) : Bool :=
  match Nat.beq nmask 0 with
  | true => true
  | false =>
    let nsumw := sumw + (c - 1)
    let (m1, m2) := getMoveAt mvs c
    (stepPair u0 u1 c m1).all fun p1 ↦
      (stepPair v0 v1 c m2).all fun p2 ↦
        match valid6Pos p1.1 p1.2 p2.1 p2.2 nsumw with
        | true =>
          let nc := canon4 p1.1 p1.2 p2.1 p2.2
          t4.contains (pack4 nc.1 nc.2.1 nc.2.2.1 nc.2.2.2) ||
            t6.contains (pack6 nc.1 nc.2.1 nc.2.2.1 nc.2.2.2 nsumw nmask)
        | false => true

/-- Certifies that a `6`-tuple node satisfies `u0 + v0 ≤ 35` and closes all feasible transitions. -/
def checkNode6 (t4 t6 : CeilingBST) (key mvs : ℕ) : Bool :=
  let (u0, u1, v0, v1, sumw, mask) := unpack6 key
  Nat.ble (u0 + v0) 35 && Nat.ble u1 u0 && Nat.ble v1 v0 &&
    cList14.all fun c ↦
      checkNode6Item t4 t6 u0 u1 v0 v1 sumw mvs c (nextMask sumw mask (c - 1))

/-! ### Certified Granularity-`14` Strategy Tables -/

private abbrev z : CeilingBST := .nil
private abbrev lf (k m : ℕ) : CeilingBST := .node k m .nil .nil
private abbrev nd (k m : ℕ) (l r : CeilingBST) : CeilingBST := .node k m l r

private def sub4_0 : CeilingBST :=
  (nd 0x241183 0xe900015 (nd 0x1c2143 0xe400155 (nd 0x182144 0xa000555 (nd 0x180103 0xa000550
  (nd 0x142142 0xf001555 (nd 0x140140 0xf00155c (lf 0x100100 0xc005550) z) (lf 0x143142
  0x5002aaa)) (nd 0x182142 0x9000555 (nd 0x181181 0xfc00555 (lf 0x180180 0xfc00557) z) (lf
  0x182143 0xd000555))) (nd 0x1c0182 0xa800155 (nd 0x1c0104 0xa000000 (nd 0x1c0103 0xa000150
  (lf 0x182181 0xd800aaa) z) (lf 0x1c0143 0xa800154)) (nd 0x1c1182 0xd400155 (lf 0x1c1181
  0xd400155) (lf 0x1c1183 0xe400155)))) (nd 0x201183 0xe500055 (nd 0x200144 0xe800000 (nd
  0x200104 0xa800000 (nd 0x1c2145 0xa800000 (lf 0x1c2144 0xe400155) z) (lf 0x200143
  0xa800054)) (nd 0x200183 0xaa00055 (lf 0x200182 0xaa00255) (lf 0x201182 0xa500155))) (nd
  0x240144 0xb900000 (nd 0x202145 0xa800000 (nd 0x202144 0xe800055 (lf 0x201184 0xe901555) z)
  (lf 0x202185 0xe900000)) (nd 0x240183 0xaa00015 (lf 0x240145 0xaa00000) (lf 0x240184
  0xea00000))))) (nd 0x2c01c5 0xfff0000 (nd 0x281184 0xfa40155 (nd 0x2421c5 0xfa40000 (nd
  0x242145 0xaa00000 (nd 0x241185 0xea40555 (lf 0x241184 0xed00555) z) (lf 0x242185
  0xea00000)) (nd 0x280185 0xba40000 (nd 0x280184 0xfa80000 (lf 0x280145 0xaa00000) z) (lf
  0x2801c4 0xffc0000))) (nd 0x282205 0xff50000 (nd 0x282185 0xea80000 (nd 0x281186 0xaa80000
  (lf 0x281185 0xba40155) z) (lf 0x2821c5 0xfe80000)) (nd 0x2c0186 0xaa80000 (lf 0x2c0185
  0xaa80000) (lf 0x2c01c4 0xfff0000)))) (nd 0x2c2244 0xfff8001 (nd 0x2c11c6 0xeab0000 (nd
  0x2c1185 0xaa80055 (nd 0x2c0204 0xfff0000 (lf 0x2c0203 0xffe0001) z) (lf 0x2c1186
  0xaa80000)) (nd 0x2c21c5 0xfa90000 (lf 0x2c1244 0xfff8055) (lf 0x2c2205 0xffe0000))) (nd
  0x300204 0xffac000 (nd 0x3001c5 0xfff0000 (nd 0x300186 0xaaa0000 (lf 0x2c2245 0xfffc000) z)
  (lf 0x3001c6 0xfffb800)) (nd 0x300243 0xffe8000 (lf 0x300205 0xffbc000) (lf 0x300244
  0xffec000))))))

private def sub4_1 : CeilingBST :=
  (nd 0x3092c9 0x3d400 (nd 0x302285 0xfffb000 (nd 0x3012c1 0xffff000 (nd 0x301206 0xffa8000
  (nd 0x301186 0xaaa0000 (nd 0x300300 0xffffc00 (lf 0x3002c2 0xfffe000) z) (lf 0x3011c6
  0xfea0000)) (nd 0x301245 0xffef015 (nd 0x301244 0xffec015 (lf 0x301243 0xffe8015) z) (lf
  0x301283 0xfffa002))) (nd 0x302244 0xfff8000 (nd 0x301301 0xffffc00 (nd 0x3012c3 0xfffe000
  (lf 0x3012c2 0xfffe000) z) (lf 0x302205 0xffe8000)) (nd 0x302283 0xfffa000 (lf 0x302245
  0xffff000) (lf 0x302284 0xfffa000)))) (nd 0x3072c8 0x3f9002 (nd 0x302302 0xffff400 (nd
  0x3022c4 0xfffe000 (nd 0x3022c3 0xfffe800 (lf 0x3022c2 0xfffe800) z) (lf 0x302301
  0xffffc00)) (nd 0x306306 0xfff400 (lf 0x303302 0xffff400) (lf 0x3072c7 0x3f951c))) (nd
  0x3082c9 0xfa954 (nd 0x307307 0x3fd50c (nd 0x307306 0x3f5400 (lf 0x3072c9 0xf9000) z) (lf
  0x3082c8 0xfd540)) (nd 0x308307 0xf5400 (lf 0x3082ca 0x3a000) (lf 0x308308 0xff540))))) (nd
  0x340245 0xffef000 (nd 0x30b2cb 0x2000 (nd 0x30a2ca 0xe000 (nd 0x309308 0x3d400 (nd 0x3092cb
  0xa000 (lf 0x3092ca 0x3e000) z) (lf 0x309309 0x3d400)) (nd 0x30a309 0xd400 (lf 0x30a2cb
  0xa000) (lf 0x30a30a 0xf400))) (nd 0x3401c6 0xfaa8000 (nd 0x30c30b 0x0 (nd 0x30b30b 0x1400
  (lf 0x30b30a 0x1400) z) (lf 0x30c30c 0x0)) (nd 0x340206 0xffbe800 (lf 0x340205 0xffac000)
  (lf 0x340244 0xffff000)))) (nd 0x341244 0xffff005 (nd 0x340302 0xfffe800 (nd 0x3402c2
  0xfffa800 (nd 0x340284 0xffea000 (lf 0x340283 0xffea000) z) (lf 0x3402c3 0xfffa800)) (nd
  0x3411c6 0xfaa8000 (lf 0x340340 0xffffd00) (lf 0x341206 0xfeac000))) (nd 0x3412c3 0xfffa800
  (nd 0x341283 0xfffa000 (nd 0x341246 0xffefa05 (lf 0x341245 0xffef005) z) (lf 0x3412c2
  0xfffa800)) (nd 0x341302 0xfffe800 (lf 0x341301 0xffffc00) (lf 0x341303 0xfffe800))))))

private def sub4_2 : CeilingBST :=
  (nd 0x3492cb 0xa800 (nd 0x34728a 0xaa000 (nd 0x342341 0xffff500 (nd 0x3422c4 0xffffc00 (nd
  0x342285 0xffea000 (nd 0x342284 0xffff000 (lf 0x342245 0xfffbc00) z) (lf 0x3422c3
  0xfffe800)) (nd 0x342303 0xfffe900 (nd 0x342302 0xfffea00 (lf 0x3422c5 0xfffa800) z) (lf
  0x342304 0xfffec00))) (nd 0x346307 0x3fe800 (nd 0x345345 0xfffd03 (nd 0x343342 0xffff500 (lf
  0x342342 0xffff500) z) (lf 0x346306 0x3fe800)) (nd 0x346346 0x3ff700 (lf 0x346345 0x3ff500)
  (lf 0x347289 0xea000)))) (nd 0x3482c9 0x3a540 (nd 0x347309 0x3a400 (nd 0x347307 0xfd54e (nd
  0x3472ca 0x3fc00 (lf 0x3472c9 0xfa954) z) (lf 0x347308 0xf9400)) (nd 0x347347 0xffd43 (lf
  0x347346 0xff500) (lf 0x34828a 0x2a800))) (nd 0x34830a 0xfc00 (nd 0x348308 0x3f550 (nd
  0x3482cb 0xa800 (lf 0x3482ca 0x2fc00) z) (lf 0x348309 0x3e954)) (nd 0x348348 0x3f550 (lf
  0x348347 0x3d500) (lf 0x3492ca 0xa400))))) (nd 0x34c34c 0x0 (nd 0x34a30c 0x800 (nd 0x349349
  0xf500 (nd 0x34930b 0x2800 (nd 0x34930a 0xb400 (lf 0x349309 0xe500) z) (lf 0x349348 0xd500))
  (nd 0x34a30a 0x2400 (lf 0x34a2cb 0x2800) (lf 0x34a30b 0x2800))) (nd 0x34b34a 0x500 (nd
  0x34b30b 0x400 (nd 0x34a34a 0x1f00 (lf 0x34a349 0x3a00) z) (lf 0x34b30c 0x0)) (nd 0x34c30c
  0x0 (lf 0x34b34b 0x500) (lf 0x34c34b 0x0)))) (nd 0x3802c4 0xffea800 (nd 0x380246 0xfeaa000
  (nd 0x380206 0xffae800 (nd 0x34d34d 0x0 (lf 0x34d34c 0x0) z) (lf 0x380245 0xfeaa000)) (nd
  0x380285 0xffaa800 (lf 0x380284 0xffab800) (lf 0x3802c3 0xffea800))) (nd 0x381206 0xfaaa000
  (nd 0x380342 0xfffee00 (nd 0x380303 0xfffaa00 (lf 0x380302 0xfffae00) z) (lf 0x380380
  0xffffd40)) (nd 0x381246 0xffefa01 (lf 0x381245 0xffff001) (lf 0x381247 0xfeafa01))))))

private def sub4_3 : CeilingBST :=
  (nd 0x387308 0x3a500 (nd 0x383382 0x3fff540 (nd 0x3822c5 0xffea800 (nd 0x381342 0xfffee00
  (nd 0x381303 0xfffaa00 (nd 0x381302 0xfffea00 (lf 0x3812c3 0xffea800) z) (lf 0x381341
  0xffffd00)) (nd 0x382285 0xffaa800 (nd 0x381381 0xfffff40 (lf 0x381343 0xfffea00) z) (lf
  0x3822c4 0xffeac00))) (nd 0x382343 0xfffe940 (nd 0x382305 0x3ffaa00 (nd 0x382304 0xfffff00
  (lf 0x382303 0xfffea00) z) (lf 0x382342 0xffff940)) (nd 0x382381 0xfffff40 (lf 0x382344
  0x3fffd00) (lf 0x382382 0xffff740)))) (nd 0x386346 0xff900 (nd 0x385385 0x3ff540 (nd
  0x385347 0xfe900 (nd 0x385346 0x3fe902 (lf 0x384384 0xffff4f) z) (lf 0x385384 0x3ff541)) (nd
  0x386308 0xfaa04 (lf 0x386307 0xfaa00) (lf 0x386309 0x2a500))) (nd 0x38728a 0x2a800 (nd
  0x386385 0xff540 (nd 0x386348 0x3e900 (lf 0x386347 0xfe900) z) (lf 0x386386 0xff740)) (nd
  0x3872ca 0x3fa00 (lf 0x3872c9 0x2a840) (lf 0x3872cb 0xa800))))) (nd 0x3892cb 0x2800 (nd
  0x3882cb 0xa800 (nd 0x387349 0xa900 (nd 0x387347 0x3e900 (nd 0x38730a 0xfd00 (lf 0x387309
  0x2a954) z) (lf 0x387348 0x3e900)) (nd 0x387387 0x3fd50 (lf 0x387386 0x3f540) (lf 0x3882ca
  0xfd00))) (nd 0x388349 0xa954 (nd 0x38830b 0x2900 (nd 0x38830a 0xfe00 (lf 0x388309 0xa950)
  z) (lf 0x388348 0xf554)) (nd 0x388387 0xf540 (lf 0x38834a 0x3f00) (lf 0x388388 0xf554))))
  (nd 0x38a30b 0x900 (nd 0x38934a 0x3d00 (nd 0x38930c 0xa00 (nd 0x38930b 0x2900 (lf 0x38930a
  0x3d00) z) (lf 0x389349 0x2540)) (nd 0x389388 0x1540 (lf 0x38934b 0x900) (lf 0x389389
  0x1540))) (nd 0x38a389 0xa80 (nd 0x38a34b 0x600 (nd 0x38a34a 0xf00 (lf 0x38a30c 0xa00) z)
  (lf 0x38a34c 0x100)) (nd 0x38b30c 0x0 (lf 0x38a38a 0xfc0) (lf 0x38b34b 0x100))))))

private def sub4_4 : CeilingBST :=
  (nd 0x3c1343 0xfffff40 (nd 0x3c0304 0xfffeb00 (nd 0x38d38d 0x0 (nd 0x38c34d 0x0 (nd 0x38b38b
  0x140 (nd 0x38b38a 0x140 (lf 0x38b34d 0x0) z) (lf 0x38c34c 0x0)) (nd 0x38d34d 0x0 (nd
  0x38c38c 0x0 (lf 0x38c38b 0x0) z) (lf 0x38d38c 0x0))) (nd 0x3c0286 0xffaa800 (nd 0x3c0246
  0xfeaa800 (nd 0x38e38e 0x0 (lf 0x38e38d 0x0) z) (lf 0x3c0285 0xffaa800)) (nd 0x3c02c5
  0xfffaa00 (lf 0x3c02c4 0xfffab00) (lf 0x3c0303 0xffffe00)))) (nd 0x3c1286 0xffaa800 (nd
  0x3c1246 0xffff800 (nd 0x3c0382 0xffffe80 (nd 0x3c0343 0xffffe40 (lf 0x3c0342 0xffffe40) z)
  (lf 0x3c03c0 0xffffd50)) (nd 0x3c1248 0x3fbfeaa (lf 0x3c1247 0xffffaaa) (lf 0x3c1285
  0xffaa800))) (nd 0x3c1303 0xfffef00 (nd 0x3c12c5 0xffeaa00 (nd 0x3c12c4 0xfffaa00 (lf
  0x3c1287 0x3faaa80) z) (lf 0x3c12c6 0x3feaa00)) (nd 0x3c1305 0x3ffaa00 (lf 0x3c1304
  0xfffab00) (lf 0x3c1342 0xffffe40))))) (nd 0x3c2383 0x3fffd50 (nd 0x3c2288 0xfaa802 (nd
  0x3c13c1 0xfffff50 (nd 0x3c1382 0xffffe80 (nd 0x3c1381 0xffffd40 (lf 0x3c1344 0x3fffac0) z)
  (lf 0x3c1383 0x3ffff80)) (nd 0x3c2248 0x3eaaaaa (lf 0x3c2247 0x3faa800) (lf 0x3c2287
  0x3faa800))) (nd 0x3c2343 0x3ffff40 (nd 0x3c2304 0x3ffea00 (nd 0x3c22c7 0xfeaa00 (lf
  0x3c22c5 0x3feaa00) z) (lf 0x3c2305 0x3ffea00)) (nd 0x3c2345 0xfffa40 (lf 0x3c2344
  0x3ffff40) (lf 0x3c2382 0x3ffff90)))) (nd 0x3c3307 0x3faa00 (nd 0x3c3287 0xfea800 (nd
  0x3c23c2 0x3ffff50 (nd 0x3c23c1 0x3ffff50 (lf 0x3c2384 0xffff40) z) (lf 0x3c3248 0xeaa80a))
  (nd 0x3c32c7 0xfeaa00 (lf 0x3c3288 0xfaa802) (lf 0x3c32c8 0x3eaa00))) (nd 0x3c42c8 0x3eaa00
  (nd 0x3c428a 0xaa800 (nd 0x3c4288 0x3aa800 (lf 0x3c33c2 0xffffd0) z) (lf 0x3c42c7 0x3faa05))
  (nd 0x3c4308 0xfaa00 (lf 0x3c4307 0x3faa02) (lf 0x3c4347 0xfea40))))))

private def sub4_5 : CeilingBST :=
  (nd 0x3c7388 0xf940 (nd 0x3c630a 0xa900 (nd 0x3c5386 0xff940 (nd 0x3c5308 0xfaa02 (nd
  0x3c52ca 0x2a900 (nd 0x3c52c9 0xaaa00 (lf 0x3c52c8 0xeaa05) z) (lf 0x3c5307 0xfea00)) (nd
  0x3c5348 0x3ea40 (nd 0x3c5347 0xfea40 (lf 0x3c5309 0x2aa00) z) (lf 0x3c5385 0xffd40))) (nd
  0x3c62ca 0x2a900 (nd 0x3c53c5 0xfff50 (nd 0x3c53c4 0xffd50 (lf 0x3c5387 0x3f940) z) (lf
  0x3c628a 0x2a800)) (nd 0x3c6308 0x3aa05 (lf 0x3c62cb 0xaa00) (lf 0x3c6309 0x2aa00)))) (nd
  0x3c72ca 0xa900 (nd 0x3c6387 0x3f940 (nd 0x3c6349 0xaa40 (nd 0x3c6348 0x3ea42 (lf 0x3c6347
  0x3fa40) z) (lf 0x3c6386 0x3f940)) (nd 0x3c63c5 0x3fd50 (lf 0x3c6388 0xf940) (lf 0x3c63c6
  0x3fd50))) (nd 0x3c7348 0xea40 (nd 0x3c730a 0xfa40 (nd 0x3c7309 0xa910 (lf 0x3c72cb 0xaa00)
  z) (lf 0x3c730b 0x2a00)) (nd 0x3c734a 0x3e80 (lf 0x3c7349 0xaa94) (lf 0x3c7387 0xfd5c)))))
  (nd 0x3c934a 0xd40 (nd 0x3c834a 0x3e40 (nd 0x3c830a 0x3e40 (nd 0x3c73c7 0xfffc (nd 0x3c73c6
  0xfd50 (lf 0x3c7389 0x2940) z) (lf 0x3c82cb 0x2a00)) (nd 0x3c830c 0xa00 (lf 0x3c830b 0x2a00)
  (lf 0x3c8349 0x2954))) (nd 0x3c83c7 0x3d50 (nd 0x3c8389 0x2955 (nd 0x3c8388 0x3d55 (lf
  0x3c834b 0xa40) z) (lf 0x3c838a 0xf40)) (nd 0x3c930b 0xa00 (lf 0x3c83c8 0x3fff) (lf 0x3c930c
  0xa00)))) (nd 0x3ca34b 0x280 (nd 0x3c938b 0x140 (nd 0x3c9389 0x550 (nd 0x3c934c 0x240 (lf
  0x3c934b 0xa40) z) (lf 0x3c938a 0x540)) (nd 0x3c93c9 0x550 (lf 0x3c93c8 0x550) (lf 0x3ca30c
  0x200))) (nd 0x3ca38c 0x80 (nd 0x3ca38a 0x3c0 (nd 0x3ca34d 0x0 (lf 0x3ca34c 0x180) z) (lf
  0x3ca38b 0x280)) (nd 0x3ca3ca 0x3d0 (lf 0x3ca3c9 0x290) (lf 0x3cb34c 0x0))))))

private def sub4_6 : CeilingBST :=
  (nd 0x401306 0xffea80 (nd 0x400286 0x3feaa00 (nd 0x3cc3cb 0x0 (nd 0x3cb3cb 0x50 (nd 0x3cb38d
  0x0 (nd 0x3cb38c 0x0 (lf 0x3cb38b 0x40) z) (lf 0x3cb3ca 0x50)) (nd 0x3cc38d 0x0 (nd 0x3cc38c
  0x0 (lf 0x3cc34d 0x0) z) (lf 0x3cc38e 0x0))) (nd 0x3cd3cd 0x0 (nd 0x3cd38e 0x0 (nd 0x3cd38d
  0x0 (lf 0x3cc3cc 0x0) z) (lf 0x3cd3cc 0x0)) (nd 0x3ce3cd 0x0 (lf 0x3ce38e 0x0) (lf 0x3ce3ce
  0x0)))) (nd 0x4003c2 0x3ffff90 (nd 0x400343 0x3fffa80 (nd 0x400304 0x3ffea80 (nd 0x4002c6
  0x3ffaa00 (lf 0x4002c5 0x3ffaa00) z) (lf 0x400305 0x3ffeac0)) (nd 0x400382 0x3fffe90 (lf
  0x400344 0x3fffa80) (lf 0x400383 0x3fffeb0))) (nd 0x4012c6 0x3ffaa00 (nd 0x401287 0x3feaaba
  (nd 0x401286 0x3feaa00 (lf 0x400400 0x3ffffd4) z) (lf 0x4012c5 0x3ffaa00)) (nd 0x401304
  0x3ffea80 (lf 0x4012c7 0xffaaa0) (lf 0x401305 0x3ffea80))))) (nd 0x402345 0xfffa80 (nd
  0x4013c3 0xffff90 (nd 0x401383 0x3fffe90 (nd 0x401345 0xfffa80 (nd 0x401344 0x3fffa80 (lf
  0x401343 0x3fffa80) z) (lf 0x401382 0x3fffe50)) (nd 0x4013c1 0x3ffff50 (lf 0x401384
  0xfffea0) (lf 0x4013c2 0x3ffff90))) (nd 0x4022c8 0x3ffe00 (nd 0x402289 0x3eaaaa (nd 0x402287
  0xfeaa00 (lf 0x401401 0x3ffffd4) z) (lf 0x4022c7 0xffaa00)) (nd 0x402307 0x3fee80 (lf
  0x402305 0xffea80) (lf 0x402344 0xfffa80)))) (nd 0x402402 0xffffd4 (nd 0x4023c2 0xffff94 (nd
  0x402384 0xffff50 (nd 0x402383 0xfffe50 (lf 0x402346 0x3ffa80) z) (lf 0x402385 0x3ffe90))
  (nd 0x4023c4 0x3fffd0 (lf 0x4023c3 0xffff94) (lf 0x402401 0xffffd4))) (nd 0x4032c9 0xfaa80
  (nd 0x4032c7 0x3faa00 (nd 0x40328a 0xaaaaa (lf 0x403289 0x3eaaaa) z) (lf 0x4032c8 0x3ffe80))
  (nd 0x403308 0xfeaa0 (lf 0x403307 0x3feaa0) (lf 0x403346 0x3ffa94))))))

private def sub4_7 : CeilingBST :=
  (nd 0x405405 0x3ffd4 (nd 0x404403 0xfffd4 (nd 0x404308 0xfea80 (nd 0x404289 0xeaa00 (nd
  0x4033c5 0xfff90 (nd 0x403386 0xffe50 (lf 0x403385 0x3ffe50) z) (lf 0x403402 0x3fffd8)) (nd
  0x4042c9 0xfaa88 (nd 0x4042c8 0xfaa80 (lf 0x40428a 0xaaaaa) z) (lf 0x4042ca 0x2aaa0))) (nd
  0x404387 0x3fe50 (nd 0x404348 0x3fa80 (nd 0x404347 0xffa80 (lf 0x404309 0x3ea89) z) (lf
  0x404386 0xffe50)) (nd 0x4043c5 0xfff50 (lf 0x4043c4 0xfff50) (lf 0x4043c6 0x3ff50)))) (nd
  0x405348 0x3fa80 (nd 0x4052cb 0xaa00 (nd 0x4052c9 0x3aa00 (nd 0x40528a 0x2aa00 (lf 0x404404
  0xfffd4) z) (lf 0x4052ca 0x2aa00)) (nd 0x40530a 0xaa80 (lf 0x405309 0x3ea80) (lf 0x405347
  0x3fa80))) (nd 0x4053c5 0x3ff90 (nd 0x405387 0x3fe50 (nd 0x405386 0x3fe50 (lf 0x405349
  0xfa80) z) (lf 0x405388 0xfe50)) (nd 0x4053c7 0xff50 (lf 0x4053c6 0x3ff50) (lf 0x405404
  0x3ffd4))))) (nd 0x40730b 0x2a40 (nd 0x406388 0xfe50 (nd 0x40630b 0x2a40 (nd 0x406309 0xea80
  (nd 0x4062cb 0xaa00 (lf 0x4062ca 0xaa00) z) (lf 0x40630a 0xaa80)) (nd 0x40634a 0x2a80 (lf
  0x406349 0xfa80) (lf 0x406387 0xfe50))) (nd 0x406405 0xffd4 (nd 0x4063c7 0xff50 (nd 0x4063c6
  0xff50 (lf 0x406389 0x3e50) z) (lf 0x4063c8 0x3f50)) (nd 0x4072cb 0x2a00 (lf 0x406406
  0xffd4) (lf 0x40730a 0x2a40)))) (nd 0x4073c8 0x3f50 (nd 0x407388 0x3e50 (nd 0x40734a 0x2aa0
  (nd 0x407349 0x3a84 (lf 0x40730c 0xa80) z) (lf 0x40734b 0xa80)) (nd 0x40738a 0xaa0 (lf
  0x407389 0x3e95) (lf 0x4073c7 0x3ffc))) (nd 0x40830c 0xa80 (nd 0x407407 0x3fff (nd 0x407406
  0x3fd4 (lf 0x4073c9 0xf90) z) (lf 0x40830b 0xa80)) (nd 0x40834b 0xa80 (lf 0x40834a 0xa50)
  (lf 0x40834c 0x280))))))

private def sub4_8 : CeilingBST :=
  (nd 0x40b40a 0x14 (nd 0x409409 0x3d4 (nd 0x40934c 0x280 (nd 0x4083ca 0x2a0 (nd 0x4083c8
  0xf50 (nd 0x40838b 0x250 (lf 0x40838a 0xa50) z) (lf 0x4083c9 0xf50)) (nd 0x40930c 0x280 (nd
  0x408408 0xfd4 (lf 0x408407 0xfd4) z) (lf 0x40934b 0x240))) (nd 0x4093c9 0x154 (nd 0x40938b
  0x150 (nd 0x40938a 0x150 (lf 0x40934d 0x80) z) (lf 0x40938c 0x50)) (nd 0x4093cb 0x50 (lf
  0x4093ca 0x150) (lf 0x409408 0x3d4)))) (nd 0x40a409 0x54 (nd 0x40a38d 0x0 (nd 0x40a38b 0xa0
  (nd 0x40a34d 0x0 (lf 0x40a34c 0x40) z) (lf 0x40a38c 0xa0)) (nd 0x40a3cb 0xa0 (lf 0x40a3ca
  0xa0) (lf 0x40a3cc 0x20))) (nd 0x40b38e 0x0 (nd 0x40b38c 0x0 (nd 0x40b34d 0x0 (lf 0x40a40a
  0x54) z) (lf 0x40b38d 0x0)) (nd 0x40b3cc 0x0 (lf 0x40b3cb 0x10) (lf 0x40b3cd 0x0))))) (nd
  0x440383 0xffffb0 (nd 0x40d3cd 0x0 (nd 0x40c3cd 0x0 (nd 0x40c38e 0x0 (nd 0x40c38d 0x0 (lf
  0x40b40b 0x14) z) (lf 0x40c3cc 0x0)) (nd 0x40c40c 0x0 (nd 0x40c40b 0x0 (lf 0x40c3ce 0x0) z)
  (lf 0x40d38e 0x0))) (nd 0x440305 0xfffa80 (nd 0x40d40d 0x0 (nd 0x40d40c 0x0 (lf 0x40d3ce
  0x0) z) (lf 0x4402c6 0xffea80)) (nd 0x440344 0xfffea0 (lf 0x440306 0xfffa80) (lf 0x440345
  0xfffea0)))) (nd 0x441306 0xfffa80 (nd 0x440440 0xffffff (nd 0x4403c3 0xffffd4 (nd 0x4403c2
  0xffffd4 (lf 0x440384 0xffffa0) z) (lf 0x440402 0xfffff4)) (nd 0x4412c7 0xffeaaa (lf
  0x4412c6 0xffea80) (lf 0x441305 0xfffa80))) (nd 0x441383 0xffff90 (nd 0x441345 0xfffea0 (nd
  0x441344 0xfffea0 (lf 0x441307 0x3ffaa8) z) (lf 0x441346 0x3ffea0)) (nd 0x441385 0x3fffa0
  (lf 0x441384 0xffffa0) (lf 0x4413c2 0xffffd4))))))

private def sub4_9 : CeilingBST :=
  (nd 0x4433c4 0xfffd4 (nd 0x4423c5 0xfffe4 (nd 0x442308 0xffa80 (nd 0x441441 0xfffffd (nd
  0x441402 0xfffff4 (nd 0x441401 0xfffff4 (lf 0x4413c4 0x3fffe4) z) (lf 0x441403 0x3ffffc))
  (nd 0x4422c9 0xffabe (nd 0x4422c8 0x3feabe (lf 0x4422c7 0x3fea80) z) (lf 0x442307
  0x3ffeb0))) (nd 0x442385 0x3fff90 (nd 0x442347 0xffea0 (nd 0x442346 0x3ffea0 (lf 0x442345
  0x3ffea0) z) (lf 0x442384 0x3fff90)) (nd 0x4423c3 0x3fffe4 (lf 0x442386 0xfffa0) (lf
  0x4423c4 0x3ffff4)))) (nd 0x443307 0xffaa0 (nd 0x442442 0x3fffff (nd 0x442404 0xffff4 (nd
  0x442403 0x3ffff5 (lf 0x442402 0x3ffff5) z) (lf 0x442441 0x3ffffe)) (nd 0x4432c9 0xffaae (lf
  0x4432c8 0xfea80) (lf 0x4432ca 0x3eaaa))) (nd 0x443348 0x3fea8 (nd 0x443346 0xffea4 (nd
  0x443309 0x3fea0 (lf 0x443308 0xffaa0) z) (lf 0x443347 0xffea4)) (nd 0x443386 0xfff95 (lf
  0x443385 0xfff90) (lf 0x443387 0x3ffa4))))) (nd 0x444388 0xff90 (nd 0x4442ca 0x3eaaa (nd
  0x443405 0x3fff4 (nd 0x443403 0xffff4 (nd 0x4433c6 0x3ffd4 (lf 0x4433c5 0xfffd4) z) (lf
  0x443404 0xffff4)) (nd 0x443443 0xffffd (lf 0x443442 0xfffff) (lf 0x4442c9 0x3eaa0))) (nd
  0x444347 0x3fea0 (nd 0x444309 0x3fea1 (nd 0x444308 0x3fa80 (lf 0x4442cb 0xaaaa) z) (lf
  0x44430a 0xfaa8)) (nd 0x444386 0x3ff90 (lf 0x444348 0x3fea0) (lf 0x444387 0x3ff90)))) (nd
  0x4452ca 0xeaa8 (nd 0x444405 0x3fff4 (nd 0x4443c7 0xffd4 (nd 0x4443c6 0x3ffd4 (lf 0x4443c5
  0x3ffd4) z) (lf 0x444404 0x3fff4)) (nd 0x444443 0x3fffd (lf 0x444406 0xfff4) (lf 0x444444
  0x3fffd))) (nd 0x445348 0xfea0 (nd 0x44530a 0xfaa8 (nd 0x445309 0xfaa0 (lf 0x4452cb 0xaaaa)
  z) (lf 0x44530b 0x2a80)) (nd 0x44534a 0x3ea8 (lf 0x445349 0xfea0) (lf 0x445387 0xff90))))))

private def sub4_10 : CeilingBST :=
  (nd 0x4473c9 0xfd4 (nd 0x44638a 0xfa8 (nd 0x4462cb 0x2a80 (nd 0x445405 0xfff4 (nd 0x4453c7
  0xffd4 (nd 0x4453c6 0xffd4 (lf 0x445389 0x3f90) z) (lf 0x4453c8 0x3fd4)) (nd 0x445444 0xfffd
  (nd 0x445407 0x3ff4 (lf 0x445406 0xfff4) z) (lf 0x445445 0xfffd))) (nd 0x44634a 0x3ea8 (nd
  0x44630c 0xa80 (nd 0x44630b 0x2a80 (lf 0x44630a 0x3aa8) z) (lf 0x446349 0x3ea0)) (nd
  0x446388 0x3f90 (lf 0x44634b 0xaa0) (lf 0x446389 0x3fa0)))) (nd 0x44730b 0xa80 (nd 0x446407
  0x3ff4 (nd 0x4463c9 0xfd4 (nd 0x4463c8 0x3fd4 (lf 0x4463c7 0x3fd4) z) (lf 0x446406 0x3ff4))
  (nd 0x446445 0x3ffd (lf 0x446408 0xff4) (lf 0x446446 0x3ffd))) (nd 0x447389 0xf90 (nd
  0x44734b 0xaa0 (nd 0x44734a 0xea4 (lf 0x44730c 0xa80) z) (lf 0x44734c 0x2a0)) (nd 0x44738b
  0x290 (lf 0x44738a 0xfa4) (lf 0x4473c8 0xfd4))))) (nd 0x448409 0x3f4 (nd 0x44834c 0x290 (nd
  0x447446 0xffd (nd 0x447408 0xff4 (nd 0x447407 0xff4 (lf 0x4473ca 0x3e8) z) (lf 0x447409
  0x3f4)) (nd 0x44830c 0x280 (lf 0x447447 0xffd) (lf 0x44834b 0x290))) (nd 0x4483c9 0x3d4 (nd
  0x44838b 0x290 (nd 0x44838a 0x394 (lf 0x44834d 0xa0) z) (lf 0x44838c 0x90)) (nd 0x4483cb
  0x94 (lf 0x4483ca 0x3e8) (lf 0x448408 0x3f4)))) (nd 0x4493ca 0x54 (nd 0x44934d 0xa0 (nd
  0x448448 0x3fd (nd 0x448447 0x3fd (lf 0x44840a 0xf8) z) (lf 0x44934c 0x90)) (nd 0x44938c
  0x50 (lf 0x44938b 0x50) (lf 0x44938d 0x10))) (nd 0x44940b 0x24 (nd 0x449409 0xf4 (nd
  0x4493cc 0x14 (lf 0x4493cb 0x54) z) (lf 0x44940a 0xf4)) (nd 0x449449 0xfd (lf 0x449448 0xfd)
  (lf 0x44a34d 0x0))))))

private def sub4_11 : CeilingBST :=
  (nd 0x480442 0x3fffff (nd 0x44b44a 0x5 (nd 0x44a44a 0x3d (nd 0x44a3cd 0x0 (nd 0x44a3cb 0x28
  (nd 0x44a38e 0x0 (lf 0x44a38d 0x0) z) (lf 0x44a3cc 0x28)) (nd 0x44a40c 0x4 (nd 0x44a40b 0x14
  (lf 0x44a40a 0x14) z) (lf 0x44a449 0x3d))) (nd 0x44b3ce 0x0 (nd 0x44b3cc 0x0 (nd 0x44b38e
  0x0 (lf 0x44b38d 0x0) z) (lf 0x44b3cd 0x0)) (nd 0x44b40c 0x0 (lf 0x44b40b 0x4) (lf 0x44b40d
  0x0)))) (nd 0x480306 0x3ffea0 (nd 0x44c40c 0x0 (nd 0x44c3cd 0x0 (nd 0x44c38e 0x0 (lf
  0x44b44b 0x5) z) (lf 0x44c3ce 0x0)) (nd 0x44c44b 0x0 (lf 0x44c40d 0x0) (lf 0x44c44c 0x0)))
  (nd 0x4803c3 0x3ffff4 (nd 0x480384 0x3fffe4 (nd 0x480346 0x3fffa0 (lf 0x480345 0x3fffa0) z)
  (lf 0x480385 0x3fffe8)) (nd 0x480402 0x3ffffd (lf 0x4803c4 0x3ffff4) (lf 0x480403
  0x3ffffd))))) (nd 0x482307 0xffea0 (nd 0x4813c3 0x3ffff4 (nd 0x481347 0xfffaa (nd 0x481345
  0x3fffa0 (nd 0x481307 0x3ffeaa (lf 0x481306 0x3ffea0) z) (lf 0x481346 0x3fffa0)) (nd
  0x481385 0x3fffe8 (lf 0x481384 0x3fffe4) (lf 0x481386 0xfffe8))) (nd 0x481404 0xffffd (nd
  0x481402 0x3ffffd (nd 0x4813c5 0xffff8 (lf 0x4813c4 0x3ffff4) z) (lf 0x481403 0x3ffffd)) (nd
  0x481442 0x3fffff (lf 0x481441 0x3fffff) (lf 0x481443 0xfffff)))) (nd 0x4823c4 0xffff8 (nd
  0x482348 0x3ffa0 (nd 0x482346 0xfffa0 (nd 0x482309 0x3feaa (lf 0x482308 0xffeaa) z) (lf
  0x482347 0xfffa8)) (nd 0x482386 0xfffe4 (lf 0x482385 0xfffe4) (lf 0x482387 0x3ffe8))) (nd
  0x482405 0x3fffd (nd 0x482403 0xffffd (nd 0x4823c6 0x3fff4 (lf 0x4823c5 0xffff8) z) (lf
  0x482404 0xffffd)) (nd 0x482443 0xfffff (lf 0x482442 0xfffff) (lf 0x482444 0x3ffff))))))

private def sub4_12 : CeilingBST :=
  (nd 0x485349 0x3fa8 (nd 0x48430a 0xfeaa (nd 0x4833c6 0x3fff4 (nd 0x483349 0xffa8 (nd
  0x483347 0x3ffa8 (nd 0x48330a 0xfeaa (lf 0x483309 0x3feaa) z) (lf 0x483348 0x3ffa8)) (nd
  0x483388 0xffe9 (nd 0x483387 0x3ffe5 (lf 0x483386 0x3ffe5) z) (lf 0x4833c5 0x3fff4))) (nd
  0x483443 0x3ffff (nd 0x483405 0x3fffd (nd 0x483404 0x3fffd (lf 0x4833c7 0xfff4) z) (lf
  0x483406 0xfffd)) (nd 0x483445 0xffff (lf 0x483444 0x3ffff) (lf 0x484309 0xfea8)))) (nd
  0x4843c8 0x3ff4 (nd 0x484388 0xffea (nd 0x48434a 0x3faa (nd 0x484349 0xffa8 (lf 0x484348
  0xffa9) z) (lf 0x484387 0xffe4)) (nd 0x4843c6 0xfff4 (lf 0x484389 0x3fe8) (lf 0x4843c7
  0xfff4))) (nd 0x484445 0xffff (nd 0x484407 0x3ffd (nd 0x484406 0xfffd (lf 0x484405 0xfffd)
  z) (lf 0x484444 0xffff)) (nd 0x48530a 0x3eaa (lf 0x484446 0x3fff) (lf 0x48530b 0x3eaa)))))
  (nd 0x48634b 0xfa0 (nd 0x485406 0x3ffd (nd 0x48538a 0xfea (nd 0x485388 0x3fe9 (nd 0x48534b
  0xfa0 (lf 0x48534a 0x3faa) z) (lf 0x485389 0x3fe8)) (nd 0x4853c8 0x3ffa (lf 0x4853c7 0x3ff4)
  (lf 0x4853c9 0xff8))) (nd 0x485447 0xfff (nd 0x485445 0x3fff (nd 0x485408 0xffd (lf 0x485407
  0x3ffd) z) (lf 0x485446 0x3fff)) (nd 0x48630c 0xaaa (lf 0x48630b 0xea0) (lf 0x48634a
  0xfaa)))) (nd 0x486408 0xffe (nd 0x4863c8 0xff9 (nd 0x48638a 0xfea (nd 0x486389 0xfe8 (lf
  0x48634c 0x2a0) z) (lf 0x48638b 0x3e4)) (nd 0x4863ca 0x3fa (lf 0x4863c9 0xff8) (lf 0x486407
  0xffd))) (nd 0x48730c 0x2a0 (nd 0x486447 0xfff (nd 0x486446 0xfff (lf 0x486409 0x3fe) z) (lf
  0x486448 0x3ff)) (nd 0x48734c 0x2a0 (lf 0x48734b 0x3a0) (lf 0x48734d 0xa0))))))

private def sub4_13 : CeilingBST :=
  (nd 0x48944a 0x3f (nd 0x4883cc 0x24 (nd 0x487448 0x3ff (nd 0x4873cb 0xf4 (nd 0x4873c9 0x3f8
  (nd 0x48738c 0xa4 (lf 0x48738b 0x3e4) z) (lf 0x4873ca 0x3fa)) (nd 0x48740a 0xfe (nd 0x487409
  0x3fe (lf 0x487408 0x3fd) z) (lf 0x487447 0x3ff))) (nd 0x48838c 0xa4 (nd 0x48834d 0xa0 (nd
  0x48834c 0xa0 (lf 0x487449 0xff) z) (lf 0x48838b 0xe4)) (nd 0x4883ca 0xf9 (lf 0x48838d 0x24)
  (lf 0x4883cb 0xf9)))) (nd 0x48938d 0x14 (nd 0x488449 0xff (nd 0x48840b 0x3e (nd 0x48840a
  0xfe (lf 0x488409 0xfe) z) (lf 0x488448 0xff)) (nd 0x48934d 0x20 (lf 0x48844a 0x3f) (lf
  0x48938c 0x14))) (nd 0x48940a 0x3d (nd 0x4893cc 0x14 (nd 0x4893cb 0x14 (lf 0x48938e 0x0) z)
  (lf 0x4893cd 0x4)) (nd 0x48940c 0x9 (lf 0x48940b 0x3d) (lf 0x489449 0x3f))))) (nd 0x48b44b
  0x1 (nd 0x48a40d 0x0 (nd 0x48a3cd 0x0 (nd 0x48a38e 0x0 (nd 0x48a38d 0x0 (lf 0x48944b 0xf) z)
  (lf 0x48a3cc 0x8)) (nd 0x48a40b 0x5 (lf 0x48a3ce 0x0) (lf 0x48a40c 0x5))) (nd 0x48b3cd 0x0
  (nd 0x48a44c 0x2 (nd 0x48a44b 0xf (lf 0x48a44a 0xf) z) (lf 0x48b38e 0x0)) (nd 0x48b40c 0x0
  (lf 0x48b3ce 0x0) (lf 0x48b40d 0x0)))) (nd 0x4c0404 0xfffff (nd 0x4c0386 0xffff8 (nd
  0x4c0347 0xfffea (nd 0x4c0346 0xfffe8 (lf 0x48b44c 0x0) z) (lf 0x4c0385 0xffff8)) (nd
  0x4c03c5 0xffffd (lf 0x4c03c4 0xffffd) (lf 0x4c0403 0xfffff))) (nd 0x4c1387 0x3fffa (nd
  0x4c1385 0xffff8 (nd 0x4c1347 0xfffea (lf 0x4c1346 0xfffe8) z) (lf 0x4c1386 0xffff8)) (nd
  0x4c13c5 0xffffd (lf 0x4c13c4 0xffffd) (lf 0x4c13c6 0x3fffe))))))

private def sub4_14 : CeilingBST :=
  (nd 0x4c4408 0xfff (nd 0x4c3389 0x3ffa (nd 0x4c23c6 0x3fffd (nd 0x4c2349 0xffea (nd 0x4c2347
  0x3ffec (nd 0x4c1405 0x3ffff (lf 0x4c1404 0xfffff) z) (lf 0x4c2348 0x3ffea)) (nd 0x4c2388
  0xfff8 (nd 0x4c2387 0x3fffd (lf 0x4c2386 0x3fff8) z) (lf 0x4c23c5 0x3fffd))) (nd 0x4c3348
  0xffe8 (nd 0x4c2405 0x3ffff (nd 0x4c2404 0x3ffff (lf 0x4c23c7 0xfffd) z) (lf 0x4c2406
  0xffff)) (nd 0x4c3387 0xfffd (lf 0x4c3349 0xffea) (lf 0x4c3388 0xfffd)))) (nd 0x4c434b 0xfea
  (nd 0x4c3406 0xffff (nd 0x4c33c8 0x3ffd (nd 0x4c33c7 0xfffd (lf 0x4c33c6 0xfffd) z) (lf
  0x4c3405 0xffff)) (nd 0x4c4349 0x3fea (lf 0x4c3407 0x3fff) (lf 0x4c434a 0x3fea))) (nd
  0x4c43c8 0x3ffd (nd 0x4c438a 0xff8 (nd 0x4c4389 0x3ffa (lf 0x4c4388 0x3ff8) z) (lf 0x4c43c7
  0x3ffd)) (nd 0x4c4406 0x3fff (lf 0x4c43c9 0xffe) (lf 0x4c4407 0x3fff))))) (nd 0x4c638c 0xfa
  (nd 0x4c53ca 0x3fd (nd 0x4c538a 0xff8 (nd 0x4c534c 0x3ea (nd 0x4c534b 0xfea (lf 0x4c534a
  0xfe8) z) (lf 0x4c5389 0xffa)) (nd 0x4c53c8 0xffd (lf 0x4c538b 0x3f8) (lf 0x4c53c9 0xffe)))
  (nd 0x4c634c 0x3ea (nd 0x4c5409 0x3ff (nd 0x4c5408 0xfff (lf 0x4c5407 0xfff) z) (lf 0x4c634b
  0x3e8)) (nd 0x4c638a 0x3f8 (lf 0x4c634d 0xaa) (lf 0x4c638b 0x3f8)))) (nd 0x4c738b 0xf9 (nd
  0x4c6409 0x3ff (nd 0x4c63cb 0xfd (nd 0x4c63ca 0x3fd (lf 0x4c63c9 0x3fe) z) (lf 0x4c6408
  0x3ff)) (nd 0x4c734c 0xe8 (lf 0x4c640a 0xff) (lf 0x4c734d 0xaa))) (nd 0x4c73cc 0x3e (nd
  0x4c73ca 0xfd (nd 0x4c738d 0x28 (lf 0x4c738c 0xfa) z) (lf 0x4c73cb 0xfe)) (nd 0x4c740a 0xff
  (lf 0x4c7409 0xff) (lf 0x4c740b 0x3f))))))

private def sub4_15 : CeilingBST :=
  (nd 0x50338a 0xffe (nd 0x4ca3cd 0x0 (nd 0x4c938d 0x4 (nd 0x4c83cc 0x3e (nd 0x4c838e 0x8 (nd
  0x4c838d 0x28 (lf 0x4c838c 0x39) z) (lf 0x4c83cb 0x3e)) (nd 0x4c840b 0x3f (nd 0x4c840a 0x3f
  (lf 0x4c83cd 0x9) z) (lf 0x4c840c 0xf))) (nd 0x4c940b 0xf (nd 0x4c93cd 0x5 (nd 0x4c93cc 0x5
  (lf 0x4c938e 0x0) z) (lf 0x4c93ce 0x0)) (nd 0x4c940d 0x2 (lf 0x4c940c 0xf) (lf 0x4ca38e
  0x0)))) (nd 0x5013c6 0x3ffff (nd 0x5003c5 0x3ffff (nd 0x4ca40d 0x0 (nd 0x4ca40c 0x1 (lf
  0x4ca3ce 0x0) z) (lf 0x500386 0x3fffe)) (nd 0x501386 0x3fffe (lf 0x5003c6 0x3ffff) (lf
  0x5013c5 0x3ffff))) (nd 0x5023c7 0xffff (nd 0x502388 0xfffe (nd 0x502387 0xffff (lf 0x5013c7
  0xffff) z) (lf 0x5023c6 0xffff)) (nd 0x503388 0x3fff (lf 0x5023c8 0x3fff) (lf 0x503389
  0x3fff))))) (nd 0x50638d 0x3e (nd 0x5043ca 0x3ff (nd 0x50438a 0xffe (nd 0x5033c9 0xfff (nd
  0x5033c8 0x3fff (lf 0x5033c7 0x3fff) z) (lf 0x504389 0xffe)) (nd 0x5043c8 0xfff (lf 0x50438b
  0x3fe) (lf 0x5043c9 0xfff))) (nd 0x5053ca 0x3ff (nd 0x50538c 0xfe (nd 0x50538b 0x3fe (lf
  0x50538a 0x3fe) z) (lf 0x5053c9 0x3ff)) (nd 0x50638b 0xfe (lf 0x5053cb 0xff) (lf 0x50638c
  0xfe)))) (nd 0x5073cd 0xf (nd 0x50738d 0x3e (nd 0x5063cc 0x3f (nd 0x5063cb 0xff (lf 0x5063ca
  0xff) z) (lf 0x50738c 0x3e)) (nd 0x5073cb 0x3f (lf 0x50738e 0xa) (lf 0x5073cc 0x3f))) (nd
  0x5083ce 0x2 (nd 0x5083cc 0xf (nd 0x50838e 0xa (lf 0x50838d 0xe) z) (lf 0x5083cd 0xf)) (nd
  0x5093cd 0x1 (lf 0x50938e 0x0) (lf 0x5093ce 0x0))))))

/-- Certified `1,021`-node partial-information `4`-tuple strategy table at granularity `14`. -/
def ceilingTree4 : CeilingBST :=
  (.node 0x408389 0xe55
    (.node 0x38b34c 0x0
      (.node 0x341341 0xfffff00
        (.node 0x300283 0xfffa000
          sub4_0
          sub4_1)
        (.node 0x381286 0xffaa800
          sub4_2
          sub4_3))
      (.node 0x3cb34d 0x0
        (.node 0x3c4386 0xff940
          sub4_4
          sub4_5)
        (.node 0x403347 0xffaa0
          sub4_6
          sub4_7)))
    (.node 0x483308 0x3fea0
      (.node 0x445388 0xff90
        (.node 0x4413c3 0xffffd4
          sub4_8
          sub4_9)
        (.node 0x44a38c 0x20
          sub4_10
          sub4_11))
      (.node 0x4c1403 0xfffff
        (.node 0x48738a 0x3e5
          sub4_12
          sub4_13)
        (.node 0x4c834d 0x28
          sub4_14
          sub4_15))))

private def sub6_0 : CeilingBST :=
  (nd 0x12012020183 0xfff001c (nd 0x1001001c0c3 0xffc0054 (nd 0x6006004003 0x5540 (nd
  0x4004000001 0x700 (nd 0x2002000001 0xc00 (lf 0x1 0x0) z) (nd 0x6006000001 0x5540 (lf
  0x4004004003 0x30700) z)) (nd 0xe00e018041 0xff00150 (nd 0x6006008007 0x5540 (lf
  0x6006008005 0x5540) z) (nd 0x1001001c081 0xffc0050 (lf 0x10010018041 0xffc0054) z))) (nd
  0x120101201c7 0xff80254 (nd 0x1200e1a0145 0xff80010 (nd 0x1200e19c0c3 0xff80005 (lf
  0x1200e198041 0xff80005) z) (nd 0x1201011c0c3 0xff80294 (lf 0x1200e1a01c7 0xff80010) z)) (nd
  0x1201201c0c3 0xfff0017 (nd 0x1201201c081 0xfff001c (lf 0x12012018041 0xfff0017) z) (lf
  0x12012020101 0xfff000c)))) (nd 0x124924c0100 0x0 (nd 0x12112124303 0xfff0010 (nd
  0x12112098041 0xfff002a (nd 0x1209209c0c3 0xfff0015 (lf 0x12092098041 0xfff0015) z) (nd
  0x12112120183 0xfff0014 (lf 0x1211209c0c3 0xfff006a) z)) (nd 0x124924bc180 0x0 (nd
  0x124924b8140 0x0 (lf 0x12112124387 0xfff0014) z) (lf 0x124924bc3c0 0x0))) (nd 0x1401011c0c3
  0xffe0054 (nd 0x1400e19c0c3 0xff80005 (nd 0x1400e198041 0xff80005 (lf 0x124924c0380 0x0) z)
  (nd 0x1400e1a01c7 0xff80000 (lf 0x1400e1a0145 0xff80000) z)) (nd 0x140101a0145 0xffe0000 (nd
  0x1401019c081 0xffe0005 (lf 0x140101201c7 0xffe0054) z) (lf 0x140101a0183 0xffe0005)))))

private def sub6_1 : CeilingBST :=
  (nd 0x141121a4387 0xfffc004 (nd 0x14092118041 0xfff0005 (nd 0x1401401c081 0xfffc00f (nd
  0x140101a43cf 0xffe0004 (nd 0x140101a4387 0xffe0001 (lf 0x140101a4285 0xffe0000) z) (nd
  0x140121201c7 0xffe0017 (lf 0x1401211c0c3 0xffe0017) z)) (nd 0x14014024201 0xfffc000 (nd
  0x14014020183 0xfffc00f (lf 0x14014020101 0xfffc000) z) (nd 0x1409209c0c3 0xfff0005 (lf
  0x14092098041 0xfff0005) z))) (nd 0x1409409c081 0xfffc007 (nd 0x14092198041 0xfff0005 (nd
  0x140921201c7 0xfff0015 (lf 0x1409211c0c3 0xfff0015) z) (nd 0x140921a01c7 0xfff0155 (lf
  0x1409219c0c3 0xfff0005) z)) (nd 0x14112124303 0xffdc000 (nd 0x14112120183 0xfffc004 (lf
  0x140940a0183 0xfffc007) z) (lf 0x14112124387 0xfffc004)))) (nd 0x1419411c081 0xfffc00a (nd
  0x1411411c081 0xfffc005 (nd 0x1411222878f 0xfff0000 (nd 0x14112224387 0xfff0000 (lf
  0x141121a878f 0xfffc005) z) (nd 0x141140a0183 0xfffc005 (lf 0x1411409c081 0xfffc005) z)) (nd
  0x14114124387 0xfffc005 (nd 0x14114124303 0xfffc000 (lf 0x14114120183 0xfffc005) z) (lf
  0x14114128707 0xfffc000))) (nd 0x14414440280 0x1500 (nd 0x14414438080 0x1403 (nd
  0x14194124387 0xfffc00a (lf 0x14194120183 0xfffc00a) z) (nd 0x1441443c240 0xd403 (lf
  0x1441443c180 0x1400) z)) (nd 0x144924bc180 0x2 (nd 0x144924b8140 0x8000 (lf 0x144144406c0
  0xd400) z) (lf 0x144924bc3c0 0x8000)))))

private def sub6_2 : CeilingBST :=
  (nd 0x145144c0380 0x0 (nd 0x144944c0380 0x0 (nd 0x144944b8140 0x4001 (nd 0x1449443c180
  0x155f (nd 0x14494438080 0x156f (lf 0x144924c0380 0x0) z) (nd 0x144944b8080 0xf (lf
  0x1449443c240 0x5565) z)) (nd 0x144944bc3c0 0x4000 (nd 0x144944bc240 0xc000 (lf
  0x144944bc180 0x3) z) (nd 0x144944c0280 0x3003 (lf 0x144944c0100 0x0) z))) (nd 0x145144b8140
  0x4000 (nd 0x144944c4300 0x0 (nd 0x144944c07c0 0x4000 (lf 0x144944c06c0 0xc000) z) (nd
  0x145144b8080 0x5 (lf 0x144944c4780 0x0) z)) (nd 0x145144bc3c0 0x4000 (nd 0x145144bc240
  0x4000 (lf 0x145144bc180 0x1) z) (lf 0x145144c0280 0x1)))) (nd 0x14514548700 0x0 (nd
  0x14514540280 0x0 (nd 0x145144c4780 0x0 (nd 0x145144c07c0 0x4000 (lf 0x145144c06c0 0x4000)
  z) (nd 0x1451453c180 0x0 (lf 0x14514538080 0x0) z)) (nd 0x14514544780 0x0 (nd 0x14514544300
  0x0 (lf 0x14514540380 0x0) z) (lf 0x14514548200 0x0))) (nd 0x160121a43cf 0xfff8000 (nd
  0x160121a0145 0xffe8000 (nd 0x160121201c7 0xffe8007 (lf 0x1601211c0c3 0xffe8007) z) (nd
  0x160121a4285 0xfff8000 (lf 0x160121a01c7 0xffe8000) z)) (nd 0x16016024201 0xffff000 (nd
  0x16016020101 0xffff000 (lf 0x160121a878f 0xfff8000) z) (lf 0x16016024303 0xffff000)))))

private def sub6_3 : CeilingBST :=
  (nd 0x16114128707 0xfffe000 (nd 0x160921a43cf 0xfff8055 (nd 0x160921201c7 0xfff8005 (nd
  0x16016028707 0xffff000 (nd 0x16016028603 0xffff000 (lf 0x16016028505 0xffff000) z) (nd
  0x1609211c0c3 0xfff8005 (lf 0x16092118041 0xfff8005) z)) (nd 0x160921a0145 0xfff8055 (nd
  0x1609219c0c3 0xfff8055 (lf 0x16092198041 0xfff8055) z) (lf 0x160921a01c7 0xfff8055))) (nd
  0x161121a878f 0xfff8000 (nd 0x160941a0183 0xfff8000 (nd 0x16094124387 0xfff8001 (lf
  0x16094120183 0xfff8001) z) (nd 0x161121a4387 0xfffc000 (lf 0x160941a4387 0xfff8003) z)) (nd
  0x16114124303 0xfffe000 (nd 0x16114120183 0xfffa001 (lf 0x1611411c081 0xfffa001) z) (lf
  0x16114124387 0xfffe001)))) (nd 0x16116128707 0xfffd000 (nd 0x16114220183 0xfff8000 (nd
  0x161141a4387 0xfffe001 (nd 0x161141a0183 0xfffa001 (lf 0x1611419c081 0xfffa001) z) (nd
  0x1611421c081 0xfff8000 (lf 0x161141a878f 0xfffe001) z)) (nd 0x1611422cf9f 0xfffc000 (nd
  0x1611422878f 0xfffc000 (lf 0x16114224387 0xfffc000) z) (lf 0x16116124303 0xfffd000))) (nd
  0x163963c0540 0xfc10 (nd 0x163963bc240 0xfc10 (nd 0x163963b8140 0xfc10 (lf 0x1611612cf0f
  0xfffd000) z) (nd 0x163963c0440 0xff10 (lf 0x163963bc3c0 0xfc10) z)) (nd 0x1641443c180
  0x1500 (nd 0x163963c07c0 0xfc10 (lf 0x163963c06c0 0xfc10) z) (lf 0x16414440280 0x1500)))))

private def sub6_4 : CeilingBST :=
  (nd 0x1649453c3c0 0x8000 (nd 0x164944b8140 0x9001 (nd 0x16416440440 0xff00 (nd 0x1641643c180
  0x3f00 (nd 0x16414544fc0 0x8000 (lf 0x164145406c0 0x8000) z) (nd 0x16416440380 0x3f00 (lf
  0x16416440280 0x3f00) z)) (nd 0x16416444780 0x3f00 (nd 0x16416444480 0x3f00 (lf
  0x164164406c0 0xff00) z) (nd 0x16416444fc0 0xff00 (lf 0x16416444cc0 0xff00) z))) (nd
  0x164944c07c0 0x9000 (nd 0x164944c0100 0x0 (nd 0x164944bc3c0 0x9000 (lf 0x164944bc240
  0x9000) z) (nd 0x164944c06c0 0xd000 (lf 0x164944c0380 0x1000) z)) (nd 0x16494538140 0x8000
  (nd 0x164944c4780 0x1000 (lf 0x164944c4300 0x0) z) (lf 0x1649453c240 0x8000)))) (nd
  0x164964c0380 0x3000 (nd 0x16494548f80 0x0 (nd 0x164945407c0 0x8000 (nd 0x164945406c0 0x8000
  (lf 0x16494540380 0x0) z) (nd 0x16494544fc0 0x8000 (lf 0x16494544780 0x0) z)) (nd
  0x164964bc3c0 0xd000 (nd 0x164964bc240 0xd000 (lf 0x164964b8140 0xd000) z) (lf 0x164964c0100
  0x0))) (nd 0x164964c4480 0x3c00 (nd 0x164964c06c0 0xf000 (nd 0x164964c0540 0xd000 (lf
  0x164964c0440 0xf000) z) (nd 0x164964c4300 0xc00 (lf 0x164964c07c0 0xd000) z)) (nd
  0x164964c4fc0 0xd000 (nd 0x164964c4cc0 0xf000 (lf 0x164964c4780 0x3000) z) (lf 0x164964c8500
  0xc00)))))

private def sub6_5 : CeilingBST :=
  (nd 0x165164c8700 0x0 (nd 0x165164b8140 0xd000 (nd 0x16514540380 0x0 (nd 0x16514538080 0x0
  (nd 0x164964c8f80 0x1000 (lf 0x164964c8d80 0x3000) z) (nd 0x16514540280 0x0 (lf
  0x1651453c180 0x0) z)) (nd 0x16514548200 0x0 (nd 0x16514544780 0x0 (lf 0x16514544300 0x0) z)
  (lf 0x16514548700 0x0))) (nd 0x165164c06c0 0xd000 (nd 0x165164c0380 0x1000 (nd 0x165164bc3c0
  0xd000 (lf 0x165164bc240 0xd000) z) (nd 0x165164c0540 0xd000 (lf 0x165164c0440 0xd000) z))
  (nd 0x165164c4cc0 0xd000 (nd 0x165164c4780 0x1000 (lf 0x165164c07c0 0xd000) z) (lf
  0x165164c4fc0 0xd000)))) (nd 0x16516548700 0x0 (nd 0x16516544300 0x0 (nd 0x1651653c180
  0x1000 (nd 0x16516538080 0x1000 (lf 0x165164c8f80 0x1000) z) (nd 0x16516540380 0x1000 (lf
  0x16516540280 0x1000) z)) (nd 0x16516548200 0x0 (nd 0x16516544780 0x1000 (lf 0x16516544480
  0x3000) z) (lf 0x16516548500 0xc00))) (nd 0x16596540280 0x1000 (nd 0x1651654c600 0x300 (nd
  0x16516548f80 0x1000 (lf 0x16516548d80 0x3000) z) (nd 0x1659653c180 0x1000 (lf 0x1651654cf00
  0x0) z)) (nd 0x16596544780 0x1000 (nd 0x16596544300 0x0 (lf 0x16596540380 0x1000) z) (lf
  0x16596548700 0x0)))))

private def sub6_6 : CeilingBST :=
  (nd 0x1849453c3c0 0xa000 (nd 0x18094124387 0xfffa000 (nd 0x165965ccf00 0x0 (nd 0x165965c8500
  0x0 (nd 0x165965c4300 0x0 (lf 0x1659654cf00 0x0) z) (nd 0x165965cc600 0x0 (lf 0x165965c8700
  0x0) z)) (nd 0x165965d1500 0x0 (nd 0x165965d0e00 0x0 (lf 0x165965d0400 0x0) z) (nd
  0x18094120183 0xfffa000 (lf 0x165965d1f00 0x0) z))) (nd 0x18414548a80 0x2000 (nd
  0x18414544780 0x2000 (nd 0x184145406c0 0xa000 (lf 0x18414540280 0x2000) z) (nd 0x18414544fc0
  0xa000 (lf 0x18414544b40 0xa000) z)) (nd 0x18494538140 0xa000 (nd 0x18414549fc0 0xa000 (lf
  0x18414548f80 0x2000) z) (lf 0x1849453c240 0xa000)))) (nd 0x221944bc180 0x2faa (nd
  0x18494548f80 0x2000 (nd 0x184945407c0 0xa000 (nd 0x184945406c0 0xa000 (lf 0x18494540380
  0x2000) z) (nd 0x18494544fc0 0xa000 (lf 0x18494544780 0x2000) z)) (nd 0x221144c07c0 0xfff8
  (nd 0x221144c06c0 0xfffa (lf 0x221144bc3c0 0xfff8) z) (lf 0x221144c4fc0 0xfffa))) (nd
  0x221944c4780 0x2faa (nd 0x221944c0540 0xefa8 (nd 0x221944c0380 0x2faa (lf 0x221944bc240
  0xafaa) z) (nd 0x221944c07c0 0xafa8 (lf 0x221944c06c0 0xefaa) z)) (nd 0x2219453c240 0xaaaa
  (nd 0x221944c4fc0 0xefa8 (lf 0x221944c4b40 0xefaa) z) (lf 0x221945406c0 0xaaaa)))))

private def sub6_7 : CeilingBST :=
  (nd 0x241164c4300 0xaa8 (nd 0x2411643c180 0x3aaa (nd 0x241144bc3c0 0xfaaa (nd 0x222145406c0
  0xaaaa (nd 0x2221453c240 0xaaaa (lf 0x22194544fc0 0xaaaa) z) (nd 0x22214544fc0 0xaaaa (lf
  0x22214544b40 0xaaaa) z)) (nd 0x241144c4300 0xaa8 (nd 0x241144c07c0 0xfaaa (lf 0x241144c06c0
  0xfaaa) z) (lf 0x241144c4fc0 0xfaaa))) (nd 0x241164bc180 0x3aaa (nd 0x241164407c0 0xfaab (nd
  0x24116440380 0x3aaa (lf 0x2411643c3c0 0xfaaa) z) (nd 0x241164b8080 0x3aaa (lf 0x24116444fc0
  0xfaaa) z)) (nd 0x241164c06c0 0xfaaa (nd 0x241164c0380 0x3aaa (lf 0x241164bc3c0 0xfaaa) z)
  (lf 0x241164c07c0 0xfaaa)))) (nd 0x241964c4fc0 0xfeaa (nd 0x241964bc3c0 0xfeaa (nd
  0x2411653c180 0x3aaa (nd 0x24116538080 0x3aaa (lf 0x241164c4fc0 0xfaaa) z) (nd 0x241964bc180
  0x3eaa (lf 0x241964b8080 0x3eaa) z)) (nd 0x241964c06c0 0xfeaa (nd 0x241964c0540 0xfeaa (lf
  0x241964c0380 0x3eaa) z) (lf 0x241964c07c0 0xfeaa))) (nd 0x2421653c180 0x3aaa (nd
  0x24196538080 0x3aaa (nd 0x241964c9fc0 0xfeaa (lf 0x241964c8700 0xea8) z) (nd 0x24216538080
  0x3aaa (lf 0x2419653c180 0x3aaa) z)) (nd 0x261984c4300 0xfaa (nd 0x261184c4300 0xfaa (lf
  0x261164c4300 0xeaa) z) (lf 0x261984c8700 0xfaa)))))

/-- Certified `456`-node offline-mask `6`-tuple strategy table at granularity `14`. -/
def ceilingTree6 : CeilingBST :=
  (.node 0x164144406c0 0xd500
    (.node 0x144924c0100 0x0
      (.node 0x140101a01c7 0xffe0000
        sub6_0
        sub6_1)
      (.node 0x16016028401 0xffff000
        sub6_2
        sub6_3))
    (.node 0x16596548f80 0x1000
      (.node 0x164964c8700 0x0
        sub6_4
        sub6_5)
      (.node 0x22194544b40 0xaaaa
        sub6_6
        sub6_7)))

private theorem sub4_0_ok : sub4_0.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_1_ok : sub4_1.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_2_ok : sub4_2.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_3_ok : sub4_3.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_4_ok : sub4_4.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_5_ok : sub4_5.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_6_ok : sub4_6.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_7_ok : sub4_7.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_8_ok : sub4_8.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_9_ok : sub4_9.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_10_ok : sub4_10.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_11_ok : sub4_11.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_12_ok : sub4_12.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_13_ok : sub4_13.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_14_ok : sub4_14.allNodes (checkNode4 ceilingTree4) = true := by decide
private theorem sub4_15_ok : sub4_15.allNodes (checkNode4 ceilingTree4) = true := by decide

private theorem glue4_ok :
    (checkNode4 ceilingTree4 0x408389 0xe55 &&
     checkNode4 ceilingTree4 0x38b34c 0x0 &&
     checkNode4 ceilingTree4 0x341341 0xfffff00 &&
     checkNode4 ceilingTree4 0x300283 0xfffa000 &&
     checkNode4 ceilingTree4 0x381286 0xffaa800 &&
     checkNode4 ceilingTree4 0x3cb34d 0x0 &&
     checkNode4 ceilingTree4 0x3c4386 0xff940 &&
     checkNode4 ceilingTree4 0x403347 0xffaa0 &&
     checkNode4 ceilingTree4 0x483308 0x3fea0 &&
     checkNode4 ceilingTree4 0x445388 0xff90 &&
     checkNode4 ceilingTree4 0x4413c3 0xffffd4 &&
     checkNode4 ceilingTree4 0x44a38c 0x20 &&
     checkNode4 ceilingTree4 0x4c1403 0xfffff &&
     checkNode4 ceilingTree4 0x48738a 0x3e5 &&
     checkNode4 ceilingTree4 0x4c834d 0x28) = true := by
  decide

/-- Every node of `ceilingTree4` satisfies the closed `checkNode4` safety certificate. -/
theorem ceilingTree4_ok : ceilingTree4.allNodes (checkNode4 ceilingTree4) = true := by
  have h : ∀ p : ℕ → ℕ → Bool,
      sub4_0.allNodes p = true → sub4_1.allNodes p = true → sub4_2.allNodes p = true →
      sub4_3.allNodes p = true → sub4_4.allNodes p = true → sub4_5.allNodes p = true →
      sub4_6.allNodes p = true → sub4_7.allNodes p = true → sub4_8.allNodes p = true →
      sub4_9.allNodes p = true → sub4_10.allNodes p = true → sub4_11.allNodes p = true →
      sub4_12.allNodes p = true → sub4_13.allNodes p = true → sub4_14.allNodes p = true →
      sub4_15.allNodes p = true →
      (p 0x408389 0xe55 && p 0x38b34c 0x0 && p 0x341341 0xfffff00 &&
       p 0x300283 0xfffa000 && p 0x381286 0xffaa800 && p 0x3cb34d 0x0 &&
       p 0x3c4386 0xff940 && p 0x403347 0xffaa0 && p 0x483308 0x3fea0 &&
       p 0x445388 0xff90 && p 0x4413c3 0xffffd4 && p 0x44a38c 0x20 &&
       p 0x4c1403 0xfffff && p 0x48738a 0x3e5 && p 0x4c834d 0x28) = true →
      ceilingTree4.allNodes p = true := by
    intro p h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hg
    unfold ceilingTree4
    simp only [CeilingBST.allNodes, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, Bool.and_true]
    simpa only [Bool.and_assoc] using hg
  exact h (checkNode4 ceilingTree4) sub4_0_ok sub4_1_ok sub4_2_ok sub4_3_ok sub4_4_ok sub4_5_ok
    sub4_6_ok sub4_7_ok sub4_8_ok sub4_9_ok sub4_10_ok sub4_11_ok sub4_12_ok sub4_13_ok
    sub4_14_ok sub4_15_ok glue4_ok

private theorem sub6_0_ok :
    sub6_0.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide
private theorem sub6_1_ok :
    sub6_1.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide
private theorem sub6_2_ok :
    sub6_2.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide
private theorem sub6_3_ok :
    sub6_3.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide
private theorem sub6_4_ok :
    sub6_4.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide
private theorem sub6_5_ok :
    sub6_5.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide
private theorem sub6_6_ok :
    sub6_6.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide
private theorem sub6_7_ok :
    sub6_7.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by decide

private theorem glue6_ok :
    (checkNode6 ceilingTree4 ceilingTree6 0x164144406c0 0xd500 &&
     checkNode6 ceilingTree4 ceilingTree6 0x144924c0100 0x0 &&
     checkNode6 ceilingTree4 ceilingTree6 0x140101a01c7 0xffe0000 &&
     checkNode6 ceilingTree4 ceilingTree6 0x16016028401 0xffff000 &&
     checkNode6 ceilingTree4 ceilingTree6 0x16596548f80 0x1000 &&
     checkNode6 ceilingTree4 ceilingTree6 0x164964c8700 0x0 &&
     checkNode6 ceilingTree4 ceilingTree6 0x22194544b40 0xaaaa) = true := by
  decide

/-- Every node of `ceilingTree6` satisfies the closed `checkNode6` safety certificate. -/
theorem ceilingTree6_ok : ceilingTree6.allNodes (checkNode6 ceilingTree4 ceilingTree6) = true := by
  have h : ∀ p : ℕ → ℕ → Bool,
      sub6_0.allNodes p = true → sub6_1.allNodes p = true → sub6_2.allNodes p = true →
      sub6_3.allNodes p = true → sub6_4.allNodes p = true → sub6_5.allNodes p = true →
      sub6_6.allNodes p = true → sub6_7.allNodes p = true →
      (p 0x164144406c0 0xd500 && p 0x144924c0100 0x0 && p 0x140101a01c7 0xffe0000 &&
       p 0x16016028401 0xffff000 && p 0x16596548f80 0x1000 && p 0x164964c8700 0x0 &&
       p 0x22194544b40 0xaaaa) = true →
      ceilingTree6.allNodes p = true := by
    intro p h0 h1 h2 h3 h4 h5 h6 h7 hg
    unfold ceilingTree6
    simp only [CeilingBST.allNodes, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_true]
    simpa only [Bool.and_assoc] using hg
  exact h (checkNode6 ceilingTree4 ceilingTree6) sub6_0_ok sub6_1_ok sub6_2_ok sub6_3_ok sub6_4_ok
    sub6_5_ok sub6_6_ok sub6_7_ok glue6_ok

/-- The initial empty-bin state `(0, 0, 0, 0, 0, 1)` belongs to `ceilingTree6`. -/
theorem ceilingTree6_contains_root : ceilingTree6.contains (pack6 0 0 0 0 0 1) = true := by
  decide

attribute [local irreducible] ceilingTree4 ceilingTree6

/-! ### Arithmetic, Bitmask, and Ceiling-Abstraction Lemmas -/

private theorem nat_beq_eq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun ht ↦ h (Nat.beq_eq.mp ht)

private theorem maxB_eq (a b : ℕ) : maxB a b = max a b := by
  unfold maxB
  cases h : Nat.ble a b
  · have hnot : ¬ a ≤ b := fun hle ↦ by rw [Nat.ble_eq.mpr hle] at h; cases h
    dsimp; omega
  · have hle : a ≤ b := Nat.ble_eq.mp h
    dsimp; omega

private theorem minB_eq (a b : ℕ) : minB a b = min a b := by
  unfold minB
  cases h : Nat.ble a b
  · have hnot : ¬ a ≤ b := fun hle ↦ by rw [Nat.ble_eq.mpr hle] at h; cases h
    dsimp; omega
  · have hle : a ≤ b := Nat.ble_eq.mp h
    dsimp; omega

/-- Explicit `if`-characterization of `sort2 x y`. -/
theorem sort2_eq (x y : ℕ) : sort2 x y = if y ≤ x then (x, y) else (y, x) := by
  simp only [sort2]
  cases h : Nat.ble y x
  · have hnot : ¬ y ≤ x := fun hle ↦ by rw [Nat.ble_eq.mpr hle] at h; cases h
    rw [ite_eq_right hnot]
  · rw [ite_eq_left (Nat.ble_eq.mp h)]

/-- Symmetry of `sort2` under swapping its arguments. -/
theorem sort2_comm (x y : ℕ) : sort2 y x = sort2 x y := by
  rw [sort2_eq, sort2_eq]
  split_ifs <;> simp_all <;> omega

private theorem lexLe_iff (p q : ℕ × ℕ) :
    lexLe p q = true ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by
  simp only [lexLe]
  cases h : Nat.ble q.1 p.1
  · have hlt : p.1 < q.1 := by
      by_contra hge
      have hle : q.1 ≤ p.1 := by omega
      rw [Nat.ble_eq.mpr hle] at h
      cases h
    simp [hlt]
  · have hge : q.1 ≤ p.1 := Nat.ble_eq.mp h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
    omega

/-- `canon4` depends on each bin pair only through `sort2`. -/
theorem canon4_eq_of_sort2_eq {a0 a1 a0' a1' b0 b1 b0' b1' : ℕ}
    (ha : sort2 a0 a1 = sort2 a0' a1') (hb : sort2 b0 b1 = sort2 b0' b1') :
    canon4 a0 a1 b0 b1 = canon4 a0' a1' b0' b1' := by
  simp only [canon4, ha, hb]

/-- Symmetry of `canon4` under swapping the two algorithm bin pairs. -/
theorem canon4_swap_pairs (a0 a1 b0 b1 : ℕ) :
    canon4 b0 b1 a0 a1 = canon4 a0 a1 b0 b1 := by
  unfold canon4
  dsimp only
  cases h1 : lexLe (sort2 a0 a1) (sort2 b0 b1) <;>
    cases h2 : lexLe (sort2 b0 b1) (sort2 a0 a1)
  · exfalso
    have n1 : ¬ ((sort2 a0 a1).1 < (sort2 b0 b1).1 ∨
        ((sort2 a0 a1).1 = (sort2 b0 b1).1 ∧ (sort2 a0 a1).2 ≤ (sort2 b0 b1).2)) := by
      rw [← lexLe_iff, h1]; exact Bool.false_ne_true
    have n2 : ¬ ((sort2 b0 b1).1 < (sort2 a0 a1).1 ∨
        ((sort2 b0 b1).1 = (sort2 a0 a1).1 ∧ (sort2 b0 b1).2 ≤ (sort2 a0 a1).2)) := by
      rw [← lexLe_iff, h2]; exact Bool.false_ne_true
    generalize sort2 a0 a1 = p at n1 n2
    generalize sort2 b0 b1 = q at n1 n2
    omega
  · rfl
  · rfl
  · have m1 := (lexLe_iff _ _).mp h1
    have m2 := (lexLe_iff _ _).mp h2
    generalize sort2 a0 a1 = p at m1 m2 ⊢
    generalize sort2 b0 b1 = q at m1 m2 ⊢
    have e1 : p.1 = q.1 := by omega
    have e2 : p.2 = q.2 := by omega
    rw [e1, e2]

/-- The sum of leading entries of `canon4` equals `max a0 a1 + max b0 b1`. -/
theorem canon4_sum_heads (a0 a1 b0 b1 : ℕ) :
    (canon4 a0 a1 b0 b1).1 + (canon4 a0 a1 b0 b1).2.2.1 = max a0 a1 + max b0 b1 := by
  simp only [canon4, sort2_eq]
  by_cases ha : a1 ≤ a0 <;> by_cases hb : b1 ≤ b0 <;> simp only [ha, hb, ↓reduceIte] <;>
    cases lexLe _ _ <;> dsimp <;> omega

/-- Each component of `canon4` stays below `64` when inputs are below `64`. -/
theorem canon4_lt_64 {a0 a1 b0 b1 : ℕ}
    (ha0 : a0 < 64) (ha1 : a1 < 64) (hb0 : b0 < 64) (hb1 : b1 < 64) :
    let c := canon4 a0 a1 b0 b1
    c.1 < 64 ∧ c.2.1 < 64 ∧ c.2.2.1 < 64 ∧ c.2.2.2 < 64 := by
  dsimp only
  simp only [canon4, sort2_eq]
  by_cases ha : a1 ≤ a0 <;> by_cases hb : b1 ≤ b0 <;> simp only [ha, hb, ↓reduceIte] <;>
    cases lexLe _ _ <;> dsimp <;> omega

private theorem div_mod_radix {q r b : ℕ} (hb : 0 < b) (hr : r < b) :
    (q * b + r) / b = q ∧ (q * b + r) % b = r := by
  refine ⟨?_, ?_⟩
  · rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hr, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem unpack4_pack4 {u0 u1 v0 v1 : ℕ}
    (h1 : u1 < 64) (h2 : v0 < 64) (h3 : v1 < 64) :
    unpack4 (pack4 u0 u1 v0 v1) = (u0, u1, v0, v1) := by
  have h64 : 0 < 64 := by decide
  have s0 : pack4 u0 u1 v0 v1 = ((u0 * 64 + u1) * 64 + v0) * 64 + v1 := by
    dsimp [pack4]; ring
  obtain ⟨d1, m1⟩ := div_mod_radix h64 h3
  obtain ⟨d2, m2⟩ := div_mod_radix (q := u0 * 64 + u1) h64 h2
  obtain ⟨d3, m3⟩ := div_mod_radix (q := u0) h64 h1
  simp only [unpack4, s0]
  have e4096 : (((u0 * 64 + u1) * 64 + v0) * 64 + v1) / 4096 = u0 * 64 + u1 := by
    rw [show (4096 : ℕ) = 64 * 64 by rfl, ← Nat.div_div_eq_div_mul, d1, d2]
  have e262144 : (((u0 * 64 + u1) * 64 + v0) * 64 + v1) / 262144 = u0 := by
    rw [show (262144 : ℕ) = 4096 * 64 by rfl, ← Nat.div_div_eq_div_mul, e4096, d3]
  rw [e262144, e4096, m3, d1, m2, m1]

private theorem unpack6_pack6 {u0 u1 v0 v1 sumw mask : ℕ}
    (h1 : u1 < 64) (h2 : v0 < 64) (h3 : v1 < 64)
    (hs : sumw < 32) (hm : mask < 16384) :
    unpack6 (pack6 u0 u1 v0 v1 sumw mask) = (u0, u1, v0, v1, sumw, mask) := by
  have s0 : pack6 u0 u1 v0 v1 sumw mask =
      (pack4 u0 u1 v0 v1 * 32 + sumw) * 16384 + mask := by
    dsimp [pack6, pack4]; ring
  obtain ⟨d1, m1⟩ := div_mod_radix (q := pack4 u0 u1 v0 v1 * 32 + sumw) (by decide : 0 < 16384) hm
  obtain ⟨d2, m2⟩ := div_mod_radix (q := pack4 u0 u1 v0 v1) (by decide : 0 < 32) hs
  have e524288 : pack6 u0 u1 v0 v1 sumw mask / 524288 = pack4 u0 u1 v0 v1 := by
    rw [s0, show (524288 : ℕ) = 16384 * 32 by rfl, ← Nat.div_div_eq_div_mul, d1, d2]
  have hu4 := unpack4_pack4 (u0 := u0) h1 h2 h3
  simp only [unpack4, Prod.mk.injEq] at hu4
  simp only [unpack6]
  rw [show (137438953472 : ℕ) = 524288 * 262144 by rfl, ← Nat.div_div_eq_div_mul, e524288,
    show (2147483648 : ℕ) = 524288 * 4096 by rfl, ← Nat.div_div_eq_div_mul, e524288,
    show (33554432 : ℕ) = 524288 * 64 by rfl, ← Nat.div_div_eq_div_mul, e524288,
    hu4.1, hu4.2.1, hu4.2.2.1, hu4.2.2.2]
  rw [s0, d1, m2, m1]

private theorem buildMaskAux_lt (k sumw2 mask w : ℕ) :
    buildMaskAux k sumw2 mask w < 2 ^ k := by
  induction k with
  | zero => simp [buildMaskAux]
  | succ s ih =>
    simp only [buildMaskAux]
    cases (Nat.ble sumw2 26 && Nat.ble (sumw2 - 13) s &&
        (hasBit mask s || (Nat.ble w s && hasBit mask (s - w)))) <;>
      (dsimp; rw [pow_succ]; omega)

/-- Every updated reachability bitmask `nextMask sumw mask w` is bounded by `2 ^ 14 = 16384`. -/
theorem nextMask_lt (sumw mask w : ℕ) : nextMask sumw mask w < 16384 := by
  simpa [nextMask] using buildMaskAux_lt 14 (sumw + w) mask w

private theorem hasBit_buildMaskAux {k t : ℕ} (ht : t < k) (sumw2 mask w : ℕ) :
    hasBit (buildMaskAux k sumw2 mask w) t =
      (Nat.ble sumw2 26 && Nat.ble (sumw2 - 13) t &&
        (hasBit mask t || (Nat.ble w t && hasBit mask (t - w)))) := by
  induction k with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
    · have ih' := ih hlt
      simp only [buildMaskAux]
      cases (Nat.ble sumw2 26 && Nat.ble (sumw2 - 13) s &&
          (hasBit mask s || (Nat.ble w s && hasBit mask (s - w))))
      · exact ih'
      · dsimp
        rw [← ih']
        simp only [hasBit]
        have hpow : 2 ^ s = (2 ^ (s - t - 1) * 2) * 2 ^ t := by
          have hs : s = s - t - 1 + 1 + t := by omega
          conv_lhs => rw [hs, pow_add, pow_succ]
        rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
        have hmod :
            (buildMaskAux s sumw2 mask w / 2 ^ t + 2 ^ (s - t - 1) * 2) % 2 =
              (buildMaskAux s sumw2 mask w / 2 ^ t) % 2 := by
          omega
        rw [hmod]
    · have hrest : buildMaskAux t sumw2 mask w < 2 ^ t := buildMaskAux_lt t sumw2 mask w
      simp only [buildMaskAux]
      cases hc : (Nat.ble sumw2 26 && Nat.ble (sumw2 - 13) t &&
          (hasBit mask t || (Nat.ble w t && hasBit mask (t - w))))
      · simp only [hasBit]
        have hdiv : buildMaskAux t sumw2 mask w / 2 ^ t = 0 := Nat.div_eq_of_lt hrest
        rw [hdiv]; rfl
      · simp only [hasBit]
        have hdiv : (buildMaskAux t sumw2 mask w + 2 ^ t) / 2 ^ t = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hrest]
        rw [hdiv]; rfl

/-- One-step soundness of the `14`-bit offline floor-weight reachability mask `nextMask`. -/
theorem hasBit_nextMask_of_step {sumw mask w s s' : ℕ}
    (hs' : s' ≤ 13) (hsum : sumw + w ≤ 26) (hlo : sumw + w - 13 ≤ s')
    (hbit : hasBit mask s = true) (hstep : s' = s ∨ s' = s + w) :
    hasBit (nextMask sumw mask w) s' = true := by
  rw [nextMask, hasBit_buildMaskAux (by omega : s' < 14)]
  rw [Nat.ble_eq.mpr hsum, Nat.ble_eq.mpr hlo]
  simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  rcases hstep with rfl | rfl
  · exact Or.inl hbit
  · exact Or.inr ⟨by omega, by simpa using hbit⟩

attribute [local irreducible] nextMask


private theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa using h

/-- Membership in a `checkNode4`/`checkNode6`-certified table forces `u0 + v0 ≤ 35`. -/
theorem tree_inv_implies_cap_aux {t4 t6 : CeilingBST}
    (ht4 : t4.allNodes (checkNode4 t4) = true)
    (ht6 : t6.allNodes (checkNode6 t4 t6) = true)
    {u0 u1 v0 v1 sumw mask : ℕ}
    (hu1 : u1 < 64) (hv0 : v0 < 64) (hv1 : v1 < 64)
    (hsumw : sumw < 32) (hmask : mask < 16384)
    (hinv : t4.contains (pack4 u0 u1 v0 v1) = true ∨
      t6.contains (pack6 u0 u1 v0 v1 sumw mask) = true) :
    u0 + v0 ≤ 35 := by
  rcases hinv with h4 | h6
  · rw [CeilingBST.contains_eq_isSome_lookup, Option.isSome_iff_exists] at h4
    obtain ⟨mvs, hmvs⟩ := h4
    have hchk := CeilingBST.allNodes_of_lookup ht4 hmvs
    unfold checkNode4 at hchk
    rw [unpack4_pack4 hu1 hv0 hv1] at hchk
    dsimp only at hchk
    exact Nat.ble_eq.mp (band_true (band_true (band_true hchk).1).1).1
  · rw [CeilingBST.contains_eq_isSome_lookup, Option.isSome_iff_exists] at h6
    obtain ⟨mvs, hmvs⟩ := h6
    have hchk := CeilingBST.allNodes_of_lookup ht6 hmvs
    unfold checkNode6 at hchk
    rw [unpack6_pack6 hu1 hv0 hv1 hsumw hmask] at hchk
    dsimp only at hchk
    exact Nat.ble_eq.mp (band_true (band_true (band_true hchk).1).1).1

/-- One-step closure of `checkNode4` across every valid transition in `stepPair`. -/
theorem checkNode4_step_ok {t4 : CeilingBST} {u0 u1 v0 v1 mvs c : ℕ} {p1 p2 : ℕ × ℕ}
    (hu1 : u1 < 64) (hv0 : v0 < 64) (hv1 : v1 < 64)
    (hchk : checkNode4 t4 (pack4 u0 u1 v0 v1) mvs = true)
    (hc : c ∈ cList14)
    (hp1 : p1 ∈ stepPair u0 u1 c (getMoveAt mvs c).1)
    (hp2 : p2 ∈ stepPair v0 v1 c (getMoveAt mvs c).2)
    (hval : valid4Pos p1.1 p1.2 p2.1 p2.2 = true) :
    let nc := canon4 p1.1 p1.2 p2.1 p2.2
    t4.contains (pack4 nc.1 nc.2.1 nc.2.2.1 nc.2.2.2) = true := by
  unfold checkNode4 at hchk
  rw [unpack4_pack4 hu1 hv0 hv1] at hchk
  dsimp only at hchk
  have hc_ok := (List.all_eq_true.mp (band_true hchk).2) c hc
  have hp1_ok := (List.all_eq_true.mp hc_ok) p1 hp1
  have hp2_ok := (List.all_eq_true.mp hp1_ok) p2 hp2
  rw [hval] at hp2_ok
  exact hp2_ok

/-- One-step closure of `checkNode6` across every feasible transition with nonzero `nextMask`. -/
theorem checkNode6_step_ok {t4 t6 : CeilingBST} {u0 u1 v0 v1 sumw mask mvs c : ℕ}
    {p1 p2 : ℕ × ℕ}
    (hu1 : u1 < 64) (hv0 : v0 < 64) (hv1 : v1 < 64)
    (hsumw : sumw < 32) (hmask : mask < 16384)
    (hchk : checkNode6 t4 t6 (pack6 u0 u1 v0 v1 sumw mask) mvs = true)
    (hc : c ∈ cList14)
    (hnmask : nextMask sumw mask (c - 1) ≠ 0)
    (hp1 : p1 ∈ stepPair u0 u1 c (getMoveAt mvs c).1)
    (hp2 : p2 ∈ stepPair v0 v1 c (getMoveAt mvs c).2)
    (hval : valid6Pos p1.1 p1.2 p2.1 p2.2 (sumw + (c - 1)) = true) :
    let nc := canon4 p1.1 p1.2 p2.1 p2.2
    t4.contains (pack4 nc.1 nc.2.1 nc.2.2.1 nc.2.2.2) = true ∨
      t6.contains (pack6 nc.1 nc.2.1 nc.2.2.1 nc.2.2.2 (sumw + (c - 1))
        (nextMask sumw mask (c - 1))) = true := by
  unfold checkNode6 at hchk
  rw [unpack6_pack6 hu1 hv0 hv1 hsumw hmask] at hchk
  dsimp only at hchk
  have hc_ok := (List.all_eq_true.mp (band_true hchk).2) c hc
  generalize nextMask sumw mask (c - 1) = nm at hc_ok hnmask ⊢
  unfold checkNode6Item at hc_ok
  rw [nat_beq_eq_false hnmask] at hc_ok
  dsimp only at hc_ok
  have hp1_ok := (List.all_eq_true.mp hc_ok) p1 hp1
  have hp2_ok := (List.all_eq_true.mp hp1_ok) p2 hp2
  rw [hval, Bool.or_eq_true] at hp2_ok
  exact hp2_ok

/-- Arithmetic bounds from `FitsInUnitBins 2` imply both `valid6Pos` and `valid4Pos`. -/
theorem valid6Pos_and_valid4Pos_of_bounds
    {p11 p12 p21 p22 aSum aLo bSum bLo sw : ℕ}
    (ha_pos : 0 < aSum) (hb_pos : 0 < bSum)
    (ha_28 : aLo < 28) (hb_28 : bLo < 28)
    (ha_a : aLo < aSum) (ha_b : aLo < bSum)
    (hb_a : bLo < aSum) (hb_b : bLo < bSum)
    (hsw_28 : sw < 28) (hsw_a : sw < aSum) (hsw_b : sw < bSum)
    (hsym : (p11 + p12 = aSum ∧ (p11 - 1) + (p12 - 1) = aLo ∧
              p21 + p22 = bSum ∧ (p21 - 1) + (p22 - 1) = bLo) ∨
            (p11 + p12 = bSum ∧ (p11 - 1) + (p12 - 1) = bLo ∧
              p21 + p22 = aSum ∧ (p21 - 1) + (p22 - 1) = aLo)) :
    valid6Pos p11 p12 p21 p22 sw = true ∧ valid4Pos p11 p12 p21 p22 = true := by
  simp only [valid6Pos, valid4Pos, Bool.and_eq_true, Nat.ble_eq, maxB_eq, minB_eq]
  rcases hsym with ⟨rfl, e2, rfl, e4⟩ | ⟨rfl, e2, rfl, e4⟩
  · rw [e2, e4]
    simp only [Nat.add_one_le_iff, lt_min_iff, max_lt_iff]
    exact ⟨⟨⟨ha_pos, hb_pos⟩, ⟨hsw_28, ha_28, hb_28⟩, ⟨hsw_a, ha_a, hb_a⟩,
      ⟨hsw_b, ha_b, hb_b⟩⟩, ⟨ha_pos, hb_pos⟩, ⟨ha_28, hb_28⟩, ⟨ha_a, hb_a⟩, ⟨ha_b, hb_b⟩⟩
  · rw [e2, e4]
    simp only [Nat.add_one_le_iff, lt_min_iff, max_lt_iff]
    exact ⟨⟨⟨hb_pos, ha_pos⟩, ⟨hsw_28, hb_28, ha_28⟩, ⟨hsw_b, hb_b, ha_b⟩,
      ⟨hsw_a, hb_a, ha_a⟩⟩, ⟨hb_pos, ha_pos⟩, ⟨hb_28, ha_28⟩, ⟨hb_b, ha_b⟩, ⟨hb_a, ha_a⟩⟩


theorem canon4_def (a0 a1 b0 b1 : ℕ) :
    canon4 a0 a1 b0 b1 =
      let pa := sort2 a0 a1
      let pb := sort2 b0 b1
      match lexLe pb pa with
      | true => (pa.1, pa.2, pb.1, pb.2)
      | false => (pb.1, pb.2, pa.1, pa.2) := by
  rfl

@[simp, grind =]
theorem canon4_zero : canon4 0 0 0 0 = (0, 0, 0, 0) := by
  decide

@[simp, grind =]
theorem hasBit_zero (s : ℕ) : hasBit 0 s = false := by
  simp [hasBit]
  rfl

@[simp, grind =]
theorem hasBit_one_zero : hasBit 1 0 = true := by
  decide

theorem stepPair_def (x0 x1 c mv : ℕ) :
    stepPair x0 x1 c mv =
      match Nat.beq mv 0 with
      | true =>
        match Nat.beq x0 0 with
        | true => [(c, x1)]
        | false => [(x0 + c - 1, x1), (x0 + c, x1)]
      | false =>
        match Nat.beq x1 0 with
        | true => [(x0, c)]
        | false => [(x0, x1 + c - 1), (x0, x1 + c)] := by
  rfl

/-- Every `c` in `1..14` belongs to `cList14`. -/
theorem mem_cList14_of_bounds {c : ℕ} (hc1 : 1 ≤ c) (hc14 : c ≤ 14) : c ∈ cList14 := by
  simp only [cList14, List.mem_cons, List.not_mem_nil, or_false]
  omega

end Papers.arxiv_2405_19071
