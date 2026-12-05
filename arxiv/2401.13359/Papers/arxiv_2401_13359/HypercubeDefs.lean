module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.NP
public import PaperLib.Computability.Complexity.RestrictedExactCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Hypercube Reduction Construction and Bit-String Helpers (Theorem 12)

This module defines the hypercube bit-string encodings, vertex sets (`P`, `C`, `X`, associate
clause/element nodes, `W`), non-adjacent perfect matching `M` on
`W \ (X ∪ X^{⊕01} ∪ X^{⊕10})`, and the polynomial-time reduction `hypercubeReduction` from
`PaperLib.Complexity.RXC3Scaled 2 12` to `RRPHypercube μ` for Theorem 12
(`thm:hypercubeRRPsigma3`) of Kutner and Stewart, *Reconfigurable routing in data center
networks* (`arXiv:2401.13359`, `IAIN-SAND-Jan-18.tex`).

## Main definitions

* `Papers.arxiv_2401_13359.hcRoot`, `hcComp`, `hcDist`, `hcHamming`: root node `1^{8m}`,
  bitwise complement, distance from root, and Hamming distance in `Q_{8m}`.
* `Papers.arxiv_2401_13359.hcPort`, `hcClause`, `hcAssocClause`, `hcElem`, `hcAssocElem`:
  port, clause, associate clause, element, and associate element nodes in `Q_{8m}`.
* `Papers.arxiv_2401_13359.hcMatchingPairs`: explicit non-adjacent perfect matching on
  `W \ (X ∪ X^{⊕01} ∪ X^{⊕10})`.
* `Papers.arxiv_2401_13359.hypercubeReduction`: polynomial-time reduction from
  `RXC3Scaled 2 12` to `RRPHypercube μ`.

## Main results

* `Papers.arxiv_2401_13359.hypercubeEdges_iff_hamming_one`: static adjacency in `Q_d`
  characterizes Hamming distance `1`.
* `Papers.arxiv_2401_13359.claim_matching`: `hcMatchingPairs` is a perfect matching of
  `W \ (X ∪ X^{⊕01} ∪ X^{⊕10})` containing no static link of `Q_{8m}` (`clm:matching`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Membership in `List.eraseDupsBy` implies membership in the original list. -/
theorem hc_mem_of_mem_eraseDupsBy {α : Type*} {r : α → α → Bool} {l : List α} {a : α}
    (h : a ∈ l.eraseDupsBy r) : a ∈ l :=
  (List.eraseDupsBy_sublist l).subset h

/-- An in-bounds `List.getD` element belongs to the list. -/
theorem hc_getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- Mapping `List.getD` over `List.range l.length` recovers `l`. -/
theorem hc_map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem l d hi2

/-- For positive `n`, `n.size = Nat.log2 n + 1`. -/
theorem hc_size_eq_log2 {n : ℕ} (hn : 0 < n) : n.size = Nat.log2 n + 1 := by
  have h1 := Nat.log2_eq_size_sub_one n
  have h2 : 0 < n.size := Nat.size_pos.mpr hn
  omega

/-- Lengths of complementary `List.filter` partitions sum to the list length. -/
theorem hc_length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun z => !p z).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-! ### Bit-string encodings and Hamming distance on `Q_{8m}` -/

/-- Root vertex `r = 1^{8m}` of `Q_{8m}` (integer `2^(8m) - 1`). -/
@[expose]
def hcRoot (m : ℕ) : ℕ := 2 ^ (8 * m) - 1

/-- Bitwise complement `z̄` of `z < 2^(8m)` in `Q_{8m}`. -/
@[expose]
def hcComp (m z : ℕ) : ℕ := z ^^^ (2 ^ (8 * m) - 1)

/-- Distance `d(r, z)` from root `r = 1^{8m}` in `Q_{8m}` (number of `0`-bits among `0..8m-1`). -/
@[expose]
def hcDist (m z : ℕ) : ℕ :=
  ((List.range (8 * m)).filter fun k => !z.testBit k).length

/-- Hamming distance between `u` and `v` on the `8m` bit positions `{0, …, 8m - 1}`. -/
@[expose]
def hcHamming (m u v : ℕ) : ℕ :=
  ((List.range (8 * m)).filter fun k => u.testBit k != v.testBit k).length

/-- `2m`-bit block `z z̄` for `z < 2^m` (`z` in bits `m..2m-1`, `z̄` in bits `0..m-1`). -/
@[expose]
def hcPair (m z : ℕ) : ℕ := z * 2 ^ m + (z ^^^ (2 ^ m - 1))

/-- Port node `p_i = (z z̄) 1^{6m} ∈ V_m` for `0 ≤ i < n`. -/
@[expose]
def hcPort (m i : ℕ) : ℕ := hcPair m i * 2 ^ (6 * m) + (2 ^ (6 * m) - 1)

/-- Clause node `c_j = (z z̄)^3 1^{2m} ∈ V_{3m}` for `0 ≤ j < 3n`. -/
@[expose]
def hcClause (m j : ℕ) : ℕ :=
  let b := hcPair m j
  let s := 2 ^ (2 * m)
  ((b * s + b) * s + b) * s + (s - 1)

/-- Associate clause node `c_j^{⊕001}` (`t=0`), `c_j^{⊕010}` (`t=1`), `c_j^{⊕100}` (`t=2`). -/
@[expose]
def hcAssocClause (m j t : ℕ) : ℕ := hcClause m j ^^^ 2 ^ t

/-- Element node `x_i = (z z̄)^4 ∈ V_{4m}` for `0 ≤ i < 3n`. -/
@[expose]
def hcElem (m i : ℕ) : ℕ :=
  let b := hcPair m i
  let s := 2 ^ (2 * m)
  ((b * s + b) * s + b) * s + b

/-- Associate element node `x_i^{⊕01}` (`t=0`) or `x_i^{⊕10}` (`t=1`). -/
@[expose]
def hcAssocElem (m i t : ℕ) : ℕ := hcElem m i ^^^ 2 ^ t

/-- Consecutive pairing of a list `[a₀, a₁, a₂, a₃, …]` into `[(a₀, a₁), (a₂, a₃), …]`. -/
@[expose]
def hcPairUp (l : List ℕ) : List (ℕ × ℕ) :=
  (List.range (l.length / 2)).map fun i => (l.getD (2 * i) 0, l.getD (2 * i + 1) 0)

/-- The port node list `P = {p_0, …, p_{n-1}}`. -/
@[expose]
def hcPortList (m n : ℕ) : List ℕ :=
  (List.range n).map (hcPort m)

/-- The element and associate element node list `X ∪ X^{⊕01} ∪ X^{⊕10}`. -/
@[expose]
def hcElemAssocList (m n : ℕ) : List ℕ :=
  (List.range (3 * n)).flatMap fun i =>
    [hcElem m i, hcAssocElem m i 0, hcAssocElem m i 1]

/-- Even-distance vertices of `W \ (X ∪ X^{⊕01} ∪ X^{⊕10})` among `{0, …, N - 1}`. -/
@[expose]
def hcWEven (N m n : ℕ) : List ℕ :=
  let ex := hcElemAssocList m n
  (List.range N).filter fun v =>
    let d := hcDist m v
    decide (4 * m - 3 ≤ d ∧ d ≤ 4 * m + 3 ∧ d % 2 = 0) && decide (v ∉ ex)

/-- Odd-distance vertices of `W \ (X ∪ X^{⊕01} ∪ X^{⊕10})` among `{0, …, N - 1}`. -/
@[expose]
def hcWOdd (N m n : ℕ) : List ℕ :=
  let ex := hcElemAssocList m n
  (List.range N).filter fun v =>
    let d := hcDist m v
    decide (4 * m - 3 ≤ d ∧ d ≤ 4 * m + 3 ∧ d % 2 = 1) && decide (v ∉ ex)

/-- Explicit non-adjacent perfect matching `M` on `W \ (X ∪ X^{⊕01} ∪ X^{⊕10})`. -/
@[expose]
def hcMatchingPairs (m n : ℕ) : List (ℕ × ℕ) :=
  hcPairUp (hcWEven (2 ^ (8 * m)) m n) ++ hcPairUp (hcWOdd (2 ^ (8 * m)) m n)

/-- Parameterized matching pairs using explicit vertex bound `N` (for polynomial-time unary
  bounds). -/
@[expose]
def hcMatchingPairsN (N m n : ℕ) : List (ℕ × ℕ) :=
  hcPairUp (hcWEven N m n) ++ hcPairUp (hcWOdd N m n)

/-- Directed demand edges `E_α^P = {(z, z̄) : z ∈ V_{≤ m+5} \ P}` of weight `α`. -/
@[expose]
def hcEAlphaP (N m n : ℕ) (α : ℚ) : List Demand :=
  let P := hcPortList m n
  ((List.range N).filter fun z =>
    decide (hcDist m z ≤ m + 5) && decide (z ∉ P)).map fun z =>
      ⟨z, hcComp m z, α⟩

/-- Directed demand edges `E_α^W` orienting `hcMatchingPairsN N m n` with weight `α`. -/
@[expose]
def hcEAlphaW (N m n : ℕ) (α : ℚ) : List Demand :=
  (hcMatchingPairsN N m n).map fun p => ⟨p.1, p.2, α⟩

/-- Directed demand edges `E_α = E_α^P ∪ E_α^W` of weight `α`. -/
@[expose]
def hcEAlpha (N m n : ℕ) (α : ℚ) : List Demand :=
  hcEAlphaP N m n α ++ hcEAlphaW N m n α

/-- Directed demand edges `E_β` of weight `β` from associate clause nodes to element nodes. -/
@[expose]
def hcEBeta (x : RXC3Instance) (m n : ℕ) (β : ℚ) : List Demand :=
  (List.range (3 * n)).flatMap fun j =>
    let c := x.clauses.getD j []
    [⟨hcAssocClause m j 0, hcElem m (c.getD 0 0), β⟩,
     ⟨hcAssocClause m j 1, hcElem m (c.getD 1 0), β⟩,
     ⟨hcAssocClause m j 2, hcElem m (c.getD 2 0), β⟩]

/-- Directed demand edges `E_1 = {r} × X` of weight `1`. -/
@[expose]
def hcEOne (m n : ℕ) : List Demand :=
  (List.range (3 * n)).map fun i => ⟨hcRoot m, hcElem m i, 1⟩

/-- Executable check that `x` is a well-formed RXC3 instance with even `n ≥ 12`. -/
@[expose]
def isValidHcRXC3 (x : RXC3Instance) : Bool :=
  RXC3.wellFormedBool x && (x.n % 2 == 0) && decide (12 ≤ x.n)

/-- Fixed NO-instance of `RRPHypercube μ`. -/
@[expose]
def hypercubeNo (μ : ℚ) : RRPInstance :=
  ⟨singleSwitchHybrid (hypercubeGraph 1) 1, μ, [⟨0, 1, 1⟩], 0⟩

/-- Polynomial-time reduction from `RXC3Scaled 2 12` to `RRPHypercube μ`
(`thm:hypercubeRRPsigma3`). -/
@[expose]
def hypercubeReduction (μ : ℚ) (x : RXC3Instance) : RRPInstance :=
  if !isValidHcRXC3 x then
    hypercubeNo μ
  else
    let n := x.clauses.length / 3
    let m := (3 * n - 1).bits.length
    let M := μ.den + 1
    let βn := 3 * n * (m + 3) * M
    let αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
    let s1 := 6 * n
    let s2 := s1 * s1
    let s4 := s2 * s2
    let capN := s4 * s4
    let N := min capN (2 ^ (8 * m))
    let GH := hypercubeFamily.firstGraphGe N
    let eα := hcEAlpha N m n (αn : ℚ)
    let eβ := hcEBeta x m n (βn : ℚ)
    let e1 := hcEOne m n
    let κ : ℚ :=
      (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
      (eα.length : ℚ) * μ * (αn : ℚ) +
      3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ)
    ⟨singleSwitchHybrid GH 1, μ, eα ++ eβ ++ e1, κ⟩

theorem hcRoot_eq (m : ℕ) : hcRoot m = 2 ^ (8 * m) - 1 := rfl

theorem hcDist_eq (m z : ℕ) :
    hcDist m z = ((List.range (8 * m)).filter fun k => !z.testBit k).length := rfl

theorem hcHamming_eq (m u v : ℕ) :
    hcHamming m u v = ((List.range (8 * m)).filter fun k => u.testBit k != v.testBit k).length :=
  rfl

theorem hcAssocClause_eq (m j t : ℕ) : hcAssocClause m j t = hcClause m j ^^^ 2 ^ t := rfl

theorem hcAssocElem_eq (m i t : ℕ) : hcAssocElem m i t = hcElem m i ^^^ 2 ^ t := rfl

theorem hcPairUp_eq (l : List ℕ) :
    hcPairUp l = (List.range (l.length / 2)).map fun i => (l.getD (2 * i) 0, l.getD (2 * i +
      1) 0) :=
  rfl

theorem hcPortList_eq (m n : ℕ) : hcPortList m n = (List.range n).map (hcPort m) := rfl

theorem hcElemAssocList_eq (m n : ℕ) :
    hcElemAssocList m n =
      (List.range (3 * n)).flatMap fun i => [hcElem m i, hcAssocElem m i 0, hcAssocElem m i 1] :=
  rfl

theorem hcMatchingPairs_eq (m n : ℕ) :
    hcMatchingPairs m n =
      hcPairUp (hcWEven (2 ^ (8 * m)) m n) ++ hcPairUp (hcWOdd (2 ^ (8 * m)) m n) := rfl

theorem hcEAlphaP_eq (N m n : ℕ) (α : ℚ) :
    hcEAlphaP N m n α =
      ((List.range N).filter fun z =>
        decide (hcDist m z ≤ m + 5) && decide (z ∉ hcPortList m n)).map fun z =>
          ⟨z, hcComp m z, α⟩ := rfl

theorem hcEAlphaW_eq (N m n : ℕ) (α : ℚ) :
    hcEAlphaW N m n α = (hcMatchingPairsN N m n).map fun p => ⟨p.1, p.2, α⟩ := rfl

theorem hcEAlpha_eq (N m n : ℕ) (α : ℚ) :
    hcEAlpha N m n α = hcEAlphaP N m n α ++ hcEAlphaW N m n α := rfl

theorem hcEBeta_eq (x : RXC3Instance) (m n : ℕ) (β : ℚ) :
    hcEBeta x m n β =
      (List.range (3 * n)).flatMap fun j =>
        let c := x.clauses.getD j []
        [⟨hcAssocClause m j 0, hcElem m (c.getD 0 0), β⟩,
         ⟨hcAssocClause m j 1, hcElem m (c.getD 1 0), β⟩,
         ⟨hcAssocClause m j 2, hcElem m (c.getD 2 0), β⟩] := rfl

theorem hcEOne_eq (m n : ℕ) :
    hcEOne m n = (List.range (3 * n)).map fun i => ⟨hcRoot m, hcElem m i, 1⟩ := rfl

theorem isValidHcRXC3_eq (x : RXC3Instance) :
    isValidHcRXC3 x = (RXC3.wellFormedBool x && (x.n % 2 == 0) && decide (12 ≤ x.n)) := rfl

theorem hypercubeNo_eq (μ : ℚ) :
    hypercubeNo μ = ⟨singleSwitchHybrid (hypercubeGraph 1) 1, μ, [⟨0, 1, 1⟩], 0⟩ := rfl

theorem hypercubeReduction_eq (μ : ℚ) (x : RXC3Instance) :
    hypercubeReduction μ x =
      if !isValidHcRXC3 x then hypercubeNo μ
      else
        let n := x.clauses.length / 3; let m := (3 * n - 1).bits.length
        let M := μ.den + 1; let βn := 3 * n * (m + 3) * M
        let αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
        let s1 := 6 * n; let s2 := s1 * s1; let s4 := s2 * s2
        let N := min (s4 * s4) (2 ^ (8 * m))
        let eα := hcEAlpha N m n (αn : ℚ)
        ⟨singleSwitchHybrid (hypercubeFamily.firstGraphGe N) 1, μ,
          eα ++ hcEBeta x m n (βn : ℚ) ++ hcEOne m n,
          (3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ)) +
          (eα.length : ℚ) * μ * (αn : ℚ) + 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ)⟩ := rfl

/-! ### Bit-level properties of `Q_{8m}` and the node sets -/

/-- For `k < d`, `(2^d - 1).testBit k = true`. -/
theorem testBit_two_pow_sub_one {d k : ℕ} (hk : k < d) : (2 ^ d - 1).testBit k = true := by
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

/-- For `d ≤ k`, `(2^d - 1).testBit k = false`. -/
theorem testBit_two_pow_sub_one_ge {d k : ℕ} (hk : d ≤ k) : (2 ^ d - 1).testBit k = false := by
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_false (by omega)

/-- Bitwise complement flips every bit below `8m`. -/
theorem testBit_hcComp {m z k : ℕ} (hk : k < 8 * m) :
    (hcComp m z).testBit k = !z.testBit k := by
  simp [hcComp, Nat.testBit_xor, testBit_two_pow_sub_one hk]

/-- For `z < 2^(8m)`, `hcComp m z < 2^(8m)`. -/
theorem hcComp_lt {m z : ℕ} (hz : z < 2 ^ (8 * m)) : hcComp m z < 2 ^ (8 * m) := by
  unfold hcComp
  exact Nat.xor_lt_two_pow hz (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)

/-- `hcComp m` is an involution on `z < 2^(8m)`. -/
theorem hcComp_hcComp (m z : ℕ) : hcComp m (hcComp m z) = z := by
  simp [hcComp, Nat.xor_assoc]

/-- For `m ≥ 1`, `hcComp m z ≠ z`. -/
theorem hcComp_ne {m z : ℕ} (hm : 1 ≤ m) : hcComp m z ≠ z := by
  intro h
  have hbit := congrArg (fun v => v.testBit 0) h
  rw [testBit_hcComp (by omega)] at hbit
  cases hz : z.testBit 0 <;> simp [hz] at hbit

/-- Complement reverses distance from root: `hcDist m (hcComp m z) = 8m - hcDist m z`. -/
theorem hcDist_hcComp (m z : ℕ) : hcDist m (hcComp m z) = 8 * m - hcDist m z := by
  unfold hcDist
  have h1 : ((List.range (8 * m)).filter fun k => !(hcComp m z).testBit k) =
      ((List.range (8 * m)).filter fun k => z.testBit k) := by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    simp [testBit_hcComp hk]
  rw [h1]
  have hsplit := hc_length_filter_add_not (p := fun k => !z.testBit k)
    (l := List.range (8 * m))
  rw [List.length_range] at hsplit
  have h2 : ((List.range (8 * m)).filter fun k => !(!z.testBit k)) =
      ((List.range (8 * m)).filter fun k => z.testBit k) := by
    refine List.filter_congr fun k _ => by simp
  rw [h2] at hsplit
  omega

/-- Distance from root is always `≤ 8m`. -/
theorem hcDist_le (m z : ℕ) : hcDist m z ≤ 8 * m := by
  unfold hcDist
  exact (List.length_filter_le _ _).trans (by simp)

/-- `hcDist m (hcRoot m) = 0`. -/
theorem hcDist_hcRoot (m : ℕ) : hcDist m (hcRoot m) = 0 := by
  unfold hcDist hcRoot
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro k hk
  rw [List.mem_range] at hk
  simp [testBit_two_pow_sub_one hk]

/-- `hcHamming` is symmetric. -/
theorem hcHamming_symm (m u v : ℕ) : hcHamming m u v = hcHamming m v u := by
  unfold hcHamming
  congr 1
  refine List.filter_congr fun k _ => by
    cases u.testBit k <;> cases v.testBit k <;> rfl

/-- `hcHamming m (hcRoot m) v = hcDist m v`. -/
theorem hcHamming_hcRoot (m v : ℕ) : hcHamming m (hcRoot m) v = hcDist m v := by
  unfold hcHamming hcDist hcRoot
  congr 1
  refine List.filter_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [testBit_two_pow_sub_one hk]
  cases v.testBit k <;> rfl

/-- `hcHamming m (hcComp m (hcRoot m)) v = 8 * m - hcDist m v`. -/
theorem hcHamming_compRoot (m v : ℕ) :
    hcHamming m (hcComp m (hcRoot m)) v = 8 * m - hcDist m v := by
  have hcr : hcComp m (hcRoot m) = 0 := by simp [hcComp, hcRoot]
  rw [hcr]
  unfold hcHamming hcDist
  have h1 : ((List.range (8 * m)).filter fun k => (0 : ℕ).testBit k != v.testBit k) =
      ((List.range (8 * m)).filter fun k => v.testBit k) := by
    refine List.filter_congr fun k _ => by simp
  rw [h1]
  have hsplit := hc_length_filter_add_not (p := fun k => !v.testBit k)
    (l := List.range (8 * m))
  rw [List.length_range] at hsplit
  have h2 : ((List.range (8 * m)).filter fun k => !(!v.testBit k)) =
      ((List.range (8 * m)).filter fun k => v.testBit k) := by
    refine List.filter_congr fun k _ => by simp
  rw [h2] at hsplit
  omega

/-- Triangle inequality for `hcHamming`. -/
theorem hcHamming_triangle (m u v w : ℕ) :
    hcHamming m u w ≤ hcHamming m u v + hcHamming m v w := by
  unfold hcHamming
  have hsub : ((List.range (8 * m)).filter fun k => u.testBit k != w.testBit k).toFinset ⊆
      ((List.range (8 * m)).filter fun k => u.testBit k != v.testBit k).toFinset ∪
      ((List.range (8 * m)).filter fun k => v.testBit k != w.testBit k).toFinset := by
    intro k hk
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, List.mem_range] at hk ⊢
    cases hu : u.testBit k <;> cases hv : v.testBit k <;> cases hw : w.testBit k <;> simp_all
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- `hcDist` is 1-Lipschitz with respect to `hcHamming`. -/
theorem hcDist_le_add_hcHamming (m u v : ℕ) :
    hcDist m u ≤ hcDist m v + hcHamming m u v := by
  rw [← hcHamming_hcRoot, ← hcHamming_hcRoot, hcHamming_symm m u v]
  exact hcHamming_triangle m (hcRoot m) v u

/-- Static edges of `hypercubeGraph d` correspond to pairs at Hamming distance `1`. -/
theorem hypercubeEdges_iff_hamming_one (d u v : ℕ) (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    ((u, v) ∈ hypercubeEdges d ∨ (v, u) ∈ hypercubeEdges d) ↔
      ((List.range d).filter fun k => u.testBit k != v.testBit k).length = 1 := by
  induction d generalizing u v with
  | zero =>
    simp [hypercubeEdges_zero]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hsplit : (List.range (d + 1)).filter (fun k => u.testBit k != v.testBit k) =
        (List.range d).filter (fun k => u.testBit k != v.testBit k) ++
        (if u.testBit d != v.testBit d then [d] else []) := by
      rw [List.range_succ, List.filter_append]
      congr 1
      simp only [List.filter_cons, List.filter_nil]
    have htop : ∀ x < 2 ^ (d + 1), x.testBit d = decide (2 ^ d ≤ x) := fun x hx => by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : x / 2 ^ d = 0 ∨ x / 2 ^ d = 1 := by
        have hlt2 : x / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by omega : x < 2 ^ d * 2)
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt2) with h | h
        · exact Or.inr h
        · exact Or.inl (Nat.lt_one_iff.mp h)
      rcases hdiv with h0 | h1
      · have hlt : x < 2 ^ d := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos d)).mp h0
        simp [h0, show ¬ 2 ^ d ≤ x by omega]
      · have hge : 2 ^ d ≤ x := by
          have := Nat.div_mul_le_self x (2 ^ d); rw [h1, one_mul] at this; exact this
        simp [h1, hge]
    have hlow : ∀ x y, x < 2 ^ d → (x + 2 ^ d).testBit y =
        if y = d then true else x.testBit y := fun x y hx => by
      by_cases hyd : y = d
      · subst hyd
        have hlt : x + 2 ^ y < 2 ^ (y + 1) := by omega
        rw [htop _ hlt]; simp
      · rcases Nat.lt_or_gt_of_ne hyd with hlt | hgt
        · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdvd : 2 ^ y ∣ 2 ^ d := Nat.pow_dvd_pow 2 (le_of_lt hlt)
          obtain ⟨q, hq⟩ := hdvd
          have hqev : 2 ∣ q := by
            have hd1 : 2 ^ (y + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 hlt
            rw [Nat.pow_succ] at hd1
            rw [hq] at hd1
            exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos y)).mp hd1
          rw [hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos y)]
          obtain ⟨r, rfl⟩ := hqev
          rw [show (x / 2 ^ y + 2 * r) % 2 = (x / 2 ^ y) % 2 by omega]
          simp [hyd]
        · have h1 : x + 2 ^ d < 2 ^ y := by
            have : 2 ^ (d + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hgt
            omega
          have h2 : x < 2 ^ y := by omega
          rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
          simp [hyd]
    have he_lt : ∀ e ∈ hypercubeEdges d, e.1 < 2 ^ d ∧ e.2 < 2 ^ d := fun e he => by
      have hv' := hypercubeFamily.edges_valid d e he
      exact ⟨hv'.1, hv'.2.1⟩
    simp only [hypercubeEdges_succ, List.mem_append, List.mem_map,
      List.mem_range]
    have hlow_eq : ∀ a b, a < 2 ^ d → b < 2 ^ d →
        ((List.range d).filter fun k => (a + 2 ^ d).testBit k != (b + 2 ^ d).testBit k) =
        ((List.range d).filter fun k => a.testBit k != b.testBit k) := fun a b ha hb => by
      refine List.filter_congr fun k hk => ?_
      rw [List.mem_range] at hk
      simp only [hlow a k ha, hlow b k hb, show k ≠ d by omega, ↓reduceIte]
    have hlow_eq1 : ∀ a b, a < 2 ^ d → b < 2 ^ d →
        ((List.range d).filter fun k => a.testBit k != (b + 2 ^ d).testBit k) =
        ((List.range d).filter fun k => a.testBit k != b.testBit k) := fun a b ha hb => by
      refine List.filter_congr fun k hk => ?_
      rw [List.mem_range] at hk
      simp only [hlow b k hb, show k ≠ d by omega, ↓reduceIte]
    have hzero : ∀ a b, a < 2 ^ d → b < 2 ^ d →
        (((List.range d).filter fun k => a.testBit k != b.testBit k).length = 0 ↔ a = b) := by
      intro a b ha hb
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      constructor
      · intro h
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hkd : k < d
        · have := h k (List.mem_range.mpr hkd)
          simpa using this
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by
          omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by
                omega)))]
      · rintro rfl k _; simp
    by_cases hu0 : u < 2 ^ d <;> by_cases hv0 : v < 2 ^ d
    · -- Both `< 2^d`
      rw [hsplit, List.length_append, htop u hu, htop v hv]
      simp only [show ¬ 2 ^ d ≤ u by omega, show ¬ 2 ^ d ≤ v by omega, decide_false,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      rw [← ih u v hu0 hv0]
      constructor
      · rintro (((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩) | ((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩))
        · exact Or.inl h
        · have := (Prod.mk.inj heq).1; omega
        · have := (Prod.mk.inj heq).2; omega
        · exact Or.inr h
        · have := (Prod.mk.inj heq).1; omega
        · have := (Prod.mk.inj heq).2; omega
      · rintro (h | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inl h))
    · -- `u < 2^d ≤ v`
      set v' := v - 2 ^ d
      have hv' : v' < 2 ^ d := by omega
      have hv_eq : v = v' + 2 ^ d := by omega
      rw [hsplit, hv_eq, List.length_append, htop u hu, htop (v' + 2 ^ d) (hv_eq ▸ hv)]
      simp only [show ¬ 2 ^ d ≤ u by omega, show 2 ^ d ≤ v' + 2 ^ d by omega,
        decide_false, decide_true, Bool.bne_true, Bool.not_false, ↓reduceIte,
        List.length_singleton, hlow_eq1 u v' hu0 hv']
      constructor
      · rintro (((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩) | ((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩))
        · have := (he_lt _ h).2; omega
        · have := (Prod.mk.inj heq).1; omega
        · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          have : u = v' := by omega
          rw [(hzero u v' hu0 hv').mpr this]
        · have := (he_lt _ h).1; omega
        · have := (Prod.mk.inj heq).2; omega
        · have := (Prod.mk.inj heq).1; omega
      · intro hlen
        have huv : u = v' := (hzero u v' hu0 hv').mp (by omega)
        exact Or.inl (Or.inr ⟨u, hu0, Prod.ext rfl (by omega)⟩)
    · -- `v < 2^d ≤ u`
      set u' := u - 2 ^ d
      have hu' : u' < 2 ^ d := by omega
      have hu_eq : u = u' + 2 ^ d := by omega
      rw [hsplit, hu_eq, List.length_append, htop (u' + 2 ^ d) (hu_eq ▸ hu), htop v hv]
      simp only [show 2 ^ d ≤ u' + 2 ^ d by omega, show ¬ 2 ^ d ≤ v by omega,
        decide_true, decide_false, Bool.bne_false, ↓reduceIte, List.length_singleton]
      have hsymm : ((List.range d).filter fun k => (u' + 2 ^ d).testBit k != v.testBit k) =
          ((List.range d).filter fun k => v.testBit k != u'.testBit k) := by
        refine List.filter_congr fun k hk => ?_
        rw [List.mem_range] at hk
        simp only [hlow u' k hu', show k ≠ d by omega, ↓reduceIte]
        cases u'.testBit k <;> cases v.testBit k <;> rfl
      rw [hsymm]
      constructor
      · rintro (((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩) | ((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩))
        · have := (he_lt _ h).1; omega
        · have := (Prod.mk.inj heq).2; omega
        · have := (Prod.mk.inj heq).1; omega
        · have := (he_lt _ h).2; omega
        · have := (Prod.mk.inj heq).1; omega
        · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          have : v = u' := by omega
          rw [(hzero v u' hv0 hu').mpr this]
      · intro hlen
        have hvu : v = u' := (hzero v u' hv0 hu').mp (by omega)
        exact Or.inr (Or.inr ⟨v, hv0, Prod.ext rfl (by omega)⟩)
    · -- Both `≥ 2^d`
      set u' := u - 2 ^ d
      set v' := v - 2 ^ d
      have hu' : u' < 2 ^ d := by omega
      have hv' : v' < 2 ^ d := by omega
      have hu_eq : u = u' + 2 ^ d := by omega
      have hv_eq : v = v' + 2 ^ d := by omega
      rw [hsplit, hu_eq, hv_eq, List.length_append,
          htop (u' + 2 ^ d) (hu_eq ▸ hu), htop (v' + 2 ^ d) (hv_eq ▸ hv)]
      simp only [show 2 ^ d ≤ u' + 2 ^ d by omega, show 2 ^ d ≤ v' + 2 ^ d by omega,
        decide_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        add_zero, hlow_eq u' v' hu' hv']
      rw [← ih u' v' hu' hv']
      constructor
      · rintro (((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩) | ((h | ⟨e, he, heq⟩) | ⟨w, hw, heq⟩))
        · have := (he_lt _ h).1; omega
        · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          have he1 : e.1 = u' := by omega
          have he2 : e.2 = v' := by omega
          exact Or.inl (by rwa [← he1, ← he2])
        · have := (Prod.mk.inj heq).1; omega
        · have := (he_lt _ h).1; omega
        · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          have he1 : e.1 = v' := by omega
          have he2 : e.2 = u' := by omega
          exact Or.inr (by rwa [← he1, ← he2])
        · have := (Prod.mk.inj heq).1; omega
      · rintro (h | h)
        · exact Or.inl (Or.inl (Or.inr ⟨(u', v'), h, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨(v', u'), h, rfl⟩))

/-- Static links in `singleSwitchHybrid (hypercubeGraph (8 * m)) 1` have Hamming distance `1`. -/
theorem hasStaticLink_hypercube_iff (m a b : ℕ) :
    (∃ w, (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasStaticLink a b w) ↔
      a < 2 ^ (8 * m) ∧ b < 2 ^ (8 * m) ∧ hcHamming m a b = 1 := by
  simp only [singleSwitchHybrid_eq, HybridNetwork.hasStaticLink_iff, hypercubeGraph_eq]
  simp only [List.length_range]
  constructor
  · rintro ⟨w, e, he, hcases, rfl⟩
    have hm := hc_mem_of_mem_eraseDupsBy he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
    obtain ⟨he'm, hpred⟩ := List.mem_filter.mp he'
    simp only [decide_eq_true_eq] at hpred
    have hab : (a = e'.1 ∧ b = e'.2) ∨ (a = e'.2 ∧ b = e'.1) := by
      rcases min_choice e'.1 e'.2 with h1 | h1 <;>
        rcases max_choice e'.1 e'.2 with h2 | h2 <;>
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        dsimp only at ha hb <;> omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hpred.1, hpred.2.1,
        (hypercubeEdges_iff_hamming_one (8 * m) e'.1 e'.2 hpred.1 hpred.2.1).mp (Or.inl he'm)⟩
    · exact ⟨hpred.2.1, hpred.1,
        (hypercubeEdges_iff_hamming_one (8 * m) e'.2 e'.1 hpred.2.1 hpred.1).mp (Or.inr he'm)⟩
  · rintro ⟨ha, hb, hham⟩
    have he := (hypercubeEdges_iff_hamming_one (8 * m) a b ha hb).mpr hham
    rcases he with h | h
    · refine ⟨1, ⟨min a b, max a b, 1⟩, ?_, ?_, rfl⟩
      · rw [List.mem_eraseDupsBy_eq]
        exact List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr ⟨h, by
          simp [ha, hb, show a ≠ b by intro hc; subst hc; simp [hcHamming] at hham]⟩, rfl⟩
      · by_cases hle : a ≤ b
        · simp [min_eq_left hle, max_eq_right hle]
        · simp [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
    · refine ⟨1, ⟨min b a, max b a, 1⟩, ?_, ?_, rfl⟩
      · rw [List.mem_eraseDupsBy_eq]
        exact List.mem_map.mpr ⟨(b, a), List.mem_filter.mpr ⟨h, by
          simp [ha, hb, show b ≠ a by intro hc; subst hc; simp [hcHamming] at hham]⟩, rfl⟩
      · by_cases hle : b ≤ a
        · simp [min_eq_left hle, max_eq_right hle]
        · simp [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]

/-! ### Bit-level structure of `hcPair`, `hcPort`, `hcClause`, `hcElem` -/

/-- Bits of `hcPair m z` for `z < 2^m`: lower `m` bits are `!z.testBit k`, upper `m` bits are
`z.testBit (k - m)`. -/
theorem testBit_hcPair {m z k : ℕ} (hz : z < 2 ^ m) (_hk : k < 2 * m) :
    (hcPair m z).testBit k = if k < m then !z.testBit k else z.testBit (k - m) := by
  unfold hcPair
  have hcomp_lt : z ^^^ (2 ^ m - 1) < 2 ^ m :=
    Nat.xor_lt_two_pow hz (Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one)
  rw [Nat.mul_comm z (2 ^ m)]
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte, Nat.testBit_two_pow_mul_add _ hcomp_lt,
      Nat.testBit_xor, testBit_two_pow_sub_one hkm, Bool.xor_true]
  · simp only [hkm, ↓reduceIte, Nat.testBit_two_pow_mul_add _ hcomp_lt]

/-- `hcPair m z < 2^(2m)` for `z < 2^m`. -/
theorem hcPair_lt {m z : ℕ} (hz : z < 2 ^ m) : hcPair m z < 2 ^ (2 * m) := by
  unfold hcPair
  have hcomp_lt : z ^^^ (2 ^ m - 1) < 2 ^ m :=
    Nat.xor_lt_two_pow hz (Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one)
  have hpow : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← Nat.pow_add, two_mul]
  rw [hpow]
  have : z * 2 ^ m + (z ^^^ (2 ^ m - 1)) < (z + 1) * 2 ^ m := by nlinarith
  have : (z + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hz
  omega

/-- Helper: bit of `a * 2^s + b` when `b < 2^s`. -/
private theorem testBit_mul_two_pow_add {a b s k : ℕ} (hb : b < 2 ^ s) :
    (a * 2 ^ s + b).testBit k = if k < s then b.testBit k else a.testBit (k - s) := by
  rw [Nat.mul_comm a (2 ^ s), Nat.testBit_two_pow_mul_add _ hb]

/-- Bit of `hcPort m i` (`i < 2^m`). -/
theorem testBit_hcPort {m i k : ℕ} (_hi : i < 2 ^ m) (_hk : k < 8 * m) :
    (hcPort m i).testBit k =
      if k < 6 * m then true
      else (hcPair m i).testBit (k - 6 * m) := by
  unfold hcPort
  rw [testBit_mul_two_pow_add (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)]
  split_ifs with h
  · exact testBit_two_pow_sub_one h
  · rfl

/-- Bit of `hcClause m j` (`j < 2^m`). -/
theorem testBit_hcClause {m j k : ℕ} (hj : j < 2 ^ m) (hk : k < 8 * m) :
    (hcClause m j).testBit k =
      if k < 2 * m then true
      else (hcPair m j).testBit ((k - 2 * m) % (2 * m)) := by
  unfold hcClause
  have hb : hcPair m j < 2 ^ (2 * m) := hcPair_lt hj
  have h1 : 2 ^ (2 * m) - 1 < 2 ^ (2 * m) := Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
  rw [testBit_mul_two_pow_add h1]
  by_cases hk2 : k < 2 * m
  · simp only [hk2, ↓reduceIte]; exact testBit_two_pow_sub_one hk2
  · simp only [hk2, ↓reduceIte, testBit_mul_two_pow_add hb]
    by_cases hk4 : k - 2 * m < 2 * m
    · simp only [hk4, ↓reduceIte, Nat.mod_eq_of_lt hk4]
    · simp only [hk4, ↓reduceIte]
      by_cases hk6 : k - 2 * m - 2 * m < 2 * m
      · simp only [hk6, ↓reduceIte]
        rw [show (k - 2 * m) % (2 * m) = k - 2 * m - 2 * m by
          have h := show k - 2 * m = (k - 2 * m - 2 * m) + 2 * m by omega
          conv_lhs => rw [h]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk6]]
      · simp only [hk6, ↓reduceIte]
        rw [show (k - 2 * m) % (2 * m) = k - 2 * m - 2 * m - 2 * m by
          have h := show k - 2 * m = (k - 2 * m - 2 * m - 2 * m) + 2 * (2 * m) by omega
          conv_lhs => rw [h]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]]

/-- Bit of `hcElem m i` (`i < 2^m`). -/
theorem testBit_hcElem {m i k : ℕ} (hi : i < 2 ^ m) (hk : k < 8 * m) :
    (hcElem m i).testBit k = (hcPair m i).testBit (k % (2 * m)) := by
  unfold hcElem
  have hb : hcPair m i < 2 ^ (2 * m) := hcPair_lt hi
  rw [testBit_mul_two_pow_add hb]
  by_cases hk2 : k < 2 * m
  · simp only [hk2, ↓reduceIte, Nat.mod_eq_of_lt hk2]
  · simp only [hk2, ↓reduceIte, testBit_mul_two_pow_add hb]
    by_cases hk4 : k - 2 * m < 2 * m
    · simp only [hk4, ↓reduceIte]
      rw [show k % (2 * m) = k - 2 * m by
        have h := show k = (k - 2 * m) + 2 * m by omega
        conv_lhs => rw [h]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk4]]
    · simp only [hk4, ↓reduceIte]
      by_cases hk6 : k - 2 * m - 2 * m < 2 * m
      · simp only [hk6, ↓reduceIte]
        rw [show k % (2 * m) = k - 2 * m - 2 * m by
          have h := show k = (k - 2 * m - 2 * m) + 2 * (2 * m) by omega
          conv_lhs => rw [h]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk6]]
      · simp only [hk6, ↓reduceIte]
        rw [show k % (2 * m) = k - 2 * m - 2 * m - 2 * m by
          have h := show k = (k - 2 * m - 2 * m - 2 * m) + 3 * (2 * m) by omega
          conv_lhs => rw [h]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]]

/-- Number of `0`-bits of `hcPair m z` in `0..2m-1` is `m`. -/
theorem hcPair_zeroBits {m z : ℕ} (hz : z < 2 ^ m) :
    ((List.range (2 * m)).filter fun k => !(hcPair m z).testBit k).length = m := by
  have hsplit : List.range (2 * m) = List.range m ++ (List.range m).map (m + ·) := by
    rw [show 2 * m = m + m by omega, List.range_add]
  rw [hsplit, List.filter_append, List.length_append, List.filter_map, List.length_map]
  simp only [Function.comp_def]
  have h1 : ((List.range m).filter fun k => !(hcPair m z).testBit k) =
      (List.range m).filter fun k => z.testBit k := by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [testBit_hcPair hz (by omega)]
    simp only [hk, ↓reduceIte, Bool.not_not]
  have h2 : ((List.range m).filter fun k => !(hcPair m z).testBit (m + k)) =
      (List.range m).filter fun k => !z.testBit k := by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [testBit_hcPair hz (by omega)]
    simp only [show ¬ m + k < m by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [h1, h2]
  have htot := hc_length_filter_add_not (p := fun k => z.testBit k)
    (l := List.range m)
  rw [List.length_range] at htot
  omega

/-- Every port node lies in `V_m` (`hcDist m (hcPort m i) = m`) and `< 2^(8m)`. -/
theorem hcPort_dist {m i : ℕ} (hi : i < 2 ^ m) :
    hcPort m i < 2 ^ (8 * m) ∧ hcDist m (hcPort m i) = m := by
  have hlt : hcPort m i < 2 ^ (8 * m) := by
    unfold hcPort
    have hb := hcPair_lt hi
    have hpow : 2 ^ (8 * m) = 2 ^ (2 * m) * 2 ^ (6 * m) := by rw [← Nat.pow_add]; ring_nf
    rw [hpow]
    have h1 : 2 ^ (6 * m) - 1 < 2 ^ (6 * m) := Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
    have h2 : hcPair m i * 2 ^ (6 * m) + (2 ^ (6 * m) - 1) < (hcPair m i + 1) * 2 ^ (6 * m) := by
      nlinarith
    have h3 : (hcPair m i + 1) * 2 ^ (6 * m) ≤ 2 ^ (2 * m) * 2 ^ (6 * m) :=
      Nat.mul_le_mul_right _ hb
    omega
  refine ⟨hlt, ?_⟩
  unfold hcDist
  rw [show 8 * m = 6 * m + 2 * m by omega, List.range_add, List.filter_append,
      List.length_append, List.filter_map, List.length_map]
  simp only [Function.comp_def]
  have h1 : ((List.range (6 * m)).filter fun k => !(hcPort m i).testBit k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    rw [List.mem_range] at hk
    rw [testBit_hcPort hi (by omega)]
    simp only [hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  have h2 : ((List.range (2 * m)).filter fun k => !(hcPort m i).testBit (6 * m + k)) =
      (List.range (2 * m)).filter fun k => !(hcPair m i).testBit k := by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [testBit_hcPort hi (by omega)]
    simp only [show ¬ 6 * m + k < 6 * m by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [h1, List.length_nil, zero_add, h2, hcPair_zeroBits hi]

private lemma hc_range_8m_filter_length (m : ℕ) (p : ℕ → Bool) :
    ((List.range (8 * m)).filter p).length =
      ((List.range (2 * m)).filter p).length +
      ((List.range (2 * m)).filter fun k => p (2 * m + k)).length +
      ((List.range (2 * m)).filter fun k => p (4 * m + k)).length +
      ((List.range (2 * m)).filter fun k => p (6 * m + k)).length := by
  have hsplit : List.range (8 * m) =
      List.range (2 * m) ++ (List.range (2 * m)).map (2 * m + ·) ++
      (List.range (2 * m)).map (4 * m + ·) ++ (List.range (2 * m)).map (6 * m + ·) := by
    rw [show 8 * m = 6 * m + 2 * m by omega, List.range_add,
        show 6 * m = 4 * m + 2 * m by omega, List.range_add,
        show 4 * m = 2 * m + 2 * m by omega, List.range_add]
  rw [hsplit, List.filter_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append, List.length_append,
      List.filter_map, List.filter_map, List.filter_map,
      List.length_map, List.length_map, List.length_map]
  rfl

private lemma hc_four_digits_lt {s b c : ℕ} (hb : b < s) (hc : c < s) :
    ((b * s + b) * s + b) * s + c < s * s * s * s := by
  have h1 : b * s + b < s * s := by
    have := Nat.mul_le_mul_right s (show b + 1 ≤ s from hb); rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h2 : (b * s + b) * s + b < s * s * s := by
    have := Nat.mul_le_mul_right s (show b * s + b + 1 ≤ s * s from h1)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have := Nat.mul_le_mul_right s (show (b * s + b) * s + b + 1 ≤ s * s * s from h2)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Every clause node lies in `V_{3m}` and `< 2^(8m)`. -/
theorem hcClause_dist {m j : ℕ} (hj : j < 2 ^ m) :
    hcClause m j < 2 ^ (8 * m) ∧ hcDist m (hcClause m j) = 3 * m := by
  have hb := hcPair_lt hj
  have hlt : hcClause m j < 2 ^ (8 * m) := by
    unfold hcClause; dsimp only
    have hpow : 2 ^ (8 * m) = 2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ (2 * m) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; ring_nf
    rw [hpow]
    exact hc_four_digits_lt hb (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos)
  refine ⟨hlt, ?_⟩
  unfold hcDist
  rw [hc_range_8m_filter_length]
  have h0 : ((List.range (2 * m)).filter fun k => !(hcClause m j).testBit k) = [] := by
    rw [List.filter_eq_nil_iff]; intro k hk; rw [List.mem_range] at hk
    rw [testBit_hcClause hj (by omega)]
    simp only [hk, ↓reduceIte, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  have hseg : ∀ c, c ∈ [2 * m, 4 * m, 6 * m] →
      ((List.range (2 * m)).filter fun k => !(hcClause m j).testBit (c + k)) =
      (List.range (2 * m)).filter fun k => !(hcPair m j).testBit k := fun c hc => by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [testBit_hcClause hj (by omega)]
      simp only [show ¬ 2 * m + k < 2 * m by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt hk]
    · rw [testBit_hcClause hj (by omega)]
      simp only [show ¬ 4 * m + k < 2 * m by omega, ↓reduceIte,
        show 4 * m + k - 2 * m = k + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · rw [testBit_hcClause hj (by omega)]
      simp only [show ¬ 6 * m + k < 2 * m by omega, ↓reduceIte,
        show 6 * m + k - 2 * m = k + 2 * (2 * m) by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hk]
  rw [h0, List.length_nil, zero_add, hseg _ (by simp), hseg _ (by simp), hseg _ (by simp),
      hcPair_zeroBits hj]
  omega

/-- Every associate clause node (`m ≥ 2`, `t < 3`) lies in `V_{3m+1}` and `< 2^(8m)`. -/
theorem hcAssocClause_dist {m j t : ℕ} (hm : 2 ≤ m) (hj : j < 2 ^ m) (ht : t < 3) :
    hcAssocClause m j t < 2 ^ (8 * m) ∧ hcDist m (hcAssocClause m j t) = 3 * m + 1 := by
  obtain ⟨hclt, hcd⟩ := hcClause_dist hj
  have h2t : 2 ^ t < 2 ^ (8 * m) := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨Nat.xor_lt_two_pow hclt h2t, ?_⟩
  have hbit_flip : ∀ k < 8 * m,
      (hcAssocClause m j t).testBit k =
        if k = t then false else (hcClause m j).testBit k := fun k hk => by
    unfold hcAssocClause
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hkt : k = t
    · subst hkt
      simp only [↓reduceIte, testBit_hcClause hj hk, show k < 2 * m by omega,
        decide_true, Bool.xor_true, Bool.not_true]
    · simp only [hkt, show ¬ t = k from Ne.symm hkt, decide_false, Bool.xor_false, ↓reduceIte]
  have hsplit : ((List.range (8 * m)).filter fun k => !(hcAssocClause m j t).testBit k).length =
      ((List.range (8 * m)).filter fun k => !(hcClause m j).testBit k).length + 1 := by
    have hnd1 := (List.nodup_range (n := 8 * m)).filter (fun k => !(hcAssocClause m j t).testBit k)
    have hnd2 := (List.nodup_range (n := 8 * m)).filter (fun k => !(hcClause m j).testBit k)
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    have hins : ((List.range (8 * m)).filter fun k => !(hcAssocClause m j t).testBit k).toFinset =
        insert t (((List.range (8 * m)).filter fun k => !(hcClause m j).testBit k).toFinset) := by
      ext k
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_filter, List.mem_range]
      constructor
      · intro ⟨hk, hnb⟩
        rw [hbit_flip k hk] at hnb
        split_ifs at hnb with hkt
        · exact Or.inl hkt
        · exact Or.inr ⟨hk, hnb⟩
      · rintro (rfl | ⟨hk, hnb⟩)
        · refine ⟨by omega, ?_⟩; simp only [hbit_flip k (by omega), ↓reduceIte, Bool.not_false]
        · refine ⟨hk, ?_⟩; rw [hbit_flip k hk]; split_ifs
          · rfl
          · exact hnb
    have hnot : t ∉ ((List.range (8 * m)).filter fun k => !(hcClause m j).testBit k).toFinset := by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, not_and]
      intro _; simp only [testBit_hcClause hj (by omega), show t < 2 * m by omega, ↓reduceIte,
        Bool.not_true, Bool.false_eq_true, not_false_eq_true]
    rw [hins, Finset.card_insert_of_notMem hnot]
  unfold hcDist at hcd ⊢
  omega

/-- Every element node lies in `V_{4m}` and `< 2^(8m)`. -/
theorem hcElem_dist {m i : ℕ} (hi : i < 2 ^ m) :
    hcElem m i < 2 ^ (8 * m) ∧ hcDist m (hcElem m i) = 4 * m := by
  have hb := hcPair_lt hi
  have hlt : hcElem m i < 2 ^ (8 * m) := by
    unfold hcElem; dsimp only
    have hpow : 2 ^ (8 * m) = 2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ (2 * m) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; ring_nf
    rw [hpow]; exact hc_four_digits_lt hb hb
  refine ⟨hlt, ?_⟩
  unfold hcDist
  rw [hc_range_8m_filter_length]
  have hseg : ∀ c, c ∈ [0, 2 * m, 4 * m, 6 * m] →
      ((List.range (2 * m)).filter fun k => !(hcElem m i).testBit (c + k)) =
      (List.range (2 * m)).filter fun k => !(hcPair m i).testBit k := fun c hc => by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [testBit_hcElem hi (by omega), Nat.zero_add, Nat.mod_eq_of_lt hk]
    · rw [testBit_hcElem hi (by omega), show 2 * m + k = k + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · rw [testBit_hcElem hi (by omega), show 4 * m + k = k + 2 * (2 * m) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    · rw [testBit_hcElem hi (by omega), show 6 * m + k = k + 3 * (2 * m) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have h0 := hseg 0 (by simp); simp only [zero_add] at h0
  rw [h0, hseg _ (by simp), hseg _ (by simp), hseg _ (by simp), hcPair_zeroBits hi]
  omega

/-- Every associate element node (`m ≥ 2`, `t < 2`) lies in `V_{4m-1} ∪ V_{4m+1}` and `< 2^(8m)`. -/
theorem hcAssocElem_dist {m i t : ℕ} (hm : 2 ≤ m) (hi : i < 2 ^ m) (ht : t < 2) :
    hcAssocElem m i t < 2 ^ (8 * m) ∧
    (hcDist m (hcAssocElem m i t) = 4 * m - 1 ∨ hcDist m (hcAssocElem m i t) = 4 * m + 1) := by
  obtain ⟨helt, hed⟩ := hcElem_dist hi
  have h2t : 2 ^ t < 2 ^ (8 * m) := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨Nat.xor_lt_two_pow helt h2t, ?_⟩
  have hham : hcHamming m (hcElem m i) (hcAssocElem m i t) = 1 := by
    unfold hcHamming hcAssocElem
    have hflt : ((List.range (8 * m)).filter fun k =>
        (hcElem m i).testBit k != ((hcElem m i) ^^^ 2 ^ t).testBit k) = [t] := by
      have hnd := (List.nodup_range (n := 8 * m)).filter (fun k =>
        (hcElem m i).testBit k != ((hcElem m i) ^^^ 2 ^ t).testBit k)
      have hset : ((List.range (8 * m)).filter fun k =>
          (hcElem m i).testBit k != ((hcElem m i) ^^^ 2 ^ t).testBit k).toFinset = {t} := by
        ext k
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_singleton,
          Nat.testBit_xor, Nat.testBit_two_pow]
        constructor
        · intro ⟨_, hne⟩
          by_cases htk : t = k
          · exact htk.symm
          · simp [htk] at hne
        · rintro rfl; exact ⟨by omega, by simp⟩
      have hcard := List.toFinset_card_of_nodup hnd
      rw [hset, Finset.card_singleton] at hcard
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hcard.symm
      have hat : a ∈ ({t} : Finset ℕ) := by rw [← hset, List.mem_toFinset, ha]; simp
      rw [Finset.mem_singleton] at hat; subst hat; exact ha
    rw [hflt]; rfl
  have h1 := hcDist_le_add_hcHamming m (hcElem m i) (hcAssocElem m i t)
  have h2 := hcDist_le_add_hcHamming m (hcAssocElem m i t) (hcElem m i)
  rw [hcHamming_symm] at h2
  have hpar : hcDist m (hcAssocElem m i t) ≠ hcDist m (hcElem m i) := by
    -- Flipping bit `t` changes parity of `hcDist` by 1!
    intro heq
    have hsum_mod : (hcDist m (hcAssocElem m i t) + hcDist m (hcElem m i)) % 2 = 1 := by
      have haux : ∀ k, k < 8 * m →
          ((if !(hcAssocElem m i t).testBit k then 1 else 0) +
           (if !(hcElem m i).testBit k then 1 else 0)) % 2 =
          if k = t then 1 else 0 := fun k _ => by
        unfold hcAssocElem
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases htk : t = k
        · subst htk; cases (hcElem m i).testBit t <;> simp
        · have hkt : k ≠ t := Ne.symm htk
          simp [htk, hkt]; cases (hcElem m i).testBit k <;> simp
      have hdist_sum : ∀ z, hcDist m z =
          ((List.range (8 * m)).map fun k => if !z.testBit k then 1 else 0).sum := fun z => by
        unfold hcDist
        induction List.range (8 * m) with
        | nil => simp
        | cons a as ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases z.testBit a <;> simp [ih]; omega
      rw [hdist_sum, hdist_sum]
      have hcombine : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (l.map f).sum + (l.map g).sum = (l.map fun k => f k + g k).sum := fun l f g => by
        induction l with | nil => simp | cons a as ih => simp; omega
      rw [hcombine]
      have hmod_sum : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ k ∈ l, f k % 2 = g k % 2) →
          (l.map f).sum % 2 = (l.map g).sum % 2 := fun l f g h => by
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := h a List.mem_cons_self
          have has := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
          omega
      rw [hmod_sum (List.range (8 * m)) _ (fun k => if k = t then 1 else 0)
          (fun k hk => by rw [haux k (List.mem_range.mp hk)]; split_ifs <;> rfl)]
      rw [← sum_range_eq_list_sum, Finset.sum_ite_eq' (Finset.range (8 * m)) t]
      simp only [Finset.mem_range.mpr (by omega : t < 8 * m), ↓reduceIte]
    omega
  omega

/-- Distinct `hcPair m z₁` and `hcPair m z₂` differ in at least `2` bits below `2m`. -/
theorem hcPair_hamming_ge_two {m z₁ z₂ : ℕ} (h1 : z₁ < 2 ^ m) (h2 : z₂ < 2 ^ m) (hne : z₁ ≠ z₂) :
    2 ≤ ((List.range (2 * m)).filter fun k =>
      (hcPair m z₁).testBit k != (hcPair m z₂).testBit k).length := by
  have hex : ∃ k₀ < m, z₁.testBit k₀ ≠ z₂.testBit k₀ := by
    by_contra hall; push Not at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    by_cases hkm : k < m
    · exact hall k hkm
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))]
  obtain ⟨k₀, hk₀, hdiff⟩ := hex
  have hsub : ({k₀, k₀ + m} : Finset ℕ) ⊆
      ((List.range (2 * m)).filter fun k =>
        (hcPair m z₁).testBit k != (hcPair m z₂).testBit k).toFinset := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    rcases hk with rfl | rfl
    · refine ⟨by omega, ?_⟩
      rw [testBit_hcPair h1 (by omega), testBit_hcPair h2 (by omega)]
      simp only [hk₀, ↓reduceIte]
      cases hz1 : z₁.testBit k <;> cases hz2 : z₂.testBit k <;> simp_all
    · refine ⟨by omega, ?_⟩
      rw [testBit_hcPair h1 (by omega), testBit_hcPair h2 (by omega)]
      simp only [show ¬ k₀ + m < m by omega, ↓reduceIte, Nat.add_sub_cancel]
      cases hz1 : z₁.testBit k₀ <;> cases hz2 : z₂.testBit k₀ <;> simp_all
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega : k₀ ≠ k₀ + m)] at hcard
  exact hcard

/-- Distinct clause nodes (and their associates) are at Hamming distance `≥ 6` in `Q_{8m}`. -/
theorem hcAssocClause_hamming_ge_six {m j₁ j₂ t₁ t₂ : ℕ} (hm : 2 ≤ m)
    (h1 : j₁ < 2 ^ m) (h2 : j₂ < 2 ^ m) (hne : j₁ ≠ j₂) (ht1 : t₁ < 3) (ht2 : t₂ < 3) :
    6 ≤ hcHamming m (hcAssocClause m j₁ t₁) (hcAssocClause m j₂ t₂) := by
  have hpair := hcPair_hamming_ge_two h1 h2 hne
  unfold hcHamming
  rw [hc_range_8m_filter_length]
  have hseg : ∀ c, c ∈ [2 * m, 4 * m, 6 * m] →
      ((List.range (2 * m)).filter fun k =>
        (hcAssocClause m j₁ t₁).testBit (c + k) != (hcAssocClause m j₂ t₂).testBit (c + k)) =
      ((List.range (2 * m)).filter fun k =>
        (hcPair m j₁).testBit k != (hcPair m j₂).testBit k) := fun c hc => by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hbit : ∀ j t, j < 2 ^ m → t < 3 → (hcAssocClause m j t).testBit (c + k) =
        (hcPair m j).testBit k := fun j t hj ht => by
      unfold hcAssocClause
      rw [Nat.testBit_xor, Nat.testBit_two_pow,
        testBit_hcClause hj (by rcases hc with rfl | rfl | rfl <;> omega)]
      simp only [show ¬ t = c + k by rcases hc with rfl | rfl | rfl <;> omega,
        decide_false, Bool.xor_false,
        show ¬ c + k < 2 * m by rcases hc with rfl | rfl | rfl <;> omega, ↓reduceIte]
      rcases hc with rfl | rfl | rfl
      · rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hk]
      · rw [show 4 * m + k - 2 * m = k + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · rw [show 6 * m + k - 2 * m = k + 2 * (2 * m) by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hk]
    rw [hbit j₁ t₁ h1 ht1, hbit j₂ t₂ h2 ht2]
  rw [hseg _ (by simp), hseg _ (by simp), hseg _ (by simp)]
  omega

/-- Distinct element nodes are at Hamming distance `≥ 8` in `Q_{8m}`. -/
theorem hcElem_hamming_ge_eight {m i₁ i₂ : ℕ} (h1 : i₁ < 2 ^ m) (h2 : i₂ < 2 ^ m) (hne : i₁ ≠ i₂) :
    8 ≤ hcHamming m (hcElem m i₁) (hcElem m i₂) := by
  have hpair := hcPair_hamming_ge_two h1 h2 hne
  unfold hcHamming
  rw [hc_range_8m_filter_length]
  have hseg : ∀ c, c ∈ [0, 2 * m, 4 * m, 6 * m] →
      ((List.range (2 * m)).filter fun k =>
        (hcElem m i₁).testBit (c + k) != (hcElem m i₂).testBit (c + k)) =
      ((List.range (2 * m)).filter fun k =>
        (hcPair m i₁).testBit k != (hcPair m i₂).testBit k) := fun c hc => by
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [testBit_hcElem h1 (by omega), testBit_hcElem h2 (by omega),
          Nat.zero_add, Nat.mod_eq_of_lt hk]
    · rw [testBit_hcElem h1 (by omega), testBit_hcElem h2 (by omega),
          show 2 * m + k = k + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · rw [testBit_hcElem h1 (by omega), testBit_hcElem h2 (by omega),
          show 4 * m + k = k + 2 * (2 * m) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    · rw [testBit_hcElem h1 (by omega), testBit_hcElem h2 (by omega),
          show 6 * m + k = k + 3 * (2 * m) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have h0 := hseg 0 (by simp); simp only [zero_add] at h0
  rw [h0, hseg _ (by simp), hseg _ (by simp), hseg _ (by simp)]
  omega

/-- Distinct associate element nodes are at Hamming distance `≥ 6` (distinct `i`) or `= 2` (same
  `i`). -/
theorem hcAssocElem_hamming_ge_two {m i₁ i₂ t₁ t₂ : ℕ} (hm : 2 ≤ m)
    (h1 : i₁ < 2 ^ m) (h2 : i₂ < 2 ^ m) (ht1 : t₁ < 2) (ht2 : t₂ < 2)
    (hne : (i₁, t₁) ≠ (i₂, t₂)) :
    2 ≤ hcHamming m (hcAssocElem m i₁ t₁) (hcAssocElem m i₂ t₂) := by
  by_cases hi : i₁ = i₂
  · subst hi
    have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
    have hsub : ({t₁, t₂} : Finset ℕ) ⊆
        ((List.range (8 * m)).filter fun k =>
          (hcAssocElem m i₁ t₁).testBit k != (hcAssocElem m i₁ t₂).testBit k).toFinset := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, hcAssocElem,
        Nat.testBit_xor, Nat.testBit_two_pow]
      rcases hk with rfl | rfl
      · refine ⟨by omega, ?_⟩
        simp only [decide_true, show ¬ t₂ = k from htne.symm, decide_false]
        cases (hcElem m i₁).testBit k <;> simp
      · refine ⟨by omega, ?_⟩
        simp only [decide_true, show ¬ t₁ = k from htne, decide_false]
        cases (hcElem m i₁).testBit k <;> simp
    unfold hcHamming
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair htne] at hc
    exact hc
  · have h8 := hcElem_hamming_ge_eight h1 h2 hi
    have h1a : hcHamming m (hcElem m i₁) (hcAssocElem m i₁ t₁) ≤ 1 := by
      have hsub : ((List.range (8 * m)).filter fun k =>
          (hcElem m i₁).testBit k != (hcAssocElem m i₁ t₁).testBit k).toFinset ⊆ {t₁} := by
        intro k hk
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, hcAssocElem,
          Nat.testBit_xor, Nat.testBit_two_pow, Finset.mem_singleton] at hk ⊢
        by_contra hne'; simp [Ne.symm hne'] at hk
      unfold hcHamming
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact (Finset.card_le_card hsub).trans (by simp)
    have h2a : hcHamming m (hcElem m i₂) (hcAssocElem m i₂ t₂) ≤ 1 := by
      have hsub : ((List.range (8 * m)).filter fun k =>
          (hcElem m i₂).testBit k != (hcAssocElem m i₂ t₂).testBit k).toFinset ⊆ {t₂} := by
        intro k hk
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, hcAssocElem,
          Nat.testBit_xor, Nat.testBit_two_pow, Finset.mem_singleton] at hk ⊢
        by_contra hne'; simp [Ne.symm hne'] at hk
      unfold hcHamming
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact (Finset.card_le_card hsub).trans (by simp)
    have ht1' := hcHamming_triangle m (hcElem m i₁) (hcAssocElem m i₁ t₁) (hcElem m i₂)
    have ht2' := hcHamming_triangle m (hcAssocElem m i₁ t₁) (hcAssocElem m i₂ t₂) (hcElem m i₂)
    rw [hcHamming_symm m (hcAssocElem m i₂ t₂) (hcElem m i₂)] at ht2'
    omega

/-- Injectivity of `hcPort m`, `hcClause m`, `hcAssocClause m`, `hcElem m`. -/
theorem hcPort_inj {m i₁ i₂ : ℕ} (h1 : i₁ < 2 ^ m) (h2 : i₂ < 2 ^ m)
    (heq : hcPort m i₁ = hcPort m i₂) : i₁ = i₂ := by
  by_contra hne; have h2m := hcPair_hamming_ge_two h1 h2 hne
  have h0 : ((List.range (2 * m)).filter fun k =>
      (hcPair m i₁).testBit k != (hcPair m i₂).testBit k) = [] := by
    rw [List.filter_eq_nil_iff]; intro k hk; rw [List.mem_range] at hk
    have hbit := congrArg (fun v => v.testBit (k + 6 * m)) heq
    rw [testBit_hcPort h1 (by omega), testBit_hcPort h2 (by omega)] at hbit
    simp only [show ¬ k + 6 * m < 6 * m by omega, ↓reduceIte, Nat.add_sub_cancel] at hbit
    simp [hbit]
  simp [h0] at h2m

theorem hcElem_inj {m i₁ i₂ : ℕ} (h1 : i₁ < 2 ^ m) (h2 : i₂ < 2 ^ m)
    (heq : hcElem m i₁ = hcElem m i₂) : i₁ = i₂ := by
  by_contra hne; have :=
    hcElem_hamming_ge_eight h1 h2 hne; rw [heq] at this; simp [hcHamming] at this

theorem hcAssocClause_inj {m j₁ j₂ t₁ t₂ : ℕ} (hm : 2 ≤ m)
    (h1 : j₁ < 2 ^ m) (h2 : j₂ < 2 ^ m) (ht1 : t₁ < 3) (ht2 : t₂ < 3)
    (heq : hcAssocClause m j₁ t₁ = hcAssocClause m j₂ t₂) : j₁ = j₂ ∧ t₁ = t₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne; have := hcAssocClause_hamming_ge_six hm h1 h2 hne ht1 ht2
    rw [heq] at this; simp [hcHamming] at this
  subst hj; refine ⟨rfl, ?_⟩; by_contra htne
  have hbit := congrArg (fun v => v.testBit t₁) heq; unfold hcAssocClause at hbit
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true,
    show ¬ t₂ = t₁ from Ne.symm htne, decide_false] at hbit
  cases (hcClause m j₁).testBit t₁ <;> simp at hbit

/-! ### Claim `clm:matching`: non-adjacent perfect matching on `W \ (X ∪ X^{⊕01} ∪ X^{⊕10})` -/

/-- Evenness of any finite set carrying a fixed-point-free involution. -/
private theorem even_card_of_invol {S : Finset ℕ} (f : ℕ → ℕ)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    S.card % 2 = 0 := by
  classical
  suffices ∀ n (T : Finset ℕ), T.card = n →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → T.card % 2 = 0 from
    this S.card S rfl hmem hinv hne
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hcard hm hi hn; by_cases hT : T = ∅
    · subst hT; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      let T' := (T.erase a).erase (f a)
      have hfa_er : f a ∈ T.erase a := Finset.mem_erase.mpr ⟨hn a ha, hm a ha⟩
      have hcard' : T'.card + 2 = n := by
        have h1 := Finset.card_erase_add_one ha
        have h2 : T'.card + 1 = (T.erase a).card := Finset.card_erase_add_one hfa_er
        omega
      have hsub : T' ⊆ T := fun x hx => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      have hm' : ∀ x ∈ T', f x ∈ T' := fun x hx => by
        have hx1 := Finset.mem_erase.mp hx; have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨fun hc => hx2.1 (by rw [← hi x hx2.2, hc, hi a ha]),
          Finset.mem_erase.mpr ⟨fun hc => hx1.1 (by rw [← hi x hx2.2, hc]), hm x hx2.2⟩⟩
      have hrec := ih T'.card (by omega) T' rfl hm' (fun x hx => hi x (hsub hx))
        (fun x hx => hn x (hsub hx))
      omega

/-- **Claim (`clm:matching`)**: `hcMatchingPairs m n` is a perfect matching of
`W \ (X ∪ X^{⊕01} ∪ X^{⊕10})` (for even `n` with `3n ≤ 2^m` and `m ≥ 6`) such that no matched
pair `(u, v)` is joined by a static link of `Q_{8m}`. -/
theorem claim_matching {m n : ℕ} (hm : 6 ≤ m) (hnev : n % 2 = 0) (hn : 3 * n ≤ 2 ^ m) :
    let Wrem := (List.range (2 ^ (8 * m))).filter fun v =>
      let d := hcDist m v
      decide (4 * m - 3 ≤ d ∧ d ≤ 4 * m + 3) && decide (v ∉ hcElemAssocList m n)
    (∀ p ∈ hcMatchingPairs m n,
      p.1 ∈ Wrem ∧ p.2 ∈ Wrem ∧ p.1 ≠ p.2 ∧
      ¬ ∃ w, (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasStaticLink p.1 p.2 w) ∧
    (∀ p₁ ∈ hcMatchingPairs m n, ∀ p₂ ∈ hcMatchingPairs m n, p₁ ≠ p₂ →
      p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) ∧
    (∀ v ∈ Wrem, ∃ p ∈ hcMatchingPairs m n, p.1 = v ∨ p.2 = v) := by
  intro Wrem
  -- First prove both `hcWEven m n` and `hcWOdd m n` have even length!
  have hWev_even : (hcWEven (2 ^ (8 * m)) m n).length % 2 = 0 := by
    have hnd : (hcWEven (2 ^ (8 * m)) m n).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    -- `hcWEven = (W ∩ even) \ X` (since `X^{⊕01} ∪ X^{⊕10}` has odd `hcDist`!)
    let We := ((Finset.range (2 ^ (8 * m))).filter fun v =>
      4 * m - 3 ≤ hcDist m v ∧ hcDist m v ≤ 4 * m + 3 ∧ hcDist m v % 2 = 0)
    let Xf := (Finset.range (3 * n)).image (hcElem m)
    have heq_set : (hcWEven (2 ^ (8 * m)) m n).toFinset = We \ Xf := by
      ext v
      simp only [hcWEven, We, Xf, List.mem_toFinset, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hv, hd, hnot⟩
        refine ⟨⟨hv, hd⟩, ?_⟩
        rintro ⟨i, hi, rfl⟩
        exact hnot (by
          simp only [hcElemAssocList, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨i, hi, Or.inl rfl⟩)
      · rintro ⟨⟨hv, hd⟩, hnot⟩
        refine ⟨hv, hd, fun hmem => ?_⟩
        simp only [hcElemAssocList, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        obtain ⟨i, hi, rfl | rfl | rfl⟩ := hmem
        · exact hnot ⟨i, hi, rfl⟩
        · have := (hcAssocElem_dist (by omega) (lt_of_lt_of_le hi hn) (by omega : 0 < 2)).2
          omega
        · have := (hcAssocElem_dist (by omega) (lt_of_lt_of_le hi hn) (by omega : 1 < 2)).2
          omega
    have hX_sub : Xf ⊆ We := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hlt, hed⟩ := hcElem_dist (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)
      simp only [We, Finset.mem_filter, Finset.mem_range, hed]
      exact ⟨hlt, by omega, by omega, by omega⟩
    have hWe_even : We.card % 2 = 0 := by
      refine even_card_of_invol (hcComp m) (fun v hv => ?_) (fun v _ => hcComp_hcComp m v)
        (fun v _ => hcComp_ne (by omega))
      simp only [We, Finset.mem_filter, Finset.mem_range] at hv ⊢
      rw [hcDist_hcComp]
      exact ⟨hcComp_lt hv.1, by omega, by omega, by omega⟩
    have hX_card : Xf.card = 3 * n := by
      rw [Finset.card_image_of_injOn (fun a ha b hb h =>
        hcElem_inj (lt_of_lt_of_le (Finset.mem_range.mp ha) hn)
          (lt_of_lt_of_le (Finset.mem_range.mp hb) hn) h), Finset.card_range]
    rw [heq_set, Finset.card_sdiff_of_subset hX_sub, hX_card]
    omega
  have hWod_even : (hcWOdd (2 ^ (8 * m)) m n).length % 2 = 0 := by
    have hnd : (hcWOdd (2 ^ (8 * m)) m n).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    let Wo := ((Finset.range (2 ^ (8 * m))).filter fun v =>
      4 * m - 3 ≤ hcDist m v ∧ hcDist m v ≤ 4 * m + 3 ∧ hcDist m v % 2 = 1)
    let XAf := ((Finset.range (3 * n)) ×ˢ (Finset.range 2)).image fun p => hcAssocElem m p.1 p.2
    have heq_set : (hcWOdd (2 ^ (8 * m)) m n).toFinset = Wo \ XAf := by
      ext v
      simp only [hcWOdd, Wo, XAf, List.mem_toFinset, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_range, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hv, hd, hnot⟩
        refine ⟨⟨hv, hd⟩, ?_⟩
        rintro ⟨⟨i, t⟩, ⟨hi, ht⟩, rfl⟩
        have ht01 : t = 0 ∨ t = 1 := by omega
        exact hnot (by
          simp only [hcElemAssocList, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          rcases ht01 with rfl | rfl
          · exact ⟨i, hi, Or.inr (Or.inl rfl)⟩
          · exact ⟨i, hi, Or.inr (Or.inr rfl)⟩)
      · rintro ⟨⟨hv, hd⟩, hnot⟩
        refine ⟨hv, hd, fun hmem => ?_⟩
        simp only [hcElemAssocList, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        obtain ⟨i, hi, rfl | rfl | rfl⟩ := hmem
        · have := (hcElem_dist (lt_of_lt_of_le hi hn)).2; omega
        · exact hnot ⟨(i, 0), ⟨hi, by omega⟩, rfl⟩
        · exact hnot ⟨(i, 1), ⟨hi, by omega⟩, rfl⟩
    have hXA_sub : XAf ⊆ Wo := by
      intro v hv
      obtain ⟨⟨i, t⟩, hmem, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hi, ht⟩ := Finset.mem_product.mp hmem
      obtain ⟨hlt, hed⟩ := hcAssocElem_dist (by omega)
        (lt_of_lt_of_le (Finset.mem_range.mp hi) hn) (Finset.mem_range.mp ht)
      simp only [Wo, Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt, ?_⟩; rcases hed with h | h <;> rw [h] <;> omega
    have hWo_even : Wo.card % 2 = 0 := by
      refine even_card_of_invol (hcComp m) (fun v hv => ?_) (fun v _ => hcComp_hcComp m v)
        (fun v _ => hcComp_ne (by omega))
      simp only [Wo, Finset.mem_filter, Finset.mem_range] at hv ⊢
      rw [hcDist_hcComp]
      exact ⟨hcComp_lt hv.1, by omega, by omega, by omega⟩
    have hXA_card : XAf.card = 6 * n := by
      rw [Finset.card_image_of_injOn (fun a ha b hb h => by
        have ha' := Finset.mem_product.mp ha
        have hb' := Finset.mem_product.mp hb
        by_contra hne
        have := hcAssocElem_hamming_ge_two (by omega)
          (lt_of_lt_of_le (Finset.mem_range.mp ha'.1) hn)
          (lt_of_lt_of_le (Finset.mem_range.mp hb'.1) hn)
          (Finset.mem_range.mp ha'.2) (Finset.mem_range.mp hb'.2)
          (fun hc => hne (Prod.ext (Prod.mk.inj hc).1 (Prod.mk.inj hc).2))
        rw [h] at this; simp [hcHamming] at this)]
      simp; omega
    rw [heq_set, Finset.card_sdiff_of_subset hXA_sub, hXA_card]
    omega
  -- Generic properties of `hcPairUp` on a `Nodup` even-length list!
  have hpairUp_props : ∀ (l : List ℕ), l.Nodup → l.length % 2 = 0 →
      (∀ p ∈ hcPairUp l, p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 ≠ p.2) ∧
      (∀ p₁ ∈ hcPairUp l, ∀ p₂ ∈ hcPairUp l, p₁ ≠ p₂ →
        p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) ∧
      (∀ v ∈ l, ∃ p ∈ hcPairUp l, p.1 = v ∨ p.2 = v) := by
    intro l hnd hev
    have hget : ∀ i (hi : i < l.length), l.getD i 0 = l[i]'hi := fun i hi =>
      List.getD_eq_getElem l 0 hi
    refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_, fun v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at hi
      refine ⟨hc_getD_mem_of_lt (by omega), hc_getD_mem_of_lt (by omega), fun hc => ?_⟩
      rw [hget _ (by omega), hget _ (by omega)] at hc
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨2 * i, by omega⟩) (a₂ := ⟨2 * i + 1, by omega⟩) hc)
      dsimp only at this; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp₂
      rw [List.mem_range] at hi hj
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hinj : ∀ a < l.length, ∀ b < l.length, l.getD a 0 = l.getD b 0 → a = b :=
        fun a ha b hb h => by
          rw [hget a ha, hget b hb] at h
          exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
      exact ⟨fun h => hij (by have := hinj _ (by omega) _ (by omega) h; omega),
             fun h => hij (by have := hinj _ (by omega) _ (by omega) h; omega),
             fun h => hij (by have := hinj _ (by omega) _ (by omega) h; omega),
             fun h => hij (by have := hinj _ (by omega) _ (by omega) h; omega)⟩
    · have hi := List.idxOf_lt_length_of_mem hv
      refine ⟨(l.getD (2 * (l.idxOf v / 2)) 0, l.getD (2 * (l.idxOf v / 2) + 1) 0),
        List.mem_map.mpr ⟨l.idxOf v / 2, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      by_cases hmod : l.idxOf v % 2 = 0
      · left; rw [show 2 * (l.idxOf v / 2) = l.idxOf v by omega, hget _ hi, List.getElem_idxOf hi]
      · right; rw [show 2 * (l.idxOf v / 2) + 1 = l.idxOf v by omega, hget _ hi,
          List.getElem_idxOf hi]
  obtain ⟨he_m, he_d, he_c⟩ :=
    hpairUp_props (hcWEven (2 ^ (8 * m)) m n) (List.nodup_range.filter _) hWev_even
  obtain ⟨ho_m, ho_d, ho_c⟩ :=
    hpairUp_props (hcWOdd (2 ^ (8 * m)) m n) (List.nodup_range.filter _) hWod_even
  have he_Wrem : ∀ v ∈ hcWEven (2 ^ (8 * m)) m n, v ∈ Wrem ∧ hcDist m v % 2 = 0 := fun v hv => by
    simp only [hcWEven, Wrem, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hv ⊢
    exact ⟨⟨hv.1, ⟨hv.2.1.1, hv.2.1.2.1⟩, hv.2.2⟩, hv.2.1.2.2⟩
  have ho_Wrem : ∀ v ∈ hcWOdd (2 ^ (8 * m)) m n, v ∈ Wrem ∧ hcDist m v % 2 = 1 := fun v hv => by
    simp only [hcWOdd, Wrem, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hv ⊢
    exact ⟨⟨hv.1, ⟨hv.2.1.1, hv.2.1.2.1⟩, hv.2.2⟩, hv.2.1.2.2⟩
  have hno_stat : ∀ u v, hcDist m u % 2 = hcDist m v % 2 →
      ¬ ∃ w, (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasStaticLink u v w := by
    intro u v hpar hst
    obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m u v).mp hst
    have h1 := hcDist_le_add_hcHamming m u v
    have h2 := hcDist_le_add_hcHamming m v u
    rw [hcHamming_symm] at h2
    -- Parity of `hcDist` differs when `hcHamming = 1`!
    -- Specifically, `hcDist m u + hcDist m v ≡ hcHamming m u v ≡ 1 (mod 2)`!
    have hmod_add : (hcDist m u + hcDist m v) % 2 = 1 := by
      have hdist_sum : ∀ z, hcDist m z =
          ((List.range (8 * m)).map fun k => if !z.testBit k then 1 else 0).sum := fun z => by
        unfold hcDist
        induction List.range (8 * m) with
        | nil => simp
        | cons a as ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]
                          cases z.testBit a <;> simp [ih]; omega
      have hham_sum : hcHamming m u v =
          ((List.range (8 * m)).map fun k => if u.testBit k != v.testBit k then 1 else 0).sum := by
        unfold hcHamming
        induction List.range (8 * m) with
        | nil => simp
        | cons a as ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]
                          cases u.testBit a <;> cases v.testBit a <;> simp [ih] <;> omega
      have hcomb : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (l.map f).sum + (l.map g).sum = (l.map fun k => f k + g k).sum := fun l f g => by
        induction l with | nil => simp | cons a as ih => simp; omega
      have hms : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ k ∈ l, f k % 2 = g k % 2) →
          (l.map f).sum % 2 = (l.map g).sum % 2 := fun l f g h => by
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := h a List.mem_cons_self
          have has := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
          omega
      rw [hdist_sum, hdist_sum, hcomb, hms _ _
        (fun k => if u.testBit k != v.testBit k then 1 else 0)
        (fun k _ => by cases u.testBit k <;> cases v.testBit k <;> simp), ← hham_sum, hham]
    omega
  refine ⟨fun p hp => ?_, fun p₁ hp₁ p₂ hp₂ hne => ?_, fun v hv => ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · obtain ⟨h1, h2, h3⟩ := he_m p h
      exact ⟨(he_Wrem _ h1).1, (he_Wrem _ h2).1, h3,
        hno_stat _ _ ((he_Wrem _ h1).2.trans (he_Wrem _ h2).2.symm)⟩
    · obtain ⟨h1, h2, h3⟩ := ho_m p h
      exact ⟨(ho_Wrem _ h1).1, (ho_Wrem _ h2).1, h3,
        hno_stat _ _ ((ho_Wrem _ h1).2.trans (ho_Wrem _ h2).2.symm)⟩
  · rcases List.mem_append.mp hp₁ with h1 | h1 <;> rcases List.mem_append.mp hp₂ with h2 | h2
    · exact he_d p₁ h1 p₂ h2 hne
    · have a1 := he_m p₁ h1; have a2 := ho_m p₂ h2
      have hne' : ∀ u v, u ∈ hcWEven (2 ^ (8 * m)) m n → v ∈ hcWOdd (2 ^ (8 * m)) m n → u ≠ v :=
        fun u v hu hv h => by have := (he_Wrem u hu).2; have := (ho_Wrem v hv).2; rw [h] at *; omega
      exact ⟨hne' _ _ a1.1 a2.1, hne' _ _ a1.1 a2.2.1,
             hne' _ _ a1.2.1 a2.1, hne' _ _ a1.2.1 a2.2.1⟩
    · have a1 := ho_m p₁ h1; have a2 := he_m p₂ h2
      have hne' : ∀ u v, u ∈ hcWOdd (2 ^ (8 * m)) m n → v ∈ hcWEven (2 ^ (8 * m)) m n → u ≠ v :=
        fun u v hu hv h => by have := (ho_Wrem u hu).2; have := (he_Wrem v hv).2; rw [h] at *; omega
      exact ⟨hne' _ _ a1.1 a2.1, hne' _ _ a1.1 a2.2.1,
             hne' _ _ a1.2.1 a2.1, hne' _ _ a1.2.1 a2.2.1⟩
    · exact ho_d p₁ h1 p₂ h2 hne
  · simp only [Wrem, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hv
    by_cases hpar : hcDist m v % 2 = 0
    · obtain ⟨p, hp, hvp⟩ := he_c v (by
        simp only [hcWEven, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hv.1, ⟨hv.2.1.1, hv.2.1.2, hpar⟩, hv.2.2⟩)
      exact ⟨p, List.mem_append_left _ hp, hvp⟩
    · obtain ⟨p, hp, hvp⟩ := ho_c v (by
        simp only [hcWOdd, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hv.1, ⟨hv.2.1.1, hv.2.1.2, by omega⟩, hv.2.2⟩)
      exact ⟨p, List.mem_append_right _ hp, hvp⟩

end Papers.arxiv_2401_13359
