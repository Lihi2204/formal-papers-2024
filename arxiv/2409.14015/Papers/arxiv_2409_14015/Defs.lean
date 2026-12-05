module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasong Liu and Huazhong Lü,
   "The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of
   the balanced shuffle-cube", arXiv:2409.14015 (v1), https://arxiv.org/abs/2409.14015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Simplified and Balanced Shuffle-Cubes: Definitions and Canonical Decompositions

This module formalizes the definitions, subcube structures, Cartesian box-product decompositions,
and basic structural properties of the $n$-dimensional simplified shuffle-cube $SSQ_n$ and
balanced shuffle-cube $BSQ_n$ for $n \equiv 2 \pmod{4}$ from Section 2 of Yasong Liu and
Huazhong Lü, *The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity
of the balanced shuffle-cube* (`arXiv:2409.14015v1`, 2024), proved under standard Lean axioms.

## Main declarations

* Bitstring slicing and assembly: `prefixBits`, `suffixBits`,
  `block4`, `suffix2`, `bits4`, `joinBits4`,
  `joinBits4At`, `splitBits4Equiv`, `ssqV00`.
* Base quotient graphs for the 4-bit prefix blocks: `SSQBlock`,
  `ssqBaseGraph`, `bsqTwoBitsVal`, `bsqBaseGraph`.
* Genuine $SSQ_n$ and $BSQ_n$ graphs: `IsSSQBitstring`, `SSQVertex`, `card_ssqVertex`,
  `ssqPrefix4`, `ssqSuffix4`, `ssqJoin4`,
  `ssqJoin4At`, `ssqVertexTwoEquiv`,
  `ssqVertexAddFourEquiv`, `simplifiedShuffleCubeAdj`,
  `simplifiedShuffleCube`, `balancedShuffleCubeAdj`,
  `balancedShuffleCube`.
* Subcubes and canonical structural decompositions: `ssqSubcubeSet`,
  `bsqSubcubeSet`, `ssqSubcube`, `bsqSubcube`,
  `ssqSubcubeIso`, `bsqSubcubeIso`,
  `simplifiedShuffleCubeTwoIso`, `balancedShuffleCubeTwoIso`,
  `simplifiedShuffleCubeAddFourIso`, `balancedShuffleCubeAddFourIso`,
  `simplifiedShuffleCube_adj_iff_existsUnique_block`,
  `balancedShuffleCube_adj_iff_existsUnique_block`.
* Regularity and bipartiteness dichotomy:
  `isRegularOfDegree_simplifiedShuffleCube`,
  `isRegularOfDegree_balancedShuffleCube`,
  `not_isBipartite_simplifiedShuffleCube_of_six_le`,
  `bsqColoring`, `isBipartite_balancedShuffleCube`.

## Source correspondence

* Section 2 (bitstring conventions and $V_{00}$): `prefixBits`,
  `suffixBits`, `block4`, `suffix2`, `ssqV00`.
* Section 2, Definition 1 ($SSQ_n$): `SSQBlock`, `ssqBaseGraph`,
  `SSQVertex`, `card_ssqVertex`,
  `simplifiedShuffleCubeAdj`, `simplifiedShuffleCube`,
  `ssqSubcubeSet`, `ssqSubcube`, `ssqSubcubeIso`,
  `simplifiedShuffleCubeTwoIso`, `simplifiedShuffleCubeAddFourIso`,
  `simplifiedShuffleCube_adj_iff_existsUnique_block`.
* Section 2, Definition 2 ($BSQ_n$): `bsqTwoBitsVal`, `bsqBaseGraph`,
  `balancedShuffleCubeAdj`, `balancedShuffleCube`,
  `bsqSubcubeSet`, `bsqSubcube`, `bsqSubcubeIso`,
  `balancedShuffleCubeTwoIso`, `balancedShuffleCubeAddFourIso`,
  `balancedShuffleCube_adj_iff_existsUnique_block`.
* Section 2 remarks ($n$-regularity, non-bipartiteness of $SSQ_n$ for $n \ge 6$, bipartiteness of
  $BSQ_n$): `isRegularOfDegree_simplifiedShuffleCube`,
  `isRegularOfDegree_balancedShuffleCube`,
  `not_isBipartite_simplifiedShuffleCube_of_six_le`,
  `isBipartite_balancedShuffleCube`.

## Formalization Notes

None.
-/

@[expose] public section
open Finset Function

namespace Papers.arxiv_2409_14015

open SimpleGraph

/-! ### Bitstring prefix, suffix, and 4-bit block helpers -/

section Bitstrings

/-- The `j`-bit prefix $p_j(u) = u_{n-1}u_{n-2}\dots u_{n-j}$ of an `n`-bit binary string
`u : Fin n → Bool` (indexed so `0` is bit $u_{n-j}$ and `j - 1` is bit $u_{n-1}$). -/
def prefixBits {n : ℕ} (j : ℕ) (hj : j ≤ n) (u : Fin n → Bool) : Fin j → Bool :=
  fun i ↦ u ⟨n - j + i.val, by omega⟩

/-- Definitional expansion of `prefixBits`. -/
theorem prefixBits_def {n : ℕ} (j : ℕ) (hj : j ≤ n) (u : Fin n → Bool) :
    prefixBits j hj u = fun i ↦ u ⟨n - j + i.val, by omega⟩ := rfl

@[simp, grind =]
theorem prefixBits_apply {n : ℕ} (j : ℕ) (hj : j ≤ n) (u : Fin n → Bool) (i : Fin j) :
    prefixBits j hj u i = u ⟨n - j + i.val, by omega⟩ := rfl

/-- The `k`-bit suffix $s_k(u) = u_{k-1}u_{k-2}\dots u_0$ of an `n`-bit binary string
`u : Fin n → Bool`. -/
def suffixBits {n : ℕ} (k : ℕ) (hk : k ≤ n) (u : Fin n → Bool) : Fin k → Bool :=
  fun i ↦ u ⟨i.val, by omega⟩

/-- Definitional expansion of `suffixBits`. -/
theorem suffixBits_def {n : ℕ} (k : ℕ) (hk : k ≤ n) (u : Fin n → Bool) :
    suffixBits k hk u = fun i ↦ u ⟨i.val, by omega⟩ := rfl

@[simp, grind =]
theorem suffixBits_apply {n : ℕ} (k : ℕ) (hk : k ≤ n) (u : Fin n → Bool) (i : Fin k) :
    suffixBits k hk u i = u ⟨i.val, by omega⟩ := rfl

/-- The `j`-th 4-bit block $u_4^j = u_{4j+1}u_{4j}u_{4j-1}u_{4j-2}$ of an `n`-bit binary string
`u : Fin n → Bool` for `1 ≤ j` and `4 * j + 1 < n` (with index `3` as $u_{4j+1}$ and index `0` as
$u_{4j-2}$). -/
def block4 {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hj2 : 4 * j + 1 < n) (u : Fin n → Bool) :
    Fin 4 → Bool :=
  fun i ↦ u ⟨4 * j - 2 + i.val, by omega⟩

/-- Definitional expansion of `block4`. -/
theorem block4_def {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hj2 : 4 * j + 1 < n) (u : Fin n → Bool) :
    block4 j hj hj2 u = fun i ↦ u ⟨4 * j - 2 + i.val, by omega⟩ := rfl

@[simp, grind =]
theorem block4_apply {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hj2 : 4 * j + 1 < n) (u : Fin n → Bool)
    (i : Fin 4) :
    block4 j hj hj2 u i = u ⟨4 * j - 2 + i.val, by omega⟩ := rfl

/-- The 2-bit suffix $u_4^0 = u_1 u_0$ of an `n`-bit binary string `u : Fin n → Bool` with
`2 ≤ n`. -/
def suffix2 {n : ℕ} (hn : 2 ≤ n) (u : Fin n → Bool) : Fin 2 → Bool :=
  fun i ↦ u ⟨i.val, by omega⟩

/-- Definitional expansion of `suffix2`. -/
theorem suffix2_def {n : ℕ} (hn : 2 ≤ n) (u : Fin n → Bool) :
    suffix2 hn u = fun i ↦ u ⟨i.val, by omega⟩ := rfl

@[simp, grind =]
theorem suffix2_apply {n : ℕ} (hn : 2 ≤ n) (u : Fin n → Bool) (i : Fin 2) :
    suffix2 hn u i = u ⟨i.val, by omega⟩ := rfl

/-- `suffix2` agrees definitionally with `suffixBits 2`. -/
theorem suffix2_eq_suffixBits {n : ℕ} (hn : 2 ≤ n) (u : Fin n → Bool) :
    suffix2 hn u = suffixBits 2 hn u := rfl

/-- Constructs a 4-bit vector `Fin 4 → Bool` from MSB `b3` (index `3`) to LSB `b0` (index `0`). -/
def bits4 (b3 b2 b1 b0 : Bool) : Fin 4 → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3

/-- Definitional expansion of `bits4`. -/
theorem bits4_def (b3 b2 b1 b0 : Bool) :
    bits4 b3 b2 b1 b0 = fun i : Fin 4 ↦ match i with
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | 3 => b3 := rfl

@[simp, grind =] theorem bits4_zero (b3 b2 b1 b0 : Bool) : bits4 b3 b2 b1 b0 0 = b0 := rfl
@[simp, grind =] theorem bits4_one (b3 b2 b1 b0 : Bool) : bits4 b3 b2 b1 b0 1 = b1 := rfl
@[simp, grind =] theorem bits4_two (b3 b2 b1 b0 : Bool) : bits4 b3 b2 b1 b0 2 = b2 := rfl
@[simp, grind =] theorem bits4_three (b3 b2 b1 b0 : Bool) : bits4 b3 b2 b1 b0 3 = b3 := rfl

/-- Concatenates a 4-bit prefix `p` and an `(n - 4)`-bit suffix `s` into an `n`-bit string when
`4 ≤ n`. -/
def joinBits4At {n : ℕ} (hn4 : 4 ≤ n) (p : Fin 4 → Bool) (s : Fin (n - 4) → Bool) :
    Fin n → Bool :=
  fun i ↦ if hi : i.val < n - 4 then s ⟨i.val, hi⟩ else p ⟨i.val - (n - 4), by omega⟩

/-- Definitional expansion of `joinBits4At`. -/
theorem joinBits4At_def {n : ℕ} (hn4 : 4 ≤ n) (p : Fin 4 → Bool) (s : Fin (n - 4) → Bool) :
    joinBits4At hn4 p s =
      fun i ↦ if hi : i.val < n - 4 then s ⟨i.val, hi⟩ else p ⟨i.val - (n - 4), by omega⟩ :=
  rfl

@[simp, grind =]
theorem joinBits4At_apply_lt {n : ℕ} (hn4 : 4 ≤ n) {p : Fin 4 → Bool} {s : Fin (n - 4) → Bool}
    {i : Fin n} (hi : i.val < n - 4) : joinBits4At hn4 p s i = s ⟨i.val, hi⟩ := by
  simp only [joinBits4At, hi, ↓reduceDIte]

@[simp, grind =]
theorem joinBits4At_apply_ge {n : ℕ} (hn4 : 4 ≤ n) {p : Fin 4 → Bool} {s : Fin (n - 4) → Bool}
    {i : Fin n} (hi : n - 4 ≤ i.val) :
    joinBits4At hn4 p s i = p ⟨i.val - (n - 4), by omega⟩ := by
  simp only [joinBits4At, show ¬ i.val < n - 4 by omega, ↓reduceDIte]

@[simp, grind =]
theorem prefixBits_joinBits4At {n : ℕ} (hn4 : 4 ≤ n) (p : Fin 4 → Bool)
    (s : Fin (n - 4) → Bool) :
    prefixBits 4 hn4 (joinBits4At hn4 p s) = p := by
  funext i
  simp only [prefixBits_apply]
  rw [joinBits4At_apply_ge hn4 (by dsimp; omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

@[simp, grind =]
theorem suffixBits_joinBits4At {n : ℕ} (hn4 : 4 ≤ n) (p : Fin 4 → Bool)
    (s : Fin (n - 4) → Bool) :
    suffixBits (n - 4) (by omega) (joinBits4At hn4 p s) = s := by
  funext i
  simp only [suffixBits_apply]
  rw [joinBits4At_apply_lt hn4 i.isLt]

@[simp, grind =]
theorem joinBits4At_prefixBits_suffixBits {n : ℕ} (hn4 : 4 ≤ n) (u : Fin n → Bool) :
    joinBits4At hn4 (prefixBits 4 hn4 u) (suffixBits (n - 4) (by omega) u) = u := by
  funext i
  by_cases hi : i.val < n - 4
  · rw [joinBits4At_apply_lt hn4 hi, suffixBits_apply]
  · rw [joinBits4At_apply_ge hn4 (by omega), prefixBits_apply]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Concatenates a 4-bit prefix `p` and an `n`-bit suffix `s` into an `(n + 4)`-bit string. -/
def joinBits4 {n : ℕ} (p : Fin 4 → Bool) (s : Fin n → Bool) : Fin (n + 4) → Bool :=
  joinBits4At (n := n + 4) (by omega) p s

/-- Definitional expansion of `joinBits4`. -/
theorem joinBits4_def {n : ℕ} (p : Fin 4 → Bool) (s : Fin n → Bool) :
    joinBits4 p s = joinBits4At (n := n + 4) (by omega) p s := rfl

@[simp, grind =]
theorem prefixBits_joinBits4 {n : ℕ} (p : Fin 4 → Bool) (s : Fin n → Bool) :
    prefixBits 4 (by omega) (joinBits4 p s) = p :=
  prefixBits_joinBits4At (n := n + 4) (by omega) p s

@[simp, grind =]
theorem suffixBits_joinBits4 {n : ℕ} (p : Fin 4 → Bool) (s : Fin n → Bool) :
    suffixBits n (by omega) (joinBits4 p s) = s :=
  suffixBits_joinBits4At (n := n + 4) (by omega) p s

@[simp, grind =]
theorem joinBits4_prefixBits_suffixBits {n : ℕ} (u : Fin (n + 4) → Bool) :
    joinBits4 (prefixBits 4 (by omega) u) (suffixBits n (by omega) u) = u :=
  joinBits4At_prefixBits_suffixBits (n := n + 4) (by omega) u

/-- Equivalence splitting an `(n + 4)`-bit string into its 4-bit prefix and `n`-bit suffix. -/
def splitBits4Equiv (n : ℕ) : (Fin (n + 4) → Bool) ≃ (Fin 4 → Bool) × (Fin n → Bool) where
  toFun u := (prefixBits 4 (by omega) u, suffixBits n (by omega) u)
  invFun ps := joinBits4 ps.1 ps.2
  left_inv u := joinBits4_prefixBits_suffixBits u
  right_inv ps := Prod.ext (prefixBits_joinBits4 ps.1 ps.2) (suffixBits_joinBits4 ps.1 ps.2)

@[simp, grind =]
theorem splitBits4Equiv_apply (n : ℕ) (u : Fin (n + 4) → Bool) :
    splitBits4Equiv n u = (prefixBits 4 (by omega) u, suffixBits n (by omega) u) := rfl

@[simp, grind =]
theorem splitBits4Equiv_symm_apply (n : ℕ) (ps : (Fin 4 → Bool) × (Fin n → Bool)) :
    (splitBits4Equiv n).symm ps = joinBits4 ps.1 ps.2 := rfl

/-- Passing to an `(n - k)`-suffix preserves every lower 4-bit block `block4 j`. -/
theorem block4_suffixBits {n k : ℕ} (j : ℕ) (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < k) (hk : k ≤ n)
    (u : Fin n → Bool) :
    block4 j hj1 hj2 (suffixBits k hk u) = block4 j hj1 (by omega) u := rfl

/-- For `n % 4 = 2` and `6 ≤ n`, the top 4-bit block `block4 ((n - 2) / 4)` coincides with
`prefixBits 4`. -/
theorem block4_top_eq_prefixBits {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (u : Fin n → Bool) :
    block4 ((n - 2) / 4) (by omega) (by omega) u = prefixBits 4 (by omega) u := by
  funext i
  simp only [block4_apply, prefixBits_apply]
  congr 1; exact Fin.ext (by dsimp; omega)

/-- The 2-bit suffix `suffix2` on a 2-bit string is the identity. -/
theorem suffix2_eq_self {u : Fin 2 → Bool} : suffix2 (le_refl 2) u = u := by
  funext i; rfl

/-- Two `n`-bit strings (`n % 4 = 2`) that agree on their 2-bit suffix and every 4-bit block
are equal. -/
theorem eq_of_suffix2_and_block4 {n : ℕ} (hn : n % 4 = 2) {u v : Fin n → Bool}
    (h0 : suffix2 (by omega) u = suffix2 (by omega) v)
    (hb : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n),
      block4 j hj1 hj2 u = block4 j hj1 hj2 v) : u = v := by
  funext i
  by_cases hi2 : i.val < 2
  · exact congrFun h0 ⟨i.val, hi2⟩
  · let j : ℕ := (i.val + 2) / 4
    have hj1 : 1 ≤ j := by omega
    have hj2 : 4 * j + 1 < n := by omega
    have hi_eq : (⟨4 * j - 2 + (i.val - (4 * j - 2)), by omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp; omega)
    have h := congrFun (hb j hj1 hj2) ⟨i.val - (4 * j - 2), by omega⟩
    simpa [block4_apply, hi_eq] using h

/-- The 4-bit offset set $V_{00} = \{1111, 0001, 0010, 0011\}$ (with index `3` as MSB and `0` as
LSB) governing cross-subcube adjacency in simplified shuffle-cubes. -/
def ssqV00 : Finset (Fin 4 → Bool) :=
  {bits4 true true true true, bits4 false false false true,
   bits4 false false true false, bits4 false false true true}

/-- Definitional expansion of `ssqV00`. -/
theorem ssqV00_def : ssqV00 =
    {bits4 true true true true, bits4 false false false true,
     bits4 false false true false, bits4 false false true true} := rfl

@[simp]
theorem mem_ssqV00 {x : Fin 4 → Bool} :
    x ∈ ssqV00 ↔
      x = bits4 true true true true ∨
      x = bits4 false false false true ∨
      x = bits4 false false true false ∨
      x = bits4 false false true true := by
  simp [ssqV00]

@[simp]
theorem card_ssqV00 : ssqV00.card = 4 := by decide

/-- The all-false 4-bit vector does not lie in `ssqV00`. -/
theorem not_const_false_mem_ssqV00 : (fun _ : Fin 4 ↦ false) ∉ ssqV00 := by decide

/-- Every 4-bit vector in `ssqV00` has equal top two bits (`x 3 = x 2`). -/
theorem eq_three_eq_two_of_mem_ssqV00 {x : Fin 4 → Bool} (hx : x ∈ ssqV00) : x 3 = x 2 := by
  rcases mem_ssqV00.mp hx with rfl | rfl | rfl | rfl <;> rfl

end Bitstrings

/-! ### Base quotient graphs for 4-bit blocks -/

section BaseGraphs

/-- The 8 valid 4-bit blocks $i_1 i_2 i_3 i_4$ satisfying $i_1 = i_2$ (`p 3 = p 2`). -/
abbrev SSQBlock : Type := { p : Fin 4 → Bool // p 3 = p 2 }

/-- Cardinality of `SSQBlock` is 8. -/
theorem card_ssqBlock : Fintype.card SSQBlock = 8 := by decide

/-- The 4-regular base graph on `SSQBlock` governing edges between distinct
$(n - 4)$-dimensional subcubes in $SSQ_n$. -/
def ssqBaseGraph : SimpleGraph SSQBlock where
  Adj p q := (fun i ↦ xor (p.1 i) (q.1 i)) ∈ ssqV00
  symm.symm p q h := by
    have hfun : (fun i ↦ xor (q.1 i) (p.1 i)) = (fun i ↦ xor (p.1 i) (q.1 i)) :=
      funext fun i ↦ Bool.xor_comm (q.1 i) (p.1 i)
    rwa [hfun]
  loopless.irrefl p h := by
    have hfun : (fun i ↦ xor (p.1 i) (p.1 i)) = fun _ ↦ false :=
      funext fun i ↦ Bool.xor_self (p.1 i)
    rw [hfun] at h
    exact not_const_false_mem_ssqV00 h

/-- Definitional expansion of `ssqBaseGraph`. -/
theorem ssqBaseGraph_def : ssqBaseGraph =
    { Adj := fun p q ↦ (fun i ↦ xor (p.1 i) (q.1 i)) ∈ ssqV00
      symm := ⟨fun p q h ↦ by
        have hfun : (fun i ↦ xor (q.1 i) (p.1 i)) = (fun i ↦ xor (p.1 i) (q.1 i)) :=
          funext fun i ↦ Bool.xor_comm (q.1 i) (p.1 i)
        rwa [hfun]⟩
      loopless := ⟨fun p h ↦ by
        have hfun : (fun i ↦ xor (p.1 i) (p.1 i)) = fun _ ↦ false :=
          funext fun i ↦ Bool.xor_self (p.1 i)
        rw [hfun] at h
        exact not_const_false_mem_ssqV00 h⟩ } := rfl

@[simp, grind =]
theorem ssqBaseGraph_adj {p q : SSQBlock} :
    ssqBaseGraph.Adj p q ↔ (fun i ↦ xor (p.1 i) (q.1 i)) ∈ ssqV00 := Iff.rfl

/-- Decidable adjacency instance for `ssqBaseGraph`. -/
instance instDecidableRelSSQBaseGraphAdj : DecidableRel ssqBaseGraph.Adj := fun p q ↦
  decidable_of_iff ((fun i ↦ xor (p.1 i) (q.1 i)) ∈ ssqV00) ssqBaseGraph_adj.symm

@[simp]
theorem degree_ssqBaseGraph (p : SSQBlock) : ssqBaseGraph.degree p = 4 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hbij : #(Finset.univ.filter fun q : SSQBlock ↦ ssqBaseGraph.Adj p q) = ssqV00.card := by
    refine Finset.card_bij
      (fun q _ ↦ fun i ↦ xor (p.1 i) (q.1 i))
      (fun q hq ↦ (Finset.mem_filter.mp hq).2)
      (fun q₁ _ q₂ _ h ↦ Subtype.ext <| funext fun i ↦ ?_)
      (fun d hd ↦ ?_)
    · have hi := congrFun h i
      cases hpi : p.1 i <;> cases hq1 : q₁.1 i <;> cases hq2 : q₂.1 i <;> simp_all
    · refine ⟨⟨fun i ↦ xor (p.1 i) (d i), ?_⟩, ?_, ?_⟩
      · have hd32 := eq_three_eq_two_of_mem_ssqV00 hd
        dsimp only; rw [p.2, hd32]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ssqBaseGraph_adj]
        convert hd using 1
        funext i; dsimp only; cases p.1 i <;> cases d i <;> rfl
      · funext i; dsimp only; cases p.1 i <;> cases d i <;> rfl
  rw [hbij, card_ssqV00]

/-- `ssqBaseGraph` is regular of degree 4. -/
theorem isRegularOfDegree_ssqBaseGraph : ssqBaseGraph.IsRegularOfDegree 4 :=
  fun p ↦ degree_ssqBaseGraph p

/-- `ssqBaseGraph` is non-bipartite, witnessed by `0000`, `0010`, `0001`. -/
theorem not_isBipartite_ssqBaseGraph : ¬ ssqBaseGraph.IsBipartite := by
  rintro ⟨c⟩
  let p0 : SSQBlock := ⟨bits4 false false false false, rfl⟩
  let p1 : SSQBlock := ⟨bits4 false false true false, rfl⟩
  let p2 : SSQBlock := ⟨bits4 false false false true, rfl⟩
  have c01 := c.valid (by decide : ssqBaseGraph.Adj p0 p1)
  have c12 := c.valid (by decide : ssqBaseGraph.Adj p1 p2)
  have c20 := c.valid (by decide : ssqBaseGraph.Adj p2 p0)
  have h0 := (c p0).isLt
  have h1 := (c p1).isLt
  have h2 := (c p2).isLt
  have h01 : (c p0).val ≠ (c p1).val := fun h ↦ c01 (Fin.ext h)
  have h12 : (c p1).val ≠ (c p2).val := fun h ↦ c12 (Fin.ext h)
  have h20 : (c p2).val ≠ (c p0).val := fun h ↦ c20 (Fin.ext h)
  omega

/-- Encodes bits `(a, b)` (with `a` more significant than `b`) as an element of `ZMod 4`. -/
def bsqTwoBitsVal (a b : Bool) : ZMod 4 :=
  (if a then 2 else 0) + (if b then 1 else 0)

/-- Definitional expansion of `bsqTwoBitsVal`. -/
theorem bsqTwoBitsVal_def (a b : Bool) :
    bsqTwoBitsVal a b = (if a then 2 else 0) + (if b then 1 else 0) := rfl

/-- Injectivity of `bsqTwoBitsVal` on pairs of bits `Bool × Bool`. -/
theorem bsqTwoBitsVal_injective :
    Function.Injective (fun x : Bool × Bool ↦ bsqTwoBitsVal x.1 x.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert h <;> decide

private lemma bsqBaseGraph_symm_aux {p q : Fin 4 → Bool}
    (hpq : p 2 ≠ q 2 ∧
      (bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) + 1 ∨
       bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) - 1) ∧
      (bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0) + (if p 2 then -1 else 1) ∨
       bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0))) :
    q 2 ≠ p 2 ∧
      (bsqTwoBitsVal (p 3) (p 2) = bsqTwoBitsVal (q 3) (q 2) + 1 ∨
       bsqTwoBitsVal (p 3) (p 2) = bsqTwoBitsVal (q 3) (q 2) - 1) ∧
      (bsqTwoBitsVal (p 1) (p 0) = bsqTwoBitsVal (q 1) (q 0) + (if q 2 then -1 else 1) ∨
       bsqTwoBitsVal (p 1) (p 0) = bsqTwoBitsVal (q 1) (q 0)) := by
  rcases hpq with ⟨h2, h32, h10⟩
  refine ⟨h2.symm, ?_, ?_⟩
  · rcases h32 with h | h
    · right; rw [h]; ring
    · left; rw [h]; ring
  · rcases h10 with h | h
    · left; cases hp2 : p 2 <;> cases hq2 : q 2 <;> simp_all
    · right; exact h.symm

/-- The 4-regular bipartite base graph on 4-bit blocks `Fin 4 → Bool` governing edges between
distinct $(n - 4)$-dimensional subcubes in $BSQ_n$. -/
def bsqBaseGraph : SimpleGraph (Fin 4 → Bool) where
  Adj p q :=
    p 2 ≠ q 2 ∧
    (bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) + 1 ∨
     bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) - 1) ∧
    (bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0) + (if p 2 then -1 else 1) ∨
     bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0))
  symm.symm _ _ h := by exact bsqBaseGraph_symm_aux h
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `bsqBaseGraph`. -/
theorem bsqBaseGraph_def : bsqBaseGraph =
    { Adj := fun p q ↦
        p 2 ≠ q 2 ∧
        (bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) + 1 ∨
         bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) - 1) ∧
        (bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0) + (if p 2 then -1 else 1) ∨
         bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0))
      symm := ⟨fun _ _ h ↦ by exact bsqBaseGraph_symm_aux h⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem bsqBaseGraph_adj {p q : Fin 4 → Bool} :
    bsqBaseGraph.Adj p q ↔
      p 2 ≠ q 2 ∧
      (bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) + 1 ∨
       bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) - 1) ∧
      (bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0) + (if p 2 then -1 else 1) ∨
       bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0)) := Iff.rfl

/-- Decidable adjacency instance for `bsqBaseGraph`. -/
instance instDecidableRelBSQBaseGraphAdj : DecidableRel bsqBaseGraph.Adj := fun p q ↦
  decidable_of_iff
    (p 2 ≠ q 2 ∧
      (bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) + 1 ∨
       bsqTwoBitsVal (q 3) (q 2) = bsqTwoBitsVal (p 3) (p 2) - 1) ∧
      (bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0) + (if p 2 then -1 else 1) ∨
       bsqTwoBitsVal (q 1) (q 0) = bsqTwoBitsVal (p 1) (p 0)))
    bsqBaseGraph_adj.symm

@[simp]
theorem degree_bsqBaseGraph (p : Fin 4 → Bool) : bsqBaseGraph.degree p = 4 := by
  have hall : ∀ q : Fin 4 → Bool, bsqBaseGraph.degree q = 4 := by decide
  exact hall p

/-- `bsqBaseGraph` is regular of degree 4. -/
theorem isRegularOfDegree_bsqBaseGraph : bsqBaseGraph.IsRegularOfDegree 4 :=
  fun p ↦ degree_bsqBaseGraph p

/-- `bsqBaseGraph` is bipartite, witnessed by the coordinate bit `p 2`. -/
theorem isBipartite_bsqBaseGraph : bsqBaseGraph.IsBipartite := by
  refine ⟨Coloring.mk (fun p ↦ if p 2 then 1 else 0) fun {p q} hadj hcol ↦ ?_⟩
  have h2 := hadj.1
  cases hp2 : p 2 <;> cases hq2 : q 2 <;> simp_all

end BaseGraphs

/-! ### Simplified and balanced shuffle-cubes -/

section Graphs

/-- Predicate characterizing `n`-bit strings whose 4-bit blocks satisfy $u_{4j+1} = u_{4j}$ for
all $1 \le j$ with $4j + 1 < n$. -/
def IsSSQBitstring (n : ℕ) (u : Fin n → Bool) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ hj2 : 4 * j + 1 < n, u ⟨4 * j + 1, hj2⟩ = u ⟨4 * j, by omega⟩

/-- Definitional expansion of `IsSSQBitstring`. -/
theorem isSSQBitstring_def (n : ℕ) (u : Fin n → Bool) : IsSSQBitstring n u =
    (∀ j : ℕ, 1 ≤ j → ∀ hj2 : 4 * j + 1 < n, u ⟨4 * j + 1, hj2⟩ = u ⟨4 * j, by omega⟩) := rfl

/-- Logical characterization of `IsSSQBitstring`. -/
@[simp, grind =]
theorem isSSQBitstring_iff (n : ℕ) (u : Fin n → Bool) : IsSSQBitstring n u ↔
    ∀ j : ℕ, 1 ≤ j → ∀ hj2 : 4 * j + 1 < n, u ⟨4 * j + 1, hj2⟩ = u ⟨4 * j, by omega⟩ := Iff.rfl

/-- Vertex type of the $n$-dimensional simplified shuffle-cube $SSQ_n$, consisting of $n$-bit
binary strings `u : Fin n → Bool` whose 4-bit blocks $u_4^j = u_{4j+1}u_{4j}u_{4j-1}u_{4j-2}$
($1 \le j$, $4j+1 < n$) satisfy $u_{4j+1} = u_{4j}$. -/
abbrev SSQVertex (n : ℕ) : Type := { u : Fin n → Bool // IsSSQBitstring n u }

/-- Decidability of the simplified shuffle-cube vertex constraint on `Fin n → Bool`. -/
instance instDecidablePredSSQVertex (n : ℕ) : DecidablePred (IsSSQBitstring n) := fun u ↦
  decidable_of_iff
    (∀ j : Fin n, 1 ≤ j.val → ∀ hj2 : 4 * j.val + 1 < n,
      u ⟨4 * j.val + 1, hj2⟩ = u ⟨4 * j.val, by omega⟩)
    ⟨fun h j hj1 hj2 ↦ h ⟨j, by omega⟩ hj1 hj2, fun h j hj1 hj2 ↦ h j.val hj1 hj2⟩

/-- Extracts the top 4-bit block of `u : SSQVertex n` as an element of `SSQBlock`
when `n % 4 = 2` and `6 ≤ n`. -/
def ssqPrefix4 {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (u : SSQVertex n) : SSQBlock :=
  ⟨prefixBits 4 (by omega) u.1, by
    have h := u.2 ((n - 2) / 4) (by omega) (by omega)
    simp only [prefixBits_apply]
    convert h using 2 <;> exact Fin.ext (by dsimp; omega)⟩

@[simp, grind =]
theorem val_ssqPrefix4 {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (u : SSQVertex n) :
    (ssqPrefix4 hn hn6 u).1 = prefixBits 4 (by omega) u.1 := rfl

/-- Extracts the `(n - 4)`-bit suffix of `u : SSQVertex n` as an `SSQVertex (n - 4)`. -/
def ssqSuffix4 {n : ℕ} (hn6 : 6 ≤ n) (u : SSQVertex n) : SSQVertex (n - 4) :=
  ⟨suffixBits (n - 4) (by omega) u.1, fun j hj1 hj2 ↦ by
    simpa [suffixBits_apply] using u.2 j hj1 (by omega)⟩

@[simp, grind =]
theorem val_ssqSuffix4 {n : ℕ} (hn6 : 6 ≤ n) (u : SSQVertex n) :
    (ssqSuffix4 hn6 u).1 = suffixBits (n - 4) (by omega) u.1 := rfl

theorem joinBits4At_ssq_prop {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (p : SSQBlock) (s : SSQVertex (n - 4)) :
    ∀ j : ℕ, 1 ≤ j → ∀ hj2 : 4 * j + 1 < n,
      joinBits4At (by omega) p.1 s.1 ⟨4 * j + 1, hj2⟩ =
        joinBits4At (by omega) p.1 s.1 ⟨4 * j, by omega⟩ := by
  intro j hj1 hj2
  by_cases hj : 4 * j + 1 < n - 4
  · rw [joinBits4At_apply_lt (by omega) (by dsimp; exact hj),
      joinBits4At_apply_lt (by omega) (by dsimp; omega)]
    exact s.2 j hj1 hj
  · rw [joinBits4At_apply_ge (by omega) (by dsimp; omega),
      joinBits4At_apply_ge (by omega) (by dsimp; omega)]
    have h3 : (⟨4 * j + 1 - (n - 4), by omega⟩ : Fin 4) = 3 := Fin.ext (by dsimp; omega)
    have h2 : (⟨4 * j - (n - 4), by omega⟩ : Fin 4) = 2 := Fin.ext (by dsimp; omega)
    rw [h3, h2]
    exact p.2

/-- Concatenates `p : SSQBlock` and `s : SSQVertex (n - 4)` into `SSQVertex n` when
`n % 4 = 2` and `6 ≤ n`. -/
def ssqJoin4At {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    (s : SSQVertex (n - 4)) : SSQVertex n :=
  ⟨joinBits4At (by omega) p.1 s.1, joinBits4At_ssq_prop hn hn6 p s⟩

@[simp, grind =]
theorem val_ssqJoin4At {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    (s : SSQVertex (n - 4)) :
    (ssqJoin4At hn hn6 p s).1 = joinBits4At (by omega) p.1 s.1 := rfl

/-- Concatenates `p : SSQBlock` and `s : SSQVertex n` into `SSQVertex (n + 4)` when
`n % 4 = 2`. -/
def ssqJoin4 {n : ℕ} (hn : n % 4 = 2) (p : SSQBlock) (s : SSQVertex n) : SSQVertex (n + 4) :=
  ssqJoin4At (n := n + 4) (by omega) (by omega) p s

@[simp, grind =]
theorem val_ssqJoin4 {n : ℕ} (hn : n % 4 = 2) (p : SSQBlock) (s : SSQVertex n) :
    (ssqJoin4 hn p s).1 = joinBits4 p.1 s.1 := rfl

@[simp, grind =]
theorem ssqPrefix4_ssqJoin4At {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    (s : SSQVertex (n - 4)) :
    ssqPrefix4 hn hn6 (ssqJoin4At hn hn6 p s) = p :=
  Subtype.ext (prefixBits_joinBits4At (by omega) p.1 s.1)

@[simp, grind =]
theorem ssqSuffix4_ssqJoin4At {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    (s : SSQVertex (n - 4)) :
    ssqSuffix4 hn6 (ssqJoin4At hn hn6 p s) = s :=
  Subtype.ext (suffixBits_joinBits4At (by omega) p.1 s.1)

@[simp, grind =]
theorem ssqJoin4At_ssqPrefix4_ssqSuffix4 {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (u : SSQVertex n) :
    ssqJoin4At hn hn6 (ssqPrefix4 hn hn6 u) (ssqSuffix4 hn6 u) = u :=
  Subtype.ext (joinBits4At_prefixBits_suffixBits (by omega) u.1)

@[simp, grind =]
theorem ssqPrefix4_ssqJoin4 {n : ℕ} (hn : n % 4 = 2) (p : SSQBlock) (s : SSQVertex n) :
    ssqPrefix4 (by omega) (by omega) (ssqJoin4 hn p s) = p :=
  ssqPrefix4_ssqJoin4At (n := n + 4) (by omega) (by omega) p s

@[simp, grind =]
theorem ssqSuffix4_ssqJoin4 {n : ℕ} (hn : n % 4 = 2) (p : SSQBlock) (s : SSQVertex n) :
    ssqSuffix4 (by omega) (ssqJoin4 hn p s) = s :=
  ssqSuffix4_ssqJoin4At (n := n + 4) (by omega) (by omega) p s

@[simp, grind =]
theorem ssqJoin4_ssqPrefix4_ssqSuffix4 {n : ℕ} (hn : n % 4 = 2) (u : SSQVertex (n + 4)) :
    ssqJoin4 hn (ssqPrefix4 (by omega) (by omega) u) (ssqSuffix4 (by omega) u) = u :=
  ssqJoin4At_ssqPrefix4_ssqSuffix4 (n := n + 4) (by omega) (by omega) u

/-- Canonical equivalence between `SSQVertex 2` and 2-bit strings `Fin 2 → Bool`. -/
def ssqVertexTwoEquiv : SSQVertex 2 ≃ (Fin 2 → Bool) where
  toFun u := u.1
  invFun v := ⟨v, fun j hj1 hj2 ↦ by omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem ssqVertexTwoEquiv_apply (u : SSQVertex 2) : ssqVertexTwoEquiv u = u.1 := rfl

@[simp, grind =]
theorem ssqVertexTwoEquiv_symm_apply (v : Fin 2 → Bool) :
    (ssqVertexTwoEquiv.symm v).1 = v := rfl

/-- Canonical equivalence splitting `SSQVertex (n + 4)` into `SSQBlock × SSQVertex n` when
`n % 4 = 2`. -/
def ssqVertexAddFourEquiv {n : ℕ} (hn : n % 4 = 2) :
    SSQVertex (n + 4) ≃ SSQBlock × SSQVertex n where
  toFun u := (ssqPrefix4 (by omega) (by omega) u, ssqSuffix4 (by omega) u)
  invFun ps := ssqJoin4 hn ps.1 ps.2
  left_inv u := ssqJoin4_ssqPrefix4_ssqSuffix4 hn u
  right_inv ps := Prod.ext (ssqPrefix4_ssqJoin4 hn ps.1 ps.2) (ssqSuffix4_ssqJoin4 hn ps.1 ps.2)

@[simp, grind =]
theorem ssqVertexAddFourEquiv_apply {n : ℕ} (hn : n % 4 = 2) (u : SSQVertex (n + 4)) :
    ssqVertexAddFourEquiv hn u =
      (ssqPrefix4 (by omega) (by omega) u, ssqSuffix4 (by omega) u) := rfl

@[simp, grind =]
theorem ssqVertexAddFourEquiv_symm_apply {n : ℕ} (hn : n % 4 = 2)
    (ps : SSQBlock × SSQVertex n) :
    (ssqVertexAddFourEquiv hn).symm ps = ssqJoin4 hn ps.1 ps.2 := rfl

private lemma nat_mod_four_eq_two_rec {P : ∀ n : ℕ, n % 4 = 2 → Prop}
    (h2 : P 2 (by decide))
    (hstep : ∀ n (hn : n % 4 = 2), P n hn → P (n + 4) (by omega)) :
    ∀ n (hn : n % 4 = 2), P n hn := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h2n : n = 2
    · subst h2n; exact h2
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hm : m % 4 = 2 := by omega
      exact hstep m hm (ih m (by omega) hm)

/-- Exact vertex count of the $n$-dimensional simplified shuffle-cube:
`Fintype.card (SSQVertex n) = 2 ^ ((3 * n + 2) / 4)` for `n % 4 = 2`. -/
theorem card_ssqVertex {n : ℕ} (hn : n % 4 = 2) :
    Fintype.card (SSQVertex n) = 2 ^ ((3 * n + 2) / 4) := by
  refine nat_mod_four_eq_two_rec
    (P := fun m _ ↦ Fintype.card (SSQVertex m) = 2 ^ ((3 * m + 2) / 4)) ?_ ?_ n hn
  · rw [Fintype.card_congr ssqVertexTwoEquiv, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  · intro m hm ihm
    rw [Fintype.card_congr (ssqVertexAddFourEquiv hm), Fintype.card_prod, card_ssqBlock, ihm]
    have hpow : (3 * (m + 4) + 2) / 4 = (3 * m + 2) / 4 + 3 := by omega
    rw [hpow, pow_add]
    ring

/-- Recursive adjacency relation defining the $n$-dimensional simplified shuffle-cube $SSQ_n$ for
`n % 4 = 2`. -/
def simplifiedShuffleCubeAdj (n : ℕ) (hn : n % 4 = 2) (u v : SSQVertex n) : Prop :=
  if h2 : n = 2 then
    (hypercubeGraph 2).Adj (h2 ▸ u.1) (h2 ▸ v.1)
  else
    let hn' : (n - 4) % 4 = 2 := by omega
    let hn6 : 6 ≤ n := by omega
    (prefixBits 4 (by omega) u.1 = prefixBits 4 (by omega) v.1 ∧
      simplifiedShuffleCubeAdj (n - 4) hn' (ssqSuffix4 hn6 u) (ssqSuffix4 hn6 v)) ∨
    (suffixBits (n - 4) (by omega) u.1 = suffixBits (n - 4) (by omega) v.1 ∧
      ssqBaseGraph.Adj (ssqPrefix4 hn hn6 u) (ssqPrefix4 hn hn6 v))
termination_by n
decreasing_by omega

theorem simplifiedShuffleCubeAdj_two (hn : 2 % 4 = 2) (u v : SSQVertex 2) :
    simplifiedShuffleCubeAdj 2 hn u v ↔ (hypercubeGraph 2).Adj u.1 v.1 := by
  rw [simplifiedShuffleCubeAdj]
  simp only [↓reduceDIte]

theorem simplifiedShuffleCubeAdj_of_six_le {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (u v : SSQVertex n) :
    simplifiedShuffleCubeAdj n hn u v ↔
      (prefixBits 4 (by omega) u.1 = prefixBits 4 (by omega) v.1 ∧
        simplifiedShuffleCubeAdj (n - 4) (by omega) (ssqSuffix4 hn6 u) (ssqSuffix4 hn6 v)) ∨
      (suffixBits (n - 4) (by omega) u.1 = suffixBits (n - 4) (by omega) v.1 ∧
        ssqBaseGraph.Adj (ssqPrefix4 hn hn6 u) (ssqPrefix4 hn hn6 v)) := by
  conv_lhs => rw [simplifiedShuffleCubeAdj]
  simp only [show n ≠ 2 by omega, ↓reduceDIte]

/-- Symmetry of `simplifiedShuffleCubeAdj`. -/
theorem simplifiedShuffleCubeAdj_symm {n : ℕ} (hn : n % 4 = 2) {u v : SSQVertex n}
    (h : simplifiedShuffleCubeAdj n hn u v) : simplifiedShuffleCubeAdj n hn v u := by
  revert u v hn h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u v h
    by_cases h2 : n = 2
    · subst h2; rw [simplifiedShuffleCubeAdj_two] at h ⊢; exact h.symm
    · have hn6 : 6 ≤ n := by omega
      rw [simplifiedShuffleCubeAdj_of_six_le hn hn6] at h ⊢
      rcases h with ⟨hp, hs⟩ | ⟨hs, hp⟩
      · exact Or.inl ⟨hp.symm, ih (n - 4) (by omega) (by omega) hs⟩
      · exact Or.inr ⟨hs.symm, hp.symm⟩

/-- Irreflexivity of `simplifiedShuffleCubeAdj`. -/
theorem simplifiedShuffleCubeAdj_loopless {n : ℕ} (hn : n % 4 = 2) (u : SSQVertex n) :
    ¬ simplifiedShuffleCubeAdj n hn u u := by
  revert u hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u
    by_cases h2 : n = 2
    · subst h2; rw [simplifiedShuffleCubeAdj_two]; exact (hypercubeGraph 2).loopless.irrefl u.1
    · have hn6 : 6 ≤ n := by omega
      rw [simplifiedShuffleCubeAdj_of_six_le hn hn6]
      rintro (⟨_, hs⟩ | ⟨_, hp⟩)
      · exact ih (n - 4) (by omega) (by omega) (ssqSuffix4 hn6 u) hs
      · exact ssqBaseGraph.loopless.irrefl _ hp

/-- The $n$-dimensional simplified shuffle-cube $SSQ_n$ (`n % 4 = 2`). -/
def simplifiedShuffleCube (n : ℕ) (hn : n % 4 = 2) : SimpleGraph (SSQVertex n) where
  Adj u v := simplifiedShuffleCubeAdj n hn u v
  symm.symm _ _ h := simplifiedShuffleCubeAdj_symm hn h
  loopless.irrefl u h := simplifiedShuffleCubeAdj_loopless hn u h

/-- Definitional expansion of `simplifiedShuffleCube`. -/
theorem simplifiedShuffleCube_def (n : ℕ) (hn : n % 4 = 2) :
    simplifiedShuffleCube n hn =
      { Adj := fun u v ↦ simplifiedShuffleCubeAdj n hn u v
        symm := ⟨fun _ _ h ↦ simplifiedShuffleCubeAdj_symm hn h⟩
        loopless := ⟨fun u h ↦ simplifiedShuffleCubeAdj_loopless hn u h⟩ } := rfl

theorem simplifiedShuffleCube_adj {n : ℕ} (hn : n % 4 = 2) {u v : SSQVertex n} :
    (simplifiedShuffleCube n hn).Adj u v ↔ simplifiedShuffleCubeAdj n hn u v := Iff.rfl

@[simp]
theorem simplifiedShuffleCube_adj_two (hn : 2 % 4 = 2) (u v : SSQVertex 2) :
    (simplifiedShuffleCube 2 hn).Adj u v ↔ (hypercubeGraph 2).Adj u.1 v.1 :=
  simplifiedShuffleCubeAdj_two hn u v

theorem simplifiedShuffleCube_adj_of_six_le {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (u v : SSQVertex n) :
    (simplifiedShuffleCube n hn).Adj u v ↔
      (prefixBits 4 (by omega) u.1 = prefixBits 4 (by omega) v.1 ∧
        (simplifiedShuffleCube (n - 4) (by omega)).Adj
          (ssqSuffix4 hn6 u) (ssqSuffix4 hn6 v)) ∨
      (suffixBits (n - 4) (by omega) u.1 = suffixBits (n - 4) (by omega) v.1 ∧
        ssqBaseGraph.Adj (ssqPrefix4 hn hn6 u) (ssqPrefix4 hn hn6 v)) :=
  simplifiedShuffleCubeAdj_of_six_le hn hn6 u v

@[simp]
theorem simplifiedShuffleCube_adj_add_four {n : ℕ} (hn : n % 4 = 2) (u v : SSQVertex (n + 4)) :
    (simplifiedShuffleCube (n + 4) (by omega)).Adj u v ↔
      (prefixBits 4 (by omega) u.1 = prefixBits 4 (by omega) v.1 ∧
        (simplifiedShuffleCube n hn).Adj
          (ssqSuffix4 (by omega) u) (ssqSuffix4 (by omega) v)) ∨
      (suffixBits n (by omega) u.1 = suffixBits n (by omega) v.1 ∧
        ssqBaseGraph.Adj
          (ssqPrefix4 (by omega) (by omega) u) (ssqPrefix4 (by omega) (by omega) v)) :=
  simplifiedShuffleCube_adj_of_six_le (by omega) (by omega) u v

/-- Boolean decision procedure for adjacency in `simplifiedShuffleCube`. -/
def ssqAdjBool (n : ℕ) (hn : n % 4 = 2) (u v : SSQVertex n) : Bool :=
  if h2 : n = 2 then
    decide ((hypercubeGraph 2).Adj (h2 ▸ u.1) (h2 ▸ v.1))
  else
    let hn6 : 6 ≤ n := by omega
    (decide (prefixBits 4 (by omega) u.1 = prefixBits 4 (by omega) v.1) &&
      ssqAdjBool (n - 4) (by omega) (ssqSuffix4 hn6 u) (ssqSuffix4 hn6 v)) ||
    (decide (suffixBits (n - 4) (by omega) u.1 = suffixBits (n - 4) (by omega) v.1) &&
      decide (ssqBaseGraph.Adj (ssqPrefix4 hn hn6 u) (ssqPrefix4 hn hn6 v)))
termination_by n
decreasing_by omega

theorem ssqAdjBool_eq_true (n : ℕ) (hn : n % 4 = 2) (u v : SSQVertex n) :
    ssqAdjBool n hn u v = true ↔ (simplifiedShuffleCube n hn).Adj u v := by
  revert u v hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u v
    by_cases h2 : n = 2
    · subst h2; rw [ssqAdjBool]; simp [simplifiedShuffleCube_adj_two]
    · have hn6 : 6 ≤ n := by omega
      conv_lhs => rw [ssqAdjBool]
      simp only [show n ≠ 2 by omega, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, ih (n - 4) (by omega) (by omega)]
      exact (simplifiedShuffleCube_adj_of_six_le hn hn6 u v).symm

/-- Decidable adjacency instance for `simplifiedShuffleCube`. -/
instance instDecidableRelSimplifiedShuffleCubeAdj (n : ℕ) (hn : n % 4 = 2) :
    DecidableRel (simplifiedShuffleCube n hn).Adj := fun u v ↦
  decidable_of_iff (ssqAdjBool n hn u v = true) (ssqAdjBool_eq_true n hn u v)

/-- Recursive adjacency relation defining the $n$-dimensional balanced shuffle-cube $BSQ_n$ for
`n % 4 = 2`. -/
def balancedShuffleCubeAdj (n : ℕ) (hn : n % 4 = 2) (u v : Fin n → Bool) : Prop :=
  if h2 : n = 2 then
    (hypercubeGraph 2).Adj (h2 ▸ u) (h2 ▸ v)
  else
    let hn' : (n - 4) % 4 = 2 := by omega
    (prefixBits 4 (by omega) u = prefixBits 4 (by omega) v ∧
      balancedShuffleCubeAdj (n - 4) hn'
        (suffixBits (n - 4) (by omega) u) (suffixBits (n - 4) (by omega) v)) ∨
    (suffixBits (n - 4) (by omega) u = suffixBits (n - 4) (by omega) v ∧
      bsqBaseGraph.Adj (prefixBits 4 (by omega) u) (prefixBits 4 (by omega) v))
termination_by n
decreasing_by omega

theorem balancedShuffleCubeAdj_two (hn : 2 % 4 = 2) (u v : Fin 2 → Bool) :
    balancedShuffleCubeAdj 2 hn u v ↔ (hypercubeGraph 2).Adj u v := by
  rw [balancedShuffleCubeAdj]
  simp only [↓reduceDIte]

theorem balancedShuffleCubeAdj_of_six_le {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (u v : Fin n → Bool) :
    balancedShuffleCubeAdj n hn u v ↔
      (prefixBits 4 (by omega) u = prefixBits 4 (by omega) v ∧
        balancedShuffleCubeAdj (n - 4) (by omega)
          (suffixBits (n - 4) (by omega) u) (suffixBits (n - 4) (by omega) v)) ∨
      (suffixBits (n - 4) (by omega) u = suffixBits (n - 4) (by omega) v ∧
        bsqBaseGraph.Adj (prefixBits 4 (by omega) u) (prefixBits 4 (by omega) v)) := by
  conv_lhs => rw [balancedShuffleCubeAdj]
  simp only [show n ≠ 2 by omega, ↓reduceDIte]

/-- Symmetry of `balancedShuffleCubeAdj`. -/
theorem balancedShuffleCubeAdj_symm {n : ℕ} (hn : n % 4 = 2) {u v : Fin n → Bool}
    (h : balancedShuffleCubeAdj n hn u v) : balancedShuffleCubeAdj n hn v u := by
  revert u v hn h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u v h
    by_cases h2 : n = 2
    · subst h2; rw [balancedShuffleCubeAdj_two] at h ⊢; exact h.symm
    · have hn6 : 6 ≤ n := by omega
      rw [balancedShuffleCubeAdj_of_six_le hn hn6] at h ⊢
      rcases h with ⟨hp, hs⟩ | ⟨hs, hp⟩
      · exact Or.inl ⟨hp.symm, ih (n - 4) (by omega) (by omega) hs⟩
      · exact Or.inr ⟨hs.symm, hp.symm⟩

/-- Irreflexivity of `balancedShuffleCubeAdj`. -/
theorem balancedShuffleCubeAdj_loopless {n : ℕ} (hn : n % 4 = 2) (u : Fin n → Bool) :
    ¬ balancedShuffleCubeAdj n hn u u := by
  revert u hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u
    by_cases h2 : n = 2
    · subst h2; rw [balancedShuffleCubeAdj_two]; exact (hypercubeGraph 2).loopless.irrefl u
    · have hn6 : 6 ≤ n := by omega
      rw [balancedShuffleCubeAdj_of_six_le hn hn6]
      rintro (⟨_, hs⟩ | ⟨_, hp⟩)
      · exact ih (n - 4) (by omega) (by omega) (suffixBits (n - 4) (by omega) u) hs
      · exact bsqBaseGraph.loopless.irrefl _ hp

/-- The $n$-dimensional balanced shuffle-cube $BSQ_n$ (`n % 4 = 2`). -/
def balancedShuffleCube (n : ℕ) (hn : n % 4 = 2) : SimpleGraph (Fin n → Bool) where
  Adj u v := balancedShuffleCubeAdj n hn u v
  symm.symm _ _ h := balancedShuffleCubeAdj_symm hn h
  loopless.irrefl u h := balancedShuffleCubeAdj_loopless hn u h

/-- Definitional expansion of `balancedShuffleCube`. -/
theorem balancedShuffleCube_def (n : ℕ) (hn : n % 4 = 2) :
    balancedShuffleCube n hn =
      { Adj := fun u v ↦ balancedShuffleCubeAdj n hn u v
        symm := ⟨fun _ _ h ↦ balancedShuffleCubeAdj_symm hn h⟩
        loopless := ⟨fun u h ↦ balancedShuffleCubeAdj_loopless hn u h⟩ } := rfl

theorem balancedShuffleCube_adj {n : ℕ} (hn : n % 4 = 2) {u v : Fin n → Bool} :
    (balancedShuffleCube n hn).Adj u v ↔ balancedShuffleCubeAdj n hn u v := Iff.rfl

@[simp]
theorem balancedShuffleCube_adj_two (hn : 2 % 4 = 2) (u v : Fin 2 → Bool) :
    (balancedShuffleCube 2 hn).Adj u v ↔ (hypercubeGraph 2).Adj u v :=
  balancedShuffleCubeAdj_two hn u v

theorem balancedShuffleCube_adj_of_six_le {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (u v : Fin n → Bool) :
    (balancedShuffleCube n hn).Adj u v ↔
      (prefixBits 4 (by omega) u = prefixBits 4 (by omega) v ∧
        (balancedShuffleCube (n - 4) (by omega)).Adj
          (suffixBits (n - 4) (by omega) u) (suffixBits (n - 4) (by omega) v)) ∨
      (suffixBits (n - 4) (by omega) u = suffixBits (n - 4) (by omega) v ∧
        bsqBaseGraph.Adj (prefixBits 4 (by omega) u) (prefixBits 4 (by omega) v)) :=
  balancedShuffleCubeAdj_of_six_le hn hn6 u v

@[simp]
theorem balancedShuffleCube_adj_add_four {n : ℕ} (hn : n % 4 = 2) (u v : Fin (n + 4) → Bool) :
    (balancedShuffleCube (n + 4) (by omega)).Adj u v ↔
      (prefixBits 4 (by omega) u = prefixBits 4 (by omega) v ∧
        (balancedShuffleCube n hn).Adj
          (suffixBits n (by omega) u) (suffixBits n (by omega) v)) ∨
      (suffixBits n (by omega) u = suffixBits n (by omega) v ∧
        bsqBaseGraph.Adj (prefixBits 4 (by omega) u) (prefixBits 4 (by omega) v)) :=
  balancedShuffleCube_adj_of_six_le (by omega) (by omega) u v

/-- Boolean decision procedure for adjacency in `balancedShuffleCube`. -/
def bsqAdjBool (n : ℕ) (hn : n % 4 = 2) (u v : Fin n → Bool) : Bool :=
  if h2 : n = 2 then
    decide ((hypercubeGraph 2).Adj (h2 ▸ u) (h2 ▸ v))
  else
    (decide (prefixBits 4 (by omega) u = prefixBits 4 (by omega) v) &&
      bsqAdjBool (n - 4) (by omega)
        (suffixBits (n - 4) (by omega) u) (suffixBits (n - 4) (by omega) v)) ||
    (decide (suffixBits (n - 4) (by omega) u = suffixBits (n - 4) (by omega) v) &&
      decide (bsqBaseGraph.Adj (prefixBits 4 (by omega) u) (prefixBits 4 (by omega) v)))
termination_by n
decreasing_by omega

theorem bsqAdjBool_eq_true (n : ℕ) (hn : n % 4 = 2) (u v : Fin n → Bool) :
    bsqAdjBool n hn u v = true ↔ (balancedShuffleCube n hn).Adj u v := by
  revert u v hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u v
    by_cases h2 : n = 2
    · subst h2; rw [bsqAdjBool]; simp [balancedShuffleCube_adj_two]
    · have hn6 : 6 ≤ n := by omega
      conv_lhs => rw [bsqAdjBool]
      simp only [show n ≠ 2 by omega, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, ih (n - 4) (by omega) (by omega)]
      exact (balancedShuffleCube_adj_of_six_le hn hn6 u v).symm

/-- Decidable adjacency instance for `balancedShuffleCube`. -/
instance instDecidableRelBalancedShuffleCubeAdj (n : ℕ) (hn : n % 4 = 2) :
    DecidableRel (balancedShuffleCube n hn).Adj := fun u v ↦
  decidable_of_iff (bsqAdjBool n hn u v = true) (bsqAdjBool_eq_true n hn u v)

end Graphs

/-! ### Subcubes, canonical decompositions, regularity, and bipartiteness -/

section Decompositions

/-- The vertex subset of the $(n - 4)$-dimensional subcube $SSQ_{n-4}^{p}$ consisting of all
vertices in `SSQVertex n` whose 4-bit prefix equals `p : SSQBlock`. -/
def ssqSubcubeSet (n : ℕ) (hn4 : 4 ≤ n) (p : SSQBlock) : Set (SSQVertex n) :=
  { u | prefixBits 4 hn4 u.1 = p.1 }

/-- Definitional expansion of `ssqSubcubeSet`. -/
theorem ssqSubcubeSet_def (n : ℕ) (hn4 : 4 ≤ n) (p : SSQBlock) :
    ssqSubcubeSet n hn4 p = { u : SSQVertex n | prefixBits 4 hn4 u.1 = p.1 } := rfl

@[simp, grind =]
theorem mem_ssqSubcubeSet {n : ℕ} (hn4 : 4 ≤ n) (p : SSQBlock) {u : SSQVertex n} :
    u ∈ ssqSubcubeSet n hn4 p ↔ prefixBits 4 hn4 u.1 = p.1 := Iff.rfl

/-- The induced $(n - 4)$-dimensional subcube $SSQ_{n-4}^{p}$ inside
`simplifiedShuffleCube n hn`. -/
def ssqSubcube (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock) :
    SimpleGraph (ssqSubcubeSet n (by omega) p) :=
  (simplifiedShuffleCube n hn).induce (ssqSubcubeSet n (by omega) p)

/-- Definitional expansion of `ssqSubcube`. -/
theorem ssqSubcube_def (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock) :
    ssqSubcube n hn hn6 p =
      (simplifiedShuffleCube n hn).induce (ssqSubcubeSet n (by omega) p) := rfl

@[simp, grind =]
theorem ssqSubcube_adj {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    {u v : ssqSubcubeSet n (by omega) p} :
    (ssqSubcube n hn hn6 p).Adj u v ↔ (simplifiedShuffleCube n hn).Adj u.1 v.1 := Iff.rfl

/-- Canonical isomorphism identifying each induced subcube `ssqSubcube n hn hn6 p` with
`simplifiedShuffleCube (n - 4)`. -/
def ssqSubcubeIso {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock) :
    ssqSubcube n hn hn6 p ≃g simplifiedShuffleCube (n - 4) (by omega) where
  toFun u := ssqSuffix4 hn6 u.1
  invFun s := ⟨ssqJoin4At hn hn6 p s, prefixBits_joinBits4At (by omega) p.1 s.1⟩
  left_inv u := by
    ext1; apply Subtype.ext
    have hu : prefixBits 4 (by omega) u.1.1 = p.1 := u.2
    simp only [val_ssqJoin4At, val_ssqSuffix4]
    rw [← hu, joinBits4At_prefixBits_suffixBits]
  right_inv s := ssqSuffix4_ssqJoin4At hn hn6 p s
  map_rel_iff' {u v} := by
    simp only [ssqSubcube_adj, simplifiedShuffleCube_adj_of_six_le hn hn6]
    have hu : prefixBits 4 (by omega) u.1.1 = p.1 := u.2
    have hv : prefixBits 4 (by omega) v.1.1 = p.1 := v.2
    have hp : ssqPrefix4 hn hn6 u.1 = ssqPrefix4 hn hn6 v.1 := Subtype.ext (hu.trans hv.symm)
    refine ⟨fun h ↦ Or.inl ⟨hu.trans hv.symm, h⟩, fun h ↦ ?_⟩
    rcases h with ⟨_, hs⟩ | ⟨_, hadj⟩
    · exact hs
    · rw [hp] at hadj
      exact (ssqBaseGraph.loopless.irrefl _ hadj).elim

@[simp, grind =]
theorem ssqSubcubeIso_apply {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    (u : ssqSubcubeSet n (by omega) p) :
    ssqSubcubeIso hn hn6 p u = ssqSuffix4 hn6 u.1 := rfl

@[simp, grind =]
theorem ssqSubcubeIso_symm_apply {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    (s : SSQVertex (n - 4)) :
    ((ssqSubcubeIso hn hn6 p).symm s).1 = ssqJoin4At hn hn6 p s := rfl

/-- The vertex subset of the $(n - 4)$-dimensional subcube $BSQ_{n-4}^{p}$ consisting of all
vertices in `Fin n → Bool` whose 4-bit prefix equals `p : Fin 4 → Bool`. -/
def bsqSubcubeSet (n : ℕ) (hn4 : 4 ≤ n) (p : Fin 4 → Bool) : Set (Fin n → Bool) :=
  { u | prefixBits 4 hn4 u = p }

/-- Definitional expansion of `bsqSubcubeSet`. -/
theorem bsqSubcubeSet_def (n : ℕ) (hn4 : 4 ≤ n) (p : Fin 4 → Bool) :
    bsqSubcubeSet n hn4 p = { u : Fin n → Bool | prefixBits 4 hn4 u = p } := rfl

@[simp, grind =]
theorem mem_bsqSubcubeSet {n : ℕ} (hn4 : 4 ≤ n) (p : Fin 4 → Bool) {u : Fin n → Bool} :
    u ∈ bsqSubcubeSet n hn4 p ↔ prefixBits 4 hn4 u = p := Iff.rfl

/-- The induced $(n - 4)$-dimensional subcube $BSQ_{n-4}^{p}$ inside `balancedShuffleCube n hn`. -/
def bsqSubcube (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool) :
    SimpleGraph (bsqSubcubeSet n (by omega) p) :=
  (balancedShuffleCube n hn).induce (bsqSubcubeSet n (by omega) p)

/-- Definitional expansion of `bsqSubcube`. -/
theorem bsqSubcube_def (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool) :
    bsqSubcube n hn hn6 p =
      (balancedShuffleCube n hn).induce (bsqSubcubeSet n (by omega) p) := rfl

@[simp, grind =]
theorem bsqSubcube_adj {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool)
    {u v : bsqSubcubeSet n (by omega) p} :
    (bsqSubcube n hn hn6 p).Adj u v ↔ (balancedShuffleCube n hn).Adj u.1 v.1 := Iff.rfl

/-- Canonical isomorphism identifying each induced subcube `bsqSubcube n hn hn6 p` with
`balancedShuffleCube (n - 4)`. -/
def bsqSubcubeIso {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool) :
    bsqSubcube n hn hn6 p ≃g balancedShuffleCube (n - 4) (by omega) where
  toFun u := suffixBits (n - 4) (by omega) u.1
  invFun s := ⟨joinBits4At (by omega) p s, prefixBits_joinBits4At (by omega) p s⟩
  left_inv u := Subtype.ext <| by
    change joinBits4At (by omega) p (suffixBits (n - 4) (by omega) u.1) = u.1
    have hu : prefixBits 4 (by omega) u.1 = p := u.2
    exact (congrArg (fun q ↦ joinBits4At (by omega) q (suffixBits (n - 4) (by omega) u.1))
      hu.symm).trans (joinBits4At_prefixBits_suffixBits (by omega) u.1)
  right_inv s := suffixBits_joinBits4At (by omega) p s
  map_rel_iff' {u v} := by
    simp only [bsqSubcube_adj, balancedShuffleCube_adj_of_six_le hn hn6]
    have hu : prefixBits 4 (by omega) u.1 = p := u.2
    have hv : prefixBits 4 (by omega) v.1 = p := v.2
    refine ⟨fun h ↦ Or.inl ⟨hu.trans hv.symm, h⟩, fun h ↦ ?_⟩
    rcases h with ⟨_, hs⟩ | ⟨_, hadj⟩
    · exact hs
    · rw [hu, hv] at hadj
      exact (bsqBaseGraph.loopless.irrefl _ hadj).elim

@[simp, grind =]
theorem bsqSubcubeIso_apply {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool)
    (u : bsqSubcubeSet n (by omega) p) :
    bsqSubcubeIso hn hn6 p u = suffixBits (n - 4) (by omega) u.1 := rfl

@[simp, grind =]
theorem bsqSubcubeIso_symm_apply {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool)
    (s : Fin (n - 4) → Bool) :
    ((bsqSubcubeIso hn hn6 p).symm s).1 = joinBits4At (by omega) p s := rfl

/-- Canonical isomorphism $SSQ_2 \simeq_g Q_2$. -/
def simplifiedShuffleCubeTwoIso :
    simplifiedShuffleCube 2 (by decide) ≃g hypercubeGraph 2 where
  toEquiv := ssqVertexTwoEquiv
  map_rel_iff' := by
    intro u v
    exact (simplifiedShuffleCube_adj_two (by decide) u v).symm

@[simp, grind =]
theorem simplifiedShuffleCubeTwoIso_apply (u : SSQVertex 2) :
    simplifiedShuffleCubeTwoIso u = u.1 := rfl

@[simp, grind =]
theorem simplifiedShuffleCubeTwoIso_symm_apply (v : Fin 2 → Bool) :
    (simplifiedShuffleCubeTwoIso.symm v).1 = v := rfl

/-- Canonical isomorphism $BSQ_2 \simeq_g Q_2$. -/
def balancedShuffleCubeTwoIso :
    balancedShuffleCube 2 (by decide) ≃g hypercubeGraph 2 where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro u v
    exact (balancedShuffleCube_adj_two (by decide) u v).symm

@[simp, grind =]
theorem balancedShuffleCubeTwoIso_apply (u : Fin 2 → Bool) :
    balancedShuffleCubeTwoIso u = u := rfl

@[simp, grind =]
theorem balancedShuffleCubeTwoIso_symm_apply (v : Fin 2 → Bool) :
    balancedShuffleCubeTwoIso.symm v = v := rfl

/-- Canonical box-product decomposition
$SSQ_{n+4} \simeq_g \mathrm{ssqBaseGraph} \mathbin{\square} SSQ_n$. -/
def simplifiedShuffleCubeAddFourIso {n : ℕ} (hn : n % 4 = 2) :
    simplifiedShuffleCube (n + 4) (by omega) ≃g ssqBaseGraph □ simplifiedShuffleCube n hn where
  toEquiv := ssqVertexAddFourEquiv hn
  map_rel_iff' {u v} := by
    simp only [ssqVertexAddFourEquiv_apply, boxProd_adj, simplifiedShuffleCube_adj_add_four hn,
      Subtype.ext_iff, val_ssqPrefix4, val_ssqSuffix4]
    tauto

@[simp, grind =]
theorem simplifiedShuffleCubeAddFourIso_apply {n : ℕ} (hn : n % 4 = 2)
    (u : SSQVertex (n + 4)) :
    simplifiedShuffleCubeAddFourIso hn u =
      (ssqPrefix4 (by omega) (by omega) u, ssqSuffix4 (by omega) u) := rfl

@[simp, grind =]
theorem simplifiedShuffleCubeAddFourIso_symm_apply {n : ℕ} (hn : n % 4 = 2)
    (ps : SSQBlock × SSQVertex n) :
    (simplifiedShuffleCubeAddFourIso hn).symm ps = ssqJoin4 hn ps.1 ps.2 := rfl

/-- Canonical box-product decomposition
$BSQ_{n+4} \simeq_g \mathrm{bsqBaseGraph} \mathbin{\square} BSQ_n$. -/
def balancedShuffleCubeAddFourIso {n : ℕ} (hn : n % 4 = 2) :
    balancedShuffleCube (n + 4) (by omega) ≃g bsqBaseGraph □ balancedShuffleCube n hn where
  toEquiv := splitBits4Equiv n
  map_rel_iff' {u v} := by
    simp only [splitBits4Equiv_apply, boxProd_adj, balancedShuffleCube_adj_add_four hn]
    tauto

@[simp, grind =]
theorem balancedShuffleCubeAddFourIso_apply {n : ℕ} (hn : n % 4 = 2)
    (u : Fin (n + 4) → Bool) :
    balancedShuffleCubeAddFourIso hn u =
      (prefixBits 4 (by omega) u, suffixBits n (by omega) u) := rfl

@[simp, grind =]
theorem balancedShuffleCubeAddFourIso_symm_apply {n : ℕ} (hn : n % 4 = 2)
    (ps : (Fin 4 → Bool) × (Fin n → Bool)) :
    (balancedShuffleCubeAddFourIso hn).symm ps = joinBits4 ps.1 ps.2 := rfl

private lemma ssq_existsUnique_of_exists {n : ℕ} {u v : SSQVertex n} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n)
    (hmem : (fun i ↦ xor (block4 j hj1 hj2 u.1 i) (block4 j hj1 hj2 v.1 i)) ∈ ssqV00)
    (huniq : ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < n), j' ≠ j →
      block4 j' hj'1 hj'2 u.1 = block4 j' hj'1 hj'2 v.1) :
    ∃! j : ℕ, ∃ (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n),
      (fun i ↦ xor (block4 j hj1 hj2 u.1 i) (block4 j hj1 hj2 v.1 i)) ∈ ssqV00 ∧
      ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < n), j' ≠ j →
        block4 j' hj'1 hj'2 u.1 = block4 j' hj'1 hj'2 v.1 := by
  refine ⟨j, ⟨hj1, hj2, hmem, huniq⟩, fun j₁ ⟨_, _, _, huniq₁⟩ ↦ by_contra fun hne ↦ ?_⟩
  have heq := huniq₁ j hj1 hj2 (Ne.symm hne)
  have hxor : (fun i ↦ xor (block4 j hj1 hj2 u.1 i) (block4 j hj1 hj2 v.1 i)) =
      fun _ ↦ false := by
    funext i
    have hi := congrFun heq i
    cases h1 : block4 j hj1 hj2 u.1 i <;> cases h2 : block4 j hj1 hj2 v.1 i <;> simp_all
  rw [hxor] at hmem
  exact not_const_false_mem_ssqV00 hmem

private lemma bsq_existsUnique_of_exists {n : ℕ} {u v : Fin n → Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n)
    (hadj : bsqBaseGraph.Adj (block4 j hj1 hj2 u) (block4 j hj1 hj2 v))
    (huniq : ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < n), j' ≠ j →
      block4 j' hj'1 hj'2 u = block4 j' hj'1 hj'2 v) :
    ∃! j : ℕ, ∃ (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n),
      bsqBaseGraph.Adj (block4 j hj1 hj2 u) (block4 j hj1 hj2 v) ∧
      ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < n), j' ≠ j →
        block4 j' hj'1 hj'2 u = block4 j' hj'1 hj'2 v := by
  refine ⟨j, ⟨hj1, hj2, hadj, huniq⟩, fun j₁ ⟨_, _, _, huniq₁⟩ ↦ by_contra fun hne ↦ ?_⟩
  have heq := huniq₁ j hj1 hj2 (Ne.symm hne)
  rw [heq] at hadj
  exact bsqBaseGraph.loopless.irrefl _ hadj

/-- Non-recursive blockwise adjacency characterization of `simplifiedShuffleCube`: two
vertices are adjacent iff either their 2-bit suffixes $u_4^0, v_4^0$ are adjacent in $Q_2$ and all
4-bit blocks $u_4^j, v_4^j$ ($1 \le j \le (n - 2)/4$) agree, or their 2-bit suffixes agree and
there is a unique 4-bit block index `j` whose XOR lies in `ssqV00` while all other
4-bit blocks agree. -/
theorem simplifiedShuffleCube_adj_iff_existsUnique_block {n : ℕ} (hn : n % 4 = 2)
    {u v : SSQVertex n} :
    (simplifiedShuffleCube n hn).Adj u v ↔
      ((hypercubeGraph 2).Adj (suffix2 (by omega) u.1) (suffix2 (by omega) v.1) ∧
        ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n),
          block4 j hj1 hj2 u.1 = block4 j hj1 hj2 v.1) ∨
      (suffix2 (by omega) u.1 = suffix2 (by omega) v.1 ∧
        ∃! j : ℕ, ∃ (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n),
          (fun i ↦ xor (block4 j hj1 hj2 u.1 i) (block4 j hj1 hj2 v.1 i)) ∈ ssqV00 ∧
          ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < n), j' ≠ j →
            block4 j' hj'1 hj'2 u.1 = block4 j' hj'1 hj'2 v.1) := by
  refine nat_mod_four_eq_two_rec
    (P := fun m hm ↦ ∀ u v : SSQVertex m,
      (simplifiedShuffleCube m hm).Adj u v ↔
        ((hypercubeGraph 2).Adj (suffix2 (by omega) u.1) (suffix2 (by omega) v.1) ∧
          ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < m),
            block4 j hj1 hj2 u.1 = block4 j hj1 hj2 v.1) ∨
        (suffix2 (by omega) u.1 = suffix2 (by omega) v.1 ∧
          ∃! j : ℕ, ∃ (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < m),
            (fun i ↦ xor (block4 j hj1 hj2 u.1 i) (block4 j hj1 hj2 v.1 i)) ∈ ssqV00 ∧
            ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < m), j' ≠ j →
              block4 j' hj'1 hj'2 u.1 = block4 j' hj'1 hj'2 v.1))
    ?_ ?_ n hn u v
  · intro u v
    rw [simplifiedShuffleCube_adj_two, suffix2_eq_self, suffix2_eq_self]
    refine ⟨fun hadj ↦ Or.inl ⟨hadj, fun j hj1 hj2 ↦ by omega⟩, ?_⟩
    rintro (⟨hadj, _⟩ | ⟨_, j, ⟨hj1, hj2, _⟩, _⟩)
    · exact hadj
    · omega
  · intro m hm ihm u v
    rw [simplifiedShuffleCube_adj_add_four hm]
    let k := (m + 2) / 4
    have hk4 : 4 * k = m + 2 := by omega
    have hk1 : 1 ≤ k := by omega
    have hk2 : 4 * k + 1 < m + 4 := by omega
    have htop_u : block4 k hk1 hk2 u.1 = prefixBits 4 (by omega) u.1 :=
      block4_top_eq_prefixBits (n := m + 4) (by omega) (by omega) u.1
    have htop_v : block4 k hk1 hk2 v.1 = prefixBits 4 (by omega) v.1 :=
      block4_top_eq_prefixBits (n := m + 4) (by omega) (by omega) v.1
    have hsuf_u : suffix2 (by omega) (ssqSuffix4 (by omega) u).1 = suffix2 (by omega) u.1 := rfl
    have hsuf_v : suffix2 (by omega) (ssqSuffix4 (by omega) v).1 = suffix2 (by omega) v.1 := rfl
    constructor
    · rintro (⟨hp, hs⟩ | ⟨hs, hp⟩)
      · rcases (ihm (ssqSuffix4 (by omega) u) (ssqSuffix4 (by omega) v)).mp hs with
          ⟨hs0, hsb⟩ | ⟨hs0, j, ⟨hj1, hj2, hmem, huniq⟩, _⟩
        · rw [hsuf_u, hsuf_v] at hs0
          refine Or.inl ⟨hs0, fun j hj1 hj2 ↦ ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact htop_u.trans (hp.trans htop_v.symm)
          · exact hsb j hj1 (by omega)
        · rw [hsuf_u, hsuf_v] at hs0
          refine Or.inr ⟨hs0, ssq_existsUnique_of_exists hj1 (by omega) hmem
            fun j' hj'1 hj'2 hj'ne ↦ ?_⟩
          by_cases hj'k : j' = k
          · subst hj'k; exact htop_u.trans (hp.trans htop_v.symm)
          · exact huniq j' hj'1 (by omega) hj'ne
      · have hs0 : suffix2 (by omega) u.1 = suffix2 (by omega) v.1 := by
          funext i; simpa [suffix2_apply] using congrFun hs ⟨i.val, by omega⟩
        refine Or.inr ⟨hs0, ssq_existsUnique_of_exists hk1 hk2 ?_ fun j' hj'1 hj'2 hj'ne ↦ ?_⟩
        · rw [htop_u, htop_v]; exact ssqBaseGraph_adj.mp hp
        · have hj'm : 4 * j' + 1 < m := by omega
          have h1 := congrArg (block4 j' hj'1 hj'm) hs
          simpa [val_ssqSuffix4, block4_suffixBits (n := m + 4) j' hj'1 hj'm (by omega)] using h1
    · rintro (⟨hs0, hb⟩ | ⟨hs0, j, ⟨hj1, hj2, hmem, huniq⟩, _⟩)
      · refine Or.inl ⟨htop_u.symm.trans ((hb k hk1 hk2).trans htop_v), ?_⟩
        exact (ihm (ssqSuffix4 (by omega) u) (ssqSuffix4 (by omega) v)).mpr
          (Or.inl ⟨hs0, fun j hj1 hj2 ↦ hb j hj1 (by omega)⟩)
      · by_cases hjk : j = k
        · subst hjk
          refine Or.inr ⟨eq_of_suffix2_and_block4 hm hs0 fun j' hj'1 hj'2 ↦
            huniq j' hj'1 (by omega) (by omega), ?_⟩
          rw [ssqBaseGraph_adj, val_ssqPrefix4, val_ssqPrefix4, ← htop_u, ← htop_v]
          exact hmem
        · have hjm : 4 * j + 1 < m := by omega
          refine Or.inl ⟨htop_u.symm.trans ((huniq k hk1 hk2 (Ne.symm hjk)).trans htop_v), ?_⟩
          exact (ihm (ssqSuffix4 (by omega) u) (ssqSuffix4 (by omega) v)).mpr
            (Or.inr ⟨hs0, ssq_existsUnique_of_exists hj1 hjm hmem
              fun j' hj'1 hj'2 hj'ne ↦ huniq j' hj'1 (by omega) hj'ne⟩)

/-- Non-recursive blockwise adjacency characterization of `balancedShuffleCube`: two
vertices are adjacent iff either their 2-bit suffixes $u_4^0, v_4^0$ are adjacent in $Q_2$ and all
4-bit blocks $u_4^j, v_4^j$ ($1 \le j \le (n - 2)/4$) agree, or their 2-bit suffixes agree and
there is a unique 4-bit block index `j` where `bsqBaseGraph.Adj` holds while all other 4-bit blocks
agree. -/
theorem balancedShuffleCube_adj_iff_existsUnique_block {n : ℕ} (hn : n % 4 = 2)
    {u v : Fin n → Bool} :
    (balancedShuffleCube n hn).Adj u v ↔
      ((hypercubeGraph 2).Adj (suffix2 (by omega) u) (suffix2 (by omega) v) ∧
        ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n),
          block4 j hj1 hj2 u = block4 j hj1 hj2 v) ∨
      (suffix2 (by omega) u = suffix2 (by omega) v ∧
        ∃! j : ℕ, ∃ (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < n),
          bsqBaseGraph.Adj (block4 j hj1 hj2 u) (block4 j hj1 hj2 v) ∧
          ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < n), j' ≠ j →
            block4 j' hj'1 hj'2 u = block4 j' hj'1 hj'2 v) := by
  refine nat_mod_four_eq_two_rec
    (P := fun m hm ↦ ∀ u v : Fin m → Bool,
      (balancedShuffleCube m hm).Adj u v ↔
        ((hypercubeGraph 2).Adj (suffix2 (by omega) u) (suffix2 (by omega) v) ∧
          ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < m),
            block4 j hj1 hj2 u = block4 j hj1 hj2 v) ∨
        (suffix2 (by omega) u = suffix2 (by omega) v ∧
          ∃! j : ℕ, ∃ (hj1 : 1 ≤ j) (hj2 : 4 * j + 1 < m),
            bsqBaseGraph.Adj (block4 j hj1 hj2 u) (block4 j hj1 hj2 v) ∧
            ∀ (j' : ℕ) (hj'1 : 1 ≤ j') (hj'2 : 4 * j' + 1 < m), j' ≠ j →
              block4 j' hj'1 hj'2 u = block4 j' hj'1 hj'2 v))
    ?_ ?_ n hn u v
  · intro u v
    rw [balancedShuffleCube_adj_two, suffix2_eq_self, suffix2_eq_self]
    refine ⟨fun hadj ↦ Or.inl ⟨hadj, fun j hj1 hj2 ↦ by omega⟩, ?_⟩
    rintro (⟨hadj, _⟩ | ⟨_, j, ⟨hj1, hj2, _⟩, _⟩)
    · exact hadj
    · omega
  · intro m hm ihm u v
    rw [balancedShuffleCube_adj_add_four hm]
    let k := (m + 2) / 4
    have hk4 : 4 * k = m + 2 := by omega
    have hk1 : 1 ≤ k := by omega
    have hk2 : 4 * k + 1 < m + 4 := by omega
    have htop_u : block4 k hk1 hk2 u = prefixBits 4 (by omega) u :=
      block4_top_eq_prefixBits (n := m + 4) (by omega) (by omega) u
    have htop_v : block4 k hk1 hk2 v = prefixBits 4 (by omega) v :=
      block4_top_eq_prefixBits (n := m + 4) (by omega) (by omega) v
    have hsuf_u : suffix2 (by omega) (suffixBits m (by omega) u) = suffix2 (by omega) u := rfl
    have hsuf_v : suffix2 (by omega) (suffixBits m (by omega) v) = suffix2 (by omega) v := rfl
    constructor
    · rintro (⟨hp, hs⟩ | ⟨hs, hp⟩)
      · rcases (ihm (suffixBits m (by omega) u) (suffixBits m (by omega) v)).mp hs with
          ⟨hs0, hsb⟩ | ⟨hs0, j, ⟨hj1, hj2, hadj, huniq⟩, _⟩
        · rw [hsuf_u, hsuf_v] at hs0
          refine Or.inl ⟨hs0, fun j hj1 hj2 ↦ ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact htop_u.trans (hp.trans htop_v.symm)
          · exact hsb j hj1 (by omega)
        · rw [hsuf_u, hsuf_v] at hs0
          refine Or.inr ⟨hs0, bsq_existsUnique_of_exists hj1 (by omega) hadj
            fun j' hj'1 hj'2 hj'ne ↦ ?_⟩
          by_cases hj'k : j' = k
          · subst hj'k; exact htop_u.trans (hp.trans htop_v.symm)
          · exact huniq j' hj'1 (by omega) hj'ne
      · have hs0 : suffix2 (by omega) u = suffix2 (by omega) v := by
          funext i; simpa [suffix2_apply] using congrFun hs ⟨i.val, by omega⟩
        refine Or.inr ⟨hs0, bsq_existsUnique_of_exists hk1 hk2 ?_ fun j' hj'1 hj'2 hj'ne ↦ ?_⟩
        · rw [htop_u, htop_v]; exact hp
        · have hj'm : 4 * j' + 1 < m := by omega
          have h1 := congrArg (block4 j' hj'1 hj'm) hs
          simpa [block4_suffixBits (n := m + 4) j' hj'1 hj'm (by omega)] using h1
    · rintro (⟨hs0, hb⟩ | ⟨hs0, j, ⟨hj1, hj2, hadj, huniq⟩, _⟩)
      · refine Or.inl ⟨htop_u.symm.trans ((hb k hk1 hk2).trans htop_v), ?_⟩
        exact (ihm (suffixBits m (by omega) u) (suffixBits m (by omega) v)).mpr
          (Or.inl ⟨hs0, fun j hj1 hj2 ↦ hb j hj1 (by omega)⟩)
      · by_cases hjk : j = k
        · subst hjk
          refine Or.inr ⟨eq_of_suffix2_and_block4 hm hs0 fun j' hj'1 hj'2 ↦
            huniq j' hj'1 (by omega) (by omega), ?_⟩
          rw [← htop_u, ← htop_v]; exact hadj
        · have hjm : 4 * j + 1 < m := by omega
          refine Or.inl ⟨htop_u.symm.trans ((huniq k hk1 hk2 (Ne.symm hjk)).trans htop_v), ?_⟩
          exact (ihm (suffixBits m (by omega) u) (suffixBits m (by omega) v)).mpr
            (Or.inr ⟨hs0, bsq_existsUnique_of_exists hj1 hjm hadj
              fun j' hj'1 hj'2 hj'ne ↦ huniq j' hj'1 (by omega) hj'ne⟩)

private lemma isRegularOfDegree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {d : ℕ} (hH : H.IsRegularOfDegree d) :
    G.IsRegularOfDegree d := by
  intro v
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (e.mapNeighborSet v),
    card_neighborSet_eq_degree, hH (e v)]

private lemma isRegularOfDegree_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] [(G □ H).LocallyFinite] {d₁ d₂ : ℕ}
    (hG : G.IsRegularOfDegree d₁) (hH : H.IsRegularOfDegree d₂) :
    (G □ H).IsRegularOfDegree (d₁ + d₂) := by
  intro x
  rw [degree_boxProd, hG x.1, hH x.2]

/-- Every $n$-dimensional simplified shuffle-cube $SSQ_n$ (`n % 4 = 2`) is $n$-regular. -/
theorem isRegularOfDegree_simplifiedShuffleCube {n : ℕ} (hn : n % 4 = 2) :
    (simplifiedShuffleCube n hn).IsRegularOfDegree n := by
  refine nat_mod_four_eq_two_rec
    (P := fun m hm ↦ (simplifiedShuffleCube m hm).IsRegularOfDegree m) ?_ ?_ n hn
  · exact isRegularOfDegree_of_iso simplifiedShuffleCubeTwoIso (isRegularOfDegree_hypercubeGraph 2)
  · intro m hm ihm
    have hbox : (ssqBaseGraph □ simplifiedShuffleCube m hm).IsRegularOfDegree (m + 4) := by
      simpa [Nat.add_comm] using
        isRegularOfDegree_boxProd isRegularOfDegree_ssqBaseGraph ihm
    exact isRegularOfDegree_of_iso (simplifiedShuffleCubeAddFourIso hm) hbox

/-- Every $n$-dimensional balanced shuffle-cube $BSQ_n$ (`n % 4 = 2`) is $n$-regular. -/
theorem isRegularOfDegree_balancedShuffleCube {n : ℕ} (hn : n % 4 = 2) :
    (balancedShuffleCube n hn).IsRegularOfDegree n := by
  refine nat_mod_four_eq_two_rec
    (P := fun m hm ↦ (balancedShuffleCube m hm).IsRegularOfDegree m) ?_ ?_ n hn
  · exact isRegularOfDegree_of_iso balancedShuffleCubeTwoIso (isRegularOfDegree_hypercubeGraph 2)
  · intro m hm ihm
    have hbox : (bsqBaseGraph □ balancedShuffleCube m hm).IsRegularOfDegree (m + 4) := by
      simpa [Nat.add_comm] using
        isRegularOfDegree_boxProd isRegularOfDegree_bsqBaseGraph ihm
    exact isRegularOfDegree_of_iso (balancedShuffleCubeAddFourIso hm) hbox

/-- For every `n ≥ 6` with `n % 4 = 2`, `simplifiedShuffleCube n hn` is not bipartite, witnessed
by embedding the 3-cycle in `ssqBaseGraph` via a fixed zero `(n - 4)`-suffix. -/
theorem not_isBipartite_simplifiedShuffleCube_of_six_le {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) :
    ¬ (simplifiedShuffleCube n hn).IsBipartite := by
  let f : ssqBaseGraph →g simplifiedShuffleCube n hn :=
    { toFun := fun p ↦ ssqJoin4At hn hn6 p ⟨fun _ ↦ false, fun _ _ _ ↦ rfl⟩
      map_rel' := by
        intro p q hpq
        rw [simplifiedShuffleCube_adj_of_six_le hn hn6]
        refine Or.inr ⟨?_, ?_⟩
        · simp only [val_ssqJoin4At, suffixBits_joinBits4At]
        · simpa [ssqPrefix4_ssqJoin4At] using hpq }
  exact fun h ↦ not_isBipartite_ssqBaseGraph (h.of_hom f)

private lemma bsqParityCount_add_four {m : ℕ} (hm : m % 4 = 2) (w : Fin (m + 4) → Bool) :
    #(Finset.univ.filter fun i : Fin (m + 4) ↦
        (i.val = 1 ∨ i.val % 4 = 0) ∧ w i = true) =
      #(Finset.univ.filter fun i : Fin m ↦
          (i.val = 1 ∨ i.val % 4 = 0) ∧ suffixBits m (by omega) w i = true) +
        if prefixBits 4 (by omega) w 2 = true then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
  have htail : (∑ j : Fin 4, if ((m + j.val = 1 ∨ (m + j.val) % 4 = 0) ∧
      w (Fin.natAdd m j) = true) then 1 else 0) =
      if prefixBits 4 (by omega) w 2 = true then 1 else 0 := by
    rw [Fin.sum_univ_four]
    have h0 : ¬ (m = 1 ∨ m % 4 = 0) := by omega
    have h1 : ¬ (m = 0 ∨ (m + 1) % 4 = 0) := by omega
    have h2 : (m + 2) % 4 = 0 := by omega
    have h3 : ¬ ((m + 3) % 4 = 0) := by omega
    have hw2 : w (Fin.natAdd m 2) = prefixBits 4 (by omega) w 2 :=
      congrArg w (Fin.ext (by dsimp; omega))
    simp [h0, h1, h2, h3, hw2]
  rw [htail]
  rfl

/-- Properness proof for `bsqColoring`. -/
theorem bsqColoring_valid {n : ℕ} (hn : n % 4 = 2) :
    ∀ {u v : Fin n → Bool}, (balancedShuffleCube n hn).Adj u v →
      (⟨(#(Finset.univ.filter fun i : Fin n ↦
          (i.val = 1 ∨ i.val % 4 = 0) ∧ u i = true)) % 2,
        Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
      ⟨(#(Finset.univ.filter fun i : Fin n ↦
          (i.val = 1 ∨ i.val % 4 = 0) ∧ v i = true)) % 2,
        Nat.mod_lt _ (by decide)⟩ := by
  refine nat_mod_four_eq_two_rec
    (P := fun m hm ↦ ∀ {u v : Fin m → Bool}, (balancedShuffleCube m hm).Adj u v →
      (⟨(#(Finset.univ.filter fun i : Fin m ↦
          (i.val = 1 ∨ i.val % 4 = 0) ∧ u i = true)) % 2,
        Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
      ⟨(#(Finset.univ.filter fun i : Fin m ↦
          (i.val = 1 ∨ i.val % 4 = 0) ∧ v i = true)) % 2,
        Nat.mod_lt _ (by decide)⟩) ?_ ?_ n hn
  · intro u v hadj
    rw [balancedShuffleCube_adj_two] at hadj
    revert u v hadj
    decide
  · intro m hm ihm u v hadj hcol
    rw [balancedShuffleCube_adj_add_four hm] at hadj
    have hmod := Fin.mk.inj hcol
    rw [bsqParityCount_add_four hm u, bsqParityCount_add_four hm v] at hmod
    rcases hadj with ⟨hp, hs⟩ | ⟨hs, hp⟩
    · rw [hp] at hmod
      have hsub : (⟨(#(Finset.univ.filter fun i : Fin m ↦
            (i.val = 1 ∨ i.val % 4 = 0) ∧ suffixBits m (by omega) u i = true)) % 2,
          Nat.mod_lt _ (by decide)⟩ : Fin 2) =
          ⟨(#(Finset.univ.filter fun i : Fin m ↦
            (i.val = 1 ∨ i.val % 4 = 0) ∧ suffixBits m (by omega) v i = true)) % 2,
          Nat.mod_lt _ (by decide)⟩ := by
        refine Fin.ext ?_; dsimp only; omega
      exact ihm hs hsub
    · rw [hs] at hmod
      have h2ne : prefixBits 4 (by omega) u 2 ≠ prefixBits 4 (by omega) v 2 := hp.1
      cases hu2 : prefixBits 4 (by omega) u 2 <;> cases hv2 : prefixBits 4 (by omega) v 2 <;>
        simp_all <;> omega

/-- Explicit 2-coloring of `balancedShuffleCube n hn` given by the parity of the sum
of bits at coordinates `i = 1` and `i % 4 = 0`. -/
def bsqColoring {n : ℕ} (hn : n % 4 = 2) : (balancedShuffleCube n hn).Coloring (Fin 2) :=
  Coloring.mk
    (fun u ↦ ⟨(#(Finset.univ.filter fun i : Fin n ↦
        (i.val = 1 ∨ i.val % 4 = 0) ∧ u i = true)) % 2,
      Nat.mod_lt _ (by decide)⟩)
    (fun hadj ↦ bsqColoring_valid hn hadj)

@[simp]
theorem bsqColoring_apply {n : ℕ} (hn : n % 4 = 2) (u : Fin n → Bool) :
    bsqColoring hn u =
      ⟨(#(Finset.univ.filter fun i : Fin n ↦
          (i.val = 1 ∨ i.val % 4 = 0) ∧ u i = true)) % 2,
        Nat.mod_lt _ (by decide)⟩ := rfl

/-- Every $n$-dimensional balanced shuffle-cube $BSQ_n$ (`n % 4 = 2`) is bipartite. -/
theorem isBipartite_balancedShuffleCube {n : ℕ} (hn : n % 4 = 2) :
    (balancedShuffleCube n hn).IsBipartite :=
  ⟨bsqColoring hn⟩

end Decompositions

end Papers.arxiv_2409_14015
