/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Ma, Jianfeng Wang, Guang Li, Sandi
   Klavžar, "On $\ell$-distance-balancedness of cubic Cayley graphs of dihedral groups",
   arXiv:2412.18893v1, https://arxiv.org/abs/2412.18893v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral Group Generators, Cayley Graphs, and Adjacency Lemmas

This module establishes the canonical dihedral group generators, the two cubic Cayley graph
generating sets $S_1 = \{a, a^{n-1}, ba^r\}$ and $S_2 = \{a^k, a^{n-k}, ba^t\}$, symmetry,
irreflexivity, connectedness, $3$-regularity, and the explicit neighbor characterizations from
Section 2 of Gang Ma, Jianfeng Wang, Guang Li, and Sandi Klavžar, *On $\ell$-distance-balancedness
of cubic Cayley graphs of dihedral groups*, `arXiv:2412.18893`.

## Main declarations

* `Papers.«arxiv-2412.18893».aGen`, `Papers.«arxiv-2412.18893».bGen`,
  `Papers.«arxiv-2412.18893».typeOneGenSet`, `Papers.«arxiv-2412.18893».typeTwoGenSet`,
  `Papers.«arxiv-2412.18893».rotVertexSet`, `Papers.«arxiv-2412.18893».reflVertexSet`.
* `Papers.«arxiv-2412.18893».dihedral_rot_inv_nat`, `Papers.«arxiv-2412.18893».dihedral_refl_inv`,
  `Papers.«arxiv-2412.18893».dihedral_refl_conj_b`: algebraic identities in `DihedralGroup n`.
* `Papers.«arxiv-2412.18893».typeOneGenSet_inv_eq`,
  `Papers.«arxiv-2412.18893».one_notMem_typeOneGenSet`,
  `Papers.«arxiv-2412.18893».ncard_typeOneGenSet`,
  `Papers.«arxiv-2412.18893».closure_typeOneGenSet_eq_top`,
  `Papers.«arxiv-2412.18893».connected_cayleyTypeOne`,
  `Papers.«arxiv-2412.18893».isRegularOfDegree_three_cayleyTypeOne`.
* `Papers.«arxiv-2412.18893».typeTwoGenSet_inv_eq`,
  `Papers.«arxiv-2412.18893».typeTwoGenSet_congr_t`,
  `Papers.«arxiv-2412.18893».one_notMem_typeTwoGenSet`,
  `Papers.«arxiv-2412.18893».ncard_typeTwoGenSet`,
  `Papers.«arxiv-2412.18893».closure_typeTwoGenSet_eq_top`,
  `Papers.«arxiv-2412.18893».connected_cayleyTypeTwo`,
  `Papers.«arxiv-2412.18893».isRegularOfDegree_three_cayleyTypeTwo`.
* `Papers.«arxiv-2412.18893».cayleyTypeOne_adj_r_sub`,
  `Papers.«arxiv-2412.18893».cayleyTypeOne_adj_r_add`,
  `Papers.«arxiv-2412.18893».cayleyTypeOne_adj_r_sr`,
  `Papers.«arxiv-2412.18893».cayleyTypeOne_adj_sr_sub`,
  `Papers.«arxiv-2412.18893».cayleyTypeOne_adj_sr_add`,
  `Papers.«arxiv-2412.18893».cayleyTypeOne_adj_sr_r`,
  `Papers.«arxiv-2412.18893».neighborSet_cayleyTypeOne_r`,
  `Papers.«arxiv-2412.18893».neighborSet_cayleyTypeOne_sr`.
* `Papers.«arxiv-2412.18893».cayleyTypeTwo_adj_r_sub`,
  `Papers.«arxiv-2412.18893».cayleyTypeTwo_adj_r_add`,
  `Papers.«arxiv-2412.18893».cayleyTypeTwo_adj_r_sr`,
  `Papers.«arxiv-2412.18893».cayleyTypeTwo_adj_sr_sub`,
  `Papers.«arxiv-2412.18893».cayleyTypeTwo_adj_sr_add`,
  `Papers.«arxiv-2412.18893».cayleyTypeTwo_adj_sr_r`,
  `Papers.«arxiv-2412.18893».neighborSet_cayleyTypeTwo_r`,
  `Papers.«arxiv-2412.18893».neighborSet_cayleyTypeTwo_sr`.

## Source correspondence

`main.tex` (`arXiv:2412.18893`):
* Section 1 (`main.tex:94-99`): `aGen`, `bGen`, `typeOneGenSet`, `typeTwoGenSet`,
  `mulCayley_adj_iff_mem_of_inv_eq`.
* Lemma `\ref{L:dihe-1}` (`main.tex:233-244`): `dihedral_rot_inv_nat`, `dihedral_rot_inv`,
  `dihedral_refl_inv`, `dihedral_refl_inv_nat`, `dihedral_refl_conj_b`, `dihedral_refl_conj_b_nat`.
* Lemma `\ref{L:Cay-cubic1}` (`main.tex:246-262`): `cayleyTypeOne_adj_r_*`,
  `cayleyTypeOne_adj_sr_*`, `neighborSet_cayleyTypeOne_r`, `neighborSet_cayleyTypeOne_sr`.
* Lemma `\ref{L:Cay-cubic2}` (`main.tex:264-285`): `cayleyTypeTwo_adj_r_*`,
  `cayleyTypeTwo_adj_sr_*`, `neighborSet_cayleyTypeTwo_r`, `neighborSet_cayleyTypeTwo_sr`.

-/

public section

namespace Papers.arxiv_2412_18893

open DihedralGroup SimpleGraph
open scoped Pointwise

/-! ### 1. Dihedral Group Generators and Algebraic Identities -/

section DihedralGenerators

/-- Standard rotation generator `a = DihedralGroup.r 1` of `DihedralGroup n`. -/
@[expose] def aGen (n : ℕ) : DihedralGroup n := DihedralGroup.r 1

/-- Standard reflection generator `b = DihedralGroup.sr 0` of `DihedralGroup n`. -/
@[expose] def bGen (n : ℕ) : DihedralGroup n := DihedralGroup.sr 0

/-- Definitional unfolding of `aGen`. -/
theorem aGen_def (n : ℕ) : aGen n = DihedralGroup.r 1 := rfl

/-- Definitional unfolding of `bGen`. -/
theorem bGen_def (n : ℕ) : bGen n = DihedralGroup.sr 0 := rfl

/-- Power `a^k` in `DihedralGroup n` equals `DihedralGroup.r k`. -/
@[simp]
theorem aGen_pow (n k : ℕ) : aGen n ^ k = DihedralGroup.r (k : ZMod n) := by
  rw [aGen_def, DihedralGroup.r_one_pow]

/-- Integer power `a^k` in `DihedralGroup n` equals `DihedralGroup.r k`. -/
@[simp]
theorem aGen_zpow (n : ℕ) (k : ℤ) : aGen n ^ k = DihedralGroup.r (k : ZMod n) := by
  rw [aGen_def, DihedralGroup.r_one_zpow]

/-- Product `b * a^k` in `DihedralGroup n` equals `DihedralGroup.sr k`. -/
theorem bGen_mul_aGen_pow (n k : ℕ) : bGen n * aGen n ^ k = DihedralGroup.sr (k : ZMod n) := by
  rw [bGen_def, aGen_pow, DihedralGroup.sr_mul_r, zero_add]

/-- Product `b * a^k` for an integer exponent `k` equals `DihedralGroup.sr k`. -/
theorem bGen_mul_aGen_zpow (n : ℕ) (k : ℤ) :
    bGen n * aGen n ^ k = DihedralGroup.sr (k : ZMod n) := by
  rw [bGen_def, aGen_zpow, DihedralGroup.sr_mul_r, zero_add]

/-- Product `b * DihedralGroup.r i` equals `DihedralGroup.sr i`. -/
@[simp]
theorem bGen_mul_r (n : ℕ) (i : ZMod n) : bGen n * DihedralGroup.r i = DihedralGroup.sr i := by
  rw [bGen_def, DihedralGroup.sr_mul_r, zero_add]

/-- Relation `b^2 = 1` in `DihedralGroup n`. -/
@[simp]
theorem bGen_mul_bGen (n : ℕ) : bGen n * bGen n = 1 := by
  rw [bGen_def, DihedralGroup.sr_mul_self]

/-- Inverse `(a^i)⁻¹ = a^{n - i}` in `DihedralGroup n` for `i ≤ n`. -/
theorem dihedral_rot_inv_nat {n i : ℕ} (hi : i ≤ n) :
    (aGen n ^ i)⁻¹ = aGen n ^ (n - i) := by
  rw [aGen_pow, DihedralGroup.inv_r, aGen_pow, Nat.cast_sub hi, ZMod.natCast_self, zero_sub]

/-- Inverse `(a^i)⁻¹ = a^{-i}` in `DihedralGroup n` for `i : ZMod n`. -/
theorem dihedral_rot_inv (n : ℕ) (i : ZMod n) :
    (DihedralGroup.r i)⁻¹ = DihedralGroup.r (-i) :=
  DihedralGroup.inv_r i

/-- Inverse `(b * a^i)⁻¹ = b * a^i` in `DihedralGroup n` for `i : ZMod n`. -/
theorem dihedral_refl_inv (n : ℕ) (i : ZMod n) :
    (bGen n * DihedralGroup.r i)⁻¹ = bGen n * DihedralGroup.r i := by
  rw [bGen_mul_r, DihedralGroup.inv_sr]

/-- Natural-exponent form `(b * a^i)⁻¹ = b * a^i` in `DihedralGroup n`. -/
theorem dihedral_refl_inv_nat (n i : ℕ) :
    (bGen n * aGen n ^ i)⁻¹ = bGen n * aGen n ^ i := by
  rw [bGen_mul_aGen_pow, DihedralGroup.inv_sr]

/-- Conjugation relation `b * a^i * b = a^{-i}` in `DihedralGroup n`. -/
theorem dihedral_refl_conj_b (n : ℕ) (i : ZMod n) :
    bGen n * DihedralGroup.r i * bGen n = (DihedralGroup.r i)⁻¹ := by
  rw [bGen_mul_r, bGen_def, DihedralGroup.sr_mul_sr, zero_sub, DihedralGroup.inv_r]

/-- Natural-exponent form `b * a^i * b = a^{-i}` in `DihedralGroup n`. -/
theorem dihedral_refl_conj_b_nat (n i : ℕ) :
    bGen n * aGen n ^ i * bGen n = aGen n ^ (-(i : ℤ)) := by
  rw [bGen_mul_aGen_pow, bGen_def, DihedralGroup.sr_mul_sr, zero_sub, aGen_zpow, Int.cast_neg,
    Int.cast_natCast]

end DihedralGenerators

/-! ### 2. Generating Sets, Vertex Partition, Connectedness, and Cubic Regularity -/

section GeneratingSets

/-- The type-one generating subset `S₁ = {a, a^{n-1}, b * a^r}` of `DihedralGroup n`. -/
@[expose] def typeOneGenSet (n r : ℕ) : Set (DihedralGroup n) :=
  {aGen n, aGen n ^ (n - 1), bGen n * aGen n ^ r}

/-- The type-two generating subset `S₂ = {a^k, a^{n-k}, b * a^t}` of `DihedralGroup n`. -/
@[expose] def typeTwoGenSet (n k t : ℕ) : Set (DihedralGroup n) :=
  {aGen n ^ k, aGen n ^ (n - k), bGen n * aGen n ^ t}

/-- Rotation coset `V₁ = {r i | i : ZMod n}` in `DihedralGroup n`. -/
@[expose] def rotVertexSet (n : ℕ) : Set (DihedralGroup n) :=
  {g | ∃ i : ZMod n, g = DihedralGroup.r i}

/-- Reflection coset `V₂ = {sr i | i : ZMod n}` in `DihedralGroup n`. -/
@[expose] def reflVertexSet (n : ℕ) : Set (DihedralGroup n) :=
  {g | ∃ i : ZMod n, g = DihedralGroup.sr i}

/-- Definitional unfolding of `typeOneGenSet`. -/
theorem typeOneGenSet_def (n r : ℕ) :
    typeOneGenSet n r = {aGen n, aGen n ^ (n - 1), bGen n * aGen n ^ r} := rfl

/-- Definitional unfolding of `typeTwoGenSet`. -/
theorem typeTwoGenSet_def (n k t : ℕ) :
    typeTwoGenSet n k t = {aGen n ^ k, aGen n ^ (n - k), bGen n * aGen n ^ t} := rfl

/-- Explicit `ZMod n` element characterization of `typeOneGenSet n r` for `1 ≤ n`. -/
theorem mem_typeOneGenSet_iff {n r : ℕ} (hn : 1 ≤ n) (g : DihedralGroup n) :
    g ∈ typeOneGenSet n r ↔
      g = DihedralGroup.r 1 ∨ g = DihedralGroup.r (-1) ∨
        g = DihedralGroup.sr (r : ZMod n) := by
  rw [typeOneGenSet_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, aGen_pow, bGen_mul_r]
  rw [aGen_def]
  have hpred : ((n - 1 : ℕ) : ZMod n) = (-1 : ZMod n) := by
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hpred]

/-- Explicit `ZMod n` element characterization of `typeTwoGenSet n k t` for `k ≤ n`. -/
theorem mem_typeTwoGenSet_iff {n k t : ℕ} (hk : k ≤ n) (g : DihedralGroup n) :
    g ∈ typeTwoGenSet n k t ↔
      g = DihedralGroup.r (k : ZMod n) ∨ g = DihedralGroup.r (-(k : ZMod n)) ∨
        g = DihedralGroup.sr (t : ZMod n) := by
  rw [typeTwoGenSet_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, aGen_pow, bGen_mul_r]
  have hsub : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
    rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]
  rw [hsub]

/-- Reducing the reflection exponent `t` modulo `n` preserves `typeTwoGenSet`. -/
theorem typeTwoGenSet_congr_t {n k t t' : ℕ} (h : (t : ZMod n) = (t' : ZMod n)) :
    typeTwoGenSet n k t = typeTwoGenSet n k t' := by
  simp only [typeTwoGenSet_def, bGen_mul_aGen_pow, h]

/-- Membership in `rotVertexSet n`. -/
@[simp]
theorem mem_rotVertexSet_iff {n : ℕ} {g : DihedralGroup n} :
    g ∈ rotVertexSet n ↔ ∃ i : ZMod n, g = DihedralGroup.r i := .rfl

/-- Membership in `reflVertexSet n`. -/
@[simp]
theorem mem_reflVertexSet_iff {n : ℕ} {g : DihedralGroup n} :
    g ∈ reflVertexSet n ↔ ∃ i : ZMod n, g = DihedralGroup.sr i := .rfl

-- `@[simp]` omitted: `mem_rotVertexSet_iff` already simplifies the LHS (`simpNF`).
/-- Rotation elements lie in `rotVertexSet n`. -/
theorem r_mem_rotVertexSet {n : ℕ} (i : ZMod n) : DihedralGroup.r i ∈ rotVertexSet n := ⟨i, rfl⟩

-- `@[simp]` omitted: `mem_reflVertexSet_iff` already simplifies the LHS (`simpNF`).
/-- Reflection elements lie in `reflVertexSet n`. -/
theorem sr_mem_reflVertexSet {n : ℕ} (i : ZMod n) : DihedralGroup.sr i ∈ reflVertexSet n :=
  ⟨i, rfl⟩

-- `@[simp]` omitted: `mem_rotVertexSet_iff` already simplifies the LHS (`simpNF`).
/-- Reflection elements do not lie in `rotVertexSet n`. -/
theorem sr_notMem_rotVertexSet {n : ℕ} (i : ZMod n) : DihedralGroup.sr i ∉ rotVertexSet n := by
  rintro ⟨j, hj⟩; cases hj

-- `@[simp]` omitted: `mem_reflVertexSet_iff` already simplifies the LHS (`simpNF`).
/-- Rotation elements do not lie in `reflVertexSet n`. -/
theorem r_notMem_reflVertexSet {n : ℕ} (i : ZMod n) : DihedralGroup.r i ∉ reflVertexSet n := by
  rintro ⟨j, hj⟩; cases hj

/-- When `1 ∉ S` and `S⁻¹ = S`, adjacency `u ~ v` in `mulCayley S` coincides with `u⁻¹ * v ∈ S`. -/
theorem mulCayley_adj_iff_mem_of_inv_eq {M : Type*} [Group M] {S : Set M}
    (h1 : (1 : M) ∉ S) (hS : S⁻¹ = S) (u v : M) :
    (mulCayley S).Adj u v ↔ u⁻¹ * v ∈ S := by
  rw [mulCayley_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun huv ↦ ⟨fun heq ↦ h1 (by simpa [heq] using huv), Or.inl huv⟩⟩
  rcases h with huv | hvu
  · exact huv
  · have hmem : (v⁻¹ * u)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hvu
    rw [hS, mul_inv_rev, inv_inv] at hmem
    exact hmem

/-- For `1 ≤ n`, `typeOneGenSet n r` is symmetric under inversion. -/
theorem typeOneGenSet_inv_eq {n r : ℕ} (hn : 1 ≤ n) :
    (typeOneGenSet n r)⁻¹ = typeOneGenSet n r := by
  ext g
  rw [Set.mem_inv, mem_typeOneGenSet_iff hn, mem_typeOneGenSet_iff hn]
  rcases g with i | i
  · simp only [inv_r, DihedralGroup.r.injEq, reduceCtorEq, or_false, neg_inj]
    rw [neg_eq_iff_eq_neg, or_comm]
  · simp [inv_sr]

/-- For `2 ≤ n`, the identity element does not belong to `typeOneGenSet n r`. -/
theorem one_notMem_typeOneGenSet {n r : ℕ} (hn : 2 ≤ n) :
    (1 : DihedralGroup n) ∉ typeOneGenSet n r := by
  rw [mem_typeOneGenSet_iff (by omega), DihedralGroup.one_def]
  simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false]
  have _ : Fact (1 < n) := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hv
    omega
  exact not_or.mpr ⟨Ne.symm h1, by rw [eq_comm, neg_eq_zero]; exact h1⟩

private lemma one_ne_neg_one_zmod {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ (-1 : ZMod n) := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := by norm_num
      _ = 1 + -(-1 : ZMod n) := by simp
      _ = 1 - (-1 : ZMod n) := (sub_eq_add_neg 1 (-1)).symm
      _ = 0 := sub_eq_zero.mpr h
  have hv := congrArg ZMod.val h2
  have hlt : 2 < n := by omega
  rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) from rfl, ZMod.val_natCast_of_lt hlt,
    ZMod.val_zero] at hv
  omega

/-- For `3 ≤ n`, `typeOneGenSet n r` has cardinality `3`. -/
theorem ncard_typeOneGenSet {n r : ℕ} (hn : 3 ≤ n) :
    (typeOneGenSet n r).ncard = 3 := by
  have h1 : DihedralGroup.r (1 : ZMod n) ≠ DihedralGroup.r (-1) := fun h ↦
    one_ne_neg_one_zmod hn (DihedralGroup.r.inj h)
  have h2 : DihedralGroup.r (1 : ZMod n) ≠ DihedralGroup.sr (r : ZMod n) := by simp
  have h3 : DihedralGroup.r (-1 : ZMod n) ≠ DihedralGroup.sr (r : ZMod n) := by simp
  have hset : typeOneGenSet n r =
      ({DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr (r : ZMod n)} :
        Set (DihedralGroup n)) := by
    ext g; rw [mem_typeOneGenSet_iff (by omega)]; simp
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_pair h3]
  simp [h1, h2]

/-- For every `n ≥ 1`, `typeOneGenSet n r` generates `DihedralGroup n`. -/
theorem closure_typeOneGenSet_eq_top {n r : ℕ} (hn : 1 ≤ n) :
    Subgroup.closure (typeOneGenSet n r) = ⊤ := by
  have _ : NeZero n := ⟨by omega⟩
  rw [Subgroup.eq_top_iff']
  have ha : DihedralGroup.r (1 : ZMod n) ∈ Subgroup.closure (typeOneGenSet n r) :=
    Subgroup.subset_closure ((mem_typeOneGenSet_iff hn _).mpr (Or.inl rfl))
  have hbar : DihedralGroup.sr (r : ZMod n) ∈ Subgroup.closure (typeOneGenSet n r) :=
    Subgroup.subset_closure ((mem_typeOneGenSet_iff hn _).mpr (Or.inr (Or.inr rfl)))
  have hpow (m : ℤ) : DihedralGroup.r (m : ZMod n) ∈ Subgroup.closure (typeOneGenSet n r) := by
    rw [← DihedralGroup.r_one_zpow]
    exact Subgroup.zpow_mem _ ha m
  have hb : DihedralGroup.sr (0 : ZMod n) ∈ Subgroup.closure (typeOneGenSet n r) := by
    have heq : DihedralGroup.sr (r : ZMod n) * DihedralGroup.r ((-(r : ℤ) : ℤ) : ZMod n) =
        DihedralGroup.sr (0 : ZMod n) := by
      rw [DihedralGroup.sr_mul_r, Int.cast_neg, Int.cast_natCast, add_neg_cancel]
    rw [← heq]
    exact Subgroup.mul_mem _ hbar (hpow (-(r : ℤ)))
  intro g
  rcases g with i | i
  · have hi : ((i.val : ℤ) : ZMod n) = i := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hi]
    exact hpow i.val
  · have hi : ((i.val : ℤ) : ZMod n) = i := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have heq : DihedralGroup.sr (0 : ZMod n) * DihedralGroup.r ((i.val : ℤ) : ZMod n) =
        DihedralGroup.sr i := by
      rw [DihedralGroup.sr_mul_r, zero_add, hi]
    rw [← heq]
    exact Subgroup.mul_mem _ hb (hpow i.val)

/-- For every `1 ≤ n`, the Cayley graph `mulCayley (typeOneGenSet n r)` is connected. -/
theorem connected_cayleyTypeOne {n r : ℕ} (hn : 1 ≤ n) :
    (mulCayley (typeOneGenSet n r)).Connected :=
  (connected_mulCayley_iff_closure_eq_top _).mpr (closure_typeOneGenSet_eq_top hn)

/-- For `3 ≤ n`, `mulCayley (typeOneGenSet n r)` is a cubic ($3$-regular) graph. -/
theorem isRegularOfDegree_three_cayleyTypeOne {n r : ℕ} (hn : 3 ≤ n)
    [NeZero n] [DecidableRel (mulCayley (typeOneGenSet n r)).Adj] :
    (mulCayley (typeOneGenSet n r)).IsRegularOfDegree 3 := by
  classical
  have h1 : (1 : DihedralGroup n) ∉ typeOneGenSet n r := one_notMem_typeOneGenSet (by omega)
  have hinv : (typeOneGenSet n r)⁻¹ = typeOneGenSet n r := typeOneGenSet_inv_eq (by omega)
  have hreg := isRegularOfDegree_mulCayley_ncard h1 hinv
  rw [ncard_typeOneGenSet hn] at hreg
  intro x
  have heq := hreg x
  convert heq

/-- For `k ≤ n`, `typeTwoGenSet n k t` is symmetric under inversion. -/
theorem typeTwoGenSet_inv_eq {n k t : ℕ} (hk : k ≤ n) :
    (typeTwoGenSet n k t)⁻¹ = typeTwoGenSet n k t := by
  ext g
  rw [Set.mem_inv, mem_typeTwoGenSet_iff hk, mem_typeTwoGenSet_iff hk]
  rcases g with i | i
  · simp only [inv_r, DihedralGroup.r.injEq, reduceCtorEq, or_false, neg_inj]
    rw [neg_eq_iff_eq_neg, or_comm]
  · simp [inv_sr]

/-- For `1 ≤ k` and `2 * k < n`, the identity element does not belong to `typeTwoGenSet n k t`. -/
theorem one_notMem_typeTwoGenSet {n k t : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    (1 : DihedralGroup n) ∉ typeTwoGenSet n k t := by
  rw [mem_typeTwoGenSet_iff (by omega), DihedralGroup.one_def]
  simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false]
  have hk0 : (k : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : k < n), ZMod.val_zero] at hv
    omega
  exact not_or.mpr ⟨Ne.symm hk0, by rw [eq_comm, neg_eq_zero]; exact hk0⟩

private lemma zmod_cast_ne_neg_of_two_mul_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    (k : ZMod n) ≠ -(k : ZMod n) := by
  intro h
  have h2k : ((2 * k : ℕ) : ZMod n) = 0 := by
    calc ((2 * k : ℕ) : ZMod n) = (k : ZMod n) + (k : ZMod n) := by push_cast; ring
      _ = (k : ZMod n) - (-(k : ZMod n)) := by rw [sub_neg_eq_add]
      _ = 0 := sub_eq_zero.mpr h
  have hv := congrArg ZMod.val h2k
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hv
  omega

/-- For `1 ≤ k` and `2 * k < n`, `typeTwoGenSet n k t` has cardinality `3`. -/
theorem ncard_typeTwoGenSet {n k t : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    (typeTwoGenSet n k t).ncard = 3 := by
  have h1 : DihedralGroup.r (k : ZMod n) ≠ DihedralGroup.r (-(k : ZMod n)) := fun h ↦
    zmod_cast_ne_neg_of_two_mul_lt hk hkn (DihedralGroup.r.inj h)
  have h2 : DihedralGroup.r (k : ZMod n) ≠ DihedralGroup.sr (t : ZMod n) := by simp
  have h3 : DihedralGroup.r (-(k : ZMod n)) ≠ DihedralGroup.sr (t : ZMod n) := by simp
  have hset : typeTwoGenSet n k t =
      ({DihedralGroup.r (k : ZMod n), DihedralGroup.r (-(k : ZMod n)),
        DihedralGroup.sr (t : ZMod n)} : Set (DihedralGroup n)) := by
    ext g; rw [mem_typeTwoGenSet_iff (by omega)]; simp
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_pair h3]
  simp [h1, h2]

/-- Whenever `1 ≤ k`, `2 * k < n`, and `Nat.Coprime k n`, `typeTwoGenSet n k t` generates
`DihedralGroup n`. -/
theorem closure_typeTwoGenSet_eq_top {n k t : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) : Subgroup.closure (typeTwoGenSet n k t) = ⊤ := by
  have _ : NeZero n := ⟨by omega⟩
  rw [Subgroup.eq_top_iff']
  have hak : DihedralGroup.r (k : ZMod n) ∈ Subgroup.closure (typeTwoGenSet n k t) :=
    Subgroup.subset_closure ((mem_typeTwoGenSet_iff (by omega) _).mpr (Or.inl rfl))
  have hbat : DihedralGroup.sr (t : ZMod n) ∈ Subgroup.closure (typeTwoGenSet n k t) :=
    Subgroup.subset_closure ((mem_typeTwoGenSet_iff (by omega) _).mpr (Or.inr (Or.inr rfl)))
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime k hcop
  have hu : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (k : ZMod n) = 1 := by
    rw [← ZMod.coe_unitOfCoprime k hcop, ← Units.val_mul]
    simp [u]
  have ha : DihedralGroup.r (1 : ZMod n) ∈ Subgroup.closure (typeTwoGenSet n k t) := by
    have hpow : DihedralGroup.r (k : ZMod n) ^ ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val =
        DihedralGroup.r (1 : ZMod n) := by
      rw [← aGen_pow, ← pow_mul, aGen_pow, Nat.cast_mul, ZMod.natCast_zmod_val,
        mul_comm, hu]
    rw [← hpow]
    exact Subgroup.pow_mem _ hak _
  have hpow (m : ℤ) : DihedralGroup.r (m : ZMod n) ∈ Subgroup.closure (typeTwoGenSet n k t) := by
    rw [← DihedralGroup.r_one_zpow]
    exact Subgroup.zpow_mem _ ha m
  have hb : DihedralGroup.sr (0 : ZMod n) ∈ Subgroup.closure (typeTwoGenSet n k t) := by
    have heq : DihedralGroup.sr (t : ZMod n) * DihedralGroup.r ((-(t : ℤ) : ℤ) : ZMod n) =
        DihedralGroup.sr (0 : ZMod n) := by
      rw [DihedralGroup.sr_mul_r, Int.cast_neg, Int.cast_natCast, add_neg_cancel]
    rw [← heq]
    exact Subgroup.mul_mem _ hbat (hpow (-(t : ℤ)))
  intro g
  rcases g with i | i
  · have hi : ((i.val : ℤ) : ZMod n) = i := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hi]
    exact hpow i.val
  · have hi : ((i.val : ℤ) : ZMod n) = i := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have heq : DihedralGroup.sr (0 : ZMod n) * DihedralGroup.r ((i.val : ℤ) : ZMod n) =
        DihedralGroup.sr i := by
      rw [DihedralGroup.sr_mul_r, zero_add, hi]
    rw [← heq]
    exact Subgroup.mul_mem _ hb (hpow i.val)

/-- Whenever `1 ≤ k`, `2 * k < n`, and `Nat.Coprime k n`, `mulCayley (typeTwoGenSet n k t)` is
connected. -/
theorem connected_cayleyTypeTwo {n k t : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hcop : Nat.Coprime k n) : (mulCayley (typeTwoGenSet n k t)).Connected :=
  (connected_mulCayley_iff_closure_eq_top _).mpr (closure_typeTwoGenSet_eq_top hk hkn hcop)

/-- Whenever `1 ≤ k` and `2 * k < n`, `mulCayley (typeTwoGenSet n k t)` is cubic ($3$-regular). -/
theorem isRegularOfDegree_three_cayleyTypeTwo {n k t : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n)
    [NeZero n] [DecidableRel (mulCayley (typeTwoGenSet n k t)).Adj] :
    (mulCayley (typeTwoGenSet n k t)).IsRegularOfDegree 3 := by
  classical
  have h1 : (1 : DihedralGroup n) ∉ typeTwoGenSet n k t := one_notMem_typeTwoGenSet hk hkn
  have hinv : (typeTwoGenSet n k t)⁻¹ = typeTwoGenSet n k t := typeTwoGenSet_inv_eq (by omega)
  have hreg := isRegularOfDegree_mulCayley_ncard h1 hinv
  rw [ncard_typeTwoGenSet hk hkn] at hreg
  intro x
  have heq := hreg x
  convert heq

end GeneratingSets

/-! ### 3. Neighbor Characterizations (Lemmas 2 and 3) -/

section AdjacencyLemmas

private lemma zmod_neg_add_eq_iff {n : ℕ} (x y z : ZMod n) :
    -x + y = z ↔ y = x + z := by
  constructor <;> intro h
  · calc y = x + (-x + y) := by ring
      _ = x + z := by rw [h]
  · rw [h]; ring

private lemma zmod_add_eq_iff {n : ℕ} (x y z : ZMod n) :
    x + y = z ↔ y = z - x := by
  constructor <;> intro h
  · calc y = x + y - x := by ring
      _ = z - x := by rw [h]
  · rw [h]; ring

/-- In `mulCayley (typeOneGenSet n r)` (for `2 ≤ n`), `a^i` is adjacent to `a^{i - 1}`. -/
theorem cayleyTypeOne_adj_r_sub {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.r i) (DihedralGroup.r (i - 1)) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, mem_typeOneGenSet_iff (by omega)]
  exact Or.inr (Or.inl (by congr 1; ring))

/-- In `mulCayley (typeOneGenSet n r)` (for `2 ≤ n`), `a^i` is adjacent to `a^{i + 1}`. -/
theorem cayleyTypeOne_adj_r_add {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.r i) (DihedralGroup.r (i + 1)) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, mem_typeOneGenSet_iff (by omega)]
  exact Or.inl (by congr 1; ring)

/-- In `mulCayley (typeOneGenSet n r)` (for `2 ≤ n`), `a^i` is adjacent to `ba^{r - i}`. -/
theorem cayleyTypeOne_adj_r_sr {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.r i)
      (DihedralGroup.sr ((r : ZMod n) - i)) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, mem_typeOneGenSet_iff (by omega)]
  exact Or.inr (Or.inr (by congr 1; ring))

/-- In `mulCayley (typeOneGenSet n r)` (for `2 ≤ n`), `ba^i` is adjacent to `ba^{i - 1}`. -/
theorem cayleyTypeOne_adj_sr_sub {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.sr i) (DihedralGroup.sr (i - 1)) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, mem_typeOneGenSet_iff (by omega)]
  exact Or.inr (Or.inl (by congr 1; ring))

/-- In `mulCayley (typeOneGenSet n r)` (for `2 ≤ n`), `ba^i` is adjacent to `ba^{i + 1}`. -/
theorem cayleyTypeOne_adj_sr_add {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.sr i) (DihedralGroup.sr (i + 1)) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, mem_typeOneGenSet_iff (by omega)]
  exact Or.inl (by congr 1; ring)

/-- In `mulCayley (typeOneGenSet n r)` (for `2 ≤ n`), `ba^i` is adjacent to `a^{r - i}`. -/
theorem cayleyTypeOne_adj_sr_r {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).Adj (DihedralGroup.sr i)
      (DihedralGroup.r ((r : ZMod n) - i)) := by
  simpa [sub_sub_cancel] using (cayleyTypeOne_adj_r_sr (r := r) hn ((r : ZMod n) - i)).symm

/-- Full neighbor-set characterization at `DihedralGroup.r i` in
`mulCayley (typeOneGenSet n r)` for `2 ≤ n`. -/
theorem neighborSet_cayleyTypeOne_r {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).neighborSet (DihedralGroup.r i) =
      {DihedralGroup.r (i - 1), DihedralGroup.r (i + 1), DihedralGroup.sr ((r : ZMod n) - i)} := by
  ext v
  rw [mem_neighborSet, mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega)), mem_typeOneGenSet_iff (by omega)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases v with j | j
  · rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false]
    rw [zmod_neg_add_eq_iff, zmod_neg_add_eq_iff, ← sub_eq_add_neg, or_comm]
  · rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr]
    simp only [reduceCtorEq, false_or, DihedralGroup.sr.injEq]
    rw [sub_neg_eq_add, add_comm, zmod_add_eq_iff]

/-- Full neighbor-set characterization at `DihedralGroup.sr i` in
`mulCayley (typeOneGenSet n r)` for `2 ≤ n`. -/
theorem neighborSet_cayleyTypeOne_sr {n r : ℕ} (hn : 2 ≤ n) (i : ZMod n) :
    (mulCayley (typeOneGenSet n r)).neighborSet (DihedralGroup.sr i) =
      {DihedralGroup.sr (i - 1), DihedralGroup.sr (i + 1),
        DihedralGroup.r ((r : ZMod n) - i)} := by
  ext v
  rw [mem_neighborSet, mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeOneGenSet hn)
    (typeOneGenSet_inv_eq (by omega)), mem_typeOneGenSet_iff (by omega)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases v with j | j
  · rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r]
    simp only [reduceCtorEq, false_or, DihedralGroup.r.injEq, DihedralGroup.sr.injEq]
    rw [zmod_add_eq_iff]
  · rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]
    simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false, DihedralGroup.sr.injEq]
    rw [sub_eq_neg_add, zmod_neg_add_eq_iff, zmod_neg_add_eq_iff, ← sub_eq_add_neg, or_comm]

/-- In `mulCayley (typeTwoGenSet n k (k * r))`, `a^{ik}` is adjacent to `a^{(i - 1)k}`. -/
theorem cayleyTypeTwo_adj_r_sub {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).Adj
      (DihedralGroup.r (i * (k : ZMod n)))
      (DihedralGroup.r ((i - 1) * (k : ZMod n))) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, mem_typeTwoGenSet_iff (by omega)]
  exact Or.inr (Or.inl (by congr 1; ring))

/-- In `mulCayley (typeTwoGenSet n k (k * r))`, `a^{ik}` is adjacent to `a^{(i + 1)k}`. -/
theorem cayleyTypeTwo_adj_r_add {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).Adj
      (DihedralGroup.r (i * (k : ZMod n)))
      (DihedralGroup.r ((i + 1) * (k : ZMod n))) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, mem_typeTwoGenSet_iff (by omega)]
  exact Or.inl (by congr 1; ring)

/-- In `mulCayley (typeTwoGenSet n k (k * r))`, `a^{ik}` is adjacent to `ba^{(r - i)k}`. -/
theorem cayleyTypeTwo_adj_r_sr {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).Adj
      (DihedralGroup.r (i * (k : ZMod n)))
      (DihedralGroup.sr (((r : ZMod n) - i) * (k : ZMod n))) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, mem_typeTwoGenSet_iff (by omega)]
  exact Or.inr (Or.inr (by congr 1; push_cast; ring))

/-- In `mulCayley (typeTwoGenSet n k (k * r))`, `ba^{ik}` is adjacent to `ba^{(i - 1)k}`. -/
theorem cayleyTypeTwo_adj_sr_sub {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).Adj
      (DihedralGroup.sr (i * (k : ZMod n)))
      (DihedralGroup.sr ((i - 1) * (k : ZMod n))) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, mem_typeTwoGenSet_iff (by omega)]
  exact Or.inr (Or.inl (by congr 1; ring))

/-- In `mulCayley (typeTwoGenSet n k (k * r))`, `ba^{ik}` is adjacent to `ba^{(i + 1)k}`. -/
theorem cayleyTypeTwo_adj_sr_add {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).Adj
      (DihedralGroup.sr (i * (k : ZMod n)))
      (DihedralGroup.sr ((i + 1) * (k : ZMod n))) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, mem_typeTwoGenSet_iff (by omega)]
  exact Or.inl (by congr 1; ring)

/-- In `mulCayley (typeTwoGenSet n k (k * r))`, `ba^{ik}` is adjacent to `a^{(r - i)k}`. -/
theorem cayleyTypeTwo_adj_sr_r {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).Adj
      (DihedralGroup.sr (i * (k : ZMod n)))
      (DihedralGroup.r (((r : ZMod n) - i) * (k : ZMod n))) := by
  rw [mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega))]
  rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, mem_typeTwoGenSet_iff (by omega)]
  exact Or.inr (Or.inr (by congr 1; push_cast; ring))

/-- Full neighbor-set characterization at `DihedralGroup.r (i * k)` in
`mulCayley (typeTwoGenSet n k (k * r))`. -/
theorem neighborSet_cayleyTypeTwo_r {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).neighborSet (DihedralGroup.r (i * (k : ZMod n))) =
      {DihedralGroup.r ((i - 1) * (k : ZMod n)), DihedralGroup.r ((i + 1) * (k : ZMod n)),
        DihedralGroup.sr (((r : ZMod n) - i) * (k : ZMod n))} := by
  ext v
  rw [mem_neighborSet, mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega)), mem_typeTwoGenSet_iff (by omega)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases v with j | j
  · rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false]
    rw [zmod_neg_add_eq_iff, zmod_neg_add_eq_iff, ← sub_eq_add_neg, add_mul, sub_mul, one_mul,
      or_comm]
  · rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr]
    simp only [reduceCtorEq, false_or, DihedralGroup.sr.injEq]
    rw [sub_neg_eq_add, add_comm, zmod_add_eq_iff, sub_mul, Nat.cast_mul,
      mul_comm (k : ZMod n) (r : ZMod n)]

/-- Full neighbor-set characterization at `DihedralGroup.sr (i * k)` in
`mulCayley (typeTwoGenSet n k (k * r))`. -/
theorem neighborSet_cayleyTypeTwo_sr {n k r : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) (i : ZMod n) :
    (mulCayley (typeTwoGenSet n k (k * r))).neighborSet (DihedralGroup.sr (i * (k : ZMod n))) =
      {DihedralGroup.sr ((i - 1) * (k : ZMod n)), DihedralGroup.sr ((i + 1) * (k : ZMod n)),
        DihedralGroup.r (((r : ZMod n) - i) * (k : ZMod n))} := by
  ext v
  rw [mem_neighborSet, mulCayley_adj_iff_mem_of_inv_eq (one_notMem_typeTwoGenSet hk hkn)
    (typeTwoGenSet_inv_eq (by omega)), mem_typeTwoGenSet_iff (by omega)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases v with j | j
  · rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r]
    simp only [reduceCtorEq, false_or, DihedralGroup.r.injEq, DihedralGroup.sr.injEq]
    rw [zmod_add_eq_iff, sub_mul, Nat.cast_mul, mul_comm (k : ZMod n) (r : ZMod n)]
  · rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]
    simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false, DihedralGroup.sr.injEq]
    rw [sub_eq_neg_add, zmod_neg_add_eq_iff, zmod_neg_add_eq_iff, ← sub_eq_add_neg,
      add_mul, sub_mul, one_mul, or_comm]

end AdjacencyLemmas

end Papers.arxiv_2412_18893
