module

/-
Source paper attribution (adapted work):
- Authors: Ivan Kaygorodov, Farukh Mashurov
- Title: Mutations of $\mathfrak{perm}$ algebras
- Preprint: arXiv:2410.10823 (arXiv:2410.10823v1), https://arxiv.org/abs/2410.10823
- Copyright / Dedication: CC0 1.0 Universal (Public Domain Dedication),
  https://creativecommons.org/publicdomain/zero/1.0/
  Legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
- Warranty disclaimer: Provided "as is" without warranties (see CC0 1.0 Section 4).
- Adaptation notice: Adapted into Lean 4 as an AI-generated formalization by Formal Papers.
- Non-endorsement: Neither the authors nor Creative Commons endorse this formalization.
-/

public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2410_10823.FreePerm

/-!
# Linear Basis and Multilinear Dimension of $P_{p,q}(X)$

This module formalizes Section 2.2 of Kaygorodov and Mashurov,
*Mutations of $\mathfrak{perm}$ algebras* (`arXiv:2410.10823v1`): defining $B = X \cup B_1 \cup
B_2 \cup B_3$, proving metabelian commutator rewriting, and establishing **Lemma 4**.

## Main declarations

- `commCore`, `PermBasisIdx`, `permBasisElem`, `mutationBasisElem`, `mutationBasisSpan`
- `commCore_mem_sortedCommCoreSpan`: metabelian Lie commutator rewriting in `FreePermAlgebra`
- `freeSpecialPermMutation_le_span_basis`, `freeSpecialPermMutation_eq_span_basis`: **Lemma 4**

## Source correspondence

- `main.tex` (`arXiv:2410.10823v1`):
  - Section 2 (lines 250–268) — `PermBasisIdx`, `permBasisElem`, `commCore_mem_sortedCommCoreSpan`
  - Section 2.2, Lemma 4 — `freeSpecialPermMutation_eq_span_basis`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10823

open MutationAlg

section BasisSets

variable (R : Type*) (X : Type*) [CommRing R]

/-- Commutator word `x_{j_n} * ... * x_{j_3} * [x_b, x_a]` where `zs = [j_3, ..., j_n]`. -/
noncomputable def commCore (zs : List X) (a b : X) : FreePermAlgebra R (X ⊕ Fin 2) :=
  leftProd (zs.reverse.map (permGenX R) ++
    [permGenX R b * permGenX R a - permGenX R a * permGenX R b])

theorem commCore_def (zs : List X) (a b : X) :
    commCore R X zs a b =
      leftProd (zs.reverse.map (permGenX R) ++
        [permGenX R b * permGenX R a - permGenX R a * permGenX R b]) :=
  rfl

/-- Index type parametrizing the basis $B = X \cup B_1 \cup B_2 \cup B_3$ of $P_{p,q}(X)$. -/
inductive PermBasisIdx [LinearOrder X]
  | b0 (i : X)
  | b1 (i j : X)
  | b2 (j₁ : X) (rest : List X) (hlen : 2 ≤ rest.length) (hsorted : rest.Pairwise (· ≤ ·))
  | b3 (j₁ j₂ : X) (tail : List X) (i : ℕ) (hlen : 1 ≤ tail.length)
      (hi1 : 1 ≤ i) (hi2 : i ≤ tail.length + 1)
      (hlt : j₁ < j₂) (hsorted : (j₁ :: tail).Pairwise (· ≤ ·))

/-- Element of `FreePermAlgebra R (X ⊕ Fin 2)` corresponding to `idx : PermBasisIdx X`. -/
noncomputable def permBasisElem [LinearOrder X] :
    PermBasisIdx X → FreePermAlgebra R (X ⊕ Fin 2)
  | .b0 i => permGenX R i
  | .b1 i j =>
      permGenX R i * (permGenP R X * permGenX R j) -
        permGenX R j * (permGenQ R X * permGenX R i)
  | .b2 j₁ rest _ _ =>
      mulPowLeft (permGenP R X - permGenQ R X) rest.length
        (leftProd ((j₁ :: rest).reverse.map (permGenX R)))
  | .b3 j₁ j₂ tail i _ _ _ _ _ =>
      mulPowLeft (permGenP R X) (tail.length + 1 - i)
        (mulPowLeft (permGenQ R X) i (commCore R X tail j₁ j₂))

theorem permBasisElem_b0 [LinearOrder X] (i : X) :
    permBasisElem R X (.b0 i) = permGenX R i :=
  rfl

theorem permBasisElem_b1 [LinearOrder X] (i j : X) :
    permBasisElem R X (.b1 i j) =
      permGenX R i * (permGenP R X * permGenX R j) -
        permGenX R j * (permGenQ R X * permGenX R i) :=
  rfl

theorem permBasisElem_b2 [LinearOrder X] (j₁ : X) (rest : List X)
    (hlen : 2 ≤ rest.length) (hsorted : rest.Pairwise (· ≤ ·)) :
    permBasisElem R X (.b2 j₁ rest hlen hsorted) =
      mulPowLeft (permGenP R X - permGenQ R X) rest.length
        (leftProd ((j₁ :: rest).reverse.map (permGenX R))) :=
  rfl

theorem permBasisElem_b3 [LinearOrder X] (j₁ j₂ : X) (tail : List X) (i : ℕ)
    (hlen : 1 ≤ tail.length) (hi1 : 1 ≤ i) (hi2 : i ≤ tail.length + 1)
    (hlt : j₁ < j₂) (hsorted : (j₁ :: tail).Pairwise (· ≤ ·)) :
    permBasisElem R X (.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hsorted) =
      mulPowLeft (permGenP R X) (tail.length + 1 - i)
        (mulPowLeft (permGenQ R X) i (commCore R X tail j₁ j₂)) :=
  rfl

/-- The set $B_0 = \{x_i \mid i \in X\}$. -/
noncomputable def permBasisSet0 : Set (FreePermAlgebra R (X ⊕ Fin 2)) :=
  Set.range (permGenX R)

/-- The set $B_1 = \{x_i p x_j - x_j q x_i \mid x_i, x_j \in X\}$. -/
def permBasisSet1 : Set (FreePermAlgebra R (X ⊕ Fin 2)) :=
  { v | ∃ i j : X, v = permGenX R i * (permGenP R X * permGenX R j) -
    permGenX R j * (permGenQ R X * permGenX R i) }

/-- The set $B_2 = \{(p - q)^{n-1} x_{j_n} \cdots x_{j_1} \mid n > 2,\,
j_2 \le \dots \le j_n\}$. -/
def permBasisSet2 [LinearOrder X] : Set (FreePermAlgebra R (X ⊕ Fin 2)) :=
  { v | ∃ (j₁ : X) (rest : List X), 2 ≤ rest.length ∧ rest.Pairwise (· ≤ ·) ∧
    v = mulPowLeft (permGenP R X - permGenQ R X) rest.length
      (leftProd ((j₁ :: rest).reverse.map (permGenX R))) }

/-- The set $B_3 = \{p^{n-1-i} q^i x_{j_n} \cdots x_{j_3} [x_{j_2}, x_{j_1}] \mid n > 2,\,
1 \le i \le n - 1,\, j_2 > j_1 \le j_3 \le \dots \le j_n\}$. -/
def permBasisSet3 [LinearOrder X] : Set (FreePermAlgebra R (X ⊕ Fin 2)) :=
  { v | ∃ (j₁ j₂ : X) (tail : List X) (i : ℕ), 1 ≤ tail.length ∧ 1 ≤ i ∧
    i ≤ tail.length + 1 ∧ j₁ < j₂ ∧ (j₁ :: tail).Pairwise (· ≤ ·) ∧
    v = mulPowLeft (permGenP R X) (tail.length + 1 - i)
      (mulPowLeft (permGenQ R X) i (commCore R X tail j₁ j₂)) }

/-- The spanning set $B = X \cup B_1 \cup B_2 \cup B_3$. -/
noncomputable def permBasisSet [LinearOrder X] : Set (FreePermAlgebra R (X ⊕ Fin 2)) :=
  permBasisSet0 R X ∪ permBasisSet1 R X ∪ permBasisSet2 R X ∪ permBasisSet3 R X

theorem permBasisSet_eq_range [LinearOrder X] :
    permBasisSet R X = Set.range (permBasisElem R X) := by
  ext v
  simp only [permBasisSet, permBasisSet0, permBasisSet1, permBasisSet2, permBasisSet3,
    Set.mem_union, Set.mem_range]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨j₁, rest, hlen, hs, rfl⟩) |
      ⟨j₁, j₂, tail, i, hlen, hi1, hi2, hlt, hs, rfl⟩)
    · exact ⟨.b0 i, rfl⟩
    · exact ⟨.b1 i j, rfl⟩
    · exact ⟨.b2 j₁ rest hlen hs, rfl⟩
    · exact ⟨.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs, rfl⟩
  · rintro ⟨idx, rfl⟩
    cases idx with
    | b0 i => exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    | b1 i j => exact Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩))
    | b2 j₁ rest hlen hs => exact Or.inl (Or.inr ⟨j₁, rest, hlen, hs, rfl⟩)
    | b3 j₁ j₂ tail i hlen hi1 hi2 hlt hs =>
      exact Or.inr ⟨j₁, j₂, tail, i, hlen, hi1, hi2, hlt, hs, rfl⟩

/-- Every basis element of $B$ lies in the free special $(p,q)$-mutation algebra $P_{p,q}(X)$. -/
theorem toMutation_permBasisElem_mem [LinearOrder X] (idx : PermBasisIdx X) :
    toMutation (permGenP R X) (permGenQ R X) (permBasisElem R X idx) ∈
      freeSpecialPermMutation R X := by
  set p := permGenP R X
  set q := permGenQ R X
  set S := freeSpecialPermMutation R X
  cases idx with
  | b0 i => exact mem_freeSpecialPermMutation_of_gen i
  | b1 i j =>
    have heq : permGenX R i * (p * permGenX R j) - permGenX R j * (q * permGenX R i) =
        ofMutation p q (toMutation p q (permGenX R i) * toMutation p q (permGenX R j)) := by
      simp only [ofMutation_mul, ofMutation_toMutation, mul_assoc]
    rw [permBasisElem, heq, toMutation_ofMutation]
    exact S.mul_mem (mem_freeSpecialPermMutation_of_gen i)
      (mem_freeSpecialPermMutation_of_gen j)
  | b2 j₁ rest hlen _ =>
    dsimp only [permBasisElem]
    have hlen' : 2 < ((j₁ :: rest).map (permGenX R)).length := by simp; omega
    have hsub : ((j₁ :: rest).map (permGenX R)).length - 2 = rest.length - 1 := by simp
    have hpow : mulPowLeft (p - q) rest.length
        (leftProd ((j₁ :: rest).reverse.map (permGenX R))) =
        rightMulPow (p - q) (((j₁ :: rest).map (permGenX R)).length - 2) *
          leftProd ((j₁ :: rest).map (permGenX R)).reverse := by
      have hrest : rest.length = (rest.length - 1) + 1 := by omega
      rw [hsub, List.map_reverse, hrest, mulPowLeft_eq_rightMulPow_mul, Nat.add_sub_cancel]
    rw [hpow]
    exact mem_freeSpecialPermMutation_sub_pow_mul_list hlen' (by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨k, _, rfl⟩
      exact mem_freeSpecialPermMutation_of_gen k)
  | b3 j₁ j₂ tail i hlen hi1 hi2 _ _ =>
    dsimp only [permBasisElem, commCore]
    simpa using mem_freeSpecialPermMutation_pq_pow_mul_commutator (zs := tail.map (permGenX R))
      (by simpa using hlen) hi1 (by simpa using hi2)
      (mem_freeSpecialPermMutation_of_gen j₁)
      (mem_freeSpecialPermMutation_of_gen j₂)
      (fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨(k : X), _, rfl⟩
        exact mem_freeSpecialPermMutation_of_gen (R := R) k)

/-- Bundled basis element in `freeSpecialPermMutation R X`. -/
noncomputable def mutationBasisElem [LinearOrder X] (idx : PermBasisIdx X) :
    freeSpecialPermMutation R X :=
  ⟨toMutation (permGenP R X) (permGenQ R X) (permBasisElem R X idx),
    toMutation_permBasisElem_mem R X idx⟩

end BasisSets

section MetabelianCommutator

variable (R : Type*) (X : Type*) [CommRing R]

theorem commCore_self (zs : List X) (a : X) : commCore R X zs a a = 0 := by
  simp only [commCore, sub_self]
  cases zs with
  | nil => simp
  | cons z zs' =>
    rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton, mul_zero]

theorem commCore_antisymm (zs : List X) (a b : X) :
    commCore R X zs a b = -commCore R X zs b a := by
  simp only [commCore]
  have hneg : permGenX R b * permGenX R a - permGenX R a * permGenX R b =
      -(permGenX R a * permGenX R b - permGenX R b * permGenX R a) := by abel
  rw [hneg]
  cases zs with
  | nil => simp
  | cons z zs' =>
    rw [leftProd_append_of_ne_nil (by simp) (by simp),
      leftProd_append_of_ne_nil (by simp) (by simp),
      leftProd_singleton, leftProd_singleton, mul_neg]

theorem commCore_cons (z : X) (zs : List X) (a b : X) :
    commCore R X (z :: zs) a b = permGenX R z * commCore R X zs a b := by
  cases zs with
  | nil => simp [commCore, leftProd_pair]
  | cons z' zs' =>
    have hne : ((z' :: zs').reverse.map (permGenX R)) ≠ [] := by simp
    have h1 : (z :: z' :: zs').reverse.map (permGenX R) ++
        [permGenX R b * permGenX R a - permGenX R a * permGenX R b] =
        ((z' :: zs').reverse.map (permGenX R)) ++
          [permGenX R z, permGenX R b * permGenX R a - permGenX R a * permGenX R b] := by
      simp [List.append_assoc]
    simp only [commCore, h1]
    rw [leftProd_append_of_ne_nil hne (by simp),
      leftProd_append_of_ne_nil hne (by simp),
      leftProd_pair, leftProd_singleton, IsPermRing.mul_left_comm_right]

theorem commCore_perm {zs₁ zs₂ : List X} (hp : zs₁.Perm zs₂) (a b : X) :
    commCore R X zs₁ a b = commCore R X zs₂ a b := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [commCore_cons, commCore_cons, ih]
  | swap x y zs =>
    rw [commCore_cons, commCore_cons, commCore_cons, commCore_cons,
      IsPermRing.mul_left_comm_right]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Metabelian Lie identity `z * [x_b, x_a] = x_a * [x_b, z] - x_b * [x_a, z]` in a
$\mathfrak{perm}$ algebra. -/
theorem commCore_cons_jacobi (z : X) (zs : List X) (a b : X) :
    commCore R X (z :: zs) a b =
      commCore R X (a :: zs) z b - commCore R X (b :: zs) z a := by
  rw [commCore_cons, commCore_cons, commCore_cons]
  have h0 : ∀ (u v w : FreePermAlgebra R (X ⊕ Fin 2)),
      u * (v * w - w * v) = w * (v * u - u * v) - v * (w * u - u * w) := by
    intro u v w
    simp only [mul_sub]
    rw [IsPermRing.mul_left_comm_right u w v, IsPermRing.mul_left_comm_right v u w,
      IsPermRing.mul_left_comm_right w v u]
    abel
  cases zs with
  | nil =>
    simp only [commCore, List.reverse_nil, List.map_nil, List.nil_append, leftProd_singleton]
    exact h0 _ _ _
  | cons z' zs' =>
    have hcomm : ∀ x y : X, commCore R X (z' :: zs') x y =
        leftProd ((z' :: zs').reverse.map (permGenX R)) *
          (permGenX R y * permGenX R x - permGenX R x * permGenX R y) := by
      intro x y
      simp only [commCore]
      rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton]
    rw [hcomm a b, hcomm z b, hcomm z a,
      IsPermRing.mul_left_comm_right (permGenX R z) (leftProd _) _,
      IsPermRing.mul_left_comm_right (permGenX R a) (leftProd _) _,
      IsPermRing.mul_left_comm_right (permGenX R b) (leftProd _) _,
      ← mul_sub, h0]

private theorem exists_sorted_perm {α : Type*} [LinearOrder α] (l : List α) :
    ∃ l' : List α, l'.Perm l ∧ l'.Pairwise (· ≤ ·) := by
  classical
  refine ⟨l.mergeSort (fun u v ↦ decide (u ≤ v)), List.mergeSort_perm l _, ?_⟩
  exact List.pairwise_mergeSort' (· ≤ ·) l

/-- Span of normalized commutator basis cores `x_{j_n}...x_{j_3}[x_{j_2}, x_{j_1}]`
with `j_2 > j_1 ≤ j_3 ≤ ... ≤ j_n` and `zs.length = n - 2`. -/
noncomputable def sortedCommCoreSpan [LinearOrder X] (k : ℕ) :
    Submodule R (FreePermAlgebra R (X ⊕ Fin 2)) :=
  Submodule.span R { v | ∃ (j₁ j₂ : X) (tail : List X),
    tail.length = k ∧ j₁ < j₂ ∧ (j₁ :: tail).Pairwise (· ≤ ·) ∧ v = commCore R X tail j₁ j₂ }

/-- Every commutator word `x_{i_n}...x_{i_3}[x_b, x_a]` lies in the span of normalized
commutator basis cores of the same length. -/
theorem commCore_mem_sortedCommCoreSpan [LinearOrder X] (zs : List X) (a b : X) :
    commCore R X zs a b ∈ sortedCommCoreSpan R X zs.length := by
  have hstep : ∀ {x y : X} {ws : List X}, x < y →
      commCore R X ws x y ∈ sortedCommCoreSpan R X ws.length := by
    intro x y ws hxy
    obtain ⟨m, hm_perm, hm_sort⟩ := exists_sorted_perm (x :: ws)
    cases hm : m with
    | nil =>
      have hlen := hm_perm.length_eq
      simp [hm] at hlen
    | cons j₁ tail =>
      rw [hm] at hm_perm hm_sort
      have hlen_tail : tail.length = ws.length := by
        simpa using hm_perm.length_eq
      by_cases hjx : j₁ = x
      · subst hjx
        have htail_perm : tail.Perm ws := hm_perm.cons_inv
        rw [← commCore_perm R X htail_perm j₁ y]
        exact Submodule.subset_span ⟨j₁, y, tail, hlen_tail, hxy, hm_sort, rfl⟩
      · have hj_mem : j₁ ∈ x :: ws := hm_perm.subset (List.mem_cons_self ..)
        simp only [List.mem_cons, hjx, false_or] at hj_mem
        let zs' := ws.erase j₁
        have hzs_perm : ws.Perm (j₁ :: zs') := List.perm_cons_erase hj_mem
        have htail_perm : tail.Perm (x :: zs') := by
          have hp1 : (j₁ :: tail).Perm (j₁ :: x :: zs') :=
            hm_perm.trans ((hzs_perm.cons x).trans (List.Perm.swap x j₁ zs').symm)
          exact hp1.cons_inv
        have hj_le_x : j₁ ≤ x := (List.pairwise_cons.mp hm_sort).1 x
          (htail_perm.symm.subset (List.mem_cons_self ..))
        have hj_lt_x : j₁ < x := lt_of_le_of_ne hj_le_x hjx
        have hj_lt_y : j₁ < y := lt_trans hj_lt_x hxy
        rw [commCore_perm R X hzs_perm x y, commCore_cons_jacobi]
        apply Submodule.sub_mem
        · rw [← commCore_perm R X htail_perm j₁ y]
          exact Submodule.subset_span ⟨j₁, y, tail, hlen_tail, hj_lt_y, hm_sort, rfl⟩
        · obtain ⟨tail', ht'_perm, ht'_sort⟩ := exists_sorted_perm (y :: zs')
          have hlen_t' : tail'.length = ws.length := by
            have h1 := ht'_perm.length_eq
            have h2 := hzs_perm.length_eq
            simp at h1 h2
            omega
          have hj_le_t' : ∀ u ∈ tail', j₁ ≤ u := by
            intro u hu
            have hu' : u ∈ y :: zs' := ht'_perm.subset hu
            simp only [List.mem_cons] at hu'
            rcases hu' with rfl | hu'
            · exact le_of_lt hj_lt_y
            · exact (List.pairwise_cons.mp hm_sort).1 u
                (htail_perm.symm.subset (List.mem_cons_of_mem x hu'))
          have hsort' : (j₁ :: tail').Pairwise (· ≤ ·) :=
            List.pairwise_cons.mpr ⟨hj_le_t', ht'_sort⟩
          rw [← commCore_perm R X ht'_perm j₁ x]
          exact Submodule.subset_span ⟨j₁, x, tail', hlen_t', hj_lt_x, hsort', rfl⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hstep hab
  · rw [commCore_self]
    exact Submodule.zero_mem _
  · rw [commCore_antisymm]
    exact Submodule.neg_mem _ (hstep hba)

end MetabelianCommutator

section Spanning

variable (R : Type*) (X : Type*) [CommRing R] [LinearOrder X]

/-- The $R$-submodule of `MutationAlg (permGenP R X) (permGenQ R X)` spanned by the basis $B$. -/
noncomputable def mutationBasisSpan :
    Submodule R (MutationAlg (permGenP R X) (permGenQ R X)) :=
  Submodule.span R (Set.range (fun idx : PermBasisIdx X ↦
    toMutation (permGenP R X) (permGenQ R X) (permBasisElem R X idx)))

theorem mem_mutationBasisSpan_b0 (i : X) :
    toMutation (permGenP R X) (permGenQ R X) (permGenX R i) ∈ mutationBasisSpan R X :=
  Submodule.subset_span ⟨.b0 i, rfl⟩

theorem mem_mutationBasisSpan_b1 (i j : X) :
    toMutation (permGenP R X) (permGenQ R X)
      (permGenX R i * (permGenP R X * permGenX R j) -
        permGenX R j * (permGenQ R X * permGenX R i)) ∈ mutationBasisSpan R X :=
  Submodule.subset_span ⟨.b1 i j, rfl⟩

omit [LinearOrder X] in
theorem leftProd_map_perm {zs₁ zs₂ : List X} (hp : zs₁.Perm zs₂)
    (c : FreePermAlgebra R (X ⊕ Fin 2)) :
    leftProd (zs₁.map (permGenX R) ++ [c]) = leftProd (zs₂.map (permGenX R) ++ [c]) := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.cons_append]
    rw [leftProd_cons_of_ne_nil _ (by simp), leftProd_cons_of_ne_nil _ (by simp), ih]
  | swap x y zs =>
    simp only [List.map_cons, List.cons_append]
    rw [leftProd_cons_of_ne_nil _ (by simp), leftProd_cons_of_ne_nil _ (by simp),
      leftProd_cons_of_ne_nil _ (by simp), leftProd_cons_of_ne_nil _ (by simp),
      IsPermRing.mul_left_comm_right]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem mem_mutationBasisSpan_b2 (j₁ : X) (rest : List X) (hlen : 2 ≤ rest.length) :
    toMutation (permGenP R X) (permGenQ R X)
      (mulPowLeft (permGenP R X - permGenQ R X) rest.length
        (leftProd ((j₁ :: rest).reverse.map (permGenX R)))) ∈ mutationBasisSpan R X := by
  obtain ⟨rest', hp, hs⟩ := exists_sorted_perm rest
  have hlen' : 2 ≤ rest'.length := by rw [hp.length_eq]; exact hlen
  have hp_rev : rest.reverse.Perm rest'.reverse := by
    have hrev : ∀ {l₁ l₂ : List X}, l₁.Perm l₂ → l₁.reverse.Perm l₂.reverse := by
      intro l₁ l₂ h
      induction h with
      | nil => rfl
      | cons x _ ih =>
        simp only [List.reverse_cons]
        exact ih.append_right [x]
      | swap x y l =>
        simp only [List.reverse_cons, List.append_assoc]
        exact List.Perm.append_left _ (List.Perm.swap y x [])
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact hrev hp.symm
  have heq : leftProd ((j₁ :: rest).reverse.map (permGenX R)) =
      leftProd ((j₁ :: rest').reverse.map (permGenX R)) := by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact leftProd_map_perm R X hp_rev _
  rw [heq, ← hp.length_eq]
  exact Submodule.subset_span ⟨.b2 j₁ rest' hlen' hs, rfl⟩

theorem mem_mutationBasisSpan_b3 (a b : X) (zs : List X) (i : ℕ)
    (hlen : 1 ≤ zs.length) (hi1 : 1 ≤ i) (hi2 : i ≤ zs.length + 1) :
    toMutation (permGenP R X) (permGenQ R X)
      (mulPowLeft (permGenP R X) (zs.length + 1 - i)
        (mulPowLeft (permGenQ R X) i (commCore R X zs a b))) ∈ mutationBasisSpan R X := by
  have hmem := commCore_mem_sortedCommCoreSpan R X zs a b
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨j₁, j₂, tail, hlen_t, hlt, hsort, rfl⟩
    rw [← hlen_t] at hlen hi2 ⊢
    exact Submodule.subset_span ⟨.b3 j₁ j₂ tail i hlen hi1 hi2 hlt hsort, rfl⟩
  · have hz1 : mulPowLeft (permGenQ R X) i (0 : FreePermAlgebra R (X ⊕ Fin 2)) = 0 := by
      clear hlen hi1 hi2 hmem
      induction i with
      | zero => rfl
      | succ k ih => rw [mulPowLeft_succ, ih, mul_zero]
    have hz2 : mulPowLeft (permGenP R X) (zs.length + 1 - i)
        (0 : FreePermAlgebra R (X ⊕ Fin 2)) = 0 := by
      generalize zs.length + 1 - i = m
      induction m with
      | zero => rfl
      | succ k ih => rw [mulPowLeft_succ, ih, mul_zero]
    rw [hz1, hz2, toMutation_zero]
    exact Submodule.zero_mem _
  · intro u v _ _ ihu ihv
    rw [mulPowLeft_add_ring, mulPowLeft_add_ring, toMutation_add]
    exact Submodule.add_mem _ ihu ihv
  · intro r u _ ihu
    have hsmul1 : mulPowLeft (permGenQ R X) i (r • u) = r • mulPowLeft (permGenQ R X) i u := by
      clear hlen hi1 hi2 hmem ihu
      induction i with
      | zero => rfl
      | succ k ih => rw [mulPowLeft_succ, mulPowLeft_succ, ih, mul_smul_comm]
    have hsmul2 : ∀ m : ℕ, mulPowLeft (permGenP R X) m (r • mulPowLeft (permGenQ R X) i u) =
        r • mulPowLeft (permGenP R X) m (mulPowLeft (permGenQ R X) i u) := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => rw [mulPowLeft_succ, mulPowLeft_succ, ih, mul_smul_comm]
    rw [hsmul1, hsmul2, toMutation_smul]
    exact Submodule.smul_mem _ r ihu

theorem sub_pow_pq_commCore_mem_span (a b : X) (zs : List X) (r k i : ℕ)
    (hlen : 1 ≤ zs.length) (hi1 : 1 ≤ i) (hi2 : i ≤ k + 1)
    (hdeg : zs.length = k + r) :
    toMutation (permGenP R X) (permGenQ R X)
      (mulPowLeft (permGenP R X - permGenQ R X) r
        (mulPowLeft (permGenP R X) (k + 1 - i)
          (mulPowLeft (permGenQ R X) i (commCore R X zs a b)))) ∈ mutationBasisSpan R X := by
  induction r generalizing k i with
  | zero =>
    simp only [Nat.add_zero] at hdeg
    subst hdeg
    exact mem_mutationBasisSpan_b3 R X a b zs i hlen hi1 hi2
  | succ r ih =>
    set p := permGenP R X
    set q := permGenQ R X
    set c := commCore R X zs a b
    have hsplit : mulPowLeft (p - q) (r + 1)
        (mulPowLeft p (k + 1 - i) (mulPowLeft q i c)) =
        mulPowLeft (p - q) r
          (mulPowLeft p ((k + 1) + 1 - i) (mulPowLeft q i c)) -
        mulPowLeft (p - q) r
          (mulPowLeft p ((k + 1) + 1 - (i + 1)) (mulPowLeft q (i + 1) c)) := by
      rw [mulPowLeft_succ, sub_mul,
        mul_mulPowLeft_comm p (p - q) r _,
        mul_mulPowLeft_comm q (p - q) r _]
      congr 1
      · have he1 : (k + 1) + 1 - i = (k + 1 - i) + 1 := by omega
        rw [he1, mulPowLeft_succ]
      · have he2 : (k + 1) + 1 - (i + 1) = k + 1 - i := by omega
        rw [he2, mulPowLeft_comm p q (k + 1 - i) i, ← mulPowLeft_succ (a := q),
          ← mulPowLeft_comm p q (k + 1 - i) (i + 1)]
    rw [hsplit, toMutation_sub]
    apply Submodule.sub_mem
    · exact ih (k + 1) i hi1 (by omega) (by omega)
    · exact ih (k + 1) (i + 1) (by omega) (by omega) (by omega)

omit [LinearOrder X] in
theorem mul_commCore (s : FreePermAlgebra R (X ⊕ Fin 2)) (zs : List X) (a b : X) :
    s * commCore R X zs a b =
      leftProd (zs.reverse.map (permGenX R) ++
        [s * (permGenX R b * permGenX R a - permGenX R a * permGenX R b)]) := by
  cases zs with
  | nil => simp [commCore]
  | cons z zs' =>
    simp only [commCore]
    rw [leftProd_append_of_ne_nil (by simp) (by simp),
      leftProd_append_of_ne_nil (by simp) (by simp),
      leftProd_singleton, leftProd_singleton, IsPermRing.mul_left_comm_right]

theorem leftProd_append_right_mul {P : Type*} [NonUnitalRing P] [IsPermRing P] :
    ∀ (ws : List P) (c d : P),
      leftProd (ws ++ [c * d]) = leftProd (ws ++ [c]) * d
  | [], _, _ => by simp
  | [w], c, d => by simp [leftProd_pair, mul_assoc]
  | w₁ :: w₂ :: ws, c, d => by
    have h1 : (w₁ :: w₂ :: ws) ++ [c * d] = w₁ :: ((w₂ :: ws) ++ [c * d]) := rfl
    have h2 : (w₁ :: w₂ :: ws) ++ [c] = w₁ :: ((w₂ :: ws) ++ [c]) := rfl
    rw [h1, h2, leftProd_cons_of_ne_nil _ (by simp), leftProd_cons_of_ne_nil _ (by simp),
      leftProd_append_right_mul (w₂ :: ws) c d, mul_assoc]

theorem leftProd_concat_right {P : Type*} [NonUnitalRing P]
    (ws : List P) (c : P) (hne : ws ≠ []) :
    leftProd (ws ++ [c]) = leftProd ws * c := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w ws' =>
    rw [leftProd_append_of_ne_nil (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
      leftProd_singleton]

theorem mulPowLeft_mul_comm {P : Type*} [NonUnitalRing P]
    (a : P) (k : ℕ) (b c : P) :
    mulPowLeft a k b * c = mulPowLeft a k (b * c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulPowLeft_succ, mulPowLeft_succ, mul_assoc, ih]

omit [LinearOrder X] in
theorem leftProd_commCore_append (ws zs : List X) (a b : X) (hne : ws ≠ []) :
    leftProd (ws.reverse.map (permGenX R)) * commCore R X zs a b =
      commCore R X (zs ++ ws) a b := by
  simp only [commCore, List.reverse_append, List.map_append, List.append_assoc]
  exact (leftProd_append_of_ne_nil (by simp [hne]) (by simp)).symm

theorem permBasisElem_mul_mem_span (idx₁ idx₂ : PermBasisIdx X) :
    toMutation (permGenP R X) (permGenQ R X) (permBasisElem R X idx₁) *
      toMutation (permGenP R X) (permGenQ R X) (permBasisElem R X idx₂) ∈
      mutationBasisSpan R X := by
  set p := permGenP R X
  set q := permGenQ R X
  rw [← toMutation_ofMutation (toMutation p q (permBasisElem R X idx₁) *
    toMutation p q (permBasisElem R X idx₂))]
  have h1 : ∀ (a : X) (idx : PermBasisIdx X),
      toMutation p q (ofMutation p q (toMutation p q (permGenX R a) *
        toMutation p q (permBasisElem R X idx))) ∈ mutationBasisSpan R X := by
    intro a idx
    cases idx with
    | b0 b =>
      dsimp only [permBasisElem]
      simp only [ofMutation_mul, ofMutation_toMutation, mul_assoc]
      exact mem_mutationBasisSpan_b1 R X a b
    | b1 b c =>
      have heq : ofMutation p q (toMutation p q (permGenX R a) *
          toMutation p q (permBasisElem R X (.b1 b c))) =
          mulPowLeft (p - q) 2 (leftProd ((c :: [b, a]).reverse.map (permGenX R))) +
          mulPowLeft p 1 (mulPowLeft q 1 (commCore R X [a] c b)) +
          mulPowLeft p 1 (mulPowLeft q 1 (commCore R X [b] c a)) -
          mulPowLeft p 0 (mulPowLeft q 2 (commCore R X [b] c a)) := by
        dsimp only [permBasisElem]
        have hb1 : permGenX R b * (p * permGenX R c) -
            permGenX R c * (q * permGenX R b) =
            ofMutation p q (toMutation p q (permGenX R b) *
              toMutation p q (permGenX R c)) := by
          simp only [ofMutation_mul, ofMutation_toMutation, mul_assoc]
        rw [hb1, toMutation_ofMutation, mutation_right_nested_deg3]
        simp only [mulPowLeft_succ, mulPowLeft_zero, commCore, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil,
          leftProd_pair, leftProd_triple, mul_assoc]
      rw [heq, toMutation_sub, toMutation_add, toMutation_add]
      exact Submodule.sub_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ (mem_mutationBasisSpan_b2 R X c [b, a] (by simp))
            (mem_mutationBasisSpan_b3 R X c b [a] 1 (by simp) (by omega) (by simp)))
          (mem_mutationBasisSpan_b3 R X c a [b] 1 (by simp) (by omega) (by simp)))
        (mem_mutationBasisSpan_b3 R X c a [b] 2 (by simp) (by omega) (by simp))
    | b2 j₁ rest hlen _ =>
      cases rest with
      | nil => simp at hlen
      | cons j₂ rest' =>
        have hlen' : 1 ≤ rest'.length := by simp at hlen; omega
        dsimp only [permBasisElem]
        have hrev : leftProd ((j₁ :: j₂ :: rest').reverse.map (permGenX R)) =
            leftProd ((j₂ :: rest').reverse.map (permGenX R)) * permGenX R j₁ := by
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
          exact leftProd_concat_right
            (List.map (permGenX R) rest'.reverse ++ [permGenX R j₂])
            (permGenX R j₁) (by simp)
        rw [hrev, mulPowLeft_mul_left_assoc,
          mutation_mul_right p q (permGenX R a)
            (mulPowLeft (p - q) (j₂ :: rest').length
              (leftProd ((j₂ :: rest').reverse.map (permGenX R)))) (permGenX R j₁),
          mutation_eq_sub_mul_add_commutator, mul_add,
          ← mulPowLeft_mul_left_assoc, ← mulPowLeft_mul_left_assoc,
          IsPermRing.mul_left_comm_right (leftProd _) (p - q) _,
          ← mul_mulPowLeft_comm (p - q) (p - q) (j₂ :: rest').length _, ← mulPowLeft_succ,
          IsPermRing.mul_left_comm_right (leftProd _) q _,
          ← mul_mulPowLeft_comm q (p - q) (j₂ :: rest').length _]
        have h_b2_term : mulPowLeft (p - q) ((j₂ :: rest').length + 1)
            (leftProd ((j₂ :: rest').reverse.map (permGenX R)) *
              (permGenX R a * permGenX R j₁)) =
            mulPowLeft (p - q) (j₂ :: rest' ++ [a]).length
              (leftProd ((j₁ :: (j₂ :: rest' ++ [a])).reverse.map (permGenX R))) := by
          have hrev2 : (j₁ :: (j₂ :: rest' ++ [a])).reverse.map (permGenX R) =
              permGenX R a :: (List.map (permGenX R) (j₂ :: rest').reverse ++ [permGenX R j₁]) := by
            simp [List.reverse_append, List.append_assoc]
          have hlen2 : (j₂ :: rest' ++ [a]).length = (j₂ :: rest').length + 1 := by simp
          rw [hlen2, hrev2, leftProd_cons_of_ne_nil (permGenX R a) (by simp),
            leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton,
            IsPermRing.mul_left_comm_right (permGenX R a) (leftProd _) _]
        have h_b3_term : q * mulPowLeft (p - q) (j₂ :: rest').length
            (leftProd ((j₂ :: rest').reverse.map (permGenX R)) *
              (permGenX R a * permGenX R j₁ - permGenX R j₁ * permGenX R a)) =
            mulPowLeft (p - q) (j₂ :: rest').length
              (mulPowLeft p (0 + 1 - 1)
                (mulPowLeft q 1 (commCore R X (j₂ :: rest') j₁ a))) := by
          rw [mul_mulPowLeft_comm q (p - q) (j₂ :: rest').length _]
          simp only [Nat.add_sub_cancel, mulPowLeft_zero, mulPowLeft_one, commCore]
          rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton]
        rw [h_b2_term, h_b3_term, toMutation_add]
        apply Submodule.add_mem
        · exact mem_mutationBasisSpan_b2 R X j₁ (j₂ :: rest' ++ [a]) (by simp)
        · exact sub_pow_pq_commCore_mem_span R X j₁ a (j₂ :: rest') (j₂ :: rest').length 0 1
            (by simp) (by omega) (by simp) (by simp)
    | b3 j₁ j₂ tail i hlen hi1 hi2 _ _ =>
      dsimp only [permBasisElem]
      have heq : ofMutation p q (toMutation p q (permGenX R a) *
          toMutation p q (mulPowLeft p (tail.length + 1 - i)
            (mulPowLeft q i (commCore R X tail j₁ j₂)))) =
          mulPowLeft p ((tail ++ [a]).length + 1 - i)
            (mulPowLeft q i (commCore R X (tail ++ [a]) j₁ j₂)) := by
        have hkill : mulPowLeft p (tail.length + 1 - i)
            (mulPowLeft q i (commCore R X tail j₁ j₂)) * (q * permGenX R a) = 0 := by
          rw [mulPowLeft_mul_comm, mulPowLeft_mul_comm]
          have h0 : commCore R X tail j₁ j₂ * (q * permGenX R a) = 0 := by
            simp only [commCore]
            rw [leftProd_append_of_ne_nil (by cases tail <;> simp at hlen ⊢) (by simp),
              leftProd_singleton, mul_assoc, IsPermRing.commutator_mul_eq_zero, mul_zero]
          rw [h0]
          have hn : ∀ (x : FreePermAlgebra R (X ⊕ Fin 2)) (k : ℕ), mulPowLeft x k 0 = 0 :=
            fun x k ↦ by
              induction k with | zero => rfl | succ n ih => rw [mulPowLeft_succ, ih, mul_zero]
          rw [hn, hn]
        rw [ofMutation_mul, ofMutation_toMutation, ofMutation_toMutation,
          mul_assoc _ q _, hkill, sub_zero,
          mul_assoc (permGenX R a) p _,
          IsPermRing.mul_left_comm_right (permGenX R a) p _,
          mul_mulPowLeft_comm (permGenX R a) p (tail.length + 1 - i) _,
          mul_mulPowLeft_comm (permGenX R a) q i _,
          ← mulPowLeft_succ]
        simp only [commCore, List.reverse_append, List.reverse_singleton,
          List.map_cons, List.cons_append, List.nil_append,
          List.length_append, List.length_singleton]
        rw [leftProd_cons_of_ne_nil (permGenX R a) (by simp)]
        have he : tail.length + 1 + 1 - i = (tail.length + 1 - i) + 1 := by omega
        rw [he]
      rw [heq]
      exact mem_mutationBasisSpan_b3 R X j₁ j₂ (tail ++ [a]) i (by simp) hi1 (by simp; omega)
  cases idx₁ with
  | b0 a => exact h1 a idx₂
  | b1 a b =>
    have hb1 : permBasisElem R X (.b1 a b) =
        ofMutation p q (toMutation p q (permGenX R a) *
          toMutation p q (permGenX R b)) := by
      simp only [permBasisElem, ofMutation_mul, ofMutation_toMutation, mul_assoc]; rfl
    have hb1' : permGenX R a * (p * permGenX R b) - permGenX R b * (q * permGenX R a) =
        ofMutation p q (toMutation p q (permGenX R a) *
          toMutation p q (permGenX R b)) := by
      simp only [ofMutation_mul, ofMutation_toMutation, mul_assoc]
    cases idx₂ with
    | b0 c =>
      dsimp only [permBasisElem]
      have heq : ofMutation p q (toMutation p q (permGenX R a * (p * permGenX R b) -
          permGenX R b * (q * permGenX R a)) *
          toMutation p q (permGenX R c)) =
          mulPowLeft (p - q) 2 (leftProd ((c :: [b, a]).reverse.map (permGenX R))) +
          mulPowLeft p 1 (mulPowLeft q 1 (commCore R X [a] c b)) -
          mulPowLeft p 0 (mulPowLeft q 2 (commCore R X [b] c a)) := by
        rw [hb1', toMutation_ofMutation, mutation_left_nested_deg3]
        simp only [mulPowLeft_succ, mulPowLeft_zero, commCore, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil,
          leftProd_pair, leftProd_triple, mul_assoc]
      rw [heq, toMutation_sub, toMutation_add]
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (mem_mutationBasisSpan_b2 R X c [b, a] (by simp))
          (mem_mutationBasisSpan_b3 R X c b [a] 1 (by simp) (by omega) (by simp)))
        (mem_mutationBasisSpan_b3 R X c a [b] 2 (by simp) (by omega) (by simp))
    | b1 c d =>
      have hcd : permBasisElem R X (.b1 c d) =
          ofMutation p q (toMutation p q (permGenX R c) *
            toMutation p q (permGenX R d)) := by
        simp only [permBasisElem, ofMutation_mul, ofMutation_toMutation, mul_assoc]; rfl
      have heq : ofMutation p q (toMutation p q (permBasisElem R X (.b1 a b)) *
          toMutation p q (permBasisElem R X (.b1 c d))) =
          mulPowLeft (p - q) 3 (leftProd ((d :: [c, b, a]).reverse.map (permGenX R))) +
          mulPowLeft (p - q) 1 (mulPowLeft p 1 (mulPowLeft q 1 (commCore R X [b, a] d c))) +
          mulPowLeft (p - q) 1 (mulPowLeft p 1 (mulPowLeft q 1 (commCore R X [c, a] d b))) -
          mulPowLeft (p - q) 1 (mulPowLeft p 0 (mulPowLeft q 2 (commCore R X [c, b] d a))) := by
        rw [hb1, hcd, toMutation_ofMutation, toMutation_ofMutation, mutation_deg4_pair]
        simp only [mulPowLeft_succ, mulPowLeft_zero, commCore, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil,
          leftProd_triple, mul_assoc]
        rw [leftProd_cons_of_ne_nil _ (by simp), leftProd_triple, mul_assoc]
      rw [heq, toMutation_sub, toMutation_add, toMutation_add]
      exact Submodule.sub_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ (mem_mutationBasisSpan_b2 R X d [c, b, a] (by simp))
            (sub_pow_pq_commCore_mem_span R X d c [b, a] 1 1 1
              (by simp) (by omega) (by omega) (by simp)))
          (sub_pow_pq_commCore_mem_span R X d b [c, a] 1 1 1
            (by simp) (by omega) (by omega) (by simp)))
        (sub_pow_pq_commCore_mem_span R X d a [c, b] 1 1 2
          (by simp) (by omega) (by omega) (by simp))
    | b2 j₁ rest hlen _ =>
      cases rest with
      | nil => simp at hlen
      | cons j₂ rest' =>
        have hrev : leftProd ((j₁ :: j₂ :: rest').reverse.map (permGenX R)) =
            leftProd ((j₂ :: rest').reverse.map (permGenX R)) * permGenX R j₁ := by
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
          exact leftProd_concat_right _ _ (by simp)
        rw [permBasisElem_b2, hrev, mulPowLeft_mul_left_assoc,
          mutation_mul_right p q (permBasisElem R X (.b1 a b))
            (mulPowLeft (p - q) (j₂ :: rest').length
              (leftProd ((j₂ :: rest').reverse.map (permGenX R)))) (permGenX R j₁),
          hb1, toMutation_ofMutation, mutation_left_nested_deg3,
          mul_sub, mul_add, ← mulPowLeft_mul_left_assoc, ← mulPowLeft_mul_left_assoc,
          ← mulPowLeft_mul_left_assoc,
          IsPermRing.mul_left_comm_right (leftProd _) ((p - q) * (p - q)) _,
          ← mul_mulPowLeft_comm ((p - q) * (p - q)) (p - q) (j₂ :: rest').length _,
          mul_assoc (p - q) (p - q) _,
          ← mulPowLeft_succ, ← mulPowLeft_succ,
          IsPermRing.mul_left_comm_right (leftProd _) (p * q) _,
          ← mul_mulPowLeft_comm (p * q) (p - q) (j₂ :: rest').length _,
          IsPermRing.mul_left_comm_right (leftProd _) (q * q) _,
          ← mul_mulPowLeft_comm (q * q) (p - q) (j₂ :: rest').length _]
        have h_t1 : mulPowLeft (p - q) ((j₂ :: rest').length + 2)
            (leftProd ((j₂ :: rest').reverse.map (permGenX R)) *
              (permGenX R a * permGenX R b * permGenX R j₁)) =
            mulPowLeft (p - q) (j₂ :: rest' ++ [b, a]).length
              (leftProd ((j₁ :: (j₂ :: rest' ++ [b, a])).reverse.map (permGenX R))) := by
          have hrev2 : (j₁ :: (j₂ :: rest' ++ [b, a])).reverse.map (permGenX R) =
              permGenX R a :: permGenX R b ::
                (List.map (permGenX R) (j₂ :: rest').reverse ++ [permGenX R j₁]) := by
            simp [List.reverse_append, List.append_assoc]
          have hlen2 : (j₂ :: rest' ++ [b, a]).length = (j₂ :: rest').length + 2 := by simp
          rw [hlen2, hrev2,
            leftProd_cons_of_ne_nil (permGenX R a) (by simp),
            leftProd_cons_of_ne_nil (permGenX R b) (by simp),
            leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton,
            IsPermRing.mul_left_comm_right (permGenX R b) (leftProd _) _,
            IsPermRing.mul_left_comm_right (permGenX R a) (leftProd _) _,
            mul_assoc (permGenX R a) (permGenX R b) (permGenX R j₁)]
        have h_t2 : p * q * mulPowLeft (p - q) (j₂ :: rest').length
            (leftProd ((j₂ :: rest').reverse.map (permGenX R)) *
              (permGenX R a * (permGenX R b * permGenX R j₁ -
                permGenX R j₁ * permGenX R b))) =
            mulPowLeft (p - q) (j₂ :: rest').length
              (mulPowLeft p (1 + 1 - 1)
                (mulPowLeft q 1 (commCore R X (j₂ :: rest' ++ [a]) j₁ b))) := by
          rw [mul_mulPowLeft_comm (p * q) (p - q) (j₂ :: rest').length _]
          simp only [Nat.add_sub_cancel, mulPowLeft_one, commCore, List.reverse_append,
            List.reverse_singleton, List.map_cons, List.singleton_append]
          rw [List.cons_append,
            leftProd_cons_of_ne_nil (permGenX R a)
              (List.append_ne_nil_of_right_ne_nil
                (List.map (permGenX R) (j₂ :: rest').reverse) (List.cons_ne_nil _ _)),
            leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton,
            IsPermRing.mul_left_comm_right (leftProd _) (permGenX R a) _,
            mul_assoc p q _]
        have h_t3 : q * q * mulPowLeft (p - q) (j₂ :: rest').length
            (leftProd ((j₂ :: rest').reverse.map (permGenX R)) *
              (permGenX R b * (permGenX R a * permGenX R j₁ -
                permGenX R j₁ * permGenX R a))) =
            mulPowLeft (p - q) (j₂ :: rest').length
              (mulPowLeft p (1 + 1 - 2)
                (mulPowLeft q 2 (commCore R X (j₂ :: rest' ++ [b]) j₁ a))) := by
          rw [mul_mulPowLeft_comm (q * q) (p - q) (j₂ :: rest').length _]
          simp only [Nat.sub_self, mulPowLeft_zero, mulPowLeft_two, commCore, List.reverse_append,
            List.reverse_singleton, List.map_cons, List.singleton_append]
          rw [List.cons_append,
            leftProd_cons_of_ne_nil (permGenX R b)
              (List.append_ne_nil_of_right_ne_nil
                (List.map (permGenX R) (j₂ :: rest').reverse) (List.cons_ne_nil _ _)),
            leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton,
            IsPermRing.mul_left_comm_right (leftProd _) (permGenX R b) _,
            mul_assoc q q _]
        rw [h_t1, h_t2, h_t3, toMutation_sub, toMutation_add]
        exact Submodule.sub_mem _
          (Submodule.add_mem _
            (mem_mutationBasisSpan_b2 R X j₁ (j₂ :: rest' ++ [b, a]) (by simp))
            (sub_pow_pq_commCore_mem_span R X j₁ b (j₂ :: rest' ++ [a])
              (j₂ :: rest').length 1 1
              (by simp) (by omega) (by omega) (by simp; omega)))
          (sub_pow_pq_commCore_mem_span R X j₁ a (j₂ :: rest' ++ [b])
            (j₂ :: rest').length 1 2
            (by simp) (by omega) (by omega) (by simp; omega))
    | b3 j₁ j₂ tail i hlen hi1 hi2 _ _ =>
      dsimp only [permBasisElem]
      have heq : ofMutation p q (toMutation p q (permGenX R a * (p * permGenX R b) -
          permGenX R b * (q * permGenX R a)) *
          toMutation p q (mulPowLeft p (tail.length + 1 - i)
            (mulPowLeft q i (commCore R X tail j₁ j₂)))) =
          mulPowLeft p ((tail ++ [b, a]).length + 1 - i)
            (mulPowLeft q i (commCore R X (tail ++ [b, a]) j₁ j₂)) -
          mulPowLeft p ((tail ++ [b, a]).length + 1 - (i + 1))
            (mulPowLeft q (i + 1) (commCore R X (tail ++ [b, a]) j₁ j₂)) := by
        have hkill : ∀ (m n : ℕ) (z : FreePermAlgebra R (X ⊕ Fin 2)),
            mulPowLeft p m (mulPowLeft q n (commCore R X tail j₁ j₂)) * z = 0 := by
          intro m n z
          rw [mulPowLeft_mul_comm, mulPowLeft_mul_comm]
          have h0 : commCore R X tail j₁ j₂ * z = 0 := by
            simp only [commCore]
            rw [leftProd_append_of_ne_nil (by cases tail <;> simp at hlen ⊢) (by simp),
              leftProd_singleton, mul_assoc, IsPermRing.commutator_mul_eq_zero, mul_zero]
          rw [h0]
          have hn : mulPowLeft q n 0 = 0 := by
            induction n with | zero => rfl | succ n ih => rw [mulPowLeft_succ, ih, mul_zero]
          rw [hn]
          induction m with | zero => rfl | succ m ih => rw [mulPowLeft_succ, ih, mul_zero]
        have hab_comm : (permGenX R a * (p * permGenX R b) -
            permGenX R b * (q * permGenX R a)) *
            leftProd (tail.reverse.map (permGenX R) ++
              [permGenX R j₂ * permGenX R j₁ - permGenX R j₁ * permGenX R j₂]) =
            (p - q) * (permGenX R a * (permGenX R b *
              leftProd (tail.reverse.map (permGenX R) ++
                [permGenX R j₂ * permGenX R j₁ - permGenX R j₁ * permGenX R j₂]))) := by
          simp only [sub_mul, mul_assoc]
          rw [IsPermRing.mul_left_comm_right (permGenX R a) p _,
            IsPermRing.mul_left_comm_right (permGenX R b) q _,
            IsPermRing.mul_left_comm_right (permGenX R b) (permGenX R a) _]
        rw [ofMutation_mul, ofMutation_toMutation, ofMutation_toMutation,
          hkill, zero_mul, sub_zero,
          mul_assoc (permGenX R a * (p * permGenX R b) - permGenX R b * (q * permGenX R a)) p _,
          IsPermRing.mul_left_comm_right
            (permGenX R a * (p * permGenX R b) - permGenX R b * (q * permGenX R a)) p _,
          mul_mulPowLeft_comm _ p (tail.length + 1 - i) _,
          mul_mulPowLeft_comm _ q i _]
        simp only [commCore, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.map_cons,
          List.length_append, List.length_cons, List.length_nil]
        rw [leftProd_cons_of_ne_nil (permGenX R a) (by simp),
          leftProd_cons_of_ne_nil (permGenX R b) (by simp),
          hab_comm,
          ← mul_mulPowLeft_comm (p - q) q i _,
          ← mul_mulPowLeft_comm (p - q) p (tail.length + 1 - i) _,
          IsPermRing.mul_left_comm_right p (p - q) _,
          sub_mul,
          IsPermRing.mul_left_comm_right q p _,
          mul_mulPowLeft_comm q p (tail.length + 1 - i) _,
          ← mulPowLeft_succ, ← mulPowLeft_succ,
          ← mulPowLeft_succ (a := q)]
        have he1 : tail.length + 2 + 1 - i = (tail.length + 1 - i) + 1 + 1 := by omega
        have he2 : tail.length + 2 + 1 - (i + 1) = (tail.length + 1 - i) + 1 := by omega
        rw [he1, he2, ← mulPowLeft_succ]
      rw [heq, toMutation_sub]
      exact Submodule.sub_mem _
        (mem_mutationBasisSpan_b3 R X j₁ j₂ (tail ++ [b, a]) i (by simp) hi1 (by simp; omega))
        (mem_mutationBasisSpan_b3 R X j₁ j₂ (tail ++ [b, a]) (i + 1)
          (by simp) (by omega) (by simp; omega))
  | b2 i₁ rest₁ hlen₁ _ =>
    cases rest₁ with
    | nil => simp at hlen₁
    | cons i₂ rest₁' =>
      have hrev₁ : leftProd ((i₁ :: i₂ :: rest₁').reverse.map (permGenX R)) =
          leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) * permGenX R i₁ := by
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        exact leftProd_concat_right
          (List.map (permGenX R) rest₁'.reverse ++ [permGenX R i₂])
          (permGenX R i₁) (by simp)
      cases idx₂ with
      | b0 c =>
        dsimp only [permBasisElem]
        rw [hrev₁, mulPowLeft_mul_left_assoc,
          mutation_mul_left p q
            (mulPowLeft (p - q) (i₂ :: rest₁').length
              (leftProd ((i₂ :: rest₁').reverse.map (permGenX R))))
            (permGenX R i₁) (permGenX R c),
          mutation_eq_sub_mul_add_commutator, mul_add,
          ← mulPowLeft_mul_left_assoc, ← mulPowLeft_mul_left_assoc,
          IsPermRing.mul_left_comm_right (leftProd _) (p - q) _,
          ← mul_mulPowLeft_comm (p - q) (p - q) (i₂ :: rest₁').length _,
          ← mulPowLeft_succ,
          IsPermRing.mul_left_comm_right (leftProd _) q _]
        have h_t1 : mulPowLeft (p - q) ((i₂ :: rest₁').length + 1)
            (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              (permGenX R i₁ * permGenX R c)) =
            mulPowLeft (p - q) (i₁ :: i₂ :: rest₁').length
              (leftProd ((c :: i₁ :: i₂ :: rest₁').reverse.map (permGenX R))) := by
          have hrev_c : (c :: i₁ :: i₂ :: rest₁').reverse = (i₂ :: rest₁').reverse ++ [i₁, c] := by
            simp
          rw [hrev_c, List.map_append, List.map_cons, List.map_cons, List.map_nil,
            leftProd_append_of_ne_nil (by simp) (by simp), leftProd_pair]
          rfl
        have h_t2 : mulPowLeft (p - q) (i₂ :: rest₁').length
            (q * (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              (permGenX R i₁ * permGenX R c - permGenX R c * permGenX R i₁))) =
            mulPowLeft (p - q) (i₂ :: rest₁').length
              (mulPowLeft p (0 + 1 - 1)
                (mulPowLeft q 1 (commCore R X (i₂ :: rest₁') c i₁))) := by
          simp only [Nat.add_sub_cancel, mulPowLeft_zero, mulPowLeft_one, commCore]
          rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton]
        rw [h_t1, h_t2, toMutation_add]
        exact Submodule.add_mem _
          (mem_mutationBasisSpan_b2 R X c (i₁ :: i₂ :: rest₁') (by simp at hlen₁ ⊢))
          (sub_pow_pq_commCore_mem_span R X c i₁ (i₂ :: rest₁') (i₂ :: rest₁').length 0 1
            (by simp) (by omega) (by omega) (by simp))
      | b1 c d =>
        dsimp only [permBasisElem]
        have hcd : permGenX R c * (p * permGenX R d) -
            permGenX R d * (q * permGenX R c) =
            ofMutation p q (toMutation p q (permGenX R c) *
              toMutation p q (permGenX R d)) := by
          simp only [ofMutation_mul, ofMutation_toMutation, mul_assoc]
        rw [hrev₁, hcd, mulPowLeft_mul_left_assoc,
          mutation_mul_left p q
            (mulPowLeft (p - q) (i₂ :: rest₁').length
              (leftProd ((i₂ :: rest₁').reverse.map (permGenX R))))
            (permGenX R i₁) (ofMutation p q (toMutation p q (permGenX R c) *
              toMutation p q (permGenX R d))),
          toMutation_ofMutation, mutation_right_nested_deg3,
          mul_sub, mul_add, mul_add,
          ← mulPowLeft_mul_left_assoc, ← mulPowLeft_mul_left_assoc,
          ← mulPowLeft_mul_left_assoc, ← mulPowLeft_mul_left_assoc,
          IsPermRing.mul_left_comm_right (leftProd _) ((p - q) * (p - q)) _,
          ← mul_mulPowLeft_comm ((p - q) * (p - q)) (p - q) (i₂ :: rest₁').length _,
          mul_assoc (p - q) (p - q) _, ← mulPowLeft_succ, ← mulPowLeft_succ,
          IsPermRing.mul_left_comm_right (leftProd _) (p * q) _,
          ← mul_mulPowLeft_comm (p * q) (p - q) (i₂ :: rest₁').length _,
          IsPermRing.mul_left_comm_right (leftProd _) (p * q) _,
          ← mul_mulPowLeft_comm (p * q) (p - q) (i₂ :: rest₁').length _,
          IsPermRing.mul_left_comm_right (leftProd _) (q * q) _,
          ← mul_mulPowLeft_comm (q * q) (p - q) (i₂ :: rest₁').length _]
        have h_t1 : mulPowLeft (p - q) ((i₂ :: rest₁').length + 2)
            (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              (permGenX R i₁ * permGenX R c * permGenX R d)) =
            mulPowLeft (p - q) (c :: i₁ :: i₂ :: rest₁').length
              (leftProd ((d :: c :: i₁ :: i₂ :: rest₁').reverse.map (permGenX R))) := by
          have hrev_dc : (d :: c :: i₁ :: i₂ :: rest₁').reverse =
              (i₂ :: rest₁').reverse ++ [i₁, c, d] := by
            simp
          rw [hrev_dc, List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            leftProd_append_of_ne_nil (by simp) (by simp), leftProd_triple]
          rfl
        have h_t2 : p * q * mulPowLeft (p - q) (i₂ :: rest₁').length
            (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              (permGenX R i₁ * (permGenX R c * permGenX R d -
                permGenX R d * permGenX R c))) =
            mulPowLeft (p - q) (i₂ :: rest₁').length
              (mulPowLeft p (1 + 1 - 1)
                (mulPowLeft q 1 (commCore R X (i₂ :: rest₁' ++ [i₁]) d c))) := by
          simp only [Nat.add_sub_cancel, mulPowLeft_one, commCore, List.reverse_append,
            List.reverse_singleton, List.map_cons, List.singleton_append]
          rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_cons_of_ne_nil,
            leftProd_singleton,
            IsPermRing.mul_left_comm_right (leftProd _) (permGenX R i₁) _,
            mul_assoc, ← mul_assoc p q _,
            mul_mulPowLeft_comm (p * q) (p - q) (i₂ :: rest₁').length _,
            mul_assoc p q _]
          all_goals simp [mul_assoc]
        have h_t3 : p * q * mulPowLeft (p - q) (i₂ :: rest₁').length
            (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              (permGenX R c * (permGenX R i₁ * permGenX R d -
                permGenX R d * permGenX R i₁))) =
            mulPowLeft (p - q) (i₂ :: rest₁').length
              (mulPowLeft p (1 + 1 - 1)
                (mulPowLeft q 1 (commCore R X (i₂ :: rest₁' ++ [c]) d i₁))) := by
          simp only [Nat.add_sub_cancel, mulPowLeft_one, commCore, List.reverse_append,
            List.reverse_singleton, List.map_cons, List.singleton_append]
          rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_cons_of_ne_nil,
            leftProd_singleton,
            IsPermRing.mul_left_comm_right (leftProd _) (permGenX R c) _,
            mul_assoc, ← mul_assoc p q _,
            mul_mulPowLeft_comm (p * q) (p - q) (i₂ :: rest₁').length _,
            mul_assoc p q _]
          all_goals simp [mul_assoc]
        have h_t4 : q * q * mulPowLeft (p - q) (i₂ :: rest₁').length
            (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              (permGenX R c * (permGenX R i₁ * permGenX R d -
                permGenX R d * permGenX R i₁))) =
            mulPowLeft (p - q) (i₂ :: rest₁').length
              (mulPowLeft p (1 + 1 - 2)
                (mulPowLeft q 2 (commCore R X (i₂ :: rest₁' ++ [c]) d i₁))) := by
          simp only [Nat.sub_self, mulPowLeft_zero, mulPowLeft_two, commCore, List.reverse_append,
            List.reverse_singleton, List.map_cons, List.singleton_append]
          rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_cons_of_ne_nil,
            leftProd_singleton,
            IsPermRing.mul_left_comm_right (leftProd _) (permGenX R c) _,
            mul_assoc, ← mul_assoc q q _,
            mul_mulPowLeft_comm (q * q) (p - q) (i₂ :: rest₁').length _,
            mul_assoc q q _]
          all_goals simp [mul_assoc]
        rw [h_t1, h_t2, h_t3, h_t4, toMutation_sub, toMutation_add, toMutation_add]
        exact Submodule.sub_mem _
          (Submodule.add_mem _
            (Submodule.add_mem _
              (mem_mutationBasisSpan_b2 R X d (c :: i₁ :: i₂ :: rest₁') (by simp))
              (sub_pow_pq_commCore_mem_span R X d c (i₂ :: rest₁' ++ [i₁])
                (i₂ :: rest₁').length 1 1 (by simp) (by omega) (by omega)
                (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)))
            (sub_pow_pq_commCore_mem_span R X d i₁ (i₂ :: rest₁' ++ [c])
              (i₂ :: rest₁').length 1 1 (by simp) (by omega) (by omega)
              (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)))
          (sub_pow_pq_commCore_mem_span R X d i₁ (i₂ :: rest₁' ++ [c])
            (i₂ :: rest₁').length 1 2 (by simp) (by omega) (by omega)
            (by simp only [List.length_cons, List.length_append, List.length_nil]; omega))
      | b2 j₁ rest₂ hlen₂ _ =>
        cases rest₂ with
        | nil => simp at hlen₂
        | cons j₂ rest₂' =>
          dsimp only [permBasisElem]
          have hrev₂ : leftProd ((j₁ :: j₂ :: rest₂').reverse.map (permGenX R)) =
              leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) * permGenX R j₁ := by
            simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
            exact leftProd_concat_right
              (List.map (permGenX R) rest₂'.reverse ++ [permGenX R j₂])
              (permGenX R j₁) (by simp)
          rw [hrev₁, hrev₂, mulPowLeft_mul_left_assoc, mulPowLeft_mul_left_assoc,
            mutation_mul_left p q
              (mulPowLeft (p - q) (i₂ :: rest₁').length
                (leftProd ((i₂ :: rest₁').reverse.map (permGenX R))))
              (permGenX R i₁) _,
            mutation_mul_right p q (permGenX R i₁)
              (mulPowLeft (p - q) (j₂ :: rest₂').length
                (leftProd ((j₂ :: rest₂').reverse.map (permGenX R))))
              (permGenX R j₁),
            mutation_eq_sub_mul_add_commutator, mul_add, mul_add,
            ← mulPowLeft_mul_left_assoc, ← mulPowLeft_mul_left_assoc,
            ← mulPowLeft_mul_left_assoc, ← mulPowLeft_mul_left_assoc]
          have hmid1 : leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              mulPowLeft (p - q) (j₂ :: rest₂').length
                (leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) *
                  ((p - q) * (permGenX R i₁ * permGenX R j₁))) =
              mulPowLeft (p - q) ((j₂ :: rest₂').length + 1)
                (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
                  (leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) *
                    (permGenX R i₁ * permGenX R j₁))) := by
            rw [mul_mulPowLeft_comm,
              IsPermRing.mul_left_comm_right (leftProd ((j₂ :: rest₂').reverse.map _)) (p - q),
              IsPermRing.mul_left_comm_right (leftProd ((i₂ :: rest₁').reverse.map _)) (p - q) _,
              ← mul_mulPowLeft_comm (p - q) (p - q) (j₂ :: rest₂').length _,
              ← mulPowLeft_succ]
          have hmid2 : leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
              mulPowLeft (p - q) (j₂ :: rest₂').length
                (leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) *
                  (q * (permGenX R i₁ * permGenX R j₁ -
                    permGenX R j₁ * permGenX R i₁))) =
              mulPowLeft (p - q) (j₂ :: rest₂').length
                (q * (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
                  (leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) *
                    (permGenX R i₁ * permGenX R j₁ -
                      permGenX R j₁ * permGenX R i₁)))) := by
            rw [mul_mulPowLeft_comm,
              IsPermRing.mul_left_comm_right (leftProd ((j₂ :: rest₂').reverse.map _)) q,
              IsPermRing.mul_left_comm_right (leftProd ((i₂ :: rest₁').reverse.map _)) q _]
          rw [hmid1, hmid2, ← mulPowLeft_add, ← mulPowLeft_add]
          have h_b2 : mulPowLeft (p - q)
              ((i₂ :: rest₁').length + ((j₂ :: rest₂').length + 1))
              (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
                (leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) *
                  (permGenX R i₁ * permGenX R j₁))) =
              mulPowLeft (p - q) (i₁ :: (i₂ :: rest₁') ++ (j₂ :: rest₂')).length
                (leftProd ((j₁ :: i₁ :: (i₂ :: rest₁') ++ (j₂ :: rest₂')).reverse.map
                  (permGenX R))) := by
            have hlen_eq : (i₂ :: rest₁').length + ((j₂ :: rest₂').length + 1) =
                (i₁ :: (i₂ :: rest₁') ++ (j₂ :: rest₂')).length := by
              simp only [List.length_cons, List.length_append]
              ac_rfl
            rw [hlen_eq]
            congr 1
            simp only [List.reverse_cons, List.reverse_append, List.map_append, List.map_cons,
              List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
            have hlist : List.map (permGenX R) rest₂'.reverse ++
                permGenX R j₂ :: (List.map (permGenX R) rest₁'.reverse ++
                  [permGenX R i₂, permGenX R i₁, permGenX R j₁]) =
                (((List.map (permGenX R) rest₂'.reverse ++ [permGenX R j₂]) ++
                  (List.map (permGenX R) rest₁'.reverse ++ [permGenX R i₂])) ++
                    [permGenX R i₁]) ++ [permGenX R j₁] := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [hlist,
              leftProd_concat_right _ (permGenX R j₁) (by simp),
              leftProd_concat_right _ (permGenX R i₁) (by simp),
              leftProd_append_of_ne_nil
                (List.append_ne_nil_of_right_ne_nil
                  (List.map (permGenX R) rest₂'.reverse) (by simp))
                (List.append_ne_nil_of_right_ne_nil
                  (List.map (permGenX R) rest₁'.reverse) (by simp)),
              ← mul_assoc (leftProd (List.map (permGenX R) rest₁'.reverse ++ [permGenX R i₂])),
              mul_assoc (leftProd (List.map (permGenX R) rest₂'.reverse ++ [permGenX R j₂]) *
                leftProd (List.map (permGenX R) rest₁'.reverse ++ [permGenX R i₂])),
              IsPermRing.mul_left_comm_assoc]
          have h_b3 : mulPowLeft (p - q)
              ((i₂ :: rest₁').length + (j₂ :: rest₂').length)
              (q * (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
                (leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) *
                  (permGenX R i₁ * permGenX R j₁ -
                    permGenX R j₁ * permGenX R i₁)))) =
              mulPowLeft (p - q) ((i₂ :: rest₁').length + (j₂ :: rest₂').length)
                (mulPowLeft p (0 + 1 - 1)
                  (mulPowLeft q 1 (commCore R X ((i₂ :: rest₁') ++ (j₂ :: rest₂')) j₁ i₁))) := by
            simp only [Nat.add_sub_cancel, mulPowLeft_zero, mulPowLeft_one, commCore,
              List.reverse_append, List.map_append, List.append_assoc]
            rw [IsPermRing.mul_left_comm_right
                (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)))
                (leftProd ((j₂ :: rest₂').reverse.map (permGenX R))) _,
              leftProd_append_of_ne_nil (by simp) (by simp),
              leftProd_append_of_ne_nil (by simp) (by simp),
              leftProd_singleton]
          rw [h_b2, h_b3, toMutation_add]
          exact Submodule.add_mem _
            (mem_mutationBasisSpan_b2 R X j₁ (i₁ :: (i₂ :: rest₁') ++ (j₂ :: rest₂'))
              (by simp))
            (sub_pow_pq_commCore_mem_span R X j₁ i₁ ((i₂ :: rest₁') ++ (j₂ :: rest₂'))
              ((i₂ :: rest₁').length + (j₂ :: rest₂').length) 0 1
              (by simp) (by omega) (by omega)
              (by simp only [List.length_cons, List.length_append]; ac_rfl))
      | b3 j₁ j₂ tail i hlen hi1 hi2 _ _ =>
        dsimp only [permBasisElem]
        have hcomm_kill : ∀ (m n : ℕ) (z : FreePermAlgebra R (X ⊕ Fin 2)),
            mulPowLeft p m (mulPowLeft q n (commCore R X tail j₁ j₂)) * z = 0 := by
          intro m n z
          rw [mulPowLeft_mul_comm, mulPowLeft_mul_comm]
          have h0 : commCore R X tail j₁ j₂ * z = 0 := by
            simp only [commCore]
            rw [leftProd_append_of_ne_nil (by cases tail <;> simp at hlen ⊢) (by simp),
              leftProd_singleton, mul_assoc, IsPermRing.commutator_mul_eq_zero, mul_zero]
          rw [h0]
          have hn : mulPowLeft q n 0 = 0 := by
            induction n with | zero => rfl | succ n ih => rw [mulPowLeft_succ, ih, mul_zero]
          rw [hn]
          induction m with | zero => rfl | succ m ih => rw [mulPowLeft_succ, ih, mul_zero]
        rw [hrev₁, mulPowLeft_mul_left_assoc,
          mutation_mul_left p q
            (mulPowLeft (p - q) (i₂ :: rest₁').length
              (leftProd ((i₂ :: rest₁').reverse.map (permGenX R))))
            (permGenX R i₁) _,
          ofMutation_mul, ofMutation_toMutation, ofMutation_toMutation,
          hcomm_kill, zero_mul, sub_zero,
          mul_assoc (permGenX R i₁) p _,
          IsPermRing.mul_left_comm_right (permGenX R i₁) p _,
          mul_mulPowLeft_comm (permGenX R i₁) p (tail.length + 1 - i) _,
          mul_mulPowLeft_comm (permGenX R i₁) q i _,
          mulPowLeft_mul_comm (p - q) (i₂ :: rest₁').length
            (leftProd ((i₂ :: rest₁').reverse.map (permGenX R))) _,
          IsPermRing.mul_left_comm_right (leftProd ((i₂ :: rest₁').reverse.map _)) p _,
          mul_mulPowLeft_comm (leftProd ((i₂ :: rest₁').reverse.map _)) p (tail.length + 1 - i) _,
          mul_mulPowLeft_comm (leftProd ((i₂ :: rest₁').reverse.map _)) q i _,
          ← mulPowLeft_succ (a := p)]
        have h_b3 : mulPowLeft (p - q) (i₂ :: rest₁').length
            (mulPowLeft p ((tail.length + 1 - i) + 1)
              (mulPowLeft q i (leftProd ((i₂ :: rest₁').reverse.map (permGenX R)) *
                (permGenX R i₁ * commCore R X tail j₁ j₂)))) =
            mulPowLeft (p - q) (i₂ :: rest₁').length
              (mulPowLeft p ((tail.length + 1) + 1 - i)
                (mulPowLeft q i (commCore R X (i₁ :: (tail ++ (i₂ :: rest₁'))) j₁ j₂))) := by
          have he : tail.length + 1 + 1 - i = (tail.length + 1 - i) + 1 := by omega
          rw [he,
            IsPermRing.mul_left_comm_right (leftProd ((i₂ :: rest₁').reverse.map _))
              (permGenX R i₁) _,
            leftProd_commCore_append R X (i₂ :: rest₁') tail j₁ j₂ (by simp),
            commCore_cons R X i₁ (tail ++ (i₂ :: rest₁')) j₁ j₂]
        rw [h_b3]
        exact sub_pow_pq_commCore_mem_span R X j₁ j₂ (i₁ :: (tail ++ (i₂ :: rest₁')))
          (i₂ :: rest₁').length (tail.length + 1) i
          (by simp) hi1 (by omega)
          (by simp only [List.length_cons, List.length_append]; omega)
  | b3 i₁ i₂ tail₁ i hlen₁ hi1 hi2 _ _ =>
    dsimp only [permBasisElem]
    cases idx₂ with
    | b0 c =>
      have heq : ofMutation p q (toMutation p q (mulPowLeft p (tail₁.length + 1 - i)
          (mulPowLeft q i (commCore R X tail₁ i₁ i₂))) *
          toMutation p q (permGenX R c)) =
          -(mulPowLeft p ((tail₁ ++ [c]).length + 1 - (i + 1))
            (mulPowLeft q (i + 1) (commCore R X (tail₁ ++ [c]) i₁ i₂))) := by
        have hcomm_kill : ∀ (m n : ℕ) (z : FreePermAlgebra R (X ⊕ Fin 2)),
            mulPowLeft p m (mulPowLeft q n (commCore R X tail₁ i₁ i₂)) * z = 0 := by
          intro m n z
          rw [mulPowLeft_mul_comm, mulPowLeft_mul_comm]
          have h0 : commCore R X tail₁ i₁ i₂ * z = 0 := by
            simp only [commCore]
            rw [leftProd_append_of_ne_nil (by cases tail₁ <;> simp at hlen₁ ⊢) (by simp),
              leftProd_singleton, mul_assoc, IsPermRing.commutator_mul_eq_zero, mul_zero]
          rw [h0]
          have hn : mulPowLeft q n 0 = 0 := by
            induction n with | zero => rfl | succ n ih => rw [mulPowLeft_succ, ih, mul_zero]
          rw [hn]
          induction m with | zero => rfl | succ m ih => rw [mulPowLeft_succ, ih, mul_zero]
        rw [ofMutation_mul, ofMutation_toMutation, ofMutation_toMutation,
          hcomm_kill, zero_mul, zero_sub,
          mul_assoc (permGenX R c) q _,
          IsPermRing.mul_left_comm_right (permGenX R c) q _,
          mul_mulPowLeft_comm (permGenX R c) p (tail₁.length + 1 - i) _,
          mul_mulPowLeft_comm (permGenX R c) q i _,
          mul_mulPowLeft_comm q p (tail₁.length + 1 - i) _,
          mul_mulPowLeft_comm q q i _,
          ← mul_mulPowLeft_comm q q i _,
          ← mulPowLeft_succ (a := q)]
        simp only [commCore, List.reverse_append, List.reverse_singleton,
          List.map_cons, List.nil_append, List.cons_append,
          List.length_append, List.length_singleton]
        have he : tail₁.length + 1 + 1 - (i + 1) = tail₁.length + 1 - i := by omega
        rw [he, leftProd_cons_of_ne_nil]
        simp
      rw [heq, toMutation_neg]
      exact Submodule.neg_mem _ (mem_mutationBasisSpan_b3 R X i₁ i₂ (tail₁ ++ [c]) (i + 1)
        (by simp) (by omega) (by simp; omega))
    | b1 c d =>
      dsimp only [permBasisElem]
      have hne1 : tail₁.reverse.map (permGenX R) ≠ [] := by
        intro h
        have : tail₁ = [] := by simpa using h
        subst this
        simp at hlen₁
      have hc_comm : commCore R X tail₁ i₁ i₂ =
          leftProd (tail₁.reverse.map (permGenX R)) *
            (permGenX R i₂ * permGenX R i₁ - permGenX R i₁ * permGenX R i₂) := by
        simp only [commCore]
        rw [leftProd_append_of_ne_nil hne1 (by simp), leftProd_singleton]
      have hc_comm' : commCore R X (tail₁ ++ [d, c]) i₁ i₂ =
          leftProd ((tail₁ ++ [d, c]).reverse.map (permGenX R)) *
            (permGenX R i₂ * permGenX R i₁ - permGenX R i₁ * permGenX R i₂) := by
        simp only [commCore]
        rw [leftProd_append_of_ne_nil (by simp) (by simp), leftProd_singleton]
      have heq : ofMutation p q (toMutation p q (mulPowLeft p (tail₁.length + 1 - i)
          (mulPowLeft q i (commCore R X tail₁ i₁ i₂))) *
          toMutation p q (permGenX R c * (p * permGenX R d) -
            permGenX R d * (q * permGenX R c))) =
          mulPowLeft p ((tail₁ ++ [d, c]).length + 1 - (i + 2))
            (mulPowLeft q (i + 2) (commCore R X (tail₁ ++ [d, c]) i₁ i₂)) -
          mulPowLeft p ((tail₁ ++ [d, c]).length + 1 - (i + 1))
            (mulPowLeft q (i + 1) (commCore R X (tail₁ ++ [d, c]) i₁ i₂)) := by
        have hcomm_kill : ∀ (m n : ℕ) (z : FreePermAlgebra R (X ⊕ Fin 2)),
            mulPowLeft p m (mulPowLeft q n (commCore R X tail₁ i₁ i₂)) * z = 0 := by
          intro m n z
          rw [mulPowLeft_mul_comm, mulPowLeft_mul_comm]
          have h0 : commCore R X tail₁ i₁ i₂ * z = 0 := by
            simp only [commCore]
            rw [leftProd_append_of_ne_nil (by cases tail₁ <;> simp at hlen₁ ⊢) (by simp),
              leftProd_singleton, mul_assoc, IsPermRing.commutator_mul_eq_zero, mul_zero]
          rw [h0]
          have hn : mulPowLeft q n 0 = 0 := by
            induction n with | zero => rfl | succ n ih => rw [mulPowLeft_succ, ih, mul_zero]
          rw [hn]
          induction m with | zero => rfl | succ m ih => rw [mulPowLeft_succ, ih, mul_zero]
        set cd := permGenX R c * (p * permGenX R d) - permGenX R d * (q * permGenX R c)
        rw [ofMutation_mul, ofMutation_toMutation, ofMutation_toMutation,
          hcomm_kill, zero_mul, zero_sub,
          hc_comm,
          ← mul_mulPowLeft_comm (leftProd (tail₁.reverse.map (permGenX R))) q i _,
          ← mul_mulPowLeft_comm (leftProd (tail₁.reverse.map (permGenX R))) p
            (tail₁.length + 1 - i) _,
          mul_assoc cd q _,
          IsPermRing.mul_left_comm_right cd q _,
          ← mul_assoc q cd _,
          ← neg_mul,
          IsPermRing.mul_left_comm_right (-(q * cd)) (leftProd _) _,
          mul_mulPowLeft_comm (-(q * cd)) p (tail₁.length + 1 - i) _,
          mul_mulPowLeft_comm (-(q * cd)) q i _,
          mul_mulPowLeft_comm (leftProd (tail₁.reverse.map (permGenX R))) p
            (tail₁.length + 1 - i) _,
          mul_mulPowLeft_comm (leftProd (tail₁.reverse.map (permGenX R))) q i _]
        have hnegq : -(q * cd) *
            (leftProd (tail₁.reverse.map (permGenX R)) *
              (permGenX R i₂ * permGenX R i₁ - permGenX R i₁ * permGenX R i₂)) =
            q * (q * (leftProd (tail₁.reverse.map (permGenX R)) *
              (permGenX R c * (permGenX R d *
                (permGenX R i₂ * permGenX R i₁ - permGenX R i₁ * permGenX R i₂))))) -
            p * (q * (leftProd (tail₁.reverse.map (permGenX R)) *
              (permGenX R c * (permGenX R d *
                (permGenX R i₂ * permGenX R i₁ - permGenX R i₁ * permGenX R i₂))))) := by
          dsimp only [cd]
          simp only [neg_mul, sub_mul, mul_sub, mul_assoc,
            IsPermRing.mul_left_comm_right (permGenX R c) p _,
            IsPermRing.mul_left_comm_right q p _,
            IsPermRing.mul_left_comm_right (permGenX R d) q _,
            IsPermRing.mul_left_comm_right (permGenX R d) (permGenX R c) _,
            IsPermRing.mul_left_comm_right (permGenX R d) (leftProd _) _,
            IsPermRing.mul_left_comm_right (permGenX R c) (leftProd _) _]
          abel
        have hpull_cd : ∀ z : FreePermAlgebra R (X ⊕ Fin 2),
            leftProd (tail₁.reverse.map (permGenX R)) * (permGenX R c * (permGenX R d * z)) =
              leftProd ((tail₁ ++ [d, c]).reverse.map (permGenX R)) * z := by
          intro z
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.map_append, List.map_cons, List.map_nil]
          rw [leftProd_append_of_ne_nil (by simp) hne1, leftProd_pair,
            IsPermRing.mul_left_comm_right (leftProd _) (permGenX R c) _,
            IsPermRing.mul_left_comm_right (leftProd _) (permGenX R d) _,
            mul_assoc, mul_assoc]
        rw [IsPermRing.mul_left_comm_right (leftProd _) (-(q * cd)) _,
          hnegq, hpull_cd, ← hc_comm',
          mulPowLeft_sub, mulPowLeft_sub,
          IsPermRing.mul_left_comm_right p q _,
          ← mul_mulPowLeft_comm q q i _,
          ← mul_mulPowLeft_comm q q i _,
          ← mulPowLeft_succ (a := q), ← mulPowLeft_succ (a := q),
          ← mul_mulPowLeft_comm q q i _,
          ← mulPowLeft_succ (a := q),
          ← mul_mulPowLeft_comm p q (i + 1) _,
          ← mul_mulPowLeft_comm p p (tail₁.length + 1 - i) _,
          ← mulPowLeft_succ (a := p)]
        have he1 : (tail₁ ++ [d, c]).length + 1 - (i + 2) = tail₁.length + 1 - i := by simp
        have he2 : (tail₁ ++ [d, c]).length + 1 - (i + 1) = (tail₁.length + 1 - i) + 1 := by
          simp; omega
        rw [he1, he2]
      rw [heq, toMutation_sub]
      exact Submodule.sub_mem _
        (mem_mutationBasisSpan_b3 R X i₁ i₂ (tail₁ ++ [d, c]) (i + 2)
          (by simp) (by omega) (by simp; omega))
        (mem_mutationBasisSpan_b3 R X i₁ i₂ (tail₁ ++ [d, c]) (i + 1)
          (by simp) (by omega) (by simp; omega))
    | b2 j₁ rest₂ hlen₂ _ =>
      cases rest₂ with
      | nil => simp at hlen₂
      | cons j₂ rest₂' =>
        dsimp only [permBasisElem]
        have hrev₂ : leftProd ((j₁ :: j₂ :: rest₂').reverse.map (permGenX R)) =
            leftProd ((j₂ :: rest₂').reverse.map (permGenX R)) * permGenX R j₁ := by
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
          exact leftProd_concat_right
            (List.map (permGenX R) rest₂'.reverse ++ [permGenX R j₂])
            (permGenX R j₁) (by simp)
        have hcomm_kill : ∀ (m n : ℕ) (z : FreePermAlgebra R (X ⊕ Fin 2)),
            mulPowLeft p m (mulPowLeft q n (commCore R X tail₁ i₁ i₂)) * z = 0 := by
          intro m n z
          rw [mulPowLeft_mul_comm, mulPowLeft_mul_comm]
          have h0 : commCore R X tail₁ i₁ i₂ * z = 0 := by
            simp only [commCore]
            rw [leftProd_append_of_ne_nil (by cases tail₁ <;> simp at hlen₁ ⊢) (by simp),
              leftProd_singleton, mul_assoc, IsPermRing.commutator_mul_eq_zero, mul_zero]
          rw [h0]
          have hn : mulPowLeft q n 0 = 0 := by
            induction n with | zero => rfl | succ n ih => rw [mulPowLeft_succ, ih, mul_zero]
          rw [hn]
          induction m with | zero => rfl | succ m ih => rw [mulPowLeft_succ, ih, mul_zero]
        rw [hrev₂, mulPowLeft_mul_left_assoc,
          mutation_mul_right p q _
            (mulPowLeft (p - q) (j₂ :: rest₂').length
              (leftProd ((j₂ :: rest₂').reverse.map (permGenX R))))
            (permGenX R j₁),
          ofMutation_mul, ofMutation_toMutation, ofMutation_toMutation,
          hcomm_kill, zero_mul, zero_sub,
          mul_assoc (permGenX R j₁) q _,
          IsPermRing.mul_left_comm_right (permGenX R j₁) q _,
          mul_mulPowLeft_comm (permGenX R j₁) p (tail₁.length + 1 - i) _,
          mul_mulPowLeft_comm (permGenX R j₁) q i _,
          mul_mulPowLeft_comm q p (tail₁.length + 1 - i) _,
          mul_mulPowLeft_comm q q i _,
          ← mul_mulPowLeft_comm q q i _,
          ← mulPowLeft_succ (a := q),
          mul_neg, toMutation_neg]
        apply Submodule.neg_mem
        rw [mulPowLeft_mul_comm (p - q) (j₂ :: rest₂').length
            (leftProd ((j₂ :: rest₂').reverse.map (permGenX R))) _,
          mul_mulPowLeft_comm (leftProd ((j₂ :: rest₂').reverse.map _)) p (tail₁.length + 1 - i) _,
          mul_mulPowLeft_comm (leftProd ((j₂ :: rest₂').reverse.map _)) q (i + 1) _,
          IsPermRing.mul_left_comm_right (leftProd ((j₂ :: rest₂').reverse.map _))
            (permGenX R j₁) _,
          leftProd_commCore_append R X (j₂ :: rest₂') tail₁ i₁ i₂ (by simp),
          ← commCore_cons R X j₁ (tail₁ ++ (j₂ :: rest₂')) i₁ i₂]
        have he : (tail₁.length + 1) + 1 - (i + 1) = tail₁.length + 1 - i := by omega
        rw [← he]
        exact sub_pow_pq_commCore_mem_span R X i₁ i₂ (j₁ :: (tail₁ ++ (j₂ :: rest₂')))
          (j₂ :: rest₂').length (tail₁.length + 1) (i + 1)
          (by simp) (by omega) (by omega)
          (by simp only [List.length_cons, List.length_append]; omega)
    | b3 j₁ j₂ tail₂ k hlen₂ hk1 hk2 _ _ =>
      dsimp only [permBasisElem]
      have hzero : ofMutation p q (toMutation p q (mulPowLeft p (tail₁.length + 1 - i)
          (mulPowLeft q i (commCore R X tail₁ i₁ i₂))) *
          toMutation p q (mulPowLeft p (tail₂.length + 1 - k)
            (mulPowLeft q k (commCore R X tail₂ j₁ j₂)))) = 0 := by
        have hne1 : tail₁.reverse.map (permGenX R) ≠ [] := by
          intro h
          have : tail₁ = [] := by simpa using h
          subst this
          simp at hlen₁
        have hne2 : tail₂.reverse.map (permGenX R) ≠ [] := by
          intro h
          have : tail₂ = [] := by simpa using h
          subst this
          simp at hlen₂
        have hc1 : commCore R X tail₁ i₁ i₂ =
            leftProd (tail₁.reverse.map (permGenX R)) *
              (permGenX R i₂ * permGenX R i₁ - permGenX R i₁ * permGenX R i₂) := by
          simp only [commCore]
          rw [leftProd_append_of_ne_nil hne1 (by simp), leftProd_singleton]
        have hc2 : commCore R X tail₂ j₁ j₂ =
            leftProd (tail₂.reverse.map (permGenX R)) *
              (permGenX R j₂ * permGenX R j₁ - permGenX R j₁ * permGenX R j₂) := by
          simp only [commCore]
          rw [leftProd_append_of_ne_nil hne2 (by simp), leftProd_singleton]
        have hpull_pow : ∀ (a b : ℕ) (ws : List (FreePermAlgebra R (X ⊕ Fin 2)))
            (c : FreePermAlgebra R (X ⊕ Fin 2)),
            ws ≠ [] → mulPowLeft p a (mulPowLeft q b (leftProd ws * c)) =
              leftProd (List.replicate a p ++ List.replicate b q ++ ws) * c := by
          intro a b ws c hws
          have hqb : mulPowLeft q b (leftProd ws * c) =
              leftProd (List.replicate b q ++ ws) * c := by
            induction b with
            | zero => simp
            | succ b ih =>
              rw [mulPowLeft_succ, ih, ← mul_assoc, List.replicate_succ, List.cons_append,
                leftProd_cons_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hws)]
          rw [hqb]
          induction a with
          | zero => simp
          | succ a ih =>
            rw [mulPowLeft_succ, ih, ← mul_assoc, List.replicate_succ, List.cons_append,
              List.cons_append, leftProd_cons_of_ne_nil p
                (List.append_ne_nil_of_right_ne_nil (List.replicate a p ++ List.replicate b q) hws)]
        rw [hc1, hc2, hpull_pow _ _ _ _ hne1, hpull_pow _ _ _ _ hne2,
          mutation_mul_left, mutation_commutator_left,
          mul_neg, neg_eq_zero,
          mul_assoc q _ _, mul_assoc (leftProd _) _ _,
          IsPermRing.commutator_mul_eq_zero, mul_zero, mul_zero, mul_zero]
      rw [hzero, toMutation_zero]
      exact Submodule.zero_mem _

/-- Every element of $P_{p,q}(X)$ is an $R$-linear combination of elements of the set $B$. -/
theorem freeSpecialPermMutation_le_span_basis :
    (freeSpecialPermMutation R X).toSubmodule ≤ mutationBasisSpan R X := by
  let S : NonUnitalSubalgebra R (MutationAlg (permGenP R X) (permGenQ R X)) :=
    { carrier := mutationBasisSpan R X
      mul_mem' := by
        intro a b ha hb
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨idx₁, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨idx₂, rfl⟩
            exact permBasisElem_mul_mem_span R X idx₁ idx₂
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
          · intro r u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihu
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro u v _ _ ihu ihv; rw [add_mul]; exact Submodule.add_mem _ ihu ihv
        · intro r u _ ihu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ihu
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := fun r _ hx ↦ Submodule.smul_mem _ r hx }
  have hle : freeSpecialPermMutation R X ≤ S :=
    NonUnitalAlgebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact mem_mutationBasisSpan_b0 R X i)
  exact hle

/-- Equality of submodules: $P_{p,q}(X)$ coincides with the $R$-linear span of $B$. -/
theorem freeSpecialPermMutation_eq_span_basis :
    (freeSpecialPermMutation R X).toSubmodule = mutationBasisSpan R X := by
  apply le_antisymm (freeSpecialPermMutation_le_span_basis R X)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨idx, rfl⟩
  exact toMutation_permBasisElem_mem R X idx

end Spanning

end Papers.arxiv_2410_10823

