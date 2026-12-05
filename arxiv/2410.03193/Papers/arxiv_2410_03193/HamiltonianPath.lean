module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Decomposition
public import Papers.arxiv_2410_03193.WalkSplice

import Mathlib.Tactic

/-!
# Hamiltonian Paths in Horadam Cubes (Theorem 12)

This module formalizes Theorem 12 (`tm: Horadam_Hamiltonian_path`) from Section 8 of Luka
Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`), under standard Lean axioms, and exposes
canonical endpoint formulas, inductive walks, edge-containment lemmas, and prefix/suffix
decompositions used to construct Hamiltonian cycles in `HamiltonianCycle.lean`:

* canonical terminal vertices `hamStart` ($s_n$) and `hamEnd` ($t_n$) across all four parity
  classes of `(a, b)`, together with their uniform recurrences (`hamEnd_succ`, `hamStart_add_two`)
  and distinctness (`hamStart_ne_hamEnd`);
* the explicit inductive Hamiltonian walk `horadamHamWalk` from `hamEnd` to `hamStart`,
  establishing Theorem 12 (`hasHamiltonianPath_horadamCube`);
* edge-containment lemmas inside `k Π^{a,b}_{n+1}` (`mem_edges_horadamHamWalk_headSingle`),
  `0(a+l) Π^{a,b}_n` (`mem_edges_horadamHamWalk_headPair`), canonical edge preservation
  (`horadamCanonEdge_mem_edges_horadamHamWalk` for `2 ≤ a`), and contiguous `(a - 1) Π^{a,b}_{n+1}`
  prefix/suffix decompositions (`exists_prefix_horadamHamWalk_headLast_even`,
  `exists_suffix_horadamHamWalk_reverse_headLast_odd`).

## Main declarations

* `Papers.arxiv_2410_03193.hamStart`, `Papers.arxiv_2410_03193.hamEnd`
* `Papers.arxiv_2410_03193.horadamHamWalk`,
  `Papers.arxiv_2410_03193.horadamHamWalk_isHamiltonian`,
  `Papers.arxiv_2410_03193.hasHamiltonianPath_horadamCube`
* `Papers.arxiv_2410_03193.mem_edges_horadamHamWalk_headSingle`,
  `Papers.arxiv_2410_03193.mem_edges_horadamHamWalk_headPair`,
  `Papers.arxiv_2410_03193.horadamCanonEdge_mem_edges_horadamHamWalk`
* `Papers.arxiv_2410_03193.exists_prefix_horadamHamWalk_headLast_even`,
  `Papers.arxiv_2410_03193.exists_suffix_horadamHamWalk_reverse_headLast_odd`
* `Papers.arxiv_2410_03193.exists_isHamiltonian_walk_boxPower_pathGraph`,
  `Papers.arxiv_2410_03193.hasHamiltonianPath_horadamCube_zero_right`,
  `Papers.arxiv_2410_03193.isHamiltonian_horadamCube_even_zero`

## Source correspondence

Corresponds to Section 8, Theorem 12 and Figure
`\label{fig: Hamil_path_in_Pi_4^{2,3}}` (`main.tex`,
`arXiv:2410.03193v1`, lines 1009–1030).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Canonical Hamiltonian path endpoints -/

/-- Coordinate `i` of the canonical Hamiltonian path terminal vertex $s_n$ in $\Pi^{a,b}_n$. -/
def hamStartCoord (a b i : ℕ) : ℕ :=
  if a % 2 = 1 then
    if b % 2 = 0 then
      if i % 2 = 0 then 0 else a + b - 1
    else
      if i % 3 = 0 then 0 else if i % 3 = 1 then a + b - 1 else a - 1
  else
    if b % 2 = 0 then
      if i = 0 then 0 else if i = 1 then a + b - 1 else a - 1
    else
      if i % 2 = 0 then 0 else a + b - 1

/-- Definitional unfolding of `hamStartCoord`. -/
theorem hamStartCoord_def (a b i : ℕ) :
    hamStartCoord a b i =
      if a % 2 = 1 then
        if b % 2 = 0 then
          if i % 2 = 0 then 0 else a + b - 1
        else
          if i % 3 = 0 then 0 else if i % 3 = 1 then a + b - 1 else a - 1
      else
        if b % 2 = 0 then
          if i = 0 then 0 else if i = 1 then a + b - 1 else a - 1
        else
          if i % 2 = 0 then 0 else a + b - 1 := by
  rfl

/-- Coordinate `i` of the canonical Hamiltonian path initial vertex $t_n$ in $\Pi^{a,b}_n$. -/
def hamEndCoord (a b i : ℕ) : ℕ :=
  if a % 2 = 1 then
    if b % 2 = 0 then
      if i = 0 then a - 1 else if (i - 1) % 2 = 0 then 0 else a + b - 1
    else
      if i % 3 = 0 then a - 1 else if i % 3 = 1 then 0 else a + b - 1
  else
    a - 1

/-- Definitional unfolding of `hamEndCoord`. -/
theorem hamEndCoord_def (a b i : ℕ) :
    hamEndCoord a b i =
      if a % 2 = 1 then
        if b % 2 = 0 then
          if i = 0 then a - 1 else if (i - 1) % 2 = 0 then 0 else a + b - 1
        else
          if i % 3 = 0 then a - 1 else if i % 3 = 1 then 0 else a + b - 1
      else
        a - 1 := by
  rfl

private lemma isHoradamList_hamStartCoord {a b : ℕ} (n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsHoradamList a b (List.ofFn fun i : Fin n ↦ hamStartCoord a b i.val) := by
  rw [isHoradamList_ofFn_iff ha]
  refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
  · rw [hamStartCoord_def]
    split_ifs <;> omega
  · rw [hamStartCoord_def] at hle
    by_cases ha2 : a % 2 = 1 <;> by_cases hb2 : b % 2 = 0
    · simp only [ha2, hb2, ↓reduceIte] at hle
      by_cases hi2 : i.val % 2 = 0
      · simp only [hi2, ↓reduceIte] at hle; omega
      · refine ⟨⟨i.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
        rw [hamStartCoord_def]
        simp only [ha2, hb2, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · simp only [ha2, hb2, ↓reduceIte] at hle
      by_cases hi30 : i.val % 3 = 0
      · simp only [hi30, ↓reduceIte] at hle; omega
      · by_cases hi31 : i.val % 3 = 1
        · refine ⟨⟨i.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
          rw [hamStartCoord_def]
          simp only [ha2, hb2, ↓reduceIte]
          split_ifs <;> first | rfl | omega
        · split_ifs at hle; omega
    · simp only [ha2, hb2, ↓reduceIte] at hle
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte] at hle; omega
      · by_cases hi1 : i.val = 1
        · refine ⟨⟨0, by omega⟩, by dsimp only; omega, ?_⟩
          rw [hamStartCoord_def]
          simp only [ha2, hb2, ↓reduceIte]
        · split_ifs at hle; omega
    · simp only [ha2, hb2, ↓reduceIte] at hle
      by_cases hi2 : i.val % 2 = 0
      · simp only [hi2, ↓reduceIte] at hle; omega
      · refine ⟨⟨i.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
        rw [hamStartCoord_def]
        simp only [ha2, hb2, ↓reduceIte]
        split_ifs <;> first | rfl | omega

private lemma isHoradamList_hamEndCoord {a b : ℕ} (n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsHoradamList a b (List.ofFn fun i : Fin n ↦ hamEndCoord a b i.val) := by
  rw [isHoradamList_ofFn_iff ha]
  refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
  · rw [hamEndCoord_def]
    split_ifs <;> omega
  · rw [hamEndCoord_def] at hle
    by_cases ha2 : a % 2 = 1
    · by_cases hb2 : b % 2 = 0
      · simp only [ha2, hb2, ↓reduceIte] at hle
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte] at hle; omega
        · by_cases hi1 : (i.val - 1) % 2 = 0
          · split_ifs at hle; omega
          · refine ⟨⟨i.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
            rw [hamEndCoord_def]
            simp only [ha2, hb2, ↓reduceIte]
            split_ifs <;> first | rfl | omega
      · simp only [ha2, hb2, ↓reduceIte] at hle
        by_cases hi30 : i.val % 3 = 0
        · simp only [hi30, ↓reduceIte] at hle; omega
        · by_cases hi31 : i.val % 3 = 1
          · split_ifs at hle; omega
          · refine ⟨⟨i.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
            rw [hamEndCoord_def]
            simp only [ha2, hb2, ↓reduceIte]
            split_ifs <;> first | rfl | omega
    · simp only [ha2, ↓reduceIte] at hle
      omega

/-- Canonical terminal vertex $s_n \in \mathcal{S}^{a,b}_n$ of `horadamHamWalk`. -/
def hamStart (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : HoradamVertex a b n :=
  ⟨fun i ↦ hamStartCoord a b i.val, isHoradamList_hamStartCoord n ha hb⟩

/-- Definitional unfolding of `hamStart`. -/
theorem hamStart_def (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (hamStart a b n ha hb : Fin n → ℕ) = fun i ↦ hamStartCoord a b i.val := by
  rfl

/-- Coordinate evaluation of `hamStart`. -/
@[simp, grind =]
theorem hamStart_apply (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin n) :
    (hamStart a b n ha hb).1 i = hamStartCoord a b i.val := by
  rfl

/-- Canonical initial vertex $t_n \in \mathcal{S}^{a,b}_n$ of `horadamHamWalk`. -/
def hamEnd (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : HoradamVertex a b n :=
  ⟨fun i ↦ hamEndCoord a b i.val, isHoradamList_hamEndCoord n ha hb⟩

/-- Definitional unfolding of `hamEnd`. -/
theorem hamEnd_def (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (hamEnd a b n ha hb : Fin n → ℕ) = fun i ↦ hamEndCoord a b i.val := by
  rfl

/-- Coordinate evaluation of `hamEnd`. -/
@[simp, grind =]
theorem hamEnd_apply (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin n) :
    (hamEnd a b n ha hb).1 i = hamEndCoord a b i.val := by
  rfl

/-- At length `0`, `hamStart` equals `horadamVertexEmpty a b`. -/
theorem hamStart_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hamStart a b 0 ha hb = horadamVertexEmpty a b :=
  Subsingleton.elim _ _

/-- At length `0`, `hamEnd` equals `horadamVertexEmpty a b`. -/
theorem hamEnd_zero (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hamEnd a b 0 ha hb = horadamVertexEmpty a b :=
  Subsingleton.elim _ _

/-- At length `1`, `hamStart` is the vertex `0`. -/
theorem hamStart_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hamStart a b 1 ha hb = (horadamCubeOneIsoPathGraph a b).symm ⟨0, ha⟩ := by
  apply Subtype.ext; ext i; rw [Fin.eq_zero i]
  rw [hamStart_apply, horadamCubeOneIsoPathGraph_symm_apply, hamStartCoord_def]
  dsimp only
  simp only [Fin.val_zero]
  split_ifs <;> rfl

/-- At length `1`, `hamEnd` is the vertex `a - 1`. -/
theorem hamEnd_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hamEnd a b 1 ha hb = (horadamCubeOneIsoPathGraph a b).symm ⟨a - 1, by omega⟩ := by
  apply Subtype.ext; ext i; rw [Fin.eq_zero i]
  rw [hamEnd_apply, horadamCubeOneIsoPathGraph_symm_apply, hamEndCoord_def]
  dsimp only
  simp only [Fin.val_zero]
  split_ifs <;> rfl

/-- When `a` is even, every coordinate of `hamEnd` equals `a - 1`. -/
theorem hamEnd_even_apply {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha2 : a % 2 = 0) (i : Fin n) :
    (hamEnd a b n ha hb).1 i = a - 1 := by
  rw [hamEnd_apply, hamEndCoord_def]
  split_ifs <;> first | rfl | omega

/-- Uniform step recurrence for `hamEnd`: prepending `a - 1` to `hamEnd n` (when `a` is even) or
`hamStart n` (when `a` is odd). -/
theorem hamEnd_succ (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hamEnd a b (n + 1) ha hb =
      horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one)
        (if a % 2 = 0 then hamEnd a b n ha hb else hamStart a b n ha hb) := by
  apply Subtype.ext; ext i
  rw [horadamVertexConsSingle_apply]
  by_cases ha2 : a % 2 = 0
  · simp only [ha2, ↓reduceIte]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero, hamEnd_apply, hamEndCoord_def]
      split_ifs <;> rfl
    · simp only [Fin.cons_succ, Fin.val_succ, hamEnd_apply, hamEndCoord_def]
      split_ifs <;> first | rfl | omega
  · simp only [ha2, ↓reduceIte]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero, hamEnd_apply, hamEndCoord_def]
      split_ifs <;> rfl
    · simp only [Fin.cons_succ, Fin.val_succ, hamEnd_apply, hamStart_apply, hamEndCoord_def,
        hamStartCoord_def]
      split_ifs <;> first | contradiction | rfl | omega

/-- Uniform step recurrence for `hamStart` at `n + 2`: prepending `0(a + b - 1)` to `hamEnd n`
when `a % 2 = b % 2` and to `hamStart n` otherwise. -/
theorem hamStart_add_two (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hamStart a b (n + 2) ha hb =
      horadamVertexConsPair (Nat.le_add_right a (b - 1)) (by omega)
        (if a % 2 = b % 2 then hamEnd a b n ha hb else hamStart a b n ha hb) := by
  apply Subtype.ext; ext i
  rw [horadamVertexConsPair_apply]
  by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0
  · have hsame : a % 2 = b % 2 := ha2.trans hb2.symm
    simp only [hsame, ↓reduceIte]
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero, hamStart_apply, hamStartCoord_def]
      split_ifs <;> rfl
    · simp only [Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero, hamStart_apply,
        hamStartCoord_def]
      split_ifs <;> first | contradiction | omega
    · simp only [Fin.cons_succ, Fin.val_succ, hamStart_apply, hamEnd_apply, hamStartCoord_def,
        hamEndCoord_def]
      split_ifs <;> first | contradiction | rfl | omega
  · have hdiff : ¬a % 2 = b % 2 := by omega
    simp only [hdiff, ↓reduceIte]
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero, hamStart_apply, hamStartCoord_def]
      split_ifs <;> rfl
    · simp only [Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero, hamStart_apply,
        hamStartCoord_def]
      split_ifs <;> first | contradiction | omega
    · simp only [Fin.cons_succ, Fin.val_succ, hamStart_apply, hamStartCoord_def]
      split_ifs <;> first | rfl | omega
  · have hdiff : ¬a % 2 = b % 2 := by omega
    simp only [hdiff, ↓reduceIte]
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero, hamStart_apply, hamStartCoord_def]
      split_ifs <;> rfl
    · simp only [Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero, hamStart_apply,
        hamStartCoord_def]
      split_ifs <;> first | contradiction | omega
    · simp only [Fin.cons_succ, Fin.val_succ, hamStart_apply, hamStartCoord_def]
      split_ifs <;> first | rfl | omega
  · have hsame : a % 2 = b % 2 := by omega
    simp only [hsame, ↓reduceIte]
    refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero, hamStart_apply, hamStartCoord_def]
      split_ifs <;> rfl
    · simp only [Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero, hamStart_apply,
        hamStartCoord_def]
      split_ifs <;> first | contradiction | omega
    · simp only [Fin.cons_succ, Fin.val_succ, hamStart_apply, hamEnd_apply, hamStartCoord_def,
        hamEndCoord_def]
      split_ifs <;> first | rfl | omega

/-- The canonical endpoints `hamStart` and `hamEnd` are distinct whenever `2 ≤ n` or `2 ≤ a`
(and `1 ≤ n`). -/
theorem hamStart_ne_hamEnd {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (h : 2 ≤ n ∨ 2 ≤ a) :
    hamStart a b n ha hb ≠ hamEnd a b n ha hb := by
  intro heq
  rcases h with hn2 | ha2
  · by_cases ha_even : a % 2 = 0
    · have h0 := congrArg (fun v : HoradamVertex a b n ↦ v.1 ⟨0, hn⟩) heq
      simp only [hamStart_apply, hamEnd_apply, hamStartCoord_def, hamEndCoord_def] at h0
      split_ifs at h0 <;> omega
    · have h1 := congrArg (fun v : HoradamVertex a b n ↦ v.1 ⟨1, hn2⟩) heq
      simp only [hamStart_apply, hamEnd_apply, hamStartCoord_def, hamEndCoord_def] at h1
      split_ifs at h1 <;> omega
  · have h0 := congrArg (fun v : HoradamVertex a b n ↦ v.1 ⟨0, hn⟩) heq
    simp only [hamStart_apply, hamEnd_apply, hamStartCoord_def, hamEndCoord_def] at h0
    split_ifs at h0 <;> omega

/-! ### 2. Inductive Hamiltonian walk construction and Theorem 12 -/

/-- Orient a Hamiltonian walk `p₁` in `horadamCube a b (m + 1)` for row `a - 1` of the
downward snake (`p₁` when `a` is even, `p₁.reverse` when `a` is odd). -/
def hamSliceWalk₁ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p₁ : (horadamCube a b (m + 1)).Walk (hamEnd a b (m + 1) ha hb) (hamStart a b (m + 1) ha hb)) :
    (horadamCube a b (m + 1)).Walk
      (if a % 2 = 0 then hamEnd a b (m + 1) ha hb else hamStart a b (m + 1) ha hb)
      (if a % 2 = 0 then hamStart a b (m + 1) ha hb else hamEnd a b (m + 1) ha hb) :=
  if h : a % 2 = 0 then
    p₁.copy (by simp [h]) (by simp [h])
  else
    p₁.reverse.copy (by simp [h]) (by simp [h])

/-- Definitional unfolding of `hamSliceWalk₁`. -/
theorem hamSliceWalk₁_def {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p₁ : (horadamCube a b (m + 1)).Walk (hamEnd a b (m + 1) ha hb) (hamStart a b (m + 1) ha hb)) :
    hamSliceWalk₁ ha hb p₁ =
      if h : a % 2 = 0 then
        p₁.copy (by simp [h]) (by simp [h])
      else
        p₁.reverse.copy (by simp [h]) (by simp [h]) := by
  rfl

private lemma isHamiltonian_hamSliceWalk₁ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p₁ : (horadamCube a b (m + 1)).Walk
      (hamEnd a b (m + 1) ha hb) (hamStart a b (m + 1) ha hb)}
    (hp₁ : p₁.IsHamiltonian) : (hamSliceWalk₁ ha hb p₁).IsHamiltonian := by
  dsimp only [hamSliceWalk₁]
  split_ifs
  · rw [Walk.isHamiltonian_copy]; exact hp₁
  · rw [Walk.isHamiltonian_copy]; exact hp₁.reverse

/-- Orient a Hamiltonian walk `p₀` in `horadamCube a b m` for pair block `0 a`
(`p₀` when `a` is even, `p₀.reverse` when `a` is odd). -/
def hamSliceWalk₀ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p₀ : (horadamCube a b m).Walk (hamEnd a b m ha hb) (hamStart a b m ha hb)) :
    (horadamCube a b m).Walk
      (if a % 2 = 0 then hamEnd a b m ha hb else hamStart a b m ha hb)
      (if a % 2 = 0 then hamStart a b m ha hb else hamEnd a b m ha hb) :=
  if h : a % 2 = 0 then
    p₀.copy (by simp [h]) (by simp [h])
  else
    p₀.reverse.copy (by simp [h]) (by simp [h])

/-- Definitional unfolding of `hamSliceWalk₀`. -/
theorem hamSliceWalk₀_def {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p₀ : (horadamCube a b m).Walk (hamEnd a b m ha hb) (hamStart a b m ha hb)) :
    hamSliceWalk₀ ha hb p₀ =
      if h : a % 2 = 0 then
        p₀.copy (by simp [h]) (by simp [h])
      else
        p₀.reverse.copy (by simp [h]) (by simp [h]) := by
  rfl

private lemma isHamiltonian_hamSliceWalk₀ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p₀ : (horadamCube a b m).Walk (hamEnd a b m ha hb) (hamStart a b m ha hb)}
    (hp₀ : p₀.IsHamiltonian) : (hamSliceWalk₀ ha hb p₀).IsHamiltonian := by
  dsimp only [hamSliceWalk₀]
  split_ifs
  · rw [Walk.isHamiltonian_copy]; exact hp₀
  · rw [Walk.isHamiltonian_copy]; exact hp₀.reverse

private lemma snakeEnd_hamSlice₁ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    snakeEnd
      (if a % 2 = 0 then hamEnd a b (m + 1) ha hb else hamStart a b (m + 1) ha hb)
      (if a % 2 = 0 then hamStart a b (m + 1) ha hb else hamEnd a b (m + 1) ha hb) (a - 1) =
      hamEnd a b (m + 1) ha hb := by
  by_cases h : a % 2 = 0
  · rw [snakeEnd_odd _ _ (by omega)]; split_ifs; rfl
  · rw [snakeEnd_even _ _ (by omega)]; split_ifs; rfl

private lemma snakeEnd_hamSlice₀ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    snakeEnd
      (if a % 2 = 0 then hamEnd a b m ha hb else hamStart a b m ha hb)
      (if a % 2 = 0 then hamStart a b m ha hb else hamEnd a b m ha hb) (b - 1) =
      if a % 2 = b % 2 then hamEnd a b m ha hb else hamStart a b m ha hb := by
  by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0
  · rw [snakeEnd_odd _ _ (by omega)]; split_ifs <;> first | rfl | omega
  · rw [snakeEnd_even _ _ (by omega)]; split_ifs <;> first | rfl | omega
  · rw [snakeEnd_odd _ _ (by omega)]; split_ifs <;> first | rfl | omega
  · rw [snakeEnd_even _ _ (by omega)]; split_ifs <;> first | rfl | omega

private lemma hamStep_start₁ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (horadamHeadSingleProdEmb a b m).toHom
      (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩,
        if a % 2 = 0 then hamEnd a b (m + 1) ha hb else hamStart a b (m + 1) ha hb) =
      hamEnd a b (m + 2) ha hb := by
  change horadamHeadSingleProdEmb a b m _ = _
  rw [horadamHeadSingleProdEmb_apply]
  conv_rhs => rw [hamEnd_succ]

private lemma hamStep_adj {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (horadamCube a b (m + 2)).Adj
      ((horadamHeadSingleProdEmb a b m).toHom
        (⟨0, ha⟩,
          snakeEnd
            (if a % 2 = 0 then hamEnd a b (m + 1) ha hb else hamStart a b (m + 1) ha hb)
            (if a % 2 = 0 then hamStart a b (m + 1) ha hb else hamEnd a b (m + 1) ha hb)
            (a - 1)))
      ((horadamHeadPairProdEmb a b m).toHom
        (⟨0, hb⟩, if a % 2 = 0 then hamEnd a b m ha hb else hamStart a b m ha hb)) := by
  change (horadamCube a b (m + 2)).Adj (horadamHeadSingleProdEmb a b m _)
    (horadamHeadPairProdEmb a b m _)
  rw [horadamHeadSingleProdEmb_apply, horadamHeadPairProdEmb_apply,
    horadamCube_consSingle_adj_consPair_iff ha hb]
  refine ⟨rfl, rfl, ?_⟩
  rw [snakeEnd_hamSlice₁, hamEnd_succ]

private lemma hamStep_end₀ {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (horadamHeadPairProdEmb a b m).toHom
      (⟨b - 1, Nat.sub_lt hb zero_lt_one⟩,
        snakeEnd
          (if a % 2 = 0 then hamEnd a b m ha hb else hamStart a b m ha hb)
          (if a % 2 = 0 then hamStart a b m ha hb else hamEnd a b m ha hb) (b - 1)) =
      hamStart a b (m + 2) ha hb := by
  change horadamHeadPairProdEmb a b m _ = _
  rw [horadamHeadPairProdEmb_apply, snakeEnd_hamSlice₀, hamStart_add_two]

/-- Inductive step combining a downward snake on `P_a □ Π^{a,b}_{m+1}` and an upward snake on
`P_b □ Π^{a,b}_m` into a walk from `hamEnd (m + 2)` to `hamStart (m + 2)`. -/
def horadamHamStep {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p₁ : (horadamCube a b (m + 1)).Walk (hamEnd a b (m + 1) ha hb) (hamStart a b (m + 1) ha hb))
    (p₀ : (horadamCube a b m).Walk (hamEnd a b m ha hb) (hamStart a b m ha hb)) :
    (horadamCube a b (m + 2)).Walk (hamEnd a b (m + 2) ha hb) (hamStart a b (m + 2) ha hb) :=
  let s₁ := boxProdPathSnakeDown (hamSliceWalk₁ ha hb p₁) ha
  let s₀ := boxProdPathSnake (hamSliceWalk₀ ha hb p₀) hb
  ((s₁.map (horadamHeadSingleProdEmb a b m).toHom).append
    (Walk.cons (hamStep_adj ha hb) (s₀.map (horadamHeadPairProdEmb a b m).toHom))).copy
    (hamStep_start₁ ha hb) (hamStep_end₀ ha hb)

private lemma isHamiltonian_horadamHamStep {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p₁ : (horadamCube a b (m + 1)).Walk (hamEnd a b (m + 1) ha hb) (hamStart a b (m + 1) ha hb)}
    {p₀ : (horadamCube a b m).Walk (hamEnd a b m ha hb) (hamStart a b m ha hb)}
    (hp₁ : p₁.IsHamiltonian) (hp₀ : p₀.IsHamiltonian) :
    (horadamHamStep ha hb p₁ p₀).IsHamiltonian := by
  dsimp only [horadamHamStep]
  rw [Walk.isHamiltonian_copy]
  refine isHamiltonian_append_of_embeddings
    (horadamHeadSingleProdEmb a b m) (horadamHeadPairProdEmb a b m) ?_ ?_
    (isHamiltonian_boxProdPathSnakeDown (isHamiltonian_hamSliceWalk₁ ha hb hp₁) ha)
    (isHamiltonian_boxProdPathSnake (isHamiltonian_hamSliceWalk₀ ha hb hp₀) hb)
    (hamStep_adj ha hb)
  · intro x y hxy
    have h' := congrArg (horadamVertexDecompEquiv a b m) hxy
    rw [horadamHeadSingleProdEmb_apply, horadamHeadPairProdEmb_apply,
      horadamVertexDecompEquiv_apply_consSingle, horadamVertexDecompEquiv_apply_consPair] at h'
    exact Sum.inl_ne_inr h'
  · intro z
    rcases horadamVertex_exists_cons a b m z with ⟨x, w, rfl⟩ | ⟨y, w, rfl⟩
    · exact Or.inl ⟨(x, w), horadamHeadSingleProdEmb_apply a b m x w⟩
    · exact Or.inr ⟨(y, w), horadamHeadPairProdEmb_apply a b m y w⟩

/-- Explicit inductive Hamiltonian walk in `horadamCube a b n` from `hamEnd` to `hamStart`,
defined for all `n : ℕ` whenever `1 ≤ a` and `1 ≤ b`. -/
def horadamHamWalk (a b : ℕ) : ∀ (n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b),
    (horadamCube a b n).Walk (hamEnd a b n ha hb) (hamStart a b n ha hb)
  | 0, ha, hb => Walk.nil.copy (hamEnd_zero a b ha hb).symm (hamStart_zero a b ha hb).symm
  | 1, ha, hb =>
    ((pathGraphDownWalk a ha).map (horadamCubeOneIsoPathGraph a b).symm.toHom).copy
      (hamEnd_one a b ha hb).symm (hamStart_one a b ha hb).symm
  | m + 2, ha, hb =>
    horadamHamStep ha hb (horadamHamWalk a b (m + 1) ha hb) (horadamHamWalk a b m ha hb)

/-- Unfolding of `horadamHamWalk` at `n = 1`. -/
theorem horadamHamWalk_one (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    horadamHamWalk a b 1 ha hb =
      ((pathGraphDownWalk a ha).map (horadamCubeOneIsoPathGraph a b).symm.toHom).copy
        (hamEnd_one a b ha hb).symm (hamStart_one a b ha hb).symm := by
  rfl

/-- Inductive unfolding of `horadamHamWalk` at `n = m + 2`. -/
theorem horadamHamWalk_add_two (a b m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    horadamHamWalk a b (m + 2) ha hb =
      horadamHamStep ha hb (horadamHamWalk a b (m + 1) ha hb) (horadamHamWalk a b m ha hb) := by
  rfl

/-- Every `horadamHamWalk a b n ha hb` is a Hamiltonian path in `horadamCube a b n`. -/
theorem horadamHamWalk_isHamiltonian (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (horadamHamWalk a b n ha hb).IsHamiltonian := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [horadamHamWalk, Walk.isHamiltonian_copy]
    exact Walk.IsHamiltonian.of_subsingleton
  | one =>
    rw [horadamHamWalk, Walk.isHamiltonian_copy]
    exact (isHamiltonian_pathGraphDownWalk a ha).map (horadamCubeOneIsoPathGraph a b).symm.bijective
  | more m ih0 ih1 =>
    rw [horadamHamWalk_add_two]
    exact isHamiltonian_horadamHamStep ha hb ih1 ih0

/-- Every `horadamHamWalk a b n ha hb` is a simple path. -/
theorem horadamHamWalk_isPath (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (horadamHamWalk a b n ha hb).IsPath :=
  (horadamHamWalk_isHamiltonian a b n ha hb).isPath

/-- **Theorem 12**: For all $a, b, n \ge 1$, the Horadam cube $\Pi^{a,b}_n$ contains a
Hamiltonian path. -/
theorem hasHamiltonianPath_horadamCube {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (_hn : 1 ≤ n) :
    (horadamCube a b n).HasHamiltonianPath :=
  ⟨hamEnd a b n ha hb, hamStart a b n ha hb, horadamHamWalk a b n ha hb,
    horadamHamWalk_isHamiltonian a b n ha hb⟩

/-! ### 3. Cardinality and walk-length bounds -/

/-- When `a` and `b` are odd, $\Pi^{a,b}_2$ has an even number of vertices (`a^2 + b`). -/
theorem horadamCount_two_even {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    horadamCount a b 2 % 2 = 0 := by
  rw [horadamCount_add_two, horadamCount_one, horadamCount_zero, mul_one]
  have ha2 : (a * a) % 2 = 1 := by
    rw [Nat.mul_mod, ha]
  omega

/-- When `a` and `b` are odd, `Fintype.card (HoradamVertex a b 2)` is even. -/
theorem card_horadamVertex_two_even {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    Fintype.card (HoradamVertex a b 2) % 2 = 0 := by
  rw [card_horadamVertex]
  exact horadamCount_two_even ha hb

/-- When `1 ≤ a`, `1 ≤ b`, and `2 ≤ n`, `horadamCount a b n` is at least `2`. -/
theorem two_le_horadamCount {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    2 ≤ horadamCount a b n := by
  match n with
  | 0 | 1 => omega
  | m + 2 =>
    rw [horadamCount_add_two]
    have h1 := horadamCount_pos ha b (m + 1)
    have h0 := horadamCount_pos ha b m
    have hmul1 : 1 ≤ a * horadamCount a b (m + 1) := Nat.mul_pos ha h1
    have hmul0 : 1 ≤ b * horadamCount a b m := Nat.mul_pos hb h0
    omega

/-- When `1 ≤ a`, `1 ≤ b`, and `3 ≤ n`, `horadamCount a b n` is at least `3`. -/
theorem three_le_horadamCount {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 3 ≤ n) :
    3 ≤ horadamCount a b n := by
  match n with
  | 0 | 1 | 2 => omega
  | m + 3 =>
    rw [horadamCount_add_two]
    have h1 := two_le_horadamCount ha hb (by omega : 2 ≤ m + 1 + 1)
    have h0 := horadamCount_pos ha b (m + 1)
    have hmul1 : 2 ≤ a * horadamCount a b (m + 1 + 1) := by
      calc
        2 = 1 * 2 := (one_mul 2).symm
        _ ≤ a * horadamCount a b (m + 1 + 1) := Nat.mul_le_mul ha h1
    have hmul0 : 1 ≤ b * horadamCount a b (m + 1) := Nat.mul_pos hb h0
    omega

/-- When `1 ≤ a`, `1 ≤ b`, and `2 ≤ n`, `horadamHamWalk` has length at least `1`. -/
theorem one_le_length_horadamHamWalk {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    1 ≤ (horadamHamWalk a b n ha hb).length := by
  rw [(horadamHamWalk_isHamiltonian a b n ha hb).length_eq, card_horadamVertex]
  have h2 := two_le_horadamCount ha hb hn
  omega

/-- When `1 ≤ a`, `1 ≤ b`, and `3 ≤ n`, `horadamHamWalk` has length at least `2`. -/
theorem two_le_length_horadamHamWalk {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 3 ≤ n) :
    2 ≤ (horadamHamWalk a b n ha hb).length := by
  rw [(horadamHamWalk_isHamiltonian a b n ha hb).length_eq, card_horadamVertex]
  have h3 := three_le_horadamCount ha hb hn
  omega

/-! ### 4. Structural edge-containment and prefix/suffix lemmas -/

/-- Every edge `s(i, i + 1)` (`i + 1 < a`) belongs to `horadamHamWalk a b 1 ha hb`. -/
theorem mem_edges_horadamHamWalk_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {i : ℕ}
    (hi : i + 1 < a) :
    Sym2.map (horadamCubeOneIsoPathGraph a b).symm.toHom s(⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈
      (horadamHamWalk a b 1 ha hb).edges := by
  rw [horadamHamWalk_one, Walk.edges_copy]
  exact mem_edges_map_of_mem _ (mem_edges_pathGraphDownWalk ha hi)

/-- Every edge of `horadamHamWalk a b (m + 1) ha hb` embedded into slice `k : Fin a` belongs to
`horadamHamWalk a b (m + 2) ha hb`. -/
theorem mem_edges_horadamHamWalk_headSingle {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : Fin a)
    {e : Sym2 (HoradamVertex a b (m + 1))}
    (he : e ∈ (horadamHamWalk a b (m + 1) ha hb).edges) :
    Sym2.map (horadamHeadSingleEmb k).toHom e ∈ (horadamHamWalk a b (m + 2) ha hb).edges := by
  rw [horadamHamWalk_add_two]
  dsimp only [horadamHamStep]
  rw [Walk.edges_copy]
  refine mem_edges_append_cons_left _ ?_
  have he_slice : e ∈ (hamSliceWalk₁ ha hb (horadamHamWalk a b (m + 1) ha hb)).edges := by
    dsimp only [hamSliceWalk₁]
    split_ifs
    · rw [Walk.edges_copy]; exact he
    · rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]; exact he
  have hbox := mem_edges_boxProdPathSnakeDown
    (hamSliceWalk₁ ha hb (horadamHamWalk a b (m + 1) ha hb)) ha k he_slice
  have hmap := mem_edges_map_of_mem (horadamHeadSingleProdEmb a b m).toHom hbox
  rw [Sym2.map_map] at hmap
  have hcomp :
      ((horadamHeadSingleProdEmb a b m).toHom ∘
          ((pathGraph a).boxProdRight (horadamCube a b (m + 1)) k)) =
        (horadamHeadSingleEmb k).toHom := by
    funext w
    change horadamHeadSingleProdEmb a b m (k, w) = horadamHeadSingleEmb k w
    rw [horadamHeadSingleProdEmb_apply, horadamHeadSingleEmb_apply]
  rwa [hcomp] at hmap

/-- Every edge of `horadamHamWalk a b m ha hb` embedded into pair slice `0(a + l)` (`l : Fin b`)
belongs to `horadamHamWalk a b (m + 2) ha hb`. -/
theorem mem_edges_horadamHamWalk_headPair {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (l : Fin b)
    {e : Sym2 (HoradamVertex a b m)}
    (he : e ∈ (horadamHamWalk a b m ha hb).edges) :
    Sym2.map (horadamHeadPairEmb l).toHom e ∈ (horadamHamWalk a b (m + 2) ha hb).edges := by
  rw [horadamHamWalk_add_two]
  dsimp only [horadamHamStep]
  rw [Walk.edges_copy]
  refine mem_edges_append_cons_right _ ?_
  have he_slice : e ∈ (hamSliceWalk₀ ha hb (horadamHamWalk a b m ha hb)).edges := by
    dsimp only [hamSliceWalk₀]
    split_ifs
    · rw [Walk.edges_copy]; exact he
    · rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]; exact he
  have hbox := mem_edges_boxProdPathSnake
    (hamSliceWalk₀ ha hb (horadamHamWalk a b m ha hb)) hb l he_slice
  have hmap := mem_edges_map_of_mem (horadamHeadPairProdEmb a b m).toHom hbox
  rw [Sym2.map_map] at hmap
  have hcomp :
      ((horadamHeadPairProdEmb a b m).toHom ∘
          ((pathGraph b).boxProdRight (horadamCube a b m) l)) =
        (horadamHeadPairEmb l).toHom := by
    funext w
    change horadamHeadPairProdEmb a b m (l, w) = horadamHeadPairEmb l w
    rw [horadamHeadPairProdEmb_apply, horadamHeadPairEmb_apply]
  rwa [hcomp] at hmap

/-- Embedded edges of `horadamHamWalk` in `0 (a - 1) Π_m` belong to `horadamHamWalk (m + 3)`. -/
theorem mem_edges_horadamHamWalk_headZero_headLast {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {e : Sym2 (HoradamVertex a b (m + 1))}
    (he : e ∈ (horadamHamWalk a b (m + 1) ha hb).edges) :
    Sym2.map ((horadamHeadSingleEmb (⟨0, ha⟩ : Fin a)).toHom.comp
        (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom) e ∈
      (horadamHamWalk a b (m + 3) ha hb).edges := by
  have hcomp :
      ((horadamHeadSingleEmb (⟨0, ha⟩ : Fin a)).toHom.comp
          (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom :
        HoradamVertex a b (m + 1) → HoradamVertex a b (m + 3)) =
        (horadamHeadSingleEmb ⟨0, ha⟩).toHom ∘
          (horadamHeadSingleEmb ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩).toHom := rfl
  rw [hcomp, ← Sym2.map_map]
  exact mem_edges_horadamHamWalk_headSingle ha hb ⟨0, ha⟩
    (mem_edges_horadamHamWalk_headSingle ha hb ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ he)

/-- Embedded edges of `horadamHamWalk` in `0 0 (a - 1) Π_m` belong to `horadamHamWalk (m + 4)`. -/
theorem mem_edges_horadamHamWalk_headZero_headZero_headLast {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {e : Sym2 (HoradamVertex a b (m + 1))}
    (he : e ∈ (horadamHamWalk a b (m + 1) ha hb).edges) :
    Sym2.map ((horadamHeadSingleEmb (⟨0, ha⟩ : Fin a)).toHom.comp
        ((horadamHeadSingleEmb (⟨0, ha⟩ : Fin a)).toHom.comp
          (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom)) e ∈
      (horadamHamWalk a b (m + 4) ha hb).edges := by
  have hcomp :
      ((horadamHeadSingleEmb (⟨0, ha⟩ : Fin a)).toHom.comp
          ((horadamHeadSingleEmb (⟨0, ha⟩ : Fin a)).toHom.comp
            (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom) :
        HoradamVertex a b (m + 1) → HoradamVertex a b (m + 4)) =
        (horadamHeadSingleEmb ⟨0, ha⟩).toHom ∘
          ((horadamHeadSingleEmb (⟨0, ha⟩ : Fin a)).toHom.comp
            (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom) := rfl
  rw [hcomp, ← Sym2.map_map]
  exact mem_edges_horadamHamWalk_headSingle ha hb ⟨0, ha⟩
    (mem_edges_horadamHamWalk_headZero_headLast ha hb he)

/-- All-`(a - 1)` Horadam vertex $(a - 1)^n$ in $\Pi^{a,b}_n$. -/
def horadamAllLast (a b n : ℕ) (ha : 1 ≤ a) : HoradamVertex a b n :=
  ⟨fun _ ↦ a - 1, by
    rw [isHoradamList_ofFn_iff ha]
    exact ⟨fun _ ↦ by omega, fun _ h ↦ by omega⟩⟩

/-- Coordinate evaluation of `horadamAllLast`. -/
@[simp, grind =]
theorem horadamAllLast_apply (a b n : ℕ) (ha : 1 ≤ a) (i : Fin n) :
    (horadamAllLast a b n ha).1 i = a - 1 := by
  rfl

/-- Prepending `a - 1` to `horadamAllLast a b (n + 1) ha` yields
`horadamAllLast a b (n + 2) ha`. -/
theorem horadamHeadSingleEmb_last_horadamAllLast (a b n : ℕ) (ha : 1 ≤ a) :
    horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)
        (horadamAllLast a b (n + 1) ha) =
      horadamAllLast a b (n + 2) ha := by
  apply Subtype.ext; ext i
  rw [horadamHeadSingleEmb_apply, horadamVertexConsSingle_apply]
  refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Horadam vertex $(a - 1)^{n-1}(a - 2)$ in $\Pi^{a,b}_n$, defined when `2 ≤ a` and `1 ≤ n`. -/
def horadamAllLastFlip (a b n : ℕ) (ha : 2 ≤ a) (hn : 1 ≤ n) : HoradamVertex a b n :=
  ⟨fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then a - 2 else a - 1, by
    rw [isHoradamList_ofFn_iff (by omega : 1 ≤ a)]
    refine ⟨fun _ ↦ ?_, fun _ h ↦ ?_⟩ <;> split_ifs at * <;> omega⟩

/-- Coordinate evaluation of `horadamAllLastFlip`. -/
@[simp, grind =]
theorem horadamAllLastFlip_apply (a b n : ℕ) (ha : 2 ≤ a) (hn : 1 ≤ n) (i : Fin n) :
    (horadamAllLastFlip a b n ha hn).1 i = if i.val + 1 = n then a - 2 else a - 1 := by
  dsimp only [horadamAllLastFlip]
  split_ifs with h1 h2
  · rfl
  · exfalso; apply h2; have := congrArg Fin.val h1; dsimp only at this; omega
  · exfalso; apply h1; apply Fin.ext; dsimp only; omega
  · rfl

/-- Prepending `a - 1` to `horadamAllLastFlip a b (n + 1) ha` yields
`horadamAllLastFlip a b (n + 2) ha`. -/
theorem horadamHeadSingleEmb_last_horadamAllLastFlip (a b n : ℕ) (ha : 2 ≤ a) :
    horadamHeadSingleEmb (⟨a - 1, by omega⟩ : Fin a)
        (horadamAllLastFlip a b (n + 1) ha (Nat.succ_pos n)) =
      horadamAllLastFlip a b (n + 2) ha (Nat.succ_pos (n + 1)) := by
  apply Subtype.ext; ext i
  rw [horadamHeadSingleEmb_apply, horadamVertexConsSingle_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero, horadamAllLastFlip_apply, Fin.val_zero]
    split_ifs <;> rfl
  · simp only [Fin.cons_succ, horadamAllLastFlip_apply, Fin.val_succ]
    split_ifs with h1 h2 <;> first | rfl | omega

/-- Canonical edge $s((a - 1)^n, (a - 1)^{n-1}(a - 2))$ in $\Pi^{a,b}_n$ when `2 ≤ a`, `1 ≤ n`. -/
def horadamCanonEdge (a b n : ℕ) (ha : 2 ≤ a) (hn : 1 ≤ n) : Sym2 (HoradamVertex a b n) :=
  s(horadamAllLast a b n (by omega), horadamAllLastFlip a b n ha hn)

/-- Definitional unfolding of `horadamCanonEdge`. -/
theorem horadamCanonEdge_def (a b n : ℕ) (ha : 2 ≤ a) (hn : 1 ≤ n) :
    horadamCanonEdge a b n ha hn =
      s(horadamAllLast a b n (by omega), horadamAllLastFlip a b n ha hn) := by
  rfl

/-- When `2 ≤ a` and `1 ≤ n`, `horadamCanonEdge a b n ha hn` belongs to `horadamHamWalk`. -/
theorem horadamCanonEdge_mem_edges_horadamHamWalk {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    ∀ {n : ℕ} (hn : 1 ≤ n),
      horadamCanonEdge a b n ha hn ∈ (horadamHamWalk a b n (by omega) hb).edges
  | 0, hn => by omega
  | 1, _ => by
    rw [horadamHamWalk, Walk.edges_copy]
    have hmem := mem_edges_pathGraphDownWalk (by omega : 1 ≤ a) (i := a - 2) (by omega)
    have hmap := mem_edges_map_of_mem (horadamCubeOneIsoPathGraph a b).symm.toHom hmem
    rw [Sym2.map_mk] at hmap
    rw [horadamCanonEdge_def]
    convert hmap using 1
    rw [Sym2.eq_iff]
    right
    refine ⟨?_, ?_⟩
    · apply Subtype.ext; ext i; rw [Fin.eq_zero i]
      rw [horadamAllLast_apply]
      change _ = ((horadamCubeOneIsoPathGraph a b).symm ⟨a - 2 + 1, _⟩).1 0
      rw [horadamCubeOneIsoPathGraph_symm_apply]
      dsimp only; omega
    · apply Subtype.ext; ext i; rw [Fin.eq_zero i]
      rw [horadamAllLastFlip_apply]
      change _ = ((horadamCubeOneIsoPathGraph a b).symm ⟨a - 2, _⟩).1 0
      rw [horadamCubeOneIsoPathGraph_symm_apply]
      dsimp only
      split_ifs with h <;> omega
  | m + 2, _ => by
    have ih := horadamCanonEdge_mem_edges_horadamHamWalk ha hb (by omega : 1 ≤ m + 1)
    have hstep := mem_edges_horadamHamWalk_headSingle (by omega : 1 ≤ a) hb
      (⟨a - 1, by omega⟩ : Fin a) ih
    rw [horadamCanonEdge_def] at hstep ⊢
    rw [Sym2.map_mk] at hstep
    have hcongr :
        s(horadamAllLast a b (m + 2) (by omega),
            horadamAllLastFlip a b (m + 2) ha (Nat.succ_pos (m + 1))) =
          s((horadamHeadSingleEmb (⟨a - 1, by omega⟩ : Fin a)).toHom
              (horadamAllLast a b (m + 1) (by omega)),
            (horadamHeadSingleEmb (⟨a - 1, by omega⟩ : Fin a)).toHom
              (horadamAllLastFlip a b (m + 1) ha (Nat.succ_pos m))) := by
      change s(_, _) = s(horadamHeadSingleEmb _ _, horadamHeadSingleEmb _ _)
      rw [horadamHeadSingleEmb_last_horadamAllLast a b m (by omega),
        horadamHeadSingleEmb_last_horadamAllLastFlip a b m ha]
    rwa [hcongr]

/-- When `a` is even, `(horadamHamWalk a b (m + 2) ha hb)` begins with
`(horadamHamWalk a b (m + 1) ha hb)` embedded into `(a - 1) Π^{a,b}_{m+1}`. -/
theorem exists_prefix_horadamHamWalk_headLast_even {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha2 : a % 2 = 0) :
    ∃ rest : (horadamCube a b (m + 2)).Walk
        (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)
          (hamStart a b (m + 1) ha hb))
        (hamStart a b (m + 2) ha hb),
      horadamHamWalk a b (m + 2) ha hb =
        (((horadamHamWalk a b (m + 1) ha hb).map
            (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom).copy
          (by
            change horadamHeadSingleEmb _ (hamEnd a b (m + 1) ha hb) = hamEnd a b (m + 2) ha hb
            rw [horadamHeadSingleEmb_apply]
            conv_rhs => rw [hamEnd_succ]
            simp [ha2])
          rfl).append rest := by
  let p₁ := horadamHamWalk a b (m + 1) ha hb
  let p₀ := horadamHamWalk a b m ha hb
  let klast : Fin a := ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩
  obtain ⟨w₂, hw₂⟩ := exists_prefix_boxProdPathSnakeDown_last_row
    (isHamiltonian_hamSliceWalk₁ ha hb (horadamHamWalk_isHamiltonian a b (m + 1) ha hb)).isPath ha
  have hs_eq : (⟨a - 1, by omega⟩,
      if a % 2 = 0 then hamStart a b (m + 1) ha hb else hamEnd a b (m + 1) ha hb) =
      (klast, hamStart a b (m + 1) ha hb) := by
    simp [klast, ha2]
  have hmid_supp :
      (((hamSliceWalk₁ ha hb p₁).boxProdRight (pathGraph a) klast).map
          (horadamHeadSingleProdEmb a b m).toHom).support =
        (p₁.map (horadamHeadSingleEmb klast).toHom).support := by
    have hbox_supp :
        ((hamSliceWalk₁ ha hb p₁).boxProdRight (pathGraph a) klast).support =
          (hamSliceWalk₁ ha hb p₁).support.map (Prod.mk klast) :=
      Walk.support_map _ _
    have hsupp : (hamSliceWalk₁ ha hb p₁).support = p₁.support := by
      dsimp only [hamSliceWalk₁]
      split_ifs
      rw [Walk.support_copy]
    rw [Walk.support_map, Walk.support_map, hbox_supp, hsupp, List.map_map]
    congr 1
    funext w
    change horadamHeadSingleProdEmb a b m (klast, w) = horadamHeadSingleEmb klast w
    rw [horadamHeadSingleProdEmb_apply, horadamHeadSingleEmb_apply]
  let w₁_rest : (horadamCube a b (m + 2)).Walk
      (horadamHeadSingleEmb klast (hamStart a b (m + 1) ha hb))
      (hamStart a b (m + 2) ha hb) :=
    (((w₂.copy hs_eq rfl).map (horadamHeadSingleProdEmb a b m).toHom).append
      (Walk.cons (hamStep_adj ha hb)
        ((boxProdPathSnake (hamSliceWalk₀ ha hb p₀) hb).map
          (horadamHeadPairProdEmb a b m).toHom))).copy
      (by
        change horadamHeadSingleProdEmb a b m (klast, hamStart a b (m + 1) ha hb) = _
        rw [horadamHeadSingleProdEmb_apply, horadamHeadSingleEmb_apply])
      (hamStep_end₀ ha hb)
  have hw₂_supp : ((w₂.copy hs_eq rfl).map (horadamHeadSingleProdEmb a b m).toHom).support =
      (w₂.map (horadamHeadSingleProdEmb a b m).toHom).support := by
    rw [Walk.support_map, Walk.support_copy, Walk.support_map]
  refine ⟨w₁_rest, ?_⟩
  apply Walk.ext_support
  rw [horadamHamWalk_add_two]
  dsimp only [horadamHamStep]
  rw [Walk.support_copy, Walk.support_append, hw₂, Walk.map_append, Walk.support_append,
    hmid_supp, Walk.support_append, Walk.support_copy]
  dsimp only [w₁_rest]
  rw [Walk.support_copy, Walk.support_append, hw₂_supp,
    List.tail_append_of_ne_nil (Walk.support_ne_nil _), List.append_assoc]

/-- When `a` is even, `(horadamHamWalk a b (m + 2) ha hb).reverse` ends with
`(horadamHamWalk a b (m + 1) ha hb).reverse` embedded into `(a - 1) Π^{a,b}_{m+1}`. -/
theorem exists_suffix_horadamHamWalk_reverse_headLast_even {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha2 : a % 2 = 0) :
    ∃ rest : (horadamCube a b (m + 2)).Walk
        (hamStart a b (m + 2) ha hb)
        (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)
          (hamStart a b (m + 1) ha hb)),
      (horadamHamWalk a b (m + 2) ha hb).reverse =
        rest.append
          ((((horadamHamWalk a b (m + 1) ha hb).reverse.map
              (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom)).copy
            rfl
            (by
              change horadamHeadSingleEmb _ (hamEnd a b (m + 1) ha hb) = hamEnd a b (m + 2) ha hb
              rw [horadamHeadSingleEmb_apply]
              conv_rhs => rw [hamEnd_succ]
              simp [ha2])) := by
  obtain ⟨rest, hrest⟩ := exists_prefix_horadamHamWalk_headLast_even (m := m) ha hb ha2
  refine ⟨rest.reverse, ?_⟩
  rw [hrest, Walk.reverse_append, Walk.reverse_copy, Walk.reverse_map]

/-- When `a` is odd, `(horadamHamWalk a b (m + 2) ha hb).reverse` ends with
`horadamHamWalk a b (m + 1) ha hb` embedded into `(a - 1) Π^{a,b}_{m+1}`. -/
theorem exists_suffix_horadamHamWalk_reverse_headLast_odd {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha2 : a % 2 = 1) :
    ∃ rest : (horadamCube a b (m + 2)).Walk
        (hamStart a b (m + 2) ha hb)
        (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)
          (hamEnd a b (m + 1) ha hb)),
      (horadamHamWalk a b (m + 2) ha hb).reverse =
        rest.append
          (((horadamHamWalk a b (m + 1) ha hb).map
              (horadamHeadSingleEmb (⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ : Fin a)).toHom).copy
            rfl
            (by
              change horadamHeadSingleEmb _ (hamStart a b (m + 1) ha hb) =
                hamEnd a b (m + 2) ha hb
              rw [horadamHeadSingleEmb_apply]
              conv_rhs => rw [hamEnd_succ]
              split_ifs with h
              · omega
              · rfl)) := by
  let p₁ := horadamHamWalk a b (m + 1) ha hb
  let p₀ := horadamHamWalk a b m ha hb
  let klast : Fin a := ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩
  obtain ⟨w₂, hw₂⟩ := exists_prefix_boxProdPathSnakeDown_last_row
    (isHamiltonian_hamSliceWalk₁ ha hb (horadamHamWalk_isHamiltonian a b (m + 1) ha hb)).isPath ha
  have ha_ne0 : a % 2 ≠ 0 := by omega
  have hs_eq : (⟨a - 1, by omega⟩,
      if a % 2 = 0 then hamStart a b (m + 1) ha hb else hamEnd a b (m + 1) ha hb) =
      (klast, hamEnd a b (m + 1) ha hb) := by
    simp [klast, ha_ne0]
  have hmid_rev :
      ((((hamSliceWalk₁ ha hb p₁).boxProdRight (pathGraph a) klast).map
          (horadamHeadSingleProdEmb a b m).toHom).reverse).support =
        (p₁.map (horadamHeadSingleEmb klast).toHom).support := by
    have hbox_supp :
        ((hamSliceWalk₁ ha hb p₁).boxProdRight (pathGraph a) klast).support =
          (hamSliceWalk₁ ha hb p₁).support.map (Prod.mk klast) :=
      Walk.support_map _ _
    have hsupp : (hamSliceWalk₁ ha hb p₁).support.reverse = p₁.support := by
      dsimp only [hamSliceWalk₁]
      split_ifs with h
      · exact absurd h ha_ne0
      · rw [Walk.support_copy, Walk.support_reverse, List.reverse_reverse]
    rw [Walk.support_reverse, Walk.support_map, Walk.support_map, hbox_supp, List.map_map,
      ← List.map_reverse, hsupp]
    congr 1
    funext w
    change horadamHeadSingleProdEmb a b m (klast, w) = horadamHeadSingleEmb klast w
    rw [horadamHeadSingleProdEmb_apply, horadamHeadSingleEmb_apply]
  let rest : (horadamCube a b (m + 2)).Walk (hamStart a b (m + 2) ha hb)
      (horadamHeadSingleEmb klast (hamEnd a b (m + 1) ha hb)) :=
    (((w₂.copy hs_eq rfl).map (horadamHeadSingleProdEmb a b m).toHom).append
      (Walk.cons (hamStep_adj ha hb)
        ((boxProdPathSnake (hamSliceWalk₀ ha hb p₀) hb).map
          (horadamHeadPairProdEmb a b m).toHom))).reverse.copy
      (hamStep_end₀ ha hb)
      (by
        change horadamHeadSingleProdEmb a b m (klast, hamEnd a b (m + 1) ha hb) = _
        rw [horadamHeadSingleProdEmb_apply, horadamHeadSingleEmb_apply])
  have hrest_supp :
      rest.support =
        (((w₂.map (horadamHeadSingleProdEmb a b m).toHom).append
          (Walk.cons (hamStep_adj ha hb)
            ((boxProdPathSnake (hamSliceWalk₀ ha hb p₀) hb).map
              (horadamHeadPairProdEmb a b m).toHom))).reverse).support := by
    dsimp only [rest]
    simp only [Walk.support_copy, Walk.support_reverse, Walk.support_append, Walk.support_map]
  refine ⟨rest, ?_⟩
  apply Walk.ext_support
  rw [horadamHamWalk_add_two]
  dsimp only [horadamHamStep]
  rw [Walk.reverse_copy, Walk.support_copy, hw₂, Walk.map_append, ← Walk.append_assoc,
    Walk.reverse_append, Walk.support_append, hmid_rev, Walk.support_append, hrest_supp,
    Walk.support_copy]

/-! ### 5. Box-power Hamiltonian walks and `b = 0` cases -/

private def boxPowerSuccIso {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    boxPower (m + 1) G ≃g G □ boxPower m G where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv p := Prod.ext rfl (funext fun _ ↦ rfl)
  map_rel_iff' {f g} := by
    change (G □ boxPower m G).Adj (f 0, fun i ↦ f i.succ) (g 0, fun i ↦ g i.succ) ↔
      (boxPower (m + 1) G).Adj f g
    simp only [boxProd_adj, boxPower_adj]
    constructor
    · rintro (⟨h0, htail⟩ | ⟨⟨i, hi, hj⟩, h0⟩)
      · refine ⟨0, h0, fun j hne ↦ ?_⟩
        cases j using Fin.cases with
        | zero => exact absurd rfl hne
        | succ j' => exact congrFun htail j'
      · refine ⟨i.succ, hi, fun j hne ↦ ?_⟩
        cases j using Fin.cases with
        | zero => exact h0
        | succ j' => exact hj j' (fun h ↦ hne (congrArg Fin.succ h))
    · rintro ⟨i, hi, hj⟩
      cases i using Fin.cases with
      | zero => exact Or.inl ⟨hi, funext fun j ↦ hj j.succ (Fin.succ_ne_zero j)⟩
      | succ i' =>
        exact Or.inr ⟨⟨i', hi, fun j hne ↦ hj j.succ (fun h ↦ hne (Fin.succ_inj.mp h))⟩,
          hj 0 (Fin.succ_ne_zero i').symm⟩

/-- Every positive box power `(pathGraph a) □ ... □ (pathGraph a)` (`2 ≤ a`, `m + 1 ≥ 1`) admits a
Hamiltonian path with distinct endpoints. -/
theorem exists_isHamiltonian_walk_boxPower_pathGraph (a m : ℕ) (ha2 : 2 ≤ a) :
    ∃ (u v : Fin (m + 1) → Fin a) (p : (boxPower (m + 1) (pathGraph a)).Walk u v),
      p.IsHamiltonian ∧ u ≠ v := by
  have ha1 : 1 ≤ a := by omega
  induction m with
  | zero =>
    let e := (boxPowerOneIso (pathGraph a)).symm
    let p₀ := pathGraphHamWalk a ha1
    refine ⟨e ⟨0, ha1⟩, e ⟨a - 1, by omega⟩, p₀.map e.toHom,
      (isHamiltonian_pathGraphHamWalk a ha1).map e.bijective, fun h ↦ ?_⟩
    have h0 := congrArg (fun f : Fin 1 → Fin a ↦ (f 0).val) h
    change (e ⟨0, ha1⟩ 0).val = (e ⟨a - 1, by omega⟩ 0).val at h0
    dsimp [e] at h0
    omega
  | succ m ih =>
    obtain ⟨u', v', p', hp', _⟩ := ih
    let q := boxProdPathSnake p' ha1
    have hq : q.IsHamiltonian := isHamiltonian_boxProdPathSnake hp' ha1
    let e := (boxPowerSuccIso (pathGraph a) (m + 1)).symm
    refine ⟨e (⟨0, ha1⟩, u'), e (⟨a - 1, by omega⟩, snakeEnd u' v' (a - 1)), q.map e.toHom,
      hq.map e.bijective, fun h ↦ ?_⟩
    have h0 := congrArg (fun f : Fin (m + 2) → Fin a ↦ (f 0).val) h
    change (e (⟨0, ha1⟩, u') 0).val =
      (e (⟨a - 1, by omega⟩, snakeEnd u' v' (a - 1)) 0).val at h0
    dsimp [e, boxPowerSuccIso] at h0
    simp only [Fin.cons_zero] at h0
    omega

/-- For `1 ≤ a` and `b = 0`, every Horadam cube $\Pi^{a,0}_n \simeq_g P_a^{\square n}$ contains a
Hamiltonian path. -/
theorem hasHamiltonianPath_horadamCube_zero_right {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (horadamCube a 0 n).HasHamiltonianPath := by
  by_cases ha2 : 2 ≤ a
  · cases n with
    | zero => exact ⟨default, default, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩
    | succ m =>
      obtain ⟨u, v, p, hp, _⟩ := exists_isHamiltonian_walk_boxPower_pathGraph a m ha2
      exact (Iso.hasHamiltonianPath_iff (horadamCubeZeroIsoBoxPower a (m + 1))).mpr
        ⟨u, v, p, hp⟩
  · have ha1 : a = 1 := by omega
    subst ha1
    have hcard : Fintype.card (HoradamVertex 1 0 n) = 1 := by
      rw [card_horadamVertex]
      induction n using Nat.twoStepInduction with
      | zero => simp
      | one => simp [horadamCount_one]
      | more m ih0 ih1 => simp [horadamCount_add_two, ih1]
    have : Subsingleton (HoradamVertex 1 0 n) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨horadamVertexZero 1 0 n le_rfl, horadamVertexZero 1 0 n le_rfl, Walk.nil,
      Walk.IsHamiltonian.of_subsingleton⟩

/-- When `a` is even with `2 ≤ a`, `b = 0`, and `2 ≤ n`, the Horadam cube
$\Pi^{a,0}_n \simeq_g P_a^{\square n}$ is Hamiltonian. -/
theorem isHamiltonian_horadamCube_even_zero {a n : ℕ} (ha : Even a) (ha2 : 2 ≤ a) (hn : 2 ≤ n) :
    (horadamCube a 0 n).IsHamiltonian := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨u, v, p, hp, hne⟩ := exists_isHamiltonian_walk_boxPower_pathGraph a m ha2
  have hc := isHamiltonianCycle_boxProdEvenCycle hp hne a ha2 (Nat.even_iff.mp ha)
  let e : (pathGraph a □ boxPower (m + 1) (pathGraph a)) ≃g horadamCube a 0 (m + 2) :=
    (boxPowerSuccIso (pathGraph a) (m + 1)).symm.trans (horadamCubeZeroIsoBoxPower a (m + 2)).symm
  have hcy :
      ((boxProdEvenCycle p hne a ha2 (Nat.even_iff.mp ha)).map e.toHom).IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hc.isCycle.map e.injective, fun z ↦ ?_⟩
    rw [Walk.support_map, List.mem_map]
    exact ⟨e.symm z, hc.mem_support (e.symm z), e.apply_symm_apply z⟩
  exact hcy.isHamiltonian

end Papers.arxiv_2410_03193
