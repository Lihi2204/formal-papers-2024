module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2408_02424.LatticePaths

/-!
# Type-$B$ Integer Partitions and Linear Board Tilings

This module formalizes the partition and linear board tiling interpretations of Mahonian numbers
of type $B$ from Section 3.4
and their weight-preserving bijections from Section 4.2 of
Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`):

- **Type-$B$ integer partitions** (`TypeBPartition n k`, $\mathcal{P}r_{n, k}$): multisets of `k`
  parts in `{1, ..., n}` where each part `j` has multiplicity at most `2 * j - 1`, bridged
  canonically to Mathlib's `Nat.Partition` via `typeBPartitionEquivNatPartition`, weighted by
  `partitionWeight`, and placed in weight-preserving bijection with `TypeBLatticePath n k` via
  `typeBLatticePathEquivPartition` (Theorem `\label{thib2}`:
  `card_typeBPartition_eq_typeBMahonian`).
- **Type-$B$ linear board tilings** (`TileColor`, `TypeBTiling n k`, $\mathcal{T}^B_{n, k}$):
  colorings of an `(n + k) × 1` board by `n` green tiles and `k` orange tiles with no orange tile
  before the first green tile and at most `2 * j - 1` orange tiles preceded by `j` green tiles,
  proved equivalent to the contiguous-orange-run condition `IsTypeBTilingByRuns`
  (`isTypeBTiling_iff_runs`), weighted by `tilingWeight`, and placed in weight-preserving bijection
  with `TypeBLatticePath n k` via `typeBLatticePathEquivTiling` (Theorem `\label{thib3}`:
  `card_typeBTiling_eq_typeBMahonian`).
- Concrete witnesses `figFgrPath`, `figFgrPartition`, and `figTqqTiling` verifying Figures
  `\label{fgr}`, and `\label{tqq}`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`):
- Section 3.4 (`\label{fc}`, lines 786–855): `TypeBPartition`,
  `partitionWeight`, `typeBPartitionEquivNatPartition`, `typeBLatticePathEquivPartition`,
  `card_typeBPartition_eq_typeBMahonian`, `figFgrPath`, `figFgrPartition`, `figFgr_spec`.
- Section 3.4 (`\label{thib3}`, lines 859–916): `TileColor`, `greenLeftCount`,
  `IsTypeBTiling`, `IsTypeBTilingByRuns`, `isTypeBTiling_iff_runs`, `TypeBTiling`, `tilingWeight`,
  `typeBLatticePathEquivTiling`, `card_typeBTiling_eq_typeBMahonian`, `figTqqTiling`,
  `figTqqTiling_spec`.
- Section 4.2 weight-enumerator bridges (lines 1118–1240):
  `partitionWeight_typeBLatticePathEquivPartition`, `tilingWeight_typeBLatticePathEquivTiling`,
  `sum_typeBPartition_weight`, `sum_typeBTiling_weight`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_02424

/-! ### 1. Type-$B$ Partitions (`TypeBPartition`, $\mathcal{P}r_{n, k}$) -/

/-- The set `𝒫r_{n, k}` of integer partitions into `k` positive parts at most `n` in which each
part `j` appears with multiplicity at most `2 * j - 1`. -/
abbrev TypeBPartition (n k : ℕ) :=
  {lam : Multiset ℕ //
    lam.card = k ∧ (∀ j ∈ lam, 1 ≤ j ∧ j ≤ n) ∧ (∀ j, lam.count j ≤ 2 * j - 1)}

/-- Sum-of-parts weight `|λ|` of a type `B` partition `λ ∈ 𝒫r_{n, k}`. -/
@[expose] def partitionWeight {n k : ℕ} (lam : TypeBPartition n k) : ℕ :=
  lam.1.sum

theorem partitionWeight_def {n k : ℕ} (lam : TypeBPartition n k) :
    partitionWeight lam = lam.1.sum := by rfl

/-- Canonical equivalence between `TypeBPartition n k` and dependent pairs `(m, p)` where
`p : Nat.Partition m` is a Mathlib integer partition into `k` parts at most `n` with multiplicity
at most `2 * j - 1` for each part `j`. -/
def typeBPartitionEquivNatPartition (n k : ℕ) :
    TypeBPartition n k ≃
      (m : ℕ) ×
        {p : Nat.Partition m //
          p.parts.card = k ∧ (∀ j ∈ p.parts, j ≤ n) ∧ (∀ j, p.parts.count j ≤ 2 * j - 1)} where
  toFun lam :=
    ⟨lam.1.sum,
      ⟨⟨lam.1, fun {i} hi ↦ (lam.2.2.1 i hi).1, rfl⟩,
        lam.2.1, fun j hj ↦ (lam.2.2.1 j hj).2, lam.2.2.2⟩⟩
  invFun mp :=
    ⟨mp.2.1.parts, mp.2.2.1,
      fun j hj ↦ ⟨mp.2.1.parts_pos hj, mp.2.2.2.1 j hj⟩, mp.2.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_, ⟨⟨parts, parts_pos, rfl⟩, hp⟩⟩
    rfl

@[simp]
theorem typeBPartitionEquivNatPartition_fst {n k : ℕ} (lam : TypeBPartition n k) :
    (typeBPartitionEquivNatPartition n k lam).1 = partitionWeight lam := by rfl

@[simp]
theorem typeBPartitionEquivNatPartition_parts {n k : ℕ} (lam : TypeBPartition n k) :
    (typeBPartitionEquivNatPartition n k lam).2.1.parts = lam.1 := by rfl

@[simp]
theorem typeBPartitionEquivNatPartition_symm_val {n k : ℕ}
    (mp :
      (m : ℕ) ×
        {p : Nat.Partition m //
          p.parts.card = k ∧ (∀ j ∈ p.parts, j ≤ n) ∧ (∀ j, p.parts.count j ≤ 2 * j - 1)}) :
    ((typeBPartitionEquivNatPartition n k).symm mp).1 = mp.2.1.parts := by rfl

private theorem count_sum_replicate_succ {n : ℕ} (c : Fin n → ℕ) (m : ℕ) :
    (∑ j : Fin n, Multiset.replicate (c j) (j.1 + 1)).count m =
      if h : 1 ≤ m ∧ m ≤ n then c ⟨m - 1, by omega⟩ else 0 := by
  rw [Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · have hm : m - 1 + 1 = m := by omega
      simp [hm]
    · intro j _ hj
      have hne : j.1 + 1 ≠ m := by
        intro heq
        apply hj
        ext
        dsimp
        omega
      simp [Multiset.count_replicate, hne]
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.1 + 1 ≠ m := by omega
    simp [Multiset.count_replicate, hne]

private theorem multiset_eq_sum_replicate_of_mem_Icc {n : ℕ} {s : Multiset ℕ}
    (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ n) :
    (∑ j : Fin n, Multiset.replicate (s.count (j.1 + 1)) (j.1 + 1)) = s := by
  ext m
  rw [count_sum_replicate_succ]
  split_ifs with hm
  · have hm' : m - 1 + 1 = m := by omega
    simp [hm']
  · symm
    rw [Multiset.count_eq_zero]
    intro hmem
    exact hm (hs m hmem)

/-- Equivalence between `TypeBPartition n k` and bounded multiplicity vectors
`{v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k}`. -/
def typeBPartitionEquivVec (n k : ℕ) :
    TypeBPartition n k ≃ {v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k} where
  toFun lam :=
    ⟨fun j ↦ ⟨lam.1.count (j.1 + 1), by
        have h := lam.2.2.2 (j.1 + 1)
        omega⟩,
      by
        have hrep := multiset_eq_sum_replicate_of_mem_Icc lam.2.2.1
        have hcard := congrArg Multiset.card hrep
        simpa [lam.2.1] using hcard⟩
  invFun v :=
    ⟨∑ j : Fin n, Multiset.replicate (v.1 j).1 (j.1 + 1), by
      refine ⟨?_, ?_, ?_⟩
      · simpa using v.2
      · intro m hm
        rw [Multiset.mem_sum] at hm
        rcases hm with ⟨j, _, hj⟩
        rw [Multiset.mem_replicate] at hj
        rcases hj with ⟨_, rfl⟩
        exact ⟨by omega, by omega⟩
      · intro m
        rw [count_sum_replicate_succ]
        split_ifs with hm
        · have hv : (v.1 ⟨m - 1, by omega⟩).1 < 2 * (m - 1) + 2 := (v.1 ⟨m - 1, by omega⟩).2
          omega
        · omega⟩
  left_inv lam := Subtype.ext (multiset_eq_sum_replicate_of_mem_Icc lam.2.2.1)
  right_inv v := by
    ext j
    dsimp
    rw [count_sum_replicate_succ]
    have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨by omega, by omega⟩
    simp [hj]

@[simp]
theorem typeBPartitionEquivVec_apply_val {n k : ℕ} (lam : TypeBPartition n k) (j : Fin n) :
    ((typeBPartitionEquivVec n k lam).1 j).1 = lam.1.count (j.1 + 1) := by rfl

@[simp]
theorem typeBPartitionEquivVec_symm_val {n k : ℕ}
    (v : {v : (j : Fin n) → Fin (2 * j.1 + 2) // ∑ j, (v j).1 = k}) :
    ((typeBPartitionEquivVec n k).symm v).1 =
      ∑ j : Fin n, Multiset.replicate (v.1 j).1 (j.1 + 1) := by rfl

/-- Finite enumeration of `TypeBPartition n k` via its multiplicity-vector equivalence. -/
scoped instance instFintypeTypeBPartition (n k : ℕ) : Fintype (TypeBPartition n k) :=
  Fintype.ofEquiv _ (typeBPartitionEquivVec n k).symm

/-- Weight-preserving equivalence between `TypeBLatticePath n k` (`𝒫^B_{n, k}`) and
`TypeBPartition n k` (`𝒫r_{n, k}`), associating to each vertical level `j + 1` the part `j + 1`
repeated `P.northCountAt (j + 1)` times. -/
@[expose] def typeBLatticePathEquivPartition (n k : ℕ) :
    TypeBLatticePath n k ≃ TypeBPartition n k :=
  (typeBLatticePathEquivVec n k).trans (typeBPartitionEquivVec n k).symm

@[simp]
theorem count_typeBLatticePathEquivPartition_succ {n k : ℕ} (P : TypeBLatticePath n k)
    (j : Fin n) :
    (typeBLatticePathEquivPartition n k P).1.count (j.1 + 1) = P.1.northCountAt (j.1 + 1) := by
  simp only [typeBLatticePathEquivPartition, Equiv.trans_apply, typeBPartitionEquivVec_symm_val,
    typeBLatticePathEquivVec_apply_val]
  rw [count_sum_replicate_succ]
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n := ⟨by omega, by omega⟩
  simp [hj]

@[simp]
theorem northCountAt_typeBLatticePathEquivPartition_symm_succ {n k : ℕ}
    (lam : TypeBPartition n k) (j : Fin n) :
    ((typeBLatticePathEquivPartition n k).symm lam).1.northCountAt (j.1 + 1) =
      lam.1.count (j.1 + 1) := by
  simp [typeBLatticePathEquivPartition]

/-- The path-to-partition equivalence `typeBLatticePathEquivPartition` preserves weights:
`partitionWeight (typeBLatticePathEquivPartition n k P) = P.1.weight`. -/
@[simp]
theorem partitionWeight_typeBLatticePathEquivPartition {n k : ℕ} (P : TypeBLatticePath n k) :
    partitionWeight (typeBLatticePathEquivPartition n k P) = P.1.weight := by
  rw [partitionWeight, P.1.weight_eq_sum]
  simp only [typeBLatticePathEquivPartition, Equiv.trans_apply, typeBPartitionEquivVec_symm_val,
    typeBLatticePathEquivVec_apply_val, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-! ### 2. Type-$B$ Tilings (`TileColor` & `TypeBTiling`, $\mathcal{T}^B_{n, k}$) -/

/-- Colors of unit squares in a linear board tiling: `.green` (corresponding to an East step) and
`.orange` (corresponding to a North step). -/
inductive TileColor
  | green
  | orange
  deriving DecidableEq, Repr

/-- Finite enumeration of the two board tile colors `.green` and `.orange`. -/
instance instFintypeTileColor : Fintype TileColor where
  elems := {.green, .orange}
  complete c := by cases c <;> simp

/-- Convert a lattice-path unit step to its corresponding tile color (`.east ↦ .green`,
`.north ↦ .orange`). -/
@[expose] def NEStep.toTileColor : NEStep → TileColor
  | .east => .green
  | .north => .orange

/-- Convert a tile color to its corresponding lattice-path unit step (`.green ↦ .east`,
`.orange ↦ .north`). -/
@[expose] def TileColor.toNEStep : TileColor → NEStep
  | .green => .east
  | .orange => .north

@[simp]
theorem NEStep.toNEStep_toTileColor (s : NEStep) : s.toTileColor.toNEStep = s := by
  cases s <;> rfl

@[simp]
theorem TileColor.toTileColor_toNEStep (c : TileColor) : c.toNEStep.toTileColor = c := by
  cases c <;> rfl

/-- Number of green squares strictly to the left of square `i` in a board tiling `T`. -/
@[expose] def greenLeftCount {m : ℕ} (T : Fin m → TileColor) (i : Fin m) : ℕ :=
  #{r : Fin m | r < i ∧ T r = .green}

theorem greenLeftCount_def {m : ℕ} (T : Fin m → TileColor) (i : Fin m) :
    greenLeftCount T i = #{r : Fin m | r < i ∧ T r = .green} := by rfl

theorem greenLeftCount_mono {m : ℕ} (T : Fin m → TileColor) {i₁ i₂ : Fin m} (h : i₁ ≤ i₂) :
    greenLeftCount T i₁ ≤ greenLeftCount T i₂ := by
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact ⟨lt_of_lt_of_le hr.1 h, hr.2⟩

theorem greenLeftCount_le_card_green {m : ℕ} (T : Fin m → TileColor) (i : Fin m) :
    greenLeftCount T i ≤ #{r : Fin m | T r = .green} := by
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact hr.2

/-- Defining predicate for `𝒯^B_{n, k}`: `n` green tiles, `k` orange tiles, zero orange tiles with
`0` green tiles to their left, and at most `2 * j + 1` orange tiles having `j + 1` green tiles to
their left for each `j : Fin n`. -/
@[expose] def IsTypeBTiling (n k : ℕ) (T : Fin (n + k) → TileColor) : Prop :=
  #{i | T i = .green} = n ∧
    #{i | T i = .orange} = k ∧
    #{i | T i = .orange ∧ greenLeftCount T i = 0} = 0 ∧
    ∀ j : Fin n, #{i | T i = .orange ∧ greenLeftCount T i = j.1 + 1} ≤ 2 * j.1 + 1

@[simp, grind =]
theorem isTypeBTiling_iff (n k : ℕ) (T : Fin (n + k) → TileColor) :
    IsTypeBTiling n k T ↔
      #{i | T i = .green} = n ∧
        #{i | T i = .orange} = k ∧
        #{i | T i = .orange ∧ greenLeftCount T i = 0} = 0 ∧
        ∀ j : Fin n, #{i | T i = .orange ∧ greenLeftCount T i = j.1 + 1} ≤ 2 * j.1 + 1 := by
  rfl

/-- Decidability of `IsTypeBTiling n k`. -/
instance instDecidablePredIsTypeBTiling (n k : ℕ) : DecidablePred (IsTypeBTiling n k) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Contiguous-orange-run characterization of `𝒯^B_{n, k}`: `T` uses `n` green squares and `k`
orange squares, every orange square has at least one green square before it, and every contiguous
run of `L` successive orange squares starting at position `a` (`a + L ≤ n + k`) preceded by `g ≥ 1`
green squares has length `L ≤ 2 * g - 1`. -/
def IsTypeBTilingByRuns (n k : ℕ) (T : Fin (n + k) → TileColor) : Prop :=
  #{i | T i = .green} = n ∧
    #{i | T i = .orange} = k ∧
    (∀ i : Fin (n + k), T i = .orange → 1 ≤ greenLeftCount T i) ∧
    ∀ a L : ℕ, (haL : a + L ≤ n + k) →
      (∀ t : Fin L, T ⟨a + t.1, by omega⟩ = .orange) →
      ∀ g : ℕ, g = #{r : Fin (n + k) | r.1 < a ∧ T r = .green} → 1 ≤ g → L ≤ 2 * g - 1

private theorem greenLeftCount_eq_of_orange_run {m a L : ℕ} {T : Fin m → TileColor}
    (haL : a + L ≤ m) (horg : ∀ t : Fin L, T ⟨a + t.1, by omega⟩ = .orange) (t : Fin L) :
    greenLeftCount T ⟨a + t.1, by omega⟩ = #{r : Fin m | r.1 < a ∧ T r = .green} := by
  rw [greenLeftCount]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  constructor
  · rintro ⟨hrt, hgr⟩
    refine ⟨?_, hgr⟩
    by_contra! har
    have hlt : r.1 - a < L := by omega
    have ho := horg ⟨r.1 - a, hlt⟩
    have heq : (⟨a + (r.1 - a), by omega⟩ : Fin m) = r := by
      ext
      dsimp
      omega
    rw [heq] at ho
    rw [hgr] at ho
    cases ho
  · rintro ⟨hra, hgr⟩
    exact ⟨Nat.lt_of_lt_of_le hra (Nat.le_add_right a t.1), hgr⟩

private theorem orange_of_between_same_greenLeftCount {m : ℕ} {T : Fin m → TileColor}
    {i₁ i₂ r : Fin m} (h1 : i₁ ≤ r) (h2 : r < i₂)
    (heq : greenLeftCount T i₁ = greenLeftCount T i₂) :
    T r = .orange ∧ greenLeftCount T r = greenLeftCount T i₁ := by
  have hle₁ := greenLeftCount_mono T h1
  have hle₂ := greenLeftCount_mono T (le_of_lt h2)
  have hgr_eq : greenLeftCount T r = greenLeftCount T i₁ := by omega
  refine ⟨?_, hgr_eq⟩
  cases hTr : T r with
  | orange => rfl
  | green =>
    exfalso
    have hsub :
        Finset.univ.filter (fun s : Fin m ↦ s < i₁ ∧ T s = .green) ⊂
          Finset.univ.filter (fun s : Fin m ↦ s < i₂ ∧ T s = .green) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨lt_of_lt_of_le hs.1 (le_trans h1 (le_of_lt h2)), hs.2⟩
      · intro hset
        have hr_mem : r ∈ Finset.univ.filter (fun s : Fin m ↦ s < i₂ ∧ T s = .green) := by
          simp [h2, hTr]
        rw [← hset] at hr_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem
        exact not_lt_of_ge h1 hr_mem.1
    have hlt : greenLeftCount T i₁ < greenLeftCount T i₂ := Finset.card_lt_card hsub
    exact (ne_of_lt hlt) heq

/-- Equivalence between `IsTypeBTiling n k T` and the contiguous-orange-run condition
`IsTypeBTilingByRuns n k T`. -/
theorem isTypeBTiling_iff_runs (n k : ℕ) (T : Fin (n + k) → TileColor) :
    IsTypeBTiling n k T ↔ IsTypeBTilingByRuns n k T := by
  constructor
  · rintro ⟨hgreen, horange, hzero, hbound⟩
    refine ⟨hgreen, horange, ?_, ?_⟩
    · intro i hi
      by_contra! h0
      have h0' : greenLeftCount T i = 0 := by omega
      have hmem : i ∈ Finset.univ.filter
          (fun r : Fin (n + k) ↦ T r = .orange ∧ greenLeftCount T r = 0) := by
        simp [hi, h0']
      rw [Finset.card_eq_zero] at hzero
      simp [hzero] at hmem
    · intro a L haL hrun g hg hg1
      by_cases hL : L = 0
      · subst hL
        omega
      · have hLpos : 0 < L := Nat.pos_of_ne_zero hL
        have hg_eq : greenLeftCount T ⟨a, by omega⟩ = g := by
          simpa [hg] using greenLeftCount_eq_of_orange_run haL hrun ⟨0, hLpos⟩
        have hgn : g ≤ n := by
          rw [← hg_eq]
          exact (greenLeftCount_le_card_green T ⟨a, by omega⟩).trans hgreen.le
        let j : Fin n := ⟨g - 1, by omega⟩
        let embFun : Fin L → Fin (n + k) := fun t ↦ ⟨a + t.1, by omega⟩
        have embInj : Function.Injective embFun := fun t₁ t₂ h ↦ by
          have h' : a + t₁.1 = a + t₂.1 := congrArg Fin.val h
          ext
          omega
        have hsub :
            Finset.univ.image embFun ⊆
              Finset.univ.filter
                (fun i : Fin (n + k) ↦ T i = .orange ∧ greenLeftCount T i = j.1 + 1) := by
          intro i hi
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
          rcases hi with ⟨t, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, embFun]
          refine ⟨hrun t, ?_⟩
          rw [greenLeftCount_eq_of_orange_run haL hrun t, ← hg]
          dsimp [j]
          omega
        have hcard := (Finset.card_le_card hsub).trans (hbound j)
        rw [Finset.card_image_of_injective _ embInj, Finset.card_univ, Fintype.card_fin] at hcard
        dsimp [j] at hcard
        omega
  · rintro ⟨hgreen, horange, hpos, hruns⟩
    refine ⟨hgreen, horange, ?_, ?_⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := hpos i hi.1
      omega
    · intro j
      set S : Finset (Fin (n + k)) :=
        Finset.univ.filter (fun i : Fin (n + k) ↦ T i = .orange ∧ greenLeftCount T i = j.1 + 1)
      by_cases hS : S.Nonempty
      · set imin := S.min' hS
        set imax := S.max' hS
        have hmin_mem : imin ∈ S := Finset.min'_mem S hS
        have hmax_mem : imax ∈ S := Finset.max'_mem S hS
        have hmin_le_max : imin.1 ≤ imax.1 := Fin.le_def.mp (Finset.min'_le S imax hmax_mem)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem hmax_mem
        let a := imin.1
        let L := imax.1 - imin.1 + 1
        have haL : a + L ≤ n + k := by
          have := imax.2
          dsimp [a, L]
          omega
        have hrun : ∀ t : Fin L, T ⟨a + t.1, by omega⟩ = .orange := by
          intro t
          let r : Fin (n + k) := ⟨a + t.1, by omega⟩
          change T r = .orange
          by_cases hrmax : r = imax
          · rw [hrmax]
            exact hmax_mem.1
          · have hr_le : r ≤ imax := by
              rw [Fin.le_def]
              have ht := t.2
              change a + t.1 ≤ imax.1
              dsimp [a, L] at ht ⊢
              omega
            have hr_lt : r < imax := lt_of_le_of_ne hr_le hrmax
            have hr_ge : imin ≤ r := by
              rw [Fin.le_def]
              change imin.1 ≤ a + t.1
              dsimp [a]
              omega
            exact (orange_of_between_same_greenLeftCount hr_ge hr_lt
              (hmin_mem.2.trans hmax_mem.2.symm)).1
        let embFun : Fin L → Fin (n + k) := fun t ↦ ⟨a + t.1, by omega⟩
        have embInj : Function.Injective embFun := fun t₁ t₂ h ↦ by
          have h' : a + t₁.1 = a + t₂.1 := congrArg Fin.val h
          ext
          omega
        have hS_sub : S ⊆ Finset.univ.image embFun := by
          intro i hi
          have hlo : imin.1 ≤ i.1 := Fin.le_def.mp (Finset.min'_le S i hi)
          have hhi : i.1 ≤ imax.1 := Fin.le_def.mp (Finset.le_max' S i hi)
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨⟨i.1 - imin.1, by dsimp [L]; omega⟩, ?_⟩
          apply Fin.ext
          change a + (i.1 - imin.1) = i.1
          dsimp [a]
          omega
        have hcard_le : #S ≤ L := by
          have h1 := Finset.card_le_card hS_sub
          rwa [Finset.card_image_of_injective _ embInj, Finset.card_univ, Fintype.card_fin] at h1
        have hg_min : #{r : Fin (n + k) | r.1 < a ∧ T r = .green} = j.1 + 1 := by
          rw [← hmin_mem.2, greenLeftCount]
          rfl
        have hL_bound := hruns a L haL hrun (j.1 + 1) hg_min.symm (by omega)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        simp [hS]

/-- The set `𝒯^B_{n, k}` of type `B` tilings of an `(n + k) × 1` board using `n` green tiles and
`k` orange tiles. -/
abbrev TypeBTiling (n k : ℕ) :=
  {T : Fin (n + k) → TileColor // IsTypeBTiling n k T}

/-- Weight `ω_T` of a tiling `T ∈ 𝒯^B_{n, k}`, equal to the sum over all orange squares of the
number of green squares strictly to their left. -/
@[expose] def tilingWeight {n k : ℕ} (T : TypeBTiling n k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ T.1 i = .orange), greenLeftCount T.1 i

theorem tilingWeight_def {n k : ℕ} (T : TypeBTiling n k) :
    tilingWeight T =
      ∑ i ∈ Finset.univ.filter (fun i ↦ T.1 i = .orange), greenLeftCount T.1 i := by
  rfl

private theorem count_take_eq_card_lt (l : List NEStep) (s : NEStep) (m : ℕ) (hm : m ≤ l.length) :
    (l.take m).count s = #{r : Fin l.length | r.1 < m ∧ l[r.1] = s} := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ l.length := by omega
    have hmlt : m < l.length := by omega
    have htake : l.take (m + 1) = l.take m ++ [l[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some]
    rw [htake, List.count_append, ih hm']
    let lastIdx : Fin l.length := ⟨m, hmlt⟩
    by_cases hs : l[m] = s
    · have hsplit :
          Finset.univ.filter (fun r : Fin l.length ↦ r.1 < m + 1 ∧ l[r.1] = s) =
            insert lastIdx (Finset.univ.filter (fun r : Fin l.length ↦ r.1 < m ∧ l[r.1] = s)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hr, hlr⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact Or.inr ⟨hlt, hlr⟩
          · left
            ext
            exact heq
        · rintro (rfl | ⟨hlt, hlr⟩)
          · exact ⟨by simp [lastIdx], hs⟩
          · exact ⟨by omega, hlr⟩
      rw [hsplit, Finset.card_insert_of_notMem (by simp [lastIdx]), hs, List.count_singleton_self]
    · have hsplit :
          Finset.univ.filter (fun r : Fin l.length ↦ r.1 < m + 1 ∧ l[r.1] = s) =
            Finset.univ.filter (fun r : Fin l.length ↦ r.1 < m ∧ l[r.1] = s) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hr, hlr⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · exact ⟨hlt, hlr⟩
          · exfalso
            exact hs (heq ▸ hlr)
        · rintro ⟨hlt, hlr⟩
          exact ⟨by omega, hlr⟩
      rw [hsplit]
      simp [hs]

private theorem count_eq_card_fin (l : List NEStep) (s : NEStep) :
    l.count s = #{r : Fin l.length | l[r.1] = s} := by
  simpa using count_take_eq_card_lt l s l.length le_rfl

private theorem northCountAt_eq_card_north_eastBefore (l : List NEStep) (g : ℕ) :
    NEStep.northCountAt l g =
      #{i : Fin l.length | l[i.1] = .north ∧ (l.take i.1).count .east = g} := by
  induction l generalizing g with
  | nil => simp
  | cons s tl ih =>
    have hsplit := Fin.card_filter_univ_succ
      (fun i : Fin (tl.length + 1) ↦
        (s :: tl)[i.1] = .north ∧ ((s :: tl).take i.1).count .east = g)
    change NEStep.northCountAt (s :: tl) g =
      #{i : Fin (tl.length + 1) |
        (s :: tl)[i.1] = .north ∧ ((s :: tl).take i.1).count .east = g}
    rw [hsplit]
    cases s with
    | north =>
      cases g with
      | zero =>
        simp [List.count_cons_of_ne (by decide : NEStep.north ≠ .east), ih 0, Nat.add_comm]
      | succ g =>
        simp [List.count_cons_of_ne (by decide : NEStep.north ≠ .east), ih (g + 1)]
    | east =>
      cases g with
      | zero =>
        simp
      | succ g =>
        simp [ih g]

private theorem toTileColor_eq_green_iff (s : NEStep) : s.toTileColor = .green ↔ s = .east := by
  cases s <;> decide

private theorem toTileColor_eq_orange_iff (s : NEStep) : s.toTileColor = .orange ↔ s = .north := by
  cases s <;> decide

private theorem card_toTileColor_eq_count {m : ℕ} (l : List NEStep) (hl : l.length = m)
    (c : TileColor) :
    #{i : Fin m | (l[i.1]'(by omega)).toTileColor = c} = l.count c.toNEStep := by
  subst hl
  rw [count_eq_card_fin]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    exact (NEStep.toNEStep_toTileColor l[i.1]).symm
  · intro h
    rw [h, TileColor.toTileColor_toNEStep]

private theorem greenLeftCount_of_steps {m : ℕ} (l : List NEStep) (hl : l.length = m) (i : Fin m) :
    greenLeftCount (fun r : Fin m ↦ (l[r.1]'(by omega)).toTileColor) i =
      (l.take i.1).count .east := by
  subst hl
  rw [count_take_eq_card_lt l .east i.1 (le_of_lt i.2), greenLeftCount]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, toTileColor_eq_green_iff]
  rfl

private theorem card_orange_with_greenLeftCount_of_steps {m : ℕ} (l : List NEStep)
    (hl : l.length = m) (g : ℕ) :
    #{i : Fin m |
        (l[i.1]'(by omega)).toTileColor = .orange ∧
          greenLeftCount (fun r : Fin m ↦ (l[r.1]'(by omega)).toTileColor) i = g} =
      NEStep.northCountAt l g := by
  subst hl
  rw [northCountAt_eq_card_north_eastBefore]
  congr 1
  ext i
  simp [toTileColor_eq_orange_iff, greenLeftCount_of_steps l rfl i]

/-- Weight-preserving equivalence between `TypeBLatticePath n k` (`𝒫^B_{n, k}`) and
`TypeBTiling n k` (`𝒯^B_{n, k}`), mapping each East step to a green square and each North step to
an orange square. -/
def typeBLatticePathEquivTiling (n k : ℕ) :
    TypeBLatticePath n k ≃ TypeBTiling n k where
  toFun P :=
    ⟨fun i ↦ (P.1.steps[i.1]'(by simp)).toTileColor, by
      have hlen : P.1.steps.length = n + k := P.1.length_steps
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (card_toTileColor_eq_count P.1.steps hlen .green).trans P.1.count_east
      · exact (card_toTileColor_eq_count P.1.steps hlen .orange).trans P.1.count_north
      · rw [card_orange_with_greenLeftCount_of_steps P.1.steps hlen 0]
        exact P.2.1
      · intro j
        rw [card_orange_with_greenLeftCount_of_steps P.1.steps hlen (j.1 + 1)]
        exact P.2.2 j⟩
  invFun T :=
    ⟨⟨List.ofFn (fun i ↦ (T.1 i).toNEStep),
        by
          have hlen : (List.ofFn fun i ↦ (T.1 i).toNEStep).length = n + k := by simp
          have h := (card_toTileColor_eq_count _ hlen .green).symm
          have hcard :
              #{i : Fin (n + k) |
                ((List.ofFn fun r ↦ (T.1 r).toNEStep)[i.1]'(by omega)).toTileColor = .green} =
              #{i : Fin (n + k) | T.1 i = .green} := by
            congr 1; ext i; simp
          exact (h.trans hcard).trans T.2.1,
        by
          have hlen : (List.ofFn fun i ↦ (T.1 i).toNEStep).length = n + k := by simp
          have h := (card_toTileColor_eq_count _ hlen .orange).symm
          have hcard :
              #{i : Fin (n + k) |
                ((List.ofFn fun r ↦ (T.1 r).toNEStep)[i.1]'(by omega)).toTileColor = .orange} =
              #{i : Fin (n + k) | T.1 i = .orange} := by
            congr 1; ext i; simp
          exact (h.trans hcard).trans T.2.2.1⟩,
      by
        have hlen : (List.ofFn fun i ↦ (T.1 i).toNEStep).length = n + k := by simp
        have hfn :
            (fun r : Fin (n + k) ↦
              ((List.ofFn fun i ↦ (T.1 i).toNEStep)[r.1]'(by omega)).toTileColor) = T.1 := by
          ext r
          simp
        refine ⟨?_, ?_⟩
        · change NEStep.northCountAt (List.ofFn fun i ↦ (T.1 i).toNEStep) 0 = 0
          rw [← card_orange_with_greenLeftCount_of_steps _ hlen 0]
          simpa [hfn] using T.2.2.2.1
        · intro j
          change NEStep.northCountAt (List.ofFn fun i ↦ (T.1 i).toNEStep) (j.1 + 1) ≤ 2 * j.1 + 1
          rw [← card_orange_with_greenLeftCount_of_steps _ hlen (j.1 + 1)]
          simpa [hfn] using T.2.2.2.2 j⟩
  left_inv P := by
    ext1
    ext1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  right_inv T := by
    ext i
    simp

@[simp]
theorem typeBLatticePathEquivTiling_apply {n k : ℕ} (P : TypeBLatticePath n k)
    (i : Fin (n + k)) :
    (typeBLatticePathEquivTiling n k P).1 i = (P.1.steps[i.1]'(by simp)).toTileColor := by rfl

@[simp]
theorem typeBLatticePathEquivTiling_symm_steps {n k : ℕ} (T : TypeBTiling n k) :
    ((typeBLatticePathEquivTiling n k).symm T).1.steps =
      List.ofFn (fun i ↦ (T.1 i).toNEStep) := by rfl

/-- The path-to-tiling equivalence `typeBLatticePathEquivTiling` preserves weights:
`tilingWeight (typeBLatticePathEquivTiling n k P) = P.1.weight`. -/
@[simp]
theorem tilingWeight_typeBLatticePathEquivTiling {n k : ℕ} (P : TypeBLatticePath n k) :
    tilingWeight (typeBLatticePathEquivTiling n k P) = P.1.weight := by
  set T := typeBLatticePathEquivTiling n k P
  rw [tilingWeight, P.1.weight_eq_sum]
  have hmaps :
      Set.MapsTo (greenLeftCount T.1)
        ↑(Finset.univ.filter fun i : Fin (n + k) ↦ T.1 i = .orange)
        ↑(Finset.range (n + 1)) := by
    intro i _
    simp only [Finset.coe_range, Set.mem_Iio]
    have hle := (greenLeftCount_le_card_green T.1 i).trans T.2.1.le
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hlen : P.1.steps.length = n + k := P.1.length_steps
  have hterm : ∀ g : ℕ,
      (∑ i ∈ (Finset.univ.filter fun i : Fin (n + k) ↦ T.1 i = .orange).filter
          (fun i ↦ greenLeftCount T.1 i = g), greenLeftCount T.1 i) =
        g * P.1.northCountAt g := by
    intro g
    have hcongr :
        (∑ i ∈ (Finset.univ.filter fun i : Fin (n + k) ↦ T.1 i = .orange).filter
            (fun i ↦ greenLeftCount T.1 i = g), greenLeftCount T.1 i) =
          ∑ _i ∈ Finset.univ.filter
            (fun i : Fin (n + k) ↦ T.1 i = .orange ∧ greenLeftCount T.1 i = g), g := by
      rw [Finset.filter_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.2
    rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 1
    exact card_orange_with_greenLeftCount_of_steps P.1.steps hlen g
  simp_rw [hterm]
  rw [← Fin.sum_univ_eq_sum_range (fun g ↦ g * P.1.northCountAt g) (n + 1), Fin.sum_univ_succ]
  simp

/-! ### 3. Cardinality and Generating-Sum Identities Across All Models -/

section Enumerators

variable {M : Type*} [AddCommMonoid M]

/-- Cardinality identity `|𝒫^B_{n, k}| = |𝒫r_{n, k}|` between type `B` lattice paths and type `B`
integer partitions. -/
theorem card_typeBLatticePath_eq_card_partition (n k : ℕ) :
    Fintype.card (TypeBLatticePath n k) = Fintype.card (TypeBPartition n k) :=
  Fintype.card_congr (typeBLatticePathEquivPartition n k)

/-- Cardinality identity `|𝒫^B_{n, k}| = |𝒯^B_{n, k}|` between type `B` lattice paths and type `B`
linear board tilings. -/
theorem card_typeBLatticePath_eq_card_tiling (n k : ℕ) :
    Fintype.card (TypeBLatticePath n k) = Fintype.card (TypeBTiling n k) :=
  Fintype.card_congr (typeBLatticePathEquivTiling n k)

/-- The Mahonian number of type $B$ counts type-$B$ integer partitions into `k` positive parts at
most `n` with multiplicity of part `j` at most `2 * j - 1`:
$i_B(n, k) = |\mathcal{P}r_{n, k}|$. -/
theorem card_typeBPartition_eq_typeBMahonian (n k : ℕ) :
    Fintype.card (TypeBPartition n k) = typeBMahonian n k := by
  rw [← card_typeBLatticePath_eq_card_partition, card_typeBLatticePath_eq_typeBMahonian]

/-- The Mahonian number of type $B$ counts type-$B$ linear board tilings of an `(n + k) × 1`
board using `n` green tiles and `k` orange tiles:
$i_B(n, k) = |\mathcal{T}^B_{n, k}|$. -/
theorem card_typeBTiling_eq_typeBMahonian (n k : ℕ) :
    Fintype.card (TypeBTiling n k) = typeBMahonian n k := by
  rw [← card_typeBLatticePath_eq_card_tiling, card_typeBLatticePath_eq_typeBMahonian]

/-- Weight-enumerator identity identifying the sum of `f (partitionWeight λ)` over
`TypeBPartition n k` with the sum of `f P.1.weight` over `TypeBLatticePath n k`. -/
theorem sum_typeBPartition_weight (n k : ℕ) (f : ℕ → M) :
    (∑ lam : TypeBPartition n k, f (partitionWeight lam)) =
      ∑ P : TypeBLatticePath n k, f P.1.weight := by
  rw [← Equiv.sum_comp (typeBLatticePathEquivPartition n k)]
  simp

/-- Weight-enumerator identity identifying the sum of `f (tilingWeight T)` over `TypeBTiling n k`
with the sum of `f P.1.weight` over `TypeBLatticePath n k`. -/
theorem sum_typeBTiling_weight (n k : ℕ) (f : ℕ → M) :
    (∑ T : TypeBTiling n k, f (tilingWeight T)) =
      ∑ P : TypeBLatticePath n k, f P.1.weight := by
  rw [← Equiv.sum_comp (typeBLatticePathEquivTiling n k)]
  simp

end Enumerators

/-! ### 4. Worked Path, Partition, and Tiling Witnesses -/

/-- The lattice path `P ∈ 𝒫^B_{3, 3}` from `(0, 0)` to `(3, 3)` with step sequence `E N E N N E`
and grid-box weight `5`. -/
@[expose] def figFgrPath : TypeBLatticePath 3 3 :=
  ⟨⟨[.east, .north, .east, .north, .north, .east], by decide, by decide⟩, by decide⟩

/-- The type `B` partition `λ = {2, 2, 1} ∈ 𝒫r_{3, 3}` of size `5` into `3` parts. -/
def figFgrPartition : TypeBPartition 3 3 :=
  ⟨{2, 2, 1}, by decide, by decide, fun j ↦ by
    by_cases hj : j ∈ ({2, 2, 1} : Multiset ℕ)
    · rcases Multiset.mem_cons.mp hj with rfl | hj
      · decide
      · rcases Multiset.mem_cons.mp hj with rfl | hj
        · decide
        · rw [Multiset.mem_singleton.mp hj]; decide
    · rw [Multiset.count_eq_zero.mpr hj]; exact Nat.zero_le _⟩

@[simp]
theorem figFgrPartition_val : figFgrPartition.1 = {2, 2, 1} := by rfl

/-- Verification that `figFgrPath` has weight `5`, `figFgrPartition` has weight `5`, and
`typeBLatticePathEquivPartition 3 3` maps `figFgrPath` to `figFgrPartition`. -/
theorem figFgr_spec :
    figFgrPath.1.weight = 5 ∧
      partitionWeight figFgrPartition = 5 ∧
      typeBLatticePathEquivPartition 3 3 figFgrPath = figFgrPartition := by
  refine ⟨by decide, by rw [partitionWeight_def, figFgrPartition_val]; decide, ?_⟩
  apply (typeBPartitionEquivVec 3 3).injective
  ext j
  simp only [typeBLatticePathEquivPartition, Equiv.trans_apply, Equiv.apply_symm_apply,
    typeBLatticePathEquivVec_apply_val, typeBPartitionEquivVec_apply_val, figFgrPartition_val]
  fin_cases j <;> decide

/-- The `6 × 1` board tiling `'gogoog'` in `𝒯^B_{3, 3}` with weight `1 + 2 + 2 = 5`. -/
@[expose] def figTqqTiling : TypeBTiling 3 3 :=
  ⟨![.green, .orange, .green, .orange, .orange, .green], by decide⟩

/-- Verification that `figTqqTiling` has tiling weight `5` and equals the image of `figFgrPath`
under `typeBLatticePathEquivTiling 3 3`. -/
theorem figTqqTiling_spec :
    tilingWeight figTqqTiling = 5 ∧
      typeBLatticePathEquivTiling 3 3 figFgrPath = figTqqTiling := by
  refine ⟨by decide, ?_⟩
  ext i
  rw [typeBLatticePathEquivTiling_apply]
  fin_cases i <;> decide

end Papers.arxiv_2408_02424
