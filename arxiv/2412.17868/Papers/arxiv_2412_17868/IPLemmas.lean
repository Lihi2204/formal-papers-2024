module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Monochromatic Translated
   Product and Answering Sahasrabudhe's Conjecture", arXiv:2412.17868 (v3),
   https://arxiv.org/abs/2412.17868v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-!
# Technical `IP`-Set Lemmas

Formalization of the three technical lemmas in Section 2 of Sayan Goswami's paper
*Monochromatic Translated Product and Answering Sahasrabudhe's Conjecture* (`arXiv:2412.17868v3`):
Hindman's partition regularity of `IP`-sets, divisibility extraction yielding an `IP` preimage
`y⁻¹ A`, and additive shift intersection `(-y + A) ∩ A`.

## Main declarations

- `Papers.arxiv_2412_17868.exists_mono_isIPSet_subset`,
  `Papers.arxiv_2412_17868.exists_mono_isIPSet_subset_on`,
  `Papers.arxiv_2412_17868.exists_mem_isIPSet_inter_of_subset_iUnion`:
  Hindman's partition regularity for finite colorings and covers of an `IP`-set (Lemma 1).
- `Papers.arxiv_2412_17868.exists_isIPSet_subset_fs_mul`,
  `Papers.arxiv_2412_17868.exists_isIPSet_subset_dvd`,
  `Papers.arxiv_2412_17868.isIPSet_leftPreimageSet`:
  every `IP`-set `A ⊆ ℕ+` contains an `IP`-subset `A' = FS(y * z)` of multiples of `y` whose
  multiplicative preimage `y⁻¹ A' = FS(z)` (and hence `y⁻¹ A`) is an `IP`-set (Lemma 2).
- `Papers.arxiv_2412_17868.exists_mem_isIPSet_leftAddPreimageSet_inter`:
  every `IP`-set `A` admits `y ∈ A` with `(-y + A) ∩ A` an `IP`-set (Lemma 3).

## Source correspondence

- Section 2 (`Sayan__1_.tex:160-162`): `exists_mono_isIPSet_subset`,
  `exists_mono_isIPSet_subset_on`, `exists_mem_isIPSet_inter_of_subset_iUnion`.
- Section 2 (`Sayan__1_.tex:166-194`): `exists_isIPSet_subset_fs_mul`,
  `exists_isIPSet_subset_dvd`, `isIPSet_leftPreimageSet`.
- Section 2 (`Sayan__1_.tex:197-215`):
  `exists_mem_isIPSet_leftAddPreimageSet_inter`.
-/

public section

namespace Papers.arxiv_2412_17868

/-! ### 1. Partition regularity of `IP`-sets -/

section HindmanIP

variable {S κ ι : Type*} [AddSemigroup S]

/-- Any finite coloring of an additive semigroup `S` restricts on any `IP`-set `A ⊆ S` to a
monochromatic `IP`-subset of `A`. -/
theorem exists_mono_isIPSet_subset [Finite κ] {A : Set S} (hA : A.IsIPSet) (c : S → κ) :
    ∃ col : κ, (A ∩ {x : S | c x = col}).IsIPSet := by
  obtain ⟨x, hx⟩ := hA
  let parts : Set (Set S) := Set.range fun col : κ ↦ A ∩ {s : S | c s = col}
  have hfin : parts.Finite := Set.finite_range _
  have hcov : ∀ s, Hindman.FS x s → s ∈ ⋃₀ parts := by
    intro s hs
    exact Set.mem_sUnion.mpr ⟨A ∩ {t : S | c t = c s}, ⟨c s, rfl⟩, hx s hs, rfl⟩
  obtain ⟨B, ⟨col, rfl⟩, b, hb⟩ := Hindman.FS_partition_regular x parts hfin hcov
  exact ⟨col, b, hb⟩

/-- Any finite coloring `c : A → κ` defined directly on an `IP`-set `A` in an additive semigroup
`S` admits a monochromatic `IP`-subset of `A`. -/
theorem exists_mono_isIPSet_subset_on [Finite κ] {A : Set S} (hA : A.IsIPSet) (c : A → κ) :
    ∃ col : κ, {x : S | ∃ hx : x ∈ A, c ⟨x, hx⟩ = col}.IsIPSet := by
  obtain ⟨x, hx⟩ := hA
  let parts : Set (Set S) := Set.range fun col : κ ↦ {s : S | ∃ hs : s ∈ A, c ⟨s, hs⟩ = col}
  have hfin : parts.Finite := Set.finite_range _
  have hcov : ∀ s, Hindman.FS x s → s ∈ ⋃₀ parts := by
    intro s hs
    have hsA : s ∈ A := hx s hs
    exact Set.mem_sUnion.mpr
      ⟨{t : S | ∃ ht : t ∈ A, c ⟨t, ht⟩ = c ⟨s, hsA⟩}, ⟨c ⟨s, hsA⟩, rfl⟩, hsA, rfl⟩
  obtain ⟨B, ⟨col, rfl⟩, b, hb⟩ := Hindman.FS_partition_regular x parts hfin hcov
  exact ⟨col, b, hb⟩

/-- If an `IP`-set `A` in an additive semigroup `S` is covered by finitely many sets `B i`, then
some intersection `A ∩ B i` is an `IP`-set. -/
theorem exists_mem_isIPSet_inter_of_subset_iUnion [Finite ι] {A : Set S} (hA : A.IsIPSet)
    (B : ι → Set S) (hcov : A ⊆ ⋃ i, B i) :
    ∃ i : ι, (A ∩ B i).IsIPSet := by
  obtain ⟨x, hx⟩ := hA
  let parts : Set (Set S) := Set.range fun i : ι ↦ A ∩ B i
  have hfin : parts.Finite := Set.finite_range _
  have hx_cov : ∀ s, Hindman.FS x s → s ∈ ⋃₀ parts := by
    intro s hs
    have hsA : s ∈ A := hx s hs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hsA)
    exact Set.mem_sUnion.mpr ⟨A ∩ B i, ⟨i, rfl⟩, hsA, hi⟩
  obtain ⟨C, ⟨i, rfl⟩, b, hb⟩ := Hindman.FS_partition_regular x parts hfin hx_cov
  exact ⟨i, b, hb⟩

end HindmanIP

/-! ### 2. Divisible `IP`-subsets and multiplicative preimages (Lemma 2) -/

section DivisibleIP

/-- For any `IP`-set `A ⊆ ℕ+` and any `y : ℕ+`, there exists a sequence `z : Stream' ℕ+` such that
the `IP`-subset `A' = {s : ℕ+ | Hindman.FS (z.map (y * ·)) s}` is contained in `A` and has
multiplicative preimage `y⁻¹ A' = {s : ℕ+ | Hindman.FS z s}`. -/
theorem exists_isIPSet_subset_fs_mul {A : Set ℕ+} (hA : A.IsIPSet) (y : ℕ+) :
    ∃ z : Stream' ℕ+,
      {s : ℕ+ | Hindman.FS (z.map (y * ·)) s} ⊆ A ∧
      Set.leftPreimageSet y {s : ℕ+ | Hindman.FS (z.map (y * ·)) s} =
        {s : ℕ+ | Hindman.FS z s} := by
  obtain ⟨x, hx⟩ := hA
  let modColor : ℕ → Fin (y : ℕ) := fun n ↦ ⟨(x.get n : ℕ) % (y : ℕ), Nat.mod_lt _ y.2⟩
  obtain ⟨j, hj_inf⟩ := Finite.exists_infinite_fiber modColor
  have hp_inf : (Set.ofPred fun n ↦ modColor n = j).Infinite :=
    Set.infinite_coe_iff.mp hj_inf
  let φ : ℕ → ℕ := Nat.nth fun n ↦ modColor n = j
  have hφ_inj : Function.Injective φ := Nat.nth_injective hp_inf
  have hφ_mod : ∀ n : ℕ, (x.get (φ n) : ℕ) % (y : ℕ) = j.1 :=
    fun n ↦ congrArg Fin.val (Nat.nth_mem_of_infinite hp_inf n)
  let blockSum : ℕ → ℕ := fun k ↦ ∑ t : Fin (y : ℕ), (x.get (φ (k * (y : ℕ) + t.1)) : ℕ)
  have hblockSum_pos : ∀ k : ℕ, 0 < blockSum k := by
    intro k
    have huniv_ne : (Finset.univ : Finset (Fin (y : ℕ))).Nonempty :=
      ⟨⟨0, y.2⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun t _ ↦ (x.get (φ (k * (y : ℕ) + t.1))).2) huniv_ne
  have hblockSum_dvd : ∀ k : ℕ, (y : ℕ) ∣ blockSum k := by
    intro k
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [blockSum]
    rw [Finset.sum_nat_mod]
    have hcongr : ∑ t : Fin (y : ℕ), (x.get (φ (k * (y : ℕ) + t.1)) : ℕ) % (y : ℕ) =
        ∑ _t : Fin (y : ℕ), j.1 :=
      Finset.sum_congr rfl fun t _ ↦ hφ_mod (k * (y : ℕ) + t.1)
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_mod_right]
  have hz_pos : ∀ k : ℕ, 0 < blockSum k / (y : ℕ) := by
    intro k
    have hmul : (y : ℕ) * (blockSum k / (y : ℕ)) = blockSum k :=
      Nat.mul_div_cancel' (hblockSum_dvd k)
    have hpos := hblockSum_pos k
    rcases Nat.eq_zero_or_pos (blockSum k / (y : ℕ)) with h0 | hgt
    · rw [h0, mul_zero] at hmul
      omega
    · exact hgt
  let z : Stream' ℕ+ := fun k ↦ ⟨blockSum k / (y : ℕ), hz_pos k⟩
  have hyz_eq : ∀ k : ℕ, ((y * z.get k : ℕ+) : ℕ) = blockSum k := by
    intro k
    change (y : ℕ) * (blockSum k / (y : ℕ)) = blockSum k
    exact Nat.mul_div_cancel' (hblockSum_dvd k)
  refine ⟨z, ?_, ?_⟩
  · intro s hs
    obtain ⟨K, hK_ne, hK_sum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs
    let idxEmb : ℕ → Fin (y : ℕ) ↪ ℕ := fun k ↦
      ⟨fun t ↦ φ (k * (y : ℕ) + t.1), fun t₁ t₂ ht ↦ Fin.ext (by
        have harg : k * (y : ℕ) + t₁.1 = k * (y : ℕ) + t₂.1 := hφ_inj ht
        omega)⟩
    let block : ℕ → Finset ℕ := fun k ↦ (Finset.univ : Finset (Fin (y : ℕ))).map (idxEmb k)
    have hdisj : (K : Set ℕ).PairwiseDisjoint block := by
      intro k₁ _ k₂ _ hne
      change Disjoint (block k₁) (block k₂)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [block, Finset.mem_map, Finset.mem_univ, true_and, idxEmb] at hu₁ hu₂
      obtain ⟨t₁, rfl⟩ := hu₁
      obtain ⟨t₂, heq⟩ := hu₂
      have harg : k₂ * (y : ℕ) + t₂.1 = k₁ * (y : ℕ) + t₁.1 := hφ_inj heq
      have ht₁ : t₁.1 < (y : ℕ) := t₁.2
      have ht₂ : t₂.1 < (y : ℕ) := t₂.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ + 1) * (y : ℕ) ≤ k₂ * (y : ℕ) :=
          Nat.mul_le_mul_right (y : ℕ) (Nat.succ_le_of_lt hlt)
        rw [Nat.add_mul, one_mul] at hle
        omega
      · have hle : (k₂ + 1) * (y : ℕ) ≤ k₁ * (y : ℕ) :=
          Nat.mul_le_mul_right (y : ℕ) (Nat.succ_le_of_lt hgt)
        rw [Nat.add_mul, one_mul] at hle
        omega
    let H : Finset ℕ := K.biUnion block
    have hH_ne : H.Nonempty := by
      obtain ⟨k₀, hk₀⟩ := hK_ne
      exact ⟨φ (k₀ * (y : ℕ) + 0), Finset.mem_biUnion.mpr
        ⟨k₀, hk₀, Finset.mem_map.mpr ⟨⟨0, y.2⟩, Finset.mem_univ _, rfl⟩⟩⟩
    have hH_sum : ∑ n ∈ H, (x.get n : ℕ) = (s : ℕ) := by
      dsimp only [H]
      rw [Finset.sum_biUnion hdisj]
      have hterm : ∀ k ∈ K, ∑ n ∈ block k, (x.get n : ℕ) = ((z.map (y * ·)).get k : ℕ) := by
        intro k _
        dsimp only [block]
        rw [Finset.sum_map, Stream'.get_map]
        exact (hyz_eq k).symm
      rw [Finset.sum_congr rfl hterm]
      exact hK_sum
    exact hx s (Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, hH_sum⟩)
  · ext r
    rw [Set.mem_leftPreimageSet_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Hindman.fs_pnat_iff_exists_finsetSum, Hindman.fs_pnat_iff_exists_finsetSum]
    constructor
    · rintro ⟨K, hK_ne, hK_sum⟩
      refine ⟨K, hK_ne, ?_⟩
      have hmul : (y : ℕ) * ∑ k ∈ K, (z.get k : ℕ) = (y : ℕ) * (r : ℕ) := by
        rw [Finset.mul_sum]
        simp only [Stream'.get_map, PNat.mul_coe] at hK_sum
        exact hK_sum
      exact Nat.mul_left_cancel y.2 hmul
    · rintro ⟨K, hK_ne, hK_sum⟩
      refine ⟨K, hK_ne, ?_⟩
      simp only [Stream'.get_map, PNat.mul_coe]
      rw [← Finset.mul_sum, hK_sum]

/-- For any `IP`-set `A ⊆ ℕ+` and any `y : ℕ+`, there exists an `IP`-subset `A' ⊆ A` whose
elements are all divisible by `y`, and whose multiplicative preimage `y⁻¹ A'` is an `IP`-set in
`ℕ+`. -/
theorem exists_isIPSet_subset_dvd {A : Set ℕ+} (hA : A.IsIPSet) (y : ℕ+) :
    ∃ A' : Set ℕ+, A' ⊆ A ∧ A'.IsIPSet ∧
      (∀ a ∈ A', (y : ℕ) ∣ (a : ℕ)) ∧ (Set.leftPreimageSet y A').IsIPSet := by
  obtain ⟨z, hsub, hpre⟩ := exists_isIPSet_subset_fs_mul hA y
  refine ⟨{s : ℕ+ | Hindman.FS (z.map (y * ·)) s}, hsub,
    ⟨z.map (y * ·), fun _ hs ↦ hs⟩, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨K, _, hK_sum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp ha
    refine ⟨∑ k ∈ K, (z.get k : ℕ), ?_⟩
    simp only [Stream'.get_map, PNat.mul_coe] at hK_sum
    rw [← hK_sum, Finset.mul_sum]
  · rw [hpre]
    exact ⟨z, fun _ hs ↦ hs⟩

/-- For every `IP`-set `A ⊆ ℕ+` and every `y : ℕ+`, the multiplicative preimage
`y⁻¹ A = {n : ℕ+ | y * n ∈ A}` is an `IP`-set. -/
theorem isIPSet_leftPreimageSet {A : Set ℕ+} (hA : A.IsIPSet) (y : ℕ+) :
    (Set.leftPreimageSet y A).IsIPSet := by
  obtain ⟨z, hsub, hpre⟩ := exists_isIPSet_subset_fs_mul hA y
  refine ⟨z, fun r hr ↦ ?_⟩
  have hr_mem : r ∈ Set.leftPreimageSet y {s : ℕ+ | Hindman.FS (z.map (y * ·)) s} := by
    rw [hpre]
    exact hr
  exact hsub ((Set.mem_leftPreimageSet_iff).mp hr_mem)

end DivisibleIP

/-! ### 3. Additive shift intersections of `IP`-sets -/

section ShiftIntersection

variable {S : Type*} [AddSemigroup S]

/-- For every `IP`-set `A` in an additive semigroup `S`, there exists `y ∈ A` such that
`Set.leftAddPreimageSet y A ∩ A` (i.e., `(-y + A) ∩ A`) is also an `IP`-set. -/
theorem exists_mem_isIPSet_leftAddPreimageSet_inter {A : Set S} (hA : A.IsIPSet) :
    ∃ y ∈ A, (Set.leftAddPreimageSet y A ∩ A).IsIPSet := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨x.head, hx x.head (Hindman.FS.head x), x.tail, fun s hs ↦ ?_⟩
  exact ⟨hx (x.head + s) (Hindman.FS.cons x s hs), hx s (Hindman.FS.of_tail x s hs)⟩

end ShiftIntersection

end Papers.arxiv_2412_17868
