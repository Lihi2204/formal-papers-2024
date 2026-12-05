module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2404_14439.TypeBPartition

/-!
# Type B Partition Complement, Equidistribution, and Standard-Form Complement Involution

This module formalizes the letter-complement operation $\pi \mapsto \pi^c$ on ordered signed
set partitions $S_B^o(\langle n \rangle, k)$, the identities $rcb_B(\pi^c) = ros_B(\pi)$ and
$rcs_B(\pi^c) = rob_B(\pi)$, equidistribution of $(ros_B, rcb_B)$ and $(rob_B, rcs_B)$ on
$S_B^o(\langle n \rangle, k)$, standardization of ordered signed partitions, and the involutive
bijection $f(\pi) = \mathrm{std}(\pi^c)$ on $S_B(\langle n \rangle, k)$
(`arXiv:2404.14439v1`, lines 284--290, 359--373, 381--387).

## Main declarations

- `Papers.arxiv_2404_14439.signedComplement`: letter complement on $\langle n \rangle$.
- `OrderedSignedPartition.complement`, `complementEquiv`: complement involution on
  $S_B^o(\langle n \rangle, k)$.
- `OrderedSignedPartition.rcbB_complement`, `rcsB_complement`, `rcbB_equidistributed_rosB`,
  `rcsB_equidistributed_robB`: complement duality and equidistribution on
  $S_B^o(\langle n \rangle, k)$.
- `OrderedSignedPartition.standardize`, `StandardSignedPartition.eq_of_toFinpartition_eq`,
  `StandardSignedPartition.standardComplement`, `StandardSignedPartition.standardComplementEquiv`:
  standardization and the involutive bijection $f(\pi) = \mathrm{std}(\pi^c)$ on
  $S_B(\langle n \rangle, k)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 284--290,
359--373, 381--387):
- Complement definition & duality (Definition 13, lines 284--290): `signedComplement`,
  `OrderedSignedPartition.complement`, `OrderedSignedPartition.rcbB_complement`,
  `OrderedSignedPartition.rcsB_complement`.
- Ordered equidistribution lemma (Lemma 18, lines 359--368):
  `OrderedSignedPartition.rcbB_equidistributed_rosB`,
  `OrderedSignedPartition.rcsB_equidistributed_robB`, `OrderedSignedPartition.card_filter_rcbB_eq`,
  `OrderedSignedPartition.card_filter_rcsB_eq`.
- Standardization complement involution lemma (Lemma 19, lines 370--373, 381--387):
  `StandardSignedPartition.standardComplement`,
  `StandardSignedPartition.standardComplement_standardComplement`,
  `StandardSignedPartition.standardComplementEquiv`.
-/

public section

namespace Papers.arxiv_2404_14439

open scoped Finset

/-! ### 1. Signed Complement on ⟨n⟩ -/

/-- Signed letter complement on $\langle n \rangle$: fixes $0$, sends positive $x$ to $n + 1 - x$,
and sends negative $-x$ to $-(n + 1 - x)$. -/
@[expose] def signedComplement (n : ℕ) (x : ℤ) : ℤ :=
  if x = 0 then 0 else if 0 < x then (n + 1 : ℤ) - x else -((n + 1 : ℤ) + x)

lemma signedComplement_def (n : ℕ) (x : ℤ) :
    signedComplement n x =
      if x = 0 then 0 else if 0 < x then (n + 1 : ℤ) - x else -((n + 1 : ℤ) + x) := rfl

@[simp, grind =]
lemma signedComplement_zero (n : ℕ) : signedComplement n 0 = 0 := by
  simp [signedComplement_def]

@[simp, grind =]
lemma signedComplement_neg (n : ℕ) (x : ℤ) :
    signedComplement n (-x) = -(signedComplement n x) := by
  rw [signedComplement_def, signedComplement_def]
  split_ifs <;> omega

lemma signedComplement_of_pos {n : ℕ} {x : ℤ} (hx : 0 < x) :
    signedComplement n x = (n + 1 : ℤ) - x := by
  rw [signedComplement_def]
  split_ifs <;> omega

lemma signedComplement_of_neg {n : ℕ} {x : ℤ} (hx : x < 0) :
    signedComplement n x = -((n + 1 : ℤ) + x) := by
  rw [signedComplement_def]
  split_ifs <;> omega

lemma signedComplement_mem_signedRange {n : ℕ} {x : ℤ} (hx : x ∈ signedRange n) :
    signedComplement n x ∈ signedRange n := by
  rw [mem_signedRange_iff] at hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [signedComplement_of_neg hlt, mem_signedRange_iff]; omega
  · rw [signedComplement_zero]; exact zero_mem_signedRange n
  · rw [signedComplement_of_pos hgt, mem_signedRange_iff]; omega

lemma signedComplement_pos_iff {n : ℕ} {x : ℤ} (hx : x ∈ signedRange n) :
    0 < signedComplement n x ↔ 0 < x := by
  rw [mem_signedRange_iff] at hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [signedComplement_of_neg hlt]; constructor <;> intro <;> omega
  · simp
  · rw [signedComplement_of_pos hgt]; constructor <;> intro <;> omega

lemma signedComplement_signedComplement {n : ℕ} {x : ℤ} (hx : x ∈ signedRange n) :
    signedComplement n (signedComplement n x) = x := by
  rw [mem_signedRange_iff] at hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [signedComplement_of_neg hlt, signedComplement_of_neg (by omega)]; omega
  · simp
  · rw [signedComplement_of_pos hgt, signedComplement_of_pos (by omega)]; omega

lemma signedComplement_inj_of_mem {n : ℕ} {x y : ℤ} (hx : x ∈ signedRange n)
    (hy : y ∈ signedRange n) (h : signedComplement n x = signedComplement n y) : x = y := by
  have := congrArg (signedComplement n) h
  rwa [signedComplement_signedComplement hx, signedComplement_signedComplement hy] at this

lemma natAbs_signedComplement {n : ℕ} {x : ℤ} (hx : x ∈ signedRange n) (hx0 : x ≠ 0) :
    (signedComplement n x).natAbs = n + 1 - x.natAbs := by
  rw [mem_signedRange_iff] at hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [signedComplement_of_neg hlt]; omega
  · exact absurd rfl hx0
  · rw [signedComplement_of_pos hgt]; omega

/-! ### 2. Complement on Ordered Signed Partitions and Equidistribution -/

namespace OrderedSignedPartition

/-- Letter-complement involution $\pi^c$ on $S_B^o(\langle n \rangle, k)$ applying
`signedComplement n` elementwise to every block. -/
@[expose] def complement {n k : ℕ} (π : OrderedSignedPartition n k) :
    OrderedSignedPartition n k where
  blocks i := (π.blocks i).image (signedComplement n)
  nonempty i := (π.nonempty i).image _
  pairwiseDisjoint i j hij := by
    dsimp only; rw [Finset.disjoint_left]; intro y hyi hyj
    rcases Finset.mem_image.mp hyi with ⟨xi, hxi, rfl⟩
    rcases Finset.mem_image.mp hyj with ⟨xj, hxj, heq⟩
    obtain rfl := signedComplement_inj_of_mem (π.subset_signedRange i hxi)
      (π.subset_signedRange j hxj) heq.symm
    exact Finset.disjoint_left.mp (π.pairwiseDisjoint hij) hxi hxj
  biUnion_eq := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨i, x, hx, rfl⟩
      exact signedComplement_mem_signedRange (π.subset_signedRange i hx)
    · have hcy : signedComplement n y ∈ signedRange n :=
        signedComplement_mem_signedRange hy
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (π.biUnion_eq.symm ▸ hcy)
      exact ⟨i, signedComplement n y, hxi, signedComplement_signedComplement hy⟩
  zero_mem_zeroBlock := Finset.mem_image.mpr ⟨0, π.zero_mem_zeroBlock, signedComplement_zero n⟩
  neg_mem_zeroBlock {y} hy := by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨-x, π.neg_mem_zeroBlock hx, signedComplement_neg n x⟩
  pair_neg_eq i := by
    rw [π.pair_neg_eq i, Finset.image_image, Finset.image_image]
    congr 1; funext x; exact signedComplement_neg n x

@[simp, grind =]
lemma complement_blocks {n k : ℕ} (π : OrderedSignedPartition n k) (i : Fin (2 * k + 1)) :
    π.complement.blocks i = (π.blocks i).image (signedComplement n) := rfl

@[simp, grind =]
lemma complement_complement {n k : ℕ} (π : OrderedSignedPartition n k) :
    π.complement.complement = π := by
  ext i x; simp only [complement_blocks, Finset.mem_image]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rwa [signedComplement_signedComplement (π.subset_signedRange i hz)]
  · exact ⟨signedComplement n x, ⟨x, hx, rfl⟩,
      signedComplement_signedComplement (π.subset_signedRange i hx)⟩

/-- Letter complement $\pi \mapsto \pi^c$ as an involutive self-equivalence of
$S_B^o(\langle n \rangle, k)$. -/
@[expose] def complementEquiv (n k : ℕ) :
    OrderedSignedPartition n k ≃ OrderedSignedPartition n k :=
  ⟨complement, complement, complement_complement, complement_complement⟩

@[simp, grind =]
lemma complementEquiv_apply (n k : ℕ) (π : OrderedSignedPartition n k) :
    complementEquiv n k π = π.complement := rfl

@[simp, grind =]
lemma complementEquiv_symm_apply (n k : ℕ) (π : OrderedSignedPartition n k) :
    (complementEquiv n k).symm π = π.complement := rfl

lemma maxAbs_complement {n k : ℕ} (π : OrderedSignedPartition n k) {j : Fin (2 * k + 1)}
    (hj : j ≠ 0) : π.complement.maxAbs j = n + 1 - π.minAbs j := by
  refine le_antisymm ?_ ?_
  · rw [maxAbs_def, Finset.max'_le_iff]
    rintro m hm
    rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
    rw [complement_blocks, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h0 ↦ π.zero_notMem_of_ne_zero hj (h0 ▸ hx)
    have hmin := π.minAbs_le_natAbs_of_mem hx
    rw [natAbs_signedComplement (π.subset_signedRange j hx) hx0]
    omega
  · obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_minAbs j
    have hx0 : x ≠ 0 := fun h0 ↦ π.zero_notMem_of_ne_zero hj (h0 ▸ hx)
    have hmem : signedComplement n x ∈ π.complement.blocks j :=
      Finset.mem_image_of_mem _ hx
    have hle := π.complement.natAbs_le_maxAbs_of_mem hmem
    rw [natAbs_signedComplement (π.subset_signedRange j hx) hx0, hax] at hle
    exact hle

lemma minAbs_complement {n k : ℕ} (π : OrderedSignedPartition n k) {j : Fin (2 * k + 1)}
    (hj : j ≠ 0) : π.complement.minAbs j = n + 1 - π.maxAbs j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_maxAbs j
    have hx0 : x ≠ 0 := fun h0 ↦ π.zero_notMem_of_ne_zero hj (h0 ▸ hx)
    have hmem : signedComplement n x ∈ π.complement.blocks j :=
      Finset.mem_image_of_mem _ hx
    have hle := π.complement.minAbs_le_natAbs_of_mem hmem
    rw [natAbs_signedComplement (π.subset_signedRange j hx) hx0, hax] at hle
    exact hle
  · rw [minAbs_def, Finset.le_min'_iff]
    rintro m hm
    rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
    rw [complement_blocks, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h0 ↦ π.zero_notMem_of_ne_zero hj (h0 ▸ hx)
    have hmax := π.natAbs_le_maxAbs_of_mem hx
    rw [natAbs_signedComplement (π.subset_signedRange j hx) hx0]
    omega

/-- Complement identity $rcb_B(\pi^c) = ros_B(\pi)$ on $S_B^o(\langle n \rangle, k)$. -/
@[simp, grind =]
theorem rcbB_complement {n k : ℕ} (π : OrderedSignedPartition n k) :
    π.complement.rcbB = π.rosB := by
  rw [rcbB_def, rosB_def, inv_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hj : j ≠ 0 := by
    have hij : i < j := Finset.mem_Iio.mp hi
    intro h0; subst h0; exact absurd hij (Fin.not_lt_zero i)
  have hm_pos : 0 < π.minAbs j := π.minAbs_pos_of_ne_zero hj
  have hmax : π.complement.maxAbs j = n + 1 - π.minAbs j := π.maxAbs_complement hj
  refine (Finset.card_nbij (signedComplement n) ?_ ?_ ?_).symm
  · intro s hs
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs) with ⟨hsi, hge⟩
    have hs_range := (mem_signedRange_iff n s).mp (π.subset_signedRange i hsi)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hsi, ?_⟩)
    rw [signedComplement_of_pos (by omega), hmax]
    have hle_m : π.minAbs j ≤ n := π.minAbs_le j
    omega
  · intro x hx y hy hxy
    exact signedComplement_inj_of_mem
      (π.subset_signedRange i (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
      (π.subset_signedRange i (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1) hxy
  · intro s' hs'
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs') with ⟨hs'i, hs'pos, hs'le⟩
    rw [complement_blocks, Finset.mem_image] at hs'i
    rcases hs'i with ⟨s, hsi, rfl⟩
    have hs_range := π.subset_signedRange i hsi
    have hs_pos : 0 < s := (signedComplement_pos_iff hs_range).mp hs'pos
    rw [signedComplement_of_pos hs_pos, hmax] at hs'le
    have hs_range' := (mem_signedRange_iff n s).mp hs_range
    have hle_m : π.minAbs j ≤ n := π.minAbs_le j
    exact ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hsi, by omega⟩), rfl⟩

/-- Complement identity $rcs_B(\pi^c) = rob_B(\pi)$ on $S_B^o(\langle n \rangle, k)$. -/
@[simp, grind =]
theorem rcsB_complement {n k : ℕ} (π : OrderedSignedPartition n k) :
    π.complement.rcsB = π.robB := by
  rw [rcsB_def, robB_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hj : j ≠ 0 := by
    have hij : i < j := Finset.mem_Iio.mp hi
    intro h0; subst h0; exact absurd hij (Fin.not_lt_zero i)
  have hmax : π.complement.maxAbs j = n + 1 - π.minAbs j := π.maxAbs_complement hj
  refine (Finset.card_nbij (signedComplement n) ?_ ?_ ?_).symm
  · intro s hs
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs) with ⟨hsi, hspos, hsle⟩
    have hs_range := (mem_signedRange_iff n s).mp (π.subset_signedRange i hsi)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hsi, ?_⟩)
    rw [signedComplement_of_pos hspos, hmax]
    have hle_m : π.minAbs j ≤ n := π.minAbs_le j
    omega
  · intro x hx y hy hxy
    exact signedComplement_inj_of_mem
      (π.subset_signedRange i (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
      (π.subset_signedRange i (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1) hxy
  · intro s' hs'
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs') with ⟨hs'i, hs'ge⟩
    rw [complement_blocks, Finset.mem_image] at hs'i
    rcases hs'i with ⟨s, hsi, rfl⟩
    have hs_range := π.subset_signedRange i hsi
    have hmax_pos : 0 < π.complement.maxAbs j :=
      lt_of_lt_of_le (π.complement.minAbs_pos_of_ne_zero hj) (π.complement.minAbs_le_maxAbs j)
    have hs_pos : 0 < s := (signedComplement_pos_iff hs_range).mp (by omega)
    rw [signedComplement_of_pos hs_pos, hmax] at hs'ge
    have hs_range' := (mem_signedRange_iff n s).mp hs_range
    have hle_m : π.minAbs j ≤ n := π.minAbs_le j
    exact ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hsi, hs_pos, by omega⟩), rfl⟩

/-- Equidistribution of $ros_B$ and $rcb_B$ over $S_B^o(\langle n \rangle, k)$ as generating
functions in any semiring. -/
theorem rcbB_equidistributed_rosB {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    ∑ π : OrderedSignedPartition n k, q ^ π.rcbB =
      ∑ π : OrderedSignedPartition n k, q ^ π.rosB := by
  rw [← (complementEquiv n k).sum_comp]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [complementEquiv_apply, rcbB_complement]

/-- Equidistribution of $rob_B$ and $rcs_B$ over $S_B^o(\langle n \rangle, k)$ as generating
functions in any semiring. -/
theorem rcsB_equidistributed_robB {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    ∑ π : OrderedSignedPartition n k, q ^ π.rcsB =
      ∑ π : OrderedSignedPartition n k, q ^ π.robB := by
  rw [← (complementEquiv n k).sum_comp]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [complementEquiv_apply, rcsB_complement]

/-- Pointwise fiber-cardinality equidistribution of $rcb_B$ and $ros_B$ on
$S_B^o(\langle n \rangle, k)$. -/
theorem card_filter_rcbB_eq (n k m : ℕ) :
    #(Finset.univ.filter fun π : OrderedSignedPartition n k ↦ π.rcbB = m) =
      #(Finset.univ.filter fun π : OrderedSignedPartition n k ↦ π.rosB = m) := by
  refine (Finset.card_nbij (complementEquiv n k) ?_
    (fun _ _ _ _ h ↦ (complementEquiv n k).injective h) ?_).symm
  · intro π hπ
    have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [complementEquiv_apply, rcbB_complement]; exact hm⟩)
  · intro π' hπ'
    have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ')).2
    refine ⟨π'.complement, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · rw [← rcbB_complement π'.complement, complement_complement]; exact hm
    · rw [complementEquiv_apply, complement_complement]

/-- Pointwise fiber-cardinality equidistribution of $rcs_B$ and $rob_B$ on
$S_B^o(\langle n \rangle, k)$. -/
theorem card_filter_rcsB_eq (n k m : ℕ) :
    #(Finset.univ.filter fun π : OrderedSignedPartition n k ↦ π.rcsB = m) =
      #(Finset.univ.filter fun π : OrderedSignedPartition n k ↦ π.robB = m) := by
  refine (Finset.card_nbij (complementEquiv n k) ?_
    (fun _ _ _ _ h ↦ (complementEquiv n k).injective h) ?_).symm
  · intro π hπ
    have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [complementEquiv_apply, rcsB_complement]; exact hm⟩)
  · intro π' hπ'
    have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hπ')).2
    refine ⟨π'.complement, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · rw [← rcsB_complement π'.complement, complement_complement]; exact hm
    · rw [complementEquiv_apply, complement_complement]

/-! ### 3. Standardization and Standard-Form Complement Involution -/

private def finsetMinAbs (S : Finset ℤ) : ℕ :=
  if h : S.Nonempty then (S.image Int.natAbs).min' (h.image Int.natAbs) else 0

private lemma finsetMinAbs_blocks {n k : ℕ} (π : OrderedSignedPartition n k)
    (b : Fin (2 * k + 1)) : finsetMinAbs (π.blocks b) = π.minAbs b := by
  rw [finsetMinAbs, dite_eq_left_of_eq_true (eq_true (π.nonempty b)), π.minAbs_def]

private lemma finsetMinAbs_neg_image (S : Finset ℤ) :
    finsetMinAbs (S.image Neg.neg) = finsetMinAbs S := by
  by_cases h : S.Nonempty
  · have hi : (S.image Neg.neg).Nonempty := h.image _
    rw [finsetMinAbs, dite_eq_left_of_eq_true (eq_true hi),
      finsetMinAbs, dite_eq_left_of_eq_true (eq_true h)]
    have himg : (S.image Neg.neg).image Int.natAbs = S.image Int.natAbs := by
      rw [Finset.image_image]; congr 1; funext x; exact Int.natAbs_neg x
    simp only [himg]
  · have hni : ¬(S.image Neg.neg).Nonempty := by simpa [Finset.image_nonempty] using h
    rw [finsetMinAbs, dite_eq_right_of_eq_false (eq_false hni),
      finsetMinAbs, dite_eq_right_of_eq_false (eq_false h)]

private def pairMinSet {n k : ℕ} (π : OrderedSignedPartition n k) : Finset ℕ :=
  Finset.univ.image fun i : Fin k ↦ π.minAbs ⟨2 * i.1 + 2, by omega⟩

private lemma card_pairMinSet {n k : ℕ} (π : OrderedSignedPartition n k) :
    #(pairMinSet π) = k := by
  rw [pairMinSet, Finset.card_image_of_injective _ π.minAbs_pair_injective, Finset.card_fin]

private def nthPairMin {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) : ℕ :=
  (pairMinSet π).orderEmbOfFin (card_pairMinSet π) r

private lemma nthPairMin_mem {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) :
    nthPairMin π r ∈ pairMinSet π :=
  Finset.orderEmbOfFin_mem (pairMinSet π) (card_pairMinSet π) r

private lemma strictMono_nthPairMin {n k : ℕ} (π : OrderedSignedPartition n k) :
    StrictMono (nthPairMin π) :=
  (pairMinSet π).orderEmbOfFin (card_pairMinSet π) |>.strictMono

private lemma nthPairMin_pos {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) :
    0 < nthPairMin π r := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (nthPairMin_mem π r)
  rw [← hi]
  exact π.minAbs_pos_of_ne_zero (by simp [Fin.ext_iff])

private lemma nthPairMin_le {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) :
    nthPairMin π r ≤ n := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (nthPairMin_mem π r)
  rw [← hi]
  exact π.minAbs_le _

private lemma int_nthPairMin_mem_signedRange {n k : ℕ} (π : OrderedSignedPartition n k)
    (r : Fin k) : (nthPairMin π r : ℤ) ∈ signedRange n :=
  mem_signedRange_of_natAbs_le (by simpa using nthPairMin_le π r)

private def stdEvenBlock {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) : Finset ℤ :=
  π.blocks (π.blockOf (nthPairMin π r : ℤ) (int_nthPairMin_mem_signedRange π r))

private lemma stdEvenBlock_eq_pair {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) :
    ∃ i : Fin k, π.minAbs ⟨2 * i.1 + 2, by omega⟩ = nthPairMin π r ∧
      (stdEvenBlock π r = π.blocks ⟨2 * i.1 + 2, by omega⟩ ∨
        stdEvenBlock π r = π.blocks ⟨2 * i.1 + 1, by omega⟩) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (nthPairMin_mem π r)
  refine ⟨i, hi, ?_⟩
  rcases π.minAbs_even_mem_or_neg i with hm | hm
  · left
    have heq : π.blockOf (nthPairMin π r : ℤ) (int_nthPairMin_mem_signedRange π r) =
        ⟨2 * i.1 + 2, by omega⟩ := (π.blockOf_eq_iff _).mpr (hi ▸ hm)
    rw [stdEvenBlock, heq]
  · right
    have hm' := (π.mem_pair_even_iff_neg_mem_odd i _).mp hm
    rw [neg_neg, hi] at hm'
    have heq : π.blockOf (nthPairMin π r : ℤ) (int_nthPairMin_mem_signedRange π r) =
        ⟨2 * i.1 + 1, by omega⟩ := (π.blockOf_eq_iff _).mpr hm'
    rw [stdEvenBlock, heq]

private lemma image_neg_stdEvenBlock_eq_partner {n k : ℕ} (π : OrderedSignedPartition n k)
    (r : Fin k) :
    ∃ i : Fin k, π.minAbs ⟨2 * i.1 + 2, by omega⟩ = nthPairMin π r ∧
      ((stdEvenBlock π r = π.blocks ⟨2 * i.1 + 2, by omega⟩ ∧
          (stdEvenBlock π r).image Neg.neg = π.blocks ⟨2 * i.1 + 1, by omega⟩) ∨
        (stdEvenBlock π r = π.blocks ⟨2 * i.1 + 1, by omega⟩ ∧
          (stdEvenBlock π r).image Neg.neg = π.blocks ⟨2 * i.1 + 2, by omega⟩)) := by
  obtain ⟨i, hi, h⟩ := stdEvenBlock_eq_pair π r
  refine ⟨i, hi, ?_⟩
  rcases h with h2 | h1
  · left
    refine ⟨h2, ?_⟩
    rw [h2, π.pair_neg_eq i, Finset.image_image]
    ext x; simp
  · right
    refine ⟨h1, ?_⟩
    rw [h1, ← π.pair_neg_eq i]

private def stdBlocks {n k : ℕ} (π : OrderedSignedPartition n k) : Fin (2 * k + 1) → Finset ℤ
  | ⟨0, _⟩ => π.blocks 0
  | ⟨m + 1, hm⟩ =>
    if m % 2 = 0 then (stdEvenBlock π ⟨m / 2, by omega⟩).image Neg.neg
    else stdEvenBlock π ⟨m / 2, by omega⟩

private lemma stdBlocks_zero {n k : ℕ} (π : OrderedSignedPartition n k) :
    stdBlocks π 0 = π.blocks 0 := rfl

private lemma stdBlocks_odd {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) :
    stdBlocks π ⟨2 * r.1 + 1, by omega⟩ = (stdEvenBlock π r).image Neg.neg := by
  change (if (2 * r.1) % 2 = 0 then _ else _) = _
  simp [show (2 * r.1) / 2 = r.1 by omega]

private lemma stdBlocks_even {n k : ℕ} (π : OrderedSignedPartition n k) (r : Fin k) :
    stdBlocks π ⟨2 * r.1 + 2, by omega⟩ = stdEvenBlock π r := by
  change (if (2 * r.1 + 1) % 2 = 0 then _ else _) = _
  simp [show (2 * r.1 + 1) / 2 = r.1 by omega]

private lemma stdBlocks_eq_orig {n k : ℕ} (π : OrderedSignedPartition n k)
    (b : Fin (2 * k + 1)) : ∃ b' : Fin (2 * k + 1), stdBlocks π b = π.blocks b' := by
  rcases b with ⟨_ | m, hm⟩
  · exact ⟨0, rfl⟩
  · rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have hbr : (⟨m + 1, hm⟩ : Fin (2 * k + 1)) = ⟨2 * (m / 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hbr, stdBlocks_odd π ⟨m / 2, by omega⟩]
      obtain ⟨i, _, ⟨_, heq⟩ | ⟨_, heq⟩⟩ :=
        image_neg_stdEvenBlock_eq_partner π ⟨m / 2, by omega⟩
      · exact ⟨⟨2 * i.1 + 1, by omega⟩, heq⟩
      · exact ⟨⟨2 * i.1 + 2, by omega⟩, heq⟩
    · have hbr : (⟨m + 1, hm⟩ : Fin (2 * k + 1)) = ⟨2 * (m / 2) + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hbr, stdBlocks_even π ⟨m / 2, by omega⟩]
      obtain ⟨i, _, h2 | h1⟩ := stdEvenBlock_eq_pair π ⟨m / 2, by omega⟩
      · exact ⟨⟨2 * i.1 + 2, by omega⟩, h2⟩
      · exact ⟨⟨2 * i.1 + 1, by omega⟩, h1⟩

private lemma finsetMinAbs_stdBlocks_succ {n k : ℕ} (π : OrderedSignedPartition n k)
    (m : ℕ) (hm : m + 1 < 2 * k + 1) :
    finsetMinAbs (stdBlocks π ⟨m + 1, hm⟩) = nthPairMin π ⟨m / 2, by omega⟩ := by
  let r : Fin k := ⟨m / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · have hbr : (⟨m + 1, hm⟩ : Fin (2 * k + 1)) = ⟨2 * r.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hbr, stdBlocks_odd, finsetMinAbs_neg_image]
    obtain ⟨i, hi, h2 | h1⟩ := stdEvenBlock_eq_pair π r
    · rw [h2, finsetMinAbs_blocks]; exact hi
    · rw [h1, finsetMinAbs_blocks, ← π.minAbs_pair_even i]; exact hi
  · have hbr : (⟨m + 1, hm⟩ : Fin (2 * k + 1)) = ⟨2 * r.1 + 2, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hbr, stdBlocks_even]
    obtain ⟨i, hi, h2 | h1⟩ := stdEvenBlock_eq_pair π r
    · rw [h2, finsetMinAbs_blocks]; exact hi
    · rw [h1, finsetMinAbs_blocks, ← π.minAbs_pair_even i]; exact hi

private lemma zero_notMem_stdBlocks_succ {n k : ℕ} (π : OrderedSignedPartition n k)
    (m : ℕ) (hm : m + 1 < 2 * k + 1) : (0 : ℤ) ∉ stdBlocks π ⟨m + 1, hm⟩ := by
  intro hz
  have hmin : finsetMinAbs (stdBlocks π ⟨m + 1, hm⟩) = 0 := by
    obtain ⟨b', hb'⟩ := stdBlocks_eq_orig π ⟨m + 1, hm⟩
    rw [hb', finsetMinAbs_blocks]
    exact Nat.le_zero.mp (π.minAbs_le_natAbs_of_mem (hb' ▸ hz))
  rw [finsetMinAbs_stdBlocks_succ] at hmin
  have hpos := nthPairMin_pos π ⟨m / 2, by omega⟩
  omega

private lemma stdBlocks_injective {n k : ℕ} (π : OrderedSignedPartition n k) :
    Function.Injective (stdBlocks π) := by
  intro b₁ b₂ heq
  rcases b₁ with ⟨_ | m₁, hm₁⟩ <;> rcases b₂ with ⟨_ | m₂, hm₂⟩
  · rfl
  · exfalso
    have hz : (0 : ℤ) ∈ stdBlocks π ⟨m₂ + 1, hm₂⟩ := by
      rw [← heq]; exact π.zero_mem_zeroBlock
    exact zero_notMem_stdBlocks_succ π m₂ hm₂ hz
  · exfalso
    have hz : (0 : ℤ) ∈ stdBlocks π ⟨m₁ + 1, hm₁⟩ := by
      rw [heq]; exact π.zero_mem_zeroBlock
    exact zero_notMem_stdBlocks_succ π m₁ hm₁ hz
  · have hmin : finsetMinAbs (stdBlocks π ⟨m₁ + 1, hm₁⟩) =
        finsetMinAbs (stdBlocks π ⟨m₂ + 1, hm₂⟩) := congrArg finsetMinAbs heq
    rw [finsetMinAbs_stdBlocks_succ, finsetMinAbs_stdBlocks_succ] at hmin
    have hr : (⟨m₁ / 2, by omega⟩ : Fin k) = ⟨m₂ / 2, by omega⟩ :=
      (strictMono_nthPairMin π).injective hmin
    have hmdiv : m₁ / 2 = m₂ / 2 := Fin.ext_iff.mp hr
    let r : Fin k := ⟨m₁ / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one m₁ with hm10 | hm11 <;>
      rcases Nat.mod_two_eq_zero_or_one m₂ with hm20 | hm21
    · exact Fin.ext (by dsimp; omega)
    · exfalso
      have hbr₁ : (⟨m₁ + 1, hm₁⟩ : Fin (2 * k + 1)) = ⟨2 * r.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have hbr₂ : (⟨m₂ + 1, hm₂⟩ : Fin (2 * k + 1)) = ⟨2 * r.1 + 2, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      rw [hbr₁, hbr₂, stdBlocks_odd, stdBlocks_even] at heq
      have hmem : (nthPairMin π r : ℤ) ∈ stdEvenBlock π r := by
        rw [stdEvenBlock]; exact π.mem_blocks_blockOf _ _
      obtain ⟨i, _, ⟨h2, h1⟩ | ⟨h1, h2⟩⟩ := image_neg_stdEvenBlock_eq_partner π r
      · have hp : Disjoint (π.blocks ⟨2 * i.1 + 1, by omega⟩) (π.blocks ⟨2 * i.1 + 2, by omega⟩) :=
          π.pairwiseDisjoint (by simp [Fin.ext_iff])
        rw [← h1, ← h2, heq] at hp
        exact Finset.disjoint_left.mp hp hmem hmem
      · have hp : Disjoint (π.blocks ⟨2 * i.1 + 2, by omega⟩) (π.blocks ⟨2 * i.1 + 1, by omega⟩) :=
          π.pairwiseDisjoint (by simp [Fin.ext_iff])
        rw [← h2, ← h1, heq] at hp
        exact Finset.disjoint_left.mp hp hmem hmem
    · exfalso
      have hbr₁ : (⟨m₁ + 1, hm₁⟩ : Fin (2 * k + 1)) = ⟨2 * r.1 + 2, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have hbr₂ : (⟨m₂ + 1, hm₂⟩ : Fin (2 * k + 1)) = ⟨2 * r.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      rw [hbr₁, hbr₂, stdBlocks_even, stdBlocks_odd] at heq
      have hmem : (nthPairMin π r : ℤ) ∈ stdEvenBlock π r := by
        rw [stdEvenBlock]; exact π.mem_blocks_blockOf _ _
      obtain ⟨i, _, ⟨h2, h1⟩ | ⟨h1, h2⟩⟩ := image_neg_stdEvenBlock_eq_partner π r
      · have hp : Disjoint (π.blocks ⟨2 * i.1 + 2, by omega⟩) (π.blocks ⟨2 * i.1 + 1, by omega⟩) :=
          π.pairwiseDisjoint (by simp [Fin.ext_iff])
        rw [← h2, ← h1, ← heq] at hp
        exact Finset.disjoint_left.mp hp hmem hmem
      · have hp : Disjoint (π.blocks ⟨2 * i.1 + 1, by omega⟩) (π.blocks ⟨2 * i.1 + 2, by omega⟩) :=
          π.pairwiseDisjoint (by simp [Fin.ext_iff])
        rw [← h1, ← h2, ← heq] at hp
        exact Finset.disjoint_left.mp hp hmem hmem
    · exact Fin.ext (by dsimp; omega)

private lemma stdBlocks_nonempty {n k : ℕ} (π : OrderedSignedPartition n k)
    (b : Fin (2 * k + 1)) : (stdBlocks π b).Nonempty := by
  obtain ⟨b', hb'⟩ := stdBlocks_eq_orig π b
  rw [hb']; exact π.nonempty b'

private lemma stdBlocks_surj_orig {n k : ℕ} (π : OrderedSignedPartition n k)
    (b' : Fin (2 * k + 1)) : ∃ b : Fin (2 * k + 1), stdBlocks π b = π.blocks b' := by
  have himg : (Finset.univ : Finset (Fin (2 * k + 1))).image (stdBlocks π) =
      Finset.univ.image π.blocks := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
      obtain ⟨b', hb'⟩ := stdBlocks_eq_orig π b
      exact Finset.mem_image.mpr ⟨b', Finset.mem_univ b', hb'.symm⟩
    · rw [Finset.card_image_of_injective _ (stdBlocks_injective π),
        Finset.card_image_of_injective _ π.blocks_injective]
  have hmem : π.blocks b' ∈ (Finset.univ : Finset (Fin (2 * k + 1))).image (stdBlocks π) := by
    rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b')
  rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

/-- Standardize any ordered signed partition $\pi \in S_B^o(\langle n \rangle, k)$ into a
standard signed partition in $S_B(\langle n \rangle, k)$ having the exact same blocks. -/
def standardize {n k : ℕ} (π : OrderedSignedPartition n k) : StandardSignedPartition n k where
  blocks := stdBlocks π
  nonempty := stdBlocks_nonempty π
  pairwiseDisjoint b₁ b₂ hne := by
    obtain ⟨b₁', hb₁'⟩ := stdBlocks_eq_orig π b₁
    obtain ⟨b₂', hb₂'⟩ := stdBlocks_eq_orig π b₂
    rw [hb₁', hb₂']
    exact π.pairwiseDisjoint fun hbb ↦ hne (stdBlocks_injective π (hb₁'.trans (hbb ▸ hb₂'.symm)))
  biUnion_eq := by
    rw [← π.biUnion_eq]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b', hb'⟩ ↦ ?_⟩
    · obtain ⟨b', hb'⟩ := stdBlocks_eq_orig π b; exact ⟨b', hb' ▸ hb⟩
    · obtain ⟨b, hb⟩ := stdBlocks_surj_orig π b'; exact ⟨b, hb.symm ▸ hb'⟩
  zero_mem_zeroBlock := π.zero_mem_zeroBlock
  neg_mem_zeroBlock hx := π.neg_mem_zeroBlock hx
  pair_neg_eq r := by
    rw [stdBlocks_even, stdBlocks_odd, Finset.image_image]
    ext x; simp
  isStandard := by
    have hmin_even : ∀ r : Fin k,
        finsetMinAbs (stdBlocks π ⟨2 * r.1 + 2, by omega⟩) = nthPairMin π r := fun r ↦ by
      rw [show (⟨2 * r.1 + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨(2 * r.1 + 1) + 1, by omega⟩
          from rfl,
        finsetMinAbs_stdBlocks_succ]
      simp [show (2 * r.1 + 1) / 2 = r.1 by omega]
    have hmin_eq_finset : ∀ r : Fin k,
        ((stdBlocks π ⟨2 * r.1 + 2, by omega⟩).image Int.natAbs).min'
            ((stdBlocks_nonempty π _).image Int.natAbs) = nthPairMin π r := fun r ↦ by
      rw [← hmin_even r, finsetMinAbs,
        dite_eq_left_of_eq_true (eq_true (stdBlocks_nonempty π _))]
    rw [isStandard_def]
    refine ⟨fun r ↦ ?_, fun a b hab ↦ ?_⟩
    · dsimp only
      rw [OrderedSignedPartition.minAbs_def, hmin_eq_finset r, stdBlocks_even, stdEvenBlock]
      exact π.mem_blocks_blockOf _ _
    · rcases a with ⟨_ | a, ha⟩ <;> rcases b with ⟨_ | b, hb⟩
      · exact absurd hab (lt_irrefl _)
      · dsimp only
        rw [OrderedSignedPartition.minAbs_def, OrderedSignedPartition.minAbs_def]
        have h0 : ((stdBlocks π ⟨2 * 0, by omega⟩).image Int.natAbs).min'
            ((stdBlocks_nonempty π _).image Int.natAbs) = 0 := by
          change ((π.blocks 0).image Int.natAbs).min' _ = 0
          rw [← π.minAbs_def, π.minAbs_zero]
        have hb' : ((stdBlocks π ⟨2 * (b + 1), by omega⟩).image Int.natAbs).min'
            ((stdBlocks_nonempty π _).image Int.natAbs) = nthPairMin π ⟨b, by omega⟩ := by
          rw [← hmin_eq_finset ⟨b, by omega⟩]
          congr 2
        change ((stdBlocks π ⟨2 * 0, by omega⟩).image Int.natAbs).min' _ <
          ((stdBlocks π ⟨2 * (b + 1), by omega⟩).image Int.natAbs).min' _
        rw [h0, hb']
        exact nthPairMin_pos π ⟨b, by omega⟩
      · exact absurd (Fin.lt_def.mp hab) (Nat.not_lt_zero _)
      · dsimp only
        rw [OrderedSignedPartition.minAbs_def, OrderedSignedPartition.minAbs_def]
        have ha' : ((stdBlocks π ⟨2 * (a + 1), by omega⟩).image Int.natAbs).min'
            ((stdBlocks_nonempty π _).image Int.natAbs) = nthPairMin π ⟨a, by omega⟩ := by
          rw [← hmin_eq_finset ⟨a, by omega⟩]
          congr 2
        have hb' : ((stdBlocks π ⟨2 * (b + 1), by omega⟩).image Int.natAbs).min'
            ((stdBlocks_nonempty π _).image Int.natAbs) = nthPairMin π ⟨b, by omega⟩ := by
          rw [← hmin_eq_finset ⟨b, by omega⟩]
          congr 2
        change ((stdBlocks π ⟨2 * (a + 1), by omega⟩).image Int.natAbs).min' _ <
          ((stdBlocks π ⟨2 * (b + 1), by omega⟩).image Int.natAbs).min' _
        rw [ha', hb']
        exact strictMono_nthPairMin π
          (Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hab)))

private lemma blocks_standardize {n k : ℕ} (π : OrderedSignedPartition n k)
    (b : Fin (2 * k + 1)) : π.standardize.blocks b = stdBlocks π b := rfl

@[simp, grind =]
lemma toFinpartition_standardize {n k : ℕ} (π : OrderedSignedPartition n k) :
    π.standardize.toOrderedSignedPartition.toFinpartition = π.toFinpartition := by
  ext B
  simp only [toFinpartition_def, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b', hb'⟩ ↦ ?_⟩
  · rw [blocks_standardize] at hb
    obtain ⟨b', hb'⟩ := stdBlocks_eq_orig π b
    exact ⟨b', hb'.symm.trans hb⟩
  · obtain ⟨b, hb⟩ := stdBlocks_surj_orig π b'
    exact ⟨b, by rw [blocks_standardize]; exact hb.trans hb'⟩

end OrderedSignedPartition

namespace StandardSignedPartition

private lemma pair_neg_symm {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin k) :
    ρ.blocks ⟨2 * i.1 + 1, by omega⟩ = (ρ.blocks ⟨2 * i.1 + 2, by omega⟩).image Neg.neg := by
  rw [ρ.pair_neg_eq i, Finset.image_image]
  ext x; simp

private lemma strictMono_eq_of_image_eq {k : ℕ} {f₁ f₂ : Fin k → ℕ}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) : f₁ = f₂ := by
  funext i
  rcases i with ⟨iv, hiv⟩
  induction iv using Nat.strong_induction_on with
  | ind iv ih =>
    have h1 : f₁ ⟨iv, hiv⟩ ∈ Finset.univ.image f₂ :=
      himg ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ _)
    rcases Finset.mem_image.mp h1 with ⟨⟨m₁, hm₁⟩, _, hfm1⟩
    have hm1_ge : iv ≤ m₁ := by
      by_contra hlt
      have hm1_lt : m₁ < iv := Nat.lt_of_not_ge hlt
      have heq := ih m₁ hm1_lt hm₁
      have hsm := hf₁ (show (⟨m₁, hm₁⟩ : Fin k) < ⟨iv, hiv⟩ from Fin.mk_lt_mk.mpr hm1_lt)
      omega
    have h2 : f₂ ⟨iv, hiv⟩ ∈ Finset.univ.image f₁ :=
      himg.symm ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ _)
    rcases Finset.mem_image.mp h2 with ⟨⟨m₂, hm₂⟩, _, hfm2⟩
    have hm2_ge : iv ≤ m₂ := by
      by_contra hlt
      have hm2_lt : m₂ < iv := Nat.lt_of_not_ge hlt
      have heq := ih m₂ hm2_lt hm₂
      have hsm := hf₂ (show (⟨m₂, hm₂⟩ : Fin k) < ⟨iv, hiv⟩ from Fin.mk_lt_mk.mpr hm2_lt)
      omega
    have hle12 : f₂ ⟨iv, hiv⟩ ≤ f₂ ⟨m₁, hm₁⟩ := hf₂.monotone (Fin.mk_le_mk.mpr hm1_ge)
    have hle21 : f₁ ⟨iv, hiv⟩ ≤ f₁ ⟨m₂, hm₂⟩ := hf₁.monotone (Fin.mk_le_mk.mpr hm2_ge)
    omega

private lemma evenMinSet_eq_positiveMinima {n k : ℕ} (ρ : StandardSignedPartition n k) :
    Finset.univ.image (fun i : Fin k ↦ ρ.minAbs ⟨2 * i.1 + 2, by omega⟩) =
      (ρ.toOrderedSignedPartition.toFinpartition.parts.filter fun B ↦ (0 : ℤ) ∉ B).image
        fun B ↦ if hB : B.Nonempty then (B.image Int.natAbs).min' (hB.image Int.natAbs) else 0 := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
    OrderedSignedPartition.parts_toFinpartition]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨B, ⟨⟨b, hbB⟩, hb0⟩, hBm⟩ ↦ ?_⟩
  · refine ⟨ρ.blocks ⟨2 * i.1 + 2, by omega⟩, ⟨⟨⟨2 * i.1 + 2, by omega⟩, rfl⟩,
      ρ.zero_notMem_of_ne_zero (by simp [Fin.ext_iff])⟩, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true (ρ.nonempty _))]; exact hi
  · subst hbB
    have hbne : b ≠ 0 := fun h0 ↦ hb0 (h0 ▸ ρ.zero_mem_zeroBlock)
    rw [dite_eq_left_of_eq_true (eq_true (ρ.nonempty b))] at hBm
    change ρ.minAbs b = m at hBm
    rcases b with ⟨_ | mv, hmv⟩
    · exact absurd rfl hbne
    · rcases Nat.mod_two_eq_zero_or_one mv with hm0 | hm1
      · have hb : (⟨mv + 1, hmv⟩ : Fin (2 * k + 1)) = ⟨2 * (mv / 2) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hb] at hBm
        refine ⟨⟨mv / 2, by omega⟩, ?_⟩
        rw [ρ.minAbs_pair_even ⟨mv / 2, by omega⟩]; exact hBm
      · have hb : (⟨mv + 1, hmv⟩ : Fin (2 * k + 1)) = ⟨2 * (mv / 2) + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hb] at hBm
        exact ⟨⟨mv / 2, by omega⟩, hBm⟩

/-- Two standard signed set partitions with the same underlying set of blocks (`Finpartition`) are
equal. -/
theorem eq_of_toFinpartition_eq {n k : ℕ} {ρ₁ ρ₂ : StandardSignedPartition n k}
    (h : ρ₁.toOrderedSignedPartition.toFinpartition =
      ρ₂.toOrderedSignedPartition.toFinpartition) : ρ₁ = ρ₂ := by
  have hparts : ∀ b : Fin (2 * k + 1), ∃ b' : Fin (2 * k + 1), ρ₁.blocks b = ρ₂.blocks b' := by
    intro b
    have hmem : ρ₁.blocks b ∈ ρ₂.toOrderedSignedPartition.toFinpartition.parts := by
      rw [← h, OrderedSignedPartition.parts_toFinpartition]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
    rw [OrderedSignedPartition.parts_toFinpartition, Finset.mem_image] at hmem
    obtain ⟨b', _, hb'⟩ := hmem
    exact ⟨b', hb'.symm⟩
  have h0 : ρ₁.blocks 0 = ρ₂.blocks 0 := by
    obtain ⟨b', hb'⟩ := hparts 0
    have hz : (0 : ℤ) ∈ ρ₂.blocks b' := hb' ▸ ρ₁.zero_mem_zeroBlock
    have hb0 : b' = 0 := by
      by_contra hne
      exact ρ₂.zero_notMem_of_ne_zero hne hz
    rw [hb', hb0]
  let f₁ : Fin k → ℕ := fun i ↦ ρ₁.minAbs ⟨2 * i.1 + 2, by omega⟩
  let f₂ : Fin k → ℕ := fun i ↦ ρ₂.minAbs ⟨2 * i.1 + 2, by omega⟩
  have hf₁ : StrictMono f₁ := fun a b hab ↦ ρ₁.minAbs_pair_lt_of_lt hab
  have hf₂ : StrictMono f₂ := fun a b hab ↦ ρ₂.minAbs_pair_lt_of_lt hab
  have hmin_set : Finset.univ.image f₁ = Finset.univ.image f₂ := by
    dsimp [f₁, f₂]
    rw [evenMinSet_eq_positiveMinima ρ₁, evenMinSet_eq_positiveMinima ρ₂, h]
  have hmin_eq : ∀ i : Fin k, f₁ i = f₂ i :=
    congrFun (strictMono_eq_of_image_eq hf₁ hf₂ hmin_set)
  have heven : ∀ i : Fin k,
      ρ₁.blocks ⟨2 * i.1 + 2, by omega⟩ = ρ₂.blocks ⟨2 * i.1 + 2, by omega⟩ := by
    intro i
    obtain ⟨b', hb'⟩ := hparts ⟨2 * i.1 + 2, by omega⟩
    have hm1 : (ρ₁.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ ρ₁.blocks ⟨2 * i.1 + 2, by omega⟩ :=
      ρ₁.minAbs_mem_even i
    have hm2 : (ρ₂.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈ ρ₂.blocks ⟨2 * i.1 + 2, by omega⟩ :=
      ρ₂.minAbs_mem_even i
    have hfi : ρ₁.minAbs ⟨2 * i.1 + 2, by omega⟩ = ρ₂.minAbs ⟨2 * i.1 + 2, by omega⟩ := hmin_eq i
    rw [hfi, hb'] at hm1
    by_contra hne
    have hdisj : Disjoint (ρ₂.blocks b') (ρ₂.blocks ⟨2 * i.1 + 2, by omega⟩) :=
      ρ₂.pairwiseDisjoint fun hbb ↦ hne (hb'.trans (congrArg ρ₂.blocks hbb))
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  ext b x
  rcases b with ⟨_ | mv, hmv⟩
  · rw [show (⟨0, hmv⟩ : Fin (2 * k + 1)) = 0 from rfl, h0]
  · rcases Nat.mod_two_eq_zero_or_one mv with hm0 | hm1
    · have hb : (⟨mv + 1, hmv⟩ : Fin (2 * k + 1)) = ⟨2 * (mv / 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hb, ρ₁.pair_neg_symm ⟨mv / 2, by omega⟩, ρ₂.pair_neg_symm ⟨mv / 2, by omega⟩,
        heven ⟨mv / 2, by omega⟩]
    · have hb : (⟨mv + 1, hmv⟩ : Fin (2 * k + 1)) = ⟨2 * (mv / 2) + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hb, heven ⟨mv / 2, by omega⟩]

/-- Standardized letter complement $f(\pi) = \mathrm{std}(\pi^c)$ on $S_B(\langle n \rangle, k)$.
-/
@[expose] def standardComplement {n k : ℕ} (ρ : StandardSignedPartition n k) :
    StandardSignedPartition n k :=
  ρ.toOrderedSignedPartition.complement.standardize

lemma standardComplement_def {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ρ.standardComplement = ρ.toOrderedSignedPartition.complement.standardize := rfl

lemma toFinpartition_standardComplement {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ρ.standardComplement.toOrderedSignedPartition.toFinpartition.parts =
      ρ.toOrderedSignedPartition.toFinpartition.parts.image
        (fun B ↦ B.image (signedComplement n)) := by
  rw [standardComplement_def, OrderedSignedPartition.toFinpartition_standardize]
  ext B
  simp only [OrderedSignedPartition.parts_toFinpartition,
    OrderedSignedPartition.complement_blocks, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨ρ.blocks b, ⟨b, rfl⟩, hb⟩, ?_⟩
  rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨b, rfl⟩

/-- `standardComplement` is an involution ($f^2(\pi) = \pi$) on $S_B(\langle n \rangle, k)$. -/
@[simp, grind =]
theorem standardComplement_standardComplement {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ρ.standardComplement.standardComplement = ρ := by
  refine eq_of_toFinpartition_eq (Finpartition.ext ?_)
  rw [toFinpartition_standardComplement, toFinpartition_standardComplement, Finset.image_image]
  have himg : ∀ b : Fin (2 * k + 1),
      ((ρ.blocks b).image (signedComplement n)).image (signedComplement n) = ρ.blocks b :=
    fun b ↦ by
      ext x
      simp only [Finset.mem_image]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rwa [signedComplement_signedComplement (ρ.subset_signedRange b hz)]
      · exact ⟨signedComplement n x, ⟨x, hx, rfl⟩,
          signedComplement_signedComplement (ρ.subset_signedRange b hx)⟩
  ext B
  simp only [OrderedSignedPartition.parts_toFinpartition, Finset.mem_image, Finset.mem_univ,
    true_and, Function.comp_apply]
  refine ⟨?_, fun ⟨b, hb⟩ ↦ ⟨ρ.blocks b, ⟨b, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, (himg b).symm⟩
  · rw [himg b]; exact hb

/-- Standardization complement $f(\pi) = \mathrm{std}(\pi^c)$ as a self-equivalence of
$S_B(\langle n \rangle, k)$. -/
@[expose] def standardComplementEquiv (n k : ℕ) :
    StandardSignedPartition n k ≃ StandardSignedPartition n k :=
  ⟨standardComplement, standardComplement, standardComplement_standardComplement,
    standardComplement_standardComplement⟩

@[simp, grind =]
lemma standardComplementEquiv_apply (n k : ℕ) (ρ : StandardSignedPartition n k) :
    standardComplementEquiv n k ρ = ρ.standardComplement := rfl

@[simp, grind =]
lemma standardComplementEquiv_symm_apply (n k : ℕ) (ρ : StandardSignedPartition n k) :
    (standardComplementEquiv n k).symm ρ = ρ.standardComplement := rfl

end StandardSignedPartition

end Papers.arxiv_2404_14439
