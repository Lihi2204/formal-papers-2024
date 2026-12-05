module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Roger Lin, Shu-Yen Pan, "A
   Recursive Relation for Bipartition Numbers", arXiv:2406.14851,
   https://arxiv.org/abs/2406.14851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

/-!
# Partitions, Bipartitions, Transposition, and Degenerate Bipartitions

Formalization of Section 1 (definitions and Euler's pentagonal recurrence) and Section 2.1
(partitions, bipartitions, transposition, and degenerate bipartitions) of Yen-Chi Roger Lin and
Shu-Yen Pan, *A Recursive Relation for Bipartition Numbers* (`arXiv:2406.14851v1`):

- **Partition counts and Euler's pentagonal recurrence (`Nat`, `ℤ`)**:
  `partitionCount` ($p(n)$), `partitionCountInt` ($p(x)$ extended by $0$ to $x < 0$),
  `halfPartitionCount` ($p(n/2)$ with $p(n/2) = 0$ for odd $n$), low values $p(0)$ through
  $p(4)$, and Euler's pentagonal recurrence in `Finset.Icc` and bilateral `finsum` forms.
- **Bipartition counts (`TauCeti.SymmetricFunction.Bipartition`)**:
  `bipartitionCount` ($p_2(n)$), `bipartitionCountInt` ($p_2(x)$ extended by $0$ to $x < 0$),
  antidiagonal and range-sum convolution formulas, and low values $p_2(0) = 1$, $p_2(1) = 2$,
  $p_2(2) = 5$, $p_2(3) = 10$, $p_2(4) = 20$.
- **Transpose and degenerate bipartitions**:
  the involution `bipartitionTranspose` ($\Sigma^{\mathrm{t}} = \binom{\mu}{\lambda}$), the
  predicate `IsDegenerateBipartition`, the canonical equivalence `isDegenerateBipartitionEquiv`
  onto `if _ : Even n then (n / 2).Partition else Empty`, and the cardinality theorem
  `card_filter_isDegenerate_bipartition` ($|\{\Sigma \in \mathcal{P}_2(n) \mid \Sigma^{\mathrm{t}} =
  \Sigma\}| = p(n/2)$).

## Main declarations

- `partitionCount`, `partitionCountInt`, `halfPartitionCount`,
  `partitionCount_eq_sum_Icc_pentagonal`, `partitionCount_eq_finsum_pentagonal`,
  `partitionCount_eq_finsum_pentagonal_mul`, `partitionCount_zero`, `partitionCount_one`,
  `partitionCount_two`, `partitionCount_three`, `partitionCount_four`.
- `bipartitionCount`, `bipartitionCountInt`, `bipartitionCount_eq_sum_antidiagonal`,
  `bipartitionCount_eq_sum_range`, `bipartitionCount_zero`, `bipartitionCount_one`,
  `bipartitionCount_two`, `bipartitionCount_three`, `bipartitionCount_four`.
- `bipartitionExt`, `bipartitionTranspose`, `bipartitionTranspose_involutive`,
  `bipartitionTranspose_injective`, `IsDegenerateBipartition`,
  `isDegenerateBipartition_iff_parts`, `isDegenerateBipartitionEquivOfEven`,
  `isDegenerateBipartitionEquiv`, `card_filter_isDegenerate_bipartition`.

## Source correspondence

Source file: `bipartition.tex` (`arXiv:2406.14851v1`), Sections 1
and 2.1:

- Section 1 (lines 36–44): `partitionCount`, `partitionCountInt`,
  `partitionCount_eq_sum_Icc_pentagonal`, `partitionCount_eq_finsum_pentagonal`,
  `partitionCount_eq_finsum_pentagonal_mul`.
- Section 2.1 (lines 71–90): `bipartitionCount`, `bipartitionCountInt`,
  `bipartitionCount_eq_sum_antidiagonal`, `halfPartitionCount`, `bipartitionTranspose`,
  `IsDegenerateBipartition`, `isDegenerateBipartitionEquiv`,
  `card_filter_isDegenerate_bipartition`.
-/

public section

namespace Papers.arxiv_2406_14851

open TauCeti.SymmetricFunction
open scoped Finset

/-! ### Partition and Bipartition Counts and Euler's Pentagonal Recurrence -/

/-- The integer partition number $p(n) = |\mathcal{P}(n)|$. -/
noncomputable def partitionCount (n : ℕ) : ℕ :=
  Fintype.card n.Partition

/-- Definitional expansion of `partitionCount`. -/
theorem partitionCount_def (n : ℕ) : partitionCount n = Fintype.card n.Partition := by
  rfl

@[simp, grind =]
theorem partitionCount_zero : partitionCount 0 = 1 := by
  rw [partitionCount_def, Fintype.card_unique]

@[simp, grind =]
theorem partitionCount_one : partitionCount 1 = 1 := by
  rw [partitionCount_def, Fintype.card_unique]

/-- Zero-extended integer partition function on $\mathbb{Z}$, returning $p(x)$ for $x \ge 0$ and
$0$ for $x < 0$. -/
noncomputable def partitionCountInt (x : ℤ) : ℕ :=
  Int.extendZero partitionCount x

/-- Definitional expansion of `partitionCountInt`. -/
theorem partitionCountInt_def (x : ℤ) :
    partitionCountInt x = Int.extendZero partitionCount x := by
  rfl

@[simp, grind =]
theorem partitionCountInt_natCast (n : ℕ) : partitionCountInt (n : ℤ) = partitionCount n :=
  Int.extendZero_natCast partitionCount n

@[simp, grind =]
theorem partitionCountInt_zero : partitionCountInt 0 = 1 := by
  simpa using partitionCountInt_natCast 0

@[simp, grind =]
theorem partitionCountInt_of_neg {x : ℤ} (hx : x < 0) : partitionCountInt x = 0 :=
  Int.extendZero_of_neg partitionCount hx

theorem partitionCountInt_of_nonneg {x : ℤ} (hx : 0 ≤ x) :
    partitionCountInt x = partitionCount x.toNat :=
  Int.extendZero_of_nonneg partitionCount hx

/-- Half-argument partition count $p(n/2)$, equal to `partitionCount (n / 2)` when `n` is even
and `0` when `n` is odd. -/
noncomputable def halfPartitionCount (n : ℕ) : ℕ :=
  if Even n then partitionCount (n / 2) else 0

/-- Definitional expansion of `halfPartitionCount`. -/
theorem halfPartitionCount_def (n : ℕ) :
    halfPartitionCount n = if Even n then partitionCount (n / 2) else 0 := by
  rfl

@[simp, grind =]
theorem halfPartitionCount_two_mul (m : ℕ) : halfPartitionCount (2 * m) = partitionCount m := by
  rw [halfPartitionCount_def, ite_eq_left (even_two_mul m), Nat.mul_div_right m two_pos]

@[simp, grind =]
theorem halfPartitionCount_two_mul_add_one (m : ℕ) : halfPartitionCount (2 * m + 1) = 0 := by
  rw [halfPartitionCount_def, ite_eq_right (Nat.not_even_two_mul_add_one m)]

@[simp, grind =]
theorem halfPartitionCount_zero : halfPartitionCount 0 = 1 := by
  simpa using halfPartitionCount_two_mul 0

/-- Evaluation of `halfPartitionCount n` when `n` is even. -/
theorem halfPartitionCount_eq_of_even {n : ℕ} (hn : Even n) :
    halfPartitionCount n = partitionCount (n / 2) := by
  rw [halfPartitionCount_def, ite_eq_left hn]

/-- Evaluation of `halfPartitionCount n` when `n` is odd. -/
theorem halfPartitionCount_eq_zero_of_odd {n : ℕ} (hn : Odd n) : halfPartitionCount n = 0 := by
  rw [halfPartitionCount_def, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

/-- **Euler's pentagonal recurrence for `partitionCount`** over a bounded `Finset.Icc` interval:
for `1 ≤ n`,
`p(n) = ∑_{k ∈ [-n, n] \ {0}, pentagonal k ≤ n} (-1)^(k - 1) p(n - pentagonal k)`. -/
theorem partitionCount_eq_sum_Icc_pentagonal {n : ℕ} (hn : 1 ≤ n) :
    (partitionCount n : ℤ) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
        Int.negOnePow (k - 1) * (partitionCount (n - pentagonal k) : ℤ) := by
  simpa only [partitionCount_def] using Nat.Partition.card_partition_eq_sum_pentagonal hn

/-- **Euler's pentagonal recurrence for `partitionCount`** in bilateral `finsum` form with
`pentagonal k` shifts: for `1 ≤ n`,
`p(n) = ∑ᶠ k : ℤ, if k = 0 then 0 else (-1)^(k - 1) * p((n : ℤ) - pentagonal k)`. -/
theorem partitionCount_eq_finsum_pentagonal {n : ℕ} (hn : 1 ≤ n) :
    (partitionCount n : ℤ) =
      ∑ᶠ k : ℤ,
        if k = 0 then 0
        else Int.negOnePow (k - 1) * (partitionCountInt ((n : ℤ) - pentagonal k) : ℤ) := by
  rw [partitionCount_eq_sum_Icc_pentagonal hn]
  have hfin :
      (∑ᶠ k : ℤ,
          if k = 0 then (0 : ℤ)
          else Int.negOnePow (k - 1) * (partitionCountInt ((n : ℤ) - pentagonal k) : ℤ)) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          if k = 0 then (0 : ℤ)
          else Int.negOnePow (k - 1) * (partitionCountInt ((n : ℤ) - pentagonal k) : ℤ) := by
    refine Int.finsum_eq_sum_Icc_symm fun k hk ↦ ?_
    have hgt : n < pentagonal k := by
      by_contra! hle
      have habs : k.natAbs ≤ n := natAbs_le_of_pentagonal_le hle
      rw [← Int.natCast_natAbs] at hk
      omega
    have hneg : (n : ℤ) - pentagonal k < 0 := by omega
    rw [partitionCountInt_of_neg hneg, Nat.cast_zero, mul_zero, ite_self]
  rw [hfin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkn : k ≠ 0 ∧ pentagonal k ≤ n
  · rw [ite_eq_left hkn, ite_eq_right hkn.1,
      show (n : ℤ) - pentagonal k = ((n - pentagonal k : ℕ) : ℤ) by omega,
      partitionCountInt_natCast]
  · rw [ite_eq_right hkn]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
    · have hgt : n < pentagonal k := by omega
      have hneg : (n : ℤ) - pentagonal k < 0 := by omega
      rw [ite_eq_right hk0, partitionCountInt_of_neg hneg, Nat.cast_zero, mul_zero]

/-- **Euler's pentagonal recurrence for `partitionCount`** in bilateral `finsum` form with explicit
`k * (3 * k - 1) / 2` shifts: for `1 ≤ n`,
`p(n) = ∑ᶠ k : ℤ, if k = 0 then 0 else (-1)^(k - 1) * p((n : ℤ) - k * (3 * k - 1) / 2)`. -/
theorem partitionCount_eq_finsum_pentagonal_mul {n : ℕ} (hn : 1 ≤ n) :
    (partitionCount n : ℤ) =
      ∑ᶠ k : ℤ,
        if k = 0 then 0
        else Int.negOnePow (k - 1) *
          (partitionCountInt ((n : ℤ) - k * (3 * k - 1) / 2) : ℤ) := by
  simpa only [natCast_pentagonal] using partitionCount_eq_finsum_pentagonal hn

private lemma pentagonal_le_four_cases {k : ℤ} (hk0 : k ≠ 0) (hk : pentagonal k ≤ 4) :
    k = 1 ∨ k = -1 := by
  have h2 : k * (3 * k - 1) ≤ 8 := by
    rw [← two_mul_natCast_pentagonal]
    omega
  have hk_gt : k < 2 := by by_contra!; nlinarith
  have hk_lt : -2 < k := by by_contra!; nlinarith
  omega

private lemma filter_Icc_pentagonal_eq_pair {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {1, -1} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    exact pentagonal_le_four_cases hk.2.1 (hk.2.2.trans hn4)
  · rintro (rfl | rfl)
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have hp1 : pentagonal 1 = 1 := by simp [pentagonal_def]
      omega
    · refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have hpneg1 : pentagonal (-1) = 2 := by simp [pentagonal_def]
      omega

private theorem partitionCount_eq_of_pentagonal_eval {n m : ℕ} (hn : 1 ≤ n)
    (hsum : (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
      Int.negOnePow (k - 1) * (partitionCount (n - pentagonal k) : ℤ)) = m) :
    partitionCount n = m := by
  have hz : (partitionCount n : ℤ) = m := (partitionCount_eq_sum_Icc_pentagonal hn).trans hsum
  omega

/-- There are `2` partitions of `2`. -/
theorem partitionCount_two : partitionCount 2 = 2 := by
  apply partitionCount_eq_of_pentagonal_eval (by decide)
  rw [filter_Icc_pentagonal_eq_pair (by decide) (by decide), Finset.sum_pair (by decide)]
  have h2 : (Int.negOnePow 2 : ℤ) = 1 := by decide
  norm_num [pentagonal_def, h2]

/-- There are `3` partitions of `3`. -/
theorem partitionCount_three : partitionCount 3 = 3 := by
  apply partitionCount_eq_of_pentagonal_eval (by decide)
  rw [filter_Icc_pentagonal_eq_pair (by decide) (by decide), Finset.sum_pair (by decide)]
  have h2 : (Int.negOnePow 2 : ℤ) = 1 := by decide
  norm_num [pentagonal_def, h2, partitionCount_two]

/-- There are `5` partitions of `4`. -/
theorem partitionCount_four : partitionCount 4 = 5 := by
  apply partitionCount_eq_of_pentagonal_eval (by decide)
  rw [filter_Icc_pentagonal_eq_pair (by decide) (by decide), Finset.sum_pair (by decide)]
  have h2 : (Int.negOnePow 2 : ℤ) = 1 := by decide
  norm_num [pentagonal_def, h2, partitionCount_two, partitionCount_three]

/-- The bipartition number $p_2(n) = |\mathcal{P}_2(n)|$ counting pairs $(\lambda, \mu)$ of
partitions with $|\lambda| + |\mu| = n$. -/
noncomputable def bipartitionCount (n : ℕ) : ℕ :=
  Fintype.card (Bipartition n)

/-- Definitional expansion of `bipartitionCount`. -/
theorem bipartitionCount_def (n : ℕ) :
    bipartitionCount n = Fintype.card (Bipartition n) := by
  rfl

/-- Antidiagonal convolution formula for bipartition numbers:
$p_2(n) = \sum_{a + b = n} p(a) p(b)$. -/
theorem bipartitionCount_eq_sum_antidiagonal (n : ℕ) :
    bipartitionCount n =
      ∑ p ∈ Finset.antidiagonal n, partitionCount p.1 * partitionCount p.2 := by
  rw [bipartitionCount_def, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, ← partitionCount_def]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ partitionCount k * partitionCount (n - k)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Range-sum convolution formula $p_2(n) = \sum_{k = 0}^n p(k) p(n - k)$. -/
theorem bipartitionCount_eq_sum_range (n : ℕ) :
    bipartitionCount n =
      ∑ k ∈ Finset.range (n + 1), partitionCount k * partitionCount (n - k) := by
  rw [bipartitionCount_eq_sum_antidiagonal, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

@[simp, grind =]
theorem bipartitionCount_zero : bipartitionCount 0 = 1 := by
  simp [bipartitionCount_eq_sum_antidiagonal]

/-- There are `2` bipartitions of `1`. -/
theorem bipartitionCount_one : bipartitionCount 1 = 2 := by
  simp [bipartitionCount_eq_sum_range, Finset.sum_range_succ]

/-- There are `5` bipartitions of `2`. -/
theorem bipartitionCount_two : bipartitionCount 2 = 5 := by
  simp [bipartitionCount_eq_sum_range, Finset.sum_range_succ, partitionCount_two]

/-- There are `10` bipartitions of `3`. -/
theorem bipartitionCount_three : bipartitionCount 3 = 10 := by
  simp [bipartitionCount_eq_sum_range, Finset.sum_range_succ, partitionCount_two,
    partitionCount_three]

/-- There are `20` bipartitions of `4`. -/
theorem bipartitionCount_four : bipartitionCount 4 = 20 := by
  simp [bipartitionCount_eq_sum_range, Finset.sum_range_succ, partitionCount_two,
    partitionCount_three, partitionCount_four]

/-- Zero-extended bipartition function on $\mathbb{Z}$, returning $p_2(x)$ for $x \ge 0$ and
$0$ for $x < 0$. -/
noncomputable def bipartitionCountInt (x : ℤ) : ℕ :=
  Int.extendZero bipartitionCount x

/-- Definitional expansion of `bipartitionCountInt`. -/
theorem bipartitionCountInt_def (x : ℤ) :
    bipartitionCountInt x = Int.extendZero bipartitionCount x := by
  rfl

@[simp, grind =]
theorem bipartitionCountInt_natCast (n : ℕ) : bipartitionCountInt (n : ℤ) = bipartitionCount n :=
  Int.extendZero_natCast bipartitionCount n

@[simp, grind =]
theorem bipartitionCountInt_zero : bipartitionCountInt 0 = 1 := by
  simpa using bipartitionCountInt_natCast 0

@[simp, grind =]
theorem bipartitionCountInt_of_neg {x : ℤ} (hx : x < 0) : bipartitionCountInt x = 0 :=
  Int.extendZero_of_neg bipartitionCount hx

theorem bipartitionCountInt_of_nonneg {x : ℤ} (hx : 0 ≤ x) :
    bipartitionCountInt x = bipartitionCount x.toNat :=
  Int.extendZero_of_nonneg bipartitionCount hx

/-! ### Transpose and Degenerate Bipartitions -/

/-- Extensionality for `Bipartition n` via the first weight and the two part multisets. -/
theorem bipartitionExt {n : ℕ} {σ τ : Bipartition n} (h₁ : σ.1.1 = τ.1.1)
    (h₂ : σ.2.1.parts = τ.2.1.parts) (h₃ : σ.2.2.parts = τ.2.2.parts) : σ = τ := by
  rcases σ with ⟨⟨k₁, hk₁⟩, p₁, q₁⟩
  rcases τ with ⟨⟨k₂, hk₂⟩, p₂, q₂⟩
  dsimp only at h₁ h₂ h₃
  subst h₁
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.Partition.ext h₂) (Nat.Partition.ext h₃)))

/-- Transpose of a bipartition $\Sigma = \binom{\lambda}{\mu}$, sending it to
$\Sigma^{\mathrm{t}} = \binom{\mu}{\lambda}$. -/
def bipartitionTranspose {n : ℕ} (σ : Bipartition n) : Bipartition n :=
  ⟨⟨n - σ.1.1, Nat.lt_succ_of_le (Nat.sub_le n σ.1.1)⟩,
    (σ.2.2,
      Equiv.cast (congrArg Nat.Partition (Nat.sub_sub_self (Nat.le_of_lt_succ σ.1.2)).symm)
        σ.2.1)⟩

/-- Definitional expansion of `bipartitionTranspose`. -/
theorem bipartitionTranspose_def {n : ℕ} (σ : Bipartition n) :
    bipartitionTranspose σ =
      ⟨⟨n - σ.1.1, Nat.lt_succ_of_le (Nat.sub_le n σ.1.1)⟩,
        (σ.2.2,
          Equiv.cast (congrArg Nat.Partition (Nat.sub_sub_self (Nat.le_of_lt_succ σ.1.2)).symm)
            σ.2.1)⟩ := by
  rfl

@[simp, grind =]
theorem fst_bipartitionTranspose {n : ℕ} (σ : Bipartition n) :
    (bipartitionTranspose σ).1.1 = n - σ.1.1 := by
  rfl

@[simp, grind =]
theorem bipartitionTranspose_snd_fst_parts {n : ℕ} (σ : Bipartition n) :
    (bipartitionTranspose σ).2.1.parts = σ.2.2.parts := by
  rfl

@[simp, grind =]
theorem bipartitionTranspose_snd_snd_parts {n : ℕ} (σ : Bipartition n) :
    (bipartitionTranspose σ).2.2.parts = σ.2.1.parts := by
  exact TauCeti.parts_equivCast (Nat.sub_sub_self (Nat.le_of_lt_succ σ.1.2)).symm σ.2.1

@[simp, grind =]
theorem bipartitionTranspose_transpose {n : ℕ} (σ : Bipartition n) :
    bipartitionTranspose (bipartitionTranspose σ) = σ := by
  refine bipartitionExt ?_ ?_ ?_
  · rw [fst_bipartitionTranspose, fst_bipartitionTranspose]
    exact Nat.sub_sub_self (Nat.le_of_lt_succ σ.1.2)
  · simp
  · simp

/-- Transposition of bipartitions is an involution. -/
theorem bipartitionTranspose_involutive (n : ℕ) :
    Function.Involutive (bipartitionTranspose (n := n)) :=
  bipartitionTranspose_transpose

/-- Transposition of bipartitions is injective. -/
theorem bipartitionTranspose_injective (n : ℕ) :
    Function.Injective (bipartitionTranspose (n := n)) :=
  (bipartitionTranspose_involutive n).injective

/-- A bipartition $\Sigma$ is degenerate if $\Sigma^{\mathrm{t}} = \Sigma$. -/
def IsDegenerateBipartition {n : ℕ} (σ : Bipartition n) : Prop :=
  bipartitionTranspose σ = σ

/-- Equivalence characterizing `IsDegenerateBipartition`. -/
theorem isDegenerateBipartition_iff {n : ℕ} (σ : Bipartition n) :
    IsDegenerateBipartition σ ↔ bipartitionTranspose σ = σ := by
  rfl

/-- Decidability of `IsDegenerateBipartition`. -/
instance instDecidablePredIsDegenerateBipartition (n : ℕ) :
    DecidablePred (IsDegenerateBipartition (n := n)) :=
  fun σ ↦ inferInstanceAs (Decidable (bipartitionTranspose σ = σ))

/-- Part-level characterization of degenerate bipartitions of `n`. -/
theorem isDegenerateBipartition_iff_parts {n : ℕ} (σ : Bipartition n) :
    IsDegenerateBipartition σ ↔ 2 * σ.1.1 = n ∧ σ.2.1.parts = σ.2.2.parts := by
  constructor
  · intro h
    have h1 : (bipartitionTranspose σ).1.1 = σ.1.1 :=
      congrArg (fun τ : Bipartition n ↦ τ.1.1) h
    have h2 : (bipartitionTranspose σ).2.1.parts = σ.2.1.parts :=
      congrArg (fun τ : Bipartition n ↦ τ.2.1.parts) h
    rw [fst_bipartitionTranspose] at h1
    rw [bipartitionTranspose_snd_fst_parts] at h2
    have hle : σ.1.1 ≤ n := Nat.le_of_lt_succ σ.1.2
    exact ⟨by omega, h2.symm⟩
  · rintro ⟨h1, h2⟩
    refine bipartitionExt ?_ ?_ ?_
    · rw [fst_bipartitionTranspose]
      omega
    · rw [bipartitionTranspose_snd_fst_parts]
      exact h2.symm
    · rw [bipartitionTranspose_snd_snd_parts]
      exact h2

/-- No bipartition of an odd natural number can be degenerate. -/
theorem isEmpty_isDegenerateBipartition_of_not_even {n : ℕ} (hn : ¬ Even n) :
    IsEmpty {σ : Bipartition n // IsDegenerateBipartition σ} := by
  refine ⟨fun σ ↦ hn ?_⟩
  have hdeg := (isDegenerateBipartition_iff_parts σ.1).mp σ.2
  exact ⟨σ.1.1.1, by omega⟩

/-- The first part-sum of a degenerate bipartition of `n` equals `n / 2`. -/
theorem fst_eq_div_two_of_isDegenerateBipartition {n : ℕ} {σ : Bipartition n}
    (h : IsDegenerateBipartition σ) : σ.1.1 = n / 2 := by
  have hdeg := (isDegenerateBipartition_iff_parts σ).mp h
  omega

/-- When `n` is even, degenerate bipartitions of `n` are canonically equivalent to partitions of
`n / 2`. -/
def isDegenerateBipartitionEquivOfEven {n : ℕ} (hn : Even n) :
    {σ : Bipartition n // IsDegenerateBipartition σ} ≃ (n / 2).Partition where
  toFun σ :=
    Equiv.cast (congrArg Nat.Partition (fst_eq_div_two_of_isDegenerateBipartition σ.2)) σ.1.2.1
  invFun p :=
    ⟨⟨⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩,
      (p, Equiv.cast (congrArg Nat.Partition (by
        obtain ⟨m, rfl⟩ := hn
        omega : n / 2 = n - n / 2)) p)⟩,
      by
        rw [isDegenerateBipartition_iff_parts]
        dsimp only
        refine ⟨by obtain ⟨m, rfl⟩ := hn; omega, ?_⟩
        exact (TauCeti.parts_equivCast (by obtain ⟨m, rfl⟩ := hn; omega) p).symm⟩
  left_inv σ := by
    apply Subtype.ext
    have hdeg := (isDegenerateBipartition_iff_parts σ.1).mp σ.2
    apply bipartitionExt
    · exact (fst_eq_div_two_of_isDegenerateBipartition σ.2).symm
    · exact TauCeti.parts_equivCast (fst_eq_div_two_of_isDegenerateBipartition σ.2) σ.1.2.1
    · dsimp only
      exact (TauCeti.parts_equivCast (by obtain ⟨m, rfl⟩ := hn; omega) _).trans
        ((TauCeti.parts_equivCast (fst_eq_div_two_of_isDegenerateBipartition σ.2)
          σ.1.2.1).trans hdeg.2)
  right_inv p := by
    apply Nat.Partition.ext
    dsimp only
    exact TauCeti.parts_equivCast rfl p

@[simp]
theorem isDegenerateBipartitionEquivOfEven_apply_parts {n : ℕ} (hn : Even n)
    (σ : {σ : Bipartition n // IsDegenerateBipartition σ}) :
    (isDegenerateBipartitionEquivOfEven hn σ).parts = σ.1.2.1.parts := by
  exact TauCeti.parts_equivCast (fst_eq_div_two_of_isDegenerateBipartition σ.2) σ.1.2.1

@[simp]
theorem isDegenerateBipartitionEquivOfEven_symm_apply_fst {n : ℕ} (hn : Even n)
    (p : (n / 2).Partition) :
    ((isDegenerateBipartitionEquivOfEven hn).symm p).1.1.1 = n / 2 := by
  rfl

@[simp]
theorem isDegenerateBipartitionEquivOfEven_symm_apply_snd_fst {n : ℕ} (hn : Even n)
    (p : (n / 2).Partition) :
    ((isDegenerateBipartitionEquivOfEven hn).symm p).1.2.1.parts = p.parts := by
  rfl

@[simp]
theorem isDegenerateBipartitionEquivOfEven_symm_apply_snd_snd {n : ℕ} (hn : Even n)
    (p : (n / 2).Partition) :
    ((isDegenerateBipartitionEquivOfEven hn).symm p).1.2.2.parts = p.parts := by
  change (Equiv.cast (congrArg Nat.Partition (by
    obtain ⟨m, rfl⟩ := hn
    omega : n / 2 = n - n / 2)) p).parts = p.parts
  exact TauCeti.parts_equivCast (by obtain ⟨m, rfl⟩ := hn; omega) p

/-- Canonical equivalence between degenerate bipartitions of `n` and
`if _ : Even n then (n / 2).Partition else Empty`. -/
def isDegenerateBipartitionEquiv (n : ℕ) :
    {σ : Bipartition n // IsDegenerateBipartition σ} ≃
      if _ : Even n then (n / 2).Partition else Empty :=
  if h : Even n then
    (isDegenerateBipartitionEquivOfEven h).trans (Equiv.cast (by simp [h]))
  else
    have he : IsEmpty {σ : Bipartition n // IsDegenerateBipartition σ} :=
      isEmpty_isDegenerateBipartition_of_not_even h
    (Equiv.equivOfIsEmpty {σ : Bipartition n // IsDegenerateBipartition σ} Empty).trans
      (Equiv.cast (by simp [h]))

/-- The number of degenerate bipartitions in $\mathcal{P}_2(n)$ equals $p(n/2)$ (and `0` if `n`
is odd). -/
theorem card_filter_isDegenerate_bipartition (n : ℕ) :
    #{σ : Bipartition n | IsDegenerateBipartition σ} = halfPartitionCount n := by
  rw [← Fintype.card_subtype]
  by_cases hn : Even n
  · rw [halfPartitionCount_eq_of_even hn, partitionCount_def]
    exact Fintype.card_congr (isDegenerateBipartitionEquivOfEven hn)
  · have he : IsEmpty {σ : Bipartition n // IsDegenerateBipartition σ} :=
      isEmpty_isDegenerateBipartition_of_not_even hn
    rw [Fintype.card_eq_zero, halfPartitionCount_eq_zero_of_odd (Nat.not_even_iff_odd.mp hn)]

end Papers.arxiv_2406_14851
