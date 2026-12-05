module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.DiscretePolyProjection
import Mathlib.Data.Nat.Log

/-!
# Discrete Interval Partitions and Recursive Dyadic Partitioning (`arXiv:2410.03041v4`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
discrete interval partitions, unnormalized total variation superadditivity, and recursive
dyadic partitioning (`prop:piecewise` parts (a)-(d), `r = 1` counterexample, `δ > 1`
counterexample).

## Main declarations

- **Interval partitions**: `IsIntervalPartition`, `exists_unique_mem_of_isIntervalPartition`,
  `pieceOf`, `sum_partition_eq`, `sum_pieceOf_inv_card_sq`, `intervalTotalVariation_univ`.
- **Superadditivity**: `totalVariationUnnorm`, `sum_totalVariationUnnorm_le`,
  `pow_mul_sum_totalVariationUnnorm_le`.
- **Recursive dyadic partitioning (`prop:piecewise`)**: `rdpIntervals`, `rdpPartition`,
  `isIntervalPartition_rdpPartition`, `intervalTotalVariation_le_of_mem_rdpPartition`,
  `bias_le_of_mem_rdpPartition`, `rdpPartition_shell_card_le`, `rdpPartition_card_le`,
  `rdpPartition_one_card_unbounded`, `prop_piecewise_delta_gt_one_counterexample`.

## Source correspondence

- Appendix D (`standalone_approx.tex:4–25`, `124–168`, `\label{prop:piecewise}`) of
  `arXiv:2410.03041v4`.

## Formalization notes

- `prop_piecewise_delta_gt_one_counterexample`: shows that part (c) of `\label{prop:piecewise}`
  cannot hold uniformly for `δ > 1`, so the sharp statement restricts to `0 < δ ≤ 1`.
- `rdpPartition_one_card_unbounded`: shows that at `r = 1`, recursive dyadic partitioning
  (`rdpPartition`) yields `log₂ n + 1` intervals on `θ = e_0` (`n = 2 ^ k`, `δ = 1 / 2`),
  whereas greedy variation partitioning in `PiecewisePolyApprox.lean` handles `r = 1`.
-/

public section

namespace Papers.arxiv_2410_03041

open Finset Real
open scoped BigOperators

/-! ### 1. Discrete Interval Partitions and Basic Total Variation Utilities -/

section IntervalPartitions

/-- Predicate asserting that `P` is a partition of `Fin n` into nonempty contiguous discrete
intervals. -/
def IsIntervalPartition (n : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ I ∈ P, I ∈ discreteIntervals n) ∧
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ

theorem isIntervalPartition_iff (n : ℕ) (P : Finset (Finset (Fin n))) :
    IsIntervalPartition n P ↔
      (∀ I ∈ P, I ∈ discreteIntervals n) ∧
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ := by
  rw [IsIntervalPartition]

/-- Every index `i : Fin n` lies in a unique interval `J ∈ P` of an interval partition. -/
theorem exists_unique_mem_of_isIntervalPartition {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) (i : Fin n) : ∃! J ∈ P, i ∈ J := by
  rw [isIntervalPartition_iff] at hP
  obtain ⟨J, hJ, hiJ⟩ := Finset.mem_biUnion.mp (hP.2.2 ▸ Finset.mem_univ i)
  exact ⟨J, ⟨hJ, hiJ⟩, fun K ⟨hK, hiK⟩ ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (hP.2.1 hK hJ hne) hiK hiJ⟩

/-- The unique interval in `P` containing `i` (defaulting to `{i}` if none exists). -/
noncomputable def pieceOf {n : ℕ} (P : Finset (Finset (Fin n))) (i : Fin n) :
    Finset (Fin n) :=
  if h : ∃ J ∈ P, i ∈ J then Classical.choose h else {i}

theorem pieceOf_def {n : ℕ} (P : Finset (Finset (Fin n))) (i : Fin n) :
    pieceOf P i = if h : ∃ J ∈ P, i ∈ J then Classical.choose h else {i} := by rw [pieceOf]

theorem pieceOf_mem {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) (i : Fin n) : pieceOf P i ∈ P := by
  obtain ⟨J, hJ, _⟩ := exists_unique_mem_of_isIntervalPartition hP i
  have hex : ∃ K ∈ P, i ∈ K := ⟨J, hJ⟩
  rw [pieceOf_def, dite_eq_left hex]; exact (Classical.choose_spec hex).1

theorem mem_pieceOf {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) (i : Fin n) : i ∈ pieceOf P i := by
  obtain ⟨J, hJ, _⟩ := exists_unique_mem_of_isIntervalPartition hP i
  have hex : ∃ K ∈ P, i ∈ K := ⟨J, hJ⟩
  rw [pieceOf_def, dite_eq_left hex]; exact (Classical.choose_spec hex).2

theorem pieceOf_eq_of_mem {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) {J : Finset (Fin n)} (hJ : J ∈ P) {i : Fin n}
    (hi : i ∈ J) : pieceOf P i = J := by
  obtain ⟨_, _, huniq⟩ := exists_unique_mem_of_isIntervalPartition hP i
  exact (huniq (pieceOf P i) ⟨pieceOf_mem hP i, mem_pieceOf hP i⟩).trans (huniq J ⟨hJ, hi⟩).symm

theorem pieceOf_mem_discreteIntervals {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) (i : Fin n) : pieceOf P i ∈ discreteIntervals n :=
  ((isIntervalPartition_iff n P).mp hP).1 _ (pieceOf_mem hP i)

theorem card_isIntervalPartition_pos {n : ℕ} (hn : 0 < n) {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) : 0 < P.card :=
  Finset.card_pos.mpr ⟨pieceOf P ⟨0, hn⟩, pieceOf_mem hP ⟨0, hn⟩⟩

theorem sum_partition_eq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = ∑ J ∈ P, ∑ i ∈ J, f i := by
  have h := (isIntervalPartition_iff n P).mp hP
  conv_lhs => rw [← h.2.2]
  exact Finset.sum_biUnion h.2.1

theorem sum_pieceOf_inv_card_sq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsIntervalPartition n P) :
    ∑ i : Fin n, (1 : ℝ) / ((pieceOf P i).card : ℝ) ^ 2 =
      ∑ J ∈ P, (1 : ℝ) / (J.card : ℝ) := by
  rw [sum_partition_eq hP]; refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJ_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr
    (card_pos_of_mem_discreteIntervals (((isIntervalPartition_iff n P).mp hP).1 J hJ))
  have hcon : ∑ i ∈ J, (1 : ℝ) / ((pieceOf P i).card : ℝ) ^ 2 =
      (J.card : ℝ) * ((1 : ℝ) / (J.card : ℝ) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [pieceOf_eq_of_mem hP hJ hi]
  rw [hcon]; field_simp [hJ_pos.ne']

theorem shell_card_le_two_pow_of_partition {n : ℕ} (hn : 0 < n)
    {P : Finset (Finset (Fin n))} (hP : IsIntervalPartition n P) (ℓ : ℕ) :
    ((P.filter fun I ↦ (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
      (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ).card : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ := by
  let shell := P.filter fun I ↦ (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
    (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ
  have hsub : shell ⊆ P := Finset.filter_subset _ P
  have hdisj := ((isIntervalPartition_iff n P).mp hP).2.1.subset hsub
  have hcard_u : (shell.biUnion id).card ≤ n :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n)
  rw [Finset.card_biUnion hdisj] at hcard_u
  have hsum_le : ∑ I ∈ shell, (I.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_u
  have hsum_ge : (shell.card : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ) ≤
      ∑ I ∈ shell, (I.card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun I hI ↦ (Finset.mem_filter.mp hI).2.1
  have hmul : (shell.card : ℝ) * (n : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ * (n : ℝ) := by
    have := hsum_ge.trans hsum_le
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at this; linarith
  exact le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr hn)

private theorem fwdDiff_iter_shift_congr {f g : ℕ → ℝ} {k m₁ m₂ : ℕ}
    (h : ∀ j ≤ k, f (m₁ + j) = g (m₂ + j)) :
    (fwdDiff 1)^[k] f m₁ = (fwdDiff 1)^[k] g m₂ := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp only [smul_eq_mul, mul_one, h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

private theorem discreteDiff_restrictIcc {n r : ℕ} {a b : Fin n} (hab : a ≤ b)
    (θ : EuclideanSpace ℝ (Fin n)) (k : Fin (b.val - a.val + 1 - r)) :
    discreteDiff r (restrictIcc a b θ) k = discreteDiff r θ ⟨a.val + k.val, by omega⟩ := by
  rw [discreteDiff_apply, discreteDiff_apply]
  refine fwdDiff_iter_shift_congr fun j hj ↦ ?_
  have h1 : k.val + j < b.val - a.val + 1 := by omega
  have h2 : a.val + k.val + j < n := by omega
  simp only [h1, h2, ↓reduceDIte, restrictIcc_apply]
  exact congrArg θ (Fin.ext (by dsimp; omega))

theorem intervalTotalVariation_univ {n : ℕ} (hn : 0 < n) (r : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    intervalTotalVariation r Finset.univ θ = totalVariation r θ := by
  have huniv := univ_mem_discreteIntervals hn
  rw [intervalTotalVariation_def, dite_eq_left huniv, totalVariation_def, totalVariation_def]
  have hne := nonempty_of_mem_discreteIntervals huniv
  have hmin : (Finset.univ : Finset (Fin n)).min' hne = ⟨0, hn⟩ :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_univ _)) (Nat.zero_le _)
  have hmax : (Finset.univ : Finset (Fin n)).max' hne = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    le_antisymm (Nat.le_sub_one_of_lt (Finset.univ.max' hne).isLt)
      (Finset.le_max' _ _ (Finset.mem_univ _))
  have hcard : (Finset.univ.max' hne).val - (Finset.univ.min' hne).val + 1 = n := by
    rw [hmin, hmax]; dsimp; omega
  congr 1
  · rw [hcard]
  · refine Fintype.sum_equiv (finCongr (by rw [hcard])) _ _ fun k ↦ ?_
    rw [discreteDiff_restrictIcc (Finset.min'_le _ _ (Finset.max'_mem _ _))]
    have hmin0 : (Finset.univ.min' hne).val = 0 := by rw [hmin]
    exact congrArg (fun x ↦ |discreteDiff r θ x|) (Fin.ext (by simp [hmin0]))

/-- First-order forward difference `θ (k + 1) - θ k` (zero out of bounds). -/
noncomputable def edgeDiff {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  if h : k + 1 < n then θ ⟨k + 1, h⟩ - θ ⟨k, Nat.lt_of_succ_lt h⟩ else 0

theorem edgeDiff_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    edgeDiff θ k =
      if h : k + 1 < n then θ ⟨k + 1, h⟩ - θ ⟨k, Nat.lt_of_succ_lt h⟩ else 0 := by
  rw [edgeDiff]

private theorem intervalTotalVariation_one_eq_sum_Ico {n : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (θ : EuclideanSpace ℝ (Fin n)) :
    let hne := nonempty_of_mem_discreteIntervals hI
    intervalTotalVariation 1 I θ =
      ∑ k ∈ Finset.Ico (I.min' hne).val (I.max' hne).val, |edgeDiff θ k| := by
  intro hne
  rw [intervalTotalVariation_def, dite_eq_left hI, totalVariation_def, Nat.sub_self, pow_zero,
    one_mul]
  refine Finset.sum_bij (fun k _ ↦ (I.min' hne).val + k.val)
    (fun k _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := k.isLt; omega⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by omega))
    (fun m hm ↦ ⟨⟨m - (I.min' hne).val, by rw [Finset.mem_Ico] at hm; omega⟩,
      Finset.mem_univ _, by rw [Finset.mem_Ico] at hm; dsimp; omega⟩) fun k _ ↦ ?_
  have hk := k.isLt; have hk1 : (I.min' hne).val + k.val + 1 < n := by
    have := (I.max' hne).isLt; omega
  rw [discreteDiff_succ_apply, discreteDiff_zero_apply, discreteDiff_zero_apply,
    restrictIcc_apply, restrictIcc_apply, edgeDiff, dite_eq_left hk1]
  have h1 : (⟨(I.min' hne).val + (k.val + 1), by omega⟩ : Fin n) =
      ⟨(I.min' hne).val + k.val + 1, hk1⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨(I.min' hne).val + k.val, by omega⟩ : Fin n) =
      ⟨(I.min' hne).val + k.val, Nat.lt_of_succ_lt hk1⟩ := Fin.ext rfl
  rw [h1, h2]

theorem intervalTotalVariation_one_Icc {n : ℕ} {a b : Fin n} (hab : a ≤ b)
    (θ : EuclideanSpace ℝ (Fin n)) :
    intervalTotalVariation 1 (Finset.Icc a b) θ =
      ∑ k ∈ Finset.Ico a.val b.val, |edgeDiff θ k| := by
  have hI := Icc_mem_discreteIntervals hab; have hne := nonempty_of_mem_discreteIntervals hI
  have hmin : (Finset.Icc a b).min' hne = a := le_antisymm
    (Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
    (Finset.mem_Icc.mp (Finset.min'_mem _ hne)).1
  have hmax : (Finset.Icc a b).max' hne = b := le_antisymm
    (Finset.mem_Icc.mp (Finset.max'_mem _ hne)).2
    (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  rw [intervalTotalVariation_one_eq_sum_Ico hI, hmin, hmax]

private theorem sum_edgeDiff_Ico_aux {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∀ d (j : Fin n), i.val + d = j.val →
      ∑ k ∈ Finset.Ico i.val j.val, edgeDiff θ k = θ j - θ i
  | 0, j, hd => by obtain rfl : i = j := Fin.ext (by omega); simp
  | d + 1, j, hd => by
    have hj := j.isLt; let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hj'v : j'.val = j.val - 1 := rfl
    have hsplit : Finset.Ico i.val j.val = insert j'.val (Finset.Ico i.val j'.val) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; rw [hj'v]; omega
    rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Ico]; omega),
      sum_edgeDiff_Ico_aux θ i d j' (by rw [hj'v]; omega),
      edgeDiff, dite_eq_left (by rw [hj'v]; omega)]
    have heq : (⟨j'.val + 1, by rw [hj'v]; omega⟩ : Fin n) = j :=
      Fin.ext (by change j'.val + 1 = j.val; rw [hj'v]; omega)
    rw [heq]; ring

theorem abs_sub_le_intervalTotalVariation_one {n : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (θ : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (hi : i ∈ I) (hj : j ∈ I) : |θ j - θ i| ≤ intervalTotalVariation 1 I θ := by
  have hne := nonempty_of_mem_discreteIntervals hI
  rw [intervalTotalVariation_one_eq_sum_Ico hI]
  have hb : ∀ {u v : Fin n}, u ∈ I → v ∈ I → u ≤ v →
      |θ v - θ u| ≤ ∑ k ∈ Finset.Ico (I.min' hne).val (I.max' hne).val, |edgeDiff θ k| :=
    fun {u v} hu hv huv ↦ by
      have : u.val ≤ v.val := huv
      rw [← sum_edgeDiff_Ico_aux θ u (v.val - u.val) v (by omega)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (Fin.le_def.mp (Finset.min'_le I u hu))
          (Fin.le_def.mp (Finset.le_max' I v hv)))
        fun _ _ _ ↦ abs_nonneg _)
  rcases le_total i j with hij | hji
  · exact hb hi hj hij
  · rw [abs_sub_comm]; exact hb hj hi hji

theorem abs_localPolyProj_zero_sub_le {n : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (θ : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∈ I) :
    |localPolyProj 0 I θ i - θ i| ≤ intervalTotalVariation 1 I θ := by
  have hne := nonempty_of_mem_discreteIntervals hI
  have hcard_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hne.card_pos
  rw [localPolyProj_zero_eq_localMean hne θ hi, localMean_def]
  have hsub : (∑ j ∈ I, θ j) / (I.card : ℝ) - θ i = (∑ j ∈ I, (θ j - θ i)) / (I.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
  rw [hsub, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
  calc |∑ j ∈ I, (θ j - θ i)| ≤ ∑ j ∈ I, |θ j - θ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ I, intervalTotalVariation 1 I θ :=
        Finset.sum_le_sum fun j hj ↦ abs_sub_le_intervalTotalVariation_one hI θ hi hj
    _ = intervalTotalVariation 1 I θ * (I.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem abs_bias_le_of_uniform_bound {n r : ℕ} {i : Fin n} {J : Finset (Fin n)}
    (hi : i ∈ J) (θ : EuclideanSpace ℝ (Fin n)) {M : ℝ}
    (hM : ∀ I ∈ subintervalsContaining i J, |localPolyProj r I θ i - θ i| ≤ M) :
    max |biasPos r i J θ| |biasNeg r i J θ| ≤ M := by
  refine max_le ?_ ?_
  · rw [abs_of_nonneg (biasPos_nonneg r hi θ), biasPos_def, dite_eq_left hi]
    exact Finset.sup'_le _ _ fun I hI ↦ (le_abs_self _).trans (hM I hI)
  · rw [abs_of_nonpos (biasNeg_nonpos r hi θ), neg_le, biasNeg_def, dite_eq_left hi]
    exact Finset.le_inf' _ _ fun I hI ↦ by linarith [(abs_le.mp (hM I hI)).1]

end IntervalPartitions

/-! ### 2. Unnormalized Total Variation and Superadditivity -/

section Superadditivity

/-- Unnormalized `r`-th order discrete total variation `|D^{(r)}(θ_I)|_1` on `I`. -/
noncomputable def totalVariationUnnorm {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hI : I ∈ discreteIntervals n then
    let hne := nonempty_of_mem_discreteIntervals hI
    ∑ k : Fin ((I.max' hne).val - (I.min' hne).val + 1 - r),
      |discreteDiff r (restrictIcc (I.min' hne) (I.max' hne) θ) k|
  else 0

theorem totalVariationUnnorm_def {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) :
    totalVariationUnnorm r I θ =
      if hI : I ∈ discreteIntervals n then
        let hne := nonempty_of_mem_discreteIntervals hI
        ∑ k : Fin ((I.max' hne).val - (I.min' hne).val + 1 - r),
          |discreteDiff r (restrictIcc (I.min' hne) (I.max' hne) θ) k|
      else 0 := by rw [totalVariationUnnorm]

theorem totalVariationUnnorm_nonneg {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) : 0 ≤ totalVariationUnnorm r I θ := by
  rw [totalVariationUnnorm_def]; split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · exact le_rfl

theorem intervalTotalVariation_eq_card_pow_mul_unnorm {n : ℕ} (r : ℕ)
    {I : Finset (Fin n)} (hI : I ∈ discreteIntervals n) (θ : EuclideanSpace ℝ (Fin n)) :
    intervalTotalVariation r I θ = (I.card : ℝ) ^ (r - 1) * totalVariationUnnorm r I θ := by
  have hne := nonempty_of_mem_discreteIntervals hI
  have hcard : I.card = (I.max' hne).val - (I.min' hne).val + 1 := by
    conv_lhs => rw [eq_Icc_min'_max' hI]
    exact card_Icc_fin (Finset.min'_le I _ (Finset.max'_mem I hne))
  rw [intervalTotalVariation_def, dite_eq_left hI, totalVariationUnnorm_def, dite_eq_left hI,
    totalVariation_def, hcard]

private def diffIndexFinset {n : ℕ} (r : ℕ) (B : Finset (Fin n)) : Finset (Fin (n - r)) :=
  if hB : B ∈ discreteIntervals n then
    let hne := nonempty_of_mem_discreteIntervals hB
    (Finset.univ : Finset (Fin ((B.max' hne).val - (B.min' hne).val + 1 - r))).image
      fun k ↦ ⟨(B.min' hne).val + k.val, by omega⟩
  else ∅

private theorem mem_of_mem_diffIndexFinset {n r : ℕ} {B : Finset (Fin n)}
    (hB : B ∈ discreteIntervals n) {m : Fin (n - r)} (hm : m ∈ diffIndexFinset r B) :
    (⟨m.val, by omega⟩ : Fin n) ∈ B := by
  rw [diffIndexFinset, dite_eq_left hB, Finset.mem_image] at hm
  obtain ⟨k, _, hk⟩ := hm; let hne := nonempty_of_mem_discreteIntervals hB
  have hmval : m.val = (B.min' hne).val + k.val := (congrArg Fin.val hk).symm
  have hk_lt : k.val < (B.max' hne).val - (B.min' hne).val + 1 - r := k.isLt
  have hle : (B.min' hne).val ≤ (B.max' hne).val := Finset.min'_le B _ (Finset.max'_mem B hne)
  have hm_le : m.val ≤ (B.max' hne).val := by rw [hmval]; omega
  exact mem_of_mem_discreteIntervals hB (Finset.min'_mem B hne) (Finset.max'_mem B hne)
    (Fin.le_def.mpr (by rw [hmval]; exact Nat.le_add_right _ _)) (Fin.le_def.mpr hm_le)

theorem sum_totalVariationUnnorm_le {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    {S : Finset (Finset (Fin n))} (hS_int : ∀ B ∈ S, B ∈ discreteIntervals n)
    (hS_disj : (S : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ∑ B ∈ S, totalVariationUnnorm r B θ ≤ ∑ k : Fin (n - r), |discreteDiff r θ k| := by
  have hterm : ∀ B ∈ S,
      totalVariationUnnorm r B θ = ∑ m ∈ diffIndexFinset r B, |discreteDiff r θ m| := by
    intro B hB; have hB_int := hS_int B hB; have hne := nonempty_of_mem_discreteIntervals hB_int
    rw [totalVariationUnnorm_def, dite_eq_left hB_int, diffIndexFinset, dite_eq_left hB_int,
      Finset.sum_image]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [discreteDiff_restrictIcc (Finset.min'_le B _ (Finset.max'_mem B hne))]
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (diffIndexFinset r) := by
    intro B₁ hB₁ B₂ hB₂ hne_B; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    exact Finset.disjoint_left.mp (hS_disj hB₁ hB₂ hne_B)
      (mem_of_mem_diffIndexFinset (hS_int B₁ hB₁) hm₁)
      (mem_of_mem_diffIndexFinset (hS_int B₂ hB₂) hm₂)
  calc ∑ B ∈ S, totalVariationUnnorm r B θ
      = ∑ B ∈ S, ∑ m ∈ diffIndexFinset r B, |discreteDiff r θ m| := Finset.sum_congr rfl hterm
    _ = ∑ m ∈ S.biUnion (diffIndexFinset r), |discreteDiff r θ m| :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ k : Fin (n - r), |discreteDiff r θ k| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

theorem pow_mul_sum_totalVariationUnnorm_le {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    {S : Finset (Finset (Fin n))} (hS_int : ∀ B ∈ S, B ∈ discreteIntervals n)
    (hS_disj : (S : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (n : ℝ) ^ (r - 1) * ∑ B ∈ S, totalVariationUnnorm r B θ ≤ totalVariation r θ := by
  rw [totalVariation_def]
  exact mul_le_mul_of_nonneg_left (sum_totalVariationUnnorm_le r θ hS_int hS_disj)
    (pow_nonneg (Nat.cast_nonneg n) _)

end Superadditivity

/-! ### 3. Recursive Dyadic Partitioning (`prop:piecewise`) -/

section RecursiveDyadicPartition

/-- Recursive dyadic partitioning of the discrete subinterval `[a : b] ⊆ Fin n`. -/
noncomputable def rdpIntervals {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (a b : ℕ) : Finset (Finset (Fin n)) :=
  if h : a ≤ b ∧ b < n then
    let m := b - a + 1
    let I : Finset (Fin n) := Finset.Icc ⟨a, by omega⟩ ⟨b, h.2⟩
    if 2 ≤ m ∧ V * δ < intervalTotalVariation r I θ then
      rdpIntervals r θ V δ a (a + m / 2 - 1) ∪ rdpIntervals r θ V δ (a + m / 2) b
    else {I}
  else ∅
termination_by b - a + 1
decreasing_by all_goals omega

theorem rdpIntervals_def {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (a b : ℕ) :
    rdpIntervals r θ V δ a b =
      if h : a ≤ b ∧ b < n then
        let m := b - a + 1
        let I : Finset (Fin n) := Finset.Icc ⟨a, by omega⟩ ⟨b, h.2⟩
        if 2 ≤ m ∧ V * δ < intervalTotalVariation r I θ then
          rdpIntervals r θ V δ a (a + m / 2 - 1) ∪ rdpIntervals r θ V δ (a + m / 2) b
        else {I}
      else ∅ := by conv_lhs => rw [rdpIntervals]

/-- Top-level recursive dyadic partition of `Fin n` with threshold `totalVariation r θ * δ`. -/
noncomputable def rdpPartition {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    Finset (Finset (Fin n)) :=
  if 0 < n then rdpIntervals r θ (totalVariation r θ) δ 0 (n - 1) else ∅

theorem rdpPartition_def {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    rdpPartition r θ δ =
      if 0 < n then rdpIntervals r θ (totalVariation r θ) δ 0 (n - 1) else ∅ := by
  rw [rdpPartition]

private theorem rdpIntervals_partitionAux {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (a b : ℕ) (hab : a ≤ b) (hbn : b < n) :
    (∀ I ∈ rdpIntervals r θ V δ a b, I ∈ discreteIntervals n) ∧
      (rdpIntervals r θ V δ a b : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (rdpIntervals r θ V δ a b).biUnion id = Finset.Icc ⟨a, by omega⟩ ⟨b, hbn⟩ := by
  rw [rdpIntervals_def, dite_eq_left ⟨hab, hbn⟩]
  by_cases hsplit : 2 ≤ b - a + 1 ∧
      V * δ < intervalTotalVariation r (Finset.Icc ⟨a, by omega⟩ ⟨b, hbn⟩) θ
  · rw [ite_eq_left hsplit]; have hm : 2 ≤ b - a + 1 := hsplit.1
    have hL := rdpIntervals_partitionAux r θ V δ a (a + (b - a + 1) / 2 - 1) (by omega) (by omega)
    have hR := rdpIntervals_partitionAux r θ V δ (a + (b - a + 1) / 2) b (by omega) hbn
    refine ⟨fun I hI ↦ (Finset.mem_union.mp hI).elim (hL.1 I) (hR.1 I), ?_, ?_⟩
    · rw [Finset.coe_union]
      refine Set.PairwiseDisjoint.union hL.2.1 hR.2.1 fun I hI J hJ _ ↦ ?_
      rw [Finset.disjoint_left]; intro x hxI hxJ
      have hxL := Finset.mem_biUnion.mpr ⟨I, hI, hxI⟩
      have hxR := Finset.mem_biUnion.mpr ⟨J, hJ, hxJ⟩
      rw [hL.2.2, Finset.mem_Icc] at hxL; rw [hR.2.2, Finset.mem_Icc] at hxR
      have : x.val ≤ a + (b - a + 1) / 2 - 1 := hxL.2
      have : a + (b - a + 1) / 2 ≤ x.val := hxR.1; omega
    · rw [Finset.union_biUnion, hL.2.2, hR.2.2]
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def]; omega
  · rw [ite_eq_right hsplit]
    exact ⟨fun I hI ↦ (Finset.mem_singleton.mp hI).symm ▸
      Icc_mem_discreteIntervals (Fin.mk_le_mk.mpr hab), by simp, by simp⟩
termination_by b - a + 1
decreasing_by all_goals omega

/-- `rdpPartition r θ δ` is a valid discrete interval partition of `Fin n`. -/
theorem isIntervalPartition_rdpPartition {n : ℕ} (hn : 0 < n) (r : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : IsIntervalPartition n (rdpPartition r θ δ) := by
  rw [isIntervalPartition_iff, rdpPartition_def, ite_eq_left hn]
  have h := rdpIntervals_partitionAux r θ (totalVariation r θ) δ 0 (n - 1) (Nat.zero_le _)
    (Nat.sub_lt hn Nat.one_pos)
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]; ext x
  simp only [Finset.mem_Icc, Finset.mem_univ, Fin.le_def, Nat.zero_le, true_and, iff_true]
  omega

private theorem intervalTotalVariation_le_of_mem_rdpIntervals {n : ℕ} {r : ℕ} (hr : 1 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) {V δ : ℝ} (hV : 0 ≤ V) (hδ : 0 ≤ δ) (a b : ℕ)
    (hab : a ≤ b) (hbn : b < n) {I : Finset (Fin n)} (hI : I ∈ rdpIntervals r θ V δ a b) :
    intervalTotalVariation r I θ ≤ V * δ := by
  rw [rdpIntervals_def, dite_eq_left ⟨hab, hbn⟩] at hI; dsimp only at hI
  split_ifs at hI with hsplit
  · rcases Finset.mem_union.mp hI with hIL | hIR
    · exact intervalTotalVariation_le_of_mem_rdpIntervals hr θ hV hδ a
        (a + (b - a + 1) / 2 - 1) (by omega) (by omega) hIL
    · exact intervalTotalVariation_le_of_mem_rdpIntervals hr θ hV hδ (a + (b - a + 1) / 2) b
        (by omega) hbn hIR
  · rw [Finset.mem_singleton.mp hI]
    by_cases hm : 2 ≤ b - a + 1
    · exact le_of_not_gt fun hgt ↦ hsplit ⟨hm, hgt⟩
    · have hIint := Icc_mem_discreteIntervals
        (Fin.mk_le_mk.mpr hab : (⟨a, by omega⟩ : Fin n) ≤ ⟨b, hbn⟩)
      have hunnorm0 : totalVariationUnnorm r
          (Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, hbn⟩) θ = 0 := by
        rw [totalVariationUnnorm_def, dite_eq_left hIint]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hlt := k.isLt; have hne1 := nonempty_of_mem_discreteIntervals hIint
        have hmin : a ≤ ((Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, hbn⟩).min' hne1).val :=
          Fin.le_def.mp (Finset.mem_Icc.mp (Finset.min'_mem _ hne1)).1
        have hmax : ((Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨b, hbn⟩).max' hne1).val ≤ b :=
          Fin.le_def.mp (Finset.mem_Icc.mp (Finset.max'_mem _ hne1)).2
        omega
      rw [intervalTotalVariation_eq_card_pow_mul_unnorm r hIint, hunnorm0, mul_zero]
      exact mul_nonneg hV hδ
termination_by b - a + 1
decreasing_by all_goals omega

/-- Part (a) of `prop:piecewise` for `rdpPartition`: every piece has `r`-th order total variation
at most `totalVariation r θ * δ`. -/
theorem intervalTotalVariation_le_of_mem_rdpPartition {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : 1 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) {I : Finset (Fin n)}
    (hI : I ∈ rdpPartition r θ δ) :
    intervalTotalVariation r I θ ≤ totalVariation r θ * δ := by
  rw [rdpPartition_def, ite_eq_left hn] at hI
  exact intervalTotalVariation_le_of_mem_rdpIntervals hr θ (totalVariation_nonneg r θ) hδ 0
    (n - 1) (Nat.zero_le _) (Nat.sub_lt hn Nat.one_pos) hI

/-- Part (b) of `prop:piecewise` for `rdpPartition`: local polynomial projection bias at order
`r - 1` is at most `C_r * totalVariation r θ * δ`. -/
theorem bias_le_of_mem_rdpPartition {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (_hδ : 0 ≤ δ)
      (i : Fin n),
      max |biasPos (r - 1) i (pieceOf (rdpPartition r θ δ) i) θ|
        |biasNeg (r - 1) i (pieceOf (rdpPartition r θ δ) i) θ| ≤
        C * totalVariation r θ * δ := by
  obtain ⟨C, hCpos, hC⟩ := abs_sub_localPolyProj_le (r - 1)
  refine ⟨C, hCpos, fun {n} hn θ {δ} hδ i ↦ ?_⟩
  have hP := isIntervalPartition_rdpPartition hn r θ δ
  refine abs_bias_le_of_uniform_bound (mem_pieceOf hP i) θ fun I hI ↦ ?_
  rw [mem_subintervalsContaining] at hI
  have htvJ := intervalTotalVariation_le_of_mem_rdpPartition hn hr θ hδ (pieceOf_mem hP i)
  calc |localPolyProj (r - 1) I θ i - θ i|
      = |θ i - localPolyProj (r - 1) I θ i| := abs_sub_comm _ _
    _ ≤ C * intervalTotalVariation (r - 1 + 1) I θ := hC hI.1 θ hI.2.1
    _ = C * intervalTotalVariation r I θ := by rw [Nat.sub_add_cancel hr]
    _ ≤ C * intervalTotalVariation r (pieceOf (rdpPartition r θ δ) i) θ :=
        mul_le_mul_of_nonneg_left
          (intervalTotalVariation_mono_subset r (pieceOf_mem_discreteIntervals hP i) hI.2.2 θ)
          hCpos.le
    _ ≤ C * (totalVariation r θ * δ) := mul_le_mul_of_nonneg_left htvJ hCpos.le
    _ = C * totalVariation r θ * δ := by ring

private noncomputable def rdpAtDepth {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) : ℕ → ℕ → ℕ → Finset (Finset (Fin n))
  | 0, a, b => if h : a ≤ b ∧ b < n then {Finset.Icc ⟨a, by omega⟩ ⟨b, h.2⟩} else ∅
  | d + 1, a, b =>
    if h : a ≤ b ∧ b < n then
      if 2 ≤ b - a + 1 ∧
          V * δ < intervalTotalVariation r (Finset.Icc ⟨a, by omega⟩ ⟨b, h.2⟩) θ then
        rdpAtDepth r θ V δ d a (a + (b - a + 1) / 2 - 1) ∪
          rdpAtDepth r θ V δ d (a + (b - a + 1) / 2) b
      else ∅
    else ∅

private noncomputable def rdpSplitsAt {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (d a b : ℕ) : Finset (Finset (Fin n)) :=
  (rdpAtDepth r θ V δ d a b).filter fun I ↦ 2 ≤ I.card ∧ V * δ < intervalTotalVariation r I θ

private noncomputable def rdpLeavesAt {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (d a b : ℕ) : Finset (Finset (Fin n)) :=
  (rdpAtDepth r θ V δ d a b).filter fun I ↦ ¬(2 ≤ I.card ∧ V * δ < intervalTotalVariation r I θ)

private theorem half_ceil_div_le (m B : ℕ) (hB : 1 ≤ B) :
    ((m - m / 2) + B - 1) / B ≤ (m + 2 * B - 1) / (2 * B) := by
  set q := (m + 2 * B - 1) / (2 * B)
  have hlt : m + 2 * B - 1 < q.succ * (2 * B) :=
    (Nat.lt_mul_div_succ (m + 2 * B - 1) (by omega : 0 < 2 * B)).trans_eq (mul_comm _ _)
  have hmul : q.succ * (2 * B) = 2 * (q * B) + 2 * B := by rw [Nat.succ_eq_add_one]; ring
  have hqb : q.succ * B = q * B + B := by rw [Nat.succ_eq_add_one]; ring
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB]; omega

private theorem rdpAtDepth_spec {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (d a b : ℕ) :
    (rdpAtDepth r θ V δ d a b : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      ∀ I ∈ rdpAtDepth r θ V δ d a b,
        a ≤ b ∧ b < n ∧ I ∈ discreteIntervals n ∧ (∀ x ∈ I, a ≤ x.val ∧ x.val ≤ b) ∧
          (b - a + 1) / 2 ^ d ≤ I.card ∧ I.card ≤ (b - a + 1 + 2 ^ d - 1) / 2 ^ d := by
  induction d generalizing a b with
  | zero =>
    rw [rdpAtDepth]; split_ifs with h
    · refine ⟨by simp, fun I hI ↦ ?_⟩; rw [Finset.mem_singleton.mp hI]
      refine ⟨h.1, h.2, Icc_mem_discreteIntervals (Fin.mk_le_mk.mpr h.1),
        fun x hx ↦ by rw [Finset.mem_Icc] at hx; exact ⟨hx.1, hx.2⟩,
        by rw [card_Icc_fin (Fin.mk_le_mk.mpr h.1), pow_zero, Nat.div_one],
        by rw [card_Icc_fin (Fin.mk_le_mk.mpr h.1), pow_zero, Nat.add_sub_cancel, Nat.div_one]⟩
    · exact ⟨by simp, fun _ hI ↦ by simp at hI⟩
  | succ d ih =>
    rw [rdpAtDepth]; split_ifs with h hsplit
    · have ihL := ih a (a + (b - a + 1) / 2 - 1); have ihR := ih (a + (b - a + 1) / 2) b
      have hB : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      refine ⟨?_, fun I hI ↦ ?_⟩
      · rw [Finset.coe_union]; refine Set.PairwiseDisjoint.union ihL.1 ihR.1 fun I hI J hJ _ ↦ ?_
        rw [Finset.disjoint_left]; intro x hxI hxJ
        have := ((ihL.2 I hI).2.2.2.1 x hxI).2; have := ((ihR.2 J hJ).2.2.2.1 x hxJ).1; omega
      · rcases Finset.mem_union.mp hI with hL | hR
        · obtain ⟨_, _, hIint, hbnd, hlo, hhi⟩ := ihL.2 I hL
          rw [show (a + (b - a + 1) / 2 - 1) - a + 1 = (b - a + 1) / 2 by
            have := hsplit.1; omega] at hlo hhi
          refine ⟨h.1, h.2, hIint, fun x hx ↦ ⟨(hbnd x hx).1, by have := (hbnd x hx).2; omega⟩,
            by rw [hpow, ← Nat.div_div_eq_div_mul]; exact hlo,
            by rw [hpow]; exact hhi.trans ((Nat.div_le_div_right (by omega)).trans
              (half_ceil_div_le (b - a + 1) (2 ^ d) hB))⟩
        · obtain ⟨_, _, hIint, hbnd, hlo, hhi⟩ := ihR.2 I hR
          rw [show b - (a + (b - a + 1) / 2) + 1 = (b - a + 1) - (b - a + 1) / 2 by
            have := hsplit.1; omega] at hlo hhi
          refine ⟨h.1, h.2, hIint, fun x hx ↦ ⟨by have := (hbnd x hx).1; omega, (hbnd x hx).2⟩,
            by rw [hpow, ← Nat.div_div_eq_div_mul]; exact
              (Nat.div_le_div_right (by omega : (b - a + 1) / 2 ≤ _)).trans hlo,
            by rw [hpow]; exact hhi.trans (half_ceil_div_le (b - a + 1) (2 ^ d) hB)⟩
    all_goals exact ⟨by simp, fun _ hI ↦ by simp at hI⟩

private theorem rdpAtDepth_card_le {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (d a b : ℕ) : (rdpAtDepth r θ V δ d a b).card ≤ 2 ^ d := by
  induction d generalizing a b with
  | zero => rw [rdpAtDepth, pow_zero]; split_ifs <;> simp
  | succ d ih =>
    rw [rdpAtDepth]; split_ifs
    · exact (Finset.card_union_le _ _).trans
        ((Nat.add_le_add (ih _ _) (ih _ _)).trans_eq (by ring))
    all_goals simp

private theorem rdpAtDepth_succ_card_le_splits {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (d a b : ℕ) :
    (rdpAtDepth r θ V δ (d + 1) a b).card ≤ 2 * (rdpSplitsAt r θ V δ d a b).card := by
  induction d generalizing a b with
  | zero =>
    conv_lhs => rw [rdpAtDepth]
    split_ifs with h hsplit
    · conv_rhs =>
        rw [rdpSplitsAt, rdpAtDepth, dite_eq_left h, Finset.filter_singleton,
          ite_eq_left (by rw [card_Icc_fin (Fin.mk_le_mk.mpr h.1)]; exact hsplit),
          Finset.card_singleton]
      exact (Finset.card_union_le _ _).trans
        ((Nat.add_le_add (rdpAtDepth_card_le _ _ _ _ 0 _ _)
          (rdpAtDepth_card_le _ _ _ _ 0 _ _)).trans_eq (by omega))
    all_goals exact Nat.zero_le _
  | succ d ih =>
    conv_lhs => rw [rdpAtDepth]
    split_ifs with h hsplit
    · have hsp : rdpSplitsAt r θ V δ (d + 1) a b =
          rdpSplitsAt r θ V δ d a (a + (b - a + 1) / 2 - 1) ∪
            rdpSplitsAt r θ V δ d (a + (b - a + 1) / 2) b := by
        rw [rdpSplitsAt, rdpAtDepth, dite_eq_left h, ite_eq_left hsplit, Finset.filter_union]; rfl
      have hdisj : Disjoint (rdpSplitsAt r θ V δ d a (a + (b - a + 1) / 2 - 1))
          (rdpSplitsAt r θ V δ d (a + (b - a + 1) / 2) b) := by
        rw [Finset.disjoint_left]; intro P hPL hPR
        have hL := (rdpAtDepth_spec r θ V δ d a (a + (b - a + 1) / 2 - 1)).2 P
          (Finset.filter_subset _ _ hPL)
        have hR := (rdpAtDepth_spec r θ V δ d (a + (b - a + 1) / 2) b).2 P
          (Finset.filter_subset _ _ hPR)
        obtain ⟨x, hx⟩ := nonempty_of_mem_discreteIntervals hL.2.2.1
        have := (hL.2.2.2.1 x hx).2; have := (hR.2.2.2.1 x hx).1; omega
      rw [hsp, Finset.card_union_of_disjoint hdisj, mul_add]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ih _ _) (ih _ _))
    all_goals exact Nat.zero_le _

private theorem mem_rdpIntervals_exists_depth {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (a b : ℕ) {I : Finset (Fin n)} (hI : I ∈ rdpIntervals r θ V δ a b) :
    ∃ d, I ∈ rdpLeavesAt r θ V δ d a b := by
  by_cases h : a ≤ b ∧ b < n
  · rw [rdpIntervals_def, dite_eq_left h] at hI; dsimp only at hI
    split_ifs at hI with hsplit
    · rcases Finset.mem_union.mp hI with hIL | hIR
      · obtain ⟨d, hd⟩ := mem_rdpIntervals_exists_depth r θ V δ a (a + (b - a + 1) / 2 - 1) hIL
        rw [rdpLeavesAt, Finset.mem_filter] at hd
        refine ⟨d + 1, Finset.mem_filter.mpr ⟨?_, hd.2⟩⟩
        rw [rdpAtDepth, dite_eq_left h, ite_eq_left hsplit]; exact Finset.mem_union_left _ hd.1
      · obtain ⟨d, hd⟩ := mem_rdpIntervals_exists_depth r θ V δ (a + (b - a + 1) / 2) b hIR
        rw [rdpLeavesAt, Finset.mem_filter] at hd
        refine ⟨d + 1, Finset.mem_filter.mpr ⟨?_, hd.2⟩⟩
        rw [rdpAtDepth, dite_eq_left h, ite_eq_left hsplit]; exact Finset.mem_union_right _ hd.1
    · refine ⟨0, Finset.mem_filter.mpr ⟨by rw [rdpAtDepth, dite_eq_left h]; exact hI, ?_⟩⟩
      rw [Finset.mem_singleton.mp hI, card_Icc_fin (Fin.mk_le_mk.mpr h.1)]; exact hsplit
  · rw [rdpIntervals_def, dite_eq_right h] at hI; simp at hI
termination_by b - a + 1
decreasing_by all_goals omega

private theorem split_node_pow_lt {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (V δ : ℝ) (d : ℕ) {P : Finset (Fin n)} (hP : P ∈ rdpSplitsAt r θ V δ d 0 (n - 1))
    (hn : 0 < n) : 2 ^ d < n := by
  have hP_sp := (rdpAtDepth_spec r θ V δ d 0 (n - 1)).2 P (Finset.filter_subset _ _ hP)
  rw [show n - 1 - 0 + 1 = n by omega] at hP_sp
  have hmul := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ d)).mp
    ((Finset.mem_filter.mp hP).2.1.trans hP_sp.2.2.2.2.2)
  omega

private theorem rdpLeavesAt_card_bounds {n : ℕ} (hn : 0 < n) (r : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) (V δ : ℝ) (d : ℕ) {I : Finset (Fin n)}
    (hI : I ∈ rdpLeavesAt r θ V δ d 0 (n - 1)) :
    (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ d ≤ (I.card : ℝ) ∧
      (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ d := by
  have hsp := (rdpAtDepth_spec r θ V δ d 0 (n - 1)).2 I (Finset.filter_subset _ _ hI)
  rw [show n - 1 - 0 + 1 = n by omega] at hsp
  have hcard_pos : 1 ≤ I.card := card_pos_of_mem_discreteIntervals hsp.2.2.1
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  refine ⟨?_, ?_⟩
  · by_cases hle : 2 ^ d ≤ n
    · have hq1 : 1 ≤ n / 2 ^ d := Nat.div_pos hle (by positivity)
      have hdiv := Nat.lt_mul_div_succ n (by positivity : 0 < 2 ^ d)
      have hn_le : n ≤ 2 * I.card * 2 ^ d := by
        have h1 : n / 2 ^ d + 1 ≤ 2 * I.card := by omega
        nlinarith [hdiv, h1]
      rw [div_le_iff₀ h2d_pos]
      linarith [show (n : ℝ) ≤ 2 * (I.card : ℝ) * (2 : ℝ) ^ d by exact_mod_cast hn_le]
    · have hlt : (n : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_of_not_ge hle).le
      have h1 : (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ d ≤ 1 / 2 := by
        rw [div_le_iff₀ h2d_pos]; linarith
      linarith [show (1 : ℝ) ≤ (I.card : ℝ) from by exact_mod_cast hcard_pos]
  · rcases d with _ | d'
    · simp only [pow_zero, div_one]
      have hc : (I.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using hsp.2.2.2.2.2 : I.card ≤ n)
      linarith [show (0 : ℝ) ≤ (n : ℝ) from by positivity]
    · have hsp_pos : 0 < (rdpSplitsAt r θ V δ d' 0 (n - 1)).card := by
        have hpos : 0 < (rdpAtDepth r θ V δ (d' + 1) 0 (n - 1)).card :=
          Finset.card_pos.mpr ⟨I, Finset.filter_subset _ _ hI⟩
        have := rdpAtDepth_succ_card_le_splits r θ V δ d' 0 (n - 1); omega
      obtain ⟨P, hP⟩ := Finset.card_pos.mp hsp_pos
      have hB2_lt_2n : 2 ^ (d' + 1) < 2 * n := by
        have := split_node_pow_lt r θ V δ d' hP hn; rw [pow_succ']; omega
      by_cases hle : 2 ^ (d' + 1) ≤ n
      · exact (le_div_iff₀ h2d_pos).mpr (by exact_mod_cast
          ((Nat.mul_le_mul_right _ hsp.2.2.2.2.2).trans
            ((Nat.div_mul_le_self _ _).trans (by omega))))
      · have hhi1 : I.card ≤ 1 := Nat.lt_succ_iff.mp (hsp.2.2.2.2.2.trans_lt
          ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (d' + 1))).mpr (by omega)))
        exact (by exact_mod_cast hhi1 : (I.card : ℝ) ≤ 1).trans
          ((one_le_div h2d_pos).mpr (by exact_mod_cast hB2_lt_2n.le))

private theorem two_rpow_neg_mul_le {a b k : ℕ} {c : ℝ} (hc : 0 ≤ c) (hab : b ≤ a + k) :
    (2 : ℝ) ^ (-((a : ℝ) * c)) ≤ (2 : ℝ) ^ ((k : ℝ) * c) * (2 : ℝ) ^ (-((b : ℝ) * c)) := by
  rw [← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hbc : (b : ℝ) ≤ (a : ℝ) + (k : ℝ) := by exact_mod_cast hab
  linarith [mul_le_mul_of_nonneg_right hbc hc]

private theorem rdpSplitsAt_card_bound {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : 1 ≤ r)
    (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ((rdpSplitsAt r θ (totalVariation r θ) δ d 0 (n - 1)).card : ℝ) ≤
      (4 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) / δ := by
  let V := totalVariation r θ; let S := rdpSplitsAt r θ V δ d 0 (n - 1)
  by_cases hS : S.Nonempty
  · have hVpos : 0 < V := by
      obtain ⟨P, hP⟩ := hS; have hP_lt := (Finset.mem_filter.mp hP).2.2
      have hP_le := (intervalTotalVariation_mono_subset r (univ_mem_discreteIntervals hn)
        (Finset.subset_univ P) θ).trans_eq (intervalTotalVariation_univ hn r θ)
      by_contra hV0
      have hVeq0 : V = 0 := le_antisymm (not_lt.mp hV0) (totalVariation_nonneg r θ)
      change intervalTotalVariation r P θ ≤ V at hP_le
      rw [hVeq0, zero_mul] at hP_lt; rw [hVeq0] at hP_le; linarith
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
    have hP_bound : ∀ P ∈ S,
        V * δ < (4 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) *
          ((n : ℝ) ^ (r - 1) * totalVariationUnnorm r P θ) := fun P hP ↦ by
      have hP_sp := (rdpAtDepth_spec r θ V δ d 0 (n - 1)).2 P (Finset.filter_subset _ _ hP)
      rw [show n - 1 - 0 + 1 = n by omega] at hP_sp
      have hB_lt_n := split_node_pow_lt r θ V δ d hP hn
      have hP_card_le : (P.card : ℝ) ≤ 4 * (n : ℝ) / (2 : ℝ) ^ (d + 1) := by
        have hmul : (P.card : ℝ) * (2 : ℝ) ^ d ≤ 2 * (n : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_right _ hP_sp.2.2.2.2.2).trans
            ((Nat.div_mul_le_self _ _).trans (by omega))
        rw [pow_succ', le_div_iff₀ (by positivity)]; linarith
      have h3 : ((2 : ℝ) ^ ((d + 1) * (r - 1)))⁻¹ =
          (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) := by
        rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast (2 : ℝ) ((d + 1) * (r - 1)),
          Nat.cast_mul, hr_cast]
      have hpow_le : (P.card : ℝ) ^ (r - 1) ≤ (4 : ℝ) ^ (r - 1) *
          (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) * (n : ℝ) ^ (r - 1) := by
        calc (P.card : ℝ) ^ (r - 1) ≤ (4 * (n : ℝ) / (2 : ℝ) ^ (d + 1)) ^ (r - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card_le _
          _ = (4 : ℝ) ^ (r - 1) * ((2 : ℝ) ^ ((d + 1) * (r - 1)))⁻¹ * (n : ℝ) ^ (r - 1) := by
              rw [div_pow, mul_pow, ← pow_mul]; ring
          _ = _ := by rw [h3]
      calc V * δ < intervalTotalVariation r P θ := (Finset.mem_filter.mp hP).2.2
        _ = (P.card : ℝ) ^ (r - 1) * totalVariationUnnorm r P θ :=
            intervalTotalVariation_eq_card_pow_mul_unnorm r hP_sp.2.2.1 θ
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow_le (totalVariationUnnorm_nonneg r P θ)
        _ = _ := by ring
    have hsum_lt : (S.card : ℝ) * (V * δ) ≤
        (4 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) * V := by
      have h1 : (S.card : ℝ) * (V * δ) ≤ (4 : ℝ) ^ (r - 1) *
          (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) *
          ((n : ℝ) ^ (r - 1) * ∑ P ∈ S, totalVariationUnnorm r P θ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun P hP ↦ (hP_bound P hP).le
      have hS_sub := Finset.filter_subset (s := rdpAtDepth r θ V δ d 0 (n - 1))
        (fun I ↦ 2 ≤ I.card ∧ V * δ < intervalTotalVariation r I θ)
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_mul_sum_totalVariationUnnorm_le r θ
        (fun P hP ↦ ((rdpAtDepth_spec r θ V δ d 0 (n - 1)).2 P (hS_sub hP)).2.2.1)
        ((rdpAtDepth_spec r θ V δ d 0 (n - 1)).1.subset hS_sub)) (by positivity))
    calc (S.card : ℝ) ≤
          ((4 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) * V) /
            (V * δ) := (le_div_iff₀ (mul_pos hVpos hδ)).mpr hsum_lt
      _ = _ := by field_simp [hVpos.ne', hδ.ne']
  · dsimp [S] at hS
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]; positivity

/-- Part (d) of `prop:piecewise` for `rdpPartition`: for all `r ≥ 1`, `0 < δ ≤ 1`, and `ℓ : ℕ`,
the number of partition pieces of size in `[(1/2) n / 2^ℓ, 2 n / 2^ℓ]` is bounded by
`C_r * min (2^(-ℓ(r-1)) / δ) (2^ℓ)`. -/
theorem rdpPartition_shell_card_le {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
      (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (ℓ : ℕ),
      (((rdpPartition r θ δ).filter fun I ↦
          (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
            (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ).card : ℝ) ≤
        C * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) := by
  let C₀ : ℝ := max (2 * (16 : ℝ) ^ (r - 1)) 4
  refine ⟨5 * C₀, by positivity, fun {n} hn θ {δ} hδ0 hδ1 ℓ ↦ ?_⟩
  let V := totalVariation r θ
  let shell := (rdpPartition r θ δ).filter fun I ↦
    (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
      (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ
  have hsub : shell ⊆ (Finset.Icc (ℓ - 2) (ℓ + 2)).biUnion fun d ↦
      rdpLeavesAt r θ V δ d 0 (n - 1) := fun I hI ↦ by
    rw [Finset.mem_filter, rdpPartition_def, ite_eq_left hn] at hI
    obtain ⟨d, hd⟩ := mem_rdpIntervals_exists_depth r θ V δ 0 (n - 1) hI.1
    have hbnd := rdpLeavesAt_card_bounds hn r θ V δ d hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := hbnd.1.trans hI.2.2; rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have h2 := hI.2.1.trans hbnd.2; rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    have hdl := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      (by exact_mod_cast (show (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (d + 2) by rw [pow_add]; nlinarith))
    have hdu := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
      (by exact_mod_cast (show (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (ℓ + 2) by rw [pow_add]; nlinarith))
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, hdu⟩, hd⟩
  have hr1_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have h4eq : (2 : ℝ) ^ ((2 : ℝ) * ((r : ℝ) - 1)) = (4 : ℝ) ^ (r - 1) := by
    rw [← hr_cast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) (r - 1), ← Real.rpow_mul (by norm_num)]
  have hdepth_bound : ∀ d ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
      ((rdpLeavesAt r θ V δ d 0 (n - 1)).card : ℝ) ≤
        C₀ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) := by
    intro d hd; rw [Finset.mem_Icc] at hd
    have hpow4 : (2 : ℝ) ^ d ≤ 4 * (2 : ℝ) ^ ℓ := by
      have h : ((2 ^ d : ℕ) : ℝ) ≤ ((2 ^ (ℓ + 2) : ℕ) : ℝ) :=
        by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hd.2
      push_cast at h; rw [pow_add] at h; linarith
    rcases d with _ | d'
    · have hc1 : ((rdpLeavesAt r θ V δ 0 0 (n - 1)).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (rdpAtDepth_card_le r θ V δ 0 0 (n - 1))
      have h0le := two_rpow_neg_mul_le (a := 0) (b := ℓ) (k := 2) hr1_nonneg (by omega)
      simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, Nat.cast_ofNat, h4eq] at h0le
      have h16 : (4 : ℝ) ^ (r - 1) ≤ C₀ := (pow_le_pow_left₀ (by norm_num)
        (by norm_num : (4 : ℝ) ≤ 16) (r - 1)).trans (by
          have : (0 : ℝ) ≤ (16 : ℝ) ^ (r - 1) := by positivity
          exact (by linarith : (16 : ℝ) ^ (r - 1) ≤ 2 * (16 : ℝ) ^ (r - 1)).trans
            (le_max_left _ _))
      have hmin1 : (1 : ℝ) ≤ C₀ * ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) :=
        h0le.trans ((mul_le_mul_of_nonneg_left (le_div_self (by positivity) hδ0 hδ1)
          (by positivity)).trans (mul_le_mul_of_nonneg_right h16 (by positivity)))
      have hmin2 : (1 : ℝ) ≤ C₀ * (2 : ℝ) ^ ℓ := by
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := ℓ),
          le_max_right (2 * (16 : ℝ) ^ (r - 1)) 4]
      rw [mul_min_of_nonneg _ _ (by positivity)]; exact hc1.trans (le_min hmin1 hmin2)
    · have hcard1 : ((rdpLeavesAt r θ V δ (d' + 1) 0 (n - 1)).card : ℝ) ≤
          2 * ((rdpSplitsAt r θ V δ d' 0 (n - 1)).card : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans
          (rdpAtDepth_succ_card_le_splits r θ V δ d' 0 (n - 1))
      have hcard2 : ((rdpLeavesAt r θ V δ (d' + 1) 0 (n - 1)).card : ℝ) ≤ (2 : ℝ) ^ (d' + 1) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans
          (rdpAtDepth_card_le r θ V δ (d' + 1) 0 (n - 1))
      have hpow_comp := two_rpow_neg_mul_le (a := d' + 1) (b := ℓ) (k := 2) hr1_nonneg (by omega)
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, h4eq] at hpow_comp
      have h16 : (4 : ℝ) ^ (r - 1) * (4 : ℝ) ^ (r - 1) = (16 : ℝ) ^ (r - 1) := by
        rw [← mul_pow]; norm_num
      have hterm1 : ((rdpLeavesAt r θ V δ (d' + 1) 0 (n - 1)).card : ℝ) ≤
          C₀ * ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) :=
        calc ((rdpLeavesAt r θ V δ (d' + 1) 0 (n - 1)).card : ℝ)
            ≤ 2 * ((4 : ℝ) ^ (r - 1) *
                (2 : ℝ) ^ (-(((d' + 1 : ℕ) : ℝ) * ((r : ℝ) - 1))) / δ) :=
              hcard1.trans (mul_le_mul_of_nonneg_left
                (rdpSplitsAt_card_bound hn hr θ hδ0 d') (by norm_num))
          _ ≤ 2 * ((4 : ℝ) ^ (r - 1) *
                ((4 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1)))) / δ) := by gcongr
          _ = (2 * (16 : ℝ) ^ (r - 1)) * ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) := by
              rw [← h16]; ring
          _ ≤ C₀ * ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hterm2 : ((rdpLeavesAt r θ V δ (d' + 1) 0 (n - 1)).card : ℝ) ≤ C₀ * (2 : ℝ) ^ ℓ :=
        hcard2.trans (hpow4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      rw [mul_min_of_nonneg _ _ (by positivity)]; exact le_min hterm1 hterm2
  calc (shell.card : ℝ)
      ≤ (((Finset.Icc (ℓ - 2) (ℓ + 2)).biUnion fun d ↦
          rdpLeavesAt r θ V δ d 0 (n - 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Finset.Icc (ℓ - 2) (ℓ + 2), ((rdpLeavesAt r θ V δ d 0 (n - 1)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ((Finset.Icc (ℓ - 2) (ℓ + 2)).card : ℝ) *
          (C₀ * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ)) :=
        (Finset.sum_le_sum hdepth_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (5 * C₀) * min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ℓ) := by
        have hcard5 : ((Finset.Icc (ℓ - 2) (ℓ + 2)).card : ℝ) ≤ 5 := by
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (ℓ - 2) (ℓ + 2)).card ≤ 5)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard5 (by positivity)) (by positivity)

private theorem nat_log_two_shell_mem {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let ℓ := Nat.log 2 (n / k)
    ℓ ≤ Nat.log 2 n ∧
      (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ := by
  intro ℓ
  have hlo : 2 ^ ℓ ≤ n / k := Nat.pow_log_le_self 2 (Nat.div_pos hkn hk1).ne'
  have hhi : n / k < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / k)
  have hk_lo : (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (k : ℝ) := by
    have hnr : (n : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (ℓ + 1) := by
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hk1).mp hhi).le.trans_eq (mul_comm _ _)
    rw [div_le_iff₀ (by positivity)]; rw [pow_succ'] at hnr; linarith
  have hk_hi : (k : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ := by
    have hkr : (k : ℝ) * (2 : ℝ) ^ ℓ ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left k hlo).trans (Nat.mul_div_le n k)
    rw [le_div_iff₀ (by positivity)]; linarith
  exact ⟨Nat.log_mono_right (Nat.div_le_self n k), hk_lo, hk_hi⟩

theorem rdpPartition_subset_biUnion_shell {n r : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    let P := rdpPartition r θ δ
    P ⊆ (Finset.range (Nat.log 2 n + 1)).biUnion fun ℓ ↦ P.filter fun I ↦
      (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
        (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ := fun I hI ↦ by
  have hI_int :=
    ((isIntervalPartition_iff n _).mp (isIntervalPartition_rdpPartition hn r θ δ)).1 I hI
  have hsh := nat_log_two_shell_mem (card_pos_of_mem_discreteIntervals hI_int)
    ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n))
  exact Finset.mem_biUnion.mpr ⟨Nat.log 2 (n / I.card),
    Finset.mem_range.mpr (Nat.lt_succ_of_le hsh.1), Finset.mem_filter.mpr ⟨hI, hsh.2.1, hsh.2.2⟩⟩

theorem min_two_pow_sum_le {a b δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) :
    ∑ ℓ ∈ Finset.range M,
      min ((2 : ℝ) ^ (-((ℓ : ℝ) * b)) / δ) ((2 : ℝ) ^ ((ℓ : ℝ) * a)) ≤
      ((2 : ℝ) ^ a + 2) * δ ^ (-(a / (a + b))) := by
  have hab_pos : 0 < a + b := by linarith
  let X : ℝ := δ ^ (-(1 / (a + b)))
  have hX1 : 1 ≤ X := by
    dsimp [X]; rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
    exact Real.one_le_rpow ((one_le_inv₀ hδ0).mpr hδ1) (by positivity)
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hX_ab : X ^ (a + b) = δ⁻¹ := by
    dsimp [X]; rw [← Real.rpow_mul hδ0.le,
      show -(1 / (a + b)) * (a + b) = -1 by field_simp [hab_pos.ne'], Real.rpow_neg_one]
  have hX_a : X ^ a = δ ^ (-(a / (a + b))) := by
    dsimp [X]; rw [← Real.rpow_mul hδ0.le]; congr 1; ring
  let K : ℕ := Nat.ceil X; let ℓs : ℕ := Nat.clog 2 K
  have hX_le_pow : X ≤ (2 : ℝ) ^ ℓs :=
    (Nat.le_ceil X).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) K)
  have hpow_le_2X : (2 : ℝ) ^ ℓs ≤ 2 * X := by
    by_cases h0 : ℓs = 0
    · rw [h0, pow_zero]; linarith
    · have hnot : ¬ K ≤ 2 ^ (ℓs - 1) := fun hle ↦ by
        have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle; omega
      have hlt_X : ((2 ^ (ℓs - 1) : ℕ) : ℝ) < X := Nat.lt_ceil.mp (lt_of_not_ge hnot)
      push_cast at hlt_X
      have : (2 : ℝ) ^ ℓs = 2 * (2 : ℝ) ^ (ℓs - 1) := by
        conv_lhs => rw [show ℓs = (ℓs - 1) + 1 by omega, pow_succ']
      linarith
  have hsplit : ∑ ℓ ∈ Finset.range M,
      min ((2 : ℝ) ^ (-((ℓ : ℝ) * b)) / δ) ((2 : ℝ) ^ ((ℓ : ℝ) * a)) ≤
      (∑ ℓ ∈ (Finset.range M).filter (· < ℓs), (2 : ℝ) ^ ((ℓ : ℝ) * a)) +
        ∑ ℓ ∈ (Finset.range M).filter (fun ℓ ↦ ¬ ℓ < ℓs),
          (2 : ℝ) ^ (-((ℓ : ℝ) * b)) / δ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (· < ℓs)]
    exact add_le_add (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)
      (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
  have hhead : ∑ ℓ ∈ (Finset.range M).filter (· < ℓs), (2 : ℝ) ^ ((ℓ : ℝ) * a) ≤
      (2 : ℝ) ^ a * X ^ a := by
    let q : ℝ := (2 : ℝ) ^ a
    have hq_ge2 : 2 ≤ q := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha
    have h1 : ∑ ℓ ∈ (Finset.range M).filter (· < ℓs), (2 : ℝ) ^ ((ℓ : ℝ) * a) ≤
        ∑ ℓ ∈ Finset.range ℓs, q ^ ℓ :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2)
        fun _ _ _ ↦ by positivity).trans_eq (Finset.sum_congr rfl fun ℓ _ ↦ by
        dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ a) ℓ, ← Real.rpow_mul (by norm_num),
          mul_comm])
    have hgeom : ∑ ℓ ∈ Finset.range ℓs, q ^ ℓ ≤ q ^ ℓs := by
      have := geom_sum_mul q ℓs; nlinarith [pow_nonneg (by positivity : 0 ≤ q) ℓs]
    have hqpow : q ^ ℓs ≤ (2 : ℝ) ^ a * X ^ a := by
      dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ a) ℓs, ← Real.rpow_mul (by norm_num),
        mul_comm a (ℓs : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
        ← Real.mul_rpow (by norm_num) hX_pos.le]
      exact Real.rpow_le_rpow (by positivity) hpow_le_2X (by linarith)
    exact h1.trans (hgeom.trans hqpow)
  have htail : ∑ ℓ ∈ (Finset.range M).filter (fun ℓ ↦ ¬ ℓ < ℓs),
      (2 : ℝ) ^ (-((ℓ : ℝ) * b)) / δ ≤ 2 * X ^ a := by
    by_cases hM : M ≤ ℓs
    · rw [Finset.filter_eq_empty_iff.mpr (fun ℓ hℓ ↦ by
        rw [Finset.mem_range] at hℓ; push Not; omega), Finset.sum_empty]; positivity
    · have hfilt : (Finset.range M).filter (fun ℓ ↦ ¬ ℓ < ℓs) = Finset.Ico ℓs M := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Finset.sum_Ico_eq_sum_range]
      let p : ℝ := (2 : ℝ) ^ (-b)
      have hp_half : p ≤ 1 / 2 := by
        simpa [p, Real.rpow_neg_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -b ≤ -1)
      have hterm : ∀ j, (2 : ℝ) ^ (-(((ℓs + j : ℕ) : ℝ) * b)) / δ ≤ X ^ a * p ^ j := fun j ↦ by
        have hdecomp : (2 : ℝ) ^ (-(((ℓs + j : ℕ) : ℝ) * b)) = ((2 : ℝ) ^ ℓs) ^ (-b) * p ^ j := by
          push_cast; rw [add_mul, neg_add, Real.rpow_add (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) ℓs, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast p j]
          dsimp [p]; rw [← Real.rpow_mul (by norm_num)]; congr 2 <;> ring
        have hbase : ((2 : ℝ) ^ ℓs) ^ (-b) / δ ≤ X ^ a := by
          have hle_X : ((2 : ℝ) ^ ℓs) ^ (-b) ≤ X ^ (-b) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg hX_pos.le,
              inv_le_inv₀ (by positivity) (by positivity)]
            exact Real.rpow_le_rpow hX_pos.le hX_le_pow (by linarith)
          calc ((2 : ℝ) ^ ℓs) ^ (-b) / δ ≤ X ^ (-b) / δ := div_le_div_of_nonneg_right hle_X hδ0.le
            _ = X ^ (-b) * X ^ (a + b) := by rw [div_eq_mul_inv, ← hX_ab]
            _ = X ^ a := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        rw [hdecomp, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hbase (pow_nonneg (by positivity) j)
      have hgeom : ∑ j ∈ Finset.range (M - ℓs), p ^ j ≤ 2 := by
        have := geom_sum_mul (1 / 2 : ℝ) (M - ℓs)
        have hsum_le : ∑ j ∈ Finset.range (M - ℓs), p ^ j ≤
            ∑ j ∈ Finset.range (M - ℓs), (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hp_half j
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M - ℓs) from by positivity]
      calc ∑ j ∈ Finset.range (M - ℓs), (2 : ℝ) ^ (-(((ℓs + j : ℕ) : ℝ) * b)) / δ
          ≤ X ^ a * ∑ j ∈ Finset.range (M - ℓs), p ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hterm j
        _ ≤ X ^ a * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 * X ^ a := by ring
  exact (hsplit.trans (add_le_add hhead htail)).trans_eq (by rw [← hX_a]; ring)

/-- Part (c) of `prop:piecewise` for `rdpPartition` when `r ≥ 2`: for `0 < δ ≤ 1`,
`(rdpPartition r θ δ).card ≤ C_r * δ ^ (-(1 / r))`. -/
theorem rdpPartition_card_le {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) (θ : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
      (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1),
      ((rdpPartition r θ δ).card : ℝ) ≤ C * δ ^ (-(1 / (r : ℝ))) := by
  obtain ⟨C₀, hC₀, hshell⟩ := rdpPartition_shell_card_le (by omega : 1 ≤ r)
  refine ⟨4 * C₀, by positivity, fun {n} hn θ {δ} hδ0 hδ1 ↦ ?_⟩
  let P := rdpPartition r θ δ
  let shell := fun ℓ : ℕ ↦ P.filter fun I ↦
    (1 / 2 : ℝ) * (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (I.card : ℝ) ∧
      (I.card : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ ℓ
  have hcov := rdpPartition_subset_biUnion_shell (r := r) hn θ δ
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hgeom := min_two_pow_sum_le (le_refl (1 : ℝ)) (by linarith : (1 : ℝ) ≤ (r : ℝ) - 1)
    hδ0 hδ1 (Nat.log 2 n + 1)
  rw [show (1 : ℝ) + ((r : ℝ) - 1) = (r : ℝ) by ring,
    show (2 : ℝ) ^ (1 : ℝ) + 2 = 4 by norm_num] at hgeom
  have hcard_cov : P.card ≤ ((Finset.range (Nat.log 2 n + 1)).biUnion shell).card :=
    Finset.card_le_card hcov
  calc (P.card : ℝ) ≤ (((Finset.range (Nat.log 2 n + 1)).biUnion shell).card : ℝ) := by
        exact_mod_cast hcard_cov
    _ ≤ ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1), ((shell ℓ).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ C₀ * ∑ ℓ ∈ Finset.range (Nat.log 2 n + 1),
          min ((2 : ℝ) ^ (-((ℓ : ℝ) * ((r : ℝ) - 1))) / δ) ((2 : ℝ) ^ ((ℓ : ℝ) * (1 : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        simpa only [mul_one, Real.rpow_natCast] using hshell hn θ hδ0 hδ1 ℓ
    _ ≤ C₀ * (4 * δ ^ (-(1 / (r : ℝ)))) := mul_le_mul_of_nonneg_left hgeom hC₀.le
    _ = (4 * C₀) * δ ^ (-(1 / (r : ℝ))) := by ring

private theorem edgeDiff_single_zero {n : ℕ} (hn : 0 < n) (k : ℕ) :
    |edgeDiff (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) k| =
      if k = 0 ∧ 1 < n then 1 else 0 := by
  by_cases hlt : k + 1 < n
  · rw [edgeDiff, dite_eq_left hlt]
    by_cases hk : k = 0
    · subst hk; rw [ite_eq_left ⟨rfl, hlt⟩, PiLp.single_apply, PiLp.single_apply,
        ite_eq_right (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)),
        ite_eq_left (rfl : (⟨0, Nat.lt_of_succ_lt hlt⟩ : Fin n) = ⟨0, hn⟩),
        zero_sub, abs_neg, abs_one]
    · rw [ite_eq_right fun hc ↦ hk hc.1, PiLp.single_apply, PiLp.single_apply,
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
        ite_eq_right (Fin.ne_of_val_ne hk), sub_self, abs_zero]
  · rw [edgeDiff, dite_eq_right hlt, abs_zero, ite_eq_right fun hc ↦ hlt (by omega)]

private theorem itv_one_Icc_single_zero {n : ℕ} (hn : 0 < n) {a b : ℕ} (hab : a ≤ b)
    (hbn : b < n) :
    intervalTotalVariation 1 (Finset.Icc ⟨a, by omega⟩ ⟨b, hbn⟩)
        (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) =
      if a = 0 ∧ 0 < b then 1 else 0 := by
  rw [intervalTotalVariation_one_Icc (Fin.mk_le_mk.mpr hab)]
  simp only [edgeDiff_single_zero hn]; split_ifs with h
  · rw [Finset.sum_eq_single 0 (fun _ _ hk ↦ ite_eq_right fun h0 ↦ hk h0.1)
      (fun hm ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, h.2⟩) hm), ite_eq_left ⟨rfl, by omega⟩]
  · refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun hc ↦ ?_
    rw [Finset.mem_Ico] at hk; exact h ⟨by omega, by omega⟩

private theorem rdpIntervals_single_zero_card {n : ℕ} (k m : ℕ) (hk : m ≤ k) (hn : n = 2 ^ k) :
    let i0 : Fin n := ⟨0, by rw [hn]; positivity⟩
    (rdpIntervals 1 (EuclideanSpace.single i0 (1 : ℝ)) 1 (1 / 2) 0 (2 ^ m - 1)).card = m + 1 := by
  intro i0; let θ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  have hn_pos : 0 < n := by rw [hn]; positivity
  induction m with
  | zero => rw [pow_zero, Nat.sub_self, rdpIntervals_def, dite_eq_left ⟨le_rfl, hn_pos⟩]; simp
  | succ m ih =>
    have hm_le : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hpow_ge2 : 2 ≤ 2 ^ (m + 1) := by
      have := Nat.one_le_pow m 2 (by norm_num); rw [pow_succ']; omega
    have hbn : 2 ^ (m + 1) - 1 < n := by omega
    have hle_R : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by rw [pow_succ']; omega
    have htv_eq := itv_one_Icc_single_zero hn_pos (Nat.zero_le _) hbn
    rw [ite_eq_left (⟨rfl, by omega⟩ : 0 = 0 ∧ 0 < 2 ^ (m + 1) - 1)] at htv_eq
    have hsplit : 2 ≤ (2 ^ (m + 1) - 1) - 0 + 1 ∧ (1 : ℝ) * (1 / 2) <
        intervalTotalVariation 1 (Finset.Icc ⟨0, hn_pos⟩ ⟨2 ^ (m + 1) - 1, hbn⟩) θ := by
      refine ⟨by omega, ?_⟩; dsimp [θ, i0]; rw [htv_eq]; norm_num
    have hR_sing : rdpIntervals 1 θ 1 (1 / 2) (2 ^ m) (2 ^ (m + 1) - 1) =
        {Finset.Icc ⟨2 ^ m, by omega⟩ ⟨2 ^ (m + 1) - 1, hbn⟩} := by
      rw [rdpIntervals_def, dite_eq_left ⟨hle_R, hbn⟩]; dsimp only
      have htvR := itv_one_Icc_single_zero hn_pos hle_R hbn
      have h2m0 : ¬ (2 ^ m = 0 ∧ 0 < 2 ^ (m + 1) - 1) := fun _ ↦ by
        have := Nat.one_le_pow m 2 (by norm_num); omega
      rw [ite_eq_right h2m0] at htvR
      exact ite_eq_right fun hc ↦ by dsimp [θ, i0] at hc; linarith [hc.2]
    have hhalf : ((2 ^ (m + 1) - 1) - 0 + 1) / 2 = 2 ^ m := by rw [Nat.sub_zero, pow_succ']; omega
    rw [rdpIntervals_def, dite_eq_left ⟨Nat.zero_le _, hbn⟩]; dsimp only
    rw [ite_eq_left hsplit, zero_add, hhalf, hR_sing]
    have hdisj : Disjoint (rdpIntervals 1 θ 1 (1 / 2) 0 (2 ^ m - 1))
        {Finset.Icc (⟨2 ^ m, by omega⟩ : Fin n) ⟨2 ^ (m + 1) - 1, hbn⟩} := by
      rw [Finset.disjoint_singleton_right]; intro hmem
      have hpL := rdpIntervals_partitionAux 1 θ 1 (1 / 2) 0 (2 ^ m - 1) (Nat.zero_le _) (by omega)
      have hsub := Finset.subset_biUnion_of_mem id hmem; rw [hpL.2.2] at hsub
      have hpt := Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr ⟨le_rfl, Fin.mk_le_mk.mpr hle_R⟩))
      have : 2 ^ m ≤ 2 ^ m - 1 := hpt.2; have := Nat.one_le_pow m 2 (by norm_num); omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, ih (Nat.le_of_succ_le hk)]

/-- Counterexample showing that at `r = 1`, recursive dyadic partitioning (`rdpPartition`)
fails part (c) of `prop:piecewise` uniformly in `n`: for `θ = e_0` on `n = 2^k` and `δ = 1/2`,
`rdpPartition 1 θ (1/2)` produces `k + 1` intervals, growing unboundedly with `n`. -/
theorem rdpPartition_one_card_unbounded :
    ∀ C > 0, ∃ (n : ℕ) (_ : 0 < n) (θ : EuclideanSpace ℝ (Fin n)),
      C * (1 / 2 : ℝ) ^ (-(1 / (1 : ℝ))) < ((rdpPartition 1 θ (1 / 2)).card : ℝ) := by
  intro C _; obtain ⟨k, hk⟩ := exists_nat_gt (2 * C)
  let n : ℕ := 2 ^ k; have hn : 0 < n := by positivity
  let i0 : Fin n := ⟨0, hn⟩; let θ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  have hk1 : 1 ≤ k := by by_contra h0; rw [show k = 0 by omega, Nat.cast_zero] at hk; linarith
  have htv : totalVariation 1 θ = 1 := by
    rw [← intervalTotalVariation_univ hn 1 θ]
    have huni : (Finset.univ : Finset (Fin n)) =
        Finset.Icc i0 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext x; simp only [Finset.mem_univ, Finset.mem_Icc, Fin.le_def, i0]
      exact ⟨fun _ ↦ ⟨Nat.zero_le _, Nat.le_sub_one_of_lt x.isLt⟩, fun _ ↦ trivial⟩
    have hn1 : 1 < n := by change 1 < 2 ^ k; exact Nat.one_lt_pow (by omega) (by norm_num)
    rw [huni, itv_one_Icc_single_zero hn (Nat.zero_le _) (Nat.sub_lt hn Nat.one_pos)]
    exact ite_eq_left ⟨rfl, Nat.sub_pos_of_lt hn1⟩
  refine ⟨n, hn, θ, ?_⟩
  rw [rdpPartition_def, ite_eq_left hn, htv,
    rdpIntervals_single_zero_card (n := n) k k le_rfl rfl,
    show (1 / 2 : ℝ) ^ (-(1 / (1 : ℝ))) = 2 by rw [div_one, Real.rpow_neg_one]; norm_num]
  push_cast; linarith

/-- Counterexample for `δ > 1` in `prop:piecewise` (c): for every `r ≥ 1` and `C > 0`, choosing
`δ > max 1 (C ^ r)` yields `C * δ ^ (-(1 / r)) < 1 ≤ P.card` for every interval partition `P`. -/
theorem prop_piecewise_delta_gt_one_counterexample {r : ℕ} (hr : 1 ≤ r) :
    ∀ C > 0, ∃ δ > (1 : ℝ), ∀ {n : ℕ} (_hn : 0 < n) (P : Finset (Finset (Fin n))),
      IsIntervalPartition n P → C * δ ^ (-(1 / (r : ℝ))) < (P.card : ℝ) := by
  intro C _; let M : ℝ := max 1 C + 1
  have hM : 1 < M := by linarith [le_max_left (1 : ℝ) C]
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  refine ⟨M ^ r, one_lt_pow₀ hM (by omega), fun {n} hn P hP ↦ ?_⟩
  have hrpow : (M ^ r) ^ (-(1 / (r : ℝ))) = M⁻¹ := by
    rw [← Real.rpow_natCast M r, ← Real.rpow_mul (by positivity),
      show (r : ℝ) * -(1 / (r : ℝ)) = -1 by field_simp [hr_pos.ne'], Real.rpow_neg_one]
  have hlt1 : C * (M ^ r) ^ (-(1 / (r : ℝ))) < 1 := by
    rw [hrpow, ← div_eq_mul_inv, div_lt_one (by positivity)]; linarith [le_max_right (1 : ℝ) C]
  exact lt_of_lt_of_le hlt1 (by exact_mod_cast card_isIntervalPartition_pos hn hP)

end RecursiveDyadicPartition

end Papers.arxiv_2410_03041
