module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17597.PermutationCovariance
public import Papers.arxiv_2406_17597.PermutationTensors
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Alternating Power-Averaged Covariance Matrices for Skew-Invariant Tensors (`arXiv:2406.17597v1`)

This module formalizes Theorem 4.12 of Kim Batselier, *Constructing
structured tensor priors for Bayesian inverse problems*, `arXiv:2406.17597v1`
(`ex_article.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_17597.orbitLen`,
  `Papers.arxiv_2406_17597.permOrder_permMatrix_eq_lcm_orbitLen`,
  `Papers.arxiv_2406_17597.skewPermCovMatrix_permMatrix_diag`:
  cycle-orbit length, least-common-multiple order formula, and exact cycle-parity diagonal formula
  for `skewPermCovMatrix`.
* `Papers.arxiv_2406_17597.isSymm_skewPermCovMatrix`,
  `Papers.arxiv_2406_17597.skewPermCovMatrix_sq`,
  `Papers.arxiv_2406_17597.posSemidef_skewPermCovMatrix`,
  `Papers.arxiv_2406_17597.psdSqrt_skewPermCovMatrix`,
  `Papers.arxiv_2406_17597.pinv_skewPermCovMatrix`,
  `Papers.arxiv_2406_17597.skewPermInvariant_gaussian_support_iff`,
  `Papers.arxiv_2406_17597.skewSymmetric_gaussian_support_iff`:
  symmetry, idempotency, positive semidefiniteness, square root, pseudoinverse, and Gaussian
  prior characterization for even-order skew-$\boldsymbol{P}$-invariant tensors, instantiated on
  $J \times J$ skew-symmetric matrices (`2 ≤ J`).

## Source correspondence

* Section 4, Theorem 4.12 (`\label{theo:skewcovar}`,
  `ex_article.tex:655-680`): `orbitLen`, `permOrder_permMatrix_eq_lcm_orbitLen`,
  `skewPermCovMatrix_permMatrix_diag`, `skewPermCovMatrix_diag_nonneg`,
  `exists_skewPermCovMatrix_diag_pos`, `isSymm_skewPermCovMatrix`, `mul_skewPermCovMatrix`,
  `sum_alternating_pow_permOrder_sq`, `skewPermCovMatrix_sq`, `posSemidef_skewPermCovMatrix`,
  `psdSqrt_skewPermCovMatrix`, `isMoorePenroseInverse_skewPermCovMatrix`,
  `pinv_skewPermCovMatrix`, `covariancePseudoInverse_skewPermCovMatrix`,
  `range_skewPermCovMatrix_eq_skewPermInvariant`, `ae_isSkewPermInvariant_multivariateGaussian`,
  `skewPermInvariant_gaussian_support_iff`, `skewSymmetric_gaussian_support_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators MatrixOrder

private lemma permMatrix_apply_ite {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma sum_Icc_compl {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 K, f (if k = K then K else K - k) = ∑ k ∈ Finset.Icc 1 K, f k := by
  refine Finset.sum_nbij (fun k ↦ if k = K then K else K - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; split_ifs <;> omega
  · intro k₁ hk₁ k₂ hk₂ hfeq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    by_cases h1 : k₁ = K <;> by_cases h2 : k₂ = K <;>
      simp only [h1, h2, ↓reduceIte] at hfeq <;> omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm; rw [Set.mem_image]
    refine ⟨if m = K then K else K - m, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Icc]; split_ifs <;> omega
    · by_cases hmK : m = K
      · simp [hmK]
      · have hne : K - m ≠ K := by omega
        simp only [hmK, hne, ↓reduceIte]; omega

private lemma sum_Icc_rot {M : Type*} [AddCommMonoid M] {K : ℕ} (hK : 1 ≤ K) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 K, f (if k = K then 1 else k + 1) = ∑ k ∈ Finset.Icc 1 K, f k := by
  refine Finset.sum_nbij (fun k ↦ if k = K then 1 else k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; split_ifs <;> omega
  · intro k₁ hk₁ k₂ hk₂ hfeq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    by_cases h1 : k₁ = K <;> by_cases h2 : k₂ = K <;>
      simp only [h1, h2, ↓reduceIte] at hfeq <;> omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm; rw [Set.mem_image]
    refine ⟨if m = 1 then K else m - 1, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Icc]; split_ifs <;> omega
    · by_cases hm1 : m = 1
      · simp [hm1]
      · have hne : m - 1 ≠ K := by omega
        simp only [hm1, hne, ↓reduceIte]; omega

private lemma sum_Icc_mul_ite_dvd {M : Type*} [AddCommMonoid M] {L : ℕ} (hL : 1 ≤ L) (q : ℕ)
    (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (L * q), (if L ∣ k then f k else 0) =
      ∑ m ∈ Finset.Icc 1 q, f (L * m) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun m ↦ L * m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_le_mul hL hm.1, Nat.mul_le_mul_left L hm.2⟩, dvd_mul_right L m⟩
  · intro _ _ _ _ hfeq
    exact Nat.mul_left_cancel (Nat.lt_of_lt_of_le Nat.zero_lt_one hL) hfeq
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkq⟩, m, rfl⟩ := hk
    rw [Set.mem_image]; refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hk1
    · exact ⟨hmpos, Nat.le_of_mul_le_mul_left hkq (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩

private lemma sum_Icc_neg_one_pow_two_mul (r : ℕ) :
    ∑ m ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ m = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (2 * (r + 1)) =
        insert (2 * r + 2) (insert (2 * r + 1) (Finset.Icc 1 (2 * r))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : 2 * r + 2 ∉ insert (2 * r + 1) (Finset.Icc 1 (2 * r)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : 2 * r + 1 ∉ Finset.Icc 1 (2 * r) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      Even.neg_one_pow ⟨r + 1, by ring⟩, Odd.neg_one_pow ⟨r, rfl⟩]
    ring

private lemma pow_apply_eq_self_of_apply_eq {ι : Type*} {σ : Equiv.Perm ι} {i : ι}
    (h : σ i = i) (n : ℕ) : (σ ^ n) i = i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]

private lemma zpow_apply_eq_self_of_apply_eq {ι : Type*} {σ : Equiv.Perm ι} {i : ι}
    (h : σ i = i) (k : ℤ) : (σ ^ k) i = i := by
  cases k with
  | ofNat n => exact pow_apply_eq_self_of_apply_eq h n
  | negSucc n =>
    have hinv : σ⁻¹ i = i := Equiv.Perm.inv_eq_iff_eq.mpr h.symm
    change ((σ ^ (n + 1))⁻¹) i = i; rw [← inv_pow]
    exact pow_apply_eq_self_of_apply_eq hinv (n + 1)

private lemma pow_mulVec_of_isSkewPermInvariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {w : ι → ℝ} (hw : IsSkewPermInvariant P w) (k : ℕ) :
    (P ^ k) *ᵥ w = (-1 : ℝ) ^ k • w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, isSkewPermInvariant_iff.mp hw, Matrix.mulVec_neg, ih,
      pow_succ (-1 : ℝ) k, mul_comm ((-1 : ℝ) ^ k) (-1), mul_smul, neg_one_smul]

section SkewPermCov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Length of the cycle orbit of `i : ι` under a permutation `σ : Equiv.Perm ι`. -/
def orbitLen (σ : Equiv.Perm ι) (i : ι) : ℕ :=
  (Finset.univ.filter (σ.SameCycle i)).card

theorem orbitLen_def (σ : Equiv.Perm ι) (i : ι) :
    orbitLen σ i = (Finset.univ.filter (σ.SameCycle i)).card := by rfl

/-- Every cycle orbit has length at least `1`. -/
theorem one_le_orbitLen (σ : Equiv.Perm ι) (i : ι) : 1 ≤ orbitLen σ i :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, .rfl⟩⟩

/-- Elements in the same `σ`-cycle have identical orbit length. -/
theorem orbitLen_eq_of_sameCycle {σ : Equiv.Perm ι} {i j : ι} (h : σ.SameCycle i j) :
    orbitLen σ i = orbitLen σ j := by
  rw [orbitLen_def, orbitLen_def]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hik ↦ h.symm.trans hik, fun hjk ↦ h.trans hjk⟩

/-- `orbitLen σ i` coincides with the group order `orderOf (σ.cycleOf i)`. -/
theorem orbitLen_eq_orderOf_cycleOf (σ : Equiv.Perm ι) (i : ι) :
    orbitLen σ i = orderOf (σ.cycleOf i) := by
  rw [orbitLen_def]
  by_cases hσi : σ i = i
  · have hfilter : Finset.univ.filter (σ.SameCycle i) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨k, hk⟩ ↦ hk.symm.trans (zpow_apply_eq_self_of_apply_eq hσi k),
        fun hji ↦ hji ▸ .rfl⟩
    rw [hfilter, Finset.card_singleton, (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hσi, orderOf_one]
  · have hfilter : Finset.univ.filter (σ.SameCycle i) = (σ.cycleOf i).support := by
      ext j; simp [Equiv.Perm.mem_support_cycleOf_iff' hσi]
    rw [hfilter, (Equiv.Perm.isCycle_cycleOf σ hσi).orderOf]

private lemma pow_apply_eq_self_iff_orbitLen_dvd (σ : Equiv.Perm ι) (i : ι) (k : ℕ) :
    (σ ^ k) i = i ↔ orbitLen σ i ∣ k := by
  rw [orbitLen_eq_orderOf_cycleOf, ← Equiv.Perm.cycleOf_pow_apply_self]
  by_cases hσi : σ i = i
  · rw [(Equiv.Perm.cycleOf_eq_one_iff σ).mpr hσi, one_pow, Equiv.Perm.coe_one, id_eq,
      orderOf_one]; simp
  · have hc : (σ.cycleOf i).IsCycle := Equiv.Perm.isCycle_cycleOf σ hσi
    have hci : (σ.cycleOf i) i ≠ i := by rwa [Equiv.Perm.cycleOf_apply_self]
    rw [← hc.pow_eq_one_iff' hci, orderOf_dvd_iff_pow_eq_one]

private lemma orbitLen_dvd_permOrder (σ : Equiv.Perm ι) (i : ι) :
    orbitLen σ i ∣ permOrder (σ.permMatrix ℝ) := by
  rw [orbitLen_eq_orderOf_cycleOf, permOrder_permMatrix]
  exact Equiv.Perm.orderOf_cycleOf_dvd_orderOf σ i

/-- Reduction of the diagonal sum `∑_{k=1}^K f(k) (P^k)_{i,i}` to multiples of `orbitLen σ i`. -/
theorem sum_Icc_permOrder_pow_diag (σ : Equiv.Perm ι) (i : ι) (f : ℕ → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ permOrder (σ.permMatrix ℝ) = orbitLen σ i * q ∧
      ∑ k ∈ Finset.Icc 1 (permOrder (σ.permMatrix ℝ)), f k * ((σ.permMatrix ℝ) ^ k) i i =
        ∑ m ∈ Finset.Icc 1 q, f (orbitLen σ i * m) := by
  have hK1 : 1 ≤ permOrder (σ.permMatrix ℝ) :=
    one_le_permOrder ((Matrix.isPermutationMatrix_def _).mpr ⟨σ, rfl⟩)
  obtain ⟨q, hKq⟩ := orbitLen_dvd_permOrder σ i
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · rw [mul_zero] at hKq; omega
    · exact hqpos
  refine ⟨q, hq1, hKq, ?_⟩
  have hterms : ∀ k : ℕ, f k * ((σ.permMatrix ℝ) ^ k) i i =
      if orbitLen σ i ∣ k then f k else 0 := fun k ↦ by
    rw [permMatrix_pow, permMatrix_apply_ite]
    simp only [pow_apply_eq_self_iff_orbitLen_dvd]; split_ifs <;> ring
  simp_rw [hterms]
  rw [hKq, sum_Icc_mul_ite_dvd (one_le_orbitLen σ i) q f]

/-- The multiplicative order `permOrder (σ.permMatrix ℝ)` equals the least common multiple of
the cycle-orbit lengths `orbitLen σ i` across `i : ι`. -/
theorem permOrder_permMatrix_eq_lcm_orbitLen (σ : Equiv.Perm ι) :
    permOrder (σ.permMatrix ℝ) = Finset.univ.lcm (orbitLen σ) := by
  apply Nat.dvd_antisymm
  · rw [permOrder_permMatrix, orderOf_dvd_iff_pow_eq_one]; ext i
    rw [Equiv.Perm.coe_one, id_eq, pow_apply_eq_self_iff_orbitLen_dvd]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · exact Finset.lcm_dvd fun i _ ↦ orbitLen_dvd_permOrder σ i

/-- Exact cycle-parity diagonal formula for `skewPermCovMatrix (σ.permMatrix ℝ)` when `σ` has
even order: the `i`th diagonal entry equals `(orbitLen σ i)⁻¹` on even-length cycles and `0` on
odd-length cycles. -/
theorem skewPermCovMatrix_permMatrix_diag (σ : Equiv.Perm ι)
    (hEven : Even (permOrder (σ.permMatrix ℝ))) (i : ι) :
    skewPermCovMatrix (σ.permMatrix ℝ) i i =
      if Even (orbitLen σ i) then (orbitLen σ i : ℝ)⁻¹ else 0 := by
  obtain ⟨q, hq1, hKq, hdiag_sum⟩ := sum_Icc_permOrder_pow_diag σ i (fun k ↦ (-1 : ℝ) ^ k)
  rw [skewPermCovMatrix_apply, hdiag_sum]
  by_cases hLeven : Even (orbitLen σ i)
  · simp only [hLeven, ↓reduceIte]
    have hsum : ∑ m ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (orbitLen σ i * m) = (q : ℝ) := by
      rw [Finset.sum_congr rfl fun m _ ↦ (hLeven.mul_right m).neg_one_pow]; simp
    rw [hKq, hsum, Nat.cast_mul]
    have hLne : (orbitLen σ i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_orbitLen σ i))
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq1)
    field_simp [hLne, hqne]
  · simp only [hLeven, ↓reduceIte]
    have hLodd : Odd (orbitLen σ i) := Nat.not_even_iff_odd.mp hLeven
    have hEvenLq : Even (orbitLen σ i * q) := hKq ▸ hEven
    have hq_even : Even q := by
      by_contra hq_not_even
      exact (Nat.not_odd_iff_even.mpr hEvenLq) (hLodd.mul (Nat.not_even_iff_odd.mp hq_not_even))
    obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hq_even
    have hsum : ∑ m ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ (orbitLen σ i * m) =
        ∑ m ∈ Finset.Icc 1 (2 * r), (-1 : ℝ) ^ m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [pow_mul, hLodd.neg_one_pow]
    rw [hsum, sum_Icc_neg_one_pow_two_mul, mul_zero]

/-- Every diagonal entry of `skewPermCovMatrix P` is nonnegative for any permutation matrix `P`
of even order. -/
theorem skewPermCovMatrix_diag_nonneg {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) (i : ι) :
    0 ≤ skewPermCovMatrix P i i := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  rw [skewPermCovMatrix_permMatrix_diag σ hEven i]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Every permutation matrix `P` of even order has at least one strictly positive diagonal entry
in `skewPermCovMatrix P`. -/
theorem exists_skewPermCovMatrix_diag_pos {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) :
    ∃ i : ι, 0 < skewPermCovMatrix P i i := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  obtain ⟨i, hσi, hsupp_even⟩ := exists_cycleOf_even_support_of_even_permOrder hEven
  have horb_eq : orbitLen σ i = (σ.cycleOf i).support.card := by
    rw [orbitLen_eq_orderOf_cycleOf, (Equiv.Perm.isCycle_cycleOf σ hσi).orderOf]
  have horb_even : Even (orbitLen σ i) := horb_eq ▸ hsupp_even
  refine ⟨i, ?_⟩
  rw [skewPermCovMatrix_permMatrix_diag σ hEven i]
  simp only [horb_even, ↓reduceIte]
  exact inv_pos.mpr
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_orbitLen σ i)))

/-- `skewPermCovMatrix P` is symmetric for any permutation matrix `P` of even order. -/
theorem isSymm_skewPermCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) :
    (skewPermCovMatrix P).IsSymm := by
  rw [Matrix.IsSymm, skewPermCovMatrix_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  rw [← sum_Icc_compl (permOrder P) (fun k ↦ (-1 : ℝ) ^ k • P ^ k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Matrix.transpose_smul, ← pow_permOrder_sub_eq_transpose_pow hP hk.2]
  split_ifs with hkK
  · rw [hkK, Nat.sub_self, pow_zero, pow_permOrder_eq_one]
  · have hprod : (-1 : ℝ) ^ (permOrder P - k) * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hk.2]; exact hEven.neg_one_pow
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul]; exact (even_two_mul k).neg_one_pow
    rw [mul_right_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) (hsq.trans hprod.symm)]

private lemma mul_sum_alternating_pow_permOrder {P : Matrix ι ι ℝ} (hK1 : 1 ≤ permOrder P)
    (hEven : Even (permOrder P)) :
    P * ∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k • P ^ k =
      -∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k • P ^ k := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← sum_Icc_rot hK1 (fun k ↦ -((-1 : ℝ) ^ k • P ^ k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, ← pow_succ']
  split_ifs with hkK
  · rw [hkK, ← pow_eq_pow_permOrder_add P 1, pow_one, hEven.neg_one_pow]; simp
  · rw [pow_succ (-1 : ℝ) k, mul_comm ((-1 : ℝ) ^ k) (-1), mul_smul, neg_one_smul, neg_neg]

/-- Skew shift property `P * skewPermCovMatrix P = -skewPermCovMatrix P` for even-order `P`. -/
theorem mul_skewPermCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) :
    P * skewPermCovMatrix P = -skewPermCovMatrix P := by
  rw [skewPermCovMatrix_def, Matrix.mul_smul,
    mul_sum_alternating_pow_permOrder (one_le_permOrder hP) hEven, smul_neg]

/-- Unscaled alternating power-sum square identity for even-order `P`. -/
theorem sum_alternating_pow_permOrder_sq {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) :
    (∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k • P ^ k) ^ 2 =
      permOrder P • ∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k • P ^ k := by
  have hK1 : 1 ≤ permOrder P := one_le_permOrder hP
  set T := ∑ k ∈ Finset.Icc 1 (permOrder P), (-1 : ℝ) ^ k • P ^ k
  have hpow : ∀ j : ℕ, P ^ j * T = (-1 : ℝ) ^ j • T := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Matrix.mul_assoc, mul_sum_alternating_pow_permOrder hK1 hEven,
        Matrix.mul_neg, ih, pow_succ (-1 : ℝ) j, mul_comm ((-1 : ℝ) ^ j) (-1), mul_smul,
        neg_one_smul]
  rw [sq, Finset.sum_mul]
  calc
    ∑ j ∈ Finset.Icc 1 (permOrder P), ((-1 : ℝ) ^ j • P ^ j) * T =
        ∑ _j ∈ Finset.Icc 1 (permOrder P), T := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, hpow j, smul_smul, ← pow_add, ← two_mul,
        (even_two_mul j).neg_one_pow, one_smul]
    _ = permOrder P • T := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- `skewPermCovMatrix P` is idempotent when `P` is a permutation matrix of even order. -/
theorem skewPermCovMatrix_sq {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) :
    skewPermCovMatrix P ^ 2 = skewPermCovMatrix P := by
  have hKne : (permOrder P : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_permOrder hP))
  rw [skewPermCovMatrix_def, smul_pow, sum_alternating_pow_permOrder_sq hP hEven,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; field_simp [hKne]

private lemma skewPermCovMatrix_mul_self {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) :
    skewPermCovMatrix P * skewPermCovMatrix P = skewPermCovMatrix P := by
  rw [← sq]; exact skewPermCovMatrix_sq hP hEven

/-- `skewPermCovMatrix P` is positive semidefinite for any permutation matrix `P` of even
order. -/
theorem posSemidef_skewPermCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) : (skewPermCovMatrix P).PosSemidef :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_skewPermCovMatrix hP hEven)
    (skewPermCovMatrix_mul_self hP hEven)).1

/-- `skewPermCovMatrix P` equals its own canonical positive semidefinite square root `psdSqrt`
when `P` is a permutation matrix of even order. -/
@[simp]
theorem psdSqrt_skewPermCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) : psdSqrt (skewPermCovMatrix P) = skewPermCovMatrix P :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_skewPermCovMatrix hP hEven)
    (skewPermCovMatrix_mul_self hP hEven)).2.1

/-- `skewPermCovMatrix P` is its own Moore–Penrose pseudoinverse for even-order `P`. -/
theorem isMoorePenroseInverse_skewPermCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) :
    Matrix.IsMoorePenroseInverse (skewPermCovMatrix P) (skewPermCovMatrix P) :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_skewPermCovMatrix hP hEven)
    (skewPermCovMatrix_mul_self hP hEven)).2.2.1

/-- The Moore–Penrose pseudoinverse `(skewPermCovMatrix P).pinv` equals `skewPermCovMatrix P`
when `P` is a permutation matrix of even order. -/
@[simp]
theorem pinv_skewPermCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) : (skewPermCovMatrix P).pinv = skewPermCovMatrix P :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_skewPermCovMatrix hP hEven)
    (skewPermCovMatrix_mul_self hP hEven)).2.2.2.1

/-- The positive-semidefinite covariance pseudoinverse
`(skewPermCovMatrix P).covariancePseudoInverse` equals `skewPermCovMatrix P` for even-order
`P`. -/
@[simp]
theorem covariancePseudoInverse_skewPermCovMatrix {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) (hEven : Even (permOrder P)) :
    (skewPermCovMatrix P).covariancePseudoInverse = skewPermCovMatrix P :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_skewPermCovMatrix hP hEven)
    (skewPermCovMatrix_mul_self hP hEven)).2.2.2.2

/-- The column space (range) of `skewPermCovMatrix P` equals the subspace of
skew-$\boldsymbol{P}$-invariant vectors when `P` has even order. -/
theorem range_skewPermCovMatrix_eq_skewPermInvariant {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) (hEven : Even (permOrder P)) :
    (LinearMap.range (skewPermCovMatrix P).mulVecLin : Set (ι → ℝ)) =
      {w | IsSkewPermInvariant P w} := by
  ext w
  simp only [SetLike.mem_coe, LinearMap.mem_range, Matrix.mulVecLin_apply, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ isSkewPermInvariant_iff.mpr (by
      rw [Matrix.mulVec_mulVec, mul_skewPermCovMatrix hP hEven, Matrix.neg_mulVec]),
    fun hw ↦ ⟨w, ?_⟩⟩
  have hKne : (permOrder P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_permOrder hP))
  have hterm : ∀ k : ℕ, ((-1 : ℝ) ^ k • P ^ k) *ᵥ w = w := fun k ↦ by
    rw [Matrix.smul_mulVec, pow_mulVec_of_isSkewPermInvariant hw k, smul_smul, ← pow_add,
      ← two_mul, (even_two_mul k).neg_one_pow, one_smul]
  rw [skewPermCovMatrix_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hKne, one_smul]

private lemma mem_ker_neg_one_sub_iff (P : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ∈ LinearMap.ker (-1 - P).mulVecLin ↔ IsSkewPermInvariant P u := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    neg_one_sub_mulVec_eq_zero_iff_isSkewPermInvariant]

/-- Samples drawn from `multivariateGaussian w₀ (skewPermCovMatrix P)` are almost surely
skew-$\boldsymbol{P}$-invariant whenever `P` has even order and `w₀.ofLp` is
skew-$\boldsymbol{P}$-invariant. -/
theorem ae_isSkewPermInvariant_multivariateGaussian {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) (hEven : Even (permOrder P))
    {w₀ : EuclideanSpace ℝ ι} (hw₀ : IsSkewPermInvariant P w₀.ofLp) :
    ∀ᵐ w ∂multivariateGaussian w₀ (skewPermCovMatrix P), IsSkewPermInvariant P w.ofLp := by
  simp_rw [← mem_ker_neg_one_sub_iff]
  exact (ae_and_support_multivariateGaussian_of_subspace
    (posSemidef_skewPermCovMatrix hP hEven)
    ((range_skewPermCovMatrix_eq_skewPermInvariant hP hEven).trans
      (Set.ext (mem_ker_neg_one_sub_iff P)).symm)).1 w₀ ((mem_ker_neg_one_sub_iff P _).mpr hw₀)

/-- Support, mean, and covariance characterization of
`multivariateGaussian w₀ (skewPermCovMatrix P)` for a permutation matrix `P` of even order. -/
theorem skewPermInvariant_gaussian_support_iff {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (hEven : Even (permOrder P)) (w₀ : EuclideanSpace ℝ ι) :
    ((multivariateGaussian w₀ (skewPermCovMatrix P)).support =
        {w | IsSkewPermInvariant P w.ofLp} ↔ IsSkewPermInvariant P w₀.ofLp) ∧
      ∫ w, w ∂multivariateGaussian w₀ (skewPermCovMatrix P) = w₀ ∧
      TauCeti.covMatrix (multivariateGaussian w₀ (skewPermCovMatrix P)) =
        skewPermCovMatrix P := by
  have hiff := (ae_and_support_multivariateGaussian_of_subspace
    (posSemidef_skewPermCovMatrix hP hEven)
    ((range_skewPermCovMatrix_eq_skewPermInvariant hP hEven).trans
      (Set.ext (mem_ker_neg_one_sub_iff P)).symm)).2 w₀
  simp_rw [mem_ker_neg_one_sub_iff] at hiff
  exact ⟨hiff, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian w₀
      (posSemidef_skewPermCovMatrix hP hEven)⟩

end SkewPermCov

/-- Non-degenerate intended-domain specialization of `skewPermInvariant_gaussian_support_iff` to
$J \times J$ skew-symmetric matrices (`2 ≤ J`, using the transpose permutation matrix
`cyclicShiftMatrix 2 J` of even order `2`). -/
theorem skewSymmetric_gaussian_support_iff {J : ℕ} (hJ : 2 ≤ J)
    (w₀ : EuclideanSpace ℝ (Fin (∏ _ : Fin 2, J))) :
    Even (permOrder (cyclicShiftMatrix 2 J)) ∧
      (((multivariateGaussian w₀ (skewPermCovMatrix (cyclicShiftMatrix 2 J))).support =
          {w | IsSkewPermInvariant (cyclicShiftMatrix 2 J) w.ofLp} ↔
          IsSkewPermInvariant (cyclicShiftMatrix 2 J) w₀.ofLp) ∧
        ∫ w, w ∂multivariateGaussian w₀ (skewPermCovMatrix (cyclicShiftMatrix 2 J)) = w₀ ∧
        TauCeti.covMatrix
          (multivariateGaussian w₀ (skewPermCovMatrix (cyclicShiftMatrix 2 J))) =
          skewPermCovMatrix (cyclicShiftMatrix 2 J)) := by
  have hsq : cyclicShiftPerm 2 J ^ 2 = 1 := by
    apply Equiv.ext; intro p
    obtain ⟨j, rfl⟩ := (multiIndexEquiv (fun _ : Fin 2 ↦ J)).surjective p
    rw [sq, Equiv.Perm.mul_apply, cyclicShiftPerm_multiIndexEquiv,
      cyclicShiftPerm_multiIndexEquiv, Equiv.Perm.one_apply]
    exact congr_arg (multiIndexEquiv (fun _ : Fin 2 ↦ J)) (funext fun d ↦ by fin_cases d <;> rfl)
  have hne : cyclicShiftPerm 2 J ≠ 1 := by
    intro h1
    let j₀ : Fin 2 → Fin J := ![⟨0, by omega⟩, ⟨1, by omega⟩]
    have hj := congr_arg (fun σ : Equiv.Perm _ ↦ (multiIndexEquiv (fun _ : Fin 2 ↦ J)).symm
      (σ (multiIndexEquiv (fun _ : Fin 2 ↦ J) j₀)) 0) h1
    rw [cyclicShiftPerm_multiIndexEquiv] at hj
    simp only [Equiv.symm_apply_apply, Equiv.Perm.one_apply, Function.comp_apply] at hj
    have hr0 : finRotate 2 0 = 1 := rfl
    rw [hr0] at hj
    have hv := congr_arg Fin.val hj
    simp [j₀] at hv
  have hEven : Even (permOrder (cyclicShiftMatrix 2 J)) := by
    rw [cyclicShiftMatrix_def, permOrder_permMatrix, orderOf_eq_prime hsq hne]
    exact even_two
  exact ⟨hEven, skewPermInvariant_gaussian_support_iff (isPermutationMatrix_cyclicShiftMatrix 2 J)
    hEven w₀⟩

end Papers.arxiv_2406_17597
