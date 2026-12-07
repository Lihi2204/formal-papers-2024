module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.VarianceConvergence
public import Papers.arxiv_2410_15187.DiscretizationShift

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-!
# Proposition 2: Quantitative `T⁻¹ V + O(T⁻²)` Variance and MSE Rates (`arXiv:2410.15187v2`)

Proves the quantitative `O(T⁻²)` remainder expansion of Proposition 2 (`bj-template.tex:1355-1377`,
Section 7.2) for all orders `k ≥ 1` under `HasDiscretizationRate g` (`\eqref{eq:g-cond}`),
`IsBoundedOnTorus g`, and `IsAEContinuousOnTorus g`:
* `exists_norm_asympCovRiemannSum_sub_le`: `O(T⁻¹)` constrained torus Riemann-sum rate for every
  `k₁, k₂ ≥ 1`;
* `prop2_complex_variance_O_inv_sq`: `|E[‖M̂_g - E[M̂_g]‖²] - V / T| ≤ C / T²`;
* `prop2_variance_O_inv_sq`: `|Var[Re M̂_g] - V / T| ≤ C / T²`;
* `prop2_mse_O_inv_sq`: `O(T⁻²)` MSE remainder rates for both `Re M̂_g` and complex `M̂_g`,
  under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology


private noncomputable abbrev fGrid (T k : ℕ) : Finset (Fin k → ℝ) :=
  Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T

section ConstrainedRiemannRate

private lemma torusMod2Pi_sub_self_mem_two_pi_int (x : ℝ) :
    ∃ q : ℤ, torusMod2Pi x - x = 2 * Real.pi * (q : ℝ) := by
  obtain ⟨m, hm⟩ := exists_int_sub_torusMod2Pi x
  exact ⟨-m, by push_cast; linarith⟩

private lemma polyspectralDensity_add_two_pi_int {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (θ : Fin k → ℝ) (q : Fin k → ℤ) :
    polyspectralDensity X P (fun j ↦ θ j + 2 * Real.pi * (q j : ℝ)) =
      polyspectralDensity X P θ := by
  simp only [polyspectralDensity_def]
  congr 1; ext h; congr 1
  rw [← mul_one (Complex.exp _),
    ← Complex.exp_int_mul_two_pi_mul_I (∑ j : Fin k, h j * q j), ← Complex.exp_add]
  congr 1
  push_cast
  rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

private lemma polyspectralDensity_torusMod2Pi {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (θ : Fin k → ℝ) :
    polyspectralDensity X P (fun j ↦ torusMod2Pi (θ j)) = polyspectralDensity X P θ := by
  choose q hq using fun j : Fin k ↦ torusMod2Pi_sub_self_mem_two_pi_int (θ j)
  have hEq : (fun j ↦ torusMod2Pi (θ j)) = fun j ↦ θ j + 2 * Real.pi * (q j : ℝ) :=
    funext fun j ↦ by linarith [hq j]
  rw [hEq, polyspectralDensity_add_two_pi_int]

private noncomputable def rawConstrainedTheta {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) (z : Fin (k₁ + 1 - m + k₂) → ℝ) : Fin k₁ → ℝ := by
  classical
  exact fun j ↦
    if hj : j ∈ freeCols hA then z (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩))
    else pivotLinearArg hm hA B (colOwner hA j.castSucc) z

private noncomputable def rawConstrainedOmega {m k₁ k₂ : ℕ}
    (z : Fin (k₁ + 1 - m + k₂) → ℝ) : Fin k₂ → ℝ :=
  fun s ↦ z (Fin.natAdd (k₁ + 1 - m) s)

private lemma blockPolyspectrumProd_constrained_eq_raw {m k₁ k₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hm : 1 ≤ m) (X : ℤ → Ω → ℝ) (P : Measure Ω)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (z : Fin (k₁ + 1 - m + k₂) → ℝ) :
    blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z) =
      blockPolyspectrumProd X P A B (rawConstrainedTheta hm hA B z)
        (rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z) := by
  classical
  rw [blockPolyspectrumProd_def, blockPolyspectrumProd_def]
  refine prod_congr rfl fun j _ ↦ ?_
  have hdiff_θ (c : Fin k₁) : ∃ q : ℤ,
      constrainedTheta hm hA B z c - rawConstrainedTheta hm hA B z c = 2 * Real.pi * (q : ℝ) := by
    simp only [constrainedTheta_def, rawConstrainedTheta]
    split_ifs <;> exact torusMod2Pi_sub_self_mem_two_pi_int _
  have hdiff_ω (s : Fin k₂) : ∃ q : ℤ,
      constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z s -
        rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z s = 2 * Real.pi * (q : ℝ) :=
    torusMod2Pi_sub_self_mem_two_pi_int _
  have hdiff_aug1 (c : Fin (k₁ + 1)) : ∃ q : ℤ,
      zeroSumAugment (constrainedTheta hm hA B z) c -
        zeroSumAugment (rawConstrainedTheta hm hA B z) c = 2 * Real.pi * (q : ℝ) := by
    cases c using Fin.lastCases with
    | cast c' => simpa only [zeroSumAugment_castSucc] using hdiff_θ c'
    | last =>
      choose q hq using hdiff_θ
      refine ⟨-∑ c' : Fin k₁, q c', ?_⟩
      simp only [zeroSumAugment_last, neg_sub_neg, ← sum_sub_distrib, Int.cast_neg, Int.cast_sum,
        mul_neg, mul_sum]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun c' _ ↦ by linarith [hq c']
  have hdiff_aug2 (d : Fin (k₂ + 1)) : ∃ q : ℤ,
      zeroSumAugment (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z) d -
        zeroSumAugment (rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z) d =
          2 * Real.pi * (q : ℝ) := by
    cases d using Fin.lastCases with
    | cast d' => simpa only [zeroSumAugment_castSucc] using hdiff_ω d'
    | last =>
      choose q hq using hdiff_ω
      refine ⟨-∑ d' : Fin k₂, q d', ?_⟩
      simp only [zeroSumAugment_last, neg_sub_neg, ← sum_sub_distrib, Int.cast_neg, Int.cast_sum,
        mul_neg, mul_sum]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun d' _ ↦ by linarith [hq d']
  have hdiff_blk (i : Fin ((pairRowBlock A B j).card - 1)) : ∃ q : ℤ,
      blockFreqVec A B j (constrainedTheta hm hA B z) (constrainedOmega z) i =
        blockFreqVec A B j (rawConstrainedTheta hm hA B z) (rawConstrainedOmega z) i +
          2 * Real.pi * (q : ℝ) := by
    simp only [blockFreqVec_def]
    rcases ((pairRowBlock A B j).equivFin.symm
        ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 with c | d
    · obtain ⟨q, hq⟩ := hdiff_aug1 c; exact ⟨q, by simp; linarith⟩
    · obtain ⟨q, hq⟩ := hdiff_aug2 d; exact ⟨-q, by simp; linarith⟩
  choose q hq using hdiff_blk
  rw [show blockFreqVec A B j (constrainedTheta hm hA B z) (constrainedOmega z) =
      fun i ↦ blockFreqVec A B j (rawConstrainedTheta hm hA B z) (rawConstrainedOmega z) i +
        2 * Real.pi * (q i : ℝ) from funext hq,
    polyspectralDensity_add_two_pi_int]

private lemma abs_pivotLinearArg_sub_le {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (i : Fin m) (z₁ z₂ : Fin (k₁ + 1 - m + k₂) → ℝ) :
    |pivotLinearArg hm hA B i z₁ - pivotLinearArg hm hA B i z₂| ≤
      2 * ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx| := by
  have hA_le (c : Fin (k₁ + 1)) : |(A i c : ℝ)| ≤ 1 := by
    rcases hA.1 i c with h | h <;> simp [h]
  have hB_le (d : Fin (k₂ + 1)) : |(B i d : ℝ)| ≤ 1 := by
    rcases hB.1 i d with h | h <;> simp [h]
  have h1 : pivotLinearArg hm hA B i z₁ - pivotLinearArg hm hA B i z₂ =
      (∑ d : Fin (k₂ + 1), (B i d : ℝ) *
        (zeroSumAugment (rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z₁) d -
          zeroSumAugment (rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z₂) d)) -
      ∑ r : Fin (k₁ + 1 - m), (A i ((freeColIso hm hA r).1).castSucc : ℝ) *
        (z₁ (Fin.castAdd k₂ r) - z₂ (Fin.castAdd k₂ r)) := by
    rw [pivotLinearArg_def, pivotLinearArg_def, sub_sub_sub_comm, ← sum_sub_distrib,
      ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun d _ ↦ (mul_sub _ _ _).symm
    · exact sum_congr rfl fun r _ ↦ by ring
  rw [h1]
  have hBsum : |∑ d : Fin (k₂ + 1), (B i d : ℝ) *
      (zeroSumAugment (rawConstrainedOmega z₁) d - zeroSumAugment (rawConstrainedOmega z₂) d)| ≤
      2 * ∑ s : Fin k₂, |z₁ (Fin.natAdd (k₁ + 1 - m) s) - z₂ (Fin.natAdd (k₁ + 1 - m) s)| := by
    rw [Fin.sum_univ_castSucc]
    refine (abs_add_le _ _).trans ?_
    have hcast : |∑ s : Fin k₂, (B i s.castSucc : ℝ) *
        (zeroSumAugment (rawConstrainedOmega z₁) s.castSucc -
          zeroSumAugment (rawConstrainedOmega z₂) s.castSucc)| ≤
        ∑ s : Fin k₂, |z₁ (Fin.natAdd (k₁ + 1 - m) s) - z₂ (Fin.natAdd (k₁ + 1 - m) s)| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
      simp only [zeroSumAugment_castSucc, rawConstrainedOmega, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hB_le s.castSucc) (abs_nonneg _)).trans_eq (one_mul _)
    have hlast : |(B i (Fin.last k₂) : ℝ) *
        (zeroSumAugment (rawConstrainedOmega z₁) (Fin.last k₂) -
          zeroSumAugment (rawConstrainedOmega z₂) (Fin.last k₂))| ≤
        ∑ s : Fin k₂, |z₁ (Fin.natAdd (k₁ + 1 - m) s) - z₂ (Fin.natAdd (k₁ + 1 - m) s)| := by
      rw [abs_mul, zeroSumAugment_last, zeroSumAugment_last, neg_sub_neg, ← sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_right (hB_le (Fin.last k₂)) (abs_nonneg _)).trans ?_
      rw [one_mul]; refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      exact sum_congr rfl fun s _ ↦ abs_sub_comm _ _
    linarith
  have hAsum : |∑ r : Fin (k₁ + 1 - m), (A i ((freeColIso hm hA r).1).castSucc : ℝ) *
      (z₁ (Fin.castAdd k₂ r) - z₂ (Fin.castAdd k₂ r))| ≤
      ∑ r : Fin (k₁ + 1 - m), |z₁ (Fin.castAdd k₂ r) - z₂ (Fin.castAdd k₂ r)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hA_le _) (abs_nonneg _)).trans_eq (one_mul _)
  refine (abs_sub _ _).trans ?_
  rw [Fin.sum_univ_add (f := fun idx : Fin (k₁ + 1 - m + k₂) ↦ |z₁ idx - z₂ idx|), mul_add]
  have hnn : 0 ≤ ∑ r : Fin (k₁ + 1 - m), |z₁ (Fin.castAdd k₂ r) - z₂ (Fin.castAdd k₂ r)| :=
    sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

private lemma exists_lipschitz_blockPolyspectrumProd_constrained {m k₁ k₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hm : 1 ≤ m) (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z₁ z₂ : Fin (k₁ + 1 - m + k₂) → ℝ,
      ‖blockPolyspectrumProd X P A B (constrainedTheta hm hA B z₁) (constrainedOmega z₁) -
        blockPolyspectrumProd X P A B (constrainedTheta hm hA B z₂) (constrainedOmega z₂)‖ ≤
      L * ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx| := by
  classical
  have hcard_blk (j : Fin m) : 2 ≤ (pairRowBlock A B j).card ∧
      (pairRowBlock A B j).card ≤ k₁ + k₂ + 2 := by
    obtain ⟨c, hc⟩ := hA.2.1 j; obtain ⟨d, hd⟩ := hB.2.1 j
    refine ⟨(card_pair Sum.inl_ne_inr).symm.trans_le (card_le_card
      (insert_subset_iff.mpr ⟨inl_mem_pairRowBlock.mpr hc,
        singleton_subset_iff.mpr (inr_mem_pairRowBlock.mpr hd)⟩)),
      (card_le_univ _).trans_eq (by simp; ring)⟩
  let M : ℝ := max 1 (∑ j : Fin m, cumulantZeroNorm ((pairRowBlock A B j).card - 1) X P)
  have hM1 : 1 ≤ M := le_max_left _ _
  let L₁ : ℝ := ∑ j : Fin m, cumulantFirstMomentNorm ((pairRowBlock A B j).card - 1) X P
  have hL₁_nn : 0 ≤ L₁ := sum_nonneg fun j _ ↦ cumulantFirstMomentNorm_nonneg _ X P
  let L_coord : ℝ := (2 * (k₁ + 1) + (k₂ + 1) : ℕ) * (k₁ + k₂ + 2 : ℕ)
  refine ⟨(m : ℝ) * (L₁ * L_coord) * M ^ (m - 1), by positivity, fun z₁ z₂ ↦ ?_⟩
  rw [blockPolyspectrumProd_constrained_eq_raw hm X P hA z₁,
    blockPolyspectrumProd_constrained_eq_raw hm X P hA z₂,
    blockPolyspectrumProd_def, blockPolyspectrumProd_def]
  have hraw_θ (c : Fin k₁) :
      |rawConstrainedTheta hm hA B z₁ c - rawConstrainedTheta hm hA B z₂ c| ≤
        2 * ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx| := by
    dsimp only [rawConstrainedTheta]; split_ifs with hc
    · have h1 := single_le_sum (f := fun idx ↦ |z₁ idx - z₂ idx|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨c, hc⟩)))
      linarith [abs_nonneg (z₁ (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨c, hc⟩)) -
        z₂ (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨c, hc⟩)))]
    · exact abs_pivotLinearArg_sub_le hm hA hB _ z₁ z₂
  have hraw_ω (s : Fin k₂) :
      |rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z₁ s -
        rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z₂ s| ≤
        ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx| :=
    single_le_sum (f := fun idx ↦ |z₁ idx - z₂ idx|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (Fin.natAdd (k₁ + 1 - m) s))
  have hraw_aug1 (c : Fin (k₁ + 1)) :
      |zeroSumAugment (rawConstrainedTheta hm hA B z₁) c -
        zeroSumAugment (rawConstrainedTheta hm hA B z₂) c| ≤
        (2 * (k₁ + 1) : ℕ) * ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx| := by
    cases c using Fin.lastCases with
    | cast c' =>
      simp only [zeroSumAugment_castSucc]
      refine (hraw_θ c').trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ abs_nonneg _))
      exact_mod_cast (show 2 ≤ 2 * (k₁ + 1) by omega)
    | last =>
      rw [zeroSumAugment_last, zeroSumAugment_last, neg_sub_neg, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ : Fin k₁ ↦
          2 * ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx|)
        fun c' _ ↦ by rw [abs_sub_comm]; exact hraw_θ c').trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k₁ * 2 ≤ 2 * (k₁ + 1) by omega))
        (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hraw_aug2 (d : Fin (k₂ + 1)) :
      |zeroSumAugment (rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z₁) d -
        zeroSumAugment (rawConstrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z₂) d| ≤
        (k₂ + 1 : ℕ) * ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx| := by
    cases d using Fin.lastCases with
    | cast d' =>
      simp only [zeroSumAugment_castSucc]
      refine (hraw_ω d').trans ?_
      simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ k₂ + 1 by omega) :
        (1 : ℝ) ≤ ((k₂ + 1 : ℕ) : ℝ)) (sum_nonneg fun _ _ ↦ abs_nonneg _)
    | last =>
      rw [zeroSumAugment_last, zeroSumAugment_last, neg_sub_neg, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ : Fin k₂ ↦
          ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx|)
        fun d' _ ↦ by rw [abs_sub_comm]; exact hraw_ω d').trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k₂ ≤ k₂ + 1 by omega))
        (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hS_nn : 0 ≤ ∑ idx : Fin (k₁ + 1 - m + k₂), |z₁ idx - z₂ idx| :=
    sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (norm_prod_sub_prod_le (Finset.univ : Finset (Fin m)) (M := M)
    (δ := L₁ * L_coord * ∑ idx, |z₁ idx - z₂ idx|) (by positivity)
    (fun j _ ↦ ?_) (fun j _ ↦ ?_) (fun j _ ↦ ?_)).trans_eq ?_
  · have hc := hcard_blk j
    exact (norm_polyspectralDensity_le (summable_abs_autocumulant_of_hasCumulantFirstMoment
      (hh _ (by omega) (by omega))) _).trans
      ((single_le_sum (f := fun j' : Fin m ↦ cumulantZeroNorm ((pairRowBlock A B j').card - 1) X P)
        (fun j' _ ↦ cumulantZeroNorm_nonneg _ X P) (Finset.mem_univ j)).trans (le_max_right _ _))
  · have hc := hcard_blk j
    exact (norm_polyspectralDensity_le (summable_abs_autocumulant_of_hasCumulantFirstMoment
      (hh _ (by omega) (by omega))) _).trans
      ((single_le_sum (f := fun j' : Fin m ↦ cumulantZeroNorm ((pairRowBlock A B j').card - 1) X P)
        (fun j' _ ↦ cumulantZeroNorm_nonneg _ X P) (Finset.mem_univ j)).trans (le_max_right _ _))
  · have hc := hcard_blk j
    have hh_j := hh ((pairRowBlock A B j).card - 1) (by omega) (by omega)
    refine (norm_polyspectralDensity_sub_le_firstMomentNorm hh_j _ _).trans ?_
    have hsum_blk : ∑ i : Fin ((pairRowBlock A B j).card - 1),
        |blockFreqVec A B j (rawConstrainedTheta hm hA B z₁) (rawConstrainedOmega z₁) i -
         blockFreqVec A B j (rawConstrainedTheta hm hA B z₂) (rawConstrainedOmega z₂) i| ≤
        L_coord * ∑ idx, |z₁ idx - z₂ idx| := by
      refine (sum_le_sum (g := fun _ ↦
        ((2 * (k₁ + 1) + (k₂ + 1) : ℕ) : ℝ) * ∑ idx, |z₁ idx - z₂ idx|) fun i _ ↦ ?_).trans ?_
      · simp only [blockFreqVec_def]
        rcases ((pairRowBlock A B j).equivFin.symm
            ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 with c | d
        · simp only [Sum.elim_inl]
          exact (hraw_aug1 c).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show 2 * (k₁ + 1) ≤ 2 * (k₁ + 1) + (k₂ + 1) by omega)) hS_nn)
        · simp only [Sum.elim_inr, Pi.neg_apply, neg_sub_neg]
          rw [abs_sub_comm]
          exact (hraw_aug2 d).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show k₂ + 1 ≤ 2 * (k₁ + 1) + (k₂ + 1) by omega)) hS_nn)
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hS_nn
        dsimp only [L_coord]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show (pairRowBlock A B j).card - 1 ≤
          k₁ + k₂ + 2 by omega)) (Nat.cast_nonneg _)
    have hLj : cumulantFirstMomentNorm ((pairRowBlock A B j).card - 1) X P ≤ L₁ :=
      single_le_sum (f := fun j' : Fin m ↦
        cumulantFirstMomentNorm ((pairRowBlock A B j').card - 1) X P)
        (fun j' _ ↦ cumulantFirstMomentNorm_nonneg _ X P) (Finset.mem_univ j)
    refine (mul_le_mul hLj hsum_blk (sum_nonneg fun _ _ ↦ abs_nonneg _) hL₁_nn).trans_eq ?_
    ring
  · simp only [card_univ, Fintype.card_fin]; ring

private lemma sum_constrainedTheta_le {m k₁ k₂ T : ℕ} (hT : 1 ≤ T) (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (φ : (Fin k₁ → ℝ) → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ∑ z ∈ fGrid T (k₁ + 1 - m + k₂), φ (constrainedTheta hm hA B z) ≤
      (T : ℝ) ^ (k₂ + 1 - m) * ∑ θ ∈ fGrid T k₁, φ θ := by
  classical
  rw [← sum_constrainedGrid_eq_sum_angularFourierGrid hT hm hA hB (fun θ _ ↦ φ θ)]
  have hfib : (∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2),
        φ p.1) =
      ∑ θ ∈ fGrid T k₁,
        (((fGrid T k₂).filter fun ω ↦ IsModRowCongruent A B θ ω).card : ℝ) * φ θ := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun θ _ ↦ ?_
    dsimp only; rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hfib, mul_sum]
  refine sum_le_sum fun θ hθ ↦ mul_le_mul_of_nonneg_right ?_ (hφ θ)
  -- For fixed `θ ∈ fGrid T k₁`, at most `T^(k₂ + 1 - m)` values of `ω ∈ fGrid T k₂` are congruent.
  let proj (ω : Fin k₂ → ℝ) (r : Fin (k₂ + 1 - m)) : ℝ := ω ((freeColIso hm hB r).1)
  have hinj : Set.InjOn proj ↑((fGrid T k₂).filter fun ω ↦ IsModRowCongruent A B θ ω) := by
    intro ω₁ h₁ ω₂ h₂ hproj
    obtain ⟨hω₁G, hcong₁⟩ := mem_filter.mp h₁
    obtain ⟨hω₂G, hcong₂⟩ := mem_filter.mp h₂
    have hswap (ω : Fin k₂ → ℝ) (hc : IsModRowCongruent A B θ ω) : IsModRowCongruent B A ω θ :=
      fun i ↦ let ⟨q, hq⟩ := hc i; ⟨-q, by push_cast; linarith⟩
    have hinv₁ := (constrainedParams_rightInv hm hB
      (fun j ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hω₁G j)).1)
      (fun s ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ s)).1)
      (hswap ω₁ hcong₁)).1
    have hinv₂ := (constrainedParams_rightInv hm hB
      (fun j ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hω₂G j)).1)
      (fun s ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ s)).1)
      (hswap ω₂ hcong₂)).1
    have hpeq : constrainedParams hm hB ω₁ θ = constrainedParams hm hB ω₂ θ := by
      ext idx; refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) idx
      · simpa [constrainedParams_def] using congrFun hproj r
      · simp [constrainedParams_def]
    exact hinv₁.symm.trans ((congrArg (constrainedTheta hm hB A) hpeq).trans hinv₂)
  have himg : ((fGrid T k₂).filter fun ω ↦ IsModRowCongruent A B θ ω).image proj ⊆
      fGrid T (k₂ + 1 - m) := fun y hy ↦ by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun r ↦ Fintype.mem_piFinset.mp (mem_filter.mp hω).1 _
  have hcard : ((fGrid T k₂).filter fun ω ↦ IsModRowCongruent A B θ ω).card ≤ T ^ (k₂ + 1 - m) := by
    refine (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card himg).trans_eq ?_)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_angularFourierGrid]
  exact_mod_cast hcard

/-- Quantitative `O(T⁻¹)` constrained torus Riemann-sum rate for every `(m, A, B)` layer under
`HasDiscretizationRate g₁` and `HasDiscretizationRate g₂`. -/
theorem exists_norm_asympCovLayer_riemannSum_sub_le {m k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hm : 1 ≤ m) (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁) (hr₁ : HasDiscretizationRate g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) (hr₂ : HasDiscretizationRate g₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      ‖((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
          (∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
              (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
              (fun p ↦ IsModRowCongruent A B p.1 p.2),
            blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)) -
        ∫ z in torusBox (k₁ + 1 - m + k₂),
          g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
            blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
          ∂(torusMeasure (k₁ + 1 - m + k₂))‖ ≤ C / (T : ℝ) := by
  classical
  let d := k₁ + 1 - m + k₂
  let μ := torusMeasure d
  let Q := torusIocBox d
  let F (z : Fin d → ℝ) : ℂ :=
    blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z)
  let G₁ (z : Fin d → ℝ) : ℂ := g₁ (constrainedTheta hm hA B z)
  let G₂ (z : Fin d → ℝ) : ℂ := conj (g₂ (constrainedOmega z))
  let H (z : Fin d → ℝ) : ℂ := F z * G₁ z * G₂ z
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hb₁.exists_nonneg
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := hb₂.exists_nonneg
  let Bf : ℝ := ∏ j : Fin m, cumulantZeroNorm ((pairRowBlock A B j).card - 1) X P
  have hBf_nn : 0 ≤ Bf := prod_nonneg fun j _ ↦ cumulantZeroNorm_nonneg _ X P
  have hF_bd (z : Fin d → ℝ) : ‖F z‖ ≤ Bf :=
    norm_blockPolyspectrumProd_le hh A B hA hB _ _
  have hG₁_bd (z : Fin d → ℝ) : ‖G₁ z‖ ≤ B₁ :=
    hB₁ _ fun j _ ↦ Ioc_subset_Icc_self (constrainedTheta_mem_Ioc hm hA B z j)
  have hG₂_bd (z : Fin d → ℝ) : ‖G₂ z‖ ≤ B₂ := by
    simpa [G₂] using hB₂ _ fun s _ ↦ Ioc_subset_Icc_self (constrainedOmega_mem_Ioc z s)
  have hH_bd (z : Fin d → ℝ) : ‖H z‖ ≤ Bf * B₁ * B₂ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (hF_bd z) (hG₁_bd z) (norm_nonneg _) hBf_nn)) (hG₂_bd z)
      (norm_nonneg _) (mul_nonneg hBf_nn hB₁_nn))
  obtain ⟨Lf, hLf_nn, hLf⟩ :=
    exists_lipschitz_blockPolyspectrumProd_constrained hm X P hh hA hB
  let M : ℕ := 2 * d + 2
  let aBox : Finset (Fin k₁ → ℤ) :=
    Fintype.piFinset fun _ : Fin k₁ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  choose Ca hCa_nn hCa using fun a : Fin k₁ → ℤ ↦ exists_gridShiftVec_sum_le hk₁ hb₁ hc₁ hr₁ a
  obtain ⟨Cg₁, hCg₁_nn, hCg₁⟩ := hr₁
  obtain ⟨Cg₂, hCg₂_nn, hCg₂⟩ := hr₂
  -- Integrability of `H`, `G₁`, `G₂` on `Q`.
  have hθ_map := map_constrainedTheta_restrict_Ioc hm hA hB
  have hω_map : Measure.map (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂))
      ((torusMeasure d).restrict Q) =
      ENNReal.ofReal ((2 * Real.pi) ^ (k₁ + 1 - m)) •
        ((torusMeasure k₂).restrict (torusIocBox k₂)) := by
    have hpi : (torusMeasure d).restrict Q =
        Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi) :=
      Measure.restrict_pi_pi _ _
    have hpi2 : (torusMeasure k₂).restrict (torusIocBox k₂) =
        Measure.pi fun _ : Fin k₂ ↦ (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi) :=
      Measure.restrict_pi_pi _ _
    rw [hpi, hpi2]
    let μIoc : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    have : IsFiniteMeasure μIoc :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have heq_ae : constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) =ᵐ[
        Measure.pi fun _ : Fin d ↦ μIoc]
        fun z s ↦ z (Fin.natAdd (k₁ + 1 - m) s) := by
      have hmem : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ↦ μIoc), z ∈ Q := by
        rw [← hpi]; exact ae_restrict_mem (measurableSet_torusIocBox d)
      filter_upwards [hmem] with z hz
      ext s; rw [constrainedOmega_def]
      exact torusMod2Pi_eq_self.mpr (hz (Fin.natAdd (k₁ + 1 - m) s) trivial)
    rw [Measure.map_congr heq_ae]
    let emb : Fin k₂ ↪ Fin d := ⟨Fin.natAdd (k₁ + 1 - m), Fin.natAdd_injective _ _⟩
    let pred (x : Fin d) : Prop := ∃ s, emb s = x
    let e₂ : Fin k₂ ≃ {x : Fin d // pred x} := ⟨fun s ↦ ⟨emb s, s, rfl⟩, fun x ↦ x.2.choose,
      fun s ↦ emb.injective (⟨s, rfl⟩ : ∃ q, emb q = emb s).choose_spec,
      fun x ↦ Subtype.ext x.2.choose_spec⟩
    have hmp := ((measurePreserving_piCongrLeft (fun _ ↦ μIoc) e₂.symm).prod
      (MeasurePreserving.id (Measure.pi fun _ : {x : Fin d // ¬ pred x} ↦ μIoc))).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ μIoc) pred)
    have hfp := congrArg (Measure.map Prod.fst) hmp.map_eq
    rw [Measure.map_map measurable_fst hmp.measurable, Measure.map_fst_prod, Measure.pi_univ,
      prod_const, card_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add,
      ← two_mul, ← ENNReal.ofReal_pow (by positivity), Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_congr e₂.symm, Fintype.card_fin,
      show d - k₂ = k₁ + 1 - m by dsimp [d]; omega] at hfp
    rwa [show Prod.fst ∘ ((Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm) id) ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) pred) =
        fun w : Fin d → ℝ ↦ fun s : Fin k₂ ↦ w (emb s) from funext fun w ↦ funext fun s ↦ by
      change Equiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm (fun x : {x : Fin d // pred x} ↦ w x.1) s = _
      simp [Equiv.piCongrLeft, e₂]] at hfp
  have hG₁_meas : AEStronglyMeasurable G₁ (μ.restrict Q) := by
    have h1 := aestronglyMeasurable_of_isAEContinuousOnTorus hc₁
    have h2 : AEStronglyMeasurable g₁ ((torusMeasure k₁).restrict (torusIocBox k₁)) := by
      rwa [Measure.restrict_congr_set (torusIocBox_ae_eq_torusBox k₁)]
    have h3 : AEStronglyMeasurable g₁ (Measure.map (constrainedTheta hm hA B) (μ.restrict Q)) := by
      rw [show Measure.map (constrainedTheta hm hA B) (μ.restrict Q) =
          ENNReal.ofReal ((2 * Real.pi) ^ (k₂ + 1 - m)) •
            ((torusMeasure k₁).restrict (torusIocBox k₁)) from hθ_map]
      exact h2.smul_measure _
    exact h3.comp_measurable (measurable_constrainedTheta hm hA B)
  have hG₂_meas : AEStronglyMeasurable G₂ (μ.restrict Q) := by
    have h1 := aestronglyMeasurable_of_isAEContinuousOnTorus hc₂.conj
    have h2 : AEStronglyMeasurable (fun ω ↦ conj (g₂ ω))
        ((torusMeasure k₂).restrict (torusIocBox k₂)) := by
      rwa [Measure.restrict_congr_set (torusIocBox_ae_eq_torusBox k₂)]
    have h3 : AEStronglyMeasurable (fun ω ↦ conj (g₂ ω))
        (Measure.map (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂)) (μ.restrict Q)) := by
      rw [hω_map]; exact h2.smul_measure _
    exact h3.comp_measurable (Measurable.of_eval fun _ ↦
      measurable_torusMod2Pi.comp (measurable_pi_apply _))
  have hF_meas : AEStronglyMeasurable F (μ.restrict Q) := by
    have hcont : Continuous F := by
      rw [Metric.continuous_iff]; intro z ε hε
      let K : ℝ := (Lf + 1) * ((d : ℝ) + 1)
      refine ⟨ε / K, div_pos hε (by positivity), fun z' hz' ↦ ?_⟩
      rw [dist_eq_norm]
      have hsum : ∑ idx : Fin d, |z' idx - z idx| ≤ (d : ℝ) * (ε / K) :=
        (sum_le_sum (g := fun _ : Fin d ↦ ε / K) fun idx _ ↦ by
          rw [← Real.dist_eq]; exact (dist_le_pi_dist z' z idx).trans hz'.le).trans_eq (by simp)
      refine (hLf z' z).trans_lt ((mul_le_mul_of_nonneg_left hsum hLf_nn).trans_lt ?_)
      have hK_pos : 0 < K := by positivity
      calc Lf * ((d : ℝ) * (ε / K)) < K * (ε / K) := by
            rw [← mul_assoc]
            exact mul_lt_mul_of_pos_right (by dsimp only [K]; nlinarith) (div_pos hε hK_pos)
        _ = ε := mul_div_cancel₀ _ hK_pos.ne'
    exact hcont.aestronglyMeasurable
  have hH_int : IntegrableOn H Q μ :=
    IntegrableOn.of_bound (torusMeasure_torusIocBox_lt_top d)
      ((hF_meas.mul hG₁_meas).mul hG₂_meas) (Bf * B₁ * B₂)
      (Eventually.of_forall fun z ↦ hH_bd z)
  -- Assemble the constant `C`.
  let C_step1 : ℝ := (d : ℝ) * (2 * Real.pi) ^ d * (Bf * B₁ * B₂)
  let C_bndZ : ℝ := (d : ℝ) * (2 * Real.pi) ^ d * (2 * Bf * B₁ * B₂)
  let C_bndU : ℝ :=
    (2 * Real.pi) ^ (k₂ + 1 - m) * ((k₁ : ℝ) * (2 * Real.pi) ^ k₁) * (2 * Bf * B₁ * B₂)
  let C_F : ℝ := (2 * Real.pi) ^ d * (B₁ * B₂ * Lf * (d : ℝ) * (2 * Real.pi))
  let C_g2 : ℝ := Bf * B₁ * (2 * Real.pi) ^ (k₁ + 1 - m) * Cg₂
  let C_g1a : ℝ := Bf * B₂ * (2 * Real.pi) ^ (k₂ + 1 - m) * Cg₁
  let C_g1b : ℝ := Bf * B₂ * (2 * Real.pi) ^ (k₂ + 1 - m) * ∑ a ∈ aBox, Ca a
  refine ⟨C_step1 + C_bndZ + C_bndU + C_F + C_g2 + C_g1a + C_g1b,
    by
      have hCa_sum : 0 ≤ ∑ a ∈ aBox, Ca a := sum_nonneg fun a _ ↦ hCa_nn a
      positivity, fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [sum_constrainedGrid_eq_sum_angularFourierGrid hT hm hA hB
    (fun θ ω ↦ blockPolyspectrumProd X P A B θ ω * g₁ θ * conj (g₂ ω))]
  have hint_eq : (∫ z in torusBox d,
        g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
          blockPolyspectrumProd X P A B (constrainedTheta hm hA B z) (constrainedOmega z) ∂μ) =
      ∫ z in Q, H z ∂μ := by
    rw [← setIntegral_congr_set (torusIocBox_ae_eq_torusBox d)]
    exact setIntegral_congr_fun (measurableSet_torusIocBox d) fun z _ ↦ by
      dsimp only [H, F, G₁, G₂]; ring
  rw [hint_eq]
  have hstep1 : ‖((2 * Real.pi / (T : ℝ)) ^ d : ℂ) * (∑ z ∈ fGrid T d, H z) -
      ∫ z in Q, torusStepApprox T H z ∂μ‖ ≤ C_step1 / (T : ℝ) := by
    rw [show ((2 * Real.pi / (T : ℝ)) ^ d : ℂ) * (∑ z ∈ fGrid T d, H z) =
        ((2 * Real.pi / (T : ℝ)) ^ d) • ∑ z ∈ fGrid T d, H z by
      rw [Complex.real_smul]; push_cast; rfl, norm_sub_rev]
    exact norm_setIntegral_torusStepApprox_sub_sum_le hT H (by positivity) fun z _ ↦ hH_bd z
  have hstep2 : ‖(∫ z in Q, torusStepApprox T H z ∂μ) - ∫ z in Q, H z ∂μ‖ ≤
      (C_bndZ + C_bndU + C_F + C_g2 + C_g1a + C_g1b) / (T : ℝ) := by
    have hstep_int : IntegrableOn (torusStepApprox T H) Q μ := integrableOn_torusStepApprox T H
    rw [← integral_sub (f := torusStepApprox T H) (g := H) hstep_int hH_int]
    refine (norm_integral_le_integral_norm _).trans ?_
    -- Define the two small boundary strips `BndZ` and `BndU`.
    let QintZ : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦
      Set.Ioi (-Real.pi + 2 * Real.pi / (T : ℝ))
    let BndZ : Set (Fin d → ℝ) := Q \ QintZ
    let QintU : Set (Fin k₁ → ℝ) := Set.pi Set.univ fun _ : Fin k₁ ↦
      Set.Ioi (-Real.pi + 2 * Real.pi / (T : ℝ))
    let BndU : Set (Fin d → ℝ) := Q ∩ constrainedTheta hm hA B ⁻¹' (torusIocBox k₁ \ QintU)
    have hBndZ_meas : MeasurableSet BndZ :=
      (measurableSet_torusIocBox d).diff
        (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioi)
    have hBndU_meas : MeasurableSet BndU :=
      (measurableSet_torusIocBox d).inter ((measurable_constrainedTheta hm hA B)
        ((measurableSet_torusIocBox k₁).diff
          (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioi)))
    -- Bound measure of `BndZ` and `BndU`.
    have hmeas_Ioc_sdiff (n : ℕ) :
        (torusMeasure n).real (torusIocBox n \ Set.pi Set.univ fun _ : Fin n ↦
          Set.Ioi (-Real.pi + 2 * Real.pi / (T : ℝ))) ≤ (n : ℝ) * (2 * Real.pi) ^ n / (T : ℝ) := by
      let Bnd (j₀ : Fin n) : Set (Fin n → ℝ) := Set.pi Set.univ fun j ↦
        if j = j₀ then Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (T : ℝ))
        else Set.Ioc (-Real.pi) Real.pi
      have hsub : torusIocBox n \ Set.pi Set.univ (fun _ : Fin n ↦
            Set.Ioi (-Real.pi + 2 * Real.pi / (T : ℝ))) ⊆
          ⋃ j₀ ∈ (Finset.univ : Finset (Fin n)), Bnd j₀ := fun ω ⟨hωQ, hnot⟩ ↦ by
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, ω j₀ ≤ -Real.pi + 2 * Real.pi / (T : ℝ) := by
          by_contra h; push Not at h; exact hnot fun j _ ↦ h j
        refine Set.mem_iUnion₂.mpr ⟨j₀, mem_univ j₀, fun j _ ↦ ?_⟩
        by_cases hjj₀ : j = j₀; · subst hjj₀; simp [Set.mem_Ioc, (hωQ j trivial).1, hj₀]
        · simp [hjj₀, hωQ j trivial]
      have hBnd_m (j₀ : Fin n) : torusMeasure n (Bnd j₀) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ n / (T : ℝ)) := by
        have hn : 0 < n := Fin.pos j₀
        rw [torusMeasure_def, show Bnd j₀ = Set.pi Set.univ _ from rfl, Measure.pi_pi,
          ← Finset.mul_prod_erase Finset.univ _ (mem_univ j₀)]
        simp only [↓reduceIte, Real.volume_Ioc, add_sub_cancel_left]
        have her : (∏ j ∈ Finset.univ.erase j₀, (volume : Measure ℝ)
              (if j = j₀ then Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi / (T : ℝ))
                else Set.Ioc (-Real.pi) Real.pi)) =
            (ENNReal.ofReal (2 * Real.pi)) ^ (n - 1) := by
          rw [prod_congr rfl fun j hj ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_mem_erase hj)), Real.volume_Ioc,
              show Real.pi - -Real.pi = 2 * Real.pi by ring]]
          simp [card_erase_of_mem]
        rw [her, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          show 2 * Real.pi / (T : ℝ) * (2 * Real.pi) ^ (n - 1) = (2 * Real.pi) ^ n / (T : ℝ) by
            rw [show (2 * Real.pi) ^ n = 2 * Real.pi * (2 * Real.pi) ^ (n - 1) by
              rw [← pow_succ', Nat.sub_add_cancel hn]]; ring]
      rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
        ((sum_le_sum fun j₀ _ ↦ hBnd_m j₀).trans_eq ?_))
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]; congr 1; ring
    have hBndZ_vol : μ.real BndZ ≤ (d : ℝ) * (2 * Real.pi) ^ d / (T : ℝ) := hmeas_Ioc_sdiff d
    have hBndU_vol : μ.real BndU ≤
        (2 * Real.pi) ^ (k₂ + 1 - m) * ((k₁ : ℝ) * (2 * Real.pi) ^ k₁ / (T : ℝ)) := by
      have hSU_meas : MeasurableSet (torusIocBox k₁ \ QintU) :=
        (measurableSet_torusIocBox k₁).diff
          (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioi)
      rw [measureReal_def,
        show BndU = Q ∩ constrainedTheta hm hA B ⁻¹' (torusIocBox k₁ \ QintU) from rfl,
        Set.inter_comm, ← Measure.restrict_apply (measurable_constrainedTheta hm hA B hSU_meas),
        ← Measure.map_apply (measurable_constrainedTheta hm hA B) hSU_meas,
        show Measure.map (constrainedTheta hm hA B) (μ.restrict Q) =
          ENNReal.ofReal ((2 * Real.pi) ^ (k₂ + 1 - m)) •
            ((torusMeasure k₁).restrict (torusIocBox k₁)) from hθ_map,
        smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),
        Measure.restrict_apply hSU_meas, Set.inter_eq_left.mpr Set.sdiff_subset, ← measureReal_def]
      exact mul_le_mul_of_nonneg_left (hmeas_Ioc_sdiff k₁) (by positivity)
    -- Step-approximation error majorant on `Q`.
    let shiftSum (z : Fin d → ℝ) : ℝ :=
      torusStepApprox T (fun z' ↦ ∑ a ∈ aBox,
        ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z')) -
          g₁ (constrainedTheta hm hA B z')‖) z
    let maj (z : Fin d → ℝ) : ℝ :=
      BndZ.indicator (fun _ ↦ 2 * Bf * B₁ * B₂) z +
      BndU.indicator (fun _ ↦ 2 * Bf * B₁ * B₂) z +
      (B₁ * B₂ * Lf * (d : ℝ) * (2 * Real.pi) / (T : ℝ)) +
      Bf * B₁ * ‖g₂ (constrainedOmega z) - torusStepApprox T g₂ (constrainedOmega z)‖ +
      Bf * B₂ *
        ‖g₁ (constrainedTheta hm hA B z) - torusStepApprox T g₁ (constrainedTheta hm hA B z)‖ +
      Bf * B₂ * shiftSum z
    -- Pointwise majorization on `Q`.
    have hpt_maj : ∀ z ∈ Q, ‖torusStepApprox T H z - H z‖ ≤ maj z := fun z hz ↦ by
      have htriv : ‖torusStepApprox T H z - H z‖ ≤ 2 * Bf * B₁ * B₂ :=
        (norm_sub_le _ _).trans ((add_le_add (torusStepApprox_norm_le T H (by positivity)
          (fun w _ ↦ hH_bd w) z) (hH_bd z)).trans_eq (by ring))
      have hmaj_nn : 0 ≤ BndZ.indicator (fun _ ↦ 2 * Bf * B₁ * B₂) z ∧
          0 ≤ BndU.indicator (fun _ ↦ 2 * Bf * B₁ * B₂) z ∧
          0 ≤ B₁ * B₂ * Lf * (d : ℝ) * (2 * Real.pi) / (T : ℝ) ∧
          0 ≤ Bf * B₁ * ‖g₂ (constrainedOmega z) - torusStepApprox T g₂ (constrainedOmega z)‖ ∧
          0 ≤ Bf * B₂ * ‖g₁ (constrainedTheta hm hA B z) -
              torusStepApprox T g₁ (constrainedTheta hm hA B z)‖ ∧
          0 ≤ Bf * B₂ * shiftSum z := by
        refine ⟨Set.indicator_nonneg (fun _ _ ↦ by positivity) _,
          Set.indicator_nonneg (fun _ _ ↦ by positivity) _, by positivity, by positivity,
          by positivity, mul_nonneg (by positivity) ?_⟩
        dsimp only [shiftSum]; rw [torusStepApprox_def]
        exact sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact sum_nonneg fun _ _ ↦ norm_nonneg _; exact le_rfl]
      by_cases hzZ : z ∈ BndZ
      · dsimp only [maj]; rw [Set.indicator_of_mem hzZ]; linarith [hmaj_nn.2.1, hmaj_nn.2.2.1,
          hmaj_nn.2.2.2.1, hmaj_nn.2.2.2.2.1, hmaj_nn.2.2.2.2.2]
      by_cases hzU : z ∈ BndU
      · dsimp only [maj]; rw [Set.indicator_of_mem hzU]; linarith [hmaj_nn.1, hmaj_nn.2.2.1,
          hmaj_nn.2.2.2.1, hmaj_nn.2.2.2.2.1, hmaj_nn.2.2.2.2.2]
      -- Interior point: both `z` and `u = constrainedTheta z` lie in interior grid cells!
      have hz_int : ∀ i : Fin d, -Real.pi + 2 * Real.pi / (T : ℝ) < z i := fun i ↦ by
        by_contra hle; exact hzZ ⟨hz, fun h ↦ hle (h i trivial)⟩
      have hu_int : ∀ j : Fin k₁, -Real.pi + 2 * Real.pi / (T : ℝ) < constrainedTheta hm hA B z j :=
        fun j ↦ by
          by_contra hle
          exact hzU ⟨hz, ⟨fun j' _ ↦ constrainedTheta_mem_Ioc hm hA B z j',
            fun h ↦ hle (h j trivial)⟩⟩
      -- Construct unique `z0 ∈ fGrid T d` with `z ∈ torusGridCell T z0`.
      have hz_cell_ex : ∃ z0 ∈ fGrid T d, z ∈ torusGridCell T z0 := by
        have h1 (i : Fin d) : ∃ x ∈ angularFourierGrid T,
            z i ∈ Set.Ioc x (x + 2 * Real.pi / (T : ℝ)) := by
          let l : ℤ := ⌈z i * (T : ℝ) / (2 * Real.pi)⌉ - 1
          have hc1 : z i * (T : ℝ) / (2 * Real.pi) ≤ (l : ℝ) + 1 := by
            simpa [l] using Int.le_ceil (z i * (T : ℝ) / (2 * Real.pi))
          have hc2 : (l : ℝ) < z i * (T : ℝ) / (2 * Real.pi) := by
            simp only [l, Int.cast_sub, Int.cast_one]
            linarith [Int.ceil_lt_add_one (z i * (T : ℝ) / (2 * Real.pi))]
          have h2pi_pos : 0 < 2 * Real.pi := by positivity
          have hlt1 : angularFourierFreq T l < z i := by
            rw [angularFourierFreq_def, div_lt_iff₀ hT_pos]
            linarith [(lt_div_iff₀ h2pi_pos).mp hc2]
          have hle2 : z i ≤ angularFourierFreq T l + 2 * Real.pi / (T : ℝ) := by
            rw [angularFourierFreq_def, ← add_div, le_div_iff₀ hT_pos]
            linarith [(div_le_iff₀ h2pi_pos).mp hc1]
          exact ⟨angularFourierFreq T l, (mem_angularFourierGrid_iff hT).mpr
            ⟨⟨by linarith [hz_int i], hlt1.le.trans (hz i trivial).2⟩, l, rfl⟩, ⟨hlt1, hle2⟩⟩
        choose z0 hz0_m hz0_c using h1
        exact ⟨z0, Fintype.mem_piFinset.mpr hz0_m, hz0_c⟩
      obtain ⟨z0, hz0G, hz_cell⟩ := hz_cell_ex
      -- Construct unique `v0 ∈ fGrid T k₁` with `constrainedTheta z ∈ torusGridCell T v0`.
      have hv_cell_ex : ∃ v0 ∈ fGrid T k₁, constrainedTheta hm hA B z ∈ torusGridCell T v0 := by
        have h1 (j : Fin k₁) : ∃ x ∈ angularFourierGrid T,
            constrainedTheta hm hA B z j ∈ Set.Ioc x (x + 2 * Real.pi / (T : ℝ)) := by
          let u := constrainedTheta hm hA B z j
          let l : ℤ := ⌈u * (T : ℝ) / (2 * Real.pi)⌉ - 1
          have hc1 : u * (T : ℝ) / (2 * Real.pi) ≤ (l : ℝ) + 1 := by
            simpa [l] using Int.le_ceil (u * (T : ℝ) / (2 * Real.pi))
          have hc2 : (l : ℝ) < u * (T : ℝ) / (2 * Real.pi) := by
            simp only [l, Int.cast_sub, Int.cast_one]
            linarith [Int.ceil_lt_add_one (u * (T : ℝ) / (2 * Real.pi))]
          have h2pi_pos : 0 < 2 * Real.pi := by positivity
          have hlt1 : angularFourierFreq T l < u := by
            rw [angularFourierFreq_def, div_lt_iff₀ hT_pos]
            linarith [(lt_div_iff₀ h2pi_pos).mp hc2]
          have hle2 : u ≤ angularFourierFreq T l + 2 * Real.pi / (T : ℝ) := by
            rw [angularFourierFreq_def, ← add_div, le_div_iff₀ hT_pos]
            linarith [(div_le_iff₀ h2pi_pos).mp hc1]
          exact ⟨angularFourierFreq T l, (mem_angularFourierGrid_iff hT).mpr
            ⟨⟨by linarith [hu_int j],
              hlt1.le.trans (constrainedTheta_mem_Ioc hm hA B z j).2⟩, l, rfl⟩,
            ⟨hlt1, hle2⟩⟩
        choose v0 hv0_m hv0_c using h1
        exact ⟨v0, Fintype.mem_piFinset.mpr hv0_m, hv0_c⟩
      obtain ⟨v0, hv0G, hu_cell⟩ := hv_cell_ex
      rw [torusStepApprox_eq_of_mem hT H hz0G hz_cell]
      -- Split `H z0 - H z` into `F`, `G₂`, and `G₁` differences.
      have hsplitH : ‖H z0 - H z‖ ≤
          B₁ * B₂ * ‖F z0 - F z‖ + Bf * B₁ * ‖G₂ z0 - G₂ z‖ + Bf * B₂ * ‖G₁ z0 - G₁ z‖ := by
        dsimp only [H]
        have hEq : F z0 * G₁ z0 * G₂ z0 - F z * G₁ z * G₂ z =
            (F z0 - F z) * G₁ z0 * G₂ z0 + F z * G₁ z0 * (G₂ z0 - G₂ z) +
              F z * (G₁ z0 - G₁ z) * G₂ z := by ring
        rw [hEq]
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        have t1 : ‖(F z0 - F z) * G₁ z0 * G₂ z0‖ ≤ B₁ * B₂ * ‖F z0 - F z‖ := by
          rw [norm_mul, norm_mul]
          calc ‖F z0 - F z‖ * ‖G₁ z0‖ * ‖G₂ z0‖ ≤ ‖F z0 - F z‖ * B₁ * B₂ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hG₁_bd z0) (norm_nonneg _)) (hG₂_bd z0)
                  (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB₁_nn)
            _ = B₁ * B₂ * ‖F z0 - F z‖ := by ring
        have t2 : ‖F z * G₁ z0 * (G₂ z0 - G₂ z)‖ ≤ Bf * B₁ * ‖G₂ z0 - G₂ z‖ := by
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hF_bd z) (hG₁_bd z0) (norm_nonneg _) hBf_nn)
            (norm_nonneg _)
        have t3 : ‖F z * (G₁ z0 - G₁ z) * G₂ z‖ ≤ Bf * B₂ * ‖G₁ z0 - G₁ z‖ := by
          rw [norm_mul, norm_mul]
          calc ‖F z‖ * ‖G₁ z0 - G₁ z‖ * ‖G₂ z‖ ≤ Bf * ‖G₁ z0 - G₁ z‖ * B₂ :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hF_bd z) (norm_nonneg _)) (hG₂_bd z)
                  (norm_nonneg _) (mul_nonneg hBf_nn (norm_nonneg _))
            _ = Bf * B₂ * ‖G₁ z0 - G₁ z‖ := by ring
        linarith
      -- Bound `‖F z0 - F z‖`.
      have hF_diff : ‖F z0 - F z‖ ≤ Lf * (d : ℝ) * (2 * Real.pi) / (T : ℝ) := by
        refine (hLf z0 z).trans ?_
        have hsum_z : ∑ i : Fin d, |z0 i - z i| ≤ (d : ℝ) * (2 * Real.pi / (T : ℝ)) := by
          refine (sum_le_sum (g := fun _ : Fin d ↦ 2 * Real.pi / (T : ℝ)) fun i _ ↦ ?_).trans_eq
            (by simp)
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hz_cell i).1)]; linarith [(hz_cell i).2]
        exact (mul_le_mul_of_nonneg_left hsum_z hLf_nn).trans_eq (by ring)
      -- Identify `G₂ z0` with `conj (torusStepApprox T g₂ (constrainedOmega z))`.
      have hG₂_diff : ‖G₂ z0 - G₂ z‖ =
          ‖g₂ (constrainedOmega z) - torusStepApprox T g₂ (constrainedOmega z)‖ := by
        have hω0_mem : constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z0 ∈ fGrid T k₂ :=
          Fintype.mem_piFinset.mpr fun s ↦ by
            have hs := Fintype.mem_piFinset.mp hz0G (Fin.natAdd (k₁ + 1 - m) s)
            rwa [constrainedOmega_def,
              torusMod2Pi_eq_self.mpr ((mem_angularFourierGrid_iff hT).mp hs).1]
        have hω_cell : constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z ∈
            torusGridCell T (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂) z0) := fun s ↦ by
          have hs_z := hz (Fin.natAdd (k₁ + 1 - m) s) trivial
          have hs_z0 := ((mem_angularFourierGrid_iff hT).mp
            (Fintype.mem_piFinset.mp hz0G (Fin.natAdd (k₁ + 1 - m) s))).1
          rw [constrainedOmega_def, constrainedOmega_def, torusMod2Pi_eq_self.mpr hs_z,
            torusMod2Pi_eq_self.mpr hs_z0]
          exact hz_cell (Fin.natAdd (k₁ + 1 - m) s)
        rw [torusStepApprox_eq_of_mem hT g₂ hω0_mem hω_cell]
        dsimp only [G₂]; rw [← map_sub, norm_conj, norm_sub_rev]
      -- Bound `‖G₁ z0 - G₁ z‖` via `v0 = gridShiftVec T a (constrainedTheta z0)` for `a ∈ aBox`.
      have hG₁_diff : ‖G₁ z0 - G₁ z‖ ≤
          ‖g₁ (constrainedTheta hm hA B z) - torusStepApprox T g₁ (constrainedTheta hm hA B z)‖ +
            shiftSum z := by
        have hstep_u : torusStepApprox T g₁ (constrainedTheta hm hA B z) = g₁ v0 :=
          torusStepApprox_eq_of_mem hT g₁ hv0G hu_cell
        have hstep_sh : shiftSum z = ∑ a ∈ aBox,
            ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z0)) -
              g₁ (constrainedTheta hm hA B z0)‖ :=
          torusStepApprox_eq_of_mem hT _ hz0G hz_cell
        -- Find `a ∈ aBox` with `v0 = gridShiftVec T a (constrainedTheta z0)`.
        have ha_ex : ∃ a ∈ aBox, v0 = gridShiftVec T a (constrainedTheta hm hA B z0) := by
          have hcoord (j : Fin k₁) : ∃ aj : ℤ, aj ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ∧
              v0 j = gridShiftStep T aj (constrainedTheta hm hA B z0 j) := by
            have hu0_grid : constrainedTheta hm hA B z0 j ∈ angularFourierGrid T := by
              have hzm (idx) :=
                (mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hz0G idx)
              by_cases hj : j ∈ freeCols hA
              · rw [constrainedTheta_of_mem_freeCols hm hA B z0 hj,
                  torusMod2Pi_eq_self.mpr (hzm _).1]
                exact Fintype.mem_piFinset.mp hz0G _
              · rw [show constrainedTheta hm hA B z0 j = torusMod2Pi
                    (pivotLinearArg hm hA B (colOwner hA j.castSucc) z0) by
                  simp [constrainedTheta_def, hj]]
                choose ℓ hℓ using fun idx ↦ (hzm idx).2
                have hraw_eq : pivotLinearArg hm hA B (colOwner hA j.castSucc) z0 =
                    angularFourierFreq T ((∑ d : Fin (k₂ + 1), (B (colOwner hA j.castSucc) d : ℤ) *
                      (Fin.lastCases (-∑ s : Fin k₂, ℓ (Fin.natAdd (k₁ + 1 - m) s))
                        (fun s ↦ ℓ (Fin.natAdd (k₁ + 1 - m) s)) d)) -
                      ∑ r : Fin (k₁ + 1 - m),
                        (A (colOwner hA j.castSucc) ((freeColIso hm hA r).1).castSucc : ℤ) *
                          ℓ (Fin.castAdd k₂ r)) := by
                  rw [pivotLinearArg_def, angularFourierFreq_def]
                  have haug (d' : Fin (k₂ + 1)) :
                      zeroSumAugment (fun s ↦ z0 (Fin.natAdd (k₁ + 1 - m) s)) d' =
                        2 * Real.pi * ((Fin.lastCases (-∑ s : Fin k₂, ℓ (Fin.natAdd (k₁ + 1 - m) s))
                          (fun s ↦ ℓ (Fin.natAdd (k₁ + 1 - m) s)) d' : ℤ) : ℝ) / (T : ℝ) := by
                    cases d' using Fin.lastCases with
                    | cast s =>
                      simp only [zeroSumAugment_castSucc, Fin.lastCases_castSucc]
                      rw [hℓ, angularFourierFreq_def]
                    | last =>
                      simp only [zeroSumAugment_last, Fin.lastCases_last, Int.cast_neg,
                        Int.cast_sum, mul_neg, neg_div, mul_sum, sum_div]
                      congr 1; exact sum_congr rfl fun s _ ↦ by
                        rw [hℓ, angularFourierFreq_def]
                  simp_rw [haug, hℓ, angularFourierFreq_def]
                  push_cast; rw [mul_sub, sub_div, mul_sum, mul_sum, sum_div, sum_div]
                  congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
                rw [hraw_eq]; exact torusMod2Pi_mem_angularFourierGrid hT _
            -- Compare `v0 j` and `u0 j = constrainedTheta z0 j` via `rawConstrainedTheta`.
            have hraw_diff : |rawConstrainedTheta hm hA B z j -
                rawConstrainedTheta hm hA B z0 j| ≤ 2 * (d : ℝ) * (2 * Real.pi / (T : ℝ)) := by
              have hsum_z : ∑ i : Fin d, |z i - z0 i| ≤ (d : ℝ) * (2 * Real.pi / (T : ℝ)) :=
                (sum_le_sum (g := fun _ : Fin d ↦ 2 * Real.pi / (T : ℝ)) fun i _ ↦ by
                  rw [abs_of_pos (sub_pos.mpr (hz_cell i).1)]; linarith [(hz_cell i).2]).trans_eq
                  (by simp)
              dsimp only [rawConstrainedTheta]; split_ifs with hj
              · have h1 := single_le_sum (f := fun i ↦ |z i - z0 i|) (fun _ _ ↦ abs_nonneg _)
                  (mem_univ (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩)))
                linarith [hsum_z, abs_nonneg (z (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩)) -
                  z0 (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩)))]
              · exact (abs_pivotLinearArg_sub_le hm hA hB _ z z0).trans
                  ((mul_le_mul_of_nonneg_left hsum_z (by positivity)).trans_eq (by ring))
            have huv_diff : |constrainedTheta hm hA B z j - v0 j| ≤ 2 * Real.pi / (T : ℝ) := by
              rw [abs_of_pos (sub_pos.mpr (hu_cell j).1)]; linarith [(hu_cell j).2]
            -- Express `v0 j - u0 j` modulo `2π` as an integer multiple of `2π / T`.
            obtain ⟨qv, hqv⟩ :=
              torusMod2Pi_sub_self_mem_two_pi_int (rawConstrainedTheta hm hA B z j)
            obtain ⟨qu, hqu⟩ :=
              torusMod2Pi_sub_self_mem_two_pi_int (rawConstrainedTheta hm hA B z0 j)
            have hu_eq : constrainedTheta hm hA B z j =
                torusMod2Pi (rawConstrainedTheta hm hA B z j) := by
              simp only [constrainedTheta_def, rawConstrainedTheta]; split_ifs <;> rfl
            have hu0_eq : constrainedTheta hm hA B z0 j =
                torusMod2Pi (rawConstrainedTheta hm hA B z0 j) := by
              simp only [constrainedTheta_def, rawConstrainedTheta]; split_ifs <;> rfl
            obtain ⟨_, lv, hlv⟩ :=
              (mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hv0G j)
            obtain ⟨_, lu, hlu⟩ := (mem_angularFourierGrid_iff hT).mp hu0_grid
            let aj : ℤ := lv - lu + (qu - qv) * (T : ℤ)
            have hΔ : (aj : ℝ) * (2 * Real.pi / (T : ℝ)) =
                (v0 j - constrainedTheta hm hA B z j) +
                  (rawConstrainedTheta hm hA B z j - rawConstrainedTheta hm hA B z0 j) := by
              have h1 : (aj : ℝ) * (2 * Real.pi / (T : ℝ)) =
                  (v0 j - constrainedTheta hm hA B z0 j) + 2 * Real.pi * ((qu - qv : ℤ) : ℝ) := by
                rw [hlv, hlu, angularFourierFreq_def, angularFourierFreq_def]
                dsimp only [aj]; push_cast; field_simp [hT_pos.ne']
              rw [h1, hu_eq, hu0_eq]; push_cast; linarith [hqv, hqu]
            have habs_aj : |(aj : ℝ)| ≤ (M : ℝ) := by
              have hstep_pos : 0 < 2 * Real.pi / (T : ℝ) := by positivity
              have hprod :
                  |(aj : ℝ)| * (2 * Real.pi / (T : ℝ)) ≤ (M : ℝ) * (2 * Real.pi / (T : ℝ)) := by
                nth_rw 1 [← abs_of_pos hstep_pos]
                rw [← abs_mul, hΔ]
                refine (abs_add_le _ _).trans ?_
                rw [abs_sub_comm]
                refine (add_le_add huv_diff hraw_diff).trans ?_
                calc 2 * Real.pi / (T : ℝ) + 2 * (d : ℝ) * (2 * Real.pi / (T : ℝ))
                    = (1 + 2 * (d : ℝ)) * (2 * Real.pi / (T : ℝ)) := by ring
                  _ ≤ (M : ℝ) * (2 * Real.pi / (T : ℝ)) :=
                      mul_le_mul_of_nonneg_right
                        (by dsimp only [M]; push_cast; linarith) hstep_pos.le
              exact le_of_mul_le_mul_right hprod hstep_pos
            have haj_mem : aj ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
              rw [Finset.mem_Icc]
              have h1 : -(M : ℝ) ≤ (aj : ℝ) ∧ (aj : ℝ) ≤ (M : ℝ) := abs_le.mp habs_aj
              exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
            refine ⟨aj, haj_mem, ?_⟩
            have hshift_eq : constrainedTheta hm hA B z0 j + (aj : ℝ) * (2 * Real.pi / (T : ℝ)) =
                v0 j + 2 * Real.pi * ((qu - qv : ℤ) : ℝ) := by
              rw [hlv, hlu, angularFourierFreq_def, angularFourierFreq_def]
              dsimp only [aj]; push_cast; field_simp [hT_pos.ne']; ring
            rw [gridShiftStep_def, hshift_eq, torusMod2Pi_add_two_pi_int,
              torusMod2Pi_eq_self.mpr ((mem_angularFourierGrid_iff hT).mp
                (Fintype.mem_piFinset.mp hv0G j)).1]
          choose a ha_mem ha_eq using hcoord
          exact ⟨a, Fintype.mem_piFinset.mpr ha_mem, funext ha_eq⟩
        obtain ⟨a, haBox, hv0_eq⟩ := ha_ex
        calc ‖G₁ z0 - G₁ z‖
            ≤ ‖g₁ (constrainedTheta hm hA B z0) - g₁ v0‖ +
                ‖g₁ v0 - g₁ (constrainedTheta hm hA B z)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖g₁ (constrainedTheta hm hA B z) -
                  torusStepApprox T g₁ (constrainedTheta hm hA B z)‖ +
                ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z0)) -
                  g₁ (constrainedTheta hm hA B z0)‖ := by
              rw [hstep_u, norm_sub_rev (g₁ v0), norm_sub_rev (g₁ _), hv0_eq, add_comm]
          _ ≤ ‖g₁ (constrainedTheta hm hA B z) -
                  torusStepApprox T g₁ (constrainedTheta hm hA B z)‖ +
                shiftSum z := by
              rw [hstep_sh]
              exact add_le_add le_rfl (single_le_sum
                (f := fun a' ↦ ‖g₁ (gridShiftVec T a' (constrainedTheta hm hA B z0)) -
                  g₁ (constrainedTheta hm hA B z0)‖) (fun _ _ ↦ norm_nonneg _) haBox)
      dsimp only [maj]
      have h1 : B₁ * B₂ * ‖F z0 - F z‖ ≤ B₁ * B₂ * Lf * (d : ℝ) * (2 * Real.pi) / (T : ℝ) :=
        (mul_le_mul_of_nonneg_left hF_diff (by positivity)).trans_eq (by ring)
      have h2 : Bf * B₁ * ‖G₂ z0 - G₂ z‖ =
          Bf * B₁ * ‖g₂ (constrainedOmega z) - torusStepApprox T g₂ (constrainedOmega z)‖ := by
        rw [hG₂_diff]
      have h3 : Bf * B₂ * ‖G₁ z0 - G₁ z‖ ≤
          Bf * B₂ * ‖g₁ (constrainedTheta hm hA B z) -
            torusStepApprox T g₁ (constrainedTheta hm hA B z)‖ + Bf * B₂ * shiftSum z := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hG₁_diff (by positivity)
      linarith [hsplitH, hmaj_nn.1, hmaj_nn.2.1]
    -- Integrability of each piece of `maj` on `Q`.
    have hi_bz : IntegrableOn (BndZ.indicator fun _ ↦ 2 * Bf * B₁ * B₂) Q μ :=
      (integrableOn_const (torusMeasure_torusIocBox_lt_top d).ne).indicator hBndZ_meas
    have hi_bu : IntegrableOn (BndU.indicator fun _ ↦ 2 * Bf * B₁ * B₂) Q μ :=
      (integrableOn_const (torusMeasure_torusIocBox_lt_top d).ne).indicator hBndU_meas
    have hi_c : IntegrableOn
        (fun _ : Fin d → ℝ ↦ B₁ * B₂ * Lf * (d : ℝ) * (2 * Real.pi) / (T : ℝ)) Q μ :=
      integrableOn_const (torusMeasure_torusIocBox_lt_top d).ne
    have hω_meas : Measurable (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂)) :=
      Measurable.of_eval fun _ ↦ measurable_torusMod2Pi.comp (measurable_pi_apply _)
    have hi_g2_base : Integrable (fun ω ↦ ‖g₂ ω - torusStepApprox T g₂ ω‖)
        ((torusMeasure k₂).restrict (torusIocBox k₂)) :=
      ((integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus hb₂ hc₂).sub
        (integrableOn_torusStepApprox T g₂)).norm
    have hi_g2 : IntegrableOn (fun z ↦ Bf * B₁ *
        ‖g₂ (constrainedOmega z) - torusStepApprox T g₂ (constrainedOmega z)‖) Q μ := by
      refine Integrable.const_mul ?_ _
      exact (integrable_map_measure
        (by rw [hω_map]; exact hi_g2_base.aestronglyMeasurable.smul_measure _)
        hω_meas.aemeasurable).mp
        (by rw [hω_map]; exact hi_g2_base.smul_measure ENNReal.ofReal_ne_top)
    have hi_g1_base : Integrable (fun u ↦ ‖g₁ u - torusStepApprox T g₁ u‖)
        ((torusMeasure k₁).restrict (torusIocBox k₁)) :=
      ((integrableOn_torusIocBox_of_isBoundedOnTorus_isAEContinuousOnTorus hb₁ hc₁).sub
        (integrableOn_torusStepApprox T g₁)).norm
    have hi_g1 : IntegrableOn (fun z ↦ Bf * B₂ *
        ‖g₁ (constrainedTheta hm hA B z) -
          torusStepApprox T g₁ (constrainedTheta hm hA B z)‖) Q μ := by
      refine Integrable.const_mul ?_ _
      exact (integrable_map_measure
        (by rw [hθ_map]; exact hi_g1_base.aestronglyMeasurable.smul_measure _)
        (measurable_constrainedTheta hm hA B).aemeasurable).mp
        (by rw [hθ_map]; exact hi_g1_base.smul_measure ENNReal.ofReal_ne_top)
    have hi_sh0 : IntegrableOn shiftSum Q μ := integrableOn_torusStepApprox T _
    have hi_sh : IntegrableOn (fun z ↦ Bf * B₂ * shiftSum z) Q μ := hi_sh0.const_mul _
    have hi_12 := hi_bz.fun_add hi_bu
    have hi_13 := hi_12.fun_add hi_c
    have hi_14 := hi_13.fun_add hi_g2
    have hi_15 := hi_14.fun_add hi_g1
    have hi_maj : IntegrableOn maj Q μ := hi_15.fun_add hi_sh
    have hint_diff : IntegrableOn (fun z ↦ ‖torusStepApprox T H z - H z‖) Q μ :=
      ((integrableOn_torusStepApprox T H).sub hH_int).norm
    -- Integrate `hpt_maj` term-by-term.
    refine (setIntegral_mono_on hint_diff hi_maj (measurableSet_torusIocBox d) hpt_maj).trans ?_
    dsimp only [maj]
    rw [integral_add hi_15 hi_sh, integral_add hi_14 hi_g1, integral_add hi_13 hi_g2,
      integral_add hi_12 hi_c, integral_add hi_bz hi_bu]
    -- Term 1: BndZ
    have hI_bz : ∫ z in Q, BndZ.indicator (fun _ ↦ 2 * Bf * B₁ * B₂) z ∂μ ≤ C_bndZ / (T : ℝ) := by
      rw [setIntegral_indicator hBndZ_meas, Set.inter_eq_right.mpr Set.sdiff_subset,
        setIntegral_const, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hBndZ_vol (by positivity)).trans_eq
        (by dsimp only [C_bndZ]; ring)
    -- Term 2: BndU
    have hI_bu : ∫ z in Q, BndU.indicator (fun _ ↦ 2 * Bf * B₁ * B₂) z ∂μ ≤ C_bndU / (T : ℝ) := by
      rw [setIntegral_indicator hBndU_meas, Set.inter_eq_right.mpr Set.inter_subset_left,
        setIntegral_const, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hBndU_vol (by positivity)).trans_eq
        (by dsimp only [C_bndU]; ring)
    -- Term 3: F Lipschitz
    have hI_c : ∫ _ in Q, (B₁ * B₂ * Lf * (d : ℝ) * (2 * Real.pi) / (T : ℝ)) ∂μ ≤
        C_F / (T : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, torusMeasure_torusIocBox_real d]
      exact le_of_eq (by dsimp only [C_F]; ring)
    -- Term 4: g₂ discretization
    have hI_g2 : ∫ z in Q, Bf * B₁ *
        ‖g₂ (constrainedOmega z) - torusStepApprox T g₂ (constrainedOmega z)‖ ∂μ ≤
        C_g2 / (T : ℝ) := by
      rw [integral_const_mul]
      have hmap2 : ∫ z in Q,
            (fun ω ↦ ‖g₂ ω - torusStepApprox T g₂ ω‖) (constrainedOmega z) ∂μ =
          ∫ ω, ‖g₂ ω - torusStepApprox T g₂ ω‖ ∂Measure.map
            (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂)) (μ.restrict Q) :=
        (integral_map hω_meas.aemeasurable
          (by rw [hω_map]; exact hi_g2_base.aestronglyMeasurable.smul_measure _)).symm
      rw [hmap2, hω_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg₂ T hT) (by positivity))
        (by positivity)).trans_eq (by dsimp only [C_g2]; ring)
    -- Term 5: g₁ discretization
    have hI_g1 : ∫ z in Q, Bf * B₂ *
        ‖g₁ (constrainedTheta hm hA B z) - torusStepApprox T g₁ (constrainedTheta hm hA B z)‖ ∂μ ≤
        C_g1a / (T : ℝ) := by
      rw [integral_const_mul]
      have hmap1 : ∫ z in Q,
            (fun u ↦ ‖g₁ u - torusStepApprox T g₁ u‖) (constrainedTheta hm hA B z) ∂μ =
          ∫ u, ‖g₁ u - torusStepApprox T g₁ u‖ ∂Measure.map
            (constrainedTheta hm hA B) (μ.restrict Q) :=
        (integral_map (measurable_constrainedTheta hm hA B).aemeasurable
          (by
            rw [show Measure.map (constrainedTheta hm hA B) (μ.restrict Q) =
              ENNReal.ofReal ((2 * Real.pi) ^ (k₂ + 1 - m)) •
                ((torusMeasure k₁).restrict (torusIocBox k₁)) from hθ_map]
            exact hi_g1_base.aestronglyMeasurable.smul_measure _)).symm
      rw [hmap1, show Measure.map (constrainedTheta hm hA B) (μ.restrict Q) =
          ENNReal.ofReal ((2 * Real.pi) ^ (k₂ + 1 - m)) •
            ((torusMeasure k₁).restrict (torusIocBox k₁)) from hθ_map,
        integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg₁ T hT) (by positivity))
        (by positivity)).trans_eq (by dsimp only [C_g1a]; ring)
    -- Term 6: shiftSum
    have hI_sh : ∫ z in Q, Bf * B₂ * shiftSum z ∂μ ≤ C_g1b / (T : ℝ) := by
      rw [integral_const_mul]
      have hsh_nn : ∀ z, 0 ≤ shiftSum z := fun z ↦ by
        dsimp only [shiftSum]; rw [torusStepApprox_def]
        exact sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact sum_nonneg fun _ _ ↦ norm_nonneg _; exact le_rfl]
      have hsh_whole : Integrable shiftSum μ := by
        let f0 (z' : Fin d → ℝ) : ℝ := ∑ a ∈ aBox,
          ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z')) - g₁ (constrainedTheta hm hA B z')‖
        have hEq : shiftSum =
            fun ω ↦ ∑ x ∈ fGrid T d, (torusGridCell T x).indicator (fun _ ↦ f0 x) ω := by
          ext ω; simp only [shiftSum, torusStepApprox_def, f0, fGrid]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : ω ∈ torusGridCell T x <;> simp [hx]
        rw [hEq]
        exact integrable_finsetSum _ fun x _ ↦
          (integrable_indicator_iff (measurableSet_torusGridCell T x)).mpr
            (integrableOn_const (by
              dsimp only [μ]; rw [torusMeasure_def, volume_torusGridCell hT]
              exact ENNReal.ofReal_ne_top))
      have hle_whole : ∫ z in Q, shiftSum z ∂μ ≤ ∫ z, shiftSum z ∂μ :=
        setIntegral_le_integral hsh_whole (Eventually.of_forall hsh_nn)
      have hwhole_eq : ∫ z, shiftSum z ∂μ =
          (2 * Real.pi / (T : ℝ)) ^ d * ∑ z' ∈ fGrid T d, ∑ a ∈ aBox,
            ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z')) -
              g₁ (constrainedTheta hm hA B z')‖ := by
        dsimp only [μ, fGrid]; rw [torusMeasure_def]
        simpa [shiftSum, smul_eq_mul] using integral_torusStepApprox_eq_sum hT (fun z' : Fin d → ℝ ↦
          ∑ a ∈ aBox, ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z')) -
            g₁ (constrainedTheta hm hA B z')‖)
      have hfib_le : (2 * Real.pi / (T : ℝ)) ^ d * ∑ z' ∈ fGrid T d, ∑ a ∈ aBox,
            ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z')) -
              g₁ (constrainedTheta hm hA B z')‖ ≤
          (2 * Real.pi) ^ (k₂ + 1 - m) * (∑ a ∈ aBox, Ca a) / (T : ℝ) := by
        rw [Finset.sum_comm, mul_sum, mul_sum (s := aBox), sum_div]
        refine sum_le_sum fun a _ ↦ ?_
        have hstep := sum_constrainedTheta_le hT hm hA hB
          (fun θ ↦ ‖g₁ (gridShiftVec T a θ) - g₁ θ‖) (fun _ ↦ norm_nonneg _)
        have hpow_d : d = k₁ + (k₂ + 1 - m) := by
          have := le_of_isBinaryPartitionMatrix hA; have := le_of_isBinaryPartitionMatrix hB
          dsimp only [d]; omega
        calc (2 * Real.pi / (T : ℝ)) ^ d *
              ∑ z' ∈ fGrid T d, ‖g₁ (gridShiftVec T a (constrainedTheta hm hA B z')) -
                g₁ (constrainedTheta hm hA B z')‖
            ≤ (2 * Real.pi / (T : ℝ)) ^ d *
                ((T : ℝ) ^ (k₂ + 1 - m) * ∑ θ ∈ fGrid T k₁, ‖g₁ (gridShiftVec T a θ) - g₁ θ‖) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (2 * Real.pi) ^ (k₂ + 1 - m) *
                ((2 * Real.pi / (T : ℝ)) ^ k₁ *
                  ∑ θ ∈ fGrid T k₁, ‖g₁ (gridShiftVec T a θ) - g₁ θ‖) := by
              rw [hpow_d, pow_add, div_pow, div_pow]
              field_simp [pow_ne_zero (k₂ + 1 - m) hT_pos.ne']
          _ ≤ (2 * Real.pi) ^ (k₂ + 1 - m) * (Ca a / (T : ℝ)) :=
              mul_le_mul_of_nonneg_left (hCa a T hT) (by positivity)
          _ = (2 * Real.pi) ^ (k₂ + 1 - m) * Ca a / (T : ℝ) := by ring
      refine (mul_le_mul_of_nonneg_left (hle_whole.trans (hwhole_eq.trans_le hfib_le))
        (by positivity)).trans_eq ?_
      dsimp only [C_g1b]; ring
    have hdiv : (C_bndZ + C_bndU + C_F + C_g2 + C_g1a + C_g1b) / (T : ℝ) =
        C_bndZ / (T : ℝ) + C_bndU / (T : ℝ) + C_F / (T : ℝ) + C_g2 / (T : ℝ) +
          C_g1a / (T : ℝ) + C_g1b / (T : ℝ) := by ring
    linarith [hI_bz, hI_bu, hI_c, hI_g2, hI_g1, hI_sh, hdiv]
  change ‖((2 * Real.pi / (T : ℝ)) ^ d : ℂ) * (∑ z ∈ fGrid T d, H z) - ∫ z in Q, H z ∂μ‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ z in Q, torusStepApprox T H z ∂μ) _).trans ?_
  have hsum_div : C_step1 / (T : ℝ) +
      (C_bndZ + C_bndU + C_F + C_g2 + C_g1a + C_g1b) / (T : ℝ) =
      (C_step1 + C_bndZ + C_bndU + C_F + C_g2 + C_g1a + C_g1b) / (T : ℝ) := by ring
  linarith [hstep1, hstep2, hsum_div]

/-- Quantitative `O(T⁻¹)` bound for `‖asympCovRiemannSum X P g₁ g₂ T - asympCov X P g₁ g₂‖`. -/
theorem exists_norm_asympCovRiemannSum_sub_le {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (hh : ∀ r : ℕ, 1 ≤ r → r ≤ k₁ + k₂ + 1 → HasCumulantFirstMoment r X P)
    {g₁ : (Fin k₁ → ℝ) → ℂ} {g₂ : (Fin k₂ → ℝ) → ℂ}
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁) (hr₁ : HasDiscretizationRate g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) (hr₂ : HasDiscretizationRate g₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      ‖asympCovRiemannSum X P g₁ g₂ T - asympCov X P g₁ g₂‖ ≤ C / (T : ℝ) := by
  classical
  have hlayer (m : ℕ) (hm : 1 ≤ m)
      (A : {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ // A ∈ validPartitionMatrices m (k₁ + 1)})
      (B : {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ // B ∈ validPartitionMatrices m (k₂ + 1)}) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
        ‖((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
            (∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter
                (fun p ↦ IsModRowCongruent A.1 B.1 p.1 p.2),
              blockPolyspectrumProd X P A.1 B.1 p.1 p.2 * g₁ p.1 * conj (g₂ p.2)) -
          ∫ z in torusBox (k₁ + 1 - m + k₂),
            g₁ (constrainedTheta hm (mem_validPartitionMatrices.mp A.2) B.1 z) *
              conj (g₂ (constrainedOmega z)) *
              blockPolyspectrumProd X P A.1 B.1
                (constrainedTheta hm (mem_validPartitionMatrices.mp A.2) B.1 z)
                (constrainedOmega z)
            ∂(torusMeasure (k₁ + 1 - m + k₂))‖ ≤ C / (T : ℝ) :=
    exists_norm_asympCovLayer_riemannSum_sub_le hk₁ hk₂ hm X P hh
      (mem_validPartitionMatrices.mp A.2) (mem_validPartitionMatrices.mp B.2)
      hb₁ hc₁ hr₁ hb₂ hc₂ hr₂
  have hm_bd (m : ℕ) (hm : 1 ≤ m) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
        ‖(((2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ) : ℝ) : ℂ) *
            (∑ A ∈ validPartitionMatrices m (k₁ + 1), ∑ B ∈ validPartitionMatrices m (k₂ + 1),
              if IsBinaryPartitionMatrix A then
                ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
                  ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter (fun p ↦ IsModRowCongruent A B p.1 p.2),
                    blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
              else 0) -
          asympCovLayer X P g₁ g₂ m hm‖ ≤ C / (T : ℝ) := by
    choose C_AB hC_AB_nn hC_AB using fun A B ↦ hlayer m hm A B
    let pref : ℝ := (2 * Real.pi) ^ (m - 1) / (m.factorial : ℝ)
    have hpref_nn : 0 ≤ pref := by dsimp only [pref]; positivity
    refine ⟨pref * ∑ A : {A // A ∈ validPartitionMatrices m (k₁ + 1)},
        ∑ B : {B // B ∈ validPartitionMatrices m (k₂ + 1)}, C_AB A B,
      mul_nonneg hpref_nn (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hC_AB_nn _ _),
      fun T hT ↦ ?_⟩
    rw [asympCovLayer_def, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpref_nn, ← sum_sub_distrib]
    have hsum_le :
        ‖∑ A ∈ validPartitionMatrices m (k₁ + 1),
            ((∑ B ∈ validPartitionMatrices m (k₂ + 1),
                if IsBinaryPartitionMatrix A then
                  ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
                    ∑ p ∈ (fGrid T k₁ ×ˢ fGrid T k₂).filter
                        (fun p ↦ IsModRowCongruent A B p.1 p.2),
                      blockPolyspectrumProd X P A B p.1 p.2 * g₁ p.1 * conj (g₂ p.2)
                else 0) -
              ∑ B ∈ validPartitionMatrices m (k₂ + 1),
                if hA : IsBinaryPartitionMatrix A then
                  ∫ z in torusBox (k₁ + 1 - m + k₂),
                    g₁ (constrainedTheta hm hA B z) * conj (g₂ (constrainedOmega z)) *
                      blockPolyspectrumProd X P A B
                        (constrainedTheta hm hA B z) (constrainedOmega z)
                    ∂(torusMeasure (k₁ + 1 - m + k₂))
                else 0)‖ ≤
          (∑ A : {A // A ∈ validPartitionMatrices m (k₁ + 1)},
            ∑ B : {B // B ∈ validPartitionMatrices m (k₂ + 1)}, C_AB A B) / (T : ℝ) := by
      rw [← sum_coe_sort (validPartitionMatrices m (k₁ + 1)), sum_div]
      refine (norm_sum_le _ _).trans (sum_le_sum fun A _ ↦ ?_)
      rw [← sum_sub_distrib, ← sum_coe_sort (validPartitionMatrices m (k₂ + 1)), sum_div]
      refine (norm_sum_le _ _).trans (sum_le_sum fun B _ ↦ ?_)
      have hA := mem_validPartitionMatrices.mp A.2
      simp only [hA, ↓reduceIte, ↓reduceDIte]
      exact hC_AB A B T hT
    exact (mul_le_mul_of_nonneg_left hsum_le hpref_nn).trans_eq (mul_div_assoc _ _ _).symm
  choose C_m hC_m_nn hC_m using fun m : {m : ℕ // 1 ≤ m} ↦ hm_bd m.1 m.2
  refine ⟨∑ m ∈ Finset.Icc 1 (min (k₁ + 1) (k₂ + 1)),
      if hm : 1 ≤ m then C_m ⟨m, hm⟩ else 0,
    sum_nonneg fun m _ ↦ by split_ifs with hm <;> [exact hC_m_nn ⟨m, hm⟩; exact le_rfl],
    fun T hT ↦ ?_⟩
  rw [asympCovRiemannSum_def, asympCov_def, ← sum_sub_distrib, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
  split_ifs with hm
  · exact hC_m ⟨m, hm⟩ T hT
  · simp

end ConstrainedRiemannRate

section Proposition2Rate

/-- **Proposition 2 (quantitative complex variance rate)**: under `\eqref{eq:g-cond}`
(`HasDiscretizationRate g`), `IsBoundedOnTorus g`, and `IsAEContinuousOnTorus g`,
`E[‖M̂_g(f_k) - E[M̂_g(f_k)]‖²] = T⁻¹ V + O(T⁻²)`. -/
theorem prop2_complex_variance_O_inv_sq {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g)
    (hrate : HasDiscretizationRate g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      |(∫ ω, ‖polyspectralMeanEst T X g ω - ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) -
        asympVar X P g / (T : ℝ)| ≤ C / (T : ℝ) ^ 2 := by
  have hX' : IsMomentStationaryUpTo (k + k + 2) X P := by
    rw [show k + k + 2 = 2 * (k + 1) by ring]; exact hX
  have hh' : ∀ r : ℕ, 2 ≤ r → r ≤ k + k + 2 → HasAssumptionA r X P := fun r hr₁ hr₂ ↦
    hh r hr₁ (by omega)
  have hh1 : ∀ r : ℕ, 1 ≤ r → r ≤ k + k + 1 → HasCumulantFirstMoment r X P := fun r hr₁ hr₂ ↦
    (hasAssumptionA_succ_iff r X P).mp (hh (r + 1) (by omega) (by omega))
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_mul_complexJointCumulant_sub_asympCovRiemannSum_le
    hk hk hmean hX' hh' hb hb
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_asympCovRiemannSum_sub_le
    hk hk X P hh1 hb hc hrate hb hc hrate
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hm : MemLp (polyspectralMeanEst T X g) 2 P := by
    simpa using memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g
  have hx : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P :=
    Complex.reCLM.comp_memLp' hm
  have hy : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).im) 2 P :=
    Complex.imCLM.comp_memLp' hm
  have hre_int : ∫ ω', (polyspectralMeanEst T X g ω').re ∂P =
      (∫ ω', polyspectralMeanEst T X g ω' ∂P).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hm.integrable one_le_two)
  have him_int : ∫ ω', (polyspectralMeanEst T X g ω').im ∂P =
      (∫ ω', polyspectralMeanEst T X g ω' ∂P).im := by
    simpa [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm (hm.integrable one_le_two)
  have hpair_re : (complexJointCumulant Finset.univ
        ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P).re =
      ∫ ω, ‖polyspectralMeanEst T X g ω - ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P := by
    have h1 : Integrable (fun ω ↦ polyspectralMeanEst T X g ω *
        conj (polyspectralMeanEst T X g ω)) P :=
      hm.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hm)
    have h2 : Integrable (fun ω ↦ (polyspectralMeanEst T X g ω).re *
        (polyspectralMeanEst T X g ω).re) P := hx.integrable_mul hx
    have h3 : Integrable (fun ω ↦ (polyspectralMeanEst T X g ω).im *
        (polyspectralMeanEst T X g ω).im) P := hy.integrable_mul hy
    have hint_prod : (∫ ω, polyspectralMeanEst T X g ω *
          conj (polyspectralMeanEst T X g ω) ∂P).re =
        (∫ ω, (polyspectralMeanEst T X g ω).re * (polyspectralMeanEst T X g ω).re ∂P) +
          ∫ ω, (polyspectralMeanEst T X g ω).im * (polyspectralMeanEst T X g ω).im ∂P := by
      have hre := Complex.reCLM.integral_comp_comm h1
      rw [← Complex.reCLM_apply, ← hre, ← integral_add h2 h3]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [Complex.reCLM_apply]
    have hvar_x : cov[fun ω ↦ (polyspectralMeanEst T X g ω).re,
        fun ω ↦ (polyspectralMeanEst T X g ω).re; P] =
        ∫ ω, ((polyspectralMeanEst T X g ω).re -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).re) ^ 2 ∂P := by
      rw [covariance_self hx.aemeasurable, variance_eq_integral hx.aemeasurable, hre_int]
    have hvar_y : cov[fun ω ↦ (polyspectralMeanEst T X g ω).im,
        fun ω ↦ (polyspectralMeanEst T X g ω).im; P] =
        ∫ ω, ((polyspectralMeanEst T X g ω).im -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).im) ^ 2 ∂P := by
      rw [covariance_self hy.aemeasurable, variance_eq_integral hy.aemeasurable, him_int]
    have hnorm_sq : ∫ ω, ‖polyspectralMeanEst T X g ω -
          ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P =
        (∫ ω, ((polyspectralMeanEst T X g ω).re -
            (∫ ω', polyspectralMeanEst T X g ω' ∂P).re) ^ 2 ∂P) +
          (∫ ω, ((polyspectralMeanEst T X g ω).im -
            (∫ ω', polyspectralMeanEst T X g ω' ∂P).im) ^ 2 ∂P) := by
      rw [← integral_add
        (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).re) ^ 2)
        (g := fun ω ↦ ((polyspectralMeanEst T X g ω).im -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).im) ^ 2)
        (hx.sub (memLp_const _)).integrable_sq (hy.sub (memLp_const _)).integrable_sq]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hnorm_sq, ← hvar_x, ← hvar_y, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
      complexJointCumulant_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, integral_conj, Complex.sub_re,
      hint_prod, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      ← hre_int, ← him_int, covariance_eq_sub hx hx, covariance_eq_sub hy hy, Pi.mul_apply]
    ring
  have hT_mul : |(T : ℝ) * (∫ ω, ‖polyspectralMeanEst T X g ω -
        ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) - asympVar X P g| ≤
      (C₁ + C₂) / (T : ℝ) := by
    have hre_eq : (T : ℝ) * (∫ ω, ‖polyspectralMeanEst T X g ω -
          ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) - asympVar X P g =
        ((T : ℂ) * complexJointCumulant Finset.univ
            ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P -
          asympCov X P g g).re := by
      rw [Complex.sub_re, asympVar_def, ← hpair_re]; simp
    rw [hre_eq]
    calc |((T : ℂ) * complexJointCumulant Finset.univ
            ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P -
          asympCov X P g g).re|
        ≤ ‖(T : ℂ) * complexJointCumulant Finset.univ
            ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P -
          asympCov X P g g‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(T : ℂ) * complexJointCumulant Finset.univ
            ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P -
          asympCovRiemannSum X P g g T‖ +
          ‖asympCovRiemannSum X P g g T - asympCov X P g g‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₁ / (T : ℝ) + C₂ / (T : ℝ) := add_le_add (hC₁ T hT) (hC₂ T hT)
      _ = (C₁ + C₂) / (T : ℝ) := (add_div _ _ _).symm
  calc |(∫ ω, ‖polyspectralMeanEst T X g ω - ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) -
        asympVar X P g / (T : ℝ)|
      = |((T : ℝ) * (∫ ω, ‖polyspectralMeanEst T X g ω -
            ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) - asympVar X P g) / (T : ℝ)| := by
          congr 1; field_simp [hT_pos.ne']
    _ = |(T : ℝ) * (∫ ω, ‖polyspectralMeanEst T X g ω -
            ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) - asympVar X P g| / (T : ℝ) := by
          rw [abs_div, abs_of_pos hT_pos]
    _ ≤ ((C₁ + C₂) / (T : ℝ)) / (T : ℝ) := div_le_div_of_nonneg_right hT_mul hT_pos.le
    _ = (C₁ + C₂) / (T : ℝ) ^ 2 := by rw [div_div, sq]

/-- **Proposition 2 (quantitative real variance rate, `bj-template.tex:1355-1377`)**: under
`\eqref{eq:g-cond}` (`HasDiscretizationRate g`), `IsHermitianWeight g`, `IsBoundedOnTorus g`,
and `IsAEContinuousOnTorus g`, `Var[Re M̂_g(f_k)] = T⁻¹ V + O(T⁻²)`. -/
theorem prop2_variance_O_inv_sq {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (hb : IsBoundedOnTorus g)
    (hc : IsAEContinuousOnTorus g) (hrate : HasDiscretizationRate g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      |Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P] - asympVar X P g / (T : ℝ)| ≤
        C / (T : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := prop2_complex_variance_O_inv_sq hk hmean hX hh hb hc hrate
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_bound_integral_im_polyspectralMeanEst_sq k hmean hX hh hg hb
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun T hT ↦ ?_⟩
  have hm : MemLp (polyspectralMeanEst T X g) 2 P := by
    simpa using memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g
  have hx : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P := Complex.reCLM.comp_memLp' hm
  have hy : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).im) 2 P := Complex.imCLM.comp_memLp' hm
  have hre_int : ∫ ω', (polyspectralMeanEst T X g ω').re ∂P =
      (∫ ω', polyspectralMeanEst T X g ω' ∂P).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hm.integrable one_le_two)
  have him_int : ∫ ω', (polyspectralMeanEst T X g ω').im ∂P =
      (∫ ω', polyspectralMeanEst T X g ω' ∂P).im := by
    simpa [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm (hm.integrable one_le_two)
  have hsplit : ∫ ω, ‖polyspectralMeanEst T X g ω - ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P =
      Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P] +
        Var[fun ω ↦ (polyspectralMeanEst T X g ω).im; P] := by
    rw [variance_eq_integral hx.aemeasurable, variance_eq_integral hy.aemeasurable,
      hre_int, him_int, ← integral_add
        (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).re) ^ 2)
        (g := fun ω ↦ ((polyspectralMeanEst T X g ω).im -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).im) ^ 2)
        (hx.sub (memLp_const _)).integrable_sq (hy.sub (memLp_const _)).integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hvar_im_le : Var[fun ω ↦ (polyspectralMeanEst T X g ω).im; P] ≤ C₂ / (T : ℝ) ^ 2 := by
    rw [variance_eq_sub hy]
    refine (sub_le_self _ (sq_nonneg _)).trans (hC₂ T hT)
  have hvar_im_nn : 0 ≤ Var[fun ω ↦ (polyspectralMeanEst T X g ω).im; P] := variance_nonneg _ _
  have habs_im : |Var[fun ω ↦ (polyspectralMeanEst T X g ω).im; P]| ≤ C₂ / (T : ℝ) ^ 2 := by
    rwa [abs_of_nonneg hvar_im_nn]
  have hdecomp : Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P] - asympVar X P g / (T : ℝ) =
      ((∫ ω, ‖polyspectralMeanEst T X g ω - ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) -
        asympVar X P g / (T : ℝ)) - Var[fun ω ↦ (polyspectralMeanEst T X g ω).im; P] := by
    linarith [hsplit]
  rw [hdecomp, add_div]
  exact (abs_sub _ _).trans (add_le_add (hC₁ T hT) habs_im)

/-- **Proposition 2 (quantitative MSE rates, `bj-template.tex:1355-1377`)**: under
`\eqref{eq:g-cond}` (`HasDiscretizationRate g`), `IsHermitianWeight g`, `IsBoundedOnTorus g`,
and `IsAEContinuousOnTorus g`, both real and complex MSE satisfy `MSE = T⁻¹ V + O(T⁻²)`. -/
theorem prop2_mse_O_inv_sq {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (hb : IsBoundedOnTorus g)
    (hc : IsAEContinuousOnTorus g) (hrate : HasDiscretizationRate g) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      |(∫ ω, ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re) ^ 2 ∂P) -
        asympVar X P g / (T : ℝ)| ≤ C / (T : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      |(∫ ω, ‖polyspectralMeanEst T X g ω - polyspectralMean X P g‖ ^ 2 ∂P) -
        asympVar X P g / (T : ℝ)| ≤ C / (T : ℝ) ^ 2) := by
  have hX1 : IsMomentStationaryUpTo (k + 1) X P := hX.mono (by omega)
  have hh1 : ∀ m, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P := fun m hm₁ hm₂ ↦ hh m hm₁ (by omega)
  obtain ⟨Cb, hCb_nn, hCb⟩ := prop1_expectation_bias_O_inv_T hk hX1 hh1 hb hc hrate
  obtain ⟨Cv, hCv_nn, hCv⟩ := prop2_variance_O_inv_sq hk hmean hX hh hg hb hc hrate
  obtain ⟨Cvc, hCvc_nn, hCvc⟩ := prop2_complex_variance_O_inv_sq hk hmean hX hh hb hc hrate
  constructor
  · refine ⟨Cv + Cb ^ 2, by positivity, fun T hT ↦ ?_⟩
    have hm : MemLp (polyspectralMeanEst T X g) 2 P := by
      simpa using memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g
    have hx : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P := Complex.reCLM.comp_memLp' hm
    have hre_int : ∫ ω, (polyspectralMeanEst T X g ω).re ∂P =
        (∫ ω, polyspectralMeanEst T X g ω ∂P).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hm.integrable one_le_two)
    have hmse_eq : ∫ ω, ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re) ^ 2 ∂P =
        Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P] +
          ((∫ ω, (polyspectralMeanEst T X g ω).re ∂P) - (polyspectralMean X P g).re) ^ 2 := by
      let μ := ∫ ω, (polyspectralMeanEst T X g ω).re ∂P
      let ν := (polyspectralMean X P g).re
      have hc_int : ∫ ω, ((polyspectralMeanEst T X g ω).re - μ) ∂P = 0 := by
        rw [integral_sub (hx.integrable one_le_two) (integrable_const _), integral_const]
        simp [μ]
      rw [variance_eq_integral hx.aemeasurable,
        show (fun ω ↦ ((polyspectralMeanEst T X g ω).re - ν) ^ 2) =
          fun ω ↦ (((polyspectralMeanEst T X g ω).re - μ) ^ 2 +
            2 * (μ - ν) * ((polyspectralMeanEst T X g ω).re - μ)) + (μ - ν) ^ 2 by ext ω; ring,
        integral_add
          (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re - μ) ^ 2 +
            2 * (μ - ν) * ((polyspectralMeanEst T X g ω).re - μ))
          (g := fun _ ↦ (μ - ν) ^ 2)
          ((hx.sub (memLp_const μ)).integrable_sq.add
            (((hx.integrable one_le_two).sub (integrable_const μ)).const_mul _))
          (integrable_const _),
        integral_add
          (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re - μ) ^ 2)
          (g := fun ω ↦ 2 * (μ - ν) * ((polyspectralMeanEst T X g ω).re - μ))
          (hx.sub (memLp_const μ)).integrable_sq
          (((hx.integrable one_le_two).sub (integrable_const μ)).const_mul _),
        integral_const_mul, hc_int, mul_zero, add_zero, integral_const]
      simp only [smul_eq_mul, probReal_univ, one_mul, μ, ν]
    have hbias_le : ((∫ ω, (polyspectralMeanEst T X g ω).re ∂P) -
        (polyspectralMean X P g).re) ^ 2 ≤ Cb ^ 2 / (T : ℝ) ^ 2 := by
      rw [hre_int, ← Complex.sub_re, ← div_pow]
      have h1 : |((∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g).re| ≤
          Cb / (T : ℝ) := (Complex.abs_re_le_norm _).trans (hCb T hT)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [hmse_eq, add_sub_right_comm, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hCv T hT) (by rwa [abs_of_nonneg (sq_nonneg _)]))
  · refine ⟨Cvc + Cb ^ 2, by positivity, fun T hT ↦ ?_⟩
    have hm : MemLp (polyspectralMeanEst T X g) 2 P := by
      simpa using memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g
    have hx : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P := Complex.reCLM.comp_memLp' hm
    have hy : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).im) 2 P := Complex.imCLM.comp_memLp' hm
    have hre_int : ∫ ω, (polyspectralMeanEst T X g ω).re ∂P =
        (∫ ω, polyspectralMeanEst T X g ω ∂P).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hm.integrable one_le_two)
    have him_int : ∫ ω, (polyspectralMeanEst T X g ω).im ∂P =
        (∫ ω, polyspectralMeanEst T X g ω ∂P).im := by
      simpa [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm (hm.integrable one_le_two)
    have hmse_c_eq : ∫ ω, ‖polyspectralMeanEst T X g ω - polyspectralMean X P g‖ ^ 2 ∂P =
        (∫ ω, ‖polyspectralMeanEst T X g ω - ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) +
          ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ^ 2 := by
      let μ := ∫ ω, polyspectralMeanEst T X g ω ∂P
      let ν := polyspectralMean X P g
      have hcr_re : ∫ ω, ((polyspectralMeanEst T X g ω).re - μ.re) ∂P = 0 := by
        rw [integral_sub (hx.integrable one_le_two) (integrable_const _), integral_const, hre_int]
        simp [μ]
      have hcr_im : ∫ ω, ((polyspectralMeanEst T X g ω).im - μ.im) ∂P = 0 := by
        rw [integral_sub (hy.integrable one_le_two) (integrable_const _), integral_const, him_int]
        simp [μ]
      have hpt : (fun ω ↦ ‖polyspectralMeanEst T X g ω - ν‖ ^ 2) =
          fun ω ↦ (‖polyspectralMeanEst T X g ω - μ‖ ^ 2 +
            (2 * (μ.re - ν.re) * ((polyspectralMeanEst T X g ω).re - μ.re) +
             2 * (μ.im - ν.im) * ((polyspectralMeanEst T X g ω).im - μ.im))) +
            ‖μ - ν‖ ^ 2 := by
        ext ω; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im]; ring
      have h1 : Integrable (fun ω ↦ ‖polyspectralMeanEst T X g ω - μ‖ ^ 2) P :=
        (hm.sub (memLp_const μ)).norm.integrable_sq
      have h2 : Integrable (fun ω ↦ 2 * (μ.re - ν.re) * ((polyspectralMeanEst T X g ω).re - μ.re) +
          2 * (μ.im - ν.im) * ((polyspectralMeanEst T X g ω).im - μ.im)) P :=
        (((hx.integrable one_le_two).sub (integrable_const _)).const_mul _).add
          (((hy.integrable one_le_two).sub (integrable_const _)).const_mul _)
      rw [hpt,
        integral_add
          (f := fun ω ↦ ‖polyspectralMeanEst T X g ω - μ‖ ^ 2 +
            (2 * (μ.re - ν.re) * ((polyspectralMeanEst T X g ω).re - μ.re) +
             2 * (μ.im - ν.im) * ((polyspectralMeanEst T X g ω).im - μ.im)))
          (g := fun _ ↦ ‖μ - ν‖ ^ 2) (h1.add h2) (integrable_const _),
        integral_add
          (f := fun ω ↦ ‖polyspectralMeanEst T X g ω - μ‖ ^ 2)
          (g := fun ω ↦ 2 * (μ.re - ν.re) * ((polyspectralMeanEst T X g ω).re - μ.re) +
            2 * (μ.im - ν.im) * ((polyspectralMeanEst T X g ω).im - μ.im)) h1 h2,
        integral_add
          (f := fun ω ↦ 2 * (μ.re - ν.re) * ((polyspectralMeanEst T X g ω).re - μ.re))
          (g := fun ω ↦ 2 * (μ.im - ν.im) * ((polyspectralMeanEst T X g ω).im - μ.im))
          (((hx.integrable one_le_two).sub (integrable_const _)).const_mul _)
          (((hy.integrable one_le_two).sub (integrable_const _)).const_mul _),
        integral_const_mul, integral_const_mul, hcr_re, hcr_im, mul_zero, mul_zero, add_zero,
        add_zero, integral_const]
      simp only [smul_eq_mul, probReal_univ, one_mul, μ, ν]
    have hbias_le : ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ^ 2 ≤
        Cb ^ 2 / (T : ℝ) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hCb T hT) 2
    rw [hmse_c_eq, add_sub_right_comm, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hCvc T hT) (by rwa [abs_of_nonneg (sq_nonneg _)]))

end Proposition2Rate

end Papers.arxiv_2410_15187
