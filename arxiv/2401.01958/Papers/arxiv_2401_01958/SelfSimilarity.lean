module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
   "Constrained quantization for the Cantor distribution with a family of constraints",
   arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
"Constrained quantization for the Cantor distribution with a family of constraints",
arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_01958/README.md.
-/

public import Papers.arxiv_2401_01958.Defs

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Self-Similarity, Moments, and Midpoint Sums for the Cantor Distribution

Self-similarity and uniqueness of the classical Cantor probability distribution, nested basic
interval decomposition and topological support on the middle-thirds Cantor set, reflection
symmetry, cylinder restriction and self-similar integration formulas, first and second moments,
conditional means on basic intervals, and exact power-sum identities for scaled basic-interval
midpoints.

## Main declarations

- `cantorFunction_self_similar`, `cantorProbMeasure_self_similar`,
  `cantorProbMeasure_eq_sum_cantorWordsOfLen`, `eq_cantorProbMeasure_of_self_similar`,
  `existsUnique_cantorSelfSimilarProbMeasure`
- `cantorSet_eq_iInter_nat_biUnion_cantorBasicInterval`,
  `cantorSet_eq_iInter_biUnion_cantorBasicInterval`, `support_cantorProbMeasure`,
  `cantorProbMeasure_map_one_sub`, `cantorProbMeasure_restrict_cantorBasicInterval`
- `integrable_cantorProbMeasure_of_continuousOn`, `integrable_cantorProbMeasure_of_continuous`,
  `lintegral_cantorProbMeasure_eq_sum`, `integral_cantorProbMeasure_eq_sum`,
  `setIntegral_cantorBasicInterval`
- `integral_id_cantorProbMeasure`, `cantorVariance_eq`, `integral_sub_sq_cantorProbMeasure`,
  `integral_add_sq_cantorProbMeasure`, `cantorWordMean_eq`,
  `cantorWordMean_mem_cantorBasicInterval`, `cantorWordMean_mem_Icc`,
  `injOn_cantorWordMean_cantorWordsOfLen`, `setIntegral_sub_sq_cantorBasicInterval`,
  `setIntegral_cantorPlanarSqDist_cantorBasicInterval`
- `cantorCarlSet`, `cantorCarlSet_zero`, `cantorCarlSet_succ`, `card_cantorCarlSet`,
  `image_scaled_cantorWordMean_eq_cantorCarlSet`, `sum_cantorWordsOfLen_scaled_cantorWordMean`,
  `sum_cantorCarlSet`, `sum_sq_cantorCarlSet`, `sum_sq_cantorCarlSet_real`

## Source correspondence

- Section 1 (`arXiv:2401.01958`): existence and uniqueness of the self-similar Cantor probability
  distribution $P = \frac{1}{2} P \circ T_1^{-1} + \frac{1}{2} P \circ T_2^{-1}$, nested
  basic-interval presentation of $C$, support equality $\mathrm{supp}(P) = C$, and level-$k$
  decomposition of $P$.
- Section 2 (`arXiv:2401.01958`): `\label{lemma1}` (writing $T_\sigma$ and weights $2^{-k}$ for
  the printed $S_\sigma$ and $p_\sigma$), `\label{lemma2}` (with the intended shift
  $(x_0 - \frac{1}{2})^2$ on the right-hand side), `\label{eq45}` (conditional mean
  $a(\sigma) = T_\sigma(1/2)$), basic-interval quadratic decomposition, and `\label{carl}` (both in
  $\mathbb{R}$ for all $k \in \mathbb{N}$ via $(2 : \mathbb{R})^{k - 1}$ and in $\mathbb{N}$ for
  $1 \le k$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01958

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Self-Similarity and Uniqueness of the Cantor Probability Measure -/

section SelfSimilarityAndUniqueness

private noncomputable def ternaryCodeVal (s : ℕ → Bool) : ℝ :=
  Real.ofDigits fun i ↦ cond (s i) (2 : Fin 3) 0
private noncomputable def dyadicCodeVal (s : ℕ → Bool) : ℝ :=
  Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0
private def boolConsSeq (b : Bool) (t : ℕ → Bool) : ℕ → Bool | 0 => b | n + 1 => t n
private lemma ternaryCodeVal_nonneg (s : ℕ → Bool) : 0 ≤ ternaryCodeVal s := Real.ofDigits_nonneg _
private lemma dyadicCodeVal_le_one (s : ℕ → Bool) : dyadicCodeVal s ≤ 1 := Real.ofDigits_le_one _
private lemma bddAbove_image_dyadicCodeVal (S : Set (ℕ → Bool)) : BddAbove (dyadicCodeVal '' S) :=
  ⟨1, Set.forall_mem_image.mpr fun _ _ ↦ Real.ofDigits_le_one _⟩
private lemma ternaryCodeVal_of_zero_false {s : ℕ → Bool} (h0 : s 0 = false) :
    ternaryCodeVal s = ternaryCodeVal (fun i ↦ s (i + 1)) / 3 := by
  rw [ternaryCodeVal, Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one,
    Real.ofDigitsTerm, h0]
  simp only [Bool.cond_false, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Nat.cast_ofNat,
    pow_one, ternaryCodeVal]; ring
private lemma ternaryCodeVal_of_zero_true {s : ℕ → Bool} (h0 : s 0 = true) :
    ternaryCodeVal s = (2 + ternaryCodeVal (fun i ↦ s (i + 1))) / 3 := by
  rw [ternaryCodeVal, Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one,
    Real.ofDigitsTerm, h0]
  simp only [Bool.cond_true, Fin.isValue, Fin.val_two, Nat.cast_ofNat, pow_one, ternaryCodeVal]
  ring
private lemma dyadicCodeVal_of_zero_false {s : ℕ → Bool} (h0 : s 0 = false) :
    dyadicCodeVal s = dyadicCodeVal (fun i ↦ s (i + 1)) / 2 := by
  rw [dyadicCodeVal, Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one,
    Real.ofDigitsTerm, h0]
  simp only [Bool.cond_false, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Nat.cast_ofNat,
    pow_one, dyadicCodeVal]; ring
private lemma dyadicCodeVal_of_zero_true {s : ℕ → Bool} (h0 : s 0 = true) :
    dyadicCodeVal s = (1 + dyadicCodeVal (fun i ↦ s (i + 1))) / 2 := by
  rw [dyadicCodeVal, Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one,
    Real.ofDigitsTerm, h0]
  simp only [Bool.cond_true, Fin.isValue, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, pow_one,
    dyadicCodeVal]; ring
private lemma nonneg_dyadicSup_nonempty {y : ℝ} (hy : 0 ≤ y) :
    (dyadicCodeVal '' {t | ternaryCodeVal t ≤ y}).Nonempty :=
  ⟨_, Set.mem_image_of_mem _ (show (fun _ ↦ false) ∈ {t | ternaryCodeVal t ≤ y} by
    simpa [ternaryCodeVal, Real.ofDigits_const_zero (b := 3)] using hy)⟩

/-- Functional self-similarity of the Cantor--Lebesgue function: for every $x \in \mathbb{R}$,
$C(x) = \frac{C(3x) + C(3x - 2)}{2}$. -/
theorem cantorFunction_self_similar (x : ℝ) :
    TauCeti.cantorFunction x =
      (TauCeti.cantorFunction (3 * x) + TauCeti.cantorFunction (3 * x - 2)) / 2 := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [TauCeti.cantorFunction_of_nonpos hx0.le, TauCeti.cantorFunction_of_nonpos (by linarith),
      TauCeti.cantorFunction_of_nonpos (by linarith)]; ring
  rcases lt_or_ge x (2 / 3) with hx23 | hx23
  · rw [TauCeti.cantorFunction_of_nonpos (show 3 * x - 2 ≤ 0 by linarith), add_zero,
      TauCeti.cantorFunction_eq_sSup x, TauCeti.cantorFunction_eq_sSup (3 * x)]
    change sSup (dyadicCodeVal '' {s | ternaryCodeVal s ≤ x}) =
      sSup (dyadicCodeVal '' {t | ternaryCodeVal t ≤ 3 * x}) / 2
    refine le_antisymm
      (csSup_le (nonneg_dyadicSup_nonempty hx0) (Set.forall_mem_image.mpr fun s hs ↦ ?_)) ?_
    · cases h0 : s 0
      · have htail : (fun i ↦ s (i + 1)) ∈ {t | ternaryCodeVal t ≤ 3 * x} := by
          change ternaryCodeVal (fun i ↦ s (i + 1)) ≤ 3 * x
          linarith [ternaryCodeVal_of_zero_false h0, show ternaryCodeVal s ≤ x from hs]
        linarith [le_csSup (bddAbove_image_dyadicCodeVal _) (Set.mem_image_of_mem _ htail),
          dyadicCodeVal_of_zero_false h0]
      · exfalso; linarith [ternaryCodeVal_of_zero_true h0,
          ternaryCodeVal_nonneg (fun i ↦ s (i + 1)), show ternaryCodeVal s ≤ x from hs]
    · suffices sSup (dyadicCodeVal '' {t | ternaryCodeVal t ≤ 3 * x}) ≤
          2 * sSup (dyadicCodeVal '' {s | ternaryCodeVal s ≤ x}) by linarith
      refine csSup_le (nonneg_dyadicSup_nonempty (by linarith))
        (Set.forall_mem_image.mpr fun t ht ↦ ?_)
      have hcons : boolConsSeq false t ∈ {s | ternaryCodeVal s ≤ x} := by
        change ternaryCodeVal (boolConsSeq false t) ≤ x
        have hstep : ternaryCodeVal (boolConsSeq false t) = ternaryCodeVal t / 3 :=
          ternaryCodeVal_of_zero_false (s := boolConsSeq false t) rfl
        linarith [show ternaryCodeVal t ≤ 3 * x from ht]
      have hd : dyadicCodeVal (boolConsSeq false t) = dyadicCodeVal t / 2 :=
        dyadicCodeVal_of_zero_false (s := boolConsSeq false t) rfl
      linarith [le_csSup (bddAbove_image_dyadicCodeVal _) (Set.mem_image_of_mem _ hcons)]
  · rw [TauCeti.cantorFunction_of_one_le (show (1 : ℝ) ≤ 3 * x by linarith)]
    have hnonneg3 : 0 ≤ TauCeti.cantorFunction (3 * x - 2) := TauCeti.cantorFunction_nonneg _
    rw [TauCeti.cantorFunction_eq_sSup x, TauCeti.cantorFunction_eq_sSup (3 * x - 2)]
    rw [TauCeti.cantorFunction_eq_sSup (3 * x - 2)] at hnonneg3
    change sSup (dyadicCodeVal '' {s | ternaryCodeVal s ≤ x}) =
      (1 + sSup (dyadicCodeVal '' {t | ternaryCodeVal t ≤ 3 * x - 2})) / 2
    change 0 ≤ sSup (dyadicCodeVal '' {t | ternaryCodeVal t ≤ 3 * x - 2}) at hnonneg3
    refine le_antisymm
      (csSup_le (nonneg_dyadicSup_nonempty hx0) (Set.forall_mem_image.mpr fun s hs ↦ ?_)) ?_
    · cases h0 : s 0
      · linarith [dyadicCodeVal_of_zero_false h0, dyadicCodeVal_le_one (fun i ↦ s (i + 1))]
      · have htail : (fun i ↦ s (i + 1)) ∈ {t | ternaryCodeVal t ≤ 3 * x - 2} := by
          change ternaryCodeVal (fun i ↦ s (i + 1)) ≤ 3 * x - 2
          linarith [ternaryCodeVal_of_zero_true h0, show ternaryCodeVal s ≤ x from hs]
        linarith [le_csSup (bddAbove_image_dyadicCodeVal _) (Set.mem_image_of_mem _ htail),
          dyadicCodeVal_of_zero_true h0]
    · suffices sSup (dyadicCodeVal '' {t | ternaryCodeVal t ≤ 3 * x - 2}) ≤
          2 * sSup (dyadicCodeVal '' {s | ternaryCodeVal s ≤ x}) - 1 by linarith
      refine csSup_le (nonneg_dyadicSup_nonempty (by linarith))
        (Set.forall_mem_image.mpr fun t ht ↦ ?_)
      have hcons : boolConsSeq true t ∈ {s | ternaryCodeVal s ≤ x} := by
        change ternaryCodeVal (boolConsSeq true t) ≤ x
        have hstep : ternaryCodeVal (boolConsSeq true t) = (2 + ternaryCodeVal t) / 3 :=
          ternaryCodeVal_of_zero_true (s := boolConsSeq true t) rfl
        linarith [show ternaryCodeVal t ≤ 3 * x - 2 from ht]
      have hd : dyadicCodeVal (boolConsSeq true t) = (1 + dyadicCodeVal t) / 2 :=
        dyadicCodeVal_of_zero_true (s := boolConsSeq true t) rfl
      linarith [le_csSup (bddAbove_image_dyadicCodeVal _) (Set.mem_image_of_mem _ hcons)]

private lemma preimage_cantorSim₁_Ioc (a b : ℝ) :
    cantorSim₁ ⁻¹' Set.Ioc a b = Set.Ioc (3 * a) (3 * b) := by
  ext x; simp only [Set.mem_preimage, Set.mem_Ioc, cantorSim₁_apply]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma preimage_cantorSim₂_Ioc (a b : ℝ) :
    cantorSim₂ ⁻¹' Set.Ioc a b = Set.Ioc (3 * a - 2) (3 * b - 2) := by
  ext x; simp only [Set.mem_preimage, Set.mem_Ioc, cantorSim₂_apply]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Measure-theoretic self-similarity of the Cantor probability measure:
$P = \frac{1}{2} P \circ T_1^{-1} + \frac{1}{2} P \circ T_2^{-1}$. -/
theorem cantorProbMeasure_self_similar :
    cantorProbMeasure =
      (1 / 2 : ℝ≥0∞) • cantorProbMeasure.map cantorSim₁ +
        (1 / 2 : ℝ≥0∞) • cantorProbMeasure.map cantorSim₂ := by
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_cantorSim₁ measurableSet_Ioc,
    Measure.map_apply measurable_cantorSim₂ measurableSet_Ioc,
    preimage_cantorSim₁_Ioc, preimage_cantorSim₂_Ioc, cantorProbMeasure_def,
    StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc,
    TauCeti.coe_cantorStieltjesFunction]
  have hd₁ : 0 ≤ TauCeti.cantorFunction (3 * b) - TauCeti.cantorFunction (3 * a) :=
    sub_nonneg.mpr (TauCeti.monotone_cantorFunction (by linarith))
  have hd₂ : 0 ≤ TauCeti.cantorFunction (3 * b - 2) - TauCeti.cantorFunction (3 * a - 2) :=
    sub_nonneg.mpr (TauCeti.monotone_cantorFunction (by linarith))
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  rw [one_div, hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hd₁) (mul_nonneg (by norm_num) hd₂),
    cantorFunction_self_similar b, cantorFunction_self_similar a]
  congr 1; ring

private lemma disjoint_cantorWordsOfLen_cons (k : ℕ) :
    Disjoint ((cantorWordsOfLen k).map ⟨List.cons false, List.cons_injective⟩)
      ((cantorWordsOfLen k).map ⟨List.cons true, List.cons_injective⟩) := by
  rw [Finset.disjoint_left]; intro σ h₁ h₂
  rcases Finset.mem_map.mp h₁ with ⟨_, _, hτ₁⟩
  rcases Finset.mem_map.mp h₂ with ⟨_, _, hτ₂⟩
  exact Bool.false_ne_true (List.cons.inj (hτ₁.trans hτ₂.symm)).1
private lemma sum_cantorWordsOfLen_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (F : List Bool → M) :
    ∑ σ ∈ cantorWordsOfLen (k + 1), F σ =
      (∑ τ ∈ cantorWordsOfLen k, F (false :: τ)) + ∑ τ ∈ cantorWordsOfLen k, F (true :: τ) := by
  rw [cantorWordsOfLen_succ, Finset.sum_union (disjoint_cantorWordsOfLen_cons k),
    Finset.sum_map, Finset.sum_map]; rfl

private lemma measure_eq_sum_cantorWordsOfLen_of_self_similar (μ : Measure ℝ)
    (hμ : μ = (1 / 2 : ℝ≥0∞) • μ.map cantorSim₁ + (1 / 2 : ℝ≥0∞) • μ.map cantorSim₂) (k : ℕ) :
    μ = ∑ σ ∈ cantorWordsOfLen k, ((2 : ℝ≥0∞) ^ k)⁻¹ • μ.map (cantorWordMap σ) := by
  induction k with
  | zero =>
    rw [cantorWordsOfLen_zero, Finset.sum_singleton, pow_zero, inv_one, one_smul,
      show cantorWordMap [] = id from funext cantorWordMap_nil, Measure.map_id]
  | succ k ih =>
    ext s hs; rw [sum_apply, sum_cantorWordsOfLen_succ]
    conv_lhs => rw [hμ]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.map_apply measurable_cantorSim₁ hs, Measure.map_apply measurable_cantorSim₂ hs]
    conv_lhs => arg 1; arg 2; rw [ih]
    conv_lhs => arg 2; arg 2; rw [ih]
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    have hpow : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ k)⁻¹ = ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
      rw [pow_succ', ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by norm_num))]
    rw [one_div]; congr 1 <;> refine Finset.sum_congr rfl fun τ _ ↦ ?_
    · rw [hpow, Measure.map_apply (measurable_cantorWordMap τ) (measurable_cantorSim₁ hs),
        Measure.map_apply (measurable_cantorWordMap (false :: τ)) hs]; rfl
    · rw [hpow, Measure.map_apply (measurable_cantorWordMap τ) (measurable_cantorSim₂ hs),
        Measure.map_apply (measurable_cantorWordMap (true :: τ)) hs]; rfl

/-- Iterated self-similarity decomposition of the Cantor probability measure at level $k$:
$P = \sum_{\sigma \in \{0, 1\}^k} 2^{-k} P \circ T_\sigma^{-1}$. -/
theorem cantorProbMeasure_eq_sum_cantorWordsOfLen (k : ℕ) :
    cantorProbMeasure =
      ∑ σ ∈ cantorWordsOfLen k, ((2 : ℝ≥0∞) ^ k)⁻¹ • cantorProbMeasure.map (cantorWordMap σ) :=
  measure_eq_sum_cantorWordsOfLen_of_self_similar cantorProbMeasure cantorProbMeasure_self_similar k

private noncomputable def homeomorphCantorWordMap (σ : List Bool) : ℝ ≃ₜ ℝ where
  toFun := cantorWordMap σ
  invFun := fun y ↦ (y - cantorWordVal (cantorWordToFin σ)) * (3 : ℝ) ^ σ.length
  left_inv := fun x ↦ by
    dsimp only; rw [cantorWordMap_eq_cantorWordVal_add, add_sub_cancel_left,
      div_mul_cancel₀ _ (by positivity)]
  right_inv := fun y ↦ by
    dsimp only; rw [cantorWordMap_eq_cantorWordVal_add, mul_div_cancel_right₀ _ (by positivity),
      add_sub_cancel]
  continuous_toFun := continuous_cantorWordMap σ
  continuous_invFun := (continuous_id.sub continuous_const).mul continuous_const
private lemma isClosedEmbedding_cantorWordMap (σ : List Bool) :
    Topology.IsClosedEmbedding (cantorWordMap σ) := (homeomorphCantorWordMap σ).isClosedEmbedding

private lemma integral_eq_sum_cantorWordsOfLen_of_self_similar (μ : Measure ℝ)
    (hμ : μ = (1 / 2 : ℝ≥0∞) • μ.map cantorSim₁ + (1 / 2 : ℝ≥0∞) • μ.map cantorSim₂) (k : ℕ)
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      ∑ σ ∈ cantorWordsOfLen k, ((2 : ℝ) ^ k)⁻¹ * ∫ x, f (cantorWordMap σ x) ∂μ := by
  have hdecomp := measure_eq_sum_cantorWordsOfLen_of_self_similar μ hμ k
  have hle : ∀ σ ∈ cantorWordsOfLen k, ((2 : ℝ≥0∞) ^ k)⁻¹ • μ.map (cantorWordMap σ) ≤ μ := by
    intro σ hσ; rw [Measure.le_iff]; intro s _
    conv_rhs => rw [hdecomp]
    rw [sum_apply]; exact Finset.single_le_sum
      (f := fun i ↦ (((2 : ℝ≥0∞) ^ k)⁻¹ • μ.map (cantorWordMap i)) s) (fun _ _ ↦ zero_le) hσ
  conv_lhs => rw [hdecomp]
  rw [integral_finsetSum_measure (fun σ hσ ↦ hf.mono_measure (hle σ hσ))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, (isClosedEmbedding_cantorWordMap σ).integral_map]; simp

private lemma inv_two_pow_mul_abs_sum_le (k : ℕ) (h : List Bool → ℝ) {C : ℝ}
    (hC : ∀ σ ∈ cantorWordsOfLen k, |h σ| ≤ C) :
    |((2 : ℝ) ^ k)⁻¹ * ∑ σ ∈ cantorWordsOfLen k, h σ| ≤ C := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum : |∑ σ ∈ cantorWordsOfLen k, h σ| ≤ (2 : ℝ) ^ k * C :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hC).trans_eq (by simp [card_cantorWordsOfLen]))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) C)

private lemma tendsto_integral_cantorWordsOfLen_of_self_similar (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (hμ : μ = (1 / 2 : ℝ≥0∞) • μ.map cantorSim₁ + (1 / 2 : ℝ≥0∞) • μ.map cantorSim₂)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹ * ∑ σ ∈ cantorWordsOfLen k, f (cantorWordMap σ 0))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let c : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ k)⁻¹ * ∑ σ ∈ cantorWordsOfLen k, f (cantorWordMap σ 0)
  let g : ℕ → ℝ → ℝ := fun k x ↦
    ((2 : ℝ) ^ k)⁻¹ * ∑ σ ∈ cantorWordsOfLen k, (f (cantorWordMap σ x) - f (cantorWordMap σ 0))
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦
    continuous_const.mul <| continuous_finsetSum _ fun σ _ ↦
      (f.continuous.comp (continuous_cantorWordMap σ)).sub continuous_const
  have hg_int_eq : ∀ k : ℕ, ∫ x, g k x ∂μ = (∫ x, f x ∂μ) - c k := by
    intro k
    have hfσ : ∀ σ : List Bool, Integrable (fun x ↦ f (cantorWordMap σ x)) μ := fun σ ↦
      BoundedContinuousFunction.integrable μ
        (f.compContinuous ⟨cantorWordMap σ, continuous_cantorWordMap σ⟩)
    change ∫ x, (((2 : ℝ) ^ k)⁻¹ *
      ∑ σ ∈ cantorWordsOfLen k, (f (cantorWordMap σ x) - f (cantorWordMap σ 0))) ∂μ = _
    rw [integral_const_mul,
      integral_finsetSum (f := fun σ x ↦ f (cantorWordMap σ x) - f (cantorWordMap σ 0)) _
        fun σ _ ↦ (hfσ σ).sub (integrable_const _)]
    have hsub : ∑ σ ∈ cantorWordsOfLen k,
          ∫ x, (f (cantorWordMap σ x) - f (cantorWordMap σ 0)) ∂μ =
        (∑ σ ∈ cantorWordsOfLen k, ∫ x, f (cantorWordMap σ x) ∂μ) -
          ∑ σ ∈ cantorWordsOfLen k, f (cantorWordMap σ 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [integral_sub (hfσ σ) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsub, mul_sub, Finset.mul_sum,
      ← integral_eq_sum_cantorWordsOfLen_of_self_similar μ hμ k
        (BoundedContinuousFunction.integrable μ f)]
  have hg_bound : ∀ k : ℕ, ∀ᵐ x ∂μ, ‖g k x‖ ≤ 2 * ‖f‖ := fun k ↦ Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; refine inv_two_pow_mul_abs_sum_le k _ fun σ _ ↦ ?_
    have h₁ := f.norm_coe_le_norm (cantorWordMap σ x)
    have h₂ := f.norm_coe_le_norm (cantorWordMap σ 0)
    rw [Real.norm_eq_abs] at h₁ h₂
    linarith [abs_sub (f (cantorWordMap σ x)) (f (cantorWordMap σ 0))]
  have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ g k x) atTop (𝓝 0) := Eventually.of_forall fun x ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall 0 (1 + |x|)).uniformContinuousOn_of_continuous
        f.continuous.continuousOn) (ε / 2) (half_pos hε)
    have htend : Tendsto (fun k : ℕ ↦ |x| * ((3 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)
          |>.const_mul |x|)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend δ hδ
    refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
    have hdist_k : |x| / (3 : ℝ) ^ k < δ := by
      have hkN := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← div_eq_mul_inv] at hkN
    refine (inv_two_pow_mul_abs_sum_le k _ fun σ hσ ↦ ?_).trans_lt (half_lt_self hε)
    have hlen : σ.length = k := mem_cantorWordsOfLen_iff.mp hσ
    have hpow0 : (0 : ℝ) < (3 : ℝ) ^ σ.length := by positivity
    have hval0 := cantorWordVal_nonneg (cantorWordToFin σ)
    have hval1 : cantorWordVal (cantorWordToFin σ) ≤ 1 := by
      linarith [cantorWordVal_add_inv_pow_le_one (cantorWordToFin σ), inv_nonneg.mpr hpow0.le]
    have hmem0 : cantorWordMap σ 0 ∈ Metric.closedBall (0 : ℝ) (1 + |x|) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, cantorWordMap_eq_cantorWordVal_add,
        zero_div, add_zero, abs_of_nonneg hval0]; linarith [abs_nonneg x]
    have hmemx : cantorWordMap σ x ∈ Metric.closedBall (0 : ℝ) (1 + |x|) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, cantorWordMap_eq_cantorWordVal_add]
      have hdiv_le : |x / (3 : ℝ) ^ σ.length| ≤ |x| := by
        rw [abs_div, abs_of_pos hpow0]
        exact div_le_self (abs_nonneg x) (one_le_pow₀ (by norm_num))
      linarith [abs_add_le (cantorWordVal (cantorWordToFin σ)) (x / (3 : ℝ) ^ σ.length),
        abs_of_nonneg hval0]
    have hd : dist (cantorWordMap σ x) (cantorWordMap σ 0) < δ := by
      rw [Real.dist_eq, cantorWordMap_eq_cantorWordVal_add, cantorWordMap_eq_cantorWordVal_add,
        zero_div, add_zero, add_sub_cancel_left, abs_div, abs_of_pos hpow0, hlen]; exact hdist_k
    exact (Real.dist_eq _ _ ▸ huc_δ (cantorWordMap σ x) hmemx (cantorWordMap σ 0) hmem0 hd).le
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖f‖)
    (fun k ↦ (hg_cont k).aestronglyMeasurable) (integrable_const _) hg_bound hg_lim
  simp only [integral_zero, hg_int_eq] at hdom
  simpa only [sub_sub_cancel, sub_zero] using hdom.const_sub (∫ x, f x ∂μ)

/-- Any Borel probability measure $\mu$ on $\mathbb{R}$ satisfying the Cantor self-similarity
equation $\mu = \frac{1}{2} \mu \circ T_1^{-1} + \frac{1}{2} \mu \circ T_2^{-1}$ equals
`cantorProbMeasure`. -/
theorem eq_cantorProbMeasure_of_self_similar (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ = (1 / 2 : ℝ≥0∞) • μ.map cantorSim₁ + (1 / 2 : ℝ≥0∞) • μ.map cantorSim₂) :
    μ = cantorProbMeasure :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
    tendsto_nhds_unique (tendsto_integral_cantorWordsOfLen_of_self_similar μ hμ f)
      (tendsto_integral_cantorWordsOfLen_of_self_similar cantorProbMeasure
        cantorProbMeasure_self_similar f)

/-- There exists a unique Borel probability measure $\mu$ on $\mathbb{R}$ satisfying
$\mu = \frac{1}{2} \mu \circ T_1^{-1} + \frac{1}{2} \mu \circ T_2^{-1}$. -/
theorem existsUnique_cantorSelfSimilarProbMeasure :
    ∃! μ : Measure ℝ,
      IsProbabilityMeasure μ ∧
        μ = (1 / 2 : ℝ≥0∞) • μ.map cantorSim₁ + (1 / 2 : ℝ≥0∞) • μ.map cantorSim₂ :=
  ⟨cantorProbMeasure, ⟨inferInstance, cantorProbMeasure_self_similar⟩,
    fun μ ⟨hprob, hsim⟩ ↦ @eq_cantorProbMeasure_of_self_similar μ hprob hsim⟩

end SelfSimilarityAndUniqueness

/-! ### Cantor Set Decomposition, Support, Reflection Symmetry, and Cylinder Restriction -/

section CantorSetAndSupport

private lemma preCantorSet_eq_biUnion_cantorBasicInterval (k : ℕ) :
    preCantorSet k = ⋃ σ ∈ cantorWordsOfLen k, cantorBasicInterval σ := by
  induction k with
  | zero => simp [cantorWordsOfLen_zero]
  | succ k ih =>
    rw [preCantorSet_succ, ih, cantorWordsOfLen_succ, Finset.map_eq_image, Finset.map_eq_image,
      Finset.set_biUnion_union, Finset.set_biUnion_finset_image, Finset.set_biUnion_finset_image]
    congr 1
    · rw [Set.image_iUnion₂]
      refine Set.iUnion₂_congr fun τ _ ↦ Set.ext fun x ↦ ?_
      simp only [Function.Embedding.coeFn_mk, cantorBasicInterval_def, Set.mem_image,
        cantorWordMap_cons_false, cantorSim₁_apply]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨cantorWordMap τ t, ⟨t, ht, rfl⟩, rfl⟩
    · rw [Set.image_iUnion₂]
      refine Set.iUnion₂_congr fun τ _ ↦ Set.ext fun x ↦ ?_
      simp only [Function.Embedding.coeFn_mk, cantorBasicInterval_def, Set.mem_image,
        cantorWordMap_cons_true, cantorSim₂_apply]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by ring⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨cantorWordMap τ t, ⟨t, ht, rfl⟩, by ring⟩

/-- Level-$k$ nested basic-interval presentation of the middle-thirds Cantor set indexed over all
$k \in \mathbb{N}$: $C = \bigcap_{k=0}^\infty \bigcup_{\sigma \in \{0, 1\}^k} J_\sigma$. -/
theorem cantorSet_eq_iInter_nat_biUnion_cantorBasicInterval :
    cantorSet = ⋂ k : ℕ, ⋃ σ ∈ cantorWordsOfLen k, cantorBasicInterval σ :=
  Set.iInter_congr preCantorSet_eq_biUnion_cantorBasicInterval

/-- Positive-level nested basic-interval presentation of the middle-thirds Cantor set:
$C = \bigcap_{k=0}^\infty \bigcup_{\sigma \in \{0, 1\}^{k+1}} J_\sigma$. -/
theorem cantorSet_eq_iInter_biUnion_cantorBasicInterval :
    cantorSet = ⋂ k : ℕ, ⋃ σ ∈ cantorWordsOfLen (k + 1), cantorBasicInterval σ := by
  change (⋂ k : ℕ, preCantorSet k) = _
  rw [← preCantorSet_antitone.iInter_nat_add 1]
  exact Set.iInter_congr fun k ↦ preCantorSet_eq_biUnion_cantorBasicInterval (k + 1)

/-- The topological support of the Cantor probability measure is the middle-thirds Cantor set. -/
@[simp, grind =] theorem support_cantorProbMeasure : cantorProbMeasure.support = cantorSet := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed isClosed_cantorSet
      (mem_ae_iff.mpr cantorProbMeasure_compl_cantorSet)) fun x hx ↦ ?_
  rw [Metric.nhds_basis_ball.mem_measureSupport]; intro r hr
  have hr'₀ : 0 < min r 1 := lt_min hr zero_lt_one
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) * (min r 1) ^ cantorDim) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hle := le_cantorMeasure_ball hx hr'₀ ((min_le_right r 1).trans (by norm_num))
  rw [← cantorProbMeasure_def] at hle
  exact (hpos.trans_le hle).trans_le (measure_mono (Metric.ball_subset_ball (min_le_left r 1)))

/-- Reflection invariance of the Cantor probability measure under $x \mapsto 1 - x$. -/
theorem cantorProbMeasure_map_one_sub :
    cantorProbMeasure.map (fun x : ℝ ↦ 1 - x) = cantorProbMeasure := by
  let φ : ℝ → ℝ := fun x ↦ 1 - x
  have hφ : Measurable φ := measurable_const.sub measurable_id
  let ν : Measure ℝ := cantorProbMeasure.map φ
  have hprob : IsProbabilityMeasure ν :=
    { measure_univ := by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
        measure_univ] }
  have hc₁ : cantorSim₁ ∘ φ = φ ∘ cantorSim₂ := by
    funext x; simp only [Function.comp_apply, cantorSim₁_apply, cantorSim₂_apply, φ]; ring
  have hc₂ : cantorSim₂ ∘ φ = φ ∘ cantorSim₁ := by
    funext x; simp only [Function.comp_apply, cantorSim₁_apply, cantorSim₂_apply, φ]; ring
  have hsim : ν = (1 / 2 : ℝ≥0∞) • ν.map cantorSim₁ + (1 / 2 : ℝ≥0∞) • ν.map cantorSim₂ := by
    ext s hs; simp only [ν, add_apply, smul_apply, smul_eq_mul]
    rw [Measure.map_map measurable_cantorSim₁ hφ, Measure.map_map measurable_cantorSim₂ hφ,
      hc₁, hc₂, ← Measure.map_map hφ measurable_cantorSim₂,
      ← Measure.map_map hφ measurable_cantorSim₁,
      Measure.map_apply hφ hs, Measure.map_apply hφ hs, Measure.map_apply hφ hs]
    conv_lhs => rw [cantorProbMeasure_self_similar]
    simp only [add_apply, smul_apply, smul_eq_mul]; exact add_comm _ _
  exact @eq_cantorProbMeasure_of_self_similar ν hprob hsim

/-- Restriction of the Cantor probability measure to a basic interval $J_\sigma$ equals the scaled
pushforward $2^{-|\sigma|} P \circ T_\sigma^{-1}$. -/
theorem cantorProbMeasure_restrict_cantorBasicInterval (σ : List Bool) :
    cantorProbMeasure.restrict (cantorBasicInterval σ) =
      ((2 : ℝ≥0∞) ^ σ.length)⁻¹ • cantorProbMeasure.map (cantorWordMap σ) := by
  have hσ : σ ∈ cantorWordsOfLen σ.length := mem_cantorWordsOfLen_iff.mpr rfl
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_cantorWordMap σ) hs]
  conv_lhs => rw [cantorProbMeasure_eq_sum_cantorWordsOfLen σ.length]
  rw [sum_apply, Finset.sum_eq_single σ]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_cantorWordMap σ)
      (hs.inter (measurableSet_cantorBasicInterval σ))]
    congr 1
    rw [← cantorProbMeasure_inter_cantorSet (cantorWordMap σ ⁻¹' (s ∩ cantorBasicInterval σ)),
      ← cantorProbMeasure_inter_cantorSet (cantorWordMap σ ⁻¹' s)]
    congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, cantorBasicInterval_def]
    exact ⟨fun ⟨hxC, hxs, _⟩ ↦ ⟨hxC, hxs⟩,
      fun ⟨hxC, hxs⟩ ↦ ⟨hxC, hxs, Set.mem_image_of_mem _ (cantorSet_subset_unitInterval hxC)⟩⟩
  · intro τ hτ hne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_cantorWordMap τ)
      (hs.inter (measurableSet_cantorBasicInterval σ))]
    have hempty : cantorSet ∩ (cantorWordMap τ ⁻¹' (s ∩ cantorBasicInterval σ)) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        not_and]
      exact fun hxC _ hxJσ ↦ Set.disjoint_left.mp (disjoint_cantorBasicInterval_of_ne hτ hσ hne)
        (cantorBasicInterval_def τ ▸ Set.mem_image_of_mem _ (cantorSet_subset_unitInterval hxC))
        hxJσ
    rw [← cantorProbMeasure_inter_cantorSet, hempty, measure_empty, mul_zero]
  · exact fun hnot ↦ absurd hσ hnot

end CantorSetAndSupport

/-! ### Integrability and Self-Similar Integration -/

section SelfSimilarIntegration

private lemma cantorProbMeasure_restrict_Icc :
    cantorProbMeasure.restrict (Set.Icc 0 1) = cantorProbMeasure := by
  have h := cantorProbMeasure_restrict_cantorBasicInterval []
  rwa [cantorBasicInterval_nil, List.length_nil, pow_zero, inv_one, one_smul,
    show cantorWordMap [] = id from funext cantorWordMap_nil, Measure.map_id] at h

/-- Every function $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$ is integrable with
respect to `cantorProbMeasure`. -/
theorem integrable_cantorProbMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) : Integrable f cantorProbMeasure := by
  have hint : IntegrableOn f (Set.Icc 0 1) cantorProbMeasure :=
    hf.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, cantorProbMeasure_restrict_Icc] at hint

/-- Every continuous function $f : \mathbb{R} \to \mathbb{R}$ is integrable with respect to
`cantorProbMeasure`. -/
theorem integrable_cantorProbMeasure_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f cantorProbMeasure :=
  integrable_cantorProbMeasure_of_continuousOn hf.continuousOn

/-- Level-$k$ self-similar Lebesgue integration formula for `cantorProbMeasure`: for any Borel
measurable $f : \mathbb{R} \to [0, \infty]$,
$\int^- f \, dP = \sum_{\sigma \in \{0, 1\}^k} 2^{-k} \int^- (f \circ T_\sigma) \, dP$. -/
theorem lintegral_cantorProbMeasure_eq_sum (k : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂cantorProbMeasure =
      ∑ σ ∈ cantorWordsOfLen k,
        ((2 : ℝ≥0∞) ^ k)⁻¹ * ∫⁻ x, f (cantorWordMap σ x) ∂cantorProbMeasure := by
  conv_lhs => rw [cantorProbMeasure_eq_sum_cantorWordsOfLen k]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (measurable_cantorWordMap σ)]

/-- Level-$k$ self-similar Bochner integration formula for `cantorProbMeasure`: for any
$P$-integrable $f : \mathbb{R} \to \mathbb{R}$,
$\int f \, dP = \sum_{\sigma \in \{0, 1\}^k} 2^{-k} \int (f \circ T_\sigma) \, dP$. -/
theorem integral_cantorProbMeasure_eq_sum (k : ℕ) {f : ℝ → ℝ}
    (hf : Integrable f cantorProbMeasure) :
    ∫ x, f x ∂cantorProbMeasure =
      ∑ σ ∈ cantorWordsOfLen k,
        ((2 : ℝ) ^ k)⁻¹ * ∫ x, f (cantorWordMap σ x) ∂cantorProbMeasure :=
  integral_eq_sum_cantorWordsOfLen_of_self_similar cantorProbMeasure
    cantorProbMeasure_self_similar k hf

/-- Set integral over a basic Cantor interval $J_\sigma$: for any function $f$ integrable on
$J_\sigma$ with respect to `cantorProbMeasure`,
$\int_{J_\sigma} f \, dP = 2^{-|\sigma|} \int (f \circ T_\sigma) \, dP$. -/
theorem setIntegral_cantorBasicInterval (σ : List Bool) {f : ℝ → ℝ}
    (hf : IntegrableOn f (cantorBasicInterval σ) cantorProbMeasure) :
    ∫ x in cantorBasicInterval σ, f x ∂cantorProbMeasure =
      ((2 : ℝ) ^ σ.length)⁻¹ * ∫ x, f (cantorWordMap σ x) ∂cantorProbMeasure := by
  rw [IntegrableOn, cantorProbMeasure_restrict_cantorBasicInterval] at hf
  have hf_map : Integrable f (cantorProbMeasure.map (cantorWordMap σ)) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (by finiteness))
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))).mp hf
  rw [cantorProbMeasure_restrict_cantorBasicInterval, integral_smul_measure, smul_eq_mul,
    integral_map (measurable_cantorWordMap σ).aemeasurable hf_map.aestronglyMeasurable]; simp

end SelfSimilarIntegration

/-! ### Moments, Conditional Means, and Basic-Interval Quadratic Distortion -/

section MomentsAndConditionalMeans

/-- The expected value of the Cantor probability distribution is $\int x \, dP(x) = 1/2$. -/
theorem integral_id_cantorProbMeasure : ∫ x, x ∂cantorProbMeasure = 1 / 2 := by
  have hint := integrable_cantorProbMeasure_of_continuous continuous_id
  have h : ∫ x, x ∂cantorProbMeasure = ∫ x, (1 - x) ∂cantorProbMeasure := by
    conv_lhs => rw [← cantorProbMeasure_map_one_sub]
    exact integral_map (by fun_prop) continuous_id.aestronglyMeasurable
  rw [integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ x) (integrable_const _) hint,
    integral_const, probReal_univ, one_smul] at h; linarith

private lemma integral_linear_quad_cantorProbMeasure (a b c : ℝ) :
    ∫ x, (a * x ^ 2 + b * x + c) ∂cantorProbMeasure =
      a * (∫ x, x ^ 2 ∂cantorProbMeasure) + b * (1 / 2) + c := by
  rw [integral_add (f := fun x : ℝ ↦ a * x ^ 2 + b * x) (g := fun _ ↦ c)
      (integrable_cantorProbMeasure_of_continuous (by fun_prop)) (integrable_const _),
    integral_add (f := fun x : ℝ ↦ a * x ^ 2) (g := fun x : ℝ ↦ b * x)
      (integrable_cantorProbMeasure_of_continuous (by fun_prop))
      (integrable_cantorProbMeasure_of_continuous (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_id_cantorProbMeasure, integral_const,
    probReal_univ, one_smul]
private lemma integral_sq_cantorProbMeasure : ∫ x, x ^ 2 ∂cantorProbMeasure = 3 / 8 := by
  have h1 := integral_cantorProbMeasure_eq_sum (f := fun x : ℝ ↦ x ^ 2) 1
    (integrable_cantorProbMeasure_of_continuous (by fun_prop))
  rw [sum_cantorWordsOfLen_succ 0] at h1
  simp only [cantorWordsOfLen_zero, Finset.sum_singleton, pow_one, cantorWordMap_cons_false,
    cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₁_apply, cantorSim₂_apply] at h1
  have hleft : ∫ x, (x / 3) ^ 2 ∂cantorProbMeasure =
      (1 / 9 : ℝ) * ∫ x, x ^ 2 ∂cantorProbMeasure := by
    rw [show (fun x : ℝ ↦ (x / 3) ^ 2) = fun x ↦ (1 / 9 : ℝ) * x ^ 2 + 0 * x + 0 by funext x; ring,
      integral_linear_quad_cantorProbMeasure]; ring
  have hright : ∫ x, (x / 3 + 2 / 3) ^ 2 ∂cantorProbMeasure =
      (1 / 9 : ℝ) * (∫ x, x ^ 2 ∂cantorProbMeasure) + 2 / 3 := by
    rw [show (fun x : ℝ ↦ (x / 3 + 2 / 3) ^ 2) =
        fun x ↦ (1 / 9 : ℝ) * x ^ 2 + (4 / 9 : ℝ) * x + 4 / 9 by funext x; ring,
      integral_linear_quad_cantorProbMeasure]; ring
  rw [hleft, hright] at h1; linarith

/-- The variance of the Cantor probability distribution equals $1/8$. -/
theorem cantorVariance_eq : cantorVariance = 1 / 8 := by
  rw [cantorVariance_def, show (fun x : ℝ ↦ (x - 1 / 2) ^ 2) =
    fun x ↦ 1 * x ^ 2 + (-1) * x + 1 / 4 by funext x; ring,
    integral_linear_quad_cantorProbMeasure, integral_sq_cantorProbMeasure]; ring

/-- Huygens--Steiner shifted second-moment identity for the Cantor distribution: for every
$x_0 \in \mathbb{R}$, $\int (x - x_0)^2 \, dP(x) = V + (x_0 - 1/2)^2$. -/
theorem integral_sub_sq_cantorProbMeasure (x₀ : ℝ) :
    ∫ x, (x - x₀) ^ 2 ∂cantorProbMeasure = cantorVariance + (x₀ - 1 / 2) ^ 2 := by
  rw [show (fun x : ℝ ↦ (x - x₀) ^ 2) = fun x ↦ 1 * x ^ 2 + (-2 * x₀) * x + x₀ ^ 2 by
    funext x; ring, integral_linear_quad_cantorProbMeasure, integral_sq_cantorProbMeasure,
    cantorVariance_eq]; ring

/-- Shifted second-moment formula $\int (x + c)^2 \, dP(x) = 3/8 + c + c^2$ for every
$c \in \mathbb{R}$. -/
theorem integral_add_sq_cantorProbMeasure (c : ℝ) :
    ∫ x, (x + c) ^ 2 ∂cantorProbMeasure = 3 / 8 + c + c ^ 2 := by
  rw [show (fun x : ℝ ↦ (x + c) ^ 2) = fun x ↦ (x - (-c)) ^ 2 by funext x; ring,
    integral_sub_sq_cantorProbMeasure, cantorVariance_eq]; ring

/-- On every basic Cantor interval $J_\sigma$, the conditional mean $a(\sigma)$ equals the
midpoint $T_\sigma(1/2)$. -/
theorem cantorWordMean_eq (σ : List Bool) : cantorWordMean σ = cantorWordMap σ (1 / 2) := by
  have hint1 : Integrable (fun x : ℝ ↦ x) cantorProbMeasure :=
    integrable_cantorProbMeasure_of_continuous continuous_id
  rw [cantorWordMean_def, cantorCondMean_def, cantorProbMeasureReal_cantorBasicInterval,
    setIntegral_cantorBasicInterval σ hint1.integrableOn, inv_inv,
    mul_inv_cancel_left₀ (by positivity)]
  simp only [cantorWordMap_eq_cantorWordVal_add]
  rw [integral_add (f := fun _ ↦ cantorWordVal (cantorWordToFin σ))
    (g := fun x : ℝ ↦ x / (3 : ℝ) ^ σ.length) (integrable_const _) (hint1.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_id_cantorProbMeasure]

/-- Every basic-interval conditional mean $a(\sigma)$ belongs to $J_\sigma$. -/
theorem cantorWordMean_mem_cantorBasicInterval (σ : List Bool) :
    cantorWordMean σ ∈ cantorBasicInterval σ := by
  rw [cantorWordMean_eq, cantorBasicInterval_def]
  exact Set.mem_image_of_mem _ ⟨by norm_num, by norm_num⟩

/-- Every basic-interval conditional mean $a(\sigma)$ lies in $[0, 1]$. -/
theorem cantorWordMean_mem_Icc (σ : List Bool) : cantorWordMean σ ∈ Set.Icc 0 1 :=
  cantorCylinder_subset_Icc _ (cantorBasicInterval_eq_cantorCylinder σ ▸
    cantorWordMean_mem_cantorBasicInterval σ)

/-- The conditional mean map $\sigma \mapsto a(\sigma)$ is injective on words of length $k$. -/
theorem injOn_cantorWordMean_cantorWordsOfLen (k : ℕ) :
    Set.InjOn cantorWordMean (cantorWordsOfLen k) := fun σ hσ τ hτ heq ↦ by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_cantorBasicInterval_of_ne hσ hτ hne)
    (cantorWordMean_mem_cantorBasicInterval σ) (heq ▸ cantorWordMean_mem_cantorBasicInterval τ)

/-- Quadratic set-integral decomposition on a basic Cantor interval $J_\sigma$: for every
$a \in \mathbb{R}$,
$\int_{J_\sigma} (x - a)^2 \, dP(x) = 2^{-|\sigma|} (V / 9^{|\sigma|} + (a(\sigma) - a)^2)$. -/
theorem setIntegral_sub_sq_cantorBasicInterval (σ : List Bool) (a : ℝ) :
    ∫ x in cantorBasicInterval σ, (x - a) ^ 2 ∂cantorProbMeasure =
      ((2 : ℝ) ^ σ.length)⁻¹ *
        (cantorVariance / (9 : ℝ) ^ σ.length + (cantorWordMean σ - a) ^ 2) := by
  rw [setIntegral_cantorBasicInterval σ
    (integrable_cantorProbMeasure_of_continuous (by fun_prop)).integrableOn]; congr 1
  have hpow9 : ((3 : ℝ) ^ σ.length) ^ 2 = (9 : ℝ) ^ σ.length := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  let α : ℝ := 1 / (9 : ℝ) ^ σ.length
  let β : ℝ := (cantorWordMean σ - a) / (3 : ℝ) ^ σ.length
  let γ : ℝ := (cantorWordMean σ - a) ^ 2
  have heq : (fun x : ℝ ↦ (cantorWordMap σ x - a) ^ 2) = fun x ↦
      α * x ^ 2 + (2 * β - α) * x + (α / 4 - β + γ) := by
    funext x
    have hd : cantorWordMap σ x - a =
        (x - 1 / 2) / (3 : ℝ) ^ σ.length + (cantorWordMean σ - a) := by
      rw [cantorWordMean_eq, cantorWordMap_eq_cantorWordVal_add, cantorWordMap_eq_cantorWordVal_add]
      ring
    rw [hd]; simp only [α, β, γ, ← hpow9]; ring
  rw [heq, integral_linear_quad_cantorProbMeasure, integral_sq_cantorProbMeasure, cantorVariance_eq]
  simp only [α, β, γ]; ring

/-- Axis-to-plane squared-distance set-integral decomposition on a basic Cantor interval $J_\sigma$:
for every $p \in \mathbb{R}^2$,
$\int_{J_\sigma} \rho(x, p) \, dP(x) = 2^{-|\sigma|} (V / 9^{|\sigma|} + \rho(a(\sigma), p))$. -/
theorem setIntegral_cantorPlanarSqDist_cantorBasicInterval (σ : List Bool)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in cantorBasicInterval σ, cantorPlanarSqDist x p ∂cantorProbMeasure =
      ((2 : ℝ) ^ σ.length)⁻¹ *
        (cantorVariance / (9 : ℝ) ^ σ.length + cantorPlanarSqDist (cantorWordMean σ) p) := by
  simp only [cantorPlanarSqDist_apply]
  rw [integral_add (f := fun x : ℝ ↦ (x - p 0) ^ 2) (g := fun _ ↦ (p 1) ^ 2)
    (integrable_cantorProbMeasure_of_continuous (by fun_prop)).integrableOn (integrable_const _),
    setIntegral_sub_sq_cantorBasicInterval, setIntegral_const,
    cantorProbMeasureReal_cantorBasicInterval, smul_eq_mul]; ring

end MomentsAndConditionalMeans

/-! ### Scaled Basic-Interval Midpoints and Power Sums -/

section CarlMidpointSums

/-- Recursive finite set $\mathfrak{C}_k \subseteq \mathbb{N}$ of $2^k$ scaled Cantor basic-interval
midpoints $2 \cdot 3^k a(\sigma)$, given by $\mathfrak{C}_0 = \{1\}$ and
$\mathfrak{C}_{k+1} = \mathfrak{C}_k \cup (\mathfrak{C}_k + 4 \cdot 3^k)$. -/
def cantorCarlSet : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => cantorCarlSet k ∪ (cantorCarlSet k).image (· + 4 * 3 ^ k)

/-- Base-case unfolding $\mathfrak{C}_0 = \{1\}$. -/
theorem cantorCarlSet_zero : cantorCarlSet 0 = {1} := rfl

/-- Recursive unfolding
$\mathfrak{C}_{k+1} = \mathfrak{C}_k \cup (\mathfrak{C}_k + 4 \cdot 3^k)$. -/
theorem cantorCarlSet_succ (k : ℕ) :
    cantorCarlSet (k + 1) = cantorCarlSet k ∪ (cantorCarlSet k).image (· + 4 * 3 ^ k) := rfl

private lemma lt_two_mul_three_pow_of_mem_cantorCarlSet {k m : ℕ} (hm : m ∈ cantorCarlSet k) :
    m < 2 * 3 ^ k := by
  induction k generalizing m with
  | zero => rw [cantorCarlSet_zero, Finset.mem_singleton] at hm; omega
  | succ k ih =>
    rw [cantorCarlSet_succ, Finset.mem_union, Finset.mem_image] at hm
    rcases hm with hm | ⟨a, ha, rfl⟩ <;> [have := ih hm; have := ih ha] <;> rw [pow_succ] <;> omega
private lemma disjoint_cantorCarlSet_image (k : ℕ) :
    Disjoint (cantorCarlSet k) ((cantorCarlSet k).image (· + 4 * 3 ^ k)) := by
  rw [Finset.disjoint_left]; intro m hm₁ hm₂
  rcases Finset.mem_image.mp hm₂ with ⟨_, _, rfl⟩
  have := lt_two_mul_three_pow_of_mem_cantorCarlSet hm₁; omega

/-- The scaled midpoint set $\mathfrak{C}_k$ has cardinality $2^k$. -/
@[simp, grind =] theorem card_cantorCarlSet (k : ℕ) : (cantorCarlSet k).card = 2 ^ k := by
  induction k with
  | zero => simp [cantorCarlSet_zero]
  | succ k ih =>
    rw [cantorCarlSet_succ, Finset.card_union_of_disjoint (disjoint_cantorCarlSet_image k),
      Finset.card_image_of_injective _ (add_left_injective (4 * 3 ^ k)), ih]; ring

/-- The image of `cantorWordsOfLen k` under the scaled midpoint map
$\sigma \mapsto 2 \cdot 3^k a(\sigma)$ equals the cast of `cantorCarlSet k` in $\mathbb{R}$. -/
theorem image_scaled_cantorWordMean_eq_cantorCarlSet (k : ℕ) :
    (cantorWordsOfLen k).image (fun σ ↦ 2 * (3 : ℝ) ^ k * cantorWordMean σ) =
      (cantorCarlSet k).image (Nat.cast : ℕ → ℝ) := by
  induction k with
  | zero =>
    rw [cantorWordsOfLen_zero, cantorCarlSet_zero, Finset.image_singleton, Finset.image_singleton,
      cantorWordMean_eq, cantorWordMap_nil]; norm_num
  | succ k ih =>
    rw [cantorWordsOfLen_succ, Finset.map_eq_image, Finset.map_eq_image, Finset.image_union,
      Finset.image_image, Finset.image_image, cantorCarlSet_succ, Finset.image_union]
    congr 1
    · have hfalse : ((fun σ ↦ 2 * (3 : ℝ) ^ (k + 1) * cantorWordMean σ) ∘ List.cons false) =
          fun τ ↦ 2 * (3 : ℝ) ^ k * cantorWordMean τ := by
        funext τ; rw [Function.comp_apply, cantorWordMean_eq, cantorWordMap_cons_false,
          cantorSim₁_apply, ← cantorWordMean_eq, pow_succ]; ring
      simpa only [Function.Embedding.coeFn_mk, hfalse] using ih
    · have htrue : ((fun σ ↦ 2 * (3 : ℝ) ^ (k + 1) * cantorWordMean σ) ∘ List.cons true) =
          (· + 4 * (3 : ℝ) ^ k) ∘ fun τ ↦ 2 * (3 : ℝ) ^ k * cantorWordMean τ := by
        funext τ; rw [Function.comp_apply, Function.comp_apply, cantorWordMean_eq,
          cantorWordMap_cons_true, cantorSim₂_apply, ← cantorWordMean_eq, pow_succ]; ring
      have hcast : ((Nat.cast : ℕ → ℝ) ∘ (· + 4 * 3 ^ k)) =
          (· + 4 * (3 : ℝ) ^ k) ∘ (Nat.cast : ℕ → ℝ) := by funext m; simp
      rw [show (cantorWordsOfLen k).image
            ((fun σ ↦ 2 * (3 : ℝ) ^ (k + 1) * cantorWordMean σ) ∘
              (⟨List.cons true, List.cons_injective⟩ : List Bool ↪ List Bool)) =
            (cantorWordsOfLen k).image
              ((· + 4 * (3 : ℝ) ^ k) ∘ fun τ ↦ 2 * (3 : ℝ) ^ k * cantorWordMean τ) by
          simpa only [Function.Embedding.coeFn_mk] using congrArg (cantorWordsOfLen k).image htrue,
        ← Finset.image_image, ih, Finset.image_image, ← hcast, ← Finset.image_image]

/-- Reindexing any real-valued sum over scaled basic-interval midpoints $2 \cdot 3^k a(\sigma)$ at
level $k$ as a sum over `cantorCarlSet k`. -/
theorem sum_cantorWordsOfLen_scaled_cantorWordMean (k : ℕ) (g : ℝ → ℝ) :
    ∑ σ ∈ cantorWordsOfLen k, g (2 * (3 : ℝ) ^ k * cantorWordMean σ) =
      ∑ m ∈ cantorCarlSet k, g (m : ℝ) := by
  have hinj : Set.InjOn (fun σ ↦ 2 * (3 : ℝ) ^ k * cantorWordMean σ) (cantorWordsOfLen k) :=
    fun σ hσ τ hτ heq ↦ injOn_cantorWordMean_cantorWordsOfLen k hσ hτ
      (mul_left_cancel₀ (by positivity) heq)
  rw [← Finset.sum_image hinj, image_scaled_cantorWordMean_eq_cantorCarlSet,
    Finset.sum_image Nat.cast_injective.injOn]

/-- Exact first power sum of `cantorCarlSet k`: $\sum_{m \in \mathfrak{C}_k} m = 6^k$. -/
theorem sum_cantorCarlSet (k : ℕ) : ∑ m ∈ cantorCarlSet k, m = 6 ^ k := by
  induction k with
  | zero => simp [cantorCarlSet_zero]
  | succ k ih =>
    rw [cantorCarlSet_succ, Finset.sum_union (disjoint_cantorCarlSet_image k),
      Finset.sum_image (add_left_injective (4 * 3 ^ k)).injOn, Finset.sum_add_distrib,
      Finset.sum_const, card_cantorCarlSet, smul_eq_mul, ih,
      show 2 ^ k * (4 * 3 ^ k) = 4 * (2 ^ k * 3 ^ k) by ring, ← Nat.mul_pow, pow_succ]; ring

private lemma two_mul_sum_sq_cantorCarlSet (k : ℕ) :
    2 * ∑ m ∈ cantorCarlSet k, m ^ 2 = 2 ^ k * (3 * 9 ^ k - 1) := by
  induction k with
  | zero => simp [cantorCarlSet_zero]
  | succ k ih =>
    have h9pos : 1 ≤ 3 * 9 ^ k := by have := Nat.one_le_pow k 9 (by omega); omega
    have hstep : ∑ m ∈ cantorCarlSet (k + 1), m ^ 2 = 2 ^ k * (3 * 9 ^ (k + 1) - 1) := by
      rw [cantorCarlSet_succ, Finset.sum_union (disjoint_cantorCarlSet_image k),
        Finset.sum_image (add_left_injective (4 * 3 ^ k)).injOn]
      have hexp : ∑ m ∈ cantorCarlSet k, (m + 4 * 3 ^ k) ^ 2 =
          (∑ m ∈ cantorCarlSet k, m ^ 2) + 8 * 3 ^ k * (∑ m ∈ cantorCarlSet k, m) +
            2 ^ k * (16 * 9 ^ k) := by
        have h39 : (3 ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; rfl
        simp_rw [fun m : ℕ ↦ show (m + 4 * 3 ^ k) ^ 2 = m ^ 2 + 8 * 3 ^ k * m + 16 * 9 ^ k by
          rw [show (m + 4 * 3 ^ k) ^ 2 = m ^ 2 + 8 * 3 ^ k * m + 16 * (3 ^ k) ^ 2 by ring, h39]]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, card_cantorCarlSet, smul_eq_mul]
      rw [hexp, sum_cantorCarlSet, show 8 * 3 ^ k * 6 ^ k = 8 * 2 ^ k * 9 ^ k by
          rw [Nat.mul_pow 2 3 k, Nat.mul_pow 3 3 k]; ring,
        show (∑ x ∈ cantorCarlSet k, x ^ 2) +
          ((∑ m ∈ cantorCarlSet k, m ^ 2) + 8 * 2 ^ k * 9 ^ k + 2 ^ k * (16 * 9 ^ k)) =
          2 * (∑ m ∈ cantorCarlSet k, m ^ 2) + 24 * 2 ^ k * 9 ^ k by ring, ih, pow_succ]
      zify [h9pos, show 1 ≤ 3 * (9 ^ k * 9) by omega]; ring
    rw [hstep, pow_succ']; ring

/-- Exact second power sum of `cantorCarlSet k` in $\mathbb{N}$ for $k \ge 1$:
$\sum_{m \in \mathfrak{C}_k} m^2 = 2^{k-1}(3 \cdot 9^k - 1)$. -/
theorem sum_sq_cantorCarlSet {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ cantorCarlSet k, m ^ 2 = 2 ^ (k - 1) * (3 * 9 ^ k - 1) := by
  have h2 := two_mul_sum_sq_cantorCarlSet k
  rw [show 2 ^ k = 2 * 2 ^ (k - 1) by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ'],
    mul_assoc] at h2
  exact Nat.mul_left_cancel two_pos h2

/-- Exact real-valued second power sum of `cantorCarlSet k` for all $k \in \mathbb{N}$:
$\sum_{m \in \mathfrak{C}_k} m^2 = 2^{k-1}(3 \cdot 9^k - 1)$. -/
theorem sum_sq_cantorCarlSet_real (k : ℕ) :
    ∑ m ∈ cantorCarlSet k, (m : ℝ) ^ 2 = (2 : ℝ) ^ ((k : ℤ) - 1) * (3 * (9 : ℝ) ^ k - 1) := by
  have h9pos : 1 ≤ 3 * 9 ^ k := by have := Nat.one_le_pow k 9 (by omega); omega
  have hnat : ((2 * ∑ m ∈ cantorCarlSet k, m ^ 2 : ℕ) : ℝ) =
      ((2 ^ k * (3 * 9 ^ k - 1) : ℕ) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (two_mul_sum_sq_cantorCarlSet k)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hnat; simp only [Nat.cast_pow] at hnat
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h9pos, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hnat
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one]; linarith

end CarlMidpointSums

end Papers.arxiv_2401_01958
