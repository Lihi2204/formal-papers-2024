module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v2), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2404_10148.Defs
public import Papers.arxiv_2404_10148.Rotation
public import TauCeti.Probability.Distributions.StudentT.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Cosine Similarity Asymptotics, `q = 1` Counterexamples, and Student-$t$ Limit

Formalizes Appendix §A.1 (`propo:cosineSimilairty`(a)), §A.4.1–§A.4.2 (`propo:cosineEqual1`,
`cor:cosineEqual1`, `lemma:T_qB_q`, `thm:asymptoticNormality`), and Main §3.1 (`remark:estimateTN`)
of *Node Similarities under Random Projections: Limits and Pathological Cases*
(`arXiv:2404.10148v2`) under standard Lean axioms.

## Source correspondence & errata
* `paper_appendix.tex`: §A.1 (lines 74–79) and §A.4 (lines 672–815).
* `paper_main_part.tex`: §3.1 (`remark:estimateTN`, lines 473–475).
* Erratum (`propo:cosineEqual1`, `cor:cosineEqual1`): fail literally at `q = 1`; repaired under
  `2 ≤ q`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (chiSquaredMeasure studentTMeasure integral_id_chiSquaredMeasure
  variance_id_chiSquaredMeasure ae_pos_chiSquaredMeasure isProbabilityMeasure_chiSquaredMeasure
  isProbabilityMeasure_studentTMeasure hasLaw_studentT_of_gaussian_chiSquared
  gaussianReal_map_sq gaussianReal_map_const_add_const_mul map_sum_sq_pi_gaussianReal)
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Exact Preservation of `|cos| = 1` (`propo:cosineEqual1` & `cor:cosineEqual1`) -/
section CosineEqualOne

private lemma abs_cosineSimilarity_eq_one_of_fin_one {u v : EuclideanSpace ℝ (Fin 1)}
    (hu : u ≠ 0) (hv : v ≠ 0) : |cosineSimilarity u v| = 1 := by
  have hn (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
    rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  have hnz {z : EuclideanSpace ℝ (Fin 1)} (hz : z ≠ 0) : z 0 ≠ 0 :=
    fun h ↦ hz (by ext i; fin_cases i; exact h)
  rw [cosineSimilarity_def, show ⟪u, v⟫ = u 0 * v 0 by simp [PiLp.inner_apply, mul_comm], hn u,
    hn v, abs_div, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg (u 0)) (abs_nonneg (v 0))),
    div_self (mul_ne_zero (abs_ne_zero.mpr (hnz hu)) (abs_ne_zero.mpr (hnz hv)))]
private lemma measurable_cosineSimilarity_proj {q n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Measurable fun Q : Fin q → Fin n → ℝ ↦ cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y) := by
  simp_rw [cosineSimilarity_def]
  exact ((continuous_fst.inner continuous_snd).measurable.div ((continuous_norm.comp
    continuous_fst).mul (continuous_norm.comp continuous_snd)).measurable).comp
    ((measurable_gaussianProjectionLinearMap x).prodMk (measurable_gaussianProjectionLinearMap y))
private lemma measurableSet_abs_cosineSimilarity_eq_one {q n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) : MeasurableSet {Q : Fin q → Fin n → ℝ | |cosineSimilarity
      (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y)| = 1} :=
  (continuous_abs.measurable.comp (measurable_cosineSimilarity_proj x y))
    (measurableSet_singleton 1)
private lemma ae_gaussianProjectionLinearMap_ne_zero {q n : ℕ} (hq : 0 < q)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∀ᵐ Q ∂jlGaussianMatrixMeasure q n, gaussianProjectionLinearMap Q y ≠ 0 :=
  (ae_ne_zero_of_multivariateGaussian hq (hasLaw_unnormalizedProjLinearMap_unitVec (q := q)
    (norm_unitVec_of_ne_zero hy))).mono fun Q hQ h0 ↦ hQ <| by
    rw [unitVec_def, map_smul, unnormalizedProjLinearMap_eq_smul hq, smul_smul, mul_comm, h0,
      smul_zero]

/-- For `1 ≤ q` and nonzero `x, y` with `|cos(x, y)| = 1`, `cos(R x, R y) = cos(x, y)` a.s. -/
theorem ae_cosineSimilarity_eq_of_abs_eq_one {q n : ℕ} (hq : 1 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) (hρ : |cosineSimilarity x y| = 1) :
    ∀ᵐ Q ∂jlGaussianMatrixMeasure q n, cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y) = cosineSimilarity x y := by
  refine (ae_gaussianProjectionLinearMap_ne_zero hq hy).mono fun Q hQy ↦ ?_
  rcases (abs_eq zero_le_one).mp hρ with h1 | h1
  · obtain ⟨α, hα, rfl⟩ := (cosineSimilarity_eq_one_iff hx hy).mp h1
    rw [h1, map_smul, cosineSimilarity_smul_left_pos hα, cosineSimilarity_self_of_ne_zero hQy]
  · obtain ⟨α, hα, rfl⟩ := (cosineSimilarity_eq_neg_one_iff hx hy).mp h1
    rw [h1, map_neg, map_smul, ← neg_smul, cosineSimilarity_smul_left_neg (neg_lt_zero.mpr hα),
      cosineSimilarity_self_of_ne_zero hQy]

/-- **Counterexample (`propo:cosineEqual1`, `q = 1`)**: for `q = 1`, `n = 2`, `x = e₀`, `y = e₁`,
`cos(x, y) = 0` yet `|cos(R x, R y)| = 1` almost surely. -/
theorem propo_cosineEqual1_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    x ≠ 0 ∧ y ≠ 0 ∧ (∀ᵐ Q ∂jlGaussianMatrixMeasure 1 2, |cosineSimilarity
        (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y)| = 1) ∧
      cosineSimilarity x y = 0 ∧ ¬ ∃ α : ℝ, 0 < α ∧ (x = α • y ∨ x = -(α • y)) := by
  intro x y; have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrArg (fun v : _ ↦ v 0) h
  have hy : y ≠ 0 := fun h ↦ by simpa [y] using congrArg (fun v : _ ↦ v 1) h
  refine ⟨hx, hy, ((ae_gaussianProjectionLinearMap_ne_zero (q := 1) one_pos hx).and
    (ae_gaussianProjectionLinearMap_ne_zero (q := 1) one_pos hy)).mono
    fun _ ⟨hQx, hQy⟩ ↦ abs_cosineSimilarity_eq_one_of_fin_one hQx hQy, by
    rw [cosineSimilarity_def, show ⟪x, y⟫ = 0 by simp [PiLp.inner_apply, x, y], zero_div], ?_⟩
  rintro ⟨α, _, hxy | hxy⟩ <;> exact absurd (congrArg (fun v : _ ↦ v 0) hxy) (by simp [x, y])

/-- Literal universal statement of `propo:cosineEqual1` (`paper_appendix.tex:686-688`) fails at
`q = 1`. -/
theorem propo_cosineEqual1_literal_false : ¬ (∀ q n : ℕ, 1 ≤ q → 1 ≤ n →
    ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 → y ≠ 0 → (∀ᵐ Q ∂jlGaussianMatrixMeasure q n,
      |cosineSimilarity (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y)| = 1) →
    ∃ α : ℝ, 0 < α ∧ (x = α • y ∨ x = -(α • y))) := by
  intro h; obtain ⟨hx, hy, hae, -, hnot⟩ := propo_cosineEqual1_counterexample
  exact hnot (h 1 2 le_rfl (by norm_num) _ _ hx hy hae)

/-- **Counterexample (`cor:cosineEqual1`, `q = 1`)**: `|cos(R x, R y)| = 1` a.s. iff
`|cos(x, y)| = 1` fails at `q = 1`. -/
theorem cor_cosineEqual1_counterexample : ¬ (∀ n : ℕ, 1 ≤ n → ∀ x y : EuclideanSpace ℝ (Fin n),
    x ≠ 0 → y ≠ 0 → ((∀ᵐ Q ∂jlGaussianMatrixMeasure 1 n, |cosineSimilarity
      (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y)| = 1) ↔
      |cosineSimilarity x y| = 1)) := by
  intro h; obtain ⟨hx, hy, hae, hcos, -⟩ := propo_cosineEqual1_counterexample
  have heq := (h 2 (by norm_num) _ _ hx hy).mp hae
  rw [hcos, abs_zero] at heq; exact zero_ne_one heq

/-- For `2 ≤ q` and `x, y ≠ 0` with `|cos(x, y)| < 1`, `ℙ(|cos(Rx, Ry)| = 1) = 0`. -/
theorem measureReal_abs_cosineSimilarity_eq_one_eq_zero {q n : ℕ} (hq : 2 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    (hρ : |cosineSimilarity x y| < 1) : (jlGaussianMatrixMeasure q n).real {Q | |cosineSimilarity
      (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y)| = 1} = 0 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by decide) hq
  have h1ρ : 0 < 1 - cosineSimilarity x y ^ 2 := by nlinarith [abs_lt.mp hρ]
  obtain ⟨hM, -, -, -, -, -, hcos_ae⟩ := representationTheorem hq0 hx hy
  have htail := ((hasLaw_subvecTailNormSq_of_multivariateGaussian hq0 hM).ae_iff (measurableSet_Ioi
    (a := (0 : ℝ))).mem).mpr (ae_pos_chiSquaredMeasure (sub_pos.mpr (by exact_mod_cast hq :
    (1 : ℝ) < q)))
  have hae_lt : ∀ᵐ p ∂extProjMeasure q n, |cosineSimilarity (gaussianProjectionLinearMap p.1 x)
      (gaussianProjectionLinearMap p.1 y)| < 1 :=
    (hcos_ae.and htail).mono fun p ⟨hcos, htail_pos⟩ ↦ by
      rw [cosineSimilarity_gaussianProjectionLinearMap hq0, hcos, ← subvecTailNormSq_def]
      set T := cosineSimilarity x y * ‖rotVecN y p‖ + rotVecM hq0 x y p ⟨0, hq0⟩ *
        √(1 - cosineSimilarity x y ^ 2)
      set B := (1 - cosineSimilarity x y ^ 2) * subvecTailNormSq (rotVecM hq0 x y p)
      have hB : 0 < B := mul_pos h1ρ htail_pos; have hden : 0 < √(T ^ 2 + B) := by positivity
      rw [abs_div, abs_of_pos hden, div_lt_one hden, ← sq_lt_sq₀ (abs_nonneg T) hden.le, sq_abs,
        Real.sq_sqrt (by positivity)]; linarith
  rw [Measure.real, ← (measurePreserving_fst_extProjMeasure q n).measure_preimage
    (measurableSet_abs_cosineSimilarity_eq_one x y).nullMeasurableSet, measure_mono_null
    (fun p hp ↦ by simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢; simp [hp])
    (ae_iff.mp hae_lt), ENNReal.toReal_zero]

/-- **Repaired `propo:cosineEqual1` (`2 ≤ q`, almost-sure form)**. -/
theorem propo_cosineEqual1 {q n : ℕ} (hq : 2 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ᵐ Q ∂jlGaussianMatrixMeasure q n, |cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y)| = 1) : ∃ α : ℝ, 0 < α ∧ (x = α • y ∨ x = -(α • y)) := by
  let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
  have hρ : |cosineSimilarity x y| = 1 :=
    (abs_cosineSimilarity_le_one x y).lt_or_eq.resolve_left fun hlt ↦ by
      have h1 : (jlGaussianMatrixMeasure q n).real {Q | |cosineSimilarity
          (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y)| = 1} = 1 :=
        (measureReal_congr (h.mono fun _ hQ ↦ by simp [hQ])).trans probReal_univ
      linarith [measureReal_abs_cosineSimilarity_eq_one_eq_zero hq hx hy hlt]
  rcases (abs_eq zero_le_one).mp hρ with h1 | h1
  · exact ((cosineSimilarity_eq_one_iff hx hy).mp h1).imp fun _ hα ↦ ⟨hα.1, Or.inl hα.2⟩
  · exact ((cosineSimilarity_eq_neg_one_iff hx hy).mp h1).imp fun _ hα ↦ ⟨hα.1, Or.inr hα.2⟩

/-- **Repaired `propo:cosineEqual1` (`2 ≤ q`, probability-one form)**. -/
theorem propo_cosineEqual1_prob {q n : ℕ} (hq : 2 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (jlGaussianMatrixMeasure q n).real {Q | |cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y)| = 1} = 1) :
    ∃ α : ℝ, 0 < α ∧ (x = α • y ∨ x = -(α • y)) := by
  let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
  refine propo_cosineEqual1 hq hx hy (ae_iff.mpr ((measureReal_eq_zero_iff
    (measure_ne_top _ _)).mp (by rw [← Set.compl_ofPred, probReal_compl_eq_one_sub
    (measurableSet_abs_cosineSimilarity_eq_one x y), h, sub_self])))

/-- **Repaired `cor:cosineEqual1` (`2 ≤ q`)**: `|cos(R x, R y)| = 1` a.s. iff `|cos(x, y)| = 1`. -/
theorem cor_cosineEqual1 {q n : ℕ} (hq : 2 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ᵐ Q ∂jlGaussianMatrixMeasure q n, |cosineSimilarity (gaussianProjectionLinearMap Q x)
      (gaussianProjectionLinearMap Q y)| = 1) ↔ |cosineSimilarity x y| = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (ae_cosineSimilarity_eq_of_abs_eq_one (by omega) hx hy h).mono
    fun _ hQ ↦ by rw [hQ, h]⟩
  obtain ⟨α, hα, rfl | rfl⟩ := propo_cosineEqual1 hq hx hy h
  · rw [(cosineSimilarity_eq_one_iff hx hy).mpr ⟨α, hα, rfl⟩, abs_one]
  · rw [(cosineSimilarity_eq_neg_one_iff hx hy).mpr ⟨α, hα, rfl⟩, abs_neg, abs_one]

end CosineEqualOne

/-! ### 2. Rationalization Identity (`cosT`, `cosB`, and `lemma:T_qB_q`) -/
section LemmaTqBq

/-- Projected-coordinate numerator quantity `T_q = ρ‖N‖ + M₀ √(1 - ρ²)`. -/
noncomputable def cosT {q : ℕ} (hq : 0 < q) (ρ : ℝ) (N M : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2)
lemma cosT_def {q : ℕ} (hq : 0 < q) (ρ : ℝ) (N M : EuclideanSpace ℝ (Fin q)) :
    cosT hq ρ N M = ρ * ‖N‖ + M ⟨0, hq⟩ * √(1 - ρ ^ 2) := by rfl
/-- Tail norm `B_q = ‖M_{2..q}‖` appearing in the denominator of `cos(R x, R y)`. -/
noncomputable def cosB {q : ℕ} (M : EuclideanSpace ℝ (Fin q)) : ℝ :=
  √(∑ j : Fin q, if j.1 = 0 then 0 else (M j) ^ 2)
lemma cosB_def {q : ℕ} (M : EuclideanSpace ℝ (Fin q)) :
    cosB M = √(∑ j : Fin q, if j.1 = 0 then 0 else (M j) ^ 2) := by rfl
lemma cosB_nonneg {q : ℕ} (M : EuclideanSpace ℝ (Fin q)) : 0 ≤ cosB M := Real.sqrt_nonneg _
lemma cosB_sq {q : ℕ} (M : EuclideanSpace ℝ (Fin q)) : cosB M ^ 2 = subvecTailNormSq M := by
  rw [cosB_def, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity),
    subvecTailNormSq_def]
lemma cosB_eq_sqrt_fin_sub_one {q : ℕ} (hq : 0 < q) (M : EuclideanSpace ℝ (Fin q)) :
    cosB M = √(∑ j : Fin (q - 1), (M ⟨j.1 + 1, by omega⟩) ^ 2) := by
  rw [cosB_def, ← subvecTailNormSq_def, subvecTailNormSq_eq_sum_fin_sub_one hq]
private lemma measurable_cosT {q : ℕ} (hq : 0 < q) (ρ : ℝ) : Measurable fun z :
    EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦ cosT hq ρ z.2 z.1 := by
  simp_rw [cosT_def]
  exact (measurable_const.mul (continuous_norm.comp continuous_snd).measurable).add
    (((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) ⟨0, hq⟩).measurable.comp measurable_fst).mul
      measurable_const)
private lemma measurable_cosB {q : ℕ} : Measurable (cosB : EuclideanSpace ℝ (Fin q) → ℝ) :=
  (funext cosB_def : (cosB : EuclideanSpace ℝ (Fin q) → ℝ) = _) ▸
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦ by
      dsimp only; split_ifs; exacts [measurable_const,
        ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).measurable).pow_const 2])

/-- **Algebraic rationalization identity (`lemma:T_qB_q`)**. -/
theorem lemma_T_qB_q_algebra {T B ρ : ℝ} (hden1 : 0 < T ^ 2 + (1 - ρ ^ 2) * B ^ 2)
    (hden2 : T + ρ * √(T ^ 2 + (1 - ρ ^ 2) * B ^ 2) ≠ 0) : T / √(T ^ 2 + (1 - ρ ^ 2) * B ^ 2) - ρ =
      (1 - ρ ^ 2) * ((T ^ 2 - ρ ^ 2 * B ^ 2) / √(T ^ 2 + (1 - ρ ^ 2) * B ^ 2)) *
        (1 / (T + ρ * √(T ^ 2 + (1 - ρ ^ 2) * B ^ 2))) := by
  set S : ℝ := √(T ^ 2 + (1 - ρ ^ 2) * B ^ 2); have hS : S ≠ 0 := (Real.sqrt_pos.mpr hden1).ne'
  have hnum : (T - ρ * S) * (T + ρ * S) = (1 - ρ ^ 2) * (T ^ 2 - ρ ^ 2 * B ^ 2) := by
    rw [show (T - ρ * S) * (T + ρ * S) = T ^ 2 - ρ ^ 2 * S ^ 2 by ring, Real.sq_sqrt hden1.le]
    ring
  calc T / S - ρ = (T - ρ * S) / S := by field_simp [hS]
    _ = ((T - ρ * S) * (T + ρ * S)) / (S * (T + ρ * S)) := by field_simp [hS, hden2]
    _ = (1 - ρ ^ 2) * ((T ^ 2 - ρ ^ 2 * B ^ 2) / S) * (1 / (T + ρ * S)) := by
      rw [hnum]; field_simp [hS, hden2]

private lemma ae_ne_graph_of_indep_gaussian {q : ℕ} (hq0 : 0 < q)
    {f : ℝ × EuclideanSpace ℝ (Fin q) → ℝ} (hf : Measurable f) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)
      ∂((multivariateGaussian 0 1).prod (multivariateGaussian 0 1)),
      p.1 ⟨0, hq0⟩ ≠ f (subvecTailNormSq p.1, p.2) := by
  have hU : Measurable fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦ p.1 ⟨0, hq0⟩ :=
    (PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) ⟨0, hq0⟩).measurable.comp measurable_fst
  have hV : Measurable fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
      (subvecTailNormSq p.1, p.2) := (measurable_subvecTailNormSq.comp measurable_fst).prodMk
    measurable_snd
  let S : Set (ℝ × (ℝ × EuclideanSpace ℝ (Fin q))) := (fun q ↦ q.1 - f q.2) ⁻¹' {0}
  have hS : MeasurableSet S := (measurable_fst.sub (hf.comp measurable_snd))
    (measurableSet_singleton 0)
  rw [ae_iff, show {p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) | ¬ p.1 ⟨0, hq0⟩ ≠
        f (subvecTailNormSq p.1, p.2)} = (fun p ↦ (p.1 ⟨0, hq0⟩, (subvecTailNormSq p.1, p.2)))
        ⁻¹' S by ext p; simp [S, sub_eq_zero], ← Measure.map_apply (hU.prodMk hV) hS,
    (indepFun_head_with_tail_N hq0 HasLaw.id).map_prod_eq_prod_map_map hU.aemeasurable
      hV.aemeasurable,
    (hasLaw_head_of_multivariateGaussian hq0 measurePreserving_fst.hasLaw).map_eq,
    Measure.prod_apply_symm hS]
  let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ by
    simp only [Pi.zero_apply]
    rw [show (fun x ↦ (x, y)) ⁻¹' S = {f y} by ext x; simp [S, sub_eq_zero], measure_singleton])

/-- On `(multivariateGaussian 0 1).prod (multivariateGaussian 0 1)` with `2 ≤ q` and `|ρ| < 1`,
both denominators in `lemma:T_qB_q` are almost surely nonzero. -/
theorem lemma_T_qB_q_ae_ne_zero {q : ℕ} (hq : 2 ≤ q) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)
      ∂((multivariateGaussian 0 1).prod (multivariateGaussian 0 1)),
      0 < cosT (by omega : 0 < q) ρ p.2 p.1 ^ 2 + (1 - ρ ^ 2) * cosB p.1 ^ 2 ∧
      cosT (by omega : 0 < q) ρ p.2 p.1 +
        ρ * √(cosT (by omega : 0 < q) ρ p.2 p.1 ^ 2 + (1 - ρ ^ 2) * cosB p.1 ^ 2) ≠ 0 := by
  have hq0 : 0 < q := lt_of_lt_of_le (by decide) hq
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hm (c : ℝ) : Measurable fun t : ℝ × EuclideanSpace ℝ (Fin q) ↦
      (c * √t.1 - ρ * ‖t.2‖) / √(1 - ρ ^ 2) :=
    (((measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_fst)).sub
      (measurable_const.mul (continuous_norm.comp continuous_snd).measurable))).div_const _
  refine ((((hasLaw_subvecTailNormSq_of_multivariateGaussian hq0
    measurePreserving_fst.hasLaw).ae_iff (measurableSet_Ioi (a := (0 : ℝ))).mem).mpr
    (ae_pos_chiSquaredMeasure (sub_pos.mpr (by exact_mod_cast hq : (1 : ℝ) < q)))).and
    ((ae_ne_graph_of_indep_gaussian hq0 (hm ρ)).and
    (ae_ne_graph_of_indep_gaussian hq0 (hm (-ρ))))).mono fun p ⟨hpos, hp1, hp2⟩ ↦ ?_
  have hden1 : 0 < cosT hq0 ρ p.2 p.1 ^ 2 + (1 - ρ ^ 2) * cosB p.1 ^ 2 := by
    rw [cosB_sq]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1ρ hpos)
  refine ⟨hden1, fun hzero ↦ ?_⟩
  set T := cosT hq0 ρ p.2 p.1; set B := cosB p.1
  have hT_sq : T ^ 2 = ρ ^ 2 * (T ^ 2 + (1 - ρ ^ 2) * B ^ 2) := (congrArg (· ^ 2)
    (eq_neg_of_add_eq_zero_left hzero)).trans (by rw [neg_sq, mul_pow, Real.sq_sqrt hden1.le])
  have hfac : (1 - ρ ^ 2) * ((T - ρ * B) * (T + ρ * B)) = 0 := by nlinarith
  have hB_eq : B = √(subvecTailNormSq p.1) := by dsimp [B]; rw [cosB_def, subvecTailNormSq_def]
  have hT_def : T = ρ * ‖p.2‖ + p.1 ⟨0, hq0⟩ * √(1 - ρ ^ 2) := cosT_def hq0 ρ p.2 p.1
  rcases (mul_eq_zero.mp hfac).resolve_left h1ρ.ne' |> mul_eq_zero.mp with h | h <;>
    [apply hp1; apply hp2] <;> (rw [← hB_eq, eq_div_iff (Real.sqrt_pos.mpr h1ρ).ne']; linarith)

/-- **Rationalization identity (`lemma:T_qB_q`)** on `extProjMeasure q n`. -/
theorem lemma_T_qB_q {q n : ℕ} (hq : 1 ≤ q) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let ρ := cosineSimilarity x y
    let T := fun p ↦ cosT (by omega : 0 < q) ρ (rotVecN y p) (rotVecM (by omega : 0 < q) x y p)
    let B := fun p ↦ cosB (rotVecM (by omega : 0 < q) x y p)
    ∀ᵐ p ∂extProjMeasure q n, 0 < T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2 ∧
      T p + ρ * √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2) ≠ 0 ∧
      cosineSimilarity (gaussianProjectionLinearMap p.1 x)
          (gaussianProjectionLinearMap p.1 y) - ρ =
        (1 - ρ ^ 2) * ((T p ^ 2 - ρ ^ 2 * B p ^ 2) / √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2)) *
          (1 / (T p + ρ * √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2))) := by
  intro ρ T B; have hq0 : 0 < q := hq
  obtain ⟨-, hN, -, hpair, -, -, hcos_ae⟩ := representationTheorem hq0 hx hy
  rcases (abs_cosineSimilarity_le_one x y).eq_or_lt with hρ_eq | hρ_lt
  · have h1ρ : 1 - ρ ^ 2 = 0 := by rw [← sq_abs ρ, hρ_eq]; norm_num
    have hρ_ne : ρ ≠ 0 := fun h ↦ by
      rw [show cosineSimilarity x y = 0 from h, abs_zero] at hρ_eq
      exact zero_ne_one hρ_eq
    refine (hcos_ae.and (ae_ne_zero_of_multivariateGaussian hq0 hN)).mono fun p ⟨hcos, hN0⟩ ↦ ?_
    have hNp : 0 < ‖rotVecN y (q := q) p‖ := norm_pos_iff.mpr hN0
    have hTp : T p = ρ * ‖rotVecN y (q := q) p‖ := by simp [T, cosT_def, h1ρ]
    have hden_eq : T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2 = ‖rotVecN y (q := q) p‖ ^ 2 := by
      rw [hTp, h1ρ, zero_mul, add_zero, mul_pow, ← sq_abs ρ, hρ_eq, one_pow, one_mul]
    have hden1 : 0 < T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2 := hden_eq ▸ sq_pos_of_pos hNp
    have hsqrt : √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2) = ‖rotVecN y (q := q) p‖ := by
      rw [hden_eq, Real.sqrt_sq hNp.le]
    have hden2 : T p + ρ * √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2) ≠ 0 := by
      rw [hsqrt, hTp, show ρ * ‖rotVecN y (q := q) p‖ + ρ * ‖rotVecN y (q := q) p‖ =
          2 * ρ * ‖rotVecN y (q := q) p‖ by ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hρ_ne) hNp.ne'
    refine ⟨hden1, hden2, ?_⟩
    rw [show cosineSimilarity (gaussianProjectionLinearMap p.1 x)
        (gaussianProjectionLinearMap p.1 y) = T p / √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2) by
      rw [cosineSimilarity_gaussianProjectionLinearMap hq0, hcos, ← subvecTailNormSq_def,
        ← cosB_sq]
      rfl]
    exact lemma_T_qB_q_algebra hden1 hden2
  · by_cases hq2 : 2 ≤ q
    · have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) ↦
          cosT hq0 ρ z.2 z.1 ^ 2 + (1 - ρ ^ 2) * cosB z.1 ^ 2 :=
        ((measurable_cosT hq0 ρ).pow_const 2).add
          (measurable_const.mul ((measurable_cosB.comp measurable_fst).pow_const 2))
      have hS : MeasurableSet {z : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) |
          0 < cosT hq0 ρ z.2 z.1 ^ 2 + (1 - ρ ^ 2) * cosB z.1 ^ 2 ∧
          cosT hq0 ρ z.2 z.1 + ρ * √(cosT hq0 ρ z.2 z.1 ^ 2 + (1 - ρ ^ 2) * cosB z.1 ^ 2) ≠ 0} :=
        (measurableSet_lt measurable_const hm1).inter (((measurable_cosT hq0 ρ).add
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp hm1)))
          (measurableSet_singleton 0)).compl
      refine (hcos_ae.and ((hpair.ae_iff hS.mem).mpr (lemma_T_qB_q_ae_ne_zero hq2 hρ_lt))).mono
        fun p ⟨hcos, hden1, hden2⟩ ↦ ⟨hden1, hden2, ?_⟩
      rw [show cosineSimilarity (gaussianProjectionLinearMap p.1 x)
          (gaussianProjectionLinearMap p.1 y) = T p / √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2) by
        rw [cosineSimilarity_gaussianProjectionLinearMap hq0, hcos, ← subvecTailNormSq_def,
          ← cosB_sq]
        rfl]
      exact lemma_T_qB_q_algebra hden1 hden2
    · obtain rfl : q = 1 := by omega
      have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ_lt]
      have hsqrt1ρ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1ρ
      have hm0 : Measurable fun t : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          -(ρ * ‖t.2‖) / √(1 - ρ ^ 2) :=
        ((measurable_const.mul (continuous_norm.comp continuous_snd).measurable).neg).div_const _
      have hS₁ : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
          cosT hq0 ρ z.2 z.1 ≠ 0} := ((measurable_cosT hq0 ρ) (measurableSet_singleton 0)).compl
      have hT_ae : ∀ᵐ p ∂extProjMeasure 1 n, T p ≠ 0 := (hpair.ae_iff hS₁.mem).mpr
        ((ae_ne_graph_of_indep_gaussian hq0 hm0).mono fun z hz hT0 ↦ hz <|
          (eq_div_iff hsqrt1ρ.ne').mpr (by linarith [cosT_def hq0 ρ z.2 z.1 ▸ hT0]))
      refine (hcos_ae.and hT_ae).mono fun p ⟨hcos, hT0⟩ ↦ ?_
      have hBp : B p = 0 := by simp [B, cosB_def]
      have hden1 : 0 < T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2 := by
        rw [hBp, zero_pow two_ne_zero, mul_zero, add_zero]; exact sq_pos_of_ne_zero hT0
      have hden2 : T p + ρ * √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2) ≠ 0 := by
        rw [hBp, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
        rcases lt_or_gt_of_ne hT0 with hlt | hgt
        · rw [abs_of_neg hlt]; intro h; nlinarith [abs_lt.mp hρ_lt]
        · rw [abs_of_pos hgt]; intro h; nlinarith [abs_lt.mp hρ_lt]
      refine ⟨hden1, hden2, ?_⟩
      rw [show cosineSimilarity (gaussianProjectionLinearMap p.1 x)
          (gaussianProjectionLinearMap p.1 y) = T p / √(T p ^ 2 + (1 - ρ ^ 2) * B p ^ 2) by
        rw [cosineSimilarity_gaussianProjectionLinearMap hq0, hcos, ← subvecTailNormSq_def,
          ← cosB_sq]
        rfl]
      exact lemma_T_qB_q_algebra hden1 hden2

end LemmaTqBq

/-! ### 3. Asymptotic Normality (`thm:asymptoticNormality` & `propo:cosineSimilairty`(a)) -/
section AsymptoticNormalityCosine

private abbrev CltSpace : Type := Fin 3 × ℕ → ℝ
private noncomputable abbrev cltMeasure : Measure CltSpace :=
  Measure.infinitePi fun _ : Fin 3 × ℕ ↦ gaussianReal (0 : ℝ) 1
private noncomputable def cltVec (j : ℕ) (ω : CltSpace) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ω (0, j) ^ 2, ω (1, j) ^ 2, ω (2, j)]
private noncomputable def cltColEquiv : (Fin 3 × ℕ → ℝ) ≃ᵐ (ℕ → Fin 3 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodComm (Fin 3) ℕ)).trans
    (MeasurableEquiv.curry ℕ (Fin 3) ℝ)
private noncomputable def cltPhi (v : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 0 ^ 2, v 1 ^ 2, v 2]
private lemma hasLaw_cltCoord (k : Fin 3) (j : ℕ) : HasLaw (fun ω : CltSpace ↦ ω (k, j))
    (gaussianReal 0 1) cltMeasure :=
  ⟨(measurable_pi_apply (k, j)).aemeasurable, Measure.infinitePi_map_eval _ (k, j)⟩
private lemma hasLaw_cltCoord_sq (k : Fin 3) (j : ℕ) : HasLaw (fun ω : CltSpace ↦ ω (k, j) ^ 2)
    (chiSquaredMeasure 1) cltMeasure :=
  (⟨(continuous_pow 2).measurable.aemeasurable, gaussianReal_map_sq⟩ :
    HasLaw (fun x : ℝ ↦ x ^ 2) _ (gaussianReal 0 1)).comp (hasLaw_cltCoord k j)
private lemma map_cltColEquiv : cltMeasure.map cltColEquiv = Measure.infinitePi
    fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin 3 ↦ gaussianReal (0 : ℝ) 1 := by
  rw [show (cltColEquiv : CltSpace → _) = (MeasurableEquiv.curry ℕ (Fin 3) ℝ) ∘
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodComm (Fin 3) ℕ)) from rfl,
    ← Measure.map_map (MeasurableEquiv.curry ℕ (Fin 3) ℝ).measurable
      (MeasurableEquiv.piCongrLeft _ _).measurable, Measure.infinitePi_map_piCongrLeft
      (fun _ : ℕ × Fin 3 ↦ gaussianReal (0 : ℝ) 1) (Equiv.prodComm (Fin 3) ℕ)]
  exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 3) ↦ gaussianReal (0 : ℝ) 1)
private lemma measurable_cltPhi : Measurable cltPhi := (PiLp.continuous_toLp 2 _).measurable.comp
  (measurable_pi_iff.mpr fun k ↦ by
    fin_cases k <;> first | exact (measurable_pi_apply _).pow_const 2 | exact measurable_pi_apply 2)
private lemma iIndepFun_cltVec : iIndepFun cltVec cltMeasure :=
  ((iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_pi_apply _)).mpr <| by
    change cltMeasure.map cltColEquiv = _; rw [map_cltColEquiv]
    refine congrArg Measure.infinitePi (funext fun j ↦ ?_)
    change _ = Measure.map ((fun u : ℕ → Fin 3 → ℝ ↦ u j) ∘ cltColEquiv) cltMeasure
    rw [← Measure.map_map (measurable_pi_apply j) cltColEquiv.measurable, map_cltColEquiv,
      Measure.infinitePi_map_eval]).comp (fun _ ↦ cltPhi) (fun _ ↦ measurable_cltPhi)
private lemma hasLaw_cltVec (j : ℕ) : HasLaw (cltVec j) ((Measure.infinitePi fun _ : Fin 3 ↦
    gaussianReal (0 : ℝ) 1).map cltPhi) cltMeasure :=
  (⟨measurable_cltPhi.aemeasurable, rfl⟩ : HasLaw cltPhi _ _).comp ((⟨(measurable_pi_apply j)
    |>.aemeasurable, Measure.infinitePi_map_eval _ j⟩ : HasLaw (fun u : ℕ → Fin 3 → ℝ ↦ u j) _ _)
    |>.comp ⟨cltColEquiv.measurable.aemeasurable, map_cltColEquiv⟩)
private lemma memLp_cltCoord_sq (k : Fin 3) (j : ℕ) : MemLp (fun ω : CltSpace ↦ ω (k, j) ^ 2) 2
    cltMeasure := by
  let _ := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact (hasLaw_cltCoord_sq k j).memLp (memLp_two_of_variance_ne_zero aestronglyMeasurable_id
    (by rw [variance_id_chiSquaredMeasure zero_le_one]; norm_num))
private lemma memLp_cltVec_zero : MemLp (cltVec 0) 2 cltMeasure := by
  rw [memLp_two_iff_integrable_sq_norm (hasLaw_cltVec 0).aemeasurable.aestronglyMeasurable,
    show (fun ω : CltSpace ↦ ‖cltVec 0 ω‖ ^ 2) = fun ω ↦ (ω (0, 0) ^ 2) ^ 2 + (ω (1, 0) ^ 2) ^ 2 +
      ω (2, 0) ^ 2 by ext ω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [cltVec,
      Real.norm_eq_abs]]
  exact ((memLp_cltCoord_sq 0 0).integrable_sq.add (memLp_cltCoord_sq 1 0).integrable_sq).add
    ((hasLaw_cltCoord 2 0).memLp (memLp_id_gaussianReal 2)).integrable_sq
private lemma integral_cltVec_zero : ∫ ω, cltVec 0 ω ∂cltMeasure = WithLp.toLp 2 ![1, 1, 0] := by
  ext i; rw [show (∫ ω, cltVec 0 ω ∂cltMeasure) i = (EuclideanSpace.proj (𝕜 := ℝ) i)
    (∫ ω, cltVec 0 ω ∂cltMeasure) from rfl, ← (EuclideanSpace.proj (𝕜 := ℝ) i)
    |>.integral_comp_comm (memLp_cltVec_zero.integrable one_le_two)]
  fin_cases i
  · exact (hasLaw_cltCoord_sq 0 0).integral_eq.trans (integral_id_chiSquaredMeasure zero_le_one)
  · exact (hasLaw_cltCoord_sq 1 0).integral_eq.trans (integral_id_chiSquaredMeasure zero_le_one)
  · exact (hasLaw_cltCoord 2 0).integral_eq.trans integral_id_gaussianReal
private lemma covMatrix_cltVec_zero : TauCeti.covMatrix (cltMeasure.map (cltVec 0)) =
    Matrix.diagonal ![2, 2, 1] := by
  have hind := iIndepFun_infinitePi (P := fun _ : Fin 3 × ℕ ↦ gaussianReal (0 : ℝ) 1)
    fun _ ↦ measurable_id
  have hvar {f : CltSpace → ℝ} {ν : Measure ℝ} (hf : Measurable f)
      (hl : HasLaw f ν cltMeasure) : covariance f f cltMeasure = Var[id; ν] := by
    rw [covariance_self hf.aemeasurable, ← variance_id_map hf.aemeasurable, hl.map_eq]
  have hzero {a b : Fin 3} (hab : a ≠ b) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
      (ha : MemLp (fun ω : CltSpace ↦ f (ω (a, 0))) 2 cltMeasure)
      (hb : MemLp (fun ω : CltSpace ↦ g (ω (b, 0))) 2 cltMeasure) :
      covariance (fun ω ↦ f (ω (a, 0))) (fun ω ↦ g (ω (b, 0))) cltMeasure = 0 :=
    ((hind.indepFun (by simpa using hab)).comp hf hg).covariance_eq_zero ha hb
  have h2 := (hasLaw_cltCoord 2 0).memLp (memLp_id_gaussianReal 2)
  have hsq (k : Fin 3) := memLp_cltCoord_sq k 0
  have hp2 : Measurable (fun x : ℝ ↦ x ^ 2) := (continuous_pow 2).measurable
  ext a b; rw [covMatrix_map_apply memLp_cltVec_zero a b]
  fin_cases a <;> fin_cases b <;> simp only [cltVec, Matrix.diagonal_apply_eq] <;> first
    | exact (hvar ((measurable_pi_apply _).pow_const 2) (hasLaw_cltCoord_sq _ 0)).trans
        (by rw [variance_id_chiSquaredMeasure zero_le_one]; norm_num)
    | exact (hvar (measurable_pi_apply _) (hasLaw_cltCoord 2 0)).trans
        (by rw [variance_id_gaussianReal]; norm_num)
    | exact hzero (by decide) hp2 hp2 (hsq _) (hsq _)
    | exact hzero (by decide) hp2 measurable_id (hsq _) h2
    | exact hzero (by decide) measurable_id hp2 h2 (hsq _)
private noncomputable def cltEstimator (q : ℕ) (ω : CltSpace) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, ω (0, j) ^ 2, (q : ℝ)⁻¹ *
    ∑ j ∈ Finset.range (q - 1), ω (1, j) ^ 2, (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, ω (2, j)]
private lemma measurable_cltEstimator (q : ℕ) : Measurable (cltEstimator q) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
    fin_cases k <;> exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ by
      first | exact (measurable_pi_apply (_, j)).pow_const 2 | exact measurable_pi_apply (2, j)))
private lemma sqrt_mul_inv_nat {q : ℕ} (hq : 0 < q) : √(q : ℝ) * (q : ℝ)⁻¹ = (√(q : ℝ))⁻¹ := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [show (q : ℝ)⁻¹ = (√(q : ℝ) * √(q : ℝ))⁻¹ by rw [Real.mul_self_sqrt hqR.le],
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hqR), one_mul]
private lemma tendstoInDistribution_cltEstimator :
    TendstoInDistribution (fun (q : ℕ) (ω : CltSpace) ↦ √(q : ℝ) • (cltEstimator q ω -
      WithLp.toLp 2 ![1, 1, 0])) atTop (id : EuclideanSpace ℝ (Fin 3) → _) (fun _ ↦ cltMeasure)
      (multivariateGaussian 0 (Matrix.diagonal ![2, 2, 1])) := by
  let θ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let Y : ℕ → CltSpace → EuclideanSpace ℝ (Fin 3) := fun q ω ↦
    (q : ℝ)⁻¹ • ∑ j ∈ Finset.range q, cltVec j ω
  have hclt_base : TendstoInDistribution (fun (q : ℕ) (ω : CltSpace) ↦ √(q : ℝ) • (Y q ω - θ))
      atTop (id : EuclideanSpace ℝ (Fin 3) → _) (fun _ ↦ cltMeasure)
      (multivariateGaussian 0 (Matrix.diagonal ![2, 2, 1])) := by
    have h0 := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian (P := cltMeasure)
      (P' := multivariateGaussian 0 (TauCeti.covMatrix (cltMeasure.map (cltVec 0)))) (Z := id)
      iIndepFun_cltVec (fun j ↦ (hasLaw_cltVec j).identDistrib (hasLaw_cltVec 0))
      memLp_cltVec_zero HasLaw.id
    rw [integral_cltVec_zero, covMatrix_cltVec_zero] at h0
    rwa [show (fun (q : ℕ) (ω : CltSpace) ↦ (√(q : ℝ))⁻¹ • (∑ j ∈ Finset.range q, cltVec j ω -
        (q : ℝ) • θ)) = fun (q : ℕ) (ω : CltSpace) ↦ √(q : ℝ) • (Y q ω - θ) by
      ext q ω i; rcases Nat.eq_zero_or_pos q with rfl | hq; · simp [Y]
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      simp only [Y, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [hqR.ne']
      rw [Real.sq_sqrt hqR.le]] at h0
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_base (fun q ↦ ((measurable_const_smul
    (√(q : ℝ))).comp ((measurable_cltEstimator q).sub measurable_const)).aemeasurable) fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_atTop_zero.comp
    (Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)
  have hdist (ω : CltSpace) : dist (√(q : ℝ) • (cltEstimator q ω - θ))
      (√(q : ℝ) • (Y q ω - θ)) = (√(q : ℝ))⁻¹ * ω (1, q - 1) ^ 2 := by
    have h1 : (cltEstimator q ω - Y q ω) 1 = -((q : ℝ)⁻¹ * ω (1, q - 1) ^ 2) := by
      simp only [cltEstimator, Y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, show ∑ j ∈
        Finset.range q, cltVec j ω = ∑ j ∈ Finset.range (q - 1 + 1), cltVec j ω by
        rw [Nat.sub_add_cancel hq], Finset.sum_range_succ]; simp [cltVec]; ring
    have h02 : (cltEstimator q ω - Y q ω) 0 = 0 ∧ (cltEstimator q ω - Y q ω) 2 = 0 := by
      simp [cltEstimator, Y, cltVec]
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, h02.1, h02.2, h1]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity :
      0 ≤ (q : ℝ)⁻¹ * ω (1, q - 1) ^ 2), ← mul_assoc, sqrt_mul_inv_nat hq]
  rw [show {ω : CltSpace | ε ≤ dist (√(q : ℝ) • (cltEstimator q ω - θ)) (√(q : ℝ) • (Y q ω - θ))} =
      {ω | ε * √(q : ℝ) ≤ ω (1, q - 1) ^ 2} by
    ext ω; simp only [Set.mem_ofPred_eq, hdist ω]
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq))).trans (by rw [mul_comm])]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := cltMeasure) (f := fun ω : CltSpace ↦
    ω (1, q - 1) ^ 2) (ae_of_all _ fun _ ↦ sq_nonneg _) ((memLp_cltCoord_sq 1 (q - 1)).integrable
    one_le_two) (ε * √(q : ℝ))
  rw [(hasLaw_cltCoord_sq 1 (q - 1)).integral_eq,
    integral_id_chiSquaredMeasure zero_le_one] at hmarkov
  exact ((le_div_iff₀' (by positivity)).mpr hmarkov).trans_eq (one_div _)
private noncomputable def cosDeltaMap (ρ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ρ * √(z 0) + √(1 - ρ ^ 2) * z 2) / √((ρ * √(z 0) + √(1 - ρ ^ 2) * z 2) ^ 2 + (1 - ρ ^ 2) * z 1)
private noncomputable def cosDeltaGrad (ρ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ρ * (1 - ρ ^ 2) / 2, -(ρ * (1 - ρ ^ 2) / 2), (1 - ρ ^ 2) * √(1 - ρ ^ 2)]
private lemma measurable_cosDeltaMap (ρ : ℝ) : Measurable (cosDeltaMap ρ) :=
  have ha : Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦ ρ * √(z 0) + √(1 - ρ ^ 2) * z 2 :=
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (PiLp.continuous_apply 2 _ 0).measurable)).add
      (measurable_const.mul (PiLp.continuous_apply 2 _ 2).measurable)
  ha.div (Real.continuous_sqrt.measurable.comp
    ((ha.pow_const 2).add (measurable_const.mul (PiLp.continuous_apply 2 _ 1).measurable)))
private lemma hasFDerivAt_cosDeltaMap {ρ : ℝ} :
    HasFDerivAt (cosDeltaMap ρ) (innerSL ℝ (cosDeltaGrad ρ)) (WithLp.toLp 2 ![1, 1, 0]) := by
  let θ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let p (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp0 : p 0 θ = 1 := rfl; have hp1 : p 1 θ = 1 := rfl; have hp2 : p 2 θ = 0 := rfl
  have ha := (((p 0).hasFDerivAt.sqrt (by rw [hp0]; exact one_ne_zero)).const_mul ρ).fun_add
    ((p 2).hasFDerivAt.const_mul (√(1 - ρ ^ 2)))
  have ha_at : ρ * √(p 0 θ) + √(1 - ρ ^ 2) * p 2 θ = ρ := by rw [hp0, hp2]; simp
  have hb := (ha.pow 2).fun_add ((p 1).hasFDerivAt.const_mul (1 - ρ ^ 2))
  have hb_at : (ρ * √(p 0 θ) + √(1 - ρ ^ 2) * p 2 θ) ^ 2 + (1 - ρ ^ 2) * p 1 θ = 1 := by
    rw [ha_at, hp1]; ring
  have hinv := (hasFDerivAt_inv (by rw [hb_at, Real.sqrt_one]; exact one_ne_zero)).comp θ
    (hb.sqrt (by rw [hb_at]; exact one_ne_zero))
  refine ((show (fun z ↦ (ρ * √(p 0 z) + √(1 - ρ ^ 2) * p 2 z) * (√((ρ * √(p 0 z) +
      √(1 - ρ ^ 2) * p 2 z) ^ 2 + (1 - ρ ^ 2) * p 1 z))⁻¹) = cosDeltaMap ρ by
    ext z; simp [cosDeltaMap, p, div_eq_mul_inv]) ▸ (ha.fun_mul hinv)).congr_fderiv ?_; ext h
  have hh (i : Fin 3) : p i h = h i := rfl; have hg0 : cosDeltaGrad ρ 0 = ρ * (1 - ρ ^ 2) / 2 := rfl
  have hg1 : cosDeltaGrad ρ 1 = -(ρ * (1 - ρ ^ 2) / 2) := rfl
  have hg2 : cosDeltaGrad ρ 2 = (1 - ρ ^ 2) * √(1 - ρ ^ 2) := rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hh, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, hg0, hg1, hg2]
  rw [hb_at, ha_at, hp0, Real.sqrt_one]; ring

private lemma hasLaw_cltEstimator_triple {q : ℕ} (hq : 2 ≤ q) :
    HasLaw (fun ω : CltSpace ↦ ((cltEstimator q ω 2, cltEstimator q ω 1), cltEstimator q ω 0))
      (((gaussianReal 0 ((q : ℝ)⁻¹).toNNReal).prod ((chiSquaredMeasure ((q : ℝ) - 1)).map
        ((q : ℝ)⁻¹ * ·))).prod ((chiSquaredMeasure (q : ℝ)).map ((q : ℝ)⁻¹ * ·))) cltMeasure := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfin (m : ℕ) (k : Fin 3) : iIndepFun (fun (j : Fin m) (ω : CltSpace) ↦ ω (k, j.1))
      cltMeasure :=
    (iIndepFun_infinitePi fun _ ↦ measurable_id).precomp fun _ _ h ↦ Fin.ext (by simpa using h)
  have hlaw_sum_sq (m : ℕ) (k : Fin 3) : HasLaw (fun ω : CltSpace ↦ ∑ j ∈ Finset.range m,
      ω (k, j) ^ 2) (chiSquaredMeasure (m : ℝ)) cltMeasure := by
    rw [show (fun ω : CltSpace ↦ ∑ j ∈ Finset.range m, ω (k, j) ^ 2) = (fun y : Fin m → ℝ ↦
        ∑ j : Fin m, y j ^ 2) ∘ (fun ω (j : Fin m) ↦ ω (k, j.1)) by
      ext ω; exact (Fin.sum_univ_eq_sum_range (fun j ↦ ω (k, j) ^ 2) m).symm]
    exact (⟨(Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const
      2).aemeasurable, by
      simpa [Fintype.card_fin] using map_sum_sq_pi_gaussianReal (ι := Fin m) 1⟩ : HasLaw
      (fun y : Fin m → ℝ ↦ ∑ j : Fin m, y j ^ 2) _ _).comp
      ((hfin m k).hasLaw_pi fun j ↦ hasLaw_cltCoord k j.1)
  have hlaw_W : HasLaw (fun ω : CltSpace ↦ cltEstimator q ω 2)
      (gaussianReal 0 ((q : ℝ)⁻¹).toNNReal) cltMeasure := by
    have hsum := (hfin q 2).hasLaw_sum_gaussianReal fun j ↦ hasLaw_cltCoord 2 j.1
    simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one] at hsum
    rw [show (fun ω : CltSpace ↦ cltEstimator q ω 2) = ((q : ℝ)⁻¹ * ·) ∘ (fun ω ↦
        ∑ j : Fin q, ω (2, j.1)) by ext ω; dsimp only [Function.comp_apply]; change
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, _ = _; rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω (2, j)) q]]
    refine (⟨(measurable_const_mul _).aemeasurable, ?_⟩ : HasLaw ((q : ℝ)⁻¹ * ·) (gaussianReal 0
      ((q : ℝ)⁻¹).toNNReal) _).comp hsum
    rw [show ((q : ℝ)⁻¹ * ·) = fun x ↦ 0 + (q : ℝ)⁻¹ * x by ext; ring,
      gaussianReal_map_const_add_const_mul, mul_zero, zero_add]
    congr 1; apply NNReal.coe_injective; push_cast
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hqR.le)]; field_simp [hqR.ne']
  have hind_rows : iIndepFun (fun (k : Fin 3) (ω : CltSpace) (j : ℕ) ↦ ω (k, j)) cltMeasure := by
    have hmc := Measure.infinitePi_map_curry (fun (_ : Fin 3) (_ : ℕ) ↦ gaussianReal (0 : ℝ) 1)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_pi_apply _)]
    change cltMeasure.map (MeasurableEquiv.curry (Fin 3) ℕ ℝ) = _; rw [hmc]
    exact congrArg Measure.infinitePi (funext fun k ↦ ((⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval _ k⟩ : HasLaw (fun u : Fin 3 → ℕ → ℝ ↦ u k) _ _).comp
      ⟨(MeasurableEquiv.curry (Fin 3) ℕ ℝ).measurable.aemeasurable, hmc⟩).map_eq.symm)
  have hind_est : iIndepFun (fun (k : Fin 3) (ω : CltSpace) ↦ cltEstimator q ω k) cltMeasure := by
    let φ : Fin 3 → (ℕ → ℝ) → ℝ := fun k x ↦ if k.1 = 0 then (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
      x j ^ 2 else if k.1 = 1 then (q : ℝ)⁻¹ * ∑ j ∈ Finset.range (q - 1), x j ^ 2 else
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, x j
    rw [show (fun (k : Fin 3) (ω : CltSpace) ↦ cltEstimator q ω k) = (fun k ↦ φ k ∘ fun ω j ↦
      ω (k, j)) by ext k ω; fin_cases k <;> rfl]
    exact hind_rows.comp φ fun k ↦ by
      fin_cases k <;> (dsimp only [φ]; split_ifs) <;> exact measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ by
          first | exact (measurable_pi_apply j).pow_const 2 | exact measurable_pi_apply j)
  exact (hind_est.indepFun_prodMk (fun k ↦ (PiLp.continuous_apply 2 _ k).measurable.comp
      (measurable_cltEstimator q)) 2 1 0 (by decide) (by decide)).hasLaw_prod
    ((hind_est.indepFun (by decide : (2 : Fin 3) ≠ 1)).hasLaw_prod hlaw_W ((show ((q - 1 : ℕ) : ℝ)
      = (q : ℝ) - 1 by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ q)) ▸ (⟨(measurable_const_mul
      _).aemeasurable, rfl⟩ : HasLaw ((q : ℝ)⁻¹ * ·) _ _).comp (hlaw_sum_sq (q - 1) 1)))
    ((⟨(measurable_const_mul _).aemeasurable, rfl⟩ : HasLaw ((q : ℝ)⁻¹ * ·) _ _).comp
      (hlaw_sum_sq q 0))
private lemma hasLaw_extProj_triple {q n : ℕ} (hq : 2 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) : let hq0 : 0 < q := by omega
    HasLaw (fun p ↦ ((rotVecM hq0 x y p ⟨0, hq0⟩ / √(q : ℝ),
      subvecTailNormSq (rotVecM hq0 x y p) / (q : ℝ)), ‖rotVecN (q := q) y p‖ ^ 2 / (q : ℝ)))
      (((gaussianReal 0 ((q : ℝ)⁻¹).toNNReal).prod ((chiSquaredMeasure ((q : ℝ) - 1)).map
        ((q : ℝ)⁻¹ * ·))).prod ((chiSquaredMeasure (q : ℝ)).map ((q : ℝ)⁻¹ * ·)))
      (extProjMeasure q n) := by
  intro hq0; have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  obtain ⟨-, -, -, hpair, -, -, -⟩ := representationTheorem hq0 hx hy
  have hlaw_W : HasLaw (fun x : ℝ ↦ x / √(q : ℝ)) (gaussianReal 0 ((q : ℝ)⁻¹).toNNReal)
      (gaussianReal 0 1) := ⟨(measurable_id.div_const _).aemeasurable, by
    rw [show (fun x : ℝ ↦ x / √(q : ℝ)) = fun x ↦ 0 + (√(q : ℝ))⁻¹ * x by ext; ring,
      gaussianReal_map_const_add_const_mul, mul_zero, zero_add, mul_one]
    congr 1; apply NNReal.coe_injective; push_cast
    rw [inv_pow, Real.sq_sqrt hqR.le, Real.coe_toNNReal _ (inv_nonneg.mpr hqR.le)]⟩
  have hdiv_chi (m : ℝ) : HasLaw (fun x : ℝ ↦ x / (q : ℝ))
      ((chiSquaredMeasure m).map ((q : ℝ)⁻¹ * ·)) (chiSquaredMeasure m) :=
    ⟨(measurable_id.div_const _).aemeasurable, by congr 1; ext x; ring⟩
  let _ := isProbabilityMeasure_chiSquaredMeasure (sub_nonneg.mpr (Nat.one_le_cast.mpr hq0))
  let _ := isProbabilityMeasure_chiSquaredMeasure hqR.le
  exact (((hlaw_W.measurePreserving (measurable_id.div_const _)).prod ((hdiv_chi ((q : ℝ) -
    1)).measurePreserving (measurable_id.div_const _))).prod (((hdiv_chi (q : ℝ)).comp
    (hasLaw_norm_sq_of_multivariateGaussian HasLaw.id)).measurePreserving
    ((continuous_norm.pow 2).measurable.div_const _)) |>.hasLaw).comp
    (hasLaw_head_subvecTailNormSq_prod_of_prod hq0 hpair)

/-- **Asymptotic normality (`thm:asymptoticNormality`)**: `cos(R x, R y) ~ᵃ N(ρ, (1 - ρ²)² / q)`
for all nonzero `x, y : EuclideanSpace ℝ (Fin n)`. -/
theorem thm_asymptoticNormality {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    AsymptoticallyNormal (fun (q : ℕ) (Q : Fin q → Fin n → ℝ) ↦
        cosineSimilarity (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y))
      (fun q ↦ jlGaussianMatrixMeasure q n) (cosineSimilarity x y)
      ((1 - cosineSimilarity x y ^ 2) ^ 2) := by
  set ρ := cosineSimilarity x y
  have hmeas_q (q : ℕ) : Measurable fun Q : Fin q → Fin n → ℝ ↦ √(q : ℝ) * (cosineSimilarity
      (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y) - ρ) :=
    measurable_const.mul ((measurable_cosineSimilarity_proj x y).sub measurable_const)
  rw [asymptoticallyNormal_def]
  rcases (abs_cosineSimilarity_le_one x y).lt_or_eq with hρ_lt | hρ_eq
  · have hS_psd : (Matrix.diagonal (![2, 2, 1] : Fin 3 → ℝ)).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun k ↦ by fin_cases k <;> norm_num)
    have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ_lt]
    have hcov : (cosDeltaGrad ρ).ofLp ⬝ᵥ (Matrix.diagonal (![2, 2, 1] : Fin 3 → ℝ)).mulVec
        (cosDeltaGrad ρ).ofLp = (1 - ρ ^ 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, cosDeltaGrad,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      calc _ = ρ ^ 2 * (1 - ρ ^ 2) ^ 2 + (1 - ρ ^ 2) ^ 2 * (√(1 - ρ ^ 2)) ^ 2 := by ring
        _ = (1 - ρ ^ 2) ^ 2 := by rw [Real.sq_sqrt h1ρ]; ring
    have hcov_nn : (⟨(cosDeltaGrad ρ).ofLp ⬝ᵥ (Matrix.diagonal (![2, 2, 1] : Fin 3 → ℝ)).mulVec
        (cosDeltaGrad ρ).ofLp, hS_psd.dotProduct_mulVec_nonneg _⟩ : ℝ≥0) =
        ((1 - ρ ^ 2) ^ 2).toNNReal :=
      NNReal.coe_injective (by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hcov)
    have hdelta : TendstoInDistribution
        (fun (q : ℕ) (ω : CltSpace) ↦ √(q : ℝ) * (cosDeltaMap ρ (cltEstimator q ω) - ρ))
        atTop (id : ℝ → ℝ) (fun _ ↦ cltMeasure) (gaussianReal 0 ((1 - ρ ^ 2) ^ 2).toNNReal) := by
      have h0 := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
        (P'' := gaussianReal 0 ((1 - ρ ^ 2) ^ 2).toNNReal) (W := id) hS_psd
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        tendstoInDistribution_cltEstimator HasLaw.id (fun q ↦ ((measurable_cosDeltaMap ρ).comp
          (measurable_cltEstimator q)).aemeasurable) hasFDerivAt_cosDeltaMap (hcov_nn ▸ HasLaw.id)
      rwa [show cosDeltaMap ρ (WithLp.toLp 2 ![1, 1, 0]) = ρ by simp [cosDeltaMap]] at h0
    refine ⟨fun q ↦ (hmeas_q q).aemeasurable, aemeasurable_id,
      hdelta.tendsto.congr' (eventually_atTop.mpr ⟨2, fun q hq ↦ ?_⟩)⟩
    apply ProbabilityMeasure.toMeasure_injective
    have hq0 : 0 < q := lt_of_lt_of_le (by decide) hq
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
    let φ : ((ℝ × ℝ) × ℝ) → ℝ :=
      fun t ↦ √(q : ℝ) * (cosDeltaMap ρ (WithLp.toLp 2 ![t.2, t.1.2, t.1.1]) - ρ)
    have hφ_meas : Measurable φ := measurable_const.mul (((measurable_cosDeltaMap ρ).comp
      ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
        fin_cases k <;> [exact measurable_snd; exact measurable_snd.comp measurable_fst;
          exact measurable_fst.comp measurable_fst]))).sub measurable_const)
    obtain ⟨-, -, -, -, -, -, hcos_ae⟩ := representationTheorem hq0 hx hy
    have hae_eq : (fun p ↦ √(q : ℝ) * (cosineSimilarity (gaussianProjectionLinearMap p.1 x)
        (gaussianProjectionLinearMap p.1 y) - ρ)) =ᵐ[extProjMeasure q n] (φ ∘ fun p ↦
        ((rotVecM hq0 x y p ⟨0, hq0⟩ / √(q : ℝ), subvecTailNormSq (rotVecM hq0 x y p) / (q : ℝ)),
          ‖rotVecN (q := q) y p‖ ^ 2 / (q : ℝ))) := hcos_ae.mono fun p hcos ↦ by
      dsimp only [Function.comp_apply, φ, cosDeltaMap]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [cosineSimilarity_gaussianProjectionLinearMap hq0, hcos, ← subvecTailNormSq_def]
      set Nn := ‖rotVecN (q := q) y p‖; set M0 := rotVecM hq0 x y p ⟨0, hq0⟩
      set S := ρ * Nn + M0 * √(1 - ρ ^ 2)
      set B := (1 - ρ ^ 2) * subvecTailNormSq (rotVecM hq0 x y p)
      have hB_nn : 0 ≤ B := mul_nonneg h1ρ (subvecTailNormSq_nonneg _)
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        show ρ * (Nn / √(q : ℝ)) + √(1 - ρ ^ 2) * (M0 / √(q : ℝ)) = S / √(q : ℝ) by ring,
        mul_div_assoc', show √((S / √(q : ℝ)) ^ 2 + B / (q : ℝ)) = √(S ^ 2 + B) / √(q : ℝ) by
          rw [div_pow, Real.sq_sqrt hqR.le, ← add_div, Real.sqrt_div (by positivity)],
        div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hqR).ne']
    have hcomp : (fun ω : CltSpace ↦ √(q : ℝ) * (cosDeltaMap ρ (cltEstimator q ω) - ρ)) =
        φ ∘ fun ω ↦ ((cltEstimator q ω 2, cltEstimator q ω 1), cltEstimator q ω 0) := by
      ext ω; dsimp [φ]; congr 2
    simp only [ProbabilityMeasure.coe_mk]
    rw [hcomp, ((⟨hφ_meas.aemeasurable, rfl⟩ : HasLaw φ _ _).comp
        (hasLaw_cltEstimator_triple hq)).map_eq, ← ((⟨hφ_meas.aemeasurable, rfl⟩ :
        HasLaw φ _ _).comp (hasLaw_extProj_triple hq hx hy)).map_eq,
      ← (measurePreserving_fst_extProjMeasure q n).map_eq,
      Measure.map_map (hmeas_q q) measurable_fst]
    exact (Measure.map_congr hae_eq).symm
  · have hvar0 : ((1 - ρ ^ 2) ^ 2).toNNReal = 0 := by
      simp [show 1 - ρ ^ 2 = 0 by rw [← sq_abs ρ, hρ_eq]; norm_num]
    refine ⟨fun q ↦ (hmeas_q q).aemeasurable, aemeasurable_id,
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩)⟩
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
    rw [hvar0, gaussianReal_zero_var]; let _ := isProbabilityMeasure_jlGaussianMatrixMeasure q n
    rw [Measure.map_congr (g := fun _ ↦ (0 : ℝ)) ((ae_cosineSimilarity_eq_of_abs_eq_one hq hx hy
      hρ_eq).mono fun Q hQ ↦ by simp [ρ, hQ]), Measure.map_const, measure_univ, one_smul]

/-- **Indexed-family CLT (`propo:cosineSimilairty`(a), `paper_appendix.tex:74-79`)**. -/
theorem propo_cosineSimilarity_clt {n k : ℕ}
    (p : Fin k → EuclideanSpace ℝ (Fin n)) (hp : ∀ m, p m ≠ 0) (i j : Fin k) :
    AsymptoticallyNormal (fun (q : ℕ) (Q : Fin q → Fin n → ℝ) ↦ cosineSimilarity
      (gaussianProjectionLinearMap Q (p i)) (gaussianProjectionLinearMap Q (p j)))
      (fun q ↦ jlGaussianMatrixMeasure q n) (cosineSimilarity (p i) (p j))
      ((1 - cosineSimilarity (p i) (p j) ^ 2) ^ 2) := thm_asymptoticNormality (hp i) (hp j)

end AsymptoticNormalityCosine

/-! ### 4. Gaussian Limit of Student's $t$-Distribution (`remark:estimateTN`) -/
section StudentTLimit

private lemma abs_sqrt_sub_one_le_abs_sub_one (u : ℝ) : |√u - 1| ≤ |u - 1| := by
  rcases le_or_gt u 0 with hu | hu
  · rw [Real.sqrt_eq_zero'.mpr hu, zero_sub, abs_neg, abs_one]
    exact (le_trans (by linarith) (le_abs_self (1 - u))).trans_eq (abs_sub_comm 1 u)
  · have hmul : |√u - 1| * (√u + 1) = |u - 1| := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ √u + 1), ← abs_mul,
        show (√u - 1) * (√u + 1) = √u ^ 2 - 1 by ring, Real.sq_sqrt hu.le]
    exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg u])).trans_eq hmul

/-- **Normal approximation of Student's `t`-distribution (`remark:estimateTN`,
`paper_main_part.tex:473-475`)**: `studentTMeasure (q + 1) →ᵈ N(0, 1)`. -/
theorem remark_estimateTN :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ ℝ) _ _ _ _ _ (fun _ : ℕ ↦ (id : ℝ → ℝ)) atTop
      (id : ℝ → ℝ) (fun q : ℕ ↦ studentTMeasure ((q + 1 : ℕ) : ℝ))
      (fun q ↦ isProbabilityMeasure_studentTMeasure (by positivity))
      (gaussianReal 0 1) inferInstance := by
  let P : (q : ℕ) → Measure (ℝ × ℝ) :=
    fun q ↦ (gaussianReal 0 1).prod (chiSquaredMeasure ((q + 1 : ℕ) : ℝ))
  let _ (q : ℕ) := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (q + 1))
  let s : (q : ℕ) → (ℝ × ℝ) → ℝ := fun q p ↦ √(p.2 / ((q + 1 : ℕ) : ℝ))
  have hX_law (q : ℕ) : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal 0 1) (P q) :=
    measurePreserving_fst.hasLaw
  have heq_X (q : ℕ) : (⟨(P q).map Prod.fst, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective ((hX_law q).map_eq.trans Measure.map_id.symm)
  have hX_tend : TendstoInDistribution (fun _ (p : ℝ × ℝ) ↦ p.1) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 1) :=
    ⟨fun q ↦ (hX_law q).aemeasurable, aemeasurable_id, tendsto_const_nhds.congr fun q ↦
      (heq_X q).symm⟩
  have hsc (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun q : ℕ ↦ (P q).real {p | ε ≤ |s q p - 1|}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun q : ℕ ↦ 2 / (((q + 1 : ℕ) : ℝ) * ε ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const (sq_pos_of_pos hε)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ measureReal_nonneg) fun q ↦ ?_
    let m : ℝ := ((q + 1 : ℕ) : ℝ); have hm : 0 < m := by positivity
    have hS_meas : MeasurableSet {v : ℝ | m * ε ≤ |v - m|} := measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
    have hcheb := meas_ge_le_variance_div_sq (memLp_two_of_variance_ne_zero aestronglyMeasurable_id
      (by rw [variance_id_chiSquaredMeasure hm.le]; positivity)) (mul_pos hm hε)
    simp only [id_eq] at hcheb
    rw [integral_id_chiSquaredMeasure hm.le, variance_id_chiSquaredMeasure hm.le] at hcheb
    have hmono : (P q).real {p : ℝ × ℝ | ε ≤ |s q p - 1|} ≤
        (chiSquaredMeasure m).real {v : ℝ | m * ε ≤ |v - m|} := by
      rw [← (measurePreserving_snd (μ := gaussianReal 0 1)).measureReal_preimage
        hS_meas.nullMeasurableSet]
      refine measureReal_mono (fun p hp ↦ ?_) (measure_ne_top _ _)
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hp ⊢
      exact (mul_le_mul_of_nonneg_left (hp.trans (abs_sqrt_sub_one_le_abs_sub_one _))
        hm.le).trans_eq (by rw [show p.2 - m = m * (p.2 / m - 1) by field_simp [hm.ne'],
          abs_mul, abs_of_pos hm])
    refine hmono.trans ((ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb).trans_eq ?_)
    dsimp only [m]; field_simp [hm.ne', hε.ne']
  have hdiv := tendstoInDistribution_div_gaussianReal_std (c := 1) zero_lt_one hX_tend
    ((by ext; norm_num : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1) ▸
      HasLaw.id (μ := gaussianReal 0 1)) (HasLaw.id (μ := gaussianReal 0 1))
    (fun q ↦ (Real.continuous_sqrt.measurable.comp (measurable_snd.div_const _)).aemeasurable) hsc
  have hlaw_t (q : ℕ) : HasLaw (fun p : ℝ × ℝ ↦ p.1 / s q p) (studentTMeasure ((q + 1 : ℕ) : ℝ))
      (P q) := hasLaw_studentT_of_gaussian_chiSquared (by positivity)
    (indepFun_prod measurable_id measurable_id) (hX_law q) measurePreserving_snd.hasLaw
  let _ (q : ℕ) := isProbabilityMeasure_studentTMeasure (Nat.cast_pos.mpr (Nat.succ_pos q))
  have heq_t (q : ℕ) : (⟨(P q).map (fun p : ℝ × ℝ ↦ p.1 / s q p), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(studentTMeasure ((q + 1 : ℕ) : ℝ)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective ((hlaw_t q).map_eq.trans Measure.map_id.symm)
  exact ⟨fun _ ↦ measurable_id.aemeasurable, aemeasurable_id, hdiv.tendsto.congr heq_t⟩

/-- `ProbabilityMeasure` weak-convergence form of `remark_estimateTN`. -/
theorem remark_estimateTN_probabilityMeasure : Tendsto (β := ProbabilityMeasure ℝ) (fun q : ℕ ↦
      ⟨studentTMeasure ((q + 1 : ℕ) : ℝ), isProbabilityMeasure_studentTMeasure (by positivity)⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  let _ (q : ℕ) := isProbabilityMeasure_studentTMeasure (Nat.cast_pos.mpr (Nat.succ_pos q))
  simpa only [Measure.map_id] using remark_estimateTN.tendsto

end StudentTLimit

end Papers.arxiv_2404_10148
