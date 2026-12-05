module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v1), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_17263.UplinkTraining
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Gaussian Laws and Independence for Uplink Pilot Channel Estimation

Exact proper complex Gaussian laws and joint mutual independence for `despreadNoise`, MMSE
channel estimates `gHat`, estimation errors `gTilde`, and stacked strong-UE normalized matrix
`normalizedEstimateMatrix` under `uplinkPilotMeasure` (`arXiv:2404.17263v1`, Section II-A).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### Section 1: Laws and Independence of Fading Vectors and Despread Pilot Noise -/

private lemma measurable_mul_right {N τt K : ℕ} (Φ : Matrix (Fin τt) (Fin K) ℂ) :
    Measurable (fun X : Matrix (Fin N) (Fin τt) ℂ ↦ X * Φ) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ by
    simpa only [Matrix.mul_apply] using
      Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.mul_const _

private lemma hasLaw_mul_right_std {N τt K : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) :
    HasLaw (fun X : Matrix (Fin N) (Fin τt) ℂ ↦ X * Φ)
      (stdComplexGaussianMatrix N K) (stdComplexGaussianMatrix N τt) :=
  ⟨(measurable_mul_right Φ).aemeasurable, by
    simpa [stdComplexGaussianMatrix_def, hΦ] using map_mul_right_complexGaussianMatrix
      N τt K (0 : Matrix (Fin N) (Fin τt) ℂ) Matrix.PosDef.one.posSemidef Φ⟩

/-- Each small-scale Rayleigh fading vector `smallScaleFading · m k` has law `CN(0, I_N)`. -/
theorem hasLaw_smallScaleFading {M K τt N : ℕ} (m : Fin M) (k : Fin K) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ smallScaleFading ω m k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) (uplinkPilotMeasure M K τt N) := by
  rw [uplinkPilotMeasure_def, show (fun ω : UplinkPilotSpace M K τt N ↦ smallScaleFading ω m k) =
    fun ω ↦ (ω m).1 k from funext fun ω ↦ smallScaleFading_def ω m k]
  set μAP := (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
    (stdComplexGaussianMatrix N τt)
  exact ((measurePreserving_eval _ k).comp
    (measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin M ↦ μAP) m))).hasLaw

/-- Under `Φᴴ * Φ = 1`, `despreadNoise Φ · m` has law `CN(0, I_N ⊗ I_K)`. -/
theorem hasLaw_despreadNoise {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (m : Fin M) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ despreadNoise Φ ω m)
      (stdComplexGaussianMatrix N K) (uplinkPilotMeasure M K τt N) := by
  rw [uplinkPilotMeasure_def, show (fun ω : UplinkPilotSpace M K τt N ↦ despreadNoise Φ ω m) =
    fun ω ↦ (ω m).2 * Φ from funext fun ω ↦ despreadNoise_def Φ ω m]
  set μAP := (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
    (stdComplexGaussianMatrix N τt)
  exact (hasLaw_mul_right_std hΦ).comp
    (measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin M ↦ μAP) m)).hasLaw

private noncomputable def colsMeasurableEquiv (N K : ℕ) :
    Matrix (Fin N) (Fin K) ℂ ≃ᵐ (Fin K → Fin N → ℂ) where
  toFun X k n := X n k; invFun q := Matrix.of fun n k ↦ q k n
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _ _; rfl
  measurable_toFun := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  measurable_invFun :=
    Measurable.of_eval_matrix _ fun n k ↦ (measurable_pi_apply n).comp (measurable_pi_apply k)

private lemma map_star_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ (-1 : ℝ)))
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    ext a b; rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;> by_cases hij : i = j <;> simp [hij]
  have hmap := map_affine_multivariateGaussian (complexToRealEuclidean ι (0 : ι → ℂ))
    ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2
      Matrix.PosDef.one.posSemidef) D 0
  simp only [map_zero, add_zero, hDcov] at hmap
  have hcomp : (fun z : ι → ℂ ↦ star z) ∘ (complexToRealEuclidean ι).symm =
      (complexToRealEuclidean ι).symm ∘ D.toEuclideanLin := by
    funext x; apply (complexToRealEuclidean ι).injective; ext k
    rcases k with i | i <;> simp [D, Matrix.mulVec_diagonal]
  have hm1 : Measurable (fun z : ι → ℂ ↦ star z) :=
    Measurable.of_eval fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  rw [properComplexGaussianMeasure_def, Measure.map_map hm1 (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [map_zero] at hmap ⊢; rw [hmap]

private lemma map_vec_stdComplexGaussianMatrix (N K : ℕ) :
    (stdComplexGaussianMatrix N K).map
        (fun X : Matrix (Fin N) (Fin K) ℂ ↦ fun p : Fin N × Fin K ↦ X p.1 p.2) =
      properComplexGaussianMeasure (0 : Fin N × Fin K → ℂ) 1 := by
  have hm1 : Measurable (fun z : Fin N × Fin K → ℂ ↦ star z) :=
    Measurable.of_eval fun p ↦ continuous_star.measurable.comp (measurable_pi_apply p)
  have hm2 : Measurable (fun X : Matrix (Fin N) (Fin K) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun ⟨_, _⟩ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  rw [show (fun X : Matrix (Fin N) (Fin K) ℂ ↦ fun p : Fin N × Fin K ↦ X p.1 p.2) =
      (fun z : Fin N × Fin K → ℂ ↦ star z) ∘ (fun X : Matrix (Fin N) (Fin K) ℂ ↦ (Xᴴ).vec)
      from funext fun X ↦ by ext ⟨n, k⟩; simp,
    ← Measure.map_map hm1 hm2, map_vec_conjTranspose_stdComplexGaussianMatrix,
    map_star_properComplexGaussianMeasure_one]

private noncomputable def colRealCLM (N K : ℕ) :
    (Fin N × Fin K → ℂ) →L[ℝ] (Fin K → (Fin N ⊕ Fin N → ℝ)) where
  toFun z k := complexToRealPi (Fin N) (fun n ↦ z (n, k))
  map_add' _ _ := by ext k a; rcases a with n | n <;> simp
  map_smul' _ _ := by ext k a; rcases a with n | n <;> simp
  cont := continuous_pi fun k ↦ (complexToRealPi (Fin N)).continuous.comp
    (continuous_pi fun n ↦ continuous_apply (n, k))

private lemma map_cols_stdComplexGaussianMatrix (N K : ℕ) :
    (stdComplexGaussianMatrix N K).map (colsMeasurableEquiv N K) =
      Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1 := by
  let ν : Measure (Fin N × Fin K → ℂ) := properComplexGaussianMeasure (0 : Fin N × Fin K → ℂ) 1
  have hlaw_eucl : HasLaw (complexToRealEuclidean (Fin N × Fin K)) (multivariateGaussian
      (complexToRealEuclidean (Fin N × Fin K) 0) (complexGaussianRealCovariance 1)) ν := by
    simpa only [id_eq] using
      (HasLaw.id (μ := ν)).complexToRealEuclidean_properComplexGaussianMeasure
  let idx (k : Fin K) := Sum.map (fun n : Fin N ↦ (n, k)) (fun n : Fin N ↦ (n, k))
  have hcoord (k) (a) (z) : colRealCLM N K z k a = (complexToRealEuclidean (Fin N × Fin K) z)
      (idx k a) := by rcases a with n | n <;> simp [colRealCLM, idx]
  have hcov (k₁ k₂ : Fin K) (hk : k₁ ≠ k₂) (a b : Fin N ⊕ Fin N) :
      cov[fun z ↦ colRealCLM N K z k₁ a, fun z ↦ colRealCLM N K z k₂ b; ν] = 0 := by
    simp_rw [hcoord]
    rw [hlaw_eucl.covariance_fun_comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ)
        (idx k₁ a)).aemeasurable (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (idx k₂ b)).aemeasurable,
      covariance_eval_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).2
        Matrix.PosDef.one.posSemidef)]
    rcases a with n₁ | n₁ <;> rcases b with n₂ | n₂ <;> simp [idx, hk]
  have hind_col : iIndepFun (fun (k : Fin K) (z : Fin N × Fin K → ℂ) (n : Fin N) ↦ z (n, k)) ν := by
    rw [show (fun (k : Fin K) (z : Fin N × Fin K → ℂ) (n : Fin N) ↦ z (n, k)) =
        fun k z ↦ (complexToRealPi (Fin N)).symm (colRealCLM N K z k) from
      funext fun k ↦ funext fun z ↦ ((complexToRealPi (Fin N)).symm_apply_apply _).symm]
    exact (HasGaussianLaw.iIndepFun_of_covariance_eval
      ((IsGaussian.hasGaussianLaw_id (μ := ν)).map_fun (colRealCLM N K)) hcov).comp
      (fun _ ↦ (complexToRealPi (Fin N)).symm)
      fun _ ↦ (complexToRealPi (Fin N)).symm.continuous.measurable
  have hmarg (k : Fin K) : ν.map (fun (z : Fin N × Fin K → ℂ) (n : Fin N) ↦ z (n, k)) =
      properComplexGaussianMeasure (0 : Fin N → ℂ) 1 := by
    have hsub : (1 : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ).submatrix
        (fun n : Fin N ↦ (n, k)) (fun n : Fin N ↦ (n, k)) = 1 := by ext i j; simp [Matrix.one_apply]
    change ν.map (fun z : Fin N × Fin K → ℂ ↦ z ∘ fun n : Fin N ↦ (n, k)) = _
    simpa [ν, hsub] using map_comp_properComplexGaussianMeasure (0 : Fin N × Fin K → ℂ)
      Matrix.PosDef.one.posSemidef (fun n : Fin N ↦ (n, k))
  have hm_z : Measurable (fun (z : Fin N × Fin K → ℂ) (k : Fin K) (n : Fin N) ↦ z (n, k)) :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun n ↦ measurable_pi_apply (n, k)
  have hm_v : Measurable (fun X : Matrix (Fin N) (Fin K) ℂ ↦ fun p : Fin N × Fin K ↦ X p.1 p.2) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  rw [show (colsMeasurableEquiv N K : Matrix (Fin N) (Fin K) ℂ → (Fin K → Fin N → ℂ)) =
      (fun z k n ↦ z (n, k)) ∘ (fun X (p : Fin N × Fin K) ↦ X p.1 p.2) from rfl,
    ← Measure.map_map hm_z hm_v, map_vec_stdComplexGaussianMatrix, hind_col.map_fun_eq_pi_map
      fun k ↦ (Measurable.of_eval fun n ↦ measurable_pi_apply (n, k)).aemeasurable]
  simp_rw [hmarg]

private lemma map_ofCols_pi_eq_stdComplexGaussianMatrix (N K : ℕ) :
    (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (colsMeasurableEquiv N K).symm = stdComplexGaussianMatrix N K := by
  rw [← map_cols_stdComplexGaussianMatrix N K, Measure.map_map
    (colsMeasurableEquiv N K).symm.measurable (colsMeasurableEquiv N K).measurable,
    show ((colsMeasurableEquiv N K).symm ∘ colsMeasurableEquiv N K) = id from
      funext (colsMeasurableEquiv N K).left_inv, Measure.map_id]

/-- Under `Φᴴ * Φ = 1`, the columns of `despreadNoise Φ · m` have joint i.i.d. `CN(0, I_N)` law. -/
theorem hasLaw_despreadNoise_cols {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (m : Fin M) :
    HasLaw (fun (ω : UplinkPilotSpace M K τt N) (k : Fin K) (n : Fin N) ↦
        despreadNoise Φ ω m n k)
      (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1)
      (uplinkPilotMeasure M K τt N) :=
  (HasLaw.mk (colsMeasurableEquiv N K).measurable.aemeasurable
    (map_cols_stdComplexGaussianMatrix N K)).comp (hasLaw_despreadNoise (M := M) hΦ m)

/-- Under `Φᴴ * Φ = 1`, each column `k` of `despreadNoise Φ · m` has law `CN(0, I_N)`. -/
theorem hasLaw_despreadNoise_col {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K) :
    HasLaw (fun (ω : UplinkPilotSpace M K τt N) (n : Fin N) ↦ despreadNoise Φ ω m n k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) (uplinkPilotMeasure M K τt N) :=
  (measurePreserving_eval _ k).hasLaw.comp (hasLaw_despreadNoise_cols hΦ m)

/-- At each AP `m`, small-scale fading `(ω m).1` and despread pilot noise `despreadNoise Φ ω m`
are independent. -/
theorem indepFun_smallScaleFading_despreadNoise {M K τt N : ℕ}
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) :
    (fun ω : UplinkPilotSpace M K τt N ↦ smallScaleFading ω m) ⟂ᵢ[uplinkPilotMeasure M K τt N]
      (fun ω : UplinkPilotSpace M K τt N ↦ despreadNoise Φ ω m) := by
  let μ₁ := Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  let μAP := μ₁.prod (stdComplexGaussianMatrix N τt)
  have hm_ev : MeasurePreserving (Function.eval m) (uplinkPilotMeasure M K τt N) μAP := by
    rw [uplinkPilotMeasure_def]; exact measurePreserving_eval (fun _ : Fin M ↦ μAP) m
  have hind_ap : (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).1) ⟂ᵢ[uplinkPilotMeasure M K τt N]
      (fun ω : UplinkPilotSpace M K τt N ↦ (ω m).2) := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp
      (measurable_pi_apply m)).aemeasurable (measurable_snd.comp
      (measurable_pi_apply m)).aemeasurable).mpr ?_
    dsimp only [Function.comp_def]
    have h1 : (uplinkPilotMeasure M K τt N).map (fun ω ↦ (ω m).1) = μ₁ :=
      (measurePreserving_fst.comp hm_ev).map_eq
    have h2 : (uplinkPilotMeasure M K τt N).map (fun ω ↦ (ω m).2) =
        stdComplexGaussianMatrix N τt := (measurePreserving_snd.comp hm_ev).map_eq
    rw [h1, h2]; simpa [Function.eval, μAP] using hm_ev.map_eq
  rw [show (fun ω : UplinkPilotSpace M K τt N ↦ smallScaleFading ω m) = fun ω ↦ (ω m).1 from
      funext fun ω ↦ funext fun k ↦ smallScaleFading_def ω m k,
    show (fun ω : UplinkPilotSpace M K τt N ↦ despreadNoise Φ ω m) =
      (fun X : Matrix (Fin N) (Fin τt) ℂ ↦ X * Φ) ∘ fun ω ↦ (ω m).2 from
      funext fun ω ↦ despreadNoise_def Φ ω m]
  exact hind_ap.comp measurable_id (measurable_mul_right Φ)

private def baseField {M K τt N : ℕ} (Φ : Matrix (Fin τt) (Fin K) ℂ) :
    ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → UplinkPilotSpace M K τt N → Fin N → ℂ :=
  Sum.elim (fun p ω ↦ smallScaleFading ω p.1 p.2) (fun p ω n ↦ despreadNoise Φ ω p.1 n p.2)

private lemma measurable_baseField {M K τt N : ℕ} (Φ : Matrix (Fin τt) (Fin K) ℂ)
    (idx : (Fin M × Fin K) ⊕ (Fin M × Fin K)) :
    Measurable (baseField (M := M) (K := K) (τt := τt) (N := N) Φ idx) := by
  rcases idx with ⟨m, k⟩ | ⟨m, k⟩
  exacts [measurable_smallScaleFading m k,
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply.comp (measurable_despreadNoise Φ m)]

private lemma hasLaw_baseField {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) (idx : (Fin M × Fin K) ⊕ (Fin M × Fin K)) :
    HasLaw (baseField (M := M) (K := K) (τt := τt) (N := N) Φ idx)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) (uplinkPilotMeasure M K τt N) := by
  rcases idx with ⟨m, k⟩ | ⟨m, k⟩
  exacts [hasLaw_smallScaleFading m k, hasLaw_despreadNoise_col hΦ m k]

private lemma map_baseField_eq_pi {M K τt N : ℕ} {Φ : Matrix (Fin τt) (Fin K) ℂ}
    (hΦ : Φᴴ * Φ = 1) :
    (uplinkPilotMeasure M K τt N).map
        (fun ω idx ↦ baseField (M := M) (K := K) (τt := τt) (N := N) Φ idx ω) =
      Measure.pi fun _ : (Fin M × Fin K) ⊕ (Fin M × Fin K) ↦
        properComplexGaussianMeasure (0 : Fin N → ℂ) 1 := by
  let μ₀ : Measure (Fin N → ℂ) := properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  have hmul : HasLaw (fun X : Matrix (Fin N) (Fin τt) ℂ ↦ fun k n ↦ (X * Φ) n k)
      (Measure.pi fun _ : Fin K ↦ μ₀) (stdComplexGaussianMatrix N τt) :=
    (HasLaw.mk (colsMeasurableEquiv N K).measurable.aemeasurable
      (map_cols_stdComplexGaussianMatrix N K)).comp (hasLaw_mul_right_std hΦ)
  have hm_mul : Measurable (fun (X : Matrix (Fin N) (Fin τt) ℂ) (k : Fin K) (n : Fin N) ↦
      (X * Φ) n k) := (colsMeasurableEquiv N K).measurable.comp (measurable_mul_right Φ)
  refine (Measure.pi_eq (μ := fun _ : (Fin M × Fin K) ⊕ (Fin M × Fin K) ↦ μ₀) fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun idx ↦ measurable_baseField Φ idx) (.univ_pi hs)]
  have hpre : (fun ω idx ↦ baseField (M := M) (K := K) (τt := τt) (N := N) Φ idx ω) ⁻¹'
      Set.univ.pi s = Set.univ.pi fun m : Fin M ↦
        (Set.univ.pi fun k : Fin K ↦ s (Sum.inl (m, k))) ×ˢ
          ((fun X k n ↦ (X * Φ) n k) ⁻¹' Set.univ.pi fun k : Fin K ↦ s (Sum.inr (m, k))) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      baseField]
    refine ⟨fun h m ↦ ⟨fun k ↦ by simpa [smallScaleFading_def] using h (Sum.inl (m, k)),
        fun k ↦ by simpa only [Sum.elim_inr, despreadNoise_apply] using h (Sum.inr (m, k))⟩, ?_⟩
    rintro h (⟨m, k⟩ | ⟨m, k⟩)
    · simpa [smallScaleFading_def] using (h m).1 k
    · simpa only [Sum.elim_inr, despreadNoise_apply] using (h m).2 k
  rw [hpre, uplinkPilotMeasure_def, Measure.pi_pi]
  have hterm (m : Fin M) : ((Measure.pi fun _ : Fin K ↦ μ₀).prod (stdComplexGaussianMatrix N τt))
      ((Set.univ.pi fun k : Fin K ↦ s (Sum.inl (m, k))) ×ˢ
        ((fun X k n ↦ (X * Φ) n k) ⁻¹' Set.univ.pi fun k : Fin K ↦ s (Sum.inr (m, k)))) =
        (∏ k : Fin K, μ₀ (s (Sum.inl (m, k)))) * ∏ k : Fin K, μ₀ (s (Sum.inr (m, k))) := by
    rw [Measure.prod_prod]; refine congr_arg₂ (· * ·) (Measure.pi_pi _ _) ?_
    rw [← Measure.pi_pi _ (fun k ↦ s (Sum.inr (m, k))), ← hmul.map_eq,
      Measure.map_apply hm_mul (.univ_pi fun k ↦ hs (Sum.inr (m, k)))]
  rw [Finset.prod_congr rfl fun m _ ↦ hterm m, Finset.prod_mul_distrib, ← Fintype.prod_prod_type',
    ← Fintype.prod_prod_type', Fintype.prod_sum_type]

/-- Under `Φᴴ * Φ = 1`, all small-scale fading vectors and despread noise columns are jointly
mutually independent. -/
theorem iIndepFun_smallScaleFading_despreadNoise {M K τt N : ℕ}
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) :
    iIndepFun (Sum.elim (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦
        smallScaleFading ω p.1 p.2) (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N)
        (n : Fin N) ↦ despreadNoise Φ ω p.1 n p.2)) (uplinkPilotMeasure M K τt N) := by
  change iIndepFun (baseField (M := M) (K := K) (τt := τt) (N := N) Φ) _
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun idx ↦ (measurable_baseField Φ idx).aemeasurable),
    map_baseField_eq_pi hΦ]
  congr 1; funext idx; exact (hasLaw_baseField hΦ idx).map_eq.symm

/-! ### Section 2: Marginal Proper Complex Gaussian Laws of `gHat` and `gTilde` -/

private lemma measurable_sumElim (N : ℕ) :
    Measurable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ Sum.elim p.1 p.2) :=
  Measurable.of_eval fun x ↦ by
    rcases x with n | n
    exacts [(measurable_pi_apply n).comp measurable_fst,
      (measurable_pi_apply n).comp measurable_snd]

private lemma map_sumElim_prod_properComplexGaussian (N : ℕ) :
    ((properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin N → ℂ) 1)).map
        (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ Sum.elim p.1 p.2) =
      properComplexGaussianMeasure (0 : Fin N ⊕ Fin N → ℂ) 1 := by
  let μ₀ : Measure (Fin N → ℂ) := properComplexGaussianMeasure (0 : Fin N → ℂ) 1
  have hprod : (Measure.pi fun _ : Fin 2 ↦ μ₀).map (fun q ↦ (q 0, q 1)) = μ₀.prod μ₀ := by
    have hmp := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply 1).aemeasurable).mp
      ((iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ₀) fun _ ↦ aemeasurable_id).indepFun (by decide))
    rwa [(measurePreserving_eval _ 0).map_eq, (measurePreserving_eval _ 1).map_eq] at hmp
  let e : Fin N ⊕ Fin N → Fin N × Fin 2 := Sum.elim (fun n ↦ (n, 0)) (fun n ↦ (n, 1))
  have hm_p : Measurable (fun q : Fin 2 → Fin N → ℂ ↦ (q 0, q 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm_z : Measurable (fun z : Fin N × Fin 2 → ℂ ↦ z ∘ e) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply (e x)
  have hm_v : Measurable (fun X : Matrix (Fin N) (Fin 2) ℂ ↦ fun p : Fin N × Fin 2 ↦ X p.1 p.2) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  rw [← hprod, Measure.map_map (measurable_sumElim N) hm_p, ← map_cols_stdComplexGaussianMatrix N 2,
    Measure.map_map ((measurable_sumElim N).comp hm_p) (colsMeasurableEquiv N 2).measurable,
    show ((fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ Sum.elim p.1 p.2) ∘ fun q ↦ (q 0, q 1)) ∘
        (colsMeasurableEquiv N 2) = (fun z : Fin N × Fin 2 → ℂ ↦ z ∘ e) ∘ fun X p ↦ X p.1 p.2
      from funext fun _ ↦ funext fun x ↦ by rcases x with n | n <;> rfl,
    ← Measure.map_map hm_z hm_v, map_vec_stdComplexGaussianMatrix N 2]
  have hsub : (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ).submatrix e e = 1 := by
    ext i j; rcases i with a | a <;> rcases j with b | b <;> simp [e, Matrix.one_apply]
  simpa [hsub] using map_comp_properComplexGaussianMeasure (0 : Fin N × Fin 2 → ℂ)
    Matrix.PosDef.one.posSemidef e

private lemma hasLaw_realLinearComb_fading_despreadNoise {M K τt N : ℕ}
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K) (c₁ c₂ : ℝ) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ (c₁ : ℂ) • smallScaleFading ω m k +
        (c₂ : ℂ) • fun n : Fin N ↦ despreadNoise Φ ω m n k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        (((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (uplinkPilotMeasure M K τt N) := by
  let B : Matrix (Fin N) (Fin N ⊕ Fin N) ℂ := Matrix.of fun n ↦
    Sum.elim (fun j ↦ if n = j then (c₁ : ℂ) else 0) (fun j ↦ if n = j then (c₂ : ℂ) else 0)
  have haff := ((HasLaw.mk (measurable_sumElim N).aemeasurable
    (map_sumElim_prod_properComplexGaussian N)).comp ((indepFun_iff_hasLaw_prodMk_prod
      (hasLaw_smallScaleFading (N := N) m k) (hasLaw_despreadNoise_col (N := N) hΦ m k)).mp
      ((iIndepFun_smallScaleFading_despreadNoise (N := N) hΦ).indepFun (i := Sum.inl (m, k))
        (j := Sum.inr (m, k)) (by simp)))).affine_properComplexGaussianMeasure
    Matrix.PosDef.one.posSemidef B 0
  have hvec : (fun ω : UplinkPilotSpace M K τt N ↦ B *ᵥ ((fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      Sum.elim p.1 p.2) ∘ fun ω ↦ (smallScaleFading ω m k, fun n ↦ despreadNoise Φ ω m n k)) ω +
        0) = fun ω ↦ (c₁ : ℂ) • smallScaleFading ω m k +
        (c₂ : ℂ) • fun n : Fin N ↦ despreadNoise Φ ω m n k := by
    funext ω; ext n; simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcov : B * (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) * Bᴴ =
      (((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext i j; simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, B,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]; ring
  rwa [hvec, hcov, Matrix.mulVec_zero, add_zero] at haff

/-- Under `Φᴴ * Φ = 1`, `0 ≤ ρt`, and `0 ≤ β m k`, `ĝ_{mk}` has law `CN(0, γ_{mk} I_N)`. -/
theorem hasLaw_gHat {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ gHat ρt β Φ ω m k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((mmseGain (τt : ℝ) ρt (β m k) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (uplinkPilotMeasure M K τt N) := by
  let c₁ := mmseWeight (τt : ℝ) ρt (β m k) * Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k)
  let c₂ := mmseWeight (τt : ℝ) ρt (β m k); have hτ : (0 : ℝ) ≤ (τt : ℝ) := Nat.cast_nonneg τt
  have hvar : c₁ ^ 2 + c₂ ^ 2 = mmseGain (τt : ℝ) ρt (β m k) := by
    rw [show c₁ ^ 2 + c₂ ^ 2 = mmseWeight (τt : ℝ) ρt (β m k) ^ 2 * ((Real.sqrt ((τt : ℝ) *
        ρt)) ^ 2 * (Real.sqrt (β m k)) ^ 2 + 1) by dsimp [c₁, c₂]; ring,
      Real.sq_sqrt (mul_nonneg hτ hρ), Real.sq_sqrt hβ, mmseWeight_sq_mul_den hτ hρ hβ]
  rw [show (fun ω : UplinkPilotSpace M K τt N ↦ gHat ρt β Φ ω m k) = fun ω ↦ (c₁ : ℂ) •
      smallScaleFading ω m k + (c₂ : ℂ) • fun n ↦ despreadNoise Φ ω m n k from funext fun ω ↦ by
        rw [gHat_eq_linear ρt β hΦ, smallScaleFading_def]; ext n
        simp [c₁, c₂, despreadNoise_apply], ← hvar]
  exact hasLaw_realLinearComb_fading_despreadNoise hΦ m k c₁ c₂

/-- Under `Φᴴ * Φ = 1`, `0 ≤ ρt`, and `0 ≤ β m k`, `g̃_{mk}` has law
`CN(0, (β_{mk} - γ_{mk}) I_N)`. -/
theorem hasLaw_gTilde {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ gTilde ρt β Φ ω m k)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) (((β m k - mmseGain (τt : ℝ) ρt (β m k) :
        ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) (uplinkPilotMeasure M K τt N) := by
  let c₁ := Real.sqrt (β m k) / ((τt : ℝ) * ρt * β m k + 1)
  let c₂ := -mmseWeight (τt : ℝ) ρt (β m k)
  have hden : (τt : ℝ) * ρt * β m k + 1 ≠ 0 := by positivity
  have hvar : c₁ ^ 2 + c₂ ^ 2 = β m k - mmseGain (τt : ℝ) ρt (β m k) := by
    dsimp [c₁, c₂]; rw [div_pow, neg_sq, Real.sq_sqrt hβ, mmseWeight_def, div_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg τt) hρ), sub_mmseGain_eq hden]
    field_simp [hden]; ring
  rw [show (fun ω : UplinkPilotSpace M K τt N ↦ gTilde ρt β Φ ω m k) = fun ω ↦ (c₁ : ℂ) •
      smallScaleFading ω m k + (c₂ : ℂ) • fun n ↦ despreadNoise Φ ω m n k from funext fun ω ↦ by
        rw [gTilde_eq_linear ρt β hΦ hρ hβ, smallScaleFading_def]; ext n
        simp [c₁, c₂, despreadNoise_apply], ← hvar]
  exact hasLaw_realLinearComb_fading_despreadNoise hΦ m k c₁ c₂

/-! ### Section 3: Joint Gaussian Law and Mutual Independence of `(gHat, gTilde)` -/

private noncomputable def estErrC1 {M K : ℕ} (τt : ℕ) (ρt : ℝ) (β : Fin M → Fin K → ℝ) :
    ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℝ := Sum.elim (fun p ↦ mmseWeight (τt : ℝ) ρt
  (β p.1 p.2) * Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β p.1 p.2)) (fun p ↦ (1 - mmseWeight
  (τt : ℝ) ρt (β p.1 p.2) * Real.sqrt ((τt : ℝ) * ρt)) * Real.sqrt (β p.1 p.2))

private noncomputable def estErrC2 {M K : ℕ} (τt : ℕ) (ρt : ℝ) (β : Fin M → Fin K → ℝ) :
    ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℝ :=
  Sum.elim (fun p ↦ mmseWeight (τt : ℝ) ρt (β p.1 p.2))
    (fun p ↦ -mmseWeight (τt : ℝ) ρt (β p.1 p.2))

private lemma estHat_errTilde_orthog {M K : ℕ} {τt : ℕ} {ρt : ℝ} {β : Fin M → Fin K → ℝ}
    (hρ : 0 ≤ ρt) {p : Fin M × Fin K} (hb : 0 ≤ β p.1 p.2) :
    estErrC1 τt ρt β (Sum.inl p) * estErrC1 τt ρt β (Sum.inr p) +
      estErrC2 τt ρt β (Sum.inl p) * estErrC2 τt ρt β (Sum.inr p) = 0 := by
  have hden : (τt : ℝ) * ρt * β p.1 p.2 + 1 ≠ 0 := by positivity
  dsimp [estErrC1, estErrC2]
  rw [one_sub_mmseWeight_mul_sqrt (Nat.cast_nonneg τt) hρ hb, mmseWeight_def]
  field_simp [hden]; rw [Real.sq_sqrt hb]; ring

private noncomputable def gHatTildeTransform {M K : ℕ} (τt : ℕ) (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) (N : ℕ) : (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → Fin N → ℂ) →L[ℝ]
      (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → Fin N → ℂ) where
  toFun z idx := (estErrC1 τt ρt β idx : ℂ) • z (Sum.inl (Sum.elim id id idx)) +
    (estErrC2 τt ρt β idx : ℂ) • z (Sum.inr (Sum.elim id id idx))
  map_add' _ _ := by ext _ _; simp; ring
  map_smul' _ _ := by ext _ _; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul, RingHom.id_apply]; ring
  cont := continuous_pi fun idx ↦ ((continuous_apply (Sum.inl (Sum.elim id id idx))).const_smul
    (estErrC1 τt ρt β idx : ℂ)).add
    ((continuous_apply (Sum.inr (Sum.elim id id idx))).const_smul (estErrC2 τt ρt β idx : ℂ))

private lemma gHatTildeTransform_apply_baseField {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    (ω : UplinkPilotSpace M K τt N) : gHatTildeTransform τt ρt β N (fun idx ↦ baseField
      (M := M) (K := K) (τt := τt) (N := N) Φ idx ω) = fun idx ↦ Sum.elim
      (fun p ↦ gHat ρt β Φ ω p.1 p.2) (fun p ↦ gTilde ρt β Φ ω p.1 p.2) idx := by
  ext idx n; rcases idx with ⟨m, k⟩ | ⟨m, k⟩
  · change (estErrC1 τt ρt β (Sum.inl (m, k)) : ℂ) * smallScaleFading ω m k n + (estErrC2 τt ρt β
      (Sum.inl (m, k)) : ℂ) * despreadNoise Φ ω m n k = gHat ρt β Φ ω m k n
    rw [gHat_eq_linear ρt β hΦ, smallScaleFading_def]
    simp [estErrC1, estErrC2, despreadNoise_apply]
  · change (estErrC1 τt ρt β (Sum.inr (m, k)) : ℂ) * smallScaleFading ω m k n + (estErrC2 τt ρt β
      (Sum.inr (m, k)) : ℂ) * despreadNoise Φ ω m n k = gTilde ρt β Φ ω m k n
    rw [gTilde_def, gHat_eq_linear ρt β hΦ, channelVec_def, smallScaleFading_def]
    simp only [estErrC1, estErrC2, Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, despreadNoise_apply]; push_cast; ring

/-- Under `Φᴴ * Φ = 1`, `(gHat, gTilde)` across all APs and UEs has a joint Gaussian law. -/
theorem hasGaussianLaw_gHat_gTilde {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) :
    HasGaussianLaw (fun (ω : UplinkPilotSpace M K τt N)
        (idx : (Fin M × Fin K) ⊕ (Fin M × Fin K)) ↦
      Sum.elim (fun p ↦ gHat ρt β Φ ω p.1 p.2) (fun p ↦ gTilde ρt β Φ ω p.1 p.2) idx)
      (uplinkPilotMeasure M K τt N) := by
  have hbase := (iIndepFun_smallScaleFading_despreadNoise (M := M) (K := K) (τt := τt)
    (N := N) hΦ).hasGaussianLaw fun idx ↦ (hasLaw_baseField hΦ idx).hasGaussianLaw
  rw [show (fun ω idx ↦ Sum.elim (fun p ↦ gHat ρt β Φ ω p.1 p.2) (fun p ↦ gTilde ρt β Φ ω p.1
      p.2) idx) = fun ω ↦ gHatTildeTransform τt ρt β N (fun idx ↦ baseField Φ idx ω) from
    funext fun ω ↦ (gHatTildeTransform_apply_baseField ρt β hΦ ω).symm]
  exact hbase.map_fun (gHatTildeTransform τt ρt β N)

private noncomputable def toFullRealCLM (M K N : ℕ) :
    (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → Fin N → ℂ) →L[ℝ]
      (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → Fin N ⊕ Fin N → ℝ) where
  toFun z idx := complexToRealPi (Fin N) (z idx)
  map_add' _ _ := by ext _ a; rcases a with _ | _ <;> simp
  map_smul' _ _ := by ext _ a; rcases a with _ | _ <;> simp
  cont := continuous_pi fun idx ↦ (complexToRealPi (Fin N)).continuous.comp (continuous_apply idx)

/-- Under `Φᴴ * Φ = 1`, `0 ≤ ρt`, and `0 ≤ β_{mk}`, all MMSE channel estimates `ĝ_{mk}` and
estimation errors `g̃_{mk}` are jointly mutually independent across APs, UEs, and between
estimate and error. -/
theorem iIndepFun_gHat_gTilde {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    (hβ : ∀ m k, 0 ≤ β m k) :
    iIndepFun (Sum.elim
        (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦ gHat ρt β Φ ω p.1 p.2)
        (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦ gTilde ρt β Φ ω p.1 p.2))
      (uplinkPilotMeasure M K τt N) := by
  let P := uplinkPilotMeasure M K τt N
  let Y : UplinkPilotSpace M K τt N → ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → Fin N → ℂ :=
    fun ω ↦ Sum.elim (fun p ↦ gHat ρt β Φ ω p.1 p.2) (fun p ↦ gTilde ρt β Φ ω p.1 p.2)
  let X (idx : (Fin M × Fin K) ⊕ (Fin M × Fin K)) (a : Fin N ⊕ Fin N) (ω) : ℝ :=
    complexToRealPi (Fin N) (Y ω idx) a
  let b (j : (Fin M × Fin K) ⊕ (Fin M × Fin K)) (c : Fin N ⊕ Fin N) (ω) : ℝ :=
    complexToRealPi (Fin N) (baseField Φ j ω) c
  have hX_gauss : HasGaussianLaw (fun ω idx a ↦ X idx a ω) P :=
    (hasGaussianLaw_gHat_gTilde ρt β hΦ).map_fun (toFullRealCLM M K N)
  have hX_mem (idx) (a) : MemLp (X idx a) 2 P := (hX_gauss.map_fun
    ((ContinuousLinearMap.proj a : (Fin N ⊕ Fin N → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj idx))).memLp_two
  have hb_mem (j) (a) : MemLp (b j a) 2 P := ((hasLaw_baseField (M := M) (K := K) (τt := τt)
    (N := N) hΦ j).hasGaussianLaw.map_fun ((ContinuousLinearMap.proj a :
      (Fin N ⊕ Fin N → ℝ) →L[ℝ] ℝ).comp (complexToRealPi (Fin N)).toContinuousLinearMap)).memLp_two
  have hX_eq (idx) (a) : X idx a = (fun ω ↦ estErrC1 τt ρt β idx *
      b (Sum.inl (Sum.elim id id idx)) a ω) +
      (fun ω ↦ estErrC2 τt ρt β idx * b (Sum.inr (Sum.elim id id idx)) a ω) := by
    ext ω; have hsmul (x : ℝ) (z : Fin N → ℂ) : (x : ℂ) • z = x • z :=
      funext fun n ↦ (Complex.real_smul (x := x) (z := z n)).symm
    dsimp [X, Y, b]; rw [← congrFun (gHatTildeTransform_apply_baseField ρt β hΦ ω) idx]
    change complexToRealPi (Fin N) ((estErrC1 τt ρt β idx : ℂ) • baseField Φ _ ω +
      (estErrC2 τt ρt β idx : ℂ) • baseField Φ _ ω) a = _
    rw [hsmul, hsmul, map_add, map_smul, map_smul]; rfl
  have hm_c (c : Fin N ⊕ Fin N) : Measurable (fun z : Fin N → ℂ ↦ complexToRealPi (Fin N) z c) :=
    (continuous_apply c).comp (complexToRealPi (Fin N)).continuous |>.measurable
  have hsame (p : Fin M × Fin K) (a c : Fin N ⊕ Fin N) :
      cov[X (Sum.inl p) a, X (Sum.inr p) c; P] = 0 := by
    have hc (j₁ j₂) (hj : j₁ ≠ j₂) (c₁ c₂) : cov[b j₁ c₁, b j₂ c₂; P] = 0 :=
      (((iIndepFun_smallScaleFading_despreadNoise (N := N) hΦ).indepFun hj).comp
        (hm_c c₁) (hm_c c₂)).covariance_eq_zero (hb_mem j₁ c₁) (hb_mem j₂ c₂)
    have hlaw_eq : cov[b (Sum.inr p) a, b (Sum.inr p) c; P] =
        cov[b (Sum.inl p) a, b (Sum.inl p) c; P] := by
      rw [(hasLaw_baseField hΦ (Sum.inr p)).covariance_fun_comp (hm_c a).aemeasurable
        (hm_c c).aemeasurable, ← (hasLaw_baseField hΦ (Sum.inl p)).covariance_fun_comp
        (hm_c a).aemeasurable (hm_c c).aemeasurable]
    rw [hX_eq (Sum.inl p) a, hX_eq (Sum.inr p) c, covariance_add_left ((hb_mem _ a).const_mul _)
        ((hb_mem _ a).const_mul _) (((hb_mem _ c).const_mul _).add ((hb_mem _ c).const_mul _)),
      covariance_add_right ((hb_mem _ a).const_mul _) ((hb_mem _ c).const_mul _)
        ((hb_mem _ c).const_mul _), covariance_add_right ((hb_mem _ a).const_mul _)
        ((hb_mem _ c).const_mul _) ((hb_mem _ c).const_mul _)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    dsimp only [Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hc (Sum.inl p) (Sum.inr p) (by simp), hc (Sum.inr p) (Sum.inl p) (by simp), hlaw_eq]
    linear_combination cov[b (Sum.inl p) a, b (Sum.inl p) c; P] *
      estHat_errTilde_orthog hρ (hβ p.1 p.2)
  have hcov (idx₁ idx₂ : (Fin M × Fin K) ⊕ (Fin M × Fin K)) (hneq : idx₁ ≠ idx₂)
      (a c : Fin N ⊕ Fin N) : cov[X idx₁ a, X idx₂ c; P] = 0 := by
    by_cases hp : Sum.elim id id idx₁ = Sum.elim id id idx₂
    · rcases idx₁ with p₁ | p₁ <;> rcases idx₂ with p₂ | p₂ <;>
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hp
      · exact absurd (congrArg Sum.inl hp) hneq
      · rw [hp]; exact hsame p₂ a c
      · rw [hp, covariance_comm]; exact hsame p₂ c a
      · exact absurd (congrArg Sum.inr hp) hneq
    · let p₁ := Sum.elim id id idx₁; let p₂ := Sum.elim id id idx₂
      have hind := (iIndepFun_smallScaleFading_despreadNoise (N := N) hΦ).indepFun_prodMk_prodMk
        (fun j ↦ measurable_baseField Φ j) (Sum.inl p₁) (Sum.inr p₁) (Sum.inl p₂) (Sum.inr p₂)
        (by simp [p₁, p₂, hp]) (by simp) (by simp) (by simp [p₁, p₂, hp])
      let φ (idx) (d) (q : (Fin N → ℂ) × (Fin N → ℂ)) : ℝ := estErrC1 τt ρt β idx *
        complexToRealPi (Fin N) q.1 d + estErrC2 τt ρt β idx * complexToRealPi (Fin N) q.2 d
      have hm_pair (idx) (d) : Measurable (φ idx d) := (measurable_const.mul
        ((hm_c d).comp measurable_fst)).add (measurable_const.mul ((hm_c d).comp measurable_snd))
      have hX_ind : X idx₁ a ⟂ᵢ[P] X idx₂ c := by
        rw [show X idx₁ a = φ idx₁ a ∘ fun ω ↦ (baseField Φ (Sum.inl p₁) ω,
              baseField Φ (Sum.inr p₁) ω) from funext fun ω ↦ congrFun (hX_eq _ a) ω,
          show X idx₂ c = φ idx₂ c ∘ fun ω ↦ (baseField Φ (Sum.inl p₂) ω,
              baseField Φ (Sum.inr p₂) ω) from funext fun ω ↦ congrFun (hX_eq _ c) ω]
        exact hind.comp (hm_pair idx₁ a) (hm_pair idx₂ c)
      exact hX_ind.covariance_eq_zero (hX_mem idx₁ a) (hX_mem idx₂ c)
  rw [show Sum.elim (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦
        gHat ρt β Φ ω p.1 p.2) (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦
        gTilde ρt β Φ ω p.1 p.2) = fun idx ω ↦ (complexToRealPi (Fin N)).symm
      (complexToRealPi (Fin N) (Y ω idx)) from by funext idx ω; rcases idx with _ | _ <;> simp [Y]]
  exact (HasGaussianLaw.iIndepFun_of_covariance_eval hX_gauss hcov).comp
    (fun _ ↦ (complexToRealPi (Fin N)).symm)
    fun _ ↦ (complexToRealPi (Fin N)).symm.continuous.measurable

/-- Under `Φᴴ * Φ = 1`, `0 ≤ ρt`, and `0 ≤ β_{mk}`, the joint law of `(ĝ_{mk}, g̃_{mk})` is the
product of their marginal proper complex Gaussian laws. -/
theorem map_gHat_gTilde_eq_pi {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    (hβ : ∀ m k, 0 ≤ β m k) :
    (uplinkPilotMeasure M K τt N).map (fun ω (idx : (Fin M × Fin K) ⊕ (Fin M × Fin K)) ↦
        Sum.elim (fun p ↦ gHat ρt β Φ ω p.1 p.2) (fun p ↦ gTilde ρt β Φ ω p.1 p.2) idx) =
      Measure.pi (Sum.elim
        (fun p : Fin M × Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ)
          ((mmseGain (τt : ℝ) ρt (β p.1 p.2) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
        (fun p : Fin M × Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ)
          (((β p.1 p.2 - mmseGain (τt : ℝ) ρt (β p.1 p.2) : ℝ) : ℂ) •
            (1 : Matrix (Fin N) (Fin N) ℂ)))) := by
  have hm : ∀ idx : (Fin M × Fin K) ⊕ (Fin M × Fin K), AEMeasurable (Sum.elim
      (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦ gHat ρt β Φ ω p.1 p.2)
      (fun (p : Fin M × Fin K) (ω : UplinkPilotSpace M K τt N) ↦ gTilde ρt β Φ ω p.1 p.2) idx)
      (uplinkPilotMeasure M K τt N) := fun idx ↦ by
    rcases idx with ⟨m, k⟩ | ⟨m, k⟩
    exacts [(measurable_gHat ρt β Φ m k).aemeasurable, (measurable_gTilde ρt β Φ m k).aemeasurable]
  rw [show (fun ω (idx : (Fin M × Fin K) ⊕ (Fin M × Fin K)) ↦ Sum.elim (fun p ↦ gHat ρt β Φ ω p.1
        p.2) (fun p ↦ gTilde ρt β Φ ω p.1 p.2) idx) = fun ω idx ↦ Sum.elim
      (fun p (ω : UplinkPilotSpace M K τt N) ↦ gHat ρt β Φ ω p.1 p.2) (fun p
        (ω : UplinkPilotSpace M K τt N) ↦ gTilde ρt β Φ ω p.1 p.2) idx ω from funext fun _ ↦
      funext fun idx ↦ by rcases idx with ⟨m, k⟩ | ⟨m, k⟩ <;> rfl,
    (iIndepFun_gHat_gTilde ρt β hΦ hρ hβ).map_fun_eq_pi_map hm]
  congr 1; funext idx; rcases idx with ⟨m, k⟩ | ⟨m, k⟩
  exacts [(hasLaw_gHat ρt β hΦ hρ (hβ m k)).map_eq, (hasLaw_gTilde ρt β hΦ hρ (hβ m k)).map_eq]

/-- For each AP `m` and UE `k`, `ĝ_{mk}` and `g̃_{mk}` are independent. -/
theorem indepFun_gHat_gTilde {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (hρ : 0 ≤ ρt)
    (hβ : ∀ m k, 0 ≤ β m k) (m : Fin M) (k : Fin K) :
    (fun ω : UplinkPilotSpace M K τt N ↦ gHat ρt β Φ ω m k) ⟂ᵢ[uplinkPilotMeasure M K τt N]
      (fun ω : UplinkPilotSpace M K τt N ↦ gTilde ρt β Φ ω m k) :=
  (iIndepFun_gHat_gTilde ρt β hΦ hρ hβ).indepFun (i := Sum.inl (m, k)) (j := Sum.inr (m, k))
    (by simp)

/-! ### Section 4: Stacked Strong-UE Estimate Matrix and Whitened Gaussian Matrix -/

/-- Strong-UE channel estimate matrix `Ĝ_{S_m} ∈ ℂ^{N × |S_m|}` with columns `ĝ_{mk}` for
`k ∈ S m` in canonical index order. -/
noncomputable def estimateMatrix {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : Matrix (Fin N) (Fin (S m).card) ℂ :=
  Matrix.of fun n j ↦ gHat ρt β Φ ω m ((S m).orderEmbOfFin rfl j) n

lemma estimateMatrix_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : estimateMatrix ρt β Φ S ω m =
      Matrix.of fun n j ↦ gHat ρt β Φ ω m ((S m).orderEmbOfFin rfl j) n := (rfl)

@[simp] lemma estimateMatrix_apply {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (n : Fin N) (j : Fin (S m).card) :
    estimateMatrix ρt β Φ S ω m n j = gHat ρt β Φ ω m ((S m).orderEmbOfFin rfl j) n := (rfl)

@[fun_prop] lemma measurable_estimateMatrix {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K)) (m : Fin M) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ estimateMatrix ρt β Φ S ω m) :=
  Measurable.of_eval_matrix _ fun n _ ↦ (measurable_pi_apply n).comp (measurable_gHat ρt β Φ m _)

/-- Normalized strong-UE channel estimate matrix `Z_m ∈ ℂ^{N × |S_m|}` with columns
`γ_{mk}^{-1/2} ĝ_{mk}` for `k ∈ S m`. -/
noncomputable def normalizedEstimateMatrix {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : Matrix (Fin N) (Fin (S m).card) ℂ :=
  Matrix.of fun n j ↦ ((Real.sqrt (mmseGain (τt : ℝ) ρt
    (β m ((S m).orderEmbOfFin rfl j)))) : ℂ)⁻¹ * gHat ρt β Φ ω m ((S m).orderEmbOfFin rfl j) n

lemma normalizedEstimateMatrix_def {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) : normalizedEstimateMatrix ρt β Φ S ω m =
      Matrix.of fun n j ↦ ((Real.sqrt (mmseGain (τt : ℝ) ρt
        (β m ((S m).orderEmbOfFin rfl j)))) : ℂ)⁻¹ *
        gHat ρt β Φ ω m ((S m).orderEmbOfFin rfl j) n := (rfl)

@[simp] lemma normalizedEstimateMatrix_apply {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M) (n : Fin N) (j : Fin (S m).card) :
    normalizedEstimateMatrix ρt β Φ S ω m n j = ((Real.sqrt (mmseGain (τt : ℝ) ρt
      (β m ((S m).orderEmbOfFin rfl j)))) : ℂ)⁻¹ *
      gHat ρt β Φ ω m ((S m).orderEmbOfFin rfl j) n := (rfl)

@[fun_prop] lemma measurable_normalizedEstimateMatrix {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (m : Fin M) :
    Measurable (fun ω : UplinkPilotSpace M K τt N ↦ normalizedEstimateMatrix ρt β Φ S ω m) :=
  Measurable.of_eval_matrix _ fun n _ ↦
    measurable_const.mul ((measurable_pi_apply n).comp (measurable_gHat ρt β Φ m _))

/-- Factorization `Ĝ_{S_m} = Z_m diag(√γ_{mk} : k ∈ S_m)` whenever `0 < γ_{mk}` on `S_m`. -/
theorem estimateMatrix_eq_normalizedEstimateMatrix_mul_diagonal {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ) (S : Fin M → Finset (Fin K))
    (ω : UplinkPilotSpace M K τt N) (m : Fin M)
    (hγ : ∀ k ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k)) :
    estimateMatrix ρt β Φ S ω m = normalizedEstimateMatrix ρt β Φ S ω m * Matrix.diagonal
      (fun j ↦ (Real.sqrt (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j))) : ℂ)) := by
  ext n j; rw [estimateMatrix_apply, Matrix.mul_diagonal, normalizedEstimateMatrix_apply]
  have hpos : 0 < Real.sqrt (mmseGain (τt : ℝ) ρt (β m ((S m).orderEmbOfFin rfl j))) :=
    Real.sqrt_pos.mpr (hγ _ (Finset.orderEmbOfFin_mem (S m) rfl j))
  rw [mul_right_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]

/-- Under `Φᴴ * Φ = 1`, `0 ≤ ρt`, `0 ≤ β_{mk}`, and `0 < γ_{mk}` for `k ∈ S m`, the whitened
strong-UE channel estimate matrix `Z_m ∈ ℂ^{N × |S_m|}` has law `CN(0, I_N ⊗ I_{|S_m|})`. -/
theorem hasLaw_normalizedEstimateMatrix {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) (hρ : 0 ≤ ρt) (hβ : ∀ k ∈ S m, 0 ≤ β m k)
    (hγ : ∀ k ∈ S m, 0 < mmseGain (τt : ℝ) ρt (β m k)) :
    HasLaw (fun ω : UplinkPilotSpace M K τt N ↦ normalizedEstimateMatrix ρt β Φ S ω m)
      (stdComplexGaussianMatrix N (S m).card) (uplinkPilotMeasure M K τt N) := by
  classical
  let P := uplinkPilotMeasure M K τt N; let e := (S m).orderEmbOfFin rfl
  let β' : Fin M → Fin K → ℝ := fun m' k' ↦ if m' = m ∧ k' ∈ S m then β m' k' else 0
  have hβ' : ∀ m' k', 0 ≤ β' m' k' := fun m' k' ↦ by
    dsimp [β']; split_ifs with h; exacts [h.1 ▸ hβ k' h.2, le_rfl]
  have hβ_eq (j : Fin (S m).card) : β' m (e j) = β m (e j) :=
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨rfl, Finset.orderEmbOfFin_mem (S m) rfl j⟩)
  let Zcol : UplinkPilotSpace M K τt N → Fin (S m).card → Fin N → ℂ :=
    fun ω j n ↦ normalizedEstimateMatrix ρt β Φ S ω m n j
  have hZcol_law (j : Fin (S m).card) :
      HasLaw (fun ω ↦ Zcol ω j) (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P := by
    have hj_mem : e j ∈ S m := Finset.orderEmbOfFin_mem (S m) rfl j
    have hγj : 0 < mmseGain (τt : ℝ) ρt (β m (e j)) := hγ (e j) hj_mem
    let r : ℝ := (Real.sqrt (mmseGain (τt : ℝ) ρt (β m (e j))))⁻¹
    have haff := (hasLaw_gHat (M := M) (K := K) (τt := τt) (N := N) ρt β hΦ hρ
      (hβ (e j) hj_mem)).affine_properComplexGaussianMeasure
      (Matrix.PosDef.one.posSemidef.smul (Complex.zero_le_real.mpr hγj.le))
      ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) 0
    have hcov : ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * ((mmseGain (τt : ℝ) ρt (β m (e j))
        : ℂ) • 1) * ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ = 1 := by
      have hrr : r * (mmseGain (τt : ℝ) ρt (β m (e j)) * r) = 1 := by dsimp [r]; rw [mul_left_comm,
        ← sq, inv_pow, Real.sq_sqrt hγj.le, mul_inv_cancel₀ hγj.ne']
      simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one, Matrix.mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hrr, Complex.ofReal_one, one_smul]
    have hvec : (fun ω : UplinkPilotSpace M K τt N ↦ ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
        gHat ρt β Φ ω m (e j) + 0) = fun ω ↦ Zcol ω j := by
      funext ω; ext n; simp [Zcol, normalizedEstimateMatrix_apply, r, e, Matrix.smul_mulVec]
    rwa [hvec, hcov, Matrix.mulVec_zero, add_zero] at haff
  have hZcol_indep : iIndepFun (fun j ω ↦ Zcol ω j) P := by
    have hinj : Function.Injective (fun j : Fin (S m).card ↦ (Sum.inl (m, e j) : (Fin M × Fin K) ⊕
        (Fin M × Fin K))) := fun _ _ h ↦ e.injective (by simpa using h)
    have hcomp : (fun j ω ↦ Zcol ω j) = fun j ω ↦ ((Real.sqrt (mmseGain (τt : ℝ) ρt
        (β m (e j))) : ℂ)⁻¹) • gHat ρt β' Φ ω m (e j) := by
      funext j ω; ext n; have hg : gHat ρt β' Φ ω m (e j) = gHat ρt β Φ ω m (e j) := by
        rw [gHat_eq_linear ρt β' hΦ, gHat_eq_linear ρt β hΦ, hβ_eq j]
      simp [Zcol, normalizedEstimateMatrix_apply, hg]; rfl
    rw [hcomp]; exact ((iIndepFun_gHat_gTilde ρt β' hΦ hρ hβ').precomp hinj).comp
      (fun j z ↦ ((Real.sqrt (mmseGain (τt : ℝ) ρt (β m (e j))) : ℂ)⁻¹) • z) fun j ↦
        (continuous_id.const_smul ((Real.sqrt (mmseGain (τt : ℝ) ρt
          (β m (e j))) : ℂ)⁻¹)).measurable
  have hmat := (HasLaw.mk (colsMeasurableEquiv N (S m).card).symm.measurable.aemeasurable
    (map_ofCols_pi_eq_stdComplexGaussianMatrix N (S m).card)).comp (hZcol_indep.hasLaw_pi hZcol_law)
  rwa [show ((colsMeasurableEquiv N (S m).card).symm ∘ Zcol) = fun ω ↦ normalizedEstimateMatrix ρt
      β Φ S ω m from funext fun ω ↦ by ext n j; rfl] at hmat

/-- The strong-UE estimate matrix `Ĝ_{S_m}` at AP `m` is independent of all estimation errors
`g̃_{m'k'}`, all weak-UE estimates at AP `m`, and all estimates at other APs `m' ≠ m`. -/
theorem indepFun_estimateMatrix_rest {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) (hρ : 0 ≤ ρt) (hβ : ∀ m' k', 0 ≤ β m' k') :
    (fun ω : UplinkPilotSpace M K τt N ↦ estimateMatrix ρt β Φ S ω m)
      ⟂ᵢ[uplinkPilotMeasure M K τt N] (fun ω (idx : ↥(((S m).image (fun k : Fin K ↦
          (Sum.inl (m, k) : (Fin M × Fin K) ⊕ (Fin M × Fin K))))ᶜ)) ↦
        Sum.elim (fun p : Fin M × Fin K ↦ gHat ρt β Φ ω p.1 p.2)
          (fun p : Fin M × Fin K ↦ gTilde ρt β Φ ω p.1 p.2) idx.1) := by
  let T : Finset ((Fin M × Fin K) ⊕ (Fin M × Fin K)) := (S m).image fun k ↦ Sum.inl (m, k)
  have hm : ∀ idx : (Fin M × Fin K) ⊕ (Fin M × Fin K), Measurable (Sum.elim (fun (p : Fin M ×
      Fin K) (ω : UplinkPilotSpace M K τt N) ↦ gHat ρt β Φ ω p.1 p.2) (fun (p : Fin M × Fin K)
      (ω : UplinkPilotSpace M K τt N) ↦ gTilde ρt β Φ ω p.1 p.2) idx) := fun idx ↦ by
    rcases idx with ⟨m', k'⟩ | ⟨m', k'⟩
    exacts [measurable_gHat ρt β Φ m' k', measurable_gTilde ρt β Φ m' k']
  have hind := (iIndepFun_gHat_gTilde ρt β hΦ hρ hβ).indepFun_finset T Tᶜ disjoint_compl_right hm
  let φ : (↥T → Fin N → ℂ) → Matrix (Fin N) (Fin (S m).card) ℂ := fun q ↦ Matrix.of fun n j ↦
    q ⟨Sum.inl (m, (S m).orderEmbOfFin rfl j),
      Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem (S m) rfl j)⟩ n
  have hφ : Measurable φ :=
    Measurable.of_eval_matrix _ fun n _ ↦ (measurable_pi_apply n).comp (measurable_pi_apply _)
  convert hind.comp hφ measurable_id using 1
  · funext ω; ext n j; rfl
  · funext ω idx; rcases idx with ⟨⟨m', k'⟩ | ⟨m', k'⟩, _⟩ <;> rfl

/-- The normalized strong-UE estimate matrix `Z_m` at AP `m` is independent of all estimation
errors `g̃_{m'k'}`, all weak-UE estimates at AP `m`, and all estimates at other APs `m' ≠ m`. -/
theorem indepFun_normalizedEstimateMatrix_rest {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) (hρ : 0 ≤ ρt) (hβ : ∀ m' k', 0 ≤ β m' k') :
    (fun ω : UplinkPilotSpace M K τt N ↦ normalizedEstimateMatrix ρt β Φ S ω m)
      ⟂ᵢ[uplinkPilotMeasure M K τt N] (fun ω (idx : ↥(((S m).image (fun k : Fin K ↦
          (Sum.inl (m, k) : (Fin M × Fin K) ⊕ (Fin M × Fin K))))ᶜ)) ↦
        Sum.elim (fun p : Fin M × Fin K ↦ gHat ρt β Φ ω p.1 p.2)
          (fun p : Fin M × Fin K ↦ gTilde ρt β Φ ω p.1 p.2) idx.1) := by
  let ψ : Matrix (Fin N) (Fin (S m).card) ℂ → Matrix (Fin N) (Fin (S m).card) ℂ := fun G ↦
    Matrix.of fun n j ↦ ((Real.sqrt (mmseGain (τt : ℝ) ρt
      (β m ((S m).orderEmbOfFin rfl j)))) : ℂ)⁻¹ * G n j
  rw [show (fun ω : UplinkPilotSpace M K τt N ↦ normalizedEstimateMatrix ρt β Φ S ω m) =
      ψ ∘ fun ω ↦ estimateMatrix ρt β Φ S ω m from funext fun ω ↦ by ext n j; rfl]
  exact (indepFun_estimateMatrix_rest ρt β hΦ S m hρ hβ).comp (Measurable.of_eval_matrix _
    fun _ _ ↦ measurable_const.mul Matrix.measurable_apply) measurable_id

end Papers.arxiv_2404_17263
