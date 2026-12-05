module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Merkley, Alice Y. Nam, Y. Kate Hong,
   Pulkit Grover, "Message-Relevant Dimension Reduction of Neural Populations", arXiv:2407.02450
   (v1), https://arxiv.org/abs/2407.02450v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02450.GaussianCovariance

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring

/-!
# Sufficiency of Regression Projection for Jointly Gaussian Systems (Theorem 2)

Formalization of Appendix A Theorem 2 (`\\label{thm:sufficiency}`, eqs. (12)–(13)) from Merkley,
Nam, Hong, and Grover (`arXiv:2407.02450v1`).

## Main declarations

- `Papers.arxiv_2407_02450.gaussian_regression_sufficiency`:
  **Theorem 2** (`\\label{thm:sufficiency}`), proving under standard Lean axioms that for
  $(M, X) \\sim \\mathcal{N}(0, \\Sigma)$ with full-rank $\\Sigma_X$ and
  $v = \\gamma \\Sigma_X^{-1} \\Sigma_{XM}$ ($\\gamma \\neq 0$), the Markov chain
  $M - v^{\\mathsf{T}} X - X$
  (`MForwards (multivariateGaussian 0 Sigma) msgRV (projRV v) dataRV`) holds.
- `Papers.arxiv_2407_02450.gaussian_sufficiency_fin_two_witness`:
  concrete 2-neuron non-degenerate jointly Gaussian witness verifying Theorem 2.
-/

@[expose] public section

open InformationTheory Matrix MeasureTheory ProbabilityTheory RealInnerProductSpace
  TauCeti.Probability
open scoped ENNReal Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2407_02450

section TheoremTwo

variable {n : ℕ}

/-- **Theorem 2** (`\label{thm:sufficiency}`, Appendix A): Suppose
$(M, X) \sim \mathcal{N}(0, \Sigma)$ on `EuclideanSpace ℝ (Fin 1 ⊕ Fin n)` with positive
semidefinite joint covariance $\Sigma$ and full-rank marginal data covariance $\Sigma_X$
nonzero scalar $\gamma \neq 0$, the regression projection $v = \gamma \Sigma_X^{-1} \Sigma_{XM}$
yields a sufficient representation $v^{\mathsf{T}} X$ of $M$: the Markov chain
$$M - v^{\mathsf{T}} X - X$$
holds (`MForwards (multivariateGaussian 0 Sigma) msgRV (projRV v) dataRV`). -/
theorem gaussian_regression_sufficiency
    {Sigma : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    (hUnit : IsUnit (dataCovBlock Sigma).det) {gamma : ℝ} (hgamma : gamma ≠ 0) :
    let v : Fin n → ℝ := gamma • ((dataCovBlock Sigma)⁻¹ *ᵥ crossCovVec Sigma)
    MForwards (multivariateGaussian 0 Sigma) msgRV (projRV v) dataRV (measurable_projRV v) := by
  dsimp only
  set P : Measure (EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) := multivariateGaussian 0 Sigma
  set SigmaX := dataCovBlock Sigma
  set SigmaXM := crossCovVec Sigma
  set v : Fin n → ℝ := gamma • (SigmaX⁻¹ *ᵥ SigmaXM)
  set c : ℝ := v ⬝ᵥ (SigmaX *ᵥ v)
  set a : ℝ := if c = 0 then 0 else (SigmaXM ⬝ᵥ v) / c
  set b : Fin n → ℝ := if c = 0 then 0 else c⁻¹ • (SigmaX *ᵥ v)
  let Y : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) → ℝ := projRV v
  let U : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) → ℝ := fun ω ↦ msgRV ω - a * Y ω
  let W : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ dataRV ω - Y ω • WithLp.toLp 2 b
  have hY : Measurable Y := measurable_projRV v
  have hU : Measurable U := measurable_msgRV.sub (measurable_const.mul hY)
  have hW : Measurable W := measurable_dataRV.sub (hY.smul_const (WithLp.toLp 2 b))
  let L := residualTransformMatrix v a b
  let S : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ℝ := L * Sigma * Lᵀ
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma.mul_mul_conjTranspose_same L
  have hmapL : P.map L.toEuclideanLin = multivariateGaussian 0 S := by
    have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin n)) hSigma L 0
    simpa [P, S] using h
  -- Product Gaussian law of `(Y, U, W)` via characteristic / covariance equality (`IsGaussian.ext`)
  let e : (ℝ × ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) :=
    { toLinearEquiv :=
      { toFun := fun t ↦ WithLp.toLp 2 fun r : Fin 1 ⊕ (Fin 1 ⊕ Fin n) ↦ match r with
          | Sum.inl _ => t.1
          | Sum.inr (Sum.inl _) => t.2.1
          | Sum.inr (Sum.inr i) => t.2.2 i
        invFun := fun z ↦ (z (Sum.inl 0), (z (Sum.inr (Sum.inl 0)),
          WithLp.toLp 2 fun i ↦ z (Sum.inr (Sum.inr i))))
        left_inv := fun ⟨y, u, w⟩ ↦ by
          ext <;> rfl
        right_inv := fun z ↦ by
          ext r
          rcases r with r0 | (r1 | i)
          · fin_cases r0; rfl
          · fin_cases r1; rfl
          · rfl
        map_add' := fun t₁ t₂ ↦ by
          ext r
          rcases r with r0 | (r1 | i) <;> rfl
        map_smul' := fun r t ↦ by
          ext s
          rcases s with r0 | (r1 | i) <;> rfl }
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
        rcases r with r0 | (r1 | i)
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact (PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_snd)
      continuous_invFun := by
        refine (PiLp.continuous_apply 2 _ (Sum.inl 0)).prodMk
          ((PiLp.continuous_apply 2 _ (Sum.inr (Sum.inl 0))).prodMk
            ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
              PiLp.continuous_apply 2 _ (Sum.inr (Sum.inr i))))) }
  have hcomp_e : ∀ ω, e.toContinuousLinearMap (Y ω, (U ω, W ω)) = L.toEuclideanLin ω := fun ω ↦ by
    rw [residualTransformMatrix_toEuclideanLin]
    ext r
    rcases r with r0 | (r1 | i) <;> rfl
  let ν : Measure (EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n))) :=
    ((P.map Y).prod ((P.map U).prod (P.map W))).map e.toContinuousLinearMap
  have hY_gauss : IsGaussian (P.map Y) := by
    let LY : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) →L[ℝ] ℝ :=
      ({ toFun := Y
         map_add' := fun x y ↦ by
           simp [Y, projRV_apply, dotProduct, mul_add, Finset.sum_add_distrib]
         map_smul' := fun r x ↦ by
           simp only [Y, projRV_apply, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
             RingHom.id_apply]
           simp_rw [mul_left_comm _ r, ← Finset.mul_sum] } :
        EuclideanSpace ℝ (Fin 1 ⊕ Fin n) →ₗ[ℝ] ℝ).toContinuousLinearMap
    change IsGaussian (P.map LY)
    infer_instance
  have hU_gauss : IsGaussian (P.map U) := by
    let LU : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) →L[ℝ] ℝ :=
      ({ toFun := U
         map_add' := fun x y ↦ by
           simp [U, msgRV_apply, Y, projRV_apply, dotProduct, mul_add, Finset.sum_add_distrib]
           ring
         map_smul' := fun r x ↦ by
           simp only [U, msgRV_apply, Y, projRV_apply, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
             smul_eq_mul, RingHom.id_apply]
           simp_rw [mul_left_comm _ r, ← Finset.mul_sum]
           ring } :
        EuclideanSpace ℝ (Fin 1 ⊕ Fin n) →ₗ[ℝ] ℝ).toContinuousLinearMap
    change IsGaussian (P.map LU)
    infer_instance
  have hW_gauss : IsGaussian (P.map W) := by
    let LW : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ({ toFun := W
         map_add' := fun x y ↦ by
           ext i
           simp [W, dataRV_apply, Y, projRV_apply, dotProduct, mul_add, Finset.sum_add_distrib]
           ring
         map_smul' := fun r x ↦ by
           ext i
           simp only [W, dataRV_apply, Y, projRV_apply, dotProduct, WithLp.ofLp_sub,
             WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
           simp_rw [mul_left_comm _ r, ← Finset.mul_sum]
           ring } :
        EuclideanSpace ℝ (Fin 1 ⊕ Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)).toContinuousLinearMap
    change IsGaussian (P.map LW)
    infer_instance
  have hν_gauss : IsGaussian ν := by
    dsimp only [ν]
    infer_instance
  have hL_gauss : IsGaussian (P.map L.toEuclideanLin) := by
    rw [hmapL]
    infer_instance
  have h_eq_law : P.map L.toEuclideanLin = ν := by
    refine IsGaussian.ext ?_ ?_
    · simp only [id_eq]
      rw [hmapL, integral_id_multivariateGaussian]
      -- Mean of `ν` is `0` since `Y, U, W` are linear images of `multivariateGaussian 0 Sigma`
      let evalCLM (idx : Fin 1 ⊕ Fin n) : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj idx).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ⊕ Fin n ↦ ℝ)).toContinuousLinearMap
      have hcoord : ∀ idx : Fin 1 ⊕ Fin n,
          ∫ ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n), ω idx ∂P = 0 := fun idx ↦ by
        have hcomm := ContinuousLinearMap.integral_comp_comm
          (evalCLM idx) (IsGaussian.integrable_id (μ := P))
        have h0 : (∫ ω, ω ∂P) idx = 0 := by
          rw [integral_id_multivariateGaussian]
          rfl
        simpa [evalCLM, h0] using hcomm
      have hint_coord_int : ∀ idx : Fin 1 ⊕ Fin n,
          Integrable (fun ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) ↦ ω idx) P := fun idx ↦
        (evalCLM idx).integrable_comp (IsGaussian.integrable_id (μ := P))
      have hint_finset : ∀ s : Finset (Fin n),
          Integrable (fun ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) ↦ ∑ i ∈ s, v i * ω (Sum.inr i)) P :=
        fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b s' hb ih' =>
            simp_rw [Finset.sum_insert hb]
            exact ((hint_coord_int (Sum.inr b)).const_mul (v b)).add ih'
      have hint_Y : ∫ y, y ∂(P.map Y) = 0 := by
        rw [integral_map (f := fun y : ℝ ↦ y) hY.aemeasurable (by fun_prop)]
        have hlin : (∫ ω, Y ω ∂P) = (∑ i : Fin n, v i * (∫ ω, ω (Sum.inr i) ∂P)) := by
          simp only [Y, projRV_apply, dotProduct]
          have hsum : ∀ s : Finset (Fin n),
              (∫ ω : EuclideanSpace ℝ (Fin 1 ⊕ Fin n), ∑ i ∈ s, v i * ω (Sum.inr i) ∂P) =
                ∑ i ∈ s, v i * (∫ ω, ω (Sum.inr i) ∂P) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              rw [integral_add ((hint_coord_int (Sum.inr a)).const_mul (v a)) (hint_finset s),
                integral_const_mul, ih]
          exact hsum Finset.univ
        simp [hlin, hcoord]
      have hint_Y' : ∫ ω, Y ω ∂P = 0 := by
        rw [← integral_map (f := fun y : ℝ ↦ y) hY.aemeasurable (by fun_prop)]
        exact hint_Y
      have hYi : Integrable Y P := by
        have hY_id : Integrable (fun y : ℝ ↦ y) (P.map Y) := IsGaussian.integrable_id (μ := P.map Y)
        rwa [integrable_map_measure hY_id.aestronglyMeasurable hY.aemeasurable] at hY_id
      have hint_U : ∫ u, u ∂(P.map U) = 0 := by
        rw [integral_map (f := fun u : ℝ ↦ u) hU.aemeasurable (by fun_prop)]
        simp only [U, msgRV_apply]
        rw [integral_sub (hint_coord_int (Sum.inl 0)) (hYi.const_mul a),
          integral_const_mul, hcoord (Sum.inl 0), hint_Y', mul_zero, sub_zero]
      have hint_W : ∫ w, w ∂(P.map W) = 0 := by
        rw [integral_map (f := fun w : EuclideanSpace ℝ (Fin n) ↦ w) hW.aemeasurable (by fun_prop)]
        ext i
        let evalCLMn (idx : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj idx).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
        have hW_id : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ w) (P.map W) :=
          IsGaussian.integrable_id (μ := P.map W)
        have hWi : Integrable W P := by
          rwa [integrable_map_measure hW_id.aestronglyMeasurable hW.aemeasurable] at hW_id
        have hproj_i : (∫ ω, W ω ∂P) i = ∫ ω, W ω i ∂P := by
          have h := ContinuousLinearMap.integral_comp_comm (evalCLMn i) hWi
          simpa [evalCLMn] using h.symm
        rw [hproj_i]
        simp only [W, dataRV_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [integral_sub (hint_coord_int (Sum.inr i)) (hYi.mul_const (b i)),
          integral_mul_const, hcoord (Sum.inr i), hint_Y', zero_mul, sub_zero]
        rfl
      have h_id_ν : ∫ z, z ∂ν = 0 := by
        dsimp only [ν]
        rw [integral_map (f := fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z)
          (by fun_prop) (by fun_prop)]
        simp only [ContinuousLinearEquiv.coe_coe]
        let evalCLMn (idx : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj idx).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
        let evalCLM3 (idx : Fin 1 ⊕ (Fin 1 ⊕ Fin n)) :
            EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj idx).comp
            (PiLp.continuousLinearEquiv 2 ℝ
              (fun _ : Fin 1 ⊕ (Fin 1 ⊕ Fin n) ↦ ℝ)).toContinuousLinearMap
        ext r
        rcases r with r0 | (r1 | i)
        · rw [Fin.eq_zero r0]
          have hcoord_eq : (∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), (e x) (Sum.inl 0)
              ∂((P.map Y).prod ((P.map U).prod (P.map W)))) = ∫ y, y ∂(P.map Y) := by
            have hmap1 : ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), x.1
                ∂((P.map Y).prod ((P.map U).prod (P.map W))) =
                ∫ y, y ∂(((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.fst) :=
              (integral_map (f := fun y : ℝ ↦ y) measurable_fst.aemeasurable (by fun_prop)).symm
            simpa [e] using hmap1
          have h1 : (∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), e x
              ∂((P.map Y).prod ((P.map U).prod (P.map W)))) (Sum.inl 0) =
              ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), (e x) (Sum.inl 0)
                ∂((P.map Y).prod ((P.map U).prod (P.map W))) := by
            have h := ContinuousLinearMap.integral_comp_comm
              (evalCLM3 (Sum.inl 0))
              (e.toContinuousLinearMap.integrable_comp
                (IsGaussian.integrable_id (μ := (P.map Y).prod ((P.map U).prod (P.map W)))))
            simpa [evalCLM3] using h.symm
          rw [h1, hcoord_eq, hint_Y]
          rfl
        · rw [Fin.eq_zero r1]
          have hcoord_eq : (∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), (e x) (Sum.inr (Sum.inl 0))
              ∂((P.map Y).prod ((P.map U).prod (P.map W)))) = ∫ u, u ∂(P.map U) := by
            have hmap2 : ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), x.2.1
                ∂((P.map Y).prod ((P.map U).prod (P.map W))) =
                ∫ u, u ∂((((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.snd).map Prod.fst) :=
              calc ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), x.2.1
                    ∂((P.map Y).prod ((P.map U).prod (P.map W)))
                  = ∫ q : ℝ × EuclideanSpace ℝ (Fin n), q.1
                      ∂(((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.snd) :=
                    (integral_map (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1)
                      measurable_snd.aemeasurable (by fun_prop)).symm
                _ = ∫ u, u
                      ∂((((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.snd).map Prod.fst) :=
                    (integral_map (f := fun u : ℝ ↦ u)
                      measurable_fst.aemeasurable (by fun_prop)).symm
            simpa [e] using hmap2
          have h1 : (∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), e x
              ∂((P.map Y).prod ((P.map U).prod (P.map W)))) (Sum.inr (Sum.inl 0)) =
              ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), (e x) (Sum.inr (Sum.inl 0))
                ∂((P.map Y).prod ((P.map U).prod (P.map W))) := by
            have h := ContinuousLinearMap.integral_comp_comm
              (evalCLM3 (Sum.inr (Sum.inl 0)))
              (e.toContinuousLinearMap.integrable_comp
                (IsGaussian.integrable_id (μ := (P.map Y).prod ((P.map U).prod (P.map W)))))
            simpa [evalCLM3] using h.symm
          rw [h1, hcoord_eq, hint_U]
          rfl
        · have hcoord_eq : (∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), (e x) (Sum.inr (Sum.inr i))
              ∂((P.map Y).prod ((P.map U).prod (P.map W)))) = (∫ w, w ∂(P.map W)) i := by
            have hproj_w : (∫ w, w ∂(P.map W)) i = ∫ w, w i ∂(P.map W) := by
              have h := ContinuousLinearMap.integral_comp_comm
                (evalCLMn i) (IsGaussian.integrable_id (μ := P.map W))
              simpa [evalCLMn] using h.symm
            rw [hproj_w]
            have hmap3 : ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), x.2.2 i
                ∂((P.map Y).prod ((P.map U).prod (P.map W))) =
                ∫ w, w i
                  ∂((((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.snd).map Prod.snd) :=
              calc ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), x.2.2 i
                    ∂((P.map Y).prod ((P.map U).prod (P.map W)))
                  = ∫ q : ℝ × EuclideanSpace ℝ (Fin n), q.2 i
                      ∂(((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.snd) :=
                    (integral_map (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2 i)
                      measurable_snd.aemeasurable (by fun_prop)).symm
                _ = ∫ w, w i
                      ∂((((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.snd).map Prod.snd) :=
                    (integral_map (f := fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
                      measurable_snd.aemeasurable (by fun_prop)).symm
            simpa [e] using hmap3
          have h1 : (∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), e x
              ∂((P.map Y).prod ((P.map U).prod (P.map W)))) (Sum.inr (Sum.inr i)) =
              ∫ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n), (e x) (Sum.inr (Sum.inr i))
                ∂((P.map Y).prod ((P.map U).prod (P.map W))) := by
            have h := ContinuousLinearMap.integral_comp_comm
              (evalCLM3 (Sum.inr (Sum.inr i)))
              (e.toContinuousLinearMap.integrable_comp
                (IsGaussian.integrable_id (μ := (P.map Y).prod ((P.map U).prod (P.map W)))))
            simpa [evalCLM3] using h.symm
          rw [h1, hcoord_eq, hint_W]
          rfl
      exact h_id_ν.symm
    · -- Covariance bilinear forms of `P.map L.toEuclideanLin` and `ν` agree on every pair
      ext p q
      have hcov_L : covarianceBilin (P.map L.toEuclideanLin) p q = p ⬝ᵥ (S *ᵥ q) := by
        rw [hmapL, covarianceBilin_multivariateGaussian hS_psd]
      have hblock := residual_cov_block_diagonal hSigma hUnit hgamma
      dsimp only at hblock
      -- Diagonal blocks of `ν` match `P.map L.toEuclideanLin` (same marginals), off-diagonals
      -- are 0!
      dsimp only [ν]
      rw [hcov_L, covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
      have h_decomp_p : ∀ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n),
          ⟪p, e x⟫ = p (Sum.inl 0) * x.1 + p (Sum.inr (Sum.inl 0)) * x.2.1 +
            ∑ i : Fin n, p (Sum.inr (Sum.inr i)) * x.2.2 i := fun x ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e, dotProduct, Fintype.sum_sum_type, mul_comm, add_assoc]
      have h_decomp_q : ∀ x : ℝ × ℝ × EuclideanSpace ℝ (Fin n),
          ⟪q, e x⟫ = q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
            ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j := fun x ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e, dotProduct, Fintype.sum_sum_type, mul_comm, add_assoc]
      -- Expand both sides into the 3×3 block sum using `hblock` for off-diagonal terms
      have hdiag1 : cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.1,
          fun x ↦ x.1; (P.map Y).prod ((P.map U).prod (P.map W))] =
          S (Sum.inl 0) (Sum.inl 0) := by
        have h1 : (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.1) =
            (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inl 0)) ∘ e := rfl
        rw [h1, ← covariance_map (by fun_prop) (by fun_prop) e.continuous.aemeasurable]
        have hsame : cov[fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inl 0),
            fun z ↦ z (Sum.inl 0); ν] =
            cov[fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inl 0),
              fun z ↦ z (Sum.inl 0); P.map L.toEuclideanLin] := by
          have hm1 : ν.map (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inl 0)) =
              P.map Y := by
            dsimp only [ν]
            simp only [ContinuousLinearEquiv.coe_coe]
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            have : (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inl 0)) ∘ e =
                Prod.fst := rfl
            rw [this, Measure.map_fst_prod, measure_univ, one_smul]
          have hm2 : (P.map L.toEuclideanLin).map
              (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inl 0)) =
              P.map Y := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            congr 1
            ext ω
            exact congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inl 0))
              (hcomp_e ω).symm
          have hcov_coord : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n))),
              cov[fun z ↦ z (Sum.inl 0), fun z ↦ z (Sum.inl 0); μ] =
              cov[fun x : ℝ ↦ x, fun x : ℝ ↦ x;
                μ.map (fun z ↦ z (Sum.inl 0))] := fun μ ↦ by
            rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
            rfl
          rw [hcov_coord ν, hcov_coord (P.map L.toEuclideanLin), hm1, hm2]
        dsimp only [ν] at hsame
        simp only [ContinuousLinearEquiv.coe_coe] at hsame
        rw [hsame, hmapL, covariance_eval_multivariateGaussian hS_psd]
      have hdiag2 : cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1,
          fun x ↦ x.2.1; (P.map Y).prod ((P.map U).prod (P.map W))] =
          S (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) := by
        have h1 : (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1) =
            (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              z (Sum.inr (Sum.inl 0))) ∘ e := rfl
        rw [h1, ← covariance_map (by fun_prop) (by fun_prop) e.continuous.aemeasurable]
        have hsame : cov[fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              z (Sum.inr (Sum.inl 0)),
            fun z ↦ z (Sum.inr (Sum.inl 0)); ν] =
            cov[fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inr (Sum.inl 0)),
              fun z ↦ z (Sum.inr (Sum.inl 0)); P.map L.toEuclideanLin] := by
          have hm1 : ν.map (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              z (Sum.inr (Sum.inl 0))) = P.map U := by
            dsimp only [ν]
            simp only [ContinuousLinearEquiv.coe_coe]
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            have hcomp : ((fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
                z (Sum.inr (Sum.inl 0))) ∘ e) = Prod.fst ∘ Prod.snd := rfl
            rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
              Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod,
              measure_univ, one_smul]
          have hm2 : (P.map L.toEuclideanLin).map
              (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦ z (Sum.inr (Sum.inl 0))) =
              P.map U := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            congr 1
            ext ω
            exact congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              z (Sum.inr (Sum.inl 0))) (hcomp_e ω).symm
          have hcov_coord : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n))),
              cov[fun z ↦ z (Sum.inr (Sum.inl 0)), fun z ↦ z (Sum.inr (Sum.inl 0)); μ] =
              cov[fun x : ℝ ↦ x, fun x : ℝ ↦ x;
                μ.map (fun z ↦ z (Sum.inr (Sum.inl 0)))] := fun μ ↦ by
            rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
            rfl
          rw [hcov_coord ν, hcov_coord (P.map L.toEuclideanLin), hm1, hm2]
        dsimp only [ν] at hsame
        simp only [ContinuousLinearEquiv.coe_coe] at hsame
        rw [hsame, hmapL, covariance_eval_multivariateGaussian hS_psd]
      have hdiag3 : ∀ i j : Fin n,
          cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 i,
            fun x ↦ x.2.2 j; (P.map Y).prod ((P.map U).prod (P.map W))] =
            S (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := by
        intro i j
        have h1 : (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 i) =
            (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              z (Sum.inr (Sum.inr i))) ∘ e := rfl
        have h2 : (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 j) =
            (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              z (Sum.inr (Sum.inr j))) ∘ e := rfl
        rw [h1, h2, ← covariance_map (by fun_prop) (by fun_prop) e.continuous.aemeasurable]
        have hm1 : ν.map (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
            WithLp.toLp 2 fun k ↦ z (Sum.inr (Sum.inr k))) = P.map W := by
          dsimp only [ν]
          simp only [ContinuousLinearEquiv.coe_coe]
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          have hcomp : ((fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              WithLp.toLp 2 fun k ↦ z (Sum.inr (Sum.inr k))) ∘ e) = Prod.snd ∘ Prod.snd := by
            ext ⟨y, u, w⟩ k
            rfl
          rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
            Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod,
            measure_univ, one_smul]
        have hm2 : (P.map L.toEuclideanLin).map
            (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
              WithLp.toLp 2 fun k ↦ z (Sum.inr (Sum.inr k))) = P.map W := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          congr 1
          ext ω k
          exact congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ↦
            z (Sum.inr (Sum.inr k))) (hcomp_e ω).symm
        have hcov_proj : ∀ μ : Measure (EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n))),
            cov[fun z ↦ z (Sum.inr (Sum.inr i)), fun z ↦ z (Sum.inr (Sum.inr j)); μ] =
            cov[fun w : EuclideanSpace ℝ (Fin n) ↦ w i, fun w ↦ w j;
              μ.map (fun z ↦ WithLp.toLp 2 fun k ↦ z (Sum.inr (Sum.inr k)))] := fun μ ↦ by
          rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
          rfl
        have hsame : cov[fun z ↦ z (Sum.inr (Sum.inr i)), fun z ↦ z (Sum.inr (Sum.inr j)); ν] =
            cov[fun z ↦ z (Sum.inr (Sum.inr i)), fun z ↦ z (Sum.inr (Sum.inr j));
              P.map L.toEuclideanLin] := by
          rw [hcov_proj ν, hcov_proj (P.map L.toEuclideanLin), hm1, hm2]
        dsimp only [ν] at hsame
        simp only [ContinuousLinearEquiv.coe_coe] at hsame
        rw [hsame, hmapL, covariance_eval_multivariateGaussian hS_psd]
      -- Off-diagonal covariances vanish under `(P.map Y).prod ((P.map U).prod (P.map W))`
      have m1 : MemLp (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.1) 2
          ((P.map Y).prod ((P.map U).prod (P.map W))) :=
        (IsGaussian.memLp_two_id (μ := P.map Y)).comp_fst ((P.map U).prod (P.map W))
      have m2 : MemLp (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1) 2
          ((P.map Y).prod ((P.map U).prod (P.map W))) :=
        ((IsGaussian.memLp_two_id (μ := P.map U)).comp_fst (P.map W)).comp_snd (P.map Y)
      have m3 : ∀ i : Fin n, MemLp (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 i) 2
          ((P.map Y).prod ((P.map U).prod (P.map W))) := fun i ↦
        ((((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap.comp_memLp'
          (IsGaussian.memLp_two_id (μ := P.map W))).eval i).comp_snd (P.map U)).comp_snd (P.map Y)
      have hind_fst_snd : (Prod.fst : ℝ × ℝ × EuclideanSpace ℝ (Fin n) → ℝ) ⟂ᵢ[(P.map Y).prod
          ((P.map U).prod (P.map W))] Prod.snd := by
        rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
        simp [Measure.map_fst_prod, Measure.map_snd_prod]
      have h12_prod : cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.1,
          fun x ↦ x.2.1; (P.map Y).prod ((P.map U).prod (P.map W))] = 0 :=
        (hind_fst_snd.comp measurable_id measurable_fst).covariance_eq_zero m1 m2
      have h13_prod : ∀ j : Fin n, cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.1,
          fun x ↦ x.2.2 j; (P.map Y).prod ((P.map U).prod (P.map W))] = 0 := fun j ↦
        (hind_fst_snd.comp measurable_id
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.comp
            measurable_snd)).covariance_eq_zero m1 (m3 j)
      have h23_prod : ∀ j : Fin n, cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1,
          fun x ↦ x.2.2 j; (P.map Y).prod ((P.map U).prod (P.map W))] = 0 := fun j ↦ by
        refine IndepFun.covariance_eq_zero ?_ m2 (m3 j)
        have hind : (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1) ⟂ᵢ[(P.map Y).prod
            ((P.map U).prod (P.map W))] (fun x ↦ x.2.2) := by
          rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
          have h1 : ((P.map Y).prod ((P.map U).prod (P.map W))).map
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ (x.2.1, x.2.2)) =
              (P.map U).prod (P.map W) := by
            change ((P.map Y).prod ((P.map U).prod (P.map W))).map Prod.snd =
              (P.map U).prod (P.map W)
            rw [Measure.map_snd_prod, measure_univ, one_smul]
          have h2 : ((P.map Y).prod ((P.map U).prod (P.map W))).map
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1) = P.map U := by
            have hcomp : (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1) =
                Prod.fst ∘ Prod.snd := rfl
            rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
              Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod,
              measure_univ, one_smul]
          have h3 : ((P.map Y).prod ((P.map U).prod (P.map W))).map
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2) = P.map W := by
            have hcomp : (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2) =
                Prod.snd ∘ Prod.snd := rfl
            rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
              Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod,
              measure_univ, one_smul]
          rw [h1, h2, h3]
        exact hind.comp measurable_id (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable
      -- Assemble bilinear expansion of `cov[⟪p, e ·⟫, ⟪q, e ·⟫]` and match `p ⬝ᵥ (S *ᵥ q)`
      have h_lhs : cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ ⟪p, e x⟫,
          fun x ↦ ⟪q, e x⟫; (P.map Y).prod ((P.map U).prod (P.map W))] =
          p (Sum.inl 0) * q (Sum.inl 0) * S (Sum.inl 0) (Sum.inl 0) +
            p (Sum.inr (Sum.inl 0)) * q (Sum.inr (Sum.inl 0)) *
              S (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) +
            ∑ i : Fin n, ∑ j : Fin n,
              p (Sum.inr (Sum.inr i)) * q (Sum.inr (Sum.inr j)) *
                S (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := by
        simp_rw [h_decomp_p, h_decomp_q]
        have hm3_finset : ∀ (c : Fin n → ℝ) (s : Finset (Fin n)),
            MemLp (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, c i * x.2.2 i) 2
              ((P.map Y).prod ((P.map U).prod (P.map W))) := fun c s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ((m3 a).const_mul (c a)).add ih
        have hm3_sum : ∀ c : Fin n → ℝ,
            MemLp (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, c i * x.2.2 i) 2
              ((P.map Y).prod ((P.map U).prod (P.map W))) := fun c ↦ hm3_finset c Finset.univ
        have hcov_sum_left : ∀ (c : Fin n → ℝ)
            (g : ℝ × ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
            MemLp g 2 ((P.map Y).prod ((P.map U).prod (P.map W))) →
            cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, c i * x.2.2 i,
              g; (P.map Y).prod ((P.map U).prod (P.map W))] =
            ∑ i : Fin n, c i * cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 i,
              g; (P.map Y).prod ((P.map U).prod (P.map W))] := by
          intro c g hg
          have hfin : ∀ s : Finset (Fin n),
              cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, c i * x.2.2 i,
                g; (P.map Y).prod ((P.map U).prod (P.map W))] =
              ∑ i ∈ s, c i * cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 i,
                g; (P.map Y).prod ((P.map U).prod (P.map W))] := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              have h_ins : cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                  ∑ i ∈ insert a s, c i * x.2.2 i,
                  g; (P.map Y).prod ((P.map U).prod (P.map W))] =
                cov[(fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ c a * x.2.2 a) +
                  (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, c i * x.2.2 i),
                  g; (P.map Y).prod ((P.map U).prod (P.map W))] := by
                congr 1; ext x; simp [Finset.sum_insert ha]
              rw [h_ins, covariance_add_left ((m3 a).const_mul (c a)) (hm3_finset c s) hg,
                Finset.sum_insert ha, ih]
              congr 1
              exact covariance_const_mul_left (c a)
          exact hfin Finset.univ
        have hcov_right : ∀ (f : ℝ × ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
            MemLp f 2 ((P.map Y).prod ((P.map U).prod (P.map W))) →
            cov[f, fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
              q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
                ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j;
              (P.map Y).prod ((P.map U).prod (P.map W))] =
            q (Sum.inl 0) * cov[f, fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.1;
              (P.map Y).prod ((P.map U).prod (P.map W))] +
            q (Sum.inr (Sum.inl 0)) * cov[f, fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1;
              (P.map Y).prod ((P.map U).prod (P.map W))] +
            ∑ j : Fin n, q (Sum.inr (Sum.inr j)) *
              cov[f, fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 j;
                (P.map Y).prod ((P.map U).prod (P.map W))] := by
          intro f hf
          rw [covariance_comm f]
          have hr1 : cov[(fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1) +
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j),
              f; (P.map Y).prod ((P.map U).prod (P.map W))] =
            cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1,
              f; (P.map Y).prod ((P.map U).prod (P.map W))] +
            cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j,
              f; (P.map Y).prod ((P.map U).prod (P.map W))] :=
            covariance_add_left ((m1.const_mul _).add (m2.const_mul _)) (hm3_sum _) hf
          have hr2 : cov[(fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ q (Sum.inl 0) * x.1) +
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ q (Sum.inr (Sum.inl 0)) * x.2.1),
              f; (P.map Y).prod ((P.map U).prod (P.map W))] =
            cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ q (Sum.inl 0) * x.1,
              f; (P.map Y).prod ((P.map U).prod (P.map W))] +
            cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ q (Sum.inr (Sum.inl 0)) * x.2.1,
              f; (P.map Y).prod ((P.map U).prod (P.map W))] :=
            covariance_add_left (m1.const_mul _) (m2.const_mul _) hf
          change cov[(fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1) +
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j),
              f; (P.map Y).prod ((P.map U).prod (P.map W))] = _
          rw [hr1]
          change cov[(fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ q (Sum.inl 0) * x.1) +
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ q (Sum.inr (Sum.inl 0)) * x.2.1),
              f; (P.map Y).prod ((P.map U).prod (P.map W))] + _ = _
          rw [hr2, covariance_const_mul_left, covariance_const_mul_left,
            hcov_sum_left (fun j : Fin n ↦ q (Sum.inr (Sum.inr j))) f hf]
          simp only [covariance_comm _ f]
        have hstep1 := covariance_add_left
          (X := fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
            p (Sum.inl 0) * x.1 + p (Sum.inr (Sum.inl 0)) * x.2.1)
          (Y := fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
            ∑ i : Fin n, p (Sum.inr (Sum.inr i)) * x.2.2 i)
          (Z := fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
            q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
              ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j)
          ((m1.const_mul _).add (m2.const_mul _)) (hm3_sum _)
          (((m1.const_mul _).add (m2.const_mul _)).add (hm3_sum _))
        have hstep2 := covariance_add_left
          (X := fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ p (Sum.inl 0) * x.1)
          (Y := fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ p (Sum.inr (Sum.inl 0)) * x.2.1)
          (Z := fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
            q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
              ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j)
          (m1.const_mul _) (m2.const_mul _)
          (((m1.const_mul _).add (m2.const_mul _)).add (hm3_sum _))
        have h_eq1 : cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
            p (Sum.inl 0) * x.1 + p (Sum.inr (Sum.inl 0)) * x.2.1 +
              ∑ i : Fin n, p (Sum.inr (Sum.inr i)) * x.2.2 i,
            fun x ↦ q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
              ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j;
            (P.map Y).prod ((P.map U).prod (P.map W))] =
            cov[(fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                p (Sum.inl 0) * x.1 + p (Sum.inr (Sum.inl 0)) * x.2.1) +
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
                ∑ i : Fin n, p (Sum.inr (Sum.inr i)) * x.2.2 i),
              fun x ↦ q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
                ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j;
              (P.map Y).prod ((P.map U).prod (P.map W))] := rfl
        have h_eq2 : cov[fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
            p (Sum.inl 0) * x.1 + p (Sum.inr (Sum.inl 0)) * x.2.1,
            fun x ↦ q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
              ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j;
            (P.map Y).prod ((P.map U).prod (P.map W))] =
            cov[(fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ p (Sum.inl 0) * x.1) +
              (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ p (Sum.inr (Sum.inl 0)) * x.2.1),
              fun x ↦ q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
                ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j;
              (P.map Y).prod ((P.map U).prod (P.map W))] := rfl
        have hg_mem : MemLp (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
            q (Sum.inl 0) * x.1 + q (Sum.inr (Sum.inl 0)) * x.2.1 +
              ∑ j : Fin n, q (Sum.inr (Sum.inr j)) * x.2.2 j) 2
            ((P.map Y).prod ((P.map U).prod (P.map W))) :=
          ((m1.const_mul _).add (m2.const_mul _)).add (hm3_sum _)
        rw [h_eq1, hstep1, h_eq2, hstep2,
          covariance_const_mul_left (p (Sum.inl 0)),
          covariance_const_mul_left (p (Sum.inr (Sum.inl 0))),
          hcov_sum_left (fun i : Fin n ↦ p (Sum.inr (Sum.inr i))) _ hg_mem,
          hcov_right (fun x ↦ x.1) m1,
          hcov_right (fun x ↦ x.2.1) m2]
        simp_rw [hcov_right (fun x ↦ x.2.2 _) (m3 _)]
        simp only [hdiag1, hdiag2, hdiag3, h12_prod, h13_prod, h23_prod,
          covariance_comm (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.1) (fun x ↦ x.1),
          covariance_comm (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 _) (fun x ↦ x.1),
          covariance_comm (fun x : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦ x.2.2 _) (fun x ↦ x.2.1),
          mul_zero, Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h_rhs : p ⬝ᵥ (S *ᵥ q) =
          p (Sum.inl 0) * q (Sum.inl 0) * S (Sum.inl 0) (Sum.inl 0) +
            p (Sum.inr (Sum.inl 0)) * q (Sum.inr (Sum.inl 0)) *
              S (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) +
            ∑ i : Fin n, ∑ j : Fin n,
              p (Sum.inr (Sum.inr i)) * q (Sum.inr (Sum.inr j)) *
                S (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        have h12 : S (Sum.inl 0) (Sum.inr (Sum.inl 0)) = 0 :=
          (hblock (Sum.inl 0) (Sum.inr (Sum.inl 0))).resolve_left id
        have h21 : S (Sum.inr (Sum.inl 0)) (Sum.inl 0) = 0 :=
          (hblock (Sum.inr (Sum.inl 0)) (Sum.inl 0)).resolve_left id
        have h13 : ∀ j : Fin n, S (Sum.inl 0) (Sum.inr (Sum.inr j)) = 0 := fun j ↦
          (hblock (Sum.inl 0) (Sum.inr (Sum.inr j))).resolve_left id
        have h31 : ∀ i : Fin n, S (Sum.inr (Sum.inr i)) (Sum.inl 0) = 0 := fun i ↦
          (hblock (Sum.inr (Sum.inr i)) (Sum.inl 0)).resolve_left id
        have h23 : ∀ j : Fin n, S (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr j)) = 0 := fun j ↦
          (hblock (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr j))).resolve_left id
        have h32 : ∀ i : Fin n, S (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl 0)) = 0 := fun i ↦
          (hblock (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl 0))).resolve_left id
        simp only [h12, h21, h13, h31, h23, h32, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add, Finset.mul_sum]
        ring_nf
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe]
      rw [h_lhs, h_rhs]
  have hprod : P.map (fun ω ↦ (Y ω, (U ω, W ω))) =
      (P.map Y).prod ((P.map U).prod (P.map W)) := by
    let einv : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 ⊕ Fin n)) ≃L[ℝ]
        ℝ × ℝ × EuclideanSpace ℝ (Fin n) := e.symm
    have h1 : (P.map L.toEuclideanLin).map einv.toContinuousLinearMap =
        ν.map einv.toContinuousLinearMap :=
      congrArg (·.map einv.toContinuousLinearMap) h_eq_law
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h1
    have hleft : (einv.toContinuousLinearMap ∘ L.toEuclideanLin) =
        fun ω ↦ (Y ω, (U ω, W ω)) := by
      ext ω <;> simp [einv, ← hcomp_e ω]
    have hright : (einv.toContinuousLinearMap ∘ e.toContinuousLinearMap) = id := by
      ext x <;> simp [einv]
    rwa [hleft, hright, Measure.map_id] at h1
  have hM_eq : (msgRV : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) → ℝ) = fun ω ↦ a * Y ω + U ω := by
    ext ω
    dsimp only [U]
    ring
  have hX_eq : (dataRV : EuclideanSpace ℝ (Fin 1 ⊕ Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun ω ↦ Y ω • WithLp.toLp 2 b + W ω := by
    ext ω i
    simp [W]
  rw [hM_eq, hX_eq]
  exact condIndepFun_affine_of_prod_law hY hU hW hprod a (WithLp.toLp 2 b)

end TheoremTwo

/-! ### 3. Concrete Non-Degenerate Jointly Gaussian Witness -/

section Witness

/-- Concrete 2-neuron non-degenerate jointly Gaussian covariance witness on `Fin 1 ⊕ Fin 2`
verifying both `GaussianMForwards` ($I(M; X \mid v^{\mathsf{T}} X) = 0$) and the Markov chain
$M - v^{\mathsf{T}} X - X$ (`MForwards`). -/
theorem gaussian_sufficiency_fin_two_witness :
    let Sigma : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
      Matrix.of fun p q ↦ match p, q with
        | Sum.inl _, Sum.inl _ => 2
        | Sum.inl _, Sum.inr 0 => 1
        | Sum.inl _, Sum.inr 1 => 0
        | Sum.inr 0, Sum.inl _ => 1
        | Sum.inr 1, Sum.inl _ => 0
        | Sum.inr 0, Sum.inr 0 => 1
        | Sum.inr 1, Sum.inr 1 => 1
        | _, _ => 0
    Sigma.PosSemidef ∧ IsUnit (dataCovBlock Sigma).det ∧
      let v : Fin 2 → ℝ := (1 : ℝ) • ((dataCovBlock Sigma)⁻¹ *ᵥ crossCovVec Sigma)
      MForwards (multivariateGaussian 0 Sigma) msgRV (projRV v) dataRV (measurable_projRV v) := by
  dsimp only
  set Sigma : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
    Matrix.of fun p q ↦ match p, q with
      | Sum.inl _, Sum.inl _ => 2
      | Sum.inl _, Sum.inr 0 => 1
      | Sum.inl _, Sum.inr 1 => 0
      | Sum.inr 0, Sum.inl _ => 1
      | Sum.inr 1, Sum.inl _ => 0
      | Sum.inr 0, Sum.inr 0 => 1
      | Sum.inr 1, Sum.inr 1 => 1
      | _, _ => 0
  have hSigma : Sigma.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext p q
      rcases p with p0 | p1 <;> rcases q with q0 | q1
      · fin_cases p0; fin_cases q0; simp [Sigma]
      · fin_cases p0; fin_cases q1 <;> simp [Sigma]
      · fin_cases p1 <;> fin_cases q0 <;> simp [Sigma, star_trivial]
      · fin_cases p1 <;> fin_cases q1 <;> simp [Sigma]
    · simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Sigma, Matrix.of_apply,
        star_trivial]
      nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
        sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 1))]
  have hUnit : IsUnit (dataCovBlock Sigma).det := by
    have h1 : dataCovBlock Sigma = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [dataCovBlock_apply, Sigma]
    rw [h1, Matrix.det_one]
    exact isUnit_one
  exact ⟨hSigma, hUnit, gaussian_regression_sufficiency hSigma hUnit one_ne_zero⟩

end Witness

end Papers.arxiv_2407_02450
