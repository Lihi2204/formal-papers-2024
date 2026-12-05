module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.TaskFeatureSignalQuad

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Population Risk for the Task-Feature Alignment Model

Evaluates the demonstration-noise quadratic expectation `integral_tfa_noise_quad` and combines
the constant, linear, signal-quadratic, and noise-quadratic contributions into
`pgdQuadObj_tfa_eq`, `pgdRisk_tfa_eq`, and `tfaScaledRisk_tfa_eq` for `IsTfaLinearData`
(`app/proof_feature.tex` lines 76–169).

## Main declarations

* `Papers.arxiv_2407_10005.pgdQuadObj_tfa_eq`,
  `Papers.arxiv_2407_10005.pgdRisk_tfa_eq`,
  `Papers.arxiv_2407_10005.tfaScaledRisk_tfa_eq`.

## Source correspondence

* `app/proof_feature.tex`: lines 76–84 and 165–169.

## Formalization Notes

* Incorporates the repaired fourth-moment coefficients `tfaB1True`, `tfaB2True`, and
  `tfaB3True`, eliminating the defective `N₄` term from `\eqref{cross moment 4}` and fixing
  the sign typo in `B₃` (`app/proof_feature.tex:134,161`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_10005

section TfaFullRiskFormula

/-! ### 1. Demonstration-noise quadratic expectation -/

private lemma integral_tfa_noise_quad {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P) =
      (n : ℝ) * σ ^ 2 * (α ^ 4 * traceN1 W + (2 * α ^ 2 + 1) * traceN2 W) := by
  have hint_ω := (integrable_pgdRisk_terms (hasZeroOddDataMoments_tfa h_tfa γ).1
    (hasIndependentZeroOddNoise_tfa h_tfa γ) W).2.2.2.2.2.2.1
  let U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ :=
    fun p ↦ (p.1.2.1 ⬝ᵥ (W * p.1.1ᵀ).mulVec (fun i ↦ p.2 i.castSucc)) ^ 2
  have hU : Measurable U :=
    (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
            (measurable_matrix_entry measurable_fst.fst i l)).mul
            ((measurable_pi_apply i.castSucc).comp measurable_snd))).pow_const 2
  have hU_int : Integrable (fun q ↦ U (Prod.map (tfaSignalMap α) id q))
      (tfaCanonicalMeasure n d σ) :=
    integrable_tfa_obs h_tfa hU (by
      simpa [Function.comp_def, U, noiseCoord_castSucc] using hint_ω)
  rw [show (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) =
      fun ω ↦ U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) from by
        ext ω; simp [U, noiseCoord_castSucc],
    integral_tfa_obs h_tfa hU, tfaCanonicalMeasure_def, integral_prod _ hU_int]
  have hη (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) :
      (∫ η : Fin (n + 1) → ℝ, U (Prod.map (tfaSignalMap α) id (s, η)) ∂tfaNoiseLaw n σ) =
        σ ^ 2 * ∑ i : Fin n, ((fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ
          W.mulVec (fun k ↦ α * s.1 k + s.2.2 i k)) ^ 2 := by
    let c : Fin n → ℝ := fun i ↦ (fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ
      W.mulVec (fun k ↦ α * s.1 k + s.2.2 i k)
    have hsq (η : Fin (n + 1) → ℝ) : U (Prod.map (tfaSignalMap α) id (s, η)) =
        ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (η i.castSucc * η j.castSucc) := by
      have hlin : (tfaSignalMap α s).2.1 ⬝ᵥ
          (W * (tfaSignalMap α s).1ᵀ).mulVec (fun i ↦ η i.castSucc) =
          ∑ i : Fin n, c i * η i.castSucc := by
        rw [dot_W_XT_mulVec]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [tfaSignalMap_def]; rfl
      rw [show U (Prod.map (tfaSignalMap α) id (s, η)) = ((tfaSignalMap α s).2.1 ⬝ᵥ
          (W * (tfaSignalMap α s).1ᵀ).mulVec (fun i ↦ η i.castSucc)) ^ 2 from rfl,
        hlin, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_η (i j : Fin n) : Integrable (fun η : Fin (n + 1) → ℝ ↦
        (c i * c j) * (η i.castSucc * η j.castSucc)) (tfaNoiseLaw n σ) :=
      ((memLp_two_tfaNoiseLaw σ i.castSucc).integrable_mul
        (memLp_two_tfaNoiseLaw σ j.castSucc)).const_mul _
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_η i j]
    have hterm (i : Fin n) : (∫ η : Fin (n + 1) → ℝ,
        ∑ j : Fin n, (c i * c j) * (η i.castSucc * η j.castSucc) ∂tfaNoiseLaw n σ) =
        σ ^ 2 * (c i) ^ 2 := by
      rw [integral_finsetSum _ fun j _ ↦ hint_η i j]
      simp_rw [integral_const_mul, integral_tfaNoiseLaw_mul, Fin.castSucc_inj]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp [sq]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp [c]
  simp_rw [hη, integral_const_mul]
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint_s (i : Fin n) : Integrable (fun s : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ((fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + s.2.2 i k)) ^ 2)
      (tfaLatentDataLaw n d) := by
    have hm_x : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * s.1 k + s.2.1 k) 4 (tfaLatentDataLaw n d) :=
      fun k ↦ by
        rw [tfaLatentDataLaw_def]
        exact (((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving
          measurePreserving_fst).const_mul α).add
          (((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving
            measurePreserving_fst).comp_measurePreserving measurePreserving_snd)
    have hm_X : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * s.1 k + s.2.2 i k) 4 (tfaLatentDataLaw n d) :=
      fun k ↦ by
        rw [tfaLatentDataLaw_def]
        exact (((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving
          measurePreserving_fst).const_mul α).add
          ((((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).comp_measurePreserving
            measurePreserving_snd).comp_measurePreserving measurePreserving_snd)
    have hrew (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d))) :
        (fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + s.2.2 i k) =
          ∑ k : Fin d, ∑ l : Fin d,
            W k l * ((α * s.1 k + s.2.1 k) * (α * s.1 l + s.2.2 i l)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hrew]
    refine MemLp.integrable_sq (memLp_finsetSum Finset.univ fun k _ ↦
      memLp_finsetSum Finset.univ fun l _ ↦ ?_)
    exact ((hm_x k).fun_mul (hm_X l) (r := 2) (hpqr := holderTriple_four_four_two)).const_mul
      (W k l)
  rw [integral_finsetSum _ fun i _ ↦ hint_s i]
  have hterm_s (i : Fin n) : (∫ s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)),
      ((fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + s.2.2 i k)) ^ 2
      ∂tfaLatentDataLaw n d) = α ^ 4 * traceN1 W + (2 * α ^ 2 + 1) * traceN2 W := by
    let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ ((fun k ↦ α * p.1 k + p.2.1 k) ⬝ᵥ W.mulVec (fun k ↦ α * p.1 k + p.2.2 k)) ^ 2
    have hmp : MeasurePreserving (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (s.1, s.2.1, s.2.2 i))
        (tfaLatentDataLaw n d) (μE.prod (μE.prod μE)) := by
      rw [tfaLatentDataLaw_def]
      exact (MeasurePreserving.id μE).prod
        ((MeasurePreserving.id μE).prod (measurePreserving_eval (fun _ : Fin n ↦ μE) i))
    have hf_meas : Measurable f :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_const.mul ((EuclideanSpace.proj k).continuous.measurable.comp
          measurable_fst)).add ((EuclideanSpace.proj k).continuous.measurable.comp
            (measurable_fst.comp measurable_snd))).mul
          (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
            ((measurable_const.mul ((EuclideanSpace.proj l).continuous.measurable.comp
              measurable_fst)).add ((EuclideanSpace.proj l).continuous.measurable.comp
                (measurable_snd.comp measurable_snd))))).pow_const 2
    have hf_int : Integrable f (μE.prod (μE.prod μE)) := by
      have hm_x : ∀ k, MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ α * p.1 k + p.2.1 k) 4 (μE.prod (μE.prod μE)) := fun k ↦
        (((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving
          measurePreserving_fst).const_mul α).add
          (((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving
            measurePreserving_fst).comp_measurePreserving measurePreserving_snd)
      have hm_y : ∀ l, MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ α * p.1 l + p.2.2 l) 4 (μE.prod (μE.prod μE)) := fun l ↦
        (((memLp_coord_stdG l 4 (by simp)).comp_measurePreserving
          measurePreserving_fst).const_mul α).add
          (((memLp_coord_stdG l 4 (by simp)).comp_measurePreserving
            measurePreserving_snd).comp_measurePreserving measurePreserving_snd)
      have hrew : f = fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦
          (∑ k : Fin d, ∑ l : Fin d, W k l * ((α * p.1 k + p.2.1 k) *
            (α * p.1 l + p.2.2 l))) ^ 2 := by
        ext p; dsimp [f, dotProduct, Matrix.mulVec]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hrew]
      refine MemLp.integrable_sq (memLp_finsetSum Finset.univ fun k _ ↦
        memLp_finsetSum Finset.univ fun l _ ↦ ?_)
      exact ((hm_x k).fun_mul (hm_y l) (r := 2) (hpqr := holderTriple_four_four_two)).const_mul
        (W k l)
    rw [show (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          ((fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + s.2.2 i k)) ^ 2) =
        fun s ↦ f (s.1, s.2.1, s.2.2 i) from rfl,
      tfa_integral_comp_mp hmp hf_meas.aestronglyMeasurable, integral_prod _ hf_int]
    have hmid (β₀ : EuclideanSpace ℝ (Fin d)) :
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f (β₀, p) ∂(μE.prod μE)) =
          α ^ 4 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
            α ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
            α ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) + traceN2 W := by
      have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          f (β₀, p)) (μE.prod μE) := by
        have hm1 : ∀ k, MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            α * β₀ k + p.1 k) 4 (μE.prod μE) := fun k ↦ (memLp_const _).add
          ((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving measurePreserving_fst)
        have hm2 : ∀ l, MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            α * β₀ l + p.2 l) 4 (μE.prod μE) := fun l ↦ (memLp_const _).add
          ((memLp_coord_stdG l 4 (by simp)).comp_measurePreserving measurePreserving_snd)
        have hrew (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : f (β₀, p) =
            (∑ k : Fin d, ∑ l : Fin d, W k l * ((α * β₀ k + p.1 k) * (α * β₀ l + p.2 l))) ^ 2 := by
          dsimp [f, dotProduct, Matrix.mulVec]; congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp_rw [hrew]
        refine MemLp.integrable_sq (memLp_finsetSum Finset.univ fun k _ ↦
          memLp_finsetSum Finset.univ fun l _ ↦ ?_)
        exact ((hm1 k).fun_mul (hm2 l) (r := 2) (hpqr := holderTriple_four_four_two)).const_mul
          (W k l)
      rw [integral_prod _ hp_int]
      have hg_in (g : EuclideanSpace ℝ (Fin d)) :
          (∫ g' : EuclideanSpace ℝ (Fin d), f (β₀, g, g') ∂μE) =
            α ^ 2 * (α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (W.mulVec β₀.ofLp) ⬝ᵥ g.ofLp) ^ 2 +
              (α • β₀.ofLp + g.ofLp) ⬝ᵥ (W * Wᵀ).mulVec (α • β₀.ofLp + g.ofLp) := by
        let v : Fin d → ℝ := fun k ↦ α * β₀ k + g k
        have heq (g' : EuclideanSpace ℝ (Fin d)) : f (β₀, g, g') =
            (α * (v ⬝ᵥ W.mulVec β₀.ofLp) + (Wᵀ.mulVec v) ⬝ᵥ g'.ofLp) *
              (α * (v ⬝ᵥ W.mulVec β₀.ofLp) + (Wᵀ.mulVec v) ⬝ᵥ g'.ofLp) := by
          dsimp [f, v]; rw [← sq]; congr 1
          have h3 : (fun k ↦ α * β₀ k + g' k) = α • β₀.ofLp + g'.ofLp := rfl
          rw [h3, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
            smul_eq_mul, dot_W_mulVec W v g'.ofLp]
        simp_rw [heq]; dsimp [μE]
        rw [integral_affDot_mul_affDot_stdG, wt_mulVec_dot_wt_mulVec, sq]
        have hv : v = α • β₀.ofLp + g.ofLp := rfl
        have hvW : (α • β₀.ofLp + g.ofLp) ⬝ᵥ W.mulVec β₀.ofLp =
            α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (W.mulVec β₀.ofLp) ⬝ᵥ g.ofLp := by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm g.ofLp]
        rw [hv, hvW]; ring
      simp_rw [hg_in]
      have ha_int : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
          α ^ 2 * (α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) +
            (W.mulVec β₀.ofLp) ⬝ᵥ g.ofLp) ^ 2) μE :=
        (((memLp_const _).add
          (memLp_dot_stdG (W.mulVec β₀.ofLp) 2 (by simp))).integrable_sq).const_mul _
      have hb_pt (g : EuclideanSpace ℝ (Fin d)) :
          (α • β₀.ofLp + g.ofLp) ⬝ᵥ (W * Wᵀ).mulVec (α • β₀.ofLp + g.ofLp) =
            α ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) +
            ((2 * α) • ((W * Wᵀ).mulVec β₀.ofLp)) ⬝ᵥ g.ofLp +
            g.ofLp ⬝ᵥ (W * Wᵀ).mulVec g.ofLp := by
        have hsym : (W * Wᵀ)ᵀ = W * Wᵀ := by simp [Matrix.transpose_mul]
        have hcross : β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec g.ofLp =
            g.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp := by
          rw [dotProduct_comm, dot_W_mulVec, hsym]
        have hsm : ((2 * α) • (W * Wᵀ).mulVec β₀.ofLp) ⬝ᵥ g.ofLp =
            2 * α * (g.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) := by
          rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hcross, hsm]
        ring
      have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦
          α ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp)) μE := integrable_const _
      have h2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
          ((2 * α) • ((W * Wᵀ).mulVec β₀.ofLp)) ⬝ᵥ g.ofLp) μE :=
        (memLp_dot_stdG _ 1 (by simp)).integrable le_rfl
      have h3 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
          g.ofLp ⬝ᵥ (W * Wᵀ).mulVec g.ofLp) μE := integrable_quad_stdGaussian _
      have h12 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
          α ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) +
            ((2 * α) • ((W * Wᵀ).mulVec β₀.ofLp)) ⬝ᵥ g.ofLp) μE := h1.add h2
      have hb_int : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
          (α • β₀.ofLp + g.ofLp) ⬝ᵥ (W * Wᵀ).mulVec (α • β₀.ofLp + g.ofLp)) μE := by
        simp_rw [hb_pt]; exact h12.add h3
      rw [integral_add ha_int hb_int, integral_const_mul]
      have ha_val : (∫ g : EuclideanSpace ℝ (Fin d),
          (α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (W.mulVec β₀.ofLp) ⬝ᵥ g.ofLp) ^ 2 ∂μE) =
          α ^ 2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 + β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp := by
        simp_rw [sq]; dsimp [μE]
        rw [integral_affDot_mul_affDot_stdG, w_mulVec_dot_w_mulVec]; ring
      have hb_val : (∫ g : EuclideanSpace ℝ (Fin d),
          (α • β₀.ofLp + g.ofLp) ⬝ᵥ (W * Wᵀ).mulVec (α • β₀.ofLp + g.ofLp) ∂μE) =
          α ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp) + (W * Wᵀ).trace := by
        simp_rw [hb_pt]; dsimp [μE] at h1 h2 h3 h12 ⊢
        rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ,
          one_smul, integral_dot_stdG, integral_quad_stdGaussian, add_zero]
      rw [ha_val, hb_val, traceN2_def]; ring
    rw [integral_congr_ae (ae_of_all _ hmid)]
    have h1 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        α ^ 4 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2) μE := by
      simpa [sq] using (integrable_quad_mul_quad_stdGaussian W W).const_mul _
    have h2 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        α ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp)) μE :=
      (integrable_quad_stdGaussian _).const_mul _
    have h3 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        α ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp)) μE :=
      (integrable_quad_stdGaussian _).const_mul _
    have h4 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ traceN2 W) μE := integrable_const _
    have h12 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        α ^ 4 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
          α ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp)) μE := h1.add h2
    have h123 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        α ^ 4 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) ^ 2 +
          α ^ 2 * (β₀.ofLp ⬝ᵥ (Wᵀ * W).mulVec β₀.ofLp) +
          α ^ 2 * (β₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec β₀.ofLp)) μE := h12.add h3
    dsimp [μE] at h1 h2 h3 h4 h12 h123 ⊢
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_quad_sq_stdGaussian, integral_quad_stdGaussian, integral_quad_stdGaussian,
      integral_const, probReal_univ, one_smul, Matrix.trace_mul_comm Wᵀ W, ← traceN2_def]
    ring
  simp_rw [hterm_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### 2. Exact quadratic objective and full PGD risk for TFA -/

/-- Exact closed form of `pgdQuadObj` under `IsTfaLinearData` and label scale `γ`. -/
theorem pgdQuadObj_tfa_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdQuadObj P X x (fun ω ↦ γ • β ω) ξ W =
      γ ^ 2 * (α ^ 2 * tfaB1True n d α * traceN1 W +
        (α ^ 2 * tfaB2True n d α + tfaB3True n d α) * traceN2 W) +
        (n : ℝ) * σ ^ 2 * (α ^ 4 * traceN1 W + (2 * α ^ 2 + 1) * traceN2 W) := by
  have hsig : (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (γ • β ω)) ^ 2 ∂P) =
      γ ^ 2 * (α ^ 2 * tfaB1True n d α * traceN1 W +
        (α ^ 2 * tfaB2True n d α + tfaB3True n d α) * traceN2 W) := by
    have hpt (ω : Ω) : (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (γ • β ω)) ^ 2 =
        γ ^ 2 * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 := by
      simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_pow]
    simp_rw [hpt, integral_const_mul, integral_tfa_signal_quad h_tfa W]
  rw [pgdQuadObj_def, hsig, integral_tfa_noise_quad h_tfa γ W]

/-- Exact closed-form population PGD risk under `IsTfaLinearData` and label scale `γ`. -/
theorem pgdRisk_tfa_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W =
      γ ^ 2 * (α ^ 2 * tfaB1True n d α * traceN1 W +
        (α ^ 2 * tfaB2True n d α + tfaB3True n d α) * traceN2 W -
        2 * (α ^ 2 * tfaB4 n d α + tfaB5 n d α) * traceN3 W +
        (d : ℝ) * ((d + 2 : ℝ) * α ^ 2 + 1)) +
        (n : ℝ) * σ ^ 2 * (α ^ 4 * traceN1 W + (2 * α ^ 2 + 1) * traceN2 W) + σ ^ 2 := by
  rw [pgdRisk_eq_pgdQuadObj_add_lin_const (hasZeroOddDataMoments_tfa h_tfa γ).1
      (hasIndependentZeroOddNoise_tfa h_tfa γ) W,
    pgdQuadObj_tfa_eq h_tfa γ W, pgdLinTerm_tfa_eq h_tfa γ W, pgdConstTerm_tfa_eq h_tfa γ]
  ring

/-- Exact closed-form scaled population PGD risk `tfaScaledRisk` under `IsTfaLinearData`. -/
theorem tfaScaledRisk_tfa_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    tfaScaledRisk P γ X x β ξ ξ_query W =
      γ ^ 2 * (α ^ 2 * tfaB1True n d α * traceN1 W +
        (α ^ 2 * tfaB2True n d α + tfaB3True n d α) * traceN2 W -
        2 * (α ^ 2 * tfaB4 n d α + tfaB5 n d α) * traceN3 W +
        (d : ℝ) * ((d + 2 : ℝ) * α ^ 2 + 1)) +
        (n : ℝ) * σ ^ 2 * (α ^ 4 * traceN1 W + (2 * α ^ 2 + 1) * traceN2 W) + σ ^ 2 := by
  rw [tfaScaledRisk_eq_pgdRisk, pgdRisk_tfa_eq h_tfa γ W]

end TfaFullRiskFormula

end Papers.arxiv_2407_10005
