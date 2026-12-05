module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.LowerBoundAux

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Auxiliary Small-Rank and High-Rank Constructions for Lounici's Minimax Bound

Supporting constructions for Section 2 (`lem:minimax_lounici_covariance`,
`main.tex:280-294`) of Abdalla & Mendelson (`arXiv:2402.08288`):

* `louniciBeta`, `louniciKappa`: universal probability and rate constants `1 / 8` and `1 / 128`.
* `minimax_lounici_small_rank`: two-point Bretagnolle–Huber reduction when the truncated rank
  parameter `m = max 1 (min d ⌊effectiveRank S⌋₊)` satisfies `m ≤ 16`.
* `minimax_lounici_high_rank`: Varshamov–Gilbert + Fano rank-2 perturbation argument when
  `17 ≤ m`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_08288

/-- Absolute probability lower bound constant `β = 1 / 8` in Lounici's covariance minimax
theorem. -/
noncomputable def louniciBeta : ℝ := 1 / 8

/-- Absolute rate constant `κ₁ = 1 / 128` in Lounici's covariance minimax theorem. -/
noncomputable def louniciKappa : ℝ := 1 / 128

lemma louniciBeta_def : louniciBeta = 1 / 8 := rfl

lemma louniciKappa_def : louniciKappa = 1 / 128 := rfl

private lemma continuous_opNorm_aux {m : ℕ} : Continuous (@opNorm m) := by
  let L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
  have h : (@opNorm m) = fun A : Matrix (Fin m) (Fin m) ℝ ↦ ‖L A‖ := by
    ext A; rfl
  rw [h]
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)

/-- Small-rank (`m ≤ 16`) case of Lounici's covariance minimax lower bound via two isotropic
lifted Gaussian hypotheses `A₀ = (1/2) ‖S‖ I_m` and `A₁ = (1/2 + α) ‖S‖ I_m` with
`α = 1 / (8 √N)`. -/
lemma minimax_lounici_small_rank {d N m : ℕ}
    (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmd : m ≤ d) (hmN : m ≤ N) (hm16 : m ≤ 16)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS_pos : 0 < opNorm S)
    (hr_le : effectiveRank S ≤ 2 * (m : ℝ))
    (hm_le_er : 2 ≤ m → (m : ℝ) ≤ effectiveRank S)
    (hm_trace : (m : ℝ) * (opNorm S / 2) ≤ S.trace)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    {δ : ℝ} (hφ : Measurable fun x ↦ φ x δ) :
    ∃ (A : Matrix (Fin m) (Fin m) ℝ),
      A.PosSemidef ∧
      (opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef ∧
      liftedGaussianMeasure hmd A ∈ covClassSpec S ∧
      louniciBeta ≤ (Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hmd A).real
        {x | louniciKappa * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
          opNorm (φ x δ - TauCeti.covMatrix (liftedGaussianMeasure hmd A))} := by
  set α : ℝ := (1 / 8) / Real.sqrt (N : ℝ)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 8 := by
    rw [div_le_iff₀ hsqrtN_pos]
    linarith
  set A₀ : Matrix (Fin m) (Fin m) ℝ :=
    ((1 / 2) * opNorm S) • (1 : Matrix (Fin m) (Fin m) ℝ)
  set A₁ : Matrix (Fin m) (Fin m) ℝ :=
    ((1 / 2 + α) * opNorm S) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hA₀_pos : A₀.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hA₁_pos : A₁.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hA₀_op : opNorm A₀ ≤ opNorm S := by
    rw [opNorm_smul, abs_of_pos (by positivity), opNorm_one_of_pos (by omega : 0 < m)]
    nlinarith
  have hA₁_op : opNorm A₁ ≤ opNorm S := by
    rw [opNorm_smul, abs_of_pos (by positivity), opNorm_one_of_pos (by omega : 0 < m)]
    nlinarith
  have hA₀_le : (opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A₀).PosSemidef := by
    have heq : opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A₀ =
        ((1 / 2) * opNorm S) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [A₀]; ring
    rw [heq]
    exact Matrix.PosSemidef.one.smul (by positivity)
  have hA₁_le : (opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁).PosSemidef := by
    have heq : opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A₁ =
        ((1 / 2 - α) * opNorm S) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [A₁]; ring
    rw [heq]
    exact Matrix.PosSemidef.one.smul (by nlinarith)
  have hA₀_mem : liftedGaussianMeasure hmd A₀ ∈ covClassSpec S := by
    refine ⟨isProbabilityMeasure_liftedGaussianMeasure hmd hA₀_pos.posSemidef,
      memLp_two_liftedGaussianMeasure hmd hA₀_pos.posSemidef,
      integral_id_liftedGaussianMeasure hmd hA₀_pos.posSemidef, ?_, ?_⟩
    · rw [covMatrix_liftedGaussianMeasure hmd hA₀_pos.posSemidef,
        opNorm_embedMatrix_mul_transpose hmd hA₀_pos.isHermitian]
      exact hA₀_op
    · rw [covMatrix_liftedGaussianMeasure hmd hA₀_pos.posSemidef,
        trace_embedMatrix_mul_transpose hmd A₀]
      simp only [A₀, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      linarith
  have hA₁_mem : liftedGaussianMeasure hmd A₁ ∈ covClassSpec S := by
    refine ⟨isProbabilityMeasure_liftedGaussianMeasure hmd hA₁_pos.posSemidef,
      memLp_two_liftedGaussianMeasure hmd hA₁_pos.posSemidef,
      integral_id_liftedGaussianMeasure hmd hA₁_pos.posSemidef, ?_, ?_⟩
    · rw [covMatrix_liftedGaussianMeasure hmd hA₁_pos.posSemidef,
        opNorm_embedMatrix_mul_transpose hmd hA₁_pos.isHermitian]
      exact hA₁_op
    · rw [covMatrix_liftedGaussianMeasure hmd hA₁_pos.posSemidef,
        trace_embedMatrix_mul_transpose hmd A₁]
      simp only [A₁, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      by_cases hm_eq : m = 1
      · subst hm_eq
        simp only [Nat.cast_one]
        have hlam1 : opNorm S ≤ S.trace := by
          rw [← sum_orderedEigenvalue_eq_trace hS.isHermitian,
            ← orderedEigenvalue_one_eq_opNorm (by omega : 0 < d) hS]
          exact Finset.single_le_sum (fun i _ ↦ orderedEigenvalue_nonneg hS (i.1 + 1))
            (Finset.mem_univ (⟨0, by omega⟩ : Fin d))
        nlinarith
      · have hm_ge2 : 2 ≤ m := by omega
        have her_tr : opNorm S * (m : ℝ) ≤ S.trace := by
          rw [← opNorm_mul_effectiveRank_eq_trace (by omega : 0 < d) hS hS_pos]
          exact mul_le_mul_of_nonneg_left (hm_le_er hm_ge2) hS_pos.le
        nlinarith
  set P₀ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hmd A₀
  set P₁ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hmd A₁
  have := isProbabilityMeasure_liftedGaussianMeasure hmd hA₀_pos.posSemidef
  have := isProbabilityMeasure_liftedGaussianMeasure hmd hA₁_pos.posSemidef
  set S₀ := TauCeti.covMatrix (liftedGaussianMeasure hmd A₀)
  set S₁ := TauCeti.covMatrix (liftedGaussianMeasure hmd A₁)
  set s := louniciKappa * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ))
  have hsep : 2 * s ≤ opNorm (S₀ - S₁) := by
    have hdiff : S₀ - S₁ = embedMatrix hmd * (A₀ - A₁) * (embedMatrix hmd)ᵀ := by
      simp only [S₀, S₁, covMatrix_liftedGaussianMeasure hmd hA₀_pos.posSemidef,
        covMatrix_liftedGaussianMeasure hmd hA₁_pos.posSemidef, Matrix.mul_sub, Matrix.sub_mul]
    have hA_diff : A₀ - A₁ = (-α * opNorm S) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [A₀, A₁]; ring
    have hop_diff : opNorm (S₀ - S₁) = α * opNorm S := by
      rw [hdiff, opNorm_embedMatrix_mul_transpose hmd (hA₀_pos.isHermitian.sub hA₁_pos.isHermitian),
        hA_diff, opNorm_smul, abs_of_nonpos (by nlinarith), opNorm_one_of_pos (by omega : 0 < m)]
      ring
    have hsqrt_le : Real.sqrt (effectiveRank S / (N : ℝ)) ≤ 6 / Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_div (effectiveRank_nonneg hS)]
      refine div_le_div_of_nonneg_right ?_ hsqrtN_pos.le
      have her32 : effectiveRank S ≤ 36 := by
        have hm_real : (m : ℝ) ≤ 16 := by exact_mod_cast hm16
        linarith
      have h36 : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (effectiveRank S) ≤ Real.sqrt 36 := Real.sqrt_le_sqrt her32
        _ = 6 := h36
    rw [hop_diff]
    have hs_le : s ≤ (3 / 64) * (opNorm S / Real.sqrt (N : ℝ)) := by
      simp only [s, louniciKappa_def]
      calc (1 / 128 : ℝ) * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ))
          ≤ (1 / 128 : ℝ) * opNorm S * (6 / Real.sqrt (N : ℝ)) := by gcongr
        _ = (3 / 64) * (opNorm S / Real.sqrt (N : ℝ)) := by ring
    have hαS : α * opNorm S = (1 / 8) * (opNorm S / Real.sqrt (N : ℝ)) := by
      simp only [α]; ring
    rw [hαS]
    have hnn : 0 ≤ opNorm S / Real.sqrt (N : ℝ) := by positivity
    linarith
  have hkl_fin : klDiv P₁ P₀ ≠ ∞ :=
    klDiv_pi_liftedGaussianMeasure_ne_top hmd hA₁_pos hA₀_pos
  have hkl_le : (klDiv P₁ P₀).toReal ≤ 1 / 2 := by
    have h1 := toReal_klDiv_pi_liftedGaussianMeasure_le (N := N) hmd hA₁_pos hA₀_pos
    rw [toReal_klDiv_multivariateGaussian_same_mean 0 hA₁_pos hA₀_pos] at h1
    have hdet : A₀.det / A₁.det = ((1 + 2 * α)⁻¹) ^ m := by
      simp only [A₀, A₁, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      have hpos1 : 0 < (1 / 2 + α) * opNorm S := by positivity
      have hratio : ((1 / 2) * opNorm S) / ((1 / 2 + α) * opNorm S) = (1 + 2 * α)⁻¹ := by
        field_simp [hS_pos.ne', hpos1.ne']
      rw [← div_pow, hratio]
    have htr : (A₀⁻¹ * A₁).trace = (m : ℝ) * (1 + 2 * α) := by
      have hinv : A₀⁻¹ = ((1 / 2) * opNorm S)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) :=
        inv_smul_one (by positivity)
      rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      field_simp [hS_pos.ne']
    rw [hdet, htr, Real.log_pow, Real.log_inv] at h1
    simp only [Fintype.card_fin] at h1
    have h1p : 0 < 1 + 2 * α := by positivity
    have hlog_bound : 1 - (1 + 2 * α)⁻¹ ≤ Real.log (1 + 2 * α) :=
      Real.one_sub_inv_le_log_of_pos h1p
    have hsub_le : 2 * α - Real.log (1 + 2 * α) ≤ 4 * α ^ 2 := by
      have h2 : 2 * α - (1 - (1 + 2 * α)⁻¹) = 4 * α ^ 2 / (1 + 2 * α) := by
        field_simp [h1p.ne']; ring
      have h3 : 4 * α ^ 2 / (1 + 2 * α) ≤ 4 * α ^ 2 :=
        div_le_self (by positivity) (by linarith)
      linarith
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hinner : 2⁻¹ * ((m : ℝ) * -Real.log (1 + 2 * α) - (m : ℝ) + (m : ℝ) * (1 + 2 * α)) =
        2⁻¹ * (m : ℝ) * (2 * α - Real.log (1 + 2 * α)) := by ring
    rw [hinner] at h1
    have hprod : (N : ℝ) * (2⁻¹ * (m : ℝ) * (2 * α - Real.log (1 + 2 * α))) ≤
        (N : ℝ) * (2⁻¹ * (m : ℝ) * (4 * α ^ 2)) := by gcongr
    have hα_sq : (N : ℝ) * (2⁻¹ * (m : ℝ) * (4 * α ^ 2)) = (m : ℝ) / 32 := by
      simp only [α]
      rw [div_pow, Real.sq_sqrt hN_pos.le]
      field_simp [hN_pos.ne']
      ring
    have hm_real : (m : ℝ) ≤ 16 := by exact_mod_cast hm16
    linarith
  have hmeas0 : MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin d) | s ≤ opNorm (φ x δ - S₀)} := by
    have hcont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ opNorm (M - S₀) :=
      continuous_opNorm_aux.comp (continuous_id.sub continuous_const)
    exact measurableSet_le measurable_const (hcont.measurable.comp hφ)
  have hbh := two_hypotheses_opNorm_bretagnolleHuber_le P₀ P₁ hsep hkl_fin φ δ hmeas0
  have hbeta_le : louniciBeta ≤ (1 - Real.sqrt (1 - Real.exp (-(klDiv P₁ P₀).toReal))) / 2 := by
    have hexp1 : 1 - (klDiv P₁ P₀).toReal ≤ Real.exp (-(klDiv P₁ P₀).toReal) := by
      linarith [Real.add_one_le_exp (-(klDiv P₁ P₀).toReal)]
    have hsub1 : 1 - Real.exp (-(klDiv P₁ P₀).toReal) ≤ 9 / 16 := by linarith
    have h916 : Real.sqrt (9 / 16) = 3 / 4 := by
      rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_le : Real.sqrt (1 - Real.exp (-(klDiv P₁ P₀).toReal)) ≤ 3 / 4 := by
      calc Real.sqrt (1 - Real.exp (-(klDiv P₁ P₀).toReal))
          ≤ Real.sqrt (9 / 16) := Real.sqrt_le_sqrt hsub1
        _ = 3 / 4 := h916
    rw [louniciBeta_def]
    linarith
  rcases le_max_iff.mp (hbeta_le.trans hbh) with h0 | h1
  · exact ⟨A₀, hA₀_pos.posSemidef, hA₀_le, hA₀_mem, h0⟩
  · exact ⟨A₁, hA₁_pos.posSemidef, hA₁_le, hA₁_mem, h1⟩

/-- High-rank (`17 ≤ m`) case of Lounici's covariance minimax lower bound via Varshamov–Gilbert
packing and rank-2 perturbations of `(1/2) ‖S‖ I_m`. -/
lemma minimax_lounici_high_rank {d N m : ℕ}
    (hN : 1 ≤ N) (hm17 : 17 ≤ m) (hmd : m ≤ d) (hmN : m ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (_hS : S.PosSemidef) (hS_pos : 0 < opNorm S)
    (hr_le : effectiveRank S ≤ 2 * (m : ℝ))
    (hm_trace : (m : ℝ) * (opNorm S / 2) ≤ S.trace)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    {δ : ℝ} (hφ : Measurable fun x ↦ φ x δ) :
    ∃ (A : Matrix (Fin m) (Fin m) ℝ),
      A.PosSemidef ∧
      (opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef ∧
      liftedGaussianMeasure hmd A ∈ covClassSpec S ∧
      louniciBeta ≤ (Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hmd A).real
        {x | louniciKappa * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
          opNorm (φ x δ - TauCeti.covMatrix (liftedGaussianMeasure hmd A))} := by
  set k : ℕ := m - 1
  have hm_eq : m = k + 1 := by omega
  have hk16 : 16 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨C, hC_card, hC_sep, hC_log⟩ := exists_binary_packing_code hk1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  let w : (Fin k → Bool) → EuclideanSpace ℝ (Fin k) := fun c ↦
    WithLp.toLp 2 (fun i : Fin k ↦ (if c i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ))
  have hw_norm : ∀ c : Fin k → Bool, ‖w c‖ = 1 := by
    intro c
    have hsq : ‖w c‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, w]
      have hterm : ∀ i : Fin k,
          ((if c i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)) *
            ((if c i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)) = 1 / (k : ℝ) := by
        intro i
        cases c i <;>
          · simp
            field_simp [hsqrtk_pos.ne']
            rw [Real.sq_sqrt hk_pos.le]
      rw [show (∑ i : Fin k,
          ((if c i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)) *
            ((if c i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ))) =
          ∑ _i : Fin k, (1 / (k : ℝ)) from Finset.sum_congr rfl fun i _ ↦ hterm i]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hk_pos.ne']
    nlinarith [norm_nonneg (w c), sq_nonneg (‖w c‖ - 1)]
  have hw_sep : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → (1 : ℝ) ≤ ‖w c₁ - w c₂‖ := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hhd : (k + 3) / 4 ≤ hammingDist c₁ c₂ := hC_sep c₁ hc₁ c₂ hc₂ hne
    have h4hd : (k : ℝ) ≤ 4 * (hammingDist c₁ c₂ : ℝ) := by
      have hnat : k ≤ 4 * hammingDist c₁ c₂ := by omega
      exact_mod_cast hnat
    have hsq : 1 ≤ ‖w c₁ - w c₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, PiLp.sub_apply, w]
      have hterm : ∀ i : Fin k,
          (((if c₁ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)) -
            ((if c₂ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ))) *
          (((if c₁ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)) -
            ((if c₂ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ))) =
            if c₁ i ≠ c₂ i then 4 / (k : ℝ) else 0 := by
        intro i
        cases c₁ i <;> cases c₂ i
        · simp
        · simp
          field_simp [hsqrtk_pos.ne']
          rw [Real.sq_sqrt hk_pos.le]
          ring
        · simp
          field_simp [hsqrtk_pos.ne']
          rw [Real.sq_sqrt hk_pos.le]
          ring
        · simp
      rw [show (∑ i : Fin k,
          (((if c₁ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)) -
            ((if c₂ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ))) *
          (((if c₁ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)) -
            ((if c₂ i then (1 : ℝ) else (-1 : ℝ)) / Real.sqrt (k : ℝ)))) =
          ∑ i : Fin k, (if c₁ i ≠ c₂ i then 4 / (k : ℝ) else 0) from
        Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
      have hsum : ((Finset.univ.filter fun i : Fin k ↦ c₁ i ≠ c₂ i).card : ℝ) * (4 / (k : ℝ)) =
          (4 * (hammingDist c₁ c₂ : ℝ)) / (k : ℝ) := by
        simp only [hammingDist]; ring
      rw [hsum, le_div_iff₀ hk_pos]
      linarith
    nlinarith [norm_nonneg (w c₁ - w c₂), sq_nonneg (‖w c₁ - w c₂‖ - 1)]
  set α : ℝ := (1 / 8) * Real.sqrt ((m : ℝ) / (N : ℝ))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmN_le1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hmN)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 8 := by
    have hsq1 : Real.sqrt ((m : ℝ) / (N : ℝ)) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hmN_le1
    simp only [α]; linarith
  let e : Fin m ≃ Fin (k + 1) := finCongr hm_eq
  let R : (Fin k → Bool) → Matrix (Fin m) (Fin m) ℝ := fun c ↦
    Matrix.reindex e.symm e.symm (rank2PerturbMatrix α (w c))
  let A : (Fin k → Bool) → Matrix (Fin m) (Fin m) ℝ := fun c ↦
    ((1 / 2) * opNorm S) • R c
  have hR_pos : ∀ c : Fin k → Bool, (R c).PosDef := fun c ↦
    (posDef_rank2PerturbMatrix (by rw [abs_of_nonneg hα_pos.le]; linarith) (hw_norm c).le).submatrix
      e.injective
  have hR_op : ∀ c : Fin k → Bool, opNorm (R c) ≤ 1 + α := by
    intro c
    refine opNorm_le_of_forall_quadForm (hR_pos c).isHermitian (by linarith) fun u hu ↦ ?_
    rw [mem_unitSphere_iff] at hu
    set u' : EuclideanSpace ℝ (Fin (k + 1)) :=
      WithLp.toLp 2 (fun j : Fin (k + 1) ↦ u.ofLp (e.symm j))
    have hu'_sphere : u' ∈ unitSphere (k + 1) := by
      rw [mem_unitSphere_iff]
      have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, u']
        exact e.symm.sum_comp fun i : Fin m ↦ u.ofLp i ^ 2
      rw [hu, one_pow] at hsq
      nlinarith [norm_nonneg u']
    have hq : quadForm (R c) u = quadForm (rank2PerturbMatrix α (w c)) u' := by
      simp only [quadForm_eq_dotProduct, R, Matrix.reindex_apply, Matrix.submatrix_apply,
        dotProduct, Matrix.mulVec, u', Equiv.symm_symm]
      have h_inner : ∀ i : Fin m,
          (∑ l : Fin m, rank2PerturbMatrix α (w c) (e i) (e l) * u.ofLp l) =
          ∑ l : Fin (k + 1), rank2PerturbMatrix α (w c) (e i) l * u.ofLp (e.symm l) := by
        intro i
        refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
          (e.sum_comp fun l : Fin (k + 1) ↦
            rank2PerturbMatrix α (w c) (e i) l * u.ofLp (e.symm l))
        simp only [Equiv.symm_apply_apply]
      simp_rw [h_inner]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        (e.sum_comp fun j : Fin (k + 1) ↦
          u.ofLp (e.symm j) * ∑ l : Fin (k + 1),
            rank2PerturbMatrix α (w c) j l * u.ofLp (e.symm l))
      simp only [Equiv.symm_apply_apply]
    rw [hq]
    calc |quadForm (rank2PerturbMatrix α (w c)) u'|
        ≤ opNorm (rank2PerturbMatrix α (w c)) * ‖u'‖ * ‖u'‖ :=
          abs_inner_toEuclideanLin_le_opNorm _ u' u'
      _ = opNorm (rank2PerturbMatrix α (w c)) := by rw [mem_unitSphere_iff.mp hu'_sphere]; ring
      _ ≤ 1 + α := opNorm_rank2PerturbMatrix_le hα_pos.le (hw_norm c).le
  have hA_pos : ∀ c : Fin k → Bool, (A c).PosDef := fun c ↦ (hR_pos c).smul (by positivity)
  have hA_le : ∀ c : Fin k → Bool,
      (opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A c).PosSemidef := by
    intro c
    have hherm : (opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A c).IsHermitian :=
      (Matrix.PosSemidef.one.smul hS_pos.le).isHermitian.sub (hA_pos c).isHermitian
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v ↦ ?_⟩
    set u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
    have h1 : star v ⬝ᵥ (opNorm S • (1 : Matrix (Fin m) (Fin m) ℝ) - A c) *ᵥ v =
        opNorm S * ‖u‖ ^ 2 - quadForm (A c) u := by
      simp only [star_trivial, Matrix.sub_mulVec, quadForm_eq_dotProduct,
        Matrix.smul_mulVec, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs, u, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    have hfac : (1 / 2) * opNorm S * (1 + α) ≤ opNorm S := by nlinarith
    have hq : quadForm (A c) u ≤ opNorm S * ‖u‖ ^ 2 := by
      calc quadForm (A c) u ≤ |quadForm (A c) u| := le_abs_self _
        _ ≤ opNorm (A c) * ‖u‖ * ‖u‖ := abs_inner_toEuclideanLin_le_opNorm _ u u
        _ = ((1 / 2) * opNorm S * opNorm (R c)) * ‖u‖ ^ 2 := by
            rw [opNorm_smul, abs_of_pos (by positivity)]
            ring
        _ ≤ ((1 / 2) * opNorm S * (1 + α)) * ‖u‖ ^ 2 := by gcongr; exact hR_op c
        _ ≤ opNorm S * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg ‖u‖)
    linarith
  have htrR : ∀ c : Fin k → Bool, (R c).trace = (m : ℝ) := by
    intro c
    have htr_eq : (R c).trace = (rank2PerturbMatrix α (w c)).trace := by
      rw [Matrix.trace, Matrix.trace]
      simp only [R, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag_apply,
        Equiv.symm_symm]
      exact e.sum_comp fun j : Fin (k + 1) ↦ rank2PerturbMatrix α (w c) j j
    rw [htr_eq, trace_rank2PerturbMatrix, hm_eq, Nat.cast_add, Nat.cast_one]
  have hA_mem : ∀ c : Fin k → Bool, liftedGaussianMeasure hmd (A c) ∈ covClassSpec S := by
    intro c
    refine ⟨isProbabilityMeasure_liftedGaussianMeasure hmd (hA_pos c).posSemidef,
      memLp_two_liftedGaussianMeasure hmd (hA_pos c).posSemidef,
      integral_id_liftedGaussianMeasure hmd (hA_pos c).posSemidef, ?_, ?_⟩
    · rw [covMatrix_liftedGaussianMeasure hmd (hA_pos c).posSemidef,
        opNorm_embedMatrix_mul_transpose hmd (hA_pos c).isHermitian,
        opNorm_smul, abs_of_pos (by positivity)]
      have := hR_op c
      nlinarith
    · rw [covMatrix_liftedGaussianMeasure hmd (hA_pos c).posSemidef,
        trace_embedMatrix_mul_transpose hmd (A c)]
      simp only [A, Matrix.trace_smul, htrR c, smul_eq_mul]
      linarith
  set s := louniciKappa * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ))
  let Q : (Fin k → Bool) → Measure (Fin N → EuclideanSpace ℝ (Fin d)) := fun c ↦
    Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hmd (A c)
  have hQ_prob : ∀ c, IsProbabilityMeasure (Q c) := fun c ↦ by
    have := isProbabilityMeasure_liftedGaussianMeasure hmd (hA_pos c).posSemidef
    dsimp [Q]
    infer_instance
  let B : (Fin k → Bool) → Set (Fin N → EuclideanSpace ℝ (Fin d)) := fun c ↦
    {x | opNorm (φ x δ - TauCeti.covMatrix (liftedGaussianMeasure hmd (A c))) < s}
  have hB_meas : ∀ c ∈ C, MeasurableSet (B c) := by
    intro c _
    have hcont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
        opNorm (M - TauCeti.covMatrix (liftedGaussianMeasure hmd (A c))) :=
      continuous_opNorm_aux.comp (continuous_id.sub continuous_const)
    exact measurableSet_lt (hcont.measurable.comp hφ) measurable_const
  have hB_disj : (C : Set (Fin k → Bool)).PairwiseDisjoint B := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (B c₁) (B c₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [B, Set.mem_ofPred_eq] at hx₁ hx₂
    set S₁ := TauCeti.covMatrix (liftedGaussianMeasure hmd (A c₁))
    set S₂ := TauCeti.covMatrix (liftedGaussianMeasure hmd (A c₂))
    have hdiff_cov : S₁ - S₂ = embedMatrix hmd * (A c₁ - A c₂) * (embedMatrix hmd)ᵀ := by
      simp only [S₁, S₂, covMatrix_liftedGaussianMeasure hmd (hA_pos c₁).posSemidef,
        covMatrix_liftedGaussianMeasure hmd (hA_pos c₂).posSemidef, Matrix.mul_sub, Matrix.sub_mul]
    have hsep_cov : (1 / 32) * opNorm S * Real.sqrt ((m : ℝ) / (N : ℝ)) ≤ opNorm (S₁ - S₂) := by
      rw [hdiff_cov, opNorm_embedMatrix_mul_transpose hmd
        ((hA_pos c₁).isHermitian.sub (hA_pos c₂).isHermitian)]
      have hA_sub : A c₁ - A c₂ = ((1 / 2) * opNorm S) • (R c₁ - R c₂) := by
        simp only [A, smul_sub]
      rw [hA_sub, opNorm_smul, abs_of_pos (by positivity)]
      have hR_sub : (α / 2) * ‖w c₁ - w c₂‖ ≤ opNorm (R c₁ - R c₂) := by
        have hstep := opNorm_rank2PerturbMatrix_sub_ge hα_pos.le (w c₁) (w c₂)
        have hpos1 := posDef_rank2PerturbMatrix (by rw [abs_of_nonneg hα_pos.le]; linarith)
          (hw_norm c₁).le
        have hpos2 := posDef_rank2PerturbMatrix (by rw [abs_of_nonneg hα_pos.le]; linarith)
          (hw_norm c₂).le
        refine hstep.trans (opNorm_le_of_forall_quadForm
          (hpos1.isHermitian.sub hpos2.isHermitian) (opNorm_nonneg _) fun u hu ↦ ?_)
        rw [mem_unitSphere_iff] at hu
        set u' : EuclideanSpace ℝ (Fin m) :=
          WithLp.toLp 2 (fun i : Fin m ↦ u.ofLp (e i))
        have hu'_sphere : u' ∈ unitSphere m := by
          rw [mem_unitSphere_iff]
          have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
            simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, u']
            exact e.sum_comp fun j : Fin (k + 1) ↦ u.ofLp j ^ 2
          rw [hu, one_pow] at hsq
          nlinarith [norm_nonneg u']
        have hq : quadForm (rank2PerturbMatrix α (w c₁) - rank2PerturbMatrix α (w c₂)) u =
            quadForm (R c₁ - R c₂) u' := by
          simp only [quadForm_eq_dotProduct, R, Matrix.reindex_apply, Matrix.sub_apply,
            Matrix.submatrix_apply, dotProduct, Matrix.mulVec, u', Equiv.symm_symm]
          have h_inner : ∀ j : Fin (k + 1),
              (∑ l : Fin (k + 1),
                (rank2PerturbMatrix α (w c₁) j l - rank2PerturbMatrix α (w c₂) j l) * u.ofLp l) =
              ∑ l : Fin m,
                (rank2PerturbMatrix α (w c₁) j (e l) - rank2PerturbMatrix α (w c₂) j (e l)) *
                  u.ofLp (e l) := by
            intro j
            exact (e.sum_comp fun l : Fin (k + 1) ↦
              (rank2PerturbMatrix α (w c₁) j l - rank2PerturbMatrix α (w c₂) j l) * u.ofLp l).symm
          simp_rw [h_inner]
          exact (e.sum_comp fun j : Fin (k + 1) ↦
            u.ofLp j * ∑ l : Fin m,
              (rank2PerturbMatrix α (w c₁) j (e l) - rank2PerturbMatrix α (w c₂) j (e l)) *
                u.ofLp (e l)).symm
        rw [hq]
        calc |quadForm (R c₁ - R c₂) u'|
            ≤ opNorm (R c₁ - R c₂) * ‖u'‖ * ‖u'‖ := abs_inner_toEuclideanLin_le_opNorm _ u' u'
          _ = opNorm (R c₁ - R c₂) := by rw [mem_unitSphere_iff.mp hu'_sphere]; ring
      have hw1 := hw_sep c₁ hc₁ c₂ hc₂ hne
      calc (1 / 32) * opNorm S * Real.sqrt ((m : ℝ) / (N : ℝ))
          = ((1 / 2) * opNorm S) * ((α / 2) * 1) := by simp only [α]; ring
        _ ≤ ((1 / 2) * opNorm S) * ((α / 2) * ‖w c₁ - w c₂‖) := by gcongr
        _ ≤ ((1 / 2) * opNorm S) * opNorm (R c₁ - R c₂) := by gcongr
    have h2s_lt : 2 * s < (1 / 32) * opNorm S * Real.sqrt ((m : ℝ) / (N : ℝ)) := by
      have hsqrt_er : Real.sqrt (effectiveRank S / (N : ℝ)) ≤
          Real.sqrt 2 * Real.sqrt ((m : ℝ) / (N : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hr_le hN_pos.le
      have hs2_lt2 : Real.sqrt 2 < 2 := by
        calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) / (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      simp only [s, louniciKappa_def]
      calc 2 * ((1 / 128 : ℝ) * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)))
          ≤ 2 * ((1 / 128 : ℝ) * opNorm S * (Real.sqrt 2 * Real.sqrt ((m : ℝ) / (N : ℝ)))) := by
            gcongr
        _ < 2 * ((1 / 128 : ℝ) * opNorm S * (2 * Real.sqrt ((m : ℝ) / (N : ℝ)))) := by gcongr
        _ = (1 / 32) * opNorm S * Real.sqrt ((m : ℝ) / (N : ℝ)) := by ring
    have htri : opNorm (S₁ - S₂) ≤ opNorm (φ x δ - S₁) + opNorm (φ x δ - S₂) := by
      have heq : S₁ - S₂ = (S₁ - φ x δ) + (φ x δ - S₂) := by abel
      rw [heq]
      calc opNorm ((S₁ - φ x δ) + (φ x δ - S₂))
          ≤ opNorm (S₁ - φ x δ) + opNorm (φ x δ - S₂) := opNorm_add_le _ _
        _ = opNorm (φ x δ - S₁) + opNorm (φ x δ - S₂) := by rw [opNorm_sub_comm]
    linarith
  set A₀ : Matrix (Fin m) (Fin m) ℝ :=
    ((1 / 2) * opNorm S) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hA₀_pos : A₀.PosDef := Matrix.PosDef.one.smul (by positivity)
  set ν : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hmd A₀
  have := isProbabilityMeasure_liftedGaussianMeasure hmd hA₀_pos.posSemidef
  have hkl_fin : ∀ c ∈ C, klDiv (Q c) ν ≠ ∞ := fun c _ ↦
    klDiv_pi_liftedGaussianMeasure_ne_top hmd (hA_pos c) hA₀_pos
  have hkl_bound : ∀ c ∈ C, (klDiv (Q c) ν).toReal ≤ (m : ℝ) / 64 := by
    intro c _
    have h1 := toReal_klDiv_pi_liftedGaussianMeasure_le (N := N) hmd (hA_pos c) hA₀_pos
    have hscale : (klDiv (multivariateGaussian 0 (A c)) (multivariateGaussian 0 A₀)).toReal =
        (klDiv (multivariateGaussian 0 (rank2PerturbMatrix α (w c)))
          (multivariateGaussian 0 (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))).toReal := by
      have hpos_rk := posDef_rank2PerturbMatrix (by rw [abs_of_nonneg hα_pos.le]; linarith)
        (hw_norm c).le
      rw [toReal_klDiv_multivariateGaussian_same_mean 0 (hA_pos c) hA₀_pos,
        toReal_klDiv_multivariateGaussian_same_mean 0 hpos_rk Matrix.PosDef.one]
      have hdet : A₀.det / (A c).det =
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).det / (rank2PerturbMatrix α (w c)).det := by
        simp only [A₀, A, R, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
          Matrix.reindex_apply, Matrix.det_submatrix_equiv_self, mul_one]
        have hpow_ne : (((1 / 2) * opNorm S) ^ m) ≠ 0 := by positivity
        field_simp [hpow_ne]
      have htr : (A₀⁻¹ * A c).trace =
          ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)⁻¹ * rank2PerturbMatrix α (w c)).trace := by
        have hinv : A₀⁻¹ = ((1 / 2) * opNorm S)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) :=
          inv_smul_one (by positivity)
        rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
          smul_eq_mul, inv_one, Matrix.one_mul]
        have htr_eq : (R c).trace = (rank2PerturbMatrix α (w c)).trace := by
          rw [Matrix.trace, Matrix.trace]
          simp only [R, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag_apply,
            Equiv.symm_symm]
          exact e.sum_comp fun j : Fin (k + 1) ↦ rank2PerturbMatrix α (w c) j j
        rw [show ((1 / 2 * opNorm S) • R c).trace =
          (1 / 2 * opNorm S) * (R c).trace from Matrix.trace_smul _ _, htr_eq]
        field_simp [hS_pos.ne']
      rw [hdet, htr, Fintype.card_fin, Fintype.card_fin, hm_eq, Nat.cast_add, Nat.cast_one]
    rw [hscale] at h1
    have hkl_rk := toReal_klDiv_rank2PerturbMatrix_le hα_pos.le (by linarith) (hw_norm c)
    have hprod : (N : ℝ) * α ^ 2 = (m : ℝ) / 64 := by
      simp only [α]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hN_pos.ne']
      ring
    linarith [mul_le_mul_of_nonneg_left hkl_rk (Nat.cast_nonneg N)]
  have hfano := one_sub_avg_klDiv_add_log_two_div_log_le hC_card hB_disj hB_meas
    (fun c _ ↦ hQ_prob c) ν hkl_fin
  have hlog_card_pos : 0 < Real.log (C.card : ℝ) := by
    have : (1 : ℝ) < C.card := by exact_mod_cast (by omega : 1 < C.card)
    exact Real.log_pos this
  have havg_le : (∑ c ∈ C, (klDiv (Q c) ν).toReal) / (C.card : ℝ) ≤ (m : ℝ) / 64 := by
    have hC_pos_real : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
    rw [div_le_iff₀ hC_pos_real]
    calc ∑ c ∈ C, (klDiv (Q c) ν).toReal
        ≤ ∑ _ ∈ C, ((m : ℝ) / 64) := Finset.sum_le_sum hkl_bound
      _ = ((m : ℝ) / 64) * (C.card : ℝ) := by simp [mul_comm]
  have hlog2_le : Real.log 2 ≤ (1 / 2) * Real.log (C.card : ℝ) := by
    have hk_ge16 : (16 : ℝ) ≤ k := by exact_mod_cast hk16
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    linarith [mul_le_mul_of_nonneg_right hk_ge16 hlog2_nn]
  have hm_le_log : (m : ℝ) / 64 ≤ (1 / 4) * Real.log (C.card : ℝ) := by
    have hm_real : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hm_eq
    have hk_ge16 : (16 : ℝ) ≤ k := by exact_mod_cast hk16
    have hlog2_gt := Real.log_two_gt_d9
    have hkl2 : (k : ℝ) * (0.6931471803 / 32) ≤ (1 / 4) * ((k : ℝ) * Real.log 2 / 8) := by
      have h1 : (k : ℝ) * (0.6931471803 / 32) ≤ (k : ℝ) * (Real.log 2 / 32) := by gcongr
      linarith
    linarith
  have hratio_le : ((∑ c ∈ C, (klDiv (Q c) ν).toReal) / (C.card : ℝ) + Real.log 2) /
      Real.log (C.card : ℝ) ≤ 3 / 4 := by
    rw [div_le_iff₀ hlog_card_pos]
    linarith
  have havg_err : (1 / 4 : ℝ) ≤ 1 - (∑ c ∈ C, (Q c).real (B c)) / (C.card : ℝ) := by
    linarith
  have hex_c : ∃ c ∈ C, louniciBeta ≤ 1 - (Q c).real (B c) := by
    by_contra hall
    push Not at hall
    have hC_pos_real : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
    have hsum_gt : (3 / 4 : ℝ) * (C.card : ℝ) < ∑ c ∈ C, (Q c).real (B c) := by
      have h1 : ∑ c ∈ C, (3 / 4 : ℝ) < ∑ c ∈ C, (Q c).real (B c) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun c hc ↦ ?_
        have hlt := hall c hc
        rw [louniciBeta_def] at hlt
        linarith
      simpa [mul_comm] using h1
    have hdiv_gt : 3 / 4 < (∑ c ∈ C, (Q c).real (B c)) / (C.card : ℝ) := by
      rwa [lt_div_iff₀ hC_pos_real]
    linarith
  obtain ⟨c, hcC, hc_err⟩ := hex_c
  refine ⟨A c, (hA_pos c).posSemidef, hA_le c, hA_mem c, ?_⟩
  have hcompl : (B c)ᶜ =
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        s ≤ opNorm (φ x δ - TauCeti.covMatrix (liftedGaussianMeasure hmd (A c)))} := by
    ext x
    simp [B]
  change louniciBeta ≤ (Q c).real
    {x : Fin N → EuclideanSpace ℝ (Fin d) |
      s ≤ opNorm (φ x δ - TauCeti.covMatrix (liftedGaussianMeasure hmd (A c)))}
  rw [← hcompl, measureReal_compl (hB_meas c hcC), probReal_univ]
  exact hc_err

end Papers.arxiv_2402_08288
