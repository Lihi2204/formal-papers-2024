module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.ForwardCoercivity
public import Papers.arxiv_2412_20650.ForwardRiccatiSquare

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# A Priori Norm and Local Coercivity Bounds for the Fluctuation Riccati Equation

Establishes the uniform operator-norm bound and uniform left-neighborhood block coercivity
(`hapriori1`) for subinterval solutions of `\eqref{eq: Pi riccati1}` under Assumption `A3`,
supporting Corollary 3.2 (`\label{coro: 2}`, `lines 509–535`) of Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.riccati1GainV`, `Papers.arxiv_2412_20650.riccati1GainU`,
  `Papers.arxiv_2412_20650.memDetLinfty_riccati1Gain`,
  `Papers.arxiv_2412_20650.stackVec_riccati1Gain_add_eq_zero`,
  `Papers.arxiv_2412_20650.memDetLinfty_symmBlockMat`.
- `Papers.arxiv_2412_20650.runningQuadForm_spike_split_Ioc`,
  `Papers.arxiv_2412_20650.closedLoop_riccati1_cost_ge`,
  `Papers.arxiv_2412_20650.IsForwardRiccati1SolOn.mono_left`,
  `Papers.arxiv_2412_20650.inner_forwardRiccatiBlockR1_split`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1,
  `Corollary 3.2` (`lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section ForwardRiccatiBounds1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Optimal fluctuation feedback gain for the `v`-component on `(t₁, T]` from a subinterval
solution `P_mat` of `\eqref{eq: Pi riccati1}`. -/
def riccati1GainV (t₁ : ℝ) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if t ≤ t₁ then 0 else
    -((blockInl n m)ᵀ * ((forwardRiccatiBlockR1 w t (P_mat t))⁻¹ *
      forwardRiccatiColL1 c w t (P_mat t)))

/-- Optimal fluctuation feedback gain for the `u`-component on `(t₁, T]` from a subinterval
solution `P_mat` of `\eqref{eq: Pi riccati1}`. -/
def riccati1GainU (t₁ : ℝ) (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if t ≤ t₁ then 0 else
    -((blockInr n m)ᵀ * ((forwardRiccatiBlockR1 w t (P_mat t))⁻¹ *
      forwardRiccatiColL1 c w t (P_mat t)))

/-- `riccati1GainV` and `riccati1GainU` belong to `MemDetLinfty T` when `P_mat` solves
`IsForwardRiccati1SolOn t₁ T`. -/
theorem memDetLinfty_riccati1Gain {t₁ : ℝ} {T : ℝ≥0} (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hP : IsForwardRiccati1SolOn t₁ T c w lam P_mat) :
    MemDetLinfty T (riccati1GainV t₁ c w P_mat) ∧
      MemDetLinfty T (riccati1GainU t₁ c w P_mat) := by
  let P_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t ≤ t₁ then P_mat t₁ else P_mat t
  obtain ⟨_, _, hMemP, _, _, hUp, _⟩ := hP.extLeft ht₁0 ht₁T
  let R1_g : ℝ → Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
    fun t ↦ if t ≤ t₁ then (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) else
      forwardRiccatiBlockR1 w t (P_ext t)
  have hR1g_mem : MemDetLinfty T R1_g :=
    memDetLinfty_ite_le t₁ (memDetLinfty_const T (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ))
      (memDetLinfty_forwardRiccatiBlockR1 hw hMemP)
  have hR1g_up : IsUniformlyPosDefOn T R1_g := by
    obtain ⟨hS, α, hα, hq⟩ := hUp
    refine ⟨?_, min 1 α, lt_min zero_lt_one hα, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Icc] at hS
      filter_upwards [hS] with t htS htT
      dsimp only [R1_g]; split_ifs with h
      · exact Matrix.isSymm_one
      · exact htS ⟨le_of_not_ge h, htT.2⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      rw [ae_restrict_iff' measurableSet_Icc] at hq
      filter_upwards [hq] with t htq htT x
      dsimp only [R1_g]; split_ifs with h
      · simp only [one_matVecMul, real_inner_self_eq_norm_sq]
        exact (mul_le_mul_of_nonneg_right (min_le_left 1 α) (sq_nonneg ‖x‖)).trans_eq (one_mul _)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
          (htq ⟨le_of_not_ge h, htT.2⟩ x)
  have hR1g_inv : MemDetLinfty T (fun t ↦ (R1_g t)⁻¹) := hR1g_up.memDetLinfty_inv hR1g_mem
  have hL1_mem : MemDetLinfty T (fun t ↦ forwardRiccatiColL1 c w t (P_ext t)) :=
    memDetLinfty_forwardRiccatiColL1 hc hw hMemP
  have hfull : MemDetLinfty T (fun t ↦ (R1_g t)⁻¹ * forwardRiccatiColL1 c w t (P_ext t)) :=
    hR1g_inv.mul hL1_mem
  have hV_eq : riccati1GainV t₁ c w P_mat = fun t ↦ if t ≤ t₁ then 0 else
      -((blockInl n m)ᵀ * ((R1_g t)⁻¹ * forwardRiccatiColL1 c w t (P_ext t))) := by
    funext t; dsimp only [riccati1GainV, R1_g, P_ext]; split_ifs <;> simp
  have hU_eq : riccati1GainU t₁ c w P_mat = fun t ↦ if t ≤ t₁ then 0 else
      -((blockInr n m)ᵀ * ((R1_g t)⁻¹ * forwardRiccatiColL1 c w t (P_ext t))) := by
    funext t; dsimp only [riccati1GainU, R1_g, P_ext]; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · rw [hV_eq]
    exact memDetLinfty_ite_le t₁ (memDetLinfty_zero T)
      (((memDetLinfty_const T (blockInl n m)ᵀ).mul hfull).neg)
  · rw [hU_eq]
    exact memDetLinfty_ite_le t₁ (memDetLinfty_zero T)
      (((memDetLinfty_const T (blockInr n m)ᵀ).mul hfull).neg)

/-- Pointwise cancellation of the `forwardRiccatiBlockR1` square-completion integrand
on `(t₁, T]`. -/
theorem stackVec_riccati1Gain_add_eq_zero {t₁ t : ℝ} (ht : t₁ < t)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stackVec (matVecMul (riccati1GainV t₁ c w P_mat t) x)
        (matVecMul (riccati1GainU t₁ c w P_mat t) x) +
      matVecMul ((forwardRiccatiBlockR1 w t (P_mat t))⁻¹ *
        forwardRiccatiColL1 c w t (P_mat t)) x = 0 := by
  have hnot : ¬ t ≤ t₁ := not_le.mpr ht
  simp only [riccati1GainV, riccati1GainU, hnot, ↓reduceIte, neg_matVecMul,
    ← matVecMul_matVecMul (blockInl n m)ᵀ, ← matVecMul_matVecMul (blockInr n m)ᵀ,
    ← fstOfStack_def, ← sndOfStack_def]
  set z := matVecMul ((forwardRiccatiBlockR1 w t (P_mat t))⁻¹ *
    forwardRiccatiColL1 c w t (P_mat t)) x
  have hneg : stackVec (-(fstOfStack z)) (-(sndOfStack z)) =
      -stackVec (fstOfStack z) (sndOfStack z) := by
    simp only [stackVec_def, matVecMul_neg]; abel
  rw [hneg, stackVec_fst_snd, neg_add_cancel]

/-- `symmBlockMat` of bounded matrix processes belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_symmBlockMat {T : ℝ≥0}
    {A₁₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₁₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {A₂₂ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (h₁₁ : MemDetLinfty T A₁₁) (h₁₂ : MemDetLinfty T A₁₂) (h₂₂ : MemDetLinfty T A₂₂) :
    MemDetLinfty T (fun t ↦ symmBlockMat (A₁₁ t) (A₁₂ t) (A₂₂ t)) := by
  rw [show (fun t ↦ symmBlockMat (A₁₁ t) (A₁₂ t) (A₂₂ t)) = fun t ↦
    blockInl n m * A₁₁ t * (blockInl n m)ᵀ + blockInl n m * A₁₂ t * (blockInr n m)ᵀ +
      blockInr n m * (A₁₂ t)ᵀ * (blockInl n m)ᵀ +
        blockInr n m * A₂₂ t * (blockInr n m)ᵀ from funext fun t ↦ symmBlockMat_eq_sum _ _ _]
  have hE₁ := memDetLinfty_const T (blockInl n m); have hE₂ := memDetLinfty_const T (blockInr n m)
  exact (((((hE₁.mul h₁₁).mul hE₁.transpose).add ((hE₁.mul h₁₂).mul hE₂.transpose)).add
    ((hE₂.mul h₁₂.transpose).mul hE₁.transpose)).add ((hE₂.mul h₂₂).mul hE₂.transpose))

private lemma spikeIoc_block_setIntegral (hW : IsFilteredPreBrownianReal ℱ W P) {T a b : ℝ≥0}
    (hab : a < b) (hbT : b ≤ T) {R₁₁ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R₁₂ : ℝ → Matrix (Fin n) (Fin m) ℝ} {R₂₂ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (h11 : MemDetLinfty T R₁₁) (h12 : MemDetLinfty T R₁₂) (h22 : MemDetLinfty T R₂₂)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    let v₀ := spikeIoc W a b (fstOfStack x)
    let u₀ := spikeIoc W a b (sndOfStack x)
    ∫ p in Ioc a b ×ˢ univ,
      (⟪matVecMul (R₁₁ (p.1 : ℝ)) (v₀ p.1 p.2), v₀ p.1 p.2⟫_ℝ +
        2 * ⟪matVecMul (R₁₂ (p.1 : ℝ)) (u₀ p.1 p.2), v₀ p.1 p.2⟫_ℝ +
        ⟪matVecMul (R₂₂ (p.1 : ℝ)) (u₀ p.1 p.2), u₀ p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
      ((b : ℝ) - a)⁻¹ * ∫ s in Ioc (a : ℝ) (b : ℝ),
        ⟪matVecMul (symmBlockMat (R₁₁ s) (R₁₂ s) (R₂₂ s)) x, x⟫_ℝ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro v₀ u₀
  have hv₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (fstOfStack x)
  have hu₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (sndOfStack x)
  have hF_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (R₁₁ (p.1 : ℝ)) (v₀ p.1 p.2), v₀ p.1 p.2⟫_ℝ +
        2 * ⟪matVecMul (R₁₂ (p.1 : ℝ)) (u₀ p.1 p.2), v₀ p.1 p.2⟫_ℝ +
        ⟪matVecMul (R₂₂ (p.1 : ℝ)) (u₀ p.1 p.2), u₀ p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    (((hv₀.matVecMul h11).2.integrable_inner (𝕜 := ℝ) hv₀.2).add
      (((hu₀.matVecMul h12).2.integrable_inner (𝕜 := ℝ) hv₀.2).const_mul 2)).add
      ((hu₀.matVecMul h22).2.integrable_inner (𝕜 := ℝ) hu₀.2)
  have hpr : ((timeMeasure T).prod P).restrict (Ioc a b ×ˢ univ) =
      ((timeMeasure T).restrict (Ioc a b)).prod P := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  rw [hpr, integral_prod _ (hpr ▸ hF_int.integrableOn)]
  have ht_eq : ∫ t in Ioc a b, ∫ ω, (⟪matVecMul (R₁₁ (t : ℝ)) (v₀ t ω), v₀ t ω⟫_ℝ +
        2 * ⟪matVecMul (R₁₂ (t : ℝ)) (u₀ t ω), v₀ t ω⟫_ℝ +
        ⟪matVecMul (R₂₂ (t : ℝ)) (u₀ t ω), u₀ t ω⟫_ℝ) ∂P ∂(timeMeasure T) =
      ∫ t in Ioc a b, ((b : ℝ) - a)⁻¹ *
        ⟪matVecMul (symmBlockMat (R₁₁ (t : ℝ)) (R₁₂ (t : ℝ)) (R₂₂ (t : ℝ))) x, x⟫_ℝ
        ∂(timeMeasure T) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hpt (ω : Ω) : ⟪matVecMul (R₁₁ (t : ℝ)) (v₀ t ω), v₀ t ω⟫_ℝ +
          2 * ⟪matVecMul (R₁₂ (t : ℝ)) (u₀ t ω), v₀ t ω⟫_ℝ +
          ⟪matVecMul (R₂₂ (t : ℝ)) (u₀ t ω), u₀ t ω⟫_ℝ =
        ((b : ℝ) - a)⁻¹ *
          ⟪matVecMul (symmBlockMat (R₁₁ (t : ℝ)) (R₁₂ (t : ℝ)) (R₂₂ (t : ℝ))) x, x⟫_ℝ := by
      have ht' : a < t ∧ t ≤ b := ht
      have hsq : ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω) *
          ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω) = ((b : ℝ) - a)⁻¹ := by
        have h1 : sgnInc W a ω * sgnInc W a ω = 1 := by
          simpa only [sq] using sgnInc_sq_eq_one W a ω
        have h2 : (Real.sqrt ((b : ℝ) - a))⁻¹ * (Real.sqrt ((b : ℝ) - a))⁻¹ = ((b : ℝ) - a)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hba.le]
        calc ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω) *
              ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω)
            = ((Real.sqrt ((b : ℝ) - a))⁻¹ * (Real.sqrt ((b : ℝ) - a))⁻¹) *
                (sgnInc W a ω * sgnInc W a ω) := by ring
          _ = ((b : ℝ) - a)⁻¹ := by rw [h2, h1, mul_one]
      have hx_eq : x = stackVec (fstOfStack x) (sndOfStack x) := (stackVec_fst_snd x).symm
      conv_rhs => rw [hx_eq, inner_symmBlockMat_stackVec]
      simp only [v₀, u₀, spikeIoc_def, ht', and_self, ↓reduceIte, matVecMul_smul, inner_smul_left,
        inner_smul_right, conj_trivial]
      linear_combination (⟪matVecMul (R₁₁ ↑t) (fstOfStack x), fstOfStack x⟫_ℝ +
        2 * ⟪matVecMul (R₁₂ ↑t) (sndOfStack x), fstOfStack x⟫_ℝ +
        ⟪matVecMul (R₂₂ ↑t) (sndOfStack x), sndOfStack x⟫_ℝ) * hsq
    simp_rw [hpt]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [ht_eq, integral_const_mul]
  have haesm : AEStronglyMeasurable (fun s ↦
      ⟪matVecMul (symmBlockMat (R₁₁ s) (R₁₂ s) (R₂₂ s)) x, x⟫_ℝ)
      (volume.restrict (Icc (0 : ℝ) T)) := by
    have hsm : AEStronglyMeasurable (fun s ↦ symmBlockMat (R₁₁ s) (R₁₂ s) (R₂₂ s))
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (memDetLinfty_symmBlockMat h11 h12 h22).2.aestronglyMeasurable
    exact ((continuous_matVecMul.comp (continuous_id.prodMk continuous_const)).inner
      continuous_const).comp_aestronglyMeasurable hsm
  rw [setIntegral_timeMeasure_Ioc_coe hbT haesm]

/-- Bounds the running quadratic form over `[0, t₁]` along a Brownian spike variation `(v₀, u₀)` by
the average of the `(R₁₁, R₁₂, R₂₂)` block on `(a, b]` plus an `O(√(t₁ - a))` remainder. -/
theorem runningQuadForm_spike_split_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    {T a b t₁ : ℝ≥0} (hab : a < b) (hbt₁ : b ≤ t₁) (ht₁T : t₁ ≤ T)
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w)
    {cQ cS1 cS2 : ℝ} (hcQ : 0 ≤ cQ) (hcS1 : 0 ≤ cS1) (hcS2 : 0 ≤ cS2)
    (hQe : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.Q t‖ ≤ cQ)
    (hS1e : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.S1 t‖ ≤ cS1)
    (hS2e : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖w.S2 t‖ ≤ cS2)
    {X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX₀ : MemProgressiveL2 ℱ P T X₀)
    (hX_zero_left : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 a, X₀ t ω = 0)
    {K_X : ℝ} (hKX : 0 ≤ K_X) (x : EuclideanSpace ℝ (Fin (n + m)))
    (hSup_bd : ∫ ω, (sSup ((fun t ↦ ‖X₀ t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤ K_X *
      (‖sndOfStack x‖ ^ 2 + ‖fstOfStack x‖ ^ 2))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X₀ t ω) (Icc 0 T))
    (hSup_mem : MemLp (fun ω ↦ sSup ((fun t ↦ ‖X₀ t ω‖) '' Icc 0 T)) 2 P) :
    let v₀ := spikeIoc W a b (fstOfStack x)
    let u₀ := spikeIoc W a b (sndOfStack x)
    ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (X₀ p.1 p.2) (v₀ p.1 p.2) (u₀ p.1 p.2) ∂((timeMeasure t₁).prod P) ≤
      ((b : ℝ) - a)⁻¹ * (∫ s in Ioc (a : ℝ) (b : ℝ),
        ⟪matVecMul (symmBlockMat (w.R11 s) (w.R12 s) (w.R22 s)) x, x⟫_ℝ) +
      (cQ * K_X * ((t₁ : ℝ) - a) +
        2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro v₀ u₀
  have hat₁ : a ≤ t₁ := hab.le.trans hbt₁
  have haT : a ≤ T := hat₁.trans ht₁T
  have hbT : b ≤ T := hbt₁.trans ht₁T
  have hv₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (fstOfStack x)
  have hu₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (sndOfStack x)
  have hx_norm : ‖sndOfStack x‖ ^ 2 + ‖fstOfStack x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := norm_sq_stackVec (fstOfStack x) (sndOfStack x)
    rw [stackVec_fst_snd] at h; linarith
  let F_Q : ℝ≥0 × Ω → ℝ := fun p ↦ ⟪matVecMul (w.Q (p.1 : ℝ)) (X₀ p.1 p.2), X₀ p.1 p.2⟫_ℝ
  let F_S1 : ℝ≥0 × Ω → ℝ := fun p ↦ 2 * ⟪matVecMul (w.S1 (p.1 : ℝ)) (v₀ p.1 p.2), X₀ p.1 p.2⟫_ℝ
  let F_S2 : ℝ≥0 × Ω → ℝ := fun p ↦ 2 * ⟪matVecMul (w.S2 (p.1 : ℝ)) (u₀ p.1 p.2), X₀ p.1 p.2⟫_ℝ
  let F_R : ℝ≥0 × Ω → ℝ := fun p ↦
    ⟪matVecMul (w.R11 (p.1 : ℝ)) (v₀ p.1 p.2), v₀ p.1 p.2⟫_ℝ +
      2 * ⟪matVecMul (w.R12 (p.1 : ℝ)) (u₀ p.1 p.2), v₀ p.1 p.2⟫_ℝ +
      ⟪matVecMul (w.R22 (p.1 : ℝ)) (u₀ p.1 p.2), u₀ p.1 p.2⟫_ℝ
  have hFQ_int : Integrable F_Q ((timeMeasure T).prod P) :=
    (hX₀.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hX₀.2
  have hFS1_int : Integrable F_S1 ((timeMeasure T).prod P) :=
    ((hv₀.matVecMul hw.memDetLinfty_S1).2.integrable_inner (𝕜 := ℝ) hX₀.2).const_mul 2
  have hFS2_int : Integrable F_S2 ((timeMeasure T).prod P) :=
    ((hu₀.matVecMul hw.memDetLinfty_S2).2.integrable_inner (𝕜 := ℝ) hX₀.2).const_mul 2
  have hFR_int : Integrable F_R ((timeMeasure T).prod P) :=
    (((hv₀.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hv₀.2).add
      (((hu₀.matVecMul hw.memDetLinfty_R12).2.integrable_inner (𝕜 := ℝ) hv₀.2).const_mul 2)).add
      ((hu₀.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) hu₀.2)
  have hm_t₁ : (timeMeasure t₁).prod P ≤ (timeMeasure T).prod P := prod_timeMeasure_mono P ht₁T
  have hsum_eq : ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (X₀ p.1 p.2) (v₀ p.1 p.2) (u₀ p.1 p.2) ∂((timeMeasure t₁).prod P) =
      ∫ p, F_Q p ∂((timeMeasure t₁).prod P) + ∫ p, F_S1 p ∂((timeMeasure t₁).prod P) +
        ∫ p, F_S2 p ∂((timeMeasure t₁).prod P) + ∫ p, F_R p ∂((timeMeasure t₁).prod P) := by
    have heq : (fun p ↦ runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
          (X₀ p.1 p.2) (v₀ p.1 p.2) (u₀ p.1 p.2)) = fun p ↦ F_Q p + F_S1 p + F_S2 p + F_R p := by
      funext p; rw [runningQuadForm_def]; dsimp only [F_Q, F_S1, F_S2, F_R]; ring
    have i1 := hFQ_int.mono_measure hm_t₁; have i2 := hFS1_int.mono_measure hm_t₁
    have i3 := hFS2_int.mono_measure hm_t₁; have i4 := hFR_int.mono_measure hm_t₁
    have i12 : Integrable (fun p ↦ F_Q p + F_S1 p) ((timeMeasure t₁).prod P) := i1.add i2
    have i123 : Integrable (fun p ↦ F_Q p + F_S1 p + F_S2 p) ((timeMeasure t₁).prod P) :=
      i12.add i3
    rw [heq, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
  have hX_Ioc_bd : ∫ p in Ioc a t₁ ×ˢ univ, ‖X₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) ≤
      ((t₁ : ℝ) - a) * (K_X * ‖x‖ ^ 2) := by
    have hX2_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X₀ p.1 p.2‖ ^ 2) ((timeMeasure t₁).prod P) :=
      (integrable_norm_sq_prod hX₀).mono_measure hm_t₁
    let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖X₀ t ω‖) '' Icc 0 T)
    have hS2_int : Integrable (fun p : ℝ≥0 × Ω ↦ S p.2 ^ 2) ((timeMeasure t₁).prod P) := by
      have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ S p.2 ^ 2) ((timeMeasure t₁).prod P) :=
        ((hSup_mem.aestronglyMeasurable.pow 2).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
      rw [integrable_prod_iff hm]
      refine ⟨.of_forall fun _ ↦ hSup_mem.integrable_sq, ?_⟩
      simpa only [integral_const] using integrable_const _
    have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t₁).prod P).restrict (Ioc a t₁ ×ˢ univ),
        ‖X₀ p.1 p.2‖ ^ 2 ≤ S p.2 ^ 2 := by
      have h1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t₁).prod P),
          ContinuousOn (fun t ↦ X₀ t p.2) (Icc 0 T) :=
        Measure.quasiMeasurePreserving_snd.ae hX_cont
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ),
        h1.filter_mono (ae_mono Measure.restrict_le_self)] with p hp hcp
      have hpt : p.1 ∈ Icc 0 T := ⟨bot_le, hp.1.2.trans ht₁T⟩
      have hbd : ‖X₀ p.1 p.2‖ ≤ S p.2 :=
        le_csSup (isCompact_Icc.image_of_continuousOn hcp.norm).bddAbove ⟨p.1, hpt, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hpr : ((timeMeasure t₁).prod P).restrict (Ioc a t₁ ×ˢ univ) =
        ((timeMeasure t₁).restrict (Ioc a t₁)).prod P := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine (setIntegral_mono_ae_restrict hX2_int.integrableOn hS2_int.integrableOn hae_le).trans ?_
    rw [hpr, integral_prod _ (hpr ▸ hS2_int.integrableOn)]
    dsimp only
    rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply .univ, univ_inter]
    have hIoc_m : (timeMeasure t₁) (Ioc a t₁) = ENNReal.ofReal ((t₁ : ℝ) - a) := by
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (t₁ : ℝ) = Ioc a t₁ := by
        ext t; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
      rw [← hpre, ← Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioc,
        map_coe_timeMeasure t₁, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc a.coe_nonneg le_rfl), Real.volume_Ioc]
    rw [hIoc_m, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat₁))]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat₁))
    rw [← hx_norm]; exact hSup_bd
  have hQ_bd : ∫ p, F_Q p ∂((timeMeasure t₁).prod P) ≤ cQ * K_X * ((t₁ : ℝ) - a) * ‖x‖ ^ 2 := by
    have h1 := integral_prod_timeMeasure_eq_add_Ioc hat₁ (hFQ_int.mono_measure hm_t₁)
    have h0 : ∫ p, F_Q p ∂((timeMeasure a).prod P) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hω1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure a).prod P), ∀ t ∈ Icc 0 a, X₀ t p.2 = 0 :=
        Measure.quasiMeasurePreserving_snd.ae hX_zero_left
      filter_upwards [ae_prod_le_of_timeMeasure P a, hω1] with p hp hω
      simp [F_Q, hω p.1 ⟨bot_le, hp⟩]
    rw [h0, zero_add] at h1
    rw [h1]
    have hmQ : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t₁).prod P).restrict (Ioc a t₁ ×ˢ univ),
        ‖w.Q (p.1 : ℝ)‖ ≤ cQ :=
      ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
        (ae_timeMeasure_of_ae_Icc hQe)).filter_mono
          (ae_mono (hm_t₁.trans' Measure.restrict_le_self))
    have hX2_int : Integrable (fun p : ℝ≥0 × Ω ↦ cQ * ‖X₀ p.1 p.2‖ ^ 2) ((timeMeasure t₁).prod P) :=
      ((integrable_norm_sq_prod hX₀).mono_measure hm_t₁).const_mul cQ
    refine (integral_mono_ae (hFQ_int.mono_measure hm_t₁).integrableOn hX2_int.integrableOn
      (hmQ.mono fun p hQp ↦ ?_)).trans ?_
    · dsimp only [F_Q]
      exact (le_abs_self _).trans
        ((abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
          ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hQp (norm_nonneg _)))
          (norm_nonneg _)).trans_eq (by ring)))
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hX_Ioc_bd hcQ).trans_eq (by ring)
  have hS_bd {d : ℕ} {Smat : ℝ → Matrix (Fin n) (Fin d) ℝ} (hSm : MemDetLinfty T Smat)
      {cS : ℝ} (hcS : 0 ≤ cS)
      (hSe : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖Smat t‖ ≤ cS)
      {dir : EuclideanSpace ℝ (Fin d)} (hdir_le : ‖dir‖ ^ 2 ≤ ‖x‖ ^ 2) :
      let z₀ := spikeIoc W a b dir
      ∫ p, (2 * ⟪matVecMul (Smat (p.1 : ℝ)) (z₀ p.1 p.2), X₀ p.1 p.2⟫_ℝ)
          ∂((timeMeasure t₁).prod P) ≤
        2 * cS * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) * ‖x‖ ^ 2 := by
    intro z₀
    have hz₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) dir
    let G : ℝ≥0 × Ω → ℝ := fun p ↦ 2 * ⟪matVecMul (Smat (p.1 : ℝ)) (z₀ p.1 p.2), X₀ p.1 p.2⟫_ℝ
    have hG_int : Integrable G ((timeMeasure t₁).prod P) :=
      (((hz₀.matVecMul hSm).2.integrable_inner (𝕜 := ℝ) hX₀.2).const_mul 2).mono_measure hm_t₁
    have hsplit := integral_prod_timeMeasure_eq_add_Ioc hat₁ hG_int
    have h0 : ∫ p, G p ∂((timeMeasure a).prod P) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_prod_le_of_timeMeasure P a] with p hp
      simp [G, z₀, spikeIoc_def, show ¬ a < p.1 from not_lt.mpr hp]
    rw [h0, zero_add] at hsplit; rw [hsplit]
    have hdt : 0 ≤ (t₁ : ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat₁)
    by_cases hzero : K_X * ((t₁ : ℝ) - a) * ‖x‖ ^ 2 = 0
    · have hpt0 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t₁).prod P).restrict (Ioc a t₁ ×ˢ univ),
          ‖X₀ p.1 p.2‖ ^ 2 = 0 := by
        have hX2_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X₀ p.1 p.2‖ ^ 2) ((timeMeasure t₁).prod P) :=
          (integrable_norm_sq_prod hX₀).mono_measure hm_t₁
        have hle0 : ∫ p in Ioc a t₁ ×ˢ univ, ‖X₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) = 0 :=
          le_antisymm (hX_Ioc_bd.trans (by nlinarith))
            (setIntegral_nonneg (measurableSet_Ioc.prod MeasurableSet.univ) fun _ _ ↦ sq_nonneg _)
        exact (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          hX2_int.integrableOn).mp hle0
      have hG0 : ∫ p in Ioc a t₁ ×ˢ univ, G p ∂((timeMeasure t₁).prod P) = 0 := by
        refine integral_eq_zero_of_ae (hpt0.mono fun p hp ↦ ?_)
        have hXp : X₀ p.1 p.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
        simp [G, hXp]
      rw [hG0]; positivity
    · let r : ℝ := Real.sqrt (K_X * ((t₁ : ℝ) - a))
      have hr_pos : 0 < r := by
        have hpos : 0 < K_X * ((t₁ : ℝ) - a) := lt_of_le_of_ne (mul_nonneg hKX hdt)
          fun h ↦ hzero (by rw [← h, zero_mul])
        exact Real.sqrt_pos.mpr hpos
      have hmS : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t₁).prod P).restrict (Ioc a t₁ ×ˢ univ),
          ‖Smat (p.1 : ℝ)‖ ≤ cS :=
        ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
          (ae_timeMeasure_of_ae_Icc hSe)).filter_mono
            (ae_mono (hm_t₁.trans' Measure.restrict_le_self))
      have hz2_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖z₀ p.1 p.2‖ ^ 2) ((timeMeasure t₁).prod P) :=
        (integrable_norm_sq_prod hz₀).mono_measure hm_t₁
      have hX2_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X₀ p.1 p.2‖ ^ 2) ((timeMeasure t₁).prod P) :=
        (integrable_norm_sq_prod hX₀).mono_measure hm_t₁
      have hrhs_int : Integrable (fun p : ℝ≥0 × Ω ↦ cS * (r * ‖z₀ p.1 p.2‖ ^ 2 +
          r⁻¹ * ‖X₀ p.1 p.2‖ ^ 2)) ((timeMeasure t₁).prod P) :=
        ((hz2_int.const_mul r).add (hX2_int.const_mul r⁻¹)).const_mul cS
      have hmono : ∫ p in Ioc a t₁ ×ˢ univ, G p ∂((timeMeasure t₁).prod P) ≤
          cS * (r * ∫ p in Ioc a t₁ ×ˢ univ, ‖z₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) +
            r⁻¹ * ∫ p in Ioc a t₁ ×ˢ univ, ‖X₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P)) := by
        refine (integral_mono_ae hG_int.integrableOn hrhs_int.integrableOn
          (hmS.mono fun p hpS ↦ ?_)).trans_eq ?_
        · have hG_le : G p ≤ 2 * cS * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖) := by
            dsimp only [G]
            calc 2 * ⟪matVecMul (Smat (p.1 : ℝ)) (z₀ p.1 p.2), X₀ p.1 p.2⟫_ℝ
                ≤ 2 * (‖matVecMul (Smat (p.1 : ℝ)) (z₀ p.1 p.2)‖ * ‖X₀ p.1 p.2‖) :=
                  mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
                    (by norm_num)
              _ ≤ 2 * (cS * ‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hpS (norm_nonneg _)))
                    (norm_nonneg _)) (by norm_num)
              _ = 2 * cS * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖) := by ring
          have hsq : 0 ≤ (r * ‖z₀ p.1 p.2‖ - ‖X₀ p.1 p.2‖) ^ 2 := sq_nonneg _
          have hyng : 2 * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖) ≤
              r * ‖z₀ p.1 p.2‖ ^ 2 + r⁻¹ * ‖X₀ p.1 p.2‖ ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left
              (show 2 * r * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖) ≤
                r ^ 2 * ‖z₀ p.1 p.2‖ ^ 2 + ‖X₀ p.1 p.2‖ ^ 2 by nlinarith)
              (show 0 ≤ r⁻¹ by positivity)
            calc 2 * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖)
                = r⁻¹ * (2 * r * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖)) := by field_simp [hr_pos.ne']
              _ ≤ r⁻¹ * (r ^ 2 * ‖z₀ p.1 p.2‖ ^ 2 + ‖X₀ p.1 p.2‖ ^ 2) := h1
              _ = r * ‖z₀ p.1 p.2‖ ^ 2 + r⁻¹ * ‖X₀ p.1 p.2‖ ^ 2 := by
                field_simp [hr_pos.ne']
          exact hG_le.trans ((show 2 * cS * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖) =
            cS * (2 * (‖z₀ p.1 p.2‖ * ‖X₀ p.1 p.2‖)) by ring) ▸
            mul_le_mul_of_nonneg_left hyng hcS)
        · rw [integral_const_mul, integral_add (hz2_int.const_mul r).integrableOn
            (hX2_int.const_mul r⁻¹).integrableOn, integral_const_mul, integral_const_mul]
      have hz_le :
          ∫ p in Ioc a t₁ ×ˢ univ, ‖z₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) ≤ ‖x‖ ^ 2 := by
        have hset : ∫ p in Ioc a t₁ ×ˢ univ, ‖z₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) ≤
            expectedTimeEnergy P T z₀ := by
          rw [expectedTimeEnergy_apply]
          exact setIntegral_le_integral ((integrable_norm_sq_prod hz₀).mono_measure hm_t₁)
            (.of_forall fun _ ↦ sq_nonneg _) |>.trans (integral_mono_measure hm_t₁
              (.of_forall fun _ ↦ sq_nonneg _) (integrable_norm_sq_prod hz₀))
        rw [expectedTimeEnergy_spikeIoc hW hab hbT dir] at hset
        exact hset.trans hdir_le
      refine hmono.trans ?_
      have hr_id : r + r⁻¹ * (K_X * ((t₁ : ℝ) - a)) =
          2 * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) := by
        have hr2 : K_X * ((t₁ : ℝ) - a) = r ^ 2 := (Real.sq_sqrt (mul_nonneg hKX hdt)).symm
        rw [hr2, show r + r⁻¹ * r ^ 2 = 2 * r by field_simp [hr_pos.ne']; ring,
          show r = Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) from Real.sqrt_mul hKX _]; ring
      calc cS * (r * ∫ p in Ioc a t₁ ×ˢ univ, ‖z₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) +
              r⁻¹ * ∫ p in Ioc a t₁ ×ˢ univ, ‖X₀ p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P))
          ≤ cS * (r * ‖x‖ ^ 2 + r⁻¹ * (((t₁ : ℝ) - a) * (K_X * ‖x‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hz_le hr_pos.le)
              (mul_le_mul_of_nonneg_left hX_Ioc_bd (by positivity))) hcS
        _ = cS * (r + r⁻¹ * (K_X * ((t₁ : ℝ) - a))) * ‖x‖ ^ 2 := by ring
        _ = 2 * cS * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) * ‖x‖ ^ 2 := by rw [hr_id]; ring
  have hS1_bd : ∫ p, F_S1 p ∂((timeMeasure t₁).prod P) ≤
      2 * cS1 * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) * ‖x‖ ^ 2 :=
    hS_bd hw.memDetLinfty_S1 hcS1 hS1e (dir := fstOfStack x)
      (by linarith [sq_nonneg ‖sndOfStack x‖])
  have hS2_bd : ∫ p, F_S2 p ∂((timeMeasure t₁).prod P) ≤
      2 * cS2 * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) * ‖x‖ ^ 2 :=
    hS_bd hw.memDetLinfty_S2 hcS2 hS2e (dir := sndOfStack x)
      (by linarith [sq_nonneg ‖fstOfStack x‖])
  have hR_eq : ∫ p, F_R p ∂((timeMeasure t₁).prod P) =
      ((b : ℝ) - a)⁻¹ * ∫ s in Ioc (a : ℝ) (b : ℝ),
        ⟪matVecMul (symmBlockMat (w.R11 s) (w.R12 s) (w.R22 s)) x, x⟫_ℝ := by
    have hT_sub := integral_prod_timeMeasure_eq_add_Ioc hbt₁ (hFR_int.mono_measure hm_t₁)
    have ht₁_sub := integral_prod_timeMeasure_eq_add_Ioc hab.le
      (hFR_int.mono_measure (prod_timeMeasure_mono P hbT))
    have h0_left : ∫ p, F_R p ∂((timeMeasure a).prod P) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_prod_le_of_timeMeasure P a] with p hp
      simp [F_R, v₀, u₀, spikeIoc_def, show ¬ a < p.1 from not_lt.mpr hp]
    have h0_right : ∫ p in Ioc b t₁ ×ˢ univ, F_R p ∂((timeMeasure t₁).prod P) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      simp [F_R, v₀, u₀, spikeIoc_def, show ¬ p.1 ≤ b from not_le.mpr hp.1.1]
    have hpr_eq : ((timeMeasure b).prod P).restrict (Ioc a b ×ˢ univ) =
        ((timeMeasure T).prod P).restrict (Ioc a b ×ˢ univ) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
        ← timeMeasure_restrict_Iic_of_le hbT, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Iic_self]
    have h1 : ∫ p, F_R p ∂((timeMeasure t₁).prod P) =
        ∫ p, F_R p ∂((timeMeasure b).prod P) := by linarith
    have h2 : ∫ p, F_R p ∂((timeMeasure b).prod P) =
        ∫ p in Ioc a b ×ˢ univ, F_R p ∂((timeMeasure T).prod P) := by
      rw [ht₁_sub, h0_left, zero_add, hpr_eq]
    rw [h1, h2]
    exact spikeIoc_block_setIntegral hW hab hbT hw.memDetLinfty_R11 hw.memDetLinfty_R12
      hw.memDetLinfty_R22 x
  have hcomb : (cQ * K_X * ((t₁ : ℝ) - a) +
        2 * (cS1 + cS2) * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a)) * ‖x‖ ^ 2 =
      cQ * K_X * ((t₁ : ℝ) - a) * ‖x‖ ^ 2 +
        2 * cS1 * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) * ‖x‖ ^ 2 +
        2 * cS2 * Real.sqrt K_X * Real.sqrt ((t₁ : ℝ) - a) * ‖x‖ ^ 2 := by ring
  rw [hsum_eq, hR_eq, hcomb, add_comm (((b : ℝ) - a)⁻¹ * _)]
  exact add_le_add (add_le_add (add_le_add hQ_bd hS1_bd) hS2_bd) le_rfl

private lemma integral_matVecMul_sub_integral_eq_zero [IsProbabilityMeasure P] {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)} (hf : MemLp f 2 P) :
    ∫ ω, matVecMul M (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
  have hi := hf.integrable one_le_two
  have his : Integrable (fun ω ↦ f ω - ∫ ω', f ω' ∂P) P := hi.sub (integrable_const _)
  have h0 : ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  simpa only [matVecCLM_apply, h0, map_zero] using (matVecCLM M).integral_comp_comm his

/-- Closed-loop spike test inequality on `[0, t₁]` for a subinterval solution `P_mat` of
`\eqref{eq: Pi riccati1}` under uniform convexity of `forwardCostFunctional`. -/
theorem closedLoop_riccati1_cost_ge (hSW : IsStandardWienerFiltration ℱ W P)
    {T a b t₁ : ℝ≥0} (ha : 0 < a) (hab : a < b) (hbt₁ : b ≤ t₁) (ht₁T : t₁ ≤ T)
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    {lam ρ : ℝ} (hconv : ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
      ρ * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) ≤
        forwardCostFunctional hSW T c w lam 0 u v)
    (hρ : 0 ≤ ρ) {P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : IsForwardRiccati1SolOn (t₁ : ℝ) T c w lam P_mat)
    (x : EuclideanSpace ℝ (Fin (n + m))) :
    let v₀ := spikeIoc W a b (fstOfStack x)
    let u₀ := spikeIoc W a b (sndOfStack x)
    let X₀ := forwardStateX hSW T c 0 u₀ v₀
    2 * ρ * ‖x‖ ^ 2 ≤
      ∫ ω, ⟪matVecMul (P_mat (t₁ : ℝ)) (X₀ t₁ ω), X₀ t₁ ω⟫_ℝ ∂P +
        ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
          (X₀ p.1 p.2) (v₀ p.1 p.2) (u₀ p.1 p.2) ∂((timeMeasure t₁).prod P) := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  intro v₀ u₀ X₀
  have hbT : b ≤ T := hbt₁.trans ht₁T
  have hu₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (sndOfStack x)
  have hv₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) (fstOfStack x)
  have hX₀_sol := isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu₀ hv₀
  obtain ⟨hKv, hKu⟩ := memDetLinfty_riccati1Gain t₁.coe_nonneg (NNReal.coe_le_coe.mpr ht₁T)
    hc hw hP
  obtain ⟨u_cl, v_cl, X_cl, hu_cl, hv_cl, hXcl_sol, hcl_left, hcl_right⟩ :=
    exists_closedLoop_forwardStateSolOn hSW ht₁T hc (memAtTimeL2_zero ℱ P 0) hu₀ hv₀ hKu
      (memDetLinfty_zero T) hKv (memDetLinfty_zero T)
  have hEu_cl : ∀ t ≤ T, expectedProcess P u_cl t = 0 := fun t ht ↦ by
    by_cases htt₁ : t ≤ t₁
    · simp only [expectedProcess_apply]
      rw [integral_congr_ae (.of_forall fun ω ↦ (hcl_left t htt₁ ω).1), ← expectedProcess_apply]
      exact expectedProcess_spikeIoc hW ha _ t
    · have hgt : t₁ < t := not_le.mp htt₁
      simp only [expectedProcess_apply]
      rw [integral_congr_ae (.of_forall fun ω ↦ by
        rw [(hcl_right t hgt ω).1, Pi.zero_apply, zero_matVecMul, add_zero,
          expectedProcess_apply])]
      exact integral_matVecMul_sub_integral_eq_zero _ (hXcl_sol.1.memAtTimeL2 ht).2
  have hEv_cl : ∀ t ≤ T, expectedProcess P v_cl t = 0 := fun t ht ↦ by
    by_cases htt₁ : t ≤ t₁
    · simp only [expectedProcess_apply]
      rw [integral_congr_ae (.of_forall fun ω ↦ (hcl_left t htt₁ ω).2), ← expectedProcess_apply]
      exact expectedProcess_spikeIoc hW ha _ t
    · have hgt : t₁ < t := not_le.mp htt₁
      simp only [expectedProcess_apply]
      rw [integral_congr_ae (.of_forall fun ω ↦ by
        rw [(hcl_right t hgt ω).2, Pi.zero_apply, zero_matVecMul, add_zero,
          expectedProcess_apply])]
      exact integral_matVecMul_sub_integral_eq_zero _ (hXcl_sol.1.memAtTimeL2 ht).2
  have hEX_cl : ∀ t ≤ T, expectedProcess P X_cl t = 0 :=
    expectedProcess_eq_zero_of_zero_mean hSW.ae_continuous hc hu_cl hEu_cl hEv_cl hXcl_sol
  have hX_eq_left : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 t₁, X_cl t ω = X₀ t ω :=
    hXcl_sol.ae_eq_on_Icc_of_eq_left hSW.ae_continuous ht₁T hc hu_cl hv_cl hX₀_sol hcl_left
  have hXcl_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X_cl t ω = forwardStateX hSW T c 0 u_cl v_cl t ω :=
    hXcl_sol.ae_eq_on_Icc hSW.ae_continuous hc
      (isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu_cl hv_cl)
  have hsplit := forwardCostOfTriple_eq_fluct_add_mean hw lam
    (hXcl_sol.1.memAtTimeL2 bot_le) (hXcl_sol.1.memAtTimeL2 le_rfl)
    hXcl_sol.1.memProgressiveL2 hv_cl hu_cl
  rw [forwardCostOfTriple_congr_on_Icc hXcl_eq .rfl .rfl, ← forwardCostFunctional_def] at hsplit
  have hm_eq0 : lam * ‖expectedProcess P X_cl T‖ ^ 2 +
      ∫ t, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ)) (w.S2Tilde (t : ℝ))
        (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
        (expectedProcess P X_cl t) (expectedProcess P v_cl t) (expectedProcess P u_cl t)
        ∂(timeMeasure T) = 0 := by
    have h0' : ∫ t, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ)) (w.S2Tilde (t : ℝ))
        (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
        (expectedProcess P X_cl t) (expectedProcess P v_cl t) (expectedProcess P u_cl t)
        ∂(timeMeasure T) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_timeMeasure_mem_Ioc T] with t ht
      rw [hEX_cl t ht.2, hEv_cl t ht.2, hEu_cl t ht.2, runningQuadForm_def]; simp
    rw [hEX_cl T le_rfl, h0']; simp
  rw [hm_eq0, add_zero] at hsplit
  have hsq := fluct_square_completion_Ioc hSW.ae_continuous ht₁T hc hw hP hu_cl hv_cl hXcl_sol
  dsimp only at hsq
  have hRHS1 : ∫ p in Ioc t₁ T ×ˢ univ,
      ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))
          (stackVec (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
              (u_cl p.1 p.2 - expectedProcess P u_cl p.1) +
            matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))⁻¹ *
              forwardRiccatiColL1 c w (p.1 : ℝ) (P_mat (p.1 : ℝ)))
              (X_cl p.1 p.2 - expectedProcess P X_cl p.1)),
        stackVec (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
            (u_cl p.1 p.2 - expectedProcess P u_cl p.1) +
          matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (P_mat (p.1 : ℝ)))⁻¹ *
            forwardRiccatiColL1 c w (p.1 : ℝ) (P_mat (p.1 : ℝ)))
            (X_cl p.1 p.2 - expectedProcess P X_cl p.1)⟫_ℝ ∂((timeMeasure T).prod P) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    have hgtNN : t₁ < p.1 := hp.1.1
    have hgtR : (t₁ : ℝ) < (p.1 : ℝ) := NNReal.coe_lt_coe.mpr hgtNN
    have hpT : p.1 ≤ T := hp.1.2
    rw [(hcl_right p.1 hgtNN p.2).1, (hcl_right p.1 hgtNN p.2).2]
    simp only [hEv_cl p.1 hpT, hEu_cl p.1 hpT, hEX_cl p.1 hpT, sub_zero, Pi.zero_apply,
      zero_matVecMul, add_zero]
    rw [stackVec_riccati1Gain_add_eq_zero hgtR c w P_mat (X_cl p.1 p.2), matVecMul_zero,
      inner_zero_left]
  have hRHS2 : ∫ t in Ioc t₁ T,
      ⟪matVecMul (P_mat (t : ℝ)) (expectedProcess P v_cl t), expectedProcess P v_cl t⟫_ℝ
        ∂(timeMeasure T) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [hEv_cl t ht.2]; simp
  rw [hRHS1, hRHS2, add_zero] at hsq
  have hfl_int : Integrable (fun p : ℝ≥0 × Ω ↦
      runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (X_cl p.1 p.2 - expectedProcess P X_cl p.1)
        (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
        (u_cl p.1 p.2 - expectedProcess P u_cl p.1)) ((timeMeasure T).prod P) := by
    have hXf := hXcl_sol.1.memProgressiveL2.sub hXcl_sol.1.memProgressiveL2.expectedProcess
    have hvf := hv_cl.sub hv_cl.expectedProcess
    have huf := hu_cl.sub hu_cl.expectedProcess
    have iQ := (hXf.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hXf.2
    have iS1 := ((hvf.matVecMul hw.memDetLinfty_S1).2.integrable_inner (𝕜 := ℝ) hXf.2).const_mul 2
    have iS2 := ((huf.matVecMul hw.memDetLinfty_S2).2.integrable_inner (𝕜 := ℝ) hXf.2).const_mul 2
    have iR11 := (hvf.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hvf.2
    have iR12 := ((huf.matVecMul hw.memDetLinfty_R12).2.integrable_inner (𝕜 := ℝ) hvf.2).const_mul 2
    have iR22 := (huf.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) huf.2
    exact ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
  have hsplit_fl := integral_prod_timeMeasure_eq_add_Ioc ht₁T hfl_int
  have hleft_fl : ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (X_cl p.1 p.2 - expectedProcess P X_cl p.1)
        (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
        (u_cl p.1 p.2 - expectedProcess P u_cl p.1) ∂((timeMeasure t₁).prod P) =
      ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (X₀ p.1 p.2) (v₀ p.1 p.2) (u₀ p.1 p.2) ∂((timeMeasure t₁).prod P) := by
    refine integral_congr_ae ?_
    have hX1 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t₁).prod P), ∀ t ∈ Icc 0 t₁, X_cl t p.2 = X₀ t p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hX_eq_left
    filter_upwards [ae_prod_le_of_timeMeasure P t₁, hX1] with p hp hω
    have hpT : p.1 ≤ T := hp.trans ht₁T
    rw [hEX_cl p.1 hpT, hEv_cl p.1 hpT, hEu_cl p.1 hpT, sub_zero, sub_zero, sub_zero,
      hω p.1 ⟨bot_le, hp⟩, (hcl_left p.1 hp p.2).1, (hcl_left p.1 hp p.2).2]
  have hP_fl : ∫ ω, ⟪matVecMul (P_mat (t₁ : ℝ)) (X_cl t₁ ω - expectedProcess P X_cl t₁),
        X_cl t₁ ω - expectedProcess P X_cl t₁⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul (P_mat (t₁ : ℝ)) (X₀ t₁ ω), X₀ t₁ ω⟫_ℝ ∂P := by
    refine integral_congr_ae (hX_eq_left.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hEX_cl t₁ ht₁T, sub_zero, hω t₁ ⟨bot_le, le_rfl⟩]
  have hJ_eq : 2 * forwardCostFunctional hSW T c w lam 0 u_cl v_cl =
      ∫ ω, ⟪matVecMul (P_mat (t₁ : ℝ)) (X₀ t₁ ω), X₀ t₁ ω⟫_ℝ ∂P +
        ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
          (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
          (X₀ p.1 p.2) (v₀ p.1 p.2) (u₀ p.1 p.2) ∂((timeMeasure t₁).prod P) := by
    linarith
  have hen_ge {d : ℕ} {dir : EuclideanSpace ℝ (Fin d)}
      {z_cl : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hz_cl : MemProgressiveL2 ℱ P T z_cl)
      (hz_left : ∀ t ≤ t₁, ∀ ω, z_cl t ω = spikeIoc W a b dir t ω) :
      ‖dir‖ ^ 2 ≤ expectedTimeEnergy P T z_cl := by
    have hz₀ := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) dir
    have hsp_cl := integral_prod_timeMeasure_eq_add_Ioc ht₁T (integrable_norm_sq_prod hz_cl)
    have hsp_0 := integral_prod_timeMeasure_eq_add_Ioc ht₁T (integrable_norm_sq_prod hz₀)
    have hl_eq : ∫ p, ‖z_cl p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) =
        ∫ p, ‖spikeIoc W a b dir p.1 p.2‖ ^ 2 ∂((timeMeasure t₁).prod P) :=
      integral_congr_ae ((ae_prod_le_of_timeMeasure P t₁).mono fun p hp ↦ by
        dsimp only; rw [hz_left p.1 hp p.2])
    have hr0 : ∫ p in Ioc t₁ T ×ˢ univ, ‖spikeIoc W a b dir p.1 p.2‖ ^ 2
        ∂((timeMeasure T).prod P) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      simp [spikeIoc_def, show ¬ p.1 ≤ b from not_le.mpr (hbt₁.trans_lt hp.1.1)]
    have hr_nn : 0 ≤ ∫ p in Ioc t₁ T ×ˢ univ, ‖z_cl p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) :=
      setIntegral_nonneg (measurableSet_Ioc.prod MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
    rw [expectedTimeEnergy_apply, hsp_cl, hl_eq]
    have he := expectedTimeEnergy_spikeIoc hW hab hbT dir
    rw [expectedTimeEnergy_apply, hsp_0, hr0, add_zero] at he
    linarith
  have hu_ge := hen_ge hu_cl fun t ht ω ↦ (hcl_left t ht ω).1
  have hv_ge := hen_ge hv_cl fun t ht ω ↦ (hcl_left t ht ω).2
  have hx_norm : ‖x‖ ^ 2 = ‖fstOfStack x‖ ^ 2 + ‖sndOfStack x‖ ^ 2 := by
    have h := norm_sq_stackVec (fstOfStack x) (sndOfStack x)
    rwa [stackVec_fst_snd] at h
  have hco := mul_le_mul_of_nonneg_left (hconv u_cl v_cl hu_cl hv_cl) (by norm_num : (0 : ℝ) ≤ 2)
  have h2ρ : 2 * ρ * ‖x‖ ^ 2 ≤
      2 * (ρ * (expectedTimeEnergy P T u_cl + expectedTimeEnergy P T v_cl)) := by
    rw [hx_norm, show 2 * (ρ * (expectedTimeEnergy P T u_cl + expectedTimeEnergy P T v_cl)) =
      2 * ρ * (expectedTimeEnergy P T v_cl + expectedTimeEnergy P T u_cl) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hv_ge hu_ge) (by positivity)
  linarith

/-- Restricts a subinterval fluctuation Riccati solution from `[t₁, T]` to `[t₂, T]` (`t₁ ≤ t₂`). -/
theorem IsForwardRiccati1SolOn.mono_left {t₁ t₂ : ℝ} {T : ℝ≥0} (ht₁2 : t₁ ≤ t₂)
    (ht₂T : t₂ ≤ T) {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {P_mat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsForwardRiccati1SolOn t₁ T c w lam P_mat) :
    IsForwardRiccati1SolOn t₂ T c w lam P_mat := by
  have hsub : Icc t₂ (T : ℝ) ⊆ Icc t₁ T := Icc_subset_Icc_left ht₁2
  obtain ⟨hS, α, hα, hq⟩ := hP.2.2.2.1
  refine ⟨hP.1.mono (by rw [uIcc_of_le ht₂T, uIcc_of_le (ht₁2.trans ht₂T)]; exact hsub),
    fun t ht ↦ hP.2.1 t (hsub ht), hP.2.2.1,
    ⟨ae_restrict_of_ae_restrict_of_subset hsub hS, α, hα,
      ae_restrict_of_ae_restrict_of_subset hsub hq⟩,
    ae_restrict_of_ae_restrict_of_subset hsub hP.2.2.2.2⟩

/-- Splits the quadratic form of `forwardRiccatiBlockR1 w s Q` into the control-weight block plus
`⟪Q * fstOfStack x, fstOfStack x⟫`. -/
theorem inner_forwardRiccatiBlockR1_split {w : MeanFieldWeights n m} {s : ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (x : EuclideanSpace ℝ (Fin (n + m))) :
    ⟪matVecMul (forwardRiccatiBlockR1 w s Q) x, x⟫_ℝ =
      ⟪matVecMul (symmBlockMat (w.R11 s) (w.R12 s) (w.R22 s)) x, x⟫_ℝ +
        ⟪matVecMul Q (fstOfStack x), fstOfStack x⟫_ℝ := by
  rw [forwardRiccatiBlockR1_eq]
  conv_lhs => rw [← stackVec_fst_snd x]
  conv_rhs => lhs; rw [← stackVec_fst_snd x]
  rw [inner_symmBlockMat_stackVec, inner_symmBlockMat_stackVec, add_matVecMul, inner_add_left]
  ring

end ForwardRiccatiBounds1

end Papers.arxiv_2412_20650

end

