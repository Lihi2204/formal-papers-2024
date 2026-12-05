module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16881.HarmonicInterpolant

/-!
# Existence and Green Representation for the Dirichlet Problem on $K_b$

This module completes Proposition 2.11 of Axinn, Osborne, Okoudjou, Rigatti, and Shi
(`arXiv:2411.16881`) by proving existence of solutions to the inhomogeneous Dirichlet problem
$\Delta u = f$ with $u(q_1) = u(q_2) = 0$ on $K_b$:

- **Level-$m$ Green truncations** (`greenLevelTerm`, `greenPartialSum`):
  $u_m(p) = -\int_{K_b} G_{\mathrm{level}}(m; p, q) f(q)\,d\mu(q)$ and $U_M = \sum_{m=0}^{M-1} u_m$.
- **Exact energy telescoping identity** (`energyForm_greenLevelTerm`, `energyForm_greenPartialSum`):
  $\mathcal{E}(u_m, g) = -\int_{K_b} f (g_{m+1} - g_m)\,d\mu$ and
  $\mathcal{E}(U_M, g) = -\int_{K_b} f g_M\,d\mu$ for every $g \in \mathrm{dom}\,\mathcal{E}$
  vanishing at $q_1, q_2$.
- **Dirichlet solver** (`dirichlet_solver`, Proposition 2.11):
  `HasWeakLaplacian b (greenOperator b f) f ∧ greenOperator b f (q1Fractal b) = 0 ∧
  greenOperator b f (q2Fractal b) = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-! ### Level-$m$ Green Truncations and Pointwise Series Expansion -/

/-- Level-$m$ Green integral term
$u_m(p) = -\int_{K_b} G_{\mathrm{level}}(m; p, q) f(q)\,d\mu(q)$. -/
def greenLevelTerm (b m : ℕ) (f : BubbleDiamondFractal b → ℝ)
    (p : BubbleDiamondFractal b) : ℝ :=
  -∫ q, greenLevelKernel b m p q * f q ∂(selfSimilarMeasure b)

/-- Partial sum $U_M(p) = \sum_{m=0}^{M-1} u_m(p)$ of the Green operator series. -/
def greenPartialSum (b M : ℕ) (f : BubbleDiamondFractal b → ℝ)
    (p : BubbleDiamondFractal b) : ℝ :=
  ∑ m ∈ Finset.range M, greenLevelTerm b m f p

private theorem exists_sup_norm_bound {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 < M ∧ ∀ q : BubbleDiamondFractal b, |f q| ≤ M := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 1, by positivity, fun q ↦ ?_⟩
  have hq : |f q| ≤ C := by simpa [Real.norm_eq_abs] using hC q (Set.mem_univ q)
  exact hq.trans (le_max_left C 1)

theorem hasSum_greenLevelTerm {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (p : BubbleDiamondFractal b) :
    HasSum (fun m : ℕ ↦ greenLevelTerm b m f p) (greenOperator b f p) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  obtain ⟨Mf, hMfpos, hMf⟩ := exists_sup_norm_bound hb hf
  have hint_lim : ∫ q, (∑' m : ℕ, greenLevelKernel b m p q * f q) ∂(selfSimilarMeasure b) =
      ∑' m : ℕ, ∫ q, greenLevelKernel b m p q * f q ∂(selfSimilarMeasure b) := by
    refine integral_tsum ?_ ?_
    · intro m
      have hcm : Continuous (fun q ↦ greenLevelKernel b m p q * f q) :=
        ((continuous_greenLevelKernel b m).comp (continuous_const.prodMk continuous_id)).mul hf
      exact hcm.aestronglyMeasurable
    · have hdom : ∀ m : ℕ, (∫⁻ q, ‖greenLevelKernel b m p q * f q‖ₑ ∂(selfSimilarMeasure b)) ≤
          ENNReal.ofReal ((3 * (renormConst b) ^ (m + 2)) * Mf) := by
        intro m
        have hle : ∀ q, ‖greenLevelKernel b m p q * f q‖ₑ ≤
            ENNReal.ofReal ((3 * (renormConst b) ^ (m + 2)) * Mf) := by
          intro q
          rw [Real.eNorm_eq_ofReal_abs, abs_mul,
            abs_of_nonneg (greenLevelKernel_nonneg hb m p q)]
          refine ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul (greenLevelKernel_le hb m p q) (hMf q) (abs_nonneg _)
            (by have := (renormConst_pos hb).le; positivity)
        calc
          ∫⁻ q, ‖greenLevelKernel b m p q * f q‖ₑ ∂(selfSimilarMeasure b) ≤
              ∫⁻ _, ENNReal.ofReal ((3 * (renormConst b) ^ (m + 2)) * Mf)
                ∂(selfSimilarMeasure b) := lintegral_mono hle
          _ = ENNReal.ofReal ((3 * (renormConst b) ^ (m + 2)) * Mf) := by
              rw [lintegral_const, measure_univ, mul_one]
      have hsum_bound : Summable (fun m : ℕ ↦ (3 * (renormConst b) ^ (m + 2)) * Mf) :=
        (summable_greenLevelKernel_bound hb).mul_right Mf
      have hnonneg : ∀ m : ℕ, 0 ≤ (3 * (renormConst b) ^ (m + 2)) * Mf := fun m ↦ by
        have := (renormConst_pos hb).le
        positivity
      have hsum_eq : (∑' m : ℕ, ENNReal.ofReal ((3 * (renormConst b) ^ (m + 2)) * Mf)) =
          ENNReal.ofReal (∑' m : ℕ, (3 * (renormConst b) ^ (m + 2)) * Mf) :=
        (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_bound).symm
      have htsum_le :
          (∑' m : ℕ, ∫⁻ q, ‖greenLevelKernel b m p q * f q‖ₑ ∂(selfSimilarMeasure b)) ≤
            ∑' m : ℕ, ENNReal.ofReal ((3 * (renormConst b) ^ (m + 2)) * Mf) := by
        rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
        exact iSup_mono fun s ↦ Finset.sum_le_sum fun m _ ↦ hdom m
      exact ne_top_of_le_ne_top (hsum_eq ▸ ENNReal.ofReal_ne_top) htsum_le
  have hsummable :
      Summable (fun m : ℕ ↦ ∫ q, greenLevelKernel b m p q * f q ∂(selfSimilarMeasure b)) := by
    refine Summable.of_norm_bounded ((summable_greenLevelKernel_bound hb).mul_right Mf) fun m ↦ ?_
    rw [Real.norm_eq_abs]
    have hcm : Integrable (fun q ↦ greenLevelKernel b m p q * f q) (selfSimilarMeasure b) :=
      (((continuous_greenLevelKernel b m).comp (continuous_const.prodMk continuous_id)).mul
        hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      |∫ q, greenLevelKernel b m p q * f q ∂(selfSimilarMeasure b)| ≤
          ∫ q, |greenLevelKernel b m p q * f q| ∂(selfSimilarMeasure b) :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _, (3 * (renormConst b) ^ (m + 2)) * Mf ∂(selfSimilarMeasure b) := by
        refine integral_mono hcm.abs (integrable_const _) fun q ↦ ?_
        rw [abs_mul, abs_of_nonneg (greenLevelKernel_nonneg hb m p q)]
        exact mul_le_mul (greenLevelKernel_le hb m p q) (hMf q) (abs_nonneg _)
          (by have := (renormConst_pos hb).le; positivity)
      _ = (3 * (renormConst b) ^ (m + 2)) * Mf := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hfun_eq : (fun q ↦ greenFunction b p q * f q) =
      fun q ↦ ∑' m : ℕ, greenLevelKernel b m p q * f q := by
    ext q
    rw [greenFunction_def]
    exact ((summable_greenLevelKernel hb p q).tsum_mul_right (f q)).symm
  have hneg := hsummable.hasSum.neg
  rw [greenOperator_def, hfun_eq, hint_lim]
  exact hneg

theorem tendsto_greenPartialSum {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (p : BubbleDiamondFractal b) :
    Tendsto (fun M : ℕ ↦ greenPartialSum b M f p) atTop (𝓝 (greenOperator b f p)) :=
  (hasSum_greenLevelTerm hb hf p).tendsto_sum_nat

theorem greenLevelTerm_abs_le {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) {Mf : ℝ}
    (hMf : ∀ q, |f q| ≤ Mf) (m : ℕ) (p : BubbleDiamondFractal b) :
    |greenLevelTerm b m f p| ≤ (3 * (renormConst b) ^ (m + 2)) * Mf := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  unfold greenLevelTerm
  rw [abs_neg]
  have hcm : Integrable (fun q ↦ greenLevelKernel b m p q * f q) (selfSimilarMeasure b) :=
    (((continuous_greenLevelKernel b m).comp (continuous_const.prodMk continuous_id)).mul
      hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    |∫ q, greenLevelKernel b m p q * f q ∂(selfSimilarMeasure b)| ≤
        ∫ q, |greenLevelKernel b m p q * f q| ∂(selfSimilarMeasure b) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _, (3 * (renormConst b) ^ (m + 2)) * Mf ∂(selfSimilarMeasure b) := by
      refine integral_mono hcm.abs (integrable_const _) fun q ↦ ?_
      rw [abs_mul, abs_of_nonneg (greenLevelKernel_nonneg hb m p q)]
      exact mul_le_mul (greenLevelKernel_le hb m p q) (hMf q) (abs_nonneg _)
        (by have := (renormConst_pos hb).le; positivity)
    _ = (3 * (renormConst b) ^ (m + 2)) * Mf := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-! ### Finite Tent Expansion and Energy Telescoping for `greenLevelTerm` -/

private theorem integrable_finset_sum_real {b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BubbleDiamondFractal b → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (selfSimilarMeasure b)) :
    Integrable (fun q ↦ ∑ i ∈ s, f i q) (selfSimilarMeasure b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BubbleDiamondFractal b → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (selfSimilarMeasure b)) :
    ∫ q, (∑ i ∈ s, f i q) ∂(selfSimilarMeasure b) =
      ∑ i ∈ s, ∫ q, f i q ∂(selfSimilarMeasure b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem greenLevelTerm_eq_sum_tent {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (m : ℕ)
    (p : BubbleDiamondFractal b) :
    greenLevelTerm b m f p =
      -(renormConst b) ^ (m + 2) *
        ∑ w : Fin m → Fin (b + 2),
          let x1 := cellWordVertex b m w (innerLeftVertex b 0)
          let x2 := cellWordVertex b m w (innerRightVertex b 0)
          let I1 := ∫ q, tentFunction b (m + 1) x1 q * f q ∂(selfSimilarMeasure b)
          let I2 := ∫ q, tentFunction b (m + 1) x2 q * f q ∂(selfSimilarMeasure b)
          ((((b : ℝ) + 1) / (b : ℝ)) * I1 + I2) * tentFunction b (m + 1) x1 p +
            (I1 + (((b : ℝ) + 1) / (b : ℝ)) * I2) * tentFunction b (m + 1) x2 p := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  unfold greenLevelTerm
  simp only [greenLevelKernel_def]
  have hint_w : ∀ w : Fin m → Fin (b + 2),
      Integrable (fun q ↦
        (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
         let x2 := cellWordVertex b m w (innerRightVertex b 0)
         (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
           tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
           tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
           (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x2 q) *
        f q) (selfSimilarMeasure b) := by
    intro w
    have hcont : Continuous (fun q ↦
        (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
         let x2 := cellWordVertex b m w (innerRightVertex b 0)
         (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
           tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
           tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
           (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x2 q) *
        f q) := by
      dsimp only
      have hc1 := tentFunction_continuous b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0))
      have hc2 := tentFunction_continuous b (m + 1) (cellWordVertex b m w (innerRightVertex b 0))
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmul : (fun q ↦
      ((renormConst b) ^ (m + 2) *
        ∑ w : Fin m → Fin (b + 2),
          let x1 := cellWordVertex b m w (innerLeftVertex b 0)
          let x2 := cellWordVertex b m w (innerRightVertex b 0)
          (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
            tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
            tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
            (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x2 q) *
      f q) = fun q ↦
      (renormConst b) ^ (m + 2) *
        ∑ w : Fin m → Fin (b + 2),
          (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
           let x2 := cellWordVertex b m w (innerRightVertex b 0)
           (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
             tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
             tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
             (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p *
               tentFunction b (m + 1) x2 q) *
          f q := by
    ext q
    rw [mul_assoc, Finset.sum_mul]
  rw [hmul, integral_const_mul, integral_finset_sum_real _ _ fun w _ ↦ hint_w w]
  have hterm : ∀ w : Fin m → Fin (b + 2),
      ∫ q, (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
            let x2 := cellWordVertex b m w (innerRightVertex b 0)
            (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
              tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
              tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
              (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p *
                tentFunction b (m + 1) x2 q) *
            f q ∂(selfSimilarMeasure b) =
        let x1 := cellWordVertex b m w (innerLeftVertex b 0)
        let x2 := cellWordVertex b m w (innerRightVertex b 0)
        let I1 := ∫ q, tentFunction b (m + 1) x1 q * f q ∂(selfSimilarMeasure b)
        let I2 := ∫ q, tentFunction b (m + 1) x2 q * f q ∂(selfSimilarMeasure b)
        ((((b : ℝ) + 1) / (b : ℝ)) * I1 + I2) * tentFunction b (m + 1) x1 p +
          (I1 + (((b : ℝ) + 1) / (b : ℝ)) * I2) * tentFunction b (m + 1) x2 p := by
    intro w
    dsimp only
    set x1 := cellWordVertex b m w (innerLeftVertex b 0)
    set x2 := cellWordVertex b m w (innerRightVertex b 0)
    have h1f : Integrable (fun q ↦ tentFunction b (m + 1) x1 q * f q) (selfSimilarMeasure b) :=
      ((tentFunction_continuous b (m + 1) x1).mul hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2f : Integrable (fun q ↦ tentFunction b (m + 1) x2 q * f q) (selfSimilarMeasure b) :=
      ((tentFunction_continuous b (m + 1) x2).mul hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : (fun q ↦
        ((((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
          tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
          tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
          (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x2 q) *
        f q) = fun q ↦
        ((((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p +
          tentFunction b (m + 1) x2 p) * (tentFunction b (m + 1) x1 q * f q) +
        (tentFunction b (m + 1) x1 p +
          (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p) *
            (tentFunction b (m + 1) x2 q * f q) := by
      ext q; ring
    rw [hsplit, integral_add (h1f.const_mul _) (h2f.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  simp_rw [hterm]
  ring

theorem greenLevelTerm_inEnergyDom {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (m : ℕ) :
    InEnergyDom b (greenLevelTerm b m f) := by
  have heq : greenLevelTerm b m f =
      -(renormConst b) ^ (m + 2) •
        ∑ w : Fin m → Fin (b + 2),
          let x1 := cellWordVertex b m w (innerLeftVertex b 0)
          let x2 := cellWordVertex b m w (innerRightVertex b 0)
          let I1 := ∫ q, tentFunction b (m + 1) x1 q * f q ∂(selfSimilarMeasure b)
          let I2 := ∫ q, tentFunction b (m + 1) x2 q * f q ∂(selfSimilarMeasure b)
          ((((b : ℝ) + 1) / (b : ℝ)) * I1 + I2) • tentFunction b (m + 1) x1 +
            (I1 + (((b : ℝ) + 1) / (b : ℝ)) * I2) • tentFunction b (m + 1) x2 := by
    ext p
    rw [greenLevelTerm_eq_sum_tent hb hf m p]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  refine inEnergyDom_smul _ ?_
  classical
  induction (Finset.univ : Finset (Fin m → Fin (b + 2))) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (hasWeakLaplacian_zero hb 0).1
  | insert w s hw ih =>
      simp only [Finset.sum_insert hw]
      refine inEnergyDom_add hb ?_ ih
      refine inEnergyDom_add hb
        (inEnergyDom_smul _ (tentFunction_inEnergyDom hb (m + 1) _))
        (inEnergyDom_smul _ (tentFunction_inEnergyDom hb (m + 1) _))

private theorem hasFiniteEnergy_sum {ι : Type*} {b : ℕ} (hb : 1 ≤ b) (s : Finset ι)
    (u : ι → BDVertexStar b → ℝ) (hu : ∀ i ∈ s, HasFiniteEnergy b (u i)) :
    HasFiniteEnergy b (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (hasWeakLaplacian_zero hb 0).1.2
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact hasFiniteEnergy_add hb (hu a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private theorem energyForm_sum_left {ι : Type*} {b : ℕ} (hb : 1 ≤ b) (s : Finset ι)
    (u : ι → BDVertexStar b → ℝ) (hu : ∀ i ∈ s, HasFiniteEnergy b (u i))
    {v : BDVertexStar b → ℝ} (hv : HasFiniteEnergy b v) :
    energyForm b (∑ i ∈ s, u i) v = ∑ i ∈ s, energyForm b (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [energyForm_symm]
      have h0 : (0 : BDVertexStar b → ℝ) = (0 : ℝ) • v := by ext q; simp
      rw [h0, energyForm_smul_right hb 0 hv hv, zero_mul]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hsum_fin := hasFiniteEnergy_sum hb s u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      rw [energyForm_symm,
        energyForm_add_right hb hv (hu a (Finset.mem_insert_self a s)) hsum_fin,
        energyForm_symm b v (u a), energyForm_symm b v _,
        ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

/-- Exact energy pairing of `greenLevelTerm b m f` against any
$g \in \mathrm{dom}\,\mathcal{E}$:
$\mathcal{E}(u_m, g) = -\int_{K_b} f (g_{m+1} - g_m)\,d\mu$. -/
theorem energyForm_greenLevelTerm {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (m : ℕ)
    {g : BubbleDiamondFractal b → ℝ} (hg : InEnergyDom b g) :
    energyForm b (restrictStar (greenLevelTerm b m f)) (restrictStar g) =
      -∫ q, f q * (harmonicInterpolant b (m + 1) g q - harmonicInterpolant b m g q)
        ∂(selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  let u_w : (Fin m → Fin (b + 2)) → BDVertexStar b → ℝ := fun w ↦
    let x1 := cellWordVertex b m w (innerLeftVertex b 0)
    let x2 := cellWordVertex b m w (innerRightVertex b 0)
    let I1 := ∫ q, tentFunction b (m + 1) x1 q * f q ∂(selfSimilarMeasure b)
    let I2 := ∫ q, tentFunction b (m + 1) x2 q * f q ∂(selfSimilarMeasure b)
    ((((b : ℝ) + 1) / (b : ℝ)) * I1 + I2) • restrictStar (tentFunction b (m + 1) x1) +
      (I1 + (((b : ℝ) + 1) / (b : ℝ)) * I2) • restrictStar (tentFunction b (m + 1) x2)
  have hu_w : ∀ w ∈ (Finset.univ : Finset (Fin m → Fin (b + 2))), HasFiniteEnergy b (u_w w) := by
    intro w _
    exact hasFiniteEnergy_add hb
      (hasFiniteEnergy_smul _ (tentFunction_inEnergyDom hb (m + 1) _).2)
      (hasFiniteEnergy_smul _ (tentFunction_inEnergyDom hb (m + 1) _).2)
  have hstar_eq : restrictStar (greenLevelTerm b m f) =
      (-(renormConst b) ^ (m + 2)) • ∑ w : Fin m → Fin (b + 2), u_w w := by
    ext p
    rw [restrictStar_def]
    dsimp only
    rw [greenLevelTerm_eq_sum_tent hb hf m _]
    simp [u_w, restrictStar_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hstar_eq, energyForm_symm,
    energyForm_smul_right hb _ hg.2 (hasFiniteEnergy_sum hb _ u_w hu_w),
    energyForm_symm, energyForm_sum_left hb _ u_w hu_w hg.2]
  have hr_pos : (0 : ℝ) < renormConst b := renormConst_pos hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2b1_pos : (0 : ℝ) < 2 * (b : ℝ) + 1 := by positivity
  have hterm_w : ∀ w : Fin m → Fin (b + 2),
      (-(renormConst b) ^ (m + 2)) * energyForm b (u_w w) (restrictStar g) =
        -(let x1 := cellWordVertex b m w (innerLeftVertex b 0)
          let x2 := cellWordVertex b m w (innerRightVertex b 0)
          let I1 := ∫ q, tentFunction b (m + 1) x1 q * f q ∂(selfSimilarMeasure b)
          let I2 := ∫ q, tentFunction b (m + 1) x2 q * f q ∂(selfSimilarMeasure b)
          I1 * (g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b) -
            harmonicInterpolant b m g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b)) +
          I2 * (g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b) -
            harmonicInterpolant b m g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b))) := by
    intro w
    dsimp only [u_w]
    have ht1_fin := (tentFunction_inEnergyDom hb (m + 1)
      (cellWordVertex b m w (innerLeftVertex b 0))).2
    have ht2_fin := (tentFunction_inEnergyDom hb (m + 1)
      (cellWordVertex b m w (innerRightVertex b 0))).2
    rw [energyForm_symm,
      energyForm_add_right hb hg.2 (hasFiniteEnergy_smul _ ht1_fin)
        (hasFiniteEnergy_smul _ ht2_fin),
      energyForm_smul_right hb _ hg.2 ht1_fin,
      energyForm_smul_right hb _ hg.2 ht2_fin,
      energyForm_symm b (restrictStar g) _, energyForm_symm b (restrictStar g) _,
      restrictStar_tentFunction hb, restrictStar_tentFunction hb]
    obtain ⟨hE1, hE2⟩ := energyForm_tentFunction_inner hb m w hg.2
    obtain ⟨hI1, hI2⟩ := harmonicInterpolant_cellWordVertex hb m w g
    rw [hE1, hE2, hI1, hI2]
    rw [restrictStar_def]
    have hpow : (renormConst b) ^ (m + 2) * (renormConst b) ^ (-((m + 1 : ℕ) : ℤ)) =
        renormConst b := by
      rw [← zpow_natCast, ← zpow_add₀ hr_pos.ne']
      have hexp : ((m + 2 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) = 1 := by omega
      rw [hexp, zpow_one]
    have hr_val : renormConst b = (b : ℝ) / (2 * (b : ℝ) + 1) := renormConst_def b
    set I1 := ∫ q, tentFunction b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) q * f q
      ∂(selfSimilarMeasure b)
    set I2 := ∫ q, tentFunction b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) q * f q
      ∂(selfSimilarMeasure b)
    set gx1 := g (toVertexStar b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) :
      BubbleDiamondFractal b)
    set gx2 := g (toVertexStar b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) :
      BubbleDiamondFractal b)
    set gy1 := g (toVertexStar b (m + 1) (cellWordVertex b m w (q1Vertex b 1)) :
      BubbleDiamondFractal b)
    set gy2 := g (toVertexStar b (m + 1) (cellWordVertex b m w (q2Vertex b 1)) :
      BubbleDiamondFractal b)
    calc
      (-(renormConst b) ^ (m + 2)) *
          ((((b : ℝ) + 1) / (b : ℝ) * I1 + I2) *
              ((renormConst b) ^ (-((m + 1 : ℕ) : ℤ)) *
                ((gx1 - gy1) + (b : ℝ) * (gx1 - gx2))) +
            (I1 + ((b : ℝ) + 1) / (b : ℝ) * I2) *
              ((renormConst b) ^ (-((m + 1 : ℕ) : ℤ)) *
                ((b : ℝ) * (gx2 - gx1) + (gx2 - gy2)))) =
        -((renormConst b) ^ (m + 2) * (renormConst b) ^ (-((m + 1 : ℕ) : ℤ))) *
          ((((b : ℝ) + 1) / (b : ℝ) * I1 + I2) * ((gx1 - gy1) + (b : ℝ) * (gx1 - gx2)) +
            (I1 + ((b : ℝ) + 1) / (b : ℝ) * I2) * ((b : ℝ) * (gx2 - gx1) + (gx2 - gy2))) := by
        ring
      _ = -(renormConst b) *
            ((((b : ℝ) + 1) / (b : ℝ) * I1 + I2) * ((gx1 - gy1) + (b : ℝ) * (gx1 - gx2)) +
              (I1 + ((b : ℝ) + 1) / (b : ℝ) * I2) * ((b : ℝ) * (gx2 - gx1) + (gx2 - gy2))) := by
        rw [hpow]
      _ = -(I1 * (gx1 - (((b : ℝ) + 1) / (2 * (b : ℝ) + 1) * gy1 +
              (b : ℝ) / (2 * (b : ℝ) + 1) * gy2)) +
            I2 * (gx2 - ((b : ℝ) / (2 * (b : ℝ) + 1) * gy1 +
              ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) * gy2))) := by
        rw [hr_val]
        field_simp [hb_pos.ne', h2b1_pos.ne']
        ring
  rw [Finset.mul_sum]
  simp_rw [hterm_w]
  rw [Finset.sum_neg_distrib]
  congr 1
  have hint_w : ∀ w : Fin m → Fin (b + 2),
      Integrable (fun q ↦
        f q * (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
               let x2 := cellWordVertex b m w (innerRightVertex b 0)
               (g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b) -
                 harmonicInterpolant b m g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b)) *
                   tentFunction b (m + 1) x1 q +
               (g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b) -
                 harmonicInterpolant b m g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b)) *
                   tentFunction b (m + 1) x2 q)) (selfSimilarMeasure b) := by
    intro w
    have hcont : Continuous (fun q ↦
        f q * (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
               let x2 := cellWordVertex b m w (innerRightVertex b 0)
               (g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b) -
                 harmonicInterpolant b m g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b)) *
                   tentFunction b (m + 1) x1 q +
               (g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b) -
                 harmonicInterpolant b m g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b)) *
                   tentFunction b (m + 1) x2 q)) := by
      dsimp only
      have hc1 := tentFunction_continuous b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0))
      have hc2 := tentFunction_continuous b (m + 1) (cellWordVertex b m w (innerRightVertex b 0))
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun_diff :
      (fun q ↦ f q * (harmonicInterpolant b (m + 1) g q - harmonicInterpolant b m g q)) =
      fun q ↦ ∑ w : Fin m → Fin (b + 2),
        f q * (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
               let x2 := cellWordVertex b m w (innerRightVertex b 0)
               (g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b) -
                 harmonicInterpolant b m g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b)) *
                   tentFunction b (m + 1) x1 q +
               (g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b) -
                 harmonicInterpolant b m g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b)) *
                   tentFunction b (m + 1) x2 q) := by
    ext q
    rw [harmonicInterpolant_diff_eq_sum_interior hb m g q, Finset.mul_sum]
  rw [hfun_diff, integral_finset_sum_real _ _ fun w _ ↦ hint_w w]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only
  set x1 := cellWordVertex b m w (innerLeftVertex b 0)
  set x2 := cellWordVertex b m w (innerRightVertex b 0)
  set c1 := g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b) -
    harmonicInterpolant b m g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b)
  set c2 := g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b) -
    harmonicInterpolant b m g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b)
  have h1f : Integrable (fun q ↦ tentFunction b (m + 1) x1 q * f q) (selfSimilarMeasure b) :=
    ((tentFunction_continuous b (m + 1) x1).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2f : Integrable (fun q ↦ tentFunction b (m + 1) x2 q * f q) (selfSimilarMeasure b) :=
    ((tentFunction_continuous b (m + 1) x2).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrew :
      (fun q ↦ f q * (c1 * tentFunction b (m + 1) x1 q + c2 * tentFunction b (m + 1) x2 q)) =
      fun q ↦
        c1 * (tentFunction b (m + 1) x1 q * f q) + c2 * (tentFunction b (m + 1) x2 q * f q) := by
    ext q; ring
  rw [hrew, integral_add (h1f.const_mul _) (h2f.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

/-- Telescoping energy identity for the partial sums $U_M$: when $g(q_1) = g(q_2) = 0$,
$\mathcal{E}(U_M, g) = -\int_{K_b} f g_M\,d\mu$. -/
theorem energyForm_greenPartialSum {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (M : ℕ)
    {g : BubbleDiamondFractal b → ℝ} (hg : InEnergyDom b g)
    (hq1 : g (q1Fractal b) = 0) (hq2 : g (q2Fractal b) = 0) :
    energyForm b (restrictStar (greenPartialSum b M f)) (restrictStar g) =
      -∫ q, f q * harmonicInterpolant b M g q ∂(selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hstar : restrictStar (greenPartialSum b M f) =
      ∑ m ∈ Finset.range M, restrictStar (greenLevelTerm b m f) := by
    ext p; simp [restrictStar_def, greenPartialSum, Finset.sum_apply]
  rw [hstar, energyForm_sum_left hb (Finset.range M) _
    (fun m _ ↦ (greenLevelTerm_inEnergyDom hb hf m).2) hg.2]
  simp_rw [energyForm_greenLevelTerm hb hf _ hg]
  have hint : ∀ m ∈ Finset.range M,
      Integrable (fun q ↦
        f q * (harmonicInterpolant b (m + 1) g q - harmonicInterpolant b m g q))
        (selfSimilarMeasure b) := fun m _ ↦
    (hf.mul ((harmonicInterpolant_inEnergyDom hb (m + 1) g).1.sub
      (harmonicInterpolant_inEnergyDom hb m g).1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_neg_distrib, ← integral_finset_sum_real _ _ hint]
  congr 1
  have htele : (fun q ↦ ∑ m ∈ Finset.range M,
      f q * (harmonicInterpolant b (m + 1) g q - harmonicInterpolant b m g q)) =
      fun q ↦ f q * harmonicInterpolant b M g q := by
    ext q
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun m ↦ harmonicInterpolant b m g q),
      harmonicInterpolant_zero_eq_zero hb hq1 hq2]
    simp
  rw [htele]

/-! ### Energy Convergence of `greenPartialSum` and Uniform Convergence of $g_M$ -/

private theorem graphEnergy_eq_energyForm_self {b : ℕ} (hb : 1 ≤ b) {u : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) :
    graphEnergy b u = energyForm b u u := by
  rw [energyForm_def]
  have hsub : graphEnergy b (u - u) = 0 := by
    have : u - u = 0 := sub_self u
    rw [this, graphEnergy_def]
    simp only [energySeq_def, graphEnergyLevel_def]
    simp
  have hadd : graphEnergy b (u + u) = 4 * graphEnergy b u := by
    have htL := tendsto_atTop_ciSup (energySeq_monotone hb (u + u)) (hasFiniteEnergy_add hb hu hu)
    have htR := (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_atTop_ciSup (energySeq_monotone hb u) hu)
    have hseq : ∀ m : ℕ, energySeq b (u + u) m = 4 * energySeq b u m := by
      intro m
      rw [energySeq_def, energySeq_def, graphEnergyLevel_def, graphEnergyLevel_def]
      simp only [Function.comp_apply, Pi.add_apply]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    exact tendsto_nhds_unique (htL.congr hseq) htR
  rw [hadd, hsub]
  ring

private theorem greenLevelTerm_graphEnergy_le {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) {Mf : ℝ} (hMfpos : 0 < Mf)
    (hMf : ∀ q, |f q| ≤ Mf) (m : ℕ) :
    graphEnergy b (restrictStar (greenLevelTerm b m f)) ≤
      6 * Mf ^ 2 * (renormConst b) ^ (m + 2) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hum_dom := greenLevelTerm_inEnergyDom hb hf m
  rw [graphEnergy_eq_energyForm_self hb hum_dom.2, energyForm_greenLevelTerm hb hf m hum_dom]
  have hint : Integrable (fun q ↦
      f q * (harmonicInterpolant b (m + 1) (greenLevelTerm b m f) q -
        harmonicInterpolant b m (greenLevelTerm b m f) q)) (selfSimilarMeasure b) :=
    (hf.mul ((harmonicInterpolant_inEnergyDom hb (m + 1) _).1.sub
      (harmonicInterpolant_inEnergyDom hb m _).1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound_q : ∀ q,
      |f q * (harmonicInterpolant b (m + 1) (greenLevelTerm b m f) q -
        harmonicInterpolant b m (greenLevelTerm b m f) q)| ≤
      6 * Mf ^ 2 * (renormConst b) ^ (m + 2) := by
    intro q
    have hu_bound : ∀ z, |greenLevelTerm b m f z| ≤ (3 * (renormConst b) ^ (m + 2)) * Mf :=
      greenLevelTerm_abs_le hb hf hMf m
    have h1 := harmonicInterpolant_abs_le hb (m + 1) hu_bound q
    have h2 := harmonicInterpolant_abs_le hb m hu_bound q
    rw [abs_mul]
    calc
      |f q| * |harmonicInterpolant b (m + 1) (greenLevelTerm b m f) q -
          harmonicInterpolant b m (greenLevelTerm b m f) q| ≤
        Mf * (|harmonicInterpolant b (m + 1) (greenLevelTerm b m f) q| +
          |harmonicInterpolant b m (greenLevelTerm b m f) q|) :=
        mul_le_mul (hMf q) (abs_sub _ _) (abs_nonneg _) hMfpos.le
      _ ≤ Mf * ((3 * (renormConst b) ^ (m + 2)) * Mf + (3 * (renormConst b) ^ (m + 2)) * Mf) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hMfpos.le
      _ = 6 * Mf ^ 2 * (renormConst b) ^ (m + 2) := by ring
  calc
    -∫ q, f q * (harmonicInterpolant b (m + 1) (greenLevelTerm b m f) q -
        harmonicInterpolant b m (greenLevelTerm b m f) q) ∂(selfSimilarMeasure b) ≤
      |∫ q, f q * (harmonicInterpolant b (m + 1) (greenLevelTerm b m f) q -
        harmonicInterpolant b m (greenLevelTerm b m f) q) ∂(selfSimilarMeasure b)| :=
      neg_le_abs _
    _ ≤ ∫ q, |f q * (harmonicInterpolant b (m + 1) (greenLevelTerm b m f) q -
        harmonicInterpolant b m (greenLevelTerm b m f) q)| ∂(selfSimilarMeasure b) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _, 6 * Mf ^ 2 * (renormConst b) ^ (m + 2) ∂(selfSimilarMeasure b) :=
      integral_mono hint.abs (integrable_const _) hbound_q
    _ = 6 * Mf ^ 2 * (renormConst b) ^ (m + 2) := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private theorem sqrt_graphEnergyLevel_add_le {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ)
    (u v : BDVertex b ℓ → ℝ) :
    Real.sqrt (graphEnergyLevel b ℓ (u + v)) ≤
      Real.sqrt (graphEnergyLevel b ℓ u) + Real.sqrt (graphEnergyLevel b ℓ v) := by
  have hEu : 0 ≤ graphEnergyLevel b ℓ u := graphEnergyLevel_nonneg hb ℓ u
  have hEv : 0 ≤ graphEnergyLevel b ℓ v := graphEnergyLevel_nonneg hb ℓ v
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hcs : energyFormLevel b ℓ u v ≤
      Real.sqrt (graphEnergyLevel b ℓ u) * Real.sqrt (graphEnergyLevel b ℓ v) := by
    have hquad : ∀ t : ℝ, 0 ≤ graphEnergyLevel b ℓ u * t ^ 2 +
        2 * energyFormLevel b ℓ u v * t + graphEnergyLevel b ℓ v := by
      intro t
      have h0 : 0 ≤ graphEnergyLevel b ℓ (t • u + v) := graphEnergyLevel_nonneg hb ℓ _
      have hexp : graphEnergyLevel b ℓ (t • u + v) =
          graphEnergyLevel b ℓ u * t ^ 2 + 2 * energyFormLevel b ℓ u v * t +
            graphEnergyLevel b ℓ v := by
        simp only [energyFormLevel_def, graphEnergyLevel_def, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        ring
      linarith
    by_cases hU : graphEnergyLevel b ℓ u = 0
    · by_cases hB : energyFormLevel b ℓ u v ≤ 0
      · exact hB.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · push Not at hB
        have ht := hquad (-(graphEnergyLevel b ℓ v + 1) / (2 * energyFormLevel b ℓ u v))
        rw [hU] at ht
        have hcalc : 0 * (-(graphEnergyLevel b ℓ v + 1) / (2 * energyFormLevel b ℓ u v)) ^ 2 +
            2 * energyFormLevel b ℓ u v *
              (-(graphEnergyLevel b ℓ v + 1) / (2 * energyFormLevel b ℓ u v)) +
            graphEnergyLevel b ℓ v = -1 := by
          field_simp [hB.ne']
          ring
        linarith
    · have hUpos : 0 < graphEnergyLevel b ℓ u := lt_of_le_of_ne hEu (Ne.symm hU)
      have ht := hquad (-energyFormLevel b ℓ u v / graphEnergyLevel b ℓ u)
      have hcalc : graphEnergyLevel b ℓ u *
          (-energyFormLevel b ℓ u v / graphEnergyLevel b ℓ u) ^ 2 +
          2 * energyFormLevel b ℓ u v *
            (-energyFormLevel b ℓ u v / graphEnergyLevel b ℓ u) +
          graphEnergyLevel b ℓ v =
          (graphEnergyLevel b ℓ u * graphEnergyLevel b ℓ v -
            (energyFormLevel b ℓ u v) ^ 2) / graphEnergyLevel b ℓ u := by
        field_simp [hUpos.ne']
        ring
      rw [hcalc] at ht
      have hnum : 0 ≤ graphEnergyLevel b ℓ u * graphEnergyLevel b ℓ v -
          (energyFormLevel b ℓ u v) ^ 2 :=
        (div_nonneg_iff.mp ht).resolve_right (fun h ↦ by linarith) |>.1
      have hsq : (energyFormLevel b ℓ u v) ^ 2 ≤
          (Real.sqrt (graphEnergyLevel b ℓ u) * Real.sqrt (graphEnergyLevel b ℓ v)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hEu, Real.sq_sqrt hEv]
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : graphEnergyLevel b ℓ (u + v) =
      graphEnergyLevel b ℓ u + 2 * energyFormLevel b ℓ u v + graphEnergyLevel b ℓ v := by
    simp only [energyFormLevel_def, graphEnergyLevel_def, Pi.add_apply, Pi.sub_apply, ← mul_assoc]
    simp only [Finset.mul_sum, mul_sub]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  calc
    graphEnergyLevel b ℓ (u + v) =
        graphEnergyLevel b ℓ u + 2 * energyFormLevel b ℓ u v + graphEnergyLevel b ℓ v := hexp
    _ ≤ graphEnergyLevel b ℓ u +
          2 * (Real.sqrt (graphEnergyLevel b ℓ u) * Real.sqrt (graphEnergyLevel b ℓ v)) +
          graphEnergyLevel b ℓ v := by linarith
    _ = (Real.sqrt (graphEnergyLevel b ℓ u) + Real.sqrt (graphEnergyLevel b ℓ v)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hEu, Real.sq_sqrt hEv]
        ring

private theorem sqrt_graphEnergyLevel_sum_le {ι : Type*} {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ)
    (s : Finset ι) (u : ι → BDVertex b ℓ → ℝ) :
    Real.sqrt (graphEnergyLevel b ℓ (∑ i ∈ s, u i)) ≤
      ∑ i ∈ s, Real.sqrt (graphEnergyLevel b ℓ (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [graphEnergyLevel_def]
      simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (sqrt_graphEnergyLevel_add_le hb ℓ (u a) (∑ i ∈ s, u i)).trans (by gcongr)

private theorem energyForm_smul_left {b : ℕ} (hb : 1 ≤ b) (c : ℝ) {u v : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) :
    energyForm b (c • u) v = c * energyForm b u v := by
  rw [energyForm_symm, energyForm_smul_right hb c hv hu, energyForm_symm]

private theorem energyForm_add_left {b : ℕ} (hb : 1 ≤ b) {u₁ u₂ v : BDVertexStar b → ℝ}
    (hu₁ : HasFiniteEnergy b u₁) (hu₂ : HasFiniteEnergy b u₂) (hv : HasFiniteEnergy b v) :
    energyForm b (u₁ + u₂) v = energyForm b u₁ v + energyForm b u₂ v := by
  rw [energyForm_symm, energyForm_add_right hb hv hu₁ hu₂, energyForm_symm b v u₁,
    energyForm_symm b v u₂]

private theorem energyForm_abs_le_sqrt {b : ℕ} (hb : 1 ≤ b) {u v : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) :
    |energyForm b u v| ≤ Real.sqrt (graphEnergy b u) * Real.sqrt (graphEnergy b v) := by
  have hEu : 0 ≤ graphEnergy b u :=
    (graphEnergyLevel_nonneg hb 0 _).trans (energySeq_le_graphEnergy hu 0)
  have hEv : 0 ≤ graphEnergy b v :=
    (graphEnergyLevel_nonneg hb 0 _).trans (energySeq_le_graphEnergy hv 0)
  have hquad : ∀ t : ℝ, 0 ≤ graphEnergy b u * t ^ 2 +
      2 * energyForm b u v * t + graphEnergy b v := by
    intro t
    have h0 : 0 ≤ graphEnergy b (t • u + v) :=
      (graphEnergyLevel_nonneg hb 0 _).trans
        (energySeq_le_graphEnergy (hasFiniteEnergy_add hb (hasFiniteEnergy_smul t hu) hv) 0)
    have hexp : graphEnergy b (t • u + v) =
        graphEnergy b u * t ^ 2 + 2 * energyForm b u v * t + graphEnergy b v := by
      have htu : HasFiniteEnergy b (t • u) := hasFiniteEnergy_smul t hu
      rw [graphEnergy_eq_energyForm_self hb (hasFiniteEnergy_add hb htu hv),
        energyForm_add_left hb htu hv (hasFiniteEnergy_add hb htu hv),
        energyForm_add_right hb htu htu hv,
        energyForm_add_right hb hv htu hv,
        energyForm_smul_right hb t htu hu,
        energyForm_smul_left hb t hu hu,
        energyForm_smul_left hb t hu hv,
        energyForm_smul_right hb t hv hu,
        energyForm_symm b v u,
        ← graphEnergy_eq_energyForm_self hb hu, ← graphEnergy_eq_energyForm_self hb hv]
      ring
    linarith
  by_cases hU : graphEnergy b u = 0
  · by_cases hB : energyForm b u v = 0
    · rw [hB, abs_zero]
      positivity
    · have ht := hquad (-(graphEnergy b v + 1) / (2 * energyForm b u v))
      rw [hU] at ht
      have hcalc : 0 * (-(graphEnergy b v + 1) / (2 * energyForm b u v)) ^ 2 +
          2 * energyForm b u v * (-(graphEnergy b v + 1) / (2 * energyForm b u v)) +
          graphEnergy b v = -1 := by
        field_simp [hB]
        ring
      linarith
  · have hUpos : 0 < graphEnergy b u := lt_of_le_of_ne hEu (Ne.symm hU)
    have ht := hquad (-energyForm b u v / graphEnergy b u)
    have hcalc : graphEnergy b u * (-energyForm b u v / graphEnergy b u) ^ 2 +
        2 * energyForm b u v * (-energyForm b u v / graphEnergy b u) + graphEnergy b v =
        (graphEnergy b u * graphEnergy b v - (energyForm b u v) ^ 2) / graphEnergy b u := by
      field_simp [hUpos.ne']
      ring
    rw [hcalc] at ht
    have hnum : 0 ≤ graphEnergy b u * graphEnergy b v - (energyForm b u v) ^ 2 :=
      (div_nonneg_iff.mp ht).resolve_right (fun h ↦ by linarith) |>.1
    have hsq : (energyForm b u v) ^ 2 ≤
        (Real.sqrt (graphEnergy b u) * Real.sqrt (graphEnergy b v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hEu, Real.sq_sqrt hEv]
      linarith
    exact abs_le.mpr
      (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private theorem tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (l : Filter α) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem sqrt_renorm_pow_eq {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    Real.sqrt ((renormConst b) ^ n) = (Real.sqrt (renormConst b)) ^ n := by
  have hsq : ((Real.sqrt (renormConst b)) ^ n) ^ 2 = (renormConst b) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (renormConst_pos hb).le]
  rw [← hsq, Real.sqrt_sq (by positivity)]

theorem hasFiniteEnergy_greenOperator {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) :
    HasFiniteEnergy b (restrictStar (greenOperator b f)) := by
  obtain ⟨Mf, hMfpos, hMf⟩ := exists_sup_norm_bound hb hf
  let c : ℕ → ℝ := fun m ↦ Real.sqrt (6 * Mf ^ 2) * (Real.sqrt (renormConst b)) ^ (m + 2)
  have hc_nonneg : ∀ m, 0 ≤ c m := fun m ↦ by positivity
  have hc_summable : Summable c := by
    have hrew : c = fun m ↦ (Real.sqrt (6 * Mf ^ 2) * (Real.sqrt (renormConst b)) ^ 2) *
        (Real.sqrt (renormConst b)) ^ m := by
      ext m; dsimp [c]; rw [pow_add]; ring
    rw [hrew]
    have hlt : Real.sqrt (renormConst b) < 1 := by
      rw [← Real.sqrt_one]
      exact (Real.sqrt_lt_sqrt_iff (renormConst_pos hb).le).mpr
        ((renormConst_lt_half b).trans (by norm_num))
    exact (summable_geometric_of_lt_one (Real.sqrt_nonneg _) hlt).mul_left _
  have hum_sqrt : ∀ m, Real.sqrt (graphEnergy b (restrictStar (greenLevelTerm b m f))) ≤ c m := by
    intro m
    calc
      Real.sqrt (graphEnergy b (restrictStar (greenLevelTerm b m f))) ≤
          Real.sqrt (6 * Mf ^ 2 * (renormConst b) ^ (m + 2)) :=
        Real.sqrt_le_sqrt (greenLevelTerm_graphEnergy_le hb hf hMfpos hMf m)
      _ = Real.sqrt (6 * Mf ^ 2) * Real.sqrt ((renormConst b) ^ (m + 2)) :=
          Real.sqrt_mul (by positivity) _
      _ = c m := by
          rw [sqrt_renorm_pow_eq hb (m + 2)]
  refine ⟨(∑' m, c m) ^ 2, ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  rw [energySeq_def]
  have hlim_ℓ : Tendsto
      (fun M : ℕ ↦ graphEnergyLevel b ℓ (restrictStar (greenPartialSum b M f) ∘ toVertexStar b ℓ))
      atTop (𝓝 (graphEnergyLevel b ℓ (restrictStar (greenOperator b f) ∘ toVertexStar b ℓ))) := by
    rw [graphEnergyLevel_def]
    simp_rw [graphEnergyLevel_def]
    refine tendsto_const_nhds.mul (tendsto_finset_sum_real _ _ _ _ fun e _ ↦ ?_)
    have h1 := tendsto_greenPartialSum hb hf
      (toVertexStar b ℓ (bdSrc b ℓ e) : BubbleDiamondFractal b)
    have h2 := tendsto_greenPartialSum hb hf
      (toVertexStar b ℓ (bdDst b ℓ e) : BubbleDiamondFractal b)
    exact (h1.sub h2).pow 2
  have hbound_M : ∀ M : ℕ,
      graphEnergyLevel b ℓ (restrictStar (greenPartialSum b M f) ∘ toVertexStar b ℓ) ≤
        (∑' m, c m) ^ 2 := by
    intro M
    have hsum_fn : (restrictStar (greenPartialSum b M f) ∘ toVertexStar b ℓ) =
        ∑ m ∈ Finset.range M, (restrictStar (greenLevelTerm b m f) ∘ toVertexStar b ℓ) := by
      ext v; simp [restrictStar_def, greenPartialSum, Finset.sum_apply]
    have hsqrt : Real.sqrt (graphEnergyLevel b ℓ
        (restrictStar (greenPartialSum b M f) ∘ toVertexStar b ℓ)) ≤ ∑' m, c m := by
      rw [hsum_fn]
      calc
        Real.sqrt (graphEnergyLevel b ℓ
            (∑ m ∈ Finset.range M, (restrictStar (greenLevelTerm b m f) ∘ toVertexStar b ℓ))) ≤
          ∑ m ∈ Finset.range M,
            Real.sqrt (graphEnergyLevel b ℓ
              (restrictStar (greenLevelTerm b m f) ∘ toVertexStar b ℓ)) :=
          sqrt_graphEnergyLevel_sum_le hb ℓ (Finset.range M) _
        _ ≤ ∑ m ∈ Finset.range M,
              Real.sqrt (graphEnergy b (restrictStar (greenLevelTerm b m f))) := by
          refine Finset.sum_le_sum fun m _ ↦ Real.sqrt_le_sqrt ?_
          exact energySeq_le_graphEnergy (greenLevelTerm_inEnergyDom hb hf m).2 ℓ
        _ ≤ ∑ m ∈ Finset.range M, c m := Finset.sum_le_sum fun m _ ↦ hum_sqrt m
        _ ≤ ∑' m, c m := hc_summable.sum_le_tsum (Finset.range M) (fun m _ ↦ hc_nonneg m)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (graphEnergyLevel_nonneg hb ℓ _)] at hsq
  exact le_of_tendsto hlim_ℓ (Filter.eventually_atTop.mpr ⟨0, fun M _ ↦ hbound_M M⟩)

private theorem tendsto_energyForm_greenPartialSum {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f)
    {g : BDVertexStar b → ℝ} (hg : HasFiniteEnergy b g) :
    Tendsto (fun M : ℕ ↦ energyForm b (restrictStar (greenPartialSum b M f)) g)
      atTop (𝓝 (energyForm b (restrictStar (greenOperator b f)) g)) := by
  obtain ⟨Mf, hMfpos, hMf⟩ := exists_sup_norm_bound hb hf
  let c : ℕ → ℝ := fun m ↦ Real.sqrt (6 * Mf ^ 2) * (Real.sqrt (renormConst b)) ^ (m + 2)
  have hc_nonneg : ∀ m, 0 ≤ c m := fun m ↦ by positivity
  have hc_summable : Summable c := by
    have hrew : c = fun m ↦ (Real.sqrt (6 * Mf ^ 2) * (Real.sqrt (renormConst b)) ^ 2) *
        (Real.sqrt (renormConst b)) ^ m := by
      ext m; dsimp [c]; rw [pow_add]; ring
    rw [hrew]
    have hlt : Real.sqrt (renormConst b) < 1 := by
      rw [← Real.sqrt_one]
      exact (Real.sqrt_lt_sqrt_iff (renormConst_pos hb).le).mpr
        ((renormConst_lt_half b).trans (by norm_num))
    exact (summable_geometric_of_lt_one (Real.sqrt_nonneg _) hlt).mul_left _
  have hum_sqrt : ∀ m, Real.sqrt (graphEnergy b (restrictStar (greenLevelTerm b m f))) ≤ c m := by
    intro m
    calc
      Real.sqrt (graphEnergy b (restrictStar (greenLevelTerm b m f))) ≤
          Real.sqrt (6 * Mf ^ 2 * (renormConst b) ^ (m + 2)) :=
        Real.sqrt_le_sqrt (greenLevelTerm_graphEnergy_le hb hf hMfpos hMf m)
      _ = Real.sqrt (6 * Mf ^ 2) * Real.sqrt ((renormConst b) ^ (m + 2)) :=
          Real.sqrt_mul (by positivity) _
      _ = c m := by
          rw [sqrt_renorm_pow_eq hb (m + 2)]
  let tail : ℕ → ℝ := fun M ↦ ∑' k, c (M + k)
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have heq : tail = fun M ↦ (∑' k, c k) - ∑ k ∈ Finset.range M, c k := by
      ext M
      have hsp := hc_summable.sum_add_tsum_nat_add M
      have hcomm : (∑' i, c (i + M)) = ∑' k, c (M + k) := tsum_congr fun k ↦ by rw [add_comm]
      dsimp [tail]
      linarith
    rw [heq]
    simpa using (tendsto_const_nhds (x := ∑' k, c k)).sub hc_summable.hasSum.tendsto_sum_nat
  have hu_fin : HasFiniteEnergy b (restrictStar (greenOperator b f)) :=
    hasFiniteEnergy_greenOperator hb hf
  have hdiff_energy : ∀ M : ℕ,
      graphEnergy b (restrictStar (greenOperator b f) - restrictStar (greenPartialSum b M f)) ≤
        (tail M) ^ 2 := by
    intro M
    refine ciSup_le fun ℓ ↦ ?_
    rw [energySeq_def]
    have hlim_N : Tendsto
        (fun N : ℕ ↦ graphEnergyLevel b ℓ
          ((restrictStar (greenPartialSum b (M + N) f) - restrictStar (greenPartialSum b M f)) ∘
            toVertexStar b ℓ))
        atTop
        (𝓝 (graphEnergyLevel b ℓ
          ((restrictStar (greenOperator b f) - restrictStar (greenPartialSum b M f)) ∘
            toVertexStar b ℓ))) := by
      rw [graphEnergyLevel_def]
      simp_rw [graphEnergyLevel_def]
      refine tendsto_const_nhds.mul (tendsto_finset_sum_real _ _ _ _ fun e _ ↦ ?_)
      have h1 := ((tendsto_greenPartialSum hb hf
        (toVertexStar b ℓ (bdSrc b ℓ e) : BubbleDiamondFractal b)).comp
          (tendsto_add_atTop_nat M)).sub
            (tendsto_const_nhds
              (x := greenPartialSum b M f
                (toVertexStar b ℓ (bdSrc b ℓ e) : BubbleDiamondFractal b)))
      have h2 := ((tendsto_greenPartialSum hb hf
        (toVertexStar b ℓ (bdDst b ℓ e) : BubbleDiamondFractal b)).comp
          (tendsto_add_atTop_nat M)).sub
            (tendsto_const_nhds
              (x := greenPartialSum b M f
                (toVertexStar b ℓ (bdDst b ℓ e) : BubbleDiamondFractal b)))
      simpa [restrictStar_def, Nat.add_comm] using (h1.sub h2).pow 2
    have hbound_N : ∀ N : ℕ,
        graphEnergyLevel b ℓ
          ((restrictStar (greenPartialSum b (M + N) f) - restrictStar (greenPartialSum b M f)) ∘
            toVertexStar b ℓ) ≤ (tail M) ^ 2 := by
      intro N
      have hsum_fn :
          ((restrictStar (greenPartialSum b (M + N) f) - restrictStar (greenPartialSum b M f)) ∘
            toVertexStar b ℓ) =
          ∑ k ∈ Finset.range N,
            (restrictStar (greenLevelTerm b (M + k) f) ∘ toVertexStar b ℓ) := by
        ext v
        simp only [Function.comp_apply, Pi.sub_apply, restrictStar_def, greenPartialSum,
          Finset.sum_apply]
        rw [Finset.sum_range_add, add_sub_cancel_left]
      have hsqrt : Real.sqrt (graphEnergyLevel b ℓ
          ((restrictStar (greenPartialSum b (M + N) f) - restrictStar (greenPartialSum b M f)) ∘
            toVertexStar b ℓ)) ≤ tail M := by
        rw [hsum_fn]
        calc
          Real.sqrt (graphEnergyLevel b ℓ
              (∑ k ∈ Finset.range N,
                (restrictStar (greenLevelTerm b (M + k) f) ∘ toVertexStar b ℓ))) ≤
            ∑ k ∈ Finset.range N,
              Real.sqrt (graphEnergyLevel b ℓ
                (restrictStar (greenLevelTerm b (M + k) f) ∘ toVertexStar b ℓ)) :=
            sqrt_graphEnergyLevel_sum_le hb ℓ (Finset.range N) _
          _ ≤ ∑ k ∈ Finset.range N,
                Real.sqrt (graphEnergy b (restrictStar (greenLevelTerm b (M + k) f))) := by
            refine Finset.sum_le_sum fun k _ ↦ Real.sqrt_le_sqrt ?_
            exact energySeq_le_graphEnergy (greenLevelTerm_inEnergyDom hb hf (M + k)).2 ℓ
          _ ≤ ∑ k ∈ Finset.range N, c (M + k) := Finset.sum_le_sum fun k _ ↦ hum_sqrt (M + k)
          _ ≤ tail M := (hc_summable.comp_injective (add_right_injective M)).sum_le_tsum
              (Finset.range N) (fun k _ ↦ hc_nonneg (M + k))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt (graphEnergyLevel_nonneg hb ℓ _)] at hsq
    exact le_of_tendsto hlim_N (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ hbound_N N⟩)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun M ↦ ?_)
    (by simpa using htail_tendsto.mul_const (Real.sqrt (graphEnergy b g)))
  rw [Real.dist_eq, energyForm_symm b _ g, energyForm_symm b _ g]
  have hUM_fin : HasFiniteEnergy b (restrictStar (greenPartialSum b M f)) := by
    have : restrictStar (greenPartialSum b M f) =
        ∑ m ∈ Finset.range M, restrictStar (greenLevelTerm b m f) := by
      ext p; simp [restrictStar_def, greenPartialSum, Finset.sum_apply]
    rw [this]
    exact hasFiniteEnergy_sum hb _ _ fun m _ ↦ (greenLevelTerm_inEnergyDom hb hf m).2
  rw [← energyForm_sub_right hb hg hUM_fin hu_fin, energyForm_symm]
  calc
    |energyForm b (restrictStar (greenPartialSum b M f) - restrictStar (greenOperator b f)) g| =
        |energyForm b (restrictStar (greenOperator b f) -
          restrictStar (greenPartialSum b M f)) g| := by
      have hneg : restrictStar (greenPartialSum b M f) - restrictStar (greenOperator b f) =
          (-1 : ℝ) • (restrictStar (greenOperator b f) - restrictStar (greenPartialSum b M f)) := by
        ext p; simp
      rw [hneg, energyForm_symm,
        energyForm_smul_right hb (-1) hg (hasFiniteEnergy_sub hb hu_fin hUM_fin),
        energyForm_symm, abs_mul, abs_neg, abs_one, one_mul]
    _ ≤ Real.sqrt (graphEnergy b
          (restrictStar (greenOperator b f) - restrictStar (greenPartialSum b M f))) *
        Real.sqrt (graphEnergy b g) :=
      energyForm_abs_le_sqrt hb (hasFiniteEnergy_sub hb hu_fin hUM_fin) hg
    _ ≤ Real.sqrt ((tail M) ^ 2) * Real.sqrt (graphEnergy b g) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hdiff_energy M)) (Real.sqrt_nonneg _)
    _ = tail M * Real.sqrt (graphEnergy b g) := by
      rw [Real.sqrt_sq (tsum_nonneg fun k ↦ hc_nonneg (M + k))]

private theorem tendsto_harmonicInterpolant_integral {b : ℕ} (hb : 1 ≤ b)
    {f g : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Tendsto (fun M : ℕ ↦ -∫ q, f q * harmonicInterpolant b M g q ∂(selfSimilarMeasure b))
      atTop (𝓝 (-∫ q, f q * g q ∂(selfSimilarMeasure b))) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  obtain ⟨Mf, hMfpos, hMf⟩ := exists_sup_norm_bound hb hf
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_id.dist (continuous_const (y := q1Fractal b))).continuousOn
  let D := 2 * max C0 1
  have hDpos : 0 < D := by positivity
  have hD : ∀ x y : BubbleDiamondFractal b, dist x y ≤ D := by
    intro x y
    have hx : dist x (q1Fractal b) ≤ C0 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hC0 x (Set.mem_univ x)
    have hy : dist y (q1Fractal b) ≤ C0 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hC0 y (Set.mem_univ y)
    have htri := dist_triangle x (q1Fractal b) y
    rw [dist_comm (q1Fractal b) y] at htri
    have hC1 : C0 ≤ max C0 1 := le_max_left C0 1
    dsimp [D]
    linarith
  have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif (ε / (2 * Mf)) (by positivity)
  have hr_nonneg : 0 ≤ renormConst b := (renormConst_pos hb).le
  have hr_lt_one : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδpos hDpos) hr_lt_one
  refine ⟨N, fun M hM ↦ ?_⟩
  have hunif_M : ∀ q : BubbleDiamondFractal b,
      |harmonicInterpolant b M g q - g q| ≤ ε / (2 * Mf) := by
    intro q
    obtain ⟨ω, rfl⟩ := codingMap_surjective hb q
    let w : Fin M → Fin (b + 2) := fun k ↦ ω k
    let ω' : ℕ → Fin (b + 2) := fun k ↦ ω (k + M)
    have hω_eq : ω = wordPrepend (List.ofFn w) ω' := by
      ext n
      by_cases hn : n < M
      · clear hM
        induction M generalizing n ω with
        | zero => omega
        | succ k ih =>
            cases n with
            | zero => simp [w, List.ofFn_succ, wordPrepend_cons, addrCons_zero]
            | succ n' =>
                simp only [List.ofFn_succ, wordPrepend_cons, addrCons_succ]
                exact ih (fun j ↦ ω (j + 1)) n' (by omega)
      · have hge : M ≤ n := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
        clear hn hge hM
        induction M generalizing ω with
        | zero => simp [wordPrepend_nil, ω']
        | succ m ih =>
            simp only [List.ofFn_succ, wordPrepend_cons]
            have heq : m + 1 + k = (m + k) + 1 := by omega
            rw [heq]
            exact ih (fun j ↦ ω (j + 1))
    let e : BDEdge b M := (edgeFunEquiv b M).symm w
    have he_word : edgeWord b M e = List.ofFn w := by
      rw [edgeWord_eq_ofFn, Equiv.apply_symm_apply]
    have hq_cell : codingMap b ω = wordMap b (edgeWord b M e) (codingMap b ω') := by
      rw [hω_eq, codingMap_wordPrepend hb, he_word]
    have hsrc_eq : (toVertexStar b M (bdSrc b M e) : BubbleDiamondFractal b) =
        wordMap b (edgeWord b M e) (q1Fractal b) := by
      rw [← wordMapStar_edgeWord_q1]
      exact (wordMap_coe hb _ _).symm
    have hdst_eq : (toVertexStar b M (bdDst b M e) : BubbleDiamondFractal b) =
        wordMap b (edgeWord b M e) (q2Fractal b) := by
      rw [← wordMapStar_edgeWord_q2]
      exact (wordMap_coe hb _ _).symm
    have hinterp_val : harmonicInterpolant b M g (codingMap b ω) =
        g (wordMap b (edgeWord b M e) (q1Fractal b)) * harmonicBasis01 b (codingMap b ω') +
          g (wordMap b (edgeWord b M e) (q2Fractal b)) * harmonicBasis02 b (codingMap b ω') := by
      rw [hq_cell, harmonicInterpolant_def, harmonicExtStar_wordMap hb M _ e]
      dsimp only [Function.comp_apply]
      rw [restrictStar_def]
      dsimp only
      rw [hsrc_eq, hdst_eq]
    have hb1_nonneg : 0 ≤ harmonicBasis01 b (codingMap b ω') := tentFunction_nonneg hb 0 _ _
    have hb2_nonneg : 0 ≤ harmonicBasis02 b (codingMap b ω') := tentFunction_nonneg hb 0 _ _
    have hb_sum : harmonicBasis01 b (codingMap b ω') + harmonicBasis02 b (codingMap b ω') = 1 :=
      harmonicBasis01_add_02 hb (codingMap b ω')
    have hd1 : dist (wordMap b (edgeWord b M e) (q1Fractal b)) (codingMap b ω) < δ := by
      rw [hq_cell]
      calc
        dist (wordMap b (edgeWord b M e) (q1Fractal b))
            (wordMap b (edgeWord b M e) (codingMap b ω')) ≤
          (renormConst b) ^ (edgeWord b M e).length * dist (q1Fractal b) (codingMap b ω') :=
          (wordMap_lipschitz hb _).dist_le_mul _ _
        _ = (renormConst b) ^ M * dist (q1Fractal b) (codingMap b ω') := by simp [he_word]
        _ ≤ (renormConst b) ^ M * D :=
          mul_le_mul_of_nonneg_left (hD _ _) (pow_nonneg hr_nonneg M)
        _ ≤ (renormConst b) ^ N * D :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_nonneg hr_lt_one.le hM) hDpos.le
        _ < (δ / D) * D := mul_lt_mul_of_pos_right hN hDpos
        _ = δ := div_mul_cancel₀ δ hDpos.ne'
    have hd2 : dist (wordMap b (edgeWord b M e) (q2Fractal b)) (codingMap b ω) < δ := by
      rw [hq_cell]
      calc
        dist (wordMap b (edgeWord b M e) (q2Fractal b))
            (wordMap b (edgeWord b M e) (codingMap b ω')) ≤
          (renormConst b) ^ (edgeWord b M e).length * dist (q2Fractal b) (codingMap b ω') :=
          (wordMap_lipschitz hb _).dist_le_mul _ _
        _ = (renormConst b) ^ M * dist (q2Fractal b) (codingMap b ω') := by simp [he_word]
        _ ≤ (renormConst b) ^ M * D :=
          mul_le_mul_of_nonneg_left (hD _ _) (pow_nonneg hr_nonneg M)
        _ ≤ (renormConst b) ^ N * D :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_nonneg hr_lt_one.le hM) hDpos.le
        _ < (δ / D) * D := mul_lt_mul_of_pos_right hN hDpos
        _ = δ := div_mul_cancel₀ δ hDpos.ne'
    have hdiff_id : harmonicInterpolant b M g (codingMap b ω) - g (codingMap b ω) =
        (g (wordMap b (edgeWord b M e) (q1Fractal b)) - g (codingMap b ω)) *
          harmonicBasis01 b (codingMap b ω') +
        (g (wordMap b (edgeWord b M e) (q2Fractal b)) - g (codingMap b ω)) *
          harmonicBasis02 b (codingMap b ω') := by
      rw [hinterp_val]
      calc
        g (wordMap b (edgeWord b M e) (q1Fractal b)) * harmonicBasis01 b (codingMap b ω') +
            g (wordMap b (edgeWord b M e) (q2Fractal b)) * harmonicBasis02 b (codingMap b ω') -
            g (codingMap b ω) =
          g (wordMap b (edgeWord b M e) (q1Fractal b)) * harmonicBasis01 b (codingMap b ω') +
            g (wordMap b (edgeWord b M e) (q2Fractal b)) * harmonicBasis02 b (codingMap b ω') -
            g (codingMap b ω) *
              (harmonicBasis01 b (codingMap b ω') + harmonicBasis02 b (codingMap b ω')) := by
          rw [hb_sum, mul_one]
        _ = _ := by ring
    rw [hdiff_id]
    calc
      |(g (wordMap b (edgeWord b M e) (q1Fractal b)) - g (codingMap b ω)) *
          harmonicBasis01 b (codingMap b ω') +
        (g (wordMap b (edgeWord b M e) (q2Fractal b)) - g (codingMap b ω)) *
          harmonicBasis02 b (codingMap b ω')| ≤
        |(g (wordMap b (edgeWord b M e) (q1Fractal b)) - g (codingMap b ω)) *
          harmonicBasis01 b (codingMap b ω')| +
        |(g (wordMap b (edgeWord b M e) (q2Fractal b)) - g (codingMap b ω)) *
          harmonicBasis02 b (codingMap b ω')| := abs_add_le _ _
      _ = |g (wordMap b (edgeWord b M e) (q1Fractal b)) - g (codingMap b ω)| *
            harmonicBasis01 b (codingMap b ω') +
          |g (wordMap b (edgeWord b M e) (q2Fractal b)) - g (codingMap b ω)| *
            harmonicBasis02 b (codingMap b ω') := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb1_nonneg, abs_of_nonneg hb2_nonneg]
      _ ≤ (ε / (2 * Mf)) * harmonicBasis01 b (codingMap b ω') +
            (ε / (2 * Mf)) * harmonicBasis02 b (codingMap b ω') :=
        add_le_add (mul_le_mul_of_nonneg_right (hδ hd1).le hb1_nonneg)
          (mul_le_mul_of_nonneg_right (hδ hd2).le hb2_nonneg)
      _ = (ε / (2 * Mf)) *
            (harmonicBasis01 b (codingMap b ω') + harmonicBasis02 b (codingMap b ω')) := by ring
      _ = ε / (2 * Mf) := by rw [hb_sum, mul_one]
  have hint1 : Integrable (fun q ↦ f q * harmonicInterpolant b M g q) (selfSimilarMeasure b) :=
    (hf.mul (harmonicInterpolant_inEnergyDom hb M g).1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun q ↦ f q * g q) (selfSimilarMeasure b) :=
    (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← integral_sub hint1 hint2]
  calc
    |∫ q, (f q * harmonicInterpolant b M g q - f q * g q) ∂(selfSimilarMeasure b)| ≤
        ∫ q, |f q * harmonicInterpolant b M g q - f q * g q| ∂(selfSimilarMeasure b) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _, ε / 2 ∂(selfSimilarMeasure b) := by
      refine integral_mono (hint1.sub hint2).abs (integrable_const _) fun q ↦ ?_
      have hfac : f q * harmonicInterpolant b M g q - f q * g q =
          f q * (harmonicInterpolant b M g q - g q) := by ring
      rw [hfac, abs_mul]
      calc
        |f q| * |harmonicInterpolant b M g q - g q| ≤ Mf * (ε / (2 * Mf)) :=
          mul_le_mul (hMf q) (hunif_M q) (abs_nonneg _) hMfpos.le
        _ = ε / 2 := by field_simp [hMfpos.ne']
    _ = ε / 2 := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ < ε := half_lt_self hε

/-! ### Existence and Representation for the Dirichlet Problem (`Proposition 2.11`) -/

/-- Existence and Green representation for the Dirichlet problem on $K_b$ (Proposition 2.11):
for every continuous function $f : K_b \to \mathbb{R}$, $u = G_{\mathrm{op}} f$ belongs to
$\mathrm{dom}\,\Delta$ with $\Delta u = f$ and $u(q_1) = u(q_2) = 0$. -/
theorem dirichlet_solver {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) :
    HasWeakLaplacian b (greenOperator b f) f ∧
      greenOperator b f (q1Fractal b) = 0 ∧
      greenOperator b f (q2Fractal b) = 0 := by
  refine ⟨⟨⟨continuous_greenOperator hb hf, hasFiniteEnergy_greenOperator hb hf⟩, hf, ?_⟩,
    greenOperator_q1 hb f, greenOperator_q2 hb f⟩
  intro g hg hq1 hq2
  have hlimL := tendsto_energyForm_greenPartialSum hb hf hg.2
  have hlimR := tendsto_harmonicInterpolant_integral hb hf hg.1
  have heq : ∀ M : ℕ, energyForm b (restrictStar (greenPartialSum b M f)) (restrictStar g) =
      -∫ q, f q * harmonicInterpolant b M g q ∂(selfSimilarMeasure b) := fun M ↦
    energyForm_greenPartialSum hb hf M hg hq1 hq2
  simp_rw [heq] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

end Papers.arxiv_2411_16881
