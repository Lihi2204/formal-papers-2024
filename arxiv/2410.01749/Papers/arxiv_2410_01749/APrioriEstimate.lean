module

public import Papers.arxiv_2410_01749.APrioriPairing

/-!
# Uniform A Priori Stability Estimate for Homotopy FBS$\Delta$Es (`arXiv:2410.01749`)

Formalization of Lemma 3.2 (`eq:3.11`–`eq:3.12`) in Section 3 of Zhipeng Niu, Qingxin Meng,
Xun Li, and Maoning Tang, *Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control
Insights* (`arXiv:2410.01749`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.perturbedFBSDESolution_sub_sq_le`: uniform $L^2$ stability estimate
  (`lem:3.2`, `eq:3.11`) for solutions of the perturbed homotopy FBS$\Delta$E (`eq:3.8`) across
  all $\alpha \in [0, 1]$ in both Case 1 ($\mu > 0, \nu = 0$) and Case 2 ($\mu = 0, \nu > 0$).
* `Papers.arxiv_2410_01749.perturbedFBSDESolution_sub_sq_integral_le`: Bochner-integral
  formulation of (`lem:3.2`, `eq:3.11`–`eq:3.12`).

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 3 (`lem:3.2`,
`eq:3.11`–`eq:3.12`, lines 783–974). Source discrepancies: None.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)
local notation "Tri" n:max =>
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Case 1 and Case 2 A Priori Stability Estimates (`eq:3.11`) -/

section APrioriEstimate
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m_bar m_tilde m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

private lemma case1_sub_sq_le [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ 0 M G A B C) (hμ : 0 < μ) :
    ∃ K > 0, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (p p_bar : PerturbationSpace ℱ P n)
      (z z_bar : CoupledPathL2 ℱ P n),
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ 0 M G A B C α p z.fst z.snd →
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ 0 M G A B C α p_bar z_bar.fst z_bar.snd →
      ‖z - z_bar‖ ^ 2 ≤ K * ‖p - p_bar‖ ^ 2 := by
  have hdm' := hdm; rw [isDominationMonotone_iff] at hdm
  rcases hdm with ⟨hG, hA, hB, hC, _, hμdom, _, _, _, _⟩
  obtain ⟨CB, _, hbB⟩ := exists_ae_frobeniusNorm_le_of_adapted hB
  obtain ⟨CC, _, hbC⟩ := exists_ae_frobeniusNorm_le_of_adapted hC
  have hG' := (isTerminalEssBounded_iff ℱ P G).mp hG
  have hA' := (isAdaptedEssBounded_iff ℱ P A).mp hA
  have hB' := (isAdaptedEssBounded_iff ℱ P B).mp hB
  have hC' := (isAdaptedEssBounded_iff ℱ P C).mp hC
  have hGm := hG'.1; have hGL := hG'.2
  have hAm := fun k ↦ (hA' k).1; have hAL := fun k ↦ (hA' k).2
  have hBm := fun k ↦ (hB' k).1; have hBL := fun k ↦ (hB' k).2
  have hCm := fun k ↦ (hC' k).1; have hCL := fun k ↦ (hC' k).2
  have hcoeff' := (isFBSDECoeff_iff _ _ _ _ _ _ _ _).mp hcoeff
  have hL := hcoeff'.1; have hΦL := hcoeff'.2.2.2.2.2.2.1; have hgL := hcoeff'.2.2.2.2.2.2.2
  let Cs := sdeEstimateConst N L; let Cb := bsdeEstimateConst N L
  have hCs := sdeEstimateConst_pos N L; have hCb := bsdeEstimateConst_pos N L
  let KM := matrixFrobeniusNorm M; have hKM : 0 ≤ KM := matrixFrobeniusNorm_nonneg M
  let cM := 2 * (1 / μ + μ * KM) ^ 2
  let cB := 2 * (1 / μ + μ * CB) ^ 2; let cC := 2 * (1 / μ + μ * CC) ^ 2
  let Kx : ℝ := Cs * max 2 (cB + cC + cM); let Ky : ℝ := Cb * max 2 (2 * L ^ 2)
  let K0 : ℝ := Kx + Ky * (1 + Kx) + ((1 + Ky) * Kx) / μ
  refine ⟨2 * K0 * (1 + K0), by positivity, fun α ⟨hα0, hα1⟩ p p_bar z z_bar hz hz_bar ↦ ?_⟩
  let dx := z.fst - z_bar.fst; let dy := z.snd - z_bar.snd; let dp := p - p_bar
  let dy' := fun k ↦ bsdeCondExp ℱ P dy k; let dz' := fun k ↦ bsdeCondCov ℱ P hw dy k
  let Q : (k : Fin N) → SliceL2 ℱ P k.castSucc (Vec m) := fun k ↦
    sliceL2EuclMul (hBm k) (hBL k) (dy' k) + sliceL2EuclMul (hCm k) (hCL k) (dz' k)
  have hpair :=
    pairing_ineq_of_perturbed hw hcoeff hdm' hα0 hz hz_bar hGm hGL hAm hAL hBm hBL hCm hCL
  simp only [zero_mul, zero_add, add_zero] at hpair; rw [← mul_add] at hpair
  have hb_fr := frozen_sde_lipschitz μ hcoeff hBm hBL hCm hCL hα0 hα1 z.snd p hw
  have hb_fr_bar := frozen_sde_lipschitz μ hcoeff hBm hBL hCm hCL hα0 hα1 z_bar.snd p_bar hw
  have hsde :=
    sde_solution_sub_sq_le hw hb_fr hb_fr_bar (frozen_sde_sol hw hz) (frozen_sde_sol hw hz_bar)
  have hη_bd : ‖(homotopyΛ μ M Λ α (sliceZeroIso ℱ P (z.snd 0)) + p.fst) -
      (homotopyΛ μ M Λ α (sliceZeroIso ℱ P (z_bar.snd 0)) + p_bar.fst)‖ ^ 2 ≤
      cM * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 + 2 * ‖dp.fst‖ ^ 2 := by
    have hdy0 : sliceZeroIso ℱ P (dy 0) =
        sliceZeroIso ℱ P (z.snd 0) - sliceZeroIso ℱ P (z_bar.snd 0) := map_sub _ _ _
    have heq : (homotopyΛ μ M Λ α (sliceZeroIso ℱ P (z.snd 0)) + p.fst) -
        (homotopyΛ μ M Λ α (sliceZeroIso ℱ P (z_bar.snd 0)) + p_bar.fst) =
        α • (Λ (sliceZeroIso ℱ P (z.snd 0)) - Λ (sliceZeroIso ℱ P (z_bar.snd 0))) +
        ((1 - α) * μ) • (-euclMul (Mᵀ * M) (sliceZeroIso ℱ P (dy 0))) + dp.fst := by
      simp only [dp, WithLp.sub_fst, homotopyΛ_apply, hdy0, euclMul_sub_right, smul_neg]; module
    have hΛ : μ * ‖Λ (sliceZeroIso ℱ P (z.snd 0)) - Λ (sliceZeroIso ℱ P (z_bar.snd 0))‖ ≤
        ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ := by rw [hdy0]; exact (hμdom hμ).1 _ _
    have hle := heq ▸ homotopy_dom_norm_le hα0 hα1 hμ hΛ
      (by rw [norm_neg, euclMul_mul]; exact norm_euclMul_transpose_le M _)
    have hsq : ‖(homotopyΛ μ M Λ α (sliceZeroIso ℱ P (z.snd 0)) + p.fst) -
        (homotopyΛ μ M Λ α (sliceZeroIso ℱ P (z_bar.snd 0)) + p_bar.fst)‖ ^ 2 ≤
        2 * (((1 / μ + μ * KM) * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖) ^ 2 +
          ‖dp.fst‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2,
        sq_nonneg ((1 / μ + μ * KM) * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ - ‖dp.fst‖)]
    linarith [show 2 * (((1 / μ + μ * KM) * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖) ^ 2 +
        ‖dp.fst‖ ^ 2) = cM * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 +
        2 * ‖dp.fst‖ ^ 2 by simp only [cM]; ring]
  have hQ_ae : ∀ k, ((Q k : Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P] fun ω ↦
      euclMul (B k ω) ((bsdeCondExp ℱ P z.snd k : Lp _ 2 P) ω -
        (bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω) +
      euclMul (C k ω) ((bsdeCondCov ℱ P hw z.snd k : Lp _ 2 P) ω -
        (bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω) := fun k ↦ by
    filter_upwards [sliceL2_add_ae (coeFn_sliceL2EuclMul (hBm k) (hBL k) (dy' k))
        (coeFn_sliceL2EuclMul (hCm k) (hCL k) (dz' k)),
      coeFn_bsdeCondExp_sub z.snd z_bar.snd k,
      coeFn_bsdeCondCov_sub hw z.snd z_bar.snd k] with ω ha hdyω hdzω
    rw [ha]; dsimp only [dy', dz']; rw [hdyω, hdzω]
  have hb_k : ∀ k : Fin N, ‖sdeDriftSliceL2 hb_fr k (z_bar.fst k.castSucc) -
      sdeDriftSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 ≤
      cB * ‖Q k‖ ^ 2 + 2 * ‖dp.snd.snd.snd.fst k‖ ^ 2 := fun k ↦ by
    have hp3 : dp.snd.snd.snd.fst k = p.snd.snd.snd.fst k - p_bar.snd.snd.snd.fst k := rfl
    rw [hp3]
    refine frozen_sde_dom_step_sq_le hα0 hα1 hμ _ _ _ _ (z_bar.fst k.castSucc)
      (bsdeCondExp ℱ P z.snd k) (bsdeCondCov ℱ P hw z.snd k) (bsdeCondExp ℱ P z_bar.snd k)
      (bsdeCondCov ℱ P hw z_bar.snd k) (hbB k)
      (((hμdom hμ).2 k).mono fun _ hω x y₀ z₀ y₀' z₀' ↦ (hω x y₀ z₀ y₀' z₀').1) (Q k) (hQ_ae k)
      ((coeFn_sdeDriftSliceL2 hb_fr k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
        simpa [homotopyB_apply] using h)
      ((coeFn_sdeDriftSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
        simpa [homotopyB_apply] using h)
  have hσ_k : ∀ k : Fin N, ‖sdeDiffSliceL2 hb_fr k (z_bar.fst k.castSucc) -
      sdeDiffSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 ≤
      cC * ‖Q k‖ ^ 2 + 2 * ‖dp.snd.snd.snd.snd k‖ ^ 2 := fun k ↦ by
    have hp4 : dp.snd.snd.snd.snd k = p.snd.snd.snd.snd k - p_bar.snd.snd.snd.snd k := rfl
    rw [hp4]
    refine frozen_sde_dom_step_sq_le hα0 hα1 hμ _ _ _ _ (z_bar.fst k.castSucc)
      (bsdeCondExp ℱ P z.snd k) (bsdeCondCov ℱ P hw z.snd k) (bsdeCondExp ℱ P z_bar.snd k)
      (bsdeCondCov ℱ P hw z_bar.snd k) (hbC k)
      (((hμdom hμ).2 k).mono fun _ hω x y₀ z₀ y₀' z₀' ↦ (hω x y₀ z₀ y₀' z₀').2) (Q k) (hQ_ae k)
      ((coeFn_sdeDiffSliceL2 hb_fr k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
        simpa [homotopySigma_apply] using h)
      ((coeFn_sdeDiffSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
        simpa [homotopySigma_apply] using h)
  have hdx_le : ‖dx‖ ^ 2 ≤ Kx * (‖dp‖ ^ 2 + ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 +
      ∑ k : Fin N, ‖Q k‖ ^ 2) := by
    have hsum : ∑ k : Fin N, (‖sdeDriftSliceL2 hb_fr k (z_bar.fst k.castSucc) -
            sdeDriftSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 +
          ‖sdeDiffSliceL2 hb_fr k (z_bar.fst k.castSucc) -
            sdeDiffSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2) ≤
        (cB + cC) * ∑ k : Fin N, ‖Q k‖ ^ 2 + 2 * (∑ k : Fin N, ‖dp.snd.snd.snd.fst k‖ ^ 2 +
          ∑ k : Fin N, ‖dp.snd.snd.snd.snd k‖ ^ 2) :=
      (Finset.sum_le_sum fun k _ ↦ add_le_add (hb_k k) (hσ_k k)).trans_eq
        (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring)
    have hdp_ge := dp_forward_sq_le dp
    have hdp_nn : 0 ≤ ‖dp.fst‖ ^ 2 + (∑ k : Fin N, ‖dp.snd.snd.snd.fst k‖ ^ 2 +
        ∑ k : Fin N, ‖dp.snd.snd.snd.snd k‖ ^ 2) :=
      add_nonneg (sq_nonneg _)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hcM : cM ≤ max 2 (cB + cC + cM) :=
      le_trans (by linarith [show 0 ≤ cB + cC by positivity]) (le_max_right 2 _)
    have hcQ : cB + cC ≤ max 2 (cB + cC + cM) :=
      le_trans (by linarith [show 0 ≤ cM by positivity]) (le_max_right 2 _)
    have h2 : (2 : ℝ) ≤ max 2 (cB + cC + cM) := le_max_left 2 _
    have hQ_nn : 0 ≤ ∑ k : Fin N, ‖Q k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hM_nn : 0 ≤ ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 := sq_nonneg _
    have h1 := hsde.trans (mul_le_mul_of_nonneg_left (add_le_add hη_bd hsum) hCs.le)
    calc ‖dx‖ ^ 2 ≤ Cs * (2 * (‖dp.fst‖ ^ 2 + (∑ k : Fin N, ‖dp.snd.snd.snd.fst k‖ ^ 2 +
          ∑ k : Fin N, ‖dp.snd.snd.snd.snd k‖ ^ 2)) +
          cM * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 + (cB + cC) * ∑ k : Fin N, ‖Q k‖ ^ 2) :=
          by linarith
      _ ≤ Cs * (max 2 (cB + cC + cM) * ‖dp‖ ^ 2 +
          max 2 (cB + cC + cM) * ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 +
          max 2 (cB + cC + cM) * ∑ k : Fin N, ‖Q k‖ ^ 2) := by
            gcongr
      _ = Kx * (‖dp‖ ^ 2 + ‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 +
          ∑ k : Fin N, ‖Q k‖ ^ 2) := by simp only [Kx]; ring
  have hf_fr := frozen_bsde_lipschitz 0 hcoeff hAm hAL hα0 hα1 z.fst p
  have hf_fr_bar := frozen_bsde_lipschitz 0 hcoeff hAm hAL hα0 hα1 z_bar.fst p_bar
  have hbsde := bsde_solution_sub_sq_le hw hf_fr hf_fr_bar
    (frozen_bsde_sol hcoeff hGm hGL hz) (frozen_bsde_sol hcoeff hGm hGL hz_bar)
  simp only [mul_zero, zero_smul, add_zero] at hbsde
  have hξ_bd : ‖(α • terminalPhiSliceL2 hcoeff (z.fst (Fin.last N)) + p.snd.fst) -
      (α • terminalPhiSliceL2 hcoeff (z_bar.fst (Fin.last N)) + p_bar.snd.fst)‖ ^ 2 ≤
      2 * L ^ 2 * ‖dx (Fin.last N)‖ ^ 2 + 2 * ‖dp.snd.fst‖ ^ 2 := by
    have hdxN : dx (Fin.last N) = z.fst (Fin.last N) - z_bar.fst (Fin.last N) := rfl
    have hp1 : dp.snd.fst = p.snd.fst - p_bar.snd.fst := rfl
    refine sliceL2_homotopy_lip1_sq_le hα0 hα1
      (fun ω ↦ Φ ω ((z.fst (Fin.last N) : Lp _ 2 P) ω) -
        Φ ω ((z_bar.fst (Fin.last N) : Lp _ 2 P) ω)) _ (dx (Fin.last N)) dp.snd.fst
      (by
        have hdxN_ae : ((dx (Fin.last N) : Lp (Vec n) 2 P) : Ω → _) =ᵐ[P] fun ω ↦
            (z.fst (Fin.last N) : Lp _ 2 P) ω - (z_bar.fst (Fin.last N) : Lp _ 2 P) ω := by
          rw [hdxN]; exact sliceL2_sub_ae EventuallyEq.rfl EventuallyEq.rfl
        filter_upwards [hΦL, hdxN_ae] with ω hΦω hdxN'
        rw [hdxN']; exact hΦω _ _) ?_
    have hs1 := sliceL2_add_ae (u₂ := p.snd.fst)
      (sliceL2_smul_ae α (coeFn_terminalPhiSliceL2 hcoeff (z.fst (Fin.last N)))) EventuallyEq.rfl
    have hs2 := sliceL2_add_ae (u₂ := p_bar.snd.fst)
      (sliceL2_smul_ae α (coeFn_terminalPhiSliceL2 hcoeff (z_bar.fst (Fin.last N))))
      EventuallyEq.rfl
    filter_upwards [sliceL2_sub_ae hs1 hs2, hp1 ▸ sliceL2_sub_ae (u₁ := p.snd.fst)
      (u₂ := p_bar.snd.fst) EventuallyEq.rfl EventuallyEq.rfl] with ω hsub hpω
    rw [hsub, hpω]; module
  have hf_k : ∀ k : Fin N, ‖bsdeDriverSliceL2 hf_fr k (bsdeCondExp ℱ P z_bar.snd k)
        (bsdeCondCov ℱ P hw z_bar.snd k) -
      bsdeDriverSliceL2 hf_fr_bar k (bsdeCondExp ℱ P z_bar.snd k)
        (bsdeCondCov ℱ P hw z_bar.snd k)‖ ^ 2 ≤
      2 * L ^ 2 * ‖dx k.castSucc‖ ^ 2 + 2 * ‖dp.snd.snd.fst k‖ ^ 2 := fun k ↦ by
    have hdxk : dx k.castSucc = z.fst k.castSucc - z_bar.fst k.castSucc := rfl
    have hp2 : dp.snd.snd.fst k = p.snd.snd.fst k - p_bar.snd.snd.fst k := rfl
    rw [← norm_neg]
    refine sliceL2_homotopy_lip1_sq_le hα0 hα1
      (fun ω ↦ f k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
          ((bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω)
          ((bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω) -
        f k ω ((z_bar.fst k.castSucc : Lp _ 2 P) ω)
          ((bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω)
          ((bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω))
      _ (dx k.castSucc) (dp.snd.snd.fst k) ?_ ?_
    · filter_upwards [hgL k, hdxk ▸ sliceL2_sub_ae (u₁ := z.fst k.castSucc)
        (u₂ := z_bar.fst k.castSucc) EventuallyEq.rfl EventuallyEq.rfl] with ω hω hdxk'
      let yω := (bsdeCondExp ℱ P z_bar.snd k : Lp (Vec n) 2 P) ω
      let zω := (bsdeCondCov ℱ P hw z_bar.snd k : Lp (Vec n) 2 P) ω
      let θ₁ : Tri n := ((z.fst k.castSucc : Lp (Vec n) 2 P) ω, yω, zω)
      let θ₂ : Tri n := ((z_bar.fst k.castSucc : Lp (Vec n) 2 P) ω, yω, zω)
      have htri : tripleNorm (θ₁ - θ₂) =
          ‖((dx k.castSucc : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω‖ := by
        simp [θ₁, θ₂, tripleNorm_def, sub_self, Real.sqrt_sq (norm_nonneg _), hdxk']
      exact (hω θ₁ θ₂).1.trans_eq (by rw [htri])
    · filter_upwards [sliceL2_neg_ae (sliceL2_sub_ae
          (coeFn_bsdeDriverSliceL2 hf_fr k (bsdeCondExp ℱ P z_bar.snd k)
            (bsdeCondCov ℱ P hw z_bar.snd k))
          (coeFn_bsdeDriverSliceL2 hf_fr_bar k (bsdeCondExp ℱ P z_bar.snd k)
            (bsdeCondCov ℱ P hw z_bar.snd k))),
        hp2 ▸ sliceL2_sub_ae (u₁ := p.snd.snd.fst k) (u₂ := p_bar.snd.snd.fst k)
          EventuallyEq.rfl EventuallyEq.rfl] with ω hsub hpω
      rw [hsub, hpω]; simp only [homotopyF_apply, mul_zero, zero_smul, sub_zero]; module
  have hdy_le : ‖dy‖ ^ 2 ≤ Ky * (‖dx‖ ^ 2 + ‖dp‖ ^ 2) := by
    have hsum : ∑ k : Fin N, ‖bsdeDriverSliceL2 hf_fr k (bsdeCondExp ℱ P z_bar.snd k)
          (bsdeCondCov ℱ P hw z_bar.snd k) -
        bsdeDriverSliceL2 hf_fr_bar k (bsdeCondExp ℱ P z_bar.snd k)
          (bsdeCondCov ℱ P hw z_bar.snd k)‖ ^ 2 ≤
        2 * L ^ 2 * ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2 +
          2 * ∑ k : Fin N, ‖dp.snd.snd.fst k‖ ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ hf_k k).trans_eq
        (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum])
    have h1 := hbsde.trans (mul_le_mul_of_nonneg_left (add_le_add hξ_bd hsum) hCb.le)
    have hdx_nn : 0 ≤ ‖dx‖ ^ 2 := sq_nonneg _; have hdp_nn : 0 ≤ ‖dp‖ ^ 2 := sq_nonneg _
    calc ‖dy‖ ^ 2 ≤ Cb * (2 * L ^ 2 * (‖dx (Fin.last N)‖ ^ 2 + ∑ k : Fin N, ‖dx k.castSucc‖ ^ 2) +
          2 * (‖dp.snd.fst‖ ^ 2 + ∑ k : Fin N, ‖dp.snd.snd.fst k‖ ^ 2)) := by linarith
      _ ≤ Cb * (2 * L ^ 2 * ‖dx‖ ^ 2 + 2 * ‖dp‖ ^ 2) := by
          rw [dx_castSucc_sq_eq dx]; gcongr; exact dp_backward_sq_le dp
      _ ≤ Cb * (max 2 (2 * L ^ 2) * ‖dx‖ ^ 2 + max 2 (2 * L ^ 2) * ‖dp‖ ^ 2) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = Ky * (‖dx‖ ^ 2 + ‖dp‖ ^ 2) := by simp only [Ky]; ring
  have hcomb : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 ≤ (Kx + Ky * (1 + Kx)) * ‖dp‖ ^ 2 +
      (1 + Ky) * Kx * (‖euclMul M (sliceZeroIso ℱ P (dy 0))‖ ^ 2 +
        ∑ k : Fin N, ‖Q k‖ ^ 2) := by
    have h1 : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 ≤ (1 + Ky) * ‖dx‖ ^ 2 + Ky * ‖dp‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hdx_le (by positivity : 0 ≤ 1 + Ky); linarith
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact young_close_estimate hw hμ (by positivity) (by positivity) dp dx dy hcomb hpair

private lemma case2_sub_sq_le [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ 0 ν M G A B C) (hν : 0 < ν) :
    ∃ K > 0, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (p p_bar : PerturbationSpace ℱ P n)
      (z z_bar : CoupledPathL2 ℱ P n),
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ 0 ν M G A B C α p z.fst z.snd →
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ 0 ν M G A B C α p_bar z_bar.fst z_bar.snd →
      ‖z - z_bar‖ ^ 2 ≤ K * ‖p - p_bar‖ ^ 2 := by
  have hdm' := hdm; rw [isDominationMonotone_iff] at hdm
  rcases hdm with ⟨hG, hA, hB, hC, _, _, hνdom, _, _, _⟩
  obtain ⟨CG, _, hbG⟩ := exists_ae_frobeniusNorm_le_of_terminal hG
  obtain ⟨CA, _, hbA⟩ := exists_ae_frobeniusNorm_le_of_adapted hA
  have hG' := (isTerminalEssBounded_iff ℱ P G).mp hG
  have hA' := (isAdaptedEssBounded_iff ℱ P A).mp hA
  have hB' := (isAdaptedEssBounded_iff ℱ P B).mp hB
  have hC' := (isAdaptedEssBounded_iff ℱ P C).mp hC
  have hGm := hG'.1; have hGL := hG'.2
  have hAm := fun k ↦ (hA' k).1; have hAL := fun k ↦ (hA' k).2
  have hBm := fun k ↦ (hB' k).1; have hBL := fun k ↦ (hB' k).2
  have hCm := fun k ↦ (hC' k).1; have hCL := fun k ↦ (hC' k).2
  have hcoeff' := (isFBSDECoeff_iff _ _ _ _ _ _ _ _).mp hcoeff
  have hL := hcoeff'.1; have hΛL := hcoeff'.2.2.2.2.2.1; have hgL := hcoeff'.2.2.2.2.2.2.2
  let Cs := sdeEstimateConst N L; let Cb := bsdeEstimateConst N L
  have hCs := sdeEstimateConst_pos N L; have hCb := bsdeEstimateConst_pos N L
  let cG := 2 * (1 / ν + ν * CG) ^ 2; let cA := 2 * (1 / ν + ν * CA) ^ 2
  let Ky : ℝ := Cb * max 2 (max cG cA); let Kx : ℝ := Cs * max 3 (12 * L ^ 2)
  let K0 : ℝ := Ky + Kx * (1 + Ky) + ((1 + Kx) * Ky) / ν
  refine ⟨2 * K0 * (1 + K0), by positivity, fun α ⟨hα0, hα1⟩ p p_bar z z_bar hz hz_bar ↦ ?_⟩
  let dx := z.fst - z_bar.fst; let dy := z.snd - z_bar.snd; let dp := p - p_bar
  let dy' := fun k ↦ bsdeCondExp ℱ P dy k; let dz' := fun k ↦ bsdeCondCov ℱ P hw dy k
  have hpair :=
    pairing_ineq_of_perturbed hw hcoeff hdm' hα0 hz hz_bar hGm hGL hAm hAL hBm hBL hCm hCL
  simp only [zero_mul, add_zero] at hpair; rw [← mul_add] at hpair
  have hb_fr := frozen_sde_lipschitz 0 hcoeff hBm hBL hCm hCL hα0 hα1 z.snd p hw
  have hb_fr_bar := frozen_sde_lipschitz 0 hcoeff hBm hBL hCm hCL hα0 hα1 z_bar.snd p_bar hw
  have hsde :=
    sde_solution_sub_sq_le hw hb_fr hb_fr_bar (frozen_sde_sol hw hz) (frozen_sde_sol hw hz_bar)
  have hη_bd : ‖(homotopyΛ 0 M Λ α (sliceZeroIso ℱ P (z.snd 0)) + p.fst) -
      (homotopyΛ 0 M Λ α (sliceZeroIso ℱ P (z_bar.snd 0)) + p_bar.fst)‖ ^ 2 ≤
      2 * L ^ 2 * ‖dy 0‖ ^ 2 + 2 * ‖dp.fst‖ ^ 2 := by
    have hdy0 : sliceZeroIso ℱ P (dy 0) =
        sliceZeroIso ℱ P (z.snd 0) - sliceZeroIso ℱ P (z_bar.snd 0) := map_sub _ _ _
    have heq : (homotopyΛ 0 M Λ α (sliceZeroIso ℱ P (z.snd 0)) + p.fst) -
        (homotopyΛ 0 M Λ α (sliceZeroIso ℱ P (z_bar.snd 0)) + p_bar.fst) =
        α • (Λ (sliceZeroIso ℱ P (z.snd 0)) - Λ (sliceZeroIso ℱ P (z_bar.snd 0))) + dp.fst := by
      simp only [dp, WithLp.sub_fst, homotopyΛ_apply, mul_zero, zero_smul, sub_zero]; module
    have hΛ := hΛL (sliceZeroIso ℱ P (z.snd 0)) (sliceZeroIso ℱ P (z_bar.snd 0))
    rw [← hdy0, LinearIsometryEquiv.norm_map] at hΛ
    have hle := heq ▸ homotopy_lip_norm_le hα0 hα1 hΛ
    have hsq : ‖(homotopyΛ 0 M Λ α (sliceZeroIso ℱ P (z.snd 0)) + p.fst) -
        (homotopyΛ 0 M Λ α (sliceZeroIso ℱ P (z_bar.snd 0)) + p_bar.fst)‖ ^ 2 ≤
        2 * ((L * ‖dy 0‖) ^ 2 + ‖dp.fst‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, sq_nonneg (L * ‖dy 0‖ - ‖dp.fst‖)]
    linarith
  have hb_k : ∀ k : Fin N, ‖sdeDriftSliceL2 hb_fr k (z_bar.fst k.castSucc) -
      sdeDriftSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 ≤
      3 * L ^ 2 * ‖dy' k‖ ^ 2 + 3 * L ^ 2 * ‖dz' k‖ ^ 2 + 3 * ‖dp.snd.snd.snd.fst k‖ ^ 2 :=
    fun k ↦ by
      have hp3 : dp.snd.snd.snd.fst k = p.snd.snd.snd.fst k - p_bar.snd.snd.snd.fst k := rfl
      rw [hp3]
      refine frozen_sde_lip_step_sq_le hα0 hα1 hL.le _ _ _ _ (z_bar.fst k.castSucc)
        (bsdeCondExp ℱ P z.snd k) (bsdeCondCov ℱ P hw z.snd k) (bsdeCondExp ℱ P z_bar.snd k)
        (bsdeCondCov ℱ P hw z_bar.snd k) (dy' k) (dz' k) (coeFn_bsdeCondExp_sub z.snd z_bar.snd k)
        (coeFn_bsdeCondCov_sub hw z.snd z_bar.snd k)
        ((hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.1)
        ((coeFn_sdeDriftSliceL2 hb_fr k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
          simpa [homotopyB_apply] using h)
        ((coeFn_sdeDriftSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
          simpa [homotopyB_apply] using h)
  have hσ_k : ∀ k : Fin N, ‖sdeDiffSliceL2 hb_fr k (z_bar.fst k.castSucc) -
      sdeDiffSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 ≤
      3 * L ^ 2 * ‖dy' k‖ ^ 2 + 3 * L ^ 2 * ‖dz' k‖ ^ 2 + 3 * ‖dp.snd.snd.snd.snd k‖ ^ 2 :=
    fun k ↦ by
      have hp4 : dp.snd.snd.snd.snd k = p.snd.snd.snd.snd k - p_bar.snd.snd.snd.snd k := rfl
      rw [hp4]
      refine frozen_sde_lip_step_sq_le hα0 hα1 hL.le _ _ _ _ (z_bar.fst k.castSucc)
        (bsdeCondExp ℱ P z.snd k) (bsdeCondCov ℱ P hw z.snd k) (bsdeCondExp ℱ P z_bar.snd k)
        (bsdeCondCov ℱ P hw z_bar.snd k) (dy' k) (dz' k) (coeFn_bsdeCondExp_sub z.snd z_bar.snd k)
        (coeFn_bsdeCondCov_sub hw z.snd z_bar.snd k)
        ((hgL k).mono fun _ hω θ θ_bar ↦ (hω θ θ_bar).2.2)
        ((coeFn_sdeDiffSliceL2 hb_fr k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
          simpa [homotopySigma_apply] using h)
        ((coeFn_sdeDiffSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)).mono fun ω h ↦ by
          simpa [homotopySigma_apply] using h)
  have hdx_le : ‖dx‖ ^ 2 ≤ Kx * (‖dy‖ ^ 2 + ‖dp‖ ^ 2) := by
    have hk : ∀ k : Fin N, ‖sdeDriftSliceL2 hb_fr k (z_bar.fst k.castSucc) -
          sdeDriftSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 +
        ‖sdeDiffSliceL2 hb_fr k (z_bar.fst k.castSucc) -
          sdeDiffSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 ≤
        12 * L ^ 2 * ‖dy k.succ‖ ^ 2 +
          3 * (‖dp.snd.snd.snd.fst k‖ ^ 2 + ‖dp.snd.snd.snd.snd k‖ ^ 2) := fun k ↦ by
      have hce : ‖dy' k‖ ^ 2 ≤ ‖dy k.succ‖ ^ 2 := by
        dsimp only [dy']; rw [bsdeCondExp_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_condExpStepL2_le ℱ P k (dy k.succ)) 2
      have hcov : ‖dz' k‖ ^ 2 ≤ ‖dy k.succ‖ ^ 2 := by
        dsimp only [dz']; rw [bsdeCondCov_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mdsCondCovStepL2_le ℱ P hw k (dy k.succ)) 2
      have := mul_le_mul_of_nonneg_left (add_le_add hce hcov) (by positivity : 0 ≤ 6 * L ^ 2)
      linarith [hb_k k, hσ_k k]
    have hsum : ∑ k : Fin N, (‖sdeDriftSliceL2 hb_fr k (z_bar.fst k.castSucc) -
            sdeDriftSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2 +
          ‖sdeDiffSliceL2 hb_fr k (z_bar.fst k.castSucc) -
            sdeDiffSliceL2 hb_fr_bar k (z_bar.fst k.castSucc)‖ ^ 2) ≤
        12 * L ^ 2 * ∑ k : Fin N, ‖dy k.succ‖ ^ 2 + 3 * (∑ k : Fin N, ‖dp.snd.snd.snd.fst k‖ ^ 2 +
          ∑ k : Fin N, ‖dp.snd.snd.snd.snd k‖ ^ 2) :=
      (Finset.sum_le_sum fun k _ ↦ hk k).trans_eq
        (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum])
    have h1 := hsde.trans (mul_le_mul_of_nonneg_left (add_le_add hη_bd hsum) hCs.le)
    have hdp_ge := dp_forward_sq_le dp
    have h2L : 2 * L ^ 2 ≤ 12 * L ^ 2 := by nlinarith
    have h23 : (2 : ℝ) * ‖dp.fst‖ ^ 2 ≤ 3 * ‖dp.fst‖ ^ 2 := by nlinarith [sq_nonneg ‖dp.fst‖]
    have h0_nn : 0 ≤ ‖dy 0‖ ^ 2 := sq_nonneg _
    have hdx_b : ‖dx‖ ^ 2 ≤ Cs * (12 * L ^ 2 * (‖dy 0‖ ^ 2 + ∑ k : Fin N, ‖dy k.succ‖ ^ 2) +
        3 * (‖dp.fst‖ ^ 2 + (∑ k : Fin N, ‖dp.snd.snd.snd.fst k‖ ^ 2 +
          ∑ k : Fin N, ‖dp.snd.snd.snd.snd k‖ ^ 2))) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCs.le)
      have h2L' : 2 * L ^ 2 * ‖dy 0‖ ^ 2 ≤ 12 * L ^ 2 * ‖dy 0‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2L h0_nn
      linarith
    have hdy_nn : 0 ≤ ‖dy‖ ^ 2 := sq_nonneg _; have hdp_nn : 0 ≤ ‖dp‖ ^ 2 := sq_nonneg _
    calc ‖dx‖ ^ 2 ≤ Cs * (12 * L ^ 2 * ‖dy‖ ^ 2 + 3 * ‖dp‖ ^ 2) := by
          rw [dy_succ_sq_eq dy] at hdx_b; exact hdx_b.trans (by gcongr)
      _ ≤ Cs * (max 3 (12 * L ^ 2) * ‖dy‖ ^ 2 + max 3 (12 * L ^ 2) * ‖dp‖ ^ 2) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ = Kx * (‖dy‖ ^ 2 + ‖dp‖ ^ 2) := by simp only [Kx]; ring
  have hf_fr := frozen_bsde_lipschitz ν hcoeff hAm hAL hα0 hα1 z.fst p
  have hf_fr_bar := frozen_bsde_lipschitz ν hcoeff hAm hAL hα0 hα1 z_bar.fst p_bar
  have hbsde := bsde_solution_sub_sq_le hw hf_fr hf_fr_bar
    (frozen_bsde_sol hcoeff hGm hGL hz) (frozen_bsde_sol hcoeff hGm hGL hz_bar)
  let Gx := sliceL2EuclMul hGm hGL (dx (Fin.last N))
  have hG_ae : ((Gx : Lp (Vec m_tilde) 2 P) : Ω → Vec m_tilde) =ᵐ[P] fun ω ↦
      euclMul (G ω) ((z.fst (Fin.last N) : Lp (Vec n) 2 P) ω -
        (z_bar.fst (Fin.last N) : Lp (Vec n) 2 P) ω) := by
    have hdxN : dx (Fin.last N) = z.fst (Fin.last N) - z_bar.fst (Fin.last N) := rfl
    filter_upwards [coeFn_sliceL2EuclMul hGm hGL (dx (Fin.last N)),
      hdxN ▸ sliceL2_sub_ae (u₁ := z.fst (Fin.last N)) (u₂ := z_bar.fst (Fin.last N))
        EventuallyEq.rfl EventuallyEq.rfl] with ω h1 h2; rw [h1, h2]
  have hξ_bd : ‖(α • terminalPhiSliceL2 hcoeff (z.fst (Fin.last N)) +
        ((1 - α) * ν) • sliceL2EuclMul (aesm_transpose hGm)
          (memLp_top_transpose hGm hGL) (sliceL2EuclMul hGm hGL (z.fst (Fin.last N))) +
        p.snd.fst) -
      (α • terminalPhiSliceL2 hcoeff (z_bar.fst (Fin.last N)) +
        ((1 - α) * ν) • sliceL2EuclMul (aesm_transpose hGm)
          (memLp_top_transpose hGm hGL) (sliceL2EuclMul hGm hGL (z_bar.fst (Fin.last N))) +
        p_bar.snd.fst)‖ ^ 2 ≤ cG * ‖Gx‖ ^ 2 + 2 * ‖dp.snd.fst‖ ^ 2 := by
    refine sliceL2_homotopy_dom_sq_le hα0 hα1 hν 1 (by norm_num)
      (fun ω ↦ Φ ω ((z.fst (Fin.last N) : Lp _ 2 P) ω) -
        Φ ω ((z_bar.fst (Fin.last N) : Lp _ 2 P) ω)) _ dp.snd.fst Gx
      (by filter_upwards [(hνdom hν).1, hG_ae] with ω hΦω hGdx; rw [hGdx]; exact hΦω _ _) hbG ?_
    have hs1 := sliceL2_add_ae (u₂ := p.snd.fst) (sliceL2_add_ae
      (sliceL2_smul_ae α (coeFn_terminalPhiSliceL2 hcoeff (z.fst (Fin.last N))))
      (sliceL2_smul_ae ((1 - α) * ν) (coeFn_sliceL2EuclMul (aesm_transpose hGm)
        (memLp_top_transpose hGm hGL) (sliceL2EuclMul hGm hGL (z.fst (Fin.last N))))))
      EventuallyEq.rfl
    have hs2 := sliceL2_add_ae (u₂ := p_bar.snd.fst) (sliceL2_add_ae
      (sliceL2_smul_ae α (coeFn_terminalPhiSliceL2 hcoeff (z_bar.fst (Fin.last N))))
      (sliceL2_smul_ae ((1 - α) * ν) (coeFn_sliceL2EuclMul (aesm_transpose hGm)
        (memLp_top_transpose hGm hGL) (sliceL2EuclMul hGm hGL (z_bar.fst (Fin.last N))))))
      EventuallyEq.rfl
    have hp1 : dp.snd.fst = p.snd.fst - p_bar.snd.fst := rfl
    filter_upwards [sliceL2_sub_ae hs1 hs2, hG_ae,
      coeFn_sliceL2EuclMul hGm hGL (z.fst (Fin.last N)),
      coeFn_sliceL2EuclMul hGm hGL (z_bar.fst (Fin.last N)),
      hp1 ▸ sliceL2_sub_ae (u₁ := p.snd.fst) (u₂ := p_bar.snd.fst)
        EventuallyEq.rfl EventuallyEq.rfl] with ω hsub hGdx hGz hGzb hpω
    rw [hsub, hGz, hGzb, hpω, hGdx]; simp only [euclMul_sub_right, one_smul]; module
  have hf_k : ∀ k : Fin N, ‖bsdeDriverSliceL2 hf_fr k (bsdeCondExp ℱ P z_bar.snd k)
        (bsdeCondCov ℱ P hw z_bar.snd k) -
      bsdeDriverSliceL2 hf_fr_bar k (bsdeCondExp ℱ P z_bar.snd k)
        (bsdeCondCov ℱ P hw z_bar.snd k)‖ ^ 2 ≤
      cA * ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2 +
        2 * ‖dp.snd.snd.fst k‖ ^ 2 := fun k ↦ by
    let Ax := sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)
    have hAdx : ((Ax : Lp (Vec m) 2 P) : Ω → Vec m) =ᵐ[P] fun ω ↦
        euclMul (A k ω) ((z.fst k.castSucc : Lp (Vec n) 2 P) ω -
          (z_bar.fst k.castSucc : Lp (Vec n) 2 P) ω) := by
      have hdxk : dx k.castSucc = z.fst k.castSucc - z_bar.fst k.castSucc := rfl
      filter_upwards [coeFn_sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc),
        hdxk ▸ sliceL2_sub_ae (u₁ := z.fst k.castSucc) (u₂ := z_bar.fst k.castSucc)
          EventuallyEq.rfl EventuallyEq.rfl] with ω h1 h2; rw [h1, h2]
    rw [← norm_neg]
    refine sliceL2_homotopy_dom_sq_le hα0 hα1 hν (-1) (by norm_num)
      (fun ω ↦ f k ω ((z.fst k.castSucc : Lp _ 2 P) ω)
          ((bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω)
          ((bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω) -
        f k ω ((z_bar.fst k.castSucc : Lp _ 2 P) ω)
          ((bsdeCondExp ℱ P z_bar.snd k : Lp _ 2 P) ω)
          ((bsdeCondCov ℱ P hw z_bar.snd k : Lp _ 2 P) ω))
      _ (dp.snd.snd.fst k) Ax
      (by filter_upwards [(hνdom hν).2 k, hAdx] with ω hω hAdxω; rw [hAdxω]; exact hω _ _ _ _)
      (hbA k) ?_
    have hp2 : dp.snd.snd.fst k = p.snd.snd.fst k - p_bar.snd.snd.fst k := rfl
    filter_upwards [sliceL2_neg_ae (sliceL2_sub_ae
          (coeFn_bsdeDriverSliceL2 hf_fr k (bsdeCondExp ℱ P z_bar.snd k)
            (bsdeCondCov ℱ P hw z_bar.snd k))
          (coeFn_bsdeDriverSliceL2 hf_fr_bar k (bsdeCondExp ℱ P z_bar.snd k)
            (bsdeCondCov ℱ P hw z_bar.snd k))),
        hAdx, hp2 ▸ sliceL2_sub_ae (u₁ := p.snd.snd.fst k) (u₂ := p_bar.snd.snd.fst k)
          EventuallyEq.rfl EventuallyEq.rfl] with ω hsub hAdxω hpω
    rw [hsub, hpω, hAdxω]
    simp only [homotopyF_apply, euclMul_mul, euclMul_sub_right, neg_smul, one_smul]; module
  have hdy_le : ‖dy‖ ^ 2 ≤ Ky * (‖dp‖ ^ 2 + ‖Gx‖ ^ 2 +
      ∑ k : Fin N, ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hf_k k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hdp_ge := dp_backward_sq_le dp
    have hdp_nn : 0 ≤ ‖dp.snd.fst‖ ^ 2 + ∑ k : Fin N, ‖dp.snd.snd.fst k‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcG : cG ≤ max 2 (max cG cA) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hcA : cA ≤ max 2 (max cG cA) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : (2 : ℝ) ≤ max 2 (max cG cA) := le_max_left _ _
    have hG_nn : 0 ≤ ‖Gx‖ ^ 2 := sq_nonneg _
    have hA_nn : 0 ≤ ∑ k : Fin N, ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := hbsde.trans (mul_le_mul_of_nonneg_left (add_le_add hξ_bd hsum) hCb.le)
    calc ‖dy‖ ^ 2 ≤ Cb * (2 * (‖dp.snd.fst‖ ^ 2 + ∑ k : Fin N, ‖dp.snd.snd.fst k‖ ^ 2) +
          cG * ‖Gx‖ ^ 2 +
          cA * ∑ k : Fin N, ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2) := by linarith
      _ ≤ Cb * (max 2 (max cG cA) * ‖dp‖ ^ 2 + max 2 (max cG cA) * ‖Gx‖ ^ 2 +
          max 2 (max cG cA) *
            ∑ k : Fin N, ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2) := by gcongr
      _ = Ky * (‖dp‖ ^ 2 + ‖Gx‖ ^ 2 +
          ∑ k : Fin N, ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2) := by
          simp only [Ky]; ring
  have hcomb : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 ≤ (Ky + Kx * (1 + Ky)) * ‖dp‖ ^ 2 +
      (1 + Kx) * Ky * (‖Gx‖ ^ 2 +
        ∑ k : Fin N, ‖sliceL2EuclMul (hAm k) (hAL k) (dx k.castSucc)‖ ^ 2) := by
    have h1 : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 ≤ (1 + Kx) * ‖dy‖ ^ 2 + Kx * ‖dp‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hdy_le (by positivity : 0 ≤ 1 + Kx); linarith
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact young_close_estimate hw hν (by positivity) (by positivity) dp dx dy hcomb hpair

/-- Uniform $L^2$ a priori stability estimate for perturbed homotopy FBS$\Delta$Es (`lem:3.2`,
`eq:3.11`–`eq:3.12`) for all $\alpha \in [0, 1]$. -/
theorem perturbedFBSDESolution_sub_sq_le [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    ∃ K > 0, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (p p_bar : PerturbationSpace ℱ P n)
      (z z_bar : CoupledPathL2 ℱ P n),
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p z.fst z.snd →
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p_bar z_bar.fst z_bar.snd →
      ‖z - z_bar‖ ^ 2 ≤ K * ‖p - p_bar‖ ^ 2 := by
  have hdm' := hdm; rw [isDominationMonotone_iff] at hdm
  rcases hdm.2.2.2.2.1 with ⟨hμ, rfl⟩ | ⟨rfl, hν⟩
  · exact case1_sub_sq_le hw hcoeff hdm' hμ
  · exact case2_sub_sq_le hw hcoeff hdm' hν

/-- Bochner-integral uniform $L^2$ a priori stability estimate (`lem:3.2`, `eq:3.11`–`eq:3.12`)
for all $\alpha \in [0, 1]$. -/
theorem perturbedFBSDESolution_sub_sq_integral_le [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {Λ : Vec n → Vec n} {Φ : Ω → Vec n → Vec n}
    {f b σ : Fin N → Ω → Vec n → Vec n → Vec n → Vec n} {L μ ν : ℝ}
    {M : Matrix (Fin m_bar) (Fin n) ℝ} {G : Ω → Matrix (Fin m_tilde) (Fin n) ℝ}
    {A B C : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hcoeff : IsFBSDECoeff ℱ P Λ Φ f b σ L)
    (hdm : IsDominationMonotone ℱ P Λ Φ f b σ μ ν M G A B C) :
    ∃ K > 0, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (p p_bar : PerturbationSpace ℱ P n)
      (z z_bar : CoupledPathL2 ℱ P n),
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p z.fst z.snd →
      IsPerturbedFBSDESolution ℱ P w Λ Φ f b σ μ ν M G A B C α p_bar z_bar.fst z_bar.snd →
      ∫ ω, (∑ k : Fin (N + 1), ‖(z.fst k : Lp (Vec n) 2 P) ω -
          (z_bar.fst k : Lp (Vec n) 2 P) ω‖ ^ 2 +
        ∑ k : Fin (N + 1), ‖(z.snd k : Lp (Vec n) 2 P) ω -
          (z_bar.snd k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P ≤
        K * (‖p.fst - p_bar.fst‖ ^ 2 +
          ∫ ω, ‖(p.snd.fst : Lp (Vec n) 2 P) ω - (p_bar.snd.fst : Lp (Vec n) 2 P) ω‖ ^ 2 ∂P +
          ∫ ω, (∑ k : Fin N, ‖(p.snd.snd.fst k : Lp (Vec n) 2 P) ω -
              (p_bar.snd.snd.fst k : Lp (Vec n) 2 P) ω‖ ^ 2 +
            ∑ k : Fin N, ‖(p.snd.snd.snd.fst k : Lp (Vec n) 2 P) ω -
              (p_bar.snd.snd.snd.fst k : Lp (Vec n) 2 P) ω‖ ^ 2 +
            ∑ k : Fin N, ‖(p.snd.snd.snd.snd k : Lp (Vec n) 2 P) ω -
              (p_bar.snd.snd.snd.snd k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P) := by
  obtain ⟨K, hK, hle⟩ := perturbedFBSDESolution_sub_sq_le hw hcoeff hdm
  refine ⟨K, hK, fun α hα p p_bar z z_bar hz hzb ↦ ?_⟩
  have hsub : ∀ {j : Fin (N + 1)} (u v : SliceL2 ℱ P j (Vec n)),
      (((u - v : SliceL2 ℱ P j (Vec n)) : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P]
        fun ω ↦ (u : Lp (Vec n) 2 P) ω - (v : Lp (Vec n) 2 P) ω := fun _ _ ↦
    sliceL2_sub_ae EventuallyEq.rfl EventuallyEq.rfl
  have hz_eq : ‖z - z_bar‖ ^ 2 = ∫ ω, (∑ k : Fin (N + 1), ‖(z.fst k : Lp (Vec n) 2 P) ω -
      (z_bar.fst k : Lp (Vec n) 2 P) ω‖ ^ 2 +
    ∑ k : Fin (N + 1), ‖(z.snd k : Lp (Vec n) 2 P) ω -
      (z_bar.snd k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P := by
    rw [norm_coupledPathL2_sq_eq_integral (z - z_bar)]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun k ↦ hsub (z.fst k) (z_bar.fst k),
      ae_all_iff.mpr fun k ↦ hsub (z.snd k) (z_bar.snd k)] with ω hx hy
    simp only [WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply]; simp_rw [hx, hy]
  have hp_eq : ‖p - p_bar‖ ^ 2 = ‖p.fst - p_bar.fst‖ ^ 2 +
      ∫ ω, ‖(p.snd.fst : Lp (Vec n) 2 P) ω - (p_bar.snd.fst : Lp (Vec n) 2 P) ω‖ ^ 2 ∂P +
      ∫ ω, (∑ k : Fin N, ‖(p.snd.snd.fst k : Lp (Vec n) 2 P) ω -
          (p_bar.snd.snd.fst k : Lp (Vec n) 2 P) ω‖ ^ 2 +
        ∑ k : Fin N, ‖(p.snd.snd.snd.fst k : Lp (Vec n) 2 P) ω -
          (p_bar.snd.snd.snd.fst k : Lp (Vec n) 2 P) ω‖ ^ 2 +
        ∑ k : Fin N, ‖(p.snd.snd.snd.snd k : Lp (Vec n) 2 P) ω -
          (p_bar.snd.snd.snd.snd k : Lp (Vec n) 2 P) ω‖ ^ 2) ∂P := by
    rw [norm_perturbationSpace_sq (p - p_bar), norm_sliceL2_sq ((p - p_bar).snd.fst),
      norm_driverTupleL2_sq_eq_integral ((p - p_bar).snd.snd), add_assoc, add_assoc]
    simp only [WithLp.sub_fst, WithLp.sub_snd]
    refine congrArg (‖p.fst - p_bar.fst‖ ^ 2 + ·) (congrArg₂ (· + ·)
      (integral_congr_ae ((hsub p.snd.fst p_bar.snd.fst).mono fun ω h ↦ by dsimp only; rw [h]))
      (integral_congr_ae ?_))
    filter_upwards [ae_all_iff.mpr fun k ↦ hsub (p.snd.snd.fst k) (p_bar.snd.snd.fst k),
      ae_all_iff.mpr fun k ↦ hsub (p.snd.snd.snd.fst k) (p_bar.snd.snd.snd.fst k),
      ae_all_iff.mpr fun k ↦ hsub (p.snd.snd.snd.snd k) (p_bar.snd.snd.snd.snd k)]
      with ω h1 h2 h3
    simp only [PiLp.sub_apply]; simp_rw [h1, h2, h3]
  rw [← hz_eq, ← hp_eq]; exact hle α hα p p_bar z z_bar hz hzb
end APrioriEstimate

end Papers.arxiv_2410_01749
