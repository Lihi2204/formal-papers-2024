module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v2), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01100.CircularEstimator
public import Papers.arxiv_2404_01100.FiniteSampleETFE

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Uniform $\mathcal{H}_\infty$ Guarantees Over All Frequencies

Formalizes the $2\pi$-periodic $\mathcal{H}_\infty$ supremum norm characterization on $[0, 2\pi)$
and `BddAbove` guards, the uniform $\mathcal{H}_\infty$ finite-sample error bound for the circular
piecewise-constant ETFE (`naiveEstimator`) under grid resolution scaling $M = c_1 N^{1/3}$, and a
genuine multi-input multi-output infinite-impulse-response colored-noise inhabitation witness
jointly satisfying every standing assumption of the paper under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.01100».hinfNorm_eq_sSup_Ico`,
  `Papers.«arxiv-2404.01100».bddAbove_norm_freqResp_sub_naiveEstimator`,
  `Papers.«arxiv-2404.01100».norm_freqResp_sub_naiveEstimator_le_hinfNorm`.
* `Papers.«arxiv-2404.01100».hinfGuaranteeBound`,
  `Papers.«arxiv-2404.01100».hinfGuaranteeBound_def`,
  `Papers.«arxiv-2404.01100».hinfGuaranteeBound_pos`,
  `Papers.«arxiv-2404.01100».hinfNorm_le_hinfGuaranteeBound_of_grid`,
  `Papers.«arxiv-2404.01100».sup_norm_guarantees_tail`,
  `Papers.«arxiv-2404.01100».sup_norm_guarantees`.
* `Papers.«arxiv-2404.01100».intendedDomain_jointly_satisfiable`.

## Source correspondence

From `arXiv:2404.01100v2` (`sections/introduction.tex`, `sections/analysis.tex`,
`sections/appendix.tex`):

* `sections/introduction.tex:42`: `hinfNorm_eq_sSup_Ico`,
  `bddAbove_norm_freqResp_sub_naiveEstimator`, `norm_freqResp_sub_naiveEstimator_le_hinfNorm`.
* `\label{thm:sup_norm_guarantees}`, `\label{eq:sup_norm_guarantees}`,
  `sections/appendix.tex:286-290`: `hinfGuaranteeBound`,
  `hinfNorm_le_hinfGuaranteeBound_of_grid`, `sup_norm_guarantees_tail`, `sup_norm_guarantees`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace Papers.arxiv_2404_01100

/-! ### 1. $2\pi$-Periodic $\mathcal{H}_\infty$ Norm API and `BddAbove` Guards -/

section HinfNormAPI

private lemma periodic_add_nat_mul_two_pi {d_y d_u : ℕ}
    {F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ}
    (hper : ∀ θ : ℝ, F (θ + 2 * Real.pi) = F θ) (θ : ℝ) :
    ∀ k : ℕ, F (θ + 2 * Real.pi * (k : ℝ)) = F θ
  | 0 => by simp
  | k + 1 => by
    have hstep : θ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) =
        (θ + 2 * Real.pi * (k : ℝ)) + 2 * Real.pi := by push_cast; ring
    rw [hstep, hper, periodic_add_nat_mul_two_pi hper θ k]

private lemma periodic_add_int_mul_two_pi {d_y d_u : ℕ}
    {F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ}
    (hper : ∀ θ : ℝ, F (θ + 2 * Real.pi) = F θ) (θ : ℝ) (m : ℤ) :
    F (θ + 2 * Real.pi * (m : ℝ)) = F θ := by
  cases m with
  | ofNat k => simpa using periodic_add_nat_mul_two_pi hper θ k
  | negSucc k =>
    have hshift : (θ + 2 * Real.pi * ((Int.negSucc k : ℤ) : ℝ)) +
        2 * Real.pi * ((k + 1 : ℕ) : ℝ) = θ := by push_cast; ring
    calc F (θ + 2 * Real.pi * ((Int.negSucc k : ℤ) : ℝ))
        = F ((θ + 2 * Real.pi * ((Int.negSucc k : ℤ) : ℝ)) +
            2 * Real.pi * ((k + 1 : ℕ) : ℝ)) :=
          (periodic_add_nat_mul_two_pi hper _ (k + 1)).symm
      _ = F θ := by rw [hshift]

/-- For any $2\pi$-periodic matrix-valued function $F$, `hinfNorm F` coincides with the supremum of
$\|F(\theta)\|_{\mathrm{op}}$ over the fundamental interval $[0, 2\pi)$. -/
theorem hinfNorm_eq_sSup_Ico {d_y d_u : ℕ}
    {F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ}
    (hper : ∀ θ : ℝ, F (θ + 2 * Real.pi) = F θ) :
    hinfNorm F = sSup ((fun θ : ℝ ↦ ‖F θ‖) '' Set.Ico 0 (2 * Real.pi)) := by
  have hwrap : ∀ θ : ℝ, F (wrapAngle θ) = F θ := fun θ ↦ by
    rw [wrapAngle_def,
      show θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) =
        θ + 2 * Real.pi * ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℝ) by push_cast; ring]
    exact periodic_add_int_mul_two_pi hper θ (-⌊θ / (2 * Real.pi)⌋)
  have hrange : Set.range (fun θ : ℝ ↦ ‖F θ‖) =
      (fun θ : ℝ ↦ ‖F θ‖) '' Set.Ico 0 (2 * Real.pi) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨θ, rfl⟩
    exact ⟨wrapAngle θ, wrapAngle_mem_Ico θ, congrArg norm (hwrap θ)⟩
  rw [hinfNorm_def, iSup, hrange]

/-- Under strict stability of $g$ and $M > 0$, the frequency-wise error norm
$\theta \mapsto \|G(e^{j\theta}) - \hat{G}^N(e^{j\theta})\|_{\mathrm{op}}$ is bounded above on
$\mathbb{R}$. -/
theorem bddAbove_norm_freqResp_sub_naiveEstimator {d_y d_u M N : ℕ} [NeZero M]
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (y : Fin d_u → ℤ → Fin d_y → ℝ) :
    BddAbove (Set.range fun θ : ℝ ↦ ‖freqResp g θ - naiveEstimator u y M N θ‖) := by
  refine ⟨(∑' s : ℕ, ‖g s‖) + ∑ l : Fin M, ‖etfe u y N (l.val * (N / M))‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  calc ‖freqResp g θ - naiveEstimator u y M N θ‖
      ≤ ‖freqResp g θ‖ + ‖naiveEstimator u y M N θ‖ := norm_sub_le _ _
    _ ≤ (∑' s : ℕ, ‖g s‖) + ∑ l : Fin M, ‖etfe u y N (l.val * (N / M))‖ := by
        refine add_le_add (norm_freqResp_le (summable_l2_opNorm_of_isStrictlyStable hg) θ) ?_
        rw [naiveEstimator_def]
        exact Finset.single_le_sum (f := fun l : Fin M ↦ ‖etfe u y N (l.val * (N / M))‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (circularGridIndex M θ))

/-- Pointwise bound $\|G(e^{j\theta}) - \hat{G}^N(e^{j\theta})\|_{\mathrm{op}} \le
\|G - \hat{G}^N\|_{\mathcal{H}_\infty}$ at every real frequency $\theta \in \mathbb{R}$ when $g$
is strictly stable and $M > 0$. -/
theorem norm_freqResp_sub_naiveEstimator_le_hinfNorm {d_y d_u M N : ℕ} [NeZero M]
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (y : Fin d_u → ℤ → Fin d_y → ℝ) (θ : ℝ) :
    ‖freqResp g θ - naiveEstimator u y M N θ‖ ≤
      hinfNorm (fun θ' ↦ freqResp g θ' - naiveEstimator u y M N θ') :=
  le_hinfNorm (bddAbove_norm_freqResp_sub_naiveEstimator hg u y) θ

end HinfNormAPI

/-! ### 2. Uniform $\mathcal{H}_\infty$ Finite-Sample Guarantees -/

section UniformGuarantee

/-- Uniform $\mathcal{H}_\infty$ estimation error bound under grid resolution scaling
$M = c_1 N^{1/3}$:
$$\pi c_1^{-1} N^{-1/3} \|G\|_\star + c_1^{1/2} N^{-5/6}
\frac{2 \|G\|_\star D_u \sqrt{d_u}}{\underline{\sigma}_u} + c_1^{1/2} c N^{-1/3}
\underline{\mathrm{SNR}}_N^{-1} \left(\sqrt{d_y} +
\frac{K^2}{\sigma_e^2} \sqrt{d_u + \log(N / \delta)}\right).$$ -/
noncomputable def hinfGuaranteeBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u]
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (D_u σ_e K c₁ : ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  Real.pi * c₁⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ)) * strictStabilityNorm g +
    c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 6 : ℝ)) *
      (2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / worstCaseSigma σ_u) +
    c₁ ^ (1 / 2 : ℝ) * etfeUniversalConst * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
      (worstCaseSNR P h e σ_u N)⁻¹ *
      (Real.sqrt (d_y : ℝ) +
        (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ)))

/-- Definitional unfolding of `hinfGuaranteeBound`. -/
theorem hinfGuaranteeBound_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_u d_y d_e M : ℕ} [NeZero d_u]
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    (h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ)
    (e : Fin d_u → ℤ → Fin d_e → Ω → ℝ)
    (D_u σ_e K c₁ : ℝ) (σ_u : Fin M → ℝ) (N : ℕ) (δ : ℝ) :
    hinfGuaranteeBound P g h e D_u σ_e K c₁ σ_u N δ =
      Real.pi * c₁⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ)) * strictStabilityNorm g +
        c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 6 : ℝ)) *
          (2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / worstCaseSigma σ_u) +
        c₁ ^ (1 / 2 : ℝ) * etfeUniversalConst * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
          (worstCaseSNR P h e σ_u N)⁻¹ *
          (Real.sqrt (d_y : ℝ) +
            (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ))) := by
  rfl

/-- Strict positivity of `hinfGuaranteeBound` when $c_1 > 0$, $\delta \in (0, 1)$, and $h \ne 0$. -/
theorem hinfGuaranteeBound_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u]
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu_bdd : IsBoundedInput u D_u)
    {σ_u : Fin M → ℝ} (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < hinfGuaranteeBound P g h e D_u σ_e K c₁ σ_u N δ := by
  obtain ⟨hDu, -⟩ := (isBoundedInput_iff u D_u).mp hu_bdd
  obtain ⟨hM, hMN, -, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu_exc
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hσe_pos : 0 < σ_e := he'.1
  have hK_pos : 0 < K := he'.2.1
  have hN : 0 < N := lt_trans hM hMN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdu_pos : (0 : ℝ) < (d_u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d_u))
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log ((N : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (hδ1.trans_le hN_ge_one))
  have hwc_sig : 0 < worstCaseSigma σ_u := worstCaseSigma_pos hM hσ
  have hwc_snr : 0 < worstCaseSNR P h e σ_u N := worstCaseSNR_pos_of_ne_zero hu_exc hh hh_ne he
  have hc_pos : 0 < etfeUniversalConst := etfeUniversalConst_pos
  have hg_nonneg : 0 ≤ strictStabilityNorm g := strictStabilityNorm_nonneg g
  rw [hinfGuaranteeBound_def]
  positivity

/-- Deterministic reduction from the on-grid ETFE bound `etfeGridBound` across all $\ell \in
\mathrm{Fin}\,M$ to the all-frequency $\mathcal{H}_\infty$ bound `hinfGuaranteeBound` under
resolution scaling $M = c_1 N^{1/3}$. -/
theorem hinfNorm_le_hinfGuaranteeBound_of_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u] [NeZero M]
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu_bdd : IsBoundedInput u D_u)
    {σ_u : Fin M → ℝ} (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hM_scale : (M : ℝ) = c₁ * (N : ℝ) ^ (1 / 3 : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) {ω : Ω}
    (hgrid : ∀ l : Fin M,
      ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
        etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖ ≤
        etfeGridBound P g h e D_u σ_e K σ_u N δ l) :
    hinfNorm (fun θ ↦
      freqResp g θ - naiveEstimator u (fun i t r ↦ observedOutput g u h e i t ω r) M N θ) ≤
      hinfGuaranteeBound P g h e D_u σ_e K c₁ σ_u N δ := by
  obtain ⟨hDu, -⟩ := (isBoundedInput_iff u D_u).mp hu_bdd
  obtain ⟨hM, hMN, hdvd, -, hσ, -⟩ := (isPeriodicExcitation_iff u M N σ_u).mp hu_exc
  have he' := (isSubgaussianNoise_iff P e σ_e K).mp he
  have hσe_pos : 0 < σ_e := he'.1
  have hK_pos : 0 < K := he'.2.1
  have hN : 0 < N := lt_trans hM hMN
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hwc_sig_pos : 0 < worstCaseSigma σ_u := worstCaseSigma_pos hM hσ
  have hwc_snr_pos : 0 < worstCaseSNR P h e σ_u N :=
    worstCaseSNR_pos_of_ne_zero hu_exc hh hh_ne he
  have hrpow1 : (Real.pi / (M : ℝ)) * strictStabilityNorm g =
      Real.pi * c₁⁻¹ * (N : ℝ) ^ (-(1 / 3 : ℝ)) * strictStabilityNorm g := by
    rw [hM_scale, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hN_pos.le]; ring
  have hrpow2 : Real.sqrt (M : ℝ) / (N : ℝ) = c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 6 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, hM_scale, Real.mul_rpow hc₁.le (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hN_pos.le, mul_div_assoc]
    congr 1
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hN_pos]
    congr 1; norm_num
  have hrpow3 :
      Real.sqrt (M : ℝ) / Real.sqrt (N : ℝ) = c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hM_scale,
      Real.mul_rpow hc₁.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
      mul_div_assoc, ← Real.rpow_sub hN_pos]
    congr 2; norm_num
  have hsup_le :
      (⨆ l : Fin M,
        ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
          etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖) ≤
      c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 6 : ℝ)) *
          (2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / worstCaseSigma σ_u) +
        c₁ ^ (1 / 2 : ℝ) * etfeUniversalConst * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
          (worstCaseSNR P h e σ_u N)⁻¹ *
          (Real.sqrt (d_y : ℝ) +
            (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ))) := by
    refine ciSup_le fun l ↦ (hgrid l).trans ?_
    rw [etfeGridBound_def]
    have htrans_le :
        2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) * Real.sqrt (M : ℝ) /
            (σ_u l * (N : ℝ)) ≤
          c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 6 : ℝ)) *
            (2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / worstCaseSigma σ_u) := by
      have hnum_nonneg : 0 ≤ 2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (strictStabilityNorm_nonneg g)) hDu.le)
          (Real.sqrt_nonneg _)
      have hsig_le :
          2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / σ_u l ≤
            2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / worstCaseSigma σ_u :=
        div_le_div_of_nonneg_left hnum_nonneg hwc_sig_pos (worstCaseSigma_le σ_u l)
      have hsplit :
          2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) * Real.sqrt (M : ℝ) /
              (σ_u l * (N : ℝ)) =
            (Real.sqrt (M : ℝ) / (N : ℝ)) *
              (2 * strictStabilityNorm g * D_u * Real.sqrt (d_u : ℝ) / σ_u l) := by
        rw [div_mul_div_comm]; ring
      rw [hsplit, hrpow2]
      exact mul_le_mul_of_nonneg_left hsig_le (by positivity)
    have hnoise_le :
        (Real.sqrt (M : ℝ) / Real.sqrt (N : ℝ)) * (snr P h e σ_u N l)⁻¹ *
            (Real.sqrt (d_y : ℝ) +
              etfeUniversalConst * (K ^ 2 / σ_e ^ 2) *
                Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ))) ≤
          c₁ ^ (1 / 2 : ℝ) * etfeUniversalConst * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
            (worstCaseSNR P h e σ_u N)⁻¹ *
            (Real.sqrt (d_y : ℝ) +
              (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ))) := by
      have hsnr_inv_le : (snr P h e σ_u N l)⁻¹ ≤ (worstCaseSNR P h e σ_u N)⁻¹ :=
        inv_anti₀ hwc_snr_pos (worstCaseSNR_le P h e σ_u N l)
      have hlog_le : Real.log ((M : ℝ) / δ) ≤ Real.log ((N : ℝ) / δ) :=
        Real.log_le_log (div_pos hM_pos hδ0)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hMN.le) hδ0.le)
      have hsqrt_le :
          Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ)) ≤
            Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdy_le : Real.sqrt (d_y : ℝ) ≤ etfeUniversalConst * Real.sqrt (d_y : ℝ) :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) one_lt_etfeUniversalConst.le
      have hc_pos : 0 < etfeUniversalConst := etfeUniversalConst_pos
      have hbrack_le :
          Real.sqrt (d_y : ℝ) +
              etfeUniversalConst * (K ^ 2 / σ_e ^ 2) *
                Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ)) ≤
            etfeUniversalConst *
              (Real.sqrt (d_y : ℝ) +
                (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ))) := by
        have hterm_le :
            etfeUniversalConst * (K ^ 2 / σ_e ^ 2) *
                Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ)) ≤
              etfeUniversalConst * (K ^ 2 / σ_e ^ 2) *
                Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        linarith
      rw [hrpow3]
      calc c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (snr P h e σ_u N l)⁻¹ *
              (Real.sqrt (d_y : ℝ) +
                etfeUniversalConst * (K ^ 2 / σ_e ^ 2) *
                  Real.sqrt ((d_u : ℝ) + Real.log ((M : ℝ) / δ)))
          ≤ c₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (worstCaseSNR P h e σ_u N)⁻¹ *
              (etfeUniversalConst *
                (Real.sqrt (d_y : ℝ) +
                  (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ)))) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hsnr_inv_le (by positivity))
              hbrack_le (by positivity) (by positivity)
        _ = c₁ ^ (1 / 2 : ℝ) * etfeUniversalConst * (N : ℝ) ^ (-(1 / 3 : ℝ)) *
              (worstCaseSNR P h e σ_u N)⁻¹ *
              (Real.sqrt (d_y : ℝ) +
                (K ^ 2 / σ_e ^ 2) * Real.sqrt ((d_u : ℝ) + Real.log ((N : ℝ) / δ))) := by ring
    exact add_le_add htrans_le hnoise_le
  refine (hinfNorm_freqResp_sub_naiveEstimator_le hg u
    (fun i t r ↦ observedOutput g u h e i t ω r) hN hdvd).trans ?_
  rw [hrpow1, hinfGuaranteeBound_def, add_assoc]
  exact add_le_add_right hsup_le _

/-- Upper tail bound on the uniform $\mathcal{H}_\infty$ estimation error of `naiveEstimator`
under resolution scaling $M = c_1 N^{1/3}$ and failure probability $\delta \in (0, 1)$. -/
theorem sup_norm_guarantees_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u] [NeZero M]
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu_bdd : IsBoundedInput u D_u)
    {σ_u : Fin M → ℝ} (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hM_scale : (M : ℝ) = c₁ * (N : ℝ) ^ (1 / 3 : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω |
        hinfGuaranteeBound P g h e D_u σ_e K c₁ σ_u N δ <
          hinfNorm (fun θ ↦
            freqResp g θ -
              naiveEstimator u (fun i t r ↦ observedOutput g u h e i t ω r) M N θ)} ≤ δ := by
  have hprob : IsProbabilityMeasure P :=
    ((isSubgaussianNoise_iff P e σ_e K).mp he).2.2.1.isProbabilityMeasure
  have hsub :
      {ω | hinfGuaranteeBound P g h e D_u σ_e K c₁ σ_u N δ <
          hinfNorm (fun θ ↦
            freqResp g θ -
              naiveEstimator u (fun i t r ↦ observedOutput g u h e i t ω r) M N θ)} ⊆
        {ω | ∃ l : Fin M,
          etfeGridBound P g h e D_u σ_e K σ_u N δ l <
            ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
              etfe u (fun i t r ↦ observedOutput g u h e i t ω r) N (l.val * (N / M))‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge
      (hinfNorm_le_hinfGuaranteeBound_of_grid hg hu_bdd hu_exc hh hh_ne he hc₁ hM_scale hδ0 hnot)
      hω
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (finite_sample_etfe_tail hg hu_bdd hu_exc hh hh_ne he hδ0 hδ1)

/-- $(1 - \delta)$-confidence uniform $\mathcal{H}_\infty$ error guarantee for the circular
piecewise-constant ETFE (`naiveEstimator`) over all frequencies under grid scaling
$M = c_1 N^{1/3}$. -/
theorem sup_norm_guarantees {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_u d_y d_e M N : ℕ} [NeZero d_u] [NeZero M]
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    {u : Fin d_u → ℤ → Fin d_u → ℝ} {D_u : ℝ} (hu_bdd : IsBoundedInput u D_u)
    {σ_u : Fin M → ℝ} (hu_exc : IsPeriodicExcitation u M N σ_u)
    {h : ℕ → Matrix (Fin d_y) (Fin d_e) ℝ} (hh : IsSquareSummableFilter h) (hh_ne : h ≠ 0)
    {e : Fin d_u → ℤ → Fin d_e → Ω → ℝ} {σ_e K : ℝ} (he : IsSubgaussianNoise P e σ_e K)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hM_scale : (M : ℝ) = c₁ * (N : ℝ) ^ (1 / 3 : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω |
        hinfNorm (fun θ ↦
          freqResp g θ -
            naiveEstimator u (fun i t r ↦ observedOutput g u h e i t ω r) M N θ) ≤
          hinfGuaranteeBound P g h e D_u σ_e K c₁ σ_u N δ} := by
  have hprob : IsProbabilityMeasure P :=
    ((isSubgaussianNoise_iff P e σ_e K).mp he).2.2.1.isProbabilityMeasure
  refine (finite_sample_etfe hg hu_bdd hu_exc hh hh_ne he hδ0 hδ1).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  exact hinfNorm_le_hinfGuaranteeBound_of_grid hg hu_bdd hu_exc hh hh_ne he hc₁ hM_scale hδ0 hω

end UniformGuarantee

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

private lemma geometric_matrix_props {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let f : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (r ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ s : ℕ, f s ≠ 0) ∧ IsStrictlyStable f ∧ 0 < strictStabilityNorm f := by
  intro f
  have hone_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp at this
  have hone_pos : 0 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := norm_pos_iff.mpr hone_ne
  have hne : ∀ s : ℕ, f s ≠ 0 := fun s hs ↦ by
    have h00 : f s 0 0 = 0 := congrFun (congrFun hs 0) 0
    simp only [f, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact (pow_pos hr0 s).ne' h00
  have hgeom : Summable fun s : ℕ ↦ (s : ℝ) ^ 1 * r ^ s :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
  have hstable : IsStrictlyStable f := by
    rw [isStrictlyStable_iff]
    have heq : (fun s : ℕ ↦ (s : ℝ) * ‖f s‖) =
        fun s : ℕ ↦ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ((s : ℝ) ^ 1 * r ^ s) := by
      ext s
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le s), pow_one]
      ring
    rw [heq]
    exact hgeom.mul_left _
  have hnorm_pos : 0 < strictStabilityNorm f := by
    rw [strictStabilityNorm_def]
    have hsum := (isStrictlyStable_iff f).mp hstable
    have h1_pos : 0 < ((1 : ℕ) : ℝ) * ‖f 1‖ := by
      dsimp only [f]
      rw [Nat.cast_one, one_mul, norm_smul, pow_one, Real.norm_of_nonneg hr0.le]
      exact mul_pos hr0 hone_pos
    exact h1_pos.trans_le
      (hsum.le_tsum 1 fun s _ ↦ mul_nonneg (Nat.cast_nonneg s) (norm_nonneg _))
  exact ⟨hne, hstable, hnorm_pos⟩

private lemma hasSubgaussianMGF_id_rademacher :
    HasSubgaussianMGF id ⟨1 ^ 2, sq_nonneg 1⟩ TauCeti.Probability.rademacherMeasure := by
  let μ₀ := TauCeti.Probability.rademacherMeasure
  have hae_pm : ∀ᵐ x ∂μ₀, id x = 1 ∨ id x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hae_icc : ∀ᵐ x ∂μ₀, id x ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hae_pm] with x hx
    change x = 1 ∨ x = -1 at hx
    rcases hx with rfl | rfl <;> norm_num
  have hsubg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ₀) (X := id)
    (a := -1) (b := 1) aemeasurable_id hae_icc TauCeti.Probability.integral_id_rademacherMeasure
  have hparam : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨1 ^ 2, sq_nonneg 1⟩ := by
    ext
    change (((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (1 : ℝ) ^ 2
    push_cast
    norm_num
  rwa [hparam] at hsubg

private lemma rademacher_product_isSubgaussianNoise.{u} :
    let Ω : Type u := ULift.{u} (Fin 2 × ℤ × Fin 2) → ℝ
    let P : Measure Ω :=
      Measure.infinitePi (fun _ : ULift.{u} (Fin 2 × ℤ × Fin 2) ↦
        TauCeti.Probability.rademacherMeasure)
    let e : Fin 2 → ℤ → Fin 2 → Ω → ℝ := fun i t q ω ↦ ω (ULift.up (i, t, q))
    IsSubgaussianNoise P e 1 1 := by
  intro Ω P e
  let μ : ULift.{u} (Fin 2 × ℤ × Fin 2) → Measure ℝ :=
    fun _ ↦ TauCeti.Probability.rademacherMeasure
  have hmap : ∀ i t r, P.map (e i t r) = TauCeti.Probability.rademacherMeasure :=
    fun i t r ↦ Measure.infinitePi_map_eval μ (ULift.up (i, t, r))
  rw [isSubgaussianNoise_iff]
  refine ⟨zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · have hind_all : iIndepFun (fun (idx : ULift.{u} (Fin 2 × ℤ × Fin 2)) (ω : Ω) ↦ ω idx) P :=
      iIndepFun_infinitePi (P := μ) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
    exact hind_all.precomp ULift.up_injective
  · intro i t r
    have hint := integral_map (μ := P) (φ := e i t r)
      (measurable_pi_apply (ULift.up (i, t, r))).aemeasurable
      (aestronglyMeasurable_id (μ := P.map (e i t r)))
    change ∫ ω, id (e i t r ω) ∂P = 0
    rw [← hint, hmap i t r]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  · intro i t r
    have hint := integral_map (μ := P) (φ := e i t r)
      (measurable_pi_apply (ULift.up (i, t, r))).aemeasurable
      ((continuous_pow 2).aestronglyMeasurable (μ := P.map (e i t r)))
    rw [← hint, hmap i t r]
    simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]
  · intro i t r
    exact (HasSubgaussianMGF.id_map_iff
      (measurable_pi_apply (ULift.up (i, t, r))).aemeasurable).mp
      (hmap i t r ▸ hasSubgaussianMGF_id_rademacher)

private def canonicalPeriodicInput : Fin 2 → ℤ → Fin 2 → ℝ :=
  fun i t r ↦ if t % 2 = 0 ∧ r = i then 1 else 0

private lemma isBoundedInput_canonicalPeriodicInput :
    IsBoundedInput canonicalPeriodicInput 1 := by
  rw [isBoundedInput_iff]
  refine ⟨zero_lt_one, fun i t ↦ ?_⟩
  have hsq : ‖WithLp.toLp 2 (canonicalPeriodicInput i t)‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ r : Fin 2, ‖canonicalPeriodicInput i t r‖ ^ 2
        ≤ ∑ r : Fin 2, (if r = i then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          dsimp only [canonicalPeriodicInput]
          split_ifs with h1 h2
          · norm_num
          · exact False.elim (h2 h1.2)
          · norm_num
          · norm_num
      _ = 1 ^ 2 := by simp
  exact le_of_sq_le_sq hsq zero_le_one

private lemma isPeriodicExcitation_canonicalPeriodicInput :
    IsPeriodicExcitation canonicalPeriodicInput 2 8 (fun _ ↦ 1 / 2) := by
  rw [isPeriodicExcitation_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun _ ↦ by norm_num, fun l ↦ ?_⟩
  · intro i t r
    dsimp only [canonicalPeriodicInput]
    have hmod : (((t + 2 : ℕ) : ℤ) % 2 = 0) ↔ ((t : ℤ) % 2 = 0) := by push_cast; omega
    simp only [hmod]
  · dsimp only
    let U_tilde := stackedDft 2 (fun i t r ↦ (canonicalPeriodicInput i (t : ℤ) r : ℂ)) l.val
    have hU_eq : U_tilde = ((Real.sqrt 2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext r i
      dsimp only [U_tilde]
      rw [stackedDft_apply, vecNormDft_def, normDft_def, Finset.sum_range_succ,
        Finset.sum_range_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have ht0 : canonicalPeriodicInput i 0 r = if r = i then 1 else 0 := by
        simp [canonicalPeriodicInput]
      have ht1 : canonicalPeriodicInput i 1 r = 0 := by
        simp [canonicalPeriodicInput]
      push_cast
      rw [ht0, ht1]
      split_ifs <;> simp
    have hmat_eq :
        U_tilde * U_tildeᴴ - (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hU_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
      have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hmul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv]
        congr 1
        exact_mod_cast Real.mul_self_sqrt zero_le_two
      rw [hconj, hmul]
      ext r₁ r₂
      simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    change Matrix.PosSemidef
      (U_tilde * U_tildeᴴ - (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [hmat_eq]
    exact Matrix.PosSemidef.one.smul (by norm_num)

/-- Joint satisfiability witness in universe `u`: constructs a genuine 2-input, 2-output,
2-noise-channel infinite-impulse-response LTI system with colored Rademacher-driven noise,
period-$2$ horizon-$8$ excitation, and strictly stable noise autocovariance simultaneously
satisfying every standing assumption and instantiating `sup_norm_guarantees`. -/
theorem intendedDomain_jointly_satisfiable.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (g : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (h : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (u_in : Fin 2 → ℤ → Fin 2 → ℝ)
      (e : Fin 2 → ℤ → Fin 2 → Ω → ℝ),
      ((∀ s : ℕ, g s ≠ 0) ∧ IsStrictlyStable g ∧ 0 < strictStabilityNorm g) ∧
      ((∀ s : ℕ, h s ≠ 0) ∧ IsStrictlyStable h ∧ IsSquareSummableFilter h ∧ h ≠ 0) ∧
      IsSubgaussianNoise P e 1 1 ∧
      IsStrictlyStable (autocorr P h e) ∧
      IsBoundedInput u_in 1 ∧
      IsPeriodicExcitation u_in 2 8 (fun _ ↦ 1 / 2) ∧
      (2 : ℝ) = 1 * (8 : ℝ) ^ (1 / 3 : ℝ) ∧
      (1 / 2 : ℝ) ≤ P.real {ω |
        hinfNorm (fun θ ↦
          freqResp g θ -
            naiveEstimator u_in (fun i t r ↦ observedOutput g u_in h e i t ω r) 2 8 θ) ≤
          hinfGuaranteeBound P g h e 1 1 1 1 (fun (_ : Fin 2) ↦ 1 / 2) 8 (1 / 2)} := by
  let Ω : Type u := ULift.{u} (Fin 2 × ℤ × Fin 2) → ℝ
  let P : Measure Ω :=
    Measure.infinitePi (fun _ : ULift.{u} (Fin 2 × ℤ × Fin 2) ↦
      TauCeti.Probability.rademacherMeasure)
  let g : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ ((2 : ℝ)⁻¹ ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let h : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ ((3 : ℝ)⁻¹ ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let u_in : Fin 2 → ℤ → Fin 2 → ℝ := canonicalPeriodicInput
  let e : Fin 2 → ℤ → Fin 2 → Ω → ℝ := fun i t q ω ↦ ω (ULift.up (i, t, q))
  have hg_props := geometric_matrix_props (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hh_props := geometric_matrix_props (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hh_sq : IsSquareSummableFilter h := isSquareSummableFilter_of_isStrictlyStable hh_props.2.1
  have hh_ne : h ≠ 0 := fun h0 ↦ hh_props.1 0 (congrFun h0 0)
  have he_subg : IsSubgaussianNoise P e 1 1 := rademacher_product_isSubgaussianNoise.{u}
  have hu_bdd : IsBoundedInput u_in 1 := isBoundedInput_canonicalPeriodicInput
  have hu_exc : IsPeriodicExcitation u_in 2 8 (fun _ ↦ 1 / 2) :=
    isPeriodicExcitation_canonicalPeriodicInput
  have hscale : (2 : ℝ) = 1 * (8 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [one_mul, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    norm_num
  have hR_stable : IsStrictlyStable (autocorr P h e) := by
    rw [isStrictlyStable_iff]
    let C : ℝ := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * (1 - (9 : ℝ)⁻¹)⁻¹
    have hgeom9 : Summable fun s : ℕ ↦ ((9 : ℝ)⁻¹) ^ s :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htsum9 : (∑' s : ℕ, ((9 : ℝ)⁻¹) ^ s) = (1 - (9 : ℝ)⁻¹)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hR_bound : ∀ t : ℕ, ‖autocorr P h e t‖ ≤ C * ((3 : ℝ)⁻¹) ^ t := fun t ↦ by
      rw [autocorr_eq_tsum hh_sq he_subg t]
      have hterm_eq : ∀ s : ℕ,
          (1 : ℝ) ^ 2 • (h (s + t) * (h s)ᵀ) =
            (((3 : ℝ)⁻¹) ^ t * ((9 : ℝ)⁻¹) ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun s ↦ by
        dsimp only [h]
        rw [one_pow, one_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.mul_one, smul_smul]
        congr 1
        rw [pow_add, show (9 : ℝ)⁻¹ = (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ by norm_num, mul_pow]
        ring
      simp_rw [hterm_eq]
      have hnorm_term : ∀ s : ℕ,
          ‖(((3 : ℝ)⁻¹) ^ t * ((9 : ℝ)⁻¹) ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ =
            (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ((3 : ℝ)⁻¹) ^ t) * ((9 : ℝ)⁻¹) ^ s := fun s ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      have hsum_norm : Summable fun s : ℕ ↦
          ‖(((3 : ℝ)⁻¹) ^ t * ((9 : ℝ)⁻¹) ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
        simp_rw [hnorm_term]
        exact hgeom9.mul_left _
      calc ‖∑' s : ℕ, (((3 : ℝ)⁻¹) ^ t * ((9 : ℝ)⁻¹) ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖
          ≤ ∑' s : ℕ,
              ‖(((3 : ℝ)⁻¹) ^ t * ((9 : ℝ)⁻¹) ^ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ = (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ((3 : ℝ)⁻¹) ^ t) * ∑' s : ℕ, ((9 : ℝ)⁻¹) ^ s := by
            simp_rw [hnorm_term]; exact tsum_mul_left
        _ = C * ((3 : ℝ)⁻¹) ^ t := by rw [htsum9]; dsimp only [C]; ring
    have hmaj : Summable fun t : ℕ ↦ C * ((t : ℝ) ^ 1 * ((3 : ℝ)⁻¹) ^ t) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)).mul_left C
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (Nat.cast_nonneg t) (norm_nonneg _)) (fun t ↦ ?_) hmaj
    calc (t : ℝ) * ‖autocorr P h e t‖
        ≤ (t : ℝ) * (C * ((3 : ℝ)⁻¹) ^ t) :=
          mul_le_mul_of_nonneg_left (hR_bound t) (Nat.cast_nonneg t)
      _ = C * ((t : ℝ) ^ 1 * ((3 : ℝ)⁻¹) ^ t) := by rw [pow_one]; ring
  have hg_st : IsStrictlyStable g := hg_props.2.1
  have hguar :
      (1 / 2 : ℝ) ≤ P.real {ω |
        hinfNorm (fun θ ↦
          freqResp g θ -
            naiveEstimator u_in (fun i t r ↦ observedOutput g u_in h e i t ω r) 2 8 θ) ≤
          hinfGuaranteeBound P g h e 1 1 1 1 (fun (_ : Fin 2) ↦ 1 / 2) 8 (1 / 2)} := by
    have hmain := sup_norm_guarantees hg_st hu_bdd hu_exc hh_sq hh_ne he_subg
      zero_lt_one hscale (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    linarith
  exact ⟨Ω, inferInstance, P, g, h, u_in, e, hg_props, ⟨hh_props.1, hh_props.2.1, hh_sq, hh_ne⟩,
    he_subg, hR_stable, hu_bdd, hu_exc, hscale, hguar⟩

end NonVacuity

end Papers.arxiv_2404_01100
