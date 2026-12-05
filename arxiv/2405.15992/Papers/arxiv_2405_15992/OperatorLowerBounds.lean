module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2405_15992.AlphaHypercubes
public import Papers.arxiv_2405_15992.CompactEmbedding
public import Papers.arxiv_2405_15992.CubeWidths
public import Papers.arxiv_2405_15992.GaussianOperatorModel
public import Papers.arxiv_2405_15992.GaussianWidths

/-!
# Infinite-Dimensional Operator Lower Bounds for `arXiv:2405.15992v1`

This module formalizes the infinite-dimensional operator learning lower bounds of Section 2.3 and
Appendix D (`paper.tex` lines 250–426 and 1369–1506):

* **Zero-boundary cube continuous $n$-width** `thm_continuous_width_ckZero_sup`: $Q(k) n^{-k/d} \le
  d_n(\mathcal{U}(C^k_0([0, 1]^d)))_{C([0,1]^d)}$ (`paper.tex`, line 389).
* **Coordinate-expansion derivative bound** `norm_iteratedFDeriv_comp_clm_le`: exact Fréchet
  bound $\|(d^\ell (f \circ L))(u)\| \le (d B)^\ell$ without Cauchy–Schwarz loss.
* **Lemma 2.11 (`lem_embedding_cube`) & Theorem 2.10 (`thm_ol_uniform`)**: embedding
  $C^k_0([0,1]^d)$ into $C^k(\mathcal{K})$ via $\alpha$-hypercubes and deriving
  $s_n(\mathcal{U}(C^k(\mathcal{K})))_{C(\mathcal{K})} \ge
  d_n(\mathcal{U}(C^k(\mathcal{K})))_{C(\mathcal{K})} \ge R (\log n)^{-(\alpha+1)k}$ for all
  $n \ge 2$.
* **Lemma D.1 (`lemma_embed_ck_gaussian`), Theorem 2.12 (`thm_ol_gaussian`), & Theorem D.2
  (`thm_lp_gauss`)**: embedding $C^k(\mathbb{R}^d)$ into $C^k(\mathcal{X})$ and $L^p_\mu$ along
  covariance-whitened projections, proving $s_n(\mathcal{U}(C^k(\mathcal{X})))_{L^p_\mu} \ge
  R (\log n)^{-(\alpha+3)k}$ and $d_n(\mathcal{U}(C^k(\mathcal{X})))_{L^p_\mu} \ge
  C n^{-1/p} (\log n)^{-(\alpha+3)k}$, together with non-vacuous instantiations
  `thm_ol_gaussian_lp2` and `thm_lp_gauss_lp2` on `lp2GaussianMeasure` (`ℓ²(ℕ, ℝ)`).

## Main declarations

* `Papers.«arxiv-2405.15992».thm_continuous_width_ckZero_sup`,
  `Papers.«arxiv-2405.15992».norm_iteratedFDeriv_comp_clm_le`
* `Papers.«arxiv-2405.15992».lem_embedding_cube`,
  `Papers.«arxiv-2405.15992».thm_ol_uniform`
* `Papers.«arxiv-2405.15992».ckUnitBallGaussianLp`,
  `Papers.«arxiv-2405.15992».operatorPointEval`,
  `Papers.«arxiv-2405.15992».ckEmbeddingLp`
* `Papers.«arxiv-2405.15992».lemma_embed_ck_gaussian`,
  `Papers.«arxiv-2405.15992».thm_ol_gaussian`, `Papers.«arxiv-2405.15992».thm_ol_gaussian_lp2`,
  `Papers.«arxiv-2405.15992».thm_lp_gauss`, `Papers.«arxiv-2405.15992».thm_lp_gauss_lp2`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 2.3.1 (lines 316–396) & Appendix D (lines 1369–1438): Theorem 2.10, Lemma 2.11.
  - Section 2.3.2 (lines 400–426) & Appendix D (lines 1441–1506): Theorem 2.12, Lemma D.1,
    Theorem D.2.

## Formalization notes

* Lemma D.1 (`paper.tex` lines 1446–1480) requires covariance-whitened dual functionals rather than
  an uncoupled biorthogonal system (`erratum3_uncoupled_biorthogonal_gaussian` in
  `GaussianOperatorModel.lean`); Theorem 2.12 and Theorem D.2 are stated under polynomial
  covariance whitening and instantiated on `lp2GaussianMeasure`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology BoundedContinuousFunction lp

/-! ### Zero-Boundary Cube Continuous $n$-Width and Rate Calibration -/

/-- Continuous nonlinear $n$-width lower bound in $C([0,1]^d)$ for the zero-boundary unit ball
$\mathcal{U}(C^k_0([0, 1]^d))$. -/
theorem thm_continuous_width_ckZero_sup (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k ⊤ ⊤ n ≤
        contNonlinearWidth (ckZeroCubeUnitBall d k) n := by
  refine ⟨((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) * Real.exp (-(k : ℝ)), ?_, ?_⟩
  · have := cubeBumpConst_pos k
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn
    let γ : ℝ := cubeGamma d k ⊤
    let N : ℕ := n + 1
    let M : ℕ := cubeCellCount hd N
    let emb : Fin (n + 1) → Fin M := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (le_cubeCellCount hd)⟩
    let cpad : EuclideanSpace ℝ (Fin (n + 1)) → Fin M → ℝ :=
      fun α j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
    have hN : 1 ≤ N := by omega
    have hγ0 : 0 < γ := cubeGamma_pos hd ⊤ le_top
    have hγ1 : γ < 1 := cubeGamma_lt_one hd ⊤ le_top
    have hM_ge : n + 1 ≤ M := le_cubeCellCount hd (N := N)
    let bFun : Fin (n + 1) → C(unitCube d, ℝ) := fun j ↦
      ⟨fun x ↦ shiftedCubeBump hd γ (emb j) x.1,
        (contDiff_shiftedCubeBump hd γ (emb j) (n := (⊤ : ℕ∞))).continuous.comp
          continuous_subtype_val⟩
    let T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] C(unitCube d, ℝ) :=
      { toFun := fun α ↦ ∑ j : Fin (n + 1), α j • bFun j
        map_add' := fun α β ↦ by simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c α ↦ by
          simp [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    have hT_cont : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        T α = sumCubeBumpsCont hd γ (cpad α) :=
      fun α ↦ sum_shiftedCubeBump_eq_sumCubeBumpsCont hd γ hM_ge bFun (fun _ _ ↦ rfl) α
    have hT_pos : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖ := by
      intro α hα0
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), α j₀ ≠ 0 := by
        by_contra! hall
        exact hα0 (PiLp.ext hall)
      have hge := norm_sumCubeBumpsCont_ge hd hN hγ0 hγ1 (cpad α) (emb j₀)
      have hval : |cpad α (emb j₀)| = |α j₀| := by simp only [cpad, emb, j₀.2, ↓reduceDIte]
      rw [hT_cont α]
      exact (abs_pos.mpr hj₀).trans_le (hval ▸ hge)
    refine bernstein_le_contNonlinearWidth (isBounded_ckZeroCubeUnitBall d k) T hT_pos ?_
    intro α hTα_le
    rw [hT_cont α]
    let A : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j : Fin (n + 1) ↦ |α j|)
    have hA0 : 0 ≤ A :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n + 1) ↦ |α j|) (Finset.mem_univ 0))
    have hcα_bd : ∀ j : Fin M, |cpad α j| ≤ A := fun j ↦ by
      by_cases hj : j.1 < n + 1
      · simp only [cpad, hj, ↓reduceDIte]
        exact Finset.le_sup' (fun i : Fin (n + 1) ↦ |α i|) (Finset.mem_univ _)
      · dsimp [cpad]
        rw [dite_eq_right hj, abs_zero]
        exact hA0
    have hA_le : A ≤ (((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) *
        Real.exp (-(k : ℝ)) * widthLowerRate d k ⊤ ⊤ n) := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hge := norm_sumCubeBumpsCont_ge hd hN hγ0 hγ1 (cpad α) (emb j)
      have hval : |cpad α (emb j)| = |α j| := by simp only [cpad, emb, j.2, ↓reduceDIte]
      rw [hT_cont α] at hTα_le
      exact (hval ▸ hge).trans hTα_le
    have hderiv_bound := cube_derivConst_mul_pow_le hd (k := k) (N := N) (n := n) (cN := 2)
      (by omega) (by norm_num) ⊤ le_top
    rw [show ((4 : ℝ) * ((2 : ℕ) : ℝ)) = 8 by norm_num] at hderiv_bound
    have hrate := cube_widthRate_mul_inv_le hd hn (k := k) ⊤ ⊤
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero, mul_one]
      at hderiv_bound hrate
    have hB0 : 0 ≤ cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k := by
      have := cubeBumpConst_pos k
      have : 0 < 1 - γ := sub_pos.mpr hγ1
      positivity
    have hder1 : A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
        (1 - γ) ^ k) ≤ 1 := by
      have hpos_c : (8 : ℝ) ^ k * cubeBumpConst k ≠ 0 := by
        have := cubeBumpConst_pos k
        positivity
      have hexp_le : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc
        A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)
          ≤ ((((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
              widthLowerRate d k ⊤ ⊤ n)) *
              (cubeBumpConst k * (8 : ℝ) ^ k *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) :=
            mul_le_mul hA_le hderiv_bound hB0 (by
              have := cubeBumpConst_pos k
              have := widthLowerRate_pos hd hn (k := k) ⊤ ⊤
              have := Real.exp_pos (-(k : ℝ))
              positivity)
        _ = (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
              (((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * ((8 : ℝ) ^ k * cubeBumpConst k)) *
              (widthLowerRate d k ⊤ ⊤ n *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) := by ring
        _ = (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
              (widthLowerRate d k ⊤ ⊤ n *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) := by
            rw [inv_mul_cancel₀ hpos_c, mul_one]
        _ ≤ (1 / 8 : ℝ) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hrate ?_
              (by norm_num)
            have := widthLowerRate_pos hd hn (k := k) ⊤ ⊤
            positivity
        _ ≤ 1 := by norm_num
    exact shiftedCubeBump_sum_mem_ckZeroCubeUnitBall hd hN hγ0 hγ1 hA0 hcα_bd hder1

theorem widthLowerRate_top_top (d k n : ℕ) :
    widthLowerRate d k ⊤ ⊤ n = (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) := by
  rw [widthLowerRate_def]
  split_ifs with hk
  · subst hk; simp
  · simp [ENNReal.inv_top]

private lemma widthLowerRate_p_top_ge {d k n : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (2 : ℝ) ^ (-(k : ℝ)) * (d : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) ≤
      widthLowerRate d k p ⊤ n := by
  rw [widthLowerRate_def]
  split_ifs with hk
  · subst hk; simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hp_inv_le : (p⁻¹).toReal ≤ 1 := by
      rw [ENNReal.toReal_inv]
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · simp
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
    have hfrac : (p⁻¹).toReal / (k : ℝ) ≤ 1 :=
      (div_le_one hk_pos).mpr (hp_inv_le.trans (by exact_mod_cast Nat.pos_of_ne_zero hk))
    have hbase_le : 1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ) ≤ 2 * (d : ℝ) := by
      have h1 : (d : ℝ) * ((p⁻¹).toReal / (k : ℝ)) ≤ (d : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hfrac hd_pos.le
      rw [mul_div_assoc]
      linarith
    have hbase_pos : 0 < 1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ) := by positivity
    have hrpow : (2 * (d : ℝ)) ^ (-(k : ℝ)) ≤
        (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by linarith)
    rw [Real.mul_rpow (by norm_num) hd_pos.le] at hrpow
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma log_choice_bounds {n : ℕ} (hn : 2 ≤ n) :
    let d : ℕ := max 1 ⌊Real.log (n : ℝ)⌋₊
    1 ≤ d ∧ (d : ℝ) ≤ 2 * Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ 2 * (d : ℝ) ∧
      0 < Real.log (n : ℝ) := by
  intro d
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h2 := Real.log_two_gt_d9
    have hle : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  refine ⟨le_max_left 1 _, ?_, ?_, hlog_pos⟩
  · by_cases hfl : ⌊Real.log (n : ℝ)⌋₊ ≤ 1
    · have hd1 : d = 1 := max_eq_left hfl
      rw [hd1]
      push_cast
      linarith
    · push Not at hfl
      have hd_eq : d = ⌊Real.log (n : ℝ)⌋₊ := max_eq_right hfl.le
      rw [hd_eq]
      exact (Nat.floor_le hlog_pos.le).trans (by linarith)
  · have hfl_lt : Real.log (n : ℝ) < (⌊Real.log (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right 1 _
    have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left 1 _
    linarith

private lemma log_choice_rate_ge {n k : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    let d : ℕ := max 1 ⌊Real.log (n : ℝ)⌋₊
    (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)) * (Real.log (n : ℝ)) ^ (-lam) ≤
      (d : ℝ) ^ (-lam) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) := by
  intro d
  obtain ⟨hd1, hd_le, hlog_le, hlog_pos⟩ := log_choice_bounds hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_rpow : (2 : ℝ) ^ (-lam) * (Real.log (n : ℝ)) ^ (-lam) ≤ (d : ℝ) ^ (-lam) := by
    rw [← Real.mul_rpow (by norm_num) hlog_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hd_pos hd_le (by linarith)
  have hexp_ge : Real.exp (-2 * (k : ℝ)) ≤ (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
    have hdiv : Real.log (n : ℝ) / (d : ℝ) ≤ 2 := (div_le_iff₀ hd_pos).mpr hlog_le
    have hmul : (k : ℝ) * (Real.log (n : ℝ) / (d : ℝ)) ≤ (k : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)
    nlinarith [show Real.log (n : ℝ) * (-((k : ℝ) / (d : ℝ))) =
      -((k : ℝ) * (Real.log (n : ℝ) / (d : ℝ))) by ring]
  calc (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)) * (Real.log (n : ℝ)) ^ (-lam)
    _ = ((2 : ℝ) ^ (-lam) * (Real.log (n : ℝ)) ^ (-lam)) * Real.exp (-2 * (k : ℝ)) := by ring
    _ ≤ (d : ℝ) ^ (-lam) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) :=
        mul_le_mul hd_rpow hexp_ge (Real.exp_pos _).le (Real.rpow_nonneg hd_pos.le _)

/-! ### Coordinate-Expansion Fréchet Derivative Bound -/

/-- Exact coordinate-expansion bound on `‖iteratedFDeriv ℝ ℓ (f ∘ L) u‖` for a bounded linear map
`L : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)` satisfying coordinatewise dual bounds `|L v j| ≤ B * ‖v‖`,
avoiding Cauchy–Schwarz $\sqrt{d}$ losses. -/
theorem norm_iteratedFDeriv_comp_clm_le {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    {d k : ℕ} (L : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB0 : 0 ≤ B)
    (hL_coord : ∀ j : Fin d, ∀ v : 𝒳, |L v j| ≤ B * ‖v‖)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ k f)
    (hDf : ∀ ν ∈ multiIndexFinset d k, ∀ w : EuclideanSpace ℝ (Fin d),
      |multiPartialDeriv ν f w| ≤ 1)
    {ℓ : ℕ} (hℓ : ℓ ≤ k) (u : 𝒳) :
    ‖iteratedFDeriv ℝ ℓ (f ∘ L) u‖ ≤ ((d : ℝ) * B) ^ ℓ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg d) hB0) ℓ) fun v ↦ ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hf u (by exact_mod_cast hℓ)]
  change ‖iteratedFDeriv ℝ ℓ f (L u) (fun s : Fin ℓ ↦ L (v s))‖ ≤
    ((d : ℝ) * B) ^ ℓ * ∏ s : Fin ℓ, ‖v s‖
  have hL_exp : (fun s : Fin ℓ ↦ L (v s)) =
      fun s : Fin ℓ ↦ ∑ j : Fin d, L (v s) j • EuclideanSpace.single j (1 : ℝ) := by
    ext1 s
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (L (v s))).symm
  rw [hL_exp, ContinuousMultilinearMap.map_sum]
  simp_rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
    iteratedFDeriv_basis_eq_multiPartialDeriv hf hℓ]
  have hterm : ∀ r : Fin ℓ → Fin d,
      ‖(∏ s : Fin ℓ, L (v s) (r s)) * multiPartialDeriv (wordMultiIndex r) f (L u)‖ ≤
        B ^ ℓ * ∏ s : Fin ℓ, ‖v s‖ := fun r ↦ by
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hprod : (∏ s : Fin ℓ, |L (v s) (r s)|) ≤ ∏ s : Fin ℓ, (B * ‖v s‖) :=
      Finset.prod_le_prod₀ (fun s _ ↦ abs_nonneg _) fun s _ ↦ hL_coord (r s) (v s)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    have hr_mem : wordMultiIndex r ∈ multiIndexFinset d k :=
      mem_multiIndexFinset_iff.mpr ((multiIndexLen_wordMultiIndex r).symm ▸ hℓ)
    have hmul : (∏ s : Fin ℓ, |L (v s) (r s)|) * |multiPartialDeriv (wordMultiIndex r) f (L u)| ≤
        (B ^ ℓ * ∏ s : Fin ℓ, ‖v s‖) * 1 :=
      mul_le_mul hprod (hDf _ hr_mem (L u)) (abs_nonneg _)
        (mul_nonneg (pow_nonneg hB0 ℓ) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    simpa only [mul_one] using hmul
  calc
    ‖∑ r : Fin ℓ → Fin d,
        (∏ s : Fin ℓ, L (v s) (r s)) * multiPartialDeriv (wordMultiIndex r) f (L u)‖
      ≤ ∑ r : Fin ℓ → Fin d,
          ‖(∏ s : Fin ℓ, L (v s) (r s)) * multiPartialDeriv (wordMultiIndex r) f (L u)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r : Fin ℓ → Fin d, (B ^ ℓ * ∏ s : Fin ℓ, ‖v s‖) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = ((d : ℝ) * B) ^ ℓ * ∏ s : Fin ℓ, ‖v s‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
        simp_rw [Fintype.card_fin]
        push_cast
        rw [mul_pow, mul_assoc]

/-! ### Lemma 2.11 (`lem:embedding_cube`) and Theorem 2.10 (`thm:ol-uniform`) -/

theorem isBounded_ckTraceUnitBall {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    (𝒦 : Set 𝒳) [CompactSpace 𝒦] (k : ℕ) :
    Bornology.IsBounded (ckTraceUnitBall 𝒦 k) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : C(𝒦, ℝ))]
  refine ⟨1, fun g hg ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ zero_le_one]
  intro u
  obtain ⟨G, hG, hgu⟩ := mem_ckTraceUnitBall_iff.mp hg
  simpa [Real.norm_eq_abs, hgu u] using hG.abs_apply_le_one u.1

private lemma clampUnitCube_eq_of_mem_ckZeroCubeUnitBall {d : ℕ}
    {g : C(unitCube d, ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf0 : ∀ x ∉ unitCube d, f x = 0)
    (hgf : ∀ x : unitCube d, g x = f x.1) (x : EuclideanSpace ℝ (Fin d)) :
    g (clampUnitCube d x) = f x := by
  by_cases hx : x ∈ unitCube d
  · rw [clampUnitCube_eq_self hx, hgf ⟨x, hx⟩]
  · rw [hf0 x hx, hgf (clampUnitCube d x)]
    have hnot : ∃ i₀ : Fin d, x i₀ < 0 ∨ 1 < x i₀ := by
      by_contra! hall
      exact hx (mem_unitCube.mpr hall)
    obtain ⟨i₀, hi₀⟩ := hnot
    let z : EuclideanSpace ℝ (Fin d) := (clampUnitCube d x).1
    let seq : ℕ → ℝ := fun m ↦
      if x i₀ < 0 then -(1 / ((m : ℝ) + 1)) else 1 / ((m : ℝ) + 1)
    have htend : Tendsto (fun m : ℕ ↦ z + seq m • EuclideanSpace.single i₀ (1 : ℝ))
        atTop (𝓝 z) := by
      have h0 : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
        simp only [seq]
        split_ifs
        · simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hadd := (tendsto_const_nhds (x := z)).add
        (h0.smul (tendsto_const_nhds (x := EuclideanSpace.single i₀ (1 : ℝ))))
      simpa using hadd
    have hzero : ∀ m : ℕ, f (z + seq m • EuclideanSpace.single i₀ (1 : ℝ)) = 0 := fun m ↦ by
      apply hf0
      intro hmem
      have hcoord := mem_unitCube.mp hmem i₀
      rcases hi₀ with hlt | hgt
      · have hz0 : z i₀ = 0 := by
          change max 0 (min 1 (x i₀)) = 0
          rw [min_eq_right (hlt.le.trans zero_le_one), max_eq_left hlt.le]
        have heval : (z + seq m • EuclideanSpace.single i₀ (1 : ℝ)) i₀ =
            -(1 / ((m : ℝ) + 1)) := by
          simp [seq, hz0, hlt]
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith [hcoord.1]
      · have hz1 : z i₀ = 1 := by
          change max 0 (min 1 (x i₀)) = 1
          rw [min_eq_left hgt.le, max_eq_right zero_le_one]
        have heval : (z + seq m • EuclideanSpace.single i₀ (1 : ℝ)) i₀ =
            1 + 1 / ((m : ℝ) + 1) := by
          have hnotlt : ¬ x i₀ < 0 := by linarith
          simp [seq, hz1, hnotlt]
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith [hcoord.2]
    have hf_tend : Tendsto (fun m : ℕ ↦ f (z + seq m • EuclideanSpace.single i₀ (1 : ℝ)))
        atTop (𝓝 (f z)) := hf_cont.continuousAt.tendsto.comp htend
    simp_rw [hzero] at hf_tend
    exact (tendsto_const_nhds_iff.mp hf_tend).symm

/-- Embedding of $C^k_0([0,1]^d)$ into $C^k(\mathcal{K})$ via $\alpha$-hypercubes: if
$\mathcal{K} \subseteq \mathcal{X}$ contains $\alpha$-hypercubes, then for every $k \in \mathbb{N}$
there exists $R > 0$ such that for every $d \ge 1$ there exist a continuous linear embedding
$\iota_d : C([0,1]^d) \to C(\mathcal{K})$ and a continuous map $h_d : [0,1]^d \to \mathcal{K}$
satisfying $(\iota_d g)(h_d(y)) = g(y)$, $\|g\| \le \|\iota_d g\|$, and scaling
$\mathcal{U}(C^k_0([0,1]^d))$ into $R d^{(\alpha+1)k} \mathcal{U}(C^k(\mathcal{K}))$. -/
theorem lem_embedding_cube {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    {𝒦 : Set 𝒳} [CompactSpace 𝒦] {α : ℝ} (hK : ContainsAlphaHypercubes 𝒦 α) (k : ℕ) :
    ∃ R > 0, ∀ {d : ℕ}, 1 ≤ d →
      ∃ (ι_d : C(unitCube d, ℝ) →L[ℝ] C(𝒦, ℝ)) (h_d : unitCube d → 𝒦),
        Continuous h_d ∧
        (∀ (g : C(unitCube d, ℝ)) (y : unitCube d), (ι_d g) (h_d y) = g y) ∧
        (∀ g : C(unitCube d, ℝ), ‖g‖ ≤ ‖ι_d g‖) ∧
        (∀ g ∈ ckZeroCubeUnitBall d k,
          ((R * (d : ℝ) ^ ((α + 1) * (k : ℝ)))⁻¹ • ι_d g) ∈ ckTraceUnitBall 𝒦 k) := by
  obtain ⟨hα_pos, M, hM_pos, c, hc_pos, hcube⟩ := containsAlphaHypercubes_iff.mp hK
  refine ⟨(max 1 (c⁻¹ * M)) ^ k, by positivity, ?_⟩
  intro d hd
  obtain ⟨φ, φStar, hbio, hmem_K⟩ := hcube d hd
  obtain ⟨hφ_norm, hbiorth, hφStar_norm⟩ := isBoundedBiorthogonalSystem_iff.mp hbio
  let L : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin d ↦ (c⁻¹ * (d : ℝ) ^ α) • φStar j)
  have hL_apply : ∀ (u : 𝒳) (j : Fin d), L u j = c⁻¹ * (d : ℝ) ^ α * φStar j u :=
    fun _ _ ↦ rfl
  let h_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] 𝒳 :=
    ∑ j : Fin d, ((c * (d : ℝ) ^ (-α)) • (EuclideanSpace.proj (𝕜 := ℝ) j)).smulRight (φ j)
  have hh_lin_mem : ∀ y : unitCube d, h_lin y.1 ∈ 𝒦 := by
    intro y
    have hy_eq : h_lin y.1 = (c * (d : ℝ) ^ (-α)) • ∑ j : Fin d, y.1 j • φ j := by
      simp only [h_lin, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        PiLp.proj_apply, smul_eq_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_smul]
    rw [hy_eq]
    exact hmem_K y.1 fun j ↦ mem_unitCube.mp y.2 j
  let h_d : unitCube d → 𝒦 := fun y ↦ ⟨h_lin y.1, hh_lin_mem y⟩
  have hh_cont : Continuous h_d := (h_lin.continuous.comp continuous_subtype_val).subtype_mk _
  have hL_h : ∀ y : unitCube d, L (h_d y).1 = y.1 := by
    intro y
    ext j
    rw [hL_apply]
    have hy_sum : (h_d y).1 = ∑ i : Fin d, (c * (d : ℝ) ^ (-α) * y.1 i) • φ i := by
      simp only [h_d, h_lin, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        PiLp.proj_apply, smul_eq_mul]
    rw [hy_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, hbiorth _ j, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hc_mul : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_pos.ne'
    have hd_mul : (d : ℝ) ^ α * (d : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
    calc c⁻¹ * (d : ℝ) ^ α * (c * (d : ℝ) ^ (-α) * y.1 j)
      _ = (c⁻¹ * c) * ((d : ℝ) ^ α * (d : ℝ) ^ (-α)) * y.1 j := by ring
      _ = y.1 j := by rw [hc_mul, hd_mul, one_mul, one_mul]
  let clampL : C(𝒦, unitCube d) :=
    ⟨fun u ↦ clampUnitCube d (L u.1),
      (continuous_clampUnitCube d).comp (L.continuous.comp continuous_subtype_val)⟩
  let ι_d : C(unitCube d, ℝ) →L[ℝ] C(𝒦, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g.comp clampL
        map_add' := fun g₁ g₂ ↦ by ext u; rfl
        map_smul' := fun r g ↦ by ext u; rfl }
      1
      fun g ↦ by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
        intro u
        exact g.norm_coe_le_norm (clampL u)
  refine ⟨ι_d, h_d, hh_cont, ?_, ?_, ?_⟩
  · intro g y
    change g (clampUnitCube d (L (h_d y).1)) = g y
    rw [hL_h y, clampUnitCube_eq_self y.2]
  · intro g
    rw [ContinuousMap.norm_le _ (norm_nonneg (ι_d g))]
    intro y
    calc ‖g y‖ = ‖(ι_d g) (h_d y)‖ := by
          change ‖g y‖ = ‖g (clampUnitCube d (L (h_d y).1))‖
          rw [hL_h y, clampUnitCube_eq_self y.2]
      _ ≤ ‖ι_d g‖ := (ι_d g).norm_coe_le_norm (h_d y)
  · intro g hg
    obtain ⟨f, hf_cd, hf0, hgf, hf_bd⟩ := mem_ckZeroCubeUnitBall_iff.mp hg
    let ρ : ℝ := (max 1 (c⁻¹ * M)) ^ k * (d : ℝ) ^ ((α + 1) * (k : ℝ))
    have hρ_pos : 0 < ρ := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity
    let G : 𝒳 → ℝ := fun u ↦ ρ⁻¹ * f (L u)
    rw [mem_ckTraceUnitBall_iff]
    refine ⟨G, ?_, fun u ↦ ?_⟩
    · have hL_coord : ∀ j : Fin d, ∀ v : 𝒳,
          |L v j| ≤ (c⁻¹ * M * (d : ℝ) ^ α) * ‖v‖ := fun j v ↦ by
        rw [hL_apply, abs_mul, abs_of_nonneg (by positivity)]
        have hfv : |φStar j v| ≤ M * ‖v‖ :=
          (Real.norm_eq_abs _ ▸ (φStar j).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hφStar_norm j) (norm_nonneg v))
        calc c⁻¹ * (d : ℝ) ^ α * |φStar j v|
          _ ≤ c⁻¹ * (d : ℝ) ^ α * (M * ‖v‖) := by gcongr
          _ = c⁻¹ * M * (d : ℝ) ^ α * ‖v‖ := by ring
      have hG_cd : ContDiff ℝ k G := contDiff_const.mul (hf_cd.comp L.contDiff)
      rw [memCkUnitBall_iff]
      refine ⟨hG_cd, fun ℓ hℓ u ↦ ?_⟩
      have hG_eq : G = ρ⁻¹ • (f ∘ L) := rfl
      rw [hG_eq, iteratedFDeriv_const_smul_apply
          ((hf_cd.comp L.contDiff).of_le (by exact_mod_cast hℓ)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hcomp := norm_iteratedFDeriv_comp_clm_le L (by positivity) hL_coord hf_cd hf_bd hℓ u
      have hpow_le : ((d : ℝ) * (c⁻¹ * M * (d : ℝ) ^ α)) ^ ℓ ≤ ρ := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hstep1 : ((d : ℝ) * (c⁻¹ * M * (d : ℝ) ^ α)) ^ ℓ =
            (c⁻¹ * M) ^ ℓ * (d : ℝ) ^ ((α + 1) * (ℓ : ℝ)) := by
          rw [show (d : ℝ) * (c⁻¹ * M * (d : ℝ) ^ α) = (c⁻¹ * M) * (d : ℝ) ^ (α + 1) by
            rw [Real.rpow_add hd_pos, Real.rpow_one]; ring]
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (α + 1)) ℓ, ← Real.rpow_mul hd_pos.le]
        have h1 : (c⁻¹ * M) ^ ℓ ≤ (max 1 (c⁻¹ * M)) ^ k :=
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) ℓ).trans
            (pow_le_pow_right₀ (le_max_left _ _) hℓ)
        have h2 : (d : ℝ) ^ ((α + 1) * (ℓ : ℝ)) ≤ (d : ℝ) ^ ((α + 1) * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hd1
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ) (by linarith))
        rw [hstep1]
        exact mul_le_mul h1 h2 (Real.rpow_nonneg hd_pos.le _) (by positivity)
      calc ρ⁻¹ * ‖iteratedFDeriv ℝ ℓ (f ∘ L) u‖
        _ ≤ ρ⁻¹ * ((d : ℝ) * (c⁻¹ * M * (d : ℝ) ^ α)) ^ ℓ :=
            mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hρ_pos.le)
        _ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hρ_pos.le)
        _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
    · change ρ⁻¹ * g (clampUnitCube d (L u.1)) = ρ⁻¹ * f (L u.1)
      rw [clampUnitCube_eq_of_mem_ckZeroCubeUnitBall hf_cd.continuous hf0 hgf (L u.1)]

/-- Infinite-dimensional uniform-norm lower bound: if $\mathcal{K} \subseteq \mathcal{X}$ is
compact and contains $\alpha$-hypercubes, then for every $k \in \mathbb{N}$ there exists $R > 0$
such that for all $n \ge 2$,
$R (\log n)^{-(\alpha + 1)k} \le d_n(\mathcal{U}(C^k(\mathcal{K})))_{C(\mathcal{K})} \le
s_n(\mathcal{U}(C^k(\mathcal{K})))_{C(\mathcal{K})}$. -/
theorem thm_ol_uniform {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    {𝒦 : Set 𝒳} [CompactSpace 𝒦] {α : ℝ} (hK : ContainsAlphaHypercubes 𝒦 α) (k : ℕ) :
    ∃ R > 0, ∀ n : ℕ, 2 ≤ n →
      R * (Real.log (n : ℝ)) ^ (-((α + 1) * (k : ℝ))) ≤
        contNonlinearWidth (ckTraceUnitBall 𝒦 k) n ∧
      contNonlinearWidth (ckTraceUnitBall 𝒦 k) n ≤
        samplingNonlinearWidth (ckTraceUnitBall 𝒦 k) (fun g (u : 𝒦) ↦ g u) n := by
  have hα_pos : 0 < α := (containsAlphaHypercubes_iff.mp hK).1
  have hK_ne : Nonempty 𝒦 := by
    obtain ⟨_, _, _, c, _, hcube⟩ := containsAlphaHypercubes_iff.mp hK
    obtain ⟨φ, _, _, hmem⟩ := hcube 1 le_rfl
    have h0 := hmem (fun _ ↦ 0) fun _ ↦ ⟨le_rfl, zero_le_one⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_smul,
      smul_zero] at h0
    exact ⟨⟨0, h0⟩⟩
  obtain ⟨R₀, hR₀_pos, hemb⟩ := lem_embedding_cube hK k
  obtain ⟨Q, hQ_pos, hcube_width⟩ := thm_continuous_width_ckZero_sup k
  let lam : ℝ := (α + 1) * (k : ℝ)
  have hlam : 0 ≤ lam := mul_nonneg (by linarith) (Nat.cast_nonneg k)
  refine ⟨Q * R₀⁻¹ * (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)), by positivity, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  let d : ℕ := max 1 ⌊Real.log (n : ℝ)⌋₊
  have hd1 : 1 ≤ d := le_max_left 1 _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  obtain ⟨ι_d, h_d, hh_cont, hι_inv, _, hι_mem⟩ := hemb hd1
  let ρ : ℝ := R₀ * (d : ℝ) ^ lam
  have hρ_pos : 0 < ρ := by positivity
  have hwidth_le : contNonlinearWidth (ckZeroCubeUnitBall d k) n ≤
      ρ * contNonlinearWidth (ckTraceUnitBall 𝒦 k) n := by
    have he_le : eContNonlinearWidth (ckZeroCubeUnitBall d k) n ≤
        ENNReal.ofReal ρ * eContNonlinearWidth (ckTraceUnitBall 𝒦 k) n := by
      have : Nonempty {E : C(𝒦, ℝ) → EuclideanSpace ℝ (Fin n) //
          ContinuousOn E (ckTraceUnitBall 𝒦 k)} := ⟨⟨fun _ ↦ 0, continuousOn_const⟩⟩
      have : Nonempty (EuclideanSpace ℝ (Fin n) → C(𝒦, ℝ)) := ⟨fun _ ↦ 0⟩
      rw [eContNonlinearWidth_def, eContNonlinearWidth_def]
      conv_rhs => rw [ENNReal.mul_iInf (by simp [ENNReal.ofReal_ne_top])]
      refine le_iInf fun enc ↦ ?_
      rw [ENNReal.mul_iInf (by simp [ENNReal.ofReal_ne_top])]
      refine le_iInf fun dec ↦ ?_
      let scaleMap : C(unitCube d, ℝ) → C(𝒦, ℝ) := fun g ↦ ρ⁻¹ • ι_d g
      have hscale_cont : Continuous scaleMap := ι_d.continuous.const_smul ρ⁻¹
      let enc' : C(unitCube d, ℝ) → EuclideanSpace ℝ (Fin n) := fun g ↦ enc.1 (scaleMap g)
      have henc'_cont : ContinuousOn enc' (ckZeroCubeUnitBall d k) :=
        enc.2.comp hscale_cont.continuousOn fun g hg ↦ hι_mem g hg
      let h_cont : C(unitCube d, 𝒦) := ⟨h_d, hh_cont⟩
      let dec' : EuclideanSpace ℝ (Fin n) → C(unitCube d, ℝ) :=
        fun w ↦ ρ • (dec w).comp h_cont
      have herr : eWorstError (ckZeroCubeUnitBall d k) enc' dec' ≤
          ENNReal.ofReal ρ * eWorstError (ckTraceUnitBall 𝒦 k) enc.1 dec := by
        rw [eWorstError_def]
        refine iSup₂_le fun g hg ↦ ?_
        have hdist : dist g (dec' (enc' g)) ≤
            ρ * dist (scaleMap g) (dec (enc.1 (scaleMap g))) := by
          rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _
            (mul_nonneg hρ_pos.le (norm_nonneg _))]
          intro y
          have hgy : g y = ρ * (scaleMap g) (h_d y) := by
            change g y = ρ * (ρ⁻¹ * (ι_d g) (h_d y))
            rw [hι_inv g y, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
          have hdec : dec' (enc' g) y = ρ * (dec (enc.1 (scaleMap g))) (h_d y) := rfl
          rw [ContinuousMap.sub_apply, hgy, hdec, ← mul_sub, Real.norm_eq_abs, abs_mul,
            abs_of_pos hρ_pos]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using
              (scaleMap g - dec (enc.1 (scaleMap g))).norm_coe_le_norm (h_d y))
            hρ_pos.le
        calc edist g (dec' (enc' g))
          _ = ENNReal.ofReal (dist g (dec' (enc' g))) := edist_dist g _
          _ ≤ ENNReal.ofReal (ρ * dist (scaleMap g) (dec (enc.1 (scaleMap g)))) :=
              ENNReal.ofReal_le_ofReal hdist
          _ = ENNReal.ofReal ρ * edist (scaleMap g) (dec (enc.1 (scaleMap g))) := by
              rw [ENNReal.ofReal_mul hρ_pos.le, edist_dist]
          _ ≤ ENNReal.ofReal ρ * eWorstError (ckTraceUnitBall 𝒦 k) enc.1 dec := by
              gcongr
              exact edist_le_eWorstError (hι_mem g hg)
      let encS : {E : C(unitCube d, ℝ) → EuclideanSpace ℝ (Fin n) //
          ContinuousOn E (ckZeroCubeUnitBall d k)} := ⟨enc', henc'_cont⟩
      exact (iInf_le_of_le encS (iInf_le _ dec')).trans herr
    have hlt_K := eContNonlinearWidth_lt_top (isBounded_ckTraceUnitBall 𝒦 k) n
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt_K.ne) he_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ_pos.le, ← contNonlinearWidth_def,
      ← contNonlinearWidth_def] at hto
  have hcube_ge := hcube_width hd1 hn1
  rw [widthLowerRate_top_top] at hcube_ge
  have hge_d : Q * R₀⁻¹ * (d : ℝ) ^ (-lam) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) ≤
      contNonlinearWidth (ckTraceUnitBall 𝒦 k) n := by
    have h1 : Q * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) ≤
        ρ * contNonlinearWidth (ckTraceUnitBall 𝒦 k) n := hcube_ge.trans hwidth_le
    have h2 : ρ⁻¹ * (Q * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ)))) ≤
        contNonlinearWidth (ckTraceUnitBall 𝒦 k) n := by
      calc ρ⁻¹ * (Q * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))))
        _ ≤ ρ⁻¹ * (ρ * contNonlinearWidth (ckTraceUnitBall 𝒦 k) n) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ_pos.le)
        _ = contNonlinearWidth (ckTraceUnitBall 𝒦 k) n := by
            rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
    refine h2.trans_eq' ?_
    dsimp [ρ]
    rw [mul_inv, Real.rpow_neg hd_pos.le]
    ring
  have hlog_ge := log_choice_rate_ge (k := k) hn hlam
  refine ⟨?_, ?_⟩
  · calc (Q * R₀⁻¹ * (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ))) *
          (Real.log (n : ℝ)) ^ (-lam)
      _ = (Q * R₀⁻¹) *
            ((2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)) * (Real.log (n : ℝ)) ^ (-lam)) := by
          ring
      _ ≤ (Q * R₀⁻¹) * ((d : ℝ) ^ (-lam) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ = Q * R₀⁻¹ * (d : ℝ) ^ (-lam) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) := by ring
      _ ≤ contNonlinearWidth (ckTraceUnitBall 𝒦 k) n := hge_d
  refine contNonlinearWidth_le_samplingNonlinearWidth_of_continuousOn
    (isBounded_ckTraceUnitBall 𝒦 k) (fun u₀ ↦ ?_) n
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have hcont_eval : Continuous fun g : C(𝒦, ℝ) ↦ g u₀ := by
    rw [Metric.continuous_iff]
    intro g ε hε
    refine ⟨ε, hε, fun g' hdist ↦ ?_⟩
    rw [Real.dist_eq, ← ContinuousMap.sub_apply]
    exact ((g' - g).norm_coe_le_norm u₀).trans_lt (by simpa [dist_eq_norm] using hdist)
  exact hcont_eval.comp continuous_subtype_val

/-! ### Infinite-Dimensional Gaussian Lower Bounds (Lemma D.1, Theorem 2.12, Theorem D.2) -/

/-- Unit ball $\mathcal{U}(C^k(\mathcal{X}))$ viewed inside $L^p_\mu(\mathcal{X})$. -/
def ckUnitBallGaussianLp {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] (μ : Measure 𝒳) (p : ℝ≥0∞) (k : ℕ) : Set (Lp ℝ p μ) :=
  {h | ∃ G : 𝒳 → ℝ, MemCkUnitBall k G ∧ (h : 𝒳 → ℝ) =ᵐ[μ] G}

theorem mem_ckUnitBallGaussianLp_iff {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} {p : ℝ≥0∞} {k : ℕ} {h : Lp ℝ p μ} :
    h ∈ ckUnitBallGaussianLp μ p k ↔
      ∃ G : 𝒳 → ℝ, MemCkUnitBall k G ∧ (h : 𝒳 → ℝ) =ᵐ[μ] G := by rfl

theorem isBounded_ckUnitBallGaussianLp {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Bornology.IsBounded (ckUnitBallGaussianLp μ p k) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ p μ)]
  refine ⟨1, fun h hh ↦ ?_⟩
  obtain ⟨G, hG, hae⟩ := mem_ckUnitBallGaussianLp_iff.mp hh
  have he : eLpNorm (h : 𝒳 → ℝ) p μ ≤ 1 := by
    rw [eLpNorm_congr_ae hae]
    have hG_cd : ContDiff ℝ k G := (memCkUnitBall_iff.mp hG).1
    have hle := eLpNorm_le_of_ae_bound (μ := μ) (p := p) (C := 1)
      hG_cd.continuous.aestronglyMeasurable
      (.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hG.abs_apply_le_one u)
    have huniv : μ Set.univ = 1 := measure_univ
    rwa [huniv, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one] at hle
  rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using he)

/-- Canonical point evaluation of `h : Lp ℝ p μ` for an open-positive measure `μ`: whenever `h`
agrees `μ`-a.e. with a continuous functional `G : 𝒳 → ℝ`, that representative is unique everywhere
on `𝒳` (`Continuous.ae_eq_iff_eq`). -/
def operatorPointEval {𝒳 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {p : ℝ≥0∞} (h : Lp ℝ p μ) (u : 𝒳) : ℝ := by
  classical
  exact if hex : ∃ G : 𝒳 → ℝ, Continuous G ∧ (h : 𝒳 → ℝ) =ᵐ[μ] G
    then (Classical.choose hex) u else 0

theorem operatorPointEval_def {𝒳 : Type*} [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {p : ℝ≥0∞} (h : Lp ℝ p μ) (u : 𝒳) :
    operatorPointEval h u =
      @dite ℝ (∃ G : 𝒳 → ℝ, Continuous G ∧ (h : 𝒳 → ℝ) =ᵐ[μ] G) (Classical.propDecidable _)
        (fun hex ↦ (Classical.choose hex) u) (fun _ ↦ 0) := by rfl

theorem operatorPointEval_eq_of_continuous {𝒳 : Type*} [TopologicalSpace 𝒳]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} [μ.IsOpenPosMeasure]
    {p : ℝ≥0∞} {h : Lp ℝ p μ} {G : 𝒳 → ℝ} (hG : Continuous G) (hae : (h : 𝒳 → ℝ) =ᵐ[μ] G)
    (u : 𝒳) :
    operatorPointEval h u = G u := by
  classical
  have hex : ∃ G' : 𝒳 → ℝ, Continuous G' ∧ (h : 𝒳 → ℝ) =ᵐ[μ] G' := ⟨G, hG, hae⟩
  rw [operatorPointEval_def, dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Classical.choose_spec hex
  exact congrFun ((hspec.1.ae_eq_iff_eq μ hG).mp (hspec.2.symm.trans hae)) u

/-- Canonical continuous linear embedding `(EuclideanSpace ℝ (Fin d) →ᵇ ℝ) →L[ℝ] Lp ℝ p μ`
induced by precomposition with `Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def ckEmbeddingLp {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] (μ : Measure 𝒳) [IsFiniteMeasure μ] (d : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) →L[ℝ] Lp ℝ p μ :=
  (BoundedContinuousFunction.toLp p μ ℝ).comp
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨Ψ, Ψ.continuous⟩)

theorem ckEmbeddingLp_def {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] (μ : Measure 𝒳) [IsFiniteMeasure μ] (d : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ckEmbeddingLp μ d p Ψ =
      (BoundedContinuousFunction.toLp p μ ℝ).comp
        (BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨Ψ, Ψ.continuous⟩) := by rfl

theorem ckEmbeddingLp_coeFn {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ] {d : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    (ckEmbeddingLp μ d p Ψ f : 𝒳 → ℝ) =ᵐ[μ] fun u ↦ f (Ψ u) := by
  simpa [ckEmbeddingLp_def, Function.comp_def] using
    BoundedContinuousFunction.coeFn_toLp p μ ℝ (f.compContinuous ⟨Ψ, Ψ.continuous⟩)

theorem ckEmbeddingLp_eq_compMeasurePreserving {𝒳 : Type*} [NormedAddCommGroup 𝒳]
    [NormedSpace ℝ 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] {μ : Measure 𝒳}
    [IsFiniteMeasure μ] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (mpΨ : MeasurePreserving Ψ μ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ckEmbeddingLp μ d p Ψ f =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ mpΨ (bcfToGaussianLp d p f) := by
  apply Lp.ext
  have h1 := ckEmbeddingLp_coeFn (μ := μ) (p := p) Ψ f
  have h2 := MeasureTheory.Lp.coeFn_compMeasurePreserving (bcfToGaussianLp d p f) mpΨ
  have h3 := mpΨ.quasiMeasurePreserving.ae_eq_comp (bcfToGaussianLp_coeFn (d := d) (p := p) f)
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
  exact hu1.trans (hu3.symm.trans hu2.symm)

theorem norm_ckEmbeddingLp {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ] {d : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (mpΨ : MeasurePreserving Ψ μ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ‖ckEmbeddingLp μ d p Ψ f‖ = ‖bcfToGaussianLp d p f‖ := by
  rw [ckEmbeddingLp_eq_compMeasurePreserving mpΨ f, LinearIsometry.norm_map]

private lemma exists_condExp_projLp {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (mpΨ : MeasurePreserving Ψ μ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∃ proj : Lp ℝ p μ → Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))),
      ∀ (h : Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) (w : Lp ℝ p μ),
        edist h (proj w) ≤
          edist (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ mpΨ h) w := by
  classical
  have hmΨ : MeasurableSpace.comap Ψ inferInstance ≤ ‹MeasurableSpace 𝒳› :=
    Ψ.continuous.measurable.comap_le
  have hmem_proj : ∀ w : Lp ℝ p μ, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      StronglyMeasurable g ∧
      μ[(w : 𝒳 → ℝ) | MeasurableSpace.comap Ψ inferInstance] = g ∘ Ψ ∧
      MemLp g p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro w
    have hsm_ce : StronglyMeasurable[MeasurableSpace.comap Ψ inferInstance]
        (μ[(w : 𝒳 → ℝ) | MeasurableSpace.comap Ψ inferInstance]) :=
      stronglyMeasurable_condExp
    obtain ⟨g, hg_sm, hcomp⟩ := hsm_ce.exists_eq_measurable_comp
    have hcomp' : μ[(w : 𝒳 → ℝ) | MeasurableSpace.comap Ψ inferInstance] = g ∘ Ψ := hcomp
    have he_le : eLpNorm g p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        eLpNorm (w : 𝒳 → ℝ) p μ := by
      rw [← eLpNorm_comp_measurePreserving hg_sm.aestronglyMeasurable mpΨ, ← hcomp']
      exact eLpNorm_condExp_le_eLpNorm (w : 𝒳 → ℝ) Fact.out
    have hg_mem : MemLp g p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      he_le.trans_lt (Lp.eLpNorm_lt_top w)
    exact ⟨g, hg_sm, hcomp', hg_mem⟩
  let proj : Lp ℝ p μ → Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    fun w ↦ (hmem_proj w).choose_spec.2.2.toLp (hmem_proj w).choose
  refine ⟨proj, fun h w ↦ ?_⟩
  let Φ : Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℝ] Lp ℝ p μ :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ mpΨ
  let gw := (hmem_proj w).choose
  have hgw_eq : μ[(w : 𝒳 → ℝ) | MeasurableSpace.comap Ψ inferInstance] = gw ∘ Ψ :=
    (hmem_proj w).choose_spec.2.1
  have hgw_mem : MemLp gw p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (hmem_proj w).choose_spec.2.2
  have hΦ_proj_ae :
      (Φ (proj w) : 𝒳 → ℝ) =ᵐ[μ] μ[(w : 𝒳 → ℝ) | MeasurableSpace.comap Ψ inferInstance] := by
    have h1 : (Φ (proj w) : 𝒳 → ℝ) =ᵐ[μ] (proj w : EuclideanSpace ℝ (Fin d) → ℝ) ∘ Ψ :=
      MeasureTheory.Lp.coeFn_compMeasurePreserving (proj w) mpΨ
    have h2 : (proj w : EuclideanSpace ℝ (Fin d) → ℝ) ∘ Ψ =ᵐ[μ] gw ∘ Ψ :=
      mpΨ.quasiMeasurePreserving.ae_eq_comp hgw_mem.coeFn_toLp
    filter_upwards [h1, h2] with u hu1 hu2
    exact hu1.trans (hu2.trans (congrFun hgw_eq.symm u))
  have hΦh_ae : (Φ h : 𝒳 → ℝ) =ᵐ[μ] fun u ↦ (h : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ u) :=
    MeasureTheory.Lp.coeFn_compMeasurePreserving h mpΨ
  have hcomp_sm : StronglyMeasurable[MeasurableSpace.comap Ψ inferInstance]
      (fun u : 𝒳 ↦ (h : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ u)) :=
    (Lp.stronglyMeasurable h).comp_measurable (Measurable.of_comap_le le_rfl)
  have hcomp_int : Integrable (fun u : 𝒳 ↦ (h : EuclideanSpace ℝ (Fin d) → ℝ) (Ψ u)) μ :=
    ((Lp.memLp (Φ h)).integrable Fact.out).congr hΦh_ae
  have hΦh_ce : μ[(Φ h : 𝒳 → ℝ) | MeasurableSpace.comap Ψ inferInstance] =ᵐ[μ] (Φ h : 𝒳 → ℝ) := by
    refine (condExp_congr_ae hΦh_ae).trans ?_
    rw [condExp_of_stronglyMeasurable hmΨ hcomp_sm hcomp_int]
    exact hΦh_ae.symm
  have hw_int : Integrable (w : 𝒳 → ℝ) μ := (Lp.memLp w).integrable Fact.out
  have hΦh_int : Integrable (Φ h : 𝒳 → ℝ) μ := (Lp.memLp (Φ h)).integrable Fact.out
  have hce_sub : μ[(Φ h : 𝒳 → ℝ) - (w : 𝒳 → ℝ) | MeasurableSpace.comap Ψ inferInstance] =ᵐ[μ]
      (Φ h : 𝒳 → ℝ) - (Φ (proj w) : 𝒳 → ℝ) := by
    have hsub := condExp_sub hΦh_int hw_int (MeasurableSpace.comap Ψ inferInstance)
    filter_upwards [hsub, hΦh_ce, hΦ_proj_ae] with u hs h1 h2
    rw [hs, Pi.sub_apply, h1, Pi.sub_apply, h2]
  have hed_eq : edist h (proj w) = edist (Φ h) (Φ (proj w)) :=
    (Φ.isometry.edist_eq h (proj w)).symm
  rw [hed_eq, Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae hce_sub.symm]
  exact eLpNorm_condExp_le_eLpNorm ((Φ h : 𝒳 → ℝ) - (w : 𝒳 → ℝ)) Fact.out

/-- Gaussian operator-space embedding via covariance-whitened projections: on any Banach space
$\mathcal{X}$ with probability measure $\mu$ admitting covariance-whitened linear projections
`Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d)` satisfying `μ.map Ψ = stdGaussian` and coordinate bounds
`|Ψ v j| ≤ C₀ d^{α+1} ‖v‖`, there exists $R > 0$ such that precomposition with `Ψ` embeds
$C^k(\mathbb{R}^d)$ into $C^k(\mathcal{X})$ with norm growth at most $R d^{k(\alpha+2)}$ and
isometrically into $L^p_\mu(\mathcal{X})$ for all $1 \le p \le \infty$. -/
theorem lemma_embed_ck_gaussian {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α)
    (hwhit : ∃ C₀ > 0, ∀ d : ℕ, 1 ≤ d →
      ∃ Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d),
        μ.map Ψ = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
        ∀ j : Fin d, ∀ v : 𝒳, |Ψ v j| ≤ C₀ * (d : ℝ) ^ (α + 1) * ‖v‖)
    (k : ℕ) :
    ∃ R > 0, ∀ {d : ℕ}, 1 ≤ d →
      ∃ Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d),
        MeasurePreserving Ψ μ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
        (∀ f ∈ ckRdUnitBall d k,
          MemCkUnitBall k ((R * (d : ℝ) ^ ((α + 2) * (k : ℝ)))⁻¹ • (f ∘ Ψ))) ∧
        (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ∀ f ∈ ckRdUnitBall d k,
          ((R * (d : ℝ) ^ ((α + 2) * (k : ℝ)))⁻¹ • ckEmbeddingLp μ d p Ψ f) ∈
            ckUnitBallGaussianLp μ p k) := by
  obtain ⟨C₀, hC₀_pos, hΨ⟩ := hwhit
  refine ⟨(max 1 C₀) ^ k, by positivity, ?_⟩
  intro d hd
  obtain ⟨Ψ, hmap, hcoord⟩ := hΨ d hd
  have mpΨ : MeasurePreserving Ψ μ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨Ψ.continuous.measurable, hmap⟩
  let ρ : ℝ := (max 1 C₀) ^ k * (d : ℝ) ^ ((α + 2) * (k : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hρ_pos : 0 < ρ := by positivity
  have hmem : ∀ f ∈ ckRdUnitBall d k, MemCkUnitBall k (ρ⁻¹ • (f ∘ Ψ)) := by
    intro f hf
    obtain ⟨hf_cd, hf_bd⟩ := mem_ckRdUnitBall_iff.mp hf
    rw [memCkUnitBall_iff]
    refine ⟨contDiff_const.smul (hf_cd.comp Ψ.contDiff), fun ℓ hℓ u ↦ ?_⟩
    rw [iteratedFDeriv_const_smul_apply
        ((hf_cd.comp Ψ.contDiff).of_le (by exact_mod_cast hℓ)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    have hcomp := norm_iteratedFDeriv_comp_clm_le Ψ (by positivity) hcoord hf_cd hf_bd hℓ u
    have hpow_le : ((d : ℝ) * (C₀ * (d : ℝ) ^ (α + 1))) ^ ℓ ≤ ρ := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hpow_d : (d : ℝ) ^ (α + 2) = (d : ℝ) * (d : ℝ) ^ (α + 1) := by
        rw [show α + 2 = 1 + (α + 1) by ring, Real.rpow_add hd_pos, Real.rpow_one]
      have hstep : ((d : ℝ) * (C₀ * (d : ℝ) ^ (α + 1))) ^ ℓ =
          C₀ ^ ℓ * (d : ℝ) ^ ((α + 2) * (ℓ : ℝ)) := by
        rw [show (d : ℝ) * (C₀ * (d : ℝ) ^ (α + 1)) = C₀ * (d : ℝ) ^ (α + 2) by
          rw [hpow_d]; ring]
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (α + 2)) ℓ, ← Real.rpow_mul hd_pos.le]
      have h1 : C₀ ^ ℓ ≤ (max 1 C₀) ^ k :=
        (pow_le_pow_left₀ hC₀_pos.le (le_max_right _ _) ℓ).trans
          (pow_le_pow_right₀ (le_max_left _ _) hℓ)
      have h2 : (d : ℝ) ^ ((α + 2) * (ℓ : ℝ)) ≤ (d : ℝ) ^ ((α + 2) * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hd1
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ) (by linarith))
      rw [hstep]
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hd_pos.le _) (by positivity)
    calc ρ⁻¹ * ‖iteratedFDeriv ℝ ℓ (f ∘ Ψ) u‖
      _ ≤ ρ⁻¹ * ((d : ℝ) * (C₀ * (d : ℝ) ^ (α + 1))) ^ ℓ :=
          mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hρ_pos.le)
      _ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hρ_pos.le)
      _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
  refine ⟨Ψ, mpΨ, hmem, fun p _ f hf ↦ ?_⟩
  rw [mem_ckUnitBallGaussianLp_iff]
  refine ⟨ρ⁻¹ • (f ∘ Ψ), hmem f hf, ?_⟩
  filter_upwards [Lp.coeFn_smul ρ⁻¹ (ckEmbeddingLp μ d p Ψ f),
    ckEmbeddingLp_coeFn (μ := μ) (p := p) Ψ f] with u hsm hfn
  rw [hsm, Pi.smul_apply, smul_eq_mul, hfn, Pi.smul_apply, Function.comp_apply, smul_eq_mul]

theorem lp2GaussianMeasure_whitening {α : ℝ} (hα : 1 / 2 < α) :
    ∃ C₀ > 0, ∀ d : ℕ, 1 ≤ d →
      ∃ Ψ : ℓ²(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d),
        (lp2GaussianMeasure α hα).map Ψ =
          ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
        ∀ j : Fin d, ∀ v : ℓ²(ℕ, ℝ), |Ψ v j| ≤ C₀ * (d : ℝ) ^ (α + 1) * ‖v‖ := by
  refine ⟨1, zero_lt_one, fun d hd ↦ ⟨lp2WhiteningCLM d α,
    lp2GaussianMeasure_map_lp2WhiteningCLM d hα, fun j v ↦ ?_⟩⟩
  have h1 : |lp2WhiteningCoordCLM d α j v| ≤ (d : ℝ) ^ α * ‖v‖ := by
    simpa [Real.norm_eq_abs] using
      ((lp2WhiteningCoordCLM d α j).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_lp2WhiteningCoordCLM_le (by linarith) j) (norm_nonneg v))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d : ℝ) ^ α ≤ (d : ℝ) ^ (α + 1) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  calc |lp2WhiteningCLM d α v j|
    _ = |lp2WhiteningCoordCLM d α j v| := by
        rw [lp2WhiteningCLM_apply, lp2WhiteningCoordCLM_apply]
    _ ≤ (d : ℝ) ^ α * ‖v‖ := h1
    _ ≤ 1 * (d : ℝ) ^ (α + 1) * ‖v‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg v)

/-- Infinite-dimensional Gaussian sampling $n$-width lower bound: under polynomial covariance
whitening at rate $\alpha > 0$, for every $k \in \mathbb{N}$ and $1 \le p \le \infty$, there exists
$R > 0$ such that for all $n \ge 2$,
$R (\log n)^{-(\alpha + 3)k} \le s_n(\mathcal{U}(C^k(\mathcal{X})))_{L^p_\mu(\mathcal{X})}$. -/
theorem thm_ol_gaussian {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {α : ℝ} (hα : 0 < α)
    (hwhit : ∃ C₀ > 0, ∀ d : ℕ, 1 ≤ d →
      ∃ Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d),
        μ.map Ψ = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
        ∀ j : Fin d, ∀ v : 𝒳, |Ψ v j| ≤ C₀ * (d : ℝ) ^ (α + 1) * ‖v‖)
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) [Fact (1 ≤ p)] :
    ∃ R > 0, ∀ n : ℕ, 2 ≤ n →
      R * (Real.log (n : ℝ)) ^ (-((α + 3) * (k : ℝ))) ≤
        samplingNonlinearWidth (ckUnitBallGaussianLp μ p k) operatorPointEval n := by
  obtain ⟨R₀, hR₀_pos, hemb⟩ := lemma_embed_ck_gaussian hα hwhit k
  obtain ⟨C, hC_pos, hpair⟩ := exists_ckRdUnitBall_collision_pair k
  let lam : ℝ := (α + 3) * (k : ℝ)
  have hlam : 0 ≤ lam := mul_nonneg (by linarith) (Nat.cast_nonneg k)
  refine ⟨(C / 2) * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)),
    by positivity, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  let d : ℕ := max 1 ⌊Real.log (n : ℝ)⌋₊
  have hd1 : 1 ≤ d := le_max_left 1 _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  obtain ⟨Ψ, mpΨ, -, hmem_lp⟩ := hemb hd1
  let ρ : ℝ := R₀ * (d : ℝ) ^ ((α + 2) * (k : ℝ))
  have hρ_pos : 0 < ρ := by positivity
  have hcoll : samplingNonlinearWidth (ckUnitBallGaussianLp μ p k) operatorPointEval n ≥
      (C / 2) * ρ⁻¹ * widthLowerRate d k p ⊤ n := by
    refine le_samplingNonlinearWidth_of_collision_pair (isBounded_ckUnitBallGaussianLp μ p k)
      fun z ↦ ?_
    obtain ⟨f, hf, g, hg, hfg_eq, hdist⟩ := hpair hd1 hn1 p hp (fun i ↦ Ψ (z i))
    let f_lp : Lp ℝ p μ := ρ⁻¹ • ckEmbeddingLp μ d p Ψ f
    let g_lp : Lp ℝ p μ := ρ⁻¹ • ckEmbeddingLp μ d p Ψ g
    have hf_mem : f_lp ∈ ckUnitBallGaussianLp μ p k := hmem_lp p f hf
    have hg_mem : g_lp ∈ ckUnitBallGaussianLp μ p k := hmem_lp p g hg
    have hf_ae : (f_lp : 𝒳 → ℝ) =ᵐ[μ] fun u ↦ ρ⁻¹ * f (Ψ u) := by
      filter_upwards [Lp.coeFn_smul ρ⁻¹ (ckEmbeddingLp μ d p Ψ f),
        ckEmbeddingLp_coeFn (μ := μ) (p := p) Ψ f] with u hsm hfn
      rw [hsm, Pi.smul_apply, smul_eq_mul, hfn]
    have hg_ae : (g_lp : 𝒳 → ℝ) =ᵐ[μ] fun u ↦ ρ⁻¹ * g (Ψ u) := by
      filter_upwards [Lp.coeFn_smul ρ⁻¹ (ckEmbeddingLp μ d p Ψ g),
        ckEmbeddingLp_coeFn (μ := μ) (p := p) Ψ g] with u hsm hfn
      rw [hsm, Pi.smul_apply, smul_eq_mul, hfn]
    refine ⟨f_lp, hf_mem, g_lp, hg_mem, fun i ↦ ?_, ?_⟩
    · have hf_cont : Continuous fun u ↦ ρ⁻¹ * f (Ψ u) :=
        continuous_const.mul (f.continuous.comp Ψ.continuous)
      have hg_cont : Continuous fun u ↦ ρ⁻¹ * g (Ψ u) :=
        continuous_const.mul (g.continuous.comp Ψ.continuous)
      rw [operatorPointEval_eq_of_continuous hf_cont hf_ae (z i),
        operatorPointEval_eq_of_continuous hg_cont hg_ae (z i), hfg_eq i]
    · have hdist_eq :
          dist f_lp g_lp = ρ⁻¹ * dist (bcfToGaussianLp d p f) (bcfToGaussianLp d p g) := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), norm_ckEmbeddingLp mpΨ (f - g),
          map_sub]
      rw [hdist_eq]
      have hmul : 2 * ((C / 2) * ρ⁻¹ * widthLowerRate d k p ⊤ n) =
          ρ⁻¹ * (C * widthLowerRate d k p ⊤ n) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hρ_pos.le)
  have hrate_ge := widthLowerRate_p_top_ge hd1 hp (k := k) (n := n)
  have hlog_ge := log_choice_rate_ge (k := k) hn hlam
  have hρ_inv : ρ⁻¹ = R₀⁻¹ * (d : ℝ) ^ (-((α + 2) * (k : ℝ))) := by
    dsimp [ρ]
    rw [mul_inv, Real.rpow_neg hd_pos.le]
  have hd_split : (d : ℝ) ^ (-((α + 2) * (k : ℝ))) * (d : ℝ) ^ (-(k : ℝ)) = (d : ℝ) ^ (-lam) := by
    rw [← Real.rpow_add hd_pos]
    congr 1
    dsimp [lam]
    ring
  calc (C / 2) * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)) *
        (Real.log (n : ℝ)) ^ (-lam)
    _ = ((C / 2) * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ))) *
          ((2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)) * (Real.log (n : ℝ)) ^ (-lam)) := by ring
    _ ≤ ((C / 2) * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ))) *
          ((d : ℝ) ^ (-lam) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    _ = (C / 2) * ρ⁻¹ *
          ((2 : ℝ) ^ (-(k : ℝ)) * (d : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ)))) := by
        rw [hρ_inv, ← hd_split]; ring
    _ ≤ (C / 2) * ρ⁻¹ * widthLowerRate d k p ⊤ n :=
        mul_le_mul_of_nonneg_left hrate_ge (by positivity)
    _ ≤ samplingNonlinearWidth (ckUnitBallGaussianLp μ p k) operatorPointEval n := hcoll

/-- Non-vacuous concrete instantiation of `thm_ol_gaussian` on the infinite-dimensional
separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ equipped with the centered Gaussian
measure `lp2GaussianMeasure α hα` ($\alpha > 1/2$). -/
theorem thm_ol_gaussian_lp2 {α : ℝ} (hα : 1 / 2 < α) (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    [Fact (1 ≤ p)] :
    ∃ R > 0, ∀ n : ℕ, 2 ≤ n →
      R * (Real.log (n : ℝ)) ^ (-((α + 3) * (k : ℝ))) ≤
        samplingNonlinearWidth (ckUnitBallGaussianLp (lp2GaussianMeasure α hα) p k)
          operatorPointEval n :=
  thm_ol_gaussian (by linarith) (lp2GaussianMeasure_whitening hα) k hp

/-- Infinite-dimensional Gaussian continuous $n$-width lower bound: under polynomial covariance
whitening at rate $\alpha > 0$, for every $k \in \mathbb{N}$ and $1 \le p < \infty$, there exists
$C > 0$ such that for all $n \ge 2$,
$C n^{-1/p} (\log n)^{-(\alpha + 3)k} \le
d_n(\mathcal{U}(C^k(\mathcal{X})))_{L^p_\mu(\mathcal{X})}$. -/
theorem thm_lp_gauss {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳]
    [MeasurableSpace 𝒳] [BorelSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α)
    (hwhit : ∃ C₀ > 0, ∀ d : ℕ, 1 ≤ d →
      ∃ Ψ : 𝒳 →L[ℝ] EuclideanSpace ℝ (Fin d),
        μ.map Ψ = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
        ∀ j : Fin d, ∀ v : 𝒳, |Ψ v j| ≤ C₀ * (d : ℝ) ^ (α + 1) * ‖v‖)
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) [Fact (1 ≤ p)] :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (-(p⁻¹).toReal) * (Real.log (n : ℝ)) ^ (-((α + 3) * (k : ℝ))) ≤
        contNonlinearWidth (ckUnitBallGaussianLp μ p k) n := by
  obtain ⟨R₀, hR₀_pos, hemb⟩ := lemma_embed_ck_gaussian hα hwhit k
  obtain ⟨C₀, hC₀_pos, hfin⟩ := contNonlinearWidth_ckRd_lp_ge k hp hp_top
  let lam : ℝ := (α + 3) * (k : ℝ)
  have hlam : 0 ≤ lam := mul_nonneg (by linarith) (Nat.cast_nonneg k)
  refine ⟨C₀ * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)),
    by positivity, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  let d : ℕ := max 1 ⌊Real.log (n : ℝ)⌋₊
  have hd1 : 1 ≤ d := le_max_left 1 _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  obtain ⟨Ψ, mpΨ, -, hmem_lp⟩ := hemb hd1
  let ρ : ℝ := R₀ * (d : ℝ) ^ ((α + 2) * (k : ℝ))
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨proj, hproj⟩ := exists_condExp_projLp (μ := μ) (p := p) mpΨ
  let Φ : Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℝ] Lp ℝ p μ :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ mpΨ
  have hwidth_le : contNonlinearWidth (bcfToGaussianLp d p '' ckRdUnitBall d k) n ≤
      ρ * contNonlinearWidth (ckUnitBallGaussianLp μ p k) n := by
    have he_le : eContNonlinearWidth (bcfToGaussianLp d p '' ckRdUnitBall d k) n ≤
        ENNReal.ofReal ρ * eContNonlinearWidth (ckUnitBallGaussianLp μ p k) n := by
      have : Nonempty {E : Lp ℝ p μ → EuclideanSpace ℝ (Fin n) //
          ContinuousOn E (ckUnitBallGaussianLp μ p k)} := ⟨⟨fun _ ↦ 0, continuousOn_const⟩⟩
      have : Nonempty (EuclideanSpace ℝ (Fin n) → Lp ℝ p μ) := ⟨fun _ ↦ 0⟩
      rw [eContNonlinearWidth_def, eContNonlinearWidth_def]
      conv_rhs => rw [ENNReal.mul_iInf (by simp [ENNReal.ofReal_ne_top])]
      refine le_iInf fun enc ↦ ?_
      rw [ENNReal.mul_iInf (by simp [ENNReal.ofReal_ne_top])]
      refine le_iInf fun dec ↦ ?_
      let scaleMap : Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) →
          Lp ℝ p μ := fun h ↦ ρ⁻¹ • Φ h
      have hscale_cont : Continuous scaleMap := Φ.continuous.const_smul ρ⁻¹
      have hscale_maps : MapsTo scaleMap (bcfToGaussianLp d p '' ckRdUnitBall d k)
          (ckUnitBallGaussianLp μ p k) := by
        rintro _ ⟨f, hf, rfl⟩
        change ρ⁻¹ • Φ (bcfToGaussianLp d p f) ∈ ckUnitBallGaussianLp μ p k
        rw [← ckEmbeddingLp_eq_compMeasurePreserving mpΨ f]
        exact hmem_lp p f hf
      let enc' : Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) →
          EuclideanSpace ℝ (Fin n) := fun h ↦ enc.1 (scaleMap h)
      have henc'_cont : ContinuousOn enc' (bcfToGaussianLp d p '' ckRdUnitBall d k) :=
        enc.2.comp hscale_cont.continuousOn hscale_maps
      let dec' : EuclideanSpace ℝ (Fin n) →
          Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        fun w ↦ proj (ρ • dec w)
      have herr : eWorstError (bcfToGaussianLp d p '' ckRdUnitBall d k) enc' dec' ≤
          ENNReal.ofReal ρ * eWorstError (ckUnitBallGaussianLp μ p k) enc.1 dec := by
        rw [eWorstError_def]
        refine iSup₂_le fun h hh ↦ ?_
        have hproj_step := hproj h (ρ • dec (enc.1 (scaleMap h)))
        have hed_scale : edist (Φ h) (ρ • dec (enc.1 (scaleMap h))) =
            ENNReal.ofReal ρ * edist (scaleMap h) (dec (enc.1 (scaleMap h))) := by
          have hsub_eq : Φ h - ρ • dec (enc.1 (scaleMap h)) =
              ρ • (scaleMap h - dec (enc.1 (scaleMap h))) := by
            dsimp [scaleMap]
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
          rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hρ_pos.le, dist_eq_norm, dist_eq_norm,
            hsub_eq, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        calc edist h (dec' (enc' h))
          _ ≤ edist (Φ h) (ρ • dec (enc.1 (scaleMap h))) := hproj_step
          _ = ENNReal.ofReal ρ * edist (scaleMap h) (dec (enc.1 (scaleMap h))) := hed_scale
          _ ≤ ENNReal.ofReal ρ * eWorstError (ckUnitBallGaussianLp μ p k) enc.1 dec := by
              gcongr
              exact edist_le_eWorstError (hscale_maps hh)
      let encS : {E : Lp ℝ p (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) →
          EuclideanSpace ℝ (Fin n) //
          ContinuousOn E (bcfToGaussianLp d p '' ckRdUnitBall d k)} := ⟨enc', henc'_cont⟩
      exact (iInf_le_of_le encS (iInf_le _ dec')).trans herr
    have hlt_X := eContNonlinearWidth_lt_top (isBounded_ckUnitBallGaussianLp μ p k) n
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt_X.ne) he_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ_pos.le, ← contNonlinearWidth_def,
      ← contNonlinearWidth_def] at hto
  have hfin_ge := hfin d hd1 n hn1
  have hge_d : C₀ * ρ⁻¹ * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal) ≤
      contNonlinearWidth (ckUnitBallGaussianLp μ p k) n := by
    have h1 : C₀ * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal) ≤
        ρ * contNonlinearWidth (ckUnitBallGaussianLp μ p k) n := hfin_ge.trans hwidth_le
    have h2 : ρ⁻¹ * (C₀ * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal)) ≤
        contNonlinearWidth (ckUnitBallGaussianLp μ p k) n := by
      calc ρ⁻¹ * (C₀ * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal))
        _ ≤ ρ⁻¹ * (ρ * contNonlinearWidth (ckUnitBallGaussianLp μ p k) n) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ_pos.le)
        _ = contNonlinearWidth (ckUnitBallGaussianLp μ p k) n := by
            rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
    refine h2.trans_eq' ?_
    ring
  have hrate_ge := widthLowerRate_p_top_ge hd1 hp (k := k) (n := n)
  have hlog_ge := log_choice_rate_ge (k := k) hn hlam
  have hρ_inv : ρ⁻¹ = R₀⁻¹ * (d : ℝ) ^ (-((α + 2) * (k : ℝ))) := by
    dsimp [ρ]
    rw [mul_inv, Real.rpow_neg hd_pos.le]
  have hd_split : (d : ℝ) ^ (-((α + 2) * (k : ℝ))) * (d : ℝ) ^ (-(k : ℝ)) = (d : ℝ) ^ (-lam) := by
    rw [← Real.rpow_add hd_pos]
    congr 1
    dsimp [lam]
    ring
  calc C₀ * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)) *
        (n : ℝ) ^ (-(p⁻¹).toReal) * (Real.log (n : ℝ)) ^ (-lam)
    _ = (C₀ * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ (-(p⁻¹).toReal)) *
          ((2 : ℝ) ^ (-lam) * Real.exp (-2 * (k : ℝ)) * (Real.log (n : ℝ)) ^ (-lam)) := by ring
    _ ≤ (C₀ * R₀⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ (-(p⁻¹).toReal)) *
          ((d : ℝ) ^ (-lam) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    _ = C₀ * ρ⁻¹ *
          ((2 : ℝ) ^ (-(k : ℝ)) * (d : ℝ) ^ (-(k : ℝ)) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ)))) *
          (n : ℝ) ^ (-(p⁻¹).toReal) := by
        rw [hρ_inv, ← hd_split]; ring
    _ ≤ C₀ * ρ⁻¹ * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate_ge (by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ contNonlinearWidth (ckUnitBallGaussianLp μ p k) n := hge_d

/-- Non-vacuous concrete instantiation of `thm_lp_gauss` on the infinite-dimensional separable
Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ equipped with the centered Gaussian measure
`lp2GaussianMeasure α hα` ($\alpha > 1/2$). -/
theorem thm_lp_gauss_lp2 {α : ℝ} (hα : 1 / 2 < α) (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) [Fact (1 ≤ p)] :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      C * (n : ℝ) ^ (-(p⁻¹).toReal) * (Real.log (n : ℝ)) ^ (-((α + 3) * (k : ℝ))) ≤
        contNonlinearWidth (ckUnitBallGaussianLp (lp2GaussianMeasure α hα) p k) n :=
  thm_lp_gauss (by linarith) (lp2GaussianMeasure_whitening hα) k hp hp_top

end Papers.arxiv_2405_15992

end
