module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03537.Divergence

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Examples of Invariant and Non-Invariant Simplex Divergences

Formalizes $f$-divergences (KL, $\chi^2$, and $\alpha$-divergences), Rényi divergences of order
$\alpha > 0$ ($\alpha \neq 1$), Bregman divergences, squared Mahalanobis distances, and the
non-invariant Mahalanobis weight used in the numerical comparison (`arXiv:2403.03537`).

## Main declarations

* `Papers.«arxiv-2403.03537».fSimplexDiv`, `isSimplexDivergence_fSimplexDiv`,
  `divergenceMatrix_fSimplexDiv`, `isInvariantDivergence_fSimplexDiv`.
* `Papers.«arxiv-2403.03537».klSimplex_eq_fSimplexDiv`, `isSimplexDivergence_klSimplex`,
  `divergenceMatrix_klSimplex`, `isInvariantDivergence_klSimplex`.
* `Papers.«arxiv-2403.03537».chiSqSimplex_eq_fSimplexDiv`, `isSimplexDivergence_chiSqSimplex`,
  `divergenceMatrix_chiSqSimplex`, `isInvariantDivergence_chiSqSimplex`.
* `Papers.«arxiv-2403.03537».alphaSimplexDiv`, `isSimplexDivergence_alphaSimplexDiv`,
  `divergenceMatrix_alphaSimplexDiv`, `isInvariantDivergence_alphaSimplexDiv`.
* `Papers.«arxiv-2403.03537».renyiSimplexDiv`, `isSimplexDivergence_renyiSimplexDiv`,
  `divergenceMatrix_renyiSimplexDiv`, `isInvariantDivergence_renyiSimplexDiv`.
* `Papers.«arxiv-2403.03537».bregmanSimplexDiv`, `mahalanobisSimplexDiv`,
  `mahalanobisSimplexDiv_eq_bregmanSimplexDiv`, `isSimplexDivergence_mahalanobisSimplexDiv`,
  `isSimplexDivergence_mahalanobisSimplexDiv_const`, `divergenceMatrix_mahalanobisSimplexDiv`,
  `isNonInvariantDivergence_mahalanobisSimplexDiv`.
* `Papers.«arxiv-2403.03537».simMahalanobisWeight`, `posDef_simMahalanobisWeight`,
  `isSimplexDivergence_simMahalanobis`, `isNonInvariantDivergence_simMahalanobis_three`.

## Source correspondence

* `model.tex`: `\eqref{eq:fdiv}`, `\eqref{eq:chisddef}`, `\eqref{eq:renyidiv}`,
  `\eqref{eq:Bregdef}`, `\eqref{eq:mahadiv}`.
* `Simulations.tex`: lines 2–10 (`\bm{W}_{\mathbf{P}}` and $k = 3$ non-invariance).
-/

public section

noncomputable section

open Asymptotics Filter InformationTheory MeasureTheory Set Topology WithLp
open scoped BigOperators ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03537

variable {k : ℕ}

/-! ### 1. General $f$-divergences on `PosPMF k` -/

/-- The $f$-divergence $D_f(T \Vert R) = \sum_{i=1}^k R_i f(T_i / R_i)$ on `PosPMF k`. -/
@[expose] def fSimplexDiv (f : ℝ → ℝ) (T R : PosPMF k) : ℝ :=
  ∑ i : Fin k, R.real i * f (T.real i / R.real i)

lemma fSimplexDiv_def (f : ℝ → ℝ) (T R : PosPMF k) :
    fSimplexDiv f T R = ∑ i : Fin k, R.real i * f (T.real i / R.real i) := rfl

@[simp, grind =] lemma fSimplexDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (R : PosPMF k) :
    fSimplexDiv f R R = 0 := by
  simp [fSimplexDiv_def, div_self (R.real_ne_zero _), hf1]

private lemma posDef_pos_smul_simplexFisherMatrix (hk : 2 ≤ k) (R : PosPMF k) {c : ℝ}
    (hc : 0 < c) : (c • simplexFisherMatrix hk R).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]) fun x hx ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc ((posDef_simplexFisherMatrix hk R).dotProduct_mulVec_pos hx)

private def simplexCoordProb (_hk : 2 ≤ k) (x : EuclideanSpace ℝ (Fin (k - 1))) (i : Fin k) : ℝ :=
  if h : i.val < k - 1 then x ⟨i.val, h⟩ else 1 - ∑ j : Fin (k - 1), x j

private lemma simplexCoordProb_pos (hk : 2 ≤ k) {x : EuclideanSpace ℝ (Fin (k - 1))}
    (hx : x ∈ simplexChartDomain k) (i : Fin k) : 0 < simplexCoordProb hk x i := by
  dsimp [simplexCoordProb]; split_ifs with h
  · exact hx.1 ⟨i.val, h⟩
  · exact sub_pos.mpr hx.2

private lemma simplexCoordProb_eq_real (hk : 2 ≤ k) {x : EuclideanSpace ℝ (Fin (k - 1))}
    (hx : x ∈ simplexChartDomain k) (i : Fin k) :
    simplexCoordProb hk x i = (posPMFOfCoord (Nat.le_of_succ_le hk) x hx).real i := by
  dsimp [simplexCoordProb]; split_ifs with h
  · exact (posPMFOfCoord_real_of_lt (Nat.le_of_succ_le hk) x hx h).symm
  · rw [show i = ⟨k - 1, by omega⟩ by ext; simp; omega]
    exact (posPMFOfCoord_real_last (Nat.le_of_succ_le hk) x hx).symm

private lemma contDiff_simplexCoordProb (hk : 2 ≤ k) (i : Fin k) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (k - 1)) ↦ simplexCoordProb hk x i) := by
  dsimp [simplexCoordProb]; split_ifs with h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, h⟩ : Fin (k - 1))).contDiff
  · exact contDiff_const.sub
      (ContDiff.sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

private lemma fSimplexDiv_eq_sum_centered {f : ℝ → ℝ} (T R : PosPMF k) :
    fSimplexDiv f T R = ∑ i : Fin k, R.real i * (f (T.real i / R.real i) -
      deriv f 1 * (T.real i / R.real i - 1)) := by
  have hzero : ∑ i : Fin k, R.real i * (deriv f 1 * (T.real i / R.real i - 1)) = 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ show R.real i * (deriv f 1 * (T.real i / R.real i - 1)) =
        deriv f 1 * (T.real i - R.real i) by
      have hRi := R.real_ne_zero i; field_simp,
      ← Finset.mul_sum, Finset.sum_sub_distrib, T.sum_real_eq_one, R.sum_real_eq_one, sub_self,
      mul_zero]
  rw [fSimplexDiv_def, ← sub_zero (∑ i : Fin k, R.real i * f (T.real i / R.real i)), ← hzero,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma convexOn_Ioi_centered {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ ∞ f (Ioi 0))
    (hf_conv : ConvexOn ℝ (Ioi 0) f) (hf1 : f 1 = 0) :
    ConvexOn ℝ (Ioi 0) (fun u ↦ f u - deriv f 1 * (u - 1)) ∧
      ∀ u ∈ Ioi (0 : ℝ), 0 ≤ f u - deriv f 1 * (u - 1) := by
  let g : ℝ → ℝ := fun u ↦ f u - deriv f 1 * (u - 1)
  have hconv_g : ConvexOn ℝ (Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have h1 := hf_conv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1
    linarith [show deriv f 1 * (a * x + b * y - 1) =
      a * (deriv f 1 * (x - 1)) + b * (deriv f 1 * (y - 1)) by
        linear_combination deriv f 1 * hab]
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_d1 : HasDerivAt g 0 1 := by
    have hf_d1 : HasDerivAt f (deriv f 1) 1 :=
      ((hf_cd.contDiffAt (isOpen_Ioi.mem_nhds zero_lt_one)).differentiableAt
        (by simp)).hasDerivAt
    exact (hf_d1.sub (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (deriv f 1))).congr_deriv
      (by ring)
  refine ⟨hconv_g, fun u hu ↦ ?_⟩
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have hslope := hg_d1.tendsto_slope_zero
    have hle : ∀ᶠ t : ℝ in 𝓝[<] 0, g u / (u - 1) ≤ t⁻¹ • (g (1 + t) - g 1) := by
      filter_upwards [Ioo_mem_nhdsLT (show u - 1 < 0 by linarith)] with t ht
      have hs_pos : 0 < t / (u - 1) := div_pos_of_neg_of_neg ht.2 (by linarith)
      have hs_lt : t / (u - 1) < 1 := (div_lt_one_of_neg (by linarith)).mpr ht.1
      have hconv_step := hconv_g.2 zero_lt_one hu
        (sub_nonneg.mpr hs_lt.le) hs_pos.le (sub_add_cancel _ _)
      simp only [smul_eq_mul, hg1, mul_zero, zero_add] at hconv_step
      have harg : (1 - t / (u - 1)) * 1 + (t / (u - 1)) * u = 1 + t := by
        have hu1 : u - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [harg] at hconv_step
      rw [smul_eq_mul, inv_mul_eq_div, hg1, sub_zero, le_div_iff_of_neg ht.2]
      calc g (1 + t) ≤ (t / (u - 1)) * g u := hconv_step
        _ = g u / (u - 1) * t := by ring
    have hle_0 : g u / (u - 1) ≤ 0 :=
      ge_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Iio (0 : ℝ)) ↦
        ne_of_lt hx)) hle
    exact (div_nonpos_iff.mp hle_0).resolve_right (fun h ↦ by linarith) |>.1
  · exact hg1.ge
  · have hslope := hg_d1.tendsto_slope_zero
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (1 + t) - g 1) ≤ g u / (u - 1) := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < u - 1 by linarith)] with t ht
      have hs_pos : 0 < t / (u - 1) := div_pos ht.1 (by linarith)
      have hs_lt : t / (u - 1) < 1 := (div_lt_one (by linarith)).mpr ht.2
      have hconv_step := hconv_g.2 zero_lt_one hu
        (sub_nonneg.mpr hs_lt.le) hs_pos.le (sub_add_cancel _ _)
      simp only [smul_eq_mul, hg1, mul_zero, zero_add] at hconv_step
      have harg : (1 - t / (u - 1)) * 1 + (t / (u - 1)) * u = 1 + t := by
        have hu1 : u - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [harg] at hconv_step
      rw [smul_eq_mul, inv_mul_eq_div, hg1, sub_zero, div_le_iff₀ ht.1]
      calc g (1 + t) ≤ (t / (u - 1)) * g u := hconv_step
        _ = g u / (u - 1) * t := by ring
    have h0_le : 0 ≤ g u / (u - 1) :=
      le_of_tendsto (hslope.mono_left (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) ↦
        ne_of_gt hx)) hle
    exact (div_nonneg_iff.mp h0_le).resolve_right (fun h ↦ by linarith) |>.1

private lemma centered_local_taylor_and_pos {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ ∞ f (Ioi 0))
    (hf1 : f 1 = 0) (hf2 : 0 < iteratedDeriv 2 f 1) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∃ C > 0,
      (∀ h : ℝ, |h| < δ →
        |(f (1 + h) - deriv f 1 * h) - (1 / 2 : ℝ) * iteratedDeriv 2 f 1 * h ^ 2| ≤
          C * |h| ^ 3) ∧
      (∀ h : ℝ, 0 < |h| → |h| < δ → 0 < f (1 + h) - deriv f 1 * h) := by
  let g : ℝ → ℝ := fun u ↦ f u - deriv f 1 * (u - 1)
  have hg_cd : ContDiffOn ℝ ∞ g (Ioi 0) :=
    hf_cd.sub (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
  have hg_eq : ∀ h : ℝ, g (1 + h) = f (1 + h) - deriv f 1 * h := fun h ↦ by simp [g]
  have hsub : Icc (1 / 2 : ℝ) (3 / 2) ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  have hcont3 : ContinuousOn (iteratedDeriv 3 g) (Icc (1 / 2 : ℝ) (3 / 2)) :=
    ((hg_cd.of_le (m := 3) (by simp)).continuousOn_iteratedDerivWithin (m := 3) le_rfl
      (uniqueDiffOn_Ioi (0 : ℝ))).congr (fun x hx ↦ (iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Ioi (0 : ℝ))
        ((hg_cd.of_le (m := 3) (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hx)) hx).symm)
      |>.mono hsub
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont3
  let C : ℝ := max (M₃ / 6) 1
  have hC_pos : 0 < C := by positivity
  let c₂ := iteratedDeriv 2 f 1
  let δ : ℝ := min (1 / 2) (c₂ / (4 * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_d1 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (deriv f u - deriv f 1) u := fun u hu ↦ by
    have hfu : HasDerivAt f (deriv f u) u :=
      ((hf_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
    exact (hfu.sub (((hasDerivAt_id u).sub_const 1).const_mul (deriv f 1))).congr_deriv (by ring)
  have hg_d2 : iteratedDeriv 2 g 1 = c₂ := by
    have hev : deriv g =ᶠ[𝓝 1] fun u ↦ deriv f u - deriv f 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with u hu using (hg_d1 u hu).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
    simp only [deriv_sub_const]
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hbound : ∀ h : ℝ, |h| < δ → |g (1 + h) - (1 / 2 : ℝ) * c₂ * h ^ 2| ≤ C * |h| ^ 3 := by
    intro h hh
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [hg1]
    · have h1h_ne : (1 : ℝ) ≠ 1 + h := fun h' ↦ hh0 (by linarith)
      have hh_half : |h| < 1 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
      have huIcc_sub : uIcc 1 (1 + h) ⊆ Icc (1 / 2 : ℝ) (3 / 2) :=
        uIcc_subset_Icc (by constructor <;> linarith [abs_lt.mp hh_half])
          (by constructor <;> linarith [abs_lt.mp hh_half])
      have hu := uniqueDiffOn_uIcc h1h_ne
      have hg3_Ioi : ContDiffOn ℝ 3 g (Ioi 0) := hg_cd.of_le (m := 3) (by simp)
      have hg3 : ContDiffOn ℝ 3 g (uIcc 1 (1 + h)) := hg3_Ioi.mono (huIcc_sub.trans hsub)
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange (n := 2) h1h_ne
        hg3.of_succ
        ((hg3.differentiableOn_iteratedDerivWithin (by norm_cast) hu).mono Ioo_subset_Icc_self)
      have hξ_id : iteratedDerivWithin (2 + 1) g (uIcc 1 (1 + h)) ξ = iteratedDeriv 3 g ξ :=
        iteratedDerivWithin_eq_iteratedDeriv hu
          (hg3_Ioi.contDiffAt (isOpen_Ioi.mem_nhds (hsub (huIcc_sub (Ioo_subset_Icc_self hξ_mem)))))
          (Ioo_subset_Icc_self hξ_mem)
      rw [hξ_id] at hξ_eq
      have h_eq1 : EqOn (iteratedDerivWithin 1 g (uIcc 1 (1 + h))) (deriv g) (uIcc 1 (1 + h)) :=
        fun s hs ↦ (iteratedDerivWithin_eq_iteratedDeriv hu
          ((hg_cd.of_le (m := 1) (by simp)).contDiffAt
            (isOpen_Ioi.mem_nhds (hsub (huIcc_sub hs)))) hs).trans
          (congrFun iteratedDeriv_one s)
      have hd1 : iteratedDerivWithin 1 g (uIcc 1 (1 + h)) 1 = 0 := by
        rw [h_eq1 left_mem_uIcc, (hg_d1 1 zero_lt_one).deriv, sub_self]
      have hd2 : iteratedDerivWithin 2 g (uIcc 1 (1 + h)) 1 = c₂ := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu
          ((hg_cd.of_le (m := 2) (by simp)).contDiffAt (isOpen_Ioi.mem_nhds zero_lt_one))
          left_mem_uIcc, hg_d2]
      rw [show taylorWithinEval g 2 (uIcc 1 (1 + h)) 1 (1 + h) = (1 / 2 : ℝ) * c₂ * h ^ 2 by
        simp [taylor_within_apply, hg1, hd1, hd2]; ring, add_sub_cancel_left] at hξ_eq
      rw [hξ_eq, abs_div, abs_mul, abs_pow,
        show |((Nat.factorial (2 + 1) : ℕ) : ℝ)| = 6 by norm_num]
      have hM3_ξ : |iteratedDeriv 3 g ξ| ≤ M₃ := by
        simpa [Real.norm_eq_abs] using hM₃ ξ (huIcc_sub (Ioo_subset_Icc_self hξ_mem))
      calc |iteratedDeriv 3 g ξ| * |h| ^ 3 / 6
          ≤ (M₃ / 6) * |h| ^ 3 := by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hM3_ξ (by positivity)) (by norm_num)
        _ ≤ C * |h| ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨δ, hδ_pos, min_le_left _ _, C, hC_pos,
    fun h hh ↦ by simpa [hg_eq] using hbound h hh, fun h hh0 hh ↦ ?_⟩
  rw [← hg_eq]
  have hb := (abs_sub_le_iff.mp (hbound h hh)).2
  have hCh : C * |h| ≤ c₂ / 4 := by
    have h1 := lt_of_lt_of_le hh (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  have hCh3 : C * |h| ^ 3 ≤ (c₂ / 4) * h ^ 2 := by
    calc C * |h| ^ 3 = (C * |h|) * |h| ^ 2 := by ring
      _ ≤ (c₂ / 4) * |h| ^ 2 := mul_le_mul_of_nonneg_right hCh (sq_nonneg _)
      _ = (c₂ / 4) * h ^ 2 := by rw [sq_abs]
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hh0)
  have hq_pos : 0 < (1 / 4 : ℝ) * c₂ * h ^ 2 := by dsimp [c₂]; positivity
  linarith

private lemma fSimplexDiv_taylor2 (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hf1 : f 1 = 0) (hf2 : 0 < iteratedDeriv 2 f 1)
    (R : PosPMF k) :
    (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk (fSimplexDiv f) (posPMFCoord R + ε) (posPMFCoord R) -
        (1 / 2 : ℝ) * ⟪ε, ((iteratedDeriv 2 f 1) • simplexFisherMatrix hk R).toEuclideanLin ε⟫)
      =O[𝓝 0] (fun ε ↦ ‖ε‖ ^ 3) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  obtain ⟨δ, hδ_pos, _, C_tay, hC_tay, h_tay1d, _⟩ := centered_local_taylor_and_pos hf_cd hf1 hf2
  obtain ⟨δ_dom, hδ_dom_pos, hδ_dom⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_simplexChartDomain k).mem_nhds (posPMFCoord_mem_simplexChartDomain hk R))
  let ψ := R.minProb hk1; have hψ_pos : 0 < ψ := R.minProb_pos hk1
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let c₂ := iteratedDeriv 2 f 1
  let δ_rad : ℝ := min δ_dom (δ * ψ / ((k : ℝ) - 1))
  have hδ_rad_pos : 0 < δ_rad := lt_min hδ_dom_pos (by positivity)
  refine IsBigO.of_bound ((k : ℝ) * C_tay * (((k : ℝ) - 1) / ψ) ^ 3) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (k - 1))) hδ_rad_pos] with ε hε
  rw [Metric.mem_ball, dist_zero_right] at hε
  have hmem_ε : posPMFCoord R + ε ∈ simplexChartDomain k :=
    hδ_dom (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hε (min_le_left _ _))
  let T_ε := posPMFOfCoord hk1 (posPMFCoord R + ε) hmem_ε
  have hcoord_T : posPMFCoord T_ε = posPMFCoord R + ε := posPMFCoord_posPMFOfCoord hk1 _ hmem_ε
  have h_atom_diff : ∀ i : Fin k, |T_ε.real i - R.real i| ≤ ((k : ℝ) - 1) * ‖ε‖ := fun i ↦ by
    by_cases hi : i.val < k - 1
    · have h1 : T_ε.real i - R.real i = ε ⟨i.val, hi⟩ := by
        have hc := congrFun (congrArg WithLp.ofLp hcoord_T) ⟨i.val, hi⟩
        simp only [PiLp.add_apply, posPMFCoord_apply] at hc; linarith
      rw [h1, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ε ⟨i.val, hi⟩).trans (le_mul_of_one_le_left (norm_nonneg _) hk1_ge)
    · rw [show i = ⟨k - 1, by omega⟩ by ext; simp; omega,
        posPMF_last_sub_eq hk1 T_ε R, hcoord_T, abs_neg]
      simp only [PiLp.add_apply, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ε j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have h_quad : (1 / 2 : ℝ) * ⟪ε, (c₂ • simplexFisherMatrix hk R).toEuclideanLin ε⟫ =
      ∑ i : Fin k,
        R.real i * ((1 / 2 : ℝ) * c₂ * ((T_ε.real i - R.real i) / R.real i) ^ 2) := by
    have hG_eq : ⟪ε, (c₂ • simplexFisherMatrix hk R).toEuclideanLin ε⟫ =
        c₂ * chiSqSimplex T_ε R := by
      rw [chiSqSimplex_eq_quadForm hk T_ε R, hcoord_T, add_sub_cancel_left]
      simp [Matrix.toEuclideanLin, real_inner_smul_right]
    rw [hG_eq, chiSqSimplex_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hRi := R.real_ne_zero i; field_simp
  rw [coordDivergence_of_mem hk (fSimplexDiv f) hmem_ε
      (posPMFCoord_mem_simplexChartDomain hk R),
    posPMFOfCoord_posPMFCoord hk R, fSimplexDiv_eq_sum_centered, h_quad,
    ← Finset.sum_sub_distrib, Real.norm_eq_abs, norm_pow, norm_norm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin k, |R.real i * (f (T_ε.real i / R.real i) -
          deriv f 1 * (T_ε.real i / R.real i - 1)) -
        R.real i * ((1 / 2 : ℝ) * c₂ * ((T_ε.real i - R.real i) / R.real i) ^ 2)|
      ≤ ∑ _i : Fin k, C_tay * (((k : ℝ) - 1) / ψ) ^ 3 * ‖ε‖ ^ 3 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let hi_rel := (T_ε.real i - R.real i) / R.real i
        have h_u : T_ε.real i / R.real i = 1 + hi_rel := by
          dsimp [hi_rel]; field_simp [R.real_ne_zero i]; ring
        have h_rel_le : |hi_rel| ≤ (((k : ℝ) - 1) / ψ) * ‖ε‖ := by
          dsimp [hi_rel]; rw [abs_div, abs_of_pos (R.real_pos i)]
          calc |T_ε.real i - R.real i| / R.real i
              ≤ (((k : ℝ) - 1) * ‖ε‖) / ψ :=
                div_le_div₀ (by positivity) (h_atom_diff i) hψ_pos (R.minProb_le_real hk1 i)
            _ = (((k : ℝ) - 1) / ψ) * ‖ε‖ := by ring
        have h_rel_lt_δ : |hi_rel| < δ := by
          have h1 := lt_of_lt_of_le hε (min_le_right _ _)
          calc |hi_rel| ≤ (((k : ℝ) - 1) / ψ) * ‖ε‖ := h_rel_le
            _ < (((k : ℝ) - 1) / ψ) * (δ * ψ / ((k : ℝ) - 1)) :=
              mul_lt_mul_of_pos_left h1 (by positivity)
            _ = δ := by field_simp [hψ_pos.ne', show (k : ℝ) - 1 ≠ 0 by linarith]
        rw [show R.real i * (f (T_ε.real i / R.real i) -
              deriv f 1 * (T_ε.real i / R.real i - 1)) -
            R.real i * ((1 / 2 : ℝ) * c₂ * hi_rel ^ 2) =
            R.real i * ((f (1 + hi_rel) - deriv f 1 * hi_rel) -
              (1 / 2 : ℝ) * c₂ * hi_rel ^ 2) by rw [h_u]; ring,
          abs_mul, abs_of_pos (R.real_pos i)]
        calc R.real i * |(f (1 + hi_rel) - deriv f 1 * hi_rel) - (1 / 2 : ℝ) * c₂ * hi_rel ^ 2|
            ≤ 1 * (C_tay * |hi_rel| ^ 3) :=
              mul_le_mul (R.real_lt_one hk i).le (h_tay1d hi_rel h_rel_lt_δ)
                (abs_nonneg _) zero_le_one
          _ ≤ C_tay * ((((k : ℝ) - 1) / ψ) * ‖ε‖) ^ 3 := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) h_rel_le 3) hC_tay.le
          _ = C_tay * (((k : ℝ) - 1) / ψ) ^ 3 * ‖ε‖ ^ 3 := by ring
    _ = (k : ℝ) * C_tay * (((k : ℝ) - 1) / ψ) ^ 3 * ‖ε‖ ^ 3 := by simp [mul_assoc]

/-- Every smooth strictly convex $f$-divergence (`f 1 = 0`, `iteratedDeriv 2 f 1 > 0`) is a
simplex divergence in the sense of `IsSimplexDivergence`. -/
theorem isSimplexDivergence_fSimplexDiv (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf2 : 0 < iteratedDeriv 2 f 1) :
    IsSimplexDivergence hk (fSimplexDiv f) := by
  obtain ⟨hconv_g, hnonneg_g⟩ := convexOn_Ioi_centered hf_cd hf_conv hf1
  obtain ⟨δ, hδ_pos, _, _, _, _, h_pos1d⟩ := centered_local_taylor_and_pos hf_cd hf1 hf2
  let g : ℝ → ℝ := fun u ↦ f u - deriv f 1 * (u - 1)
  have hg_zero_iff : ∀ u ∈ Ioi (0 : ℝ), g u = 0 ↔ u = 1 := by
    intro u hu; refine ⟨fun hgu ↦ ?_, fun hu1 ↦ by simp [g, hu1, hf1]⟩
    by_contra hu1
    have habs_pos : 0 < |u - 1| := abs_pos.mpr (sub_ne_zero.mpr hu1)
    let t : ℝ := min (1 / 2) (δ / (2 * |u - 1|))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hconv_step := hconv_g.2 zero_lt_one hu (sub_nonneg.mpr ht_lt1.le) ht_pos.le
      (sub_add_cancel _ _)
    simp only [smul_eq_mul, g, hf1, sub_self, mul_zero, zero_add, hgu] at hconv_step
    rw [show (1 - t) * 1 + t * u = 1 + t * (u - 1) by ring] at hconv_step
    have hstep_pos := h_pos1d (t * (u - 1))
      (by rw [abs_mul, abs_of_pos ht_pos]; positivity)
      (by rw [abs_mul, abs_of_pos ht_pos]
          have h1 : t * |u - 1| ≤ δ / 2 := by
            calc t * |u - 1|
                ≤ (δ / (2 * |u - 1|)) * |u - 1| :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) habs_pos.le
              _ = δ / 2 := by field_simp [habs_pos.ne']
          linarith)
    linarith
  refine ⟨?_, ?_, ?_,
    fun R ↦ ⟨(iteratedDeriv 2 f 1 • simplexFisherMatrix hk R :
      Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ),
      posDef_pos_smul_simplexFisherMatrix hk R hf2,
      fSimplexDiv_taylor2 hk hf_cd hf1 hf2 R⟩, ?_⟩
  · let F : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun p ↦
      ∑ i : Fin k, simplexCoordProb hk p.2 i *
        f (simplexCoordProb hk p.1 i / simplexCoordProb hk p.2 i)
    have hF_cd : ContDiffOn ℝ ∞ F (simplexChartDomain k ×ˢ simplexChartDomain k) := by
      refine ContDiffOn.sum fun i _ ↦ ?_
      have hp1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) ×
          EuclideanSpace ℝ (Fin (k - 1)) ↦ simplexCoordProb hk p.1 i)
          (simplexChartDomain k ×ˢ simplexChartDomain k) :=
        ((contDiff_simplexCoordProb hk i).comp contDiff_fst).contDiffOn
      have hp2 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) ×
          EuclideanSpace ℝ (Fin (k - 1)) ↦ simplexCoordProb hk p.2 i)
          (simplexChartDomain k ×ˢ simplexChartDomain k) :=
        ((contDiff_simplexCoordProb hk i).comp contDiff_snd).contDiffOn
      exact hp2.mul (hf_cd.comp (hp1.div hp2 fun p hp ↦
        (simplexCoordProb_pos hk hp.2 i).ne') fun p hp ↦
        div_pos (simplexCoordProb_pos hk hp.1 i) (simplexCoordProb_pos hk hp.2 i))
    refine hF_cd.congr fun p hp ↦ ?_
    rw [coordDivergence_of_mem hk (fSimplexDiv f) hp.1 hp.2, fSimplexDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [simplexCoordProb_eq_real hk hp.1 i, simplexCoordProb_eq_real hk hp.2 i]
  · intro T R; rw [fSimplexDiv_eq_sum_centered]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (R.real_nonneg i)
      (hnonneg_g _ (div_pos (T.real_pos i) (R.real_pos i)))
  · intro T R; constructor
    · intro h0; rw [fSimplexDiv_eq_sum_centered] at h0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (R.real_nonneg i)
        (hnonneg_g _ (div_pos (T.real_pos i) (R.real_pos i)))).mp h0
      refine PosPMF.ext_real fun i ↦ ?_
      have hgi : g (T.real i / R.real i) = 0 :=
        (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (R.real_ne_zero i)
      exact (div_eq_one_iff_eq (R.real_ne_zero i)).mp
        ((hg_zero_iff _ (div_pos (T.real_pos i) (R.real_pos i))).mp hgi)
    · rintro rfl; exact fSimplexDiv_self hf1 _
  · intro R T T' ⟨i₀, hi₀⟩ hlim
    let u₀ : ℝ := 1 - δ / 2
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; linarith
    have hu₀_lt1 : u₀ < 1 := by dsimp [u₀]; linarith
    have hgu₀_pos : 0 < g u₀ := by
      have heq : u₀ = 1 + (-δ / 2) := by dsimp [u₀]; ring
      rw [show g u₀ = f (1 + (-δ / 2)) - deriv f 1 * (-δ / 2) by simp [g, heq]]
      exact h_pos1d (-δ / 2) (by rw [abs_div, abs_neg, abs_of_pos hδ_pos]; positivity)
        (by rw [abs_div, abs_neg, abs_of_pos hδ_pos, abs_of_pos two_pos]; linarith)
    have h_mono_left : ∀ u ∈ Ioc (0 : ℝ) u₀, g u₀ ≤ g u := by
      intro u hu
      have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 hu₀_lt1
      let t : ℝ := (1 - u₀) / (1 - u)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have ht_le1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu.2])
      have hconv_u := hconv_g.2 hu.1 zero_lt_one ht_pos.le (sub_nonneg.mpr ht_le1)
        (add_sub_cancel _ _)
      simp only [smul_eq_mul] at hconv_u
      have harg : t * u + (1 - t) * 1 = u₀ := by
        dsimp [t]
        have hu1 : 1 - u ≠ 0 := by linarith
        field_simp; ring
      simp only [harg, hf1, sub_self, mul_zero, add_zero] at hconv_u
      exact hconv_u.trans (mul_le_of_le_one_left (hnonneg_g u hu.1) ht_le1)
    rw [ennreal_ofReal_liminf_pos_iff fun n ↦ by
      rw [fSimplexDiv_eq_sum_centered]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (R.real_nonneg i)
        (hnonneg_g _ (div_pos ((T n).real_pos i) (R.real_pos i)))]
    refine ⟨R.real i₀ * g u₀, mul_pos (R.real_pos i₀) hgu₀_pos, ?_⟩
    have h_ratio_lim : Tendsto (fun n ↦ (T n).real i₀ / R.real i₀) atTop (𝓝 0) := by
      have h0 : ((T' i₀).toReal) / R.real i₀ = 0 := by simp [hi₀]
      rw [← h0]; exact (hlim i₀).div_const (R.real i₀)
    filter_upwards [h_ratio_lim.eventually (gt_mem_nhds hu₀_pos)] with n hn
    rw [fSimplexDiv_eq_sum_centered]
    exact (mul_le_mul_of_nonneg_left
      (h_mono_left _ ⟨div_pos ((T n).real_pos i₀) (R.real_pos i₀), hn.le⟩)
      (R.real_nonneg i₀)).trans
      (Finset.single_le_sum (f := fun i : Fin k ↦ R.real i * g ((T n).real i / R.real i))
        (fun i _ ↦ mul_nonneg (R.real_nonneg i)
          (hnonneg_g _ (div_pos ((T n).real_pos i) (R.real_pos i)))) (Finset.mem_univ i₀))

/-- Divergence matrix of an $f$-divergence:
$\bm{A}_{D_f, \mathbf{R}} = \frac{f''(1)}{2} \bm{\Sigma}_{\mathbf{R}}$. -/
theorem divergenceMatrix_fSimplexDiv (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf2 : 0 < iteratedDeriv 2 f 1) (R : PosPMF k) :
    divergenceMatrix hk (fSimplexDiv f) R =
      ((1 / 2 : ℝ) * iteratedDeriv 2 f 1) • simplexFisherMatrix hk R := by
  rw [divergenceMatrix_eq_half_smul (isSimplexDivergence_fSimplexDiv hk hf_cd hf_conv hf1 hf2) R
    (posDef_pos_smul_simplexFisherMatrix hk R hf2) (fSimplexDiv_taylor2 hk hf_cd hf1 hf2 R),
    smul_smul]

/-- Every smooth strictly convex $f$-divergence (`f 1 = 0`, `iteratedDeriv 2 f 1 > 0`) is an
invariant divergence with proportionality constant $\eta = f''(1) / 2$. -/
theorem isInvariantDivergence_fSimplexDiv (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf_cd : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf2 : 0 < iteratedDeriv 2 f 1) :
    IsInvariantDivergence hk (fSimplexDiv f) :=
  ⟨isSimplexDivergence_fSimplexDiv hk hf_cd hf_conv hf1 hf2,
    (1 / 2 : ℝ) * iteratedDeriv 2 f 1, by positivity,
    divergenceMatrix_fSimplexDiv hk hf_cd hf_conv hf1 hf2⟩

/-! ### 2. Concrete $f$-divergences: KL, $\chi^2$, and $\alpha$-divergences -/

private lemma generator_props_of_hasDerivAt {f df d2f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ ∞ f (Ioi 0))
    (hd1 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (df u) u)
    (hd2 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt df (d2f u) u)
    (hd2_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ d2f u)
    (hf1 : f 1 = 0) :
    ContDiffOn ℝ ∞ f (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) f ∧ f 1 = 0 ∧ iteratedDeriv 2 f 1 = d2f 1 := by
  have hev_d : ∀ u ∈ Ioi (0 : ℝ), deriv f =ᶠ[𝓝 u] df := fun u hu ↦ by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht using (hd1 t ht).deriv
  have hd2_val : ∀ u ∈ Ioi (0 : ℝ), deriv (deriv f) u = d2f u := fun u hu ↦ by
    rw [(hev_d u hu).deriv_eq]; exact (hd2 u hu).deriv
  have hconv : ConvexOn ℝ (Ioi 0) f :=
    convexOn_of_deriv2_nonneg (convex_Ioi 0) hcd.continuousOn
      (by rw [interior_Ioi]; exact fun u hu ↦ (hd1 u hu).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ioi]; intro u hu
          have hd2' := (hd2 u hu).differentiableAt.congr_of_eventuallyEq (hev_d u hu)
          exact hd2'.differentiableWithinAt)
      (by rw [interior_Ioi]; intro u hu; change 0 ≤ deriv (deriv f) u; rw [hd2_val u hu]
          exact hd2_nonneg u hu)
  refine ⟨hcd, hconv, hf1, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_val 1 zero_lt_one]

/-- Kullback--Leibler divergence on `PosPMF k` as the $f$-divergence for $f(u) = u \ln u$. -/
theorem klSimplex_eq_fSimplexDiv (T R : PosPMF k) :
    klSimplex T R = fSimplexDiv (fun u ↦ u * Real.log u) T R := by
  rw [klSimplex_def, fSimplexDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hRi := R.real_ne_zero i; field_simp

private lemma kl_generator_props :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ u * Real.log u) (Ioi 0) ∧
      ConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ u * Real.log u) ∧
      ((fun u : ℝ ↦ u * Real.log u) 1 = 0) ∧
      iteratedDeriv 2 (fun u : ℝ ↦ u * Real.log u) 1 = 1 := by
  simpa using generator_props_of_hasDerivAt
    (f := fun u : ℝ ↦ u * Real.log u)
    (df := fun u : ℝ ↦ Real.log u + 1)
    (d2f := fun u : ℝ ↦ u⁻¹)
    (contDiffOn_id.mul (contDiffOn_id.log fun _ hx ↦ hx.ne'))
    (fun u hu ↦ by
      convert (hasDerivAt_id' u).mul (Real.hasDerivAt_log hu.ne') using 1
      simp [mul_inv_cancel₀ hu.ne'])
    (fun u hu ↦ by simpa [one_div] using (Real.hasDerivAt_log hu.ne').add_const (1 : ℝ))
    (fun _ hu ↦ inv_nonneg.mpr hu.le) (by simp)

/-- Kullback--Leibler divergence `klSimplex` is a simplex divergence (`2 ≤ k`). -/
theorem isSimplexDivergence_klSimplex (hk : 2 ≤ k) : IsSimplexDivergence hk klSimplex := by
  have heq : klSimplex (k := k) = fSimplexDiv (fun u : ℝ ↦ u * Real.log u) :=
    funext fun T ↦ funext fun R ↦ klSimplex_eq_fSimplexDiv T R
  obtain ⟨hcd, hconv, hf1, hf2⟩ := kl_generator_props
  rw [heq]; exact isSimplexDivergence_fSimplexDiv hk hcd hconv hf1 (by linarith)

/-- Divergence matrix of `klSimplex` is $\frac{1}{2} \bm{\Sigma}_{\mathbf{R}}$. -/
theorem divergenceMatrix_klSimplex (hk : 2 ≤ k) (R : PosPMF k) :
    divergenceMatrix hk klSimplex R = (1 / 2 : ℝ) • simplexFisherMatrix hk R := by
  have heq : klSimplex (k := k) = fSimplexDiv (fun u : ℝ ↦ u * Real.log u) :=
    funext fun T ↦ funext fun R ↦ klSimplex_eq_fSimplexDiv T R
  obtain ⟨hcd, hconv, hf1, hf2⟩ := kl_generator_props
  rw [heq, divergenceMatrix_fSimplexDiv hk hcd hconv hf1 (by linarith) R, hf2, mul_one]

/-- Kullback--Leibler divergence `klSimplex` is an invariant divergence (`2 ≤ k`). -/
theorem isInvariantDivergence_klSimplex (hk : 2 ≤ k) : IsInvariantDivergence hk klSimplex :=
  ⟨isSimplexDivergence_klSimplex hk, 1 / 2, by norm_num, divergenceMatrix_klSimplex hk⟩

/-- Chi-square divergence on `PosPMF k` as the $f$-divergence for $f(u) = (u - 1)^2$. -/
theorem chiSqSimplex_eq_fSimplexDiv (T R : PosPMF k) :
    chiSqSimplex T R = fSimplexDiv (fun u ↦ (u - 1) ^ 2) T R := by
  rw [chiSqSimplex_def, fSimplexDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hRi := R.real_ne_zero i; field_simp

private lemma chiSq_generator_props :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ (u - 1) ^ 2) (Ioi 0) ∧
      ConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ (u - 1) ^ 2) ∧
      ((fun u : ℝ ↦ (u - 1) ^ 2) 1 = 0) ∧
      iteratedDeriv 2 (fun u : ℝ ↦ (u - 1) ^ 2) 1 = 2 :=
  generator_props_of_hasDerivAt ((contDiffOn_id.sub contDiffOn_const).pow 2)
    (fun u _ ↦ by convert ((hasDerivAt_id u).sub_const 1).pow 2 using 1)
    (fun u _ ↦ by simpa using ((hasDerivAt_id u).sub_const 1).const_mul (2 : ℝ))
    (fun _ _ ↦ by norm_num) (by simp)

/-- Chi-square divergence `chiSqSimplex` is a simplex divergence (`2 ≤ k`). -/
theorem isSimplexDivergence_chiSqSimplex (hk : 2 ≤ k) : IsSimplexDivergence hk chiSqSimplex := by
  have heq : chiSqSimplex (k := k) = fSimplexDiv (fun u : ℝ ↦ (u - 1) ^ 2) :=
    funext fun T ↦ funext fun R ↦ chiSqSimplex_eq_fSimplexDiv T R
  obtain ⟨hcd, hconv, hf1, hf2⟩ := chiSq_generator_props
  rw [heq]; exact isSimplexDivergence_fSimplexDiv hk hcd hconv hf1 (by linarith)

/-- Divergence matrix of `chiSqSimplex` is $\bm{\Sigma}_{\mathbf{R}}$. -/
theorem divergenceMatrix_chiSqSimplex (hk : 2 ≤ k) (R : PosPMF k) :
    divergenceMatrix hk chiSqSimplex R = simplexFisherMatrix hk R := by
  have heq : chiSqSimplex (k := k) = fSimplexDiv (fun u : ℝ ↦ (u - 1) ^ 2) :=
    funext fun T ↦ funext fun R ↦ chiSqSimplex_eq_fSimplexDiv T R
  obtain ⟨hcd, hconv, hf1, hf2⟩ := chiSq_generator_props
  rw [heq, divergenceMatrix_fSimplexDiv hk hcd hconv hf1 (by linarith) R, hf2]
  norm_num

/-- Chi-square divergence `chiSqSimplex` is an invariant divergence (`2 ≤ k`). -/
theorem isInvariantDivergence_chiSqSimplex (hk : 2 ≤ k) : IsInvariantDivergence hk chiSqSimplex :=
  ⟨isSimplexDivergence_chiSqSimplex hk, 1, zero_lt_one,
    fun R ↦ by rw [divergenceMatrix_chiSqSimplex hk R, one_smul]⟩

/-- The $\alpha$-divergence (`model.tex`, line 145) on `PosPMF k`, defined as the
$f$-divergence for $f(u) = \frac{4}{1 - \alpha^2} (u - u^{(1 - \alpha)/2})$. -/
@[expose] def alphaSimplexDiv (α : ℝ) (T R : PosPMF k) : ℝ :=
  fSimplexDiv (fun u ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2))) T R

lemma alphaSimplexDiv_def (α : ℝ) (T R : PosPMF k) :
    alphaSimplexDiv α T R =
      fSimplexDiv (fun u ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2))) T R := rfl

@[simp, grind =] lemma alphaSimplexDiv_self (α : ℝ) (R : PosPMF k) :
    alphaSimplexDiv α R R = 0 :=
  fSimplexDiv_self (by simp [Real.one_rpow]) R

private lemma alpha_generator_props {α : ℝ} (hα1 : α ≠ 1) (hαm1 : α ≠ -1) :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2))) (Ioi 0) ∧
      ConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2))) ∧
      ((fun u : ℝ ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2))) 1 = 0) ∧
      iteratedDeriv 2 (fun u : ℝ ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2))) 1 = 1 := by
  let p : ℝ := (1 - α) / 2
  let c : ℝ := 4 / (1 - α ^ 2)
  have h1a2 : 1 - α ^ 2 ≠ 0 := by
    rw [show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hα1.symm) (by intro h; apply hαm1; linarith)
  have h := generator_props_of_hasDerivAt
    (f := fun u : ℝ ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2)))
    (df := fun u : ℝ ↦ c * (1 - p * u ^ (p - 1)))
    (d2f := fun u : ℝ ↦ u ^ (p - 2))
    (contDiffOn_const.mul (contDiffOn_id.sub
      (contDiffOn_id.rpow_const_of_ne fun (_ : ℝ) (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne')))
    (fun u hu ↦ by
      have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (1 * p * u ^ (p - 1)) u :=
        (hasDerivAt_id' u).rpow_const (Or.inl hu.ne')
      convert ((hasDerivAt_id' u).sub hp1).const_mul c using 1; ring)
    (fun u hu ↦ by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) (1 * (p - 1) * u ^ (p - 1 - 1)) u :=
        (hasDerivAt_id' u).rpow_const (Or.inl hu.ne')
      convert ((hpow.const_mul p).const_sub (1 : ℝ)).const_mul c using 1
      have hcoeff : c * (-(p * (p - 1))) = 1 := by dsimp [c, p]; field_simp [h1a2]; ring
      rw [show p - 1 - 1 = p - 2 by ring, one_mul]
      linear_combination -u ^ (p - 2) * hcoeff)
    (fun u hu ↦ (Real.rpow_pos_of_pos hu _).le) (by simp [Real.one_rpow])
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2, Real.one_rpow]

/-- For `α ≠ 1` and `α ≠ -1`, `alphaSimplexDiv α` is a simplex divergence (`2 ≤ k`). -/
theorem isSimplexDivergence_alphaSimplexDiv (hk : 2 ≤ k) {α : ℝ} (hα1 : α ≠ 1) (hαm1 : α ≠ -1) :
    IsSimplexDivergence hk (alphaSimplexDiv α) := by
  obtain ⟨hcd, hconv, hf1, hf2⟩ := alpha_generator_props hα1 hαm1
  exact isSimplexDivergence_fSimplexDiv hk hcd hconv hf1 (by linarith)

/-- Divergence matrix of `alphaSimplexDiv α` is $\frac{1}{2} \bm{\Sigma}_{\mathbf{R}}$. -/
theorem divergenceMatrix_alphaSimplexDiv (hk : 2 ≤ k) {α : ℝ} (hα1 : α ≠ 1) (hαm1 : α ≠ -1)
    (R : PosPMF k) :
    divergenceMatrix hk (alphaSimplexDiv α) R = (1 / 2 : ℝ) • simplexFisherMatrix hk R := by
  obtain ⟨hcd, hconv, hf1, hf2⟩ := alpha_generator_props hα1 hαm1
  have heq : alphaSimplexDiv (k := k) α =
      fSimplexDiv (fun u ↦ (4 / (1 - α ^ 2)) * (u - u ^ ((1 - α) / 2))) :=
    funext fun T ↦ funext fun R ↦ alphaSimplexDiv_def α T R
  rw [heq, divergenceMatrix_fSimplexDiv hk hcd hconv hf1 (by linarith) R, hf2, mul_one]

/-- For `α ≠ 1` and `α ≠ -1`, `alphaSimplexDiv α` is an invariant divergence (`2 ≤ k`). -/
theorem isInvariantDivergence_alphaSimplexDiv (hk : 2 ≤ k) {α : ℝ} (hα1 : α ≠ 1) (hαm1 : α ≠ -1) :
    IsInvariantDivergence hk (alphaSimplexDiv α) :=
  ⟨isSimplexDivergence_alphaSimplexDiv hk hα1 hαm1, 1 / 2, by norm_num,
    divergenceMatrix_alphaSimplexDiv hk hα1 hαm1⟩

/-! ### 3. Rényi divergence of order $\alpha > 0$ ($\alpha \neq 1$) -/

/-- Rényi divergence of order $\alpha > 0$ ($\alpha \neq 1$) on `PosPMF k` (`\eqref{eq:renyidiv}`):
$I_\alpha(T \Vert R) = \frac{1}{\alpha - 1} \ln \sum_{i=1}^k T_i^\alpha R_i^{1 - \alpha}$. -/
@[expose] def renyiSimplexDiv (α : ℝ) (T R : PosPMF k) : ℝ :=
  (1 / (α - 1)) * Real.log (∑ i : Fin k, T.real i ^ α * R.real i ^ (1 - α))

lemma renyiSimplexDiv_def (α : ℝ) (T R : PosPMF k) :
    renyiSimplexDiv α T R =
      (1 / (α - 1)) * Real.log (∑ i : Fin k, T.real i ^ α * R.real i ^ (1 - α)) := rfl

@[simp, grind =] lemma renyiSimplexDiv_self (α : ℝ) (R : PosPMF k) :
    renyiSimplexDiv α R R = 0 := by
  rw [renyiSimplexDiv_def]
  have hsum : ∑ i : Fin k, R.real i ^ α * R.real i ^ (1 - α) = 1 := by
    simp_rw [← Real.rpow_add (R.real_pos _), add_sub_cancel, Real.rpow_one, R.sum_real_eq_one]
  simp [hsum]

private lemma renyi_powerSum_pos (α : ℝ) (T R : PosPMF k) (hk : 2 ≤ k) :
    0 < ∑ i : Fin k, T.real i ^ α * R.real i ^ (1 - α) :=
  Finset.sum_pos (fun i _ ↦ mul_pos (Real.rpow_pos_of_pos (T.real_pos i) _)
    (Real.rpow_pos_of_pos (R.real_pos i) _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma renyi_powerSum_eq_one_add_mul (α : ℝ) (hα1 : α ≠ 1) (T R : PosPMF k) :
    ∑ i : Fin k, T.real i ^ α * R.real i ^ (1 - α) =
      1 + (α - 1) * fSimplexDiv (fun u ↦ (1 / (α - 1)) * (u ^ α - 1)) T R := by
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  rw [fSimplexDiv_def, Finset.mul_sum]
  have hterm : ∀ i : Fin k, (α - 1) * (R.real i * ((1 / (α - 1)) *
      ((T.real i / R.real i) ^ α - 1))) = T.real i ^ α * R.real i ^ (1 - α) - R.real i := by
    intro i
    have hRi := R.real_pos i; have hTi := T.real_pos i
    have hrpow : R.real i * (T.real i / R.real i) ^ α = T.real i ^ α * R.real i ^ (1 - α) := by
      rw [Real.div_rpow hTi.le hRi.le, Real.rpow_sub hRi, Real.rpow_one]
      have hRα : R.real i ^ α ≠ 0 := (Real.rpow_pos_of_pos hRi _).ne'
      field_simp
    calc (α - 1) * (R.real i * ((1 / (α - 1)) * ((T.real i / R.real i) ^ α - 1)))
        = R.real i * (T.real i / R.real i) ^ α - R.real i := by field_simp [hαm1]
      _ = T.real i ^ α * R.real i ^ (1 - α) - R.real i := by rw [hrpow]
  simp_rw [hterm, Finset.sum_sub_distrib, R.sum_real_eq_one]; ring

private lemma renyi_power_generator_props {α : ℝ} (hα_pos : 0 < α) (hα1 : α ≠ 1) :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ (1 / (α - 1)) * (u ^ α - 1)) (Ioi 0) ∧
      ConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ (1 / (α - 1)) * (u ^ α - 1)) ∧
      ((fun u : ℝ ↦ (1 / (α - 1)) * (u ^ α - 1)) 1 = 0) ∧
      iteratedDeriv 2 (fun u : ℝ ↦ (1 / (α - 1)) * (u ^ α - 1)) 1 = α := by
  let c : ℝ := 1 / (α - 1)
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have h := generator_props_of_hasDerivAt
    (f := fun u : ℝ ↦ (1 / (α - 1)) * (u ^ α - 1))
    (df := fun u : ℝ ↦ (α / (α - 1)) * u ^ (α - 1))
    (d2f := fun u : ℝ ↦ α * u ^ (α - 2))
    (contDiffOn_const.mul ((contDiffOn_id.rpow_const_of_ne
      fun (_ : ℝ) (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne').sub contDiffOn_const))
    (fun u hu ↦ by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ α) (1 * α * u ^ (α - 1)) u :=
        (hasDerivAt_id' u).rpow_const (Or.inl hu.ne')
      convert (hpow.sub_const (1 : ℝ)).const_mul c using 1
      dsimp [c]; field_simp [hαm1])
    (fun u hu ↦ by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (α - 1)) (1 * (α - 1) * u ^ (α - 1 - 1)) u :=
        (hasDerivAt_id' u).rpow_const (Or.inl hu.ne')
      convert hpow.const_mul (α / (α - 1)) using 1
      rw [show α - 1 - 1 = α - 2 by ring, ← mul_assoc, one_mul]
      congr 1; field_simp [hαm1])
    (fun u hu ↦ mul_nonneg hα_pos.le (Real.rpow_pos_of_pos hu _).le) (by simp)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2, Real.one_rpow, mul_one]

private lemma abs_log_one_add_sub_le_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have h1t_pos : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  have h_upper : Real.log (1 + t) - t ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1t_pos]
  have h_lower : -(2 * t ^ 2) ≤ Real.log (1 + t) - t := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
    rw [Real.log_inv, show (1 + t)⁻¹ - 1 = -t / (1 + t) by field_simp [h1t_pos.ne']; ring,
      neg_div] at h1
    have hbound : t / (1 + t) ≥ t - 2 * t ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ h1t_pos]
      have h1t_ge : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.mp ht).1]
      nlinarith [sq_nonneg t]
    linarith
  exact abs_le.mpr ⟨h_lower, by linarith [sq_nonneg t]⟩

private lemma renyiSimplexDiv_taylor2 (hk : 2 ≤ k) {α : ℝ} (hα_pos : 0 < α) (hα1 : α ≠ 1)
    (R : PosPMF k) :
    (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk (renyiSimplexDiv α) (posPMFCoord R + ε) (posPMFCoord R) -
        (1 / 2 : ℝ) * ⟪ε, (α • simplexFisherMatrix hk R).toEuclideanLin ε⟫)
      =O[𝓝 0] (fun ε ↦ ‖ε‖ ^ 3) := by
  let φ : ℝ → ℝ := fun u ↦ (1 / (α - 1)) * (u ^ α - 1)
  obtain ⟨hφ_cd, hφ_conv, hφ1, hφ2⟩ := renyi_power_generator_props hα_pos hα1
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hφ_tay : (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk (fSimplexDiv φ) (posPMFCoord R + ε) (posPMFCoord R) -
        (1 / 2 : ℝ) * ⟪ε, (α • simplexFisherMatrix hk R).toEuclideanLin ε⟫) =O[𝓝 0]
      (fun ε ↦ ‖ε‖ ^ 3) :=
    (fSimplexDiv_taylor2 hk hφ_cd hφ1 (by linarith) R).congr_left fun ε ↦ by rw [hφ2]
  let A_clm := Matrix.toEuclideanCLM (n := Fin (k - 1)) (𝕜 := ℝ) (α • simplexFisherMatrix hk R)
  have h_quad_O : (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      (1 / 2 : ℝ) * ⟪ε, (α • simplexFisherMatrix hk R).toEuclideanLin ε⟫) =O[𝓝 0]
      (fun ε ↦ ‖ε‖ ^ 2) :=
    IsBigO.of_bound ((1 / 2 : ℝ) * ‖A_clm‖) <| Eventually.of_forall fun ε ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        Real.norm_of_nonneg (sq_nonneg _)]
      calc (1 / 2 : ℝ) * |⟪ε, (α • simplexFisherMatrix hk R).toEuclideanLin ε⟫|
          ≤ (1 / 2 : ℝ) * (‖ε‖ * ‖A_clm ε‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖ε‖ * (‖A_clm‖ * ‖ε‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (A_clm.le_opNorm ε) (norm_nonneg ε)) (by norm_num)
        _ = (1 / 2 : ℝ) * ‖A_clm‖ * ‖ε‖ ^ 2 := by ring
  have h3to2 : (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦ ‖ε‖ ^ 3) =O[𝓝 0]
      (fun ε ↦ ‖ε‖ ^ 2) :=
    IsBigO.of_bound 1 <| by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (k - 1))) one_pos] with ε hε
      rw [Metric.mem_ball, dist_zero_right] at hε
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
        Real.norm_of_nonneg (sq_nonneg _), one_mul, pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) hε.le
  have h_dφ_O2 : (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk (fSimplexDiv φ) (posPMFCoord R + ε) (posPMFCoord R)) =O[𝓝 0]
      (fun ε ↦ ‖ε‖ ^ 2) :=
    ((hφ_tay.trans h3to2).add h_quad_O).congr_left fun ε ↦ by ring
  obtain ⟨C₂, hC₂_ev⟩ := h_dφ_O2.bound
  have hC₂_pos : 0 < max C₂ 1 := by positivity
  obtain ⟨δ_dom, hδ_dom_pos, hδ_dom⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_simplexChartDomain k).mem_nhds (posPMFCoord_mem_simplexChartDomain hk R))
  let r_small := min δ_dom (min 1 (1 / Real.sqrt (2 * |α - 1| * max C₂ 1)))
  have h_log_diff : (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk (renyiSimplexDiv α) (posPMFCoord R + ε) (posPMFCoord R) -
      coordDivergence hk (fSimplexDiv φ) (posPMFCoord R + ε) (posPMFCoord R)) =O[𝓝 0]
      (fun ε ↦ ‖ε‖ ^ 3) := by
    refine IsBigO.of_bound (2 * |α - 1| * (max C₂ 1) ^ 2) ?_
    filter_upwards [hC₂_ev, Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (k - 1)))
      (lt_min hδ_dom_pos (lt_min one_pos (by positivity)) : 0 < r_small)] with ε hε2 hεr
    rw [Metric.mem_ball, dist_zero_right] at hεr
    have hmem_ε : posPMFCoord R + ε ∈ simplexChartDomain k :=
      hδ_dom (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hεr (min_le_left _ _))
    let T_ε := posPMFOfCoord (Nat.le_of_succ_le hk) (posPMFCoord R + ε) hmem_ε
    rw [coordDivergence_of_mem hk (fSimplexDiv φ) hmem_ε (posPMFCoord_mem_simplexChartDomain hk R),
      posPMFOfCoord_posPMFCoord hk R, Real.norm_of_nonneg (sq_nonneg _)] at hε2
    rw [coordDivergence_of_mem hk (renyiSimplexDiv α) hmem_ε
        (posPMFCoord_mem_simplexChartDomain hk R),
      coordDivergence_of_mem hk (fSimplexDiv φ) hmem_ε (posPMFCoord_mem_simplexChartDomain hk R),
      posPMFOfCoord_posPMFCoord hk R]
    have hd_bound : |fSimplexDiv φ T_ε R| ≤ max C₂ 1 * ‖ε‖ ^ 2 :=
      hε2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have ht_le_half : |(α - 1) * fSimplexDiv φ T_ε R| ≤ 1 / 2 := by
      have hε_lt := lt_of_lt_of_le hεr ((min_le_right _ _).trans (min_le_right _ _))
      have hsq_le : ‖ε‖ ^ 2 ≤ 1 / (2 * |α - 1| * max C₂ 1) := by
        calc ‖ε‖ ^ 2 ≤ (1 / Real.sqrt (2 * |α - 1| * max C₂ 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hε_lt.le 2
          _ = 1 / (2 * |α - 1| * max C₂ 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      rw [abs_mul]
      calc |α - 1| * |fSimplexDiv φ T_ε R|
          ≤ |α - 1| * (max C₂ 1 * (1 / (2 * |α - 1| * max C₂ 1))) :=
            mul_le_mul_of_nonneg_left (hd_bound.trans (mul_le_mul_of_nonneg_left hsq_le hC₂_pos.le))
              (abs_nonneg _)
        _ = 1 / 2 := by field_simp [abs_ne_zero.mpr hαm1, hC₂_pos.ne']
    rw [renyiSimplexDiv_def, renyi_powerSum_eq_one_add_mul α hα1 T_ε R, Real.norm_eq_abs,
      norm_pow, norm_norm,
      show (1 / (α - 1)) * Real.log (1 + (α - 1) * fSimplexDiv φ T_ε R) -
        fSimplexDiv φ T_ε R = (1 / (α - 1)) * (Real.log (1 + (α - 1) * fSimplexDiv φ T_ε R) -
        (α - 1) * fSimplexDiv φ T_ε R) by field_simp [hαm1], abs_mul, abs_div, abs_one]
    have hε_le1 : ‖ε‖ ≤ 1 :=
      (lt_of_lt_of_le hεr ((min_le_right _ _).trans (min_le_left _ _))).le
    calc 1 / |α - 1| * |Real.log (1 + (α - 1) * fSimplexDiv φ T_ε R) -
          (α - 1) * fSimplexDiv φ T_ε R|
        ≤ 1 / |α - 1| * (2 * ((α - 1) * fSimplexDiv φ T_ε R) ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le_sq ht_le_half) (by positivity)
      _ = 2 * |α - 1| * |fSimplexDiv φ T_ε R| ^ 2 := by
          rw [mul_pow, ← sq_abs (α - 1), ← sq_abs (fSimplexDiv φ T_ε R)]
          field_simp [abs_ne_zero.mpr hαm1]
      _ ≤ 2 * |α - 1| * (max C₂ 1 * ‖ε‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd_bound 2) (by positivity)
      _ ≤ 2 * |α - 1| * (max C₂ 1) ^ 2 * ‖ε‖ ^ 3 := by
          have hpow4 : (max C₂ 1 * ‖ε‖ ^ 2) ^ 2 = (max C₂ 1) ^ 2 * (‖ε‖ ^ 3 * ‖ε‖) := by
            rw [mul_pow]; ring
          have hle4 : (max C₂ 1) ^ 2 * (‖ε‖ ^ 3 * ‖ε‖) ≤ (max C₂ 1) ^ 2 * ‖ε‖ ^ 3 :=
            mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 3) hε_le1) (sq_nonneg _)
          calc 2 * |α - 1| * (max C₂ 1 * ‖ε‖ ^ 2) ^ 2
              = 2 * |α - 1| * ((max C₂ 1) ^ 2 * (‖ε‖ ^ 3 * ‖ε‖)) := by rw [hpow4]
            _ ≤ 2 * |α - 1| * ((max C₂ 1) ^ 2 * ‖ε‖ ^ 3) :=
                mul_le_mul_of_nonneg_left hle4 (by positivity)
            _ = 2 * |α - 1| * (max C₂ 1) ^ 2 * ‖ε‖ ^ 3 := by ring
  exact (h_log_diff.add hφ_tay).congr_left fun ε ↦ by ring

/-- For `2 ≤ k`, `0 < α`, and `α ≠ 1`, Rényi divergence `renyiSimplexDiv α` is a simplex
divergence. -/
theorem isSimplexDivergence_renyiSimplexDiv (hk : 2 ≤ k) {α : ℝ} (hα_pos : 0 < α) (hα1 : α ≠ 1) :
    IsSimplexDivergence hk (renyiSimplexDiv α) := by
  let φ : ℝ → ℝ := fun u ↦ (1 / (α - 1)) * (u ^ α - 1)
  obtain ⟨hφ_cd, hφ_conv, hφ1, hφ2⟩ := renyi_power_generator_props hα_pos hα1
  have hDφ := isSimplexDivergence_fSimplexDiv hk hφ_cd hφ_conv hφ1 (by linarith)
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hnonneg_all : ∀ T R : PosPMF k, 0 ≤ renyiSimplexDiv α T R := by
    intro T R
    rw [renyiSimplexDiv_def, renyi_powerSum_eq_one_add_mul α hα1 T R]
    have hnonneg := hDφ.nonneg T R
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hs_pos : 0 < 1 + (α - 1) * fSimplexDiv φ T R := by
        rw [← renyi_powerSum_eq_one_add_mul α hα1 T R]; exact renyi_powerSum_pos α T R hk
      have hdiv_le : (1 : ℝ) / (α - 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (zero_le_one : (0 : ℝ) ≤ 1) (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos hdiv_le (Real.log_nonpos hs_pos.le (by nlinarith))
    · exact mul_nonneg (div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (by linarith))
        (Real.log_nonneg (by nlinarith))
  refine ⟨?_, hnonneg_all, ?_,
    fun R ↦ ⟨(α • simplexFisherMatrix hk R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ),
      posDef_pos_smul_simplexFisherMatrix hk R hα_pos,
      renyiSimplexDiv_taylor2 hk hα_pos hα1 R⟩, ?_⟩
  · let S : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun p ↦
      ∑ i : Fin k, simplexCoordProb hk p.1 i ^ α * simplexCoordProb hk p.2 i ^ (1 - α)
    have hS_pos : ∀ p ∈ simplexChartDomain k ×ˢ simplexChartDomain k, 0 < S p := fun p hp ↦
      Finset.sum_pos (fun i _ ↦ mul_pos
        (Real.rpow_pos_of_pos (simplexCoordProb_pos hk hp.1 i) _)
        (Real.rpow_pos_of_pos (simplexCoordProb_pos hk hp.2 i) _))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hS_cd : ContDiffOn ℝ ∞ S (simplexChartDomain k ×ˢ simplexChartDomain k) := by
      refine ContDiffOn.sum fun i _ ↦ ?_
      have hp1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) ×
          EuclideanSpace ℝ (Fin (k - 1)) ↦ simplexCoordProb hk p.1 i)
          (simplexChartDomain k ×ˢ simplexChartDomain k) :=
        ((contDiff_simplexCoordProb hk i).comp contDiff_fst).contDiffOn
      have hp2 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) ×
          EuclideanSpace ℝ (Fin (k - 1)) ↦ simplexCoordProb hk p.2 i)
          (simplexChartDomain k ×ˢ simplexChartDomain k) :=
        ((contDiff_simplexCoordProb hk i).comp contDiff_snd).contDiffOn
      exact (hp1.rpow_const_of_ne fun p hp ↦ (simplexCoordProb_pos hk hp.1 i).ne').mul
        (hp2.rpow_const_of_ne fun p hp ↦ (simplexCoordProb_pos hk hp.2 i).ne')
    refine ((contDiffOn_const (c := (1 : ℝ) / (α - 1))).mul
      (hS_cd.log fun p hp ↦ (hS_pos p hp).ne')).congr fun p hp ↦ ?_
    rw [coordDivergence_of_mem hk (renyiSimplexDiv α) hp.1 hp.2, renyiSimplexDiv_def]
    congr 1; refine congrArg Real.log (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [simplexCoordProb_eq_real hk hp.1 i, simplexCoordProb_eq_real hk hp.2 i]
  · intro T R; constructor
    · intro h0; rw [renyiSimplexDiv_def] at h0
      have hlog0 : Real.log (∑ i : Fin k, T.real i ^ α * R.real i ^ (1 - α)) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (div_ne_zero one_ne_zero hαm1)
      have hs1 : ∑ i : Fin k, T.real i ^ α * R.real i ^ (1 - α) = 1 :=
        ((Real.log_eq_zero.mp hlog0).resolve_left (renyi_powerSum_pos α T R hk).ne').resolve_right
          (by linarith [renyi_powerSum_pos α T R hk])
      rw [renyi_powerSum_eq_one_add_mul α hα1 T R] at hs1
      have hf0 : fSimplexDiv φ T R = 0 :=
        (mul_eq_zero.mp (by linarith : (α - 1) * fSimplexDiv φ T R = 0)).resolve_left hαm1
      exact (hDφ.eq_zero_iff T R).mp hf0
    · rintro rfl; exact renyiSimplexDiv_self α _
  · intro R T T' hex hlim
    obtain ⟨c, hc_pos, hev_c⟩ := (ennreal_ofReal_liminf_pos_iff fun n ↦ hDφ.nonneg (T n) R).mp
      (hDφ.2.2.2.2 R T T' hex hlim)
    rw [ennreal_ofReal_liminf_pos_iff fun n ↦ hnonneg_all (T n) R]
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · let c₀ := min c (1 / (2 * (1 - α)))
      have hc₀_pos : 0 < c₀ := lt_min hc_pos (by positivity)
      have h1_sub_pos : 0 < 1 + (α - 1) * c₀ := by
        have hle : c₀ ≤ 1 / (2 * (1 - α)) := min_le_right _ _
        rw [le_div_iff₀ (by linarith)] at hle; linarith
      have hdiv_neg : (1 : ℝ) / (α - 1) < 0 :=
        div_neg_of_pos_of_neg (zero_lt_one : (0 : ℝ) < 1) (by linarith)
      have hdiv_le : (1 : ℝ) / (α - 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (zero_le_one : (0 : ℝ) ≤ 1) (by linarith)
      refine ⟨(1 / (α - 1)) * Real.log (1 + (α - 1) * c₀),
        mul_pos_of_neg_of_neg hdiv_neg (Real.log_neg h1_sub_pos (by nlinarith)), ?_⟩
      filter_upwards [hev_c] with n hn
      have hn' : c₀ ≤ fSimplexDiv φ (T n) R := (min_le_left _ _).trans hn
      have hs_pos : 0 < 1 + (α - 1) * fSimplexDiv φ (T n) R := by
        rw [← renyi_powerSum_eq_one_add_mul α hα1 (T n) R]; exact renyi_powerSum_pos α (T n) R hk
      rw [renyiSimplexDiv_def, renyi_powerSum_eq_one_add_mul α hα1 (T n) R]
      exact mul_le_mul_of_nonpos_left (Real.log_le_log hs_pos (by nlinarith)) hdiv_le
    · refine ⟨(1 / (α - 1)) * Real.log (1 + (α - 1) * c),
        mul_pos (div_pos (zero_lt_one : (0 : ℝ) < 1) (by linarith))
          (Real.log_pos (by nlinarith)), ?_⟩
      filter_upwards [hev_c] with n hn
      rw [renyiSimplexDiv_def, renyi_powerSum_eq_one_add_mul α hα1 (T n) R]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by nlinarith) (by nlinarith))
        (div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (by linarith))

/-- Divergence matrix of `renyiSimplexDiv α` is $\frac{\alpha}{2} \bm{\Sigma}_{\mathbf{R}}$. -/
theorem divergenceMatrix_renyiSimplexDiv (hk : 2 ≤ k) {α : ℝ} (hα_pos : 0 < α) (hα1 : α ≠ 1)
    (R : PosPMF k) :
    divergenceMatrix hk (renyiSimplexDiv α) R = (α / 2) • simplexFisherMatrix hk R := by
  rw [divergenceMatrix_eq_half_smul (isSimplexDivergence_renyiSimplexDiv hk hα_pos hα1) R
    (posDef_pos_smul_simplexFisherMatrix hk R hα_pos) (renyiSimplexDiv_taylor2 hk hα_pos hα1 R),
    smul_smul, one_div_mul_eq_div]

/-- For `2 ≤ k`, `0 < α`, and `α ≠ 1`, `renyiSimplexDiv α` is an invariant divergence. -/
theorem isInvariantDivergence_renyiSimplexDiv (hk : 2 ≤ k) {α : ℝ} (hα_pos : 0 < α) (hα1 : α ≠ 1) :
    IsInvariantDivergence hk (renyiSimplexDiv α) :=
  ⟨isSimplexDivergence_renyiSimplexDiv hk hα_pos hα1, α / 2, by positivity,
    divergenceMatrix_renyiSimplexDiv hk hα_pos hα1⟩

/-! ### 4. Bregman divergence, Squared Mahalanobis distance, & Simulation Weight -/

/-- Bregman divergence on `PosPMF k` (`\eqref{eq:Bregdef}`):
$D_\phi(T \Vert R) = \phi(\mathbf{T}) - \phi(\mathbf{R})
- (\mathbf{T} - \mathbf{R})^{\mathsf{T}} \nabla\phi(\mathbf{R})$. -/
@[expose] def bregmanSimplexDiv (_hk : 2 ≤ k) (φ : EuclideanSpace ℝ (Fin (k - 1)) → ℝ)
    (T R : PosPMF k) : ℝ :=
  φ (posPMFCoord T) - φ (posPMFCoord R) -
    fderiv ℝ φ (posPMFCoord R) (posPMFCoord T - posPMFCoord R)

lemma bregmanSimplexDiv_def (hk : 2 ≤ k) (φ : EuclideanSpace ℝ (Fin (k - 1)) → ℝ)
    (T R : PosPMF k) :
    bregmanSimplexDiv hk φ T R =
      φ (posPMFCoord T) - φ (posPMFCoord R) -
        fderiv ℝ φ (posPMFCoord R) (posPMFCoord T - posPMFCoord R) := rfl

@[simp, grind =] lemma bregmanSimplexDiv_self (hk : 2 ≤ k)
    (φ : EuclideanSpace ℝ (Fin (k - 1)) → ℝ) (R : PosPMF k) :
    bregmanSimplexDiv hk φ R R = 0 := by
  simp [bregmanSimplexDiv_def]

/-- Squared Mahalanobis distance on `PosPMF k` (`\eqref{eq:mahadiv}`):
$D_{\mathrm{SM}}(T \Vert R) = (\mathbf{T} - \mathbf{R})^{\mathsf{T}} \bm{W}_{\mathbf{R}}
(\mathbf{T} - \mathbf{R})$. -/
@[expose] def mahalanobisSimplexDiv (_hk : 2 ≤ k)
    (W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (T R : PosPMF k) : ℝ :=
  ⟪posPMFCoord T - posPMFCoord R, (W R).toEuclideanLin (posPMFCoord T - posPMFCoord R)⟫

lemma mahalanobisSimplexDiv_def (hk : 2 ≤ k)
    (W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (T R : PosPMF k) :
    mahalanobisSimplexDiv hk W T R =
      ⟪posPMFCoord T - posPMFCoord R,
        (W R).toEuclideanLin (posPMFCoord T - posPMFCoord R)⟫ := rfl

@[simp, grind =] lemma mahalanobisSimplexDiv_self (hk : 2 ≤ k)
    (W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (R : PosPMF k) :
    mahalanobisSimplexDiv hk W R R = 0 := by
  simp [mahalanobisSimplexDiv_def]

private lemma inner_toEuclideanLin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪v, M.toEuclideanLin u⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M j i = M i j := by simpa using congrFun (congrFun hM i) j
  rw [hij]; ring

/-- When `W R` is symmetric (`IsHermitian`), the squared Mahalanobis distance at `R` equals the
Bregman divergence for the quadratic potential $\phi(\mathbf{x}) = \mathbf{x}^{\mathsf{T}}
\bm{W}_{\mathbf{R}} \mathbf{x}$. -/
theorem mahalanobisSimplexDiv_eq_bregmanSimplexDiv (hk : 2 ≤ k)
    (W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (T R : PosPMF k)
    (hW_symm : (W R).IsHermitian) :
    mahalanobisSimplexDiv hk W T R =
      bregmanSimplexDiv hk (fun x ↦ ⟪x, (W R).toEuclideanLin x⟫) T R := by
  let A : EuclideanSpace ℝ (Fin (k - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k - 1)) :=
    Matrix.toEuclideanCLM (n := Fin (k - 1)) (𝕜 := ℝ) (W R)
  let φ : EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun x ↦ ⟪x, A x⟫
  have hA_apply : ∀ x : EuclideanSpace ℝ (Fin (k - 1)), A x = (W R).toEuclideanLin x := fun _ ↦ rfl
  have hderiv : ∀ x v : EuclideanSpace ℝ (Fin (k - 1)), fderiv ℝ φ x v = 2 * ⟪x, A v⟫ := by
    intro x v
    let L : EuclideanSpace ℝ (Fin (k - 1)) →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (A x)
    have hL_apply : ∀ w : EuclideanSpace ℝ (Fin (k - 1)), L w = 2 * ⟪x, A w⟫ := fun w ↦ by
      simp only [L, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm w (A x), hA_apply w, hA_apply x,
        inner_toEuclideanLin_symm hW_symm w x]
    have hfd : HasFDerivAt φ L x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hsq_o : (fun w : EuclideanSpace ℝ (Fin (k - 1)) ↦ ‖w‖ ^ 2) =o[𝓝 0]
          (fun w : EuclideanSpace ℝ (Fin (k - 1)) ↦ w) :=
        isLittleO_norm_right.mp <|
          (isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto
            (by simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin (k - 1)))))
      refine (IsBigO.of_bound ‖A‖ (Eventually.of_forall fun w ↦ ?_)).trans_isLittleO hsq_o
      have hrem : φ (x + w) - φ x - L w = ⟪w, A w⟫ := by
        dsimp [φ]; rw [hL_apply w, map_add, inner_add_left, inner_add_right, inner_add_right,
          hA_apply x, hA_apply w, inner_toEuclideanLin_symm hW_symm w x]; ring
      rw [hrem, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (A.le_opNorm w) (norm_nonneg w)).trans_eq (by ring)
    rw [hfd.fderiv, hL_apply v]
  let t := posPMFCoord T; let r := posPMFCoord R
  have hderiv_r : fderiv ℝ (fun x ↦ ⟪x, (W R).toEuclideanLin x⟫) r (t - r) =
      2 * ⟪r, (W R).toEuclideanLin (t - r)⟫ := hderiv r (t - r)
  rw [mahalanobisSimplexDiv_def, bregmanSimplexDiv_def, hderiv_r]
  dsimp [t, r]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have hsym : ⟪posPMFCoord T, (W R).toEuclideanLin (posPMFCoord R)⟫ =
      ⟪posPMFCoord R, (W R).toEuclideanLin (posPMFCoord T)⟫ :=
    inner_toEuclideanLin_symm hW_symm (posPMFCoord T) (posPMFCoord R)
  linarith

/-- Smoothness criterion for `coordDivergence hk (mahalanobisSimplexDiv hk W)` from entrywise
$C^\infty$ regularity of `W` in simplex coordinates. -/
theorem contDiffOn_coordDivergence_mahalanobisSimplexDiv (hk : 2 ≤ k)
    {W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    (hW_entry : ∀ i j : Fin (k - 1), ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (k - 1)) ↦
        have : Decidable (y ∈ simplexChartDomain k) := Classical.propDecidable _
        if hy : y ∈ simplexChartDomain k then
          W (posPMFOfCoord (Nat.le_of_succ_le hk) y hy) i j
        else 0)
      (simplexChartDomain k)) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) ↦
        coordDivergence hk (mahalanobisSimplexDiv hk W) p.1 p.2)
      (simplexChartDomain k ×ˢ simplexChartDomain k) := by
  classical
  let F : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun p ↦
    ∑ i : Fin (k - 1), ∑ j : Fin (k - 1),
      (p.1 i - p.2 i) *
        (if hy : p.2 ∈ simplexChartDomain k then
          W (posPMFOfCoord (Nat.le_of_succ_le hk) p.2 hy) i j else 0) *
        (p.1 j - p.2 j)
  have hF_cd : ContDiffOn ℝ ∞ F (simplexChartDomain k ×ˢ simplexChartDomain k) := by
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    have hi1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) ×
        EuclideanSpace ℝ (Fin (k - 1)) ↦ p.1 i - p.2 i)
        (simplexChartDomain k ×ˢ simplexChartDomain k) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)).contDiffOn
    have hj1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) ×
        EuclideanSpace ℝ (Fin (k - 1)) ↦ p.1 j - p.2 j)
        (simplexChartDomain k ×ˢ simplexChartDomain k) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd)).contDiffOn
    have hWij : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) ×
        EuclideanSpace ℝ (Fin (k - 1)) ↦
          if hy : p.2 ∈ simplexChartDomain k then
            W (posPMFOfCoord (Nat.le_of_succ_le hk) p.2 hy) i j else 0)
        (simplexChartDomain k ×ˢ simplexChartDomain k) :=
      (hW_entry i j).comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
    exact (hi1.mul hWij).mul hj1
  refine hF_cd.congr fun p hp ↦ ?_
  rw [coordDivergence_of_mem hk (mahalanobisSimplexDiv hk W) hp.1 hp.2, mahalanobisSimplexDiv_def]
  simp only [F, hp.2, ↓reduceDIte, posPMFCoord_posPMFOfCoord, PiLp.inner_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma exists_pos_mul_norm_sq_le_quadForm_ex {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  let q : EuclideanSpace ℝ ι → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
    ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp [PiLp.norm_single]⟩
    (show Continuous q from
      Continuous.inner continuous_id A.toEuclideanLin.continuous_of_finiteDimensional).continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h ↦ by
    have hnorm := mem_sphere_zero_iff_norm.mp hv₀_mem; simp [WithLp.ofLp_injective 2 h] at hnorm
  refine ⟨q v₀, by simpa [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, dotProduct, star_trivial, mul_comm] using hA.dotProduct_mulVec_pos hv₀_ne,
    fun v ↦ ?_⟩
  by_cases hv : v = 0; · subst hv; simp [q]
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_ge : q v₀ ≤ q ((‖v‖⁻¹) • v) := hv₀_min (by simp [norm_smul, hnv_pos.ne'])
    rw [show q ((‖v‖⁻¹) • v) = (‖v‖ ^ 2)⁻¹ * q v by
      simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp [hnv_pos.ne']] at hu_ge
    exact (mul_le_mul_of_nonneg_right hu_ge (sq_nonneg _)).trans_eq
      (by dsimp [q]; field_simp [hnv_pos.ne'])

private lemma posDef_two_smul_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : ((2 : ℝ) • A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; simp [show A j i = A i j by simpa using congrFun (congrFun hA.isHermitian i) j]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos two_pos (hA.dotProduct_mulVec_pos hx)

private lemma mahalanobisSimplexDiv_taylor2 (hk : 2 ≤ k)
    (W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) (R : PosPMF k) :
    (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk (mahalanobisSimplexDiv hk W) (posPMFCoord R + ε) (posPMFCoord R) -
        (1 / 2 : ℝ) * ⟪ε, ((2 : ℝ) • W R).toEuclideanLin ε⟫)
      =O[𝓝 0] (fun ε ↦ ‖ε‖ ^ 3) := by
  obtain ⟨δ_dom, hδ_dom_pos, hδ_dom⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_simplexChartDomain k).mem_nhds (posPMFCoord_mem_simplexChartDomain hk R))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (k - 1))) hδ_dom_pos] with ε hε
  rw [Metric.mem_ball, dist_zero_right] at hε
  have hmem_ε : posPMFCoord R + ε ∈ simplexChartDomain k :=
    hδ_dom (by simpa [Metric.mem_ball, dist_eq_norm] using hε)
  rw [coordDivergence_of_mem hk (mahalanobisSimplexDiv hk W) hmem_ε
      (posPMFCoord_mem_simplexChartDomain hk R), posPMFOfCoord_posPMFCoord hk R,
    mahalanobisSimplexDiv_def, posPMFCoord_posPMFOfCoord, add_sub_cancel_left]
  have hzero : ⟪ε, (W R).toEuclideanLin ε⟫ -
      (1 / 2 : ℝ) * ⟪ε, ((2 : ℝ) • W R).toEuclideanLin ε⟫ = 0 := by
    simp [Matrix.toEuclideanLin, real_inner_smul_right]
  rw [hzero, norm_zero, one_mul, norm_pow, norm_norm]
  exact pow_nonneg (norm_nonneg _) 3

/-- For any smooth positive-definite weight field `W`, `mahalanobisSimplexDiv hk W` is a simplex
divergence (`2 ≤ k`). -/
theorem isSimplexDivergence_mahalanobisSimplexDiv (hk : 2 ≤ k)
    {W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    (hW_pd : ∀ R : PosPMF k, (W R).PosDef)
    (hW_cd : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) ↦
        coordDivergence hk (mahalanobisSimplexDiv hk W) p.1 p.2)
      (simplexChartDomain k ×ˢ simplexChartDomain k)) :
    IsSimplexDivergence hk (mahalanobisSimplexDiv hk W) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hne_idx : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  refine ⟨hW_cd, ?_, ?_,
    fun R ↦ ⟨(2 : ℝ) • W R, posDef_two_smul_of_posDef (hW_pd R),
      mahalanobisSimplexDiv_taylor2 hk W R⟩, ?_⟩
  · intro T R; rw [mahalanobisSimplexDiv_def]
    obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_quadForm_ex (hW_pd R)
    exact (mul_nonneg hc_pos.le (sq_nonneg _)).trans (hc_le _)
  · intro T R; constructor
    · intro h0; rw [mahalanobisSimplexDiv_def] at h0
      obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_quadForm_ex (hW_pd R)
      have hsq0 : ‖posPMFCoord T - posPMFCoord R‖ ^ 2 ≤ 0 := by
        nlinarith [hc_le (posPMFCoord T - posPMFCoord R)]
      have hnorm0 : ‖posPMFCoord T - posPMFCoord R‖ = 0 :=
        le_antisymm (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)) ▸ le_rfl) (norm_nonneg _)
      exact posPMFCoord_injective hk1 (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
    · rintro rfl; exact mahalanobisSimplexDiv_self hk W _
  · intro R T T' hex hlim
    obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_quadForm_ex (hW_pd R)
    simp_rw [mahalanobisSimplexDiv_def]
    rw [ennreal_ofReal_liminf_pos_iff fun n ↦
      (mul_nonneg hc_pos.le (sq_nonneg _)).trans (hc_le _)]
    have hcoord_lim : Tendsto (fun n ↦ posPMFCoord (T n)) atTop (𝓝 (pmfCoord T')) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin (k - 1) ↦ ℝ)).tendsto (pmfCoord T').ofLp).comp
        (tendsto_pi_nhds.mpr fun i ↦ hlim ⟨i.val, by omega⟩)
    have hnot_mem : pmfCoord T' ∉ simplexChartDomain k :=
      (exists_apply_eq_zero_iff_pmfCoord_notMem hk1 T').mp hex
    have hne_R : pmfCoord T' ≠ posPMFCoord R := fun h ↦
      hnot_mem (h ▸ posPMFCoord_mem_simplexChartDomain hk R)
    let δ : ℝ := ‖pmfCoord T' - posPMFCoord R‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_R)
    refine ⟨c * (δ / 2) ^ 2, mul_pos hc_pos (sq_pos_of_pos (half_pos hδ_pos)), ?_⟩
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hcoord_lim).eventually
      (gt_mem_nhds (half_pos hδ_pos))] with n hn
    have htri : δ / 2 ≤ ‖posPMFCoord (T n) - posPMFCoord R‖ := by
      have h1 : δ ≤ ‖posPMFCoord (T n) - pmfCoord T'‖ + ‖posPMFCoord (T n) - posPMFCoord R‖ := by
        calc δ = ‖(pmfCoord T' - posPMFCoord (T n)) + (posPMFCoord (T n) - posPMFCoord R)‖ := by
              dsimp [δ]; congr 1; abel
          _ ≤ ‖pmfCoord T' - posPMFCoord (T n)‖ + ‖posPMFCoord (T n) - posPMFCoord R‖ :=
              norm_add_le _ _
          _ = ‖posPMFCoord (T n) - pmfCoord T'‖ + ‖posPMFCoord (T n) - posPMFCoord R‖ := by
              rw [norm_sub_rev]
      linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hδ_pos).le htri 2) hc_pos.le).trans
      (hc_le _)

/-- Constant positive-definite weight corollary: `mahalanobisSimplexDiv hk (fun _ ↦ W₀)` is a
simplex divergence (`2 ≤ k`). -/
theorem isSimplexDivergence_mahalanobisSimplexDiv_const (hk : 2 ≤ k)
    {W₀ : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hW₀ : W₀.PosDef) :
    IsSimplexDivergence hk (mahalanobisSimplexDiv hk fun _ ↦ W₀) := by
  classical
  exact isSimplexDivergence_mahalanobisSimplexDiv hk (fun _ ↦ hW₀)
    (contDiffOn_coordDivergence_mahalanobisSimplexDiv hk fun i j ↦
      (contDiffOn_const (c := W₀ i j)).congr fun _ hy ↦ by simp [hy])

/-- Divergence matrix of `mahalanobisSimplexDiv hk W` at `R` is `W R`. -/
theorem divergenceMatrix_mahalanobisSimplexDiv (hk : 2 ≤ k)
    {W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    (hW_pd : ∀ R : PosPMF k, (W R).PosDef)
    (hW_cd : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) ↦
        coordDivergence hk (mahalanobisSimplexDiv hk W) p.1 p.2)
      (simplexChartDomain k ×ˢ simplexChartDomain k)) (R : PosPMF k) :
    divergenceMatrix hk (mahalanobisSimplexDiv hk W) R = W R := by
  rw [divergenceMatrix_eq_half_smul (isSimplexDivergence_mahalanobisSimplexDiv hk hW_pd hW_cd) R
    (posDef_two_smul_of_posDef (hW_pd R)) (mahalanobisSimplexDiv_taylor2 hk W R), smul_smul]
  norm_num

/-- Non-invariance criterion for squared Mahalanobis distance (`model.tex`, line 163): if `W R` is
not a positive scalar multiple of $\bm{\Sigma}_{\mathbf{R}}$ at some `R`, then
`mahalanobisSimplexDiv hk W` is a non-invariant divergence. -/
theorem isNonInvariantDivergence_mahalanobisSimplexDiv (hk : 2 ≤ k)
    {W : PosPMF k → Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ}
    (hW_pd : ∀ R : PosPMF k, (W R).PosDef)
    (hW_cd : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) ↦
        coordDivergence hk (mahalanobisSimplexDiv hk W) p.1 p.2)
      (simplexChartDomain k ×ˢ simplexChartDomain k))
    (h_noninv : ∃ R : PosPMF k, ∀ η : ℝ, 0 < η → W R ≠ η • simplexFisherMatrix hk R) :
    IsNonInvariantDivergence hk (mahalanobisSimplexDiv hk W) := by
  refine ⟨isSimplexDivergence_mahalanobisSimplexDiv hk hW_pd hW_cd, ?_⟩
  rintro ⟨_, η, hη_pos, hmat⟩
  obtain ⟨R, hR⟩ := h_noninv
  exact hR η hη_pos ((divergenceMatrix_mahalanobisSimplexDiv hk hW_pd hW_cd R).symm.trans (hmat R))

/-- Simulation weight matrix $\bm{W}_{\mathbf{P}}$ (`Simulations.tex`, lines 3–8):
$\bm{W}_{\mathbf{P}}(i, j) = \frac{\delta_{ij}}{2 P_i^2} + \frac{1}{2 P_k^2}$. -/
def simMahalanobisWeight (hk : 2 ≤ k) (P : PosPMF k) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 / (2 * P.real ⟨i.val, by omega⟩ ^ 2) else 0) +
      1 / (2 * P.real ⟨k - 1, by omega⟩ ^ 2)

lemma simMahalanobisWeight_def (hk : 2 ≤ k) (P : PosPMF k) :
    simMahalanobisWeight hk P = Matrix.of fun i j ↦
      (if i = j then 1 / (2 * P.real ⟨i.val, by omega⟩ ^ 2) else 0) +
        1 / (2 * P.real ⟨k - 1, by omega⟩ ^ 2) := by
  ext i j; simp [simMahalanobisWeight]

@[simp, grind =] lemma simMahalanobisWeight_apply (hk : 2 ≤ k) (P : PosPMF k)
    (i j : Fin (k - 1)) : simMahalanobisWeight hk P i j =
      (if i = j then 1 / (2 * P.real ⟨i.val, by omega⟩ ^ 2) else 0) +
        1 / (2 * P.real ⟨k - 1, by omega⟩ ^ 2) := by
  simp [simMahalanobisWeight]

/-- Positive definiteness of `simMahalanobisWeight hk P` for every `P : PosPMF k` (`2 ≤ k`). -/
theorem posDef_simMahalanobisWeight (hk : 2 ≤ k) (P : PosPMF k) :
    (simMahalanobisWeight hk P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (simMahalanobisWeight hk P *ᵥ x) =
      (∑ i : Fin (k - 1), (x i) ^ 2 / (2 * P.real ⟨i.val, by omega⟩ ^ 2)) +
        (∑ i : Fin (k - 1), x i) ^ 2 / (2 * P.real ⟨k - 1, by omega⟩ ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, simMahalanobisWeight_apply,
      Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]; ring
    · rw [pow_two (∑ i : Fin (k - 1), x i), Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hpos₀ := div_pos (sq_pos_of_ne_zero hi₀)
    (mul_pos two_pos (sq_pos_of_pos (P.real_pos ⟨i₀.val, by omega⟩)))
  have hle_sum := Finset.single_le_sum
    (f := fun i : Fin (k - 1) ↦ (x i) ^ 2 / (2 * P.real ⟨i.val, by omega⟩ ^ 2))
    (fun i _ ↦ div_nonneg (sq_nonneg (x i))
      (mul_nonneg zero_le_two (sq_nonneg (P.real _)))) (Finset.mem_univ i₀)
  linarith [div_nonneg (sq_nonneg (∑ i : Fin (k - 1), x i))
    (mul_nonneg zero_le_two (sq_nonneg (P.real ⟨k - 1, by omega⟩)))]

/-- The squared Mahalanobis distance with weight `simMahalanobisWeight hk` is a simplex divergence
for all `2 ≤ k`. -/
theorem isSimplexDivergence_simMahalanobis (hk : 2 ≤ k) :
    IsSimplexDivergence hk (mahalanobisSimplexDiv hk (simMahalanobisWeight hk)) := by
  classical
  refine isSimplexDivergence_mahalanobisSimplexDiv hk (posDef_simMahalanobisWeight hk)
    (contDiffOn_coordDivergence_mahalanobisSimplexDiv hk fun i j ↦ ?_)
  let g : EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun y ↦
    (if i = j then 1 / (2 * simplexCoordProb hk y ⟨i.val, by omega⟩ ^ 2) else 0) +
      1 / (2 * simplexCoordProb hk y ⟨k - 1, by omega⟩ ^ 2)
  have hg_cd : ContDiffOn ℝ ∞ g (simplexChartDomain k) := by
    refine ContDiffOn.add ?_ ?_
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        exact contDiffOn_const.div (contDiffOn_const.mul
          (((contDiff_simplexCoordProb hk ⟨i.val, by omega⟩).contDiffOn).pow 2))
          fun y hy ↦ (mul_pos two_pos (sq_pos_of_pos (simplexCoordProb_pos hk hy _))).ne'
      · simp [hij, contDiffOn_const]
    · exact contDiffOn_const.div (contDiffOn_const.mul
        (((contDiff_simplexCoordProb hk ⟨k - 1, by omega⟩).contDiffOn).pow 2))
        fun y hy ↦ (mul_pos two_pos (sq_pos_of_pos (simplexCoordProb_pos hk hy _))).ne'
  refine hg_cd.congr fun y hy ↦ ?_
  dsimp [g]
  simp only [hy, ↓reduceDIte, simMahalanobisWeight_apply,
    simplexCoordProb_eq_real hk hy ⟨i.val, by omega⟩,
    simplexCoordProb_eq_real hk hy ⟨k - 1, by omega⟩]

/-- For $k = 3$ (`Simulations.tex`, line 10), the squared Mahalanobis distance with weight
`simMahalanobisWeight` is a non-invariant divergence. -/
theorem isNonInvariantDivergence_simMahalanobis_three :
    IsNonInvariantDivergence (by omega : 2 ≤ 3)
      (mahalanobisSimplexDiv (by omega : 2 ≤ 3) (simMahalanobisWeight (by omega : 2 ≤ 3))) := by
  let hk3 : 2 ≤ 3 := by omega
  refine isNonInvariantDivergence_mahalanobisSimplexDiv hk3 (posDef_simMahalanobisWeight hk3)
    (isSimplexDivergence_simMahalanobis hk3).contDiffOn ?_
  let P₀ : PosPMF 3 := PosPMF.mkOfReal ![1 / 4, 1 / 4, 1 / 2]
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)
  refine ⟨P₀, fun (η : ℝ) _ heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  have h01 := congrFun (congrFun heq 0) 1
  simp only [simMahalanobisWeight_apply, Matrix.smul_apply, simplexFisherMatrix_apply,
    ↓reduceIte, P₀, PosPMF.real_mkOfReal] at h00 h01
  norm_num at h00 h01
  linarith

end Papers.arxiv_2403_03537
