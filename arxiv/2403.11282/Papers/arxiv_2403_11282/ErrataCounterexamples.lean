module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aykut Has, Beyhan Yılmaz, "On non-Newtonian
   Helices in Multiplicative Euclidean Space", arXiv:2403.11282 (v1),
   https://arxiv.org/abs/2403.11282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11282.Examples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes Counterexamples

Compiling genuine-carrier counterexamples on $\mathbb{R}_*$ and $\mathbb{E}_*^3$ for each of the
compiled source discrepancies in Has & Yılmaz, *On non-Newtonian Helices in Multiplicative
Euclidean Space*, `arXiv:2403.11282v1`, documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2403_11282.erratum_section3_circle_z_coord`: Section 3 vs. Fig. 3 caption
  third coordinate of the multiplicative circle.
- `Papers.arxiv_2403_11282.erratum_thm4_5_binormal_sign`: Section 4.1, Theorem 4.5 sign of
  $\sigma \cdot_* \mathbf{n}$ in $B_n$.
- `Papers.arxiv_2403_11282.erratum_prop4_6_and_thm4_18_exponents`: Section 4.1, Proposition 4.6
  `\eqref{n1}` and Section 4.2, Theorem 4.18 `\label{teo1}` omitted $1/2$ exponents.
- `Papers.arxiv_2403_11282.erratum_prop4_9_torsion_arg`: Section 4.1, Proposition 4.9
  $\log_* f(s)$ vs. $\log_* \sigma(s)$ in $\tau_b$.
- `Papers.arxiv_2403_11282.erratum_example4_10_zero_curvature`: Section 4.1, Example 4.10
  non-unit-speed straight line with $\kappa \equiv 0_*$.
- `Papers.arxiv_2403_11282.erratum_thm4_15_binormal_component_nonconstant`: Section 4.2, proof of
  Theorem 4.15 `\label{n3}` (`\eqref{hel.6}` & `\eqref{hel.14}`), non-constancy of
  $c(s) = \langle \mathbf{b}(s), \mathbf{v}\rangle_*$.
- `Papers.arxiv_2403_11282.erratum_example4_16_non_unit_speed`: Section 4.2, Example 4.16
  non-unit-speed candidate slant helix.
- `Papers.arxiv_2403_11282.erratum_example4_22_non_unit_speed`: Section 4.2, Example 4.22
  non-unit-speed candidate clad helix.
-/

public section

open Filter Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11282

open RStar

section SourceErrataCounterexamples

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma hasDerivAt_piLp3' {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun u ↦ (toLp 2 ![f₀ u, f₁ u, f₂ u] : ℝ³))
      (toLp 2 ![d₀, d₁, d₂] : ℝ³) t := by
  have h := ((h₀.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : ℝ³)).add
    (h₁.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : ℝ³))).add
    (h₂.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ℝ³))
  convert h using 1
  · ext u i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- Erratum 1 (Section 3, line 270 vs. Fig. 4 caption, line 275): for the multiplicative circle
$\mathbf{x}(s) = e^{-2} \cdot_* (e^{1/2} \cos_* 2s,\ e^{1/2} \cdot_* \sin_* 2s,\ e^{\sqrt{3}})$,
multiplicative scalar multiplication yields third coordinate $e^{-2} \cdot_* e^{\sqrt{3}} =
e^{-2\sqrt{3}}$, which is strictly unequal to the caption's $z = e^{\sqrt{3}/2}$. -/
theorem erratum_section3_circle_z_coord (s : RStar) :
    (smulStar (ofReal (-2))
      ![mulStar (ofReal (1 / 2)) (cosStar (mulStar (ofReal 2) s)),
        mulStar (ofReal (1 / 2)) (sinStar (mulStar (ofReal 2) s)),
        ofReal (Real.sqrt 3)]) 2 = ofReal (-2 * Real.sqrt 3) ∧
    ofReal (-2 * Real.sqrt 3) ≠ ofReal (Real.sqrt 3 / 2) := by
  refine ⟨logStar_injective ?_, fun h ↦ ?_⟩
  · simp [smulStar_apply, logStar_ofReal]
  · have h1 := congrArg logStar h
    simp only [logStar_ofReal] at h1
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- Erratum 2 (Section 4.1, Theorem 4.5, line 442): the paper writes a minus sign
$-_* \mathbf{n} \cdot_* \sigma$ in $B_n$, whereas the true multiplicative binormal of the normal
indicatrix has $+_* \sigma \cdot_* \mathbf{n}$ (`normalIndicatrix_frenet_vectors`). Whenever
$\sigma(s) \neq 0_*$, the paper's expression disagrees with $B_n(s)$. -/
theorem erratum_thm4_5_binormal_sign {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 5)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) (hσ : mulSlantRatio x s ≠ zeroStar) :
    let μ := rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)
    let lam := rpowStar (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2))
      ((1 : ℝ) / 2)
    let Bt := smulStar (invStar lam)
      (vecAddStar (smulStar (mulTorsionCurvatureRatio x s) (mulTangent x s))
        (mulBinormal x s))
    smulStar (divStar oneStar μ) (vecSubStar Bt (smulStar (mulSlantRatio x s) (mulNormal x s))) ≠
      mulCurveBinormal (normalIndicatrix x) s := by
  intro μ lam Bt heq
  have hBn := (normalIndicatrix_frenet_vectors hopen hsmooth hunit hκ hs hσ).2.2
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by norm_num)
  have hTN := mulTangent_orth_mulNormal hopen hsm2 hunit hs
  have hNB := mulNormal_orth_mulBinormal hopen hsm2 hunit hs
  have hNN := mulNormal_isUnitStar hopen hsm2 hunit hs (hκ s hs)
  rw [isOrthogonalStar_iff] at hTN hNB
  rw [isUnitStar_iff_sum_sq] at hNN
  have hBt_eq : mulCurveBinormal (tangentIndicatrix x) s = Bt :=
    (tangentIndicatrix_frenet_vectors hopen (hsmooth.of_le (by norm_num)) hunit hκ hs).2.2
  have hinner_eq := congrArg (fun w ↦ logStar (innerStar w (mulNormal x s))) heq
  rw [hBn, hBt_eq] at hinner_eq
  change logStar (innerStar
      (smulStar (divStar oneStar μ) (vecSubStar Bt (smulStar (mulSlantRatio x s) (mulNormal x s))))
      (mulNormal x s)) =
    logStar (innerStar
      (smulStar (invStar μ) (vecAddStar Bt (smulStar (mulSlantRatio x s) (mulNormal x s))))
      (mulNormal x s)) at hinner_eq
  have hBt_inner : logStar (innerStar Bt (mulNormal x s)) = 0 := by
    dsimp only [Bt]
    rw [logStar_innerStar, Fin.sum_univ_three]
    simp only [smulStar_apply, vecAddStar_apply, logStar_mulStar, logStar_addStar]
    have hTN' : logStar (mulTangent x s 0) * logStar (mulNormal x s 0) +
        logStar (mulTangent x s 1) * logStar (mulNormal x s 1) +
        logStar (mulTangent x s 2) * logStar (mulNormal x s 2) = 0 := by
      simpa [logStar_innerStar, Fin.sum_univ_three] using hTN
    have hNB' : logStar (mulNormal x s 0) * logStar (mulBinormal x s 0) +
        logStar (mulNormal x s 1) * logStar (mulBinormal x s 1) +
        logStar (mulNormal x s 2) * logStar (mulBinormal x s 2) = 0 := by
      simpa [logStar_innerStar, Fin.sum_univ_three] using hNB
    linear_combination (logStar (invStar lam) * logStar (mulTorsionCurvatureRatio x s)) * hTN' +
      (logStar (invStar lam)) * hNB'
  have hNN' : logStar (mulNormal x s 0) ^ 2 + logStar (mulNormal x s 1) ^ 2 +
      logStar (mulNormal x s 2) ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hNN
  simp only [logStar_innerStar, Fin.sum_univ_three] at hinner_eq
  simp only [smulStar_apply, vecSubStar_apply, vecAddStar_apply, logStar_mulStar, logStar_subStar,
    logStar_addStar, logStar_divStar, logStar_invStar, logStar_oneStar] at hinner_eq
  have hBt' : logStar (Bt 0) * logStar (mulNormal x s 0) +
      logStar (Bt 1) * logStar (mulNormal x s 1) +
      logStar (Bt 2) * logStar (mulNormal x s 2) = 0 := by
    simpa [logStar_innerStar, Fin.sum_univ_three] using hBt_inner
  have hσ_ne : logStar (mulSlantRatio x s) ≠ 0 := fun h ↦ hσ (logStar_eq_zero_iff.mp h)
  have hμ_pos : 0 < logStar μ := by
    dsimp only [μ]
    rw [logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdiff : -(1 / logStar μ) * logStar (mulSlantRatio x s) =
      (logStar μ)⁻¹ * logStar (mulSlantRatio x s) := by
    linear_combination hinner_eq +
      ((1 / logStar μ) * logStar (mulSlantRatio x s)) * hNN' +
      ((logStar μ)⁻¹ * logStar (mulSlantRatio x s)) * hNN'
  rw [one_div] at hdiff
  have hzero : 2 * ((logStar μ)⁻¹ * logStar (mulSlantRatio x s)) = 0 := by linarith
  rcases mul_eq_zero.mp (mul_eq_zero.mp hzero |>.resolve_left (by norm_num)) with hinv | hσ0
  · exact (inv_ne_zero hμ_pos.ne') hinv
  · exact hσ_ne hσ0

/-- Erratum 3 (Section 4.1, Proposition 4.6 `\eqref{n1}`, line 449, and Section 4.2, Theorem 4.18
`\label{teo1}`, line 625): omitting the $1/2$ exponent in $\kappa_n = e^{1 + (\log_* \sigma)^2}$
(instead of $e^{(1 + (\log_* \sigma)^2)^{1/2}}$), writing $\tau_n = \Gamma \cdot_*
e^{1 + (\log_* f(s))^2}$ (wrong argument $f$ in place of $\sigma$ and omitted $1/2$ exponent),
and omitting the $1/2$ exponent in $\Gamma = \sigma^* /_* (\kappa \cdot_* (e +_* f^{2*}) \cdot_*
(e +_* \sigma^{2*})^{3/2*})$ (instead of $(e +_* f^{2*})^{1/2*}$) all produce strictly unequal
values (in particular when $(1 + (\log_* f)^2)^2 \neq 1 + (\log_* \sigma)^2$, e.g. for any
multiplicative slant helix with $\sigma \equiv 0_*$ and $f \neq 0_*$). -/
theorem erratum_prop4_6_and_thm4_18_exponents (σ : RStar) (hσ : σ ≠ zeroStar)
    {x : RStar → EStar3} {s : RStar}
    (hf : mulTorsionCurvatureRatio x s ≠ zeroStar)
    (hκ : mulCurvature x s ≠ zeroStar)
    (hdσ : mulStarDeriv (mulSlantRatio x) s ≠ zeroStar) :
    ofReal (1 + logStar σ ^ 2) ≠
        rpowStar (addStar oneStar (powStar σ 2)) ((1 : ℝ) / 2) ∧
      divStar (mulStarDeriv (mulSlantRatio x) s)
        (mulStar
          (mulStar (mulCurvature x s)
            (addStar oneStar (powStar (mulTorsionCurvatureRatio x s) 2)))
          (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((3 : ℝ) / 2))) ≠
        mulCladRatio x s ∧
      (∀ Γ : RStar, Γ ≠ zeroStar →
        (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ 2 ≠ 1 + logStar σ ^ 2 →
        mulStar Γ (ofReal (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2)) ≠
          mulStar Γ (rpowStar (addStar oneStar (powStar σ 2)) ((1 : ℝ) / 2))) ∧
      (∀ Γ : RStar, Γ ≠ zeroStar →
        mulStar Γ (ofReal (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2)) ≠
          mulStar Γ (rpowStar (addStar oneStar (powStar zeroStar 2)) ((1 : ℝ) / 2))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun Γ hΓ hne h ↦ ?_, fun Γ hΓ h ↦ ?_⟩
  · have h1 := congrArg logStar h
    rw [logStar_ofReal, logStar_rpowStar, logStar_addStar, logStar_oneStar, logStar_powStar,
      ← Real.sqrt_eq_rpow] at h1
    have hsq : (1 + logStar σ ^ 2) ^ 2 = 1 + logStar σ ^ 2 := by
      nth_rw 1 [h1]
      exact Real.sq_sqrt (by positivity)
    have hσ0 : logStar σ ^ 2 * (1 + logStar σ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hσ0 with h2 | hpos
    · exact hσ (logStar_eq_zero_iff.mp (sq_eq_zero_iff.mp h2))
    · linarith [sq_nonneg (logStar σ)]
  · have h1 := congrArg logStar h
    rw [logStar_divStar, logStar_mulStar, logStar_mulStar, logStar_rpowStar, logStar_addStar,
      logStar_oneStar, logStar_powStar, logStar_addStar, logStar_oneStar, logStar_powStar,
      logStar_mulCladRatio] at h1
    have hdσ0 : logStar (mulStarDeriv (mulSlantRatio x) s) ≠ 0 :=
      fun h0 ↦ hdσ (logStar_eq_zero_iff.mp h0)
    have hκ0 : logStar (mulCurvature x s) ≠ 0 :=
      fun h0 ↦ hκ (logStar_eq_zero_iff.mp h0)
    have hf0 : logStar (mulTorsionCurvatureRatio x s) ≠ 0 :=
      fun h0 ↦ hf (logStar_eq_zero_iff.mp h0)
    have h12 : (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ ((1 : ℝ) / 2) =
        Real.sqrt (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) :=
      (Real.sqrt_eq_rpow _).symm
    have h32_ne : (1 + logStar (mulSlantRatio x s) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hs_ne : Real.sqrt (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hf_pos : 1 + logStar (mulTorsionCurvatureRatio x s) ^ 2 ≠ 0 := by positivity
    rw [h12] at h1
    field_simp [hκ0, h32_ne, hs_ne, hf_pos] at h1
    have hsq : Real.sqrt (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ 2 =
        1 + logStar (mulTorsionCurvatureRatio x s) ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_eq : (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ 2 =
        1 + logStar (mulTorsionCurvatureRatio x s) ^ 2 := by
      nth_rw 1 [h1.symm]
      exact hsq
    have hzero : logStar (mulTorsionCurvatureRatio x s) ^ 2 *
        (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h2 | hpos
    · exact hf0 (sq_eq_zero_iff.mp h2)
    · linarith [sq_nonneg (logStar (mulTorsionCurvatureRatio x s))]
  · have h1 := congrArg logStar h
    rw [logStar_mulStar, logStar_mulStar, logStar_ofReal, logStar_rpowStar, logStar_addStar,
      logStar_oneStar, logStar_powStar, ← Real.sqrt_eq_rpow] at h1
    have hΓ0 : logStar Γ ≠ 0 := fun h0 ↦ hΓ (logStar_eq_zero_iff.mp h0)
    have hcancel := mul_left_cancel₀ hΓ0 h1
    apply hne
    rw [hcancel, Real.sq_sqrt (by positivity)]
  · have h1 := congrArg logStar h
    rw [logStar_mulStar, logStar_mulStar, logStar_ofReal, logStar_rpowStar, logStar_addStar,
      logStar_oneStar, logStar_powStar, logStar_zeroStar, ← Real.sqrt_eq_rpow] at h1
    have hΓ0 : logStar Γ ≠ 0 := fun h0 ↦ hΓ (logStar_eq_zero_iff.mp h0)
    have hcancel := mul_left_cancel₀ hΓ0 h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one] at hcancel
    have hf0 : logStar (mulTorsionCurvatureRatio x s) ≠ 0 :=
      fun h0 ↦ hf (logStar_eq_zero_iff.mp h0)
    have hpos : 0 < logStar (mulTorsionCurvatureRatio x s) ^ 2 := sq_pos_iff.mpr hf0
    linarith

/-- Erratum 3b (Section 3, line 282, and Section 4.2, Example 4.13, line 507): the literal
printed formula $\mathbf{x}(s) = ((e^3/_* e^5) \cdot_* \cos_* s,\ (e^3/_* e^5) \cdot_* \sin_* s,\
(e^4/_* e^5) \cdot_* e^s)$ has third coordinate $(e^4/_* e^5) \cdot_* e^s$, whose logarithmic
derivative at $s = 1_*$ ($t = 1$) has third component $\frac{4}{5} e^1$, so
$\|\mathbf{x}^*(1_*)\|_* = e^{\sqrt{9/25 + (16/25)e^2}} \neq 1_*$ and $\mathbf{t}_3(1_*) \neq
e^4/_* e^5$. Replacing $e^s$ by $s$ yields the true unit-speed multiplicative general helix
`mulGeneralHelixExample`. -/
theorem erratum_example4_13_non_unit_speed :
    let x : RStar → EStar3 := fun s ↦
      ![mulStar (divStar (ofReal 3) (ofReal 5)) (cosStar s),
        mulStar (divStar (ofReal 3) (ofReal 5)) (sinStar s),
        mulStar (divStar (ofReal 4) (ofReal 5)) (ofReal (Real.exp (logStar s)))]
    normStar (vecMulStarDeriv x oneStar) ≠ oneStar := by
  intro x h1
  have hlog : logCurve x = fun t ↦ (toLp 2
      ![(3 / 5 : ℝ) * Real.cos t, (3 / 5 : ℝ) * Real.sin t, (4 / 5 : ℝ) * Real.exp t] : ℝ³) := by
    ext t i; rw [logCurve_coord, logPullback_def]
    fin_cases i <;>
      simp [x, logStar_mulStar, logStar_divStar, logStar_ofReal, logStar_cosStar, logStar_sinStar]
  have hd : HasDerivAt (logCurve x)
      (toLp 2 ![-(3 / 5 : ℝ) * Real.sin 1, (3 / 5 : ℝ) * Real.cos 1,
        (4 / 5 : ℝ) * Real.exp 1] : ℝ³) 1 := by
    rw [hlog]
    exact hasDerivAt_piLp3'
      (by simpa [neg_mul] using ((Real.hasDerivAt_cos 1).const_mul (3 / 5 : ℝ)))
      (by simpa using ((Real.hasDerivAt_sin 1).const_mul (3 / 5 : ℝ)))
      (by simpa using ((Real.hasDerivAt_exp 1).const_mul (4 / 5 : ℝ)))
  have hlog1 := congrArg logStar h1
  rw [logStar_normStar_eq_norm,
    toEuclidean_vecMulStarDeriv (by rw [logStar_oneStar]; exact hd.differentiableAt),
    logStar_oneStar, hd.deriv] at hlog1
  have hsq : ‖(toLp 2 ![-(3 / 5 : ℝ) * Real.sin 1, (3 / 5 : ℝ) * Real.cos 1,
      (4 / 5 : ℝ) * Real.exp 1] : ℝ³)‖ ^ 2 = 1 := by
    rw [hlog1, one_pow]
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hsq
  have htrig := Real.sin_sq_add_cos_sq 1
  have h25 : (-(3 / 5 : ℝ) * Real.sin 1) ^ 2 + ((3 / 5 : ℝ) * Real.cos 1) ^ 2 = (9 / 25 : ℝ) := by
    linear_combination (9 / 25 : ℝ) * htrig
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
  nlinarith

/-- Erratum 4 (Section 4.1, Proposition 4.9, line 473): the paper writes $\log_* \sigma(s)$ in
the exponent of $\tau_b$ instead of $\log_* f(s)$. Whenever $\sigma(s) \neq 0_*$ and
$(\log_* \sigma(s))^2 \neq (\log_* f(s))^2$, the paper's formula disagrees with $\tau_b(s)$. -/
theorem erratum_prop4_9_torsion_arg {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 5)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ u ∈ I, mulCurvature x u ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) (hτ : 0 < logStar (mulTorsion x s))
    (hσ : mulSlantRatio x s ≠ zeroStar)
    (hne : logStar (mulSlantRatio x s) ^ 2 ≠ logStar (mulTorsionCurvatureRatio x s) ^ 2) :
    divStar
        (mulStar (negStar (mulSlantRatio x s))
          (rpowStar (addStar oneStar (powStar (mulSlantRatio x s) 2)) ((1 : ℝ) / 2)))
        (mulTorsionCurvatureRatio x s) ≠
      mulCurveTorsion (binormalIndicatrix x) s := by
  intro heq
  rw [(binormalIndicatrix_curvatures hopen hsmooth hunit hκ hs hτ).2] at heq
  have h1 := congrArg logStar heq
  simp only [logStar_divStar, logStar_mulStar, logStar_negStar, logStar_rpowStar, logStar_addStar,
    logStar_oneStar, logStar_powStar, ← Real.sqrt_eq_rpow] at h1
  have hf0 : logStar (mulTorsionCurvatureRatio x s) ≠ 0 := by
    rw [logStar_mulTorsionCurvatureRatio]
    exact div_ne_zero hτ.ne' (fun h0 ↦ hκ s hs (logStar_eq_zero_iff.mp h0))
  have hσ0 : logStar (mulSlantRatio x s) ≠ 0 := fun h0 ↦ hσ (logStar_eq_zero_iff.mp h0)
  field_simp [hf0] at h1
  have hsqrt_eq : Real.sqrt (1 + logStar (mulSlantRatio x s) ^ 2) =
      Real.sqrt (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) :=
    neg_injective h1
  have hsq_eq := congrArg (fun r ↦ r ^ 2) hsqrt_eq
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq_eq
  exact hne (by linarith)

/-- Erratum 5 (Section 4.1, Example 4.10, line 481): the curve
$\mathbf{x}(s) = (e^s, e^{e^2/2}, e^{e^3/6})$ has constant second and third coordinates, so
$\log \mathbf{x}(e^t) = (e^t, e^2/2, e^3/6)$ is a straight line; it is neither unit-speed
($\|\mathbf{x}^*(1_*)\|_* = e^{e} \neq 1_*$) nor non-vanishing in curvature ($\kappa(s) = 0_*$
for all $s \in \mathbb{R}_*$). -/
theorem erratum_example4_10_zero_curvature :
    let x : RStar → EStar3 := fun s ↦
      ![ofReal (Real.exp (logStar s)), ofReal (Real.exp 2 / 2), ofReal (Real.exp 3 / 6)]
    normStar (vecMulStarDeriv x oneStar) = ofReal (Real.exp 1) ∧
      ofReal (Real.exp 1) ≠ oneStar ∧
      ∀ s : RStar, mulCurveCurvature x s = zeroStar := by
  intro x
  have hlog : logCurve x = fun t ↦ (toLp 2 ![Real.exp t, Real.exp 2 / 2, Real.exp 3 / 6] : ℝ³) := by
    ext t i; rw [logCurve_coord, logPullback_def]; fin_cases i <;> simp [x]
  have hd1 : ∀ t : ℝ, HasDerivAt (logCurve x) (toLp 2 ![Real.exp t, 0, 0] : ℝ³) t := by
    intro t; rw [hlog]
    exact hasDerivAt_piLp3' (Real.hasDerivAt_exp t)
      (hasDerivAt_const t (Real.exp 2 / 2)) (hasDerivAt_const t (Real.exp 3 / 6))
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (logCurve x)) (toLp 2 ![Real.exp t, 0, 0] : ℝ³) t := by
    have hev : deriv (logCurve x) = fun u ↦ (toLp 2 ![Real.exp u, 0, 0] : ℝ³) :=
      funext fun u ↦ (hd1 u).deriv
    rw [hev]
    exact fun t ↦ hasDerivAt_piLp3' (Real.hasDerivAt_exp t)
      (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (0 : ℝ))
  refine ⟨logStar_injective ?_, fun h ↦ by
      have h1 := congrArg logStar h
      rw [logStar_ofReal, logStar_oneStar] at h1
      have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      linarith,
    fun s ↦ logStar_injective ?_⟩
  · rw [logStar_normStar_eq_norm,
      toEuclidean_vecMulStarDeriv (hd1 (logStar oneStar)).differentiableAt,
      (hd1 (logStar oneStar)).deriv]
    simp only [logStar_oneStar, logStar_ofReal]
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos 1).le, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp [sq]
  · rw [logStar_mulCurveCurvature, logStar_zeroStar, InnerProductGeometry.frenetCurvature_def,
      InnerProductGeometry.curveNormalAccel_def, (hd1 (logStar s)).deriv, (hd2 (logStar s)).deriv]
    have hspeed_sq : ‖(toLp 2 ![Real.exp (logStar s), 0, 0] : ℝ³)‖ ^ 2 =
        Real.exp (logStar s) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_three]
      simp [sq]
    have hinner : ⟪(toLp 2 ![Real.exp (logStar s), 0, 0] : ℝ³),
        (toLp 2 ![Real.exp (logStar s), 0, 0] : ℝ³)⟫ = Real.exp (logStar s) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hspeed_sq]
    rw [hspeed_sq, hinner, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (Real.exp_ne_zero _)),
      one_smul, sub_self, norm_zero, mul_zero]

/-- Erratum 6 (Section 4.2, proof of Theorem 4.15 `\label{n3}`, Equations `\eqref{hel.6}` &
`\eqref{hel.14}`, lines 546–575): the paper claims $c = \langle \mathbf{b}(s), \mathbf{v}\rangle_*$
is a constant $c \in \mathbb{R}_*$ for a slant helix axis $\mathbf{v}$, whereas on the unit-speed
slant helix `mulSlantHelixExample` with axis $\mathbf{v} = (0_*, 0_*, 1_*)$, the binormal
component varies with $s$: $\langle \mathbf{b}(0_*), \mathbf{v}\rangle_* = e^{\sqrt{3}/2}$ while
$\langle \mathbf{b}(e^{\pi/6}), \mathbf{v}\rangle_* = e^{3/4} \neq e^{\sqrt{3}/2}$. -/
theorem erratum_thm4_15_binormal_component_nonconstant :
    let x : RStar → EStar3 := fun s ↦
      ![ofReal ((3 / 4 : ℝ) * Real.sin (logStar s) + (1 / 12 : ℝ) * Real.sin (3 * logStar s)),
        ofReal (-(3 / 4 : ℝ) * Real.cos (logStar s) - (1 / 12 : ℝ) * Real.cos (3 * logStar s)),
        ofReal (-(Real.sqrt 3 / 2) * Real.cos (logStar s))]
    let v : EStar3 := ![zeroStar, zeroStar, oneStar]
    innerStar (mulBinormal x zeroStar) v = ofReal (Real.sqrt 3 / 2) ∧
      innerStar (mulBinormal x (ofReal (Real.pi / 6))) v = ofReal (3 / 4) ∧
      ofReal (Real.sqrt 3 / 2) ≠ ofReal (3 / 4) := by
  intro x v
  have hlog : logCurve x = fun t ↦ (toLp 2
      ![(3 / 4 : ℝ) * Real.sin t + (1 / 12 : ℝ) * Real.sin (3 * t),
        -(3 / 4 : ℝ) * Real.cos t - (1 / 12 : ℝ) * Real.cos (3 * t),
        -(Real.sqrt 3 / 2) * Real.cos t] : ℝ³) := by
    ext t i; rw [logCurve_coord, logPullback_def]; fin_cases i <;> simp [x]
  have hd1 : ∀ t : ℝ, HasDerivAt (logCurve x)
      (toLp 2 ![(3 / 4 : ℝ) * Real.cos t + (1 / 4 : ℝ) * Real.cos (3 * t),
        (3 / 4 : ℝ) * Real.sin t + (1 / 4 : ℝ) * Real.sin (3 * t),
        (Real.sqrt 3 / 2) * Real.sin t] : ℝ³) t := by
    intro t; rw [hlog]
    have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    exact hasDerivAt_piLp3'
      (by convert ((Real.hasDerivAt_sin t).const_mul (3 / 4 : ℝ)).add
            (((Real.hasDerivAt_sin (3 * t)).comp t h3).const_mul (1 / 12 : ℝ)) using 1
          · ext u; simp only [Function.comp_apply, Pi.add_apply]
          · ring)
      (by convert ((Real.hasDerivAt_cos t).const_mul (-(3 / 4 : ℝ))).sub
            (((Real.hasDerivAt_cos (3 * t)).comp t h3).const_mul (1 / 12 : ℝ)) using 1
          · ext u; simp only [Function.comp_apply, Pi.sub_apply]
          · ring)
      (by convert (Real.hasDerivAt_cos t).const_mul (-(Real.sqrt 3 / 2)) using 1; ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (logCurve x))
      (toLp 2 ![-(3 / 4 : ℝ) * Real.sin t - (3 / 4 : ℝ) * Real.sin (3 * t),
        (3 / 4 : ℝ) * Real.cos t + (3 / 4 : ℝ) * Real.cos (3 * t),
        (Real.sqrt 3 / 2) * Real.cos t] : ℝ³) t := by
    have hev : deriv (logCurve x) = fun u ↦ (toLp 2
        ![(3 / 4 : ℝ) * Real.cos u + (1 / 4 : ℝ) * Real.cos (3 * u),
          (3 / 4 : ℝ) * Real.sin u + (1 / 4 : ℝ) * Real.sin (3 * u),
          (Real.sqrt 3 / 2) * Real.sin u] : ℝ³) :=
      funext fun u ↦ (hd1 u).deriv
    rw [hev]
    intro t
    have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by
      simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
    exact hasDerivAt_piLp3'
      (by convert ((Real.hasDerivAt_cos t).const_mul (3 / 4 : ℝ)).add
            (((Real.hasDerivAt_cos (3 * t)).comp t h3).const_mul (1 / 4 : ℝ)) using 1
          · ext u; simp only [Function.comp_apply, Pi.add_apply]
          · ring)
      (by convert ((Real.hasDerivAt_sin t).const_mul (3 / 4 : ℝ)).add
            (((Real.hasDerivAt_sin (3 * t)).comp t h3).const_mul (1 / 4 : ℝ)) using 1
          · ext u; simp only [Function.comp_apply, Pi.add_apply]
          · ring)
      (by convert (Real.hasDerivAt_sin t).const_mul (Real.sqrt 3 / 2) using 1)
  have hb3 : ∀ s : RStar, 0 < Real.cos (logStar s) →
      logStar (innerStar (mulBinormal x s) v) =
        ((3 / 4 : ℝ) * Real.cos (logStar s) + (1 / 4 : ℝ) * Real.cos (3 * logStar s)) *
          (((3 / 4 : ℝ) * Real.cos (logStar s) + (3 / 4 : ℝ) * Real.cos (3 * logStar s)) /
            (Real.sqrt 3 * Real.cos (logStar s))) -
        ((3 / 4 : ℝ) * Real.sin (logStar s) + (1 / 4 : ℝ) * Real.sin (3 * logStar s)) *
          ((-(3 / 4 : ℝ) * Real.sin (logStar s) - (3 / 4 : ℝ) * Real.sin (3 * logStar s)) /
            (Real.sqrt 3 * Real.cos (logStar s))) := by
    intro s hcos
    have hT : mulTangent x s =
        ![ofReal ((3 / 4 : ℝ) * Real.cos (logStar s) + (1 / 4 : ℝ) * Real.cos (3 * logStar s)),
          ofReal ((3 / 4 : ℝ) * Real.sin (logStar s) + (1 / 4 : ℝ) * Real.sin (3 * logStar s)),
          ofReal ((Real.sqrt 3 / 2) * Real.sin (logStar s))] := by
      apply toEuclidean.injective
      rw [mulTangent_def, toEuclidean_vecMulStarDeriv (hd1 (logStar s)).differentiableAt,
        (hd1 (logStar s)).deriv]
      ext i; fin_cases i <;> simp [toEuclidean_apply, logStar_ofReal]
    have hd2_vec : vecMulStarDeriv2 x s =
        ![ofReal (-(3 / 4 : ℝ) * Real.sin (logStar s) - (3 / 4 : ℝ) * Real.sin (3 * logStar s)),
          ofReal ((3 / 4 : ℝ) * Real.cos (logStar s) + (3 / 4 : ℝ) * Real.cos (3 * logStar s)),
          ofReal ((Real.sqrt 3 / 2) * Real.cos (logStar s))] := by
      have hev : logCurve (vecMulStarDeriv x) = deriv (logCurve x) := by
        ext t i
        rw [logCurve_coord, logPullback_def, ← toEuclidean_apply,
          toEuclidean_vecMulStarDeriv
            (by rw [logStar_ofReal]; exact (hd1 t).differentiableAt),
          logStar_ofReal]
      apply toEuclidean.injective
      rw [vecMulStarDeriv2_def,
        toEuclidean_vecMulStarDeriv (by rw [hev]; exact (hd2 (logStar s)).differentiableAt),
        hev, (hd2 (logStar s)).deriv]
      ext i; fin_cases i <;> simp [toEuclidean_apply, logStar_ofReal]
    have hκ_val : mulCurvature x s = ofReal (Real.sqrt 3 * Real.cos (logStar s)) := by
      apply logStar_injective
      rw [mulCurvature_def, hd2_vec, logStar_normStar, Fin.sum_univ_three, logStar_ofReal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, logStar_ofReal]
      have hc3 := Real.cos_three_mul (logStar s)
      have hs3 := Real.sin_three_mul (logStar s)
      have htrig := Real.sin_sq_add_cos_sq (logStar s)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      set t := logStar s
      have hsum : (-(3 / 4 : ℝ) * Real.sin t - (3 / 4 : ℝ) * Real.sin (3 * t)) ^ 2 +
          ((3 / 4 : ℝ) * Real.cos t + (3 / 4 : ℝ) * Real.cos (3 * t)) ^ 2 +
          (Real.sqrt 3 / 2 * Real.cos t) ^ 2 = (Real.sqrt 3 * Real.cos t) ^ 2 := by
        have ha : -(3 / 4 : ℝ) * Real.sin t - (3 / 4 : ℝ) * Real.sin (3 * t) =
            -3 * Real.sin t * Real.cos t ^ 2 := by
          linear_combination -(3 / 4 : ℝ) * hs3 + 3 * Real.sin t * htrig
        have hb : (3 / 4 : ℝ) * Real.cos t + (3 / 4 : ℝ) * Real.cos (3 * t) =
            3 * Real.cos t ^ 3 - (3 / 2 : ℝ) * Real.cos t := by
          linear_combination (3 / 4 : ℝ) * hc3
        rw [ha, hb]
        linear_combination (9 * Real.cos t ^ 4) * htrig +
          ((1 / 4 : ℝ) * Real.cos t ^ 2 - Real.cos t ^ 2) * hsq3
      rw [hsum, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos.le)]
    rw [logStar_innerStar, Fin.sum_univ_three, mulBinormal_def, hT, mulNormal_def, hd2_vec, hκ_val]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      logStar_zeroStar, logStar_oneStar, mul_zero, zero_add, mul_one]
    rw [crossStar_coord_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      smulStar_apply, logStar_mulStar, logStar_invStar, logStar_ofReal]
    ring
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨logStar_injective ?_, logStar_injective ?_, fun h ↦ ?_⟩
  · rw [hb3 zeroStar (by rw [logStar_zeroStar, Real.cos_zero]; norm_num), logStar_zeroStar,
      logStar_ofReal]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hsq3]; linarith
  · have hpos6 : 0 < Real.cos (Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hb3 (ofReal (Real.pi / 6)) (by rwa [logStar_ofReal]), logStar_ofReal, logStar_ofReal]
    have h36 : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
    rw [h36, Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hsq3]; linarith
  · have h1 := congrArg logStar h
    simp only [logStar_ofReal] at h1
    have hsq := congrArg (fun r ↦ r ^ 2) h1
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Erratum 7 (Section 4.2, Example 4.16, lines 605–607): the candidate slant helix curve is not
unit-speed ($\|\mathbf{x}^*(0_*)\|_* \neq 1_*$). -/
theorem erratum_example4_16_non_unit_speed :
    let x : RStar → EStar3 := fun s ↦
      ![ofReal ((9 / 400 : ℝ) * Real.sin (logStar s + Real.log 25) +
          (25 / 144 : ℝ) * Real.sin (logStar s + Real.log 9)),
        ofReal (-(9 / 400 : ℝ) * Real.cos (logStar s + Real.log 25) +
          (25 / 144 : ℝ) * Real.cos (logStar s + Real.log 9)),
        ofReal ((15 / 136 : ℝ) * Real.sin (logStar s + Real.log 17))]
    normStar (vecMulStarDeriv x zeroStar) ≠ oneStar := by
  intro x h1
  have hlog : logCurve x = fun t ↦ (toLp 2
      ![(9 / 400 : ℝ) * Real.sin (t + Real.log 25) +
          (25 / 144 : ℝ) * Real.sin (t + Real.log 9),
        -(9 / 400 : ℝ) * Real.cos (t + Real.log 25) +
          (25 / 144 : ℝ) * Real.cos (t + Real.log 9),
        (15 / 136 : ℝ) * Real.sin (t + Real.log 17)] : ℝ³) := by
    ext t i; rw [logCurve_coord, logPullback_def]; fin_cases i <;> simp [x]
  have hd : HasDerivAt (logCurve x) (toLp 2
      ![(9 / 400 : ℝ) * Real.cos (Real.log 25) + (25 / 144 : ℝ) * Real.cos (Real.log 9),
        (9 / 400 : ℝ) * Real.sin (Real.log 25) - (25 / 144 : ℝ) * Real.sin (Real.log 9),
        (15 / 136 : ℝ) * Real.cos (Real.log 17)] : ℝ³) 0 := by
    rw [hlog]
    have hsh : ∀ c : ℝ, HasDerivAt (fun u : ℝ ↦ u + c) 1 0 := fun c ↦ by
      simpa using (hasDerivAt_id (0 : ℝ)).add_const c
    exact hasDerivAt_piLp3'
      (by convert (((Real.hasDerivAt_sin (0 + Real.log 25)).comp (0 : ℝ) (hsh _)).const_mul
            (9 / 400 : ℝ)).add
            (((Real.hasDerivAt_sin (0 + Real.log 9)).comp (0 : ℝ) (hsh _)).const_mul
            (25 / 144 : ℝ)) using 1
          · ext u; simp only [Function.comp_apply, Pi.add_apply]
          · simp)
      (by convert (((Real.hasDerivAt_cos (0 + Real.log 25)).comp (0 : ℝ) (hsh _)).const_mul
            (-(9 / 400 : ℝ))).add
            (((Real.hasDerivAt_cos (0 + Real.log 9)).comp (0 : ℝ) (hsh _)).const_mul
            (25 / 144 : ℝ)) using 1
          · ext u; simp only [Function.comp_apply, Pi.add_apply]
          · simp; ring)
      (by convert ((Real.hasDerivAt_sin (0 + Real.log 17)).comp (0 : ℝ) (hsh _)).const_mul
            (15 / 136 : ℝ) using 1 <;> simp)
  have hlog1 := congrArg logStar h1
  rw [logStar_normStar_eq_norm,
    toEuclidean_vecMulStarDeriv (by rw [logStar_zeroStar]; exact hd.differentiableAt),
    logStar_zeroStar, hd.deriv, logStar_oneStar] at hlog1
  have hsq : ‖(toLp 2
      ![(9 / 400 : ℝ) * Real.cos (Real.log 25) + (25 / 144 : ℝ) * Real.cos (Real.log 9),
        (9 / 400 : ℝ) * Real.sin (Real.log 25) - (25 / 144 : ℝ) * Real.sin (Real.log 9),
        (15 / 136 : ℝ) * Real.cos (Real.log 17)] : ℝ³)‖ ^ 2 = 1 := by
    rw [hlog1, one_pow]
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hsq
  have hc25 := Real.cos_sq_le_one (Real.log 25)
  have hs25 := Real.sin_sq_le_one (Real.log 25)
  have hc9 := Real.cos_sq_le_one (Real.log 9)
  have hs9 := Real.sin_sq_le_one (Real.log 9)
  have hc17 := Real.cos_sq_le_one (Real.log 17)
  nlinarith [sq_nonneg (Real.cos (Real.log 25) - Real.cos (Real.log 9)),
    sq_nonneg (Real.sin (Real.log 25) + Real.sin (Real.log 9))]

/-- Erratum 8 (Section 4.2, Example 4.22, lines 680–682): the candidate clad helix curve is not
unit-speed ($\|\mathbf{x}^*(0_*)\|_* = e^2 \neq 1_*$). -/
theorem erratum_example4_22_non_unit_speed :
    let x : RStar → EStar3 := fun s ↦
      ![ofReal (18 * Real.cos (3 * logStar s) * Real.cos (6 * Real.cos (3 * logStar s))),
        ofReal (-18 * Real.cos (3 * logStar s) * Real.sin (6 * Real.cos (3 * logStar s))),
        ofReal (Real.sin (2 * logStar s))]
    normStar (vecMulStarDeriv x zeroStar) = ofReal 2 ∧ ofReal 2 ≠ oneStar := by
  intro x
  have hlog : logCurve x = fun t ↦ (toLp 2
      ![18 * Real.cos (3 * t) * Real.cos (6 * Real.cos (3 * t)),
        -18 * Real.cos (3 * t) * Real.sin (6 * Real.cos (3 * t)),
        Real.sin (2 * t)] : ℝ³) := by
    ext t i; rw [logCurve_coord, logPullback_def]; fin_cases i <;> simp [x]
  have hd : HasDerivAt (logCurve x) (toLp 2 ![0, 0, 2] : ℝ³) 0 := by
    rw [hlog]
    have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 : ℝ)
    have hc3 : HasDerivAt (fun u : ℝ ↦ Real.cos (3 * u)) 0 0 := by
      convert (Real.hasDerivAt_cos (3 * (0 : ℝ))).comp (0 : ℝ) h3 using 1
      · ext u; simp
      · norm_num
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    exact hasDerivAt_piLp3'
      (by convert ((hc3.const_mul (18 : ℝ)).mul
            ((Real.hasDerivAt_cos (6 * Real.cos (3 * (0 : ℝ)))).comp (0 : ℝ) (hc3.const_mul 6)))
            using 1
          · ext u; simp only [Function.comp_apply, Pi.mul_apply]
          · simp)
      (by convert ((hc3.const_mul (-18 : ℝ)).mul
            ((Real.hasDerivAt_sin (6 * Real.cos (3 * (0 : ℝ)))).comp (0 : ℝ) (hc3.const_mul 6)))
            using 1
          · ext u; simp only [Function.comp_apply, Pi.mul_apply]
          · simp)
      (by convert (Real.hasDerivAt_sin (2 * (0 : ℝ))).comp (0 : ℝ) h2 using 1
          · ext u; simp
          · norm_num)
  refine ⟨logStar_injective ?_, fun h ↦ by
      have h1 := congrArg logStar h
      rw [logStar_ofReal, logStar_oneStar] at h1
      norm_num at h1⟩
  rw [logStar_normStar_eq_norm,
    toEuclidean_vecMulStarDeriv (by rw [logStar_zeroStar]; exact hd.differentiableAt),
    logStar_zeroStar, hd.deriv, logStar_ofReal]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2403_11282
