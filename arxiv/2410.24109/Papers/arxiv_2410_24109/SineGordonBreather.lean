module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v2), https://arxiv.org/abs/2410.24109v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.SingleQBall
public import Papers.arxiv_2410_24109.TwoQBallOscillon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Sine-Gordon Model, Exact Breather PDE, and Oscillon Comparison

Formalization of the sine-Gordon specialization (`V(φ) = 1 - cos φ`, `a₃ = 0`, `a₄ = 1/6`,
`α = -1/48`, `β = 1/2`), exact global smoothness and PDE verification for the sine-Gordon
breather, and comparison with the dressed single-$Q$-ball oscillon from Section III of F.
Blaschke, T. Romańczukiewicz, K. Sławińska, and A. Wereszczyński, *Oscillons from $Q$-balls
through renormalization* (`arXiv:2410.24109v2`), under standard Lean axioms.

## Main declarations

* `sineGordonPotential`, `sineGordonPotential_def`, `contDiff_sineGordonPotential`,
  `hasDerivAt_sineGordonPotential`, `deriv_sineGordonPotential`,
  `iteratedDeriv_sineGordonPotential_zero`: sine-Gordon potential and Taylor coefficients at `0`.
* `singleOscillon_sineGordon_isBigO`, `twoOscillon_sineGordon_isBigO`: $\mathcal{O}(\varepsilon^4)$
  sine-Gordon PDE residual bounds for the dressed single- and two-$Q$-ball oscillons.
* `sineGordonBreather`, `sineGordonBreather_zero`, `contDiff_sineGordonBreather`,
  `sineGordonBreather_pde`: exact breather `4 * arctan (lam * cos(ω t) / (ω * cosh(lam x)))`
  and verification of $\partial_t^2\phi - \partial_x^2\phi + \sin\phi = 0$ for $|\lambda| < 1$.
* `dressedOscillon_singleQBall_sineGordon_eq`,
  `dressedOscillon_singleQBall_sub_sineGordonBreather_isBigO`: trigonometric expansion matching the
  third harmonic coefficient `-1/3` and leading-order $\mathcal{O}(\varepsilon^3)$ breather
  agreement (further $\mathcal{O}(\varepsilon^3)$ matching requires higher-order RGPE terms).

## Source correspondence

* `RG_oscillon_short_v8.tex` Section III (`\label{sec:III}`,
  lines 347–348): sine-Gordon model and order-by-order breather comparison.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### Helper Lemmas -/

section Helpers

private lemma hasDerivAt_fst_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {θ : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f θ) :
    HasDerivAt (fun t ↦ f (t, θ.2)) (partialFst f θ) θ.1 := by
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [h.partialFst_eq]
  exact h.hasDerivAt_fst

private lemma hasDerivAt_snd_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {θ : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f θ) :
    HasDerivAt (fun y ↦ f (θ.1, y)) (partialSnd f θ) θ.2 := by
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [h.partialSnd_eq]
  exact h.hasDerivAt_snd

end Helpers

/-! ### 1. Sine-Gordon Model and Breather Comparison -/

section SineGordonBreather

/-- Sine-Gordon scalar potential `V(φ) = 1 - cos φ`, corresponding to `a₃ = 0`, `a₄ = 1 / 6`. -/
def sineGordonPotential (φ : ℝ) : ℝ :=
  1 - Real.cos φ

/-- Definitional unfolding of `sineGordonPotential`. -/
theorem sineGordonPotential_def (φ : ℝ) : sineGordonPotential φ = 1 - Real.cos φ := by rfl

/-- Global `ContDiff ℝ n` smoothness of `sineGordonPotential`. -/
theorem contDiff_sineGordonPotential {n : WithTop ℕ∞} : ContDiff ℝ n sineGordonPotential := by
  rw [show sineGordonPotential = fun φ ↦ 1 - Real.cos φ from funext sineGordonPotential_def]
  exact contDiff_const.sub Real.contDiff_cos

/-- Exact derivative of `sineGordonPotential`. -/
theorem hasDerivAt_sineGordonPotential (φ : ℝ) :
    HasDerivAt sineGordonPotential (Real.sin φ) φ := by
  rw [show sineGordonPotential = fun x ↦ 1 - Real.cos x from funext sineGordonPotential_def]
  simpa using (hasDerivAt_const φ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos φ)

/-- Pointwise derivative `deriv sineGordonPotential φ = sin φ`. -/
@[simp]
theorem deriv_sineGordonPotential (φ : ℝ) : deriv sineGordonPotential φ = Real.sin φ :=
  (hasDerivAt_sineGordonPotential φ).deriv

/-- Exact derivatives at `0` and RG parameters `(a₃, a₄) = (0, 1 / 6)`, `(α, β) = (-1 / 48, 1 / 2)`
for `sineGordonPotential`. -/
theorem iteratedDeriv_sineGordonPotential_zero :
    deriv sineGordonPotential 0 = 0 ∧
      iteratedDeriv 2 sineGordonPotential 0 = 1 ∧
      iteratedDeriv 3 sineGordonPotential 0 = -2 * 0 ∧
      iteratedDeriv 4 sineGordonPotential 0 = -6 * (1 / 6 : ℝ) ∧
      alphaCoeff 0 (1 / 6) = -1 / 48 ∧ betaCoeff 0 (1 / 6) = 1 / 2 := by
  have hd1 : deriv sineGordonPotential = Real.sin := funext deriv_sineGordonPotential
  have hd2 : iteratedDeriv 2 sineGordonPotential = Real.cos := by
    ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, Real.deriv_sin]
  have hd3 : iteratedDeriv 3 sineGordonPotential = fun x ↦ -Real.sin x := by
    ext x
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, Real.deriv_cos]
  have hd4 : iteratedDeriv 4 sineGordonPotential = fun x ↦ -Real.cos x := by
    ext x
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3,
      show (fun x ↦ -Real.sin x) = -Real.sin from rfl, deriv.neg, Real.deriv_sin]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd2]; simp
  · rw [hd3]; simp
  · rw [hd4]; norm_num
  · norm_num [alphaCoeff_def]
  · norm_num [betaCoeff_def]

/-- Asymptotic `O(ε ^ 4)` sine-Gordon PDE residual bound for the dressed single-$Q$-ball
oscillon (`a₃ = 0, a₄ = 1 / 6`). -/
theorem singleOscillon_sineGordon_isBigO (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon 0 (1 / 6) (singleQBall ε)) p +
      Real.sin (dressedOscillon 0 (1 / 6) (singleQBall ε) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  obtain ⟨h1, h2, h3, h4, _, hβeq⟩ := iteratedDeriv_sineGordonPotential_zero
  have hβ : 0 < betaCoeff 0 (1 / 6) := by rw [hβeq]; norm_num
  simpa only [deriv_sineGordonPotential] using
    dressedOscillon_singleQBall_general_potential_residual_isBigO 0 (1 / 6) hβ p
      (contDiff_sineGordonPotential.contDiffAt) h1 h2 h3 h4

/-- Asymptotic `O(ε ^ 4)` sine-Gordon PDE residual bound for the dressed two-$Q$-ball modulated
oscillon (`a₃ = 0, a₄ = 1 / 6`) for distinct `c₁ ≠ c₂`. -/
theorem twoOscillon_sineGordon_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon 0 (1 / 6) (twoQBall (ε * c₁) (ε * c₂))) p +
      Real.sin (dressedOscillon 0 (1 / 6) (twoQBall (ε * c₁) (ε * c₂)) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  obtain ⟨h1, h2, h3, h4, _, hβeq⟩ := iteratedDeriv_sineGordonPotential_zero
  have hβ : 0 < betaCoeff 0 (1 / 6) := by rw [hβeq]; norm_num
  simpa only [deriv_sineGordonPotential] using
    dressedOscillon_twoQBall_general_potential_residual_isBigO 0 (1 / 6) hβ hc p
      (contDiff_sineGordonPotential.contDiffAt) h1 h2 h3 h4

/-- Exact sine-Gordon breather solution:
`sineGordonBreather lam (t, x) = 4 * arctan (lam * cos (ω * t) / (ω * cosh (lam * x)))`
where `ω = qBallFreq lam = √(1 - lam ^ 2)`. -/
def sineGordonBreather (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  4 * Real.arctan (lam * Real.cos (qBallFreq lam * p.1) / (qBallFreq lam * Real.cosh (lam * p.2)))

/-- Definitional unfolding of `sineGordonBreather`. -/
theorem sineGordonBreather_def (lam : ℝ) :
    sineGordonBreather lam = fun p : ℝ × ℝ ↦
      4 * Real.arctan (lam * Real.cos (qBallFreq lam * p.1) /
        (qBallFreq lam * Real.cosh (lam * p.2))) := by rfl

/-- Pointwise evaluation formula for `sineGordonBreather`. -/
@[simp]
theorem sineGordonBreather_apply (lam : ℝ) (p : ℝ × ℝ) :
    sineGordonBreather lam p =
      4 * Real.arctan (lam * Real.cos (qBallFreq lam * p.1) /
        (qBallFreq lam * Real.cosh (lam * p.2))) := by rfl

/-- Vanishing of `sineGordonBreather` at `lam = 0`. -/
theorem sineGordonBreather_zero (p : ℝ × ℝ) : sineGordonBreather 0 p = 0 := by
  simp [sineGordonBreather_apply]

/-- Global `ContDiff ℝ n` regularity of `sineGordonBreather lam` for `|lam| < 1`. -/
theorem contDiff_sineGordonBreather {lam : ℝ} (h : |lam| < 1) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sineGordonBreather lam) := by
  rw [sineGordonBreather_def]
  have hw_pos : 0 < qBallFreq lam := qBallFreq_pos h
  have hnum : ContDiff ℝ n (fun p : ℝ × ℝ ↦ lam * Real.cos (qBallFreq lam * p.1)) :=
    contDiff_const.mul (contDiff_const.mul contDiff_fst).cos
  have hden : ContDiff ℝ n (fun p : ℝ × ℝ ↦ qBallFreq lam * Real.cosh (lam * p.2)) :=
    contDiff_const.mul (contDiff_const.mul contDiff_snd).cosh
  have hR : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      lam * Real.cos (qBallFreq lam * p.1) / (qBallFreq lam * Real.cosh (lam * p.2))) :=
    hnum.div hden fun p ↦ (mul_pos hw_pos (Real.cosh_pos _)).ne'
  exact contDiff_const.mul (Real.contDiff_arctan.comp hR)

private noncomputable def breatherArg (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  lam * Real.cos (qBallFreq lam * p.1) / (qBallFreq lam * Real.cosh (lam * p.2))

private lemma hasDerivAt_breatherArg_fst {lam : ℝ} (h : |lam| < 1) (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ breatherArg lam (t, p.2))
      (-(lam * Real.sin (qBallFreq lam * p.1) / Real.cosh (lam * p.2))) p.1 := by
  have hw := (qBallFreq_pos h).ne'
  have hc := (Real.cosh_pos (lam * p.2)).ne'
  have hcos : HasDerivAt (fun t : ℝ ↦ lam * Real.cos (qBallFreq lam * t))
      (lam * (-Real.sin (qBallFreq lam * p.1) * qBallFreq lam)) p.1 := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_cos (qBallFreq lam * p.1)).comp p.1
      ((hasDerivAt_id p.1).const_mul (qBallFreq lam))).const_mul lam
  refine (hcos.div_const (qBallFreq lam * Real.cosh (lam * p.2))).congr_deriv ?_
  field_simp [hw, hc]

private lemma hasDerivAt_breatherArg_snd (lam : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ breatherArg lam (p.1, y))
      (-(lam * Real.tanh (lam * p.2)) * breatherArg lam p) p.2 := by
  have hinv : HasDerivAt (fun y : ℝ ↦ (Real.cosh (lam * y))⁻¹)
      (-Real.tanh (lam * p.2) * (Real.cosh (lam * p.2))⁻¹ * (lam * 1)) p.2 :=
    (Real.hasDerivAt_inv_cosh (lam * p.2)).comp p.2 ((hasDerivAt_id p.2).const_mul lam)
  have hfun : (fun y : ℝ ↦ breatherArg lam (p.1, y)) =
      fun y : ℝ ↦ (lam * Real.cos (qBallFreq lam * p.1) / qBallFreq lam) *
        (Real.cosh (lam * y))⁻¹ := funext fun y ↦ by simp only [breatherArg]; ring
  rw [hfun]
  refine (hinv.const_mul (lam * Real.cos (qBallFreq lam * p.1) / qBallFreq lam)).congr_deriv ?_
  simp only [breatherArg]; ring

private lemma waveOp_breatherArg {lam : ℝ} (h : |lam| < 1) (p : ℝ × ℝ) :
    waveOp (breatherArg lam) p =
      (-1 + 2 * lam ^ 2 / Real.cosh (lam * p.2) ^ 2) * breatherArg lam p := by
  have hc_pos := Real.cosh_pos (lam * p.2)
  have hft : partialFst (breatherArg lam) =
      fun q ↦ -(lam * Real.sin (qBallFreq lam * q.1) / Real.cosh (lam * q.2)) :=
    funext fun q ↦ (hasDerivAt_breatherArg_fst h q).deriv
  have hftt : partialFst (partialFst (breatherArg lam)) p =
      -(qBallFreq lam ^ 2) * breatherArg lam p := by
    have hsin : HasDerivAt (fun t : ℝ ↦ -(lam * Real.sin (qBallFreq lam * t)))
        (-(lam * (Real.cos (qBallFreq lam * p.1) * qBallFreq lam))) p.1 := by
      simpa [Function.comp_def] using (((Real.hasDerivAt_sin (qBallFreq lam * p.1)).comp p.1
        ((hasDerivAt_id p.1).const_mul (qBallFreq lam))).const_mul lam).fun_neg
    have hd := (hsin.div_const (Real.cosh (lam * p.2))).deriv
    rw [hft, partialFst_def]
    have hdiv : (fun t : ℝ ↦ -(lam * Real.sin (qBallFreq lam * t) / Real.cosh (lam * p.2))) =
        fun t : ℝ ↦ -(lam * Real.sin (qBallFreq lam * t)) / Real.cosh (lam * p.2) :=
      funext fun t ↦ by ring
    rw [hdiv, hd, breatherArg]
    have hw := (qBallFreq_pos h).ne'
    field_simp [hw, hc_pos.ne']
  have hfs : partialSnd (breatherArg lam) =
      fun q ↦ -(lam * Real.tanh (lam * q.2)) * breatherArg lam q :=
    funext fun q ↦ (hasDerivAt_breatherArg_snd lam q).deriv
  have hfss : partialSnd (partialSnd (breatherArg lam)) p =
      (lam ^ 2 - 2 * lam ^ 2 / Real.cosh (lam * p.2) ^ 2) * breatherArg lam p := by
    have h1 : HasDerivAt (fun y : ℝ ↦ lam * Real.tanh (lam * y))
        (lam ^ 2 / Real.cosh (lam * p.2) ^ 2) p.2 := by
      simpa [Function.comp_def] using (((Real.hasDerivAt_tanh (lam * p.2)).comp p.2
        ((hasDerivAt_id p.2).const_mul lam)).const_mul lam).congr_deriv (by ring)
    have hstep := h1.fun_neg.fun_mul (hasDerivAt_breatherArg_snd lam p)
    rw [hfs, partialSnd_def]
    dsimp only
    rw [hstep.deriv]
    have hsq_tanh : Real.tanh (lam * p.2) ^ 2 = 1 - 1 / Real.cosh (lam * p.2) ^ 2 := by
      linarith [Real.one_sub_tanh_sq (lam * p.2)]
    calc -(lam ^ 2 / Real.cosh (lam * p.2) ^ 2) * breatherArg lam p +
          -(lam * Real.tanh (lam * p.2)) * (-(lam * Real.tanh (lam * p.2)) * breatherArg lam p)
        = (-(lam ^ 2 / Real.cosh (lam * p.2) ^ 2) + (lam * Real.tanh (lam * p.2)) ^ 2) *
            breatherArg lam p := by ring
      _ = (lam ^ 2 - 2 * lam ^ 2 / Real.cosh (lam * p.2) ^ 2) * breatherArg lam p := by
          rw [mul_pow, hsq_tanh]; ring
  have hw2 := qBallFreq_sq_abs h.le
  rw [waveOp_def, hftt, hfss, hw2]
  ring

private lemma sin_four_mul_arctan (r : ℝ) :
    Real.sin (4 * Real.arctan r) = 4 * r * (1 - r ^ 2) / (1 + r ^ 2) ^ 2 := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hden.le
  have hsin2 : Real.sin (2 * Real.arctan r) = 2 * r / (1 + r ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc 2 * (r / Real.sqrt (1 + r ^ 2)) * (1 / Real.sqrt (1 + r ^ 2))
        = 2 * r / (Real.sqrt (1 + r ^ 2) ^ 2) := by ring
      _ = 2 * r / (1 + r ^ 2) := by rw [hsq]
  have hcos2 : Real.cos (2 * Real.arctan r) = (1 - r ^ 2) / (1 + r ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hsq]
    field_simp [hden.ne']; ring
  rw [show 4 * Real.arctan r = 2 * (2 * Real.arctan r) by ring, Real.sin_two_mul, hsin2, hcos2]
  field_simp [hden.ne']
  ring

/-- **Exact sine-Gordon breather PDE theorem**: for every `|lam| < 1`, `sineGordonBreather lam`
is a global smooth exact solution to `∂_t^2 φ - ∂_x^2 φ + sin φ = 0` on `ℝ × ℝ`. -/
theorem sineGordonBreather_pde {lam : ℝ} (h : |lam| < 1) (p : ℝ × ℝ) :
    waveOp (sineGordonBreather lam) p + Real.sin (sineGordonBreather lam p) = 0 := by
  let R := breatherArg lam
  have hR_cd : ContDiff ℝ 2 R := by
    have hnum : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ lam * Real.cos (qBallFreq lam * q.1)) :=
      contDiff_const.mul (contDiff_const.mul contDiff_fst).cos
    have hden : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ qBallFreq lam * Real.cosh (lam * q.2)) :=
      contDiff_const.mul (contDiff_const.mul contDiff_snd).cosh
    exact hnum.div hden fun q ↦ (mul_pos (qBallFreq_pos h) (Real.cosh_pos _)).ne'
  have hR_cd1 : ContDiffOn ℝ 1 R univ := (hR_cd.of_le (by norm_num)).contDiffOn
  have hR_cd_u : ContDiffOn ℝ 2 R univ := hR_cd.contDiffOn
  have hB : sineGordonBreather lam = fun q ↦ 4 * Real.arctan (R q) := funext fun q ↦ by rfl
  have hden_ne : ∀ q : ℝ × ℝ, 1 + R q ^ 2 ≠ 0 := fun q ↦ by positivity
  have hR_t : ∀ q, HasDerivAt (fun t ↦ R (t, q.2)) (partialFst R q) q.1 := fun q ↦
    hasDerivAt_fst_of_contDiffAt (hR_cd1.contDiffAt univ_mem)
  have hR_x : ∀ q, HasDerivAt (fun y ↦ R (q.1, y)) (partialSnd R q) q.2 := fun q ↦
    hasDerivAt_snd_of_contDiffAt (hR_cd1.contDiffAt univ_mem)
  have hBt : partialFst (sineGordonBreather lam) =
      fun q ↦ 4 * (partialFst R q * (1 + R q ^ 2)⁻¹) := by
    ext q
    rw [hB, partialFst_def]
    have h1 := ((Real.hasDerivAt_arctan (R q)).comp q.1 (hR_t q)).const_mul 4
    simpa [one_div, mul_comm, mul_assoc] using h1.deriv
  have hBx : partialSnd (sineGordonBreather lam) =
      fun q ↦ 4 * (partialSnd R q * (1 + R q ^ 2)⁻¹) := by
    ext q
    rw [hB, partialSnd_def]
    have h1 := ((Real.hasDerivAt_arctan (R q)).comp q.2 (hR_x q)).const_mul 4
    simpa [one_div, mul_comm, mul_assoc] using h1.deriv
  have hinv_t : HasDerivAt (fun t ↦ (1 + R (t, p.2) ^ 2)⁻¹)
      (-(2 * R p * partialFst R p) / (1 + R p ^ 2) ^ 2) p.1 := by
    have hsq : HasDerivAt (fun t ↦ 1 + R (t, p.2) ^ 2) (2 * R p * partialFst R p) p.1 := by
      have h2 : HasDerivAt (fun t ↦ R (t, p.2) ^ 2) (2 * R p * partialFst R p) p.1 := by
        simpa [sq] using ((hR_t p).fun_mul (hR_t p)).congr_deriv
          (show partialFst R p * R (p.1, p.2) + R (p.1, p.2) * partialFst R p =
            2 * R p * partialFst R p from by
            change partialFst R p * R p + R p * partialFst R p = _; ring)
      simpa using (hasDerivAt_const p.1 (1 : ℝ)).fun_add h2
    exact hsq.inv (hden_ne p)
  have hinv_x : HasDerivAt (fun y ↦ (1 + R (p.1, y) ^ 2)⁻¹)
      (-(2 * R p * partialSnd R p) / (1 + R p ^ 2) ^ 2) p.2 := by
    have hsq : HasDerivAt (fun y ↦ 1 + R (p.1, y) ^ 2) (2 * R p * partialSnd R p) p.2 := by
      have h2 : HasDerivAt (fun y ↦ R (p.1, y) ^ 2) (2 * R p * partialSnd R p) p.2 := by
        simpa [sq] using ((hR_x p).fun_mul (hR_x p)).congr_deriv
          (show partialSnd R p * R (p.1, p.2) + R (p.1, p.2) * partialSnd R p =
            2 * R p * partialSnd R p from by
            change partialSnd R p * R p + R p * partialSnd R p = _; ring)
      simpa using (hasDerivAt_const p.2 (1 : ℝ)).fun_add h2
    exact hsq.inv (hden_ne p)
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hRt1 := (h2 ▸ hR_cd_u).partialFst isOpen_univ |>.differentiableAt_fst isOpen_univ
    le_rfl (mem_univ p)
  have hRx1 := (h2 ▸ hR_cd_u).partialSnd isOpen_univ |>.differentiableAt_snd isOpen_univ
    le_rfl (mem_univ p)
  have hBtt : partialFst (partialFst (sineGordonBreather lam)) p =
      4 * ((partialFst (partialFst R) p * (1 + R p ^ 2) - 2 * R p * partialFst R p ^ 2) /
        (1 + R p ^ 2) ^ 2) := by
    rw [hBt, partialFst_def, ((hRt1.hasDerivAt.fun_mul hinv_t).const_mul 4).deriv]
    have hd := hden_ne p
    change 4 * (partialFst (partialFst R) p * (1 + R p ^ 2)⁻¹ +
      partialFst R p * (-(2 * R p * partialFst R p) / (1 + R p ^ 2) ^ 2)) = _
    field_simp [hd]; ring
  have hBxx : partialSnd (partialSnd (sineGordonBreather lam)) p =
      4 * ((partialSnd (partialSnd R) p * (1 + R p ^ 2) - 2 * R p * partialSnd R p ^ 2) /
        (1 + R p ^ 2) ^ 2) := by
    rw [hBx, partialSnd_def, ((hRx1.hasDerivAt.fun_mul hinv_x).const_mul 4).deriv]
    have hd := hden_ne p
    change 4 * (partialSnd (partialSnd R) p * (1 + R p ^ 2)⁻¹ +
      partialSnd R p * (-(2 * R p * partialSnd R p) / (1 + R p ^ 2) ^ 2)) = _
    field_simp [hd]; ring
  have hR_tval : partialFst R p = -(lam * Real.sin (qBallFreq lam * p.1) / Real.cosh (lam * p.2)) :=
    (hasDerivAt_breatherArg_fst h p).deriv
  have hR_xval : partialSnd R p = -(lam * Real.tanh (lam * p.2)) * R p :=
    (hasDerivAt_breatherArg_snd lam p).deriv
  have hgrad_rel : partialFst R p ^ 2 - partialSnd R p ^ 2 =
      lam ^ 2 / Real.cosh (lam * p.2) ^ 2 * (1 + R p ^ 2) - R p ^ 2 := by
    have hwR : qBallFreq lam ^ 2 * R p ^ 2 =
        lam ^ 2 * Real.cos (qBallFreq lam * p.1) ^ 2 / Real.cosh (lam * p.2) ^ 2 := by
      have hw := (qBallFreq_pos h).ne'
      simp only [R, breatherArg]; field_simp [hw]
    have hsc : Real.sin (qBallFreq lam * p.1) ^ 2 = 1 - Real.cos (qBallFreq lam * p.1) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (qBallFreq lam * p.1)]
    have hsq_tanh : Real.tanh (lam * p.2) ^ 2 = 1 - 1 / Real.cosh (lam * p.2) ^ 2 := by
      linarith [Real.one_sub_tanh_sq (lam * p.2)]
    have hw2 := qBallFreq_sq_abs h.le
    have hc := (Real.cosh_pos (lam * p.2)).ne'
    rw [hR_tval, hR_xval, neg_sq, div_pow, mul_pow, hsc, mul_pow, neg_sq, mul_pow, hsq_tanh]
    have hsplit : lam ^ 2 * (1 - Real.cos (qBallFreq lam * p.1) ^ 2) / Real.cosh (lam * p.2) ^ 2 =
        lam ^ 2 / Real.cosh (lam * p.2) ^ 2 -
          lam ^ 2 * Real.cos (qBallFreq lam * p.1) ^ 2 / Real.cosh (lam * p.2) ^ 2 := by
      field_simp [hc]
    rw [hsplit, ← hwR]
    linear_combination -R p ^ 2 * hw2
  have hnum_zero : waveOp R p * (1 + R p ^ 2) -
      2 * R p * (partialFst R p ^ 2 - partialSnd R p ^ 2) + R p * (1 - R p ^ 2) = 0 := by
    rw [waveOp_breatherArg h p, hgrad_rel]
    ring
  rw [waveOp_def, hBtt, hBxx, sineGordonBreather_apply, sin_four_mul_arctan]
  have hd := hden_ne p
  change 4 * ((partialFst (partialFst R) p * (1 + R p ^ 2) - 2 * R p * partialFst R p ^ 2) /
      (1 + R p ^ 2) ^ 2) -
    4 * ((partialSnd (partialSnd R) p * (1 + R p ^ 2) - 2 * R p * partialSnd R p ^ 2) /
      (1 + R p ^ 2) ^ 2) +
    4 * R p * (1 - R p ^ 2) / (1 + R p ^ 2) ^ 2 = 0
  have hcomb : 4 * ((partialFst (partialFst R) p * (1 + R p ^ 2) - 2 * R p * partialFst R p ^ 2) /
        (1 + R p ^ 2) ^ 2) -
      4 * ((partialSnd (partialSnd R) p * (1 + R p ^ 2) - 2 * R p * partialSnd R p ^ 2) /
        (1 + R p ^ 2) ^ 2) +
      4 * R p * (1 - R p ^ 2) / (1 + R p ^ 2) ^ 2 =
      4 * (waveOp R p * (1 + R p ^ 2) - 2 * R p * (partialFst R p ^ 2 - partialSnd R p ^ 2) +
        R p * (1 - R p ^ 2)) / (1 + R p ^ 2) ^ 2 := by
    rw [waveOp_def]; field_simp [hd]; ring
  rw [hcomb, hnum_zero, mul_zero, zero_div]

/-- Exact trigonometric expansion of the dressed single-$Q$-ball oscillon for the sine-Gordon
parameters `a₃ = 0, a₄ = 1 / 6`. -/
theorem dressedOscillon_singleQBall_sineGordon_eq (lam : ℝ) (p : ℝ × ℝ) :
    dressedOscillon 0 (1 / 6) (singleQBall lam) p =
      4 * (lam / Real.cosh (lam * p.2)) * Real.cos (qBallFreq lam * p.1) -
        (1 / 3 : ℝ) * (lam / Real.cosh (lam * p.2)) ^ 3 *
          Real.cos (3 * (qBallFreq lam * p.1)) := by
  obtain ⟨_, _, _, _, hαeq, hβeq⟩ := iteratedDeriv_sineGordonPotential_zero
  rw [dressedOscillon_singleQBall_eq 0 (1 / 6) lam p, hαeq, hβeq]
  have hs : Real.sqrt (2 / (1 / 2 : ℝ)) = 2 := by
    rw [show (2 / (1 / 2 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  ring

private lemma abs_arctan_sub_le (x : ℝ) : |Real.arctan x - x| ≤ |x| ^ 3 := by
  let f : ℝ → ℝ := fun u ↦ Real.arctan u - u
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (1 / (1 + u ^ 2) - 1) u := fun u ↦
    (Real.hasDerivAt_arctan u).sub (hasDerivAt_id u)
  have hf_bound : ∀ u ∈ segment ℝ 0 x, ‖1 / (1 + u ^ 2) - 1‖ ≤ |x| ^ 2 := by
    intro u hu
    have hu_abs : |u| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [segment_eq_Icc hx] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg hx]
        exact hu.2
      · rw [segment_symm, segment_eq_Icc hx] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos hx]
        linarith [hu.1]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have heq : 1 / (1 + u ^ 2) - 1 = -(u ^ 2) / (1 + u ^ 2) := by field_simp [hpos.ne']; ring
    rw [Real.norm_eq_abs, heq, abs_div, abs_neg, abs_of_nonneg (sq_nonneg u), abs_of_pos hpos]
    have hdiv : u ^ 2 / (1 + u ^ 2) ≤ u ^ 2 := div_le_self (sq_nonneg u) (by linarith [sq_nonneg u])
    have hu2 : u ^ 2 ≤ x ^ 2 := sq_le_sq.mpr hu_abs
    simpa [sq_abs] using hdiv.trans hu2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun u ↦ 1 / (1 + u ^ 2) - 1) (s := segment ℝ 0 x)
    (fun u hu ↦ (hf_deriv u).hasDerivWithinAt) hf_bound (convex_segment 0 x)
    (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  simpa [f, Real.norm_eq_abs, pow_succ] using hmv

/-- **Sine-Gordon breather asymptotic agreement**: the dressed single-$Q$-ball oscillon agrees with
`sineGordonBreather` at leading order `O(ε)` up to `O(ε ^ 3)` as `ε → 0`. -/
theorem dressedOscillon_singleQBall_sub_sineGordonBreather_isBigO (p : ℝ × ℝ) :
    (fun ε ↦ dressedOscillon 0 (1 / 6) (singleQBall ε) p - sineGordonBreather ε p) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 3 := by
  have hev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |ε| ≤ 1 / 2 :=
    (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto :
      Tendsto (fun ε : ℝ ↦ |ε|) (𝓝 (0 : ℝ)) (𝓝 0)).eventually (Iic_mem_nhds (by norm_num))
  have hfreq_pos : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), 1 / 2 ≤ qBallFreq ε := by
    filter_upwards [hev] with ε hε
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ 1 - ε ^ 2 := by
      have : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hε]
      linarith
    have := Real.sqrt_le_sqrt hsq
    simpa [qBallFreq_def] using this
  have hR0 : (fun ε : ℝ ↦ (ε / Real.cosh (ε * p.2)) * Real.cos (qBallFreq ε * p.1)) =O[𝓝 0]
      fun ε ↦ ε := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_div,
      abs_of_pos (Real.cosh_pos (ε * p.2))]
    calc (|ε| / Real.cosh (ε * p.2)) * |Real.cos (qBallFreq ε * p.1)|
        ≤ |ε| * 1 := mul_le_mul (div_le_self (abs_nonneg ε) (Real.one_le_cosh _))
            (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _)
      _ = |ε| := mul_one _
  have hR : (fun ε : ℝ ↦ breatherArg ε p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hfreq_pos] with ε hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs, breatherArg, abs_div, abs_mul, abs_mul,
      abs_of_pos (by linarith : 0 < qBallFreq ε), abs_of_pos (Real.cosh_pos _)]
    have hcos : |Real.cos (qBallFreq ε * p.1)| ≤ 1 := Real.abs_cos_le_one _
    have hch : 1 ≤ Real.cosh (ε * p.2) := Real.one_le_cosh _
    have hden : 1 / 2 ≤ qBallFreq ε * Real.cosh (ε * p.2) := by nlinarith
    have hnum : |ε| * |Real.cos (qBallFreq ε * p.1)| ≤ |ε| :=
      mul_le_of_le_one_right (abs_nonneg _) hcos
    exact (div_le_div₀ (abs_nonneg _) hnum (by norm_num) hden).trans_eq (by ring)
  have harctan0 : (fun ε : ℝ ↦ Real.arctan (breatherArg ε p) - breatherArg ε p) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ breatherArg ε p ^ 3 :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ by
      simpa [Real.norm_eq_abs, abs_pow] using abs_arctan_sub_le (breatherArg ε p))
  have harctan : (fun ε : ℝ ↦ Real.arctan (breatherArg ε p) - breatherArg ε p) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 3 :=
    harctan0.trans (by simpa using hR.pow 3)
  have hfreq_diff : (fun ε : ℝ ↦ (1 - qBallFreq ε) / qBallFreq ε) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hfreq_pos] with ε hw
    have h1q : 1 - qBallFreq ε = ε ^ 2 / (1 + qBallFreq ε) := by
      have hpos : 0 < 1 + qBallFreq ε := by linarith
      rw [eq_div_iff hpos.ne']
      have hsq : ε ^ 2 ≤ 1 := by
        have : (1 / 2 : ℝ) ^ 2 ≤ qBallFreq ε ^ 2 := pow_le_pow_left₀ (by norm_num) hw 2
        by_contra hlt
        push Not at hlt
        have hq0 : qBallFreq ε = 0 := by
          rw [qBallFreq_def]
          exact Real.sqrt_eq_zero'.mpr (by linarith)
        linarith
      linear_combination -(qBallFreq_sq hsq)
    have hden : 1 / 2 ≤ (1 + qBallFreq ε) * qBallFreq ε := by nlinarith
    rw [h1q, div_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg ε), abs_of_pos (by linarith : 0 < (1 + qBallFreq ε) * qBallFreq ε)]
    exact (div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) hden).trans_eq (by ring)
  have hRdiff : (fun ε : ℝ ↦ breatherArg ε p -
      (ε / Real.cosh (ε * p.2)) * Real.cos (qBallFreq ε * p.1)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
    have heq : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
        breatherArg ε p - (ε / Real.cosh (ε * p.2)) * Real.cos (qBallFreq ε * p.1) =
          ((ε / Real.cosh (ε * p.2)) * Real.cos (qBallFreq ε * p.1)) *
            ((1 - qBallFreq ε) / qBallFreq ε) := by
      filter_upwards [hfreq_pos] with ε hw
      have hw0 : qBallFreq ε ≠ 0 := by linarith
      have hc0 : Real.cosh (ε * p.2) ≠ 0 := (Real.cosh_pos _).ne'
      simp only [breatherArg]; field_simp [hw0, hc0]
    exact ((hR0.mul hfreq_diff).congr_right fun ε ↦ by ring).congr'
      (heq.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  have hcub : (fun ε : ℝ ↦ (1 / 3 : ℝ) * (ε / Real.cosh (ε * p.2)) ^ 3 *
      Real.cos (3 * (qBallFreq ε * p.1))) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
    refine Asymptotics.IsBigO.of_bound (1 / 3) (Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_pow, abs_div,
      abs_of_pos (Real.cosh_pos _), abs_pow]
    calc (1 / 3) * (|ε| / Real.cosh (ε * p.2)) ^ 3 * |Real.cos (3 * (qBallFreq ε * p.1))|
        ≤ (1 / 3) * |ε| ^ 3 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (div_le_self (abs_nonneg ε) (Real.one_le_cosh _)) 3)
            (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = (1 / 3) * |ε| ^ 3 := mul_one _
  have htot := ((harctan.add hRdiff).const_mul_left (-4 : ℝ)).sub hcub
  refine htot.congr_left fun ε ↦ ?_
  rw [dressedOscillon_singleQBall_sineGordon_eq, sineGordonBreather_apply]
  change -4 * (Real.arctan (breatherArg ε p) - breatherArg ε p +
      (breatherArg ε p - (ε / Real.cosh (ε * p.2)) * Real.cos (qBallFreq ε * p.1))) -
      (1 / 3 : ℝ) * (ε / Real.cosh (ε * p.2)) ^ 3 * Real.cos (3 * (qBallFreq ε * p.1)) = _
  simp only [breatherArg]
  ring

end SineGordonBreather

end Papers.arxiv_2410_24109
