module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamen Hamdouni, "Exact lower bound of the
   uncertainty principle product for the harmonic oscillator with position-momentum coupling",
   arXiv:2402.07842 (v1), https://arxiv.org/abs/2402.07842v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07842.CoherentDynamics

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Formalization Notes 6–8: Ladder Annihilation, Position Operator, and Coherent Dynamics

This module formalizes compiling counterexamples on canonical carriers (`SchwartzL2`,
$\mathcal{S}(\mathbb{R}, \mathbb{C})$, and $\mathbb{C}$/$\mathbb{R}$) together with sharp
repaired theorems for Errata 6–8 of `main.tex`
(`arXiv:2402.07842v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Spurious $\hbar$ in ground-state annihilation**: Eq. (19) (`main.tex` L106) carries an
   extraneous factor $\hbar$ in $\gamma + i\hbar m\theta(i\mu + \Omega) = 0$; `erratum6_repair`
   reuses `charParam`, `thetaParam`, `gammaParam`, `groundState_annihilation_iff`, and
   `gammaParam_thetaParam_satisfies` to establish the repaired criterion without $\hbar$, and
   `erratum6_counterexample` refutes Eq. (19) at $(m=1,\omega=2,\mu=1,\hbar=2)$.
2. **Misplaced $m$ in inverse position relation**: Eq. (25) (`\label{pp2}`, `main.tex` L124)
   places $m$ in the numerator under the square root; `paperEq25XOp_eq_smul_xOp` proves
   `paperEq25XOp m ω μ ħ = (m : ℂ) • xOp`, `erratum7_repair_xOp` invokes `xOp_eq_ladder`, and
   `erratum7_counterexample` exhibits the $4\times$ discrepancy at $(m=4,\omega=2,\mu=1,\hbar=1)$.
3. **Spurious sine term in time-evolved position mean**: Eq. (41) (`main.tex` L195) retains an
   erroneous $+\frac{\mu}{\Omega}\sin(t\Omega - \phi)$ term when simplifying Eq. (40) (`main.tex`
   L191); `erratum8_repair` reduces `eq40XMean` to `repairedEq41XMean`, matches `eq36XMean` at
   $t = 0$ and Hamilton's equation, and connects directly to `timeEvolvedCoherentState` via
   `expectationValue_xOp_timeEvolvedCoherentState`, while `erratum8_counterexample` refutes
   `paperEq41XMean` at $(m=1,\omega=2,\mu=1,\hbar=1,\alpha=i,\phi=\pi/2,t=0)$.

## Main declarations

- `Papers.arxiv_2402_07842.erratum6_repair`,
  `Papers.arxiv_2402_07842.erratum6_counterexample`: cancellation of $\hbar$, ground-state
  annihilation equivalence, and refutation for Eq. (19).
- `Papers.arxiv_2402_07842.paperEq25XOp`, `Papers.arxiv_2402_07842.paperEq25XOp_eq_smul_xOp`,
  `Papers.arxiv_2402_07842.erratum7_repair_xOp`,
  `Papers.arxiv_2402_07842.erratum7_counterexample`: paper's Eq. (25) operator, sharp `xOp`
  repair via `xOp_eq_ladder`, and counterexample for Erratum 7.
- `Papers.arxiv_2402_07842.eq36XMean`, `Papers.arxiv_2402_07842.eq40XMean`,
  `Papers.arxiv_2402_07842.paperEq41XMean`, `Papers.arxiv_2402_07842.repairedEq41XMean`,
  `Papers.arxiv_2402_07842.erratum8_repair`,
  `Papers.arxiv_2402_07842.erratum8_counterexample`: position-expectation formulas,
  simplification from Eq. (40), coherent-state connection, and counterexample for Erratum 8.

## Source correspondence

- `main.tex` (`arXiv:2402.07842v1`):
  - Eq. (18)–(21) (`main.tex` L102–114) & Eq. (19) (L106): `erratum6_repair`,
    `erratum6_counterexample`
  - Eq. (25) (`\label{pp2}`, `main.tex` L124): `paperEq25XOp`, `paperEq25XOp_eq_smul_xOp`,
    `erratum7_repair_xOp`, `erratum7_counterexample`
  - Eq. (36) (`main.tex` L173), Eq. (40) (`main.tex` L191), and Eq. (41) (`main.tex` L195):
    `eq36XMean`, `eq40XMean`, `paperEq41XMean`, `repairedEq41XMean`, `erratum8_repair`,
    `erratum8_counterexample`

## Formalization Notes

- Refutes the extraneous $\hbar$ in Eq. (19) (`main.tex` L106), the misplaced mass factor $m$ in
  Eq. (25) (`\label{pp2}`, `main.tex` L124), and the spurious
  $+\frac{\mu}{\Omega}\sin(t\Omega-\phi)$ term in Eq. (41) (`main.tex` L195), providing sharp
  repairs tied to `fockState`, `xOp_eq_ladder`, and `timeEvolvedCoherentState`.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2402_07842

/-! ### Common Calculus Helper -/

private lemma hasDerivAt_cexp_neg_mul_sq (ρ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-ρ * (y : ℂ) ^ 2))
      (-2 * ρ * (x : ℂ) * Complex.exp (-ρ * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ -ρ * (y : ℂ) ^ 2) (-2 * ρ * (x : ℂ)) x := by
    convert ((h1.pow 2).const_mul (-ρ)) using 1; ring
  convert h2.cexp using 1; ring

/-! ### Erratum 6: Spurious Factor `ħ` in Eq. (19) (`main.tex` L106) -/

/-- **Erratum 6 identity and sharp repair**:
$\hbar$ cancels in $(\gamma x - i\hbar\theta\frac{d}{dx})e^{-\rho x^2}$ for
$\rho = \mathrm{charParam}\,m\,\omega\,\mu\,\hbar$, yielding
$\gamma + im\theta(i\mu + \Omega) = 0$; `gammaParam` and `thetaParam` satisfy it, normalize the
commutator, and annihilate both `fockState ... 0` and `SchwartzMap.gaussian`. -/
theorem erratum6_repair {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    (∀ (γ θ : ℂ) (x : ℝ),
      γ * (x : ℂ) * Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2) -
          Complex.I * (ħ : ℂ) * θ *
            deriv (fun y : ℝ ↦ Complex.exp (-charParam m ω μ ħ * (y : ℂ) ^ 2)) x =
        (γ + Complex.I * (m : ℂ) * θ * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ))) *
          (x : ℂ) * Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2)) ∧
    (∀ γ θ : ℂ,
      linearLadderOp γ θ ħ (fockState m ω μ ħ hm hħ hμ 0) = 0 ↔
        γ + Complex.I * (m : ℂ) * θ * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) = 0) ∧
    (gammaParam m ω μ ħ + Complex.I * (m : ℂ) * (thetaParam m ω μ ħ : ℂ) *
        (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) = 0) ∧
    linearLadderOp (gammaParam m ω μ ħ) (thetaParam m ω μ ħ : ℂ) ħ
        (fockState m ω μ ħ hm hħ hμ 0) = 0 ∧
    2 * ħ * ((thetaParam m ω μ ħ : ℂ) * starRingEnd ℂ (gammaParam m ω μ ħ)).im = 1 ∧
    annihilationOp m ω μ ħ (fockState m ω μ ħ hm hħ hμ 0) = 0 ∧
    annihilationOp m ω μ ħ (SchwartzMap.gaussian (V := ℝ) (b := charParam m ω μ ħ)
        (charParam_re_pos hm hħ hμ)) = 0 := by
  have hħne : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  obtain ⟨hann, hnorm, -, -⟩ := gammaParam_thetaParam_satisfies hm hħ hμ
  have hcond : gammaParam m ω μ ħ + Complex.I * (m : ℂ) * (thetaParam m ω μ ħ : ℂ) *
      (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) = 0 :=
    (groundState_annihilation_iff hm hħ hμ _ _).mp hann
  refine ⟨?_, groundState_annihilation_iff hm hħ hμ, hcond, hann, hnorm,
    annihilationOp_fockState_zero hm hħ hμ, ?_⟩
  · intro γ θ x
    rw [(hasDerivAt_cexp_neg_mul_sq (charParam m ω μ ħ) x).deriv, charParam_def]
    push_cast; field_simp [hħne]; ring
  · ext x
    rw [annihilationOp_apply_apply, zero_apply]
    have hfn : ⇑(SchwartzMap.gaussian (V := ℝ) (b := charParam m ω μ ħ)
        (charParam_re_pos hm hħ hμ)) =
        fun y : ℝ ↦ Complex.exp (-charParam m ω μ ħ * (y : ℂ) ^ 2) := by
      ext y
      simp only [SchwartzMap.gaussian_apply, Real.norm_eq_abs]
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [hfn, (hasDerivAt_cexp_neg_mul_sq (charParam m ω μ ħ) x).deriv, charParam_def]
    push_cast; field_simp [hħne]; ring

/-- **Erratum 6 counterexample**: at $(m=1,\omega=2,\mu=1,\hbar=2)$, the paper's condition with
spurious $\hbar$ is nonzero on `(gammaParam, thetaParam)`, whereas the repaired relation without
$\hbar$ vanishes; moreover, no $\gamma$ solving the $\hbar$-scaled equation with
$\theta = \mathrm{thetaParam}\,1\,2\,1\,2$ annihilates the ground state $\psi_0$. -/
theorem erratum6_counterexample :
    gammaParam 1 2 1 2 + Complex.I * (2 : ℂ) * (1 : ℂ) * (thetaParam 1 2 1 2 : ℂ) *
        (Complex.I * (1 : ℂ) + (effFreq 2 1 : ℂ)) ≠ 0 ∧
      gammaParam 1 2 1 2 + Complex.I * (1 : ℂ) * (thetaParam 1 2 1 2 : ℂ) *
        (Complex.I * (1 : ℂ) + (effFreq 2 1 : ℂ)) = 0 ∧
      ∀ γ : ℂ,
        γ + Complex.I * (2 : ℂ) * (1 : ℂ) * (thetaParam 1 2 1 2 : ℂ) *
            (Complex.I * (1 : ℂ) + (effFreq 2 1 : ℂ)) = 0 →
          linearLadderOp γ (thetaParam 1 2 1 2 : ℂ) 2
            (fockState 1 2 1 2 (by norm_num) (by norm_num) (by norm_num) 0) ≠ 0 := by
  have hrep := (erratum6_repair (m := 1) (ω := 2) (μ := 1) (ħ := 2)
    one_pos (by norm_num) (by norm_num)).2.2.1
  simp only [Complex.ofReal_one] at hrep
  have hθ_ne : (thetaParam 1 2 1 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (thetaParam_pos (m := 1) (ω := 2) (μ := 1) (ħ := 2)
      one_pos (by norm_num) (by norm_num)).ne'
  have hΩ : 0 < effFreq 2 1 := effFreq_pos (by norm_num)
  have hfac_ne : Complex.I * (1 : ℂ) + (effFreq 2 1 : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hprod_ne : Complex.I * (thetaParam 1 2 1 2 : ℂ) *
      (Complex.I * (1 : ℂ) + (effFreq 2 1 : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hθ_ne) hfac_ne
  refine ⟨fun hbad ↦ hprod_ne (by linear_combination hbad - hrep), hrep, ?_⟩
  intro γ hpaper hann
  have htrue := (groundState_annihilation_iff (m := 1) (ω := 2) (μ := 1) (ħ := 2)
    one_pos (by norm_num) (by norm_num) γ (thetaParam 1 2 1 2 : ℂ)).mp hann
  simp only [Complex.ofReal_one] at htrue
  exact hprod_ne (by linear_combination hpaper - htrue)

/-! ### Erratum 7: Misplaced `m` in Eq. (25) (`\label{pp2}`, `main.tex` L124) -/

/-- Unrepaired inverse position operator with $m$ erroneously in the numerator:
$\sqrt{\frac{m\hbar}{2\Omega}}(\hat{a} + \hat{a}^\dagger)$. -/
def paperEq25XOp (m ω μ ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) •
    (annihilationOp m ω μ ħ + creationOp m ω μ ħ)

/-- Definitional expansion of `paperEq25XOp`. -/
lemma paperEq25XOp_def (m ω μ ħ : ℝ) :
    paperEq25XOp m ω μ ħ = ((Real.sqrt (m * ħ / (2 * effFreq ω μ)) : ℝ) : ℂ) •
      (annihilationOp m ω μ ħ + creationOp m ω μ ħ) :=
  paperEq25XOp.eq_1 m ω μ ħ

/-- For $m, \hbar > 0$ and $|\mu| < \omega$, `paperEq25XOp` equals $m \hat{x}$ rather than
$\hat{x}$. -/
theorem paperEq25XOp_eq_smul_xOp {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    paperEq25XOp m ω μ ħ = (m : ℂ) • xOp := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hratio : Real.sqrt (m * ħ / (2 * effFreq ω μ)) =
      m * Real.sqrt (ħ / (2 * m * effFreq ω μ)) := by
    have hm_sq : Real.sqrt (m ^ 2) = m := Real.sqrt_sq hm.le
    conv_rhs => lhs; rw [← hm_sq]
    rw [← Real.sqrt_mul (sq_nonneg m)]
    congr 1; field_simp [hm.ne']
  rw [paperEq25XOp_def, hratio, Complex.ofReal_mul, ← smul_smul, ← xOp_eq_ladder hm hħ hμ]

/-- **Erratum 7 sharp repair**:
$\hat{x} = \sqrt{\frac{\hbar}{2m\Omega}}(\hat{a} + \hat{a}^\dagger)$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ for $m, \hbar > 0$ and $|\mu| < \omega$. -/
theorem erratum7_repair_xOp {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    xOp = ((Real.sqrt (ħ / (2 * m * effFreq ω μ)) : ℝ) : ℂ) •
      (annihilationOp m ω μ ħ + creationOp m ω μ ħ) :=
  xOp_eq_ladder hm hħ hμ

/-- **Erratum 7 counterexample**: at $(m=4,\omega=2,\mu=1,\hbar=1)$ on $g(x) = e^{-x^2/2}$ at
$x = 1$, `paperEq25XOp` yields $4\,\hat{x} g(1) \ne \hat{x} g(1)$, and hence
`paperEq25XOp 4 2 1 1 ≠ xOp`. -/
theorem erratum7_counterexample :
    let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num)
    paperEq25XOp 4 2 1 1 g 1 = 4 * xOp g 1 ∧ paperEq25XOp 4 2 1 1 g 1 ≠ xOp g 1 ∧
      paperEq25XOp 4 2 1 1 ≠ xOp := by
  intro g
  have h4 : paperEq25XOp 4 2 1 1 = (4 : ℂ) • xOp := by
    simpa using paperEq25XOp_eq_smul_xOp (m := 4) (ω := 2) (μ := 1) (ħ := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hpt : paperEq25XOp 4 2 1 1 g 1 = 4 * xOp g 1 := by
    rw [h4, smul_apply, smul_apply, smul_eq_mul]
  have hx1_ne : xOp g 1 ≠ 0 := by
    rw [xOp_apply_apply]; simp [g, SchwartzMap.gaussian_apply]
  have hpt_ne : paperEq25XOp 4 2 1 1 g 1 ≠ xOp g 1 := fun heq ↦ by
    rw [hpt] at heq
    rcases mul_eq_zero.mp (show (3 : ℂ) * xOp g 1 = 0 by linear_combination heq) with h0 | hx
    · norm_num at h0
    · exact hx1_ne hx
  exact ⟨hpt, hpt_ne, fun heq ↦ hpt_ne (congrArg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T g 1) heq)⟩

/-! ### Erratum 8: Spurious Sine Term in Eq. (41) (`main.tex` L195) -/

/-- Time-$0$ coherent-state position expectation value formula
$2\sqrt{\frac{\hbar}{2m\Omega}} a \cos\phi$. -/
def eq36XMean (m ω μ ħ a φ : ℝ) : ℝ :=
  2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a * Real.cos φ

/-- Definitional expansion of `eq36XMean`. -/
lemma eq36XMean_def (m ω μ ħ a φ : ℝ) :
    eq36XMean m ω μ ħ a φ = 2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a * Real.cos φ :=
  eq36XMean.eq_1 m ω μ ħ a φ

/-- Unsimplified time-evolved coherent-state position expectation formula before cancelling the
$(\mu/\Omega)\cos\phi\sin(t\Omega)$ terms. -/
def eq40XMean (m ω μ ħ a φ t : ℝ) : ℝ :=
  2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a *
    (Real.cos φ * (Real.cos (t * effFreq ω μ) + (μ / effFreq ω μ) * Real.sin (t * effFreq ω μ)) +
      ((effFreq ω μ * Real.sin φ - μ * Real.cos φ) / effFreq ω μ) * Real.sin (t * effFreq ω μ))

/-- Definitional expansion of `eq40XMean`. -/
lemma eq40XMean_def (m ω μ ħ a φ t : ℝ) :
    eq40XMean m ω μ ħ a φ t = 2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a *
      (Real.cos φ * (Real.cos (t * effFreq ω μ) +
          (μ / effFreq ω μ) * Real.sin (t * effFreq ω μ)) +
        ((effFreq ω μ * Real.sin φ - μ * Real.cos φ) / effFreq ω μ) *
          Real.sin (t * effFreq ω μ)) :=
  eq40XMean.eq_1 m ω μ ħ a φ t

/-- Paper's erroneous time-evolved position expectation formula retaining a spurious
$+\frac{\mu}{\Omega}\sin(t\Omega-\phi)$ term. -/
def paperEq41XMean (m ω μ ħ a φ t : ℝ) : ℝ :=
  2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a *
    (Real.cos (t * effFreq ω μ - φ) + (μ / effFreq ω μ) * Real.sin (t * effFreq ω μ - φ))

/-- Definitional expansion of `paperEq41XMean`. -/
lemma paperEq41XMean_def (m ω μ ħ a φ t : ℝ) :
    paperEq41XMean m ω μ ħ a φ t = 2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a *
      (Real.cos (t * effFreq ω μ - φ) + (μ / effFreq ω μ) * Real.sin (t * effFreq ω μ - φ)) :=
  paperEq41XMean.eq_1 m ω μ ħ a φ t

/-- Repaired time-evolved position expectation formula:
$2\sqrt{\frac{\hbar}{2m\Omega}}a\cos(t\Omega - \phi)$. -/
def repairedEq41XMean (m ω μ ħ a φ t : ℝ) : ℝ :=
  2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a * Real.cos (t * effFreq ω μ - φ)

/-- Definitional expansion of `repairedEq41XMean`. -/
lemma repairedEq41XMean_def (m ω μ ħ a φ t : ℝ) :
    repairedEq41XMean m ω μ ħ a φ t =
      2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a * Real.cos (t * effFreq ω μ - φ) :=
  repairedEq41XMean.eq_1 m ω μ ħ a φ t

/-- Direct identification between `repairedEq41XMean` and the $L^2$ position expectation value of
`timeEvolvedCoherentState`. -/
theorem expectationValue_xOp_timeEvolvedCoherentState_eq_repairedEq41XMean
    {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) {α : ℂ} {φ : ℝ}
    (hα : α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (t : ℝ) :
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
      repairedEq41XMean m ω μ ħ ‖α‖ φ t := by
  rw [expectationValue_xOp_timeEvolvedCoherentState hm hħ hμ hα t, repairedEq41XMean_def]

/-- **Erratum 8 sharp repair**: `eq40XMean` simplifies identically to `repairedEq41XMean`, matches
`eq36XMean` at $t = 0$, satisfies Hamilton's equation $\dot{x} = \frac{p}{m} + \mu x$, and equals
the $L^2$ position expectation value of `timeEvolvedCoherentState`. -/
theorem erratum8_repair {m ω μ ħ a φ t : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    eq40XMean m ω μ ħ a φ t = repairedEq41XMean m ω μ ħ a φ t ∧
      repairedEq41XMean m ω μ ħ a φ 0 = eq36XMean m ω μ ħ a φ ∧
      HasDerivAt (repairedEq41XMean m ω μ ħ a φ)
        ((-2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * a *
            (μ * Real.cos (t * effFreq ω μ - φ) + effFreq ω μ * Real.sin (t * effFreq ω μ - φ))) /
          m + μ * repairedEq41XMean m ω μ ħ a φ t) t ∧
      (∀ {α : ℂ}, α = (‖α‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) →
        QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
            (toSchwartzL2 (timeEvolvedCoherentState m ω μ ħ hm hħ hμ α t)) =
          repairedEq41XMean m ω μ ħ ‖α‖ φ t) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have heq40 : eq40XMean m ω μ ħ a φ t = repairedEq41XMean m ω μ ħ a φ t := by
    rw [eq40XMean_def, repairedEq41XMean_def, Real.cos_sub]
    have hbr : Real.cos φ * (Real.cos (t * effFreq ω μ) +
        (μ / effFreq ω μ) * Real.sin (t * effFreq ω μ)) +
        ((effFreq ω μ * Real.sin φ - μ * Real.cos φ) / effFreq ω μ) *
          Real.sin (t * effFreq ω μ) =
        Real.cos (t * effFreq ω μ) * Real.cos φ + Real.sin (t * effFreq ω μ) * Real.sin φ := by
      field_simp [hΩ.ne']; ring
    rw [hbr]
  have ht0 : repairedEq41XMean m ω μ ħ a φ 0 = eq36XMean m ω μ ħ a φ := by
    rw [repairedEq41XMean_def, eq36XMean_def, zero_mul, zero_sub, Real.cos_neg]
  have hderiv : HasDerivAt (repairedEq41XMean m ω μ ħ a φ)
      ((-2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * a *
          (μ * Real.cos (t * effFreq ω μ - φ) + effFreq ω μ * Real.sin (t * effFreq ω μ - φ))) /
        m + μ * repairedEq41XMean m ω μ ħ a φ t) t := by
    have hfn : repairedEq41XMean m ω μ ħ a φ = fun s : ℝ ↦
        (2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a) * Real.cos (s * effFreq ω μ - φ) :=
      funext (repairedEq41XMean_def m ω μ ħ a φ)
    have hinner : HasDerivAt (fun s : ℝ ↦ s * effFreq ω μ - φ) (effFreq ω μ) t := by
      simpa using ((hasDerivAt_id' t).mul_const (effFreq ω μ)).sub_const φ
    have hsqrt : Real.sqrt (m * ħ / (2 * effFreq ω μ)) / m =
        Real.sqrt (ħ / (2 * m * effFreq ω μ)) := by
      have hm_sq : Real.sqrt (m ^ 2) = m := Real.sqrt_sq hm.le
      conv_lhs => rhs; rw [← hm_sq]
      rw [← Real.sqrt_div (by positivity)]
      congr 1; field_simp [hm.ne']
    rw [hfn]; dsimp only
    convert (hinner.cos.const_mul (2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a)) using 1
    rw [show (-2 * Real.sqrt (m * ħ / (2 * effFreq ω μ)) * a *
          (μ * Real.cos (t * effFreq ω μ - φ) + effFreq ω μ * Real.sin (t * effFreq ω μ - φ))) /
        m + μ * (2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a * Real.cos (t * effFreq ω μ - φ)) =
        -2 * (Real.sqrt (m * ħ / (2 * effFreq ω μ)) / m) * a *
          (μ * Real.cos (t * effFreq ω μ - φ) + effFreq ω μ * Real.sin (t * effFreq ω μ - φ)) +
        μ * (2 * Real.sqrt (ħ / (2 * m * effFreq ω μ)) * a * Real.cos (t * effFreq ω μ - φ)) by
      ring, hsqrt]; ring
  exact ⟨heq40, ht0, hderiv, fun hα ↦
    expectationValue_xOp_timeEvolvedCoherentState_eq_repairedEq41XMean hm hħ hμ hα t⟩

/-- **Erratum 8 counterexample**: at $(m=1,\omega=2,\mu=1,\hbar=1,\alpha=i,\phi=\pi/2,t=0)$, the
coherent-state position expectation value, `repairedEq41XMean`, `eq40XMean`, and `eq36XMean` all
equal $0$, whereas `paperEq41XMean` is strictly negative and disagrees with all four. -/
theorem erratum8_counterexample :
    let ψ := timeEvolvedCoherentState 1 2 1 1 (by norm_num) (by norm_num) (by norm_num)
      Complex.I 0
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap) (toSchwartzL2 ψ) = 0 ∧
      repairedEq41XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 = 0 ∧
      eq40XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 = 0 ∧
      eq36XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) = 0 ∧
      paperEq41XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 < 0 ∧
      paperEq41XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 ≠
        QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap) (toSchwartzL2 ψ) ∧
      paperEq41XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 ≠
        eq40XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 ∧
      paperEq41XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 ≠
        eq36XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) := by
  intro ψ
  have hα : Complex.I =
      (‖Complex.I‖ : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    rw [Complex.norm_I, Complex.ofReal_one, one_mul, mul_comm Complex.I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hrep := erratum8_repair (m := 1) (ω := 2) (μ := 1) (ħ := 1)
    (a := ‖Complex.I‖) (φ := Real.pi / 2) (t := 0) one_pos one_pos (by norm_num)
  have h0 : repairedEq41XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 = 0 := by
    rw [repairedEq41XMean_def, zero_mul, zero_sub, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hexp : QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
      (toSchwartzL2 ψ) = 0 := by
    dsimp only [ψ]
    rw [hrep.2.2.2 hα, h0]
  have heq40 : eq40XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 = 0 := hrep.1.trans h0
  have heq36 : eq36XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) = 0 := hrep.2.1.symm.trans h0
  have hneg : paperEq41XMean 1 2 1 1 ‖Complex.I‖ (Real.pi / 2) 0 < 0 := by
    rw [paperEq41XMean_def, Complex.norm_I, mul_one, zero_mul, zero_sub, Real.cos_neg,
      Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, zero_add]
    have hΩ : 0 < effFreq 2 1 := effFreq_pos (by norm_num)
    have hsqrt : 0 < Real.sqrt (1 / (2 * 1 * effFreq 2 1)) := Real.sqrt_pos.mpr (by positivity)
    nlinarith [div_pos one_pos hΩ]
  exact ⟨hexp, h0, heq40, heq36, hneg, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2402_07842
