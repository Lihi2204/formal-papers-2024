module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v3, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02206.DensityMatrixDefs
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-! # Symmetric Wigner--Kirkwood One-Body Density Matrix and Bloch PDE Derivation
Formalizes Section 3 (`section_WKODM.tex`) of `arXiv:2402.02206v3` in arbitrary dimension $d$
under standard Lean axioms: unitary translation (`unitaryTranslation`, `potential_conj_pointwise`,
`schrodingerAction_conj_halfStep`, `blochAnsatzU`), exact $C^2$ Bloch PDE and $\hbar$-expansion
(`blochAnsatzU_pde_residual`, `blochAnsatzU_hbar_expansion`, `wkTildeW1`, `wkTildeW2`), momentum
reflection, Gaussian evaluations (`wkBlochC0Symm_eq_gaussian`--`wkBlochC2Symm_eq_gaussian`),
asymptotic Taylor bridges to `wkSymmBloch0`--`wkSymmBloch2`
(`isBigO_wkBlochC0Symm_div_sub_wkSymmBloch0`, `isLittleO_wkBlochC1Symm_div_sub_wkSymmBloch1`,
`isBigO_wkBlochC1Symm_div_sub_wkSymmBloch1`, `isBigO_wkBlochC2Symm_div_sub_wkSymmBloch2`,
`isBigO_wkBlochCSymm_sum_div_sub_wkSymmBloch_sum`, `wkBlochCSymm_chain_wkodmSymm_eq_gvodm`), and
$\rho_{WK}^{\mathrm{sym}} = \rho_K^{\mathrm{sym}} = \rho_{GV}$ (`wkodmSymm_eq_gvodm`). Errata
(`section_WKODM.tex`): `\label{blochEqn2}` (`L49-51`, `blochBracket2`,
`exists_blochBracket2Printed_ne_zero`), `\label{w2Tilde}`/`\label{w2}` (`L60, 79`, `wkTildeW2`,
`exists_blochBracket2_printed_ne_zero`), `\label{BC1}` (`L95`, `exists_wkBlochC1SymmPrinted_ne`). -/
public section
noncomputable section
namespace Papers.arxiv_2402_02206
open Filter InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace Topology
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev stdVec {d : ℕ} (i : Fin d) : Euc d := EuclideanSpace.single i 1
private abbrev toℂ := Complex.ofRealCLM
/-! ### 1. Unitary Translation Operator on $L^2(\mathbb{R}^d, \mathbb{C})$ and Conjugation -/
/-- Complex unitary translation $\hat{U}(\mathbf{a})$ on $L^2(\mathbb{R}^d, \mathbb{C})$. -/
def unitaryTranslation {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume (-a))
    (measurePreserving_add_right volume a) (EventuallyEq.of_eq (funext fun _ ↦ by simp))
/-- Action $(\hat{U}(\mathbf{a})\psi)(\mathbf{x}) = \psi(\mathbf{x}-\mathbf{a})$ a.e. -/
theorem coeFn_unitaryTranslation {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(unitaryTranslation a ψ) =ᵐ[volume] fun x ↦ ψ (x - a) := by
  have h : ⇑(unitaryTranslation a ψ) =ᵐ[volume] ⇑ψ ∘ (· + -a) :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume (-a))
      (measurePreserving_add_right volume a) (EventuallyEq.of_eq (funext fun _ ↦ by simp)) ψ
  filter_upwards [h] with x hx; simpa only [Function.comp_apply, sub_eq_add_neg] using hx
/-- Compatibility of `unitaryTranslation a` with `Measure.translateLp` by `-a`. -/
theorem unitaryTranslation_eq_translateLp {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    unitaryTranslation a ψ = Measure.translateLp volume 2 (-a) ψ := by
  refine Lp.ext ?_; filter_upwards [coeFn_unitaryTranslation a ψ,
    Measure.coeFn_translateLp (mu := volume) (p := 2) (-a) ψ] with x h1 h2
  simpa only [Function.comp_apply, sub_eq_add_neg] using h1.trans h2.symm
/-- Translation by zero is the identity on $L^2(\mathbb{R}^d, \mathbb{C})$. -/
@[simp] theorem unitaryTranslation_zero {d : ℕ}
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    unitaryTranslation (0 : EuclideanSpace ℝ (Fin d)) ψ = ψ :=
  Lp.ext <| (coeFn_unitaryTranslation 0 ψ).mono fun x hx ↦ by simpa using hx
/-- Group law $\hat{U}(\mathbf{a}+\mathbf{b}) = \hat{U}(\mathbf{a})\hat{U}(\mathbf{b})$. -/
theorem unitaryTranslation_add {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    unitaryTranslation (a + b) = (unitaryTranslation b).trans (unitaryTranslation a) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ Lp.ext ?_
  have hq := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
    (coeFn_unitaryTranslation b ψ)
  filter_upwards [coeFn_unitaryTranslation (a + b) ψ,
    coeFn_unitaryTranslation a (unitaryTranslation b ψ), hq] with x h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, LinearIsometryEquiv.trans_apply, h2, h3, sub_add_eq_sub_sub]
/-- Inverse of `unitaryTranslation a` is `unitaryTranslation (-a)`. -/
@[simp] theorem unitaryTranslation_symm {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    (unitaryTranslation a).symm = unitaryTranslation (-a) :=
  LinearIsometryEquiv.ext fun _ ↦ (LinearIsometryEquiv.symm_apply_eq _).mpr <| by
    rw [← LinearIsometryEquiv.trans_apply, ← unitaryTranslation_add, add_neg_cancel,
      unitaryTranslation_zero]
/-- Action $(\hat{U}(\mathbf{a})^\dagger\psi)(\mathbf{x}) = \psi(\mathbf{x}+\mathbf{a})$ a.e. -/
theorem coeFn_unitaryTranslation_symm {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑((unitaryTranslation a).symm ψ) =ᵐ[volume] fun x ↦ ψ (x + a) := by
  rw [unitaryTranslation_symm]
  exact (coeFn_unitaryTranslation (-a) ψ).mono fun x hx ↦ by simpa [sub_neg_eq_add] using hx
/-- Unitary adjointness on $L^2(\mathbb{R}^d, \mathbb{C})$. -/
theorem inner_unitaryTranslation_left {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (ψ φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪unitaryTranslation a ψ, φ⟫_ℂ = ⟪ψ, (unitaryTranslation a).symm φ⟫_ℂ :=
  (unitaryTranslation a).inner_map_eq_flip ψ φ
/-- Half-step factorization
$\hat{U}(\mathbf{s}/2) = \hat{U}(\mathbf{s}/2)^\dagger \hat{U}(\mathbf{s})$. -/
theorem unitaryTranslation_half_step {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    unitaryTranslation ((1 / 2 : ℝ) • s) =
      (unitaryTranslation s).trans (unitaryTranslation ((1 / 2 : ℝ) • s)).symm := by
  rw [unitaryTranslation_symm, ← unitaryTranslation_add]; congr 1
  ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Momentum-space phase intertwining of wavefunction translation by $\mathbf{a}$. -/
theorem integral_planeWave_translate {d : ℕ} (ħ : ℝ) (a p : EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    (∫ R, Complex.exp (-(Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * ψ (R - a)) =
      Complex.exp (-(Complex.I / ħ) * (⟪p, a⟫_ℝ : ℂ)) *
        ∫ R, Complex.exp (-(Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * ψ R := by
  rw [← (measurePreserving_add_right volume a).integral_comp
      (Homeomorph.addRight a).measurableEmbedding _, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun R ↦ ?_); dsimp only [Function.comp_apply]
  rw [add_sub_cancel_right, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
/-- Pointwise scalar-potential conjugation by translation $\mathbf{a}$. -/
theorem potential_conj_pointwise {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d)) (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (R : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ (V x : ℂ) * ψ (x - a)) (R + a) = (V (R + a) : ℂ) * ψ R := by simp
/-- Half-step scalar-potential conjugation shifting $V$ to `leftEndpoint R s`. -/
theorem potential_conj_halfStep {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (R : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ (V x : ℂ) * ψ (x - (1 / 2 : ℝ) • s)) (leftEndpoint R s) =
      (V (leftEndpoint R s) : ℂ) * ψ R := by
  simpa only [leftEndpoint_def] using potential_conj_pointwise V ((1 / 2 : ℝ) • s) ψ R
/-- $L^2(\mathbb{R}^d, \mathbb{C})$ conjugation of $V \in L^\infty$ by `unitaryTranslation`. -/
theorem potential_conj_Lp {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp (fun x ↦ (V x : ℂ)) (⊤ : ENNReal)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (a : EuclideanSpace ℝ (Fin d)) (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let Vc : Lp ℂ (⊤ : ENNReal) volume := hV.toLp _
    let Vshift : Lp ℂ (⊤ : ENNReal) volume :=
      (hV.comp_measurePreserving (measurePreserving_add_right volume a)).toLp _
    (unitaryTranslation a).symm (Vc • unitaryTranslation a ψ) = Vshift • ψ := by
  intro Vc Vshift; have hmp := measurePreserving_add_right (volume : Measure (Euc d)) a
  refine Lp.ext ?_; filter_upwards [coeFn_unitaryTranslation_symm a (Vc • unitaryTranslation a ψ),
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) Vc (unitaryTranslation a ψ)),
    hmp.quasiMeasurePreserving.ae_eq_comp hV.coeFn_toLp,
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_unitaryTranslation a ψ),
    Lp.coeFn_lpSMul (r := 2) Vshift ψ, (hV.comp_measurePreserving hmp).coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
  dsimp only [Function.comp_apply] at h2 h3 h4 h6
  rw [h1, h2, h5]; simp only [smul_eq_mul, Pi.mul_apply, Vc, Vshift]
  rw [h3, h4, add_sub_cancel_right, h6]
/-- Complex Laplacian on $\mathbb{C}$-valued functions. -/
def complexLaplacian {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (Δ (fun y ↦ (ψ y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (ψ y).im) x : ℂ)
theorem complexLaplacian_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : complexLaplacian ψ =
    fun x ↦ (Δ (fun y ↦ (ψ y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (ψ y).im) x : ℂ) := by rfl
@[simp, grind =] theorem complexLaplacian_apply {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : complexLaplacian ψ x =
      (Δ (fun y ↦ (ψ y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (ψ y).im) x : ℂ) := by rfl
/-- One-body Schrödinger action $-(\hbar^2/(2m))\Delta_{\mathbb{C}}\psi + V\psi$. -/
def schrodingerAction {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * complexLaplacian ψ x + (V x : ℂ) * ψ x
theorem schrodingerAction_def {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : schrodingerAction m ħ V ψ =
      fun x ↦ -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * complexLaplacian ψ x + (V x : ℂ) * ψ x := by rfl
@[simp, grind =] theorem schrodingerAction_apply {d : ℕ} (m ħ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : schrodingerAction m ħ V ψ x =
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * complexLaplacian ψ x + (V x : ℂ) * ψ x := by rfl
/-- Exact translation-conjugation identity for the one-body Schrödinger operator. -/
theorem schrodingerAction_conj {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (a R : EuclideanSpace ℝ (Fin d)) :
    schrodingerAction m ħ V (fun y ↦ ψ (y - a)) (R + a) =
      schrodingerAction m ħ (fun R' ↦ V (R' + a)) ψ R := by
  have hL : ∀ f : Euc d → ℝ, Δ (fun y ↦ f (y - a)) (R + a) = Δ f R := fun f ↦ by
    simpa [sub_eq_add_neg] using congrFun (TauCeti.laplacian_comp_add_right f (-a)) (R + a)
  simp only [schrodingerAction_apply, complexLaplacian_apply, add_sub_cancel_right]
  rw [hL (fun y ↦ (ψ y).re), hL (fun y ↦ (ψ y).im)]
/-- Half-step Schrödinger conjugation shifting $V$ to `leftEndpoint R s`. -/
theorem schrodingerAction_conj_halfStep {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (R s : EuclideanSpace ℝ (Fin d)) :
    schrodingerAction m ħ V (fun y ↦ ψ (y - (1 / 2 : ℝ) • s)) (R + (1 / 2 : ℝ) • s) =
      schrodingerAction m ħ (fun R' ↦ V (leftEndpoint R' s)) ψ R := by
  simpa only [leftEndpoint_def] using schrodingerAction_conj m ħ V ψ ((1 / 2 : ℝ) • s) R
/-- Wigner--Kirkwood Bloch ansatz $\tilde{u}(\mathbf{R},\mathbf{s},\mathbf{p};\beta)$. -/
def blochAnsatzU {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (wTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℂ → ℂ) (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  Complex.exp (-β * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ) -
    (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * wTilde R s p β
theorem blochAnsatzU_def {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (wTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℂ → ℂ) : blochAnsatzU m ħ V wTilde = fun R s p β ↦
      Complex.exp (-β * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ) -
        (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * wTilde R s p β := by rfl
@[simp, grind =] theorem blochAnsatzU_apply {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (wTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℂ → ℂ) (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochAnsatzU m ħ V wTilde R s p β = Complex.exp (-β * (classicalHamiltonian m V
      (leftEndpoint R s) p : ℂ) - (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * wTilde R s p β := by rfl
/-- Plane-wave phase cancellation in the momentum-space symmetric Bloch representation. -/
theorem integral_blochAnsatzU_phase_cancel {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (wTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℂ → ℂ) (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        (∫ p, Complex.exp (-(Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
          Complex.exp ((Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * blochAnsatzU m ħ V wTilde R s p β) =
      ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p, Complex.exp (-(Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
          Complex.exp (-β * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ)) *
          wTilde R s p β := by
  congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only
  rw [blochAnsatzU_apply, mul_assoc (Complex.exp _), mul_assoc (Complex.exp _),
    ← mul_assoc (Complex.exp ((Complex.I / ħ) * _)), ← Complex.exp_add, add_sub_cancel]
/-! ### 2. Exact Bloch Transport PDE, $\hbar$-Expansion, and IVP Uniqueness -/
private lemma hasDerivAt_ofReal (β : ℝ) : HasDerivAt (fun b : ℝ ↦ (b : ℂ)) 1 β := toℂ.hasDerivAt
private lemma complexLaplacian_eq_laplacian {d : ℕ} {ψ : Euc d → ℂ} {x : Euc d}
    (hψ : ContDiffAt ℝ 2 ψ x) : complexLaplacian ψ x = Δ ψ x := by
  rw [complexLaplacian_apply, show (fun y ↦ (ψ y).re) = Complex.reCLM ∘ ψ from rfl,
    show (fun y ↦ (ψ y).im) = Complex.imCLM ∘ ψ from rfl, hψ.laplacian_CLM_comp_left,
    hψ.laplacian_CLM_comp_left, mul_comm]; exact Complex.re_add_im (Δ ψ x)
private lemma fderiv_eval_hasFDerivAt {d : ℕ} {g : Euc d → ℂ} {x v : Euc d}
    (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (fun y ↦ fderiv ℝ g y v) ((fderiv ℝ (fderiv ℝ g) x).flip v) x :=
  ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x ((hg.fderiv_right (m := 1)
    le_rfl).differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv (by ext; simp)
private lemma laplacian_cexp_mul {d : ℕ} {Φ f : Euc d → ℂ} {x : Euc d}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hf : ContDiffAt ℝ 2 f x) :
    complexLaplacian (fun y ↦ Complex.exp (Φ y) * f y) x = Complex.exp (Φ x) *
      (complexLaplacian f x + 2 * ∑ i : Fin d, fderiv ℝ Φ x (stdVec i) * fderiv ℝ f x (stdVec i) +
        (complexLaplacian Φ x + ∑ i : Fin d, (fderiv ℝ Φ x (stdVec i)) ^ 2) * f x) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hprod : ContDiffAt ℝ 2 (fun y ↦ Complex.exp (Φ y) * f y) x :=
    (Complex.contDiff_exp.contDiffAt.comp x hΦ).mul hf
  have hlap : ∀ g : Euc d → ℂ, ContDiffAt ℝ 2 g x →
      complexLaplacian g x = ∑ i : Fin d, iteratedFDeriv ℝ 2 g x ![b i, b i] := fun g hg ↦ by
    rw [complexLaplacian_eq_laplacian hg,
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x]
  have hterm : ∀ i : Fin d, iteratedFDeriv ℝ 2 (fun y ↦ Complex.exp (Φ y) * f y) x ![b i, b i] =
      Complex.exp (Φ x) * (iteratedFDeriv ℝ 2 f x ![b i, b i] + 2 * (fderiv ℝ Φ x (stdVec i) *
        fderiv ℝ f x (stdVec i)) + (iteratedFDeriv ℝ 2 Φ x ![b i, b i] +
        (fderiv ℝ Φ x (stdVec i)) ^ 2) * f x) := fun i ↦ by
    let v := b i
    have hd_ev : (fun y ↦ fderiv ℝ (fun z ↦ Complex.exp (Φ z) * f z) y v) =ᶠ[𝓝 x]
        fun y ↦ Complex.exp (Φ y) * (fderiv ℝ Φ y v * f y + fderiv ℝ f y v) := by
      filter_upwards [(hΦ.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
        (hf.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero] with y hyΦ hyf
      have h1 : HasFDerivAt (fun z ↦ Complex.exp (Φ z) * f z) _ y :=
        hyΦ.hasFDerivAt.cexp.mul hyf.hasFDerivAt
      rw [h1.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hfull : HasFDerivAt (fun y ↦ Complex.exp (Φ y) * (fderiv ℝ Φ y v * f y +
        fderiv ℝ f y v)) _ x := (hΦ.differentiableAt two_ne_zero).hasFDerivAt.cexp.mul
      (((fderiv_eval_hasFDerivAt hΦ).mul (hf.differentiableAt two_ne_zero).hasFDerivAt).add
        (fderiv_eval_hasFDerivAt hf))
    have hlhs : iteratedFDeriv ℝ 2 (fun y ↦ Complex.exp (Φ y) * f y) x ![v, v] =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ Complex.exp (Φ z) * f z) y v) x v := by
      rw [iteratedFDeriv_two_apply]
      simpa using congrArg (fun L ↦ L v) (fderiv_eval_hasFDerivAt hprod).fderiv.symm
    rw [hlhs, hd_ev.fderiv_eq, hfull.fderiv, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp [v, b, stdVec, EuclideanSpace.basisFun_apply]; ring
  rw [hlap _ hprod, hlap f hf, hlap Φ hΦ]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib]
private lemma blochAnsatz_phase {d : ℕ} (m ħ : ℝ) {V : Euc d → ℝ} {R s p : Euc d} (β : ℝ)
    (hV : ContDiffAt ℝ 2 V (leftEndpoint R s)) :
    let Φ : Euc d → ℂ := fun R' ↦ -((β : ℂ)) *
      (classicalHamiltonian m V (leftEndpoint R' s) p : ℂ) - (Complex.I / ħ) * (⟪p, R'⟫_ℝ : ℂ)
    ContDiffAt ℝ 2 Φ R ∧ complexLaplacian Φ R = -(β : ℂ) * (Δ V (leftEndpoint R s) : ℂ) ∧
      (∀ v, fderiv ℝ Φ R v = -((β : ℂ)) * (⟪∇ V (leftEndpoint R s), v⟫_ℝ : ℂ) -
        (Complex.I / ħ) * (⟪p, v⟫_ℝ : ℂ)) := by
  intro Φ
  have hV_cd : ContDiffAt ℝ 2 (fun R' ↦ V (leftEndpoint R' s)) R :=
    hV.comp R (by simp_rw [leftEndpoint_def]; exact contDiffAt_id.add contDiffAt_const)
  have hcd : ContDiffAt ℝ 2 Φ R := by
    rw [show Φ = fun R' ↦ -((β : ℂ)) * (((‖p‖ ^ 2 / (2 * m) : ℝ) : ℂ) +
        (V (leftEndpoint R' s) : ℂ)) - (Complex.I / ħ) * (⟪p, R'⟫_ℝ : ℂ) from
      funext fun _ ↦ by simp [Φ, classicalHamiltonian_apply]]
    exact (contDiffAt_const.mul (contDiffAt_const.add
      (toℂ.contDiff.contDiffAt.comp R hV_cd))).sub (contDiffAt_const.mul
        (toℂ.contDiff.contDiffAt.comp R (toDual ℝ (Euc d) p).contDiff.contDiffAt))
  have hlap : complexLaplacian Φ R = -(β : ℂ) * (Δ V (leftEndpoint R s) : ℂ) := by
    let c₀ : Euc d → ℝ := fun _ ↦ -β * (‖p‖ ^ 2 / (2 * m))
    let L : Euc d →L[ℝ] ℝ := (-(1 / ħ)) • toDual ℝ (Euc d) p
    have hre : (fun R' ↦ (Φ R').re) = ((-β) • fun R' ↦ V (leftEndpoint R' s)) + c₀ :=
      funext fun _ ↦ by simp only [Φ, c₀, classicalHamiltonian_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_im, Complex.div_ofReal_re, Complex.I_re,
        Complex.div_ofReal_im, Complex.I_im, zero_div]; ring
    have him : (fun R' ↦ (Φ R').im) = L := funext fun _ ↦ by
      simp only [Φ, L, smul_apply, toDual_apply_apply, smul_eq_mul, Complex.sub_im,
        Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
        Complex.div_ofReal_re, Complex.I_re, Complex.div_ofReal_im, Complex.I_im, zero_div]; ring
    have hΔL : Δ (L : Euc d → ℝ) R = 0 := by
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (L : Euc d → ℝ) = fun _ ↦ L from
        funext fun _ ↦ L.hasFDerivAt.fderiv, fderiv_const_apply, map_zero]
    rw [complexLaplacian_apply, hre, ContDiffAt.laplacian_add
        (f₁ := (-β) • fun R' ↦ V (leftEndpoint R' s)) (f₂ := c₀) (hV_cd.const_smul (-β))
        contDiffAt_const, InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero,
      InnerProductSpace.laplacian_smul (-β) hV_cd, smul_eq_mul, laplacian_leftEndpoint_center hV,
      him, hΔL]; simp
  refine ⟨hcd, hlap, fun v ↦ ?_⟩
  have hV_s : HasFDerivAt (fun R' ↦ V (leftEndpoint R' s)) (fderiv ℝ V (leftEndpoint R s)) R := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hV.differentiableAt two_ne_zero).hasFDerivAt.comp R (hasFDerivAt_leftEndpoint_center R s)
  have hH_s : HasFDerivAt (fun R' ↦ (classicalHamiltonian m V (leftEndpoint R' s) p : ℂ))
      (toℂ.comp (fderiv ℝ V (leftEndpoint R s))) R := by
    rw [show (fun R' ↦ (classicalHamiltonian m V (leftEndpoint R' s) p : ℂ)) = fun R' ↦
        ((‖p‖ ^ 2 / (2 * m) : ℝ) : ℂ) + (V (leftEndpoint R' s) : ℂ) from
      funext fun _ ↦ by simp [classicalHamiltonian_apply]]
    exact (toℂ.hasFDerivAt.comp R hV_s).const_add _
  have hΦ : HasFDerivAt Φ _ R := (hH_s.const_mul (-(β : ℂ))).sub
    ((toℂ.hasFDerivAt.comp R (toDual ℝ (Euc d) p).hasFDerivAt).const_mul (Complex.I / ħ))
  rw [hΦ.fderiv]; simp [inner_gradient_left]
private lemma phase_sums {d : ℕ} (ħ β : ℝ) {g w : Euc d} {L Dw : Euc d →L[ℝ] ℂ}
    (hL : ∀ v, L v = -((β : ℂ)) * (⟪g, v⟫_ℝ : ℂ) - (Complex.I / ħ) * (⟪w, v⟫_ℝ : ℂ)) :
    (∑ i : Fin d, (L (stdVec i)) ^ 2) = (β : ℂ) ^ 2 * ((‖g‖ ^ 2 : ℝ) : ℂ) +
        (2 * Complex.I * β / ħ) * (⟪w, g⟫_ℝ : ℂ) - ((‖w‖ ^ 2 : ℝ) : ℂ) / (ħ : ℂ) ^ 2 ∧
      (∑ i : Fin d, L (stdVec i) * Dw (stdVec i)) = -(β : ℂ) * Dw g - (Complex.I / ħ) * Dw w := by
  have hnorm : ∀ u : Euc d, (∑ i : Fin d, (((u i) ^ 2 : ℝ) : ℂ)) = ((‖u‖ ^ 2 : ℝ) : ℂ) :=
    fun u ↦ by norm_cast; simp [EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hinner : (∑ i : Fin d, ((w i * g i : ℝ) : ℂ)) = (⟪w, g⟫_ℝ : ℂ) := by
    rw [← Complex.ofReal_sum]; congr 1; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hDw : ∀ u : Euc d, Dw u = ∑ i : Fin d, (u i : ℂ) * Dw (stdVec i) := fun u ↦ by
    conv_lhs => rw [show u = ∑ i : Fin d, (u i) • stdVec i by
      ext k; simp [stdVec, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, Complex.real_smul]
  have hsq : ∀ i : Fin d, (L (stdVec i)) ^ 2 = (β : ℂ) ^ 2 * (((g i) ^ 2 : ℝ) : ℂ) +
      (2 * Complex.I * β / ħ) * ((w i * g i : ℝ) : ℂ) -
      (((w i) ^ 2 : ℝ) : ℂ) / (ħ : ℂ) ^ 2 := fun i ↦ by
    rw [hL]; simp only [stdVec, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  refine ⟨?_, ?_⟩
  · simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, hnorm g, hnorm w, hinner]
  · rw [hDw g, hDw w, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hL]
    simp only [stdVec, EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring
/-- Exact $C^2$ Bloch PDE transport identity factoring out the plane-wave exponential. -/
theorem blochAnsatzU_pde_residual {d : ℕ} {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {R s p : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hV : ContDiffAt ℝ 2 V (leftEndpoint R s))
    (hw_β : DifferentiableAt ℝ (w R) β) (hw_R : ContDiffAt ℝ 2 (fun R' ↦ w R' β) R) :
    deriv (fun b : ℝ ↦ blochAnsatzU m ħ V (fun R' _ _ z ↦ w R' z.re) R s p (b : ℂ)) β +
        schrodingerAction m ħ (fun R' ↦ V (leftEndpoint R' s))
          (fun R' ↦ blochAnsatzU m ħ V (fun R'' _ _ z ↦ w R'' z.re) R' s p (β : ℂ)) R =
      Complex.exp (-((β : ℂ)) * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ) -
          (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) *
        (deriv (w R) β +
          ħ * (-(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) * w R β +
            (Complex.I / m) * fderiv ℝ (fun R' ↦ w R' β) R p) +
          ħ ^ 2 * ((-(β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
              (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ)) * w R β +
            (β / m) * fderiv ℝ (fun R' ↦ w R' β) R (∇ V (leftEndpoint R s)) -
            (1 / (2 * m)) * complexLaplacian (fun R' ↦ w R' β) R)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  let x := leftEndpoint R s; let Hcl : ℂ := (classicalHamiltonian m V x p : ℂ)
  let Φ : Euc d → ℂ := fun R' ↦ -((β : ℂ)) *
    (classicalHamiltonian m V (leftEndpoint R' s) p : ℂ) - (Complex.I / ħ) * (⟪p, R'⟫_ℝ : ℂ)
  have ⟨hΦ_cd, hlap_Φ, hDf⟩ := blochAnsatz_phase m ħ β hV (R := R) (p := p)
  have ⟨hsum_sq, hsum_cross⟩ := phase_sums ħ β (Dw := fderiv ℝ (fun R' ↦ w R' β) R) hDf
  have hmul : HasDerivAt
      (fun b : ℝ ↦ Complex.exp (-Hcl * (b : ℂ) - (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * w R b)
      (Complex.exp (-Hcl * (β : ℂ) - (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * (-Hcl) * w R β +
        Complex.exp (-Hcl * (β : ℂ) - (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * deriv (w R) β) β :=
    ((((hasDerivAt_ofReal β).const_mul (-Hcl)).sub_const
      ((Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ))).congr_deriv (mul_one _)).cexp.mul hw_β.hasDerivAt
  rw [show (fun b : ℝ ↦ blochAnsatzU m ħ V (fun R' _ _ z ↦ w R' z.re) R s p (b : ℂ)) =
      fun b : ℝ ↦ Complex.exp (-Hcl * (b : ℂ) - (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) * w R b from
    funext fun _ ↦ by simp only [blochAnsatzU_apply, Hcl, x]; congr 2; ring, hmul.deriv,
    show (fun R' ↦ blochAnsatzU m ħ V (fun R'' _ _ z ↦ w R'' z.re) R' s p (β : ℂ)) =
      fun R' ↦ Complex.exp (Φ R') * w R' β from funext fun _ ↦ by simp [blochAnsatzU_apply, Φ],
    schrodingerAction_apply, laplacian_cexp_mul hΦ_cd hw_R, hlap_Φ, hsum_sq, hsum_cross]
  dsimp only [Φ, Hcl, x]; rw [classicalHamiltonian_apply]; push_cast; field_simp [hm0, hħ0]; ring
/-- Exact $O(\hbar)$ bracket of the Bloch transport equation. -/
def blochBracket1 {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (R s p : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℂ :=
  -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) + deriv (w1 R) β
theorem blochBracket1_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : blochBracket1 m V w1 = fun R s p β ↦
      -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) + deriv (w1 R) β := by rfl
@[simp, grind =] theorem blochBracket1_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (R s p : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    blochBracket1 m V w1 R s p β =
      -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) + deriv (w1 R) β := by rfl
/-- Exact $O(\hbar^2)$ bracket of the Bloch transport equation. -/
def blochBracket2 {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 w2 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (R s p : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℂ :=
  -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) * w1 R β -
    (β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
    (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
    (Complex.I / m) * fderiv ℝ (fun R' ↦ w1 R' β) R p + deriv (w2 R) β
theorem blochBracket2_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 w2 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    blochBracket2 m V w1 w2 = fun R s p β ↦ -(Complex.I * β / m) *
      (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) * w1 R β - (β ^ 2 / (2 * m)) *
      ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) + (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
      (Complex.I / m) * fderiv ℝ (fun R' ↦ w1 R' β) R p + deriv (w2 R) β := by rfl
@[simp, grind =] theorem blochBracket2_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 w2 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (R s p : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    blochBracket2 m V w1 w2 R s p β = -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) *
        w1 R β - (β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
      (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
      (Complex.I / m) * fderiv ℝ (fun R' ↦ w1 R' β) R p + deriv (w2 R) β := by rfl
/-- Exact $\hbar$-graded Bloch PDE residual for $w = 1 + \hbar w_1 + \hbar^2 w_2$. -/
theorem blochAnsatzU_hbar_expansion {d : ℕ} {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {w1 w2 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {R s p : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hV : ContDiffAt ℝ 2 V (leftEndpoint R s))
    (hw1_β : DifferentiableAt ℝ (w1 R) β) (hw2_β : DifferentiableAt ℝ (w2 R) β)
    (hw1_R : ContDiffAt ℝ 2 (fun R' ↦ w1 R' β) R) (hw2_R : ContDiffAt ℝ 2 (fun R' ↦ w2 R' β) R)
    (hb1 : blochBracket1 m V w1 R s p β = 0) (hb2 : blochBracket2 m V w1 w2 R s p β = 0) :
    let w : EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun R' b ↦ 1 + ħ * w1 R' b + ħ ^ 2 * w2 R' b
    deriv (fun b : ℝ ↦ blochAnsatzU m ħ V (fun R' _ _ z ↦ w R' z.re) R s p (b : ℂ)) β +
        schrodingerAction m ħ (fun R' ↦ V (leftEndpoint R' s))
          (fun R' ↦ blochAnsatzU m ħ V (fun R'' _ _ z ↦ w R'' z.re) R' s p (β : ℂ)) R =
      Complex.exp (-((β : ℂ)) * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ) -
          (Complex.I / ħ) * (⟪p, R⟫_ℝ : ℂ)) *
        ((ħ : ℂ) ^ 3 * ((-(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) * w2 R β +
              (Complex.I / m) * fderiv ℝ (fun R' ↦ w2 R' β) R p) +
            ((-(β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
                (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ)) * w1 R β +
              (β / m) * fderiv ℝ (fun R' ↦ w1 R' β) R (∇ V (leftEndpoint R s)) -
              (1 / (2 * m)) * complexLaplacian (fun R' ↦ w1 R' β) R)) +
          (ħ : ℂ) ^ 4 * ((-(β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
              (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ)) * w2 R β +
            (β / m) * fderiv ℝ (fun R' ↦ w2 R' β) R (∇ V (leftEndpoint R s)) -
            (1 / (2 * m)) * complexLaplacian (fun R' ↦ w2 R' β) R)) := by
  intro w
  have hw_β := ((differentiableAt_const (1 : ℂ)).add (hw1_β.const_mul (ħ : ℂ))).add
    (hw2_β.const_mul ((ħ : ℂ) ^ 2))
  have hw_R : ContDiffAt ℝ 2 (fun R' ↦ w R' β) R :=
    (contDiffAt_const.add (contDiffAt_const.mul hw1_R)).add (contDiffAt_const.mul hw2_R)
  have hd_w : HasDerivAt (w R) _ β := ((hasDerivAt_const β (1 : ℂ)).add
    (hw1_β.hasDerivAt.const_mul (ħ : ℂ))).add (hw2_β.hasDerivAt.const_mul ((ħ : ℂ) ^ 2))
  have hfderiv_w : ∀ v, fderiv ℝ (fun R' ↦ w R' β) R v = (ħ : ℂ) * fderiv ℝ (fun R' ↦ w1 R' β) R v
      + (ħ : ℂ) ^ 2 * fderiv ℝ (fun R' ↦ w2 R' β) R v := fun v ↦ by
    have h1 : HasFDerivAt (fun R' ↦ w R' β) _ R := ((hasFDerivAt_const (1 : ℂ) R).add
      ((hw1_R.differentiableAt two_ne_zero).hasFDerivAt.const_mul (ħ : ℂ))).add
      ((hw2_R.differentiableAt two_ne_zero).hasFDerivAt.const_mul ((ħ : ℂ) ^ 2))
    rw [h1.fderiv]; simp
  have hlap_w : complexLaplacian (fun R' ↦ w R' β) R = (ħ : ℂ) * complexLaplacian
      (fun R' ↦ w1 R' β) R + (ħ : ℂ) ^ 2 * complexLaplacian (fun R' ↦ w2 R' β) R := by
    rw [complexLaplacian_eq_laplacian hw_R, complexLaplacian_eq_laplacian hw1_R,
      complexLaplacian_eq_laplacian hw2_R, show (fun R' ↦ w R' β) =
        ((fun _ ↦ (1 : ℂ)) + (ħ : ℂ) • fun R' ↦ w1 R' β) + ((ħ : ℂ) ^ 2) • fun R' ↦ w2 R' β from
        funext fun _ ↦ by simp [w, smul_eq_mul],
      ContDiffAt.laplacian_add (f₁ := (fun _ ↦ (1 : ℂ)) + (ħ : ℂ) • fun R' ↦ w1 R' β)
        (f₂ := ((ħ : ℂ) ^ 2) • fun R' ↦ w2 R' β)
        (contDiffAt_const.add (hw1_R.const_smul (ħ : ℂ))) (hw2_R.const_smul ((ħ : ℂ) ^ 2)),
      ContDiffAt.laplacian_add (f₁ := fun _ ↦ (1 : ℂ)) (f₂ := (ħ : ℂ) • fun R' ↦ w1 R' β)
        contDiffAt_const (hw1_R.const_smul (ħ : ℂ)),
      InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add,
      InnerProductSpace.laplacian_smul (ħ : ℂ) hw1_R,
      InnerProductSpace.laplacian_smul ((ħ : ℂ) ^ 2) hw2_R]; simp [smul_eq_mul]
  rw [blochAnsatzU_pde_residual hm hħ hV hw_β hw_R]; congr 1
  rw [hd_w.deriv, zero_add, hfderiv_w p, hfderiv_w (∇ V (leftEndpoint R s)), hlap_w]; simp only [w]
  rw [blochBracket1_apply] at hb1; rw [blochBracket2_apply] at hb2
  linear_combination (ħ : ℂ) * hb1 + (ħ : ℂ) ^ 2 * hb2
/-- First-order symmetric Bloch transport weight $\tilde{w}_1$. -/
def wkTildeW1 {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  (Complex.I * β ^ 2 / (2 * m)) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ)
theorem wkTildeW1_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : wkTildeW1 m V =
    fun R s p β ↦ (Complex.I * β ^ 2 / (2 * m)) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) := by rfl
@[simp, grind =] theorem wkTildeW1_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : wkTildeW1 m V R s p β =
      (Complex.I * β ^ 2 / (2 * m)) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) := by rfl
/-- Second-order symmetric Bloch transport weight $\tilde{w}_2$. -/
def wkTildeW2 {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  wkWeight2 m V (leftEndpoint R s) p β
theorem wkTildeW2_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkTildeW2 m V = fun R s p β ↦ wkWeight2 m V (leftEndpoint R s) p β := by rfl
@[simp, grind =] theorem wkTildeW2_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkTildeW2 m V R s p β = wkWeight2 m V (leftEndpoint R s) p β := by rfl
private lemma eq_of_ode_ivp {u v : ℝ → ℂ} {C : ℝ → ℂ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hu_eq : ∀ b, C b + deriv u b = 0)
    (hv_eq : ∀ b, C b + deriv v b = 0) (β : ℝ) : u β = v β := by
  have hd : ∀ b, deriv (fun t ↦ u t - v t) b = 0 := fun b ↦ by
    have hs : HasDerivAt (fun t ↦ u t - v t) _ b := (hu b).hasDerivAt.sub (hv b).hasDerivAt
    rw [hs.deriv, (hu b).hasDerivAt.deriv, (hv b).hasDerivAt.deriv]
    linear_combination hu_eq b - hv_eq b
  exact sub_eq_zero.mp ((is_const_of_deriv_eq_zero (hu.sub hv) hd β 0).trans (by simp [hu0, hv0]))
private lemma hasDerivAt_wkTildeW1 {d : ℕ} {m : ℝ} (hm : m ≠ 0) (V : Euc d → ℝ) (R s p : Euc d)
    (β : ℝ) : HasDerivAt (fun b : ℝ ↦ wkTildeW1 m V R s p (b : ℂ))
      ((Complex.I * (β : ℂ) / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ)) β := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [show (fun b : ℝ ↦ wkTildeW1 m V R s p (b : ℂ)) = fun b : ℝ ↦
    ((Complex.I / (2 * m)) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ)) * (b : ℂ) ^ 2 from
    funext fun _ ↦ by simp only [wkTildeW1_apply]; ring]
  exact (((hasDerivAt_ofReal β).pow 2).const_mul _).congr_deriv (by push_cast; field_simp [hm0])
/-- Existence of the first-order transport solution `wkTildeW1`. -/
theorem blochBracket1_wkTildeW1 {d : ℕ} {m : ℝ} (hm : m ≠ 0) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℝ) : wkTildeW1 m V R s p 0 = 0 ∧
      blochBracket1 m V (fun R' b ↦ wkTildeW1 m V R' s p (b : ℂ)) R s p β = 0 :=
  ⟨by simp, by rw [blochBracket1_apply, (hasDerivAt_wkTildeW1 hm V R s p β).deriv]; ring⟩
/-- IVP uniqueness for the first-order Bloch transport equation. -/
theorem eq_wkTildeW1_of_blochBracket1_eq_zero {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s p : EuclideanSpace ℝ (Fin d)) {f : ℝ → ℂ}
    (hf_diff : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hf_ode : ∀ β : ℝ, blochBracket1 m V (fun _ b ↦ f b) R s p β = 0) (β : ℝ) :
    f β = wkTildeW1 m V R s p (β : ℂ) :=
  eq_of_ode_ivp hf_diff (fun b ↦ (hasDerivAt_wkTildeW1 hm V R s p b).differentiableAt) hf0
    (by simp) (fun b ↦ by simpa only [blochBracket1_apply] using hf_ode b)
    (fun b ↦ by simpa only [blochBracket1_apply] using (blochBracket1_wkTildeW1 hm V R s p b).2) β
private lemma fderiv_wkTildeW1_apply {d : ℕ} (m : ℝ) {V : Euc d → ℝ} {R s p : Euc d} (β : ℝ)
    (hV : ContDiffAt ℝ 2 V (leftEndpoint R s)) :
    fderiv ℝ (fun R' ↦ wkTildeW1 m V R' s p (β : ℂ)) R p =
      (Complex.I * (β : ℂ) ^ 2 / (2 * m)) * (directionalHessian V (leftEndpoint R s) p : ℂ) := by
  have hgrad_shift : HasFDerivAt (fun R' ↦ ∇ V (leftEndpoint R' s))
      (fderiv ℝ (∇ V) (leftEndpoint R s)) R := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      ((hV.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp R
        (hasFDerivAt_leftEndpoint_center R s)
  have hfull : HasFDerivAt (fun R' ↦
      (Complex.I * (β : ℂ) ^ 2 / (2 * m)) * (⟪p, ∇ V (leftEndpoint R' s)⟫_ℝ : ℂ)) _ R :=
    (toℂ.hasFDerivAt.comp R ((toDual ℝ (Euc d) p).hasFDerivAt.comp R hgrad_shift)).const_mul _
  rw [show (fun R' ↦ wkTildeW1 m V R' s p (β : ℂ)) = _ from funext fun _ ↦ wkTildeW1_apply ..,
    hfull.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    toDual_apply_apply, smul_eq_mul]
  rw [real_inner_comm (y := p), inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hV p p,
    directionalHessian_apply]
private lemma hasDerivAt_wkTildeW2 {d : ℕ} {m : ℝ} (hm : m ≠ 0) (V : Euc d → ℝ) (R s p : Euc d)
    (β : ℝ) : let x := leftEndpoint R s
    HasDerivAt (fun b : ℝ ↦ wkTildeW2 m V R s p (b : ℂ))
      (-((β : ℂ) / (2 * m)) * (Δ V x : ℂ) + ((β : ℂ) ^ 2 / (2 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
        ((β : ℂ) ^ 2 / (2 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ) -
        ((β : ℂ) ^ 3 / (2 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2) β := by
  intro x; have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  let c1 : ℂ := -(1 / (4 * (m : ℂ))) * (Δ V x : ℂ)
  let c2 : ℂ := (1 / (6 * (m : ℂ))) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
    (1 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ)
  let c3 : ℂ := (1 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2
  rw [show (fun b : ℝ ↦ wkTildeW2 m V R s p (b : ℂ)) =
    fun b : ℝ ↦ c1 * (b : ℂ) ^ 2 + c2 * (b : ℂ) ^ 3 - c3 * (b : ℂ) ^ 4 from funext fun _ ↦ by
      simp only [wkTildeW2_apply, wkWeight2_apply, c1, c2, c3, x]; ring]
  exact (((((hasDerivAt_ofReal β).pow 2).const_mul c1).add
    (((hasDerivAt_ofReal β).pow 3).const_mul c2)).sub
    (((hasDerivAt_ofReal β).pow 4).const_mul c3)).congr_deriv
    (by dsimp only [c1, c2, c3]; push_cast; field_simp [hm0]; ring)
/-- Existence of the second-order transport solution `wkTildeW2`. -/
theorem blochBracket2_wkTildeW2 {d : ℕ} {m : ℝ} (hm : m ≠ 0) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R s p : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 2 V (leftEndpoint R s)) (β : ℝ) :
    wkTildeW2 m V R s p 0 = 0 ∧
      blochBracket2 m V (fun R' b ↦ wkTildeW1 m V R' s p (b : ℂ))
        (fun R' b ↦ wkTildeW2 m V R' s p (b : ℂ)) R s p β = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  refine ⟨by simp, ?_⟩
  rw [blochBracket2_apply, fderiv_wkTildeW1_apply m β hV, wkTildeW1_apply,
    (hasDerivAt_wkTildeW2 hm V R s p β).deriv]; field_simp [hm0]; ring_nf; rw [Complex.I_sq]; ring
/-- IVP uniqueness for the second-order Bloch transport equation. -/
theorem eq_wkTildeW2_of_blochBracket2_eq_zero {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s p : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V (leftEndpoint R s)) {g : ℝ → ℂ} (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 = 0) (hg_ode : ∀ β : ℝ,
      blochBracket2 m V (fun R' b ↦ wkTildeW1 m V R' s p (b : ℂ)) (fun _ b ↦ g b) R s p β = 0)
    (β : ℝ) : g β = wkTildeW2 m V R s p (β : ℂ) :=
  eq_of_ode_ivp hg_diff (fun b ↦ (hasDerivAt_wkTildeW2 hm V R s p b).differentiableAt) hg0
    (by simp) (fun b ↦ by simpa only [blochBracket2_apply] using hg_ode b) (fun b ↦ by
      simpa only [blochBracket2_apply] using (blochBracket2_wkTildeW2 (p := p) hm hV b).2) β
/-- Variant second-order transport bracket with $(\mathrm{i}/\hbar)$ and $w_2$. -/
def blochBracket2Printed {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 w2 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (R s p : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℂ :=
  -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) * w1 R β -
    (β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
    (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
    (Complex.I / ħ) * fderiv ℝ (fun R' ↦ w1 R' β) R p + w2 R β
theorem blochBracket2Printed_def {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (w1 w2 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : blochBracket2Printed m ħ V w1 w2 = fun R s p β ↦
      -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) * w1 R β -
        (β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
        (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
        (Complex.I / ħ) * fderiv ℝ (fun R' ↦ w1 R' β) R p + w2 R β := by rfl
@[simp, grind =] theorem blochBracket2Printed_apply {d : ℕ} (m ħ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (w1 w2 : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℝ) : blochBracket2Printed m ħ V w1 w2 R s p β =
      -(Complex.I * β / m) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) * w1 R β -
        (β ^ 2 / (2 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
        (β / (2 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
        (Complex.I / ħ) * fderiv ℝ (fun R' ↦ w1 R' β) R p + w2 R β := by rfl
/-- Variant second-order Bloch weight carrying
$-(\beta^3/(4m))\Delta V(\mathbf{R}+\mathbf{s}/2)$. -/
def wkTildeW2Printed {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  -(β ^ 3 / (4 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
    (β ^ 3 / (6 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
    (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V (leftEndpoint R s) p : ℂ) -
    (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) ^ 2
theorem wkTildeW2Printed_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkTildeW2Printed m V = fun R s p β ↦ -(β ^ 3 / (4 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
      (β ^ 3 / (6 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
      (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V (leftEndpoint R s) p : ℂ) -
      (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) ^ 2 := by rfl
@[simp, grind =] theorem wkTildeW2Printed_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : wkTildeW2Printed m V R s p β =
      -(β ^ 3 / (4 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
        (β ^ 3 / (6 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) +
        (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V (leftEndpoint R s) p : ℂ) -
        (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V (leftEndpoint R s)⟫_ℝ : ℂ) ^ 2 := by rfl
private lemma harmonic1D_derivs (x : Euc 1) :
    let V : Euc 1 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    ContDiff ℝ ∞ V ∧ ∇ V x = x ∧ Δ V x = 1 ∧ ∀ v : Euc 1, directionalHessian V x v = ‖v‖ ^ 2 := by
  intro V; have hs : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hg : ∀ y : Euc 1, ∇ V y = y := fun y ↦ by
    simpa [V] using TauCeti.gradient_mul_norm_sq_add (E := Euc 1) (1 : ℝ) 0 y
  refine ⟨hs, hg x, ?_, fun v ↦ ?_⟩
  · rw [show V = (1 / 2 : ℝ) • fun y : Euc 1 ↦ ‖y‖ ^ 2 from funext fun _ ↦ by simp [V],
      InnerProductSpace.laplacian_smul (1 / 2 : ℝ) (contDiff_norm_sq ℝ).contDiffAt,
      TauCeti.laplacian_norm_sq]; simp
  · rw [← inner_gradient_inner_gradient_const_eq_directionalHessian
        (hs.contDiffAt.of_le (by simp)) v,
      show (fun y ↦ ⟪∇ V y, v⟫_ℝ) = (toDual ℝ (Euc 1) v : Euc 1 → ℝ) from funext fun y ↦ by
        rw [hg y, real_inner_comm]; rfl,
      inner_gradient_left, (toDual ℝ (Euc 1) v).hasFDerivAt.fderiv, toDual_apply_apply,
      real_inner_self_eq_norm_sq]
/-- Non-vanishing of `blochBracket2Printed` on `(wkTildeW1, wkTildeW2)` for $V(x) = x_0^2 / 2$. -/
theorem exists_blochBracket2Printed_ne_zero :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → ℝ) (m ħ β : ℝ) (R s p : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ∞ V ∧ 0 < m ∧ 0 < ħ ∧ 0 < β ∧
        blochBracket2Printed m ħ V (fun R' b ↦ wkTildeW1 m V R' s p (b : ℂ))
          (fun R' b ↦ wkTildeW2 m V R' s p (b : ℂ)) R s p β ≠ 0 := by
  let V : Euc 1 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2; let e : Euc 1 := stdVec 0
  have ⟨hsmooth, hgrad0, hlap0, hhess0⟩ := harmonic1D_derivs 0
  refine ⟨V, 2, 1, 1, 0, 0, e, hsmooth, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [blochBracket2Printed_apply, fderiv_wkTildeW1_apply 2 1 (hsmooth.contDiffAt.of_le (by simp)),
    wkTildeW1_apply, wkTildeW2_apply, wkWeight2_apply, leftEndpoint_zero_right, hgrad0, hlap0,
    hhess0 e, show ‖e‖ = 1 by simp [e, stdVec]]
  simp only [inner_zero_right, norm_zero, Complex.ofReal_zero, Complex.ofReal_one, one_pow,
    mul_zero, zero_sub, div_one]
  intro h; have hre := congrArg Complex.re h; norm_num [Complex.I_sq] at hre
/-- Non-vanishing of `blochBracket2` on `(wkTildeW1, wkTildeW2Printed)` for $V(x) = x_0^2 / 2$. -/
theorem exists_blochBracket2_printed_ne_zero :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → ℝ) (m β : ℝ) (R s p : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ∞ V ∧ 0 < m ∧ 0 < β ∧
        blochBracket2 m V (fun R' b ↦ wkTildeW1 m V R' s p (b : ℂ))
          (fun R' b ↦ wkTildeW2Printed m V R' s p (b : ℂ)) R s p β ≠ 0 := by
  let V : Euc 1 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have ⟨hsmooth, hgrad0, hlap0, hhess0⟩ := harmonic1D_derivs 0
  refine ⟨V, 1, 1, 0, 0, 0, hsmooth, by norm_num, by norm_num, ?_⟩
  rw [blochBracket2_apply, fderiv_wkTildeW1_apply 1 1 (hsmooth.contDiffAt.of_le (by simp)),
    wkTildeW1_apply, leftEndpoint_zero_right, hgrad0, hlap0, hhess0 0]
  have hd : HasDerivAt (fun b : ℝ ↦ wkTildeW2Printed 1 V 0 0 0 (b : ℂ)) (-(3 / 4 : ℂ)) 1 := by
    rw [show (fun b : ℝ ↦ wkTildeW2Printed 1 V 0 0 0 (b : ℂ)) =
        fun b : ℝ ↦ -(1 / 4 : ℂ) * (b : ℂ) ^ 3 from funext fun _ ↦ by
      rw [wkTildeW2Printed_apply, leftEndpoint_zero_right, hgrad0, hlap0, hhess0 0]; simp; ring]
    exact (((hasDerivAt_ofReal 1).pow 3).const_mul (-(1 / 4 : ℂ))).congr_deriv (by norm_num)
  rw [hd.deriv]; simp only [inner_zero_left, norm_zero, Complex.ofReal_zero, Complex.ofReal_one,
    one_pow, mul_zero, zero_sub]; norm_num
/-! ### 3. Momentum Reflection, Gaussian Bloch Evaluations, and Symmetric WKODM = GVODM -/
/-- Reflecting $\mathbf{p} \mapsto -\mathbf{p}$ sends `wkTildeW1` to `wkWeight1`. -/
theorem wkTildeW1_neg_momentum {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkTildeW1 m V R s (-p) β = wkWeight1 m V (leftEndpoint R s) p β := by
  simp only [wkTildeW1_apply, wkWeight1_apply, inner_neg_left, Complex.ofReal_neg]; ring
/-- Reflecting $\mathbf{p} \mapsto -\mathbf{p}$ sends `wkTildeW2` to `wkWeight2`. -/
theorem wkTildeW2_neg_momentum {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkTildeW2 m V R s (-p) β = wkWeight2 m V (leftEndpoint R s) p β := by
  simp only [wkTildeW2_apply, wkWeight2_apply, directionalHessian_neg_right, inner_neg_left,
    Complex.ofReal_neg, neg_sq]
private lemma cexp_neg_beta_Hcl_add_phase {d : ℕ} (m ħ : ℝ) (V : Euc d → ℝ) (x s p : Euc d)
    (β : ℂ) : Complex.exp (-β * (V x : ℂ)) * freeMomentumGaussian m ħ β s p =
      Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
        (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) := by
  rw [freeMomentumGaussian_apply, ← Complex.exp_add]; congr 1
  rw [classicalHamiltonian_apply]; push_cast; ring
private lemma integral_neg_phase_weight {d : ℕ} (m ħ : ℝ) (V : Euc d → ℝ) (x s : Euc d) (β c : ℂ)
    (F : Euc d → ℂ) : (∫ p, Complex.exp (-(Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
        Complex.exp (-β * (classicalHamiltonian m V x p : ℂ)) * (c * F p)) =
      c * ∫ p, Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
        (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * F (-p) := by
  rw [show (∫ p, Complex.exp (-(Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) *
        Complex.exp (-β * (classicalHamiltonian m V x p : ℂ)) * (c * F p)) =
      ∫ p, (c * Complex.exp (-β * (V x : ℂ)) * F p) *
        Complex.exp (-β * ((‖p‖ : ℂ) ^ 2 / (2 * m)) - (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) from
      integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only []
        rw [mul_comm _ (c * F p), ← mul_assoc, mul_assoc (c * F p), ← Complex.exp_add,
          classicalHamiltonian_apply]; push_cast
        rw [show -(Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ) +
          (-β * ((‖p‖ : ℂ) ^ 2 / (2 * (m : ℂ)) + (V x : ℂ))) = -β * (V x : ℂ) +
          (-β * ((‖p‖ : ℂ) ^ 2 / (2 * (m : ℂ))) - (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) by ring,
          Complex.exp_add]; ring),
    integral_mul_freeMomentumGaussian_neg _ m ħ β s, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    dsimp only; rw [← cexp_neg_beta_Hcl_add_phase]; ring)
/-- Momentum reflection identifies the zeroth-order Bloch integral with `wkBlochC0Symm`. -/
theorem wkBlochC0Symm_eq_neg_phase_integral {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) * (∫ p, Complex.exp (-(Complex.I / ħ) *
      (⟪p, s⟫_ℝ : ℂ)) * Complex.exp (-β * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ))) =
      wkBlochC0Symm g m ħ V R s β := by
  rw [wkBlochC0Symm_apply, blochC0_apply]; congr 1
  simpa using integral_neg_phase_weight m ħ V (leftEndpoint R s) s β 1 (fun _ ↦ 1)
/-- Momentum reflection identifies the first-order Bloch integral with `wkBlochC1Symm`. -/
theorem wkBlochC1Symm_eq_neg_phase_integral {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) * (∫ p, Complex.exp (-(Complex.I / ħ) *
        (⟪p, s⟫_ℝ : ℂ)) * Complex.exp (-β * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ)) *
        ((ħ : ℂ) * wkTildeW1 m V R s p β)) = wkBlochC1Symm g m ħ V R s β := by
  rw [wkBlochC1Symm_apply, blochC1_apply, integral_neg_phase_weight]
  simp_rw [wkTildeW1_neg_momentum]; push_cast; ring
/-- Momentum reflection identifies the second-order Bloch integral with `wkBlochC2Symm`. -/
theorem wkBlochC2Symm_eq_neg_phase_integral {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    ((g / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) * (∫ p, Complex.exp (-(Complex.I / ħ) *
        (⟪p, s⟫_ℝ : ℂ)) * Complex.exp (-β * (classicalHamiltonian m V (leftEndpoint R s) p : ℂ)) *
        ((ħ : ℂ) ^ 2 * wkTildeW2 m V R s p β)) = wkBlochC2Symm g m ħ V R s β := by
  rw [wkBlochC2Symm_apply, blochC2_apply, integral_neg_phase_weight]
  simp_rw [wkTildeW2_neg_momentum]; push_cast; ring
/-- Variant first-order symmetric Bloch expression with extra factor
$-(\mathrm{i}\beta^2/(2m))$. -/
def wkBlochC1SymmPrinted {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  -(Complex.I * β ^ 2 / (2 * m)) * wkBlochC1Symm g m ħ V R s β
theorem wkBlochC1SymmPrinted_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkBlochC1SymmPrinted g m ħ V =
      fun R s β ↦ -(Complex.I * β ^ 2 / (2 * m)) * wkBlochC1Symm g m ħ V R s β := by rfl
@[simp, grind =] theorem wkBlochC1SymmPrinted_apply {d : ℕ} (g m ħ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkBlochC1SymmPrinted g m ħ V R s β =
      -(Complex.I * β ^ 2 / (2 * m)) * wkBlochC1Symm g m ħ V R s β := by rfl
/-- Closed-form Gaussian evaluation of `wkBlochC0Symm`. -/
theorem wkBlochC0Symm_eq_gaussian {d : ℕ} {g m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (hβ : 0 < β.re) (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    wkBlochC0Symm g m ħ V R s β =
      (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) := by
  rw [wkBlochC0Symm_apply, blochC0_apply, show (∫ p, Complex.exp (-β * (classicalHamiltonian m V
      (leftEndpoint R s) p : ℂ) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ))) =
      Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) * ∫ p, freeMomentumGaussian m ħ β s p from by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p ↦
      (cexp_neg_beta_Hcl_add_phase m ħ V (leftEndpoint R s) s p β).symm),
    ← integral_freeMomentumGaussian hm hħ hβ s]; push_cast; ring
/-- Closed-form Gaussian evaluation of `wkBlochC1Symm`. -/
theorem wkBlochC1Symm_eq_gaussian {d : ℕ} {g m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (hβ : 0 < β.re) (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    wkBlochC1Symm g m ħ V R s β =
      (g : ℂ) * (β / 2) * (⟪∇ V (leftEndpoint R s), s⟫_ℝ : ℂ) *
        freeBlochFactor d m ħ β s * Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  let x := leftEndpoint R s; rw [wkBlochC1Symm_apply, blochC1_apply]
  rw [show (∫ p, Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
        (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight1 m V x p β) =
      (-(Complex.I * β ^ 2 / (2 * m)) * Complex.exp (-β * (V x : ℂ))) *
        ∫ p, (⟪p, ∇ V x⟫_ℝ : ℂ) * freeMomentumGaussian m ħ β s p from by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only; rw [wkWeight1_apply, ← cexp_neg_beta_Hcl_add_phase]; ring)]
  have hc : ∀ I : ℂ, ((g * ħ / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
      ((-(Complex.I * β ^ 2 / (2 * m)) * Complex.exp (-β * (V x : ℂ))) * I) =
      (g : ℂ) * (ħ : ℂ) * (-(Complex.I * β ^ 2 / (2 * m))) * Complex.exp (-β * (V x : ℂ)) *
        ((1 / (2 * Real.pi * ħ) ^ d : ℂ) * I) := fun _ ↦ by push_cast; ring
  rw [hc, integral_inner_mul_freeMomentumGaussian hm hħ hβ (∇ V x) s]
  dsimp only [x]; field_simp [hm0, hħ0, hβ0]; ring_nf; rw [Complex.I_sq]; ring
/-- Non-equality of `wkBlochC1SymmPrinted` and `wkBlochC1Symm` for a linear 1D potential. -/
theorem exists_wkBlochC1SymmPrinted_ne :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → ℝ) (g m ħ : ℝ) (β : ℂ) (R s : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ∞ V ∧ 0 < g ∧ 0 < m ∧ 0 < ħ ∧ 0 < β.re ∧
        wkBlochC1SymmPrinted g m ħ V R s β ≠ wkBlochC1Symm g m ħ V R s β := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj 0; let e : Euc 1 := stdVec 0
  refine ⟨p0, 1, 1, 1, 1, 0, e, p0.contDiff, by norm_num, by norm_num, by norm_num, by simp, ?_⟩
  rw [wkBlochC1SymmPrinted_apply, wkBlochC1Symm_eq_gaussian (by norm_num) (by norm_num) (by simp)]
  have hgrad : ⟪∇ p0 (leftEndpoint 0 e), e⟫_ℝ = 1 := by
    rw [inner_gradient_left, p0.fderiv]; change e 0 = 1; simp [e, stdVec]
  have hne : (1 : ℂ) * (1 / 2) * (⟪∇ p0 (leftEndpoint 0 e), e⟫_ℝ : ℂ) *
      freeBlochFactor 1 1 1 1 e * Complex.exp (-1 * (p0 (leftEndpoint 0 e) : ℂ)) ≠ 0 := by
    rw [hgrad, freeBlochFactor_apply]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ?_ ?_)
      (Complex.exp_ne_zero _))) (Complex.exp_ne_zero _) <;>
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num [Real.pi_ne_zero]))
  intro heq; have hre := congrArg Complex.re
    (mul_right_cancel₀ hne (heq.trans (one_mul _).symm)); norm_num at hre
/-- Closed-form Gaussian evaluation of `wkBlochC2Symm` for $V$ of class $C^2$ at
$\mathbf{R}+\mathbf{s}/2$. -/
theorem wkBlochC2Symm_eq_gaussian {d : ℕ} {g m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (hβ : 0 < β.re) {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V (leftEndpoint R s)) :
    wkBlochC2Symm g m ħ V R s β =
      (g : ℂ) * (-((ħ : ℂ) ^ 2 * β ^ 2 / (12 * m)) * (Δ V (leftEndpoint R s) : ℂ) +
          ((ħ : ℂ) ^ 2 * β ^ 3 / (24 * m)) * ((‖∇ V (leftEndpoint R s)‖ ^ 2 : ℝ) : ℂ) -
          (β / 6) * (directionalHessian V (leftEndpoint R s) s : ℂ) +
          (β ^ 2 / 8) * (⟪∇ V (leftEndpoint R s), s⟫_ℝ : ℂ) ^ 2) *
        freeBlochFactor d m ħ β s * Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  let x := leftEndpoint R s; let B := bilinearIteratedFDerivTwo ℝ V x
  let E0 := Complex.exp (-β * (V x : ℂ))
  let a0 : ℂ := -(β ^ 2 / (4 * m)) * (Δ V x : ℂ) + (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ)
  let a1 : ℂ := β ^ 3 / (6 * (m : ℂ) ^ 2); let a2 : ℂ := β ^ 4 / (8 * (m : ℂ) ^ 2)
  have h0 := (integrable_freeMomentumGaussian (ħ := ħ) hm hβ s).const_mul a0
  have hB := (integrable_bilinear_mul_freeMomentumGaussian (ħ := ħ) hm hβ B s).const_mul a1
  have hsq := (integrable_inner_sq_mul_freeMomentumGaussian (ħ := ħ) hm hβ (∇ V x) s).const_mul a2
  have hpt : ∀ p, Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
        (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight2 m V x p β =
      E0 * ((a0 * freeMomentumGaussian m ħ β s p +
        a1 * ((B p p : ℂ) * freeMomentumGaussian m ħ β s p)) -
        a2 * ((⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2 * freeMomentumGaussian m ħ β s p)) := fun p ↦ by
    rw [wkWeight2_apply, directionalHessian_apply, ← cexp_neg_beta_Hcl_add_phase]; ring
  have htr : ∑ i : Fin d, B (stdVec i) (stdVec i) = Δ V x := by
    simpa only [directionalHessian_apply] using sum_directionalHessian_single_eq_laplacian hV
  have hc : ∀ I0 I1 I2 : ℂ, ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
      (E0 * (a0 * I0 + a1 * I1 - a2 * I2)) = (g : ℂ) * (ħ : ℂ) ^ 2 * E0 *
        (a0 * ((1 / (2 * Real.pi * ħ) ^ d : ℂ) * I0) + a1 * ((1 / (2 * Real.pi * ħ) ^ d : ℂ) * I1)
          - a2 * ((1 / (2 * Real.pi * ħ) ^ d : ℂ) * I2)) := fun _ _ _ ↦ by push_cast; ring
  rw [wkBlochC2Symm_apply, blochC2_apply, integral_congr_ae (Eventually.of_forall hpt),
    integral_const_mul, integral_sub (f := fun p ↦ a0 * freeMomentumGaussian m ħ β s p +
        a1 * ((B p p : ℂ) * freeMomentumGaussian m ħ β s p))
      (g := fun p ↦ a2 * ((⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2 * freeMomentumGaussian m ħ β s p))
      (h0.add hB) hsq, integral_add h0 hB, integral_const_mul, integral_const_mul,
    integral_const_mul, hc, integral_freeMomentumGaussian hm hħ hβ s,
    integral_bilinear_mul_freeMomentumGaussian hm hħ hβ B s,
    integral_inner_sq_mul_freeMomentumGaussian hm hħ hβ (∇ V x) s, htr, directionalHessian_apply]
  dsimp only [a0, a1, a2, B, E0, x]; push_cast; field_simp [hm0, hħ0, hβ0]; ring
/-- Truncated symmetric Bloch Laplace kernel $C_0^{\mathrm{sym}}/\beta$. -/
def wkSymmBloch0 (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
    (β⁻¹ - ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s : ℝ) +
      (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)
theorem wkSymmBloch0_def (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkSymmBloch0 d g m ħ V = fun R s β ↦ (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * (β⁻¹ - ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ +
        (1 / 8 : ℝ) * directionalHessian V R s : ℝ) + (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl
@[simp, grind =] theorem wkSymmBloch0_apply (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : wkSymmBloch0 d g m ħ V R s β =
      (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
        (β⁻¹ - ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s : ℝ) +
          (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl
/-- Truncated symmetric Bloch Laplace kernel $C_1^{\mathrm{sym}}/\beta$. -/
def wkSymmBloch1 (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
    ((1 / 2 : ℂ) * (⟪∇ V R, s⟫_ℝ : ℂ) + (1 / 4 : ℂ) * (directionalHessian V R s : ℂ) -
      (β / 4) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)
theorem wkSymmBloch1_def (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkSymmBloch1 d g m ħ V = fun R s β ↦ (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * ((1 / 2 : ℂ) * (⟪∇ V R, s⟫_ℝ : ℂ) +
        (1 / 4 : ℂ) * (directionalHessian V R s : ℂ) -
        (β / 4) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl
@[simp, grind =] theorem wkSymmBloch1_apply (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : wkSymmBloch1 d g m ħ V R s β =
      (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
        ((1 / 2 : ℂ) * (⟪∇ V R, s⟫_ℝ : ℂ) + (1 / 4 : ℂ) * (directionalHessian V R s : ℂ) -
          (β / 4) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl
/-- Truncated symmetric Bloch Laplace kernel $C_2^{\mathrm{sym}}/\beta$. -/
def wkSymmBloch2 (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
    (-((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V R : ℂ) +
      ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) * ((‖∇ V R‖ ^ 2 : ℝ) : ℂ) -
      (1 / 6 : ℂ) * (directionalHessian V R s : ℂ) + (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)
theorem wkSymmBloch2_def (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkSymmBloch2 d g m ħ V = fun R s β ↦ (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * (-((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V R : ℂ) +
        ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) * ((‖∇ V R‖ ^ 2 : ℝ) : ℂ) -
        (1 / 6 : ℂ) * (directionalHessian V R s : ℂ) + (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl
@[simp, grind =] theorem wkSymmBloch2_apply (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : wkSymmBloch2 d g m ħ V R s β =
      (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
        (-((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V R : ℂ) + ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) *
          ((‖∇ V R‖ ^ 2 : ℝ) : ℂ) - (1 / 6 : ℂ) * (directionalHessian V R s : ℂ) +
          (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl
/-- Zeroth-order symmetric WKODM contribution $B_0(\mathbf{R},\mathbf{s})$. -/
def wkodmB0Symm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ := causalInvLaplace (V R) (wkSymmBloch0 d g m ħ V R s) μ
theorem wkodmB0Symm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmB0Symm d g m ħ μ V = fun R s ↦ causalInvLaplace (V R) (wkSymmBloch0 d g m ħ V R s) μ :=
  by rfl
@[simp, grind =] theorem wkodmB0Symm_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    wkodmB0Symm d g m ħ μ V R s = causalInvLaplace (V R) (wkSymmBloch0 d g m ħ V R s) μ := by rfl
/-- First-order symmetric WKODM contribution $B_1(\mathbf{R},\mathbf{s})$. -/
def wkodmB1Symm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ := causalInvLaplace (V R) (wkSymmBloch1 d g m ħ V R s) μ
theorem wkodmB1Symm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmB1Symm d g m ħ μ V = fun R s ↦ causalInvLaplace (V R) (wkSymmBloch1 d g m ħ V R s) μ :=
  by rfl
@[simp, grind =] theorem wkodmB1Symm_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    wkodmB1Symm d g m ħ μ V R s = causalInvLaplace (V R) (wkSymmBloch1 d g m ħ V R s) μ := by rfl
/-- Second-order symmetric WKODM contribution $B_2(\mathbf{R},\mathbf{s})$. -/
def wkodmB2Symm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ := causalInvLaplace (V R) (wkSymmBloch2 d g m ħ V R s) μ
theorem wkodmB2Symm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmB2Symm d g m ħ μ V = fun R s ↦ causalInvLaplace (V R) (wkSymmBloch2 d g m ħ V R s) μ :=
  by rfl
@[simp, grind =] theorem wkodmB2Symm_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    wkodmB2Symm d g m ħ μ V R s = causalInvLaplace (V R) (wkSymmBloch2 d g m ħ V R s) μ := by rfl
/-- Total symmetric $d$-dimensional WKODM $\rho_{WK}^{\mathrm{sym}} = B_0 + B_1 + B_2$. -/
def wkodmSymm (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  wkodmB0Symm d g m ħ μ V R s + wkodmB1Symm d g m ħ μ V R s + wkodmB2Symm d g m ħ μ V R s
theorem wkodmSymm_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkodmSymm d g m ħ μ V = fun R s ↦ wkodmB0Symm d g m ħ μ V R s + wkodmB1Symm d g m ħ μ V R s +
      wkodmB2Symm d g m ħ μ V R s := by rfl
@[simp, grind =] theorem wkodmSymm_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : wkodmSymm d g m ħ μ V R s =
      wkodmB0Symm d g m ħ μ V R s + wkodmB1Symm d g m ħ μ V R s +
        wkodmB2Symm d g m ħ μ V R s := by rfl
private def blochMode (d : ℕ) (m ħ : ℝ) (V : Euc d → ℝ) (R s : Euc d) (n : ℕ) (β : ℂ) : ℂ :=
  freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) * β ^ ((n : ℂ) - 1)
private def modeVal (d : ℕ) (m ħ μ : ℝ) (V : Euc d → ℝ) (R s : Euc d) (n : ℕ) : ℝ :=
  let kF := fermiWavenumber m ħ μ V R
  (kF ^ d / (2 * Real.pi * (kF * ‖s‖)) ^ ((d : ℝ) / 2)) * (m * ‖s‖ / (ħ ^ 2 * kF)) ^ n *
    Real.besselJ ((d : ℝ) / 2 - n) (kF * ‖s‖)
private lemma freeBlochMode_hasCausalInvLaplace (d n : ℕ) (c : ℝ) {m ħ : ℝ} (hm : 0 < m)
    (hħ : 0 < ħ) {s : Euc d} (hs : s ≠ 0) (V : Euc d → ℝ) (R : Euc d) :
    HasCausalInvLaplace (V R) (fun β : ℂ ↦ (c : ℂ) * blochMode d m ħ V R s n β)
      (fun μ : ℝ ↦ if V R < μ then ((c * modeVal d m ħ μ V R s n : ℝ) : ℂ) else 0) := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hp : 0 < m / (2 * Real.pi * ħ ^ 2) := by positivity
  let pref : ℂ := ((c * (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  obtain ⟨_, k, G, hGc, hGV, hGd, hGit, hGlap⟩ := hasCausalInvLaplace_iff.mp
    ((hasCausalInvLaplace_bessel d (1 - (n : ℝ)) hm hħ hs (V R)).const_mul pref)
  refine hasCausalInvLaplace_iff.mpr
    ⟨fun μ hμ ↦ by simp [not_lt.mpr hμ], k, G, hGc, hGV, hGd, fun μ hμ ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [hGit μ hμ]; simp only [hμ, ↓reduceIte, pref, ← Complex.ofReal_mul]; congr 1
    set kF := fermiWavenumber m ħ μ V R; have hkF := fermiWavenumber_pos hm hħ hμ
    have hkF2 : kF ^ 2 = (2 * m / ħ ^ 2) * (μ - V R) := by
      simpa [kF, fermiWavenumberSq_apply] using sq_fermiWavenumber (ħ := ħ) (V := V) (x := R)
        hm.le hμ.le
    let u : ℝ := ħ ^ 2 * kF / (m * ‖s‖); have hu : 0 < u := by dsimp only [u]; positivity
    have harg : Real.sqrt (2 * m * (μ - V R)) * ‖s‖ / ħ = kF * ‖s‖ := by
      rw [show 2 * m * (μ - V R) = (ħ * kF) ^ 2 by rw [mul_pow, hkF2]; field_simp [hħ.ne'],
        Real.sqrt_sq (by positivity)]; field_simp [hħ.ne']
    have hrat : (2 * ħ ^ 2 * (μ - V R) / (m * ‖s‖ ^ 2)) ^ (((d : ℝ) / 2 + (1 - (n : ℝ)) - 1) / 2)
        = u ^ ((d : ℝ) / 2) * (m * ‖s‖ / (ħ ^ 2 * kF)) ^ n := by
      rw [show 2 * ħ ^ 2 * (μ - V R) / (m * ‖s‖ ^ 2) = u ^ 2 by
          dsimp only [u]; rw [div_pow, mul_pow, mul_pow, hkF2]; field_simp,
        ← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
        show ((2 : ℕ) : ℝ) * (((d : ℝ) / 2 + (1 - (n : ℝ)) - 1) / 2) = (d : ℝ) / 2 + -(n : ℝ) by
          push_cast; ring, Real.rpow_add hu, Real.rpow_neg hu.le, Real.rpow_natCast, ← inv_pow,
        show u⁻¹ = m * ‖s‖ / (ħ ^ 2 * kF) by dsimp only [u]; rw [inv_div]]
    have hprod : (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2) =
        kF ^ d / (2 * Real.pi * (kF * ‖s‖)) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow hp.le hu.le, show m / (2 * Real.pi * ħ ^ 2) * u =
          kF ^ 2 / (2 * Real.pi * (kF * ‖s‖)) by dsimp only [u]; field_simp,
        Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast kF 2,
        ← Real.rpow_mul hkF.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring,
        Real.rpow_natCast]
    rw [modeVal, harg, hrat, show (d : ℝ) / 2 + (1 - (n : ℝ)) - 1 = (d : ℝ) / 2 - n by ring,
      ← hprod]; ring
  · refine ⟨(hGlap β hβ).1, (hGlap β hβ).2.trans ?_⟩
    have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
    congr 1; dsimp only [blochMode]; rw [freeBlochFactor_apply]
    rw [show pref = (c : ℂ) * ((m / (2 * Real.pi * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) by
          dsimp only [pref]; rw [Complex.ofReal_mul, Complex.ofReal_cpow hp.le]; push_cast; rfl,
      show β ^ (-((d : ℂ) / 2 + ((1 - (n : ℝ) : ℝ) : ℂ))) = β ^ (-((d : ℂ) / 2)) *
          β ^ ((n : ℂ) - 1) by rw [← Complex.cpow_add _ _ hβ0]; congr 1; push_cast; ring,
      show Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V R : ℂ)) =
          Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β) *
            Complex.exp (-β * (V R : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]; ring
private lemma causalInvLaplace_blochMode_add3 (d n0 n1 n2 : ℕ) (c0 c1 c2 : ℝ) {m ħ μ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) {V : Euc d → ℝ} {R s : Euc d} (hs : s ≠ 0) (hVμ : V R < μ) :
    causalInvLaplace (V R) (fun β ↦ (c0 : ℂ) * blochMode d m ħ V R s n0 β +
        (c1 : ℂ) * blochMode d m ħ V R s n1 β + (c2 : ℂ) * blochMode d m ħ V R s n2 β) μ =
      ((c0 * modeVal d m ħ μ V R s n0 + c1 * modeVal d m ħ μ V R s n1 +
        c2 * modeVal d m ħ μ V R s n2 : ℝ) : ℂ) := by
  rw [(((freeBlochMode_hasCausalInvLaplace d n0 c0 hm hħ hs V R).add
    (freeBlochMode_hasCausalInvLaplace d n1 c1 hm hħ hs V R)).add
    (freeBlochMode_hasCausalInvLaplace d n2 c2 hm hħ hs V R)).causalInvLaplace_apply μ]
  simp [hVμ]
private lemma potential_kF2_derivs {d : ℕ} {m ħ : ℝ} (μ : ℝ) (hm : 0 < m) (hħ : 0 < ħ)
    {V : Euc d → ℝ} {R s : Euc d} (hs : s ≠ 0) (hV : ContDiffAt ℝ 2 V R) :
    ⟪∇ V R, s⟫_ℝ = -(ħ ^ 2 / (2 * m)) * ‖s‖ * ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ∧
      directionalHessian V R s = -(ħ ^ 2 / (2 * m)) * ‖s‖ ^ 2 *
        ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ ∧
      Δ V R = -(ħ ^ 2 / (2 * m)) * Δ (fermiWavenumberSq m ħ μ V) R ∧
      ‖∇ V R‖ ^ 2 = (ħ ^ 2 / (2 * m)) ^ 2 * ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hkF2_cd : ContDiffAt ℝ 2 (fermiWavenumberSq m ħ μ V) R := by
    rw [fermiWavenumberSq_def]; exact contDiffAt_const.mul (contDiffAt_const.sub hV)
  have hgrad : ∇ V R = (-(ħ ^ 2 / (2 * m))) • ∇ (fermiWavenumberSq m ħ μ V) R := by
    rw [gradient_fermiWavenumberSq (hV.differentiableAt two_ne_zero), smul_smul,
      show -(ħ ^ 2 / (2 * m)) * -(2 * m / ħ ^ 2) = 1 by field_simp [hm.ne', hħ.ne'], one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgrad, real_inner_smul_left, real_inner_smul_right]; field_simp [hs_pos.ne']
  · rw [inner_gradient_inner_gradient_const_eq_directionalHessian hkF2_cd,
      directionalHessian_smul_right, directionalHessian_fermiWavenumberSq hV]
    field_simp [hm.ne', hħ.ne', hs_pos.ne']
  · rw [laplacian_fermiWavenumberSq hV]; field_simp [hm.ne', hħ.ne']
  · rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
private lemma besselPrefactor_zpow_rw {d : ℕ} (p : ℤ) (pn : ℕ) (hp : p = pn) (q : ℕ)
    {c ν g kF sNorm : ℝ} (hkF : 0 < kF) : besselPrefactor d p q c ν g kF sNorm =
      g * kF ^ d * (kF * sNorm) ^ q /
        (kF ^ pn * c * (2 * Real.pi * (kF * sNorm)) ^ ((d : ℝ) / 2)) *
        Real.besselJ ν (kF * sNorm) := by
  rw [hp, besselPrefactor_apply, zpow_sub₀ hkF.ne', zpow_natCast, zpow_natCast]; field_simp
private lemma blochMode_eq_nat_sub_one {d : ℕ} (m ħ : ℝ) (V : Euc d → ℝ) (R s : Euc d) (β : ℂ) :
    blochMode d m ħ V R s 0 β = freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) * β⁻¹ ∧
    blochMode d m ħ V R s 1 β = freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) ∧
    blochMode d m ħ V R s 2 β = freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) * β ∧
    blochMode d m ħ V R s 3 β =
      freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) * β ^ 2 := by
  have h2 : β ^ ((3 : ℂ) - 1) = β ^ 2 := by
    rw [show (3 : ℂ) - 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  simp [blochMode, Complex.cpow_neg_one, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one, h2]
private lemma wkSymmBloch_eq_blochMode {d : ℕ} (g m ħ : ℝ) (V : Euc d → ℝ) (R s : Euc d) :
    wkSymmBloch0 d g m ħ V R s = (fun β ↦ (g : ℂ) * blochMode d m ħ V R s 0 β +
      ((-g * ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s) : ℝ) : ℂ) *
        blochMode d m ħ V R s 1 β +
      ((g * (1 / 8 : ℝ) * ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) * blochMode d m ħ V R s 2 β) ∧
    wkSymmBloch1 d g m ħ V R s = (fun β ↦
      ((g * ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 4 : ℝ) * directionalHessian V R s) : ℝ) : ℂ) *
        blochMode d m ħ V R s 1 β +
      ((-g * (1 / 4 : ℝ) * ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) * blochMode d m ħ V R s 2 β) ∧
    wkSymmBloch2 d g m ħ V R s = (fun β ↦
      ((-g * (1 / 6 : ℝ) * directionalHessian V R s : ℝ) : ℂ) * blochMode d m ħ V R s 1 β +
      ((g * (-(ħ ^ 2 / (12 * m)) * Δ V R + (1 / 8 : ℝ) * ⟪∇ V R, s⟫_ℝ ^ 2) : ℝ) : ℂ) *
        blochMode d m ħ V R s 2 β +
      ((g * (ħ ^ 2 / (24 * m)) * ‖∇ V R‖ ^ 2 : ℝ) : ℂ) * blochMode d m ħ V R s 3 β) :=
  ⟨funext fun _ ↦ by simp only [wkSymmBloch0_apply, blochMode_eq_nat_sub_one]; push_cast; ring,
   funext fun _ ↦ by simp only [wkSymmBloch1_apply, blochMode_eq_nat_sub_one]; push_cast; ring,
   funext fun _ ↦ by simp only [wkSymmBloch2_apply, blochMode_eq_nat_sub_one]; push_cast; ring⟩
/-- Exact evaluation $B_0(\mathbf{R},\mathbf{s}) = A_0^{\mathrm{sym}}(\mathbf{R},\mathbf{s})$. -/
theorem wkodmB0Symm_eq_kodmA0Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0)
    (hVμ : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    wkodmB0Symm d g m ħ μ V R s = (kodmA0Symm d g m ħ μ V R s : ℂ) := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs; have hkF := fermiWavenumber_pos hm hħ hVμ
  obtain ⟨hgV, hhV, _, _⟩ := potential_kF2_derivs μ hm hħ hs hV
  rw [wkodmB0Symm_apply, (wkSymmBloch_eq_blochMode g m ħ V R s).1,
    causalInvLaplace_blochMode_add3 d 0 1 2 g _ _ hm hħ hs hVμ]; congr 1
  dsimp only [modeVal]; rw [kodmA0Symm_apply, hgV, hhV,
    besselPrefactor_zpow_rw 3 3 rfl 2 hkF, besselPrefactor_zpow_rw 4 4 rfl 3 hkF,
    besselPrefactor_zpow_rw 6 6 rfl 4 hkF]; norm_num
  have hD : (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  field_simp [hm.ne', hħ.ne', hkF.ne', hs_pos.ne', hD]; ring
/-- Exact evaluation $B_1(\mathbf{R},\mathbf{s}) = A_1^{\mathrm{sym}}(\mathbf{R},\mathbf{s})$. -/
theorem wkodmB1Symm_eq_kodmA1Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0)
    (hVμ : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    wkodmB1Symm d g m ħ μ V R s = (kodmA1Symm d g m ħ μ V R s : ℂ) := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs; have hkF := fermiWavenumber_pos hm hħ hVμ
  obtain ⟨hgV, hhV, _, _⟩ := potential_kF2_derivs μ hm hħ hs hV
  rw [wkodmB1Symm_apply, (wkSymmBloch_eq_blochMode g m ħ V R s).2.1,
    ((freeBlochMode_hasCausalInvLaplace d 1 _ hm hħ hs V R).add
      (freeBlochMode_hasCausalInvLaplace d 2 _ hm hħ hs V R)).causalInvLaplace_apply μ]
  simp only [hVμ, ↓reduceIte, ← Complex.ofReal_add]; congr 1
  dsimp only [modeVal]; rw [kodmA1Symm_apply, hgV, hhV,
    besselPrefactor_zpow_rw 3 3 rfl 2 hkF, besselPrefactor_zpow_rw 6 6 rfl 4 hkF,
    besselPrefactor_zpow_rw 4 4 rfl 3 hkF]; norm_num
  have hD : (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  field_simp [hm.ne', hħ.ne', hkF.ne', hs_pos.ne', hD]; ring
/-- Exact evaluation $B_2(\mathbf{R},\mathbf{s}) = A_2^{\mathrm{sym}}(\mathbf{R},\mathbf{s})$. -/
theorem wkodmB2Symm_eq_kodmA2Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0)
    (hVμ : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    wkodmB2Symm d g m ħ μ V R s = (kodmA2Symm d g m ħ μ V R s : ℂ) := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs; have hkF := fermiWavenumber_pos hm hħ hVμ
  obtain ⟨hgV, hhV, hΔV, hngV⟩ := potential_kF2_derivs μ hm hħ hs hV
  rw [wkodmB2Symm_apply, (wkSymmBloch_eq_blochMode g m ħ V R s).2.2,
    causalInvLaplace_blochMode_add3 d 1 2 3 _ _ _ hm hħ hs hVμ]; congr 1
  dsimp only [modeVal]; rw [kodmA2Symm_apply, hΔV, hngV, hgV, hhV,
    besselPrefactor_zpow_rw 4 4 rfl 2 hkF, besselPrefactor_zpow_rw 6 6 rfl 3 hkF,
    besselPrefactor_zpow_rw 6 6 rfl 4 hkF, besselPrefactor_zpow_rw 4 4 rfl 3 hkF]; norm_num
  have hD : (2 * Real.pi * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  field_simp [hm.ne', hħ.ne', hkF.ne', hs_pos.ne', hD]; ring
/-- Symmetric WKODM equals Symmetrized KODM: $\rho_{WK}^{\mathrm{sym}} = \rho_K^{\mathrm{sym}}$. -/
theorem wkodmSymm_eq_kodmSymm (d : ℕ) (g : ℝ) {m ħ μ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0)
    (hVμ : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    wkodmSymm d g m ħ μ V R s = (kodmSymm d g m ħ μ V R s : ℂ) := by
  rw [wkodmSymm_apply, kodmSymm_apply, wkodmB0Symm_eq_kodmA0Symm d g hm hħ hs hVμ hV,
    wkodmB1Symm_eq_kodmA1Symm d g hm hħ hs hVμ hV, wkodmB2Symm_eq_kodmA2Symm d g hm hħ hs hVμ hV]
  push_cast; rfl
/-- Headline equivalence $\rho_{WK}^{\mathrm{sym}} = \rho_{GV}$. -/
theorem wkodmSymm_eq_gvodm (d : ℕ) (g : ℝ) {m ħ μ : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0)
    (hVμ : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    wkodmSymm d g m ħ μ V R s = (gvodm d g m ħ μ V R s : ℂ) := by
  rw [wkodmSymm_eq_kodmSymm d g hm hħ hs hVμ hV, kodmSymm_eq_gvodm]
/-! ### 4. Asymptotic Taylor Bridges and Full Section 3 Chain -/
section AsymptoticTaylorBridge
open Asymptotics
private lemma wk_isBigO_pow_le {d : ℕ} {j k : ℕ} (hjk : j ≤ k) :
    (fun s : Euc d ↦ ‖s‖ ^ k) =O[𝓝 0] (fun s ↦ ‖s‖ ^ j) :=
  IsBigO.of_bound 1 <| Eventually.mono (Metric.ball_mem_nhds (0 : Euc d) one_pos) fun s hs ↦ by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg s) (mem_ball_zero_iff.mp hs).le hjk
private lemma wk_isBigO_pow_one {d : ℕ} {k : ℕ} (hk : 1 ≤ k) :
    (fun s : Euc d ↦ ‖s‖ ^ k) =O[𝓝 0] (fun s ↦ ‖s‖) := by simpa using wk_isBigO_pow_le (d := d) hk
private lemma wk_isBigO_directionalHessian {d : ℕ} (V : Euc d → ℝ) (R : Euc d) :
    (fun s ↦ directionalHessian V R s) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 2) :=
  IsBigO.of_bound ‖fderiv ℝ (fderiv ℝ V) R‖ <| Eventually.of_forall fun s ↦ by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), directionalHessian_apply,
      bilinearIteratedFDerivTwo_eq_iteratedFDeriv, iteratedFDeriv_two_apply, ← Real.norm_eq_abs]
    simpa [pow_two, mul_assoc] using (fderiv ℝ (fderiv ℝ V) R).le_opNorm₂ s s
private lemma wk_isBigO_inner_const_left {d : ℕ} (v : Euc d) :
    (fun s : Euc d ↦ ⟪v, s⟫_ℝ) =O[𝓝 0] (fun s ↦ ‖s‖) := IsBigO.of_bound ‖v‖ <|
  Eventually.of_forall fun s ↦ by simpa [norm_norm] using norm_inner_le_norm (𝕜 := ℝ) v s
private lemma wk_isBigO_inner_right {d : ℕ} {f : Euc d → Euc d} {g : Euc d → ℝ}
    (hf : f =O[𝓝 0] g) : (fun s ↦ ⟪f s, s⟫_ℝ) =O[𝓝 0] (fun s ↦ g s * ‖s‖) :=
  (IsBigO.of_norm_eventuallyLE <| Eventually.of_forall fun s ↦
    norm_inner_le_norm (𝕜 := ℝ) (f s) s).trans (hf.norm_left.mul (isBigO_refl _ _))
private lemma wk_isLittleO_inner_right {d : ℕ} {f : Euc d → Euc d} {g : Euc d → ℝ}
    (hf : f =o[𝓝 0] g) : (fun s ↦ ⟪f s, s⟫_ℝ) =o[𝓝 0] (fun s ↦ g s * ‖s‖) :=
  (IsBigO.of_norm_eventuallyLE <| Eventually.of_forall fun s ↦
    norm_inner_le_norm (𝕜 := ℝ) (f s) s).trans_isLittleO
    (hf.norm_left.mul_isBigO (isBigO_refl _ _))
private lemma wk_isBigO_freeBlochFactor_one {d : ℕ} (m ħ : ℝ) (β : ℂ) :
    (fun s : Euc d ↦ freeBlochFactor d m ħ β s) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
  (Continuous.tendsto (by simp_rw [freeBlochFactor_def]; fun_prop) 0).isBigO_one ℝ
private lemma wk_cexp_nhds {d : ℕ} {V : Euc d → ℝ} {R : Euc d} (hV : ContDiffAt ℝ 2 V R)
    (β : ℂ) : (fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) -
      Complex.exp (-β * (V R : ℂ))) =O[𝓝 0] (fun s ↦ ‖s‖) ∧
    (fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ))) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) ∧
    (fun s ↦ V (leftEndpoint R s) - V R) =O[𝓝 0] (fun s ↦ ‖s‖) ∧
    (fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) - Complex.exp (-β * (V R : ℂ)) *
      (1 + (-β * ((V (leftEndpoint R s) - V R : ℝ) : ℂ)) +
        (-β * ((V (leftEndpoint R s) - V R : ℝ) : ℂ)) ^ 2 / 2)) =O[𝓝 0]
      (fun s ↦ ‖s‖ ^ 3) := by
  have hVd : DifferentiableAt ℝ (fun s ↦ V (leftEndpoint R s)) 0 :=
    (leftEndpoint_zero_right R ▸ hV.differentiableAt two_ne_zero).comp 0
      (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
  have hd := Complex.differentiable_exp.differentiableAt.comp 0
    ((toℂ.differentiableAt.comp 0 hVd).const_mul (-β))
  have hδ : (fun s ↦ V (leftEndpoint R s) - V R) =O[𝓝 0] fun s ↦ ‖s‖ := by
    simpa [leftEndpoint_zero_right] using hVd.hasFDerivAt.isBigO_sub.norm_right
  have hw := (Complex.isBigO_ofReal_left.mpr hδ).const_mul_left (-β)
  have hz : (fun z : ℂ ↦ Complex.exp z - (1 + z + z ^ 2 / 2)) =O[𝓝 (0 : ℂ)] fun z ↦ ‖z‖ ^ 3 := by
    simpa [Complex.exp_eq_exp_ℂ, div_eq_inv_mul] using
      (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℂ) (A := ℂ))
  have hq := ((hz.comp_tendsto (hw.trans_tendsto tendsto_norm_zero)).trans
    (by simpa [Function.comp_def] using hw.norm_left.pow 3)).const_mul_left
    (Complex.exp (-β * (V R : ℂ)))
  refine ⟨by simpa [leftEndpoint_zero_right] using hd.hasFDerivAt.isBigO_sub.norm_right,
    hd.continuousAt.tendsto.isBigO_one ℝ, hδ, hq.congr_left fun s ↦ ?_⟩
  dsimp only [Function.comp_def]; rw [mul_sub, ← Complex.exp_add, show -β * (V R : ℂ) +
    -β * ((V (leftEndpoint R s) - V R : ℝ) : ℂ) = -β * (V (leftEndpoint R s) : ℂ) by
      push_cast; ring]
private lemma wk_isBigO_cexp_lin {d : ℕ} {V : Euc d → ℝ} {R : Euc d} (hV : ContDiffAt ℝ 2 V R)
    (β : ℂ) : (fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) -
      Complex.exp (-β * (V R : ℂ)) * (1 - (β / 2) * (⟪∇ V R, s⟫_ℝ : ℂ))) =O[𝓝 0]
      (fun s ↦ ‖s‖ ^ 2) := by
  obtain ⟨_, _, hδ, hexp3⟩ := wk_cexp_nhds hV β
  have hrem : (fun s ↦ V (leftEndpoint R s) - V R - (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ) =O[𝓝 0]
      fun s ↦ ‖s‖ ^ 2 :=
    ((isLittleO_leftEndpoint_sub_potentialQuadApprox hV).isBigO.add
      ((wk_isBigO_directionalHessian V R).const_mul_left (1 / 8 : ℝ))).congr_left fun s ↦ by
        rw [potentialQuadApprox_apply]; ring
  exact (((hexp3.trans (wk_isBigO_pow_le (by norm_num : 2 ≤ 3))).add
    (((((Complex.isBigO_ofReal_left.mpr hδ).const_mul_left (-β)).pow 2).const_mul_left
      (1 / 2 : ℂ)).const_mul_left (Complex.exp (-β * (V R : ℂ))))).add
    (((Complex.isBigO_ofReal_left.mpr hrem).const_mul_left (-β)).const_mul_left
      (Complex.exp (-β * (V R : ℂ))))).congr_left fun _ ↦ by push_cast; ring
private lemma wk_isBigO_cexp_quad {d : ℕ} {V : Euc d → ℝ} {R : Euc d} (hV : ContDiffAt ℝ 3 V R)
    (β : ℂ) : (fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) -
      Complex.exp (-β * (V R : ℂ)) * (1 - β * (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ +
        (1 / 8 : ℝ) * directionalHessian V R s : ℝ) : ℂ) +
        (β ^ 2 / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 3) := by
  obtain ⟨_, _, hδ, hexp⟩ := wk_cexp_nhds (hV.of_le (by norm_num)) β
  have hQR := ((wk_isBigO_directionalHessian V R).const_mul_left (1 / 8 : ℝ)).add
    ((isBigO_leftEndpoint_sub_potentialQuadApprox hV).trans (wk_isBigO_pow_le (by norm_num)))
  have hsq : (fun s ↦ ((1 / 8 : ℝ) * directionalHessian V R s +
      (V (leftEndpoint R s) - potentialQuadApprox V R s)) *
      (V (leftEndpoint R s) - V R + (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ)) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 := by
    simpa only [pow_succ] using hQR.mul (hδ.add ((wk_isBigO_inner_const_left _).const_mul_left _))
  exact (hexp.add ((((Complex.isBigO_ofReal_left.mpr
    (isBigO_leftEndpoint_sub_potentialQuadApprox hV)).const_mul_left (-β)).add
    ((Complex.isBigO_ofReal_left.mpr hsq).const_mul_left (β ^ 2 / 2))).const_mul_left
    (Complex.exp (-β * (V R : ℂ))))).congr_left fun s ↦ by
      rw [potentialQuadApprox_apply]; push_cast; ring
/-- Third-order Taylor-shift bridge from `wkBlochC0Symm / β` to `wkSymmBloch0`. -/
theorem isBigO_wkBlochC0Symm_div_sub_wkSymmBloch0 {d : ℕ} (g : ℝ) {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ wkBlochC0Symm g m ħ V R s β / β - wkSymmBloch0 d g m ħ V R s β) =O[𝓝 0]
      (fun s ↦ ‖s‖ ^ 3) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  refine ((((wk_isBigO_freeBlochFactor_one m ħ β).const_mul_left ((g : ℂ) * β⁻¹)).mul
    (wk_isBigO_cexp_quad hV β)).congr_right (g₂ := fun s ↦ ‖s‖ ^ 3) fun _ ↦
    one_mul _).congr_left fun s ↦ ?_
  rw [wkBlochC0Symm_eq_gaussian hm hħ hβ V R s, wkSymmBloch0_apply]; field_simp [hβ0]
private lemma wk_c1_decomp {d : ℕ} (g m ħ : ℝ) {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re)
    {V : Euc d → ℝ} {R : Euc d} (hV : ContDiffAt ℝ 2 V R) :
    ∃ tail : Euc d → ℂ, tail =O[𝓝 0] (fun s ↦ ‖s‖ ^ 3) ∧ ∀ s,
      wkBlochC1Symm g m ħ V R s β / β - wkSymmBloch1 d g m ħ V R s β =
        (g : ℂ) * freeBlochFactor d m ħ β s * ((1 / 2 : ℂ) * ((⟪∇ V (leftEndpoint R s) -
          (∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R), s⟫_ℝ : ℝ) : ℂ) *
          Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) + tail s) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hG₀ := wk_isBigO_inner_const_left (∇ V R)
  have hH₀ := wk_isBigO_directionalHessian V R
  have h1 := (((Complex.isBigO_ofReal_left.mpr (hG₀.add ((hH₀.const_mul_left (1 / 2 : ℝ)).trans
    (wk_isBigO_pow_one (by norm_num))))).const_mul_left (1 / 2 : ℂ)).mul
    (wk_isBigO_cexp_lin hV β)).congr_right (g₂ := fun s ↦ ‖s‖ ^ 3) fun _ ↦ by ring
  have h2 := (((Complex.isBigO_ofReal_left.mpr hH₀).mul
    (Complex.isBigO_ofReal_left.mpr hG₀)).const_mul_left
    ((β / 8) * Complex.exp (-β * (V R : ℂ)))).congr_right (g₂ := fun s ↦ ‖s‖ ^ 3) fun _ ↦ by ring
  refine ⟨_, h1.sub h2, fun s ↦ ?_⟩
  rw [wkBlochC1Symm_eq_gaussian hm hħ hβ V R s, wkSymmBloch1_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, inner_gradient_inner_gradient_const_eq_directionalHessian hV s]
  push_cast; field_simp [hβ0]; ring
/-- Second-order little-o Taylor bridge from `wkBlochC1Symm / β` to `wkSymmBloch1` ($C^2$). -/
theorem isLittleO_wkBlochC1Symm_div_sub_wkSymmBloch1 {d : ℕ} (g : ℝ) {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 2 V R) :
    (fun s ↦ wkBlochC1Symm g m ħ V R s β / β - wkSymmBloch1 d g m ħ V R s β) =o[𝓝 0]
      (fun s ↦ ‖s‖ ^ 2) := by
  obtain ⟨_, htail, hEq⟩ := wk_c1_decomp g m ħ hm hħ hβ hV
  have hhead := (((Complex.isLittleO_ofReal_left.mpr (wk_isLittleO_inner_right
    (isLittleO_gradient_leftEndpoint_sub hV))).const_mul_left (1 / 2 : ℂ)).mul_isBigO
    (wk_cexp_nhds hV β).2.1).congr_right (g₂ := fun s ↦ ‖s‖ ^ 2) fun _ ↦ by ring
  have h32 : (fun s : Euc d ↦ ‖s‖ ^ 3) =o[𝓝 0] fun s ↦ ‖s‖ ^ 2 :=
    ((isBigO_refl (fun s : Euc d ↦ ‖s‖ ^ 2) _).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr tendsto_norm_zero)).congr'
      (Eventually.of_forall fun _ ↦ (pow_succ _ 2).symm) (Eventually.of_forall fun _ ↦ mul_one _)
  exact (((wk_isBigO_freeBlochFactor_one m ħ β).const_mul_left (g : ℂ)).mul_isLittleO
    (hhead.add (htail.trans_isLittleO h32))).congr'
    (Eventually.of_forall fun s ↦ (hEq s).symm) (Eventually.of_forall fun _ ↦ one_mul _)
/-- Third-order Taylor-shift bridge from `wkBlochC1Symm / β` to `wkSymmBloch1` for $V \in C^3$. -/
theorem isBigO_wkBlochC1Symm_div_sub_wkSymmBloch1 {d : ℕ} (g : ℝ) {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ wkBlochC1Symm g m ħ V R s β / β - wkSymmBloch1 d g m ħ V R s β) =O[𝓝 0]
      (fun s ↦ ‖s‖ ^ 3) := by
  have hV2 : ContDiffAt ℝ 2 V R := hV.of_le (by norm_num)
  obtain ⟨_, htail, hEq⟩ := wk_c1_decomp g m ħ hm hħ hβ hV2
  have hhead := (((Complex.isBigO_ofReal_left.mpr (wk_isBigO_inner_right
    (isBigO_gradient_leftEndpoint_sub hV))).const_mul_left (1 / 2 : ℂ)).mul
    (wk_cexp_nhds hV2 β).2.1).congr_right (g₂ := fun s ↦ ‖s‖ ^ 3) fun _ ↦ mul_one _
  exact ((((wk_isBigO_freeBlochFactor_one m ħ β).const_mul_left (g : ℂ)).mul
    (hhead.add htail)).congr_right (g₂ := fun s ↦ ‖s‖ ^ 3) fun _ ↦ one_mul _).congr_left
    fun s ↦ (hEq s).symm
/-- First-order Taylor-shift bridge from `wkBlochC2Symm / β` to `wkSymmBloch2` for $V \in C^3$. -/
theorem isBigO_wkBlochC2Symm_div_sub_wkSymmBloch2 {d : ℕ} (g : ℝ) {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ wkBlochC2Symm g m ħ V R s β / β - wkSymmBloch2 d g m ħ V R s β) =O[𝓝 0]
      (fun s ↦ ‖s‖) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hV2 : ContDiffAt ℝ 2 V R := hV.of_le (by norm_num)
  have hV_ev : ∀ᶠ s in 𝓝 (0 : Euc d), ContDiffAt ℝ 2 V (leftEndpoint R s) :=
    ((by simp_rw [leftEndpoint_def]; fun_prop : Continuous fun s : Euc d ↦ leftEndpoint R s
      ).tendsto' 0 R (leftEndpoint_zero_right R)).eventually (hV2.eventually (by simp))
  let F (x s : Euc d) : ℂ := -((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V x : ℂ) +
    ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) -
    (1 / 6 : ℂ) * (directionalHessian V x s : ℂ) + (β / 8) * (⟪∇ V x, s⟫_ℝ : ℂ) ^ 2
  have hdH : (fun s ↦ directionalHessian V (leftEndpoint R s) s - directionalHessian V R s)
      =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 := by
    obtain ⟨C, _, hb⟩ := exists_directionalHessian_leftEndpoint_sub_bound hV
    refine IsBigO.of_bound C (hb.mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne s 0 with rfl | hs0; · simp
    have hrw (x : Euc d) : directionalHessian V x s =
        ‖s‖ ^ 2 * directionalHessian V x (‖s‖⁻¹ • s) := by
      simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs0)] using
        directionalHessian_smul_right V x (‖s‖⁻¹ • s) ‖s‖
    rw [hrw _, hrw _, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hs _ (by simp [norm_smul, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hs0)])) (sq_nonneg _)).trans_eq (by ring)
  have hsub : (fun s ↦ ⟪∇ V (leftEndpoint R s) - ∇ V R, s⟫_ℝ) =O[𝓝 0] fun s ↦ ‖s‖ ^ 2 := by
    simpa [sq] using wk_isBigO_inner_right (isBigO_gradient_leftEndpoint_sub_self hV2)
  have hgrad_sq : (fun s ↦ ⟪∇ V (leftEndpoint R s), s⟫_ℝ ^ 2 - ⟪∇ V R, s⟫_ℝ ^ 2) =O[𝓝 0]
      fun s ↦ ‖s‖ ^ 3 :=
    (hsub.mul ((hsub.trans (wk_isBigO_pow_one (by norm_num : 1 ≤ 2))).add
      ((wk_isBigO_inner_const_left (∇ V R)).const_mul_left 2))).congr'
      (Eventually.of_forall fun s ↦ by dsimp only; rw [inner_sub_left]; ring)
      (Eventually.of_forall fun _ ↦ (pow_succ _ 2).symm)
  have hO1 := wk_isBigO_pow_one (d := d) (by norm_num : 1 ≤ 3)
  have hF_diff : (fun s ↦ F (leftEndpoint R s) s - F R s) =O[𝓝 0] fun s ↦ ‖s‖ :=
    ((((Complex.isBigO_ofReal_left.mpr (isBigO_laplacian_leftEndpoint_sub hV)).const_mul_left
        (-((ħ : ℂ) ^ 2 * β / (12 * m)))).add
      ((Complex.isBigO_ofReal_left.mpr (isBigO_norm_sq_gradient_leftEndpoint_sub hV2)
        ).const_mul_left ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)))).sub
      ((Complex.isBigO_ofReal_left.mpr (hdH.trans hO1)).const_mul_left (1 / 6 : ℂ))).add
      ((Complex.isBigO_ofReal_left.mpr (hgrad_sq.trans hO1)).const_mul_left (β / 8))
      |>.congr_left fun _ ↦ by dsimp only [F]; push_cast; ring
  have hF₀_cont : Continuous fun s ↦ F R s := by
    simp only [F, directionalHessian_apply, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc := (fderiv ℝ (fderiv ℝ V) R).continuous₂.comp (continuous_id.prodMk continuous_id)
    fun_prop
  have hprod : (fun s ↦ F (leftEndpoint R s) s * Complex.exp (-β * (V (leftEndpoint R s) : ℂ))
      - F R s * Complex.exp (-β * (V R : ℂ))) =O[𝓝 0] fun s ↦ ‖s‖ :=
    (((hF_diff.mul (wk_cexp_nhds hV2 β).2.1).congr_right fun _ ↦ mul_one _).add
      ((hF₀_cont.continuousAt.tendsto.isBigO_one ℝ).mul (wk_cexp_nhds hV2 β).1 |>.congr_right
        fun _ ↦ one_mul _)).congr_left fun _ ↦ by ring
  refine (((wk_isBigO_freeBlochFactor_one m ħ β).const_mul_left (g : ℂ)).mul hprod).congr' ?_
    (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [hV_ev] with s hs
  rw [wkBlochC2Symm_eq_gaussian hm hħ hβ hs, wkSymmBloch2_apply]; dsimp only [F]
  field_simp [hβ0]
/-- Combined $O(\|\mathbf{s}\|)$ Taylor bridge for the summed symmetric Bloch kernels. -/
theorem isBigO_wkBlochCSymm_sum_div_sub_wkSymmBloch_sum {d : ℕ} (g : ℝ) {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ (wkBlochC0Symm g m ħ V R s β + wkBlochC1Symm g m ħ V R s β +
          wkBlochC2Symm g m ħ V R s β) / β - (wkSymmBloch0 d g m ħ V R s β +
        wkSymmBloch1 d g m ħ V R s β + wkSymmBloch2 d g m ħ V R s β)) =O[𝓝 0] (fun s ↦ ‖s‖) :=
  (((isBigO_wkBlochC0Symm_div_sub_wkSymmBloch0 g hm hħ hβ hV).trans (wk_isBigO_pow_one (by
      norm_num))).add ((isBigO_wkBlochC1Symm_div_sub_wkSymmBloch1 g hm hħ hβ hV).trans
      (wk_isBigO_pow_one (by norm_num)))).add
    (isBigO_wkBlochC2Symm_div_sub_wkSymmBloch2 g hm hħ hβ hV) |>.congr_left fun _ ↦ by ring
/-- Non-symmetric-to-symmetric Bloch sum bridge combining `wkBlochCSymm_eq_blochCNonSymm`. -/
theorem isBigO_blochCNonSymm_symm_sum_div_sub_wkSymmBloch_sum {d : ℕ} (g : ℝ) {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ (blochC0NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β +
          blochC1NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β + blochC2NonSymm g m ħ V
          (leftEndpoint R s) (rightEndpoint R s) β) / β - (wkSymmBloch0 d g m ħ V R s β +
          wkSymmBloch1 d g m ħ V R s β + wkSymmBloch2 d g m ħ V R s β)) =O[𝓝 0] (fun s ↦ ‖s‖) :=
  (isBigO_wkBlochCSymm_sum_div_sub_wkSymmBloch_sum g hm hħ hβ hV).congr_left fun s ↦ by
    have h := wkBlochCSymm_eq_blochCNonSymm g m ħ V R s β; rw [h.1, h.2.1, h.2.2]
/-- Causal inverse Laplace transform of `wkSymmBloch0 + wkSymmBloch1 + wkSymmBloch2`. -/
theorem causalInvLaplace_wkSymmBloch_sum_eq_wkodmSymm {d : ℕ} (g : ℝ) {m ħ μ : ℝ} (hm : 0 < m)
    (hħ : 0 < ħ) (V : EuclideanSpace ℝ (Fin d) → ℝ) {R s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    causalInvLaplace (V R) (fun β ↦ wkSymmBloch0 d g m ħ V R s β +
        wkSymmBloch1 d g m ħ V R s β + wkSymmBloch2 d g m ħ V R s β) μ =
      wkodmSymm d g m ħ μ V R s := by
  let H n c := freeBlochMode_hasCausalInvLaplace d n c hm hħ hs V R
  obtain ⟨e0, e1, e2⟩ := wkSymmBloch_eq_blochMode g m ħ V R s
  have h0 : ∃ f, HasCausalInvLaplace (V R) (wkSymmBloch0 d g m ħ V R s) f :=
    e0 ▸ ⟨_, ((H 0 g).add (H 1 _)).add (H 2 _)⟩
  have h1 : ∃ f, HasCausalInvLaplace (V R) (wkSymmBloch1 d g m ħ V R s) f :=
    e1 ▸ ⟨_, (H 1 _).add (H 2 _)⟩
  rw [causalInvLaplace_add ⟨_, h0.choose_spec.add h1.choose_spec⟩
      (e2 ▸ ⟨_, ((H 1 _).add (H 2 _)).add (H 3 _)⟩), causalInvLaplace_add h0 h1,
    wkodmSymm_apply, wkodmB0Symm_apply, wkodmB1Symm_apply, wkodmB2Symm_apply]
/-- Full Section 3 chain from `blochC{0,1,2}NonSymm` to `wkodmSymm = gvodm`. -/
theorem wkBlochCSymm_chain_wkodmSymm_eq_gvodm {d : ℕ} (g : ℝ) {m ħ μ : ℝ} (hm : 0 < m)
    (hħ : 0 < ħ) {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0)
    (hVμ : V R < μ) (hV : ContDiffAt ℝ 3 V R) :
    (∀ s' : EuclideanSpace ℝ (Fin d), ∀ β : ℂ, blochC0NonSymm g m ħ V (leftEndpoint R s')
        (rightEndpoint R s') β + blochC1NonSymm g m ħ V (leftEndpoint R s')
        (rightEndpoint R s') β + blochC2NonSymm g m ħ V (leftEndpoint R s')
        (rightEndpoint R s') β = wkBlochC0Symm g m ħ V R s' β +
        wkBlochC1Symm g m ħ V R s' β + wkBlochC2Symm g m ħ V R s' β) ∧
      (∀ {β : ℂ}, 0 < β.re → (fun s' ↦ (blochC0NonSymm g m ħ V (leftEndpoint R s')
          (rightEndpoint R s') β + blochC1NonSymm g m ħ V (leftEndpoint R s')
          (rightEndpoint R s') β + blochC2NonSymm g m ħ V (leftEndpoint R s')
          (rightEndpoint R s') β) / β - (wkSymmBloch0 d g m ħ V R s' β +
          wkSymmBloch1 d g m ħ V R s' β + wkSymmBloch2 d g m ħ V R s' β)) =O[𝓝 0]
        (fun s' ↦ ‖s'‖)) ∧
      causalInvLaplace (V R) (fun β ↦ wkSymmBloch0 d g m ħ V R s β + wkSymmBloch1 d g m ħ V
        R s β + wkSymmBloch2 d g m ħ V R s β) μ = wkodmSymm d g m ħ μ V R s ∧
      wkodmSymm d g m ħ μ V R s = (gvodm d g m ħ μ V R s : ℂ) :=
  ⟨fun s' β ↦ by have h := wkBlochCSymm_eq_blochCNonSymm g m ħ V R s' β; rw [h.1, h.2.1, h.2.2],
    fun hβ ↦ isBigO_blochCNonSymm_symm_sum_div_sub_wkSymmBloch_sum g hm hħ hβ hV,
    causalInvLaplace_wkSymmBloch_sum_eq_wkodmSymm g hm hħ V hs,
    wkodmSymm_eq_gvodm d g hm hħ hs hVμ (hV.of_le (by norm_num))⟩
end AsymptoticTaylorBridge
end Papers.arxiv_2402_02206
end
