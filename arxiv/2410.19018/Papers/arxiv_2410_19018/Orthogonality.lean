module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19018.Model
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilayer Sturm-Liouville Orthogonality, Modal ODEs, and Consistency Reduction

Formalization of Sections 3 (second half), 5, and 6 of Guillermo Federico Umbricht, Diana Rubio,
and Domingo Alberto Tarzia, *Bilayer one-dimensional Convection-Diffusion-Reaction-Source
problem. Analytical and numerical solution*, `arXiv:2410.19018v1`
(DOI: `10.1016/j.ijthermalsci.2024.109471`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19018.PhysicalParams.IsSturmLiouvilleEigenpair`: coupled bilayer
  Sturm-Liouville spatial eigenvalue problem (`\eqref{fs}`).
- `Papers.arxiv_2410_19018.PhysicalParams.bilayerInner`,
  `Papers.arxiv_2410_19018.PhysicalParams.bilayerNormSq`: weighted bilayer `L²` inner product
  and squared norm (`\eqref{CondOrtogonalidad}`, `\eqref{CI}`).
- `Papers.arxiv_2410_19018.PhysicalParams.sturmLiouville_bilayer_orthogonality_mul`,
  `Papers.arxiv_2410_19018.PhysicalParams.sturmLiouville_bilayer_orthogonality`: Section 5
  weighted orthogonality of distinct-eigenvalue bilayer modes (`\eqref{CondOrtogonalidad}`).
- `Papers.arxiv_2410_19018.PhysicalParams.bilayerNormSq_pos`: strict positivity of the weighted
  bilayer norm squared for nontrivial continuous modes.
- `Papers.arxiv_2410_19018.modalCoeffA`, `Papers.arxiv_2410_19018.modalCoeffB`,
  `Papers.arxiv_2410_19018.modalCoeffA_hasDerivAt`,
  `Papers.arxiv_2410_19018.modalCoeffB_hasDerivAt`: non-homogeneous modal ODE solutions
  (`\eqref{EDO}`, `\eqref{solEDO}`).
- `Papers.arxiv_2410_19018.PhysicalParams.initialCoeffK`,
  `Papers.arxiv_2410_19018.PhysicalParams.initialCoeffK_modal_sum`: weighted Fourier projection
  recovering initial modal amplitudes (`\eqref{CI}`).
- `Papers.arxiv_2410_19018.PhysicalParams.jointSourceCoeff`,
  `Papers.arxiv_2410_19018.PhysicalParams.jointSourceCoeff_preserves_interface`,
  `Papers.arxiv_2410_19018.PhysicalParams.erratum_layerwise_source_projection_discrepancy`:
  corrected weighted bilayer source projection preserving the interface conditions vs a
  concrete counterexample showing that the layerwise projections in `\eqref{Gs}` yield
  `S_{1,n}(τ) ≠ S_{2,n}(τ)` and violate the interface condition at `y = \bar{l}`.
- `Papers.arxiv_2410_19018.PhysicalParams.consistency_zero_resistance_params`,
  `Papers.arxiv_2410_19018.PhysicalParams.consistency_zero_source_modal_collapse`,
  `Papers.arxiv_2410_19018.PhysicalParams.consistency_zero_resistance_interface`: Section 6
  reduction for `s₁ = s₂ = 0` and `R = 0` (`\eqref{Sol2}`--`\eqref{Aux1bis2}`).

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 3 (`\eqref{SolNoHomegeneo2}`--`\eqref{CI}`, lines 504--559): `layerSourceCoeff1`,
    `layerSourceCoeff2`, `modalCoeffA`, `modalCoeffB`, `modalCoeffA_hasDerivAt`,
    `modalCoeffB_hasDerivAt`, `initialCoeffK`, `initialCoeffK_modal_sum`.
  - Section 5 (`\eqref{f1nj}`--`\eqref{CondOrtogonalidad}`, lines 716--821):
    `IsSturmLiouvilleEigenpair`, `bilayerInner`, `bilayerNormSq`,
    `sturmLiouville_bilayer_orthogonality_mul`, `sturmLiouville_bilayer_orthogonality`,
    `bilayerNormSq_pos`.
  - Section 6 (`\eqref{Sol2}`--`\eqref{Aux1bis2}`, lines 823--896):
    `consistency_zero_resistance_params`, `consistency_zero_source_modal_collapse`,
    `consistency_zero_resistance_interface`.

## Formalization notes

- In `\eqref{Gs}` (`Paper_GUDRDT_23Oct2024.tex`, lines 526--530), `S_{1,n}(τ)` and `S_{2,n}(τ)` are
  defined by separate unweighted projections on `[0, \bar{l}]` and `[\bar{l}, 1]`, which makes
  `\bar{A}_n(τ) ≠ \bar{B}_n(τ)` in `\eqref{solEDO}` even when the spatial frequencies satisfy
  `\bar{\alpha} \omega_{1,n}^2 - \psi_1 = \omega_{2,n}^2 - \psi_2 = \lambda_n^2`, violating the
  coupled interface conditions at `y = \bar{l}` in `\eqref{Aux1}`; see
  `erratum_layerwise_source_projection_discrepancy` and `jointSourceCoeff_preserves_interface`.
-/

namespace Papers.arxiv_2410_19018

public section

/-! ### Non-Homogeneous Modal Amplitudes (`\eqref{EDO}`, `\eqref{solEDO}`) -/

/-- Layer-1 time-dependent modal amplitude `\bar{A}_n(τ)` solving `\eqref{EDO}` (`\eqref{solEDO}`).
-/
@[expose] noncomputable def modalCoeffA (ψ₁ αBar ω₁ K : ℝ) (S₁ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp ((ψ₁ - αBar * ω₁ ^ 2) * τ) *
    (K + ∫ s in (0 : ℝ)..τ, S₁ s * Real.exp ((αBar * ω₁ ^ 2 - ψ₁) * s))

/-- Layer-2 time-dependent modal amplitude `\bar{B}_n(τ)` solving `\eqref{EDO}` (`\eqref{solEDO}`).
-/
@[expose] noncomputable def modalCoeffB (ψ₂ ω₂ K : ℝ) (S₂ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp ((ψ₂ - ω₂ ^ 2) * τ) *
    (K + ∫ s in (0 : ℝ)..τ, S₂ s * Real.exp ((ω₂ ^ 2 - ψ₂) * s))

/-- Unapplied definition lemma for `modalCoeffA`. -/
theorem modalCoeffA_def (ψ₁ αBar ω₁ K : ℝ) (S₁ : ℝ → ℝ) (τ : ℝ) :
    modalCoeffA ψ₁ αBar ω₁ K S₁ τ =
      Real.exp ((ψ₁ - αBar * ω₁ ^ 2) * τ) *
        (K + ∫ s in (0 : ℝ)..τ, S₁ s * Real.exp ((αBar * ω₁ ^ 2 - ψ₁) * s)) := rfl

/-- Unapplied definition lemma for `modalCoeffB`. -/
theorem modalCoeffB_def (ψ₂ ω₂ K : ℝ) (S₂ : ℝ → ℝ) (τ : ℝ) :
    modalCoeffB ψ₂ ω₂ K S₂ τ =
      Real.exp ((ψ₂ - ω₂ ^ 2) * τ) *
        (K + ∫ s in (0 : ℝ)..τ, S₂ s * Real.exp ((ω₂ ^ 2 - ψ₂) * s)) := rfl

/-- Initial value `\bar{A}_n(0) = K_n` of the layer-1 modal amplitude (`\eqref{solEDO}`). -/
@[simp]
theorem modalCoeffA_zero (ψ₁ αBar ω₁ K : ℝ) (S₁ : ℝ → ℝ) :
    modalCoeffA ψ₁ αBar ω₁ K S₁ 0 = K := by
  simp [modalCoeffA_def]

/-- Initial value `\bar{B}_n(0) = K_n` of the layer-2 modal amplitude (`\eqref{solEDO}`). -/
@[simp]
theorem modalCoeffB_zero (ψ₂ ω₂ K : ℝ) (S₂ : ℝ → ℝ) :
    modalCoeffB ψ₂ ω₂ K S₂ 0 = K := by
  simp [modalCoeffB_def]

private lemma hasDerivAt_exp_integral (c K : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ) :
    HasDerivAt
      (fun t ↦ Real.exp (c * t) * (K + ∫ s in (0 : ℝ)..t, S s * Real.exp (-c * s)))
      (c * (Real.exp (c * τ) * (K + ∫ s in (0 : ℝ)..τ, S s * Real.exp (-c * s))) + S τ) τ := by
  let g : ℝ → ℝ := fun s ↦ S s * Real.exp (-c * s)
  have hg : Continuous g := hS.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g τ) τ :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 τ) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hfac : HasDerivAt (fun t ↦ K + ∫ s in (0 : ℝ)..t, g s) (g τ) τ := hint.const_add K
  have hexp : HasDerivAt (fun t ↦ Real.exp (c * t)) (Real.exp (c * τ) * c) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul c).exp
  have hprod := hexp.mul hfac
  convert hprod using 1
  have hexp_cancel : Real.exp (c * τ) * Real.exp (-c * τ) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  dsimp only [g]
  calc
    c * (Real.exp (c * τ) * (K + ∫ s in (0 : ℝ)..τ, S s * Real.exp (-c * s))) + S τ
      = Real.exp (c * τ) * c * (K + ∫ s in (0 : ℝ)..τ, S s * Real.exp (-c * s)) +
          S τ * (Real.exp (c * τ) * Real.exp (-c * τ)) := by
        rw [hexp_cancel]; ring
    _ = Real.exp (c * τ) * c * (K + ∫ s in (0 : ℝ)..τ, S s * Real.exp (-c * s)) +
          Real.exp (c * τ) * (S τ * Real.exp (-c * τ)) := by ring

/-- **Layer-1 Modal ODE Verification (`\eqref{EDO}`, `\eqref{solEDO}`)**:
For continuous modal source `S₁`, `modalCoeffA` solves
`\bar{A}_n'(τ) + (\bar{\alpha} \omega_{1,n}^2 - \psi_1) \bar{A}_n(τ) = S_{1,n}(τ)`. -/
theorem modalCoeffA_hasDerivAt (ψ₁ αBar ω₁ K : ℝ) {S₁ : ℝ → ℝ} (hS₁ : Continuous S₁) (τ : ℝ) :
    HasDerivAt (modalCoeffA ψ₁ αBar ω₁ K S₁)
      ((ψ₁ - αBar * ω₁ ^ 2) * modalCoeffA ψ₁ αBar ω₁ K S₁ τ + S₁ τ) τ := by
  have hneg : -(ψ₁ - αBar * ω₁ ^ 2) = αBar * ω₁ ^ 2 - ψ₁ := by ring
  have heq : modalCoeffA ψ₁ αBar ω₁ K S₁ =
      fun t ↦ Real.exp ((ψ₁ - αBar * ω₁ ^ 2) * t) *
        (K + ∫ s in (0 : ℝ)..t, S₁ s * Real.exp (-(ψ₁ - αBar * ω₁ ^ 2) * s)) := by
    ext t
    rw [modalCoeffA_def, hneg]
  rw [heq]
  exact hasDerivAt_exp_integral (ψ₁ - αBar * ω₁ ^ 2) K hS₁ τ

/-- **Layer-2 Modal ODE Verification (`\eqref{EDO}`, `\eqref{solEDO}`)**:
For continuous modal source `S₂`, `modalCoeffB` solves
`\bar{B}_n'(τ) + (\omega_{2,n}^2 - \psi_2) \bar{B}_n(τ) = S_{2,n}(τ)`. -/
theorem modalCoeffB_hasDerivAt (ψ₂ ω₂ K : ℝ) {S₂ : ℝ → ℝ} (hS₂ : Continuous S₂) (τ : ℝ) :
    HasDerivAt (modalCoeffB ψ₂ ω₂ K S₂)
      ((ψ₂ - ω₂ ^ 2) * modalCoeffB ψ₂ ω₂ K S₂ τ + S₂ τ) τ := by
  have hneg : -(ψ₂ - ω₂ ^ 2) = ω₂ ^ 2 - ψ₂ := by ring
  have heq : modalCoeffB ψ₂ ω₂ K S₂ =
      fun t ↦ Real.exp ((ψ₂ - ω₂ ^ 2) * t) *
        (K + ∫ s in (0 : ℝ)..t, S₂ s * Real.exp (-(ψ₂ - ω₂ ^ 2) * s)) := by
    ext t
    rw [modalCoeffB_def, hneg]
  rw [heq]
  exact hasDerivAt_exp_integral (ψ₂ - ω₂ ^ 2) K hS₂ τ

namespace PhysicalParams

/-! ### Private Definitional Helpers for Exposed Parameters in `Model.lean` -/

private lemma chi1_eq (p : PhysicalParams) : p.chi1 = p.pe1 / (2 * p.alphaBar) := rfl
private lemma chi2_eq (p : PhysicalParams) : p.chi2 = p.pe2 / 2 := rfl
private lemma psi1_eq (p : PhysicalParams) : p.psi1 = p.nuBar1 - p.alphaBar * p.chi1 ^ 2 := rfl
private lemma psi2_eq (p : PhysicalParams) : p.psi2 = p.nuBar2 - p.chi2 ^ 2 := rfl
private lemma biBar1_eq (p : PhysicalParams) : p.biBar1 = p.bi1Star - p.chi1 := rfl
private lemma biBar2_eq (p : PhysicalParams) : p.biBar2 = p.bi2Star - p.chi2 := rfl
private lemma xi_eq (p : PhysicalParams) : p.xi = Real.exp (p.lBar * (p.chi1 - p.chi2)) := rfl
private lemma delta_eq (p : PhysicalParams) : p.delta = 1 + p.RBar * p.chi1 := rfl
private lemma phi_eq (p : PhysicalParams) : p.phi = p.xi * p.delta := rfl
private lemma mu_eq (p : PhysicalParams) : p.mu = p.xi * p.RBar := rfl
private lemma eta_eq (p : PhysicalParams) :
    p.eta = p.xi * (p.gamma + p.sigma * p.chi1 - p.delta * p.chi2) := rfl
private lemma varphi_eq (p : PhysicalParams) :
    p.varphi = p.xi * (p.sigma - p.RBar * p.chi2) := rfl

/-! ### Sturm-Liouville Eigenpairs (`\eqref{fs}`) and Weighted Bilayer Inner Product -/

/-- Coupled bilayer Sturm-Liouville spatial eigenvalue problem (`\eqref{fs}`) for `(f₁, f₂)`
with eigenvalue parameter `lam` on `(0, \bar{l})` and `(\bar{l}, 1)`. -/
@[expose] def IsSturmLiouvilleEigenpair (p : PhysicalParams) (lam : ℝ) (f₁ f₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f₁ ∧
  ContDiff ℝ 2 f₂ ∧
  (∀ y ∈ Set.Ioo 0 p.lBar, p.alphaBar * deriv (deriv f₁) y + p.psi1 * f₁ y = -lam ^ 2 * f₁ y) ∧
  (∀ y ∈ Set.Ioo p.lBar 1, deriv (deriv f₂) y + p.psi2 * f₂ y = -lam ^ 2 * f₂ y) ∧
  deriv f₁ 0 = p.biBar1 * f₁ 0 ∧
  deriv f₂ 1 = p.biBar2 * f₂ 1 ∧
  f₂ p.lBar = p.phi * f₁ p.lBar + p.mu * deriv f₁ p.lBar ∧
  deriv f₂ p.lBar = p.eta * f₁ p.lBar + p.varphi * deriv f₁ p.lBar

/-- Unapplied definition equivalence for `IsSturmLiouvilleEigenpair`. -/
theorem isSturmLiouvilleEigenpair_def (p : PhysicalParams) (lam : ℝ) (f₁ f₂ : ℝ → ℝ) :
    p.IsSturmLiouvilleEigenpair lam f₁ f₂ ↔
      ContDiff ℝ 2 f₁ ∧
      ContDiff ℝ 2 f₂ ∧
      (∀ y ∈ Set.Ioo 0 p.lBar,
        p.alphaBar * deriv (deriv f₁) y + p.psi1 * f₁ y = -lam ^ 2 * f₁ y) ∧
      (∀ y ∈ Set.Ioo p.lBar 1, deriv (deriv f₂) y + p.psi2 * f₂ y = -lam ^ 2 * f₂ y) ∧
      deriv f₁ 0 = p.biBar1 * f₁ 0 ∧
      deriv f₂ 1 = p.biBar2 * f₂ 1 ∧
      f₂ p.lBar = p.phi * f₁ p.lBar + p.mu * deriv f₁ p.lBar ∧
      deriv f₂ p.lBar = p.eta * f₁ p.lBar + p.varphi * deriv f₁ p.lBar := Iff.rfl

/-- Weighted bilayer `L²` inner product (`\eqref{CondOrtogonalidad}`, `\eqref{CI}`) with
interface weight `(\varphi \phi - \eta \mu) / \bar{\alpha}`. -/
@[expose] noncomputable def bilayerInner (p : PhysicalParams) (u₁ u₂ v₁ v₂ : ℝ → ℝ) : ℝ :=
  ((p.varphi * p.phi - p.eta * p.mu) / p.alphaBar) *
      (∫ y in (0 : ℝ)..p.lBar, u₁ y * v₁ y) +
    ∫ y in p.lBar..1, u₂ y * v₂ y

/-- Squared weighted bilayer `L²` norm induced by `bilayerInner` (denominator of `\eqref{CI}`). -/
@[expose] noncomputable def bilayerNormSq (p : PhysicalParams) (f₁ f₂ : ℝ → ℝ) : ℝ :=
  p.bilayerInner f₁ f₂ f₁ f₂

/-- Unapplied definition lemma for `bilayerInner`. -/
theorem bilayerInner_def (p : PhysicalParams) (u₁ u₂ v₁ v₂ : ℝ → ℝ) :
    p.bilayerInner u₁ u₂ v₁ v₂ =
      ((p.varphi * p.phi - p.eta * p.mu) / p.alphaBar) *
          (∫ y in (0 : ℝ)..p.lBar, u₁ y * v₁ y) +
        ∫ y in p.lBar..1, u₂ y * v₂ y := rfl

/-- Unapplied definition lemma for `bilayerNormSq`. -/
theorem bilayerNormSq_def (p : PhysicalParams) (f₁ f₂ : ℝ → ℝ) :
    p.bilayerNormSq f₁ f₂ = p.bilayerInner f₁ f₂ f₁ f₂ := rfl

/-- Symmetry of the weighted bilayer inner product `bilayerInner`. -/
theorem bilayerInner_symm (p : PhysicalParams) (u₁ u₂ v₁ v₂ : ℝ → ℝ) :
    p.bilayerInner u₁ u₂ v₁ v₂ = p.bilayerInner v₁ v₂ u₁ u₂ := by
  simp only [bilayerInner_def, mul_comm (u₁ _) (v₁ _), mul_comm (u₂ _) (v₂ _)]

/-- Zero left-argument evaluation of `bilayerInner`. -/
@[simp]
theorem bilayerInner_zero_left (p : PhysicalParams) (v₁ v₂ : ℝ → ℝ) :
    p.bilayerInner 0 0 v₁ v₂ = 0 := by
  simp [bilayerInner_def]

/-- Scalar homogeneity in the left argument of `bilayerInner`. -/
theorem bilayerInner_smul_left (p : PhysicalParams) (c : ℝ) (u₁ u₂ v₁ v₂ : ℝ → ℝ) :
    p.bilayerInner (fun y ↦ c * u₁ y) (fun y ↦ c * u₂ y) v₁ v₂ =
      c * p.bilayerInner u₁ u₂ v₁ v₂ := by
  simp only [bilayerInner_def, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Additivity in the left argument of `bilayerInner` for integrable products. -/
theorem bilayerInner_add_left (p : PhysicalParams) {u₁ w₁ u₂ w₂ v₁ v₂ : ℝ → ℝ}
    (hu1 : IntervalIntegrable (fun y ↦ u₁ y * v₁ y) MeasureTheory.volume 0 p.lBar)
    (hw1 : IntervalIntegrable (fun y ↦ w₁ y * v₁ y) MeasureTheory.volume 0 p.lBar)
    (hu2 : IntervalIntegrable (fun y ↦ u₂ y * v₂ y) MeasureTheory.volume p.lBar 1)
    (hw2 : IntervalIntegrable (fun y ↦ w₂ y * v₂ y) MeasureTheory.volume p.lBar 1) :
    p.bilayerInner (fun y ↦ u₁ y + w₁ y) (fun y ↦ u₂ y + w₂ y) v₁ v₂ =
      p.bilayerInner u₁ u₂ v₁ v₂ + p.bilayerInner w₁ w₂ v₁ v₂ := by
  simp only [bilayerInner_def, add_mul]
  rw [intervalIntegral.integral_add hu1 hw1, intervalIntegral.integral_add hu2 hw2]
  ring

private lemma continuousOn_finset_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → ℝ → ℝ) (t : Set ℝ) (hu : ∀ i ∈ s, ContinuousOn (u i) t) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, c i * u i y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuousOn_const.mul (hu a (Finset.mem_insert_self a s))).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity in the left argument of `bilayerInner` for continuous functions. -/
theorem bilayerInner_sum_left {ι : Type*} (p : PhysicalParams) (s : Finset ι)
    (c : ι → ℝ) (u₁ u₂ : ι → ℝ → ℝ) {v₁ v₂ : ℝ → ℝ}
    (hu1 : ∀ i ∈ s, ContinuousOn (u₁ i) (Set.Icc 0 p.lBar))
    (hu2 : ∀ i ∈ s, ContinuousOn (u₂ i) (Set.Icc p.lBar 1))
    (hv1 : ContinuousOn v₁ (Set.Icc 0 p.lBar))
    (hv2 : ContinuousOn v₂ (Set.Icc p.lBar 1)) :
    p.bilayerInner (fun y ↦ ∑ i ∈ s, c i * u₁ i y) (fun y ↦ ∑ i ∈ s, c i * u₂ i y) v₁ v₂ =
      ∑ i ∈ s, c i * p.bilayerInner (u₁ i) (u₂ i) v₁ v₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilayerInner_def]
  | @insert a s ha ih =>
    have ha1 : ContinuousOn (fun y ↦ c a * u₁ a y) (Set.Icc 0 p.lBar) :=
      continuousOn_const.mul (hu1 a (Finset.mem_insert_self a s))
    have ha2 : ContinuousOn (fun y ↦ c a * u₂ a y) (Set.Icc p.lBar 1) :=
      continuousOn_const.mul (hu2 a (Finset.mem_insert_self a s))
    have hs1 : ContinuousOn (fun y ↦ ∑ i ∈ s, c i * u₁ i y) (Set.Icc 0 p.lBar) :=
      continuousOn_finset_sum_mul s c u₁ (Set.Icc 0 p.lBar)
        fun i hi ↦ hu1 i (Finset.mem_insert_of_mem hi)
    have hs2 : ContinuousOn (fun y ↦ ∑ i ∈ s, c i * u₂ i y) (Set.Icc p.lBar 1) :=
      continuousOn_finset_sum_mul s c u₂ (Set.Icc p.lBar 1)
        fun i hi ↦ hu2 i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [p.bilayerInner_add_left
        ((ha1.mul hv1).intervalIntegrable_of_Icc (le_of_lt p.lBar_pos))
        ((hs1.mul hv1).intervalIntegrable_of_Icc (le_of_lt p.lBar_pos))
        ((ha2.mul hv2).intervalIntegrable_of_Icc (le_of_lt p.lBar_lt_one))
        ((hs2.mul hv2).intervalIntegrable_of_Icc (le_of_lt p.lBar_lt_one)),
      p.bilayerInner_smul_left,
      ih (fun i hi ↦ hu1 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hu2 i (Finset.mem_insert_of_mem hi))]

/-! ### Section 5 Orthogonality Theorem and Positivity (`\eqref{f1nj}`--`\eqref{CondOrtogonalidad}`)
-/

private lemma contDiff2_differentiable {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f := by
  simpa using hf.differentiable_iteratedDeriv 0 (by norm_num)

private lemma contDiff2_differentiable_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) := by
  simpa using hf.differentiable_iteratedDeriv 1 (by norm_num)

private lemma contDiff2_continuous_deriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h := hf.continuous_iteratedDeriv 2 (by norm_num)
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

private lemma lagrange_hasDerivAt {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (y : ℝ) :
    HasDerivAt (fun y' ↦ deriv f y' * g y' - deriv g y' * f y')
      (deriv (deriv f) y * g y - deriv (deriv g) y * f y) y := by
  have hdf : HasDerivAt f (deriv f y) y := (contDiff2_differentiable hf y).hasDerivAt
  have hd2f : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
    (contDiff2_differentiable_deriv hf y).hasDerivAt
  have hdg : HasDerivAt g (deriv g y) y := (contDiff2_differentiable hg y).hasDerivAt
  have hd2g : HasDerivAt (deriv g) (deriv (deriv g) y) y :=
    (contDiff2_differentiable_deriv hg y).hasDerivAt
  have h := (hd2f.mul hdg).sub (hd2g.mul hdf)
  convert h using 1
  ring

private lemma integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : Set.EqOn f g (Set.Ioo a b)) :
    ∫ y in a..b, f y = ∫ y in a..b, g y := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

/-- **Section 5 Weighted Bilayer Orthogonality Identity (`\eqref{CondOrtogonalidad}`)**:
For any two Sturm-Liouville eigenpairs `(lam_n, f₁ₙ, f₂ₙ)` and `(lam_j, f₁ⱼ, f₂ⱼ)` of
`\eqref{fs}`,
`(lam_j ^ 2 - lam_n ^ 2) * p.bilayerInner f₁ₙ f₂ₙ f₁ⱼ f₂ⱼ = 0`. -/
theorem sturmLiouville_bilayer_orthogonality_mul {lam_n lam_j : ℝ} {f₁ₙ f₂ₙ f₁ⱼ f₂ⱼ : ℝ → ℝ}
    (p : PhysicalParams)
    (hn : p.IsSturmLiouvilleEigenpair lam_n f₁ₙ f₂ₙ)
    (hj : p.IsSturmLiouvilleEigenpair lam_j f₁ⱼ f₂ⱼ) :
    (lam_j ^ 2 - lam_n ^ 2) * p.bilayerInner f₁ₙ f₂ₙ f₁ⱼ f₂ⱼ = 0 := by
  rcases hn with ⟨hf1n, hf2n, hode1n, hode2n, hbc0n, hbc1n, hint1n, hint2n⟩
  rcases hj with ⟨hf1j, hf2j, hode1j, hode2j, hbc0j, hbc1j, hint1j, hint2j⟩
  have hαbar : p.alphaBar ≠ 0 := ne_of_gt p.alphaBar_pos
  have hcont1 :
      Continuous (fun y ↦ deriv (deriv f₁ₙ) y * f₁ⱼ y - deriv (deriv f₁ⱼ) y * f₁ₙ y) :=
    ((contDiff2_continuous_deriv2 hf1n).mul hf1j.continuous).sub
      ((contDiff2_continuous_deriv2 hf1j).mul hf1n.continuous)
  have hcont2 :
      Continuous (fun y ↦ deriv (deriv f₂ₙ) y * f₂ⱼ y - deriv (deriv f₂ⱼ) y * f₂ₙ y) :=
    ((contDiff2_continuous_deriv2 hf2n).mul hf2j.continuous).sub
      ((contDiff2_continuous_deriv2 hf2j).mul hf2n.continuous)
  have hftc1 :
      ∫ y in (0 : ℝ)..p.lBar, (deriv (deriv f₁ₙ) y * f₁ⱼ y - deriv (deriv f₁ⱼ) y * f₁ₙ y) =
        (deriv f₁ₙ p.lBar * f₁ⱼ p.lBar - deriv f₁ⱼ p.lBar * f₁ₙ p.lBar) -
          (deriv f₁ₙ 0 * f₁ⱼ 0 - deriv f₁ⱼ 0 * f₁ₙ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ lagrange_hasDerivAt hf1n hf1j y)
      (hcont1.intervalIntegrable 0 p.lBar)
  have hftc2 :
      ∫ y in p.lBar..1, (deriv (deriv f₂ₙ) y * f₂ⱼ y - deriv (deriv f₂ⱼ) y * f₂ₙ y) =
        (deriv f₂ₙ 1 * f₂ⱼ 1 - deriv f₂ⱼ 1 * f₂ₙ 1) -
          (deriv f₂ₙ p.lBar * f₂ⱼ p.lBar - deriv f₂ⱼ p.lBar * f₂ₙ p.lBar) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ lagrange_hasDerivAt hf2n hf2j y)
      (hcont2.intervalIntegrable p.lBar 1)
  have heq1 : Set.EqOn
      (fun y ↦ deriv (deriv f₁ₙ) y * f₁ⱼ y - deriv (deriv f₁ⱼ) y * f₁ₙ y)
      (fun y ↦ ((lam_j ^ 2 - lam_n ^ 2) / p.alphaBar) * (f₁ₙ y * f₁ⱼ y))
      (Set.Ioo 0 p.lBar) := by
    intro y hy
    have h1 := hode1n y hy
    have h2 := hode1j y hy
    apply (mul_right_inj' hαbar).mp
    have hmul : p.alphaBar * ((lam_j ^ 2 - lam_n ^ 2) / p.alphaBar * (f₁ₙ y * f₁ⱼ y)) =
        (lam_j ^ 2 - lam_n ^ 2) * (f₁ₙ y * f₁ⱼ y) := by
      field_simp
    rw [hmul]
    calc
      p.alphaBar * (deriv (deriv f₁ₙ) y * f₁ⱼ y - deriv (deriv f₁ⱼ) y * f₁ₙ y)
        = (p.alphaBar * deriv (deriv f₁ₙ) y + p.psi1 * f₁ₙ y) * f₁ⱼ y -
            (p.alphaBar * deriv (deriv f₁ⱼ) y + p.psi1 * f₁ⱼ y) * f₁ₙ y := by ring
      _ = (-lam_n ^ 2 * f₁ₙ y) * f₁ⱼ y - (-lam_j ^ 2 * f₁ⱼ y) * f₁ₙ y := by rw [h1, h2]
      _ = (lam_j ^ 2 - lam_n ^ 2) * (f₁ₙ y * f₁ⱼ y) := by ring
  have heq2 : Set.EqOn
      (fun y ↦ deriv (deriv f₂ₙ) y * f₂ⱼ y - deriv (deriv f₂ⱼ) y * f₂ₙ y)
      (fun y ↦ (lam_j ^ 2 - lam_n ^ 2) * (f₂ₙ y * f₂ⱼ y))
      (Set.Ioo p.lBar 1) := by
    intro y hy
    have h1 := hode2n y hy
    have h2 := hode2j y hy
    calc
      deriv (deriv f₂ₙ) y * f₂ⱼ y - deriv (deriv f₂ⱼ) y * f₂ₙ y
        = (deriv (deriv f₂ₙ) y + p.psi2 * f₂ₙ y) * f₂ⱼ y -
            (deriv (deriv f₂ⱼ) y + p.psi2 * f₂ⱼ y) * f₂ₙ y := by ring
      _ = (-lam_n ^ 2 * f₂ₙ y) * f₂ⱼ y - (-lam_j ^ 2 * f₂ⱼ y) * f₂ₙ y := by rw [h1, h2]
      _ = (lam_j ^ 2 - lam_n ^ 2) * (f₂ₙ y * f₂ⱼ y) := by ring
  have hint_id1 :
      ((lam_j ^ 2 - lam_n ^ 2) / p.alphaBar) * (∫ y in (0 : ℝ)..p.lBar, f₁ₙ y * f₁ⱼ y) =
        deriv f₁ₙ p.lBar * f₁ⱼ p.lBar - deriv f₁ⱼ p.lBar * f₁ₙ p.lBar := by
    rw [← intervalIntegral.integral_const_mul,
      ← integral_congr_Ioo (le_of_lt p.lBar_pos) heq1, hftc1, hbc0n, hbc0j]
    ring
  have hint_id2 :
      (lam_j ^ 2 - lam_n ^ 2) * (∫ y in p.lBar..1, f₂ₙ y * f₂ⱼ y) =
        -(deriv f₂ₙ p.lBar * f₂ⱼ p.lBar - deriv f₂ⱼ p.lBar * f₂ₙ p.lBar) := by
    rw [← intervalIntegral.integral_const_mul,
      ← integral_congr_Ioo (le_of_lt p.lBar_lt_one) heq2, hftc2, hbc1n, hbc1j]
    ring
  rw [bilayerInner_def]
  have hsplit :
      (lam_j ^ 2 - lam_n ^ 2) *
          (((p.varphi * p.phi - p.eta * p.mu) / p.alphaBar) *
              (∫ y in (0 : ℝ)..p.lBar, f₁ₙ y * f₁ⱼ y) +
            ∫ y in p.lBar..1, f₂ₙ y * f₂ⱼ y) =
        (p.varphi * p.phi - p.eta * p.mu) *
            (((lam_j ^ 2 - lam_n ^ 2) / p.alphaBar) * (∫ y in (0 : ℝ)..p.lBar, f₁ₙ y * f₁ⱼ y)) +
          (lam_j ^ 2 - lam_n ^ 2) * (∫ y in p.lBar..1, f₂ₙ y * f₂ⱼ y) := by
    ring
  rw [hsplit, hint_id1, hint_id2, hint1n, hint2n, hint1j, hint2j]
  ring

/-- **Section 5 Orthogonality of Distinct-Eigenvalue Modes (`\eqref{CondOrtogonalidad}`)**:
If `(lam_n, f₁ₙ, f₂ₙ)` and `(lam_j, f₁ⱼ, f₂ⱼ)` satisfy `\eqref{fs}` with `lam_n ^ 2 ≠ lam_j ^ 2`,
then `p.bilayerInner f₁ₙ f₂ₙ f₁ⱼ f₂ⱼ = 0`. -/
theorem sturmLiouville_bilayer_orthogonality {lam_n lam_j : ℝ} {f₁ₙ f₂ₙ f₁ⱼ f₂ⱼ : ℝ → ℝ}
    (p : PhysicalParams)
    (hn : p.IsSturmLiouvilleEigenpair lam_n f₁ₙ f₂ₙ)
    (hj : p.IsSturmLiouvilleEigenpair lam_j f₁ⱼ f₂ⱼ)
    (hne : lam_n ^ 2 ≠ lam_j ^ 2) :
    p.bilayerInner f₁ₙ f₂ₙ f₁ⱼ f₂ⱼ = 0 := by
  have hmul := p.sturmLiouville_bilayer_orthogonality_mul hn hj
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Strict positivity of `p.bilayerNormSq f₁ f₂` (denominator of `\eqref{CI}`) whenever the
interface weight numerator `φ_v * φ - η * μ` is positive and `(f₁, f₂)` is continuous on the
closed layers and nonzero at some interior point of either layer. -/
theorem bilayerNormSq_pos (p : PhysicalParams) {f₁ f₂ : ℝ → ℝ}
    (hw : 0 < p.varphi * p.phi - p.eta * p.mu)
    (hc1 : ContinuousOn f₁ (Set.Icc 0 p.lBar))
    (hc2 : ContinuousOn f₂ (Set.Icc p.lBar 1))
    (hne : (∃ y ∈ Set.Ioo 0 p.lBar, f₁ y ≠ 0) ∨ (∃ y ∈ Set.Ioo p.lBar 1, f₂ y ≠ 0)) :
    0 < p.bilayerNormSq f₁ f₂ := by
  have hw_div : 0 < (p.varphi * p.phi - p.eta * p.mu) / p.alphaBar :=
    div_pos hw p.alphaBar_pos
  have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..p.lBar, f₁ y * f₁ y :=
    intervalIntegral.integral_nonneg (le_of_lt p.lBar_pos) fun y _ ↦ mul_self_nonneg (f₁ y)
  have hnn2 : 0 ≤ ∫ y in p.lBar..1, f₂ y * f₂ y :=
    intervalIntegral.integral_nonneg (le_of_lt p.lBar_lt_one) fun y _ ↦ mul_self_nonneg (f₂ y)
  rw [bilayerNormSq_def, bilayerInner_def]
  rcases hne with ⟨y₀, hy₀, hfy₀⟩ | ⟨y₀, hy₀, hfy₀⟩
  · have hpos1 : 0 < ∫ y in (0 : ℝ)..p.lBar, f₁ y * f₁ y :=
      intervalIntegral.integral_pos p.lBar_pos (hc1.mul hc1)
        (fun y _ ↦ mul_self_nonneg (f₁ y))
        ⟨y₀, Set.Ioo_subset_Icc_self hy₀, mul_self_pos.mpr hfy₀⟩
    exact add_pos_of_pos_of_nonneg (mul_pos hw_div hpos1) hnn2
  · have hpos2 : 0 < ∫ y in p.lBar..1, f₂ y * f₂ y :=
      intervalIntegral.integral_pos p.lBar_lt_one (hc2.mul hc2)
        (fun y _ ↦ mul_self_nonneg (f₂ y))
        ⟨y₀, Set.Ioo_subset_Icc_self hy₀, mul_self_pos.mpr hfy₀⟩
    exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hw_div) hnn1) hpos2

/-- Strict positivity of `p.bilayerNormSq f₁ f₂` under non-negative layer-1 advection velocity
`β₁ ≥ 0` (ensuring `1 + \bar{R} Pe₁ / \bar{\alpha} > 0` via `weight_det_pos_of_vel1_nonneg`). -/
theorem bilayerNormSq_pos_of_vel1_nonneg (p : PhysicalParams) {f₁ f₂ : ℝ → ℝ}
    (hβ₁ : 0 ≤ p.β₁)
    (hc1 : ContinuousOn f₁ (Set.Icc 0 p.lBar))
    (hc2 : ContinuousOn f₂ (Set.Icc p.lBar 1))
    (hne : (∃ y ∈ Set.Ioo 0 p.lBar, f₁ y ≠ 0) ∨ (∃ y ∈ Set.Ioo p.lBar 1, f₂ y ≠ 0)) :
    0 < p.bilayerNormSq f₁ f₂ := by
  have hw_div := p.weight_det_pos_of_vel1_nonneg hβ₁
  have hw : 0 < p.varphi * p.phi - p.eta * p.mu :=
    (div_pos_iff_of_pos_right p.alphaBar_pos).mp hw_div
  exact p.bilayerNormSq_pos hw hc1 hc2 hne

/-! ### Source Projections (`\eqref{Gs}`), Initial Coefficients (`\eqref{CI}`), and Interface -/

/-- Layer-1 modal source projection coefficient `S_{1,n}(τ)` defined in `\eqref{Gs}`. -/
@[expose] noncomputable def layerSourceCoeff1 (p : PhysicalParams)
    (f₁ : ℝ → ℝ) (sHat₁ : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..p.lBar, sHat₁ y τ * f₁ y) / ∫ y in (0 : ℝ)..p.lBar, f₁ y ^ 2

/-- Layer-2 modal source projection coefficient `S_{2,n}(τ)` defined in `\eqref{Gs}`. -/
@[expose] noncomputable def layerSourceCoeff2 (p : PhysicalParams)
    (f₂ : ℝ → ℝ) (sHat₂ : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ y in p.lBar..1, sHat₂ y τ * f₂ y) / ∫ y in p.lBar..1, f₂ y ^ 2

/-- Weighted bilayer modal source projection `S_n(τ)` using `bilayerInner` so that the coupled
interface conditions at `y = \bar{l}` are satisfied mode by mode. -/
@[expose] noncomputable def jointSourceCoeff (p : PhysicalParams)
    (f₁ f₂ : ℝ → ℝ) (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  p.bilayerInner (fun y ↦ sHat₁ y τ) (fun y ↦ sHat₂ y τ) f₁ f₂ / p.bilayerNormSq f₁ f₂

/-- Initial modal Fourier coefficient `K_n` determined by weighted bilayer projection
(`\eqref{CI}`). -/
@[expose] noncomputable def initialCoeffK (p : PhysicalParams)
    (f₁ f₂ Θ₁₀ Θ₂₀ : ℝ → ℝ) : ℝ :=
  p.bilayerInner Θ₁₀ Θ₂₀ f₁ f₂ / p.bilayerNormSq f₁ f₂

/-- Unapplied definition lemma for `layerSourceCoeff1`. -/
theorem layerSourceCoeff1_def (p : PhysicalParams)
    (f₁ : ℝ → ℝ) (sHat₁ : ℝ → ℝ → ℝ) (τ : ℝ) :
    p.layerSourceCoeff1 f₁ sHat₁ τ =
      (∫ y in (0 : ℝ)..p.lBar, sHat₁ y τ * f₁ y) / ∫ y in (0 : ℝ)..p.lBar, f₁ y ^ 2 := rfl

/-- Unapplied definition lemma for `layerSourceCoeff2`. -/
theorem layerSourceCoeff2_def (p : PhysicalParams)
    (f₂ : ℝ → ℝ) (sHat₂ : ℝ → ℝ → ℝ) (τ : ℝ) :
    p.layerSourceCoeff2 f₂ sHat₂ τ =
      (∫ y in p.lBar..1, sHat₂ y τ * f₂ y) / ∫ y in p.lBar..1, f₂ y ^ 2 := rfl

/-- Unapplied definition lemma for `jointSourceCoeff`. -/
theorem jointSourceCoeff_def (p : PhysicalParams)
    (f₁ f₂ : ℝ → ℝ) (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (τ : ℝ) :
    p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂ τ =
      p.bilayerInner (fun y ↦ sHat₁ y τ) (fun y ↦ sHat₂ y τ) f₁ f₂ /
        p.bilayerNormSq f₁ f₂ := rfl

/-- Unapplied definition lemma for `initialCoeffK`. -/
theorem initialCoeffK_def (p : PhysicalParams) (f₁ f₂ Θ₁₀ Θ₂₀ : ℝ → ℝ) :
    p.initialCoeffK f₁ f₂ Θ₁₀ Θ₂₀ =
      p.bilayerInner Θ₁₀ Θ₂₀ f₁ f₂ / p.bilayerNormSq f₁ f₂ := rfl

/-- **Initial Fourier Coefficient Recovery (`\eqref{CI}`)**:
For a finite orthogonal family of Sturm-Liouville eigenpairs `(lam i, f₁ i, f₂ i)` (`i ∈ s`)
with pairwise distinct `lam i ^ 2`, projecting the finite modal expansion
`Θ₁₀ = ∑ i ∈ s, c i * f₁ i` and `Θ₂₀ = ∑ i ∈ s, c i * f₂ i` via `initialCoeffK` recovers `c k`
for every `k ∈ s` with nonzero weighted norm squared. -/
theorem initialCoeffK_modal_sum {ι : Type*} (p : PhysicalParams) (s : Finset ι)
    (lam : ι → ℝ) (f₁ f₂ : ι → ℝ → ℝ) (c : ι → ℝ)
    (heig : ∀ i ∈ s, p.IsSturmLiouvilleEigenpair (lam i) (f₁ i) (f₂ i))
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → lam i ^ 2 ≠ lam j ^ 2)
    {k : ι} (hk : k ∈ s) (hnorm : p.bilayerNormSq (f₁ k) (f₂ k) ≠ 0) :
    p.initialCoeffK (f₁ k) (f₂ k)
        (fun y ↦ ∑ i ∈ s, c i * f₁ i y) (fun y ↦ ∑ i ∈ s, c i * f₂ i y) = c k := by
  classical
  rw [initialCoeffK_def,
    p.bilayerInner_sum_left s c f₁ f₂
      (fun i hi ↦ (heig i hi).1.continuous.continuousOn)
      (fun i hi ↦ (heig i hi).2.1.continuous.continuousOn)
      (heig k hk).1.continuous.continuousOn
      (heig k hk).2.1.continuous.continuousOn]
  have hsum :
      ∑ i ∈ s, c i * p.bilayerInner (f₁ i) (f₂ i) (f₁ k) (f₂ k) =
        c k * p.bilayerNormSq (f₁ k) (f₂ k) := by
    rw [Finset.sum_eq_single k]
    · rw [bilayerNormSq_def]
    · intro i hi hik
      rw [p.sturmLiouville_bilayer_orthogonality (heig i hi) (heig k hk) (hdist i hi k hk hik),
        mul_zero]
    · intro hnot
      exact absurd hk hnot
  rw [hsum]
  exact mul_div_cancel_right₀ (c k) hnorm

/-- When both layers use the weighted bilayer source projection `jointSourceCoeff` and the spatial
frequencies satisfy `\bar{\alpha} \omega_1^2 - \psi_1 = \omega_2^2 - \psi_2 = \lambda^2`,
`modalCoeffA` and `modalCoeffB` coincide identically in `τ`. -/
theorem modalCoeffA_eq_modalCoeffB_of_jointSource (p : PhysicalParams)
    {lam ω₁ ω₂ : ℝ}
    (hω₁ : lam ^ 2 + p.psi1 = p.alphaBar * ω₁ ^ 2)
    (hω₂ : lam ^ 2 + p.psi2 = ω₂ ^ 2)
    (K : ℝ) (f₁ f₂ : ℝ → ℝ) (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (τ : ℝ) :
    modalCoeffA p.psi1 p.alphaBar ω₁ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ =
      modalCoeffB p.psi2 ω₂ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ := by
  have he1 : p.psi1 - p.alphaBar * ω₁ ^ 2 = -lam ^ 2 := by linarith
  have he2 : p.psi2 - ω₂ ^ 2 = -lam ^ 2 := by linarith
  have he1' : p.alphaBar * ω₁ ^ 2 - p.psi1 = lam ^ 2 := by linarith
  have he2' : ω₂ ^ 2 - p.psi2 = lam ^ 2 := by linarith
  simp only [modalCoeffA_def, modalCoeffB_def, he1, he2, he1', he2']

/-- **Interface Compatibility of Weighted Bilayer Source Projection**:
With `S₁ = S₂ = p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂` and
`\bar{\alpha} \omega_1^2 - \psi_1 = \omega_2^2 - \psi_2 = \lambda^2`, the single-mode fields
`Θ₁(y, τ) = \bar{A}(τ) f₁(y)` and `Θ₂(y, τ) = \bar{B}(τ) f₂(y)` satisfy both coupled interface
conditions at `y = \bar{l}` in `\eqref{Aux1}` for all `τ`. -/
theorem jointSourceCoeff_preserves_interface (p : PhysicalParams)
    {lam ω₁ ω₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (heig : p.IsSturmLiouvilleEigenpair lam f₁ f₂)
    (hω₁ : lam ^ 2 + p.psi1 = p.alphaBar * ω₁ ^ 2)
    (hω₂ : lam ^ 2 + p.psi2 = ω₂ ^ 2)
    (K : ℝ) (sHat₁ sHat₂ : ℝ → ℝ → ℝ) (τ : ℝ) :
    let A := modalCoeffA p.psi1 p.alphaBar ω₁ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂)
    let B := modalCoeffB p.psi2 ω₂ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂)
    (B τ * f₂ p.lBar =
        p.phi * (A τ * f₁ p.lBar) + p.mu * deriv (fun y' ↦ A τ * f₁ y') p.lBar) ∧
      (deriv (fun y' ↦ B τ * f₂ y') p.lBar =
        p.eta * (A τ * f₁ p.lBar) + p.varphi * deriv (fun y' ↦ A τ * f₁ y') p.lBar) := by
  dsimp only
  have hAB :
      modalCoeffA p.psi1 p.alphaBar ω₁ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ =
        modalCoeffB p.psi2 ω₂ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ :=
    p.modalCoeffA_eq_modalCoeffB_of_jointSource hω₁ hω₂ K f₁ f₂ sHat₁ sHat₂ τ
  have hd1 : deriv (fun y' ↦
      modalCoeffA p.psi1 p.alphaBar ω₁ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ * f₁ y')
        p.lBar =
      modalCoeffA p.psi1 p.alphaBar ω₁ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ *
        deriv f₁ p.lBar := by
    have h := ((contDiff2_differentiable heig.1 p.lBar).hasDerivAt.const_mul
      (modalCoeffA p.psi1 p.alphaBar ω₁ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ))
    exact h.deriv
  have hd2 : deriv (fun y' ↦
      modalCoeffB p.psi2 ω₂ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ * f₂ y') p.lBar =
      modalCoeffB p.psi2 ω₂ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ *
        deriv f₂ p.lBar := by
    have h := ((contDiff2_differentiable heig.2.1 p.lBar).hasDerivAt.const_mul
      (modalCoeffB p.psi2 ω₂ K (p.jointSourceCoeff f₁ f₂ sHat₁ sHat₂) τ))
    exact h.deriv
  rw [hd1, hd2, ← hAB, heig.2.2.2.2.2.2.1, heig.2.2.2.2.2.2.2]
  exact ⟨by ring, by ring⟩

/-! ### Counterexample to Layerwise Source Projections (`\eqref{Gs}` vs `\eqref{Aux1}`) -/

private noncomputable def unitSlabParams : PhysicalParams where
  L := 1
  l := 1 / 3
  α₁ := 1
  α₂ := 1
  β₁ := 0
  β₂ := 0
  ν₁ := 0
  ν₂ := 0
  κ₁ := 1
  κ₂ := 1
  h₁ := 0
  h₂ := 0
  ρ₁ := 1
  ρ₂ := 1
  C₁ := 1
  C₂ := 1
  R := 0
  T_r := 1
  hL := by norm_num
  hl₀ := by norm_num
  hlL := by norm_num
  hα₁ := by norm_num
  hα₂ := by norm_num
  hκ₁ := by norm_num
  hκ₂ := by norm_num
  hρ₁ := by norm_num
  hρ₂ := by norm_num
  hC₁ := by norm_num
  hC₂ := by norm_num
  hR := by norm_num
  hTr := by norm_num
  hdiff₁ := by norm_num
  hdiff₂ := by norm_num

private lemma unitSlabParams_lBar : unitSlabParams.lBar = 1 / 3 := by
  rw [unitSlabParams.lBar_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_RBar : unitSlabParams.RBar = 0 := by
  rw [unitSlabParams.RBar_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_alphaBar : unitSlabParams.alphaBar = 1 := by
  rw [unitSlabParams.alphaBar_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_kappaBar : unitSlabParams.kappaBar = 1 := by
  rw [unitSlabParams.kappaBar_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_pe1 : unitSlabParams.pe1 = 0 := by
  rw [unitSlabParams.pe1_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_pe2 : unitSlabParams.pe2 = 0 := by
  rw [unitSlabParams.pe2_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_nuBar1 : unitSlabParams.nuBar1 = 0 := by
  rw [unitSlabParams.nuBar1_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_nuBar2 : unitSlabParams.nuBar2 = 0 := by
  rw [unitSlabParams.nuBar2_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_bi1 : unitSlabParams.bi1 = 0 := by
  rw [unitSlabParams.bi1_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_bi2 : unitSlabParams.bi2 = 0 := by
  rw [unitSlabParams.bi2_def]; dsimp [unitSlabParams]; norm_num

private lemma unitSlabParams_bi1Star : unitSlabParams.bi1Star = 0 := by
  rw [unitSlabParams.bi1Star_def, unitSlabParams_pe1, unitSlabParams_alphaBar,
    unitSlabParams_bi1, unitSlabParams_kappaBar]
  norm_num

private lemma unitSlabParams_bi2Star : unitSlabParams.bi2Star = 0 := by
  rw [unitSlabParams.bi2Star_def, unitSlabParams_pe2, unitSlabParams_bi2]
  norm_num

private lemma unitSlabParams_gamma : unitSlabParams.gamma = 0 := by
  rw [unitSlabParams.gamma_def, unitSlabParams_pe2, unitSlabParams_pe1,
    unitSlabParams_kappaBar, unitSlabParams_alphaBar]
  norm_num

private lemma unitSlabParams_sigma : unitSlabParams.sigma = 1 := by
  rw [unitSlabParams.sigma_def, unitSlabParams_kappaBar, unitSlabParams_RBar, unitSlabParams_pe2]
  norm_num

private lemma unitSlabParams_chi1 : unitSlabParams.chi1 = 0 := by
  rw [unitSlabParams.chi1_eq, unitSlabParams_pe1, unitSlabParams_alphaBar]
  norm_num

private lemma unitSlabParams_chi2 : unitSlabParams.chi2 = 0 := by
  rw [unitSlabParams.chi2_eq, unitSlabParams_pe2]
  norm_num

private lemma unitSlabParams_psi1 : unitSlabParams.psi1 = 0 := by
  rw [unitSlabParams.psi1_eq, unitSlabParams_nuBar1, unitSlabParams_alphaBar, unitSlabParams_chi1]
  norm_num

private lemma unitSlabParams_psi2 : unitSlabParams.psi2 = 0 := by
  rw [unitSlabParams.psi2_eq, unitSlabParams_nuBar2, unitSlabParams_chi2]
  norm_num

private lemma unitSlabParams_biBar1 : unitSlabParams.biBar1 = 0 := by
  rw [unitSlabParams.biBar1_eq, unitSlabParams_bi1Star, unitSlabParams_chi1]
  norm_num

private lemma unitSlabParams_biBar2 : unitSlabParams.biBar2 = 0 := by
  rw [unitSlabParams.biBar2_eq, unitSlabParams_bi2Star, unitSlabParams_chi2]
  norm_num

private lemma unitSlabParams_xi : unitSlabParams.xi = 1 := by
  rw [unitSlabParams.xi_eq, unitSlabParams_lBar, unitSlabParams_chi1, unitSlabParams_chi2]
  norm_num

private lemma unitSlabParams_delta : unitSlabParams.delta = 1 := by
  rw [unitSlabParams.delta_eq, unitSlabParams_RBar, unitSlabParams_chi1]
  norm_num

private lemma unitSlabParams_phi : unitSlabParams.phi = 1 := by
  rw [unitSlabParams.phi_eq, unitSlabParams_xi, unitSlabParams_delta]
  norm_num

private lemma unitSlabParams_mu : unitSlabParams.mu = 0 := by
  rw [unitSlabParams.mu_eq, unitSlabParams_xi, unitSlabParams_RBar]
  norm_num

private lemma unitSlabParams_eta : unitSlabParams.eta = 0 := by
  rw [unitSlabParams.eta_eq, unitSlabParams_xi, unitSlabParams_gamma, unitSlabParams_sigma,
    unitSlabParams_chi1, unitSlabParams_delta, unitSlabParams_chi2]
  norm_num

private lemma unitSlabParams_varphi : unitSlabParams.varphi = 1 := by
  rw [unitSlabParams.varphi_eq, unitSlabParams_xi, unitSlabParams_sigma,
    unitSlabParams_RBar, unitSlabParams_chi2]
  norm_num

private lemma unitSlabParams_cos_eigenpair (k : ℕ) :
    unitSlabParams.IsSturmLiouvilleEigenpair ((k : ℝ) * Real.pi)
      (fun y ↦ Real.cos ((k : ℝ) * Real.pi * y))
      (fun y ↦ Real.cos ((k : ℝ) * Real.pi * y)) := by
  set c : ℝ := (k : ℝ) * Real.pi
  let f : ℝ → ℝ := fun y ↦ Real.cos (c * y)
  have hcont2 : ContDiff ℝ 2 f :=
    (contDiff_const.mul contDiff_id).cos
  have hd1 : ∀ y : ℝ, deriv f y = -c * Real.sin (c * y) := by
    intro y
    have hlin : HasDerivAt (fun y' : ℝ ↦ c * y') c y := by
      simpa [mul_comm] using (hasDerivAt_id y).const_mul c
    have h : HasDerivAt f (-Real.sin (c * y) * c) y :=
      (Real.hasDerivAt_cos (c * y)).comp y hlin
    rw [h.deriv]
    ring
  have hd2 : ∀ y : ℝ, deriv (deriv f) y = -c ^ 2 * f y := by
    intro y
    have heq : deriv f = fun y' ↦ -c * Real.sin (c * y') := funext hd1
    rw [heq]
    have hlin : HasDerivAt (fun y' : ℝ ↦ c * y') c y := by
      simpa [mul_comm] using (hasDerivAt_id y).const_mul c
    have h : HasDerivAt (fun y' : ℝ ↦ -c * Real.sin (c * y')) (-c * (Real.cos (c * y) * c)) y :=
      ((Real.hasDerivAt_sin (c * y)).comp y hlin).const_mul (-c)
    rw [h.deriv]
    dsimp only [f]
    ring
  refine ⟨hcont2, hcont2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    rw [hd2 y, unitSlabParams_alphaBar, unitSlabParams_psi1]
    ring
  · intro y _
    rw [hd2 y, unitSlabParams_psi2]
    ring
  · rw [hd1 0, unitSlabParams_biBar1]
    simp
  · rw [hd1 1, unitSlabParams_biBar2]
    have hsin : Real.sin (c * 1) = 0 := by
      simp [c]
    rw [hsin]
    ring
  · rw [unitSlabParams_phi, unitSlabParams_mu]
    ring
  · rw [unitSlabParams_eta, unitSlabParams_varphi]
    ring

private lemma hasDerivAt_cos_pi_cos_two_pi (y : ℝ) :
    HasDerivAt
      (fun t ↦ Real.sin (Real.pi * t) / (2 * Real.pi) +
        Real.sin (3 * Real.pi * t) / (6 * Real.pi))
      (Real.cos (Real.pi * y) * Real.cos (2 * Real.pi * y)) y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi y := by
    simpa [mul_comm] using (hasDerivAt_id y).const_mul Real.pi
  have h3 : HasDerivAt (fun t : ℝ ↦ 3 * Real.pi * t) (3 * Real.pi) y := by
    simpa [mul_comm] using (hasDerivAt_id y).const_mul (3 * Real.pi)
  have hd : HasDerivAt
      (fun t ↦ Real.sin (Real.pi * t) / (2 * Real.pi) +
        Real.sin (3 * Real.pi * t) / (6 * Real.pi))
      (Real.cos (Real.pi * y) * Real.pi / (2 * Real.pi) +
        Real.cos (3 * Real.pi * y) * (3 * Real.pi) / (6 * Real.pi)) y :=
    (((Real.hasDerivAt_sin (Real.pi * y)).comp y h1).div_const (2 * Real.pi)).add
      (((Real.hasDerivAt_sin (3 * Real.pi * y)).comp y h3).div_const (6 * Real.pi))
  convert hd using 1
  have h2x : 2 * Real.pi * y = 2 * (Real.pi * y) := by ring
  have h3x : 3 * Real.pi * y = 3 * (Real.pi * y) := by ring
  rw [h2x, h3x, Real.cos_two_mul, Real.cos_three_mul]
  field_simp
  ring

private lemma integral_cos_pi_cos_two_pi_left :
    0 < ∫ y in (0 : ℝ)..(1 / 3 : ℝ), Real.cos (Real.pi * y) * Real.cos (2 * Real.pi * y) := by
  have hcont : Continuous (fun y : ℝ ↦ Real.cos (Real.pi * y) * Real.cos (2 * Real.pi * y)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_cos_pi_cos_two_pi y)
    (hcont.intervalIntegrable 0 (1 / 3))
  rw [hftc]
  have hsin_pi : Real.sin (3 * Real.pi * (1 / 3 : ℝ)) = 0 := by
    have : 3 * Real.pi * (1 / 3 : ℝ) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have harg : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero, hsin_pi, harg]
  have hsin_pos : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact div_pos hsin_pos (by linarith [Real.pi_pos])

private lemma integral_cos_pi_cos_two_pi_unit :
    ∫ y in (0 : ℝ)..1, Real.cos (Real.pi * y) * Real.cos (2 * Real.pi * y) = 0 := by
  have hcont : Continuous (fun y : ℝ ↦ Real.cos (Real.pi * y) * Real.cos (2 * Real.pi * y)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_cos_pi_cos_two_pi y)
    (hcont.intervalIntegrable 0 1)
  rw [hftc]
  have hsin3 : Real.sin (3 * Real.pi * 1) = 0 := by
    have : 3 * Real.pi * 1 = (3 : ℕ) * Real.pi := by norm_num
    rw [this, Real.sin_nat_mul_pi 3]
  rw [hsin3]
  simp [Real.sin_pi]

/-- **Source Erratum Counterexample (`\eqref{Gs}` vs `\eqref{Aux1}` Interface Conditions)**:
In `\eqref{Gs}` (`Paper_GUDRDT_23Oct2024.tex`, lines 526--530), defining `S_{1,n}(τ)` and
`S_{2,n}(τ)` by separate unweighted layer projections yields `S_{1,2}(τ) ≠ S_{2,2}(τ)` for a
pure mode-1 source on the uniform slab (`L = 1`, `l = 1/3`, `α₁ = α₂ = κ₁ = κ₂ = 1`,
`β = ν = h = R = 0`).
Consequently, with zero initial data (`K₂ = 0`), the resulting mode-2 amplitudes satisfy
`\bar{A}_2(1) ≠ \bar{B}_2(1)` and the mode-2 fields
`\bar{A}_2(1) f_{1,2}(y)` and `\bar{B}_2(1) f_{2,2}(y)` violate the continuity interface condition
`\Theta_2(\bar{l}, 1) = \phi \Theta_1(\bar{l}, 1) + \mu \partial_y \Theta_1(\bar{l}, 1)` at
`y = \bar{l} = 1/3`. -/
theorem erratum_layerwise_source_projection_discrepancy :
    ∃ (p : PhysicalParams) (lam₁ lam₂ ω₁ ω₂ : ℝ) (f₁₁ f₂₁ f₁₂ f₂₂ : ℝ → ℝ)
      (sHat₁ sHat₂ : ℝ → ℝ → ℝ),
      p.IsSturmLiouvilleEigenpair lam₁ f₁₁ f₂₁ ∧
      p.IsSturmLiouvilleEigenpair lam₂ f₁₂ f₂₂ ∧
      lam₁ ^ 2 ≠ lam₂ ^ 2 ∧
      lam₂ ^ 2 + p.psi1 = p.alphaBar * ω₁ ^ 2 ∧
      lam₂ ^ 2 + p.psi2 = ω₂ ^ 2 ∧
      (∀ y τ, sHat₁ y τ = f₁₁ y) ∧
      (∀ y τ, sHat₂ y τ = f₂₁ y) ∧
      ContDiff ℝ 2 (fun y ↦ sHat₁ y 0) ∧
      ContDiff ℝ 2 (fun y ↦ sHat₂ y 0) ∧
      (∀ τ : ℝ, p.layerSourceCoeff1 f₁₂ sHat₁ τ ≠ p.layerSourceCoeff2 f₂₂ sHat₂ τ) ∧
      let A₂ := modalCoeffA p.psi1 p.alphaBar ω₁ 0 (p.layerSourceCoeff1 f₁₂ sHat₁)
      let B₂ := modalCoeffB p.psi2 ω₂ 0 (p.layerSourceCoeff2 f₂₂ sHat₂)
      A₂ 1 ≠ B₂ 1 ∧
      B₂ 1 * f₂₂ p.lBar ≠
        p.phi * (A₂ 1 * f₁₂ p.lBar) + p.mu * deriv (fun y' ↦ A₂ 1 * f₁₂ y') p.lBar := by
  let f₁ : ℝ → ℝ := fun y ↦ Real.cos (Real.pi * y)
  let f₂ : ℝ → ℝ := fun y ↦ Real.cos (2 * Real.pi * y)
  let sHat₁ : ℝ → ℝ → ℝ := fun y _ ↦ f₁ y
  let sHat₂ : ℝ → ℝ → ℝ := fun y _ ↦ f₁ y
  have hD1_pos : 0 < ∫ y in (0 : ℝ)..unitSlabParams.lBar, f₂ y ^ 2 := by
    rw [unitSlabParams_lBar]
    have hcont : ContinuousOn (fun y ↦ f₂ y ^ 2) (Set.Icc 0 (1 / 3 : ℝ)) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun y _ ↦ sq_nonneg (f₂ y))
      ⟨0, ⟨le_refl 0, by norm_num⟩, by simp [f₂]⟩
  have hD2_pos : 0 < ∫ y in unitSlabParams.lBar..1, f₂ y ^ 2 := by
    rw [unitSlabParams_lBar]
    have hcont : ContinuousOn (fun y ↦ f₂ y ^ 2) (Set.Icc (1 / 3 : ℝ) 1) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
    exact intervalIntegral.integral_pos (by norm_num) hcont
      (fun y _ ↦ sq_nonneg (f₂ y))
      ⟨1, ⟨by norm_num, le_refl 1⟩, by simp [f₂, Real.cos_two_pi]⟩
  have hN1_pos : 0 < ∫ y in (0 : ℝ)..unitSlabParams.lBar, f₁ y * f₂ y := by
    rw [unitSlabParams_lBar]
    exact integral_cos_pi_cos_two_pi_left
  have hN_sum :
      (∫ y in (0 : ℝ)..unitSlabParams.lBar, f₁ y * f₂ y) +
        (∫ y in unitSlabParams.lBar..1, f₁ y * f₂ y) = 0 := by
    have hcont : Continuous (fun y : ℝ ↦ f₁ y * f₂ y) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 unitSlabParams.lBar)
      (hcont.intervalIntegrable unitSlabParams.lBar 1)]
    exact integral_cos_pi_cos_two_pi_unit
  have hN2_neg : (∫ y in unitSlabParams.lBar..1, f₁ y * f₂ y) < 0 := by linarith
  have hS1_pos : ∀ τ : ℝ, 0 < unitSlabParams.layerSourceCoeff1 f₂ sHat₁ τ := by
    intro τ
    rw [unitSlabParams.layerSourceCoeff1_def]
    exact div_pos hN1_pos hD1_pos
  have hS2_neg : ∀ τ : ℝ, unitSlabParams.layerSourceCoeff2 f₂ sHat₂ τ < 0 := by
    intro τ
    rw [unitSlabParams.layerSourceCoeff2_def]
    exact div_neg_of_neg_of_pos hN2_neg hD2_pos
  have heig1 : unitSlabParams.IsSturmLiouvilleEigenpair Real.pi f₁ f₁ := by
    simpa [f₁] using unitSlabParams_cos_eigenpair 1
  have heig2 : unitSlabParams.IsSturmLiouvilleEigenpair (2 * Real.pi) f₂ f₂ := by
    simpa [f₂] using unitSlabParams_cos_eigenpair 2
  refine ⟨unitSlabParams, Real.pi, 2 * Real.pi, 2 * Real.pi, 2 * Real.pi,
    f₁, f₁, f₂, f₂, sHat₁, sHat₂, heig1, heig2, ?_, ?_, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, heig1.1, heig1.1, ?_, ?_⟩
  · intro h
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [sq_nonneg Real.pi]
  · rw [unitSlabParams_psi1, unitSlabParams_alphaBar]
    ring
  · rw [unitSlabParams_psi2]
    ring
  · exact fun τ h ↦ by linarith [hS1_pos τ, hS2_neg τ]
  dsimp only
  set S₁ := unitSlabParams.layerSourceCoeff1 f₂ sHat₁
  set S₂ := unitSlabParams.layerSourceCoeff2 f₂ sHat₂
  have hA_pos :
      0 < modalCoeffA unitSlabParams.psi1 unitSlabParams.alphaBar (2 * Real.pi) 0 S₁ 1 := by
    rw [modalCoeffA_def, zero_add]
    have hcont : Continuous
        (fun s ↦ S₁ s * Real.exp ((unitSlabParams.alphaBar * (2 * Real.pi) ^ 2 -
          unitSlabParams.psi1) * s)) := by
      have hS1_const : S₁ = fun _ ↦
          (∫ y in (0 : ℝ)..unitSlabParams.lBar, f₁ y * f₂ y) /
            ∫ y in (0 : ℝ)..unitSlabParams.lBar, f₂ y ^ 2 := by
        ext τ; rfl
      rw [hS1_const]
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hint_pos : 0 < ∫ s in (0 : ℝ)..1,
        S₁ s * Real.exp ((unitSlabParams.alphaBar * (2 * Real.pi) ^ 2 -
          unitSlabParams.psi1) * s) :=
      intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun s _ ↦ mul_nonneg (le_of_lt (hS1_pos s)) (le_of_lt (Real.exp_pos _)))
        ⟨0, ⟨le_refl 0, zero_le_one⟩, mul_pos (hS1_pos 0) (Real.exp_pos _)⟩
    exact mul_pos (Real.exp_pos _) hint_pos
  have hB_neg : modalCoeffB unitSlabParams.psi2 (2 * Real.pi) 0 S₂ 1 < 0 := by
    rw [modalCoeffB_def, zero_add]
    have hcont : Continuous
        (fun s ↦ (-S₂ s) * Real.exp (((2 * Real.pi) ^ 2 - unitSlabParams.psi2) * s)) := by
      have hS2_const : S₂ = fun _ ↦
          (∫ y in unitSlabParams.lBar..1, f₁ y * f₂ y) /
            ∫ y in unitSlabParams.lBar..1, f₂ y ^ 2 := by
        ext τ; rfl
      rw [hS2_const]
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hint_neg : ∫ s in (0 : ℝ)..1,
        S₂ s * Real.exp (((2 * Real.pi) ^ 2 - unitSlabParams.psi2) * s) < 0 := by
      have hpos : 0 < ∫ s in (0 : ℝ)..1,
          (-S₂ s) * Real.exp (((2 * Real.pi) ^ 2 - unitSlabParams.psi2) * s) :=
        intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
          (fun s _ ↦ mul_nonneg (by linarith [hS2_neg s]) (le_of_lt (Real.exp_pos _)))
          ⟨0, ⟨le_refl 0, zero_le_one⟩, mul_pos (by linarith [hS2_neg 0]) (Real.exp_pos _)⟩
      have hneg_int :
          (∫ s in (0 : ℝ)..1,
            (-S₂ s) * Real.exp (((2 * Real.pi) ^ 2 - unitSlabParams.psi2) * s)) =
          -(∫ s in (0 : ℝ)..1,
            S₂ s * Real.exp (((2 * Real.pi) ^ 2 - unitSlabParams.psi2) * s)) := by
        simp_rw [neg_mul]
        exact intervalIntegral.integral_neg
      linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hint_neg
  refine ⟨by linarith, ?_⟩
  rw [unitSlabParams_phi, unitSlabParams_mu, one_mul, zero_mul, add_zero]
  have hf2_ne : f₂ unitSlabParams.lBar ≠ 0 := by
    rw [unitSlabParams_lBar]
    dsimp only [f₂]
    have harg : 2 * Real.pi * (1 / 3 : ℝ) = 2 * (Real.pi / 3) := by ring
    rw [harg, Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  intro heq
  have hAB : modalCoeffB unitSlabParams.psi2 (2 * Real.pi) 0 S₂ 1 =
      modalCoeffA unitSlabParams.psi1 unitSlabParams.alphaBar (2 * Real.pi) 0 S₁ 1 :=
    (mul_left_inj' hf2_ne).mp heq
  linarith

/-! ### Section 6 Consistency Reduction (`s₁ = s₂ = 0`, `R = 0`, `\eqref{Sol2}`--`\eqref{Aux1bis2}`)
-/

/-- **Section 6 Zero-Resistance Parameter Reduction (`\eqref{Aux1bis2}`)**:
When the interfacial thermal contact resistance vanishes (`p.R = 0`), the auxiliary interface
parameters reduce to `\bar{R} = 0`, `\delta = 1`, `\phi = \xi`, `\mu = 0`,
`\varphi = \xi \bar{\kappa}`, and `\eta = \xi (\gamma + \bar{\kappa} \chi_1 - \chi_2)`. -/
theorem consistency_zero_resistance_params (p : PhysicalParams) (hR : p.R = 0) :
    p.RBar = 0 ∧
    p.delta = 1 ∧
    p.phi = p.xi ∧
    p.mu = 0 ∧
    p.varphi = p.xi * p.kappaBar ∧
    p.eta = p.xi * (p.gamma + p.kappaBar * p.chi1 - p.chi2) := by
  have hRBar : p.RBar = 0 := by rw [p.RBar_def, hR, zero_div]
  have hdelta : p.delta = 1 := by rw [p.delta_eq, hRBar]; ring
  have hphi : p.phi = p.xi := by rw [p.phi_eq, hdelta]; ring
  have hmu : p.mu = 0 := by rw [p.mu_eq, hRBar]; ring
  have hsigma : p.sigma = p.kappaBar := by rw [p.sigma_def, hRBar]; ring
  have hvarphi : p.varphi = p.xi * p.kappaBar := by rw [p.varphi_eq, hsigma, hRBar]; ring
  have heta : p.eta = p.xi * (p.gamma + p.kappaBar * p.chi1 - p.chi2) := by
    rw [p.eta_eq, hsigma, hdelta]; ring
  exact ⟨hRBar, hdelta, hphi, hmu, hvarphi, heta⟩

/-- **Section 6 Homogeneous Modal Collapse (`\eqref{Sol2}`)**:
When the external heat sources vanish (`sHat₁ = 0`, `sHat₂ = 0`), all modal source projections
vanish (`S_{1,n} = S_{2,n} = S_n = 0`), and when
`\bar{\alpha} \omega_1^2 - \psi_1 = \omega_2^2 - \psi_2 = \lambda^2`, both modal amplitudes
collapse to `\bar{A}_n(τ) = \bar{B}_n(τ) = K_n \exp(-\lambda_n^2 τ)`. -/
theorem consistency_zero_source_modal_collapse (p : PhysicalParams)
    {lam ω₁ ω₂ : ℝ}
    (hω₁ : lam ^ 2 + p.psi1 = p.alphaBar * ω₁ ^ 2)
    (hω₂ : lam ^ 2 + p.psi2 = ω₂ ^ 2)
    (K : ℝ) (f₁ f₂ : ℝ → ℝ) (τ : ℝ) :
    p.layerSourceCoeff1 f₁ 0 τ = 0 ∧
    p.layerSourceCoeff2 f₂ 0 τ = 0 ∧
    p.jointSourceCoeff f₁ f₂ 0 0 τ = 0 ∧
    modalCoeffA p.psi1 p.alphaBar ω₁ K 0 τ = K * Real.exp (-lam ^ 2 * τ) ∧
    modalCoeffB p.psi2 ω₂ K 0 τ = K * Real.exp (-lam ^ 2 * τ) := by
  have he1 : p.psi1 - p.alphaBar * ω₁ ^ 2 = -lam ^ 2 := by linarith
  have he2 : p.psi2 - ω₂ ^ 2 = -lam ^ 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [layerSourceCoeff1_def]
  · simp [layerSourceCoeff2_def]
  · simp [jointSourceCoeff_def, bilayerInner_def]
  · simp only [modalCoeffA_def, he1, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero,
      add_zero]
    ring
  · simp only [modalCoeffB_def, he2, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero,
      add_zero]
    ring

/-- **Section 6 Zero-Resistance Interface Continuity**:
When `p.R = 0`, the dimensionless interface jump condition reduces to continuous temperature
`θ₂(\bar{l}, τ) = θ₁(\bar{l}, τ)` (matching Jain et al.), and the advection-removed interface
conditions reduce to `Θ₂(\bar{l}, τ) = \xi Θ₁(\bar{l}, τ)` and
`\partial_y Θ₂(\bar{l}, τ) = \xi (\gamma + \bar{\kappa} \chi_1 - \chi_2) Θ₁(\bar{l}, τ) +`
`\xi \bar{\kappa} \partial_y Θ₁(\bar{l}, τ)`. -/
theorem consistency_zero_resistance_interface (p : PhysicalParams) (hR : p.R = 0)
    (θ₁ θ₂ Θ₁ Θ₂ : ℝ → ℝ → ℝ) (τ : ℝ) :
    (θ₂ p.lBar τ = θ₁ p.lBar τ + p.RBar * deriv (fun y' ↦ θ₁ y' τ) p.lBar ↔
      θ₂ p.lBar τ = θ₁ p.lBar τ) ∧
    (Θ₂ p.lBar τ = p.phi * Θ₁ p.lBar τ + p.mu * deriv (fun y' ↦ Θ₁ y' τ) p.lBar ↔
      Θ₂ p.lBar τ = p.xi * Θ₁ p.lBar τ) ∧
    (deriv (fun y' ↦ Θ₂ y' τ) p.lBar =
        p.eta * Θ₁ p.lBar τ + p.varphi * deriv (fun y' ↦ Θ₁ y' τ) p.lBar ↔
      deriv (fun y' ↦ Θ₂ y' τ) p.lBar =
        p.xi * (p.gamma + p.kappaBar * p.chi1 - p.chi2) * Θ₁ p.lBar τ +
          p.xi * p.kappaBar * deriv (fun y' ↦ Θ₁ y' τ) p.lBar) := by
  rcases p.consistency_zero_resistance_params hR with ⟨hRBar, _, hphi, hmu, hvarphi, heta⟩
  simp [hRBar, hphi, hmu, hvarphi, heta]

end PhysicalParams

end

end Papers.arxiv_2410_19018
