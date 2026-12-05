module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spacetime Differential Operators, Potentials, and Characteristic Coordinates

Foundational definitions and calculus lemmas for F. Blaschke, T. Romańczukiewicz, K. Sławińska,
and A. Wereszczyński, *Oscillons from $Q$-balls through renormalization* (`arXiv:2410.24109v1`),
built on `PaperLib.Analysis.Calculus.PlanarPartial` (`partialFst` for $\partial_t$ and
`partialSnd` for $\partial_x$ on $\mathbb{R} \times \mathbb{R} \to E$).

## Main declarations

* `waveOp`, `kleinGordonOp`: the (1+1)-dimensional d'Alembertian $\partial_t^2 - \partial_x^2$ and
  Klein–Gordon operator $\partial_t^2 - \partial_x^2 + 1$.
* `minkowskiGradSq`, `minkowskiBilinear`, `minkowskiNormGradSq`: Lorentzian quadratic and
  bilinear forms $(\partial_t u)^2 - (\partial_x u)^2$, $\partial_t u \partial_t v - \partial_x u
  \partial_x v$, and $|\partial_t \psi|^2 - |\partial_x \psi|^2$.
* `twoRe`, `kleinGordonOp_twoRe`: real part pairing $z + \bar{z}$ and its commutation with
  `kleinGordonOp`.
* `cubicQuadPotential`, `cubicQuadPotentialDeriv`, `alphaCoeff`, `betaCoeff`, `phi3Potential`,
  `doubleWellPhi4Potential`, `exoticPhi6Potential`: scalar potentials around $\phi = 0$ and the
  RG coefficients $\alpha, \beta$.
* `charFreq`, `charCoord`, `charCoord_involutive`: characteristic coordinates
  $(\theta, \bar{\theta}) = (Qx - \Omega t, \Omega x - Qt)$ with $\Omega = \sqrt{Q^2 + 1}$.
* `kleinGordonOp_cexp_planePhase`: exact action of $\partial^2 + 1$ on plane-wave harmonics
  $\mathrm{e}^{\mathrm{i} m \theta}$.
* `waveOp_comp_charCoord`, `kleinGordonOp_comp_charCoord_mul_cexp`: Lorentz invariance of
  $\partial^2$ under `charCoord` and the exact RG transformation identity
  $(\partial^2 + 1)(f(\theta,\bar\theta)\mathrm{e}^{\mathrm{i}\theta}) =
  \mathrm{e}^{\mathrm{i}\theta}(2\mathrm{i}\partial_\theta f + \partial_\theta^2 f -
  \partial_{\bar\theta}^2 f)$.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section III (`\label{sec:III}`,
  lines 224–337): Eq. (1), $\theta, \bar{\theta}, \Omega, \alpha, \beta$, and Eq. (13)
  characteristic identity.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### 1. Spacetime Differential Operators and Minkowski Forms -/

section WaveOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The (1+1)-dimensional wave operator (d'Alembertian)
`waveOp φ (t, x) = ∂_t^2 φ(t, x) - ∂_x^2 φ(t, x)` on `ℝ × ℝ → E`, where the first coordinate is
time `t` and the second coordinate is space `x`. -/
def waveOp (φ : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  partialFst (partialFst φ) p - partialSnd (partialSnd φ) p

/-- Definitional unfolding of `waveOp`. -/
theorem waveOp_def (φ : ℝ × ℝ → E) (p : ℝ × ℝ) :
    waveOp φ p = partialFst (partialFst φ) p - partialSnd (partialSnd φ) p := by rfl

/-- The (1+1)-dimensional Klein–Gordon operator `(∂_t^2 - ∂_x^2 + 1) φ` on `ℝ × ℝ → E`. -/
def kleinGordonOp (φ : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  waveOp φ p + φ p

/-- Definitional unfolding of `kleinGordonOp`. -/
theorem kleinGordonOp_def (φ : ℝ × ℝ → E) (p : ℝ × ℝ) :
    kleinGordonOp φ p = waveOp φ p + φ p := by rfl

@[simp]
theorem waveOp_zero (p : ℝ × ℝ) : waveOp (fun _ : ℝ × ℝ ↦ (0 : E)) p = 0 := by
  have h1 : partialFst (fun _ : ℝ × ℝ ↦ (0 : E)) = fun _ ↦ 0 := funext fun q ↦ partialFst_const 0 q
  have h2 : partialSnd (fun _ : ℝ × ℝ ↦ (0 : E)) = fun _ ↦ 0 := funext fun q ↦ partialSnd_const 0 q
  simp [waveOp_def, h1, h2]

@[simp]
theorem kleinGordonOp_zero (p : ℝ × ℝ) : kleinGordonOp (fun _ : ℝ × ℝ ↦ (0 : E)) p = 0 := by
  simp [kleinGordonOp_def]

@[simp]
theorem waveOp_const (c : E) (p : ℝ × ℝ) : waveOp (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  have h1 : partialFst (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext fun q ↦ partialFst_const c q
  have h2 : partialSnd (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := funext fun q ↦ partialSnd_const c q
  simp [waveOp_def, h1, h2]

@[simp]
theorem kleinGordonOp_const (c : E) (p : ℝ × ℝ) : kleinGordonOp (fun _ : ℝ × ℝ ↦ c) p = c := by
  simp [kleinGordonOp_def]

/-- Congruence of `waveOp` on an open neighborhood of `p`. -/
theorem waveOp_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ ψ : ℝ × ℝ → E}
    (h : EqOn φ ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp φ p = waveOp ψ p := by
  rw [waveOp_def, waveOp_def]
  have h1 : EqOn (partialFst φ) (partialFst ψ) Ω := fun q hq ↦ partialFst_congrOn hΩ hq h
  have h2 : EqOn (partialSnd φ) (partialSnd ψ) Ω := fun q hq ↦ partialSnd_congrOn hΩ hq h
  rw [partialFst_congrOn hΩ hp h1, partialSnd_congrOn hΩ hp h2]

/-- Congruence of `kleinGordonOp` on an open neighborhood of `p`. -/
theorem kleinGordonOp_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ ψ : ℝ × ℝ → E}
    (h : EqOn φ ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp φ p = kleinGordonOp ψ p := by
  simp only [kleinGordonOp_def, waveOp_congrOn hΩ h hp, h hp]

/-- Any bounded `ℝ`-linear map `L : E →L[ℝ] F` commutes with `partialFst` on slice-differentiable
functions. -/
theorem partialFst_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {φ : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ (fun x ↦ φ (x, p.2)) p.1) :
    partialFst (fun q ↦ L (φ q)) p = L (partialFst φ p) :=
  (L.hasFDerivAt.comp_hasDerivAt p.1 hφ.hasDerivAt).deriv

/-- Any bounded `ℝ`-linear map `L : E →L[ℝ] F` commutes with `partialSnd` on slice-differentiable
functions. -/
theorem partialSnd_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {φ : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ (p.1, y)) p.2) :
    partialSnd (fun q ↦ L (φ q)) p = L (partialSnd φ p) :=
  (L.hasFDerivAt.comp_hasDerivAt p.2 hφ.hasDerivAt).deriv

private lemma contDiffOn_one_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) : ContDiffOn ℝ 1 (partialFst φ) Ω := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  exact (h2 ▸ hφ).partialFst hΩ

private lemma contDiffOn_one_partialSnd {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) : ContDiffOn ℝ 1 (partialSnd φ) Ω := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  exact (h2 ▸ hφ).partialSnd hΩ

/-- Any bounded `ℝ`-linear map commutes with `waveOp` on `C²` maps on an open set. -/
theorem waveOp_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp (fun q ↦ L (φ q)) p = L (waveOp φ p) := by
  have h1 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hf : EqOn (partialFst (fun q ↦ L (φ q))) (fun q ↦ L (partialFst φ q)) Ω := fun q hq ↦
    partialFst_clm_comp L (hφ.differentiableAt_fst hΩ h1 hq)
  have hs : EqOn (partialSnd (fun q ↦ L (φ q))) (fun q ↦ L (partialSnd φ q)) Ω := fun q hq ↦
    partialSnd_clm_comp L (hφ.differentiableAt_snd hΩ h1 hq)
  rw [waveOp_def, partialFst_congrOn hΩ hp hf, partialSnd_congrOn hΩ hp hs]
  rw [partialFst_clm_comp L ((contDiffOn_one_partialFst hΩ hφ).differentiableAt_fst hΩ le_rfl hp)]
  rw [partialSnd_clm_comp L ((contDiffOn_one_partialSnd hΩ hφ).differentiableAt_snd hΩ le_rfl hp)]
  rw [← map_sub, waveOp_def]

/-- Any bounded `ℝ`-linear map commutes with `kleinGordonOp` on `C²` maps on an open set. -/
theorem kleinGordonOp_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp (fun q ↦ L (φ q)) p = L (kleinGordonOp φ p) := by
  simp only [kleinGordonOp_def, waveOp_clm_comp L hΩ hφ hp, map_add]

/-- Additivity of `waveOp` for `C²` maps on an open neighborhood of `p`. -/
theorem waveOp_add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ ψ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp (fun q ↦ φ q + ψ q) p = waveOp φ p + waveOp ψ p := by
  have h1 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hφ0 := hφ.of_le h1
  have hψ0 := hψ.of_le h1
  have hφ₁ := contDiffOn_one_partialFst hΩ hφ
  have hψ₁ := contDiffOn_one_partialFst hΩ hψ
  have hφ₂ := contDiffOn_one_partialSnd hΩ hφ
  have hψ₂ := contDiffOn_one_partialSnd hΩ hψ
  have hf : EqOn (partialFst (fun q ↦ φ q + ψ q)) (fun q ↦ partialFst φ q + partialFst ψ q) Ω :=
    fun q hq ↦ hφ0.partialFst_add hψ0 hΩ hq
  have hs : EqOn (partialSnd (fun q ↦ φ q + ψ q)) (fun q ↦ partialSnd φ q + partialSnd ψ q) Ω :=
    fun q hq ↦ hφ0.partialSnd_add hψ0 hΩ hq
  rw [waveOp_def, partialFst_congrOn hΩ hp hf, partialSnd_congrOn hΩ hp hs]
  rw [hφ₁.partialFst_add hψ₁ hΩ hp, hφ₂.partialSnd_add hψ₂ hΩ hp, waveOp_def, waveOp_def]
  abel

/-- Additivity of `kleinGordonOp` for `C²` maps on an open neighborhood of `p`. -/
theorem kleinGordonOp_add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ ψ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp (fun q ↦ φ q + ψ q) p = kleinGordonOp φ p + kleinGordonOp ψ p := by
  simp only [kleinGordonOp_def, waveOp_add hΩ hφ hψ hp]
  abel

/-- Negation commutes with `waveOp`. -/
theorem waveOp_neg (φ : ℝ × ℝ → E) (p : ℝ × ℝ) :
    waveOp (fun q ↦ -φ q) p = -waveOp φ p := by
  have h1 : partialFst (fun q ↦ -φ q) = fun q ↦ -partialFst φ q := by
    ext q; exact partialFst_neg φ q
  have h2 : partialSnd (fun q ↦ -φ q) = fun q ↦ -partialSnd φ q := by
    ext q; exact partialSnd_neg φ q
  simp [waveOp_def, h1, h2, sub_eq_add_neg, add_comm]

/-- Negation commutes with `kleinGordonOp`. -/
theorem kleinGordonOp_neg (φ : ℝ × ℝ → E) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ -φ q) p = -kleinGordonOp φ p := by
  simp only [kleinGordonOp_def, waveOp_neg]
  abel

/-- Real scalar multiplication commutes with `waveOp`. -/
theorem waveOp_const_smul (c : ℝ) (φ : ℝ × ℝ → E) (p : ℝ × ℝ) :
    waveOp (fun q ↦ c • φ q) p = c • waveOp φ p := by
  have h1 : partialFst (fun q ↦ c • φ q) = fun q ↦ c • partialFst φ q := by
    ext q; exact partialFst_const_smul c φ q
  have h2 : partialSnd (fun q ↦ c • φ q) = fun q ↦ c • partialSnd φ q := by
    ext q; exact partialSnd_const_smul c φ q
  simp [waveOp_def, h1, h2, smul_sub]

/-- Real scalar multiplication commutes with `kleinGordonOp`. -/
theorem kleinGordonOp_const_smul (c : ℝ) (φ : ℝ × ℝ → E) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ c • φ q) p = c • kleinGordonOp φ p := by
  simp only [kleinGordonOp_def, waveOp_const_smul, smul_add]

/-- Subtraction law for `waveOp` on `C²` maps. -/
theorem waveOp_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ ψ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp (fun q ↦ φ q - ψ q) p = waveOp φ p - waveOp ψ p := by
  have hsub : (fun q ↦ φ q - ψ q) = (fun q ↦ φ q + (-ψ q)) := funext fun q ↦ sub_eq_add_neg _ _
  rw [hsub, waveOp_add hΩ hφ hψ.neg hp, waveOp_neg, sub_eq_add_neg]

/-- Subtraction law for `kleinGordonOp` on `C²` maps. -/
theorem kleinGordonOp_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ ψ : ℝ × ℝ → E}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp (fun q ↦ φ q - ψ q) p = kleinGordonOp φ p - kleinGordonOp ψ p := by
  simp only [kleinGordonOp_def, waveOp_sub hΩ hφ hψ hp]
  abel

end WaveOperators

section ComplexWaveOperators

/-- Minkowski Lorentzian squared gradient `∂_t ψ ^ 2 - ∂_x ψ ^ 2` for `ψ : ℝ × ℝ → ℂ`. -/
def minkowskiGradSq (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialFst ψ p ^ 2 - partialSnd ψ p ^ 2

/-- Definitional unfolding of `minkowskiGradSq`. -/
theorem minkowskiGradSq_def (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    minkowskiGradSq ψ p = partialFst ψ p ^ 2 - partialSnd ψ p ^ 2 := by rfl

/-- Minkowski Lorentzian bilinear gradient pairing `∂_t u * ∂_t v - ∂_x u * ∂_x v`. -/
def minkowskiBilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Mul F]
    (u v : ℝ × ℝ → F) (p : ℝ × ℝ) : F :=
  partialFst u p * partialFst v p - partialSnd u p * partialSnd v p

/-- Definitional unfolding of `minkowskiBilinear`. -/
theorem minkowskiBilinear_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Mul F]
    (u v : ℝ × ℝ → F) (p : ℝ × ℝ) :
    minkowskiBilinear u v p =
      partialFst u p * partialFst v p - partialSnd u p * partialSnd v p := by
  rfl

/-- Real kinetic-gradient density `‖∂_t ψ‖ ^ 2 - ‖∂_x ψ‖ ^ 2` for `ψ : ℝ × ℝ → ℂ`. -/
def minkowskiNormGradSq (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖partialFst ψ p‖ ^ 2 - ‖partialSnd ψ p‖ ^ 2

/-- Definitional unfolding of `minkowskiNormGradSq`. -/
theorem minkowskiNormGradSq_def (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    minkowskiNormGradSq ψ p = ‖partialFst ψ p‖ ^ 2 - ‖partialSnd ψ p‖ ^ 2 := by rfl

/-- Twice the real part `z ↦ 2 * z.re = z + star z`, representing `+ c.c.` in physics notation. -/
def twoRe (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  2 * (ψ p).re

/-- Definitional unfolding of `twoRe`. -/
theorem twoRe_def (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    twoRe ψ p = 2 * (ψ p).re := by rfl

@[simp]
theorem twoRe_eq_add_conj (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ((twoRe ψ p : ℝ) : ℂ) = ψ p + starRingEnd ℂ (ψ p) := by
  rw [twoRe_def, ← Complex.add_conj]

/-- Complex scalar multiplication commutes with `waveOp` on `C²` maps. -/
theorem waveOp_const_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (c : ℂ) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp (fun q ↦ c * ψ q) p = c * waveOp ψ p :=
  waveOp_clm_comp (ContinuousLinearMap.mul ℝ ℂ c) hΩ hψ hp

/-- Complex scalar multiplication commutes with `kleinGordonOp` on `C²` maps. -/
theorem kleinGordonOp_const_mul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (c : ℂ) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp (fun q ↦ c * ψ q) p = c * kleinGordonOp ψ p :=
  kleinGordonOp_clm_comp (ContinuousLinearMap.mul ℝ ℂ c) hΩ hψ hp

/-- Complex conjugation commutes with `waveOp` on `C²` maps. -/
theorem waveOp_conj {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp (fun q ↦ starRingEnd ℂ (ψ q)) p = starRingEnd ℂ (waveOp ψ p) :=
  waveOp_clm_comp Complex.conjCLE.toContinuousLinearMap hΩ hψ hp

/-- Complex conjugation commutes with `kleinGordonOp` on `C²` maps. -/
theorem kleinGordonOp_conj {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp (fun q ↦ starRingEnd ℂ (ψ q)) p = starRingEnd ℂ (kleinGordonOp ψ p) :=
  kleinGordonOp_clm_comp Complex.conjCLE.toContinuousLinearMap hΩ hψ hp

/-- `waveOp` commutes with `twoRe` on `C²` complex fields. -/
theorem waveOp_twoRe {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp (twoRe ψ) p = 2 * (waveOp ψ p).re := by
  have hre : waveOp (fun q ↦ (ψ q).re) p = (waveOp ψ p).re :=
    waveOp_clm_comp Complex.reCLM hΩ hψ hp
  have htwo : twoRe ψ = fun q ↦ (2 : ℝ) • (ψ q).re := funext fun q ↦ by simp [twoRe_def]
  rw [htwo, waveOp_const_smul, hre, smul_eq_mul]

/-- `kleinGordonOp` commutes with `twoRe` on `C²` complex fields. -/
theorem kleinGordonOp_twoRe {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp (twoRe ψ) p = 2 * (kleinGordonOp ψ p).re := by
  simp only [kleinGordonOp_def, waveOp_twoRe hΩ hψ hp, twoRe_def, Complex.add_re]
  ring

/-- Product rule for `partialFst` of `ℂ`-valued functions. -/
theorem partialFst_cmul {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun t ↦ F (t, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun t ↦ G (t, p.2)) p.1) :
    partialFst (fun q ↦ F q * G q) p = partialFst F p * G p + F p * partialFst G p :=
  (hF.hasDerivAt.fun_mul hG.hasDerivAt).deriv

/-- Product rule for `partialSnd` of `ℂ`-valued functions. -/
theorem partialSnd_cmul {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (fun x ↦ F (p.1, x)) p.2)
    (hG : DifferentiableAt ℝ (fun x ↦ G (p.1, x)) p.2) :
    partialSnd (fun q ↦ F q * G q) p = partialSnd F p * G p + F p * partialSnd G p :=
  (hF.hasDerivAt.fun_mul hG.hasDerivAt).deriv

/-- Leibniz rule for `waveOp` of a complex product `F * G` on an open `C²` domain. -/
theorem waveOp_cmul {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → ℂ}
    (hF : ContDiffOn ℝ 2 F Ω) (hG : ContDiffOn ℝ 2 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    waveOp (fun q ↦ F q * G q) p =
      waveOp F p * G p + 2 * minkowskiBilinear F G p + F p * waveOp G p := by
  have h1 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hF₁ := contDiffOn_one_partialFst hΩ hF
  have hG₁ := contDiffOn_one_partialFst hΩ hG
  have hF₂ := contDiffOn_one_partialSnd hΩ hF
  have hG₂ := contDiffOn_one_partialSnd hΩ hG
  have hft : EqOn (partialFst (fun q ↦ F q * G q))
      (fun q ↦ partialFst F q * G q + F q * partialFst G q) Ω := fun q hq ↦
    partialFst_cmul (hF.differentiableAt_fst hΩ h1 hq) (hG.differentiableAt_fst hΩ h1 hq)
  have hfx : EqOn (partialSnd (fun q ↦ F q * G q))
      (fun q ↦ partialSnd F q * G q + F q * partialSnd G q) Ω := fun q hq ↦
    partialSnd_cmul (hF.differentiableAt_snd hΩ h1 hq) (hG.differentiableAt_snd hΩ h1 hq)
  rw [waveOp_def, partialFst_congrOn hΩ hp hft, partialSnd_congrOn hΩ hp hfx]
  have dF1t := hF₁.differentiableAt_fst hΩ le_rfl hp
  have dG1t := hG₁.differentiableAt_fst hΩ le_rfl hp
  have dFt := hF.differentiableAt_fst hΩ h1 hp
  have dGt := hG.differentiableAt_fst hΩ h1 hp
  have dF2x := hF₂.differentiableAt_snd hΩ le_rfl hp
  have dG2x := hG₂.differentiableAt_snd hΩ le_rfl hp
  have dFx := hF.differentiableAt_snd hΩ h1 hp
  have dGx := hG.differentiableAt_snd hΩ h1 hp
  rw [partialFst_add (dF1t.fun_mul dGt) (dFt.fun_mul dG1t),
    partialSnd_add (dF2x.fun_mul dGx) (dFx.fun_mul dG2x)]
  rw [partialFst_cmul dF1t dGt, partialFst_cmul dFt dG1t,
    partialSnd_cmul dF2x dGx, partialSnd_cmul dFx dG2x]
  simp only [waveOp_def, minkowskiBilinear_def]
  ring

end ComplexWaveOperators

/-! ### 2. Scalar Field Potentials and RG Coefficients -/

section Potentials

/-- Truncated cubic-quartic scalar potential
`V(φ) = φ ^ 2 / 2 - a₃ * φ ^ 3 / 3 - a₄ * φ ^ 4 / 4` from Eq. (1). -/
def cubicQuadPotential (a₃ a₄ φ : ℝ) : ℝ :=
  φ ^ 2 / 2 - a₃ * φ ^ 3 / 3 - a₄ * φ ^ 4 / 4

/-- Definitional unfolding of `cubicQuadPotential`. -/
theorem cubicQuadPotential_def (a₃ a₄ φ : ℝ) :
    cubicQuadPotential a₃ a₄ φ = φ ^ 2 / 2 - a₃ * φ ^ 3 / 3 - a₄ * φ ^ 4 / 4 := by rfl

/-- Derivative `V'(φ) = φ - a₃ * φ ^ 2 - a₄ * φ ^ 3` of `cubicQuadPotential a₃ a₄`. -/
def cubicQuadPotentialDeriv (a₃ a₄ φ : ℝ) : ℝ :=
  φ - a₃ * φ ^ 2 - a₄ * φ ^ 3

/-- Definitional unfolding of `cubicQuadPotentialDeriv`. -/
theorem cubicQuadPotentialDeriv_def (a₃ a₄ φ : ℝ) :
    cubicQuadPotentialDeriv a₃ a₄ φ = φ - a₃ * φ ^ 2 - a₄ * φ ^ 3 := by rfl

/-- `cubicQuadPotential a₃ a₄` has exact derivative `cubicQuadPotentialDeriv a₃ a₄`. -/
theorem hasDerivAt_cubicQuadPotential (a₃ a₄ φ : ℝ) :
    HasDerivAt (cubicQuadPotential a₃ a₄) (cubicQuadPotentialDeriv a₃ a₄ φ) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) φ φ := by
    simpa using (hasDerivAt_pow 2 φ).div_const 2
  have h2 : HasDerivAt (fun x : ℝ ↦ a₃ * x ^ 3 / 3) (a₃ * φ ^ 2) φ := by
    have h2' := ((hasDerivAt_pow 3 φ).const_mul a₃).div_const 3
    convert h2' using 1
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ a₄ * x ^ 4 / 4) (a₄ * φ ^ 3) φ := by
    have h3' := ((hasDerivAt_pow 4 φ).const_mul a₄).div_const 4
    convert h3' using 1
    ring
  have hfuns : cubicQuadPotential a₃ a₄ =
      fun x : ℝ ↦ x ^ 2 / 2 - a₃ * x ^ 3 / 3 - a₄ * x ^ 4 / 4 :=
    funext (cubicQuadPotential_def a₃ a₄)
  rw [hfuns, cubicQuadPotentialDeriv_def]
  exact (h1.fun_sub h2).fun_sub h3

/-- Third-harmonic coefficient `α = (2 * a₃ ^ 2 - 3 * a₄) / 24` in Eq. (6). -/
def alphaCoeff (a₃ a₄ : ℝ) : ℝ :=
  (2 * a₃ ^ 2 - 3 * a₄) / 24

/-- Definitional unfolding of `alphaCoeff`. -/
theorem alphaCoeff_def (a₃ a₄ : ℝ) :
    alphaCoeff a₃ a₄ = (2 * a₃ ^ 2 - 3 * a₄) / 24 := by rfl

/-- Secular coefficient `β = 10 * a₃ ^ 2 / 3 + 3 * a₄` in Eq. (6). -/
def betaCoeff (a₃ a₄ : ℝ) : ℝ :=
  10 * a₃ ^ 2 / 3 + 3 * a₄

/-- Definitional unfolding of `betaCoeff`. -/
theorem betaCoeff_def (a₃ a₄ : ℝ) :
    betaCoeff a₃ a₄ = 10 * a₃ ^ 2 / 3 + 3 * a₄ := by rfl

/-- The `φ³` potential `V(φ) = φ ^ 2 / 2 - φ ^ 3 / 3` (`a₃ = 1, a₄ = 0`). -/
def phi3Potential (φ : ℝ) : ℝ :=
  cubicQuadPotential 1 0 φ

/-- Definitional unfolding of `phi3Potential`. -/
theorem phi3Potential_def (φ : ℝ) :
    phi3Potential φ = φ ^ 2 / 2 - φ ^ 3 / 3 := by
  simp [phi3Potential, cubicQuadPotential_def]

/-- The shifted double-well `φ⁴` potential `V(φ) = φ ^ 2 * (φ - 2) ^ 2 / 8`
(`a₃ = 3 / 2, a₄ = -1 / 2`). -/
def doubleWellPhi4Potential (φ : ℝ) : ℝ :=
  cubicQuadPotential (3 / 2) (-1 / 2) φ

/-- `doubleWellPhi4Potential φ = φ ^ 2 * (φ - 2) ^ 2 / 8`. -/
theorem doubleWellPhi4Potential_eq (φ : ℝ) :
    doubleWellPhi4Potential φ = φ ^ 2 * (φ - 2) ^ 2 / 8 := by
  simp [doubleWellPhi4Potential, cubicQuadPotential_def]
  ring

/-- The exotic `φ⁶` potential `V(φ) = φ ^ 2 / 2 - a₆ * φ ^ 6 / 6` (`a₃ = a₄ = 0`). -/
def exoticPhi6Potential (a₆ φ : ℝ) : ℝ :=
  φ ^ 2 / 2 - a₆ * φ ^ 6 / 6

/-- Definitional unfolding of `exoticPhi6Potential`. -/
theorem exoticPhi6Potential_def (a₆ φ : ℝ) :
    exoticPhi6Potential a₆ φ = φ ^ 2 / 2 - a₆ * φ ^ 6 / 6 := by rfl

/-- Exact RG parameters `α = 1 / 12` and `β = 10 / 3` for the `φ³` theory (`a₃ = 1, a₄ = 0`). -/
theorem alpha_beta_phi3 : alphaCoeff 1 0 = 1 / 12 ∧ betaCoeff 1 0 = 10 / 3 := by
  norm_num [alphaCoeff_def, betaCoeff_def]

/-- Exact RG parameters `α = 1 / 4` and `β = 6` for the double-well `φ⁴` theory
(`a₃ = 3 / 2, a₄ = -1 / 2`). -/
theorem alpha_beta_doubleWellPhi4 :
    alphaCoeff (3 / 2) (-1 / 2) = 1 / 4 ∧ betaCoeff (3 / 2) (-1 / 2) = 6 := by
  norm_num [alphaCoeff_def, betaCoeff_def]

/-- Vanishing of `α` and `β` when `a₃ = 0` and `a₄ = 0` (the exotic `φ⁶` universality class). -/
theorem alpha_beta_zero : alphaCoeff 0 0 = 0 ∧ betaCoeff 0 0 = 0 := by
  norm_num [alphaCoeff_def, betaCoeff_def]

end Potentials

/-! ### 3. Characteristic Coordinates and Plane-Wave / RG Differential Identities -/

section CharacteristicCoordinates

/-- Relativistic carrier frequency `Ω(Q) = √(Q ^ 2 + 1)`. -/
def charFreq (Q : ℝ) : ℝ :=
  Real.sqrt (Q ^ 2 + 1)

/-- Definitional unfolding of `charFreq`. -/
theorem charFreq_def (Q : ℝ) : charFreq Q = Real.sqrt (Q ^ 2 + 1) := by rfl

@[simp]
theorem charFreq_sq (Q : ℝ) : charFreq Q ^ 2 = Q ^ 2 + 1 := by
  rw [charFreq_def, Real.sq_sqrt (by positivity)]

theorem charFreq_sq_sub (Q : ℝ) : charFreq Q ^ 2 - Q ^ 2 = 1 := by
  rw [charFreq_sq]; ring

theorem charFreq_pos (Q : ℝ) : 0 < charFreq Q :=
  Real.sqrt_pos.mpr (by positivity)

/-- Characteristic coordinate transformation `(t, x) ↦ (θ, θ̄)` where
`θ = Q * x - Ω * t` and `θ̄ = Ω * x - Q * t` with `Ω = √(Q ^ 2 + 1)`. -/
def charCoord (Q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Q * p.2 - charFreq Q * p.1, charFreq Q * p.2 - Q * p.1)

/-- Definitional unfolding of `charCoord`. -/
theorem charCoord_def (Q : ℝ) (p : ℝ × ℝ) :
    charCoord Q p = (Q * p.2 - charFreq Q * p.1, charFreq Q * p.2 - Q * p.1) := by rfl

/-- `charCoord Q` is an involution on `ℝ × ℝ` because `Ω ^ 2 - Q ^ 2 = 1`. -/
@[simp]
theorem charCoord_involutive (Q : ℝ) (p : ℝ × ℝ) : charCoord Q (charCoord Q p) = p := by
  have h := charFreq_sq Q
  ext <;> simp only [charCoord_def]
  · linear_combination p.1 * h
  · linear_combination p.2 * h

/-- Smoothness of `charCoord Q` on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_charCoord (Q : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (charCoord Q) := by
  unfold charCoord
  exact ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst)).prodMk
    ((contDiff_const.mul contDiff_snd).sub (contDiff_const.mul contDiff_fst))

/-- Exact action of `kleinGordonOp` on plane-wave harmonics `q ↦ c * exp (I * m * θ(q))`. -/
theorem kleinGordonOp_cexp_planePhase (Q m : ℝ) (c : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (fun q ↦ c * Complex.exp (Complex.I * (m : ℂ) * ((charCoord Q q).1 : ℂ))) p =
      (1 - (m : ℂ) ^ 2) * c * Complex.exp (Complex.I * (m : ℂ) * ((charCoord Q p).1 : ℂ)) := by
  let θ : ℝ × ℝ → ℝ := fun q ↦ (charCoord Q q).1
  let Ω := charFreq Q
  let φ : ℝ × ℝ → ℂ := fun q ↦ c * Complex.exp (Complex.I * (m : ℂ) * (θ q : ℂ))
  have hθ_t : ∀ q : ℝ × ℝ, HasDerivAt (fun s ↦ θ (s, q.2)) (-Ω) q.1 := fun q ↦ by
    simpa [θ, charCoord_def, Ω] using
      (hasDerivAt_const q.1 (Q * q.2)).fun_sub ((hasDerivAt_id q.1).const_mul Ω)
  have hθ_x : ∀ q : ℝ × ℝ, HasDerivAt (fun y ↦ θ (q.1, y)) Q q.2 := fun q ↦ by
    simpa [θ, charCoord_def, Ω] using
      ((hasDerivAt_id q.2).const_mul Q).fun_sub (hasDerivAt_const q.2 (Ω * q.1))
  have hφ_t : ∀ q : ℝ × ℝ,
      HasDerivAt (fun s ↦ φ (s, q.2))
        ((-Complex.I * (m : ℂ) * (Ω : ℂ)) * φ q) q.1 := fun q ↦ by
    have h1 : HasDerivAt (fun s ↦ Complex.I * (m : ℂ) * ((θ (s, q.2) : ℝ) : ℂ))
        (Complex.I * (m : ℂ) * ((-Ω : ℝ) : ℂ)) q.1 :=
      (hθ_t q).ofReal_comp.const_mul _
    simpa [φ, mul_assoc, mul_left_comm, mul_comm] using (h1.cexp.const_mul c)
  have hφ_x : ∀ q : ℝ × ℝ,
      HasDerivAt (fun y ↦ φ (q.1, y))
        ((Complex.I * (m : ℂ) * (Q : ℂ)) * φ q) q.2 := fun q ↦ by
    have h1 : HasDerivAt (fun y ↦ Complex.I * (m : ℂ) * ((θ (q.1, y) : ℝ) : ℂ))
        (Complex.I * (m : ℂ) * ((Q : ℝ) : ℂ)) q.2 :=
      (hθ_x q).ofReal_comp.const_mul _
    simpa [φ, mul_assoc, mul_left_comm, mul_comm] using (h1.cexp.const_mul c)
  have h1 : partialFst φ = fun q ↦ (-Complex.I * (m : ℂ) * (Ω : ℂ)) * φ q :=
    funext fun q ↦ (hφ_t q).deriv
  have h2 : partialSnd φ = fun q ↦ (Complex.I * (m : ℂ) * (Q : ℂ)) * φ q :=
    funext fun q ↦ (hφ_x q).deriv
  have h11 : partialFst (partialFst φ) p = (-Complex.I * (m : ℂ) * (Ω : ℂ)) ^ 2 * φ p := by
    rw [h1]
    have d1 := (hφ_t p).const_mul (-Complex.I * (m : ℂ) * (Ω : ℂ))
    simpa [partialFst_def, sq, mul_assoc] using d1.deriv
  have h22 : partialSnd (partialSnd φ) p = (Complex.I * (m : ℂ) * (Q : ℂ)) ^ 2 * φ p := by
    rw [h2]
    have d2 := (hφ_x p).const_mul (Complex.I * (m : ℂ) * (Q : ℂ))
    simpa [partialSnd_def, sq, mul_assoc] using d2.deriv
  have hΩQ : ((Ω : ℂ) ^ 2 - (Q : ℂ) ^ 2) = 1 := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (charFreq_sq Q)
    push_cast at hc
    change (Ω : ℂ) ^ 2 = (Q : ℂ) ^ 2 + 1 at hc
    linear_combination hc
  rw [kleinGordonOp_def, waveOp_def, h11, h22]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (-Complex.I * (m : ℂ) * (Ω : ℂ)) ^ 2 * φ p -
        (Complex.I * (m : ℂ) * (Q : ℂ)) ^ 2 * φ p + φ p
      = (1 - (m : ℂ) ^ 2 * ((Ω : ℂ) ^ 2 - (Q : ℂ) ^ 2)) * φ p := by
        linear_combination ((m : ℂ) ^ 2 * ((Ω : ℂ) ^ 2 - (Q : ℂ) ^ 2) * φ p) * hi
    _ = (1 - (m : ℂ) ^ 2) * c * Complex.exp (Complex.I * (m : ℂ) * (θ p : ℂ)) := by
        rw [hΩQ]; simp [φ, mul_assoc]

/-- First partial derivative in `t` of `f ∘ charCoord Q`. -/
theorem partialFst_comp_charCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ) {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f (charCoord Q p)) :
    partialFst (fun q ↦ f (charCoord Q q)) p =
      -(charFreq Q) • partialFst f (charCoord Q p) - Q • partialSnd f (charCoord Q p) := by
  have hdf : HasFDerivAt f (fderiv ℝ f (charCoord Q p)) (charCoord Q p) :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hcurve1 : HasDerivAt (fun s ↦ Q * p.2 - charFreq Q * s) (-charFreq Q) p.1 := by
    simpa using
      (hasDerivAt_const p.1 (Q * p.2)).fun_sub ((hasDerivAt_id p.1).const_mul (charFreq Q))
  have hcurve2 : HasDerivAt (fun s ↦ charFreq Q * p.2 - Q * s) (-Q) p.1 := by
    simpa using
      (hasDerivAt_const p.1 (charFreq Q * p.2)).fun_sub ((hasDerivAt_id p.1).const_mul Q)
  have hcurve : HasDerivAt (fun s ↦ charCoord Q (s, p.2)) (-charFreq Q, -Q) p.1 :=
    hcurve1.prodMk hcurve2
  have hcomp : HasDerivAt (fun s ↦ f (charCoord Q (s, p.2)))
      (fderiv ℝ f (charCoord Q p) (-charFreq Q, -Q)) p.1 :=
    hdf.comp_hasDerivAt p.1 hcurve
  have hdecomp : (-charFreq Q, -Q) = (-charFreq Q) • ((1 : ℝ), (0 : ℝ)) + (-Q) • (0, 1) := by
    ext <;> simp
  rw [partialFst_def, hcomp.deriv, hdecomp, map_add, map_smul, map_smul,
    ← hdf.partialFst_eq, ← hdf.partialSnd_eq, neg_smul, neg_smul, ← sub_eq_add_neg]

/-- First partial derivative in `x` of `f ∘ charCoord Q`. -/
theorem partialSnd_comp_charCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ) {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f (charCoord Q p)) :
    partialSnd (fun q ↦ f (charCoord Q q)) p =
      Q • partialFst f (charCoord Q p) + charFreq Q • partialSnd f (charCoord Q p) := by
  have hdf : HasFDerivAt f (fderiv ℝ f (charCoord Q p)) (charCoord Q p) :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hcurve1 : HasDerivAt (fun y ↦ Q * y - charFreq Q * p.1) Q p.2 := by
    simpa using
      ((hasDerivAt_id p.2).const_mul Q).fun_sub (hasDerivAt_const p.2 (charFreq Q * p.1))
  have hcurve2 : HasDerivAt (fun y ↦ charFreq Q * y - Q * p.1) (charFreq Q) p.2 := by
    simpa using
      ((hasDerivAt_id p.2).const_mul (charFreq Q)).fun_sub (hasDerivAt_const p.2 (Q * p.1))
  have hcurve : HasDerivAt (fun y ↦ charCoord Q (p.1, y)) (Q, charFreq Q) p.2 :=
    hcurve1.prodMk hcurve2
  have hcomp : HasDerivAt (fun y ↦ f (charCoord Q (p.1, y)))
      (fderiv ℝ f (charCoord Q p) (Q, charFreq Q)) p.2 :=
    hdf.comp_hasDerivAt p.2 hcurve
  have hdecomp : (Q, charFreq Q) = Q • ((1 : ℝ), (0 : ℝ)) + charFreq Q • (0, 1) := by
    ext <;> simp
  rw [partialSnd_def, hcomp.deriv, hdecomp, map_add, map_smul, map_smul,
    ← hdf.partialFst_eq, ← hdf.partialSnd_eq]

private lemma exists_isOpen_contDiffOn_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} {x : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∃ U : Set (ℝ × ℝ), x ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ 2 f U := by
  have h := (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ)
    (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mp hf.contDiffWithinAt
  rcases h with ⟨u, hu_mem, hu_cd⟩
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ, mem_nhds_iff] at hu_mem
  rcases hu_mem with ⟨U, hU_sub, hU_open, hxU⟩
  exact ⟨U, hxU, hU_open, hu_cd.mono hU_sub⟩

/-- **Lorentz invariance of `waveOp` under `charCoord Q`**:
`waveOp (f ∘ charCoord Q) p = waveOp f (charCoord Q p)` for every `C²` map `f` at `charCoord Q p`.
In particular `∂_t^2 - ∂_x^2 = ∂_θ^2 - ∂_{θ̄}^2`. -/
theorem waveOp_comp_charCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ℝ) {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f (charCoord Q p)) :
    waveOp (fun q ↦ f (charCoord Q q)) p = waveOp f (charCoord Q p) := by
  obtain ⟨U, hU_mem, hU_open, hU_cd⟩ := exists_isOpen_contDiffOn_of_contDiffAt hf
  let V := charCoord Q ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (contDiff_charCoord Q (n := 0)).continuous
  have hpV : p ∈ V := hU_mem
  have hU_cd1 : ContDiffOn ℝ 1 f U := hU_cd.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (partialFst f) U := contDiffOn_one_partialFst hU_open hU_cd
  have hf2 : ContDiffOn ℝ 1 (partialSnd f) U := contDiffOn_one_partialSnd hU_open hU_cd
  have h_eq1 : EqOn (partialFst (fun q ↦ f (charCoord Q q)))
      (fun q ↦ -(charFreq Q) • partialFst f (charCoord Q q) -
        Q • partialSnd f (charCoord Q q)) V := fun q hq ↦
    partialFst_comp_charCoord Q (hU_cd1.contDiffAt (hU_open.mem_nhds hq))
  have h_eq2 : EqOn (partialSnd (fun q ↦ f (charCoord Q q)))
      (fun q ↦ Q • partialFst f (charCoord Q q) +
        charFreq Q • partialSnd f (charCoord Q q)) V := fun q hq ↦
    partialSnd_comp_charCoord Q (hU_cd1.contDiffAt (hU_open.mem_nhds hq))
  rw [waveOp_def, partialFst_congrOn hV_open hpV h_eq1, partialSnd_congrOn hV_open hpV h_eq2]
  have h1_cd : ContDiffOn ℝ 1 (fun q ↦ partialFst f (charCoord Q q)) V :=
    hf1.comp (contDiff_charCoord Q).contDiffOn fun _ hq ↦ hq
  have h2_cd : ContDiffOn ℝ 1 (fun q ↦ partialSnd f (charCoord Q q)) V :=
    hf2.comp (contDiff_charCoord Q).contDiffOn fun _ hq ↦ hq
  have d1t := h1_cd.differentiableAt_fst hV_open le_rfl hpV
  have d2t := h2_cd.differentiableAt_fst hV_open le_rfl hpV
  have d1x := h1_cd.differentiableAt_snd hV_open le_rfl hpV
  have d2x := h2_cd.differentiableAt_snd hV_open le_rfl hpV
  rw [partialFst_sub (d1t.const_smul _) (d2t.const_smul _),
    partialSnd_add (d1x.const_smul _) (d2x.const_smul _)]
  simp only [partialFst_const_smul, partialSnd_const_smul]
  rw [partialFst_comp_charCoord Q (hf1.contDiffAt (hU_open.mem_nhds hU_mem)),
    partialFst_comp_charCoord Q (hf2.contDiffAt (hU_open.mem_nhds hU_mem)),
    partialSnd_comp_charCoord Q (hf1.contDiffAt (hU_open.mem_nhds hU_mem)),
    partialSnd_comp_charCoord Q (hf2.contDiffAt (hU_open.mem_nhds hU_mem))]
  have hschwarz : partialFst (partialSnd f) (charCoord Q p) =
      partialSnd (partialFst f) (charCoord Q p) :=
    partialFst_partialSnd_eq_partialSnd_partialFst hU_open hU_cd hU_mem
  rw [hschwarz, waveOp_def]
  simp only [smul_sub, smul_add, neg_smul, smul_neg, smul_smul, neg_mul, ← sq]
  rw [charFreq_sq]
  module

/-- **Fundamental RGPE transformation identity (Eq. (13))**:
For any `f : ℝ × ℝ → ℂ` which is `C²` at `(θ, θ̄) = charCoord Q p`,
`(∂² + 1) (f (θ, θ̄) * exp (I * θ)) = exp (I * θ) * (2 * I * ∂_θ f + ∂_θ² f - ∂_{θ̄}² f)`. -/
theorem kleinGordonOp_comp_charCoord_mul_cexp (Q : ℝ) {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f (charCoord Q p)) :
    kleinGordonOp
        (fun q ↦ f (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p =
      Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) *
        (2 * Complex.I * partialFst f (charCoord Q p) + waveOp f (charCoord Q p)) := by
  let Ω := charFreq Q
  let Ephase : ℝ × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))
  let F : ℝ × ℝ → ℂ := fun q ↦ f (charCoord Q q)
  obtain ⟨U, hU_mem, hU_open, hU_cd⟩ := exists_isOpen_contDiffOn_of_contDiffAt hf
  let V := charCoord Q ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (contDiff_charCoord Q (n := 0)).continuous
  have hpV : p ∈ V := hU_mem
  have hF_cd : ContDiffOn ℝ 2 F V :=
    hU_cd.comp ((contDiff_charCoord Q).contDiffOn) fun _ hq ↦ hq
  have hE_cd : ContDiffOn ℝ 2 Ephase V :=
    (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_charCoord Q)))).cexp.contDiffOn
  have hE_t : partialFst Ephase p = (-Complex.I * (Ω : ℂ)) * Ephase p := by
    have hθ_t : HasDerivAt (fun s ↦ (charCoord Q (s, p.2)).1) (-Ω) p.1 := by
      simpa [charCoord_def, Ω] using
        (hasDerivAt_const p.1 (Q * p.2)).fun_sub ((hasDerivAt_id p.1).const_mul Ω)
    have hcomp : HasDerivAt (fun s ↦ Complex.I * ((charCoord Q (s, p.2)).1 : ℂ))
        (Complex.I * ((-Ω : ℝ) : ℂ)) p.1 := hθ_t.ofReal_comp.const_mul Complex.I
    simpa [partialFst_def, Ephase, mul_assoc, mul_left_comm, mul_comm] using hcomp.cexp.deriv
  have hE_x : partialSnd Ephase p = (Complex.I * (Q : ℂ)) * Ephase p := by
    have hθ_x : HasDerivAt (fun y ↦ (charCoord Q (p.1, y)).1) Q p.2 := by
      simpa [charCoord_def, Ω] using
        ((hasDerivAt_id p.2).const_mul Q).fun_sub (hasDerivAt_const p.2 (Ω * p.1))
    have hcomp : HasDerivAt (fun y ↦ Complex.I * ((charCoord Q (p.1, y)).1 : ℂ))
        (Complex.I * (Q : ℂ)) p.2 := hθ_x.ofReal_comp.const_mul Complex.I
    simpa [partialSnd_def, Ephase, mul_assoc, mul_left_comm, mul_comm] using hcomp.cexp.deriv
  have hE_kg : kleinGordonOp Ephase p = 0 := by
    simpa [Ephase] using kleinGordonOp_cexp_planePhase Q 1 1 p
  have hE_wave : waveOp Ephase p = -Ephase p := by
    have h := hE_kg
    rw [kleinGordonOp_def] at h
    exact eq_neg_of_add_eq_zero_left h
  have h_leib := waveOp_cmul hV_open hF_cd hE_cd hpV
  have hF_wave : waveOp F p = waveOp f (charCoord Q p) := waveOp_comp_charCoord Q hf
  have hf1 : ContDiffAt ℝ 1 f (charCoord Q p) := hf.of_le (by norm_num)
  have hF_t := partialFst_comp_charCoord Q hf1
  have hF_x := partialSnd_comp_charCoord Q hf1
  rw [kleinGordonOp_def]
  change waveOp (fun q ↦ F q * Ephase q) p + F p * Ephase p = _
  rw [h_leib, hF_wave, hE_wave, minkowskiBilinear_def, hF_t, hF_x, hE_t, hE_x]
  have hΩQ : ((Ω : ℂ) ^ 2 - (Q : ℂ) ^ 2) = 1 := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (charFreq_sq Q)
    push_cast at hc
    change (Ω : ℂ) ^ 2 = (Q : ℂ) ^ 2 + 1 at hc
    linear_combination hc
  simp only [F, Ω, Complex.real_smul, Complex.ofReal_neg]
  linear_combination (2 * Complex.I * partialFst f (charCoord Q p) * Ephase p) * hΩQ

end CharacteristicCoordinates

end Papers.arxiv_2410_24109
