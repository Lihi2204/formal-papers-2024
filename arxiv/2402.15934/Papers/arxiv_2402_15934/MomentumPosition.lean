module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Momentum and Position Operators — An Unbounded Joint Pseudospectrum Example

This module formalizes Section 8 (*Momentum and Position -- an unbounded example*, lines 1424–1596)
of Cerjan, Lauric, and Loring, *Multivariable pseudospectrum in C⁎-algebras* (`arXiv:2402.15934`,
`multvariable_PS.tex`) on the Schwartz space
$\mathcal{S} = \mathcal{S}(\mathbb{R}, \mathbb{C})$ (`𝓢(ℝ, ℂ)`) embedded into $L^2(\mathbb{R})$ via
`SchwartzMap.toLp 2 volume`. All declarations are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Commutator lower bound for symmetric and self-adjoint operators**:
   Expanding $\|(A \mp iB)v\|^2$ for symmetric $A, B : H \to_{\mathbb{C}} H$ yields
   $\|\langle i[A, B]v, v \rangle_{\mathbb{C}}\| \le \|Av\|^2 + \|Bv\|^2$, along with its bounded
   self-adjoint specialization on Hilbert spaces.
2. **Differential, momentum, and position operators on $\mathcal{S}(\mathbb{R}, \mathbb{C})$**:
   $D = \frac{d}{dx}$ (`diffOp`), $P = -iD$ (`momOp`), and $(Qf)(x) = xf(x)$ (`posOp`), their
   $L^2(\mathbb{R})$ symmetry, and $[P, Q]f = -if$.
3. **Quadratic and Clifford localizers and joint pseudospectra**:
   $Q_{\boldsymbol{\lambda}}(P, Q)$ (`momPosQuadLocalizer`), $M_{\boldsymbol{\lambda}}(P, Q)$
   (`momPosM`), $L_{\boldsymbol{\lambda}}(P, Q)$ (`momPosCliffordLocalizer`), pseudospectra
   `momPosQuadPS`, `momPosQuadPSAlt`, and `momPosCliffordPS`, and unit-state uncertainty lower
   bound `norm_toLp_momOp_sq_add_posOp_sq_ge`.
4. **Unitary translation/modulation symmetries and Gaussian wavepackets**:
   `shiftOp`, `modulateOp`, and normalized Gaussian wavepackets `gaussianWavepacket` attaining
   $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(P, Q) = 0$ and
   $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(P, Q) = 1$ for all $\boldsymbol{\lambda} \in
   \mathbb{R}^2$.

## Main declarations

- `inner_I_smul_commutator_eq`, `norm_sub_I_smul_sq_eq`, `norm_add_I_smul_sq_eq`,
  `norm_inner_I_smul_commutator_le`, `norm_inner_I_smul_commutator_le_of_isSelfAdjoint`: algebraic
  expansion of $\|(A \mp iB)v\|^2$ and the commutator lower bound
  $\|\langle i[A, B]v, v \rangle_{\mathbb{C}}\| \le \|Av\|^2 + \|Bv\|^2$.
- `diffOp`, `momOp`, `posOp`, `inner_toLp_momOp`, `inner_toLp_posOp`,
  `momOp_posOp_sub_posOp_momOp`, `momOp_comp_posOp_sub_posOp_comp_momOp`: differential, momentum,
  and position operators on `𝓢(ℝ, ℂ)`, their $L^2(\mathbb{R})$ symmetry, and the canonical
  commutation relation $[P, Q] = -i\,\mathrm{id}$.
- `momPosQuadLocalizer`, `momPosM`, `momPosCliffordLocalizer`, `momPosQuadPS`, `momPosQuadPSAlt`,
  `momPosCliffordPS`, `inner_toLp_momPosQuadLocalizer`, `norm_toLp_momOp_sq_add_posOp_sq_ge`:
  localizers, joint pseudospectra, quadratic-form identity, and unit-state uncertainty lower bound.
- `shiftOp`, `modulateOp`, `gaussianWavepacket`, `norm_toLp_gaussianWavepacket`,
  `momOp_sub_eq_I_smul_posOp_sub_gaussianWavepacket`, `momPosQuadLocalizer_gaussianWavepacket`,
  `momPosCliffordLocalizer_zero_gaussianWavepacket`: unitary translations/modulations and coherent
  Gaussian wavepackets $g_{\boldsymbol{\lambda}}$.
- `momPosCliffordPS_eq_zero`, `momPosQuadPSAlt_eq_one`, `momPosQuadPS_eq_one`,
  `momPosQuadPS_eq_momPosQuadPSAlt`, `isLeast_momPosCliffordPS_image`,
  `isLeast_momPosQuadPSAlt_image`, `isLeast_momPosQuadLocalizer_norm_image`: exact evaluation and
  attainment of $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(P, Q) = 0$ and
  $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(P, Q) = 1$ for all $\boldsymbol{\lambda} \in
  \mathbb{R}^2$.

## Source correspondence

- `multvariable_PS.tex`, Section 8 (lines 1424–1596):
  - Operators $D, P, Q : \mathcal{S} \to \mathcal{S}$ and symmetry (lines 1433–1440): `diffOp`,
    `momOp`, `posOp`, `inner_toLp_momOp`, `inner_toLp_posOp`, `momOp_posOp_sub_posOp_momOp`,
    `momOp_comp_posOp_sub_posOp_comp_momOp`.
  - Localizers $Q_{\boldsymbol{\lambda}}, M_{\boldsymbol{\lambda}}, L_{\boldsymbol{\lambda}}$ and
    pseudospectra $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}, \mu_{\boldsymbol{\lambda}}^{\mathrm{C}}$
    (lines 1443–1487): `momPosQuadLocalizer`, `momPosM`, `momPosCliffordLocalizer`, `momPosQuadPS`,
    `momPosQuadPSAlt`, `momPosCliffordPS`, `inner_toLp_momPosQuadLocalizer`,
    `momPosQuadPSAlt_eq_sInf_momPosM`.
  - `\label{lem:Simple_lower_bound_for_QPS}` (lines 1500–1521, 1564–1568):
    `norm_sub_I_smul_sq_eq`, `norm_add_I_smul_sq_eq`, `norm_inner_I_smul_commutator_le`,
    `norm_inner_I_smul_commutator_le_of_isSelfAdjoint`, `norm_toLp_momOp_sq_add_posOp_sq_ge`.
  - Clifford pseudospectrum vanishing $\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(P, Q) \equiv 0$
    (lines 1468–1472): `momPosCliffordLocalizer_zero_gaussianWavepacket`,
    `isLeast_momPosCliffordPS_image`, `momPosCliffordPS_eq_zero`.
  - Unitary shift/modulation invariance and main theorem
    $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(P, Q) = 1$ (lines 1525–1596): `shiftOp`, `modulateOp`
    (using $(W_{\lambda_1} f)(x) = e^{i\lambda_1 x} f(x)$ so $W^* P W = P + \lambda_1 I$ for
    $P = -i\frac{d}{dx}$, omitting the harmless $2\pi$ factor in the proof sketch on line 1556),
    `momPosQuadPS_update_snd_zero`, `momPosQuadPS_update_fst_zero`, `gaussianWavepacket`,
    `norm_toLp_gaussianWavepacket`, `momPosQuadLocalizer_gaussianWavepacket`,
    `isLeast_momPosQuadPSAlt_image`, `momPosQuadPSAlt_eq_one`,
    `isLeast_momPosQuadLocalizer_norm_image`, `momPosQuadPS_eq_one`,
    `momPosQuadPS_eq_momPosQuadPSAlt`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open MeasureTheory Complex SchwartzMap
open scoped SchwartzMap InnerProductSpace Real

/-! ### Section 1: Commutator Lower Bound for Symmetric and Self-Adjoint Operators -/

section SymmetricLowerBound

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For symmetric $\mathbb{C}$-linear operators $A, B : H \to_{\mathbb{C}} H$ and any $v \in H$,
the inner product $\langle i(ABv - BAv), v \rangle_{\mathbb{C}}$ is purely real and equals
$-2\,\mathrm{Im}\langle Av, Bv \rangle_{\mathbb{C}}$. -/
theorem inner_I_smul_commutator_eq {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (v : H) :
    ⟪Complex.I • (A (B v) - B (A v)), v⟫_ℂ = ((-2 * (⟪A v, B v⟫_ℂ).im : ℝ) : ℂ) := by
  have hconj : ⟪B v, A v⟫_ℂ = (starRingEnd ℂ) ⟪A v, B v⟫_ℂ :=
    (inner_conj_symm (𝕜 := ℂ) (B v) (A v)).symm
  rw [inner_smul_left, inner_sub_left, hA (B v) v, hB (A v) v, hconj]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    ring
  · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring

/-- For symmetric $\mathbb{C}$-linear operators $A, B : H \to_{\mathbb{C}} H$ and any $v \in H$,
$\|Av - iBv\|^2 = \|Av\|^2 + \|Bv\|^2 -
\mathrm{Re}\langle i(ABv - BAv), v \rangle_{\mathbb{C}}$. -/
theorem norm_sub_I_smul_sq_eq {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (v : H) :
    ‖A v - Complex.I • B v‖ ^ 2 =
      ‖A v‖ ^ 2 + ‖B v‖ ^ 2 - (⟪Complex.I • (A (B v) - B (A v)), v⟫_ℂ).re := by
  rw [inner_I_smul_commutator_eq hA hB v, Complex.ofReal_re, norm_sub_sq (𝕜 := ℂ),
    inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub]
  ring

/-- For symmetric $\mathbb{C}$-linear operators $A, B : H \to_{\mathbb{C}} H$ and any $v \in H$,
$\|Av + iBv\|^2 = \|Av\|^2 + \|Bv\|^2 +
\mathrm{Re}\langle i(ABv - BAv), v \rangle_{\mathbb{C}}$. -/
theorem norm_add_I_smul_sq_eq {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (v : H) :
    ‖A v + Complex.I • B v‖ ^ 2 =
      ‖A v‖ ^ 2 + ‖B v‖ ^ 2 + (⟪Complex.I • (A (B v) - B (A v)), v⟫_ℂ).re := by
  rw [inner_I_smul_commutator_eq hA hB v, Complex.ofReal_re, norm_add_sq (𝕜 := ℂ),
    inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub]
  ring

/-- For symmetric $\mathbb{C}$-linear operators $A, B : H \to_{\mathbb{C}} H$ on a complex inner
product space $H$ and any vector $v \in H$,
$\|\langle i(ABv - BAv), v \rangle_{\mathbb{C}}\| \le \|Av\|^2 + \|Bv\|^2$. -/
theorem norm_inner_I_smul_commutator_le {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (v : H) :
    ‖⟪Complex.I • (A (B v) - B (A v)), v⟫_ℂ‖ ≤ ‖A v‖ ^ 2 + ‖B v‖ ^ 2 := by
  have hsub : 0 ≤ ‖A v - Complex.I • B v‖ ^ 2 := sq_nonneg _
  have hadd : 0 ≤ ‖A v + Complex.I • B v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_I_smul_sq_eq hA hB v, inner_I_smul_commutator_eq hA hB v,
    Complex.ofReal_re] at hsub
  rw [norm_add_I_smul_sq_eq hA hB v, inner_I_smul_commutator_eq hA hB v,
    Complex.ofReal_re] at hadd
  rw [inner_I_smul_commutator_eq hA hB v, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SymmetricLowerBound

section SelfAdjointLowerBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded self-adjoint specialization of the commutator sum-of-squares lower bound: for
self-adjoint continuous linear operators $A, B : H \to L[\mathbb{C}] H$ on a complex Hilbert space
$H$ and any $v \in H$,
$\|\langle i(ABv - BAv), v \rangle_{\mathbb{C}}\| \le \|Av\|^2 + \|Bv\|^2$. -/
theorem norm_inner_I_smul_commutator_le_of_isSelfAdjoint {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (v : H) :
    ‖⟪Complex.I • (A (B v) - B (A v)), v⟫_ℂ‖ ≤ ‖A v‖ ^ 2 + ‖B v‖ ^ 2 :=
  norm_inner_I_smul_commutator_le hA.isSymmetric hB.isSymmetric v

end SelfAdjointLowerBound

/-! ### Section 2: Differential, Momentum, and Position Operators on `𝓢(ℝ, ℂ)` -/

/-- The one-dimensional differential operator $D(f)(x) = f'(x)$ on $\mathcal{S}(\mathbb{R},
\mathbb{C})$. -/
def diffOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ

theorem diffOp_def : diffOp = SchwartzMap.derivCLM ℂ ℂ := by rfl

@[simp, grind =]
theorem diffOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : diffOp f x = deriv f x := by rfl

/-- The momentum operator $P = -iD$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def momOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ

theorem momOp_def : momOp = (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ := by rfl

/-- The momentum operator $P$ equals $-i$ times `diffOp`. -/
theorem momOp_eq_neg_I_smul_diffOp : momOp = (-Complex.I) • diffOp := by rfl

@[simp, grind =]
theorem momOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : momOp f x = -Complex.I * deriv f x := by rfl

/-- The position operator $(Qf)(x) = xf(x)$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def posOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

theorem posOp_def : posOp = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) := by rfl

@[simp, grind =]
theorem posOp_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : posOp f x = (x : ℂ) * f x := by
  simpa [posOp_def] using
    smulLeftCLM_apply_apply (F := ℂ) Complex.hasTemperateGrowth_ofReal f x

private lemma toLp_two_add (f g : 𝓢(ℝ, ℂ)) :
    (f + g).toLp 2 volume = f.toLp 2 volume + g.toLp 2 volume :=
  (toLpCLM ℂ ℂ 2 volume).map_add f g

private lemma toLp_two_sub (f g : 𝓢(ℝ, ℂ)) :
    (f - g).toLp 2 volume = f.toLp 2 volume - g.toLp 2 volume :=
  (toLpCLM ℂ ℂ 2 volume).map_sub f g

private lemma toLp_two_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) :
    (c • f).toLp 2 volume = c • f.toLp 2 volume :=
  (toLpCLM ℂ ℂ 2 volume).map_smul c f

private lemma toLp_two_zero : (0 : 𝓢(ℝ, ℂ)).toLp 2 volume = 0 :=
  (toLpCLM ℂ ℂ 2 volume).map_zero

/-- The momentum operator $P = -iD$ is symmetric with respect to the $L^2(\mathbb{R})$ inner
product on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem inner_toLp_momOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪(momOp f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, (momOp g).toLp 2 volume⟫_ℂ := by
  rw [inner_toL2_toL2_eq _ _ volume, inner_toL2_toL2_eq _ _ volume]
  let fc : 𝓢(ℝ, ℂ) := f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hfc_apply : ∀ x : ℝ, fc x = (starRingEnd ℂ) (f x) := fun _ ↦ rfl
  have hfc_fun : (fc : ℝ → ℂ) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ f :=
    funext (postcompCLM_apply _ f)
  have hfc_deriv : ∀ x : ℝ, deriv fc x = (starRingEnd ℂ) (deriv f x) := fun x ↦ by
    rw [hfc_fun]
    exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)).deriv
  have hibp := integral_mul_deriv_eq_neg_deriv_mul fc g
  have hlhs : (∫ x : ℝ, ⟪momOp f x, g x⟫_ℂ) = Complex.I * ∫ x : ℝ, deriv fc x * g x := by
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [momOp_apply, RCLike.inner_apply', map_mul, map_neg, Complex.conj_I, neg_neg,
      hfc_deriv x]
    ring
  have hrhs : (∫ x : ℝ, ⟪f x, momOp g x⟫_ℂ) = (-Complex.I) * ∫ x : ℝ, fc x * deriv g x := by
    rw [← integral_const_mul]
    congr 1; ext x
    simp only [momOp_apply, RCLike.inner_apply', hfc_apply x]
    ring
  rw [hlhs, hrhs, hibp]
  ring

/-- The position operator $Q$ is symmetric with respect to the $L^2(\mathbb{R})$ inner product on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem inner_toLp_posOp (f g : 𝓢(ℝ, ℂ)) :
    ⟪(posOp f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, (posOp g).toLp 2 volume⟫_ℂ := by
  rw [inner_toL2_toL2_eq _ _ volume, inner_toL2_toL2_eq _ _ volume]
  congr 1; ext x
  simp only [posOp_apply, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

/-- For every real scalar $a \in \mathbb{R}$, the shifted momentum operator $P - aI$ is symmetric
with respect to the $L^2(\mathbb{R})$ inner product on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem inner_toLp_momOp_sub_smul (a : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪((momOp - (a : ℂ) • 1) f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, ((momOp - (a : ℂ) • 1) g).toLp 2 volume⟫_ℂ := by
  simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, toLp_two_sub, toLp_two_smul,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_toLp_momOp]

/-- For every real scalar $a \in \mathbb{R}$, the shifted position operator $Q - aI$ is symmetric
with respect to the $L^2(\mathbb{R})$ inner product on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem inner_toLp_posOp_sub_smul (a : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪((posOp - (a : ℂ) • 1) f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, ((posOp - (a : ℂ) • 1) g).toLp 2 volume⟫_ℂ := by
  simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, toLp_two_sub, toLp_two_smul,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_toLp_posOp]

/-- Canonical commutation relation on $\mathcal{S}(\mathbb{R}, \mathbb{C})$:
$P(Qf) - Q(Pf) = -if$ for every Schwartz function $f$. -/
theorem momOp_posOp_sub_posOp_momOp (f : 𝓢(ℝ, ℂ)) :
    momOp (posOp f) - posOp (momOp f) = (-Complex.I) • f := by
  ext x
  have hderiv : deriv (posOp f) x = f x + (x : ℂ) * deriv f x := by
    have hfun : (posOp f : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * f y := funext (posOp_apply f)
    rw [hfun]
    simpa only [Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id' x).ofReal_comp).fun_mul (f.hasDerivAt x)).deriv
  simp only [_root_.sub_apply, _root_.smul_apply, momOp_apply, posOp_apply, hderiv, smul_eq_mul]
  ring

/-- Operator form of the canonical commutation relation:
$P \circ Q - Q \circ P = -i\,\mathrm{id}_{\mathcal{S}(\mathbb{R}, \mathbb{C})}$. -/
theorem momOp_comp_posOp_sub_posOp_comp_momOp :
    momOp.comp posOp - posOp.comp momOp =
      (-Complex.I) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  exact DFunLike.congr_fun (momOp_posOp_sub_posOp_momOp f) x

/-- Shifting $P$ and $Q$ by real scalars preserves the canonical commutation relation:
$[(P - \lambda_1 I), (Q - \lambda_2 I)]f = -if$. -/
theorem momOp_sub_posOp_sub_commutator (lam : Fin 2 → ℝ) (f : 𝓢(ℝ, ℂ)) :
    (momOp - (lam 0 : ℂ) • 1) ((posOp - (lam 1 : ℂ) • 1) f) -
      (posOp - (lam 1 : ℂ) • 1) ((momOp - (lam 0 : ℂ) • 1) f) = (-Complex.I) • f := by
  calc
    (momOp - (lam 0 : ℂ) • 1) ((posOp - (lam 1 : ℂ) • 1) f) -
        (posOp - (lam 1 : ℂ) • 1) ((momOp - (lam 0 : ℂ) • 1) f)
      = momOp (posOp f) - posOp (momOp f) := by
          ext x
          simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, map_sub, map_smul,
            smul_eq_mul]
          ring
    _ = (-Complex.I) • f := momOp_posOp_sub_posOp_momOp f

/-! ### Section 3: Localizers and Joint Pseudospectra for `(P, Q)` -/

/-- The quadratic localizer $Q_{\boldsymbol{\lambda}}(P, Q) = (P - \lambda_1 I)^2 +
(Q - \lambda_2 I)^2$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def momPosQuadLocalizer (lam : Fin 2 → ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (momOp - (lam 0 : ℂ) • 1) ^ 2 + (posOp - (lam 1 : ℂ) • 1) ^ 2

theorem momPosQuadLocalizer_def (lam : Fin 2 → ℝ) :
    momPosQuadLocalizer lam =
      (momOp - (lam 0 : ℂ) • 1) ^ 2 + (posOp - (lam 1 : ℂ) • 1) ^ 2 := by rfl

@[simp, grind =]
theorem momPosQuadLocalizer_apply (lam : Fin 2 → ℝ) (f : 𝓢(ℝ, ℂ)) :
    momPosQuadLocalizer lam f =
      (momOp - (lam 0 : ℂ) • 1) ((momOp - (lam 0 : ℂ) • 1) f) +
        (posOp - (lam 1 : ℂ) • 1) ((posOp - (lam 1 : ℂ) • 1) f) := by
  simp [momPosQuadLocalizer_def, sq]

/-- The column localizer $M_{\boldsymbol{\lambda}}(P, Q)f = ((P - \lambda_1 I)f,
(Q - \lambda_2 I)f)$ into $\mathcal{S}(\mathbb{R}, \mathbb{C}) \times
\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def momPosM (lam : Fin 2 → ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) :=
  (momOp - (lam 0 : ℂ) • 1).prod (posOp - (lam 1 : ℂ) • 1)

theorem momPosM_def (lam : Fin 2 → ℝ) :
    momPosM lam = (momOp - (lam 0 : ℂ) • 1).prod (posOp - (lam 1 : ℂ) • 1) := by rfl

@[simp, grind =]
theorem momPosM_apply (lam : Fin 2 → ℝ) (f : 𝓢(ℝ, ℂ)) :
    momPosM lam f = ((momOp - (lam 0 : ℂ) • 1) f, (posOp - (lam 1 : ℂ) • 1) f) := by rfl

/-- The Clifford localizer
$L_{\boldsymbol{\lambda}}(P, Q)(f, g) = ((P - \lambda_1 I - i(Q - \lambda_2 I))g,
(P - \lambda_1 I + i(Q - \lambda_2 I))f)$ on $\mathcal{S}(\mathbb{R}, \mathbb{C}) \times
\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def momPosCliffordLocalizer (lam : Fin 2 → ℝ) :
    𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) :=
  (((momOp - (lam 0 : ℂ) • 1) - Complex.I • (posOp - (lam 1 : ℂ) • 1)).comp
    (ContinuousLinearMap.snd ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ))).prod
    (((momOp - (lam 0 : ℂ) • 1) + Complex.I • (posOp - (lam 1 : ℂ) • 1)).comp
      (ContinuousLinearMap.fst ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ)))

theorem momPosCliffordLocalizer_def (lam : Fin 2 → ℝ) :
    momPosCliffordLocalizer lam =
      (((momOp - (lam 0 : ℂ) • 1) - Complex.I • (posOp - (lam 1 : ℂ) • 1)).comp
        (ContinuousLinearMap.snd ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ))).prod
        (((momOp - (lam 0 : ℂ) • 1) + Complex.I • (posOp - (lam 1 : ℂ) • 1)).comp
          (ContinuousLinearMap.fst ℂ 𝓢(ℝ, ℂ) 𝓢(ℝ, ℂ))) := by
  rfl

@[simp, grind =]
theorem momPosCliffordLocalizer_apply (lam : Fin 2 → ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    momPosCliffordLocalizer lam p =
      (((momOp - (lam 0 : ℂ) • 1) - Complex.I • (posOp - (lam 1 : ℂ) • 1)) p.2,
        ((momOp - (lam 0 : ℂ) • 1) + Complex.I • (posOp - (lam 1 : ℂ) • 1)) p.1) := by
  rfl

/-- The quadratic pseudospectrum $\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(P, Q) =
\sqrt{\inf_{\|f\|_{L^2} = 1} \|Q_{\boldsymbol{\lambda}}(P, Q)f\|_{L^2}}$ of $(P, Q)$ at
$\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
def momPosQuadPS (lam : Fin 2 → ℝ) : ℝ :=
  √(sInf ((fun f : 𝓢(ℝ, ℂ) ↦ ‖(momPosQuadLocalizer lam f).toLp 2 volume‖) ''
    {f | ‖f.toLp 2 volume‖ = 1}))

theorem momPosQuadPS_def (lam : Fin 2 → ℝ) :
    momPosQuadPS lam =
      √(sInf ((fun f : 𝓢(ℝ, ℂ) ↦ ‖(momPosQuadLocalizer lam f).toLp 2 volume‖) ''
        {f | ‖f.toLp 2 volume‖ = 1})) := by rfl

/-- The sum-of-squares characterization
$\inf_{\|f\|_{L^2} = 1} \sqrt{\|(P - \lambda_1 I)f\|_{L^2}^2 + \|(Q - \lambda_2 I)f\|_{L^2}^2}$
of the quadratic pseudospectrum of $(P, Q)$ at $\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
def momPosQuadPSAlt (lam : Fin 2 → ℝ) : ℝ :=
  sInf ((fun f : 𝓢(ℝ, ℂ) ↦
    √(‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 +
      ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ ^ 2)) '' {f | ‖f.toLp 2 volume‖ = 1})

theorem momPosQuadPSAlt_def (lam : Fin 2 → ℝ) :
    momPosQuadPSAlt lam =
      sInf ((fun f : 𝓢(ℝ, ℂ) ↦
        √(‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 +
          ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ ^ 2)) ''
        {f | ‖f.toLp 2 volume‖ = 1}) := by rfl

/-- Reformulation of `momPosQuadPSAlt` in terms of the column operator `momPosM`:
$\inf_{\|f\|_{L^2} = 1} \|M_{\boldsymbol{\lambda}}(P, Q)f\|_{L^2 \oplus L^2}$. -/
theorem momPosQuadPSAlt_eq_sInf_momPosM (lam : Fin 2 → ℝ) :
    momPosQuadPSAlt lam =
      sInf ((fun f : 𝓢(ℝ, ℂ) ↦
        √(‖(momPosM lam f).1.toLp 2 volume‖ ^ 2 +
          ‖(momPosM lam f).2.toLp 2 volume‖ ^ 2)) '' {f | ‖f.toLp 2 volume‖ = 1}) := by rfl

/-- The Clifford pseudospectrum
$\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(P, Q) =
\inf_{\|(f, g)\|_{L^2 \oplus L^2} = 1} \|L_{\boldsymbol{\lambda}}(P, Q)(f, g)\|_{L^2 \oplus L^2}$
of $(P, Q)$ at $\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
def momPosCliffordPS (lam : Fin 2 → ℝ) : ℝ :=
  sInf ((fun p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) ↦
    √(‖(momPosCliffordLocalizer lam p).1.toLp 2 volume‖ ^ 2 +
      ‖(momPosCliffordLocalizer lam p).2.toLp 2 volume‖ ^ 2)) ''
    {p | ‖p.1.toLp 2 volume‖ ^ 2 + ‖p.2.toLp 2 volume‖ ^ 2 = 1})

theorem momPosCliffordPS_def (lam : Fin 2 → ℝ) :
    momPosCliffordPS lam =
      sInf ((fun p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) ↦
        √(‖(momPosCliffordLocalizer lam p).1.toLp 2 volume‖ ^ 2 +
          ‖(momPosCliffordLocalizer lam p).2.toLp 2 volume‖ ^ 2)) ''
        {p | ‖p.1.toLp 2 volume‖ ^ 2 + ‖p.2.toLp 2 volume‖ ^ 2 = 1}) := by rfl

/-- Quadratic-form identity in $\mathbb{C}$: $\langle f, Q_{\boldsymbol{\lambda}}(P, Q)f
\rangle_{L^2} = \|(P - \lambda_1 I)f\|_{L^2}^2 + \|(Q - \lambda_2 I)f\|_{L^2}^2$. -/
theorem inner_toLp_momPosQuadLocalizer_eq (lam : Fin 2 → ℝ) (f : 𝓢(ℝ, ℂ)) :
    ⟪f.toLp 2 volume, (momPosQuadLocalizer lam f).toLp 2 volume⟫_ℂ =
      ((‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 +
        ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 : ℝ) : ℂ) := by
  rw [momPosQuadLocalizer_apply, toLp_two_add, inner_add_right,
    ← inner_toLp_momOp_sub_smul (lam 0) f ((momOp - (lam 0 : ℂ) • 1) f),
    ← inner_toLp_posOp_sub_smul (lam 1) f ((posOp - (lam 1 : ℂ) • 1) f),
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- Real-part quadratic-form identity: for every $\boldsymbol{\lambda} \in \mathbb{R}^2$ and
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$\mathrm{Re}\langle f, Q_{\boldsymbol{\lambda}}(P, Q)f \rangle_{L^2} =
\|(P - \lambda_1 I)f\|_{L^2}^2 + \|(Q - \lambda_2 I)f\|_{L^2}^2$. -/
theorem inner_toLp_momPosQuadLocalizer (lam : Fin 2 → ℝ) (f : 𝓢(ℝ, ℂ)) :
    (⟪f.toLp 2 volume, (momPosQuadLocalizer lam f).toLp 2 volume⟫_ℂ).re =
      ‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 +
        ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 := by
  rw [inner_toLp_momPosQuadLocalizer_eq, Complex.ofReal_re]

/-- Uncertainty sum-of-squares lower bound for $(P, Q)$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$:
for every $\boldsymbol{\lambda} \in \mathbb{R}^2$ and every $L^2$-normalized Schwartz function
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ ($\|f\|_{L^2} = 1$),
$1 \le \|(P - \lambda_1 I)f\|_{L^2}^2 + \|(Q - \lambda_2 I)f\|_{L^2}^2$. -/
theorem norm_toLp_momOp_sq_add_posOp_sq_ge (lam : Fin 2 → ℝ) {f : 𝓢(ℝ, ℂ)}
    (hf : ‖f.toLp 2 volume‖ = 1) :
    1 ≤ ‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 +
      ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 := by
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) := (toLpCLM ℂ ℂ 2 volume).toLinearMap
  let e : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] LinearMap.range L := LinearEquiv.ofInjective L (injective_toLp 2 volume)
  have he_coe : ∀ g : 𝓢(ℝ, ℂ), ((e g : LinearMap.range L) : Lp ℂ 2 volume) = g.toLp 2 volume :=
    fun _ ↦ rfl
  let A_S : LinearMap.range L →ₗ[ℂ] LinearMap.range L :=
    e.toLinearMap.comp (((momOp - (lam 0 : ℂ) • 1).toLinearMap).comp e.symm.toLinearMap)
  let B_S : LinearMap.range L →ₗ[ℂ] LinearMap.range L :=
    e.toLinearMap.comp (((posOp - (lam 1 : ℂ) • 1).toLinearMap).comp e.symm.toLinearMap)
  have hA_coe : ∀ g : 𝓢(ℝ, ℂ),
      ((A_S (e g) : LinearMap.range L) : Lp ℂ 2 volume) =
        ((momOp - (lam 0 : ℂ) • 1) g).toLp 2 volume := fun g ↦ by
    simp only [A_S, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe, he_coe]
  have hB_coe : ∀ g : 𝓢(ℝ, ℂ),
      ((B_S (e g) : LinearMap.range L) : Lp ℂ 2 volume) =
        ((posOp - (lam 1 : ℂ) • 1) g).toLp 2 volume := fun g ↦ by
    simp only [B_S, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe, he_coe]
  have hA_symm : A_S.IsSymmetric := by
    intro u v
    obtain ⟨g₁, rfl⟩ := e.surjective u
    obtain ⟨g₂, rfl⟩ := e.surjective v
    rw [Submodule.coe_inner, Submodule.coe_inner, hA_coe, hA_coe, he_coe, he_coe]
    exact inner_toLp_momOp_sub_smul (lam 0) g₁ g₂
  have hB_symm : B_S.IsSymmetric := by
    intro u v
    obtain ⟨g₁, rfl⟩ := e.surjective u
    obtain ⟨g₂, rfl⟩ := e.surjective v
    rw [Submodule.coe_inner, Submodule.coe_inner, hB_coe, hB_coe, he_coe, he_coe]
    exact inner_toLp_posOp_sub_smul (lam 1) g₁ g₂
  have hbound := norm_inner_I_smul_commutator_le hA_symm hB_symm (e f)
  have hcomm_S : A_S (B_S (e f)) - B_S (A_S (e f)) = (-Complex.I) • e f := by
    simp only [A_S, B_S, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe]
    rw [← map_sub e, momOp_sub_posOp_sub_commutator lam f, map_smul]
  have hinner_one : ‖⟪Complex.I • (A_S (B_S (e f)) - B_S (A_S (e f))), e f⟫_ℂ‖ = 1 := by
    rw [hcomm_S, smul_smul, show Complex.I * (-Complex.I) = 1 by simp, one_smul,
      Submodule.coe_inner, he_coe, inner_self_eq_norm_sq_to_K, hf]
    norm_num
  have hA_norm : ‖A_S (e f)‖ = ‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ :=
    congrArg Norm.norm (hA_coe f)
  have hB_norm : ‖B_S (e f)‖ = ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ :=
    congrArg Norm.norm (hB_coe f)
  rwa [hinner_one, hA_norm, hB_norm] at hbound

/-! ### Section 4: Unitary Translation and Modulation Symmetries on `𝓢(ℝ, ℂ)` -/

/-- Spatial translation $(U_a f)(x) = f(x - a)$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def shiftOp (a : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := compSubConstCLM ℂ a

theorem shiftOp_def (a : ℝ) : shiftOp a = compSubConstCLM ℂ a := by rfl

@[simp, grind =]
theorem shiftOp_apply (a : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) : shiftOp a f x = f (x - a) := by rfl

@[simp]
theorem shiftOp_zero : shiftOp 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [shiftOp_def]; exact compSubConstCLM_zero

/-- Composition of spatial translations adds the translation parameters: $U_a \circ U_b =
U_{a + b}$. -/
theorem shiftOp_comp_shiftOp (a b : ℝ) : (shiftOp a).comp (shiftOp b) = shiftOp (a + b) := by
  ext f x; simp only [ContinuousLinearMap.comp_apply, shiftOp_apply]; congr 1; ring

@[simp]
theorem shiftOp_apply_shiftOp (a b : ℝ) (f : 𝓢(ℝ, ℂ)) :
    shiftOp a (shiftOp b f) = shiftOp (a + b) f :=
  DFunLike.congr_fun (shiftOp_comp_shiftOp a b) f

/-- Spatial translation preserves the $L^2(\mathbb{R})$ inner product on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem inner_toLp_shiftOp (a : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪(shiftOp a f).toLp 2 volume, (shiftOp a g).toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  rw [inner_toL2_toL2_eq _ _ volume, inner_toL2_toL2_eq _ _ volume]
  simpa only [shiftOp_apply] using
    integral_sub_right_eq_self (fun x : ℝ ↦ ⟪f x, g x⟫_ℂ) a

/-- Spatial translation preserves the $L^2(\mathbb{R})$ norm on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem norm_toLp_shiftOp (a : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖(shiftOp a f).toLp 2 volume‖ = ‖f.toLp 2 volume‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toLp_shiftOp]

/-- Spatial translation commutes with the momentum operator: $P(U_a f) = U_a(Pf)$. -/
theorem momOp_shiftOp (a : ℝ) (f : 𝓢(ℝ, ℂ)) :
    momOp (shiftOp a f) = shiftOp a (momOp f) := by
  ext x
  have hd : deriv (shiftOp a f) x = deriv f (x - a) := by
    have hfun : (shiftOp a f : ℝ → ℂ) = ⇑f ∘ fun y : ℝ ↦ y - a := by ext y; simp
    rw [hfun]
    simpa only [one_smul] using
      ((f.hasDerivAt (x - a)).scomp x ((hasDerivAt_id' x).sub_const a)).deriv
  simp [hd]

/-- Conjugating $P$ by the unitary translation $U_a$ leaves $P$ invariant:
$U_{-a} P U_a f = Pf$. -/
theorem shiftOp_neg_momOp_shiftOp (a : ℝ) (f : 𝓢(ℝ, ℂ)) :
    shiftOp (-a) (momOp (shiftOp a f)) = momOp f := by
  rw [momOp_shiftOp, shiftOp_apply_shiftOp, neg_add_cancel, shiftOp_zero,
    ContinuousLinearMap.id_apply]

/-- Intertwining of the shifted position operator with spatial translation:
$(Q - aI)(U_a f) = U_a(Qf)$. -/
theorem posOp_sub_smul_shiftOp (a : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (posOp - (a : ℂ) • 1) (shiftOp a f) = shiftOp a (posOp f) := by
  ext x
  simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, posOp_apply, shiftOp_apply,
    Complex.ofReal_sub, smul_eq_mul]
  ring

/-- Conjugating $Q$ by the unitary translation $U_a$ shifts $Q$ by $a$:
$U_{-a} Q U_a f = (Q + aI)f$. -/
theorem shiftOp_neg_posOp_shiftOp (a : ℝ) (f : 𝓢(ℝ, ℂ)) :
    shiftOp (-a) (posOp (shiftOp a f)) = (posOp + (a : ℂ) • 1) f := by
  ext x
  simp only [shiftOp_apply, posOp_apply, _root_.add_apply, _root_.smul_apply, one_apply_eq_self,
    sub_neg_eq_add, add_sub_cancel_right, Complex.ofReal_add, smul_eq_mul]
  ring

private lemma hasTemperateGrowth_exp_I_mul (ξ : ℝ) :
    (fun x : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).HasTemperateGrowth := by
  have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) =
      (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I)) ∘ (fun x : ℝ ↦ ξ * x) := by
    ext x
    simp only [Function.comp_apply, Complex.ofReal_mul]
    ring_nf
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((ContinuousLinearMap.lsmul ℝ ℝ ξ).hasTemperateGrowth)

/-- Frequency modulation $(W_\xi f)(x) = e^{i\xi x} f(x)$ on $\mathcal{S}(\mathbb{R},
\mathbb{C})$. -/
def modulateOp (ξ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))

theorem modulateOp_def (ξ : ℝ) :
    modulateOp ξ =
      smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) := by rfl

@[simp, grind =]
theorem modulateOp_apply (ξ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    modulateOp ξ f x = Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f x := by
  simpa [modulateOp_def] using smulLeftCLM_apply_apply (F := ℂ) (hasTemperateGrowth_exp_I_mul ξ) f x

@[simp]
theorem modulateOp_zero : modulateOp 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by ext f x; simp

/-- Composition of frequency modulations adds the frequencies:
$W_\xi \circ W_\eta = W_{\xi + \eta}$. -/
theorem modulateOp_comp_modulateOp (ξ η : ℝ) :
    (modulateOp ξ).comp (modulateOp η) = modulateOp (ξ + η) := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, modulateOp_apply, ← mul_assoc, ← Complex.exp_add,
    Complex.ofReal_add]
  congr 2; ring

@[simp]
theorem modulateOp_apply_modulateOp (ξ η : ℝ) (f : 𝓢(ℝ, ℂ)) :
    modulateOp ξ (modulateOp η f) = modulateOp (ξ + η) f :=
  DFunLike.congr_fun (modulateOp_comp_modulateOp ξ η) f

/-- Frequency modulation preserves the $L^2(\mathbb{R})$ inner product on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem inner_toLp_modulateOp (ξ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪(modulateOp ξ f).toLp 2 volume, (modulateOp ξ g).toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  rw [inner_toL2_toL2_eq _ _ volume, inner_toL2_toL2_eq _ _ volume]
  congr 1; ext x
  simp only [modulateOp_apply, RCLike.inner_apply', map_mul, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal]
  calc
    (cexp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (starRingEnd ℂ) (f x)) *
        (cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g x)
      = (cexp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * cexp (Complex.I * (ξ : ℂ) * (x : ℂ))) *
          ((starRingEnd ℂ) (f x) * g x) := by ring
    _ = cexp (-Complex.I * (ξ : ℂ) * (x : ℂ) + Complex.I * (ξ : ℂ) * (x : ℂ)) *
          ((starRingEnd ℂ) (f x) * g x) := by rw [← Complex.exp_add]
    _ = (starRingEnd ℂ) (f x) * g x := by simp

/-- Frequency modulation preserves the $L^2(\mathbb{R})$ norm on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
@[simp]
theorem norm_toLp_modulateOp (ξ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖(modulateOp ξ f).toLp 2 volume‖ = ‖f.toLp 2 volume‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toLp_modulateOp]

/-- Frequency modulation commutes with the position operator: $Q(W_\xi f) = W_\xi(Qf)$. -/
theorem posOp_modulateOp (ξ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    posOp (modulateOp ξ f) = modulateOp ξ (posOp f) := by
  ext x
  simp only [posOp_apply, modulateOp_apply]
  ring

/-- Conjugating $Q$ by the unitary modulation $W_\xi$ leaves $Q$ invariant:
$W_{-\xi} Q W_\xi f = Qf$. -/
theorem modulateOp_neg_posOp_modulateOp (ξ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    modulateOp (-ξ) (posOp (modulateOp ξ f)) = posOp f := by
  rw [posOp_modulateOp, modulateOp_apply_modulateOp, neg_add_cancel, modulateOp_zero,
    ContinuousLinearMap.id_apply]

/-- Intertwining of the shifted momentum operator with frequency modulation:
$(P - \xi I)(W_\xi f) = W_\xi(Pf)$. -/
theorem momOp_sub_smul_modulateOp (ξ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (momOp - (ξ : ℂ) • 1) (modulateOp ξ f) = modulateOp ξ (momOp f) := by
  ext x
  have hexp_deriv :
      HasDerivAt (fun y : ℝ ↦ cexp (Complex.I * (ξ : ℂ) * (y : ℂ)))
        ((Complex.I * (ξ : ℂ)) * cexp (Complex.I * (ξ : ℂ) * (x : ℂ))) x := by
    simpa only [Complex.ofReal_one, mul_one, mul_comm (cexp _)] using
      (((hasDerivAt_id' x).ofReal_comp.const_mul (Complex.I * (ξ : ℂ))).cexp)
  have hd : deriv (modulateOp ξ f) x =
      (Complex.I * (ξ : ℂ)) * cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f x +
        cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * deriv f x := by
    have hfun : (modulateOp ξ f : ℝ → ℂ) =
        fun y : ℝ ↦ cexp (Complex.I * (ξ : ℂ) * (y : ℂ)) * f y :=
      funext (modulateOp_apply ξ f)
    rw [hfun]
    simpa only [mul_assoc] using (hexp_deriv.fun_mul (f.hasDerivAt x)).deriv
  simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, momOp_apply, modulateOp_apply,
    hd, smul_eq_mul]
  calc
    -Complex.I * (Complex.I * (ξ : ℂ) * cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f x +
        cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * deriv f x) -
        (ξ : ℂ) * (cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f x)
      = (-(Complex.I ^ 2) - 1) * (ξ : ℂ) * cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * f x +
          cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (-Complex.I * deriv f x) := by ring
    _ = cexp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (-Complex.I * deriv f x) := by simp

/-- Conjugating $P$ by the unitary modulation $W_\xi$ shifts $P$ by $\xi$:
$W_{-\xi} P W_\xi f = (P + \xi I)f$. -/
theorem modulateOp_neg_momOp_modulateOp (ξ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    modulateOp (-ξ) (momOp (modulateOp ξ f)) = (momOp + (ξ : ℂ) • 1) f := by
  have h := congrArg (modulateOp (-ξ)) (momOp_sub_smul_modulateOp ξ f)
  simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, map_sub, map_smul,
    modulateOp_apply_modulateOp, neg_add_cancel, modulateOp_zero,
    ContinuousLinearMap.id_apply] at h
  rw [sub_eq_iff_eq_add] at h
  simpa [_root_.add_apply, add_comm] using h

/-- Spatial translation intertwines $Q_{(\lambda_1, \lambda_2)}(P, Q)$ with
$Q_{(\lambda_1, 0)}(P, Q)$. -/
theorem momPosQuadLocalizer_shiftOp (lam : Fin 2 → ℝ) (f : 𝓢(ℝ, ℂ)) :
    momPosQuadLocalizer lam (shiftOp (lam 1) f) =
      shiftOp (lam 1) (momPosQuadLocalizer (Function.update lam 1 0) f) := by
  have hmom : ∀ g : 𝓢(ℝ, ℂ),
      (momOp - (lam 0 : ℂ) • 1) (shiftOp (lam 1) g) =
        shiftOp (lam 1) ((momOp - (lam 0 : ℂ) • 1) g) := fun g ↦ by
    simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, momOp_shiftOp, map_sub,
      map_smul]
  have h0 : Function.update lam 1 0 0 = lam 0 := Function.update_of_ne (by decide) 0 lam
  have h1 : Function.update lam 1 0 1 = 0 := Function.update_self 1 0 lam
  have hzero : posOp - ((0 : ℝ) : ℂ) • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) = posOp := by simp
  rw [momPosQuadLocalizer_apply, momPosQuadLocalizer_apply, h0, h1, hzero, map_add,
    hmom, hmom, posOp_sub_smul_shiftOp, posOp_sub_smul_shiftOp]

/-- Frequency modulation intertwines $Q_{(\lambda_1, \lambda_2)}(P, Q)$ with
$Q_{(0, \lambda_2)}(P, Q)$. -/
theorem momPosQuadLocalizer_modulateOp (lam : Fin 2 → ℝ) (f : 𝓢(ℝ, ℂ)) :
    momPosQuadLocalizer lam (modulateOp (lam 0) f) =
      modulateOp (lam 0) (momPosQuadLocalizer (Function.update lam 0 0) f) := by
  have hpos : ∀ g : 𝓢(ℝ, ℂ),
      (posOp - (lam 1 : ℂ) • 1) (modulateOp (lam 0) g) =
        modulateOp (lam 0) ((posOp - (lam 1 : ℂ) • 1) g) := fun g ↦ by
    simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, posOp_modulateOp, map_sub,
      map_smul]
  have h0 : Function.update lam 0 0 0 = 0 := Function.update_self 0 0 lam
  have h1 : Function.update lam 0 0 1 = lam 1 := Function.update_of_ne (by decide) 0 lam
  have hzero : momOp - ((0 : ℝ) : ℂ) • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) = momOp := by simp
  rw [momPosQuadLocalizer_apply, momPosQuadLocalizer_apply, h0, h1, hzero, map_add,
    momOp_sub_smul_modulateOp, momOp_sub_smul_modulateOp, hpos, hpos]

/-- Spatial translation invariance of the quadratic pseudospectrum:
$\mu_{(\lambda_1, \lambda_2)}^{\mathrm{Q}}(P, Q) = \mu_{(\lambda_1, 0)}^{\mathrm{Q}}(P, Q)$. -/
theorem momPosQuadPS_update_snd_zero (lam : Fin 2 → ℝ) :
    momPosQuadPS lam = momPosQuadPS (Function.update lam 1 0) := by
  rw [momPosQuadPS_def, momPosQuadPS_def]
  congr 2; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨shiftOp (-(lam 1)) f, by simp [hf], ?_⟩
    have h := momPosQuadLocalizer_shiftOp lam (shiftOp (-(lam 1)) f)
    rw [shiftOp_apply_shiftOp, add_neg_cancel, shiftOp_zero, ContinuousLinearMap.id_apply] at h
    rw [h, norm_toLp_shiftOp]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨shiftOp (lam 1) f, by simp [hf], ?_⟩
    rw [momPosQuadLocalizer_shiftOp, norm_toLp_shiftOp]

/-- Frequency modulation invariance of the quadratic pseudospectrum:
$\mu_{(\lambda_1, \lambda_2)}^{\mathrm{Q}}(P, Q) = \mu_{(0, \lambda_2)}^{\mathrm{Q}}(P, Q)$. -/
theorem momPosQuadPS_update_fst_zero (lam : Fin 2 → ℝ) :
    momPosQuadPS lam = momPosQuadPS (Function.update lam 0 0) := by
  rw [momPosQuadPS_def, momPosQuadPS_def]
  congr 2; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨modulateOp (-(lam 0)) f, by simp [hf], ?_⟩
    have h := momPosQuadLocalizer_modulateOp lam (modulateOp (-(lam 0)) f)
    rw [modulateOp_apply_modulateOp, add_neg_cancel, modulateOp_zero,
      ContinuousLinearMap.id_apply] at h
    rw [h, norm_toLp_modulateOp]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨modulateOp (lam 0) f, by simp [hf], ?_⟩
    rw [momPosQuadLocalizer_modulateOp, norm_toLp_modulateOp]

/-! ### Section 5: Coherent Gaussian Wavepacket and Exact Joint Pseudospectra -/

/-- The $L^2(\mathbb{R})$-normalized shifted and modulated Gaussian wavepacket
$g_{\boldsymbol{\lambda}}(x) = \pi^{-1/4} \exp(i\lambda_1 x - (x - \lambda_2)^2 / 2)$ in
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def gaussianWavepacket (lam : Fin 2 → ℝ) : 𝓢(ℝ, ℂ) :=
  modulateOp (lam 0) (shiftOp (lam 1)
    (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • gaussian (V := ℝ) (by norm_num : 0 < (1 / 2 : ℂ).re)))

theorem gaussianWavepacket_def (lam : Fin 2 → ℝ) :
    gaussianWavepacket lam =
      modulateOp (lam 0) (shiftOp (lam 1)
        (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
          gaussian (V := ℝ) (by norm_num : 0 < (1 / 2 : ℂ).re))) := by
  rfl

@[simp, grind =]
theorem gaussianWavepacket_apply (lam : Fin 2 → ℝ) (x : ℝ) :
    gaussianWavepacket lam x =
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam 0 : ℂ) * x - ((x - lam 1 : ℝ) : ℂ) ^ 2 / 2) := by
  rw [gaussianWavepacket_def, modulateOp_apply, shiftOp_apply, _root_.smul_apply,
    gaussian_apply, smul_eq_mul, ← mul_left_comm, ← Complex.exp_add, ← Complex.ofReal_pow,
    Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  congr 2; ring

/-- Every coherent Gaussian wavepacket $g_{\boldsymbol{\lambda}}$ is obtained from the centered
Gaussian $g_0$ by spatial translation and frequency modulation. -/
theorem gaussianWavepacket_eq_modulateOp_shiftOp (lam : Fin 2 → ℝ) :
    gaussianWavepacket lam = modulateOp (lam 0) (shiftOp (lam 1) (gaussianWavepacket 0)) := by
  simp [gaussianWavepacket_def]

/-- The coherent Gaussian wavepacket $g_{\boldsymbol{\lambda}}$ has unit $L^2(\mathbb{R})$ norm
for every $\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
@[simp]
theorem norm_toLp_gaussianWavepacket (lam : Fin 2 → ℝ) :
    ‖(gaussianWavepacket lam).toLp 2 volume‖ = 1 := by
  rw [gaussianWavepacket_eq_modulateOp_shiftOp, norm_toLp_modulateOp, norm_toLp_shiftOp]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
    inner_toL2_toL2_eq _ _ volume]
  have hint_c : Integrable (fun x : ℝ ↦ ⟪gaussianWavepacket 0 x, gaussianWavepacket 0 x⟫_ℂ)
      volume := by
    refine ((gaussianWavepacket 0).integrable_norm_pow_mul_norm_sq (μ := volume) 0).mono'
      (((gaussianWavepacket 0).continuous.inner
        (gaussianWavepacket 0).continuous).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    simp [inner_self_eq_norm_sq_to_K]
  change Complex.reCLM (∫ x : ℝ, ⟪gaussianWavepacket 0 x, gaussianWavepacket 0 x⟫_ℂ) = 1
  rw [← Complex.reCLM.integral_comp_comm hint_c]
  have hpt : (fun x : ℝ ↦ Complex.reCLM ⟪gaussianWavepacket 0 x, gaussianWavepacket 0 x⟫_ℂ) =
      fun x : ℝ ↦ Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * x ^ 2) := by
    ext x
    have hval : gaussianWavepacket 0 x =
        ((Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [gaussianWavepacket_apply]
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_sub,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hpos : 0 ≤ Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x ^ 2 / 2)) := by positivity
    change (⟪gaussianWavepacket 0 x, gaussianWavepacket 0 x⟫_ℂ).re = _
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, hval, Complex.norm_real,
      Real.norm_of_nonneg hpos, mul_pow, ← Real.rpow_natCast (Real.pi ^ _),
      ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_nat_mul]
    congr 1 <;> ring_nf
  rw [hpt, integral_const_mul, integral_gaussian 1, div_one, Real.sqrt_eq_rpow,
    ← Real.rpow_add Real.pi_pos]
  norm_num

/-- Annihilation identity for coherent Gaussian wavepackets:
$(P - \lambda_1 I)g_{\boldsymbol{\lambda}} = i(Q - \lambda_2 I)g_{\boldsymbol{\lambda}}$. -/
theorem momOp_sub_eq_I_smul_posOp_sub_gaussianWavepacket (lam : Fin 2 → ℝ) :
    (momOp - (lam 0 : ℂ) • 1) (gaussianWavepacket lam) =
      Complex.I • (posOp - (lam 1 : ℂ) • 1) (gaussianWavepacket lam) := by
  let c : ℂ := ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)
  have hg0 : momOp (gaussianWavepacket 0) = Complex.I • posOp (gaussianWavepacket 0) := by
    ext x
    have hfun : (gaussianWavepacket 0 : ℝ → ℂ) =
        fun y : ℝ ↦ c * cexp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2) := by
      ext y
      rw [gaussianWavepacket_apply]
      simp only [c, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
      congr 2; ring
    have hd : deriv (gaussianWavepacket 0) x = -(x : ℂ) * gaussianWavepacket 0 x := by
      have hderiv : HasDerivAt (gaussianWavepacket 0 : ℝ → ℂ)
          (c * ((-(1 / 2 : ℂ) * (2 * (x : ℂ))) * cexp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2))) x := by
        rw [hfun]
        have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
          simpa using (((hasDerivAt_id' x).ofReal_comp).fun_pow 2)
        have hexp : HasDerivAt (fun y : ℝ ↦ cexp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2))
            ((-(1 / 2 : ℂ) * (2 * (x : ℂ))) * cexp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2)) x := by
          simpa only [mul_comm (cexp _)] using (hsq.const_mul (-(1 / 2 : ℂ))).cexp
        exact hexp.const_mul c
      rw [hderiv.deriv, congrFun hfun x]
      ring
    simp only [momOp_apply, hd, _root_.smul_apply, posOp_apply, smul_eq_mul]
    ring
  have hpos : (posOp - (lam 1 : ℂ) • 1)
      (modulateOp (lam 0) (shiftOp (lam 1) (gaussianWavepacket 0))) =
      modulateOp (lam 0) (shiftOp (lam 1) (posOp (gaussianWavepacket 0))) := by
    rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, posOp_modulateOp,
      ← map_smul (modulateOp (lam 0)), ← map_sub (modulateOp (lam 0))]
    exact congrArg (modulateOp (lam 0)) (posOp_sub_smul_shiftOp (lam 1) (gaussianWavepacket 0))
  rw [gaussianWavepacket_eq_modulateOp_shiftOp, momOp_sub_smul_modulateOp, momOp_shiftOp, hg0,
    map_smul, map_smul, hpos]

/-- Every coherent Gaussian wavepacket $g_{\boldsymbol{\lambda}}$ is an eigenvector of the
quadratic localizer $Q_{\boldsymbol{\lambda}}(P, Q)$ with eigenvalue $1$:
$Q_{\boldsymbol{\lambda}}(P, Q)g_{\boldsymbol{\lambda}} = g_{\boldsymbol{\lambda}}$. -/
theorem momPosQuadLocalizer_gaussianWavepacket (lam : Fin 2 → ℝ) :
    momPosQuadLocalizer lam (gaussianWavepacket lam) = gaussianWavepacket lam := by
  set A := momOp - (lam 0 : ℂ) • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
  set B := posOp - (lam 1 : ℂ) • (1 : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
  set g := gaussianWavepacket lam
  have hAB : A g = Complex.I • B g := momOp_sub_eq_I_smul_posOp_sub_gaussianWavepacket lam
  have hcomm : A (B g) - B (A g) = (-Complex.I) • g := momOp_sub_posOp_sub_commutator lam g
  have hBA : B (A g) = Complex.I • B (B g) := by rw [hAB, map_smul]
  have hABg : A (B g) = Complex.I • B (B g) + (-Complex.I) • g :=
    sub_eq_iff_eq_add'.mp (hBA ▸ hcomm)
  rw [momPosQuadLocalizer_apply, hAB, map_smul, hABg, smul_add, smul_smul, smul_smul,
    show Complex.I * Complex.I = -1 by simp, show Complex.I * (-Complex.I) = 1 by simp,
    neg_one_smul, one_smul]
  abel

/-- The pair $(0, g_{\boldsymbol{\lambda}})$ lies in the kernel of the Clifford localizer
$L_{\boldsymbol{\lambda}}(P, Q)$. -/
theorem momPosCliffordLocalizer_zero_gaussianWavepacket (lam : Fin 2 → ℝ) :
    momPosCliffordLocalizer lam (0, gaussianWavepacket lam) = 0 := by
  rw [momPosCliffordLocalizer_apply, _root_.sub_apply, _root_.smul_apply,
    momOp_sub_eq_I_smul_posOp_sub_gaussianWavepacket, sub_self, map_zero]
  rfl

/-- Zero is the least element of the Clifford-localizer norm image on the unit sphere of
$\mathcal{S}(\mathbb{R}, \mathbb{C}) \oplus \mathcal{S}(\mathbb{R}, \mathbb{C})$, attained at
$(0, g_{\boldsymbol{\lambda}})$. -/
theorem isLeast_momPosCliffordPS_image (lam : Fin 2 → ℝ) :
    IsLeast ((fun p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) ↦
      √(‖(momPosCliffordLocalizer lam p).1.toLp 2 volume‖ ^ 2 +
        ‖(momPosCliffordLocalizer lam p).2.toLp 2 volume‖ ^ 2)) ''
      {p | ‖p.1.toLp 2 volume‖ ^ 2 + ‖p.2.toLp 2 volume‖ ^ 2 = 1}) 0 := by
  refine ⟨⟨(0, gaussianWavepacket lam), ?_, ?_⟩, ?_⟩
  · simp [toLp_two_zero]
  · dsimp only
    rw [momPosCliffordLocalizer_zero_gaussianWavepacket]
    simp [toLp_two_zero]
  · rintro _ ⟨p, _, rfl⟩
    exact Real.sqrt_nonneg _

/-- The Clifford pseudospectrum of momentum and position vanishes identically:
$\mu_{\boldsymbol{\lambda}}^{\mathrm{C}}(P, Q) = 0$ for all
$\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
theorem momPosCliffordPS_eq_zero (lam : Fin 2 → ℝ) :
    momPosCliffordPS lam = 0 :=
  (isLeast_momPosCliffordPS_image lam).csInf_eq

/-- One is the least element of the sum-of-squares uncertainty image on the $L^2$-unit sphere of
$\mathcal{S}(\mathbb{R}, \mathbb{C})$, attained at $g_{\boldsymbol{\lambda}}$. -/
theorem isLeast_momPosQuadPSAlt_image (lam : Fin 2 → ℝ) :
    IsLeast ((fun f : 𝓢(ℝ, ℂ) ↦
      √(‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 +
        ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ ^ 2)) ''
      {f | ‖f.toLp 2 volume‖ = 1}) 1 := by
  refine ⟨⟨gaussianWavepacket lam, norm_toLp_gaussianWavepacket lam, ?_⟩, ?_⟩
  · dsimp only
    rw [← inner_toLp_momPosQuadLocalizer lam (gaussianWavepacket lam),
      momPosQuadLocalizer_gaussianWavepacket, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq, norm_toLp_gaussianWavepacket]
    norm_num
  · rintro _ ⟨f, hf, rfl⟩
    exact Real.le_sqrt_of_sq_le (by simpa using norm_toLp_momOp_sq_add_posOp_sq_ge lam hf)

/-- The sum-of-squares quadratic pseudospectrum of momentum and position equals $1$ identically:
`momPosQuadPSAlt lam = 1` for all $\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
theorem momPosQuadPSAlt_eq_one (lam : Fin 2 → ℝ) :
    momPosQuadPSAlt lam = 1 :=
  (isLeast_momPosQuadPSAlt_image lam).csInf_eq

/-- One is the least element of the quadratic-localizer $L^2$-norm image on the $L^2$-unit sphere
of $\mathcal{S}(\mathbb{R}, \mathbb{C})$, attained at $g_{\boldsymbol{\lambda}}$. -/
theorem isLeast_momPosQuadLocalizer_norm_image (lam : Fin 2 → ℝ) :
    IsLeast ((fun f : 𝓢(ℝ, ℂ) ↦ ‖(momPosQuadLocalizer lam f).toLp 2 volume‖) ''
      {f | ‖f.toLp 2 volume‖ = 1}) 1 := by
  refine ⟨⟨gaussianWavepacket lam, norm_toLp_gaussianWavepacket lam, ?_⟩, ?_⟩
  · dsimp only
    rw [momPosQuadLocalizer_gaussianWavepacket, norm_toLp_gaussianWavepacket]
  · rintro _ ⟨f, hf, rfl⟩
    calc
      (1 : ℝ) ≤ ‖((momOp - (lam 0 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 +
          ‖((posOp - (lam 1 : ℂ) • 1) f).toLp 2 volume‖ ^ 2 :=
        norm_toLp_momOp_sq_add_posOp_sq_ge lam hf
      _ = (⟪f.toLp 2 volume, (momPosQuadLocalizer lam f).toLp 2 volume⟫_ℂ).re :=
        (inner_toLp_momPosQuadLocalizer lam f).symm
      _ ≤ ‖⟪f.toLp 2 volume, (momPosQuadLocalizer lam f).toLp 2 volume⟫_ℂ‖ :=
        Complex.re_le_norm _
      _ ≤ ‖f.toLp 2 volume‖ * ‖(momPosQuadLocalizer lam f).toLp 2 volume‖ :=
        norm_inner_le_norm _ _
      _ = ‖(momPosQuadLocalizer lam f).toLp 2 volume‖ := by rw [hf, one_mul]

/-- The quadratic pseudospectrum of momentum and position equals $1$ identically:
$\mu_{\boldsymbol{\lambda}}^{\mathrm{Q}}(P, Q) = 1$ for all
$\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
theorem momPosQuadPS_eq_one (lam : Fin 2 → ℝ) :
    momPosQuadPS lam = 1 := by
  rw [momPosQuadPS_def, (isLeast_momPosQuadLocalizer_norm_image lam).csInf_eq, Real.sqrt_one]

/-- Equivalence of the quadratic-localizer and sum-of-squares definitions of the quadratic
pseudospectrum of momentum and position for all $\boldsymbol{\lambda} \in \mathbb{R}^2$. -/
theorem momPosQuadPS_eq_momPosQuadPSAlt (lam : Fin 2 → ℝ) :
    momPosQuadPS lam = momPosQuadPSAlt lam := by
  rw [momPosQuadPS_eq_one, momPosQuadPSAlt_eq_one]

end Papers.arxiv_2402_15934

end
