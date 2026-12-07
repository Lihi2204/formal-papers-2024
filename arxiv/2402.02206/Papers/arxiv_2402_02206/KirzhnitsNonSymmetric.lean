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

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Non-Symmetric Kirzhnits and Wigner--Kirkwood One-Body Density Matrices

Formalizes the non-symmetric Cartesian $(\mathbf{r}, \mathbf{r}')$ derivations in Section 2
(`section_KODM.tex:1-49, 94-99`) and Appendix A.1 (`section_AppendixA.tex:1-53`) of
`arXiv:2402.02206v3` across arbitrary spatial dimensions $d \in \mathbb{N}$ under standard Lean
axioms:

1. **Right-half-plane congruence**: `HasCausalInvLaplace.congr_re_pos` and
   `causalInvLaplace_congr_re_pos`.
2. **Two-Bessel reduction and directional-Hessian form of $A_2$**: `kodmA2TwoBessel`,
   `kodmA2_eq_kodmA2TwoBessel` (Putaja et al. 2012 Eq. (17)),
   and `kodmA2_eq_directionalHessian`.
3. **Closed-form Gaussian momentum evaluations**: `blochC0_eq_freeBlochFactor` through
   `blochC2NonSymm_eq_freeBlochFactor` (`\label{Bloch0term}`--`\label{Bloch2term}`,
   `\label{Cr0}`--`\label{Cr2}`).
4. **Appendix A.1 inverse Laplace derivations**: `wkodmA0NonSymm_eq_kodmA0`,
   `wkodmA1NonSymm_eq_kodmA1`, `wkodmA2NonSymm_eq_kodmA2`, `wkodmNonSymm_eq_kodmNonSymm`
   (`\label{A0term2}`--`\label{A2term2}`), and `wkodmNonSymm_of_le`.
5. **Source discrepancies refutations**:
   - `\label{Cr1}` (`section_AppendixA.tex:11`): duplicated $-(\mathrm{i}\beta^2/(2m))$ prefactor
     (`blochC1NonSymmPrinted`, `blochC1NonSymmPrinted_ne_blochC1NonSymm_linear`).
   - `\label{wr2}` / `\label{Bloch2term}` (`section_AppendixA.tex:17`, `section_KODM.tex:43`):
     cubic $-(\beta^3/(4m))\nabla_{\mathbf{r}}^2 V$ vs $\beta^2$ (`wkWeight2Printed`,
     `blochC2NonSymmPrinted`, `blochC2NonSymmPrinted_ne_blochC2NonSymm_quadratic`,
     `causalInvLaplace_blochC2NonSymmPrinted_ne_kodmA2`).
   - `section_AppendixA.tex:41-44`: omitted exponent $2$ on $\langle \nabla_{\mathbf{r}}
     V(\mathbf{r}), \mathbf{s} \rangle$ in line 43 (`kodmA2InvLaplacePrinted`,
     `kodmA2InvLaplacePrinted_eq_kodmA2_add`, `kodmA2InvLaplacePrinted_ne_kodmA2_linear`,
     `kodmA2InvLaplacePrinted_ne_wkodmA2NonSymm_linear`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

/-! ### 1. Right-Half-Plane Congruence for Causal Inverse Laplace Transforms -/

/-- Right-half-plane congruence for `HasCausalInvLaplace`: complex kernels agreeing on
$\{\beta \in \mathbb{C} \mid \mathrm{Re}\,\beta > 0\}$ have identical causal inverse Laplace
transforms. -/
theorem HasCausalInvLaplace.congr_re_pos {V : ℝ} {F₁ F₂ : ℂ → ℂ} {f : ℝ → ℂ}
    (h : ∀ β : ℂ, 0 < β.re → F₁ β = F₂ β) :
    HasCausalInvLaplace V F₁ f ↔ HasCausalInvLaplace V F₂ f := by
  simp only [hasCausalInvLaplace_iff]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun β ↦ imp_congr_right fun hβ ↦ ?_
  rw [h β hβ]

private lemma HasCausalInvLaplace.of_congr {V : ℝ} {F₁ F₂ : ℂ → ℂ} {f₁ f₂ : ℝ → ℂ}
    (h : HasCausalInvLaplace V F₂ f₂) (hF : ∀ β : ℂ, 0 < β.re → F₁ β = F₂ β)
    (hf : ∀ μ : ℝ, f₁ μ = f₂ μ) : HasCausalInvLaplace V F₁ f₁ :=
  funext hf ▸ (HasCausalInvLaplace.congr_re_pos hF).mpr h

/-- Right-half-plane congruence for `causalInvLaplace` on causal Laplace-invertible kernels. -/
theorem causalInvLaplace_congr_re_pos {V : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h : ∀ β : ℂ, 0 < β.re → F₁ β = F₂ β) (hF : ∃ f, HasCausalInvLaplace V F₂ f) (μ : ℝ) :
    causalInvLaplace V F₁ μ = causalInvLaplace V F₂ μ := by
  obtain ⟨f, hf₂⟩ := hF
  rw [((HasCausalInvLaplace.congr_re_pos h).mpr hf₂).causalInvLaplace_apply,
    hf₂.causalInvLaplace_apply]

/-! ### 2. Two-Bessel Reduction and Directional-Hessian Form of $A_2$ -/

/-- Two-Bessel-basis representation of $A_2(\mathbf{r}, \mathbf{r}')$ in terms of $J_{d/2}(z)$ and
$J_{d/2 - 1}(z)$ at $z = k_F(\mathbf{r}) \|\mathbf{r} - \mathbf{r}'\|$, obtained by eliminating
$J_{d/2 - 2}(z)$ and $J_{d/2 - 3}(z)$ via contiguous Bessel recurrences. -/
def kodmA2TwoBessel (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let kF := fermiWavenumber m ħ μ V r; let s := ‖symmRel r r'‖
  (((d : ℝ) - 2) * besselPrefactor d 4 1 24 ((d : ℝ) / 2 - 1) g kF s -
      besselPrefactor d 4 2 24 ((d : ℝ) / 2) g kF s) * Δ (fermiWavenumberSq m ħ μ V) r +
    ((((d : ℝ) - 4) * ((d : ℝ) - 2) * besselPrefactor d 6 1 96 ((d : ℝ) / 2 - 1) g kF s -
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 1) g kF s) -
      ((d : ℝ) - 4) * besselPrefactor d 6 2 96 ((d : ℝ) / 2) g kF s) *
      ‖∇ (fermiWavenumberSq m ħ μ V) r‖ ^ 2 +
    (((d : ℝ) - 2) * besselPrefactor d 6 3 32 ((d : ℝ) / 2 - 1) g kF s -
      besselPrefactor d 6 4 32 ((d : ℝ) / 2) g kF s) *
      ⟪∇ (fermiWavenumberSq m ħ μ V) r, s⁻¹ • symmRel r r'⟫_ℝ ^ 2 +
    besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g kF s *
      ⟪∇ (fun y ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) y, ‖symmRel y r'‖⁻¹ • symmRel y r'⟫_ℝ) r,
        s⁻¹ • symmRel r r'⟫_ℝ

theorem kodmA2TwoBessel_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA2TwoBessel d g m ħ μ V = fun r r' ↦
      let kF := fermiWavenumber m ħ μ V r; let s := ‖symmRel r r'‖
      (((d : ℝ) - 2) * besselPrefactor d 4 1 24 ((d : ℝ) / 2 - 1) g kF s -
          besselPrefactor d 4 2 24 ((d : ℝ) / 2) g kF s) * Δ (fermiWavenumberSq m ħ μ V) r +
        ((((d : ℝ) - 4) * ((d : ℝ) - 2) * besselPrefactor d 6 1 96 ((d : ℝ) / 2 - 1) g kF s -
            besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 1) g kF s) -
          ((d : ℝ) - 4) * besselPrefactor d 6 2 96 ((d : ℝ) / 2) g kF s) *
          ‖∇ (fermiWavenumberSq m ħ μ V) r‖ ^ 2 +
        (((d : ℝ) - 2) * besselPrefactor d 6 3 32 ((d : ℝ) / 2 - 1) g kF s -
          besselPrefactor d 6 4 32 ((d : ℝ) / 2) g kF s) *
          ⟪∇ (fermiWavenumberSq m ħ μ V) r, s⁻¹ • symmRel r r'⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g kF s *
          ⟪∇ (fun y ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) y, ‖symmRel y r'‖⁻¹ • symmRel y r'⟫_ℝ) r,
            s⁻¹ • symmRel r r'⟫_ℝ := by rfl

@[simp, grind =]
theorem kodmA2TwoBessel_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    kodmA2TwoBessel d g m ħ μ V r r' =
      let kF := fermiWavenumber m ħ μ V r; let s := ‖symmRel r r'‖
      (((d : ℝ) - 2) * besselPrefactor d 4 1 24 ((d : ℝ) / 2 - 1) g kF s -
          besselPrefactor d 4 2 24 ((d : ℝ) / 2) g kF s) * Δ (fermiWavenumberSq m ħ μ V) r +
        ((((d : ℝ) - 4) * ((d : ℝ) - 2) * besselPrefactor d 6 1 96 ((d : ℝ) / 2 - 1) g kF s -
            besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 1) g kF s) -
          ((d : ℝ) - 4) * besselPrefactor d 6 2 96 ((d : ℝ) / 2) g kF s) *
          ‖∇ (fermiWavenumberSq m ħ μ V) r‖ ^ 2 +
        (((d : ℝ) - 2) * besselPrefactor d 6 3 32 ((d : ℝ) / 2 - 1) g kF s -
          besselPrefactor d 6 4 32 ((d : ℝ) / 2) g kF s) *
          ⟪∇ (fermiWavenumberSq m ħ μ V) r, s⁻¹ • symmRel r r'⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g kF s *
          ⟪∇ (fun y ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) y, ‖symmRel y r'‖⁻¹ • symmRel y r'⟫_ℝ) r,
            s⁻¹ • symmRel r r'⟫_ℝ := by rfl

/-- Exact equivalence between the four-order Bessel form `kodmA2` and the two-order Bessel basis
form `kodmA2TwoBessel` whenever $z = k_F(\mathbf{r}) \|\mathbf{r} - \mathbf{r}'\| \ne 0$. -/
theorem kodmA2_eq_kodmA2TwoBessel {d : ℕ} (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {r r' : EuclideanSpace ℝ (Fin d)} (hz : fermiWavenumber m ħ μ V r * ‖symmRel r r'‖ ≠ 0) :
    kodmA2 d g m ħ μ V r r' = kodmA2TwoBessel d g m ħ μ V r r' := by
  simp only [kodmA2_apply, kodmA2TwoBessel_apply, besselPrefactor_apply]
  set z := fermiWavenumber m ħ μ V r * ‖symmRel r r'‖
  rw [besselJ_sub_two_eq (ν := (d : ℝ) / 2) hz, besselJ_sub_three_eq (ν := (d : ℝ) / 2) hz]
  field_simp [hz]; ring

/-- In the classically allowed off-diagonal regime ($m > 0$, $\hbar > 0$, $\mathbf{r} \ne
\mathbf{r}'$, $V(\mathbf{r}) < \mu$), `kodmA2` coincides with `kodmA2TwoBessel`. -/
theorem kodmA2_eq_kodmA2TwoBessel_of_lt {d : ℕ} (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') (hV : V r < μ) :
    kodmA2 d g m ħ μ V r r' = kodmA2TwoBessel d g m ħ μ V r r' := by
  have hs : symmRel r r' ≠ 0 := by rw [symmRel_def]; exact sub_ne_zero.mpr hrr'
  exact kodmA2_eq_kodmA2TwoBessel g m ħ μ V
    (mul_ne_zero (fermiWavenumber_pos hm hħ hV).ne' (norm_ne_zero_iff.mpr hs))

/-- Off-diagonal directional-Hessian representation of `kodmA2` for $\mathbf{r} \ne \mathbf{r}'$
and $V$ of class $C^2$ at $\mathbf{r}$. -/
theorem kodmA2_eq_directionalHessian {d : ℕ} (g m ħ μ : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {r r' : EuclideanSpace ℝ (Fin d)} (hrr' : r ≠ r') (hV : ContDiffAt ℝ 2 V r) :
    kodmA2 d g m ħ μ V r r' =
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          Δ (fermiWavenumberSq m ħ μ V) r +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) r‖ ^ 2 +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) r, ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V r) ‖symmRel r r'‖ *
          directionalHessian (fermiWavenumberSq m ħ μ V) r (‖symmRel r r'‖⁻¹ • symmRel r r') := by
  have hkF_cd : ContDiffAt ℝ 2 (fermiWavenumberSq m ħ μ V) r := by
    rw [fermiWavenumberSq_def]; exact contDiffAt_const.mul (contDiffAt_const.sub hV)
  rw [kodmA2_apply]; congr 2; simp_rw [symmRel_def]
  exact inner_gradient_inner_gradient_unit_sub_eq_directionalHessian hrr' hkF_cd

/-! ### 3. Closed-Form Gaussian Momentum Evaluations -/

private lemma exp_classicalHamiltonian_eq {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) + (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) =
      Complex.exp (-β * (V x : ℂ)) * freeMomentumGaussian m ħ β s p := by
  rw [classicalHamiltonian_apply, freeMomentumGaussian_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eq_two_pi_hbar_pow_mul {d : ℕ} {ħ : ℝ} (hħ : 0 < ħ) {I R : ℂ}
    (h : (1 / (2 * Real.pi * ħ) ^ d : ℂ) * I = R) : I = (2 * Real.pi * (ħ : ℂ)) ^ d * R := by
  have hZ : (2 * Real.pi * (ħ : ℂ)) ^ d ≠ 0 := pow_ne_zero d (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr hħ.ne'))
  rw [← h]; field_simp [hZ]

/-- Closed-form Gaussian evaluation of `blochC0` for $m > 0$, $\hbar > 0$, $\mathrm{Re}\,\beta > 0$.
-/
theorem blochC0_eq_freeBlochFactor {d : ℕ} (g : ℝ) {m ħ : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC0 g m ħ V x s β =
      (g : ℂ) * Complex.exp (-β * (V x : ℂ)) * freeBlochFactor d m ħ β s := by
  rw [blochC0_apply]; simp_rw [exp_classicalHamiltonian_eq]
  rw [integral_const_mul, ← integral_freeMomentumGaussian hm hħ hβ s]; push_cast; ring

/-- Closed-form Gaussian evaluation of `blochC0NonSymm` for $m > 0$, $\hbar > 0$, and
$\mathrm{Re}\,\beta > 0$. -/
theorem blochC0NonSymm_eq_freeBlochFactor {d : ℕ} (g : ℝ) {m ħ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (r r' : EuclideanSpace ℝ (Fin d)) {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC0NonSymm g m ħ V r r' β =
      (g : ℂ) * Complex.exp (-β * (V r : ℂ)) * freeBlochFactor d m ħ β (symmRel r r') := by
  rw [blochC0NonSymm_apply, blochC0_eq_freeBlochFactor g V r (symmRel r r') hm hħ hβ]

/-- Explicit momentum-integral representation of `blochC1` obtained by factoring
$-(\mathrm{i}\beta^2 / (2m))$ out of `wkWeight1`. -/
theorem blochC1_eq_momentum_integral {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC1 g m ħ V x s β =
      -(Complex.I * (g : ℂ) * (ħ : ℂ) * β ^ 2 / (2 * (m : ℂ) * (2 * Real.pi * ħ) ^ d)) *
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
              (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * (⟪∇ V x, p⟫_ℝ : ℂ) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
            (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight1 m V x p β) =
      fun p ↦ -(Complex.I * β ^ 2 / (2 * (m : ℂ))) *
        (Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
            (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * (⟪∇ V x, p⟫_ℝ : ℂ)) := by
    ext p; rw [wkWeight1_apply, real_inner_comm (∇ V x) p]; ring
  rw [blochC1_apply, heq, integral_const_mul]; push_cast; ring

/-- Closed-form Gaussian evaluation of `blochC1` for $m > 0$, $\hbar > 0$, $\mathrm{Re}\,\beta > 0$.
-/
theorem blochC1_eq_freeBlochFactor {d : ℕ} (g : ℝ) {m ħ : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x s : EuclideanSpace ℝ (Fin d)) {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC1 g m ħ V x s β = ((g : ℂ) * β / 2) * (⟪∇ V x, s⟫_ℝ : ℂ) *
      Complex.exp (-β * (V x : ℂ)) * freeBlochFactor d m ħ β s := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have heq : (fun p : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
            (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight1 m V x p β) =
      fun p ↦ (-(Complex.I * β ^ 2 / (2 * (m : ℂ))) * Complex.exp (-β * (V x : ℂ))) *
        ((⟪p, ∇ V x⟫_ℝ : ℂ) * freeMomentumGaussian m ħ β s p) := by
    ext p; rw [exp_classicalHamiltonian_eq, wkWeight1_apply]; ring
  rw [blochC1_apply, heq, integral_const_mul,
    eq_two_pi_hbar_pow_mul hħ (integral_inner_mul_freeMomentumGaussian hm hħ hβ (∇ V x) s)]
  push_cast; field_simp [hβ0, Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne',
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [Complex.I_sq]; ring

/-- Closed-form Gaussian evaluation of `blochC1NonSymm` for $m > 0$, $\hbar > 0$, and
$\mathrm{Re}\,\beta > 0$. -/
theorem blochC1NonSymm_eq_freeBlochFactor {d : ℕ} (g : ℝ) {m ħ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (r r' : EuclideanSpace ℝ (Fin d)) {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC1NonSymm g m ħ V r r' β = ((g : ℂ) * β / 2) * (⟪∇ V r, symmRel r r'⟫_ℝ : ℂ) *
      Complex.exp (-β * (V r : ℂ)) * freeBlochFactor d m ħ β (symmRel r r') := by
  rw [blochC1NonSymm_apply, blochC1_eq_freeBlochFactor g V r (symmRel r r') hm hħ hβ]

private lemma fderiv_rel_gaussian_exp {d : ℕ} (m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r s v : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    fderiv ℝ (fun s' : EuclideanSpace ℝ (Fin d) ↦ β ^ (-((d : ℂ) / 2) + 2) *
        Complex.exp (-((m * ‖s'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))) s v =
      -(β ^ (-((d : ℂ) / 2) + 2) * ((m / ħ ^ 2 : ℝ) : ℂ) * (⟪s, v⟫_ℝ : ℂ) / β) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : E → ℂ := fun s' ↦ -((m * ‖s'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ)
  have hnsq : HasFDerivAt (fun s' : E ↦ ‖s'‖ ^ 2) ((2 : ℝ) • innerSL ℝ s) s := by
    simpa [two_smul] using TauCeti.hasFDerivAt_norm_sq_sub (0 : E) s
  have hreal : HasFDerivAt (fun s' : E ↦ m * ‖s'‖ ^ 2 / (2 * ħ ^ 2))
      ((m / ħ ^ 2) • innerSL ℝ s) s := by
    rw [show (fun s' : E ↦ m * ‖s'‖ ^ 2 / (2 * ħ ^ 2)) = fun s' ↦ (m / (2 * ħ ^ 2)) * ‖s'‖ ^ 2
      from funext fun _ ↦ by ring]
    refine (hnsq.const_mul (m / (2 * ħ ^ 2))).congr_fderiv ?_
    ext w; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  let Lc : ℝ →L[ℝ] ℂ :=
    ((-β⁻¹) • (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp Complex.ofRealCLM
  have harg : HasFDerivAt φ (Lc.comp ((m / ħ ^ 2) • innerSL ℝ s)) s := by
    have heq : φ = fun s' : E ↦ Lc (m * ‖s'‖ ^ 2 / (2 * ħ ^ 2)) + (-β * (V r : ℂ)) := by
      ext s'; simp [φ, Lc, div_eq_inv_mul, sub_eq_add_neg]
    rw [heq]; exact (Lc.hasFDerivAt.comp s hreal).add_const (-β * (V r : ℂ))
  let Lmul : ℂ →L[ℝ] ℂ :=
    (β ^ (-((d : ℂ) / 2) + 2)) • (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hfull : HasFDerivAt (fun s' : E ↦ β ^ (-((d : ℂ) / 2) + 2) * Complex.exp (φ s'))
      (Lmul.comp (Complex.exp (φ s) • (Lc.comp ((m / ħ ^ 2) • innerSL ℝ s)))) s :=
    Lmul.hasFDerivAt.comp s harg.cexp
  rw [show (fun s' : E ↦ β ^ (-((d : ℂ) / 2) + 2) *
    Complex.exp (-((m * ‖s'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))) =
    fun s' ↦ β ^ (-((d : ℂ) / 2) + 2) * Complex.exp (φ s') from rfl, hfull.fderiv]
  simp only [φ, Lmul, Lc, comp_apply, smul_apply, coe_restrictScalars',
    ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    Complex.ofReal_mul]; ring

/-- Relative-gradient representation of `blochC1NonSymm` as the directional derivative with respect
to $\mathbf{s} = \mathbf{r} - \mathbf{r}'$ along $\nabla V(\mathbf{r})$ for $m > 0$, $\hbar > 0$,
and $\mathrm{Re}\,\beta > 0$. -/
theorem blochC1NonSymm_eq_fderiv_rel {d : ℕ} (g : ℝ) {m ħ : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC1NonSymm g m ħ V r r' β =
      -((g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) /
          (2 * (2 * Real.pi) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        fderiv ℝ (fun s' ↦ β ^ (-((d : ℂ) / 2) + 2) *
          Complex.exp (-((m * ‖s'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ)))
          (symmRel r r') (∇ V r) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  rw [blochC1NonSymm_eq_freeBlochFactor g V r r' hm hħ hβ, fderiv_rel_gaussian_exp,
    freeBlochFactor_apply]
  have hpow_real : (m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
        (m / ħ ^ 2) = (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) := by
    have hm_rpow : m ^ ((d : ℝ) / 2 - 1) * m = m ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_sub_one hm.ne', div_mul_cancel₀ _ hm.ne']
    have hħ_rpow : ħ ^ ((2 : ℝ) - d) / ħ ^ 2 = ((ħ ^ 2) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_natCast ħ 2, ← Real.rpow_sub hħ,
        show (2 : ℝ) - d - ((2 : ℕ) : ℝ) = -(((2 : ℕ) : ℝ) * ((d : ℝ) / 2)) by push_cast; ring,
        Real.rpow_neg hħ.le, Real.rpow_mul hħ.le]
    rw [show (m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
        (m / ħ ^ 2) = (m ^ ((d : ℝ) / 2 - 1) * m) * (ħ ^ ((2 : ℝ) - d) / ħ ^ 2) /
          (2 * Real.pi) ^ ((d : ℝ) / 2) by ring,
      hm_rpow, hħ_rpow, div_eq_mul_inv, mul_assoc, ← mul_inv,
      ← Real.mul_rpow (by positivity) (by positivity), ← div_eq_mul_inv,
      Real.div_rpow hm.le (by positivity), mul_comm (ħ ^ 2) (2 * Real.pi)]
  have hpow_cplx : ((m / (2 * Real.pi * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) =
      (((m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
  have hβ_pow : β ^ (-((d : ℂ) / 2) + 2) = β ^ (-((d : ℂ) / 2)) * β ^ 2 := by
    rw [show (-((d : ℂ) / 2) + 2 : ℂ) = -((d : ℂ) / 2) + ((2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hβ0, Complex.cpow_natCast]
  rw [real_inner_comm (∇ V r) (symmRel r r'), hpow_cplx, ← hpow_real, hβ_pow]
  trans (((g : ℂ) * β / 2) * (⟪∇ V r, symmRel r r'⟫_ℝ : ℂ) *
      ((((m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
        (m / ħ ^ 2) : ℝ) : ℂ) * β ^ (-((d : ℂ) / 2)))) *
      (Complex.exp (-β * (V r : ℂ)) *
        Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β))
  · ring
  · rw [← Complex.exp_add, show -β * (V r : ℂ) +
        -((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β =
        -((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ) by ring]
    push_cast; field_simp [hβ0]

private lemma integrable_wkWeight2_mul_freeMomentumGaussian {d : ℕ} {m : ℝ} (ħ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x s : EuclideanSpace ℝ (Fin d)) {β : ℂ}
    (hm : 0 < m) (hβ : 0 < β.re) :
    Integrable fun p ↦ wkWeight2 m V x p β * freeMomentumGaussian m ħ β s p := by
  let c₀ : ℂ := -(β ^ 2 / (4 * m)) * (Δ V x : ℂ) + (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ)
  let B := bilinearIteratedFDerivTwo ℝ V x
  have h0 := (integrable_freeMomentumGaussian (ħ := ħ) hm hβ s).const_mul c₀
  have h1 := (integrable_bilinear_mul_freeMomentumGaussian (ħ := ħ) hm hβ B s).const_mul
    (β ^ 3 / (6 * (m : ℂ) ^ 2))
  have h2 := (integrable_inner_sq_mul_freeMomentumGaussian (ħ := ħ) hm hβ (∇ V x) s).const_mul
    (β ^ 4 / (8 * (m : ℂ) ^ 2))
  refine ((h0.add h1).sub h2).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.sub_apply, Pi.add_apply, c₀, B, wkWeight2_apply, directionalHessian_apply]; ring

/-- Closed-form Gaussian evaluation of `blochC2` for $V$ of class $C^2$ at $\mathbf{x}$, $m > 0$,
$\hbar > 0$, and $\mathrm{Re}\,\beta > 0$. -/
theorem blochC2_eq_freeBlochFactor {d : ℕ} (g : ℝ) {m ħ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (s : EuclideanSpace ℝ (Fin d)) {β : ℂ}
    (hV : ContDiffAt ℝ 2 V x) (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC2 g m ħ V x s β = (g : ℂ) * (ħ : ℂ) ^ 2 *
      (-(β ^ 2 / (12 * m)) * (Δ V x : ℂ) + (β ^ 3 / (24 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
        (β ^ 2 / (8 * (ħ : ℂ) ^ 2)) * (⟪∇ V x, s⟫_ℝ : ℂ) ^ 2 -
        (β / (6 * (ħ : ℂ) ^ 2)) * (directionalHessian V x s : ℂ)) *
      Complex.exp (-β * (V x : ℂ)) * freeBlochFactor d m ħ β s := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  let c₀ : ℂ := -(β ^ 2 / (4 * m)) * (Δ V x : ℂ) + (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ)
  let B := bilinearIteratedFDerivTwo ℝ V x
  let f₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦ c₀ * freeMomentumGaussian m ħ β s p
  let f₁ : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p ↦ (β ^ 3 / (6 * (m : ℂ) ^ 2)) * ((B p p : ℂ) * freeMomentumGaussian m ħ β s p)
  let f₂ : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p ↦ (β ^ 4 / (8 * (m : ℂ) ^ 2)) * ((⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2 * freeMomentumGaussian m ħ β s p)
  have h0_int : Integrable f₀ := (integrable_freeMomentumGaussian hm hβ s).const_mul c₀
  have h1_int : Integrable f₁ :=
    (integrable_bilinear_mul_freeMomentumGaussian hm hβ B s).const_mul _
  have h2_int : Integrable f₂ :=
    (integrable_inner_sq_mul_freeMomentumGaussian hm hβ (∇ V x) s).const_mul _
  have h01_int : Integrable fun p ↦ f₀ p + f₁ p := h0_int.add h1_int
  have hpt : (fun p ↦ Complex.exp (-β * (classicalHamiltonian m V x p : ℂ) +
        (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight2 m V x p β) =
      fun p ↦ Complex.exp (-β * (V x : ℂ)) * ((f₀ p + f₁ p) - f₂ p) := by
    ext p; simp only [f₀, f₁, f₂, c₀, B, exp_classicalHamiltonian_eq, wkWeight2_apply,
      directionalHessian_apply]; ring
  have hB_tr : ∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = Δ V x := by
    simpa only [B, directionalHessian_apply] using sum_directionalHessian_single_eq_laplacian hV
  rw [blochC2_apply, hpt, integral_const_mul, integral_sub h01_int h2_int,
    integral_add h0_int h1_int]
  dsimp only [f₀, f₁, f₂]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    eq_two_pi_hbar_pow_mul hħ (integral_freeMomentumGaussian hm hħ hβ s),
    eq_two_pi_hbar_pow_mul hħ (integral_bilinear_mul_freeMomentumGaussian hm hħ hβ B s),
    eq_two_pi_hbar_pow_mul hħ (integral_inner_sq_mul_freeMomentumGaussian hm hħ hβ (∇ V x) s),
    hB_tr, ← directionalHessian_apply]
  dsimp only [c₀]; push_cast
  field_simp [hβ0, Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne',
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-- Closed-form Gaussian evaluation of `blochC2NonSymm` for $V$ of class $C^2$ at $\mathbf{r}$,
$m > 0$, $\hbar > 0$, and $\mathrm{Re}\,\beta > 0$. -/
theorem blochC2NonSymm_eq_freeBlochFactor {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r : EuclideanSpace ℝ (Fin d)}
    (r' : EuclideanSpace ℝ (Fin d)) {β : ℂ}
    (hV : ContDiffAt ℝ 2 V r) (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC2NonSymm g m ħ V r r' β = (g : ℂ) * (ħ : ℂ) ^ 2 *
      (-(β ^ 2 / (12 * m)) * (Δ V r : ℂ) + (β ^ 3 / (24 * m)) * ((‖∇ V r‖ ^ 2 : ℝ) : ℂ) +
        (β ^ 2 / (8 * (ħ : ℂ) ^ 2)) * (⟪∇ V r, symmRel r r'⟫_ℝ : ℂ) ^ 2 -
        (β / (6 * (ħ : ℂ) ^ 2)) * (directionalHessian V r (symmRel r r') : ℂ)) *
      Complex.exp (-β * (V r : ℂ)) * freeBlochFactor d m ħ β (symmRel r r') := by
  rw [blochC2NonSymm_apply, blochC2_eq_freeBlochFactor g (symmRel r r') hV hm hħ hβ]

/-! ### 4. Non-Symmetric Wigner--Kirkwood Inverse Laplace Equivalence -/

private lemma gaussian_bessel_bridge {d : ℕ} {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) {sNorm : ℝ} (hs : 0 < sNorm)
    (hV : V r < μ) (ξ : ℝ) :
    (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) *
        ((2 * ħ ^ 2 * (μ - V r) / (m * sNorm ^ 2)) ^ (((d : ℝ) / 2 + ξ - 1) / 2) *
          Real.besselJ ((d : ℝ) / 2 + ξ - 1) (Real.sqrt (2 * m * (μ - V r)) * sNorm / ħ)) =
      (fermiWavenumber m ħ μ V r ^ d /
          (2 * Real.pi * (fermiWavenumber m ħ μ V r * sNorm)) ^ ((d : ℝ) / 2)) *
        (ħ ^ 2 * fermiWavenumber m ħ μ V r / (m * sNorm)) ^ (ξ - 1) *
        Real.besselJ ((d : ℝ) / 2 + ξ - 1) (fermiWavenumber m ħ μ V r * sNorm) := by
  set kF := fermiWavenumber m ħ μ V r
  have hkF : 0 < kF := fermiWavenumber_pos hm hħ hV
  have hkF_sq : kF ^ 2 = (2 * m / ħ ^ 2) * (μ - V r) := by
    simpa only [fermiWavenumberSq_apply] using sq_fermiWavenumber (ħ := ħ) hm.le hV.le
  have h2m : 2 * m * (μ - V r) = (ħ * kF) ^ 2 := by
    field_simp [hħ.ne'] at hkF_sq; linear_combination -hkF_sq
  have harg : Real.sqrt (2 * m * (μ - V r)) * sNorm / ħ = kF * sNorm := by
    rw [h2m, Real.sqrt_sq (by positivity : 0 ≤ ħ * kF)]; field_simp [hħ.ne']
  let u : ℝ := ħ ^ 2 * kF / (m * sNorm)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hrat : 2 * ħ ^ 2 * (μ - V r) / (m * sNorm ^ 2) = u ^ 2 := by
    rw [show 2 * ħ ^ 2 * (μ - V r) = ħ ^ 2 * (2 * m * (μ - V r)) / m by field_simp [hm.ne'], h2m]
    dsimp only [u]; field_simp [hm.ne', hs.ne']
  have hrpow : (u ^ 2) ^ (((d : ℝ) / 2 + ξ - 1) / 2) = u ^ ((d : ℝ) / 2) * u ^ (ξ - 1) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le,
      show ((2 : ℕ) : ℝ) * (((d : ℝ) / 2 + ξ - 1) / 2) = (d : ℝ) / 2 + (ξ - 1) by push_cast; ring,
      Real.rpow_add hu]
  have hprod : (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2) =
      kF ^ d / (2 * Real.pi * (kF * sNorm)) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hu.le,
      show m / (2 * Real.pi * ħ ^ 2) * u = kF ^ 2 / (2 * Real.pi * (kF * sNorm)) by
        dsimp only [u]; field_simp [hm.ne', hħ.ne', hs.ne', hkF.ne', Real.pi_ne_zero],
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast kF 2,
      ← Real.rpow_mul hkF.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring,
      Real.rpow_natCast]
  rw [harg, hrat, hrpow, ← mul_assoc, ← mul_assoc, hprod]

private lemma freeBloch_kernel_eq {d : ℕ} {m ħ : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r s : EuclideanSpace ℝ (Fin d)) (β : ℂ) (hm : 0 < m) (hħ : 0 < ħ) :
    Complex.exp (-β * (V r : ℂ)) * freeBlochFactor d m ħ β s =
      (((m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * β ^ (-((d : ℂ) / 2)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ)) := by
  rw [freeBlochFactor_apply, show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity)]
  trans (((m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      β ^ (-(((d : ℝ) / 2 : ℝ) : ℂ)) *
      (Complex.exp (-β * (V r : ℂ)) * Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β))
  · ring
  · rw [← Complex.exp_add]; congr 2; ring

private lemma hasCausalInvLaplace_gaussianBessel {d : ℕ} (ξ c : ℝ) {m ħ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {r s : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) :
    HasCausalInvLaplace (V r)
      (fun β : ℂ ↦ ((c * (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (β ^ (-((d : ℂ) / 2 + ξ)) *
          Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))))
      (fun μ : ℝ ↦ if V r < μ then
        ((c * ((fermiWavenumber m ħ μ V r ^ d /
            (2 * Real.pi * (fermiWavenumber m ħ μ V r * ‖s‖)) ^ ((d : ℝ) / 2)) *
          (ħ ^ 2 * fermiWavenumber m ħ μ V r / (m * ‖s‖)) ^ (ξ - 1) *
          Real.besselJ ((d : ℝ) / 2 + ξ - 1) (fermiWavenumber m ħ μ V r * ‖s‖)) : ℝ) : ℂ)
      else 0) := by
  refine ((hasCausalInvLaplace_bessel d ξ hm hħ hs (V r)).const_mul
    ((c * (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ)).of_congr (fun _ _ ↦ rfl) fun μ ↦ ?_
  split_ifs with hV
  · rw [← Complex.ofReal_mul]; congr 1
    rw [mul_assoc c, gaussian_bessel_bridge hm hħ (norm_pos_iff.mpr hs) hV ξ]
  · simp

private lemma div_rpow_neg_nat_sub_one (a b : ℝ) (n : ℕ) :
    (a / b) ^ (-(n : ℝ) - 1) = b ^ (n + 1) / a ^ (n + 1) := by
  let m : ℤ := -((n + 1 : ℕ) : ℤ)
  rw [show -(n : ℝ) - 1 = (m : ℝ) by simp [m]; ring, Real.rpow_intCast]
  dsimp only [m]; rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_pow]

/-- Causal inverse Laplace transform of $C_0(\mathbf{r}, \mathbf{r}'; \beta) / \beta$ yielding
$A_0(\mathbf{r}, \mathbf{r}')$ for $\mu > V(\mathbf{r})$ and $0$ for $\mu \le V(\mathbf{r})$. -/
theorem hasCausalInvLaplace_blochC0NonSymm {d : ℕ} (g : ℝ) {m ħ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {r r' : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') :
    HasCausalInvLaplace (V r) (fun β ↦ blochC0NonSymm g m ħ V r r' β / β)
      (fun μ ↦ if V r < μ then (kodmA0 d g m ħ μ V r r' : ℂ) else 0) := by
  let s := symmRel r r'
  have hs : s ≠ 0 := by dsimp only [s]; rw [symmRel_def]; exact sub_ne_zero.mpr hrr'
  refine (hasCausalInvLaplace_gaussianBessel 1 g V (r := r) hm hħ hs).of_congr
    (fun β hβ ↦ ?_) fun μ ↦ ?_
  · have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
    rw [blochC0NonSymm_apply, blochC0_eq_freeBlochFactor g V r s hm hħ hβ, mul_assoc,
      freeBloch_kernel_eq V r s β hm hħ,
      show (-((d : ℂ) / 2) : ℂ) = -((d : ℂ) / 2 + (1 : ℝ)) + ((1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hβ0, Complex.cpow_natCast, pow_one]
    push_cast; field_simp [hβ0]
  · split_ifs with hV
    · congr 1; rw [kodmA0_apply]; simp [s]; ring
    · rfl

/-- Causal inverse Laplace transform of $C_1(\mathbf{r}, \mathbf{r}'; \beta) / \beta$ yielding
$A_1(\mathbf{r}, \mathbf{r}')$ for $\mu > V(\mathbf{r})$ and $0$ for $\mu \le V(\mathbf{r})$. -/
theorem hasCausalInvLaplace_blochC1NonSymm {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hV_diff : DifferentiableAt ℝ V r) (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') :
    HasCausalInvLaplace (V r) (fun β ↦ blochC1NonSymm g m ħ V r r' β / β)
      (fun μ ↦ if V r < μ then (kodmA1 d g m ħ μ V r r' : ℂ) else 0) := by
  let s := symmRel r r'
  have hs : s ≠ 0 := by dsimp only [s]; rw [symmRel_def]; exact sub_ne_zero.mpr hrr'
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  refine (hasCausalInvLaplace_gaussianBessel 0 ((g / 2) * ⟪∇ V r, s⟫_ℝ) V (r := r) hm hħ hs
    ).of_congr (fun β hβ ↦ ?_) fun μ ↦ ?_
  · have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
    rw [blochC1NonSymm_apply, blochC1_eq_freeBlochFactor g V r s hm hħ hβ, mul_assoc,
      freeBloch_kernel_eq V r s β hm hħ]
    simp only [Complex.ofReal_zero, add_zero]; push_cast; field_simp [hβ0]
  · split_ifs with hV
    · congr 1; rw [kodmA1_apply, besselPrefactor_apply, gradient_fermiWavenumberSq hV_diff,
        real_inner_smul_left, real_inner_smul_right]
      set kF := fermiWavenumber m ħ μ V r
      have hkF : 0 < kF := fermiWavenumber_pos hm hħ hV
      rw [show kF ^ ((d : ℤ) - 3) = kF ^ d / kF ^ 3 by rw [zpow_sub₀ hkF.ne', zpow_natCast]; rfl,
        show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, add_zero]
      dsimp only [s]; field_simp [hm.ne', hħ.ne', hs_pos.ne', hkF.ne']; ring
    · rfl

/-- Causal inverse Laplace transform of $C_2(\mathbf{r}, \mathbf{r}'; \beta) / \beta$ yielding
$A_2(\mathbf{r}, \mathbf{r}')$ for $\mu > V(\mathbf{r})$ and $0$ for $\mu \le V(\mathbf{r})$. -/
theorem hasCausalInvLaplace_blochC2NonSymm {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hV_cd : ContDiffAt ℝ 2 V r) (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') :
    HasCausalInvLaplace (V r) (fun β ↦ blochC2NonSymm g m ħ V r r' β / β)
      (fun μ ↦ if V r < μ then (kodmA2 d g m ħ μ V r r' : ℂ) else 0) := by
  let s := symmRel r r'
  have hs : s ≠ 0 := by dsimp only [s]; rw [symmRel_def]; exact sub_ne_zero.mpr hrr'
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  let a₁ : ℝ := g * (-(ħ ^ 2 / (12 * m)) * Δ V r + (1 / 8) * ⟪∇ V r, s⟫_ℝ ^ 2)
  let a₂ : ℝ := g * (ħ ^ 2 / (24 * m)) * ‖∇ V r‖ ^ 2
  let a₀ : ℝ := -(g / 6) * directionalHessian V r s
  refine (((hasCausalInvLaplace_gaussianBessel (-1) a₁ V (r := r) hm hħ hs).add
      (hasCausalInvLaplace_gaussianBessel (-2) a₂ V (r := r) hm hħ hs)).add
      (hasCausalInvLaplace_gaussianBessel 0 a₀ V (r := r) hm hħ hs)).of_congr
    (fun β hβ ↦ ?_) fun μ ↦ ?_
  · have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
    rw [blochC2NonSymm_eq_freeBlochFactor g r' hV_cd hm hħ hβ, mul_assoc,
      freeBloch_kernel_eq V r s β hm hħ,
      show (-((d : ℂ) / 2 + (-1 : ℝ)) : ℂ) = -((d : ℂ) / 2) + ((1 : ℕ) : ℂ) by push_cast; ring,
      show (-((d : ℂ) / 2 + (-2 : ℝ)) : ℂ) = -((d : ℂ) / 2) + ((2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hβ0, Complex.cpow_add _ _ hβ0, Complex.cpow_natCast,
      Complex.cpow_natCast, pow_one]
    simp only [a₁, a₂, a₀, s, Complex.ofReal_zero, add_zero]; push_cast
    field_simp [hβ0, Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']; ring
  · split_ifs with hV
    · rw [← Complex.ofReal_add, ← Complex.ofReal_add]; congr 1; dsimp only [a₁, a₂, a₀]
      rw [kodmA2_eq_directionalHessian g m ħ μ hrr' hV_cd,
        besselPrefactor_apply, besselPrefactor_apply, besselPrefactor_apply, besselPrefactor_apply,
        laplacian_fermiWavenumberSq hV_cd,
        gradient_fermiWavenumberSq (hV_cd.differentiableAt two_ne_zero),
        directionalHessian_fermiWavenumberSq hV_cd, norm_smul, Real.norm_eq_abs,
        mul_pow |-(2 * m / ħ ^ 2)|, sq_abs, real_inner_smul_left, real_inner_smul_right]
      have hs_hess : directionalHessian V r s = ‖s‖ ^ 2 * directionalHessian V r (‖s‖⁻¹ • s) := by
        conv_lhs => rw [show s = ‖s‖ • (‖s‖⁻¹ • s) by simp [smul_smul, hs_pos.ne']]
        exact directionalHessian_smul_right V r (‖s‖⁻¹ • s) ‖s‖
      set kF := fermiWavenumber m ħ μ V r
      have hkF : 0 < kF := fermiWavenumber_pos hm hħ hV
      rw [hs_hess,
        show kF ^ ((d : ℤ) - 4) = kF ^ d / kF ^ 4 by rw [zpow_sub₀ hkF.ne', zpow_natCast]; rfl,
        show kF ^ ((d : ℤ) - 6) = kF ^ d / kF ^ 6 by rw [zpow_sub₀ hkF.ne', zpow_natCast]; rfl,
        show (-1 : ℝ) - 1 = -(1 : ℕ) - 1 by norm_num, div_rpow_neg_nat_sub_one,
        show (-2 : ℝ) - 1 = -(2 : ℕ) - 1 by norm_num, div_rpow_neg_nat_sub_one,
        show (0 : ℝ) - 1 = -(0 : ℕ) - 1 by norm_num, div_rpow_neg_nat_sub_one,
        show (d : ℝ) / 2 + -1 - 1 = (d : ℝ) / 2 - 2 by ring,
        show (d : ℝ) / 2 + -2 - 1 = (d : ℝ) / 2 - 3 by ring,
        show (d : ℝ) / 2 + 0 - 1 = (d : ℝ) / 2 - 1 by ring]
      dsimp only [s] at hs_pos ⊢
      have hD : (2 * Real.pi * (kF * ‖symmRel r r'‖)) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
      field_simp [hm.ne', hħ.ne', hs_pos.ne', hkF.ne', hD]; ring
    · simp

/-- Equivalence of the zeroth-order non-symmetric Wigner--Kirkwood and Kirzhnits density-matrix
terms ($A_0 = \mathcal{L}_\mu^{-1}\{C_0 / \beta\}$) for $V(\mathbf{r}) < \mu$,
$\mathbf{r} \ne \mathbf{r}'$. -/
theorem wkodmA0NonSymm_eq_kodmA0 {d : ℕ} (g : ℝ) {m ħ μ : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {r r' : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') (hV : V r < μ) :
    wkodmA0NonSymm g m ħ μ V r r' = (kodmA0 d g m ħ μ V r r' : ℂ) := by
  rw [wkodmA0NonSymm_apply,
    (hasCausalInvLaplace_blochC0NonSymm g V hm hħ hrr').causalInvLaplace_apply]; simp [hV]

/-- Equivalence of the first-order non-symmetric Wigner--Kirkwood and Kirzhnits density-matrix
terms ($A_1 = \mathcal{L}_\mu^{-1}\{C_1 / \beta\}$) for $V(\mathbf{r}) < \mu$,
$\mathbf{r} \ne \mathbf{r}'$, and differentiable $V$ at $\mathbf{r}$. -/
theorem wkodmA1NonSymm_eq_kodmA1 {d : ℕ} (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {r r' : EuclideanSpace ℝ (Fin d)} (hV_diff : DifferentiableAt ℝ V r) (hm : 0 < m) (hħ : 0 < ħ)
    (hrr' : r ≠ r') (hV : V r < μ) :
    wkodmA1NonSymm g m ħ μ V r r' = (kodmA1 d g m ħ μ V r r' : ℂ) := by
  rw [wkodmA1NonSymm_apply,
    (hasCausalInvLaplace_blochC1NonSymm g hV_diff hm hħ hrr').causalInvLaplace_apply]; simp [hV]

/-- Equivalence of the second-order non-symmetric Wigner--Kirkwood and Kirzhnits density-matrix
terms ($A_2 = \mathcal{L}_\mu^{-1}\{C_2 / \beta\}$) for $V(\mathbf{r}) < \mu$,
$\mathbf{r} \ne \mathbf{r}'$, and $V$ of class $C^2$ at $\mathbf{r}$. -/
theorem wkodmA2NonSymm_eq_kodmA2 {d : ℕ} (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {r r' : EuclideanSpace ℝ (Fin d)} (hV_cd : ContDiffAt ℝ 2 V r) (hm : 0 < m) (hħ : 0 < ħ)
    (hrr' : r ≠ r') (hV : V r < μ) :
    wkodmA2NonSymm g m ħ μ V r r' = (kodmA2 d g m ħ μ V r r' : ℂ) := by
  rw [wkodmA2NonSymm_apply,
    (hasCausalInvLaplace_blochC2NonSymm g hV_cd hm hħ hrr').causalInvLaplace_apply]; simp [hV]

/-- Exact equivalence of the non-symmetric Wigner--Kirkwood and Kirzhnits one-body density matrices
($\rho_{WK}(\mathbf{r}, \mathbf{r}') = \rho_K(\mathbf{r}, \mathbf{r}')$) up to $O(\hbar^2)$ when
$m > 0$, $\hbar > 0$, $\mathbf{r} \ne \mathbf{r}'$, $V(\mathbf{r}) < \mu$, and $V$ is $C^2$ at
$\mathbf{r}$. -/
theorem wkodmNonSymm_eq_kodmNonSymm {d : ℕ} (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hV_cd : ContDiffAt ℝ 2 V r) (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') (hV : V r < μ) :
    wkodmNonSymm g m ħ μ V r r' = (kodmNonSymm d g m ħ μ V r r' : ℂ) := by
  rw [wkodmNonSymm_apply, wkodmA0NonSymm_eq_kodmA0 g V hm hħ hrr' hV,
    wkodmA1NonSymm_eq_kodmA1 g (hV_cd.differentiableAt two_ne_zero) hm hħ hrr' hV,
    wkodmA2NonSymm_eq_kodmA2 g hV_cd hm hħ hrr' hV, kodmNonSymm_apply]; push_cast; rfl

/-- Vanishing of `wkodmNonSymm` in the classically forbidden region $\mu \le V(\mathbf{r})$. -/
theorem wkodmNonSymm_of_le {d : ℕ} (g m ħ : ℝ) {μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : EuclideanSpace ℝ (Fin d)} (r' : EuclideanSpace ℝ (Fin d)) (hμ : μ ≤ V r) :
    wkodmNonSymm g m ħ μ V r r' = 0 := by
  rw [wkodmNonSymm_apply, wkodmA0NonSymm_apply, wkodmA1NonSymm_apply, wkodmA2NonSymm_apply,
    causalInvLaplace_of_le _ hμ, causalInvLaplace_of_le _ hμ, causalInvLaplace_of_le _ hμ]; simp

/-! ### 5. Counterexamples to the Printed Non-Symmetric Bloch Prefactor and Laplacian Weight -/

/-- Printed first-order non-symmetric Bloch integral duplicating the factor
$-(\mathrm{i}\beta^2 / (2m))$ outside the momentum integral in addition to inside `wkWeight1`. -/
def blochC1NonSymmPrinted {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  -(Complex.I * (g : ℂ) * (ħ : ℂ) * β ^ 2 / (2 * (m : ℂ) * (2 * Real.pi * ħ) ^ d)) *
    ∫ p, Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
        (Complex.I / ħ) * (⟪p, symmRel r r'⟫_ℝ : ℂ)) * wkWeight1 m V r p β

theorem blochC1NonSymmPrinted_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC1NonSymmPrinted g m ħ V = fun r r' β ↦
      -(Complex.I * (g : ℂ) * (ħ : ℂ) * β ^ 2 / (2 * (m : ℂ) * (2 * Real.pi * ħ) ^ d)) *
        ∫ p, Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
            (Complex.I / ħ) * (⟪p, symmRel r r'⟫_ℝ : ℂ)) * wkWeight1 m V r p β := by rfl

@[simp, grind =]
theorem blochC1NonSymmPrinted_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC1NonSymmPrinted g m ħ V r r' β =
      -(Complex.I * (g : ℂ) * (ħ : ℂ) * β ^ 2 / (2 * (m : ℂ) * (2 * Real.pi * ħ) ^ d)) *
        ∫ p, Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
            (Complex.I / ħ) * (⟪p, symmRel r r'⟫_ℝ : ℂ)) * wkWeight1 m V r p β := by rfl

/-- Exact multiplicative discrepancy `blochC1NonSymmPrinted = -(i β^2 / (2m)) * blochC1NonSymm`. -/
theorem blochC1NonSymmPrinted_eq_mul {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC1NonSymmPrinted g m ħ V r r' β =
      -(Complex.I * β ^ 2 / (2 * (m : ℂ))) * blochC1NonSymm g m ħ V r r' β := by
  rw [blochC1NonSymmPrinted_apply, blochC1NonSymm_apply, blochC1_apply]; push_cast; ring

private lemma freeBlochFactor_ne_zero {d : ℕ} {m ħ : ℝ} {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ)
    (hβ : β ≠ 0) (s : EuclideanSpace ℝ (Fin d)) : freeBlochFactor d m ħ β s ≠ 0 := by
  rw [freeBlochFactor_apply]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))]
    exact Complex.exp_ne_zero _
  · rw [Complex.cpow_def_of_ne_zero hβ]; exact Complex.exp_ne_zero _

/-- Concrete refutation on $\mathbb{R}^1$ with smooth linear potential $V(x) = x_0$: at
$g = m = \hbar = 1$, $\beta = 1$, $r = e_0$, and $r' = 0$, `blochC1NonSymmPrinted` disagrees with
`blochC1NonSymm`. -/
theorem blochC1NonSymmPrinted_ne_blochC1NonSymm_linear :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let r : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ContDiff ℝ ∞ V ∧ blochC1NonSymmPrinted 1 1 1 V r 0 1 ≠ blochC1NonSymm 1 1 1 V r 0 1 := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let r : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨p.contDiff, fun heq ↦ ?_⟩
  change blochC1NonSymmPrinted 1 1 1 p r 0 1 = blochC1NonSymm 1 1 1 p r 0 1 at heq
  rw [blochC1NonSymmPrinted_eq_mul] at heq
  have hc1_ne : blochC1NonSymm 1 1 1 p r 0 1 ≠ 0 := by
    rw [blochC1NonSymm_eq_freeBlochFactor 1 p r 0 one_pos one_pos (by simp),
      show ⟪∇ p r, symmRel r 0⟫_ℝ = 1 by
        rw [symmRel_def, sub_zero, inner_gradient_left, p.fderiv]; change r 0 = 1; simp [r]]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
      (Complex.exp_ne_zero _)) (freeBlochFactor_ne_zero one_pos one_pos one_ne_zero _)
  conv_rhs at heq => rw [← one_mul (blochC1NonSymm 1 1 1 p r 0 1)]
  have hre := congrArg Complex.re (mul_right_cancel₀ hc1_ne heq); norm_num at hre

/-- Printed second-order Wigner--Kirkwood weight carrying the cubic factor
$-(\beta^3 / (4m)) \Delta V(\mathbf{x})$ in place of $-(\beta^2 / (4m)) \Delta V(\mathbf{x})$. -/
def wkWeight2Printed {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  -(β ^ 3 / (4 * m)) * (Δ V x : ℂ) + (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
    (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ) -
    (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2

theorem wkWeight2Printed_def {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    wkWeight2Printed m V = fun x p β ↦
      -(β ^ 3 / (4 * m)) * (Δ V x : ℂ) + (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
        (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ) -
        (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2 := by rfl

@[simp, grind =]
theorem wkWeight2Printed_apply {d : ℕ} (m : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    wkWeight2Printed m V x p β =
      -(β ^ 3 / (4 * m)) * (Δ V x : ℂ) + (β ^ 3 / (6 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
        (β ^ 3 / (6 * (m : ℂ) ^ 2)) * (directionalHessian V x p : ℂ) -
        (β ^ 4 / (8 * (m : ℂ) ^ 2)) * (⟪p, ∇ V x⟫_ℝ : ℂ) ^ 2 := by rfl

/-- Non-symmetric second-order Bloch integral formed with the printed weight `wkWeight2Printed`. -/
def blochC2NonSymmPrinted {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
    ∫ p, Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
        (Complex.I / ħ) * (⟪p, symmRel r r'⟫_ℝ : ℂ)) * wkWeight2Printed m V r p β

theorem blochC2NonSymmPrinted_def {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    blochC2NonSymmPrinted g m ħ V = fun r r' β ↦
      ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p, Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
            (Complex.I / ħ) * (⟪p, symmRel r r'⟫_ℝ : ℂ)) * wkWeight2Printed m V r p β := by rfl

@[simp, grind =]
theorem blochC2NonSymmPrinted_apply {d : ℕ} (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    blochC2NonSymmPrinted g m ħ V r r' β =
      ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
        ∫ p, Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
            (Complex.I / ħ) * (⟪p, symmRel r r'⟫_ℝ : ℂ)) * wkWeight2Printed m V r p β := by rfl

/-- Exact additive decomposition of `blochC2NonSymmPrinted` into `blochC2NonSymm` plus the spurious
$(\beta^2 - \beta^3) / (4m) \cdot \Delta V(\mathbf{r})$ Gaussian contribution. -/
theorem blochC2NonSymmPrinted_eq_add {d : ℕ} (g : ℝ) {m ħ : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) {β : ℂ} (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC2NonSymmPrinted g m ħ V r r' β = blochC2NonSymm g m ħ V r r' β +
      (g : ℂ) * (ħ : ℂ) ^ 2 * ((β ^ 2 - β ^ 3) / (4 * (m : ℂ))) * (Δ V r : ℂ) *
        Complex.exp (-β * (V r : ℂ)) * freeBlochFactor d m ħ β (symmRel r r') := by
  let s := symmRel r r'
  let δ : ℂ := ((β ^ 2 - β ^ 3) / (4 * (m : ℂ))) * (Δ V r : ℂ)
  have hint_w : Integrable fun p ↦ Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
      (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight2 m V r p β :=
    ((integrable_wkWeight2_mul_freeMomentumGaussian ħ V r s hm hβ).const_mul
      (Complex.exp (-β * (V r : ℂ)))).congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [exp_classicalHamiltonian_eq]; ring)
  have hint_δ : Integrable fun p ↦ (δ * Complex.exp (-β * (V r : ℂ))) *
      freeMomentumGaussian m ħ β s p := (integrable_freeMomentumGaussian hm hβ s).const_mul _
  have hpt : (fun p ↦ Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
        (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight2Printed m V r p β) =
      fun p ↦ (Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
          (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight2 m V r p β) +
        ((δ * Complex.exp (-β * (V r : ℂ))) * freeMomentumGaussian m ħ β s p) := by
    ext p; dsimp only [δ]; rw [exp_classicalHamiltonian_eq, wkWeight2Printed_apply, wkWeight2_apply]
    ring
  rw [blochC2NonSymmPrinted_apply, blochC2NonSymm_apply, blochC2_apply]
  change ((g * ħ ^ 2 / (2 * Real.pi * ħ) ^ d : ℝ) : ℂ) *
      (∫ p, Complex.exp (-β * (classicalHamiltonian m V r p : ℂ) +
          (Complex.I / ħ) * (⟪p, s⟫_ℝ : ℂ)) * wkWeight2Printed m V r p β) = _
  rw [hpt, integral_add hint_w hint_δ, integral_const_mul, mul_add,
    eq_two_pi_hbar_pow_mul hħ (integral_freeMomentumGaussian hm hħ hβ s)]
  congr 1; dsimp only [δ, s]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hħ.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma laplacian_oneDim_half_sq (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) x = 1 := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (p y) ^ 2
  have hV2 : ContDiffAt ℝ 2 V x :=
    (contDiff_const.mul (p.contDiff.pow 2) : ContDiff ℝ ∞ V).contDiffAt.of_le (by simp)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  change Δ V x = 1
  rw [← sum_directionalHessian_single_eq_laplacian hV2, Fin.sum_univ_one]
  change directionalHessian V x e = 1
  rw [← inner_gradient_inner_gradient_const_eq_directionalHessian hV2]
  have hgrad1 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪∇ V y, e⟫_ℝ) = p := by
    ext y; rw [inner_gradient_left, ((p.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv]
    have hpe : p e = 1 := by change e 0 = 1; simp [e]
    simp [hpe]
  rw [hgrad1, inner_gradient_left, p.fderiv]; change e 0 = 1; simp [e]

/-- Concrete $\beta$-domain refutation on $\mathbb{R}^1$ with smooth harmonic potential
$V(x) = \frac{1}{2} x_0^2$: for every positive real $\beta \ne 1$, `blochC2NonSymmPrinted`
disagrees with `blochC2NonSymm`. -/
theorem blochC2NonSymmPrinted_ne_blochC2NonSymm_quadratic
    (r r' : EuclideanSpace ℝ (Fin 1)) {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
    blochC2NonSymmPrinted 1 (1 / 2) 1 V r r' (b : ℂ) ≠
      blochC2NonSymm 1 (1 / 2) 1 V r r' (b : ℂ) := by
  intro V heq
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  rw [blochC2NonSymmPrinted_eq_add 1 V r r' hm one_pos (by simpa using hb),
    laplacian_oneDim_half_sq r] at heq
  have hpoly_ne : (((b ^ 2 - b ^ 3) / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; intro hdiv
    exact mul_ne_zero (pow_ne_zero 2 hb.ne') (sub_ne_zero.mpr hb1.symm) (by linarith)
  apply mul_ne_zero (mul_ne_zero hpoly_ne (Complex.exp_ne_zero (-(b : ℂ) * (V r : ℂ))))
    (freeBlochFactor_ne_zero hm one_pos (Complex.ofReal_ne_zero.mpr hb.ne') (symmRel r r'))
  convert add_eq_left.mp heq using 1; push_cast; norm_num

/-- Concrete inverse-Laplace refutation on $\mathbb{R}^1$ with smooth harmonic potential
$V(x) = \frac{1}{2} x_0^2$: at $g = 1$, $m = 1/2$, $\hbar = 1$, $\mu = 4$, $r = 0$, and
$r' = (\pi / 2) e_0$, `causalInvLaplace (V 0) (blochC2NonSymmPrinted / β) 4` disagrees with
`kodmA2`. -/
theorem causalInvLaplace_blochC2NonSymmPrinted_ne_kodmA2 :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
    let r' : EuclideanSpace ℝ (Fin 1) := (Real.pi / 2) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ V ∧
      causalInvLaplace (V 0) (fun β ↦ blochC2NonSymmPrinted 1 (1 / 2) 1 V 0 r' β / β) 4 ≠
        (kodmA2 1 1 (1 / 2) 1 4 V 0 r' : ℂ) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
  let r' : EuclideanSpace ℝ (Fin 1) := (Real.pi / 2) • EuclideanSpace.single 0 1
  have hV_cd : ContDiff ℝ ∞ V := contDiff_const.mul (p.contDiff.pow 2)
  refine ⟨hV_cd, fun heq ↦ ?_⟩
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  let s := symmRel (0 : EuclideanSpace ℝ (Fin 1)) r'
  have hs_norm : ‖s‖ = Real.pi / 2 := by
    have hs0 : s 0 = -(Real.pi / 2) := by simp [s, r']
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hs0, neg_sq,
      Real.sqrt_sq (by positivity)]
  have hs : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs_norm]; positivity)
  have hrr' : (0 : EuclideanSpace ℝ (Fin 1)) ≠ r' := fun h0 ↦ hs (by simp [s, ← h0])
  have htot := (HasCausalInvLaplace.congr_re_pos (F₁ := fun β ↦
      blochC2NonSymmPrinted 1 (1 / 2) 1 V 0 r' β / β) fun β hβ ↦ ?_).mpr
    ((hasCausalInvLaplace_blochC2NonSymm 1 (r := 0) (r' := r')
      (hV_cd.contDiffAt.of_le (by simp)) hm one_pos hrr').add
      ((hasCausalInvLaplace_gaussianBessel (-1) (1 / 2) V (r := 0) (s := s) hm one_pos hs).sub
        (hasCausalInvLaplace_gaussianBessel (-2) (1 / 2) V (r := 0) (s := s) hm one_pos hs)))
  · have hV0 : V 0 = 0 := by simp [V]
    have hV0_lt : V 0 < 4 := by rw [hV0]; norm_num
    rw [htot.causalInvLaplace_apply 4] at heq; simp only [hV0_lt, ↓reduceIte] at heq
    have herr_zero := add_eq_left.mp heq
    rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero] at herr_zero
    have hkF_eq : fermiWavenumber (1 / 2) 1 4 V 0 = 2 := by
      rw [fermiWavenumber_apply, fermiWavenumberSq_apply, hV0,
        show (2 * (1 / 2 : ℝ) / 1 ^ 2) * (4 - 0) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hkF_eq, hs_norm, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      show 1 ^ 2 * (2 : ℝ) / ((1 / 2 : ℝ) * (Real.pi / 2)) = 8 / Real.pi by
        field_simp [Real.pi_ne_zero]; ring,
      show (-1 : ℝ) - 1 = -(1 : ℕ) - 1 by norm_num, div_rpow_neg_nat_sub_one,
      show (-2 : ℝ) - 1 = -(2 : ℕ) - 1 by norm_num, div_rpow_neg_nat_sub_one] at herr_zero
    have hj_half : Real.besselJ (1 / 2) Real.pi = 0 := by
      rw [Real.besselJ_one_half Real.pi_pos, Real.sin_pi, mul_zero]
    have hj_nhalf : Real.besselJ (-(1 / 2 : ℝ)) Real.pi = -Real.sqrt 2 / Real.pi := by
      have h := Real.besselJ_neg_one_half Real.pi_pos
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.cos_pi,
        show 2 / (Real.pi * Real.pi) = 2 * (Real.pi⁻¹) ^ 2 by field_simp [Real.pi_ne_zero],
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h; rw [h]; ring
    have hj_m32 : Real.besselJ (((1 : ℕ) : ℝ) / 2 + -1 - 1) Real.pi =
        Real.sqrt 2 / Real.pi ^ 2 := by
      have h := besselJ_sub_two_eq (ν := 1 / 2) Real.pi_ne_zero
      rw [show (1 / 2 : ℝ) - 2 = ((1 : ℕ) : ℝ) / 2 + -1 - 1 by push_cast; ring,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, hj_nhalf, hj_half] at h
      rw [h]; field_simp [Real.pi_ne_zero]; ring
    have hj_m52 : Real.besselJ (((1 : ℕ) : ℝ) / 2 + -2 - 1) Real.pi =
        Real.sqrt 2 * (Real.pi ^ 2 - 3) / Real.pi ^ 3 := by
      have h := besselJ_sub_two_eq (ν := -(1 / 2 : ℝ)) Real.pi_ne_zero
      rw [show -(1 / 2 : ℝ) - 2 = ((1 : ℕ) : ℝ) / 2 + -2 - 1 by push_cast; ring,
        show -(1 / 2 : ℝ) - 1 = ((1 : ℕ) : ℝ) / 2 + -1 - 1 by push_cast; ring,
        hj_m32, hj_nhalf] at h
      rw [h]; field_simp [Real.pi_ne_zero]; ring
    rw [hj_m32, hj_m52] at herr_zero
    let D : ℝ := (2 * Real.pi * Real.pi) ^ (((1 : ℕ) : ℝ) / 2)
    have hD : 0 < D := by dsimp only [D]; positivity
    have hsimp : (1 / 2 : ℝ) * ((2 ^ 1 / D) * (Real.pi ^ (1 + 1) / 8 ^ (1 + 1)) *
            (Real.sqrt 2 / Real.pi ^ 2)) -
          (1 / 2 : ℝ) * ((2 ^ 1 / D) * (Real.pi ^ (2 + 1) / 8 ^ (2 + 1)) *
            (Real.sqrt 2 * (Real.pi ^ 2 - 3) / Real.pi ^ 3)) =
        Real.sqrt 2 * (11 - Real.pi ^ 2) / (512 * D) := by
      field_simp [Real.pi_ne_zero, hD.ne']; ring
    change (1 / 2 : ℝ) * ((2 ^ 1 / D) * (Real.pi ^ (1 + 1) / 8 ^ (1 + 1)) *
          (Real.sqrt 2 / Real.pi ^ 2)) -
        (1 / 2 : ℝ) * ((2 ^ 1 / D) * (Real.pi ^ (2 + 1) / 8 ^ (2 + 1)) *
          (Real.sqrt 2 * (Real.pi ^ 2 - 3) / Real.pi ^ 3)) = 0 at herr_zero
    rw [hsimp] at herr_zero
    have hsub_pos : 0 < 11 - Real.pi ^ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    linarith [show 0 < Real.sqrt 2 * (11 - Real.pi ^ 2) / (512 * D) by positivity]
  · have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
    rw [blochC2NonSymmPrinted_eq_add 1 V 0 r' hm one_pos hβ, laplacian_oneDim_half_sq 0,
      mul_assoc _ (Complex.exp _) _, freeBloch_kernel_eq V 0 s β hm one_pos,
      show (-(((1 : ℕ) : ℂ) / 2 + (-1 : ℝ)) : ℂ) =
        -(((1 : ℕ) : ℂ) / 2) + ((1 : ℕ) : ℂ) by push_cast; ring,
      show (-(((1 : ℕ) : ℂ) / 2 + (-2 : ℝ)) : ℂ) =
        -(((1 : ℕ) : ℂ) / 2) + ((2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hβ0, Complex.cpow_add _ _ hβ0, Complex.cpow_natCast,
      Complex.cpow_natCast, pow_one]
    dsimp only [s]; push_cast; field_simp [hβ0]; ring

/-- Printed Appendix A.1 inverse-Laplace expression for $A_2(\mathbf{r}, \mathbf{r}')$
(`section_AppendixA.tex:41-44`), omitting the exponent $2$ on
$\langle \nabla_{\mathbf{r}} V(\mathbf{r}), \mathbf{s} \rangle$ in the third term while taking
`directionalHessian` in the fourth term per line 51. -/
def kodmA2InvLaplacePrinted (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((-(g * m ^ ((d : ℝ) / 2 - 1) /
      (12 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) * Δ V r : ℝ) : ℂ) *
    causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 1)) *
      Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
        β * (V r : ℂ))) μ +
  (((g * m ^ ((d : ℝ) / 2 - 1) /
      (24 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) * ‖∇ V r‖ ^ 2 : ℝ) : ℂ) *
    causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 2)) *
      Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
        β * (V r : ℂ))) μ +
  (((g * m ^ ((d : ℝ) / 2) /
      (8 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
      ⟪∇ V r, symmRel r r'⟫_ℝ : ℝ) : ℂ) *
    causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 1)) *
      Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
        β * (V r : ℂ))) μ -
  (((g * m ^ ((d : ℝ) / 2) /
      (6 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
      directionalHessian V r (symmRel r r') : ℝ) : ℂ) *
    causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2)) *
      Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
        β * (V r : ℂ))) μ

theorem kodmA2InvLaplacePrinted_def (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kodmA2InvLaplacePrinted d g m ħ μ V = fun r r' ↦
      ((-(g * m ^ ((d : ℝ) / 2 - 1) /
          (12 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) * Δ V r : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 1)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ +
      (((g * m ^ ((d : ℝ) / 2 - 1) /
          (24 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) * ‖∇ V r‖ ^ 2 : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 2)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ +
      (((g * m ^ ((d : ℝ) / 2) /
          (8 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
          ⟪∇ V r, symmRel r r'⟫_ℝ : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 1)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ -
      (((g * m ^ ((d : ℝ) / 2) /
          (6 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
          directionalHessian V r (symmRel r r') : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ := by rfl

@[simp, grind =]
theorem kodmA2InvLaplacePrinted_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (r r' : EuclideanSpace ℝ (Fin d)) :
    kodmA2InvLaplacePrinted d g m ħ μ V r r' =
      ((-(g * m ^ ((d : ℝ) / 2 - 1) /
          (12 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) * Δ V r : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 1)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ +
      (((g * m ^ ((d : ℝ) / 2 - 1) /
          (24 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) * ‖∇ V r‖ ^ 2 : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 2)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ +
      (((g * m ^ ((d : ℝ) / 2) /
          (8 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
          ⟪∇ V r, symmRel r r'⟫_ℝ : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 1)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ -
      (((g * m ^ ((d : ℝ) / 2) /
          (6 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
          directionalHessian V r (symmRel r r') : ℝ) : ℂ) *
        causalInvLaplace (V r) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2)) *
          Complex.exp (-((m * ‖symmRel r r'‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β -
            β * (V r : ℂ))) μ := by rfl

private lemma mass_planck_eq_mul_free (d : ℕ) {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) :
    m ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ)) =
      (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) := by
  rw [Real.div_rpow hm.le (by positivity), Real.mul_rpow (by positivity) (sq_nonneg ħ),
    ← Real.rpow_natCast ħ 2, ← Real.rpow_mul hħ.le,
    show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring]

private lemma mass_planck_sub_one_eq_mul_free (d : ℕ) {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) :
    m ^ ((d : ℝ) / 2 - 1) / ((2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2)) =
      (ħ ^ 2 / m) * (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2) := by
  rw [← mass_planck_eq_mul_free d hm hħ, Real.rpow_sub hm, Real.rpow_one, Real.rpow_sub hħ,
    show ħ ^ (2 : ℝ) = ħ ^ 2 by norm_cast]
  field_simp [hm.ne', hħ.ne']

/-- Exact additive decomposition of `kodmA2InvLaplacePrinted` into `(kodmA2 ... : ℂ)` plus the
Bessel mismatch arising from replacing $\langle \nabla V(\mathbf{r}), \mathbf{s} \rangle^2$ by
$\langle \nabla V(\mathbf{r}), \mathbf{s} \rangle$ in `section_AppendixA.tex:43`. -/
theorem kodmA2InvLaplacePrinted_eq_kodmA2_add {d : ℕ} (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {r r' : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hrr' : r ≠ r') (hV : V r < μ) (hV_cd : ContDiffAt ℝ 2 V r) :
    kodmA2InvLaplacePrinted d g m ħ μ V r r' =
      (kodmA2 d g m ħ μ V r r' : ℂ) +
        ((besselPrefactor d 4 2 8 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r)
            ‖symmRel r r'‖ * (m / ħ ^ 2) ^ 2 *
            (⟪∇ V r, symmRel r r'⟫_ℝ - ⟪∇ V r, symmRel r r'⟫_ℝ ^ 2) : ℝ) : ℂ) := by
  let s := symmRel r r'
  have hs : s ≠ 0 := by dsimp only [s]; rw [symmRel_def]; exact sub_ne_zero.mpr hrr'
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  let P : ℝ := (m / (2 * Real.pi * ħ ^ 2)) ^ ((d : ℝ) / 2)
  let F₁ : ℂ → ℂ := fun β ↦ β ^ (-((d : ℂ) / 2 + (-1 : ℝ))) *
    Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))
  let F₂ : ℂ → ℂ := fun β ↦ β ^ (-((d : ℂ) / 2 + (-2 : ℝ))) *
    Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))
  let F₀ : ℂ → ℂ := fun β ↦ β ^ (-((d : ℂ) / 2 + (0 : ℝ))) *
    Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))
  let a₁ : ℝ := g * (-(ħ ^ 2 / (12 * m)) * Δ V r + (1 / 8) * ⟪∇ V r, s⟫_ℝ ^ 2)
  let a₂ : ℝ := g * (ħ ^ 2 / (24 * m)) * ‖∇ V r‖ ^ 2
  let a₀ : ℝ := -(g / 6) * directionalHessian V r s
  let δ : ℝ := (g / 8) * (⟪∇ V r, s⟫_ℝ - ⟪∇ V r, s⟫_ℝ ^ 2)
  have hF₁ : (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 1)) *
      Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))) = F₁ := by
    ext β; dsimp only [F₁]; congr 2; push_cast; ring
  have hF₂ : (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 - 2)) *
      Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))) = F₂ := by
    ext β; dsimp only [F₂]; congr 2; push_cast; ring
  have hF₀ : (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2)) *
      Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V r : ℂ))) = F₀ := by
    ext β; dsimp only [F₀]; congr 2; push_cast; ring
  have hsplit : kodmA2InvLaplacePrinted d g m ħ μ V r r' =
      (((a₁ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₁ μ +
        ((a₂ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₂ μ +
        ((a₀ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₀ μ) +
        ((δ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₁ μ := by
    rw [kodmA2InvLaplacePrinted_apply, show symmRel r r' = s from rfl, hF₁, hF₂, hF₀,
      show g * m ^ ((d : ℝ) / 2 - 1) / (12 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2)) =
        (g / 12) * (m ^ ((d : ℝ) / 2 - 1) /
          ((2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) by ring,
      show g * m ^ ((d : ℝ) / 2 - 1) / (24 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2)) =
        (g / 24) * (m ^ ((d : ℝ) / 2 - 1) /
          ((2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) by ring,
      show g * m ^ ((d : ℝ) / 2) / (8 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ)) =
        (g / 8) * (m ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) by ring,
      show g * m ^ ((d : ℝ) / 2) / (6 * (2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ)) =
        (g / 6) * (m ^ ((d : ℝ) / 2) / ((2 * Real.pi) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) by ring,
      mass_planck_sub_one_eq_mul_free d hm hħ, mass_planck_eq_mul_free d hm hħ]
    dsimp only [a₁, a₂, a₀, δ, P]; push_cast; ring
  have h1 := hasCausalInvLaplace_gaussianBessel (-1) a₁ V (r := r) hm hħ hs
  have h2 := hasCausalInvLaplace_gaussianBessel (-2) a₂ V (r := r) hm hħ hs
  have h0 := hasCausalInvLaplace_gaussianBessel 0 a₀ V (r := r) hm hħ hs
  have htrue : (((a₁ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₁ μ +
      ((a₂ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₂ μ +
      ((a₀ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₀ μ) =
      (kodmA2 d g m ħ μ V r r' : ℂ) := by
    rw [← causalInvLaplace_const_mul, ← causalInvLaplace_const_mul, ← causalInvLaplace_const_mul,
      ← causalInvLaplace_add ⟨_, h1⟩ ⟨_, h2⟩ μ,
      ← causalInvLaplace_add ⟨_, h1.add h2⟩ ⟨_, h0⟩ μ,
      causalInvLaplace_congr_re_pos (F₂ := fun β ↦ blochC2NonSymm g m ħ V r r' β / β)
        (fun β hβ ↦ ?_) ⟨_, hasCausalInvLaplace_blochC2NonSymm g hV_cd hm hħ hrr'⟩ μ,
      ← wkodmA2NonSymm_apply, wkodmA2NonSymm_eq_kodmA2 g hV_cd hm hħ hrr' hV]
    have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
    rw [blochC2NonSymm_eq_freeBlochFactor g r' hV_cd hm hħ hβ,
      show symmRel r r' = s from rfl, mul_assoc _ (Complex.exp _) _,
      freeBloch_kernel_eq V r s β hm hħ,
      show (-((d : ℂ) / 2 + (-1 : ℝ)) : ℂ) = -((d : ℂ) / 2) + ((1 : ℕ) : ℂ) by push_cast; ring,
      show (-((d : ℂ) / 2 + (-2 : ℝ)) : ℂ) = -((d : ℂ) / 2) + ((2 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hβ0, Complex.cpow_add _ _ hβ0, Complex.cpow_natCast,
      Complex.cpow_natCast, pow_one]
    dsimp only [a₁, a₂, a₀, P, s]; simp only [Complex.ofReal_zero, add_zero]; push_cast
    field_simp [hβ0, Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']; ring
  have herr : ((δ * P : ℝ) : ℂ) * causalInvLaplace (V r) F₁ μ =
      ((besselPrefactor d 4 2 8 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V r) ‖s‖ *
        (m / ħ ^ 2) ^ 2 * (⟪∇ V r, s⟫_ℝ - ⟪∇ V r, s⟫_ℝ ^ 2) : ℝ) : ℂ) := by
    rw [← causalInvLaplace_const_mul,
      (hasCausalInvLaplace_gaussianBessel (-1) δ V (r := r) hm hħ hs).causalInvLaplace_apply μ,
      ite_eq_left_iff.mpr fun h ↦ (h hV).elim]
    congr 1
    set kF := fermiWavenumber m ħ μ V r
    have hkF : 0 < kF := fermiWavenumber_pos hm hħ hV
    rw [besselPrefactor_apply,
      show kF ^ ((d : ℤ) - 4) = kF ^ d / kF ^ 4 by rw [zpow_sub₀ hkF.ne', zpow_natCast]; rfl,
      show (-1 : ℝ) - 1 = -(1 : ℕ) - 1 by norm_num, div_rpow_neg_nat_sub_one,
      show (d : ℝ) / 2 + -1 - 1 = (d : ℝ) / 2 - 2 by ring]
    dsimp only [δ]
    have hD : (2 * Real.pi * (kF * ‖s‖)) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    field_simp [hm.ne', hħ.ne', hs_pos.ne', hkF.ne', hD]; ring
  rw [hsplit, htrue, herr]

/-- Concrete inverse-Laplace refutation of the missing square in `section_AppendixA.tex:43` on
$\mathbb{R}^1$ with smooth linear potential $V(x) = x_0$: at $g = 1$, $m = 1$, $\hbar = 1$,
$\mu = 1/2$, $r = 0$, and $r' = (\pi / 2) e_0$, `kodmA2InvLaplacePrinted` disagrees with `kodmA2`.
-/
theorem kodmA2InvLaplacePrinted_ne_kodmA2_linear :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let r' : EuclideanSpace ℝ (Fin 1) := (Real.pi / 2) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ V ∧ (0 : EuclideanSpace ℝ (Fin 1)) ≠ r' ∧ V 0 < (1 / 2 : ℝ) ∧
      kodmA2InvLaplacePrinted 1 1 1 1 (1 / 2) V 0 r' ≠
        (kodmA2 1 1 1 1 (1 / 2) V 0 r' : ℂ) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let r' : EuclideanSpace ℝ (Fin 1) := (Real.pi / 2) • EuclideanSpace.single 0 1
  have hV_cd : ContDiff ℝ ∞ V := p.contDiff
  let s := symmRel (0 : EuclideanSpace ℝ (Fin 1)) r'
  have hs_norm : ‖s‖ = Real.pi / 2 := by
    have hs0 : s 0 = -(Real.pi / 2) := by simp [s, r']
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hs0, neg_sq,
      Real.sqrt_sq (by positivity)]
  have hs_ne : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs_norm]; positivity)
  have hrr' : (0 : EuclideanSpace ℝ (Fin 1)) ≠ r' := fun h0 ↦ hs_ne (by simp [s, ← h0])
  have hV0 : V 0 < (1 / 2 : ℝ) := by simp [V]
  refine ⟨hV_cd, hrr', hV0, fun heq ↦ ?_⟩
  have hV2 : ContDiffAt ℝ 2 V 0 := hV_cd.contDiffAt.of_le (by simp)
  rw [kodmA2InvLaplacePrinted_eq_kodmA2_add 1 one_pos one_pos hrr' hV0 hV2] at heq
  have herr_zero := add_eq_left.mp heq
  rw [Complex.ofReal_eq_zero] at herr_zero
  have hkF : fermiWavenumber 1 1 (1 / 2) V 0 = 1 := by
    rw [fermiWavenumber_apply, fermiWavenumberSq_apply]; simp [V]
  have hgrad : ⟪∇ V 0, s⟫_ℝ = -(Real.pi / 2) := by
    have hVp : V = p := rfl
    rw [hVp, inner_gradient_left, p.fderiv]
    change s 0 = -(Real.pi / 2)
    simp [s, r']
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hj_half : Real.besselJ (1 / 2) (Real.pi / 2) = 2 / Real.pi := by
    rw [Real.besselJ_one_half hpi2, Real.sin_pi_div_two, mul_one,
      show 2 / (Real.pi * (Real.pi / 2)) = (2 / Real.pi) ^ 2 by
        field_simp [Real.pi_ne_zero],
      Real.sqrt_sq (by positivity)]
  have hj_nhalf : Real.besselJ (-(1 / 2 : ℝ)) (Real.pi / 2) = 0 := by
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, Real.besselJ_neg_one_half hpi2,
      Real.cos_pi_div_two, mul_zero]
  have hj_m32 : Real.besselJ (((1 : ℕ) : ℝ) / 2 - 2) (Real.pi / 2) = -2 / Real.pi := by
    have h := besselJ_sub_two_eq (ν := 1 / 2) hpi2.ne'
    rw [show (1 / 2 : ℝ) - 2 = ((1 : ℕ) : ℝ) / 2 - 2 by norm_num,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, hj_nhalf, hj_half] at h
    rw [h]; ring
  rw [besselPrefactor_apply, hkF, show symmRel (0 : EuclideanSpace ℝ (Fin 1)) r' = s from rfl,
    hs_norm, hgrad] at herr_zero
  simp only [one_mul] at herr_zero
  rw [hj_m32,
    show (2 * Real.pi * (Real.pi / 2)) ^ (((1 : ℕ) : ℝ) / 2) = Real.pi by
      rw [show (2 * Real.pi * (Real.pi / 2)) = Real.pi ^ 2 by ring,
        show (((1 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq Real.pi_pos.le]] at herr_zero
  have hpos : 0 < Real.pi / 32 + Real.pi ^ 2 / 64 := by positivity
  have hsimp : ((1 : ℝ) ^ ((1 : ℤ) - 4) * (Real.pi / 2) ^ 2 / (8 * Real.pi) *
      (-2 / Real.pi)) * (1 / 1 ^ 2) ^ 2 * (-(Real.pi / 2) - (-(Real.pi / 2)) ^ 2) =
      Real.pi / 32 + Real.pi ^ 2 / 64 := by
    field_simp [Real.pi_ne_zero]; ring
  linarith [hsimp ▸ herr_zero]

/-- Concrete smooth linear-potential refutation against `wkodmA2NonSymm`, via
`wkodmA2NonSymm_eq_kodmA2`. -/
theorem kodmA2InvLaplacePrinted_ne_wkodmA2NonSymm_linear :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let r' : EuclideanSpace ℝ (Fin 1) := (Real.pi / 2) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ V ∧ (0 : EuclideanSpace ℝ (Fin 1)) ≠ r' ∧ V 0 < (1 / 2 : ℝ) ∧
      kodmA2InvLaplacePrinted 1 1 1 1 (1 / 2) V 0 r' ≠
        wkodmA2NonSymm 1 1 1 (1 / 2) V 0 r' := by
  obtain ⟨hV_cd, hrr', hV0, hne⟩ := kodmA2InvLaplacePrinted_ne_kodmA2_linear
  refine ⟨hV_cd, hrr', hV0, ?_⟩
  rwa [wkodmA2NonSymm_eq_kodmA2 1 (hV_cd.contDiffAt.of_le (by simp)) one_pos one_pos hrr' hV0]

end Papers.arxiv_2402_02206

end
