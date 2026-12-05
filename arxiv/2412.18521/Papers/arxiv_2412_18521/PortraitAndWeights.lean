module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Murenzi, Aidan Zlotak, Jean Pierre
   Gazeau, "Weyl-Heisenberg covariant quantization for the discrete torus", arXiv:2412.18521
   (v1), https://arxiv.org/abs/2412.18521v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18521.QuantizationMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Semi-Classical Portrait, Coherent-State and Parity Weights, and Signal Examples

Formalization of Section 5 (`\label{portrait}`, lines 1070–1111), Section 6 (`\label{weight}`,
lines 1113–1270), Conclusion specializations (lines 1280–1304), and Appendix Restrepo–Chacon
signal example (lines 1313–1322) of *Weyl-Heisenberg covariant quantization for the discrete torus*
(`arXiv:2412.18521v1`) inside `namespace Papers.arxiv_2412_18521`, under standard Lean axioms.

## Main declarations

* `semiclassicalPortrait`, `portraitKernel`, `semiclassicalPortrait_quantMap`,
  `portraitKernel_eq_sum_of_isSymmetric`, `inv_mul_portraitKernel_eq_sum_of_isSymmetric`,
  `inv_mul_portraitKernel_nonneg`, `sum_inv_mul_portraitKernel`, `schur_constant_trace_eq`:
  semi-classical portrait $\check{A}(m, n)$, Proposition `lowsymbv`, Fourier-squared kernel,
  probability distribution properties, $\check{1} = 1$, and discrete Schur constant identity.
* `csMomentWeight`, `csMomentTrig`, `csWeight_eq_trace_rankOne`, `fourier_expansion_eq_sum`,
  `csMomentWeight_eq_sum`, `deriv_csMomentTrig_zero`, `deriv_deriv_csMomentTrig_zero`,
  `csWeight_pos_zero`, `quantMap_csWeight_momentum_pow`, `quantMap_csWeight_position_apply`:
  coherent-state weight moments $\Omega_\phi(n)$, trigonometric derivatives, and momentum/position
  quantizations.
* `wignerLikeDist`, `wignerLikeDist_eq_weylOp`, `wignerLikeDist_eq_wignerDistOdd`,
  `trace_weylOdd_adjoint_mul_parityOp`, `diagMulOp`, `quantMap_parityWeight_momentum_eq`,
  `quantMap_parityWeight_position_eq`: parity-weight trace identity, Proposition `WeylParity`, and
  exact operator realizations $A^1_g = \mathcal{F}^{-1} g \mathcal{F}$ and $A^1_h = h$.
* `restrepoSeq1`, `restrepoSeq2`, `restrepoSeq3`, `restrepoSignal1`, `restrepoSignal2`,
  `restrepoSignal3`, `norm_gaborTransform_shift_of_periodic`: Appendix period-6, period-15, and
  period-10 signal sum on $\mathbb{Z}_{60}$ and Gabor modulus periodicity.
* `joint_nonvacuity_portrait_and_density`: concrete non-degenerate `d = 3` intended-domain witness.

## Source correspondence & errata notes

* In Eq. (1106)–(1110), `portraitKernel` itself sums to $d \mathfrak{w}(0, 0)^2$, while
  $d^{-1} \mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m, n) \mathsf{M}^{\mathfrak{w}})$ equals
  $d^{-2} \sum |\mathfrak{w}|^2 e^{2\pi i (mn' - m'n)/d}$ and sums to $1$.
* In Section 6.1, Eq. (1130) indexes by dummy variable $n$ inside $\sum_n$; Eqs. (1149)–(1150)
  are stated over $\mathbb{Z}_d$ with prefactor $d^{-1/2}$ and character exponent $2\pi i m l / d$.
* In Section 6.2, Eqs. (1249)–(1251) and (1285) give $A^1_g = \mathcal{F}^{-1} g \mathcal{F}$
  matching the kernel $\frac{1}{\sqrt{d}} \hat{g}(l' - l)$ in Eq. (1243).
-/

@[expose] public section

namespace Papers.arxiv_2412_18521

open scoped BigOperators InnerProductSpace ComplexConjugate

private lemma star_mul_self_cast_p5 (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

private lemma inv_sqrt_mul_self_p5 (d : ℕ) [NeZero d] :
    (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)⁻¹ = 1 := by
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  exact mul_inv_cancel₀ hs

private lemma weylOp_adjoint_mul_weylOp_transport {d : ℕ} [NeZero d]
    (M : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m' n' m n : ZMod d) :
    (weylOp d m' n').adjoint ∘ₗ transportOp d M m n ∘ₗ weylOp d m' n' =
      transportOp d M (m - m') (n - n') := by
  have hadj : (weylOp d m' n').adjoint =
      (if m' ≠ 0 ∧ n' ≠ 0 then (-1 : ℂ) ^ (d + m'.val + n'.val) else 1) •
        weylOp d (-m') (-n') :=
    weylOp_adjoint_eq m' n'
  have heq : (weylOp d m' n').adjoint ∘ₗ transportOp d M m n ∘ₗ weylOp d m' n' =
      weylOp d (-m') (-n') ∘ₗ transportOp d M m n ∘ₗ (weylOp d (-m') (-n')).adjoint := by
    by_cases h : m' ≠ 0 ∧ n' ≠ 0
    · have hadj' : (weylOp d m' n').adjoint =
          (-1 : ℂ) ^ (d + m'.val + n'.val) • weylOp d (-m') (-n') := by
        simpa [h] using hadj
      have hrev : weylOp d m' n' =
          (-1 : ℂ) ^ (d + m'.val + n'.val) • (weylOp d (-m') (-n')).adjoint := by
        have hadj2 := congrArg LinearMap.adjoint hadj'
        simp only [LinearMap.adjoint_adjoint, map_smulₛₗ, starRingEnd_apply, star_pow, star_neg,
          star_one] at hadj2
        exact hadj2
      have hsq : (-1 : ℂ) ^ (d + m'.val + n'.val) * (-1 : ℂ) ^ (d + m'.val + n'.val) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hadj']; conv_lhs => arg 2; arg 2; rw [hrev]
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hsq, one_smul]
    · have h0 : (weylOp d m' n').adjoint = weylOp d (-m') (-n') := by simp [hadj, h]
      have h0' : weylOp d m' n' = (weylOp d (-m') (-n')).adjoint := by
        rw [← h0, LinearMap.adjoint_adjoint]
      rw [h0]; conv_lhs => arg 2; arg 2; rw [h0']
  rw [heq, weylOp_conj_transportOp, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-! ### Section 5: Semi-Classical Portrait and Transition Probability Distribution -/

section SemiclassicalPortrait

/-- Semi-classical quantum phase-space portrait $\check{A}(m, n) =
\mathrm{Tr}(A \, \mathsf{M}^{\mathfrak{w}}(m, n))$ (Eq. 1075). -/
noncomputable def semiclassicalPortrait (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ)
    (A : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) : ℂ :=
  LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (A * transportQuantOp d w m n)

/-- Definitional formula for `semiclassicalPortrait`. -/
theorem semiclassicalPortrait_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ)
    (A : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    semiclassicalPortrait d w A m n =
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (A * transportQuantOp d w m n) :=
  rfl

/-- Unnormalized portrait transition overlap $\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m, n) \,
\mathsf{M}^{\mathfrak{w}})$ (Eq. 1098). -/
noncomputable def portraitKernel (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ)
    (m n : ZMod d) : ℂ :=
  LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (transportQuantOp d w m n * quantOp d w)

/-- Definitional formula for `portraitKernel`. -/
theorem portraitKernel_def (d : ℕ) [NeZero d] (w : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    portraitKernel d w m n =
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (transportQuantOp d w m n * quantOp d w) :=
  rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `semiclassicalPortrait`. -/
@[simp, grind =]
theorem semiclassicalPortrait_apply (w : ZMod d × ZMod d → ℂ)
    (A : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    semiclassicalPortrait d w A m n =
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (A * transportQuantOp d w m n) :=
  rfl

/-- Pointwise evaluation of `portraitKernel`. -/
@[simp, grind =]
theorem portraitKernel_apply (w : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    portraitKernel d w m n =
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (transportQuantOp d w m n * quantOp d w) :=
  rfl

/-- Semi-classical portrait of the identity operator equals `w (0, 0)`. -/
theorem semiclassicalPortrait_one (w : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    semiclassicalPortrait d w 1 m n = w (0, 0) := by
  rw [semiclassicalPortrait_apply, one_mul, trace_transportQuantOp]

/-- Additivity of `semiclassicalPortrait` in the operator argument. -/
theorem semiclassicalPortrait_add (w : ZMod d × ZMod d → ℂ)
    (A B : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    semiclassicalPortrait d w (A + B) m n =
      semiclassicalPortrait d w A m n + semiclassicalPortrait d w B m n := by
  simp only [semiclassicalPortrait_apply, add_mul, map_add]

/-- Homogeneity of `semiclassicalPortrait` in the operator argument. -/
theorem semiclassicalPortrait_smul (w : ZMod d × ZMod d → ℂ) (c : ℂ)
    (A : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    semiclassicalPortrait d w (c • A) m n = c * semiclassicalPortrait d w A m n := by
  simp only [semiclassicalPortrait_apply, smul_mul_assoc, map_smul, smul_eq_mul]

/-- Trace of the product of two transported operators reduces to a difference overlap:
$\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}_2}(m', n') \mathsf{M}^{\mathfrak{w}_1}(m, n)) =
\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}_1}(m - m', n - n') \mathsf{M}^{\mathfrak{w}_2})$. -/
theorem trace_transportQuantOp_mul_transportQuantOp (w₁ w₂ : ZMod d × ZMod d → ℂ)
    (m n m' n' : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d))
        (transportQuantOp d w₂ m' n' * transportQuantOp d w₁ m n) =
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d))
        (transportQuantOp d w₁ (m - m') (n - n') * quantOp d w₂) := by
  rw [transportQuantOp_def (w := w₂), ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    LinearMap.trace_mul_cycle, LinearMap.trace_mul_cycle,
    mul_assoc (quantOp d w₂), mul_assoc (quantOp d w₂),
    mul_assoc (weylOp d m' n').adjoint]
  have htr := weylOp_adjoint_mul_weylOp_transport (quantOp d w₁) m' n' m n
  simp only [← Module.End.mul_eq_comp, ← transportQuantOp_eq_transportOp] at htr
  rw [htr, LinearMap.trace_mul_comm]

/-- Two-weight semi-classical portrait convolution formula (L1077):
$\check{A}^{\mathfrak{w}_2, \mathfrak{w}_1}_f(m, n) = d^{-1} \sum_{(p_1, p_2)}
f(m - p_1, n - p_2) \mathrm{Tr}(\mathsf{M}^{\mathfrak{w}_1}(p_1, p_2)
\mathsf{M}^{\mathfrak{w}_2})$. -/
theorem semiclassicalPortrait_quantMap_two_weight (w₁ w₂ f : ZMod d × ZMod d → ℂ)
    (m n : ZMod d) :
    semiclassicalPortrait d w₁ (quantMap d w₂ f) m n =
      (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f (m - p.1, n - p.2) *
        LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d))
          (transportQuantOp d w₁ p.1 p.2 * quantOp d w₂) := by
  rw [semiclassicalPortrait_apply, quantMap_def, smul_mul_assoc, Finset.sum_mul, map_smul,
    map_sum, smul_eq_mul]
  congr 1
  simp_rw [smul_mul_assoc, map_smul, smul_eq_mul, trace_transportQuantOp_mul_transportQuantOp]
  exact Fintype.sum_equiv (Equiv.subLeft (m, n)) _ _ fun p ↦ by
    simp only [Equiv.subLeft_apply, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]

/-- Semi-classical portrait of $A^{\mathfrak{w}}_f$ (Proposition `lowsymbv`, Eq. 1092):
$\check{f}(m, n) = \frac{1}{d} \sum_{(m', n') \in \mathbb{Z}_d \times \mathbb{Z}_d}
f(m - m', n - n') \mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m', n') \mathsf{M}^{\mathfrak{w}})$. -/
theorem semiclassicalPortrait_quantMap (w f : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    semiclassicalPortrait d w (quantMap d w f) m n =
      (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d, f (m - p.1, n - p.2) * portraitKernel d w p.1 p.2 :=
  semiclassicalPortrait_quantMap_two_weight w w f m n

/-- Phase-space Fourier formula for `portraitKernel` when `quantOp d w` is symmetric:
$\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m, n)\mathsf{M}^{\mathfrak{w}}) =
\frac{1}{d} \sum_{(m', n')} |\mathfrak{w}(m', n')|^2
e^{2\pi i (m n' - m' n)/d}$. -/
theorem portraitKernel_eq_sum_of_isSymmetric {w : ZMod d × ZMod d → ℂ}
    (hw : (quantOp d w).IsSymmetric) (m n : ZMod d) :
    portraitKernel d w m n = (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d,
      ((‖w p‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (m * p.2 - p.1 * n) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hadj : quantOp d w = (quantOp d w).adjoint := hw.adjoint_eq.symm
  rw [portraitKernel_apply]
  conv_lhs => rhs; rhs; rw [hadj]
  rw [transportQuantOp_eq_sum, quantOp_def, map_smulₛₗ, starRingEnd_apply, map_sum,
    show star (d : ℂ)⁻¹ = (d : ℂ)⁻¹ by simp, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_mul, map_smul, map_sum, smul_eq_mul]
  simp_rw [map_smulₛₗ, starRingEnd_apply]
  have hterm (p' : ZMod d × ZMod d) :
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d))
          (((w p' * ZMod.stdAddChar (-(p'.1 * n - m * p'.2))) • weylOp d p'.1 p'.2) *
            ∑ p'' : ZMod d × ZMod d,
              star (w p'') • (weylOp d p''.1 p''.2).adjoint) =
        ((‖w p'‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (m * p'.2 - p'.1 * n) * (d : ℂ) := by
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single p']
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
        LinearMap.trace_mul_comm, trace_weylOp_adjoint_mul]
      simp only [and_self, ↓reduceIte]
      have harg : -(p'.1 * n - m * p'.2) = m * p'.2 - p'.1 * n := by ring
      rw [harg, ← star_mul_self_cast_p5 (w p')]
      ring
    · intro p'' _ hp''
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
        LinearMap.trace_mul_comm, trace_weylOp_adjoint_mul]
      have hne : ¬ (p''.1 = p'.1 ∧ p''.2 = p'.2) := fun ⟨h1, h2⟩ ↦ hp'' (Prod.ext h1 h2)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · intro hp'; exact absurd (Finset.mem_univ p') hp'
  rw [Finset.sum_congr rfl fun p' _ ↦ hterm p', ← Finset.sum_mul, mul_comm _ (d : ℂ),
    ← mul_assoc ((d : ℂ)⁻¹ * (d : ℂ)⁻¹), mul_assoc (d : ℂ)⁻¹ (d : ℂ)⁻¹ (d : ℂ),
    inv_mul_cancel₀ hd, mul_one]

/-- Normalized probability kernel formula (repaired Eq. 1107): when `quantOp d w` is symmetric,
$d^{-1}\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m, n)\mathsf{M}^{\mathfrak{w}}) =
d^{-2} \sum_{(m', n')} |\mathfrak{w}(m', n')|^2 e^{2\pi i (m n' - m' n)/d}$. -/
theorem inv_mul_portraitKernel_eq_sum_of_isSymmetric {w : ZMod d × ZMod d → ℂ}
    (hw : (quantOp d w).IsSymmetric) (m n : ZMod d) :
    (d : ℂ)⁻¹ * portraitKernel d w m n = ((d : ℂ) ^ 2)⁻¹ * ∑ p : ZMod d × ZMod d,
      ((‖w p‖ ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (m * p.2 - p.1 * n) := by
  rw [portraitKernel_eq_sum_of_isSymmetric hw, ← mul_assoc, ← mul_inv, ← sq]

/-- Nonnegativity and reality of the normalized portrait distribution when `quantOp d w` is
positive (L1098–1100). -/
theorem inv_mul_portraitKernel_nonneg {w : ZMod d × ZMod d → ℂ} (hw : (quantOp d w).IsPositive)
    (m n : ZMod d) :
    0 ≤ ((d : ℂ)⁻¹ * portraitKernel d w m n).re ∧
      ((d : ℂ)⁻¹ * portraitKernel d w m n).im = 0 := by
  have hre := QuantumInformation.re_trace_mul_nonneg_of_isPositive
    (isPositive_transportQuantOp hw m n) hw
  have him := QuantumInformation.im_trace_mul_eq_zero_of_isPositive
    (isPositive_transportQuantOp hw m n) hw
  rw [portraitKernel_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, him, mul_zero]
  exact ⟨mul_nonneg (by positivity) hre, rfl⟩

/-- Phase-space sum of the normalized portrait kernel equals `w (0, 0) ^ 2` (so `= 1` when
`w (0, 0) = 1`, L1100, L1110). -/
theorem sum_inv_mul_portraitKernel (w : ZMod d × ZMod d → ℂ) :
    ∑ p : ZMod d × ZMod d, (d : ℂ)⁻¹ * portraitKernel d w p.1 p.2 = w (0, 0) ^ 2 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp_rw [portraitKernel_apply]
  rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, sum_transportQuantOp_eq_smul,
    smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← mul_assoc (d : ℂ)⁻¹, ← mul_assoc (d : ℂ)⁻¹,
    inv_mul_cancel₀ hd, one_mul, trace_quantOp, sq]

/-- Semi-classical portrait of $A^{\mathfrak{w}}_1$ equals `w (0, 0) ^ 2` (so $\check{1} = 1$
when `w (0, 0) = 1`, L1110). -/
theorem semiclassicalPortrait_quantMap_one (w : ZMod d × ZMod d → ℂ) (m n : ZMod d) :
    semiclassicalPortrait d w (quantMap d w (fun _ ↦ 1)) m n = w (0, 0) ^ 2 := by
  rw [quantMap_one, semiclassicalPortrait_smul, semiclassicalPortrait_one, sq]

/-- Discrete Schur normalization constant formula (Sec. 2, Eq. 394):
$d^{-1} \sum_{(m, n)} \mathrm{Tr}(\rho_0 \, M(m, n)) = \mathrm{Tr}(\rho_0) \mathrm{Tr}(M)$. -/
theorem schur_constant_trace_eq
    (ρ₀ M : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) :
    (d : ℂ)⁻¹ * ∑ p : ZMod d × ZMod d,
        LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (ρ₀ * transportOp d M p.1 p.2) =
      LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ρ₀ *
        LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) M := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [← map_sum, ← Finset.mul_sum, ← smul_eq_mul, ← map_smul, sum_transportOp_eq_smul_trace,
    mul_smul_comm, mul_one, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp [hd]

end

end SemiclassicalPortrait

/-! ### Section 6.1: Coherent-State Weight, Moments, and Quantizations -/

section CoherentStateMoments

/-- Moment weight $\Omega_\phi(n) = \mathfrak{w}_\phi(0, n) = \langle U(0, n)\phi \mid \phi
\rangle$ for a fiducial vector $\phi$ (Eq. 1128). -/
noncomputable def csMomentWeight (d : ℕ) [NeZero d] (φ : EuclideanSpace ℂ (ZMod d))
    (n : ZMod d) : ℂ :=
  csWeight d φ (0, n)

/-- Definitional formula for `csMomentWeight`. -/
theorem csMomentWeight_def (d : ℕ) [NeZero d] (φ : EuclideanSpace ℂ (ZMod d)) (n : ZMod d) :
    csMomentWeight d φ n = csWeight d φ (0, n) :=
  rfl

/-- Smooth trigonometric extension $\Omega_{\phi, \mathrm{trig}}(t) =
\sum_{m \in \mathbb{Z}_d} e^{i m t} |\hat{\phi}(m)|^2$ on $\mathbb{R}$ matching Eq. (1130)–(1132).
-/
noncomputable def csMomentTrig (d : ℕ) [NeZero d] (φ : EuclideanSpace ℂ (ZMod d)) (t : ℝ) : ℂ :=
  ∑ m : ZMod d, Complex.exp (Complex.I * (m.val : ℂ) * (t : ℂ)) *
    ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `csMomentTrig`. -/
theorem csMomentTrig_def (d : ℕ) [NeZero d] (φ : EuclideanSpace ℂ (ZMod d)) (t : ℝ) :
    csMomentTrig d φ t = ∑ m : ZMod d, Complex.exp (Complex.I * (m.val : ℂ) * (t : ℂ)) *
      ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) :=
  rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `csMomentWeight`. -/
@[simp, grind =]
theorem csMomentWeight_apply (φ : EuclideanSpace ℂ (ZMod d)) (n : ZMod d) :
    csMomentWeight d φ n = ⟪weylOp d 0 n φ, φ⟫_ℂ :=
  rfl

/-- Pointwise evaluation of `csMomentTrig`. -/
@[simp, grind =]
theorem csMomentTrig_apply (φ : EuclideanSpace ℂ (ZMod d)) (t : ℝ) :
    csMomentTrig d φ t = ∑ m : ZMod d, Complex.exp (Complex.I * (m.val : ℂ) * (t : ℂ)) *
      ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Trace formula for `csWeight` (Eq. 1121):
$\mathfrak{w}_\phi(m, n) = \mathrm{Tr}[U(m, n)^\dagger |\phi\rangle\langle\phi|]$. -/
theorem csWeight_eq_trace_rankOne (φ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    csWeight d φ (m, n) = LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d))
      ((weylOp d m n).adjoint * (InnerProductSpace.rankOne ℂ φ φ :
        EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d))) := by
  rw [← quantOp_csWeight, trace_weylOp_adjoint_mul_quantOp]

/-- Fourier expansion of $\phi \in L^2(\mathbb{Z}_d)$ in the basis `fourierVec` (Eq. 1126). -/
theorem fourier_expansion_eq_sum (φ : EuclideanSpace ℂ (ZMod d)) :
    φ = ∑ k : ZMod d, ZMod.unitaryDFT d φ k • fourierVec d k := by
  conv_lhs => rw [← (fourierBasis d).sum_repr' φ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierBasis_apply, unitaryDFT_apply_eq_inner_fourierVec]

/-- Probability normalization $\sum_{m \in \mathbb{Z}_d} |\hat{\phi}(m)|^2 = 1$ when
`‖φ‖ = 1` (L1134). -/
theorem sum_norm_unitaryDFT_sq {φ : EuclideanSpace ℂ (ZMod d)} (hφ : ‖φ‖ = 1) :
    ∑ m : ZMod d, ‖ZMod.unitaryDFT d φ m‖ ^ 2 = 1 := by
  have hnorm : ‖ZMod.unitaryDFT d φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  rw [PiLp.norm_sq_eq_of_L2, hφ, one_pow] at hnorm
  exact hnorm

/-- Fourier spectral expansion of $\Omega_\phi(n)$ (repaired Eq. 1130):
$\Omega_\phi(n) = \sum_{m \in \mathbb{Z}_d} e^{2\pi i m n / d} |\hat{\phi}(m)|^2$. -/
theorem csMomentWeight_eq_sum (φ : EuclideanSpace ℂ (ZMod d)) (n : ZMod d) :
    csMomentWeight d φ n = ∑ m : ZMod d,
      ZMod.stdAddChar (m * n) * ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) := by
  rw [csMomentWeight_apply]
  have hU : weylOp d 0 n φ =
      ∑ m : ZMod d, (ZMod.stdAddChar (-(m * n)) * ZMod.unitaryDFT d φ m) • fourierVec d m := by
    conv_lhs => rw [fourier_expansion_eq_sum φ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, weylOp_fourierVec, halfPhase_zero_left, zero_mul, AddChar.map_zero_eq_one,
      mul_one, one_smul, add_zero]
    have htr : transOp d n (fourierVec d m) = ZMod.stdAddChar (-(m * n)) • fourierVec d m := by
      ext l
      simp only [transOp_apply, fourierVec_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show m * (l - n) = -(m * n) + m * l by ring, AddChar.map_add_eq_mul]; ring
    rw [htr, smul_smul, mul_comm (ZMod.unitaryDFT d φ m)]
  rw [hU, sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_mul', star_stdAddChar, neg_neg,
    ← unitaryDFT_apply_eq_inner_fourierVec]
  rw [show ZMod.stdAddChar (m * n) * star (ZMod.unitaryDFT d φ m) * ZMod.unitaryDFT d φ m =
      ZMod.stdAddChar (m * n) * (star (ZMod.unitaryDFT d φ m) * ZMod.unitaryDFT d φ m) by ring,
    star_mul_self_cast_p5]

/-- Evaluating `csMomentTrig d φ` at $2\pi n / d$ recovers `csMomentWeight d φ n`. -/
theorem csMomentTrig_two_pi_div (φ : EuclideanSpace ℂ (ZMod d)) (n : ZMod d) :
    csMomentTrig d φ (2 * Real.pi * (n.val : ℝ) / d) = csMomentWeight d φ n := by
  rw [csMomentTrig_apply, csMomentWeight_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [show m * n = (((m.val * n.val : ℕ) : ℤ) : ZMod d) by push_cast; simp, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

omit [NeZero d] in
private lemma hasDerivAt_csMoment_term (m : ZMod d) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (m.val : ℂ) * (x : ℂ)) * c)
      (Complex.exp (Complex.I * (m.val : ℂ) * (t : ℂ)) * (Complex.I * (m.val : ℂ)) * c) t := by
  have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t :=
    (hasDerivAt_id t).ofReal_comp
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (m.val : ℂ) * (x : ℂ))
      (Complex.I * (m.val : ℂ)) t := by
    have h := hof.const_mul (Complex.I * (m.val : ℂ))
    simpa only [mul_one] using h
  exact hlin.cexp.mul_const c

private lemma hasDerivAt_csMomentTrig (φ : EuclideanSpace ℂ (ZMod d)) (t : ℝ) :
    HasDerivAt (csMomentTrig d φ)
      (∑ m : ZMod d, (Complex.I * (m.val : ℂ)) *
        Complex.exp (Complex.I * (m.val : ℂ) * (t : ℂ)) *
          ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ)) t := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ m ∈ (Finset.univ : Finset (ZMod d)),
        Complex.exp (Complex.I * (m.val : ℂ) * (x : ℂ)) *
          ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ))
      (∑ m ∈ (Finset.univ : Finset (ZMod d)), (Complex.I * (m.val : ℂ)) *
        Complex.exp (Complex.I * (m.val : ℂ) * (t : ℂ)) *
          ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ)) t := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    convert hasDerivAt_csMoment_term m ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) t using 1
    ring
  rw [show csMomentTrig d φ = fun x : ℝ ↦ ∑ m ∈ (Finset.univ : Finset (ZMod d)),
      Complex.exp (Complex.I * (m.val : ℂ) * (x : ℂ)) *
        ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) from rfl]
  exact hsum

/-- First derivative $\Omega_{\phi, \mathrm{trig}}'(0) = i \langle m \rangle_{|\hat{\phi}|^2}$
(Eq. 1131). -/
theorem deriv_csMomentTrig_zero (φ : EuclideanSpace ℂ (ZMod d)) :
    deriv (csMomentTrig d φ) 0 = Complex.I * ∑ m : ZMod d,
      (m.val : ℂ) * ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) := by
  rw [(hasDerivAt_csMomentTrig φ 0).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring

/-- Second derivative $\Omega_{\phi, \mathrm{trig}}''(0) = -\langle m^2 \rangle_{|\hat{\phi}|^2}$
(Eq. 1132). -/
theorem deriv_deriv_csMomentTrig_zero (φ : EuclideanSpace ℂ (ZMod d)) :
    deriv (deriv (csMomentTrig d φ)) 0 = -∑ m : ZMod d,
      ((m.val : ℂ) ^ 2) * ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) := by
  have hfn : deriv (csMomentTrig d φ) = fun t : ℝ ↦
      ∑ m ∈ (Finset.univ : Finset (ZMod d)), (Complex.I * (m.val : ℂ)) *
        Complex.exp (Complex.I * (m.val : ℂ) * (t : ℂ)) *
          ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) :=
    funext fun t ↦ (hasDerivAt_csMomentTrig φ t).deriv
  have h2 : HasDerivAt (deriv (csMomentTrig d φ))
      (∑ m ∈ (Finset.univ : Finset (ZMod d)),
        (Complex.I * (m.val : ℂ)) * (Complex.I * (m.val : ℂ)) *
        Complex.exp (Complex.I * (m.val : ℂ) * ((0 : ℝ) : ℂ)) *
          ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ)) 0 := by
    rw [hfn]
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hm := HasDerivAt.const_mul (Complex.I * (m.val : ℂ))
      (hasDerivAt_csMoment_term m ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) 0)
    convert hm using 1
    · ext x; ring
    · ring
  rw [h2.deriv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  calc Complex.I * (m.val : ℂ) * (Complex.I * (m.val : ℂ)) *
        ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) =
      (Complex.I * Complex.I) * ((m.val : ℂ) ^ 2) *
        ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ) := by ring
    _ = -((m.val : ℂ) ^ 2 * ((‖ZMod.unitaryDFT d φ m‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.I_mul_I]; ring

/-- Quantization of momentum power $g(m) = m^L$ with coherent-state weight in terms of
`csMomentWeight` (Eqs. 1139, 1143). -/
theorem quantMap_csWeight_momentum_pow (φ ψ : EuclideanSpace ℂ (ZMod d)) (L : ℕ) (l : ZMod d) :
    quantMap d (csWeight d φ) (fun p ↦ (p.1.val : ℂ) ^ L) ψ l =
      (Real.sqrt d : ℂ)⁻¹ * ∑ k : ZMod d, (k.val : ℂ) ^ L *
        ZMod.cyclicConv (fun t ↦ csMomentWeight d φ t * fourierVec d k t) (WithLp.ofLp ψ) l :=
  quantMap_momentum_pow_eq_sum_cyclicConv (csWeight d φ) L ψ l

/-- Position-shift coherent-state overlap (repaired Eq. 1150):
$\langle U(m, 0)\phi \mid \phi \rangle = \sum_{k \in \mathbb{Z}_d}
e^{-2\pi i m k / d} |\phi(k)|^2$. -/
theorem csWeight_pos_zero (φ : EuclideanSpace ℂ (ZMod d)) (m : ZMod d) :
    csWeight d φ (m, 0) =
      ∑ k : ZMod d, ZMod.stdAddChar (-(m * k)) * ((‖φ k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [csWeight_apply, PiLp.inner_apply, weylOp_apply, halfPhase_zero_right, one_mul,
    sub_zero, RCLike.inner_apply, starRingEnd_apply, star_mul', star_stdAddChar]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show φ k * (ZMod.stdAddChar (-(m * k)) * star (φ k)) =
      ZMod.stdAddChar (-(m * k)) * (star (φ k) * φ k) by ring, star_mul_self_cast_p5]

/-- Quantization of a position-only observable $h(n)$ with coherent-state weight
(repaired Eq. 1149–1150). -/
theorem quantMap_csWeight_position_apply (φ : EuclideanSpace ℂ (ZMod d)) (h : ZMod d → ℂ)
    (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    quantMap d (csWeight d φ) (fun p ↦ h p.2) ψ l =
      ((Real.sqrt d : ℂ)⁻¹ * ∑ m : ZMod d,
        ZMod.unitaryDFT d (WithLp.toLp 2 h) m *
          (∑ k : ZMod d, ZMod.stdAddChar (-(m * k)) * ((‖φ k‖ ^ 2 : ℝ) : ℂ)) *
            ZMod.stdAddChar (m * l)) * ψ l := by
  rw [quantMap_position_apply]
  simp_rw [csWeight_pos_zero]

end

end CoherentStateMoments

/-! ### Section 6.2 & Conclusion: Parity Weight, Wigner Distribution, and Explicit Operators -/

section ParityWeightAndConclusion

/-- Wigner-like phase-space distribution $W_\psi(m, n) = \frac{1}{d} \sum_{l \in \mathbb{Z}_d}
e^{4\pi i m l / d} \overline{\psi(n + l)} \psi(n - l)$ for arbitrary $d \ge 1$ (Eq. 1190). -/
noncomputable def wignerLikeDist (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d))
    (m n : ZMod d) : ℂ :=
  (d : ℂ)⁻¹ * ∑ l : ZMod d, ZMod.stdAddChar (2 * m * l) * star (ψ (n + l)) * ψ (n - l)

/-- Definitional formula for `wignerLikeDist`. -/
theorem wignerLikeDist_def (d : ℕ) [NeZero d] (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    wignerLikeDist d ψ m n =
      (d : ℂ)⁻¹ * ∑ l : ZMod d, ZMod.stdAddChar (2 * m * l) * star (ψ (n + l)) * ψ (n - l) :=
  rfl

/-- Pointwise multiplication operator $(\mathrm{diagMulOp}(g) \psi)(l) = g(l) \psi(l)$ on
$L^2(\mathbb{Z}_d)$. -/
def diagMulOp (d : ℕ) (g : ZMod d → ℂ) :
    EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d) where
  toFun ψ := WithLp.toLp 2 fun l ↦ g l * ψ l
  map_add' ψ₁ ψ₂ := by ext l; simp [mul_add]
  map_smul' c ψ := by ext l; simp; ring

/-- Definitional formula for `diagMulOp`. -/
theorem diagMulOp_def (d : ℕ) (g : ZMod d → ℂ) :
    (diagMulOp d g : EuclideanSpace ℂ (ZMod d) → EuclideanSpace ℂ (ZMod d)) =
      fun ψ ↦ WithLp.toLp 2 fun l ↦ g l * ψ l :=
  rfl

/-- Pointwise evaluation of `diagMulOp`. -/
@[simp, grind =]
theorem diagMulOp_apply {d : ℕ} (g : ZMod d → ℂ) (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    diagMulOp d g ψ l = g l * ψ l :=
  rfl

section
variable {d : ℕ} [NeZero d]

/-- Pointwise evaluation of `wignerLikeDist`. -/
@[simp, grind =]
theorem wignerLikeDist_apply (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    wignerLikeDist d ψ m n =
      (d : ℂ)⁻¹ * ∑ l : ZMod d, ZMod.stdAddChar (2 * m * l) * star (ψ (n + l)) * ψ (n - l) :=
  rfl

/-- Trace of $(U_{\mathrm{odd}}(m, n))^\dagger \mathsf{P}$ equals $1$ in odd dimension $d$
(Eq. 1185). -/
theorem trace_weylOdd_adjoint_mul_parityOp (hd : Odd d) (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) ((weylOdd d m n).adjoint * parityOp d) = 1 := by
  rw [← quantOpOdd_parityWeight hd, trace_weylOdd_adjoint_mul_quantOpOdd, parityWeight_apply]

/-- Trace of $U_{\mathrm{odd}}(m, n) \mathsf{P}$ equals $1$ in odd dimension $d$ (Eq. 1180). -/
theorem trace_weylOdd_mul_parityOp (hd : Odd d) (m n : ZMod d) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (ZMod d)) (weylOdd d m n * parityOp d) = 1 := by
  have h := trace_weylOdd_adjoint_mul_parityOp hd (-m) (-n)
  rwa [weylOdd_adjoint hd, neg_neg, neg_neg] at h

/-- Conjugate symmetry of `wignerLikeDist`: $W_\psi(m, n)$ is real for all $d \ge 1$. -/
theorem conj_wignerLikeDist (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    star (wignerLikeDist d ψ m n) = wignerLikeDist d ψ m n := by
  rw [wignerLikeDist_apply]
  simp only [star_mul', star_inv₀, star_natCast, star_sum, star_stdAddChar, star_star]
  refine congrArg ((d : ℂ)⁻¹ * ·) (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun l ↦ ?_)
  simp only [Equiv.neg_apply, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring

/-- Vanishing imaginary part of `wignerLikeDist`. -/
theorem wignerLikeDist_im (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    (wignerLikeDist d ψ m n).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_wignerLikeDist ψ m n)

private lemma weylOp_adjoint_apply (m n : ZMod d) (ψ : EuclideanSpace ℂ (ZMod d)) (k : ZMod d) :
    ((weylOp d m n).adjoint ψ) k =
      star (halfPhase d m n) * ZMod.stdAddChar (-(m * (k + n))) * ψ (k + n) := by
  have hb : ⟪EuclideanSpace.basisFun (ZMod d) ℂ k, (weylOp d m n).adjoint ψ⟫_ℂ =
      ((weylOp d m n).adjoint ψ) k := by
    simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]
  rw [← hb, LinearMap.adjoint_inner_right, weylOp_basisFun, inner_smul_left,
    show ⟪EuclideanSpace.basisFun (ZMod d) ℂ (k + n), ψ⟫_ℂ = ψ (k + n) by
      simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply],
    starRingEnd_apply, star_mul', star_stdAddChar]

private lemma wignerLike_algebra (m n l : ZMod d) (z₁ z₂ : ℂ) :
    ZMod.stdAddChar (2 * m * l) * star z₁ * z₂ =
      (halfPhase d m n * ZMod.stdAddChar (m * (l + n)) *
        (star (halfPhase d m n) * ZMod.stdAddChar (-(m * (-l + n))) * z₂)) * star z₁ := by
  have hh : halfPhase d m n * star (halfPhase d m n) = 1 := by
    rw [mul_comm, star_halfPhase_mul]
  have hc : ZMod.stdAddChar (m * (l + n)) * ZMod.stdAddChar (-(m * (-l + n))) =
      ZMod.stdAddChar (2 * m * l) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  calc ZMod.stdAddChar (2 * m * l) * star z₁ * z₂ =
      1 * ZMod.stdAddChar (2 * m * l) * star z₁ * z₂ := by rw [one_mul]
    _ = (halfPhase d m n * star (halfPhase d m n)) *
        (ZMod.stdAddChar (m * (l + n)) * ZMod.stdAddChar (-(m * (-l + n)))) *
          star z₁ * z₂ := by rw [hh, hc]
    _ = (halfPhase d m n * ZMod.stdAddChar (m * (l + n)) *
        (star (halfPhase d m n) * ZMod.stdAddChar (-(m * (-l + n))) * z₂)) *
          star z₁ := by ring

private lemma inner_weylOp_parityOp (ψ φ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    ⟪ψ, weylOp d m n (parityOp d φ)⟫_ℂ =
      ∑ l : ZMod d,
        (halfPhase d m n * ZMod.stdAddChar (m * (l + n)) * φ (-l)) * star (ψ (l + n)) := by
  rw [PiLp.inner_apply]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight n)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, weylOp_apply]
  dsimp only [Equiv.coe_addRight]
  rw [add_sub_cancel_right, parityOp_apply]

private lemma wignerLikeDist_eq_of_adjoint_spec (ψ : EuclideanSpace ℂ (ZMod d))
    (A : EuclideanSpace ℂ (ZMod d) →ₗ[ℂ] EuclideanSpace ℂ (ZMod d)) (m n : ZMod d)
    (hA : ∀ (φ : EuclideanSpace ℂ (ZMod d)) (k : ZMod d),
      A φ k = star (halfPhase d m n) * ZMod.stdAddChar (-(m * (k + n))) * φ (k + n)) :
    wignerLikeDist d ψ m n =
      (d : ℂ)⁻¹ * ⟪ψ, (weylOp d m n ∘ₗ parityOp d ∘ₗ A) ψ⟫_ℂ := by
  rw [wignerLikeDist_apply]; congr 1
  simp only [LinearMap.comp_apply]
  rw [inner_weylOp_parityOp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hA ψ (-l),
    show ψ (n + l) = ψ (l + n) by rw [add_comm],
    show ψ (n - l) = ψ (-l + n) by rw [sub_eq_add_neg, add_comm]]
  exact wignerLike_algebra m n l (ψ (l + n)) (ψ (-l + n))

/-- Proposition `WeylParity` (Eq. 1203) for all $d \ge 1$:
$W_\psi(m, n) = \frac{1}{d} \langle \psi \mid U(m, n) \mathsf{P} U(m, n)^\dagger \psi \rangle$.
-/
theorem wignerLikeDist_eq_weylOp (ψ : EuclideanSpace ℂ (ZMod d)) (m n : ZMod d) :
    wignerLikeDist d ψ m n =
      (d : ℂ)⁻¹ * ⟪ψ, (weylOp d m n ∘ₗ parityOp d ∘ₗ (weylOp d m n).adjoint) ψ⟫_ℂ := by
  apply wignerLikeDist_eq_of_adjoint_spec
  exact weylOp_adjoint_apply m n

private def mulTwoEquiv (hd : Odd d) : ZMod d ≃ ZMod d where
  toFun k := 2 * k
  invFun k := oddHalf d * k
  left_inv k := by
    dsimp only
    rw [← mul_assoc, mul_comm (oddHalf d) 2, two_mul_oddHalf hd, one_mul]
  right_inv k := by
    dsimp only
    rw [← mul_assoc, two_mul_oddHalf hd, one_mul]

/-- In odd dimension $d$, `wignerLikeDist` coincides with `wignerDistOdd` (Eq. 1194). -/
theorem wignerLikeDist_eq_wignerDistOdd (hd : Odd d) (ψ : EuclideanSpace ℂ (ZMod d))
    (m n : ZMod d) : wignerLikeDist d ψ m n = wignerDistOdd d ψ m n := by
  rw [wignerLikeDist_apply, wignerDistOdd_eq_sum hd]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (mulTwoEquiv hd)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [mulTwoEquiv, Equiv.coe_fn_mk]
  have h2 : oddHalf d * (2 * l) = l := by
    rw [← mul_assoc, mul_comm (oddHalf d) 2, two_mul_oddHalf hd, one_mul]
  rw [h2, show m * (2 * l) = 2 * m * l by ring]

/-- Weyl expansion of parity-weight quantization $A^1_f$ (Eq. 1235). -/
theorem quantMap_parityWeight_eq_sum (f : ZMod d × ZMod d → ℂ) :
    quantMap d (parityWeight d) f =
      (d : ℂ)⁻¹ • ∑ p : ZMod d × ZMod d, conjSymplecticDFT d f p • weylOp d p.1 p.2 := by
  rw [quantMap_eq_sum_conjSymplecticDFT, quantOp_def]
  simp only [parityWeight_apply, one_mul]

/-- Integral kernel of $A^1_g$ for momentum-only $f(m, n) = g(m)$ (Eq. 1243):
$\mathcal{A}^1_g(l, l') = \frac{1}{\sqrt{d}} \hat{g}(l' - l)$. -/
theorem quantMap_parityWeight_momentum_kernel (g : ZMod d → ℂ) (l l' : ZMod d) :
    quantKernel d (fun p ↦ parityWeight d p * conjSymplecticDFT d (fun q ↦ g q.1) p) l l' =
      (Real.sqrt d : ℂ)⁻¹ * ZMod.unitaryDFT d (WithLp.toLp 2 g) (l' - l) := by
  rw [quantMap_momentum_kernel_eq_unitaryDFT, parityWeight_apply, mul_one]

/-- Exact operator realization of parity-weight momentum quantization (repaired Eqs. 1249–1251
and 1285): $A^1_g = \mathcal{F}^{-1} g \mathcal{F}$ for all $d \ge 1$. -/
theorem quantMap_parityWeight_momentum_eq (g : ZMod d → ℂ) :
    quantMap d (parityWeight d) (fun p ↦ g p.1) =
      (ZMod.unitaryDFT d).symm.toLinearMap ∘ₗ diagMulOp d g ∘ₗ (ZMod.unitaryDFT d).toLinearMap := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext ψ l
  rw [quantMap_apply_eq_sum_kernel]
  simp_rw [quantMap_parityWeight_momentum_kernel, ZMod.unitaryDFT_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply, ZMod.unitaryDFT_apply, diagMulOp_apply,
    smul_eq_mul]
  rw [show (∑ x : ZMod d, (Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt d : ℂ)⁻¹ * ZMod.dft g (x - l)) *
        ψ x) =
      ∑ l' : ZMod d, (Real.sqrt d : ℂ)⁻¹ *
        ((Real.sqrt d : ℂ)⁻¹ * ∑ k : ZMod d, ZMod.stdAddChar (-(k * (l' - l))) * g k) *
          ψ l' by
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [ZMod.dft_apply]; simp only [smul_eq_mul]]
  rw [show (Real.sqrt d : ℂ) * ((d : ℂ)⁻¹ * ∑ k : ZMod d, ZMod.stdAddChar (k * l) *
        (g k * ((Real.sqrt d : ℂ)⁻¹ * ZMod.dft (WithLp.ofLp ψ) k))) =
      (Real.sqrt d : ℂ) * ((d : ℂ)⁻¹ * ∑ k : ZMod d, ZMod.stdAddChar (k * l) *
        (g k * ((Real.sqrt d : ℂ)⁻¹ * ∑ l' : ZMod d, ZMod.stdAddChar (-(k * l')) * ψ l'))) by
    refine congrArg (fun x : ℂ ↦ (Real.sqrt d : ℂ) * ((d : ℂ)⁻¹ * x))
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [ZMod.dft_apply]; simp only [smul_eq_mul]
    refine congrArg (fun x : ℂ ↦ ZMod.stdAddChar (k * l) * (g k * ((Real.sqrt d : ℂ)⁻¹ * x)))
      (Finset.sum_congr rfl fun l' _ ↦ ?_)
    rw [mul_comm l' k]]
  have hfac : (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [mul_right_comm, inv_sqrt_mul_self_p5, one_mul]
  have hfac2 : (Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_natCast]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ZMod.stdAddChar (k * l) * ZMod.stdAddChar (-(k * l')) =
      ZMod.stdAddChar (-(k * (l' - l))) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  calc (Real.sqrt d : ℂ)⁻¹ * ((Real.sqrt d : ℂ)⁻¹ * (ZMod.stdAddChar (-(k * (l' - l))) * g k)) *
        ψ l' =
      ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
        (ZMod.stdAddChar (-(k * (l' - l))) * g k * ψ l') := by ring
    _ = (d : ℂ)⁻¹ * (ZMod.stdAddChar (-(k * (l' - l))) * g k * ψ l') := by rw [hfac2]
    _ = ((Real.sqrt d : ℂ) * (d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
        ((ZMod.stdAddChar (k * l) * ZMod.stdAddChar (-(k * l'))) * g k * ψ l') := by rw [hfac, hc]
    _ = _ := by ring

/-- Odd-dimension parity-weight momentum quantization `quantMapOdd`:
$A^1_{\mathrm{odd}, g} = \mathcal{F}^{-1} g \mathcal{F}$. -/
theorem quantMapOdd_parityWeight_momentum_eq (hd : Odd d) (g : ZMod d → ℂ) :
    quantMapOdd d (parityWeight d) (fun p ↦ g p.1) =
      (ZMod.unitaryDFT d).symm.toLinearMap ∘ₗ diagMulOp d g ∘ₗ (ZMod.unitaryDFT d).toLinearMap := by
  rw [← quantMap_parityWeight_momentum_eq]
  ext ψ l
  rw [quantMapOdd_apply_eq_sum_kernel hd, quantMap_apply_eq_sum_kernel]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  congr 1
  rw [quantKernelOdd_apply, quantKernel_apply]
  refine congrArg ((d : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  by_cases hm : m = 0
  · subst hm; simp
  · have hzero : conjSymplecticDFT d (fun q ↦ g q.1) (m, l - l') = 0 := by
      rw [conjSymplecticDFT_momentum, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    rw [hzero, mul_zero, zero_mul, zero_mul, zero_mul]

/-- Integral kernel of $A^1_h$ for position-only $f(m, n) = h(n)$ (Eq. 1258):
$\mathcal{A}^1_h(l, l') = \delta_{l, l'} h(l)$. -/
theorem quantMap_parityWeight_position_kernel (h : ZMod d → ℂ) (l l' : ZMod d) :
    quantKernel d (fun p ↦ parityWeight d p * conjSymplecticDFT d (fun q ↦ h q.2) p) l l' =
      if l = l' then h l else 0 := by
  rw [quantMap_position_kernel]
  by_cases hll' : l = l'
  · subst hll'; simp only [↓reduceIte, parityWeight_apply, mul_one]
    have hinv : (Real.sqrt d : ℂ)⁻¹ * ∑ m : ZMod d, ZMod.unitaryDFT d (WithLp.toLp 2 h) m *
        ZMod.stdAddChar (m * l) =
        ((ZMod.unitaryDFT d).symm (ZMod.unitaryDFT d (WithLp.toLp 2 h))) l := by
      rw [ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply, smul_eq_mul]
      have hfac : (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ = (Real.sqrt d : ℂ)⁻¹ := by
        calc (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ =
            (Real.sqrt d : ℂ) * ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) := by
              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
                Complex.ofReal_natCast]
          _ = ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)⁻¹) * (Real.sqrt d : ℂ)⁻¹ := by ring
          _ = (Real.sqrt d : ℂ)⁻¹ := by rw [inv_sqrt_mul_self_p5, one_mul]
      rw [← hfac, mul_assoc]
      refine congrArg (fun x : ℂ ↦ (Real.sqrt d : ℂ) * ((d : ℂ)⁻¹ * x))
        (Finset.sum_congr rfl fun m _ ↦ ?_)
      simp only [smul_eq_mul, mul_comm]
    rw [hinv, LinearIsometryEquiv.symm_apply_apply]
  · simp [hll']

/-- Exact multiplication-operator realization $A^1_h = h$ (Eq. 1262). -/
theorem quantMap_parityWeight_position_eq (h : ZMod d → ℂ) :
    quantMap d (parityWeight d) (fun p ↦ h p.2) = diagMulOp d h := by
  ext ψ l
  rw [quantMap_apply_eq_sum_kernel]
  simp_rw [quantMap_parityWeight_position_kernel]
  simp

/-- Pointwise multiplication action $(A^1_h \psi)(l) = h(l) \psi(l)$ (Eq. 1262). -/
theorem quantMap_parityWeight_position_apply (h : ZMod d → ℂ) (ψ : EuclideanSpace ℂ (ZMod d))
    (l : ZMod d) : quantMap d (parityWeight d) (fun p ↦ h p.2) ψ l = h l * ψ l := by
  rw [quantMap_parityWeight_position_eq, diagMulOp_apply]

/-- Smooth Fourier-exponential position quantization (Eq. 1268). -/
theorem quantMap_parityWeight_exp_position_apply (ψ : EuclideanSpace ℂ (ZMod d)) (l : ZMod d) :
    quantMap d (parityWeight d) (fun p ↦ ZMod.stdAddChar p.2) ψ l =
      ZMod.stdAddChar l * ψ l :=
  quantMap_parityWeight_position_apply (fun n ↦ ZMod.stdAddChar n) ψ l

end

end ParityWeightAndConclusion

/-! ### Appendix: Restrepo–Chacon Periodic Signals and Joint Non-Vacuity -/

section AppendixAndNonVacuity

/-- Integer sample table `[2, 4, 4, 3, 3, 5]` repeated with period 6 on $\mathbb{Z}_{60}$. -/
def restrepoInt1 (l : ZMod 60) : ℤ :=
  match l.val % 6 with
  | 0 => 2
  | 1 => 4
  | 2 => 4
  | 3 => 3
  | 4 => 3
  | _ => 5

/-- Integer sample table `[0, 0, 0, 3, 3, -2, 1, 1, 1, 4, -1, -1, 2, 2, 2]` repeated with
period 15 on $\mathbb{Z}_{60}$. -/
def restrepoInt2 (l : ZMod 60) : ℤ :=
  match l.val % 15 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 3
  | 4 => 3
  | 5 => -2
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 4
  | 10 => -1
  | 11 => -1
  | 12 => 2
  | 13 => 2
  | _ => 2

/-- First Restrepo–Chacon periodic signal `[2, 4, 4, 3, 3, 5]` of period 6 on $\mathbb{Z}_{60}$
(Appendix, L1314). -/
def restrepoSeq1 (l : ZMod 60) : ℂ := (restrepoInt1 l : ℂ)

/-- Second Restrepo–Chacon periodic signal `[0, 0, 0, 3, 3, -2, 1, 1, 1, 4, -1, -1, 2, 2, 2]` of
period 15 on $\mathbb{Z}_{60}$ (Appendix, L1314). -/
def restrepoSeq2 (l : ZMod 60) : ℂ := (restrepoInt2 l : ℂ)

/-- Sum signal `restrepoSeq1 + restrepoSeq2` of period 10 on $\mathbb{Z}_{60}$ (Appendix, L1314). -/
def restrepoSeq3 (l : ZMod 60) : ℂ := restrepoSeq1 l + restrepoSeq2 l

/-- Hilbert-space embedding of `restrepoSeq1` in $L^2(\mathbb{Z}_{60})$. -/
noncomputable def restrepoSignal1 : EuclideanSpace ℂ (ZMod 60) := WithLp.toLp 2 restrepoSeq1

/-- Hilbert-space embedding of `restrepoSeq2` in $L^2(\mathbb{Z}_{60})$. -/
noncomputable def restrepoSignal2 : EuclideanSpace ℂ (ZMod 60) := WithLp.toLp 2 restrepoSeq2

/-- Hilbert-space embedding of `restrepoSeq3` in $L^2(\mathbb{Z}_{60})$. -/
noncomputable def restrepoSignal3 : EuclideanSpace ℂ (ZMod 60) := WithLp.toLp 2 restrepoSeq3

/-- `restrepoSignal3` equals `restrepoSignal1 + restrepoSignal2`. -/
theorem restrepoSignal3_eq_add : restrepoSignal3 = restrepoSignal1 + restrepoSignal2 := by
  ext l; rfl

/-- `restrepoSeq1` has period 6 on $\mathbb{Z}_{60}$ and minimal positive period 6. -/
theorem restrepoSeq1_periodic :
    Function.Periodic restrepoSeq1 6 ∧
      ∀ k : ℕ, 0 < k → k < 6 → ¬ Function.Periodic restrepoSeq1 (k : ZMod 60) := by
  refine ⟨fun l ↦ ?_, fun k hk0 hk6 hper ↦ ?_⟩
  · have h : ∀ x : ZMod 60, restrepoInt1 (x + 6) = restrepoInt1 x := by decide
    simp only [restrepoSeq1, h]
  · have hk : ∀ x ∈ Finset.Ico (1 : ℕ) 6,
        ∃ l : ZMod 60, restrepoInt1 (l + (x : ZMod 60)) ≠ restrepoInt1 l := by decide
    obtain ⟨l, hl⟩ := hk k (Finset.mem_Ico.mpr ⟨hk0, hk6⟩)
    exact hl (Int.cast_injective (hper l))

/-- `restrepoSeq2` has period 15 on $\mathbb{Z}_{60}$ and minimal positive period 15. -/
theorem restrepoSeq2_periodic :
    Function.Periodic restrepoSeq2 15 ∧
      ∀ k : ℕ, 0 < k → k < 15 → ¬ Function.Periodic restrepoSeq2 (k : ZMod 60) := by
  refine ⟨fun l ↦ ?_, fun k hk0 hk15 hper ↦ ?_⟩
  · have h : ∀ x : ZMod 60, restrepoInt2 (x + 15) = restrepoInt2 x := by decide
    simp only [restrepoSeq2, h]
  · have hk : ∀ x ∈ Finset.Ico (1 : ℕ) 15,
        ∃ l : ZMod 60, restrepoInt2 (l + (x : ZMod 60)) ≠ restrepoInt2 l := by decide
    obtain ⟨l, hl⟩ := hk k (Finset.mem_Ico.mpr ⟨hk0, hk15⟩)
    exact hl (Int.cast_injective (hper l))

/-- The sum signal `restrepoSeq3` has period 10 (strictly smaller than `lcm 6 15 = 30`) and
minimal positive period 10 on $\mathbb{Z}_{60}$. -/
theorem restrepoSeq3_periodic :
    Function.Periodic restrepoSeq3 10 ∧
      ∀ k : ℕ, 0 < k → k < 10 → ¬ Function.Periodic restrepoSeq3 (k : ZMod 60) := by
  refine ⟨fun l ↦ ?_, fun k hk0 hk10 hper ↦ ?_⟩
  · have h : ∀ x : ZMod 60,
        restrepoInt1 (x + 10) + restrepoInt2 (x + 10) = restrepoInt1 x + restrepoInt2 x := by
      decide
    have hl := h l
    simp only [restrepoSeq3, restrepoSeq1, restrepoSeq2, ← Int.cast_add]
    exact congrArg Int.cast hl
  · have hk : ∀ x ∈ Finset.Ico (1 : ℕ) 10,
        ∃ l : ZMod 60,
          restrepoInt1 (l + (x : ZMod 60)) + restrepoInt2 (l + (x : ZMod 60)) ≠
            restrepoInt1 l + restrepoInt2 l := by decide
    obtain ⟨l, hl⟩ := hk k (Finset.mem_Ico.mpr ⟨hk0, hk10⟩)
    have heq := hper l
    simp only [restrepoSeq3, restrepoSeq1, restrepoSeq2, ← Int.cast_add] at heq
    exact hl (Int.cast_injective heq)

/-- Time-shift periodicity of the Gabor transform modulus: whenever `ψ` is $T$-periodic on
$\mathbb{Z}_d$, the Gabor magnitude $| \langle \phi_{(m, n)} \mid \psi \rangle |$ is
$T$-periodic in time $n$ (explaining the striations in Appendix Fig. 1). -/
theorem norm_gaborTransform_shift_of_periodic {d : ℕ} [NeZero d]
    (φ ψ : EuclideanSpace ℂ (ZMod d)) {T : ZMod d}
    (hψ : Function.Periodic (WithLp.ofLp ψ) T) (m n : ZMod d) :
    ‖gaborTransform d φ ψ (m, n + T)‖ = ‖gaborTransform d φ ψ (m, n)‖ := by
  rw [gaborTransform_eq_sum, gaborTransform_eq_sum]
  have hsum : (∑ l : ZMod d, star (halfPhase d m (n + T)) * ZMod.stdAddChar (-(m * l)) *
        star (φ (l - (n + T))) * ψ l) =
      (star (halfPhase d m (n + T)) * ZMod.stdAddChar (-(m * T)) * halfPhase d m n) *
        ∑ l : ZMod d, star (halfPhase d m n) * ZMod.stdAddChar (-(m * l)) *
          star (φ (l - n)) * ψ l := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight T).symm _ _ fun l ↦ ?_
    have hper : ψ (l + (-T)) = ψ l := by
      have h1 := hψ (l + (-T))
      simpa using h1.symm
    have hc : ZMod.stdAddChar (-(m * l)) =
        ZMod.stdAddChar (-(m * T)) * ZMod.stdAddChar (-(m * (l + -T))) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have hh : halfPhase d m n * star (halfPhase d m n) = 1 := by
      rw [mul_comm, star_halfPhase_mul]
    change star (halfPhase d m (n + T)) * ZMod.stdAddChar (-(m * l)) *
        star (φ (l - (n + T))) * ψ l =
      (star (halfPhase d m (n + T)) * ZMod.stdAddChar (-(m * T)) * halfPhase d m n) *
        (star (halfPhase d m n) * ZMod.stdAddChar (-(m * (l + -T))) *
          star (φ (l + -T - n)) * ψ (l + -T))
    rw [hper, show l + -T - n = l - (n + T) by ring, hc]
    calc star (halfPhase d m (n + T)) *
          (ZMod.stdAddChar (-(m * T)) * ZMod.stdAddChar (-(m * (l + -T)))) *
            star (φ (l - (n + T))) * ψ l =
        star (halfPhase d m (n + T)) * 1 *
          (ZMod.stdAddChar (-(m * T)) * ZMod.stdAddChar (-(m * (l + -T)))) *
          star (φ (l - (n + T))) * ψ l := by ring
      _ = star (halfPhase d m (n + T)) * (halfPhase d m n * star (halfPhase d m n)) *
          (ZMod.stdAddChar (-(m * T)) * ZMod.stdAddChar (-(m * (l + -T)))) *
          star (φ (l - (n + T))) * ψ l := by conv_lhs => rw [← hh]
      _ = _ := by ring
  rw [hsum, norm_mul, norm_mul, norm_mul, norm_star, norm_halfPhase,
    (ZMod.stdAddChar (N := d)).norm_apply, norm_halfPhase]
  simp

/-- Joint intended-domain non-vacuity check on `ZMod 3`: using the non-uniform von Mises fiducial
vector `φ = vonMisesFiducial 3 1`, weight `w = csWeight 3 φ`, and a non-constant normalized
phase-space density `f`, all main density-operator, portrait, and odd-Wigner hypotheses are
simultaneously satisfied. -/
theorem joint_nonvacuity_portrait_and_density :
    let φ := vonMisesFiducial 3 1
    let w := csWeight 3 φ
    let f : ZMod 3 × ZMod 3 → ℂ := fun p ↦ if p.2 = p.1 then (1 : ℂ) else 0
    Odd 3 ∧ ‖φ‖ = 1 ∧ w (0, 0) = 1 ∧ QuantumInformation.IsDensityOperator (quantOp 3 w) ∧
      QuantumInformation.IsDensityOperator (quantMap 3 w f) ∧
      (∀ p : ZMod 3 × ZMod 3,
        0 ≤ ((3 : ℂ)⁻¹ * portraitKernel 3 w p.1 p.2).re ∧
          ((3 : ℂ)⁻¹ * portraitKernel 3 w p.1 p.2).im = 0) ∧
      ∑ p : ZMod 3 × ZMod 3, (3 : ℂ)⁻¹ * portraitKernel 3 w p.1 p.2 = 1 := by
  refine ⟨by decide, norm_vonMisesFiducial 1, ?_,
    isDensityOperator_quantOp_csWeight (norm_vonMisesFiducial 1), ?_, ?_, ?_⟩
  · rw [csWeight_zero_zero, norm_vonMisesFiducial]; simp
  · refine isDensityOperator_quantMap_csWeight_of_sum_snd (norm_vonMisesFiducial 1) ?_ ?_
    · intro p; by_cases hp : p.2 = p.1 <;> simp [hp]
    · intro m; simp
  · intro p
    exact inv_mul_portraitKernel_nonneg (isPositive_quantOp_csWeight (vonMisesFiducial 3 1)) p.1 p.2
  · simpa [csWeight_zero_zero, norm_vonMisesFiducial] using
      sum_inv_mul_portraitKernel (csWeight 3 (vonMisesFiducial 3 1))

end AppendixAndNonVacuity

end Papers.arxiv_2412_18521
