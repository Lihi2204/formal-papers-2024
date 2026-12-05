module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2412_05399.DiscreteSBP
public import Papers.arxiv_2412_05399.DiscreteSBPEstimates
public import Papers.arxiv_2412_05399.LaplaceSpectralODE

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Monoid

/-!
# Discrete Spectra, Laplace Correspondence, and Energy Eigenvalue Bounds

Formalization of the SBP-SAT semi-discrete eigenvalue problem `s W = D_h W` (`\eqref{eqn:
discrete2}`), its equivalence with `Module.End.HasEigenvalue`, `Matrix.charpoly.IsRoot`, and
Laplace-space ODE modes, and general energy-based upper bounds on eigenvalue real parts (both
general quadratic-form bounds and sharp skew-symmetric/diagonal coupling bounds) from Section 7
(`\label{sec:discrete_spec}`) and Section 5 of Brittany A. Erickson, `arXiv:2412.05399v3`, under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.05399».complexSemiDiscreteOp`,
  `Papers.«arxiv-2412.05399».IsDiscreteEigenpair`,
  `Papers.«arxiv-2412.05399».IsDiscreteEigenvalue`,
  `Papers.«arxiv-2412.05399».isDiscreteEigenvalue_iff_hasEigenvalue`,
  `Papers.«arxiv-2412.05399».isDiscreteEigenvalue_iff_isRoot_charpoly`,
  `Papers.«arxiv-2412.05399».exists_isDiscreteEigenvalue`,
  `Papers.«arxiv-2412.05399».hasDerivAt_cexp_smul_iff_isDiscreteEigenpair`,
  `Papers.«arxiv-2412.05399».oneSidedLaplace_cexp_smul_semiDiscrete`.
- `Papers.«arxiv-2412.05399».sbpEnergyC`,
  `Papers.«arxiv-2412.05399».re_mul_sbpEnergyC_eq`,
  `Papers.«arxiv-2412.05399».two_mul_twoCompHInner_semiDiscreteOp_eq`,
  `Papers.«arxiv-2412.05399».re_le_of_isDiscreteEigenvalue`,
  `Papers.«arxiv-2412.05399».re_le_of_isDiscreteEigenvalue_quad`,
  `Papers.«arxiv-2412.05399».re_le_of_isDiscreteEigenvalue_skew`.

## Source correspondence

- `main.tex`, Section 7 (`\label{sec:discrete_spec}`):
  - Semi-discrete eigenvalue problem: `complexSemiDiscreteOp`, `IsDiscreteEigenpair`,
    `IsDiscreteEigenvalue`, bridges, and Laplace-space mode correspondence.
  - Energy-based eigenvalue bounds: `sbpEnergyC`, `re_mul_sbpEnergyC_eq`,
    `two_mul_twoCompHInner_semiDiscreteOp_eq`, `re_le_of_isDiscreteEigenvalue`,
    `re_le_of_isDiscreteEigenvalue_quad`, `re_le_of_isDiscreteEigenvalue_skew`.
-/

public section

namespace Papers.arxiv_2412_05399

open MeasureTheory Set
open PaleyWiener (oneSidedLaplace oneSidedLaplace_def)
open scoped InnerProductSpace Matrix
open NumericalAnalysis.SummationByParts

/-! ### 1. Discrete Eigenvalue Problem and Laplace Correspondence -/

section DiscreteEigenproblem

/-- Complexified SBP-SAT semi-discrete operator
$\mathcal{D}_h = -\mathbf{\Lambda}_D + \tilde{\mathbf{B}} + \mathbf{P}$ over $\mathbb{C}$. -/
noncomputable def complexSemiDiscreteOp {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L).map Complex.ofRealHom

theorem complexSemiDiscreteOp_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) :
    complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L =
      (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L).map Complex.ofRealHom := by rfl

@[simp, grind =]
theorem complexSemiDiscreteOp_apply {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (k l : Fin 2 × Fin (N + 1)) :
    complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L k l =
      (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L k l : ℂ) := by rfl

private lemma complexSemiDiscreteOp_mulVec_ofReal {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ (fun k ↦ (W k : ℂ)) =
      fun k ↦ ((semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W) k : ℂ) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, complexSemiDiscreteOp_apply]
  push_cast
  rfl

private lemma complexSemiDiscreteOp_mulVec_re_im {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (W : Fin 2 × Fin (N + 1) → ℂ) (k : Fin 2 × Fin (N + 1)) :
    ((complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W) k).re =
        (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ (fun l ↦ (W l).re)) k ∧
      ((complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W) k).im =
        (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ (fun l ↦ (W l).im)) k := by
  simp only [Matrix.mulVec, dotProduct, complexSemiDiscreteOp_apply, Complex.re_sum,
    Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  exact ⟨trivial, trivial⟩

/-- Discrete eigenpair predicate `W ≠ 0 ∧ D_h W = s • W` (`\eqref{eqn: discrete2}` in Section 6,
line 808). -/
def IsDiscreteEigenpair {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) (W : Fin 2 × Fin (N + 1) → ℂ) : Prop :=
  W ≠ 0 ∧ complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W = s • W

theorem isDiscreteEigenpair_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) (W : Fin 2 × Fin (N + 1) → ℂ) :
    IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L s W =
      (W ≠ 0 ∧ complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W = s • W) := by rfl

@[simp, grind =]
theorem isDiscreteEigenpair_iff {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) (W : Fin 2 × Fin (N + 1) → ℂ) :
    IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L s W ↔
      W ≠ 0 ∧ complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W = s • W := by exact Iff.rfl

/-- Discrete eigenvalue predicate: `s` belongs to the discrete spectrum of `D_h` if there exists
a nonzero eigenvector `W` with `D_h W = s • W`. -/
def IsDiscreteEigenvalue {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) : Prop :=
  ∃ W, IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L s W

theorem isDiscreteEigenvalue_def {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) :
    IsDiscreteEigenvalue p D a b c d cBar R₀ R_L α₀ α_L s =
      ∃ W, IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L s W := by rfl

@[simp, grind =]
theorem isDiscreteEigenvalue_iff {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) :
    IsDiscreteEigenvalue p D a b c d cBar R₀ R_L α₀ α_L s ↔
      ∃ W, IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L s W := by exact Iff.rfl

/-- Lifting a real eigenpair of `semiDiscreteOp` to a complex discrete eigenpair. -/
theorem isDiscreteEigenpair_ofReal {N : ℕ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {a b c d cBar : Fin (N + 1) → ℝ}
    {R₀ R_L α₀ α_L r : ℝ} {W₀ : Fin 2 × Fin (N + 1) → ℝ} (hW : W₀ ≠ 0)
    (heig : semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W₀ = r • W₀) :
    IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L (r : ℂ) (fun k ↦ (W₀ k : ℂ)) := by
  refine ⟨?_, ?_⟩
  · intro h0
    apply hW
    ext k
    exact Complex.ofReal_eq_zero.mp (congrFun h0 k)
  · rw [complexSemiDiscreteOp_mulVec_ofReal, heig]
    ext k
    simp

/-- Lifting a real eigenpair of `semiDiscreteOp` to a complex discrete eigenvalue. -/
theorem isDiscreteEigenvalue_ofReal {N : ℕ} {p : Fin (N + 1) → ℝ}
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {a b c d cBar : Fin (N + 1) → ℝ}
    {R₀ R_L α₀ α_L r : ℝ} {W₀ : Fin 2 × Fin (N + 1) → ℝ} (hW : W₀ ≠ 0)
    (heig : semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W₀ = r • W₀) :
    IsDiscreteEigenvalue p D a b c d cBar R₀ R_L α₀ α_L (r : ℂ) :=
  ⟨fun k ↦ (W₀ k : ℂ), isDiscreteEigenpair_ofReal hW heig⟩

/-- Equivalence between `IsDiscreteEigenvalue` and `Module.End.HasEigenvalue` for `Matrix.toLin'`.
-/
theorem isDiscreteEigenvalue_iff_hasEigenvalue {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) :
    IsDiscreteEigenvalue p D a b c d cBar R₀ R_L α₀ α_L s ↔
      Module.End.HasEigenvalue
        (Matrix.toLin' (complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L)) s := by
  let f := Matrix.toLin' (complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L)
  constructor
  · rintro ⟨W, hW, hmul⟩
    have hv : Module.End.HasEigenvector f s W := by
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
      exact ⟨by simpa [f, Matrix.toLin'_apply] using hmul, hW⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector hv
  · intro h
    obtain ⟨W, hv⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    exact ⟨W, hv.2, by simpa [f, Matrix.toLin'_apply] using hv.1⟩

/-- Equivalence between `IsDiscreteEigenvalue` and being a root of `Matrix.charpoly`. -/
theorem isDiscreteEigenvalue_iff_isRoot_charpoly {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (s : ℂ) :
    IsDiscreteEigenvalue p D a b c d cBar R₀ R_L α₀ α_L s ↔
      (complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L).charpoly.IsRoot s := by
  let M := complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ ?_
  have hscalar : (Matrix.scalar (Fin 2 × Fin (N + 1)) s) *ᵥ W = s • W := by
    ext k
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, hscalar, sub_eq_zero]
  exact eq_comm

/-- Non-vacuity: every semi-discrete operator `complexSemiDiscreteOp` on `Fin 2 × Fin (N + 1)`
admits at least one complex discrete eigenvalue. -/
theorem exists_isDiscreteEigenvalue {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) :
    ∃ s : ℂ, IsDiscreteEigenvalue p D a b c d cBar R₀ R_L α₀ α_L s := by
  let M := complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L
  have hnat : 0 < M.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hdeg : M.charpoly.degree ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.mp hnat).ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  exact ⟨s, (isDiscreteEigenvalue_iff_isRoot_charpoly p D a b c d cBar R₀ R_L α₀ α_L s).mpr hs⟩

private lemma hasDerivAt_cexp_mul_smul {N : ℕ} (s : ℂ) (W₀ : Fin 2 × Fin (N + 1) → ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (s * τ) • W₀)
      ((s * Complex.exp (s * t)) • W₀) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ s * (τ : ℂ)) s t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul s
  simpa [mul_comm] using hlin.cexp.smul_const W₀

/-- Exponential-mode equivalence: `W(t) = exp(s t) • W₀` solves `dW/dt = D_h W` everywhere on
`ℝ` (for `W₀ ≠ 0`) if and only if `(s, W₀)` is a discrete eigenpair of `D_h`. -/
theorem hasDerivAt_cexp_smul_iff_isDiscreteEigenpair {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) {s : ℂ} {W₀ : Fin 2 × Fin (N + 1) → ℂ} (hW₀ : W₀ ≠ 0) :
    (∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Complex.exp (s * τ) • W₀)
        (complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ
          (Complex.exp (s * t) • W₀)) t) ↔
      IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L s W₀ := by
  let M := complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L
  constructor
  · intro h
    refine ⟨hW₀, ?_⟩
    have h0 := h 0
    have hd0 := hasDerivAt_cexp_mul_smul s W₀ 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, mul_one] at h0 hd0
    exact h0.unique hd0
  · rintro ⟨_, heig⟩ t
    have hrhs : M *ᵥ (Complex.exp (s * t) • W₀) = (s * Complex.exp (s * t)) • W₀ := by
      rw [Matrix.mulVec_smul, heig, smul_smul, mul_comm]
    rw [hrhs]
    exact hasDerivAt_cexp_mul_smul s W₀ t

/-- Explicit one-sided Laplace transform of `t ↦ Complex.exp (s * t) * c` for `s.re < z.re`. -/
theorem oneSidedLaplace_cexp_mul {s z : ℂ} (hsz : s.re < z.re) (c : ℂ) :
    oneSidedLaplace (fun t : ℝ ↦ Complex.exp (s * t) * c) z = (z - s)⁻¹ * c := by
  rw [oneSidedLaplace_def]
  have ha : (s - z).re < 0 := by simpa [Complex.sub_re] using sub_neg.mpr hsz
  have hfn : (fun t : ℝ ↦ Complex.exp (-z * t) * (Complex.exp (s * t) * c)) =
      fun t : ℝ ↦ Complex.exp ((s - z) * t) * c := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hfn, integral_mul_const, integral_exp_mul_complex_Ioi ha 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hinv : -1 / (s - z) = (z - s)⁻¹ := by
    have hne : z - s ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.zero_re] at hre
      linarith
    have hne' : s - z ≠ 0 := fun h ↦ hne (by linear_combination -h)
    field_simp [hne, hne']
    ring
  rw [hinv]

/-- General Laplace-space transformation of the homogeneous semi-discrete ODE `dW/dt = D_h W` on
`[0, ∞)` under exponential growth `σ < z.re`: `z Ŵ(z) - W(0) = D_h Ŵ(z)`. -/
theorem oneSidedLaplace_semiDiscrete_ode {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) {W : ℝ → Fin 2 × Fin (N + 1) → ℂ} {C σ : ℝ} {z : ℂ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt W (complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W t) t)
    (hbd : ∀ t ∈ Ici (0 : ℝ), ‖W t‖ ≤ C * Real.exp (σ * t))
    (hbd' : ∀ t ∈ Ici (0 : ℝ),
      ‖complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W t‖ ≤ C * Real.exp (σ * t))
    (hσ : σ < z.re) :
    let What : Fin 2 × Fin (N + 1) → ℂ := fun k ↦ oneSidedLaplace (fun t ↦ W t k) z
    z • What - W 0 = complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ What := by
  let M := complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L
  intro What
  have hW_cont : ContinuousOn W (Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn (fun t ↦ M *ᵥ W t) (Ici 0) := by
    rw [continuousOn_pi]
    intro k
    change ContinuousOn (fun t ↦ ∑ l : Fin 2 × Fin (N + 1), M k l * W t l) (Ici 0)
    refine continuousOn_finsetSum Finset.univ fun l _ ↦ ?_
    exact continuousOn_const.mul ((continuousOn_pi.mp hW_cont) l)
  have hint : ∀ l : Fin 2 × Fin (N + 1),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * W t l) (Ioi 0) := fun l ↦
    integrableOn_laplace_of_exp_bound
      (((continuousOn_pi.mp hW_cont) l).aestronglyMeasurable measurableSet_Ici)
      (fun t ht ↦ (norm_le_pi_norm (W t) l).trans (hbd t ht)) hσ
  ext k
  have hcoord := oneSidedLaplace_hasDerivAt
    (h := fun t ↦ W t k) (h' := fun t ↦ (M *ᵥ W t) k)
    (fun t ht ↦ (hasDerivAt_pi.mp (hderiv t ht)) k)
    ((continuousOn_pi.mp hW'_cont) k)
    (fun t ht ↦ (norm_le_pi_norm (W t) k).trans (hbd t ht))
    (fun t ht ↦ (norm_le_pi_norm (M *ᵥ W t) k).trans (hbd' t ht))
    hσ
  have hsum : oneSidedLaplace (fun t ↦ (M *ᵥ W t) k) z = (M *ᵥ What) k := by
    simp only [oneSidedLaplace_def, Matrix.mulVec, dotProduct]
    have hfn : (fun t : ℝ ↦
        Complex.exp (-z * t) * ∑ l : Fin 2 × Fin (N + 1), M k l * W t l) =
        fun t : ℝ ↦ ∑ l : Fin 2 × Fin (N + 1), M k l * (Complex.exp (-z * t) * W t l) := by
      funext t
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hfn, integral_finsetSum Finset.univ fun l _ ↦ (hint l).const_mul (M k l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul]
    simp only [What, oneSidedLaplace_def]
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hcoord, hsum]

/-- Laplace-space correspondence for exponential modes `W(t) = exp(s t) • W₀` solving
`dW/dt = D_h W`: for `s.re < z.re`, `Ŵ(z) = (z - s)⁻¹ • W₀` satisfies
`z Ŵ(z) - W₀ = D_h Ŵ(z) = s Ŵ(z)` and `(s, Ŵ(z))` is a discrete eigenpair when `W₀ ≠ 0`. -/
theorem oneSidedLaplace_cexp_smul_semiDiscrete {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) (W₀ : Fin 2 × Fin (N + 1) → ℂ) {s z : ℂ} (hsz : s.re < z.re)
    (hW₀ : W₀ ≠ 0) (hode : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Complex.exp (s * τ) • W₀)
      (complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ
        (Complex.exp (s * t) • W₀)) t) :
    let What : Fin 2 × Fin (N + 1) → ℂ :=
      fun k ↦ oneSidedLaplace (fun t ↦ (Complex.exp (s * t) • W₀) k) z
    What = (z - s)⁻¹ • W₀ ∧
      z • What - W₀ = complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ What ∧
      IsDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L s What := by
  let M := complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L
  intro What
  have hWhat : What = (z - s)⁻¹ • W₀ := by
    ext k
    exact oneSidedLaplace_cexp_mul hsz (W₀ k)
  have heig : M *ᵥ W₀ = s • W₀ :=
    ((hasDerivAt_cexp_smul_iff_isDiscreteEigenpair p D a b c d cBar R₀ R_L α₀ α_L hW₀).mp hode).2
  have hne : z - s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re] at hre
    linarith
  have hinv_ne : (z - s)⁻¹ ≠ 0 := inv_ne_zero hne
  have hMWhat : M *ᵥ What = s • What := by
    rw [hWhat, Matrix.mulVec_smul, heig, smul_smul, smul_smul, mul_comm]
  have hlap : z • What - W₀ = M *ᵥ What := by
    rw [hMWhat, hWhat]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]
    ring
  refine ⟨hWhat, hlap, ?_, hMWhat⟩
  rw [hWhat]
  exact smul_ne_zero hinv_ne hW₀

end DiscreteEigenproblem

/-! ### 2. Complex Weighted Energy and Discrete Eigenvalue Real-Part Bounds -/

section DiscreteEigenvalueBounds

/-- Complex $\mathbf{H}$-weighted energy $\|\mathbf{W}\|_{\mathbf{H}}^2 =
E_h(\mathrm{Re}\,\mathbf{W}) + E_h(\mathrm{Im}\,\mathbf{W})$ for
$\mathbf{W} \in \mathbb{C}^{2(N+1)}$. -/
def sbpEnergyC {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℂ) : ℝ :=
  sbpEnergy p (fun k ↦ (W k).re) + sbpEnergy p (fun k ↦ (W k).im)

theorem sbpEnergyC_def {N : ℕ} (p : Fin (N + 1) → ℝ) (W : Fin 2 × Fin (N + 1) → ℂ) :
    sbpEnergyC p W = sbpEnergy p (fun k ↦ (W k).re) + sbpEnergy p (fun k ↦ (W k).im) := by rfl

/-- Non-negativity of `sbpEnergyC` for non-negative quadrature weights. -/
theorem sbpEnergyC_nonneg {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (W : Fin 2 × Fin (N + 1) → ℂ) : 0 ≤ sbpEnergyC p W :=
  add_nonneg (sbpEnergy_nonneg hp _) (sbpEnergy_nonneg hp _)

/-- Strict positivity of `sbpEnergyC p W` for `W ≠ 0` under strictly positive weights. -/
theorem sbpEnergyC_pos_of_ne_zero {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    {W : Fin 2 × Fin (N + 1) → ℂ} (hW : W ≠ 0) : 0 < sbpEnergyC p W := by
  have hnn := sbpEnergyC_nonneg (fun i ↦ (hp i).le) W
  refine lt_of_le_of_ne hnn (Ne.symm ?_)
  intro hzero
  rw [sbpEnergyC_def, add_eq_zero_iff_of_nonneg (sbpEnergy_nonneg (fun i ↦ (hp i).le) _)
      (sbpEnergy_nonneg (fun i ↦ (hp i).le) _),
    sbpEnergy_eq_zero_iff hp, sbpEnergy_eq_zero_iff hp] at hzero
  apply hW
  ext k
  exact Complex.ext (congrFun hzero.1 k) (congrFun hzero.2 k)

/-- Real-part eigenvalue energy identity: if `D_h_ℂ *ᵥ W = s • W`, then
`s.re * sbpEnergyC p W = (U, D_h *ᵥ U)_H + (V, D_h *ᵥ V)_H` for `U = Re ∘ W`, `V = Im ∘ W`. -/
theorem re_mul_sbpEnergyC_eq {N : ℕ} (p : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L α₀ α_L : ℝ) {s : ℂ} {W : Fin 2 × Fin (N + 1) → ℂ}
    (heig : complexSemiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ W = s • W) :
    s.re * sbpEnergyC p W =
      twoCompHInner p (fun k ↦ (W k).re)
          (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ (fun k ↦ (W k).re)) +
        twoCompHInner p (fun k ↦ (W k).im)
          (semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L *ᵥ (fun k ↦ (W k).im)) := by
  let U : Fin 2 × Fin (N + 1) → ℝ := fun k ↦ (W k).re
  let V : Fin 2 × Fin (N + 1) → ℝ := fun k ↦ (W k).im
  let M := semiDiscreteOp p D a b c d cBar R₀ R_L α₀ α_L
  have hMU : M *ᵥ U = s.re • U - s.im • V := by
    ext k
    have hk := congrArg Complex.re (congrFun heig k)
    have hre := (complexSemiDiscreteOp_mulVec_re_im p D a b c d cBar R₀ R_L α₀ α_L W k).1
    simpa [U, V, M, Complex.mul_re] using hre.symm.trans hk
  have hMV : M *ᵥ V = s.re • V + s.im • U := by
    ext k
    have hk := congrArg Complex.im (congrFun heig k)
    have him := (complexSemiDiscreteOp_mulVec_re_im p D a b c d cBar R₀ R_L α₀ α_L W k).2
    simpa [U, V, M, Complex.mul_im, add_comm] using him.symm.trans hk
  have hsub : twoCompHInner p U (s.re • U - s.im • V) =
      s.re * sbpEnergy p U - s.im * twoCompHInner p U V := by
    rw [sub_eq_add_neg, twoCompHInner_add_right, twoCompHInner_neg_right,
      twoCompHInner_smul_right, twoCompHInner_smul_right, sbpEnergy_def]
    ring
  have hadd : twoCompHInner p V (s.re • V + s.im • U) =
      s.re * sbpEnergy p V + s.im * twoCompHInner p V U := by
    rw [twoCompHInner_add_right, twoCompHInner_smul_right, twoCompHInner_smul_right, sbpEnergy_def]
  rw [show twoCompHInner p U (M *ᵥ U) + twoCompHInner p V (M *ᵥ V) =
      twoCompHInner p U (s.re • U - s.im • V) + twoCompHInner p V (s.re • V + s.im • U) by
      rw [hMU, hMV],
    hsub, hadd, twoCompHInner_symm p V U, sbpEnergyC_def]
  ring

/-- Static discrete energy quadratic-form identity for `semiDiscreteOp` with penalty parameters
`α₀ = -cBar 0` and `α_L = -cBar (Fin.last N)`. -/
theorem two_mul_twoCompHInner_semiDiscreteOp_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (a b c d cBar : Fin (N + 1) → ℝ)
    (R₀ R_L : ℝ) (X : Fin 2 × Fin (N + 1) → ℝ) :
    2 * twoCompHInner p X
        (semiDiscreteOp p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ X) =
      -(cBar 0 * (vecLeft X 0 ^ 2 * (1 - R₀ ^ 2) +
          (vecRight X 0 - R₀ * vecLeft X 0) ^ 2)) -
        cBar (Fin.last N) * (vecRight X (Fin.last N) ^ 2 * (1 - R_L ^ 2) +
          (vecLeft X (Fin.last N) - R_L * vecRight X (Fin.last N)) ^ 2) +
        2 * twoCompHInner p X (couplingBlock a b c d *ᵥ X) +
        twoCompHInner p X (waveSpeedDerivBlock D cBar *ᵥ X) := by
  have hsplit : semiDiscreteOp p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ X =
      -(skewWaveOp D cBar *ᵥ X) + couplingBlock a b c d *ᵥ X +
        satPenaltyMatrix p R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ X := by
    rw [semiDiscreteOp_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec]
  have hskew := twoCompHInner_skewWaveOp_eq hFSBP cBar X
  rw [twoCompHInner_symm p (skewWaveOp D cBar *ᵥ X) X] at hskew
  have hpen := twoCompHInner_satPenaltyMatrix_eq (fun i ↦ (hFSBP.weight_pos i).ne')
    R₀ R_L (-cBar 0) (-cBar (Fin.last N)) X
  rw [hsplit, twoCompHInner_add_right, twoCompHInner_add_right, twoCompHInner_neg_right, hpen]
  linarith

/-- General discrete eigenvalue real-part bound (Section 4 & Section 6): for any FSBP operator,
nonnegative boundary wave speeds, `R₀, R_L ∈ [-1, 1]`, and standard penalties `α₀ = -cBar 0`,
`α_L = -cBar (Fin.last N)`, every discrete eigenvalue satisfies
`s.re ≤ ‖couplingBlock a b c d‖_H + (1 / 2) * ‖waveSpeedDerivBlock D cBar‖_H`. -/
theorem re_le_of_isDiscreteEigenvalue {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) {a b c d cBar : Fin (N + 1) → ℝ}
    {R₀ R_L : ℝ} (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar (Fin.last N))
    (hR₀ : R₀ ∈ Icc (-1) 1) (hR_L : R_L ∈ Icc (-1) 1) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) s) :
    s.re ≤ sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
      (1 / 2 : ℝ) * sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar) := by
  obtain ⟨W, hW_ne, heig⟩ := hs
  let U : Fin 2 × Fin (N + 1) → ℝ := fun k ↦ (W k).re
  let V : Fin 2 × Fin (N + 1) → ℝ := fun k ↦ (W k).im
  let K : ℝ := sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
    (1 / 2 : ℝ) * sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)
  have hstep : ∀ X : Fin 2 × Fin (N + 1) → ℝ,
      twoCompHInner p X
        (semiDiscreteOp p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ X) ≤
        K * sbpEnergy p X := by
    intro X
    have hid := two_mul_twoCompHInner_semiDiscreteOp_eq hFSBP a b c d cBar R₀ R_L X
    have hb0 : 0 ≤ cBar 0 * (vecLeft X 0 ^ 2 * (1 - R₀ ^ 2) +
        (vecRight X 0 - R₀ * vecLeft X 0) ^ 2) :=
      mul_nonneg hc0 (add_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hR₀.1, hR₀.2]))
        (sq_nonneg _))
    have hbL : 0 ≤ cBar (Fin.last N) * (vecRight X (Fin.last N) ^ 2 * (1 - R_L ^ 2) +
        (vecLeft X (Fin.last N) - R_L * vecRight X (Fin.last N)) ^ 2) :=
      mul_nonneg hcL (add_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hR_L.1, hR_L.2]))
        (sq_nonneg _))
    have hB : twoCompHInner p X (couplingBlock a b c d *ᵥ X) ≤
        sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) * sbpEnergy p X :=
      (le_abs_self _).trans (abs_twoCompHInner_mulVec_le p hFSBP.weight_pos _ X)
    have hM : twoCompHInner p X (waveSpeedDerivBlock D cBar *ᵥ X) ≤
        sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar) * sbpEnergy p X :=
      (le_abs_self _).trans (abs_twoCompHInner_mulVec_le p hFSBP.weight_pos _ X)
    change twoCompHInner p X _ ≤ (sbpMatrixHNorm p hFSBP.weight_pos (couplingBlock a b c d) +
      (1 / 2 : ℝ) * sbpMatrixHNorm p hFSBP.weight_pos (waveSpeedDerivBlock D cBar)) *
      sbpEnergy p X
    linarith
  have hE : s.re * sbpEnergyC p W ≤ K * sbpEnergyC p W := by
    rw [re_mul_sbpEnergyC_eq p D a b c d cBar R₀ R_L _ _ heig, sbpEnergyC_def]
    linarith [hstep U, hstep V]
  have hpos := sbpEnergyC_pos_of_ne_zero hFSBP.weight_pos hW_ne
  exact le_of_mul_le_mul_right hE hpos

private lemma twoCompHInner_couplingBlock_add_half_waveSpeedDerivBlock_le_quad {N : ℕ}
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {a b c d cBar : Fin (N + 1) → ℝ} {K : ℝ}
    (hquad : ∀ i (u v : ℝ),
      2 * (a i * u ^ 2 + (b i + c i) * (u * v) + d i * v ^ 2) +
        (-((D *ᵥ cBar) i) * u ^ 2 + (D *ᵥ cBar) i * v ^ 2) ≤ 2 * K * (u ^ 2 + v ^ 2))
    (X : Fin 2 × Fin (N + 1) → ℝ) :
    2 * twoCompHInner p X (couplingBlock a b c d *ᵥ X) +
      twoCompHInner p X (waveSpeedDerivBlock D cBar *ᵥ X) ≤ 2 * K * sbpEnergy p X := by
  have hBX : ∀ (q : Fin 2) (i : Fin (N + 1)),
      (couplingBlock a b c d *ᵥ X) (q, i) =
        if q = 0 then a i * vecLeft X i + b i * vecRight X i
        else c i * vecLeft X i + d i * vecRight X i := by
    intro q i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      couplingBlock_apply]
    fin_cases q <;> simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp),
        Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simp [vecLeft_apply, vecRight_apply]
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp),
        Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simp [vecLeft_apply, vecRight_apply]
  have hB : twoCompHInner p X (couplingBlock a b c d *ᵥ X) =
      ∑ i : Fin (N + 1), p i * (a i * vecLeft X i ^ 2 +
        (b i + c i) * (vecLeft X i * vecRight X i) + d i * vecRight X i ^ 2) := by
    rw [twoCompHInner_def, weightedInner_def, weightedInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [vecLeft_apply, vecRight_apply]
    rw [hBX 0 i, hBX 1 i]
    simp only [↓reduceIte, one_ne_zero, vecLeft_apply, vecRight_apply]
    ring
  have hM : twoCompHInner p X (waveSpeedDerivBlock D cBar *ᵥ X) =
      ∑ i : Fin (N + 1), p i * (-((D *ᵥ cBar) i) * vecLeft X i ^ 2 +
        (D *ᵥ cBar) i * vecRight X i ^ 2) := by
    rw [twoCompHInner_def, weightedInner_def, weightedInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vecLeft_waveSpeedDerivBlock_mulVec, vecRight_waveSpeedDerivBlock_mulVec]
    ring
  have hE : 2 * K * sbpEnergy p X =
      ∑ i : Fin (N + 1), p i * (2 * K * (vecLeft X i ^ 2 + vecRight X i ^ 2)) := by
    rw [sbpEnergy_def, twoCompHInner_def, weightedInner_def, weightedInner_def,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hB, hM, hE, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : 2 * (p i * (a i * vecLeft X i ^ 2 + (b i + c i) * (vecLeft X i * vecRight X i) +
      d i * vecRight X i ^ 2)) +
      p i * (-((D *ᵥ cBar) i) * vecLeft X i ^ 2 + (D *ᵥ cBar) i * vecRight X i ^ 2) =
      p i * (2 * (a i * vecLeft X i ^ 2 + (b i + c i) * (vecLeft X i * vecRight X i) +
          d i * vecRight X i ^ 2) +
        (-((D *ᵥ cBar) i) * vecLeft X i ^ 2 + (D *ᵥ cBar) i * vecRight X i ^ 2)) := by
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (hquad i (vecLeft X i) (vecRight X i)) (hp i).le

/-- Quadratic-form discrete eigenvalue real-part bound: if at every node `i` and for all
`(u, v) : ℝ × ℝ`, `2 * (a i * u^2 + (b i + c i) * (u * v) + d i * v^2) +
(-((D *ᵥ cBar) i) * u^2 + (D *ᵥ cBar) i * v^2) ≤ 2 * K * (u^2 + v^2)`, then every discrete
eigenvalue with standard penalties and `R₀, R_L ∈ [-1, 1]` satisfies `s.re ≤ K`. -/
theorem re_le_of_isDiscreteEigenvalue_quad {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) {a b c d cBar : Fin (N + 1) → ℝ}
    {R₀ R_L : ℝ} (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar (Fin.last N))
    (hR₀ : R₀ ∈ Icc (-1) 1) (hR_L : R_L ∈ Icc (-1) 1) {K : ℝ}
    (hquad : ∀ i (u v : ℝ),
      2 * (a i * u ^ 2 + (b i + c i) * (u * v) + d i * v ^ 2) +
        (-((D *ᵥ cBar) i) * u ^ 2 + (D *ᵥ cBar) i * v ^ 2) ≤ 2 * K * (u ^ 2 + v ^ 2))
    {s : ℂ}
    (hs : IsDiscreteEigenvalue p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) s) :
    s.re ≤ K := by
  obtain ⟨W, hW_ne, heig⟩ := hs
  let U : Fin 2 × Fin (N + 1) → ℝ := fun k ↦ (W k).re
  let V : Fin 2 × Fin (N + 1) → ℝ := fun k ↦ (W k).im
  have hstep : ∀ X : Fin 2 × Fin (N + 1) → ℝ,
      twoCompHInner p X
        (semiDiscreteOp p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) *ᵥ X) ≤
        K * sbpEnergy p X := by
    intro X
    have hid := two_mul_twoCompHInner_semiDiscreteOp_eq hFSBP a b c d cBar R₀ R_L X
    have hb0 : 0 ≤ cBar 0 * (vecLeft X 0 ^ 2 * (1 - R₀ ^ 2) +
        (vecRight X 0 - R₀ * vecLeft X 0) ^ 2) :=
      mul_nonneg hc0 (add_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hR₀.1, hR₀.2]))
        (sq_nonneg _))
    have hbL : 0 ≤ cBar (Fin.last N) * (vecRight X (Fin.last N) ^ 2 * (1 - R_L ^ 2) +
        (vecLeft X (Fin.last N) - R_L * vecRight X (Fin.last N)) ^ 2) :=
      mul_nonneg hcL (add_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hR_L.1, hR_L.2]))
        (sq_nonneg _))
    have hBM := twoCompHInner_couplingBlock_add_half_waveSpeedDerivBlock_le_quad
      hFSBP.weight_pos D hquad X
    linarith
  have hE : s.re * sbpEnergyC p W ≤ K * sbpEnergyC p W := by
    rw [re_mul_sbpEnergyC_eq p D a b c d cBar R₀ R_L _ _ heig, sbpEnergyC_def]
    linarith [hstep U, hstep V]
  have hpos := sbpEnergyC_pos_of_ne_zero hFSBP.weight_pos hW_ne
  exact le_of_mul_le_mul_right hE hpos

/-- Sharp discrete eigenvalue real-part bound for skew-symmetric or diagonal coupling
(`∀ i, b i + c i = 0`): if `a i - (1/2)*(D *ᵥ cBar) i ≤ K` and
`d i + (1/2)*(D *ᵥ cBar) i ≤ K` at every node `i`, then `s.re ≤ K`. Applies to Table 1 Cases
`1a`, `1b`, `2a`, `3a`, `3b`, and `4a`. -/
theorem re_le_of_isDiscreteEigenvalue_skew {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) {a b c d cBar : Fin (N + 1) → ℝ}
    {R₀ R_L : ℝ} (hc0 : 0 ≤ cBar 0) (hcL : 0 ≤ cBar (Fin.last N))
    (hR₀ : R₀ ∈ Icc (-1) 1) (hR_L : R_L ∈ Icc (-1) 1) {K : ℝ}
    (hskew : ∀ i, b i + c i = 0)
    (hdiag : ∀ i, a i - (1 / 2 : ℝ) * (D *ᵥ cBar) i ≤ K ∧
      d i + (1 / 2 : ℝ) * (D *ᵥ cBar) i ≤ K) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D a b c d cBar R₀ R_L (-cBar 0) (-cBar (Fin.last N)) s) :
    s.re ≤ K := by
  refine re_le_of_isDiscreteEigenvalue_quad hFSBP hc0 hcL hR₀ hR_L (fun i u v ↦ ?_) hs
  obtain ⟨ha, hd⟩ := hdiag i
  rw [hskew i, zero_mul, add_zero]
  have hu : (2 * a i - (D *ᵥ cBar) i) * u ^ 2 ≤ 2 * K * u ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
  have hv : (2 * d i + (D *ᵥ cBar) i) * v ^ 2 ≤ 2 * K * v ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v)
  linarith

end DiscreteEigenvalueBounds

end Papers.arxiv_2412_05399
