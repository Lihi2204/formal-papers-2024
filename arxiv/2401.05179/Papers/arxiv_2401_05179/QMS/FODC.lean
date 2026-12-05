module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.OperatorMean.Basic
public import Papers.arxiv_2401_05179.QMS.Semigroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

/-!
# Hilbert $C^*$-Bimodules, First-Order Differential Calculi, and Twisted Modular Groups

Formalizes finite-dimensional Hilbert $C^*$-bimodules over $M_n(\mathbb{C})$, the GNS Hilbert
space `GNSBimodule`, the specification `FirstOrderDiffCalc` of a first-order differential calculus,
the analytic extension $V_z$ and twisted modular group $V_z^\rho$, positivity of $V_{-i}^\rho$, and
weighted norms $\langle \cdot, \cdot \rangle_{\Lambda, \rho}$ (with existence and uniqueness proved
in `Papers.arxiv_2401_05179.QMS.FODCProp`).

## Main declarations

- `HilbertCStarBimodule`: finite-dimensional Hilbert $C^*$-bimodule over $M_n(\mathbb{C})$.
- `GNSBimodule`, `gnsBimoduleInner`: Hilbert space on a Hilbert $C^*$-bimodule equipped with the
  GNS inner product $\tau((\xi \mid \eta)\sigma)$.
- `FirstOrderDiffCalc`: first-order differential calculus quadruple
  $(F, (V_t), \mathcal{J}, \partial)$ for a GNS-symmetric QMS generator $\mathcal{L}$.
- `analyticExtension`, `twistedV`, `gnsBimoduleInner_twistedV_negI`, `weightedInner`,
  `weightedNormSq`: complex analytic extension $V_z$, twisted group $V_z^\rho$, positivity of
  $V_{-i}^\rho$, and operator-mean weighted inner products
  $\langle \xi, \eta \rangle_{\Lambda, \rho}$.

## Source correspondence

Formalizes `Draft_2024_01_09_f.tex`, Section 3 (lines 952–1018),
setting up `FirstOrderDiffCalc` (`prop:fodc` definition) and proving the twisted modular group
lemma.

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section Bimodule

/-- A finite-dimensional Hilbert $C^*$-bimodule over $M_n(\mathbb{C})$: a `ℂ`-linear bimodule
carrier `F` with left and right `Matrix ι ι ℂ` actions, compatibility with scalar multiplication,
and a sesquilinear $M_n(\mathbb{C})$-valued inner product satisfying $(\xi \mid A \eta B) =
(A^\ast \xi \mid \eta) B$, $(\xi \mid \xi) \ge 0$, and definiteness $(\xi \mid \xi) = 0 \iff
\xi = 0$. -/
class HilbertCStarBimodule (ι : outParam Type*) [Fintype ι] [DecidableEq ι] (F : Type*)
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] where
  /-- Left action of `Matrix ι ι ℂ` on `F`. -/
  leftAct : Matrix ι ι ℂ → F → F
  /-- Right action of `Matrix ι ι ℂ` on `F`. -/
  rightAct : F → Matrix ι ι ℂ → F
  leftAct_add_left : ∀ A₁ A₂ ξ, leftAct (A₁ + A₂) ξ = leftAct A₁ ξ + leftAct A₂ ξ
  leftAct_add_right : ∀ A ξ η, leftAct A (ξ + η) = leftAct A ξ + leftAct A η
  leftAct_one : ∀ ξ, leftAct 1 ξ = ξ
  leftAct_mul : ∀ A₁ A₂ ξ, leftAct (A₁ * A₂) ξ = leftAct A₁ (leftAct A₂ ξ)
  leftAct_smul_left : ∀ (c : ℂ) A ξ, leftAct (c • A) ξ = c • leftAct A ξ
  leftAct_smul_right : ∀ A (c : ℂ) ξ, leftAct A (c • ξ) = c • leftAct A ξ
  rightAct_add_left : ∀ ξ η B, rightAct (ξ + η) B = rightAct ξ B + rightAct η B
  rightAct_add_right : ∀ ξ B₁ B₂, rightAct ξ (B₁ + B₂) = rightAct ξ B₁ + rightAct ξ B₂
  rightAct_one : ∀ ξ, rightAct ξ 1 = ξ
  rightAct_mul : ∀ ξ B₁ B₂, rightAct ξ (B₁ * B₂) = rightAct (rightAct ξ B₁) B₂
  rightAct_smul_left : ∀ (c : ℂ) ξ B, rightAct (c • ξ) B = c • rightAct ξ B
  rightAct_smul_right : ∀ ξ (c : ℂ) B, rightAct ξ (c • B) = c • rightAct ξ B
  bimod_assoc : ∀ A ξ B, rightAct (leftAct A ξ) B = leftAct A (rightAct ξ B)
  /-- Sesquilinear $M_n(\mathbb{C})$-valued inner product on `F`. -/
  modInner : F → F → Matrix ι ι ℂ
  modInner_add_left : ∀ ξ₁ ξ₂ η, modInner (ξ₁ + ξ₂) η = modInner ξ₁ η + modInner ξ₂ η
  modInner_add_right : ∀ ξ η₁ η₂, modInner ξ (η₁ + η₂) = modInner ξ η₁ + modInner ξ η₂
  modInner_smul_left : ∀ (c : ℂ) ξ η, modInner (c • ξ) η = star c • modInner ξ η
  modInner_smul_right : ∀ (c : ℂ) ξ η, modInner ξ (c • η) = c • modInner ξ η
  modInner_bimod : ∀ ξ A η B,
    modInner ξ (rightAct (leftAct A η) B) = modInner (leftAct Aᴴ ξ) η * B
  modInner_self_posSemidef : ∀ ξ, (modInner ξ ξ).PosSemidef
  modInner_self_eq_zero_iff : ∀ ξ, modInner ξ ξ = 0 ↔ ξ = 0

section BimoduleLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [HilbertCStarBimodule ι F]

@[simp] lemma leftAct_zero_left (ξ : F) :
    HilbertCStarBimodule.leftAct (0 : Matrix ι ι ℂ) ξ = 0 := by
  have h := HilbertCStarBimodule.leftAct_smul_left (0 : ℂ) (1 : Matrix ι ι ℂ) ξ
  simpa using h

@[simp] lemma leftAct_zero_right (A : Matrix ι ι ℂ) :
    HilbertCStarBimodule.leftAct A (0 : F) = 0 := by
  have h := HilbertCStarBimodule.leftAct_smul_right A (0 : ℂ) (0 : F)
  simpa using h

@[simp] lemma rightAct_zero_left (B : Matrix ι ι ℂ) :
    HilbertCStarBimodule.rightAct (0 : F) B = 0 := by
  have h := HilbertCStarBimodule.rightAct_smul_left (0 : ℂ) (0 : F) B
  simpa using h

@[simp] lemma rightAct_zero_right (ξ : F) :
    HilbertCStarBimodule.rightAct ξ (0 : Matrix ι ι ℂ) = 0 := by
  have h := HilbertCStarBimodule.rightAct_smul_right ξ (0 : ℂ) (1 : Matrix ι ι ℂ)
  simpa using h

@[simp] lemma modInner_zero_left (η : F) :
    HilbertCStarBimodule.modInner (0 : F) η = (0 : Matrix ι ι ℂ) := by
  have h := HilbertCStarBimodule.modInner_smul_left (0 : ℂ) (0 : F) η
  simpa using h

@[simp] lemma modInner_zero_right (ξ : F) :
    HilbertCStarBimodule.modInner ξ (0 : F) = (0 : Matrix ι ι ℂ) := by
  have h := HilbertCStarBimodule.modInner_smul_right (0 : ℂ) ξ (0 : F)
  simpa using h

lemma modInner_neg_left (ξ η : F) :
    HilbertCStarBimodule.modInner (-ξ) η = -HilbertCStarBimodule.modInner ξ η := by
  have h := HilbertCStarBimodule.modInner_smul_left (-1 : ℂ) ξ η
  simpa using h

lemma modInner_neg_right (ξ η : F) :
    HilbertCStarBimodule.modInner ξ (-η) = -HilbertCStarBimodule.modInner ξ η := by
  have h := HilbertCStarBimodule.modInner_smul_right (-1 : ℂ) ξ η
  simpa using h

lemma modInner_sub_left (ξ₁ ξ₂ η : F) :
    HilbertCStarBimodule.modInner (ξ₁ - ξ₂) η =
      HilbertCStarBimodule.modInner ξ₁ η - HilbertCStarBimodule.modInner ξ₂ η := by
  rw [sub_eq_add_neg, HilbertCStarBimodule.modInner_add_left, modInner_neg_left, sub_eq_add_neg]

lemma modInner_sub_right (ξ η₁ η₂ : F) :
    HilbertCStarBimodule.modInner ξ (η₁ - η₂) =
      HilbertCStarBimodule.modInner ξ η₁ - HilbertCStarBimodule.modInner ξ η₂ := by
  rw [sub_eq_add_neg, HilbertCStarBimodule.modInner_add_right, modInner_neg_right, sub_eq_add_neg]

lemma modInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → F) (η : F) :
    HilbertCStarBimodule.modInner (∑ k ∈ s, f k) η =
      ∑ k ∈ s, HilbertCStarBimodule.modInner (f k) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HilbertCStarBimodule.modInner_add_left, ih]

lemma modInner_sum_right {κ : Type*} (s : Finset κ) (ξ : F) (g : κ → F) :
    HilbertCStarBimodule.modInner ξ (∑ k ∈ s, g k) =
      ∑ k ∈ s, HilbertCStarBimodule.modInner ξ (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HilbertCStarBimodule.modInner_add_right, ih]

lemma leftAct_sum_left {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) (ξ : F) :
    HilbertCStarBimodule.leftAct (∑ k ∈ s, f k) ξ =
      ∑ k ∈ s, HilbertCStarBimodule.leftAct (f k) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HilbertCStarBimodule.leftAct_add_left, ih]

lemma leftAct_sum_right {κ : Type*} (s : Finset κ) (A : Matrix ι ι ℂ) (g : κ → F) :
    HilbertCStarBimodule.leftAct A (∑ k ∈ s, g k) =
      ∑ k ∈ s, HilbertCStarBimodule.leftAct A (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HilbertCStarBimodule.leftAct_add_right, ih]

lemma rightAct_sum_left {κ : Type*} (s : Finset κ) (f : κ → F) (B : Matrix ι ι ℂ) :
    HilbertCStarBimodule.rightAct (∑ k ∈ s, f k) B =
      ∑ k ∈ s, HilbertCStarBimodule.rightAct (f k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HilbertCStarBimodule.rightAct_add_left, ih]

lemma rightAct_sum_right {κ : Type*} (s : Finset κ) (ξ : F) (g : κ → Matrix ι ι ℂ) :
    HilbertCStarBimodule.rightAct ξ (∑ k ∈ s, g k) =
      ∑ k ∈ s, HilbertCStarBimodule.rightAct ξ (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HilbertCStarBimodule.rightAct_add_right, ih]

lemma modInner_leftAct_right (ξ : F) (A : Matrix ι ι ℂ) (η : F) :
    HilbertCStarBimodule.modInner ξ (HilbertCStarBimodule.leftAct A η) =
      HilbertCStarBimodule.modInner (HilbertCStarBimodule.leftAct Aᴴ ξ) η := by
  have h := HilbertCStarBimodule.modInner_bimod ξ A η 1
  simpa [HilbertCStarBimodule.rightAct_one] using h

lemma modInner_rightAct_right (ξ η : F) (B : Matrix ι ι ℂ) :
    HilbertCStarBimodule.modInner ξ (HilbertCStarBimodule.rightAct η B) =
      HilbertCStarBimodule.modInner ξ η * B := by
  have h := HilbertCStarBimodule.modInner_bimod ξ 1 η B
  simpa [HilbertCStarBimodule.leftAct_one] using h

lemma modInner_conjTranspose (ξ η : F) :
    (HilbertCStarBimodule.modInner ξ η)ᴴ = HilbertCStarBimodule.modInner η ξ := by
  have hHerm : ∀ ζ : F, (HilbertCStarBimodule.modInner ζ ζ).IsHermitian := fun ζ ↦
    (HilbertCStarBimodule.modInner_self_posSemidef ζ).isHermitian
  have h1 : (HilbertCStarBimodule.modInner (ξ + η) (ξ + η))ᴴ =
      HilbertCStarBimodule.modInner (ξ + η) (ξ + η) := (hHerm (ξ + η)).eq
  have h2 : (HilbertCStarBimodule.modInner (ξ + Complex.I • η) (ξ + Complex.I • η))ᴴ =
      HilbertCStarBimodule.modInner (ξ + Complex.I • η) (ξ + Complex.I • η) :=
    (hHerm (ξ + Complex.I • η)).eq
  simp only [HilbertCStarBimodule.modInner_add_left, HilbertCStarBimodule.modInner_add_right,
    HilbertCStarBimodule.modInner_smul_left, HilbertCStarBimodule.modInner_smul_right,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (hHerm ξ).eq, (hHerm η).eq,
    Complex.star_def, Complex.conj_I, map_neg, neg_neg] at h1 h2
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    RCLike.star_def] at e1 e2
  have h2I : (2 * Complex.I) * (starRingEnd ℂ) (HilbertCStarBimodule.modInner ξ η j i) =
      (2 * Complex.I) * HilbertCStarBimodule.modInner η ξ i j := by
    linear_combination Complex.I * e1 - e2
  exact mul_left_cancel₀ (by norm_num [Complex.I_ne_zero]) h2I

lemma modInner_rightAct_left (ξ : F) (A : Matrix ι ι ℂ) (η : F) :
    HilbertCStarBimodule.modInner (HilbertCStarBimodule.rightAct ξ A) η =
      Aᴴ * HilbertCStarBimodule.modInner ξ η := by
  rw [← modInner_conjTranspose η _, modInner_rightAct_right, Matrix.conjTranspose_mul,
    modInner_conjTranspose]

lemma modInner_leftAct_left (A : Matrix ι ι ℂ) (ξ η : F) :
    HilbertCStarBimodule.modInner (HilbertCStarBimodule.leftAct A ξ) η =
      HilbertCStarBimodule.modInner ξ (HilbertCStarBimodule.leftAct Aᴴ η) := by
  have h := modInner_leftAct_right ξ Aᴴ η
  simpa using h.symm

end BimoduleLemmas

section GNSInnerSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Type synonym on a Hilbert $C^*$-bimodule `F` carrying the GNS Hilbert space structure
$\langle \xi, \eta \rangle_\sigma = \tau((\xi \mid \eta)\sigma)$ for a positive definite matrix
`σ`. -/
structure GNSBimodule (F : Type*) {σ : Matrix ι ι ℂ} (_hσ : σ.PosDef) where
  /-- The underlying element of `F`. -/
  toVal : F

omit [Fintype ι] [DecidableEq ι] in
@[ext] lemma GNSBimodule.ext {F : Type*} {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
    {ξ η : GNSBimodule F hσ} (h : ξ.toVal = η.toVal) : ξ = η := by
  cases ξ; cases η; simp_all

/-- The GNS scalar inner product $\tau((\xi \mid \eta)\sigma)$ on a Hilbert $C^*$-bimodule `F`. -/
noncomputable def gnsBimoduleInner {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [HilbertCStarBimodule ι F] (σ : Matrix ι ι ℂ) (ξ η : F) : ℂ :=
  normTrace (HilbertCStarBimodule.modInner ξ η * σ)

lemma gnsBimoduleInner_def {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [HilbertCStarBimodule ι F] (σ : Matrix ι ι ℂ) (ξ η : F) :
    gnsBimoduleInner σ ξ η = normTrace (HilbertCStarBimodule.modInner ξ η * σ) := rfl

lemma gnsBimoduleInner_conj_symm {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [HilbertCStarBimodule ι F] {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (ξ η : F) : star (gnsBimoduleInner σ ξ η) = gnsBimoduleInner σ η ξ := by
  rw [gnsBimoduleInner_def, ← normTrace_conjTranspose, Matrix.conjTranspose_mul,
    modInner_conjTranspose, hσ.eq, normTrace_mul_comm σ _]; rfl

lemma gnsBimoduleInner_self_nonneg {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [HilbertCStarBimodule ι F] {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (ξ : F) : 0 ≤ gnsBimoduleInner σ ξ ξ := by
  rw [gnsBimoduleInner_def, normTrace_mul_comm _ σ]
  exact normTrace_posSemidef_mul_posSemidef_nonneg hσ
    (HilbertCStarBimodule.modInner_self_posSemidef ξ)

lemma gnsBimoduleInner_self_eq_zero_iff [Nonempty ι] {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [HilbertCStarBimodule ι F] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (ξ : F) : gnsBimoduleInner σ ξ ξ = 0 ↔ ξ = 0 := by
  rw [gnsBimoduleInner_def, normTrace_posSemidef_mul_posDef_eq_zero_iff
    (HilbertCStarBimodule.modInner_self_posSemidef ξ) hσ,
    HilbertCStarBimodule.modInner_self_eq_zero_iff]

section GNSInstances

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [HilbertCStarBimodule ι F] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)

instance : AddCommGroup (GNSBimodule F hσ) where
  zero := ⟨0⟩
  add x y := ⟨x.toVal + y.toVal⟩
  neg x := ⟨-x.toVal⟩
  sub x y := ⟨x.toVal - y.toVal⟩
  nsmul n x := ⟨n • x.toVal⟩
  zsmul n x := ⟨n • x.toVal⟩
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg GNSBimodule.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg GNSBimodule.mk (zero_add _)
  add_zero x := by cases x; exact congrArg GNSBimodule.mk (add_zero _)
  nsmul_zero x := by cases x; exact congrArg GNSBimodule.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg GNSBimodule.mk (succ_nsmul _ _)
  zsmul_zero' x := by cases x; exact congrArg GNSBimodule.mk (zero_zsmul _)
  zsmul_succ' n x := by
    cases x; refine congrArg GNSBimodule.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    cases x; refine congrArg GNSBimodule.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm x y := by cases x; cases y; exact congrArg GNSBimodule.mk (add_comm _ _)
  sub_eq_add_neg x y := by
    cases x; cases y; exact congrArg GNSBimodule.mk (sub_eq_add_neg _ _)
  neg_add_cancel x := by cases x; exact congrArg GNSBimodule.mk (neg_add_cancel _)

instance : Module ℂ (GNSBimodule F hσ) where
  smul c x := ⟨c • x.toVal⟩
  one_smul x := by cases x; exact congrArg GNSBimodule.mk (one_smul _ _)
  mul_smul a b x := by cases x; exact congrArg GNSBimodule.mk (mul_smul _ _ _)
  smul_zero a := congrArg GNSBimodule.mk (smul_zero a)
  smul_add a x y := by cases x; cases y; exact congrArg GNSBimodule.mk (smul_add _ _ _)
  add_smul a b x := by cases x; exact congrArg GNSBimodule.mk (add_smul _ _ _)
  zero_smul x := by cases x; exact congrArg GNSBimodule.mk (zero_smul ℂ _)

/-- Inner product space core on `GNSBimodule F hσ` given by `gnsBimoduleInner σ`. -/
@[instance_reducible]
noncomputable def gnsCore [Nonempty ι] : InnerProductSpace.Core ℂ (GNSBimodule F hσ) where
  inner ξ η := gnsBimoduleInner σ ξ.toVal η.toVal
  conj_inner_symm ξ η := gnsBimoduleInner_conj_symm hσ.isHermitian η.toVal ξ.toVal
  re_inner_nonneg ξ :=
    (Complex.nonneg_iff.mp (gnsBimoduleInner_self_nonneg hσ.posSemidef ξ.toVal)).1
  definite ξ h := GNSBimodule.ext ((gnsBimoduleInner_self_eq_zero_iff hσ ξ.toVal).mp h)
  add_left ξ₁ ξ₂ η := by
    change gnsBimoduleInner σ (ξ₁.toVal + ξ₂.toVal) η.toVal = _
    simp [gnsBimoduleInner_def, HilbertCStarBimodule.modInner_add_left, add_mul]
  smul_left ξ η c := by
    change gnsBimoduleInner σ (c • ξ.toVal) η.toVal = _
    simp [gnsBimoduleInner_def, HilbertCStarBimodule.modInner_smul_left]

noncomputable instance [Nonempty ι] : NormedAddCommGroup (GNSBimodule F hσ) :=
  (gnsCore (F := F) hσ).toNormedAddCommGroup

noncomputable instance [Nonempty ι] : InnerProductSpace ℂ (GNSBimodule F hσ) :=
  InnerProductSpace.ofCore (gnsCore (F := F) hσ).toCore

end GNSInstances

/-- Identity `ℂ`-linear equivalence `F ≃ₗ[ℂ] GNSBimodule F hσ`. -/
def toGNSBimodule (F : Type*) [AddCommGroup F] [Module ℂ F]
    {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) : F ≃ₗ[ℂ] GNSBimodule F hσ where
  toFun := GNSBimodule.mk
  invFun := GNSBimodule.toVal
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    FiniteDimensional ℂ (GNSBimodule F hσ) :=
  (toGNSBimodule F hσ).finiteDimensional

@[simp] lemma gnsBimodule_inner_eq [Nonempty ι] {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [HilbertCStarBimodule ι F] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (ξ η : F) :
    ⟪toGNSBimodule F hσ ξ, toGNSBimodule F hσ η⟫_ℂ = gnsBimoduleInner σ ξ η := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma gnsBimodule_toVal_add {F : Type*} [AddCommGroup F]
    {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (x y : GNSBimodule F hσ) : (x + y).toVal = x.toVal + y.toVal := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma gnsBimodule_toVal_smul {F : Type*} [AddCommGroup F] [Module ℂ F]
    {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (c : ℂ) (x : GNSBimodule F hσ) : (c • x).toVal = c • x.toVal := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma toGNSBimodule_symm_mk {F : Type*} [AddCommGroup F] [Module ℂ F]
    {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (ξ : F) : (toGNSBimodule F hσ).symm ⟨ξ⟩ = ξ := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma toGNSBimodule_apply {F : Type*} [AddCommGroup F] [Module ℂ F]
    {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (ξ : F) : toGNSBimodule F hσ ξ = ⟨ξ⟩ := rfl

end GNSInnerSpace

end Bimodule

section FirstOrderDiffCalc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A first-order differential calculus for a GNS-symmetric QMS generator `L` with respect to
`σ`: a finite-dimensional Hilbert $C^*$-bimodule `F` together with a strongly continuous unitary
(isometric) 1-parameter group $(V_t)_{t \in \mathbb{R}}$ on `GNSBimodule F hσ`, an anti-linear
involution/conjugation $\mathcal{J} : F \to F$, and a derivation $\partial : M_n(\mathbb{C}) \to F$
satisfying conditions (a)–(h) of `prop:fodc`. -/
structure FirstOrderDiffCalc [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) where
  /-- Underlying bimodule carrier `F`. -/
  F : Type*
  /-- Additive commutative group structure on `F`. -/
  [addCommGroup : AddCommGroup F]
  /-- Complex vector space structure on `F`. -/
  [moduleC : Module ℂ F]
  [finiteDim : FiniteDimensional ℂ F]
  /-- Hilbert $C^*$-bimodule structure on `F` over $M_n(\mathbb{C})$. -/
  [bimodule : HilbertCStarBimodule ι F]
  /-- Strongly continuous unitary 1-parameter group $(V_t)_{t \in \mathbb{R}}$ on `F`. -/
  V : ℝ → (F →ₗ[ℂ] F)
  V_zero : V 0 = LinearMap.id
  V_add : ∀ s t : ℝ, V (s + t) = (V s).comp (V t)
  V_continuous : ∀ ξ : F, Continuous (fun t : ℝ ↦ toGNSBimodule F hσ (V t ξ))
  V_isometry : ∀ (t : ℝ) (ξ η : F),
    gnsBimoduleInner σ (V t ξ) (V t η) = gnsBimoduleInner σ ξ η
  V_bimod : ∀ (t : ℝ) (A : Matrix ι ι ℂ) (ξ : F) (B : Matrix ι ι ℂ),
    V t (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B) =
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (Complex.I * t) A) (V t ξ))
        (modularPower σ (Complex.I * t) B)
  /-- Anti-linear conjugation $\mathcal{J} : F \to F$. -/
  J : F →ₛₗ[starRingEnd ℂ] F
  J_bimod : ∀ (A : Matrix ι ι ℂ) (ξ : F) (B : Matrix ι ι ℂ),
    J (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B) =
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (1 / 2) Bᴴ) (J ξ))
        (modularPower σ (1 / 2) Aᴴ)
  J_inner : ∀ ξ η : F,
    gnsBimoduleInner σ (J ξ) (J η) = gnsBimoduleInner σ η ξ
  J_comm_V : ∀ (t : ℝ) (ξ : F), J (V t ξ) = V t (J ξ)
  /-- Derivation $\partial : M_n(\mathbb{C}) \to F$. -/
  partialMap : Matrix ι ι ℂ →ₗ[ℂ] F
  partialMap_mul : ∀ A B : Matrix ι ι ℂ,
    partialMap (A * B) =
      HilbertCStarBimodule.leftAct A (partialMap B) +
        HilbertCStarBimodule.rightAct (partialMap A) B
  partialMap_modular : ∀ (t : ℝ) (A : Matrix ι ι ℂ),
    partialMap (modularPower σ (Complex.I * t) A) = V t (partialMap A)
  partialMap_J : ∀ A : Matrix ι ι ℂ,
    partialMap (modularPower σ (1 / 2) Aᴴ) = J (partialMap A)
  span_eq_top :
    Submodule.span ℂ {ξ : F | ∃ A B : Matrix ι ι ℂ,
      ξ = HilbertCStarBimodule.rightAct (partialMap A) B} = ⊤
  modInner_partialMap : ∀ A B : Matrix ι ι ℂ,
    HilbertCStarBimodule.modInner (partialMap A) (partialMap B) = carreDuChamp L A B

section TwistedModularAndWeightedNorm

private lemma continuous_clm_of_pointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : ℝ → (E →L[ℂ] E)}
    (hcont : ∀ x : E, Continuous (fun t : ℝ ↦ V t x)) : Continuous V := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let b := Module.finBasis ℂ E
  let d := Module.finrank ℂ E
  let ψ : (E →L[ℂ] E) →ₗ[ℂ] (Fin d → E) :=
    { toFun := fun T i ↦ T (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ψ := fun S T h ↦ ContinuousLinearMap.ext fun x ↦ by
    have h1 : S.toLinearMap = T.toLinearMap := b.ext fun i ↦ congrFun h i
    exact congrArg (fun f : E →ₗ[ℂ] E ↦ f x) h1
  let e : (E →L[ℂ] E) ≃ₗ[ℂ] LinearMap.range ψ := LinearEquiv.ofInjective ψ hinj
  let he := e.toContinuousLinearEquiv
  have hcomp : Continuous (fun t ↦ he (V t)) :=
    Continuous.subtype_mk (continuous_pi fun i ↦ hcont (b i)) _
  have h2 : (fun t ↦ he.symm (he (V t))) = V := funext fun t ↦ he.symm_apply_apply (V t)
  rw [← h2]; exact he.symm.continuous.comp hcomp

private lemma exists_generator_of_continuous_group {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : ℝ → (E →L[ℂ] E)}
    (hV0 : V 0 = 1) (hVadd : ∀ s t : ℝ, V (s + t) = (V s).comp (V t))
    (hVcont : ∀ x : E, Continuous (fun t : ℝ ↦ V t x)) :
    ∃ G : E →L[ℂ] E, ∀ t : ℝ, V t = NormedSpace.exp (t • G) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hcont : Continuous V := continuous_clm_of_pointwise hVcont
  have htend0 : Filter.Tendsto (fun δ : ℝ ↦ δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : E →L[ℂ] E)) := by
    have hderiv : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V s) (V 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
        (Continuous.stronglyMeasurableAtFilter hcont _ _) hcont.continuousAt
    rw [hV0] at hderiv
    have hsl := hderiv.tendsto_slope.mono_left
      (nhdsWithin_mono 0 fun _ (h : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt h)
    refine hsl.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)
    simp [slope_def_module]
  have hev_unit : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖(1 : E →L[ℂ] E) - δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s‖ < 1 := by
    have hlim : Filter.Tendsto (fun δ : ℝ ↦ ‖(1 : E →L[ℂ] E) - δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsub : Filter.Tendsto (fun δ : ℝ ↦ (1 : E →L[ℂ] E) - δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 1)) :=
        tendsto_const_nhds.sub htend0
      simpa using hsub.norm
    exact hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_lt, hδ_pos⟩ := (hev_unit.and self_mem_nhdsWithin).exists
  let M : E →L[ℂ] E := δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s
  have hM_unit : IsUnit M := by
    have hu := (Units.oneSub (1 - M) hδ_lt).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at hu
  obtain ⟨uM, huM⟩ := hM_unit
  let Minv : E →L[ℂ] E := ↑uM⁻¹
  have hM_mul_Minv : M * Minv = 1 := by simp [Minv, ← huM]
  have hMinv_mul_M : Minv * M = 1 := by simp [Minv, ← huM]
  have hVM : ∀ t : ℝ, V t * M = δ⁻¹ • ∫ u in t..(t + δ), V u := fun t ↦ by
    have hmul : V t * (δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s) = δ⁻¹ • (V t * ∫ s in (0 : ℝ)..δ, V s) := by
      let _ : NormedAlgebra ℝ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℝ ℂ _
      exact Algebra.mul_smul_comm _ _ _
    have hint : V t * ∫ s in (0 : ℝ)..δ, V s = ∫ s in (0 : ℝ)..δ, V t * V s := by
      let Lmul : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
        (ContinuousLinearMap.compL ℂ E E E (V t)).restrictScalars ℝ
      exact (Lmul.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 δ)).symm
    have hcomp : ∫ s in (0 : ℝ)..δ, V t * V s = ∫ s in (0 : ℝ)..δ, V (t + s) :=
      intervalIntegral.integral_congr fun s _ ↦ (hVadd t s).symm
    have hshift : ∫ s in (0 : ℝ)..δ, V (t + s) = ∫ u in t..(t + δ), V u := by
      rw [intervalIntegral.integral_comp_add_left V t, add_zero]
    rw [show M = δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s from rfl, hmul, hint, hcomp, hshift]
  have hderiv_VM : ∀ t : ℝ, HasDerivAt (fun s ↦ V s * M) (δ⁻¹ • (V (t + δ) - V t)) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..(s + δ), V u) (V (t + δ)) t := by
      have hid : HasDerivAt (fun s : ℝ ↦ s + δ) 1 t := (hasDerivAt_id t).add_const δ
      have hi := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (t + δ))
        (Continuous.stronglyMeasurableAtFilter hcont _ _) hcont.continuousAt
      have hc := (hi.hasFDerivAt.comp t hid.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using hc
    have h2 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, V u) (V t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (Continuous.stronglyMeasurableAtFilter hcont _ _) hcont.continuousAt
    have h3 : ∀ s : ℝ, ∫ u in s..(s + δ), V u =
        (∫ u in (0 : ℝ)..(s + δ), V u) - ∫ u in (0 : ℝ)..s, V u := fun s ↦ by
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (hcont.intervalIntegrable 0 s)
        (hcont.intervalIntegrable s (s + δ))
      exact eq_sub_of_add_eq' hi
    have hfun : (fun s ↦ V s * M) =
        ((δ⁻¹ • fun s ↦ ∫ u in (0 : ℝ)..(s + δ), V u) - δ⁻¹ • fun s ↦ ∫ u in (0 : ℝ)..s, V u) :=
      funext fun s ↦ by simp [hVM s, h3 s, smul_sub]
    rw [hfun]; simpa [smul_sub] using (h1.sub h2).const_smul δ⁻¹
  let G : E →L[ℂ] E := δ⁻¹ • (V δ - 1) * Minv
  have hderiv_V : ∀ t : ℝ, HasDerivAt V (G * V t) t := fun t ↦ by
    have hR : HasDerivAt (fun s ↦ (V s * M) * Minv) ((δ⁻¹ • (V (t + δ) - V t)) * Minv) t := by
      let Rmul : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
        ((ContinuousLinearMap.compL ℂ E E E).flip Minv).restrictScalars ℝ
      exact Rmul.hasFDerivAt.comp_hasDerivAt t (hderiv_VM t)
    have h_eq : (fun s ↦ (V s * M) * Minv) = V := by ext s x; simp [mul_assoc, hM_mul_Minv]
    have h_val : (δ⁻¹ • (V (t + δ) - V t)) * Minv = G * V t := by
      have hcomm : V (t + δ) - V t = (V δ - 1) * V t := by
        rw [add_comm t δ, hVadd δ t, sub_mul, one_mul]; rfl
      have hV_comm : V t * (V δ - 1) = (V δ - 1) * V t := by
        rw [mul_sub, sub_mul, mul_one, one_mul]
        change (V t).comp (V δ) - V t = (V δ).comp (V t) - V t
        rw [← hVadd t δ, ← hVadd δ t, add_comm]
      have hM_comm : V t * M = M * V t := by
        have hint : V t * ∫ s in (0 : ℝ)..δ, V s = (∫ s in (0 : ℝ)..δ, V s) * V t := by
          let Lmul : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
            (ContinuousLinearMap.compL ℂ E E E (V t)).restrictScalars ℝ
          let Rmul : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
            ((ContinuousLinearMap.compL ℂ E E E).flip (V t)).restrictScalars ℝ
          change Lmul (∫ s in (0 : ℝ)..δ, V s) = Rmul (∫ s in (0 : ℝ)..δ, V s)
          rw [← Lmul.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 δ),
            ← Rmul.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 δ)]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            change (V t).comp (V s) = (V s).comp (V t)
            rw [← hVadd t s, ← hVadd s t, add_comm]
        let _ : NormedAlgebra ℝ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℝ ℂ _
        rw [show M = δ⁻¹ • ∫ s in (0 : ℝ)..δ, V s from rfl, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, hint]
      have hMinv_comm : V t * Minv = Minv * V t := by
        calc V t * Minv = 1 * (V t * Minv) := (one_mul _).symm
          _ = (Minv * M) * (V t * Minv) := by rw [hMinv_mul_M]
          _ = Minv * (M * V t) * Minv := by simp only [mul_assoc]
          _ = Minv * (V t * M) * Minv := by rw [hM_comm]
          _ = Minv * V t * (M * Minv) := by simp only [mul_assoc]
          _ = Minv * V t := by rw [hM_mul_Minv, mul_one]
      let _ : NormedAlgebra ℝ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℝ ℂ _
      calc (δ⁻¹ • (V (t + δ) - V t)) * Minv
          = (δ⁻¹ • (V t * (V δ - 1))) * Minv := by rw [hcomm, hV_comm]
        _ = δ⁻¹ • ((V t * (V δ - 1)) * Minv) := by rw [Algebra.smul_mul_assoc]
        _ = δ⁻¹ • ((V δ - 1) * (V t * Minv)) := by rw [hV_comm, mul_assoc]
        _ = δ⁻¹ • ((V δ - 1) * (Minv * V t)) := by rw [hMinv_comm]
        _ = (δ⁻¹ • (V δ - 1) * Minv) * V t := by
            rw [← mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    rw [h_eq, h_val] at hR; exact hR
  refine ⟨G, fun t ↦ ?_⟩
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let Ff : ℝ → (E →L[ℂ] E) := fun s ↦ NormedSpace.exp ((-s) • G) * V s
  have hFf_deriv : ∀ s : ℝ, HasDerivAt Ff 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • G))
        (-G * NormedSpace.exp ((-s) • G)) s := by
      have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • G)) (G * NormedSpace.exp ((-s) • G))
          (-s) := by
        simpa [Algebra.smul_def] using hasDerivAt_exp_smul_const' G (-s)
      have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).neg
      have hc := (hd.hasFDerivAt.comp s hneg.hasFDerivAt).hasDerivAt
      convert hc using 1
      · ext u; simp
      · simp
    let _ : NormedAlgebra ℝ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℝ ℂ _
    have hprod := h1.mul (hderiv_V s)
    have hzero : (-G * NormedSpace.exp ((-s) • G)) * V s + NormedSpace.exp ((-s) • G) * (G * V s) =
        0 := by
      have hcomm : Commute (NormedSpace.exp ((-s) • G)) G :=
        ((Commute.refl G).smul_left (-s)).exp_left
      calc (-G * NormedSpace.exp ((-s) • G)) * V s + NormedSpace.exp ((-s) • G) * (G * V s)
          = -(G * NormedSpace.exp ((-s) • G) * V s) + (NormedSpace.exp ((-s) • G) * G) * V s := by
            simp only [neg_mul, mul_assoc]
        _ = -(G * NormedSpace.exp ((-s) • G) * V s) + (G * NormedSpace.exp ((-s) • G)) * V s := by
            rw [hcomm.eq]
        _ = 0 := by abel
    convert hprod using 1
    exact hzero.symm
  have hconst : Ff t = Ff 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hFf_deriv s).differentiableAt) (fun s ↦ (hFf_deriv s).deriv) t 0
  simp only [Ff, neg_zero, zero_smul, NormedSpace.exp_zero, hV0, mul_one] at hconst
  calc V t = (NormedSpace.exp (t • G) * NormedSpace.exp ((-t) • G)) * V t := by
        rw [← NormedSpace.exp_add_of_commute (((Commute.refl G).smul_left t).smul_right (-t)),
          ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]
    _ = NormedSpace.exp (t • G) * (NormedSpace.exp ((-t) • G) * V t) := mul_assoc _ _ _
    _ = NormedSpace.exp (t • G) := by rw [hconst, mul_one]

section TwistedDef

variable [Nonempty ι] {σ : Matrix ι ι ℂ} {hσ : σ.PosDef}
  {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (C : FirstOrderDiffCalc hσ L)

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

lemma VCLM_exists_generator :
    ∃ G : GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ,
      ∀ (t : ℝ) (ξ : C.F), toGNSBimodule C.F hσ (C.V t ξ) =
        NormedSpace.exp ((t : ℂ) • G) (toGNSBimodule C.F hσ ξ) := by
  let Vop : ℝ → (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) := fun t ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ toGNSBimodule C.F hσ (C.V t ((toGNSBimodule C.F hσ).symm ξ))
        map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
        map_smul' := fun c x ↦ by apply GNSBimodule.ext; simp [map_smul] }
  have h0 : Vop 0 = 1 := ContinuousLinearMap.ext fun ξ ↦ by
    apply GNSBimodule.ext
    change (C.V 0) ξ.toVal = ξ.toVal
    rw [C.V_zero]; rfl
  have hadd : ∀ s t : ℝ, Vop (s + t) = (Vop s).comp (Vop t) := fun s t ↦
    ContinuousLinearMap.ext fun ξ ↦ by
      apply GNSBimodule.ext
      change (C.V (s + t)) ξ.toVal = (C.V s) ((C.V t) ξ.toVal)
      rw [C.V_add]; rfl
  have hcont : ∀ ξ : GNSBimodule C.F hσ, Continuous (fun t : ℝ ↦ Vop t ξ) := fun ξ ↦
    C.V_continuous ((toGNSBimodule C.F hσ).symm ξ)
  obtain ⟨G, hG⟩ := exists_generator_of_continuous_group (V := Vop) h0 hadd hcont
  refine ⟨G, fun t ξ ↦ ?_⟩
  have hGt := congrArg (fun T : GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ ↦
    T (toGNSBimodule C.F hσ ξ)) (hG t)
  simpa [Vop, Complex.coe_smul] using hGt

/-- Infinitesimal generator of the unitary 1-parameter group `(V_t)_{t ∈ ℝ}` on
`GNSBimodule C.F hσ`. -/
noncomputable def fodcGenerator : GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ :=
  (VCLM_exists_generator C).choose

lemma exp_fodcGenerator_real (t : ℝ) (ξ : C.F) :
    NormedSpace.exp ((t : ℂ) • fodcGenerator C) (toGNSBimodule C.F hσ ξ) =
      toGNSBimodule C.F hσ (C.V t ξ) :=
  ((VCLM_exists_generator C).choose_spec t ξ).symm

/-- Unique analytic extension $V_z \in \mathrm{End}_{\mathbb{C}}(F)$ ($z \in \mathbb{C}$) of
the strongly continuous unitary group $(V_t)_{t \in \mathbb{R}}$. -/
noncomputable def analyticExtension (z : ℂ) : C.F →ₗ[ℂ] C.F :=
  { toFun := fun ξ ↦
      (toGNSBimodule C.F hσ).symm (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ ξ))
    map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
    map_smul' := fun c x ↦ by
      change (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ (c • x))).toVal =
        c • (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ x)).toVal
      rw [LinearEquiv.map_smul, map_smul]; rfl }

lemma analyticExtension_def (z : ℂ) (ξ : C.F) :
    analyticExtension C z ξ =
      (toGNSBimodule C.F hσ).symm
        (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ ξ)) := rfl

lemma analyticExtension_real (t : ℝ) : analyticExtension C (t : ℂ) = C.V t := by
  ext ξ
  change (NormedSpace.exp ((t : ℂ) • fodcGenerator C) (toGNSBimodule C.F hσ ξ)).toVal = C.V t ξ
  rw [exp_fodcGenerator_real C t ξ]; rfl

@[simp] lemma analyticExtension_zero : analyticExtension C 0 = LinearMap.id := by
  simpa using (analyticExtension_real C 0).trans C.V_zero

lemma analyticExtension_add (z w : ℂ) :
    analyticExtension C (z + w) = (analyticExtension C z).comp (analyticExtension C w) := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℚ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  ext ξ
  have hcomm : Commute (z • fodcGenerator C) (w • fodcGenerator C) :=
    ((Commute.refl (fodcGenerator C)).smul_left z).smul_right w
  change (NormedSpace.exp ((z + w) • fodcGenerator C) (toGNSBimodule C.F hσ ξ)).toVal = _
  rw [add_smul, NormedSpace.exp_add_of_commute hcomm]; rfl

private lemma fodcGenerator_skewAdjoint :
    have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
    ContinuousLinearMap.adjoint (fodcGenerator C) = -fodcGenerator C := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_right ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
  have hconst : ∀ t : ℝ, ⟪NormedSpace.exp ((t : ℂ) • fodcGenerator C) ξ,
      NormedSpace.exp ((t : ℂ) • fodcGenerator C) η⟫_ℂ = ⟪ξ, η⟫_ℂ := fun t ↦ by
    have h1 := exp_fodcGenerator_real C t ((toGNSBimodule C.F hσ).symm ξ)
    have h2 := exp_fodcGenerator_real C t ((toGNSBimodule C.F hσ).symm η)
    have hx : toGNSBimodule C.F hσ ((toGNSBimodule C.F hσ).symm ξ) = ξ :=
      (toGNSBimodule C.F hσ).apply_symm_apply ξ
    have hy : toGNSBimodule C.F hσ ((toGNSBimodule C.F hσ).symm η) = η :=
      (toGNSBimodule C.F hσ).apply_symm_apply η
    rw [hx] at h1; rw [hy] at h2; rw [h1, h2]
    exact C.V_isometry t ξ.toVal η.toVal
  have hd : HasDerivAt (fun t : ℝ ↦ ⟪NormedSpace.exp ((t : ℂ) • fodcGenerator C) ξ,
      NormedSpace.exp ((t : ℂ) • fodcGenerator C) η⟫_ℂ)
      (⟪fodcGenerator C ξ, η⟫_ℂ + ⟪ξ, fodcGenerator C η⟫_ℂ) 0 := by
    have hV : ∀ ζ : GNSBimodule C.F hσ,
        HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C) ζ)
          (fodcGenerator C ζ) 0 := fun ζ ↦ by
      let _ : NormedAlgebra ℝ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
        NormedAlgebra.restrictScalars ℝ ℂ _
      have hof : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C))
          (fodcGenerator C) 0 := by
        simpa [Complex.coe_smul] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (fodcGenerator C) 0
      have hclm := ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) ζ).restrictScalars
        ℝ).hasFDerivAt (x := NormedSpace.exp ((0 : ℂ) • fodcGenerator C)) |>.comp_hasDerivAt 0 hof
      simpa [Function.comp_def] using hclm
    have hi := (hV ξ).inner ℂ (hV η)
    simpa [add_comm] using hi
  have h0 : ⟪fodcGenerator C ξ, η⟫_ℂ + ⟪ξ, fodcGenerator C η⟫_ℂ = 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ ⟪NormedSpace.exp ((t : ℂ) • fodcGenerator C) ξ,
        NormedSpace.exp ((t : ℂ) • fodcGenerator C) η⟫_ℂ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) ⟪ξ, η⟫_ℂ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hconst)
    exact (hc.unique hd).symm
  exact eq_neg_of_add_eq_zero_right h0

lemma gnsBimoduleInner_analyticExtension_left (z : ℂ) (ξ η : C.F) :
    gnsBimoduleInner σ (analyticExtension C z ξ) η =
      gnsBimoduleInner σ ξ (analyticExtension C (-star z) η) := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  have hadj : ContinuousLinearMap.adjoint (NormedSpace.exp (z • fodcGenerator C)) =
      NormedSpace.exp ((-star z) • fodcGenerator C) := by
    have hstar : ContinuousLinearMap.adjoint (z • fodcGenerator C) =
        (-star z) • fodcGenerator C := by
      rw [map_smulₛₗ, fodcGenerator_skewAdjoint C, smul_neg, neg_smul]; rfl
    rw [← ContinuousLinearMap.star_eq_adjoint] at hstar ⊢
    let _ : NormedAlgebra ℚ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    rw [NormedSpace.star_exp, hstar]
  have hi := ContinuousLinearMap.adjoint_inner_right
    (NormedSpace.exp (z • fodcGenerator C)) (toGNSBimodule C.F hσ ξ) (toGNSBimodule C.F hσ η)
  rw [hadj] at hi
  exact hi.symm

section
open scoped Matrix.Norms.L2Operator

omit [Nonempty ι] in
private lemma analyticAt_matrixCpow {M : Matrix ι ι ℂ} (hM : M.PosDef) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ matrixCpow M w) z := by
  have hfn : (fun w : ℂ ↦ matrixCpow M w) =
      fun w : ℂ ↦
        (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hM.isHermitian.eigenvectorUnitary)
          (Matrix.diagonal fun i ↦
            Complex.exp (w * (Real.log (hM.isHermitian.eigenvalues i) : ℂ))) :=
    funext (matrixCpow_eq_of_posDef hM)
  rw [hfn]
  let c : (Matrix ι ι ℂ) →L[ℂ] (Matrix ι ι ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hM.isHermitian.eigenvectorUnitary
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _ }
  have hdiag : AnalyticAt ℂ (fun w : ℂ ↦ Matrix.diagonal fun i ↦
      Complex.exp (w * (Real.log (hM.isHermitian.eigenvalues i) : ℂ))) z := by
    let d : (ι → ℂ) →L[ℂ] Matrix ι ι ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.diagonal
          map_add' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h]
          map_smul' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h] }
    have hcomp : (fun w : ℂ ↦ Matrix.diagonal fun i ↦
        Complex.exp (w * (Real.log (hM.isHermitian.eigenvalues i) : ℂ))) =
        fun w : ℂ ↦ d (fun i ↦
          Complex.exp (w * (Real.log (hM.isHermitian.eigenvalues i) : ℂ))) := rfl
    rw [hcomp]
    refine (d.analyticAt _).comp (f := fun w ↦ fun i ↦
      Complex.exp (w * (Real.log (hM.isHermitian.eigenvalues i) : ℂ))) ?_
    exact AnalyticAt.pi fun i ↦ analyticAt_cexp.comp (analyticAt_id.mul analyticAt_const)
  exact (c.analyticAt _).comp (f := fun w ↦ Matrix.diagonal fun i ↦
    Complex.exp (w * (Real.log (hM.isHermitian.eigenvalues i) : ℂ))) hdiag

private lemma analyticOnNhd_analyticExtension (ξ : C.F) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ toGNSBimodule C.F hσ (analyticExtension C z ξ)) Set.univ := by
  intro z _
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℚ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hsm : AnalyticAt ℂ (fun w : ℂ ↦ w • fodcGenerator C) z :=
    analyticAt_id.smul analyticAt_const
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ NormedSpace.exp (w • fodcGenerator C)) z :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (z • fodcGenerator C)).comp
      (f := fun w : ℂ ↦ w • fodcGenerator C) hsm
  exact ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
      (toGNSBimodule C.F hσ ξ)).analyticAt (NormedSpace.exp (z • fodcGenerator C))).comp
    (f := fun w : ℂ ↦ NormedSpace.exp (w • fodcGenerator C)) h1

private lemma analyticExtension_eq_of_eq_real {f g : ℂ → C.F}
    (hf : AnalyticOnNhd ℂ (fun z ↦ toGNSBimodule C.F hσ (f z)) Set.univ)
    (hg : AnalyticOnNhd ℂ (fun z ↦ toGNSBimodule C.F hσ (g z)) Set.univ)
    (hreal : ∀ t : ℝ, f (t : ℂ) = g (t : ℂ)) (z : ℂ) : f z = g z := by
  have heq := hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ (Set.mem_univ (0 : ℂ))
    (z₀ := (0 : ℂ)) ?_ (Set.mem_univ z)
  · exact (toGNSBimodule C.F hσ).injective heq
  · rw [Filter.Frequently]
    intro hev
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr0, hr⟩ := hev
    let t : ℝ := r / 2
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hdist : dist (t : ℂ) 0 < r := by
      simp only [t, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
      exact half_lt_self hr0
    exact hr hdist ht0 (congrArg (toGNSBimodule C.F hσ) (hreal t))

private noncomputable def gnsCLMOfLeftAct (A : Matrix ι ι ℂ) :
    GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ toGNSBimodule C.F hσ (HilbertCStarBimodule.leftAct A ξ.toVal)
      map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [HilbertCStarBimodule.leftAct_add_right]
      map_smul' := fun c x ↦ by
        apply GNSBimodule.ext; simp [HilbertCStarBimodule.leftAct_smul_right] }

private noncomputable def gnsCLMOfRightAct (B : Matrix ι ι ℂ) :
    GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ toGNSBimodule C.F hσ (HilbertCStarBimodule.rightAct ξ.toVal B)
      map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [HilbertCStarBimodule.rightAct_add_left]
      map_smul' := fun c x ↦ by
        apply GNSBimodule.ext; simp [HilbertCStarBimodule.rightAct_smul_left] }

lemma analyticExtension_bimod (z : ℂ) (A : Matrix ι ι ℂ) (ξ : C.F) (B : Matrix ι ι ℂ) :
    analyticExtension C z (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B) =
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (Complex.I * z) A) (analyticExtension C z ξ))
        (modularPower σ (Complex.I * z) B) := by
  have hf : AnalyticOnNhd ℂ (fun w : ℂ ↦ toGNSBimodule C.F hσ (analyticExtension C w
      (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B))) Set.univ :=
    analyticOnNhd_analyticExtension C _
  let Lbil : Matrix ι ι ℂ →L[ℂ] (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    LinearMap.toContinuousLinearMap
      { toFun := gnsCLMOfLeftAct C
        map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun ζ ↦ by
          apply GNSBimodule.ext
          change HilbertCStarBimodule.leftAct (M₁ + M₂) ζ.toVal =
            HilbertCStarBimodule.leftAct M₁ ζ.toVal + HilbertCStarBimodule.leftAct M₂ ζ.toVal
          exact HilbertCStarBimodule.leftAct_add_left M₁ M₂ ζ.toVal
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun ζ ↦ by
          apply GNSBimodule.ext
          change HilbertCStarBimodule.leftAct (c • M) ζ.toVal =
            c • HilbertCStarBimodule.leftAct M ζ.toVal
          exact HilbertCStarBimodule.leftAct_smul_left c M ζ.toVal }
  let Rbil : Matrix ι ι ℂ →L[ℂ] (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    LinearMap.toContinuousLinearMap
      { toFun := gnsCLMOfRightAct C
        map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun ζ ↦ by
          apply GNSBimodule.ext
          change HilbertCStarBimodule.rightAct ζ.toVal (M₁ + M₂) =
            HilbertCStarBimodule.rightAct ζ.toVal M₁ + HilbertCStarBimodule.rightAct ζ.toVal M₂
          exact HilbertCStarBimodule.rightAct_add_right ζ.toVal M₁ M₂
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun ζ ↦ by
          apply GNSBimodule.ext
          change HilbertCStarBimodule.rightAct ζ.toVal (c • M) =
            c • HilbertCStarBimodule.rightAct ζ.toVal M
          exact HilbertCStarBimodule.rightAct_smul_right ζ.toVal c M }
  have hmod : ∀ (M : Matrix ι ι ℂ) (w : ℂ),
      AnalyticAt ℂ (fun u ↦ modularPower σ (Complex.I * u) M) w := fun M w ↦ by
    have h1 : AnalyticAt ℂ (fun u ↦ matrixCpow σ (Complex.I * u)) w :=
      (analyticAt_matrixCpow hσ (Complex.I * w)).comp (analyticAt_const.mul analyticAt_id)
    have h2 : AnalyticAt ℂ (fun u ↦ matrixCpow σ (-(Complex.I * u))) w :=
      (analyticAt_matrixCpow hσ (-(Complex.I * w))).comp (f := fun u ↦ -(Complex.I * u))
        (analyticAt_const.mul analyticAt_id).neg
    have h1a : AnalyticAt ℂ (fun u ↦ matrixCpow σ (Complex.I * u) * M) w :=
      h1.mul analyticAt_const
    have h2a : AnalyticAt ℂ (fun u ↦ (matrixCpow σ (Complex.I * u) * M) *
        matrixCpow σ (-(Complex.I * u))) w := h1a.mul h2
    exact h2a.congr (Filter.Eventually.of_forall fun u ↦ by simp only [modularPower_def])
  have hg : AnalyticOnNhd ℂ (fun w : ℂ ↦ toGNSBimodule C.F hσ
      (HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (Complex.I * w) A)
          (analyticExtension C w ξ))
        (modularPower σ (Complex.I * w) B))) Set.univ := fun w _ ↦ by
    have hL : AnalyticAt ℂ (fun u ↦ Lbil (modularPower σ (Complex.I * u) A)) w :=
      (Lbil.analyticAt _).comp (hmod A w)
    have hR : AnalyticAt ℂ (fun u ↦ Rbil (modularPower σ (Complex.I * u) B)) w :=
      (Rbil.analyticAt _).comp (hmod B w)
    have hV : AnalyticAt ℂ (fun u ↦ toGNSBimodule C.F hσ (analyticExtension C u ξ)) w :=
      analyticOnNhd_analyticExtension C ξ w (Set.mem_univ w)
    have hLV : AnalyticAt ℂ (fun u ↦ (Lbil (modularPower σ (Complex.I * u) A))
        (toGNSBimodule C.F hσ (analyticExtension C u ξ))) w :=
      ((ContinuousLinearMap.id ℂ
        (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ)).analyticAt_bilinear _).comp₂ hL hV
    exact ((ContinuousLinearMap.id ℂ
        (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ)).analyticAt_bilinear _).comp₂ hR hLV
  refine analyticExtension_eq_of_eq_real C hf hg (fun t ↦ ?_) z
  simp only [analyticExtension_real]
  exact C.V_bimod t A ξ B

lemma analyticExtension_partialMap (z : ℂ) (A : Matrix ι ι ℂ) :
    C.partialMap (modularPower σ (Complex.I * z) A) = analyticExtension C z (C.partialMap A) := by
  let Pclm : Matrix ι ι ℂ →L[ℂ] GNSBimodule C.F hσ :=
    LinearMap.toContinuousLinearMap ((toGNSBimodule C.F hσ).toLinearMap.comp C.partialMap)
  have hf : AnalyticOnNhd ℂ (fun w : ℂ ↦
      toGNSBimodule C.F hσ (C.partialMap (modularPower σ (Complex.I * w) A))) Set.univ :=
    fun w _ ↦ by
      have h1 : AnalyticAt ℂ (fun u ↦ matrixCpow σ (Complex.I * u)) w :=
        (analyticAt_matrixCpow hσ (Complex.I * w)).comp (analyticAt_const.mul analyticAt_id)
      have h2 : AnalyticAt ℂ (fun u ↦ matrixCpow σ (-(Complex.I * u))) w :=
        (analyticAt_matrixCpow hσ (-(Complex.I * w))).comp (f := fun u ↦ -(Complex.I * u))
          (analyticAt_const.mul analyticAt_id).neg
      have h1a : AnalyticAt ℂ (fun u ↦ matrixCpow σ (Complex.I * u) * A) w :=
        h1.mul analyticAt_const
      have hmod : AnalyticAt ℂ (fun u ↦ modularPower σ (Complex.I * u) A) w :=
        (h1a.mul h2).congr (Filter.Eventually.of_forall fun u ↦ by
          simp only [Pi.mul_apply, modularPower_def])
      exact (Pclm.analyticAt _).comp hmod
  have hg := analyticOnNhd_analyticExtension C (C.partialMap A)
  refine analyticExtension_eq_of_eq_real C hf hg (fun t ↦ ?_) z
  simp only [analyticExtension_real]
  exact C.partialMap_modular t A

end

lemma J_comm_analyticExtension (z : ℂ) (ξ : C.F) :
    C.J (analyticExtension C z ξ) = analyticExtension C (star z) (C.J ξ) := by
  have : CompleteSpace (GNSBimodule C.F hσ) := FiniteDimensional.completeSpace ℂ _
  have : FiniteDimensional ℝ (GNSBimodule C.F hσ) :=
    FiniteDimensional.trans ℝ ℂ (GNSBimodule C.F hσ)
  let Jlin : GNSBimodule C.F hσ →ₗ[ℝ] GNSBimodule C.F hσ :=
    { toFun := fun η ↦ toGNSBimodule C.F hσ (C.J η.toVal)
      map_add' := fun x y ↦ by apply GNSBimodule.ext; simp [map_add]
      map_smul' := fun r x ↦ by
        apply GNSBimodule.ext
        change C.J ((r : ℂ) • x.toVal) = (r : ℂ) • C.J x.toVal
        rw [map_smulₛₗ, Complex.conj_ofReal] }
  let Jclm : GNSBimodule C.F hσ →L[ℝ] GNSBimodule C.F hσ :=
    { __ := Jlin, cont := LinearMap.continuous_of_finiteDimensional Jlin }
  have hJ_real : ∀ (t : ℝ) (η : GNSBimodule C.F hσ),
      Jclm (NormedSpace.exp ((t : ℂ) • fodcGenerator C) η) =
        NormedSpace.exp ((t : ℂ) • fodcGenerator C) (Jclm η) := fun t η ↦ by
    apply GNSBimodule.ext
    have h1 := exp_fodcGenerator_real C t η.toVal
    have h2 := exp_fodcGenerator_real C t (C.J η.toVal)
    simp only [toGNSBimodule_apply] at h1 h2
    change C.J ((NormedSpace.exp ((t : ℂ) • fodcGenerator C) ⟨η.toVal⟩).toVal) =
      (NormedSpace.exp ((t : ℂ) • fodcGenerator C) ⟨C.J η.toVal⟩).toVal
    rw [h1, h2]
    exact C.J_comm_V t η.toVal
  have hJ_G : ∀ η : GNSBimodule C.F hσ, Jclm (fodcGenerator C η) = fodcGenerator C (Jclm η) := by
    intro η
    let _ : NormedAlgebra ℝ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    have hof : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C))
        (fodcGenerator C) 0 := by
      simpa [Complex.coe_smul] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (fodcGenerator C) 0
    have hR : ∀ ζ : GNSBimodule C.F hσ,
        HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C) ζ)
          (fodcGenerator C ζ) 0 := fun ζ ↦ by
      have hclm := ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) ζ).restrictScalars
        ℝ).hasFDerivAt (x := NormedSpace.exp ((0 : ℂ) • fodcGenerator C)) |>.comp_hasDerivAt 0 hof
      simpa [Function.comp_def] using hclm
    have hd1 : HasDerivAt (fun t : ℝ ↦ Jclm (NormedSpace.exp ((t : ℂ) • fodcGenerator C) η))
        (Jclm (fodcGenerator C η)) 0 :=
      (Jclm.hasFDerivAt.comp_hasDerivAt 0 (hR η)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C) (Jclm η))
        (fodcGenerator C (Jclm η)) 0 := hR (Jclm η)
    have hd1' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • fodcGenerator C) (Jclm η))
        (Jclm (fodcGenerator C η)) 0 :=
      hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hJ_real t η).symm)
    exact hd1'.unique hd2
  have hJ_zG : ∀ (w : ℂ) (η : GNSBimodule C.F hσ),
      Jclm ((w • fodcGenerator C) η) = ((star w • fodcGenerator C) (Jclm η)) := fun w η ↦ by
    apply GNSBimodule.ext
    change C.J (w • (fodcGenerator C η).toVal) = (star w • fodcGenerator C (Jclm η)).toVal
    rw [map_smulₛₗ]
    have hG := congrArg GNSBimodule.toVal (hJ_G η)
    change C.J ((fodcGenerator C η).toVal) = (fodcGenerator C (Jclm η)).toVal at hG
    rw [hG]; rfl
  have hJ_pow : ∀ (n : ℕ) (η : GNSBimodule C.F hσ),
      Jclm (((z • fodcGenerator C) ^ n) η) = (((star z • fodcGenerator C) ^ n) (Jclm η)) := by
    intro n
    induction n with
    | zero => intro η; simp
    | succ n ih =>
      intro η
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        hJ_zG z _, ih]
  let _ : NormedAlgebra ℚ (GNSBimodule C.F hσ →L[ℂ] GNSBimodule C.F hσ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hsum1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • fodcGenerator C)).mapL
    (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (toGNSBimodule C.F hσ ξ))).mapL Jclm
  have hsum2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (star z • fodcGenerator C)).mapL
    (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (Jclm (toGNSBimodule C.F hσ ξ)))
  have hseq : ∀ n : ℕ,
      Jclm ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (toGNSBimodule C.F hσ ξ))
        ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C) ^ n)) =
      (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (Jclm (toGNSBimodule C.F hσ ξ)))
        ((n.factorial : ℂ)⁻¹ • (star z • fodcGenerator C) ^ n) := fun n ↦ by
    simp only [ContinuousLinearMap.apply_apply, smul_apply]
    have hreal : (n.factorial : ℂ)⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.coe_smul, Complex.coe_smul, Jclm.map_smul, hJ_pow n]
  have heq : Jclm (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ ξ)) =
      NormedSpace.exp (star z • fodcGenerator C) (Jclm (toGNSBimodule C.F hσ ξ)) := by
    have h1' : HasSum (fun n : ℕ ↦
        (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (Jclm (toGNSBimodule C.F hσ ξ)))
          ((n.factorial : ℂ)⁻¹ • (star z • fodcGenerator C) ^ n))
        (Jclm (NormedSpace.exp (z • fodcGenerator C) (toGNSBimodule C.F hσ ξ))) := by
      rw [show (fun n : ℕ ↦
          (ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ) (Jclm (toGNSBimodule C.F hσ ξ)))
            ((n.factorial : ℂ)⁻¹ • (star z • fodcGenerator C) ^ n)) =
          fun n : ℕ ↦ Jclm ((ContinuousLinearMap.apply ℂ (GNSBimodule C.F hσ)
            (toGNSBimodule C.F hσ ξ)) ((n.factorial : ℂ)⁻¹ • (z • fodcGenerator C) ^ n)) from
        funext fun n ↦ (hseq n).symm]
      exact hsum1
    exact h1'.unique hsum2
  exact congrArg GNSBimodule.toVal heq

/-- The twisted modular group $V_z^\rho(\xi) = \rho^{iz} \sigma^{-iz} V_z(\xi) \sigma^{iz}
\rho^{-iz}$ on `C.F` for a positive definite matrix $\rho$. -/
noncomputable def twistedV (ρ : Matrix ι ι ℂ) (z : ℂ) (ξ : C.F) : C.F :=
  HilbertCStarBimodule.rightAct
    (HilbertCStarBimodule.leftAct (matrixCpow ρ (Complex.I * z) * matrixCpow σ (-Complex.I * z))
      (analyticExtension C z ξ))
    (matrixCpow σ (Complex.I * z) * matrixCpow ρ (-Complex.I * z))

lemma twistedV_def (ρ : Matrix ι ι ℂ) (z : ℂ) (ξ : C.F) :
    twistedV C ρ z ξ =
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (matrixCpow ρ (Complex.I * z) * matrixCpow σ (-Complex.I * z))
          (analyticExtension C z ξ))
        (matrixCpow σ (Complex.I * z) * matrixCpow ρ (-Complex.I * z)) := rfl

lemma twistedV_sigma (z : ℂ) (ξ : C.F) : twistedV C σ z ξ = analyticExtension C z ξ := by
  simp [twistedV, ← matrixCpow_add hσ, matrixCpow_zero hσ, HilbertCStarBimodule.leftAct_one,
    HilbertCStarBimodule.rightAct_one]

/-- Positivity identity for $V_{-i}^\rho$:
$\tau((\xi \mid V_{-i}^\rho \xi)\rho) = \tau((V_{-i/2}^\rho \xi \mid V_{-i/2}^\rho \xi)\rho)$
for every $\xi \in F$ and positive definite $\rho$. -/
lemma gnsBimoduleInner_twistedV_negI {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (ξ : C.F) :
    gnsBimoduleInner ρ ξ (twistedV C ρ (-Complex.I) ξ) =
      gnsBimoduleInner ρ (twistedV C ρ (-Complex.I / 2) ξ) (twistedV C ρ (-Complex.I / 2) ξ) := by
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  have hI' : -Complex.I * (-Complex.I) = -1 := by simp
  have hIh : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
  have hIh' : -Complex.I * (-Complex.I / 2) = -1 / 2 := by
    rw [mul_div_assoc', neg_mul, mul_neg, neg_neg, Complex.I_mul_I, neg_div]
  have hdetρ : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  have hconj : (ρ * σ⁻¹)ᴴ = σ⁻¹ * ρ := by
    rw [Matrix.conjTranspose_mul, hσ.isHermitian.inv.eq, hρ.isHermitian.eq]
  have hrinv : σ * ρ⁻¹ * ρ = σ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul ρ hdetρ, Matrix.mul_one]
  have h1 : gnsBimoduleInner ρ ξ (twistedV C ρ (-Complex.I) ξ) =
      gnsBimoduleInner σ (HilbertCStarBimodule.leftAct (σ⁻¹ * ρ) ξ)
        (analyticExtension C (-Complex.I) ξ) := by
    simp only [twistedV, hI, hI', matrixCpow_one hσ, matrixCpow_one hρ, matrixCpow_neg_one hσ,
      matrixCpow_neg_one hρ, gnsBimoduleInner_def, modInner_rightAct_right, modInner_leftAct_right]
    rw [Matrix.mul_assoc _ (σ * ρ⁻¹) ρ, hrinv, hconj]
  have hstar_half : -star (-Complex.I / 2 : ℂ) = -Complex.I / 2 := by simp [neg_div]
  have hV_split : analyticExtension C (-Complex.I) ξ =
      analyticExtension C (-Complex.I / 2) (analyticExtension C (-Complex.I / 2) ξ) := by
    rw [← LinearMap.comp_apply, ← analyticExtension_add]
    congr 2; ring
  have h2 : gnsBimoduleInner σ (HilbertCStarBimodule.leftAct (σ⁻¹ * ρ) ξ)
        (analyticExtension C (-Complex.I) ξ) =
      gnsBimoduleInner σ (analyticExtension C (-Complex.I / 2)
        (HilbertCStarBimodule.leftAct (σ⁻¹ * ρ) ξ))
        (analyticExtension C (-Complex.I / 2) ξ) := by
    rw [hV_split, gnsBimoduleInner_analyticExtension_left C (-Complex.I / 2), hstar_half]
  have hmod_step : modularPower σ (Complex.I * (-Complex.I / 2)) (σ⁻¹ * ρ) =
      matrixCpow σ (-1 / 2 : ℂ) * ρ * matrixCpow σ (-1 / 2 : ℂ) := by
    rw [hIh, modularPower_def, ← Matrix.mul_assoc _ σ⁻¹ ρ, ← matrixCpow_neg_one hσ,
      ← matrixCpow_add hσ, show (1 / 2 : ℂ) + -1 = -1 / 2 by norm_num,
      show -(1 / 2 : ℂ) = -1 / 2 by norm_num]
  have hmod_one : modularPower σ (1 / 2 : ℂ) (1 : Matrix ι ι ℂ) = 1 := by
    rw [modularPower_def, Matrix.mul_one, ← matrixCpow_add hσ, add_neg_cancel, matrixCpow_zero hσ]
  have hbimod : analyticExtension C (-Complex.I / 2) (HilbertCStarBimodule.leftAct (σ⁻¹ * ρ) ξ) =
      HilbertCStarBimodule.leftAct (matrixCpow σ (-1 / 2 : ℂ) * ρ * matrixCpow σ (-1 / 2 : ℂ))
        (analyticExtension C (-Complex.I / 2) ξ) := by
    have hb := analyticExtension_bimod C (-Complex.I / 2) (σ⁻¹ * ρ) ξ 1
    rw [HilbertCStarBimodule.rightAct_one] at hb
    rw [hb, hmod_step, hIh, hmod_one, HilbertCStarBimodule.rightAct_one]
  have hL' : (matrixCpow ρ (1 / 2 : ℂ) * matrixCpow σ (-1 / 2 : ℂ))ᴴ *
      (matrixCpow ρ (1 / 2 : ℂ) * matrixCpow σ (-1 / 2 : ℂ)) =
      matrixCpow σ (-1 / 2 : ℂ) * ρ * matrixCpow σ (-1 / 2 : ℂ) := by
    rw [Matrix.conjTranspose_mul, (matrixCpow_half_posDef hρ).isHermitian.eq,
      (matrixCpow_neg_half_posDef hσ).isHermitian.eq]
    calc (matrixCpow σ (-1 / 2) * matrixCpow ρ (1 / 2)) *
          (matrixCpow ρ (1 / 2) * matrixCpow σ (-1 / 2))
        = matrixCpow σ (-1 / 2) * (matrixCpow ρ (1 / 2) * matrixCpow ρ (1 / 2)) *
            matrixCpow σ (-1 / 2) := by simp only [Matrix.mul_assoc]
      _ = matrixCpow σ (-1 / 2) * ρ * matrixCpow σ (-1 / 2) := by rw [matrixCpow_half_sq hρ]
  have hR' : (matrixCpow σ (1 / 2 : ℂ) * matrixCpow ρ (-1 / 2 : ℂ)) * ρ *
      (matrixCpow σ (1 / 2 : ℂ) * matrixCpow ρ (-1 / 2 : ℂ))ᴴ = σ := by
    rw [Matrix.conjTranspose_mul, (matrixCpow_half_posDef hσ).isHermitian.eq,
      (matrixCpow_neg_half_posDef hρ).isHermitian.eq]
    have hρmid : matrixCpow ρ (-1 / 2 : ℂ) * ρ * matrixCpow ρ (-1 / 2 : ℂ) = 1 := by
      have hρ1 : ρ = matrixCpow ρ (1 : ℂ) := (matrixCpow_one hρ).symm
      calc matrixCpow ρ (-1 / 2 : ℂ) * ρ * matrixCpow ρ (-1 / 2 : ℂ)
          = matrixCpow ρ (-1 / 2 : ℂ) * matrixCpow ρ (1 : ℂ) * matrixCpow ρ (-1 / 2 : ℂ) := by
            conv_lhs => lhs; rhs; rw [hρ1]
        _ = matrixCpow ρ (-1 / 2 + 1) * matrixCpow ρ (-1 / 2 : ℂ) := by rw [matrixCpow_add hρ]
        _ = matrixCpow ρ ((-1 / 2 + 1) + -1 / 2) := by rw [← matrixCpow_add hρ]
        _ = 1 := by norm_num; exact matrixCpow_zero hρ
    calc (matrixCpow σ (1 / 2) * matrixCpow ρ (-1 / 2)) * ρ *
          (matrixCpow ρ (-1 / 2) * matrixCpow σ (1 / 2))
        = matrixCpow σ (1 / 2) * (matrixCpow ρ (-1 / 2) * ρ * matrixCpow ρ (-1 / 2)) *
            matrixCpow σ (1 / 2) := by simp only [Matrix.mul_assoc]
      _ = matrixCpow σ (1 / 2) * matrixCpow σ (1 / 2) := by rw [hρmid, Matrix.mul_one]
      _ = σ := matrixCpow_half_sq hσ
  have h3 : gnsBimoduleInner ρ (twistedV C ρ (-Complex.I / 2) ξ)
        (twistedV C ρ (-Complex.I / 2) ξ) =
      gnsBimoduleInner σ (HilbertCStarBimodule.leftAct
          (matrixCpow σ (-1 / 2 : ℂ) * ρ * matrixCpow σ (-1 / 2 : ℂ))
          (analyticExtension C (-Complex.I / 2) ξ))
        (analyticExtension C (-Complex.I / 2) ξ) := by
    let L' := matrixCpow ρ (1 / 2 : ℂ) * matrixCpow σ (-1 / 2 : ℂ)
    let R' := matrixCpow σ (1 / 2 : ℂ) * matrixCpow ρ (-1 / 2 : ℂ)
    let ζ := analyticExtension C (-Complex.I / 2) ξ
    have htw : twistedV C ρ (-Complex.I / 2) ξ =
        HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct L' ζ) R' := by
      simp [twistedV, hIh, hIh', L', R', ζ]
    rw [htw, gnsBimoduleInner_def, modInner_rightAct_right, modInner_rightAct_left,
      modInner_leftAct_right, modInner_leftAct_left, Matrix.conjTranspose_conjTranspose]
    have hact : HilbertCStarBimodule.leftAct L'ᴴ (HilbertCStarBimodule.leftAct L' ζ) =
        HilbertCStarBimodule.leftAct (matrixCpow σ (-1 / 2) * ρ * matrixCpow σ (-1 / 2)) ζ := by
      rw [← HilbertCStarBimodule.leftAct_mul, hL']
    have hact' : HilbertCStarBimodule.modInner (HilbertCStarBimodule.leftAct L' ζ)
          (HilbertCStarBimodule.leftAct L' ζ) =
        HilbertCStarBimodule.modInner
          (HilbertCStarBimodule.leftAct (matrixCpow σ (-1 / 2) * ρ * matrixCpow σ (-1 / 2)) ζ)
          ζ := by
      rw [modInner_leftAct_right, hact]
    rw [hact']
    have hcy : normTrace
        ((R'ᴴ * HilbertCStarBimodule.modInner
          (HilbertCStarBimodule.leftAct (matrixCpow σ (-1 / 2) * ρ * matrixCpow σ (-1 / 2)) ζ)
          ζ * R') * ρ) =
        normTrace
          (HilbertCStarBimodule.modInner
            (HilbertCStarBimodule.leftAct (matrixCpow σ (-1 / 2) * ρ * matrixCpow σ (-1 / 2)) ζ)
            ζ * (R' * ρ * R'ᴴ)) := by
      rw [Matrix.mul_assoc R'ᴴ _ R', Matrix.mul_assoc R'ᴴ _ ρ, normTrace_mul_comm R'ᴴ _]
      simp only [Matrix.mul_assoc]
    rw [hcy, hR']; rfl
  rw [h1, h2, hbimod, h3]

/-- $V_{-i}^\rho$ as a continuous linear operator on `GNSBimodule C.F hρ`. -/
noncomputable def twistedVNegI {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    GNSBimodule C.F hρ →ₗ[ℂ] GNSBimodule C.F hρ :=
  { toFun := fun ξ ↦ toGNSBimodule C.F hρ (twistedV C ρ (-Complex.I) ξ.toVal)
    map_add' := fun x y ↦ by
      apply GNSBimodule.ext
      simp [twistedV, map_add, HilbertCStarBimodule.leftAct_add_right,
        HilbertCStarBimodule.rightAct_add_left]
    map_smul' := fun c x ↦ by
      apply GNSBimodule.ext
      change twistedV C ρ (-Complex.I) (c • x.toVal) = c • twistedV C ρ (-Complex.I) x.toVal
      simp [twistedV, map_smul, HilbertCStarBimodule.leftAct_smul_right,
        HilbertCStarBimodule.rightAct_smul_left] }

lemma twistedVNegI_isPositive {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    (twistedVNegI C hρ).IsPositive := by
  have hnn : ∀ x : GNSBimodule C.F hρ, 0 ≤ ⟪x, twistedVNegI C hρ x⟫_ℂ := fun x ↦ by
    change 0 ≤ gnsBimoduleInner ρ x.toVal (twistedV C ρ (-Complex.I) x.toVal)
    rw [gnsBimoduleInner_twistedV_negI C hρ x.toVal]
    exact gnsBimoduleInner_self_nonneg hρ.posSemidef _
  have hre_nn : ∀ x : GNSBimodule C.F hρ, 0 ≤ RCLike.re ⟪twistedVNegI C hρ x, x⟫_ℂ := by
    intro x
    have h1 := (Complex.nonneg_iff.mp (hnn x)).1
    rw [← inner_conj_symm, RCLike.conj_re]
    exact h1
  refine ⟨?_, hre_nn⟩
  intro x y
  have hre : ∀ z : GNSBimodule C.F hρ, (⟪z, twistedVNegI C hρ z⟫_ℂ).im = 0 := fun z ↦
    (Complex.nonneg_iff.mp (hnn z)).2.symm
  have h1 := hre (x + y)
  have h2 := hre (x + Complex.I • y)
  have h0x := hre x
  have h0y := hre y
  simp only [map_add, inner_add_left, inner_add_right] at h1
  have h1' : (⟪x, twistedVNegI C hρ y⟫_ℂ).im + (⟪y, twistedVNegI C hρ x⟫_ℂ).im = 0 := by
    simp only [Complex.add_im, h0x, h0y, zero_add, add_zero] at h1
    linarith
  have h2' : (⟪x, twistedVNegI C hρ y⟫_ℂ).re - (⟪y, twistedVNegI C hρ x⟫_ℂ).re = 0 := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_I, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, h0x, h0y] at h2
    linarith
  have hstar : ⟪y, twistedVNegI C hρ x⟫_ℂ = star ⟪x, twistedVNegI C hρ y⟫_ℂ := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]; linarith
    · simp only [Complex.star_def, Complex.conj_im]; linarith
  calc ⟪twistedVNegI C hρ x, y⟫_ℂ = star ⟪y, twistedVNegI C hρ x⟫_ℂ :=
        (inner_conj_symm _ _).symm
    _ = ⟪x, twistedVNegI C hρ y⟫_ℂ := by rw [hstar, star_star]

/-- Weighted inner product $\langle \xi, \eta \rangle_{\Lambda, \rho} =
\tau((\xi \mid f(V_{-i}^\rho)\eta)\rho)$ on `C.F` for an operator mean function $\Lambda$
(with $f(t) = \Lambda(1, t)$) and positive definite $\rho$. -/
noncomputable def weightedInner (Λ : ℝ → ℝ → ℝ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (ξ η : C.F) : ℂ :=
  ⟪toGNSBimodule C.F hρ ξ,
    (twistedVNegI_isPositive C hρ).isSymmetric.cfc (fun t ↦ Λ 1 t)
      (toGNSBimodule C.F hρ η)⟫_ℂ

lemma weightedInner_def (Λ : ℝ → ℝ → ℝ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (ξ η : C.F) :
    weightedInner C Λ hρ ξ η =
      ⟪toGNSBimodule C.F hρ ξ,
        (twistedVNegI_isPositive C hρ).isSymmetric.cfc (fun t ↦ Λ 1 t)
          (toGNSBimodule C.F hρ η)⟫_ℂ := rfl

/-- Squared weighted norm $\Vert \xi \Vert_{\Lambda, \rho}^2 =
\mathrm{Re}\langle \xi, \xi \rangle_{\Lambda, \rho} \ge 0$. -/
noncomputable def weightedNormSq (Λ : ℝ → ℝ → ℝ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (ξ : C.F) : ℝ :=
  (weightedInner C Λ hρ ξ ξ).re

lemma weightedNormSq_def (Λ : ℝ → ℝ → ℝ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (ξ : C.F) :
    weightedNormSq C Λ hρ ξ = (weightedInner C Λ hρ ξ ξ).re := rfl

lemma weightedNormSq_nonneg {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (ξ : C.F) : 0 ≤ weightedNormSq C Λ hρ ξ := by
  have hpos := (twistedVNegI_isPositive C hρ).isSymmetric.isPositive_cfc (f := fun t ↦ Λ 1 t)
    fun μ hμ ↦ by
      have hμ_nn : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ fun z ↦ by
        have hnn : (0 : ℂ) ≤ ⟪z, (twistedVNegI C hρ) z⟫_ℂ := by
          rw [show ⟪z, (twistedVNegI C hρ) z⟫_ℂ =
            gnsBimoduleInner ρ z.toVal (twistedV C ρ (-Complex.I) z.toVal) from rfl,
            gnsBimoduleInner_twistedV_negI C hρ z.toVal]
          exact gnsBimoduleInner_self_nonneg hρ.posSemidef _
        exact (Complex.nonneg_iff.mp hnn).1
      exact hΛ.representingFun_nonneg hμ_nn
  exact hpos.re_inner_nonneg_right (toGNSBimodule C.F hρ ξ)

end TwistedDef
end TwistedModularAndWeightedNorm

end FirstOrderDiffCalc

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
