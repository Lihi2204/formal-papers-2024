module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2406_00175.Basic
public import Papers.arxiv_2406_00175.StokesData
public import Papers.arxiv_2406_00175.VorosFockGoncharov

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Examples: The $q$-Mathieu Equation (Local $\mathbb{P}^1 \times \mathbb{P}^1$) and
Exponential Networks

Formalization of the $q$-Mathieu equation (mirror curve of local
$\mathbb{P}^1 \times \mathbb{P}^1 \cong \mathbb{F}_0$) and the exponential-network
nonabelianization derivation from Del Monte and Longhi,
*Monodromies of Second Order $q$-difference Equations from the WKB Approximation*
(`arXiv:2406.00175v1`), under standard Lean axioms:

1. `qMathieuPotential`, `IsQMathieuSolution`, `qMathieuCompanionMatrix`, WKB curve, degenerations
   to $q$-Airy$_\kappa$ and $q$-hypergeometric curves, and all four square-root branch points.
2. `qMathieuMonodromy`, Laurent lift `qMathieuMonodromyLaurent`, exact 4-term equivariant trace,
   and explicit $\mathbb{Z} \times \mathbb{Z}$ block decomposition `toInfiniteMonodromy`.
3. Branch-cut diagonal transports for $\gamma_3$ and $\gamma_1$, half-charge cluster trace
   dictionary, and reciprocal $r$-sign identity.
4. D-brane charge lattice $\mathbb{Z}^4$, $q$-Painlevé $III_3$ Hamiltonian form,
   $q$-Airy$_\kappa$ degeneration, and 4d $\mathcal{N} = 2$ $SU(2)$ SYM charge projection.
5. Exponential-network detour matrices, `expNetParallelTransport`, degree-0 equivariant trace,
   homology identifications, agreement with `qMathieuClusterTrace`, and a non-vacuity witness.
-/

namespace Papers.arxiv_2406_00175

public section

open Complex
open LaurentPolynomial (C T)

/-! ### 1. The $q$-Mathieu Equation, Companion Matrix, WKB Curve, and Branch Points -/

/-- The involutive WKB potential $T_0(x) = \frac{1}{2}(-\tau(x + x^{-1}) + \kappa)$ of the
$q$-Mathieu equation. -/
noncomputable def qMathieuPotential (τ κ x : ℂ) : ℂ := (-τ * (x + x⁻¹) + κ) / 2

theorem qMathieuPotential_def (τ κ : ℂ) :
    qMathieuPotential τ κ = fun x ↦ (-τ * (x + x⁻¹) + κ) / 2 := by rfl

@[simp] theorem qMathieuPotential_apply (τ κ x : ℂ) :
    qMathieuPotential τ κ x = (-τ * (x + x⁻¹) + κ) / 2 := by rfl

theorem two_mul_qMathieuPotential (τ κ x : ℂ) :
    2 * qMathieuPotential τ κ x = -τ * (x + x⁻¹) + κ := by rw [qMathieuPotential_apply]; ring

/-- Solution predicate for the $q$-Mathieu difference equation with parameters `(q, τ, κ)`. -/
def IsQMathieuSolution (q τ κ : ℂ) (ψ : ℂ → ℂ) : Prop :=
  IsInvolutiveQDE q (qMathieuPotential τ κ) ψ

@[simp] theorem isQMathieuSolution_iff (q τ κ : ℂ) (ψ : ℂ → ℂ) :
    IsQMathieuSolution q τ κ ψ ↔
      ∀ x : ℂ, ψ (q * x) + ψ (q⁻¹ * x) = (-τ * (x + x⁻¹) + κ) * ψ x := by
  simp only [IsQMathieuSolution, isInvolutiveQDE_iff, two_mul_qMathieuPotential]

/-- The $2 \times 2$ companion matrix
$A(x) = \begin{pmatrix} 0 & 1 \\ -1 & \kappa - \tau(qx + q^{-1}x^{-1}) \end{pmatrix}$ of the
$q$-Mathieu linear system $\Psi(qx) = A(x)\Psi(x)$. -/
noncomputable def qMathieuCompanionMatrix (q τ κ x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -1 else κ - τ * (q * x + q⁻¹ * x⁻¹))

theorem qMathieuCompanionMatrix_def (q τ κ : ℂ) :
    qMathieuCompanionMatrix q τ κ = fun x ↦ Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -1 else κ - τ * (q * x + q⁻¹ * x⁻¹)) := by rfl

@[simp] theorem qMathieuCompanionMatrix_apply (q τ κ x : ℂ) (i j : Fin 2) :
    qMathieuCompanionMatrix q τ κ x i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -1 else κ - τ * (q * x + q⁻¹ * x⁻¹)) := by rfl

/-- The $q$-Mathieu companion matrix coincides with `involutiveCompanionMatrix`. -/
theorem qMathieuCompanionMatrix_eq_involutiveCompanionMatrix (q τ κ x : ℂ) :
    qMathieuCompanionMatrix q τ κ x = involutiveCompanionMatrix q (qMathieuPotential τ κ) x := by
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp | 0, 1 => simp | 1, 0 => simp
  | 1, 1 =>
    simp only [qMathieuCompanionMatrix_apply, involutiveCompanionMatrix_apply_11,
      two_mul_qMathieuPotential, mul_inv_rev, Fin.isValue, one_ne_zero, ↓reduceIte]
    ring

/-- The $q$-Mathieu companion matrix has unit determinant. -/
@[simp] theorem det_qMathieuCompanionMatrix (q τ κ x : ℂ) :
    (qMathieuCompanionMatrix q τ κ x).det = 1 := by
  rw [qMathieuCompanionMatrix_eq_involutiveCompanionMatrix, det_involutiveCompanionMatrix]

/-- The trace of the $q$-Mathieu companion matrix is $\kappa - \tau(qx + q^{-1}x^{-1})$. -/
@[simp] theorem trace_qMathieuCompanionMatrix (q τ κ x : ℂ) :
    (qMathieuCompanionMatrix q τ κ x).trace = κ - τ * (q * x + q⁻¹ * x⁻¹) := by
  rw [Matrix.trace_fin_two]; simp

/-- For `q ≠ 0`, `fundamentalMatrix q ψ₁ ψ₂` solves the $q$-Mathieu linear system if and only if
both `ψ₁` and `ψ₂` solve the $q$-Mathieu difference equation. -/
theorem fundamentalMatrix_shift_qMathieu_iff {q : ℂ} (hq : q ≠ 0) (τ κ : ℂ) (ψ₁ ψ₂ : ℂ → ℂ) :
    (∀ x : ℂ, fundamentalMatrix q ψ₁ ψ₂ (q * x) =
        qMathieuCompanionMatrix q τ κ x * fundamentalMatrix q ψ₁ ψ₂ x) ↔
      IsQMathieuSolution q τ κ ψ₁ ∧ IsQMathieuSolution q τ κ ψ₂ := by
  simp_rw [qMathieuCompanionMatrix_eq_involutiveCompanionMatrix]
  exact fundamentalMatrix_shift_involutive_iff hq (qMathieuPotential τ κ) ψ₁ ψ₂

/-- Characterization of the $q$-Mathieu WKB spectral curve as
$y + y^{-1} + \tau(x + x^{-1}) - \kappa = 0$ in $\mathbb{C}^* \times \mathbb{C}^*$. -/
theorem mem_wkbCurve_qMathieu (τ κ x y : ℂ) :
    (x, y) ∈ wkbCurve (qMathieuPotential τ κ) ↔
      x ≠ 0 ∧ y ≠ 0 ∧ y + y⁻¹ + τ * (x + x⁻¹) - κ = 0 := by
  simp only [mem_wkbCurve, two_mul_qMathieuPotential]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- Rescaling of the $q$-Mathieu potential under $x \mapsto -2x/\tau$ and $\kappa \mapsto 2\kappa$,
giving the $q$-Airy$_\kappa$ potential plus $\tau^2 / (2x)$. -/
theorem qMathieuPotential_degeneration_qAiryKappa {τ x : ℂ} (hτ : τ ≠ 0) (hx : x ≠ 0) (κ : ℂ) :
    2 * qMathieuPotential τ (2 * κ) (-2 * x / τ) = 2 * (x + κ) + τ ^ 2 / (2 * x) := by
  rw [two_mul_qMathieuPotential]
  have h2x : (2 : ℂ) * x ≠ 0 := mul_ne_zero two_ne_zero hx
  field_simp [hτ, hx, h2x]; ring

/-- In the limit $\tau \to 0$ (through nonzero $\tau$), the rescaled $q$-Mathieu potential
converges to the $q$-Airy$_\kappa$ potential $2(x + \kappa)$. -/
theorem tendsto_qMathieuPotential_qAiryKappa {x : ℂ} (hx : x ≠ 0) (κ : ℂ) :
    Filter.Tendsto (fun τ : ℂ ↦ 2 * qMathieuPotential τ (2 * κ) (-2 * x / τ))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (2 * (x + κ))) := by
  have hcont : Filter.Tendsto (fun τ : ℂ ↦ 2 * (x + κ) + τ ^ 2 / (2 * x))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds (2 * (x + κ))) := by
    have hlim : Filter.Tendsto (fun τ : ℂ ↦ 2 * (x + κ) + τ ^ 2 / (2 * x))
        (nhds (0 : ℂ)) (nhds (2 * (x + κ) + (0 : ℂ) ^ 2 / (2 * x))) :=
      tendsto_const_nhds.add ((Filter.tendsto_id.pow 2).div_const _)
    simpa using hlim.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (qMathieuPotential_degeneration_qAiryKappa hτ hx κ).symm

/-- Degeneration of the $q$-Mathieu potential to the $q$-hypergeometric potential at
$\kappa = 0$ and $\tau = -2 Q^{-1}$. -/
theorem qMathieuPotential_degeneration_hypergeometric (Q w : ℂ) :
    2 * qMathieuPotential (-2 * Q⁻¹) 0 w = 2 * Q⁻¹ * (w + w⁻¹) := by
  rw [two_mul_qMathieuPotential]; ring

/-- Characterization of the degenerated $q$-Mathieu WKB curve at $\kappa = 0$ and
$\tau = -2 Q^{-1}$. -/
theorem mem_wkbCurve_qMathieu_hypergeometric (Q w y : ℂ) :
    (w, y) ∈ wkbCurve (qMathieuPotential (-2 * Q⁻¹) 0) ↔
      w ≠ 0 ∧ y ≠ 0 ∧ y + y⁻¹ = 2 * Q⁻¹ * (w + w⁻¹) := by
  simp only [mem_wkbCurve, qMathieuPotential_degeneration_hypergeometric]

private lemma qMathieuPotential_eq_iff {x : ℂ} (hx : x ≠ 0) (τ κ c : ℂ) :
    qMathieuPotential τ κ x = c ↔ τ * x ^ 2 - (κ - 2 * c) * x + τ = 0 := by
  rw [qMathieuPotential_apply]
  constructor
  · intro h
    have h2 := congr_arg (fun z : ℂ ↦ x * z) (show -τ * (x + x⁻¹) + κ = 2 * c by
      linear_combination 2 * h)
    rw [mul_add, show x * (-τ * (x + x⁻¹)) = -τ * (x ^ 2 + x * x⁻¹) by ring,
      mul_inv_cancel₀ hx] at h2
    linear_combination -h2
  · intro h
    have h1 : x * (-τ * (x + x⁻¹) + κ - 2 * c) = 0 := by
      have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx; linear_combination -h - τ * hxinv
    linear_combination (1 / 2 : ℂ) * (mul_eq_zero.mp h1).resolve_left hx

/-- Characterization of the $T_0(x) = 1$ branch-point locus of the $q$-Mathieu curve. -/
theorem qMathieu_branchPoint_plus_iff {x : ℂ} (hx : x ≠ 0) (τ κ : ℂ) :
    qMathieuPotential τ κ x = 1 ↔ τ * x ^ 2 - (κ - 2) * x + τ = 0 := by
  simpa using qMathieuPotential_eq_iff hx τ κ 1

/-- Characterization of the $T_0(x) = -1$ branch-point locus of the $q$-Mathieu curve. -/
theorem qMathieu_branchPoint_minus_iff {x : ℂ} (hx : x ≠ 0) (τ κ : ℂ) :
    qMathieuPotential τ κ x = -1 ↔ τ * x ^ 2 - (κ + 2) * x + τ = 0 := by
  have h := qMathieuPotential_eq_iff hx τ κ (-1)
  rwa [show κ - 2 * (-1 : ℂ) = κ + 2 by ring] at h

/-- Square-root branch points on the $q$-Mathieu WKB curve occur precisely at the roots of
$\tau x^2 - (\kappa - 2)x + \tau = 0$ and $\tau x^2 - (\kappa + 2)x + \tau = 0$. -/
theorem qMathieu_branchPoint_iff {τ κ x y : ℂ} (h : (x, y) ∈ wkbCurve (qMathieuPotential τ κ)) :
    y = y⁻¹ ↔ τ * x ^ 2 - (κ - 2) * x + τ = 0 ∨ τ * x ^ 2 - (κ + 2) * x + τ = 0 := by
  have hx : x ≠ 0 := ((mem_wkbCurve _ _).mp h).1
  rw [wkbCurve_branchPoint_iff h, qMathieu_branchPoint_plus_iff hx,
    qMathieu_branchPoint_minus_iff hx]

private lemma reciprocal_quadratic_roots {τ b Δ : ℂ} (hτ : τ ≠ 0)
    (hΔ : Δ ^ 2 = b ^ 2 - 4 * τ ^ 2) :
    let r₁ := (b - Δ) / (2 * τ); let r₂ := (b + Δ) / (2 * τ)
    r₁ * r₂ = 1 ∧ r₁ + r₂ = b / τ ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 ∧
      ∀ x : ℂ, τ * x ^ 2 - b * x + τ = 0 ↔ x = r₁ ∨ x = r₂ := by
  dsimp only
  set r₁ : ℂ := (b - Δ) / (2 * τ); set r₂ : ℂ := (b + Δ) / (2 * τ)
  have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
  have hprod : r₁ * r₂ = 1 := by dsimp [r₁, r₂]; field_simp [h2τ]; linear_combination -hΔ
  have hsum : r₁ + r₂ = b / τ := by dsimp [r₁, r₂]; field_simp [hτ, h2τ]; ring
  have hfac : ∀ x : ℂ, τ * x ^ 2 - b * x + τ = τ * (x - r₁) * (x - r₂) := fun x ↦ by
    have hτsum : τ * (r₁ + r₂) = b := by rw [hsum, mul_div_cancel₀ _ hτ]
    linear_combination x * hτsum - τ * hprod
  refine ⟨hprod, hsum, left_ne_zero_of_mul_eq_one hprod, right_ne_zero_of_mul_eq_one hprod,
    fun x ↦ ?_⟩
  rw [hfac x]; simp [hτ, mul_eq_zero, sub_eq_zero]

/-- Exact quadratic formulas and Vieta identities for the two $T_0(x) = 1$ branch points
$x_1, x_2 = (\kappa - 2 \mp \Delta_+)/(2\tau)$. -/
theorem qMathieu_branchPoints_plus_roots {τ κ Δp : ℂ} (hτ : τ ≠ 0)
    (hΔ : Δp ^ 2 = (κ - 2) ^ 2 - 4 * τ ^ 2) :
    let x₁ := (κ - 2 - Δp) / (2 * τ); let x₂ := (κ - 2 + Δp) / (2 * τ)
    x₁ * x₂ = 1 ∧ x₁ + x₂ = (κ - 2) / τ ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
      qMathieuPotential τ κ x₁ = 1 ∧ qMathieuPotential τ κ x₂ = 1 ∧
      ∀ x : ℂ, x ≠ 0 → (qMathieuPotential τ κ x = 1 ↔ x = x₁ ∨ x = x₂) := by
  obtain ⟨hprod, hsum, hx₁, hx₂, hiff⟩ := reciprocal_quadratic_roots hτ hΔ
  have hpot := fun x (hx : x ≠ 0) ↦ (qMathieu_branchPoint_plus_iff hx τ κ).trans (hiff x)
  exact ⟨hprod, hsum, hx₁, hx₂, (hpot _ hx₁).2 (Or.inl rfl), (hpot _ hx₂).2 (Or.inr rfl), hpot⟩

/-- Exact quadratic formulas and Vieta identities for the two $T_0(x) = -1$ branch points
$x_3, x_4 = (\kappa + 2 \mp \Delta_-)/(2\tau)$. -/
theorem qMathieu_branchPoints_minus_roots {τ κ Δm : ℂ} (hτ : τ ≠ 0)
    (hΔ : Δm ^ 2 = (κ + 2) ^ 2 - 4 * τ ^ 2) :
    let x₃ := (κ + 2 - Δm) / (2 * τ); let x₄ := (κ + 2 + Δm) / (2 * τ)
    x₃ * x₄ = 1 ∧ x₃ + x₄ = (κ + 2) / τ ∧ x₃ ≠ 0 ∧ x₄ ≠ 0 ∧
      qMathieuPotential τ κ x₃ = -1 ∧ qMathieuPotential τ κ x₄ = -1 ∧
      ∀ x : ℂ, x ≠ 0 → (qMathieuPotential τ κ x = -1 ↔ x = x₃ ∨ x = x₄) := by
  obtain ⟨hprod, hsum, hx₃, hx₄, hiff⟩ := reciprocal_quadratic_roots hτ hΔ
  have hpot := fun x (hx : x ≠ 0) ↦ (qMathieu_branchPoint_minus_iff hx τ κ).trans (hiff x)
  exact ⟨hprod, hsum, hx₃, hx₄, (hpot _ hx₃).2 (Or.inl rfl), (hpot _ hx₄).2 (Or.inr rfl), hpot⟩

/-! ### 2. Monodromy Matrix $M_{\mathcal{P}}$, Laurent Lift, Infinite Blocks, and Trace -/

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r k ↦ if r = 0 then (if k = 0 then a else b) else (if k = 0 then c else d)

private lemma mat2_mul {R : Type*} [Semiring R] (a b c d e f g h : R) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  refine Matrix.ext fun r k ↦ ?_
  match r, k with
  | 0, 0 => simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul8_congr {M : Type*} [Mul M] {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂ g₁ g₂ h₁ h₂ : M}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) (he : e₁ = e₂) (hf : f₁ = f₂)
    (hg : g₁ = g₂) (hh : h₁ = h₂) :
    a₁ * b₁ * c₁ * d₁ * e₁ * f₁ * g₁ * h₁ = a₂ * b₂ * c₂ * d₂ * e₂ * f₂ * g₂ * h₂ := by
  subst_vars; rfl

private lemma monodromy_product_gen {R : Type*} [CommRing R]
    (i x₁ x₂ y₂₁ y₂₁' y₃₁ y₃₁' y₄₂ y₄₂' y₄₃ y₄₃' : R)
    (hi : i ^ 2 = -1) (h₃₁ : y₃₁ * y₃₁' = 1) (h₄₂ : y₄₂ * y₄₂' = 1) (h₄₃ : y₄₃ * y₄₃' = 1) :
    mat2 0 (-i) (-i) (-x₁) * mat2 y₃₁' 0 0 y₃₁ * mat2 (-1) i i 0 *
      mat2 0 (-(i * y₄₃)) (-(i * y₄₃')) 0 * mat2 0 (-i) (-i) (-1) *
      mat2 y₄₂ 0 0 y₄₂' * mat2 (-x₂) i i 0 * mat2 0 (i * y₂₁) (i * y₂₁') 0 =
      mat2 (y₃₁ * y₄₂ * y₄₃ * y₂₁')
        (-i * (y₂₁ * y₃₁ * y₄₃ * y₄₂') * (1 - x₂ * y₄₂ ^ 2))
        (i * (y₄₂ * y₄₃ * y₂₁' * y₃₁') * (1 - x₁ * y₃₁ ^ 2))
        ((y₂₁ * y₃₁' * y₄₂' * y₄₃') *
          (1 + y₄₃ ^ 2 * (1 - x₁ * y₃₁ ^ 2) * (1 - x₂ * y₄₂ ^ 2))) := by
  set M₁ := mat2 0 (-i) (-i) (-x₁); set M₂ := mat2 y₃₁' 0 0 y₃₁
  set M₃ := mat2 (-1) i i 0; set M₄ := mat2 0 (-(i * y₄₃)) (-(i * y₄₃')) 0
  set M₅ := mat2 0 (-i) (-i) (-1); set M₆ := mat2 y₄₂ 0 0 y₄₂'
  set M₇ := mat2 (-x₂) i i 0; set M₈ := mat2 0 (i * y₂₁) (i * y₂₁') 0
  have hL : M₁ * M₂ = mat2 0 (-i * y₃₁) (-i * y₃₁') (-(x₁ * y₃₁)) := by
    simp only [M₁, M₂, mat2_mul]; congr 1 <;> ring
  have hA : M₃ * M₄ * M₅ = mat2 y₄₃ (-i * (y₄₃' + y₄₃)) (-i * y₄₃) (-y₄₃) := by
    simp only [M₃, M₄, M₅, mat2_mul]; congr 1
    · linear_combination -y₄₃ * hi
    · linear_combination (i * y₄₃') * hi
    · linear_combination (i * y₄₃) * hi
    · linear_combination y₄₃ * hi
  have hLA : (M₁ * M₂) * (M₃ * M₄ * M₅) =
      mat2 (-y₃₁ * y₄₃) (i * y₃₁ * y₄₃) (-i * y₄₃ * y₃₁' * (1 - x₁ * y₃₁ ^ 2))
        (-y₃₁' * y₄₃' - y₃₁' * y₄₃ * (1 - x₁ * y₃₁ ^ 2)) := by
    rw [hL, hA, mat2_mul]; congr 1
    · linear_combination (y₃₁ * y₄₃) * hi
    · ring
    · linear_combination -(i * x₁ * y₃₁ * y₄₃) * h₃₁
    · linear_combination (y₃₁' * (y₄₃' + y₄₃)) * hi - (x₁ * y₃₁ * y₄₃) * h₃₁
  have hR : M₆ * M₇ * M₈ = mat2 (-y₄₂ * y₂₁') (-i * x₂ * y₄₂ * y₂₁) 0 (-y₄₂' * y₂₁) := by
    simp only [M₆, M₇, M₈, mat2_mul]; congr 1
    · linear_combination (y₄₂ * y₂₁') * hi
    · ring
    · ring
    · linear_combination (y₄₂' * y₂₁) * hi
  have hgroup : M₁ * M₂ * M₃ * M₄ * M₅ * M₆ * M₇ * M₈ =
      ((M₁ * M₂) * (M₃ * M₄ * M₅)) * (M₆ * M₇ * M₈) := by simp only [Matrix.mul_assoc]
  rw [hgroup, hLA, hR, mat2_mul]; congr 1
  · ring
  · linear_combination -(i * x₂ * y₂₁ * y₃₁ * y₄₂ * y₄₃) * h₄₂
  · ring
  · linear_combination (x₂ * y₂₁ * y₃₁' * y₄₂ * y₄₃ * (1 - x₁ * y₃₁ ^ 2)) * hi -
      (y₂₁ * y₃₁' * y₄₂' * y₄₃ * (1 - x₁ * y₃₁ ^ 2) * (1 - x₂ * y₄₂ ^ 2)) * h₄₃ +
      (x₂ * y₂₁ * y₃₁' * y₄₂ * y₄₃ * (1 - x₁ * y₃₁ ^ 2)) * h₄₂

/-- The WKB monodromy matrix around the puncture at $x = 0$ for the $q$-Mathieu equation:
$M_{\mathcal{P}} = [S^{(-1)}(\xi_1)]^{-1} U_{31}^{-1} S^{(0)} U_{43}^{-1} [S^{(0)}]^{-1}
U_{42} S^{(1)}(\xi_2) U_{21}$. -/
noncomputable def qMathieuMonodromy (ξ₁ ξ₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesMatrixInv ξ₁ (-1) * (transportDiag Y₃₁)⁻¹ * stokesMatrix 1 0 *
    (transportOffDiag Y₄₃)⁻¹ * stokesMatrixInv 1 0 * transportDiag Y₄₂ *
    stokesMatrix ξ₂ 1 * transportOffDiag Y₂₁

theorem qMathieuMonodromy_def (ξ₁ ξ₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ) :
    qMathieuMonodromy ξ₁ ξ₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ =
      stokesMatrixInv ξ₁ (-1) * (transportDiag Y₃₁)⁻¹ * stokesMatrix 1 0 *
        (transportOffDiag Y₄₃)⁻¹ * stokesMatrixInv 1 0 * transportDiag Y₄₂ *
        stokesMatrix ξ₂ 1 * transportOffDiag Y₂₁ := by rfl

/-- Exact entry-by-entry evaluation of the $q$-Mathieu WKB monodromy matrix $M_{\mathcal{P}}$. -/
theorem qMathieuMonodromy_eq (ξ₁ ξ₂ : ℂ) {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) :
    qMathieuMonodromy ξ₁ ξ₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁
          else -I * (Y₂₁ * Y₃₁ * Y₄₃ / Y₄₂) * (1 - ξ₂ * Y₄₂ ^ 2)
        else
          if j = 0 then I * (Y₄₂ * Y₄₃ / (Y₂₁ * Y₃₁)) * (1 - ξ₁⁻¹ * Y₃₁ ^ 2)
          else (Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃)) *
            (1 + Y₄₃ ^ 2 * (1 - ξ₁⁻¹ * Y₃₁ ^ 2) * (1 - ξ₂ * Y₄₂ ^ 2)) := by
  have hgen := monodromy_product_gen I ξ₁⁻¹ ξ₂ Y₂₁ Y₂₁⁻¹ Y₃₁ Y₃₁⁻¹ Y₄₂ Y₄₂⁻¹ Y₄₃ Y₄₃⁻¹
    I_sq (mul_inv_cancel₀ hY₃₁) (mul_inv_cancel₀ hY₄₂) (mul_inv_cancel₀ hY₄₃)
  refine (Eq.trans ?_ hgen).trans ?_
  · rw [qMathieuMonodromy_def, transportDiag_inv_eq hY₃₁, transportOffDiag_inv_eq hY₄₃]
    refine mul8_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · refine Matrix.ext fun r c ↦ ?_
      match r, c with
      | 0, 0 => simp [mat2] | 0, 1 => simp [mat2] | 1, 0 => simp [mat2] | 1, 1 => simp [mat2]
  · refine Matrix.ext fun r c ↦ ?_
    match r, c with
    | 0, 0 => simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, div_eq_mul_inv]
    | 0, 1 =>
      simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, div_eq_mul_inv]
    | 1, 0 =>
      simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, div_eq_mul_inv,
        mul_inv_rev]; ring
    | 1, 1 =>
      simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, div_eq_mul_inv,
        mul_inv_rev]; ring

/-- The $q$-Mathieu monodromy matrix has unit determinant. -/
theorem det_qMathieuMonodromy (ξ₁ ξ₂ : ℂ) {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) :
    (qMathieuMonodromy ξ₁ ξ₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃).det = 1 := by
  rw [qMathieuMonodromy_def]
  simp only [Matrix.det_mul, det_stokesMatrixInv, det_stokesMatrix, transportDiag_inv_eq hY₃₁,
    transportOffDiag_inv_eq hY₄₃, Matrix.det_neg, Fintype.card_fin,
    det_transportDiag (inv_ne_zero hY₃₁), det_transportDiag hY₄₂,
    det_transportOffDiag hY₄₃, det_transportOffDiag hY₂₁]
  norm_num

/-- Exact 6-term trace of the $q$-Mathieu monodromy matrix $M_{\mathcal{P}}$. -/
theorem trace_qMathieuMonodromy (ξ₁ ξ₂ : ℂ) {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) :
    (qMathieuMonodromy ξ₁ ξ₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃).trace =
      Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * (ξ₂ / ξ₁) + Y₄₃ * Y₂₁ / (Y₃₁ * Y₄₂) +
        Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃) + Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁ -
        Y₄₂ * Y₄₃ * Y₂₁ / Y₃₁ * ξ₂ - Y₃₁ * Y₄₃ * Y₂₁ / Y₄₂ * ξ₁⁻¹ := by
  rw [qMathieuMonodromy_eq ξ₁ ξ₂ hY₃₁ hY₄₂ hY₄₃, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [div_eq_mul_inv ξ₂ ξ₁]; field_simp [hY₂₁, hY₃₁, hY₄₂, hY₄₃]; ring

/-- Laurent-polynomial lift of the $q$-Mathieu WKB monodromy matrix over $\mathbb{C}[T, T^{-1}]$,
representing $\xi_k = c_k T$ with $c_k = x_k^{-2\pi i/\hbar}$. -/
noncomputable def qMathieuMonodromyLaurent (c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  stokesMatrixLaurentInv c₁ (-1) * (transportDiagLaurent Y₃₁)⁻¹ * stokesMatrixLaurent 1 0 *
    (transportOffDiagLaurent Y₄₃)⁻¹ * stokesMatrixLaurentInv 1 0 * transportDiagLaurent Y₄₂ *
    stokesMatrixLaurent c₂ 1 * transportOffDiagLaurent Y₂₁

theorem qMathieuMonodromyLaurent_def (c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ) :
    qMathieuMonodromyLaurent c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ =
      stokesMatrixLaurentInv c₁ (-1) * (transportDiagLaurent Y₃₁)⁻¹ * stokesMatrixLaurent 1 0 *
        (transportOffDiagLaurent Y₄₃)⁻¹ * stokesMatrixLaurentInv 1 0 * transportDiagLaurent Y₄₂ *
        stokesMatrixLaurent c₂ 1 * transportOffDiagLaurent Y₂₁ := by rfl

/-- The Laurent-polynomial $q$-Mathieu monodromy matrix has unit determinant. -/
theorem det_qMathieuMonodromyLaurent (c₁ c₂ : ℂ) {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) :
    (qMathieuMonodromyLaurent c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃).det = 1 := by
  rw [qMathieuMonodromyLaurent_def]
  simp only [Matrix.det_mul, det_stokesMatrixLaurentInv, det_stokesMatrixLaurent,
    transportDiagLaurent_inv_eq hY₃₁, transportOffDiagLaurent_inv_eq hY₄₃, Matrix.det_neg,
    Fintype.card_fin, det_transportDiagLaurent (inv_ne_zero hY₃₁), det_transportDiagLaurent hY₄₂,
    det_transportOffDiagLaurent hY₄₃, det_transportOffDiagLaurent hY₂₁]
  norm_num

private lemma laurent_C_mul_C (a b : ℂ) : C a * C b = C (a * b) := (map_mul C a b).symm

private lemma laurent_coeff_add (p q : LaurentPolynomial ℂ) (n : ℤ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by simp

private lemma laurent_coeff_C (a : ℂ) (n : ℤ) : (C a).coeff n = if n = 0 then a else 0 := by
  have h := coeff_C_mul_T a 0 n; rwa [LaurentPolynomial.T_zero, mul_one] at h

private lemma laurent_T_neg_one_mul_T_one : (T (-1) : LaurentPolynomial ℂ) * T 1 = 1 := by
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- Exact Laurent-polynomial expansion of every entry of `qMathieuMonodromyLaurent`, decomposed
into its $T^0$, $T^1$, and $T^{-1}$ terms. -/
theorem qMathieuMonodromyLaurent_eq (c₁ c₂ : ℂ) {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) :
    qMathieuMonodromyLaurent c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then C (Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁)
          else C (-I * Y₂₁ * Y₃₁ * Y₄₃ / Y₄₂) + C (I * c₂ * Y₂₁ * Y₃₁ * Y₄₃ * Y₄₂) * T 1
        else
          if j = 0 then
            C (I * Y₄₂ * Y₄₃ / (Y₂₁ * Y₃₁)) + C (-I * c₁⁻¹ * Y₄₂ * Y₄₃ * Y₃₁ / Y₂₁) * T (-1)
          else C ((Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃)) *
              (1 + Y₄₃ ^ 2 * (1 + (c₂ / c₁) * Y₃₁ ^ 2 * Y₄₂ ^ 2))) +
            C (-c₂ * Y₂₁ * Y₄₂ * Y₄₃ / Y₃₁) * T 1 +
            C (-c₁⁻¹ * Y₂₁ * Y₃₁ * Y₄₃ / Y₄₂) * T (-1) := by
  have hCi : (C I : LaurentPolynomial ℂ) ^ 2 = -1 := by
    rw [sq, laurent_C_mul_C, I_mul_I, map_neg, map_one]
  have hCinv : ∀ {y : ℂ}, y ≠ 0 → C y * C y⁻¹ = 1 := fun {y} hy ↦ by
    rw [laurent_C_mul_C, mul_inv_cancel₀ hy, map_one]
  have hCsq : ∀ {y : ℂ}, y ≠ 0 → C y⁻¹ * C y ^ 2 = C y := fun {y} hy ↦ by
    rw [← map_pow, laurent_C_mul_C]; congr 1; field_simp [hy]
  have hgen := monodromy_product_gen (C I) (C c₁⁻¹ * T (-1)) (C c₂ * T 1) (C Y₂₁) (C Y₂₁⁻¹)
    (C Y₃₁) (C Y₃₁⁻¹) (C Y₄₂) (C Y₄₂⁻¹) (C Y₄₃) (C Y₄₃⁻¹)
    hCi (hCinv hY₃₁) (hCinv hY₄₂) (hCinv hY₄₃)
  refine (Eq.trans ?_ hgen).trans ?_
  · rw [qMathieuMonodromyLaurent_def, transportDiagLaurent_inv_eq hY₃₁,
      transportOffDiagLaurent_inv_eq hY₄₃]
    refine mul8_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · refine Matrix.ext fun r c ↦ ?_
      match r, c with
      | 0, 0 => simp [mat2] | 0, 1 => simp [mat2] | 1, 0 => simp [mat2] | 1, 1 => simp [mat2]
  · refine Matrix.ext fun r c ↦ ?_
    match r, c with
    | 0, 0 =>
      simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, laurent_C_mul_C, div_eq_mul_inv]
    | 0, 1 =>
      simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, div_eq_mul_inv,
        map_mul, map_neg]
      linear_combination (C I * C c₂ * C Y₂₁ * C Y₃₁ * C Y₄₃ * T 1) * hCsq hY₄₂
    | 1, 0 =>
      simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, div_eq_mul_inv,
        mul_inv_rev, map_mul, map_neg]
      linear_combination -(C I * C c₁⁻¹ * C Y₄₂ * C Y₄₃ * C Y₂₁⁻¹ * T (-1)) * hCsq hY₃₁
    | 1, 1 =>
      simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, div_eq_mul_inv,
        mul_inv_rev, map_mul, map_neg, map_add, map_one, map_pow]
      linear_combination
        (C Y₂₁ * C Y₃₁⁻¹ * C Y₄₂⁻¹ * C Y₄₃⁻¹ * C Y₄₃ ^ 2 * C c₁⁻¹ * C Y₃₁ ^ 2 * C c₂ * C Y₄₂ ^ 2) *
          laurent_T_neg_one_mul_T_one -
        (C Y₂₁ * C Y₃₁⁻¹ * C c₂ * C Y₄₃ * T 1) * hCsq hY₄₂ -
        (C Y₂₁ * C Y₃₁⁻¹ * C Y₄₂⁻¹ * C c₂ * C Y₄₂ ^ 2 * T 1) * hCsq hY₄₃ -
        (C Y₂₁ * C Y₄₂⁻¹ * C c₁⁻¹ * C Y₄₃ * T (-1)) * hCsq hY₃₁ -
        (C Y₂₁ * C Y₃₁⁻¹ * C Y₄₂⁻¹ * C c₁⁻¹ * C Y₃₁ ^ 2 * T (-1)) * hCsq hY₄₃

/-- Exact 4-term equivariant monodromy trace of the $q$-Mathieu equation, retaining only the
basepoint-independent $T^0$ terms. -/
theorem equivariantTrace_qMathieuMonodromyLaurent (c₁ c₂ : ℂ) {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) :
    equivariantTrace (qMathieuMonodromyLaurent c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃) =
      Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * (c₂ / c₁) + Y₄₃ * Y₂₁ / (Y₃₁ * Y₄₂) +
        Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃) + Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁ := by
  rw [equivariantTrace_eq_sum, qMathieuMonodromyLaurent_eq c₁ c₂ hY₃₁ hY₄₂ hY₄₃]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, laurent_coeff_add,
    laurent_coeff_C, coeff_C_mul_T_zero, neg_eq_zero, add_zero]
  field_simp [hY₂₁, hY₃₁, hY₄₂, hY₄₃]; ring

private lemma coeff_tridiag (a b c : ℂ) (k : ℤ) :
    (C a + C b * T 1 + C c * T (-1)).coeff k =
      if k = 0 then a else if k = 1 then b else if k = -1 then c else 0 := by
  rw [laurent_coeff_add, laurent_coeff_add, laurent_coeff_C, coeff_C_mul_T, coeff_C_mul_T]
  split_ifs <;> first | omega | ring

/-- Exact $\mathbb{Z} \times \mathbb{Z}$ infinite-dimensional block decomposition of
`qMathieuMonodromyLaurent`, giving the $\delta_{m, n}$, $\delta_{m, n + 1}$, and
$\delta_{m, n - 1}$ blocks explicitly (and $0$ off the tridiagonal band). -/
theorem toInfiniteMonodromy_qMathieuMonodromyLaurent (c₁ c₂ : ℂ) {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) (m n : ℤ) :
    toInfiniteMonodromy (qMathieuMonodromyLaurent c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃) m n =
      if m = n then
        Matrix.of fun i j ↦
          if i = 0 then
            if j = 0 then Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁ else -I * Y₂₁ * Y₃₁ * Y₄₃ / Y₄₂
          else
            if j = 0 then I * Y₄₂ * Y₄₃ / (Y₂₁ * Y₃₁)
            else (Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃)) *
              (1 + Y₄₃ ^ 2 * (1 + (c₂ / c₁) * Y₃₁ ^ 2 * Y₄₂ ^ 2))
      else if m = n + 1 then
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 0 else I * c₂ * Y₂₁ * Y₃₁ * Y₄₃ * Y₄₂)
          else (if j = 0 then 0 else -c₂ * Y₂₁ * Y₄₂ * Y₄₃ / Y₃₁)
      else if m = n - 1 then
        Matrix.of fun i j ↦
          if i = 0 then 0
          else if j = 0 then -I * c₁⁻¹ * Y₄₂ * Y₄₃ * Y₃₁ / Y₂₁
          else -c₁⁻¹ * Y₂₁ * Y₃₁ * Y₄₃ / Y₄₂
      else 0 := by
  rw [qMathieuMonodromyLaurent_eq c₁ c₂ hY₃₁ hY₄₂ hY₄₃]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [toInfiniteMonodromy_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, laurent_coeff_C]
    split_ifs <;> first | rfl | omega
  | 0, 1 =>
    simp only [toInfiniteMonodromy_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      laurent_coeff_add, laurent_coeff_C, coeff_C_mul_T]
    split_ifs <;> first | omega | simp
  | 1, 0 =>
    simp only [toInfiniteMonodromy_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      laurent_coeff_add, laurent_coeff_C, coeff_C_mul_T]
    split_ifs <;> first | omega | simp
  | 1, 1 =>
    simp only [toInfiniteMonodromy_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      coeff_tridiag]
    split_ifs <;> first | rfl | omega

/-! ### 3. Diagonal-Lift Cluster Transports and Voros-to-Cluster Dictionary -/

/-- Exact diagonal-lift parallel transport for the cycle $\gamma_3$. -/
theorem qMathieu_diagTransport_gamma3 (Y₂₁ : ℂ) {Y₃₁ : ℂ} (hY₃₁ : Y₃₁ ≠ 0) (Y₄₂ : ℂ) :
    transportDiag Y₄₂ * branchCutMatrix * transportOffDiag Y₂₁ * branchCutMatrix *
        (transportDiag Y₃₁)⁻¹ * branchCutMatrix =
      transportDiag (Y₃₁ * Y₄₂ / Y₂₁) := by
  have hgroup :
      transportDiag Y₄₂ * branchCutMatrix * transportOffDiag Y₂₁ * branchCutMatrix *
          (transportDiag Y₃₁)⁻¹ * branchCutMatrix =
        transportDiag Y₄₂ * (branchCutMatrix * transportOffDiag Y₂₁) *
          ((branchCutMatrix * (transportDiag Y₃₁)⁻¹) * branchCutMatrix) := by
    simp only [Matrix.mul_assoc]
  rw [hgroup, transportDiag_inv_eq hY₃₁, branchCutMatrix_mul_transportOffDiag,
    branchCutMatrix_mul_transportDiag, inv_inv, transportOffDiag_mul_branchCutMatrix]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, transportDiag_mul]; congr 1; ring

/-- Exact diagonal-lift parallel transport for the cycle $\gamma_1$ (without the logarithmic-cut
shift factor), yielding $-\tilde{U}((Y_{31} Y_{43} Y_{42})^{-1})$. -/
theorem qMathieu_diagTransport_gamma1 {Y₃₁ Y₄₃ : ℂ} (hY₃₁ : Y₃₁ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0)
    (Y₄₂ : ℂ) :
    (transportDiag Y₃₁)⁻¹ * branchCutMatrix * (transportOffDiag Y₄₃)⁻¹ * branchCutMatrix *
        transportDiag Y₄₂ * branchCutMatrix =
      -transportDiag ((Y₃₁ * Y₄₃ * Y₄₂)⁻¹) := by
  rw [transportDiag_inv_eq hY₃₁, transportOffDiag_inv_eq hY₄₃]
  have hgroup :
      transportDiag Y₃₁⁻¹ * branchCutMatrix * (-transportOffDiag Y₄₃) * branchCutMatrix *
          transportDiag Y₄₂ * branchCutMatrix =
        -(transportDiag Y₃₁⁻¹ * (branchCutMatrix * transportOffDiag Y₄₃) *
          ((branchCutMatrix * transportDiag Y₄₂) * branchCutMatrix)) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [hgroup, branchCutMatrix_mul_transportOffDiag, branchCutMatrix_mul_transportDiag,
    transportOffDiag_mul_branchCutMatrix]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, transportDiag_mul]
  congr 2; simp only [mul_inv_rev]; ring

/-- The 4-term cluster-coordinate monodromy trace in terms of half-charge coordinates
$x_k = X_{\gamma_k / 2}$ and $s_{D0} = X_{\gamma_{D0} / 2}$. -/
noncomputable def qMathieuClusterTrace (x₁ x₂ x₃ x₄ sD0 : ℂ) : ℂ :=
  x₃ * x₄ + (x₃ * x₄)⁻¹ + x₁⁻¹ * x₂ * sD0 + x₁ * x₂⁻¹ * sD0⁻¹ * (x₂ ^ 2 * x₄ ^ 2)

theorem qMathieuClusterTrace_def (x₁ x₂ x₃ x₄ sD0 : ℂ) :
    qMathieuClusterTrace x₁ x₂ x₃ x₄ sD0 =
      x₃ * x₄ + (x₃ * x₄)⁻¹ + x₁⁻¹ * x₂ * sD0 + x₁ * x₂⁻¹ * sD0⁻¹ * (x₂ ^ 2 * x₄ ^ 2) := by rfl

/-- Exact Voros-to-cluster dictionary matching `qMathieuClusterTrace` to the equivariant monodromy
trace, with half-charge coordinates satisfying
$X_{\gamma_1 + \gamma_2 + \gamma_3 + \gamma_4} = X_{\gamma_{D0}}$. -/
theorem qMathieu_cluster_voros_dictionary {Y₂₁ Y₃₁ Y₄₂ Y₄₃ r rHalf sD0 : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0)
    (hrHalf : rHalf ≠ 0) (hsD0 : sD0 ≠ 0) (hr : rHalf ^ 2 = r) :
    let x₁ := sD0 / (Y₃₁ * Y₄₂ * Y₄₃ * rHalf); let x₂ := Y₂₁ * rHalf
    let x₃ := Y₃₁ * Y₄₂ / Y₂₁; let x₄ := Y₄₃
    x₁ * x₂ * x₃ * x₄ = sD0 ∧ x₁ ^ 2 * x₂ ^ 2 * x₃ ^ 2 * x₄ ^ 2 = sD0 ^ 2 ∧
      qMathieuClusterTrace x₁ x₂ x₃ x₄ sD0 =
        Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * r + Y₄₃ * Y₂₁ / (Y₃₁ * Y₄₂) +
          Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃) + Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁ := by
  dsimp only
  refine ⟨by field_simp [hY₂₁, hY₃₁, hY₄₂, hY₄₃, hrHalf],
    by field_simp [hY₂₁, hY₃₁, hY₄₂, hY₄₃, hrHalf], ?_⟩
  rw [qMathieuClusterTrace_def, ← hr]; field_simp [hY₂₁, hY₃₁, hY₄₂, hY₄₃, hrHalf, hsD0]; ring

/-- Direct equality between `equivariantTrace (qMathieuMonodromyLaurent ...)` and
`qMathieuClusterTrace` when $r_{\mathrm{half}}^2 = c_2 / c_1$. -/
theorem equivariantTrace_qMathieu_eq_clusterTrace {c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃ rHalf sD0 : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0)
    (hrHalf : rHalf ≠ 0) (hsD0 : sD0 ≠ 0) (hr : rHalf ^ 2 = c₂ / c₁) :
    equivariantTrace (qMathieuMonodromyLaurent c₁ c₂ Y₂₁ Y₃₁ Y₄₂ Y₄₃) =
      qMathieuClusterTrace (sD0 / (Y₃₁ * Y₄₂ * Y₄₃ * rHalf)) (Y₂₁ * rHalf)
        (Y₃₁ * Y₄₂ / Y₂₁) Y₄₃ sD0 := by
  rw [equivariantTrace_qMathieuMonodromyLaurent c₁ c₂ hY₂₁ hY₃₁ hY₄₂ hY₄₃,
    (qMathieu_cluster_voros_dictionary hY₂₁ hY₃₁ hY₄₂ hY₄₃ hrHalf hsD0 hr).2.2]

/-- Under the reciprocal $r$-sign convention
$X_{\gamma_1} = X_{D0} r / (Y_{31}^2 Y_{42}^2 Y_{43}^2)$ and $X_{\gamma_2} = Y_{21}^2 / r$,
the product relation $X_{\gamma_1} X_{\gamma_2} X_{\gamma_3} X_{\gamma_4} = X_{D0}$ and the
fourth trace term still hold, while $X_{-\gamma_1 + \gamma_2 + \gamma_{D0}}$ acquires $r^{-2}$
instead of $r^2$. -/
theorem qMathieu_cluster_voros_reciprocal_r_sign {Y₂₁ Y₃₁ Y₄₂ Y₄₃ r XD0 : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0)
    (hr : r ≠ 0) (hXD0 : XD0 ≠ 0) :
    let X₁ := XD0 * r / (Y₃₁ ^ 2 * Y₄₂ ^ 2 * Y₄₃ ^ 2); let X₂ := Y₂₁ ^ 2 / r
    let X₃ := (Y₃₁ * Y₄₂ / Y₂₁) ^ 2; let X₄ := Y₄₃ ^ 2
    X₁ * X₂ * X₃ * X₄ = XD0 ∧
      X₁⁻¹ * X₂ * XD0 = (Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁) ^ 2 * r⁻¹ ^ 2 ∧
      X₁ * X₂⁻¹ * XD0⁻¹ * (X₂ * X₄) ^ 2 = (Y₄₃ * Y₂₁ / (Y₃₁ * Y₄₂)) ^ 2 := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> field_simp [hY₂₁, hY₃₁, hY₄₂, hY₄₃, hr, hXD0]

/-! ### 4. D-Brane Charge Lattice, $q$-Painlevé Form, $q$-Airy$_\kappa$ Limit, and 4d SYM -/

/-- The D0-brane charge $(1, 0, 0, 0)$ in the basis $(D0, D2_f, D2_b, D4)$ of $\mathbb{Z}^4$. -/
def chargeD0 : Fin 4 → ℤ := ![1, 0, 0, 0]

/-- The basis charge $\gamma_1 = D0 + D4$ in the basis $(D0, D2_f, D2_b, D4)$. -/
def chargeGamma1 : Fin 4 → ℤ := ![1, 0, 0, 1]

/-- The basis charge $\gamma_2 = D2_f - D4$ in the basis $(D0, D2_f, D2_b, D4)$. -/
def chargeGamma2 : Fin 4 → ℤ := ![0, 1, 0, -1]

/-- The basis charge $\gamma_3 = -D0 - D2_f + D2_b - D4$ in the basis $(D0, D2_f, D2_b, D4)$. -/
def chargeGamma3 : Fin 4 → ℤ := ![-1, -1, 1, -1]

/-- The basis charge $\gamma_4 = D0 - D2_b + D4$ in the basis $(D0, D2_f, D2_b, D4)$. -/
def chargeGamma4 : Fin 4 → ℤ := ![1, 0, -1, 1]

/-- The four basis charges sum to the D0-brane charge. -/
theorem chargeGamma_sum_eq_chargeD0 :
    chargeGamma1 + chargeGamma2 + chargeGamma3 + chargeGamma4 = chargeD0 := by
  ext i; fin_cases i <;> decide

/-- Doubled D-brane charge of the first monodromy term: $\gamma_3 + \gamma_4 = -D2_f$. -/
theorem chargeGamma3_add_chargeGamma4 : chargeGamma3 + chargeGamma4 = ![0, -1, 0, 0] := by
  ext i; fin_cases i <;> decide

/-- Doubled D-brane charge of the third monodromy term:
$-\gamma_1 + \gamma_2 + \gamma_{D0} = D2_f - 2 D4$. -/
theorem chargeGamma2_sub_chargeGamma1_add_chargeD0 :
    -chargeGamma1 + chargeGamma2 + chargeD0 = ![0, 1, 0, -2] := by
  ext i; fin_cases i <;> decide

/-- Doubled D-brane charge of the fourth monodromy term:
$(\gamma_1 - \gamma_2 - \gamma_{D0}) + 2(\gamma_2 + \gamma_4) =
2 D0 + D2_f - 2 D2_b + 2 D4$. -/
theorem charge_fourth_term_eq :
    (chargeGamma1 - chargeGamma2 - chargeD0) + 2 • (chargeGamma2 + chargeGamma4) =
      ![2, 1, -2, 2] := by
  ext i; fin_cases i <;> decide

/-- Exact algebraic equivalence between `qMathieuClusterTrace` and the D-brane /
$q$-Painlevé $III_3$ Hamiltonian form. -/
theorem qMathieu_monodromy_dBrane_eq {sD0 sD2f sD2b sD4 : ℂ}
    (hsD0 : sD0 ≠ 0) (hsD2f : sD2f ≠ 0) (hsD2b : sD2b ≠ 0) (hsD4 : sD4 ≠ 0) :
    let xD0 := sD0 ^ 2; let xD2b := sD2b ^ 2; let xD4 := sD4 ^ 2
    let x₁ := sD0 * sD4; let x₂ := sD2f / sD4
    let x₃ := sD2b / (sD0 * sD2f * sD4); let x₄ := sD0 * sD4 / sD2b
    x₁ * x₂ * x₃ * x₄ = sD0 ∧
      qMathieuClusterTrace x₁ x₂ x₃ x₄ sD0 =
        sD2f⁻¹ + sD2f + sD2f / xD4 + (xD0 * sD2f ^ 2 / xD2b) * (xD4 / sD2f) := by
  dsimp only
  refine ⟨by field_simp [hsD0, hsD2f, hsD2b, hsD4], ?_⟩
  rw [qMathieuClusterTrace_def]; field_simp [hsD0, hsD2f, hsD2b, hsD4]

/-- Degeneration substitution to the $q$-Airy$_\kappa$ monodromy trace: setting
$Y_1 = Y_{31} Y_{43}$ and $Y_2 = Y_{42} / Y_{21}$ identifies the two surviving terms with
$(Y_1 Y_2)^{-1} + Y_1 Y_2$ and exhibits the $O(Y_{21}^2)$ and $O(Y_{43}^2)$ factors on the
remaining two terms. -/
theorem qMathieu_trace_qAiryKappa_degeneration {Y₂₁ Y₃₁ Y₄₂ Y₄₃ : ℂ}
    (hY₂₁ : Y₂₁ ≠ 0) (hY₃₁ : Y₃₁ ≠ 0) (hY₄₂ : Y₄₂ ≠ 0) (hY₄₃ : Y₄₃ ≠ 0) (r : ℂ) :
    let Y₁ := Y₃₁ * Y₄₃; let Y₂ := Y₄₂ / Y₂₁
    Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃) + Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁ = (Y₁ * Y₂)⁻¹ + Y₁ * Y₂ ∧
      Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * r + Y₄₃ * Y₂₁ / (Y₃₁ * Y₄₂) +
          Y₂₁ / (Y₃₁ * Y₄₂ * Y₄₃) + Y₃₁ * Y₄₂ * Y₄₃ / Y₂₁ =
        Y₁ * Y₂ * Y₂₁ ^ 2 * r + Y₄₃ ^ 2 / (Y₁ * Y₂) + (Y₁ * Y₂)⁻¹ + Y₁ * Y₂ := by
  dsimp only; refine ⟨?_, ?_⟩ <;> field_simp [hY₂₁, hY₃₁, hY₄₂, hY₄₃]

/-- Projection from the 5d D-brane charge lattice $\mathbb{Z}^4$ (basis $(D0, D2_f, D2_b, D4)$)
to the 4d $\mathcal{N} = 2$ $SU(2)$ SYM electric-magnetic charge lattice $(m, e) \in \mathbb{Z}^2$,
sending $D2_f \mapsto (0, 2)$, $D4 \mapsto (1, 0)$, and $D0, D2_b \mapsto (0, 0)$. -/
def fourDChargeProj : (Fin 4 → ℤ) →+ ℤ × ℤ where
  toFun γ := (γ 3, 2 * γ 1)
  map_zero' := by simp
  map_add' γ₁ γ₂ := by ext <;> simp [mul_add]

@[simp] theorem fourDChargeProj_apply (γ : Fin 4 → ℤ) :
    fourDChargeProj γ = (γ 3, 2 * γ 1) := by rfl

/-- Values of `fourDChargeProj` on the four D-brane basis vectors. -/
theorem fourDChargeProj_basis :
    fourDChargeProj ![1, 0, 0, 0] = (0, 0) ∧ fourDChargeProj ![0, 1, 0, 0] = (0, 2) ∧
      fourDChargeProj ![0, 0, 1, 0] = (0, 0) ∧ fourDChargeProj ![0, 0, 0, 1] = (1, 0) := by
  decide

/-- Under `fourDChargeProj`, the three surviving doubled 4d SYM charges map to $(0, -2)$,
$(0, 2)$, and $(-2, 2)$. -/
theorem fourDChargeProj_surviving_charges :
    fourDChargeProj (chargeGamma3 + chargeGamma4) = (0, -2) ∧
      fourDChargeProj (-(chargeGamma3 + chargeGamma4)) = (0, 2) ∧
      fourDChargeProj (chargeGamma2 - chargeGamma1 + chargeD0) = (-2, 2) := by
  decide

/-- Gaiotto–Moore–Neitzke coordinate identification: under $X_{\mathrm{GMN}} = X_{-\gamma_2}$ and
$Y_{\mathrm{GMN}} = X_{-\gamma_1 + \gamma_{D0}}$, the third surviving 4d term satisfies
$X_{\gamma_2 - \gamma_1 + \gamma_{D0}} = X_{\mathrm{GMN}}^{-1} Y_{\mathrm{GMN}}$. -/
theorem gmn_charge_and_coord_identification {X₁ X₂ XD0 : ℂ} :
    -(-chargeGamma2) + (-chargeGamma1 + chargeD0) = chargeGamma2 - chargeGamma1 + chargeD0 ∧
      let XGMN := X₂⁻¹; let YGMN := X₁⁻¹ * XD0
      XGMN⁻¹ * YGMN = X₁⁻¹ * X₂ * XD0 := by
  refine ⟨by ext i; fin_cases i <;> decide, ?_⟩
  dsimp only; rw [inv_inv]; ring

/-! ### 5. Exponential-Network Nonabelianization Derivation and Non-Vacuity Witness -/

/-- Upper-triangular unipotent detour matrix $\begin{pmatrix} 1 & X T^k \\ 0 & 1 \end{pmatrix}$
over $\mathbb{C}[T, T^{-1}]$ for a trajectory of type $(ij, k)$. -/
noncomputable def expNetDetourUpper (X : ℂ) (k : ℤ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then C X * T k else 0

theorem expNetDetourUpper_def (X : ℂ) (k : ℤ) :
    expNetDetourUpper X k =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then C X * T k else 0 := by rfl

@[simp] theorem expNetDetourUpper_apply (X : ℂ) (k : ℤ) (i j : Fin 2) :
    expNetDetourUpper X k i j = if i = j then 1 else if i = 0 then C X * T k else 0 := by rfl

theorem det_expNetDetourUpper (X : ℂ) (k : ℤ) : (expNetDetourUpper X k).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Lower-triangular unipotent detour matrix $\begin{pmatrix} 1 & 0 \\ X T^k & 1 \end{pmatrix}$
over $\mathbb{C}[T, T^{-1}]$ for a trajectory of type $(ji, k)$. -/
noncomputable def expNetDetourLower (X : ℂ) (k : ℤ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then C X * T k else 0

theorem expNetDetourLower_def (X : ℂ) (k : ℤ) :
    expNetDetourLower X k =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then C X * T k else 0 := by rfl

@[simp] theorem expNetDetourLower_apply (X : ℂ) (k : ℤ) (i j : Fin 2) :
    expNetDetourLower X k i j = if i = j then 1 else if i = 1 then C X * T k else 0 := by rfl

theorem det_expNetDetourLower (X : ℂ) (k : ℤ) : (expNetDetourLower X k).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Exponential-network parallel transport matrix $F(\mathcal{P}, \vartheta)$ combining the four
primary soliton detours $a : (ij, 0)$, $b : (ji, 0)$, $c : (ji, 1)$, and $d : (ij, -1)$. -/
noncomputable def expNetParallelTransport (Xa Xb Xc Xd : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  expNetDetourUpper Xa 0 * expNetDetourLower Xb 0 *
    expNetDetourLower Xc 1 * expNetDetourUpper Xd (-1)

theorem expNetParallelTransport_def (Xa Xb Xc Xd : ℂ) :
    expNetParallelTransport Xa Xb Xc Xd =
      expNetDetourUpper Xa 0 * expNetDetourLower Xb 0 *
        expNetDetourLower Xc 1 * expNetDetourUpper Xd (-1) := by rfl

/-- The exponential-network parallel transport matrix has unit determinant. -/
theorem det_expNetParallelTransport (Xa Xb Xc Xd : ℂ) :
    (expNetParallelTransport Xa Xb Xc Xd).det = 1 := by
  rw [expNetParallelTransport_def]
  simp only [Matrix.det_mul, det_expNetDetourUpper, det_expNetDetourLower, mul_one]

/-- Exact diagonal entries of `expNetParallelTransport`, tracking the logarithmic shift degrees
of all six polynomial trace paths ($0, 0, +1$ on sheet $i$ and $0, 0, -1$ on sheet $j$). -/
theorem expNetParallelTransport_diag (Xa Xb Xc Xd : ℂ) :
    expNetParallelTransport Xa Xb Xc Xd 0 0 = 1 + C (Xa * Xb) + C (Xa * Xc) * T 1 ∧
      expNetParallelTransport Xa Xb Xc Xd 1 1 = 1 + C (Xc * Xd) + C (Xb * Xd) * T (-1) := by
  have hmat :
      expNetParallelTransport Xa Xb Xc Xd =
        mat2 1 (C Xa) 0 1 * mat2 1 0 (C Xb) 1 *
          mat2 1 0 (C Xc * T 1) 1 * mat2 1 (C Xd * T (-1)) 0 1 := by
    rw [expNetParallelTransport_def]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
    · refine Matrix.ext fun r c ↦ ?_
      match r, c with
      | 0, 0 => simp [mat2] | 0, 1 => simp [mat2] | 1, 0 => simp [mat2] | 1, 1 => simp [mat2]
  rw [hmat, mat2_mul, mat2_mul, mat2_mul]
  simp only [mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hT : (T 1 : LaurentPolynomial ℂ) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  refine ⟨by rw [map_mul, map_mul]; ring, ?_⟩
  rw [map_mul, map_mul]; linear_combination (C Xc * C Xd) * hT

/-- The equivariant trace of `expNetParallelTransport` retains precisely the four degree-0 paths
$\mathcal{P}^{(i)}, \mathcal{P}^{(i)} ab, \mathcal{P}^{(j)}, \mathcal{P}^{(j)} cd$, while
$\mathcal{P}^{(i)} ac$ (shift $+1$) and $\mathcal{P}^{(j)} bd$ (shift $-1$) drop out. -/
theorem equivariantTrace_expNetParallelTransport (Xa Xb Xc Xd : ℂ) :
    equivariantTrace (expNetParallelTransport Xa Xb Xc Xd) = 1 + Xa * Xb + 1 + Xc * Xd := by
  rcases expNetParallelTransport_diag Xa Xb Xc Xd with ⟨h00, h11⟩
  rw [equivariantTrace_eq_sum, h00, h11]
  simp only [laurent_coeff_add, LaurentPolynomial.coeff_one, laurent_coeff_C, coeff_C_mul_T_zero,
    ↓reduceIte, one_ne_zero, neg_eq_zero, add_zero]
  ring

/-- Weighted equivariant trace incorporating the suppressed diagonal sheet lifts
$X_{\mathcal{P}^{(i)}}$ and $X_{\mathcal{P}^{(j)}}$. -/
theorem equivariantTrace_weighted_expNetParallelTransport (XPi XPj Xa Xb Xc Xd : ℂ) :
    equivariantTrace (Matrix.diagonal ![C XPi, C XPj] * expNetParallelTransport Xa Xb Xc Xd) =
      XPi + XPi * (Xa * Xb) + XPj + XPj * (Xc * Xd) := by
  rcases expNetParallelTransport_diag Xa Xb Xc Xd with ⟨h00, h11⟩
  rw [equivariantTrace_eq_sum]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, add_zero, zero_add, h00, h11, mul_add, mul_one, ← mul_assoc, laurent_C_mul_C,
    laurent_coeff_add, laurent_coeff_C, coeff_C_mul_T_zero, neg_eq_zero]
  ring

/-- Homology class identifications for the four surviving exponential-network paths on any abelian
charge lattice $H$. -/
theorem expNet_homology_identifications {H : Type*} [AddCommGroup H]
    {γ₁ γ₂ γ₃ γ₄ γD0 Pi Pj ab cd : H}
    (hD0 : γ₁ + γ₂ + γ₃ + γ₄ = γD0) (hPi : 2 • Pi = -(γ₃ + γ₄)) (hPj : 2 • Pj = γ₃ + γ₄)
    (hab : ab = γ₄) (hcd : cd = γ₂) :
    2 • Pi + 2 • ab = (γ₁ - γ₂ - γD0) + 2 • (γ₂ + γ₄) ∧
      2 • Pj + 2 • cd = -γ₁ + γ₂ + γD0 ∧ -(γ₃ + γ₄) = γ₁ + γ₂ - γD0 := by
  have hrel : -(γ₃ + γ₄) = γ₁ + γ₂ - γD0 := by rw [← hD0]; abel
  refine ⟨?_, ?_, hrel⟩
  · rw [hPi, hab, hrel, two_nsmul, two_nsmul]; abel
  · rw [hPj, hcd, ← hD0, two_nsmul]; abel

/-- Under the exponential-network homology identifications, the four-term weighted trace
identically equals `qMathieuClusterTrace`. -/
theorem expNet_trace_eq_localF0_monodromy {x₁ x₂ x₃ x₄ sD0 : ℂ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hx₄ : x₄ ≠ 0)
    (hD0 : x₁ * x₂ * x₃ * x₄ = sD0) :
    let XPi := (x₃ * x₄)⁻¹; let XPj := x₃ * x₄; let Xab := x₄ ^ 2; let Xcd := x₂ ^ 2
    XPi + XPi * Xab + XPj + XPj * Xcd = qMathieuClusterTrace x₁ x₂ x₃ x₄ sD0 := by
  dsimp only; rw [qMathieuClusterTrace_def, ← hD0]; field_simp [hx₁, hx₂, hx₃, hx₄]; ring

/-- Joint non-vacuity witness on concrete non-degenerate parameters: four distinct branch points
on `wkbCurve (qMathieuPotential (5 / 3) 0)`, unit-determinant Laurent monodromy, and exact
agreement among the equivariant trace, `qMathieuClusterTrace`, and the weighted
exponential-network parallel-transport trace. -/
theorem qMathieu_nonvacuity_witness :
    let τ : ℂ := 5 / 3; let κ : ℂ := 0
    let x₁ : ℂ := (-3 - 4 * I) / 5; let x₂ : ℂ := (-3 + 4 * I) / 5
    let x₃ : ℂ := (3 - 4 * I) / 5; let x₄ : ℂ := (3 + 4 * I) / 5
    (x₁, (1 : ℂ)) ∈ wkbCurve (qMathieuPotential τ κ) ∧
      (x₂, (1 : ℂ)) ∈ wkbCurve (qMathieuPotential τ κ) ∧
      (x₃, (-1 : ℂ)) ∈ wkbCurve (qMathieuPotential τ κ) ∧
      (x₄, (-1 : ℂ)) ∈ wkbCurve (qMathieuPotential τ κ) ∧
      x₁ ≠ x₂ ∧ x₃ ≠ x₄ ∧ (qMathieuMonodromyLaurent 1 4 2 3 5 7).det = 1 ∧
      equivariantTrace (qMathieuMonodromyLaurent 1 4 2 3 5 7) =
        qMathieuClusterTrace ((11 : ℂ) / (3 * 5 * 7 * 2)) (2 * 2) (3 * 5 / 2) 7 11 ∧
      equivariantTrace (qMathieuMonodromyLaurent 1 4 2 3 5 7) =
        equivariantTrace (Matrix.diagonal ![C (((3 * 5 / 2 : ℂ) * 7)⁻¹), C ((3 * 5 / 2 : ℂ) * 7)] *
          expNetParallelTransport 7 7 (2 * 2) (2 * 2)) := by
  dsimp only
  have hτ : (5 / 3 : ℂ) ≠ 0 := by norm_num
  have hΔp : ((8 * I / 3 : ℂ)) ^ 2 = (0 - 2) ^ 2 - 4 * (5 / 3 : ℂ) ^ 2 := by
    linear_combination (64 / 9 : ℂ) * I_sq
  have hΔm : ((8 * I / 3 : ℂ)) ^ 2 = (0 + 2) ^ 2 - 4 * (5 / 3 : ℂ) ^ 2 := by
    linear_combination (64 / 9 : ℂ) * I_sq
  obtain ⟨_, _, hx₁, hx₂, hT₁, hT₂, _⟩ := qMathieu_branchPoints_plus_roots hτ hΔp
  obtain ⟨_, _, hx₃, hx₄, hT₃, hT₄, _⟩ := qMathieu_branchPoints_minus_roots hτ hΔm
  rw [show ((0 : ℂ) - 2 - 8 * I / 3) / (2 * (5 / 3)) = (-3 - 4 * I) / 5 by ring] at hx₁ hT₁
  rw [show ((0 : ℂ) - 2 + 8 * I / 3) / (2 * (5 / 3)) = (-3 + 4 * I) / 5 by ring] at hx₂ hT₂
  rw [show ((0 : ℂ) + 2 - 8 * I / 3) / (2 * (5 / 3)) = (3 - 4 * I) / 5 by ring] at hx₃ hT₃
  rw [show ((0 : ℂ) + 2 + 8 * I / 3) / (2 * (5 / 3)) = (3 + 4 * I) / 5 by ring] at hx₄ hT₄
  have h12 : ((-3 - 4 * I) / 5 : ℂ) ≠ (-3 + 4 * I) / 5 := fun h ↦
    mul_ne_zero (by norm_num : (8 / 5 : ℂ) ≠ 0) I_ne_zero (by linear_combination -h)
  have h34 : ((3 - 4 * I) / 5 : ℂ) ≠ (3 + 4 * I) / 5 := fun h ↦
    mul_ne_zero (by norm_num : (8 / 5 : ℂ) ≠ 0) I_ne_zero (by linear_combination -h)
  have hcl := equivariantTrace_qMathieu_eq_clusterTrace
    (c₁ := 1) (c₂ := 4) (Y₂₁ := 2) (Y₃₁ := 3) (Y₄₂ := 5) (Y₄₃ := 7) (rHalf := 2) (sD0 := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hexp := expNet_trace_eq_localF0_monodromy
    (x₁ := (11 : ℂ) / (3 * 5 * 7 * 2)) (x₂ := 2 * 2) (x₃ := 3 * 5 / 2) (x₄ := 7) (sD0 := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(mem_wkbCurve _ _).2 ⟨hx₁, one_ne_zero, by rw [hT₁]; norm_num⟩,
    (mem_wkbCurve _ _).2 ⟨hx₂, one_ne_zero, by rw [hT₂]; norm_num⟩,
    (mem_wkbCurve _ _).2 ⟨hx₃, by norm_num, by rw [hT₃]; norm_num⟩,
    (mem_wkbCurve _ _).2 ⟨hx₄, by norm_num, by rw [hT₄]; norm_num⟩,
    h12, h34,
    det_qMathieuMonodromyLaurent 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hcl, ?_⟩
  rw [hcl, ← hexp, equivariantTrace_weighted_expNetParallelTransport]; ring

end

end Papers.arxiv_2406_00175
