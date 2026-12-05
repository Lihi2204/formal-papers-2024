module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On the spectrum of
   $2\times 2$ Dirac operator with degenerate boundary conditions", arXiv:2402.10606,
   https://arxiv.org/abs/2402.10606. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Dirac Operator with Two-Point Degenerate Boundary Conditions

Defines the ambient Hilbert space $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$, the first-order
Sobolev space $W_1^1[0, \pi]$ via absolute continuity on $[0, \pi]$ (bridged to distributional
weak derivatives via `TauCeti.HasWeakLineDerivOn`), the matrix coefficients $B$ and $V(x)$, the
boundary matrix minors $J_{jk}$, invariants $J_0, J_1, J_2$, degenerate boundary conditions, and
the unbounded Dirac differential operator $\mathbb{L} \mathbf{y} = B \mathbf{y}' + V \mathbf{y}$
as a `LinearPMap` on $\mathbb{H}$, together with its unperturbed counterpart.

## Main declarations

* `Papers.arxiv_2402_10606.L2Interval`, `Papers.arxiv_2402_10606.DiracHilbert`: $L_2(0, \pi)$
  and the orthogonal direct sum $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$.
* `Papers.arxiv_2402_10606.diracB`, `Papers.arxiv_2402_10606.diracV`: matrix coefficients.
* `Papers.arxiv_2402_10606.boundaryMinor`, `Papers.arxiv_2402_10606.boundaryJ0`,
  `Papers.arxiv_2402_10606.boundaryJ1`, `Papers.arxiv_2402_10606.boundaryJ2`,
  `Papers.arxiv_2402_10606.IsDegenerateBC`, `Papers.arxiv_2402_10606.boundaryForm`:
  boundary minors, degeneracy classification, and boundary functionals.
* `Papers.arxiv_2402_10606.IsW11OnIcc`,
  `Papers.arxiv_2402_10606.isW11OnIcc_iff_hasWeakLineDerivOn`:
  $W_1^1[0, \pi]$ regularity and its distributional characterization.
* `Papers.arxiv_2402_10606.diracExpr₁`, `Papers.arxiv_2402_10606.diracExpr₁_def`,
  `Papers.arxiv_2402_10606.diracExpr₂`, `Papers.arxiv_2402_10606.diracExpr₂_def`,
  `Papers.arxiv_2402_10606.diracOp`, `Papers.arxiv_2402_10606.unperturbedDiracOp`:
  the Dirac differential expression, operator $\mathbb{L}$, and unperturbed operator
  on $\mathbb{H}$.

## Source correspondence

* `main.tex` (`arXiv:2402.10606`), Section 1:
  Dirac system `(1)`, boundary conditions `(2)`, operator domain $D(\mathbb{L})$, minors $J_{jk}$,
  $J_0, J_1, J_2$, degeneracy condition, and unperturbed problem `(3)`.

## Formalization Notes

None for Section 1 definitions.
-/

public section

namespace Papers.arxiv_2402_10606

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Hilbert space and matrix coefficients -/

/-- Complex Lebesgue space $L_2(0, \pi)$ on the open interval $(0, \pi)$. -/
abbrev L2Interval : Type :=
  Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))

/-- Ambient Hilbert direct sum $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$. -/
abbrev DiracHilbert : Type :=
  WithLp 2 (L2Interval × L2Interval)

/-- The constant symplectic $2 \times 2$ matrix $B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$
appearing in the Dirac system $B \mathbf{y}' + V \mathbf{y} = \lambda \mathbf{y}$. -/
@[expose] def diracB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)

theorem diracB_def :
    diracB = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := rfl

@[simp]
theorem diracB_apply (i j : Fin 2) :
    diracB i j = if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := rfl

/-- The potential matrix $V(x) = \begin{pmatrix} p(x) & q(x) \\ q(x) & -p(x) \end{pmatrix}$. -/
@[expose] def diracV (p q : ℝ → ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then p x else q x) else (if j = 0 then q x else -p x)

theorem diracV_def (p q : ℝ → ℂ) (x : ℝ) :
    diracV p q x = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then p x else q x) else (if j = 0 then q x else -p x) := rfl

@[simp]
theorem diracV_apply (p q : ℝ → ℂ) (x : ℝ) (i j : Fin 2) :
    diracV p q x i j =
      if i = 0 then (if j = 0 then p x else q x) else (if j = 0 then q x else -p x) := rfl

/-! ### 2. Boundary matrix minors, degeneracy, and boundary functionals -/

/-- Determinant $J_{jk} = a_{1j} a_{2k} - a_{2j} a_{1k}$ formed by the $j$-th and $k$-th columns
of the $2 \times 4$ boundary matrix $A$ (using 0-based indices `0..3` for columns `1..4`). -/
@[expose] def boundaryMinor (A : Matrix (Fin 2) (Fin 4) ℂ) (j k : Fin 4) : ℂ :=
  A 0 j * A 1 k - A 1 j * A 0 k

theorem boundaryMinor_def (A : Matrix (Fin 2) (Fin 4) ℂ) (j k : Fin 4) :
    boundaryMinor A j k = A 0 j * A 1 k - A 1 j * A 0 k := rfl

theorem boundaryMinor_swap (A : Matrix (Fin 2) (Fin 4) ℂ) (j k : Fin 4) :
    boundaryMinor A k j = -boundaryMinor A j k := by
  simp only [boundaryMinor]
  ring

/-- The boundary invariant $J_0 = J_{12} + J_{34}$. -/
@[expose] def boundaryJ0 (A : Matrix (Fin 2) (Fin 4) ℂ) : ℂ :=
  boundaryMinor A 0 1 + boundaryMinor A 2 3

theorem boundaryJ0_def (A : Matrix (Fin 2) (Fin 4) ℂ) :
    boundaryJ0 A = boundaryMinor A 0 1 + boundaryMinor A 2 3 := rfl

/-- The boundary invariant $J_1 = J_{14} - J_{23}$. -/
@[expose] def boundaryJ1 (A : Matrix (Fin 2) (Fin 4) ℂ) : ℂ :=
  boundaryMinor A 0 3 - boundaryMinor A 1 2

theorem boundaryJ1_def (A : Matrix (Fin 2) (Fin 4) ℂ) :
    boundaryJ1 A = boundaryMinor A 0 3 - boundaryMinor A 1 2 := rfl

/-- The boundary invariant $J_2 = J_{13} + J_{24}$. -/
@[expose] def boundaryJ2 (A : Matrix (Fin 2) (Fin 4) ℂ) : ℂ :=
  boundaryMinor A 0 2 + boundaryMinor A 1 3

theorem boundaryJ2_def (A : Matrix (Fin 2) (Fin 4) ℂ) :
    boundaryJ2 A = boundaryMinor A 0 2 + boundaryMinor A 1 3 := rfl

/-- Degeneracy of the two-point boundary conditions encoded by `A`: either $J_1 = J_2 = 0$, or
$J_0 = 0$ with exactly one of $J_1 \pm i J_2$ vanishing. -/
@[expose] def IsDegenerateBC (A : Matrix (Fin 2) (Fin 4) ℂ) : Prop :=
  (boundaryJ1 A = 0 ∧ boundaryJ2 A = 0) ∨
    (boundaryJ0 A = 0 ∧ boundaryJ1 A + Complex.I * boundaryJ2 A ≠ 0 ∧
      boundaryJ1 A - Complex.I * boundaryJ2 A = 0) ∨
    (boundaryJ0 A = 0 ∧ boundaryJ1 A + Complex.I * boundaryJ2 A = 0 ∧
      boundaryJ1 A - Complex.I * boundaryJ2 A ≠ 0)

theorem isDegenerateBC_def (A : Matrix (Fin 2) (Fin 4) ℂ) :
    IsDegenerateBC A =
      ((boundaryJ1 A = 0 ∧ boundaryJ2 A = 0) ∨
        (boundaryJ0 A = 0 ∧ boundaryJ1 A + Complex.I * boundaryJ2 A ≠ 0 ∧
          boundaryJ1 A - Complex.I * boundaryJ2 A = 0) ∨
        (boundaryJ0 A = 0 ∧ boundaryJ1 A + Complex.I * boundaryJ2 A = 0 ∧
          boundaryJ1 A - Complex.I * boundaryJ2 A ≠ 0)) := rfl

@[simp, grind =]
theorem isDegenerateBC_iff (A : Matrix (Fin 2) (Fin 4) ℂ) :
    IsDegenerateBC A ↔
      (boundaryJ1 A = 0 ∧ boundaryJ2 A = 0) ∨
        (boundaryJ0 A = 0 ∧ boundaryJ1 A + Complex.I * boundaryJ2 A ≠ 0 ∧
          boundaryJ1 A - Complex.I * boundaryJ2 A = 0) ∨
        (boundaryJ0 A = 0 ∧ boundaryJ1 A + Complex.I * boundaryJ2 A = 0 ∧
          boundaryJ1 A - Complex.I * boundaryJ2 A ≠ 0) := Iff.rfl

/-- Condition $J_{14} = J_{23} = J_{13} + J_{24} = 0$ implies $J_1 = J_2 = 0$ and hence
degeneracy of the boundary conditions. -/
theorem isDegenerateBC_of_minor_cond {A : Matrix (Fin 2) (Fin 4) ℂ}
    (h14 : boundaryMinor A 0 3 = 0) (h23 : boundaryMinor A 1 2 = 0)
    (h1324 : boundaryMinor A 0 2 + boundaryMinor A 1 3 = 0) :
    IsDegenerateBC A := by
  left
  refine ⟨?_, ?_⟩
  · simp only [boundaryJ1, h14, h23, sub_zero]
  · simpa only [boundaryJ2] using h1324

/-- Two-point boundary linear functional $U_{i+1}(y_1, y_2)$ for `i : Fin 2`. -/
@[expose] noncomputable def boundaryForm (A : Matrix (Fin 2) (Fin 4) ℂ) (i : Fin 2)
    (y₁ y₂ : ℝ → ℂ) : ℂ :=
  A i 0 * y₁ 0 + A i 1 * y₂ 0 + A i 2 * y₁ Real.pi + A i 3 * y₂ Real.pi

theorem boundaryForm_def (A : Matrix (Fin 2) (Fin 4) ℂ) (i : Fin 2) (y₁ y₂ : ℝ → ℂ) :
    boundaryForm A i y₁ y₂ =
      A i 0 * y₁ 0 + A i 1 * y₂ 0 + A i 2 * y₁ Real.pi + A i 3 * y₂ Real.pi := rfl

@[simp]
theorem boundaryForm_zero (A : Matrix (Fin 2) (Fin 4) ℂ) (i : Fin 2) :
    boundaryForm A i 0 0 = 0 := by
  simp only [boundaryForm, Pi.zero_apply, mul_zero, add_zero]

@[simp]
theorem boundaryForm_add (A : Matrix (Fin 2) (Fin 4) ℂ) (i : Fin 2)
    (y₁ y₂ z₁ z₂ : ℝ → ℂ) :
    boundaryForm A i (y₁ + z₁) (y₂ + z₂) =
      boundaryForm A i y₁ y₂ + boundaryForm A i z₁ z₂ := by
  simp only [boundaryForm, Pi.add_apply]
  ring

@[simp]
theorem boundaryForm_smul (A : Matrix (Fin 2) (Fin 4) ℂ) (i : Fin 2) (c : ℂ)
    (y₁ y₂ : ℝ → ℂ) :
    boundaryForm A i (c • y₁) (c • y₂) = c * boundaryForm A i y₁ y₂ := by
  simp only [boundaryForm, Pi.smul_apply, smul_eq_mul]
  ring

theorem boundaryForm_congr {A : Matrix (Fin 2) (Fin 4) ℂ} {i : Fin 2}
    {y₁ y₂ z₁ z₂ : ℝ → ℂ} (h₁ : EqOn y₁ z₁ (Icc 0 Real.pi))
    (h₂ : EqOn y₂ z₂ (Icc 0 Real.pi)) :
    boundaryForm A i y₁ y₂ = boundaryForm A i z₁ z₂ := by
  have h0 : (0 : ℝ) ∈ Icc 0 Real.pi := left_mem_Icc.mpr Real.pi_pos.le
  have hpi : Real.pi ∈ Icc 0 Real.pi := right_mem_Icc.mpr Real.pi_pos.le
  simp only [boundaryForm, h₁ h0, h₁ hpi, h₂ h0, h₂ hpi]

/-! ### 3. Sobolev space $W_1^1[0, \pi]$ and unique AC representatives -/

/-- Membership in $W_1^1[0, \pi]$ for complex-valued functions on $[0, \pi]$, defined via
absolute continuity on $[0, \pi]$. -/
@[expose] def IsW11OnIcc (y : ℝ → ℂ) : Prop :=
  AbsolutelyContinuousOnInterval y 0 Real.pi

theorem isW11OnIcc_def (y : ℝ → ℂ) :
    IsW11OnIcc y = AbsolutelyContinuousOnInterval y 0 Real.pi := rfl

@[simp, grind =]
theorem isW11OnIcc_iff (y : ℝ → ℂ) :
    IsW11OnIcc y ↔ AbsolutelyContinuousOnInterval y 0 Real.pi := Iff.rfl

theorem isW11OnIcc_zero : IsW11OnIcc 0 :=
  (LipschitzWith.const (0 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval

theorem IsW11OnIcc.add {y z : ℝ → ℂ} (hy : IsW11OnIcc y) (hz : IsW11OnIcc z) :
    IsW11OnIcc (y + z) :=
  AbsolutelyContinuousOnInterval.add hy hz

theorem IsW11OnIcc.neg {y : ℝ → ℂ} (hy : IsW11OnIcc y) : IsW11OnIcc (-y) :=
  AbsolutelyContinuousOnInterval.neg hy

theorem IsW11OnIcc.sub {y z : ℝ → ℂ} (hy : IsW11OnIcc y) (hz : IsW11OnIcc z) :
    IsW11OnIcc (y - z) :=
  AbsolutelyContinuousOnInterval.sub hy hz

theorem IsW11OnIcc.smul {y : ℝ → ℂ} (c : ℂ) (hy : IsW11OnIcc y) :
    IsW11OnIcc (c • y) := by
  have hL : LipschitzWith ‖c‖₊ (fun w : ℂ ↦ c * w) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, coe_nnNorm]
  exact hL.comp_absolutelyContinuousOnInterval hy

theorem IsW11OnIcc.continuousOn {y : ℝ → ℂ} (hy : IsW11OnIcc y) :
    ContinuousOn y (Icc 0 Real.pi) :=
  uIcc_of_le Real.pi_pos.le ▸ AbsolutelyContinuousOnInterval.continuousOn hy

theorem IsW11OnIcc.integrableOn_deriv {y : ℝ → ℂ} (hy : IsW11OnIcc y) :
    IntegrableOn (deriv y) (Ioo 0 Real.pi) :=
  (AbsolutelyContinuousOnInterval.integrableOn_deriv_Ioc hy).mono_set Ioo_subset_Ioc_self

theorem IsW11OnIcc.intervalIntegrable_deriv {y : ℝ → ℂ} (hy : IsW11OnIcc y) :
    IntervalIntegrable (deriv y) volume 0 Real.pi :=
  AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional hy

theorem IsW11OnIcc.integral_deriv_eq_sub {y : ℝ → ℂ} (hy : IsW11OnIcc y) {s t : ℝ}
    (hs : s ∈ Icc 0 Real.pi) (ht : t ∈ Icc 0 Real.pi) :
    ∫ r in s..t, deriv y r = y t - y s := by
  have hsub : uIcc s t ⊆ uIcc 0 Real.pi := by
    rw [uIcc_of_le Real.pi_pos.le]
    exact uIcc_subset_Icc hs ht
  exact (AbsolutelyContinuousOnInterval.mono hy hsub).integral_deriv_eq_sub_of_finiteDimensional

theorem IsW11OnIcc.ae_hasDerivAt {y : ℝ → ℂ} (hy : IsW11OnIcc y) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), HasDerivAt y (deriv y t) t := by
  have h1 := hy.intervalIntegrable_deriv.ae_hasDerivAt_integral
  have heq : ∀ t ∈ Icc 0 Real.pi, y t = y 0 + ∫ s in 0..t, deriv y s := fun t ht ↦ by
    rw [hy.integral_deriv_eq_sub (left_mem_Icc.mpr Real.pi_pos.le) ht]
    ring
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1] with t ht htIoo
  have hsub := ht (uIcc_of_le Real.pi_pos.le ▸ Ioo_subset_Icc_self htIoo) 0
    (uIcc_of_le Real.pi_pos.le ▸ left_mem_Icc.mpr Real.pi_pos.le)
  have hadd := hsub.const_add (y 0)
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with u hu
  exact heq u (Ioo_subset_Icc_self hu)

/-- Equivalence between `IsW11OnIcc` and distributional $W_1^1(0, \pi)$ via
`TauCeti.HasWeakLineDerivOn`. -/
theorem isW11OnIcc_iff_hasWeakLineDerivOn {y : ℝ → ℂ} :
    IsW11OnIcc y ↔ ContinuousOn y (Icc 0 Real.pi) ∧
      ∃ y' : ℝ → ℂ,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 Real.pi, isOpen_Ioo⟩ y y' 1 ∧
        IntegrableOn y' (Ioo 0 Real.pi) := by
  constructor
  · intro hy
    refine ⟨hy.continuousOn, deriv y, ?_, hy.integrableOn_deriv⟩
    exact AbsolutelyContinuousOnInterval.hasWeakLineDerivOn hy
  · rintro ⟨hcont, y', hweak, hint⟩
    exact hweak.absolutelyContinuousOnInterval hint hcont EventuallyEq.rfl Real.pi_pos.le

/-- Any two functions continuous on `[0, \pi]` that agree a.e. on `(0, \pi)` coincide
pointwise on `[0, \pi]`. -/
theorem eqOn_Icc_of_ae_eq_Ioo {y z : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 Real.pi))
    (hz : ContinuousOn z (Icc 0 Real.pi))
    (hae : y =ᵐ[volume.restrict (Ioo 0 Real.pi)] z) :
    EqOn y z (Icc 0 Real.pi) := by
  have hae_icc : y =ᵐ[volume.restrict (Icc 0 Real.pi)] z := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hsub : Icc (0 : ℝ) Real.pi ⊆ closure (interior (Icc (0 : ℝ) Real.pi)) := by
    rw [interior_Icc, closure_Ioo Real.pi_pos.ne]
  exact Measure.eqOn_of_ae_eq hae_icc hy hz hsub

/-- Predicate asserting that an $L^2(0, \pi)$ element admits a $W_1^1[0, \pi]$ representative. -/
@[expose] def HasACRep (f : L2Interval) : Prop :=
  ∃ y : ℝ → ℂ, IsW11OnIcc y ∧ (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y

theorem hasACRep_def (f : L2Interval) :
    HasACRep f = ∃ y : ℝ → ℂ, IsW11OnIcc y ∧
      (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y := rfl

@[simp, grind =]
theorem hasACRep_iff (f : L2Interval) :
    HasACRep f ↔ ∃ y : ℝ → ℂ, IsW11OnIcc y ∧
      (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y := Iff.rfl

/-- Canonical $W_1^1[0, \pi]$ representative of an $L^2(0, \pi)$ element when `HasACRep f` holds,
and `0` otherwise. -/
@[expose] noncomputable def acRep (f : L2Interval) : ℝ → ℂ :=
  by classical exact if h : HasACRep f then Exists.choose h else 0

theorem acRep_def (f : L2Interval) :
    acRep f = by classical exact if h : HasACRep f then Exists.choose h else 0 := rfl

theorem HasACRep.isW11OnIcc_acRep {f : L2Interval} (hf : HasACRep f) :
    IsW11OnIcc (acRep f) := by
  classical
  have heq : acRep f = Exists.choose hf := by simp only [acRep, hf, ↓reduceDIte]
  rw [heq]
  exact (Exists.choose_spec hf).1

theorem HasACRep.ae_eq_acRep {f : L2Interval} (hf : HasACRep f) :
    (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] acRep f := by
  classical
  have heq : acRep f = Exists.choose hf := by simp only [acRep, hf, ↓reduceDIte]
  rw [heq]
  exact (Exists.choose_spec hf).2

theorem HasACRep.acRep_eqOn_of_rep {f : L2Interval} (hf : HasACRep f) {y : ℝ → ℂ}
    (hy : IsW11OnIcc y) (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y) :
    EqOn (acRep f) y (Icc 0 Real.pi) :=
  eqOn_Icc_of_ae_eq_Ioo hf.isW11OnIcc_acRep.continuousOn hy.continuousOn
    (hf.ae_eq_acRep.symm.trans hae)

theorem hasACRep_zero : HasACRep (0 : L2Interval) :=
  ⟨0, isW11OnIcc_zero, Lp.coeFn_zero ℂ 2 _⟩

theorem HasACRep.add {f g : L2Interval} (hf : HasACRep f) (hg : HasACRep g) :
    HasACRep (f + g) := by
  refine ⟨acRep f + acRep g, hf.isW11OnIcc_acRep.add hg.isW11OnIcc_acRep, ?_⟩
  filter_upwards [Lp.coeFn_add f g, hf.ae_eq_acRep, hg.ae_eq_acRep] with t ht hft hgt
  rw [ht, Pi.add_apply, hft, hgt, Pi.add_apply]

theorem HasACRep.smul (c : ℂ) {f : L2Interval} (hf : HasACRep f) :
    HasACRep (c • f) := by
  refine ⟨c • acRep f, hf.isW11OnIcc_acRep.smul c, ?_⟩
  filter_upwards [Lp.coeFn_smul c f, hf.ae_eq_acRep] with t ht hft
  rw [ht, Pi.smul_apply, hft, Pi.smul_apply]

theorem acRep_zero_eqOn : EqOn (acRep (0 : L2Interval)) 0 (Icc 0 Real.pi) :=
  hasACRep_zero.acRep_eqOn_of_rep isW11OnIcc_zero (Lp.coeFn_zero ℂ 2 _)

theorem acRep_add_eqOn {f g : L2Interval} (hf : HasACRep f) (hg : HasACRep g) :
    EqOn (acRep (f + g)) (acRep f + acRep g) (Icc 0 Real.pi) := by
  refine (hf.add hg).acRep_eqOn_of_rep (hf.isW11OnIcc_acRep.add hg.isW11OnIcc_acRep) ?_
  filter_upwards [Lp.coeFn_add f g, hf.ae_eq_acRep, hg.ae_eq_acRep] with t ht hft hgt
  rw [ht, Pi.add_apply, hft, hgt, Pi.add_apply]

theorem acRep_smul_eqOn (c : ℂ) {f : L2Interval} (hf : HasACRep f) :
    EqOn (acRep (c • f)) (c • acRep f) (Icc 0 Real.pi) := by
  refine (hf.smul c).acRep_eqOn_of_rep (hf.isW11OnIcc_acRep.smul c) ?_
  filter_upwards [Lp.coeFn_smul c f, hf.ae_eq_acRep] with t ht hft
  rw [ht, Pi.smul_apply, hft, Pi.smul_apply]

private lemma deriv_eqOn_ae {y z : ℝ → ℂ} (h : EqOn y z (Icc 0 Real.pi)) :
    deriv y =ᵐ[volume.restrict (Ioo 0 Real.pi)] deriv z := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact h (Ioo_subset_Icc_self hu)

private lemma deriv_acRep_zero_ae :
    deriv (acRep (0 : L2Interval)) =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0 := by
  filter_upwards [deriv_eqOn_ae acRep_zero_eqOn] with t ht
  rw [ht]
  change deriv (fun _ : ℝ ↦ (0 : ℂ)) t = 0
  simp only [deriv_const']

private lemma deriv_acRep_add_ae {f g : L2Interval} (hf : HasACRep f) (hg : HasACRep g) :
    deriv (acRep (f + g)) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      deriv (acRep f) + deriv (acRep g) := by
  have h1 := deriv_eqOn_ae (acRep_add_eqOn hf hg)
  have h2 := hf.isW11OnIcc_acRep.ae_hasDerivAt
  have h3 := hg.isW11OnIcc_acRep.ae_hasDerivAt
  filter_upwards [h1, h2, h3] with t ht hdf hdg
  rw [ht, Pi.add_apply, (hdf.add hdg).deriv]

private lemma deriv_acRep_smul_ae (c : ℂ) {f : L2Interval} (hf : HasACRep f) :
    deriv (acRep (c • f)) =ᵐ[volume.restrict (Ioo 0 Real.pi)] c • deriv (acRep f) := by
  have h1 := deriv_eqOn_ae (acRep_smul_eqOn c hf)
  have h2 := hf.isW11OnIcc_acRep.ae_hasDerivAt
  filter_upwards [h1, h2] with t ht hdf
  rw [ht, Pi.smul_apply]
  exact (hdf.const_smul c).deriv

/-! ### 4. Dirac differential expression and unbounded operator $\mathbb{L}$ -/

/-- First scalar component $(B \mathbf{y}' + V \mathbf{y})_1 = y_2' + p y_1 + q y_2$. -/
@[expose] noncomputable def diracExpr₁ (p q y₁ y₂ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv y₂ x + p x * y₁ x + q x * y₂ x

theorem diracExpr₁_def (p q y₁ y₂ : ℝ → ℂ) :
    diracExpr₁ p q y₁ y₂ = fun x ↦ deriv y₂ x + p x * y₁ x + q x * y₂ x := rfl

@[simp]
theorem diracExpr₁_apply (p q y₁ y₂ : ℝ → ℂ) (x : ℝ) :
    diracExpr₁ p q y₁ y₂ x = deriv y₂ x + p x * y₁ x + q x * y₂ x := rfl

/-- Second scalar component $(B \mathbf{y}' + V \mathbf{y})_2 = -y_1' + q y_1 - p y_2$. -/
@[expose] noncomputable def diracExpr₂ (p q y₁ y₂ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv y₁ x + q x * y₁ x - p x * y₂ x

theorem diracExpr₂_def (p q y₁ y₂ : ℝ → ℂ) :
    diracExpr₂ p q y₁ y₂ = fun x ↦ -deriv y₁ x + q x * y₁ x - p x * y₂ x := rfl

@[simp]
theorem diracExpr₂_apply (p q y₁ y₂ : ℝ → ℂ) (x : ℝ) :
    diracExpr₂ p q y₁ y₂ x = -deriv y₁ x + q x * y₁ x - p x * y₂ x := rfl

private lemma diracExpr₁_zero_ae (p q : ℝ → ℂ) :
    diracExpr₁ p q (acRep (0 : L2Interval)) (acRep (0 : L2Interval)) =ᵐ[
      volume.restrict (Ioo 0 Real.pi)] 0 := by
  have hz := deriv_acRep_zero_ae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hz ⊢
  filter_upwards [hz] with t ht htIoo
  have htIcc : t ∈ Icc 0 Real.pi := Ioo_subset_Icc_self htIoo
  have h01 := acRep_zero_eqOn htIcc
  simp only [diracExpr₁, ht htIoo, h01, Pi.zero_apply, mul_zero, add_zero]

private lemma diracExpr₂_zero_ae (p q : ℝ → ℂ) :
    diracExpr₂ p q (acRep (0 : L2Interval)) (acRep (0 : L2Interval)) =ᵐ[
      volume.restrict (Ioo 0 Real.pi)] 0 := by
  have hz := deriv_acRep_zero_ae
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hz ⊢
  filter_upwards [hz] with t ht htIoo
  have htIcc : t ∈ Icc 0 Real.pi := Ioo_subset_Icc_self htIoo
  have h01 := acRep_zero_eqOn htIcc
  simp only [diracExpr₂, ht htIoo, h01, Pi.zero_apply, neg_zero, mul_zero, add_zero, sub_zero]

private lemma diracExpr₁_add_ae (p q : ℝ → ℂ) {f₁ f₂ g₁ g₂ : L2Interval}
    (hf₁ : HasACRep f₁) (hf₂ : HasACRep f₂) (hg₁ : HasACRep g₁) (hg₂ : HasACRep g₂) :
    diracExpr₁ p q (acRep (f₁ + g₁)) (acRep (f₂ + g₂)) =ᵐ[
      volume.restrict (Ioo 0 Real.pi)]
      diracExpr₁ p q (acRep f₁) (acRep f₂) + diracExpr₁ p q (acRep g₁) (acRep g₂) := by
  have hd := deriv_acRep_add_ae hf₂ hg₂
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hd ⊢
  filter_upwards [hd] with t ht htIoo
  have htIcc : t ∈ Icc 0 Real.pi := Ioo_subset_Icc_self htIoo
  have h1 := acRep_add_eqOn hf₁ hg₁ htIcc
  have h2 := acRep_add_eqOn hf₂ hg₂ htIcc
  simp only [diracExpr₁, Pi.add_apply, ht htIoo, h1, h2]
  ring

private lemma diracExpr₂_add_ae (p q : ℝ → ℂ) {f₁ f₂ g₁ g₂ : L2Interval}
    (hf₁ : HasACRep f₁) (hf₂ : HasACRep f₂) (hg₁ : HasACRep g₁) (hg₂ : HasACRep g₂) :
    diracExpr₂ p q (acRep (f₁ + g₁)) (acRep (f₂ + g₂)) =ᵐ[
      volume.restrict (Ioo 0 Real.pi)]
      diracExpr₂ p q (acRep f₁) (acRep f₂) + diracExpr₂ p q (acRep g₁) (acRep g₂) := by
  have hd := deriv_acRep_add_ae hf₁ hg₁
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hd ⊢
  filter_upwards [hd] with t ht htIoo
  have htIcc : t ∈ Icc 0 Real.pi := Ioo_subset_Icc_self htIoo
  have h1 := acRep_add_eqOn hf₁ hg₁ htIcc
  have h2 := acRep_add_eqOn hf₂ hg₂ htIcc
  simp only [diracExpr₂, Pi.add_apply, ht htIoo, h1, h2]
  ring

private lemma diracExpr₁_smul_ae (p q : ℝ → ℂ) (c : ℂ) {f₁ f₂ : L2Interval}
    (hf₁ : HasACRep f₁) (hf₂ : HasACRep f₂) :
    diracExpr₁ p q (acRep (c • f₁)) (acRep (c • f₂)) =ᵐ[
      volume.restrict (Ioo 0 Real.pi)]
      c • diracExpr₁ p q (acRep f₁) (acRep f₂) := by
  have hd := deriv_acRep_smul_ae c hf₂
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hd ⊢
  filter_upwards [hd] with t ht htIoo
  have htIcc : t ∈ Icc 0 Real.pi := Ioo_subset_Icc_self htIoo
  have h1 := acRep_smul_eqOn c hf₁ htIcc
  have h2 := acRep_smul_eqOn c hf₂ htIcc
  simp only [diracExpr₁, Pi.smul_apply, smul_eq_mul, ht htIoo, h1, h2]
  ring

private lemma diracExpr₂_smul_ae (p q : ℝ → ℂ) (c : ℂ) {f₁ f₂ : L2Interval}
    (hf₁ : HasACRep f₁) (hf₂ : HasACRep f₂) :
    diracExpr₂ p q (acRep (c • f₁)) (acRep (c • f₂)) =ᵐ[
      volume.restrict (Ioo 0 Real.pi)]
      c • diracExpr₂ p q (acRep f₁) (acRep f₂) := by
  have hd := deriv_acRep_smul_ae c hf₁
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hd ⊢
  filter_upwards [hd] with t ht htIoo
  have htIcc : t ∈ Icc 0 Real.pi := Ioo_subset_Icc_self htIoo
  have h1 := acRep_smul_eqOn c hf₁ htIcc
  have h2 := acRep_smul_eqOn c hf₂ htIcc
  simp only [diracExpr₂, Pi.smul_apply, smul_eq_mul, ht htIoo, h1, h2]
  ring

/-- Domain $D(\mathbb{L}) = \{\mathbf{y} \in W_1^1[0, \pi] : \mathbb{L}\mathbf{y} \in \mathbb{H},\;
U_j(\mathbf{y}) = 0 \;(j = 1, 2)\}$ as a complex submodule of $\mathbb{H}$. -/
noncomputable def diracDomain (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ) :
    Submodule ℂ DiracHilbert where
  carrier := {u | HasACRep u.fst ∧ HasACRep u.snd ∧
    MemLp (diracExpr₁ p q (acRep u.fst) (acRep u.snd)) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    MemLp (diracExpr₂ p q (acRep u.fst) (acRep u.snd)) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    ∀ i : Fin 2, boundaryForm A i (acRep u.fst) (acRep u.snd) = 0}
  zero_mem' := by
    refine ⟨hasACRep_zero, hasACRep_zero, ?_, ?_, fun i ↦ ?_⟩
    · exact (MemLp.zero).ae_eq (diracExpr₁_zero_ae p q).symm
    · exact (MemLp.zero).ae_eq (diracExpr₂_zero_ae p q).symm
    · simp only [WithLp.zero_fst, WithLp.zero_snd]
      rw [boundaryForm_congr acRep_zero_eqOn acRep_zero_eqOn, boundaryForm_zero]
  add_mem' := by
    rintro u v ⟨hu1, hu2, hLu1, hLu2, hbu⟩ ⟨hv1, hv2, hLv1, hLv2, hbv⟩
    refine ⟨hu1.add hv1, hu2.add hv2, ?_, ?_, fun i ↦ ?_⟩
    · exact (hLu1.add hLv1).ae_eq (diracExpr₁_add_ae p q hu1 hu2 hv1 hv2).symm
    · exact (hLu2.add hLv2).ae_eq (diracExpr₂_add_ae p q hu1 hu2 hv1 hv2).symm
    · simp only [WithLp.add_fst, WithLp.add_snd]
      rw [boundaryForm_congr (acRep_add_eqOn hu1 hv1) (acRep_add_eqOn hu2 hv2),
        boundaryForm_add, hbu i, hbv i, add_zero]
  smul_mem' := by
    rintro c u ⟨hu1, hu2, hLu1, hLu2, hbu⟩
    refine ⟨hu1.smul c, hu2.smul c, ?_, ?_, fun i ↦ ?_⟩
    · exact (hLu1.const_smul c).ae_eq (diracExpr₁_smul_ae p q c hu1 hu2).symm
    · exact (hLu2.const_smul c).ae_eq (diracExpr₂_smul_ae p q c hu1 hu2).symm
    · simp only [WithLp.smul_fst, WithLp.smul_snd]
      rw [boundaryForm_congr (acRep_smul_eqOn c hu1) (acRep_smul_eqOn c hu2),
        boundaryForm_smul, hbu i, mul_zero]

private noncomputable def diracEval {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (u : diracDomain p q A) : DiracHilbert :=
  WithLp.toLp 2
    (u.2.2.2.1.toLp (diracExpr₁ p q (acRep u.1.fst) (acRep u.1.snd)),
     u.2.2.2.2.1.toLp (diracExpr₂ p q (acRep u.1.fst) (acRep u.1.snd)))

private lemma diracEval_add {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (u v : diracDomain p q A) : diracEval (u + v) = diracEval u + diracEval v := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  have hu1 := hu.1; have hu2 := hu.2.1
  have hv1 := hv.1; have hv2 := hv.2.1
  have huv_mem : u + v ∈ diracDomain p q A := (diracDomain p q A).add_mem hu hv
  let a1 := hu.2.2.1.toLp (diracExpr₁ p q (acRep u.fst) (acRep u.snd))
  let b1 := hv.2.2.1.toLp (diracExpr₁ p q (acRep v.fst) (acRep v.snd))
  let a2 := hu.2.2.2.1.toLp (diracExpr₂ p q (acRep u.fst) (acRep u.snd))
  let b2 := hv.2.2.2.1.toLp (diracExpr₂ p q (acRep v.fst) (acRep v.snd))
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_add]
  apply Prod.ext
  · apply Lp.ext
    change ↑(huv_mem.2.2.1.toLp _) =ᵐ[volume.restrict (Ioo 0 Real.pi)] ↑(a1 + b1)
    refine (MemLp.coeFn_toLp huv_mem.2.2.1).trans ?_
    refine (diracExpr₁_add_ae p q hu1 hu2 hv1 hv2).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add a1 b1).symm
    filter_upwards [MemLp.coeFn_toLp hu.2.2.1, MemLp.coeFn_toLp hv.2.2.1] with t ht1 ht2
    dsimp only [a1, b1]
    simp only [Pi.add_apply, ht1, ht2]
  · apply Lp.ext
    change ↑(huv_mem.2.2.2.1.toLp _) =ᵐ[volume.restrict (Ioo 0 Real.pi)] ↑(a2 + b2)
    refine (MemLp.coeFn_toLp huv_mem.2.2.2.1).trans ?_
    refine (diracExpr₂_add_ae p q hu1 hu2 hv1 hv2).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add a2 b2).symm
    filter_upwards [MemLp.coeFn_toLp hu.2.2.2.1, MemLp.coeFn_toLp hv.2.2.2.1] with t ht1 ht2
    dsimp only [a2, b2]
    simp only [Pi.add_apply, ht1, ht2]

private lemma diracEval_smul {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (c : ℂ) (u : diracDomain p q A) : diracEval (c • u) = c • diracEval u := by
  rcases u with ⟨u, hu⟩
  have hu1 := hu.1; have hu2 := hu.2.1
  have hcu_mem : c • u ∈ diracDomain p q A := (diracDomain p q A).smul_mem c hu
  let a1 := hu.2.2.1.toLp (diracExpr₁ p q (acRep u.fst) (acRep u.snd))
  let a2 := hu.2.2.2.1.toLp (diracExpr₂ p q (acRep u.fst) (acRep u.snd))
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_smul]
  apply Prod.ext
  · apply Lp.ext
    change ↑(hcu_mem.2.2.1.toLp _) =ᵐ[volume.restrict (Ioo 0 Real.pi)] ↑(c • a1)
    refine (MemLp.coeFn_toLp hcu_mem.2.2.1).trans ?_
    refine (diracExpr₁_smul_ae p q c hu1 hu2).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c a1).symm
    filter_upwards [MemLp.coeFn_toLp hu.2.2.1] with t ht
    dsimp only [a1]
    simp only [Pi.smul_apply, ht]
  · apply Lp.ext
    change ↑(hcu_mem.2.2.2.1.toLp _) =ᵐ[volume.restrict (Ioo 0 Real.pi)] ↑(c • a2)
    refine (MemLp.coeFn_toLp hcu_mem.2.2.2.1).trans ?_
    refine (diracExpr₂_smul_ae p q c hu1 hu2).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c a2).symm
    filter_upwards [MemLp.coeFn_toLp hu.2.2.2.1] with t ht
    dsimp only [a2]
    simp only [Pi.smul_apply, ht]

/-- The unbounded Dirac operator $\mathbb{L} \mathbf{y} = B \mathbf{y}' + V \mathbf{y}$ on
$\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ with boundary matrix `A`. -/
noncomputable def diracOp (p q : ℝ → ℂ) (A : Matrix (Fin 2) (Fin 4) ℂ) :
    DiracHilbert →ₗ.[ℂ] DiracHilbert where
  domain := diracDomain p q A
  toFun := {
    toFun := diracEval
    map_add' := diracEval_add
    map_smul' := diracEval_smul }

/-- Characterization of membership in `(diracOp p q A).domain` via arbitrary $W_1^1[0, \pi]$
representatives `y₁, y₂`. -/
theorem mem_diracOp_domain_iff {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    {u : DiracHilbert} :
    u ∈ (diracOp p q A).domain ↔
      ∃ y₁ y₂ : ℝ → ℂ, IsW11OnIcc y₁ ∧ IsW11OnIcc y₂ ∧
        (u.fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₁ ∧
        (u.snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₂ ∧
        MemLp (diracExpr₁ p q y₁ y₂) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
        MemLp (diracExpr₂ p q y₁ y₂) 2 (volume.restrict (Ioo 0 Real.pi)) ∧
        ∀ i : Fin 2, boundaryForm A i y₁ y₂ = 0 := by
  constructor
  · intro hu
    have hu' : u ∈ diracDomain p q A := hu
    exact ⟨acRep u.fst, acRep u.snd, hu'.1.isW11OnIcc_acRep, hu'.2.1.isW11OnIcc_acRep,
      hu'.1.ae_eq_acRep, hu'.2.1.ae_eq_acRep, hu'.2.2.1, hu'.2.2.2.1, hu'.2.2.2.2⟩
  · rintro ⟨y₁, y₂, hy₁, hy₂, hae₁, hae₂, hL₁, hL₂, hbc⟩
    have hrep₁ : HasACRep u.fst := ⟨y₁, hy₁, hae₁⟩
    have hrep₂ : HasACRep u.snd := ⟨y₂, hy₂, hae₂⟩
    have heq₁ := hrep₁.acRep_eqOn_of_rep hy₁ hae₁
    have heq₂ := hrep₂.acRep_eqOn_of_rep hy₂ hae₂
    have hdx₁ := deriv_eqOn_ae heq₁
    have hdx₂ := deriv_eqOn_ae heq₂
    have hE₁ : diracExpr₁ p q (acRep u.fst) (acRep u.snd) =ᵐ[
        volume.restrict (Ioo 0 Real.pi)] diracExpr₁ p q y₁ y₂ := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hdx₂ ⊢
      filter_upwards [hdx₂] with t ht htIoo
      have htIcc := Ioo_subset_Icc_self htIoo
      simp only [diracExpr₁, ht htIoo, heq₁ htIcc, heq₂ htIcc]
    have hE₂ : diracExpr₂ p q (acRep u.fst) (acRep u.snd) =ᵐ[
        volume.restrict (Ioo 0 Real.pi)] diracExpr₂ p q y₁ y₂ := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hdx₁ ⊢
      filter_upwards [hdx₁] with t ht htIoo
      have htIcc := Ioo_subset_Icc_self htIoo
      simp only [diracExpr₂, ht htIoo, heq₁ htIcc, heq₂ htIcc]
    refine ⟨hrep₁, hrep₂, hL₁.ae_eq hE₁.symm, hL₂.ae_eq hE₂.symm, fun i ↦ ?_⟩
    rw [boundaryForm_congr heq₁ heq₂]
    exact hbc i

/-- First component of `(diracOp p q A u)` agrees a.e. on `(0, \pi)` with `diracExpr₁ p q y₁ y₂`
for any $W_1^1[0, \pi]$ representatives `y₁, y₂` of `u`. -/
theorem diracOp_apply_fst_ae {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (u : (diracOp p q A).domain) {y₁ y₂ : ℝ → ℂ} (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂)
    (hae₁ : ((u : DiracHilbert).fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₁)
    (hae₂ : ((u : DiracHilbert).snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₂) :
    ((diracOp p q A u).fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      diracExpr₁ p q y₁ y₂ := by
  have hu : (u : DiracHilbert) ∈ diracDomain p q A := u.2
  have heq₁ := hu.1.acRep_eqOn_of_rep hy₁ hae₁
  have heq₂ := hu.2.1.acRep_eqOn_of_rep hy₂ hae₂
  have hdx₂ := deriv_eqOn_ae heq₂
  have hbase : ((diracOp p q A u).fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      diracExpr₁ p q (acRep (u : DiracHilbert).fst) (acRep (u : DiracHilbert).snd) :=
    MemLp.coeFn_toLp hu.2.2.1
  filter_upwards [hbase, hdx₂, ae_restrict_mem measurableSet_Ioo] with t ht hdt htIoo
  have htIcc := Ioo_subset_Icc_self htIoo
  rw [ht]
  simp only [diracExpr₁, hdt, heq₁ htIcc, heq₂ htIcc]

/-- Second component of `(diracOp p q A u)` agrees a.e. on `(0, \pi)` with `diracExpr₂ p q y₁ y₂`
for any $W_1^1[0, \pi]$ representatives `y₁, y₂` of `u`. -/
theorem diracOp_apply_snd_ae {p q : ℝ → ℂ} {A : Matrix (Fin 2) (Fin 4) ℂ}
    (u : (diracOp p q A).domain) {y₁ y₂ : ℝ → ℂ} (hy₁ : IsW11OnIcc y₁) (hy₂ : IsW11OnIcc y₂)
    (hae₁ : ((u : DiracHilbert).fst : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₁)
    (hae₂ : ((u : DiracHilbert).snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)] y₂) :
    ((diracOp p q A u).snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      diracExpr₂ p q y₁ y₂ := by
  have hu : (u : DiracHilbert) ∈ diracDomain p q A := u.2
  have heq₁ := hu.1.acRep_eqOn_of_rep hy₁ hae₁
  have heq₂ := hu.2.1.acRep_eqOn_of_rep hy₂ hae₂
  have hdx₁ := deriv_eqOn_ae heq₁
  have hbase : ((diracOp p q A u).snd : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      diracExpr₂ p q (acRep (u : DiracHilbert).fst) (acRep (u : DiracHilbert).snd) :=
    MemLp.coeFn_toLp hu.2.2.2.1
  filter_upwards [hbase, hdx₁, ae_restrict_mem measurableSet_Ioo] with t ht hdt htIoo
  have htIcc := Ioo_subset_Icc_self htIoo
  rw [ht]
  simp only [diracExpr₂, hdt, heq₁ htIcc, heq₂ htIcc]

/-- If two potential pairs agree a.e. on `(0, \pi)`, they define the same `diracOp`. -/
theorem diracOp_congr_ae {p₁ p₂ q₁ q₂ : ℝ → ℂ} (A : Matrix (Fin 2) (Fin 4) ℂ)
    (hp : p₁ =ᵐ[volume.restrict (Ioo 0 Real.pi)] p₂)
    (hq : q₁ =ᵐ[volume.restrict (Ioo 0 Real.pi)] q₂) :
    diracOp p₁ q₁ A = diracOp p₂ q₂ A := by
  have hdom : (diracOp p₁ q₁ A).domain = (diracOp p₂ q₂ A).domain := by
    ext u
    have hcongr (h1 : HasACRep u.fst) (h2 : HasACRep u.snd) :
        diracExpr₁ p₁ q₁ (acRep u.fst) (acRep u.snd) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
          diracExpr₁ p₂ q₂ (acRep u.fst) (acRep u.snd) ∧
        diracExpr₂ p₁ q₁ (acRep u.fst) (acRep u.snd) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
          diracExpr₂ p₂ q₂ (acRep u.fst) (acRep u.snd) := by
      constructor
      · filter_upwards [hp, hq] with t hpt hqt
        simp only [diracExpr₁, hpt, hqt]
      · filter_upwards [hp, hq] with t hpt hqt
        simp only [diracExpr₂, hpt, hqt]
    constructor
    · rintro ⟨h1, h2, hL1, hL2, hbc⟩
      obtain ⟨he1, he2⟩ := hcongr h1 h2
      exact ⟨h1, h2, hL1.ae_eq he1, hL2.ae_eq he2, hbc⟩
    · rintro ⟨h1, h2, hL1, hL2, hbc⟩
      obtain ⟨he1, he2⟩ := hcongr h1 h2
      exact ⟨h1, h2, hL1.ae_eq he1.symm, hL2.ae_eq he2.symm, hbc⟩
  refine LinearPMap.ext hdom fun {u} hu₁ hu₂ ↦ ?_
  have hu : u ∈ diracDomain p₁ q₁ A := hu₁
  have hv : u ∈ diracDomain p₂ q₂ A := hu₂
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> apply Lp.ext
  · refine (MemLp.coeFn_toLp hu.2.2.1).trans ?_
    refine EventuallyEq.trans ?_ (MemLp.coeFn_toLp hv.2.2.1).symm
    filter_upwards [hp, hq] with t hpt hqt
    simp only [diracExpr₁, hpt, hqt]
  · refine (MemLp.coeFn_toLp hu.2.2.2.1).trans ?_
    refine EventuallyEq.trans ?_ (MemLp.coeFn_toLp hv.2.2.2.1).symm
    filter_upwards [hp, hq] with t hpt hqt
    simp only [diracExpr₂, hpt, hqt]

/-- The unperturbed Dirac operator $B \mathbf{y}'$ on $\mathbb{H}$ with boundary matrix `A`
(equation `(3)` of the source paper). -/
@[expose] noncomputable def unperturbedDiracOp (A : Matrix (Fin 2) (Fin 4) ℂ) :
    DiracHilbert →ₗ.[ℂ] DiracHilbert :=
  diracOp 0 0 A

theorem unperturbedDiracOp_def (A : Matrix (Fin 2) (Fin 4) ℂ) :
    unperturbedDiracOp A = diracOp 0 0 A := rfl

end Papers.arxiv_2402_10606
