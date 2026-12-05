module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Liu, Wasilij Barsukow, "An
   Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a
   One-dimensional Blood Flow Model", arXiv:2404.18124, https://arxiv.org/abs/2404.18124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.ActiveFlux.GaussLobattoInterp
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

/-!
# Moment Degrees of Freedom and High-Order Interpolation Polynomial Space

Formalization of Section 2.2 (Eqs. `(2.5)`–`(2.8f)`, Definitions 2.1 and 2.2), Section 3.2
(Eqs. `(2.9)` and `(Um)`), and the Gauss–Lobatto–Legendre quadrature-to-moment exactness bridge
for Proposition 1 of Liu & Barsukow (arXiv:2404.18124), proved under standard Lean axioms.

## Main declarations

* `MomentDofIndex`, `momentDof`, `cellMoment`, `feDof`, `IsDualShapeBasis`, `momentReconstruct`,
  `momentInterpolant`: finite element triple $(K, \mathbb{P}^r, \Sigma)$, dual shape basis,
  interpolation operator $I$, and reconstruction operator $R$ (Definition 2.1, `(2.6)`–`(2.8c)`).
* `integral_deriv_mul_shift_eq`, `cellMoment_deriv_eq`: integration-by-parts identities yielding
  the component-wise moment evolution form `(2.5)` and `(2.7)`.
* `monomialBasis`, `momentNormConst`, `refMomentDof`, `refFeDof`: monomial basis, normalization
  constants `(Al)`, constant-function parity normalization, and scaling invariance.
* `eq_zero_of_refFeDof_eq_zero`, `refShapeBasis`, `physShapeBasis`,
  `refMomentReconstruct_eval_poly`: arbitrary-order unisolvence ($r \ge 2$), existence and
  uniqueness of the dual shape basis, and degree-$r$ polynomial reproduction.
* `cellMomentReconstruct`, `gllCellMoment`,
  `cellMomentReconstruct_gllCellMoment_eq_cellGLLReconstruct`,
  `cellMomentReconstruct_gllCellMoment_node`: physical-cell reconstruction `(2.9)`, discrete GLL
  moments, and exact equivalence with nodal GLL Lagrange reconstruction.
* `explicitShapeBasis2`, `explicitShapeBasis3`, `explicitShapeBasis4`, `refShapeBasis_two_eq`,
  `refShapeBasis_three_eq`, `refShapeBasis_four_eq`: explicit quadratic, cubic, and quartic
  shape functions `(2.8d)`–`(2.8f)`.
-/

public section

open scoped Polynomial
open NumericalAnalysis PaperLib.NumericalAnalysis

namespace Papers.arxiv_2404_18124

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s hfs using 1; ext x; simp
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfn, intervalIntegral.integral_add (hf i (Finset.mem_insert_self _ _)) hsum, ih hfs,
      Finset.sum_insert hi]

/-! ### 1. Degrees of Freedom Index Type and General Moment-Endpoint Finite Element -/

/-- Index set for the $r + 1$ degrees of freedom on a cell: left interface value, right interface
value, and the first $r - 1$ interior cell moments ($\ell = 0, \dots, r - 2$). -/
inductive MomentDofIndex (r : ℕ) : Type
  | leftEdge : MomentDofIndex r
  | rightEdge : MomentDofIndex r
  | moment (ℓ : Fin (r - 1)) : MomentDofIndex r
  deriving DecidableEq

/-- Equivalence between `MomentDofIndex r` and `Fin 2 ⊕ Fin (r - 1)`. -/
def momentDofIndexEquiv (r : ℕ) : MomentDofIndex r ≃ Fin 2 ⊕ Fin (r - 1) where
  toFun
    | .leftEdge => Sum.inl 0
    | .rightEdge => Sum.inl 1
    | .moment ℓ => Sum.inr ℓ
  invFun
    | Sum.inl ⟨0, _⟩ => .leftEdge
    | Sum.inl ⟨1, _⟩ => .rightEdge
    | Sum.inr ℓ => .moment ℓ
  left_inv i := by cases i <;> rfl
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ℓ
    · interval_cases i <;> rfl
    · rfl

instance instFintypeMomentDofIndex (r : ℕ) : Fintype (MomentDofIndex r) :=
  Fintype.ofEquiv (Fin 2 ⊕ Fin (r - 1)) (momentDofIndexEquiv r).symm

/-- For $1 \le r$, there are $r + 1$ moment-endpoint degrees of freedom. -/
theorem card_momentDofIndex {r : ℕ} (hr : 1 ≤ r) : Fintype.card (MomentDofIndex r) = r + 1 := by
  rw [Fintype.card_congr (momentDofIndexEquiv r), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]; omega

/-- Expansion of a sum over `MomentDofIndex r` into interface and interior moment terms. -/
theorem sum_momentDofIndex {M : Type*} [AddCommMonoid M] {r : ℕ} (f : MomentDofIndex r → M) :
    ∑ i : MomentDofIndex r, f i =
      f .leftEdge + f .rightEdge + ∑ ℓ : Fin (r - 1), f (.moment ℓ) := by
  rw [Fintype.sum_equiv (momentDofIndexEquiv r) f
      (fun s ↦ f ((momentDofIndexEquiv r).symm s)) (fun i ↦ by simp),
    Fintype.sum_sum_type, Fin.sum_univ_two]; rfl

section GeneralMomentDof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $\ell$-th reference-cell moment functional on $[-\Delta x/2, \Delta x/2]$. -/
noncomputable def momentDof (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) (ℓ : ℕ) (v : ℝ → E) : E :=
  C ℓ • ∫ x in (-dx / 2)..(dx / 2), b ℓ x • v x

theorem momentDof_def (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) (ℓ : ℕ) (v : ℝ → E) :
    momentDof dx b C ℓ v = C ℓ • ∫ x in (-dx / 2)..(dx / 2), b ℓ x • v x := by rfl

theorem momentDof_real_def (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) (ℓ : ℕ) (v : ℝ → ℝ) :
    momentDof dx b C ℓ v = C ℓ * ∫ x in (-dx / 2)..(dx / 2), b ℓ x * v x := by
  simp [momentDof_def]

/-- The $\ell$-th physical-cell moment on $K_j = [x_{j-1/2}, x_{j+1/2}]$ with shifted test
function $x \mapsto b_\ell(x - x_j)$ and normalization constant `C ℓ`. -/
noncomputable def cellMoment (dx : ℝ) (j : ℤ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) (ℓ : ℕ)
    (u : ℝ → E) : E :=
  C ℓ • ∫ x in FiniteVolume.cellLeftEdge dx j..FiniteVolume.cellRightEdge dx j,
    b ℓ (x - FiniteVolume.cellCenter dx j) • u x

theorem cellMoment_def (dx : ℝ) (j : ℤ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) (ℓ : ℕ) (u : ℝ → E) :
    cellMoment dx j b C ℓ u =
      C ℓ • ∫ x in FiniteVolume.cellLeftEdge dx j..FiniteVolume.cellRightEdge dx j,
        b ℓ (x - FiniteVolume.cellCenter dx j) • u x := by rfl

/-- Physical-cell moments equal reference-cell moments of the cell-centered shifted function. -/
theorem cellMoment_eq_momentDof_shift (dx : ℝ) (j : ℤ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) (ℓ : ℕ)
    (u : ℝ → E) :
    cellMoment dx j b C ℓ u =
      momentDof dx b C ℓ (fun y ↦ u (y + FiniteVolume.cellCenter dx j)) := by
  rw [cellMoment_def, momentDof_def]; congr 1
  have hL : FiniteVolume.cellLeftEdge dx j - FiniteVolume.cellCenter dx j = -dx / 2 := by
    rw [FiniteVolume.cellLeftEdge_def, FiniteVolume.cellCenter_def]; ring
  have hR : FiniteVolume.cellRightEdge dx j - FiniteVolume.cellCenter dx j = dx / 2 := by
    rw [FiniteVolume.cellRightEdge_def, FiniteVolume.cellCenter_def]; ring
  simpa only [sub_add_cancel, hL, hR] using intervalIntegral.integral_comp_sub_right
    (f := fun y ↦ b ℓ y • u (y + FiniteVolume.cellCenter dx j))
    (a := FiniteVolume.cellLeftEdge dx j) (b := FiniteVolume.cellRightEdge dx j)
    (FiniteVolume.cellCenter dx j)

end GeneralMomentDof

/-- Finite element degree-of-freedom functional $\sigma_i$ on $[-\Delta x/2, \Delta x/2]$: point
evaluations at $\pm \Delta x/2$ and normalized interior moments. -/
noncomputable def feDof (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ}
    (i : MomentDofIndex r) (v : ℝ → ℝ) : ℝ :=
  match i with
  | .leftEdge => v (-dx / 2)
  | .rightEdge => v (dx / 2)
  | .moment ℓ => momentDof dx b C ℓ.1 v

@[simp, grind =]
theorem feDof_leftEdge (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ} (v : ℝ → ℝ) :
    feDof dx b C (r := r) .leftEdge v = v (-dx / 2) := by rfl

@[simp, grind =]
theorem feDof_rightEdge (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ} (v : ℝ → ℝ) :
    feDof dx b C (r := r) .rightEdge v = v (dx / 2) := by rfl

@[simp, grind =]
theorem feDof_moment (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ} (ℓ : Fin (r - 1))
    (v : ℝ → ℝ) : feDof dx b C (.moment ℓ) v = momentDof dx b C ℓ.1 v := by rfl

/-- A polynomial family `B` of degree at most $r$ is a dual shape basis for `(dx, b, C)` if
$\sigma_i(B_s) = \delta_{is}$ for all indices $i, s$. -/
def IsDualShapeBasis (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ}
    (B : MomentDofIndex r → ℝ[X]) : Prop :=
  (∀ i, (B i).natDegree ≤ r) ∧
    ∀ i s, feDof dx b C i (fun x ↦ (B s).eval x) = if i = s then 1 else 0

theorem isDualShapeBasis_iff (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ}
    (B : MomentDofIndex r → ℝ[X]) :
    IsDualShapeBasis dx b C B ↔
      (∀ i, (B i).natDegree ≤ r) ∧
        ∀ i s, feDof dx b C i (fun x ↦ (B s).eval x) = if i = s then 1 else 0 := by rfl

/-- Module-valued polynomial reconstruction operator $R(a)(x) = \sum_i B_i(x) \cdot a_i$. -/
noncomputable def momentReconstruct {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (B : MomentDofIndex r → ℝ[X]) (a : MomentDofIndex r → E) (x : ℝ) : E :=
  ∑ i : MomentDofIndex r, (B i).eval x • a i

theorem momentReconstruct_def {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (B : MomentDofIndex r → ℝ[X]) (a : MomentDofIndex r → E) (x : ℝ) :
    momentReconstruct B a x = ∑ i : MomentDofIndex r, (B i).eval x • a i := by rfl

/-- Scalar finite element interpolation operator $I(v)(x) = \sum_i \sigma_i(v) B_i(x)$. -/
noncomputable def momentInterpolant (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ}
    (B : MomentDofIndex r → ℝ[X]) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  momentReconstruct B (fun i ↦ feDof dx b C i v) x

theorem momentInterpolant_def (dx : ℝ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) {r : ℕ}
    (B : MomentDofIndex r → ℝ[X]) (v : ℝ → ℝ) (x : ℝ) :
    momentInterpolant dx b C B v x = momentReconstruct B (fun i ↦ feDof dx b C i v) x := by rfl

/-- Applying any degree-of-freedom functional $\sigma_i$ to a reconstruction from a dual shape
basis recovers the corresponding coefficient $a_i$. -/
theorem feDof_momentReconstruct {dx : ℝ} {b : ℕ → ℝ → ℝ} {C : ℕ → ℝ} {r : ℕ}
    {B : MomentDofIndex r → ℝ[X]} (hB : IsDualShapeBasis dx b C B)
    (hb : ∀ ℓ : Fin (r - 1), ∀ s : MomentDofIndex r,
      IntervalIntegrable (fun x ↦ b ℓ.1 x * (B s).eval x) MeasureTheory.volume (-dx / 2) (dx / 2))
    (a : MomentDofIndex r → ℝ) (i : MomentDofIndex r) :
    feDof dx b C i (momentReconstruct B a) = a i := by
  cases i with
  | leftEdge =>
    have h := fun s ↦ hB.2 .leftEdge s
    simp only [feDof_leftEdge, momentReconstruct_def, smul_eq_mul] at h ⊢; simp [h, mul_comm]
  | rightEdge =>
    have h := fun s ↦ hB.2 .rightEdge s
    simp only [feDof_rightEdge, momentReconstruct_def, smul_eq_mul] at h ⊢; simp [h, mul_comm]
  | moment ℓ =>
    simp only [feDof_moment, momentDof_real_def, momentReconstruct_def, smul_eq_mul]
    have hfn : (fun x ↦ b ℓ.1 x * ∑ s : MomentDofIndex r, (B s).eval x * a s) =
        fun x ↦ ∑ s : MomentDofIndex r, a s * (b ℓ.1 x * (B s).eval x) := by
      ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn, intervalIntegral_finset_sum Finset.univ fun s _ ↦ (hb ℓ s).const_mul (a s),
      Finset.mul_sum]
    have hterm : ∀ s : MomentDofIndex r,
        C ℓ.1 * ∫ x in (-dx / 2)..(dx / 2), a s * (b ℓ.1 x * (B s).eval x) =
          a s * if MomentDofIndex.moment ℓ = s then 1 else 0 := fun s ↦ by
      have hs := hB.2 (.moment ℓ) s
      simp only [feDof_moment, momentDof_real_def] at hs
      rw [intervalIntegral.integral_const_mul, ← hs]; ring
    simp_rw [hterm]; simp

/-- The finite element interpolation operator reproduces every degree-of-freedom functional on a
dual shape basis. -/
theorem feDof_momentInterpolant {dx : ℝ} {b : ℕ → ℝ → ℝ} {C : ℕ → ℝ} {r : ℕ}
    {B : MomentDofIndex r → ℝ[X]} (hB : IsDualShapeBasis dx b C B)
    (hb : ∀ ℓ : Fin (r - 1), ∀ s : MomentDofIndex r,
      IntervalIntegrable (fun x ↦ b ℓ.1 x * (B s).eval x) MeasureTheory.volume (-dx / 2) (dx / 2))
    (v : ℝ → ℝ) (i : MomentDofIndex r) :
    feDof dx b C i (momentInterpolant dx b C B v) = feDof dx b C i v :=
  feDof_momentReconstruct hB hb (fun s ↦ feDof dx b C s v) i

/-- Component-wise integration-by-parts identity over cell $K_j = [x_{j-1/2}, x_{j+1/2}]$ for a
differentiable flux $F$ tested against a shifted differentiable basis function. -/
theorem integral_deriv_mul_shift_eq (dx : ℝ) (j : ℤ) {F F' bℓ bℓ' : ℝ → ℝ}
    (hF : ∀ x ∈ Set.uIcc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j),
      HasDerivAt F (F' x) x)
    (hb : ∀ y ∈ Set.uIcc (-dx / 2) (dx / 2), HasDerivAt bℓ (bℓ' y) y)
    (hF' : IntervalIntegrable F' MeasureTheory.volume
      (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j))
    (hb' : IntervalIntegrable bℓ' MeasureTheory.volume (-dx / 2) (dx / 2)) :
    ∫ x in FiniteVolume.cellLeftEdge dx j..FiniteVolume.cellRightEdge dx j,
        F' x * bℓ (x - FiniteVolume.cellCenter dx j) =
      F (FiniteVolume.cellRightEdge dx j) * bℓ (dx / 2) -
      F (FiniteVolume.cellLeftEdge dx j) * bℓ (-dx / 2) -
      ∫ x in FiniteVolume.cellLeftEdge dx j..FiniteVolume.cellRightEdge dx j,
        F x * bℓ' (x - FiniteVolume.cellCenter dx j) := by
  have hL : FiniteVolume.cellLeftEdge dx j - FiniteVolume.cellCenter dx j = -dx / 2 := by
    rw [FiniteVolume.cellLeftEdge_def, FiniteVolume.cellCenter_def]; ring
  have hR : FiniteVolume.cellRightEdge dx j - FiniteVolume.cellCenter dx j = dx / 2 := by
    rw [FiniteVolume.cellRightEdge_def, FiniteVolume.cellCenter_def]; ring
  have hbShift : ∀ x ∈ Set.uIcc (FiniteVolume.cellLeftEdge dx j)
      (FiniteVolume.cellRightEdge dx j),
      HasDerivAt (fun t ↦ bℓ (t - FiniteVolume.cellCenter dx j))
        (bℓ' (x - FiniteVolume.cellCenter dx j)) x := fun x hx ↦ by
    have hy : x - FiniteVolume.cellCenter dx j ∈ Set.uIcc (-dx / 2) (dx / 2) := by
      rw [← hL, ← hR, Set.uIcc] at *
      exact ⟨by linarith [hx.1, (min_sub_sub_right (FiniteVolume.cellLeftEdge dx j)
        (FiniteVolume.cellRightEdge dx j) (FiniteVolume.cellCenter dx j)).symm],
        by linarith [hx.2, (max_sub_sub_right (FiniteVolume.cellLeftEdge dx j)
          (FiniteVolume.cellRightEdge dx j) (FiniteVolume.cellCenter dx j)).symm]⟩
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hb _ hy).comp x ((hasDerivAt_id x).sub_const (FiniteVolume.cellCenter dx j))
  have hb'Shift : IntervalIntegrable (fun x ↦ bℓ' (x - FiniteVolume.cellCenter dx j))
      MeasureTheory.volume
      (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j) := by
    rw [← hL, ← hR] at hb'
    simpa only [sub_add_cancel] using hb'.comp_sub_right (FiniteVolume.cellCenter dx j)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hbShift hF hb'Shift hF'
  have hc1 : (fun x ↦ F' x * bℓ (x - FiniteVolume.cellCenter dx j)) =
      fun x ↦ bℓ (x - FiniteVolume.cellCenter dx j) * F' x := by ext x; ring
  have hc2 : (fun x ↦ F x * bℓ' (x - FiniteVolume.cellCenter dx j)) =
      fun x ↦ bℓ' (x - FiniteVolume.cellCenter dx j) * F x := by ext x; ring
  rw [hc1, hc2, hibp, hL, hR]; ring

/-- Normalized integration-by-parts form of the flux moment term on cell $K_j$. -/
theorem cellMoment_deriv_eq (dx : ℝ) (j : ℤ) (b : ℕ → ℝ → ℝ) (C : ℕ → ℝ) (ℓ : ℕ)
    {F F' bℓ' : ℝ → ℝ}
    (hF : ∀ x ∈ Set.uIcc (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j),
      HasDerivAt F (F' x) x)
    (hb : ∀ y ∈ Set.uIcc (-dx / 2) (dx / 2), HasDerivAt (b ℓ) (bℓ' y) y)
    (hF' : IntervalIntegrable F' MeasureTheory.volume
      (FiniteVolume.cellLeftEdge dx j) (FiniteVolume.cellRightEdge dx j))
    (hb' : IntervalIntegrable bℓ' MeasureTheory.volume (-dx / 2) (dx / 2)) :
    cellMoment dx j b C ℓ F' =
      C ℓ * (F (FiniteVolume.cellRightEdge dx j) * b ℓ (dx / 2) -
        F (FiniteVolume.cellLeftEdge dx j) * b ℓ (-dx / 2)) -
      C ℓ * ∫ x in FiniteVolume.cellLeftEdge dx j..FiniteVolume.cellRightEdge dx j,
        F x * bℓ' (x - FiniteVolume.cellCenter dx j) := by
  have hc : (fun x ↦ b ℓ (x - FiniteVolume.cellCenter dx j) • F' x) =
      fun x ↦ F' x * b ℓ (x - FiniteVolume.cellCenter dx j) := by ext x; simp [mul_comm]
  rw [cellMoment_def, smul_eq_mul, hc, integral_deriv_mul_shift_eq dx j hF hb hF' hb']; ring

/-! ### 2. Monomial Basis, Normalization Constants, and Arbitrary-Order Unisolvence -/

/-- Monomial moment test function $b_\ell(x) = x^\ell$. -/
def monomialBasis (ℓ : ℕ) (x : ℝ) : ℝ := x ^ ℓ

@[simp, grind =]
theorem monomialBasis_apply (ℓ : ℕ) (x : ℝ) : monomialBasis ℓ x = x ^ ℓ := by rfl

/-- Normalization constant $C_\ell = (\ell + 1) 2^\ell / \Delta x^{\ell + 1}$ chosen so that
even-index monomial moments of the constant function $1$ equal $1$. -/
noncomputable def momentNormConst (dx : ℝ) (ℓ : ℕ) : ℝ :=
  ((ℓ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ / dx ^ (ℓ + 1)

theorem momentNormConst_def (dx : ℝ) (ℓ : ℕ) :
    momentNormConst dx ℓ = ((ℓ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ / dx ^ (ℓ + 1) := by rfl

theorem momentNormConst_pos {dx : ℝ} (hdx : 0 < dx) (ℓ : ℕ) : 0 < momentNormConst dx ℓ := by
  rw [momentNormConst_def]; positivity

@[simp, grind =]
theorem momentNormConst_zero (dx : ℝ) : momentNormConst dx 0 = 1 / dx := by
  rw [momentNormConst_def]; norm_num

theorem momentNormConst_one (dx : ℝ) : momentNormConst dx 1 = 4 / dx ^ 2 := by
  rw [momentNormConst_def]; norm_num

theorem momentNormConst_two (dx : ℝ) : momentNormConst dx 2 = 12 / dx ^ 3 := by
  rw [momentNormConst_def]; norm_num

theorem momentNormConst_three (dx : ℝ) : momentNormConst dx 3 = 32 / dx ^ 4 := by
  rw [momentNormConst_def]; norm_num

theorem momentNormConst_four (dx : ℝ) : momentNormConst dx 4 = 80 / dx ^ 5 := by
  rw [momentNormConst_def]; norm_num

/-- The zeroth monomial cell moment equals the finite-volume cell average. -/
theorem cellMoment_monomial_zero_eq_cellAverageInt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (dx : ℝ) (j : ℤ) (u : ℝ → E) :
    cellMoment dx j monomialBasis (momentNormConst dx) 0 u =
      FiniteVolume.cellAverageInt dx u j := by
  simp [cellMoment_def, FiniteVolume.cellAverageInt_def, one_div]

/-- Even-order monomial moments normalize the constant function $1$ to $1$. -/
theorem momentDof_monomial_one_of_even {dx : ℝ} (hdx : dx ≠ 0) {ℓ : ℕ} (hℓ : Even ℓ) :
    momentDof dx monomialBasis (momentNormConst dx) ℓ (fun _ ↦ (1 : ℝ)) = 1 := by
  obtain ⟨k, rfl⟩ := hℓ
  rw [momentDof_real_def, momentNormConst_def]
  simp only [monomialBasis_apply, mul_one, integral_pow]
  have hneg : (-dx / 2) ^ (k + k + 1) = -(dx / 2) ^ (k + k + 1) := by
    rw [neg_div, neg_pow, show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
  have h2 : (2 : ℝ) ^ (k + k + 1) ≠ 0 := by positivity
  have hdx' : dx ^ (k + k + 1) ≠ 0 := pow_ne_zero _ hdx
  have hnat : ((k + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [hneg, sub_neg_eq_add, div_pow, ← two_mul]
  field_simp [hdx', h2, hnat]; push_cast; rw [pow_succ]; ring

/-- Odd-order monomial moments vanish on the constant function $1$. -/
theorem momentDof_monomial_one_of_odd (dx : ℝ) {ℓ : ℕ} (hℓ : Odd ℓ) :
    momentDof dx monomialBasis (momentNormConst dx) ℓ (fun _ ↦ (1 : ℝ)) = 0 := by
  obtain ⟨k, rfl⟩ := hℓ
  rw [momentDof_real_def]; simp only [monomialBasis_apply, mul_one, integral_pow]
  have hneg : (-dx / 2) ^ (2 * k + 1 + 1) = (dx / 2) ^ (2 * k + 1 + 1) := by
    rw [neg_div, neg_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
  rw [hneg, sub_self, zero_div, mul_zero]

theorem feDof_monomial_one_of_even {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} {ℓ : Fin (r - 1)}
    (hℓ : Even ℓ.1) :
    feDof dx monomialBasis (momentNormConst dx) (.moment ℓ) (fun _ ↦ 1) = 1 :=
  momentDof_monomial_one_of_even hdx hℓ

theorem feDof_monomial_one_of_odd (dx : ℝ) {r : ℕ} {ℓ : Fin (r - 1)} (hℓ : Odd ℓ.1) :
    feDof dx monomialBasis (momentNormConst dx) (.moment ℓ) (fun _ ↦ 1) = 0 :=
  momentDof_monomial_one_of_odd dx hℓ

/-- Reference-coordinate ($\xi \in [-1/2, 1/2]$) monomial moment functional on polynomials. -/
noncomputable def refMomentDof (ℓ : ℕ) (p : ℝ[X]) : ℝ :=
  ((ℓ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ξ ^ ℓ * p.eval ξ

theorem refMomentDof_def (ℓ : ℕ) (p : ℝ[X]) :
    refMomentDof ℓ p =
      ((ℓ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ *
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ξ ^ ℓ * p.eval ξ := by rfl

/-- Reference-coordinate degree-of-freedom functional on polynomials for $[-1/2, 1/2]$. -/
noncomputable def refFeDof {r : ℕ} (i : MomentDofIndex r) (p : ℝ[X]) : ℝ :=
  match i with
  | .leftEdge => p.eval (-1 / 2)
  | .rightEdge => p.eval (1 / 2)
  | .moment ℓ => refMomentDof ℓ.1 p

@[simp, grind =]
theorem refFeDof_leftEdge {r : ℕ} (p : ℝ[X]) :
    refFeDof (r := r) .leftEdge p = p.eval (-1 / 2) := by rfl

@[simp, grind =]
theorem refFeDof_rightEdge {r : ℕ} (p : ℝ[X]) :
    refFeDof (r := r) .rightEdge p = p.eval (1 / 2) := by rfl

@[simp, grind =]
theorem refFeDof_moment {r : ℕ} (ℓ : Fin (r - 1)) (p : ℝ[X]) :
    refFeDof (.moment ℓ) p = refMomentDof ℓ.1 p := by rfl

theorem refFeDof_add {r : ℕ} (i : MomentDofIndex r) (p q : ℝ[X]) :
    refFeDof i (p + q) = refFeDof i p + refFeDof i q := by
  cases i with
  | leftEdge => simp
  | rightEdge => simp
  | moment ℓ =>
    simp only [refFeDof_moment, refMomentDof_def, Polynomial.eval_add, mul_add]
    have hp : IntervalIntegrable (fun ξ ↦ ξ ^ ℓ.1 * p.eval ξ)
        MeasureTheory.volume (-1 / 2) (1 / 2) :=
      ((continuous_pow ℓ.1).mul p.continuous).intervalIntegrable _ _
    have hq : IntervalIntegrable (fun ξ ↦ ξ ^ ℓ.1 * q.eval ξ)
        MeasureTheory.volume (-1 / 2) (1 / 2) :=
      ((continuous_pow ℓ.1).mul q.continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hp hq, mul_add]

theorem refFeDof_smul {r : ℕ} (i : MomentDofIndex r) (a : ℝ) (p : ℝ[X]) :
    refFeDof i (a • p) = a * refFeDof i p := by
  cases i with
  | leftEdge => simp
  | rightEdge => simp
  | moment ℓ =>
    simp only [refFeDof_moment, refMomentDof_def, Polynomial.eval_smul, smul_eq_mul]
    have h : (fun ξ ↦ ξ ^ ℓ.1 * (a * p.eval ξ)) = fun ξ ↦ a * (ξ ^ ℓ.1 * p.eval ξ) := by
      ext ξ; ring
    rw [h, intervalIntegral.integral_const_mul]; ring

theorem refFeDof_sub {r : ℕ} (i : MomentDofIndex r) (p q : ℝ[X]) :
    refFeDof i (p - q) = refFeDof i p - refFeDof i q := by
  rw [sub_eq_add_neg, refFeDof_add, show -q = (-1 : ℝ) • q by simp, refFeDof_smul]; ring

theorem refFeDof_sum {ι : Type*} {r : ℕ} (s : Finset ι) (i : MomentDofIndex r) (f : ι → ℝ[X]) :
    refFeDof i (∑ k ∈ s, f k) = ∑ k ∈ s, refFeDof i (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => cases i <;> simp [refMomentDof_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, refFeDof_add, ih, Finset.sum_insert ha]

/-- Scaling invariance of the monomial moment-endpoint degrees of freedom under
$x \mapsto x / \Delta x$. -/
theorem feDof_monomial_eval_div {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} (i : MomentDofIndex r)
    (p : ℝ[X]) :
    feDof dx monomialBasis (momentNormConst dx) i (fun x ↦ p.eval (x / dx)) = refFeDof i p := by
  cases i with
  | leftEdge => simp only [feDof_leftEdge, refFeDof_leftEdge]; congr 1; field_simp [hdx]
  | rightEdge => simp only [feDof_rightEdge, refFeDof_rightEdge]; congr 1; field_simp [hdx]
  | moment ℓ =>
    simp only [feDof_moment, momentDof_real_def, momentNormConst_def, monomialBasis_apply,
      refFeDof_moment, refMomentDof_def]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun ξ ↦ (dx * ξ) ^ ℓ.1 * p.eval ξ) (a := -dx / 2) (b := dx / 2) (c := dx⁻¹)
      (inv_ne_zero hdx)
    have hfn : (fun x ↦ x ^ ℓ.1 * p.eval (x / dx)) =
        fun x ↦ (dx * (dx⁻¹ * x)) ^ ℓ.1 * p.eval (dx⁻¹ * x) := by
      ext x; rw [mul_inv_cancel_left₀ hdx, div_eq_inv_mul]
    have hmul : (fun ξ ↦ (dx * ξ) ^ ℓ.1 * p.eval ξ) =
        fun ξ ↦ dx ^ ℓ.1 * (ξ ^ ℓ.1 * p.eval ξ) := by ext ξ; rw [mul_pow]; ring
    rw [hfn, hcomp, show dx⁻¹ * (-dx / 2) = -1 / 2 by field_simp [hdx],
      show dx⁻¹ * (dx / 2) = 1 / 2 by field_simp [hdx], hmul,
      intervalIntegral.integral_const_mul, inv_inv, smul_eq_mul, pow_succ]
    field_simp [hdx]

/-- **Arbitrary-order unisolvence**: for every $r \ge 2$, any polynomial $p \in \mathbb{P}^r$
whose endpoint values at $\pm 1/2$ and first $r - 1$ monomial moments vanish is zero. -/
theorem eq_zero_of_refFeDof_eq_zero {r : ℕ} (hr : 2 ≤ r) {p : ℝ[X]} (hp : p.natDegree ≤ r)
    (h0 : ∀ i : MomentDofIndex r, refFeDof i p = 0) : p = 0 := by
  by_contra hp0
  obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show p.IsRoot (-1 / 2) by simpa using h0 .leftEdge)
  have hp₁R : p₁.IsRoot (1 / 2) := by
    have h := congrArg (Polynomial.eval (1 / 2 : ℝ)) hp₁
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      show p.eval (1 / 2) = 0 from h0 .rightEdge] at h
    change p₁.eval (1 / 2) = 0; linarith
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hp₁R
  let q : ℝ[X] := -q₁
  let w : ℝ[X] := Polynomial.C (1 / 4 : ℝ) - Polynomial.X ^ 2
  have hpw : p = w * q := by
    have hC1 : (Polynomial.C (-1 / 2 : ℝ) : ℝ[X]) = -Polynomial.C (1 / 2 : ℝ) := by
      rw [← map_neg]; norm_num
    have hC2 : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ) =
        Polynomial.C (1 / 4 : ℝ) := by
      rw [← map_mul]; norm_num
    have h1 : (Polynomial.X - Polynomial.C (-1 / 2 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) = -w := by
      rw [hC1]; dsimp only [w]; linear_combination -hC2
    rw [hp₁, hq₁, ← mul_assoc, h1]; dsimp only [q]; ring
  have hq0 : q ≠ 0 := fun hq ↦ hp0 (by rw [hpw, hq, mul_zero])
  have hw0 : w ≠ 0 := fun hw ↦ by have h := congrArg (Polynomial.eval (0 : ℝ)) hw; simp [w] at h
  have hw_deg : w.natDegree = 2 := by
    have hle : (Polynomial.C (1 / 4 : ℝ) - Polynomial.X ^ 2).natDegree ≤ 2 := by compute_degree!
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by simp [w]))
  have hq_deg : q.natDegree ≤ r - 2 := by
    have hm := Polynomial.natDegree_mul hw0 hq0; rw [← hpw, hw_deg] at hm; omega
  have hint_zero : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (1 / 4 - ξ ^ 2) * (q.eval ξ) ^ 2 = 0 := by
    have hfn : (fun ξ : ℝ ↦ (1 / 4 - ξ ^ 2) * (q.eval ξ) ^ 2) =
        fun ξ ↦ ∑ ℓ ∈ Finset.range (r - 1), q.coeff ℓ * (ξ ^ ℓ * p.eval ξ) := by
      ext ξ
      have hqe := Polynomial.eval_eq_sum_range' (p := q) (n := r - 1) (by omega) ξ
      have hpe : p.eval ξ = (1 / 4 - ξ ^ 2) * q.eval ξ := by rw [hpw]; simp [w]
      rw [show (1 / 4 - ξ ^ 2) * (q.eval ξ) ^ 2 = q.eval ξ * p.eval ξ by rw [hpe]; ring, hqe,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfn, intervalIntegral_finset_sum]
    · refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hm := h0 (.moment ⟨ℓ, Finset.mem_range.mp hℓ⟩)
      simp only [refFeDof_moment, refMomentDof_def] at hm
      rw [intervalIntegral.integral_const_mul,
        (mul_eq_zero.mp hm).resolve_left (by positivity), mul_zero]
    · intro ℓ _
      exact (continuous_const.mul ((continuous_pow ℓ).mul p.continuous)).intervalIntegrable _ _
  have hsub : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ (q.roots.toFinset : Set ℝ) := fun ξ hξ ↦ by
    refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr ?_))
    by_contra hne
    have hf_cont : ContinuousOn (fun t : ℝ ↦ (1 / 4 - t ^ 2) * (q.eval t) ^ 2)
        (Set.Icc (-1 / 2) (1 / 2)) :=
      ((continuous_const.sub (continuous_pow 2)).mul (q.continuous.pow 2)).continuousOn
    have hpos := intervalIntegral.integral_pos (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hf_cont
      (fun t ht ↦ mul_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg _))
      ⟨ξ, Set.Ioo_subset_Icc_self hξ, mul_pos (by nlinarith [hξ.1, hξ.2]) (sq_pos_of_ne_zero hne)⟩
    linarith
  exact (Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).not_finite
    ((q.roots.toFinset.finite_toSet).subset hsub)

/-! ### 3. Arbitrary-Order Dual Shape Basis and Physical-Cell Reconstruction -/

private noncomputable def polyOfCoeffs (r : ℕ) (c : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (r + 1), Polynomial.C (c k) * Polynomial.X ^ k.1

private theorem natDegree_polyOfCoeffs_le (r : ℕ) (c : Fin (r + 1) → ℝ) :
    (polyOfCoeffs r c).natDegree ≤ r := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ ↦ ?_
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (c k) k.1) (Nat.lt_succ_iff.mp k.2)

private theorem coeff_polyOfCoeffs (r : ℕ) (c : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    (polyOfCoeffs r c).coeff k.1 = c k := by
  have h := map_sum (Polynomial.lcoeff ℝ k.1)
    (fun j : Fin (r + 1) ↦ Polynomial.C (c j) * Polynomial.X ^ j.1) Finset.univ
  change (polyOfCoeffs r c).coeff k.1 = _ at h
  rw [h, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [show k.1 ≠ j.1 from fun e ↦ hjk (Fin.ext e.symm)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private noncomputable def refFeDofCoeffsEquiv {r : ℕ} (hr : 2 ≤ r) :
    (Fin (r + 1) → ℝ) ≃ₗ[ℝ] (MomentDofIndex r → ℝ) := by
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (MomentDofIndex r → ℝ) :=
    { toFun := fun c i ↦ refFeDof i (polyOfCoeffs r c)
      map_add' := fun c d ↦ by
        ext i; simp only [Pi.add_apply, ← refFeDof_add, polyOfCoeffs, map_add, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← refFeDof_smul, polyOfCoeffs,
          Finset.smul_sum, Polynomial.smul_eq_C_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul] }
  refine L.linearEquivOfInjective (fun c d h ↦ funext fun k ↦ ?_) ?_
  · have h0 : polyOfCoeffs r (c - d) = 0 :=
      eq_zero_of_refFeDof_eq_zero hr (natDegree_polyOfCoeffs_le r _) fun i ↦ by
        have hsub : polyOfCoeffs r (c - d) = polyOfCoeffs r c - polyOfCoeffs r d := by
          simp [polyOfCoeffs, sub_mul, Finset.sum_sub_distrib]
        rw [hsub, refFeDof_sub]; exact sub_eq_zero.mpr (congrFun h i)
    have hk := congrArg (fun p : ℝ[X] ↦ p.coeff k.1) h0
    rw [coeff_polyOfCoeffs] at hk
    exact sub_eq_zero.mp (by simpa using hk)
  · have hr1 : 1 ≤ r := by omega
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype]; simp [card_momentDofIndex hr1]

/-- The unique dual polynomial shape basis on $[-1/2, 1/2]$ of degree at most $r$ for the
monomial moment-endpoint degrees of freedom (defined canonically for $r \ge 2$). -/
noncomputable def refShapeBasis (r : ℕ) (i : MomentDofIndex r) : ℝ[X] :=
  if hr : 2 ≤ r then polyOfCoeffs r ((refFeDofCoeffsEquiv hr).symm (Pi.single i (1 : ℝ))) else 0

/-- Every reference shape basis polynomial has degree at most $r$. -/
theorem natDegree_refShapeBasis_le {r : ℕ} (hr : 2 ≤ r) (i : MomentDofIndex r) :
    (refShapeBasis r i).natDegree ≤ r := by
  simp only [refShapeBasis, hr, ↓reduceDIte]; exact natDegree_polyOfCoeffs_le r _

/-- Kronecker delta duality of `refShapeBasis`: $\sigma_i(B_s) = \delta_{is}$ ($r \ge 2$). -/
theorem refFeDof_refShapeBasis {r : ℕ} (hr : 2 ≤ r) (i s : MomentDofIndex r) :
    refFeDof i (refShapeBasis r s) = if i = s then 1 else 0 := by
  simp only [refShapeBasis, hr, ↓reduceDIte]
  have happ := congrFun ((refFeDofCoeffsEquiv hr).apply_symm_apply (Pi.single s (1 : ℝ))) i
  rw [Pi.single_apply] at happ; exact happ

/-- Uniqueness of the dual shape basis on $[-1/2, 1/2]$ for every $r \ge 2$. -/
theorem eq_refShapeBasis_of_dual {r : ℕ} (hr : 2 ≤ r) {B : MomentDofIndex r → ℝ[X]}
    (hdeg : ∀ s, (B s).natDegree ≤ r)
    (hdual : ∀ i s, refFeDof i (B s) = if i = s then 1 else 0) :
    B = refShapeBasis r := by
  funext s
  have hsub : (B s - refShapeBasis r s).natDegree ≤ r :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hdeg s) (natDegree_refShapeBasis_le hr s))
  exact sub_eq_zero.mp (eq_zero_of_refFeDof_eq_zero hr hsub
    fun i ↦ by rw [refFeDof_sub, hdual i s, refFeDof_refShapeBasis hr i s, sub_self])

/-- Physical-cell scaled shape basis $x \mapsto B_i(x / \Delta x)$ on
$[-\Delta x/2, \Delta x/2]$. -/
noncomputable def physShapeBasis (dx : ℝ) (r : ℕ) (i : MomentDofIndex r) : ℝ[X] :=
  (refShapeBasis r i).comp (Polynomial.C dx⁻¹ * Polynomial.X)

theorem physShapeBasis_eval (dx : ℝ) (r : ℕ) (i : MomentDofIndex r) (x : ℝ) :
    (physShapeBasis dx r i).eval x = (refShapeBasis r i).eval (x / dx) := by
  simp [physShapeBasis, Polynomial.eval_comp, div_eq_inv_mul]

/-- For every $r \ge 2$ and $\Delta x \neq 0$, `physShapeBasis dx r` is a dual shape basis on
$[-\Delta x/2, \Delta x/2]$. -/
theorem isDualShapeBasis_physShapeBasis {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} (hr : 2 ≤ r) :
    IsDualShapeBasis dx monomialBasis (momentNormConst dx) (physShapeBasis dx r) := by
  refine ⟨fun i ↦ ?_, fun i s ↦ ?_⟩
  · refine le_trans Polynomial.natDegree_comp_le ?_
    have hdeg1 : (Polynomial.C dx⁻¹ * Polynomial.X).natDegree ≤ 1 := by compute_degree!
    exact le_trans (Nat.mul_le_mul_left _ hdeg1) (by simpa using natDegree_refShapeBasis_le hr i)
  · simp_rw [physShapeBasis_eval]
    rw [feDof_monomial_eval_div hdx i (refShapeBasis r s), refFeDof_refShapeBasis hr i s]

/-- Exact polynomial reproduction identity on $[-1/2, 1/2]$ ($r \ge 2$, $\deg p \le r$). -/
theorem sum_refFeDof_smul_refShapeBasis {r : ℕ} (hr : 2 ≤ r) {p : ℝ[X]} (hp : p.natDegree ≤ r) :
    ∑ i : MomentDofIndex r, refFeDof i p • refShapeBasis r i = p := by
  set q : ℝ[X] := ∑ i : MomentDofIndex r, refFeDof i p • refShapeBasis r i
  have hq_deg : q.natDegree ≤ r := Polynomial.natDegree_sum_le_of_forall_le Finset.univ _
    fun i _ ↦ le_trans (Polynomial.natDegree_smul_le _ _) (natDegree_refShapeBasis_le hr i)
  refine sub_eq_zero.mp (eq_zero_of_refFeDof_eq_zero hr
    (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hq_deg hp)) fun j ↦ ?_)
  rw [refFeDof_sub, refFeDof_sum]; simp [refFeDof_smul, refFeDof_refShapeBasis hr]

/-- Pointwise polynomial reproduction on $[-1/2, 1/2]$ for all $r \ge 2$ and $\deg p \le r$. -/
theorem refMomentReconstruct_eval_poly {r : ℕ} (hr : 2 ≤ r) {p : ℝ[X]} (hp : p.natDegree ≤ r)
    (ξ : ℝ) :
    momentReconstruct (refShapeBasis r) (fun i ↦ refFeDof i p) ξ = p.eval ξ := by
  have h := congrArg (Polynomial.evalRingHom ξ) (sum_refFeDof_smul_refShapeBasis hr hp)
  rw [map_sum] at h
  simpa only [momentReconstruct_def, Polynomial.coe_evalRingHom, Polynomial.eval_smul,
    smul_eq_mul, mul_comm] using h

section CellMomentReconstruct

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Physical-cell degree-$r$ polynomial reconstruction on $K_j = [x_{j-1/2}, x_{j+1/2}]$ from
interface values `uL`, `uR` and interior cell moments `moms`. -/
noncomputable def cellMomentReconstruct (dx : ℝ) (j : ℤ) (r : ℕ) (uL uR : E)
    (moms : Fin (r - 1) → E) (x : ℝ) : E :=
  (refShapeBasis r .leftEdge).eval ((x - FiniteVolume.cellCenter dx j) / dx) • uL +
    (refShapeBasis r .rightEdge).eval ((x - FiniteVolume.cellCenter dx j) / dx) • uR +
    ∑ ℓ : Fin (r - 1),
      (refShapeBasis r (.moment ℓ)).eval ((x - FiniteVolume.cellCenter dx j) / dx) • moms ℓ

theorem cellMomentReconstruct_def (dx : ℝ) (j : ℤ) (r : ℕ) (uL uR : E)
    (moms : Fin (r - 1) → E) (x : ℝ) :
    cellMomentReconstruct dx j r uL uR moms x =
      (refShapeBasis r .leftEdge).eval ((x - FiniteVolume.cellCenter dx j) / dx) • uL +
      (refShapeBasis r .rightEdge).eval ((x - FiniteVolume.cellCenter dx j) / dx) • uR +
      ∑ ℓ : Fin (r - 1),
        (refShapeBasis r (.moment ℓ)).eval ((x - FiniteVolume.cellCenter dx j) / dx) •
          moms ℓ := by
  rfl

theorem cellMomentReconstruct_add (dx : ℝ) (j : ℤ) (r : ℕ) (uL₁ uR₁ uL₂ uR₂ : E)
    (m₁ m₂ : Fin (r - 1) → E) (x : ℝ) :
    cellMomentReconstruct dx j r (uL₁ + uL₂) (uR₁ + uR₂) (fun ℓ ↦ m₁ ℓ + m₂ ℓ) x =
      cellMomentReconstruct dx j r uL₁ uR₁ m₁ x +
      cellMomentReconstruct dx j r uL₂ uR₂ m₂ x := by
  simp only [cellMomentReconstruct_def, smul_add, Finset.sum_add_distrib]; abel

theorem cellMomentReconstruct_smul (dx : ℝ) (j : ℤ) (r : ℕ) (c : ℝ) (uL uR : E)
    (moms : Fin (r - 1) → E) (x : ℝ) :
    cellMomentReconstruct dx j r (c • uL) (c • uR) (fun ℓ ↦ c • moms ℓ) x =
      c • cellMomentReconstruct dx j r uL uR moms x := by
  simp only [cellMomentReconstruct_def, smul_add, Finset.smul_sum]
  congr 1; · congr 1 <;> exact smul_comm _ _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Evaluation of the cell moment reconstruction at the physical GLL node $x_{j, k}$ simplifies
to evaluation of the reference shape basis at the symmetric GLL node $X_k$. -/
theorem cellMomentReconstruct_cellGLLNode {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (uL uR : E) (moms : Fin (r - 1) → E) (k : Fin (r + 1)) :
    cellMomentReconstruct dx j r uL uR moms (ActiveFlux.cellGLLNode dx j r k) =
      (refShapeBasis r .leftEdge).eval (ActiveFlux.symmGLLNode r k) • uL +
      (refShapeBasis r .rightEdge).eval (ActiveFlux.symmGLLNode r k) • uR +
      ∑ ℓ : Fin (r - 1),
        (refShapeBasis r (.moment ℓ)).eval (ActiveFlux.symmGLLNode r k) • moms ℓ := by
  rw [cellMomentReconstruct_def, ActiveFlux.cellGLLNode_def, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hdx]

/-- The cell moment reconstruction interpolates the left interface value $u_L$ at $x_{j-1/2}$. -/
theorem cellMomentReconstruct_leftEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} (hr : 2 ≤ r)
    (uL uR : E) (moms : Fin (r - 1) → E) :
    cellMomentReconstruct dx j r uL uR moms (FiniteVolume.cellLeftEdge dx j) = uL := by
  have hξ : (FiniteVolume.cellLeftEdge dx j - FiniteVolume.cellCenter dx j) / dx = -1 / 2 := by
    rw [FiniteVolume.cellLeftEdge_def, FiniteVolume.cellCenter_def]; field_simp [hdx]; ring
  rw [cellMomentReconstruct_def, hξ,
    show (refShapeBasis r .leftEdge).eval (-1 / 2) = 1 by
      simpa using refFeDof_refShapeBasis hr .leftEdge .leftEdge,
    show (refShapeBasis r .rightEdge).eval (-1 / 2) = 0 by
      simpa using refFeDof_refShapeBasis hr .leftEdge .rightEdge]
  simp_rw [show ∀ ℓ : Fin (r - 1), (refShapeBasis r (.moment ℓ)).eval (-1 / 2) = 0 from
    fun ℓ ↦ by simpa using refFeDof_refShapeBasis hr .leftEdge (.moment ℓ)]
  simp

/-- The cell moment reconstruction interpolates the right interface value $u_R$ at $x_{j+1/2}$. -/
theorem cellMomentReconstruct_rightEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} (hr : 2 ≤ r)
    (uL uR : E) (moms : Fin (r - 1) → E) :
    cellMomentReconstruct dx j r uL uR moms (FiniteVolume.cellRightEdge dx j) = uR := by
  have hξ : (FiniteVolume.cellRightEdge dx j - FiniteVolume.cellCenter dx j) / dx = 1 / 2 := by
    rw [FiniteVolume.cellRightEdge_def, FiniteVolume.cellCenter_def]; field_simp [hdx]; ring
  rw [cellMomentReconstruct_def, hξ,
    show (refShapeBasis r .leftEdge).eval (1 / 2) = 0 by
      simpa using refFeDof_refShapeBasis hr .rightEdge .leftEdge,
    show (refShapeBasis r .rightEdge).eval (1 / 2) = 1 by
      simpa using refFeDof_refShapeBasis hr .rightEdge .rightEdge]
  simp_rw [show ∀ ℓ : Fin (r - 1), (refShapeBasis r (.moment ℓ)).eval (1 / 2) = 0 from
    fun ℓ ↦ by simpa using refFeDof_refShapeBasis hr .rightEdge (.moment ℓ)]
  simp

/-- Constant state reproduction from constant interface values and parity-exact moments. -/
theorem cellMomentReconstruct_const (dx : ℝ) (j : ℤ) {r : ℕ} (hr : 2 ≤ r) (c : E) (x : ℝ) :
    cellMomentReconstruct dx j r c c (fun ℓ ↦ if Even ℓ.1 then c else 0) x = c := by
  classical
  set ξ : ℝ := (x - FiniteVolume.cellCenter dx j) / dx
  have href1 : ∀ ℓ : Fin (r - 1), refMomentDof ℓ.1 (1 : ℝ[X]) = if Even ℓ.1 then 1 else 0 :=
    fun ℓ ↦ by
      simp only [refMomentDof_def, Polynomial.eval_one, mul_one]
      split_ifs with he
      · simpa [momentDof_real_def, momentNormConst_def] using
          momentDof_monomial_one_of_even one_ne_zero he
      · simpa [momentDof_real_def, momentNormConst_def] using
          momentDof_monomial_one_of_odd 1 (Nat.not_even_iff_odd.mp he)
  have hsum : (refShapeBasis r .leftEdge).eval ξ + (refShapeBasis r .rightEdge).eval ξ +
      ∑ ℓ : Fin (r - 1), (if Even ℓ.1 then (refShapeBasis r (.moment ℓ)).eval ξ else 0) = 1 := by
    have hpoly := refMomentReconstruct_eval_poly hr (p := (1 : ℝ[X])) (by simp) ξ
    rw [momentReconstruct_def, sum_momentDofIndex, Polynomial.eval_one] at hpoly
    simp only [refFeDof_leftEdge, refFeDof_rightEdge, refFeDof_moment, Polynomial.eval_one,
      href1, smul_eq_mul, mul_one, mul_ite, mul_zero] at hpoly
    exact hpoly
  rw [cellMomentReconstruct_def]
  change (refShapeBasis r .leftEdge).eval ξ • c + (refShapeBasis r .rightEdge).eval ξ • c +
      ∑ ℓ : Fin (r - 1), (refShapeBasis r (.moment ℓ)).eval ξ • (if Even ℓ.1 then c else 0) = c
  have ht : ∀ ℓ : Fin (r - 1),
      (refShapeBasis r (.moment ℓ)).eval ξ • (if Even ℓ.1 then c else 0) =
        (if Even ℓ.1 then (refShapeBasis r (.moment ℓ)).eval ξ else 0) • c :=
    fun ℓ ↦ by split_ifs <;> simp
  simp_rw [ht, ← Finset.sum_smul, ← add_smul]; rw [hsum, one_smul]

end CellMomentReconstruct

/-! ### 4. GLL-Quadrature-to-Moment Exactness Bridge -/

section GLLMomentBridge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Discrete $\ell$-th cell moment computed by $(r + 1)$-point Gauss–Lobatto–Legendre quadrature
from nodal values `vals : Fin (r + 1) → E`. -/
noncomputable def gllCellMoment (dx : ℝ) (r : ℕ) (ℓ : ℕ) (vals : Fin (r + 1) → E) : E :=
  momentNormConst dx ℓ •
    ActiveFlux.cellGLLQuad dx r (fun k ↦ (dx * ActiveFlux.symmGLLNode r k) ^ ℓ • vals k)

theorem gllCellMoment_def (dx : ℝ) (r : ℕ) (ℓ : ℕ) (vals : Fin (r + 1) → E) :
    gllCellMoment dx r ℓ vals =
      momentNormConst dx ℓ •
        ActiveFlux.cellGLLQuad dx r (fun k ↦ (dx * ActiveFlux.symmGLLNode r k) ^ ℓ • vals k) := by
  rfl

/-- Physical-cell quadrature sum form of `gllCellMoment` in terms of physical GLL nodes and
weights on cell $K_j$. -/
theorem gllCellMoment_eq_sum (dx : ℝ) (j : ℤ) (r ℓ : ℕ) (vals : Fin (r + 1) → E) :
    gllCellMoment dx r ℓ vals =
      momentNormConst dx ℓ •
        ∑ k : Fin (r + 1),
          ActiveFlux.cellGLLWeight dx r k •
            (monomialBasis ℓ (ActiveFlux.cellGLLNode dx j r k - FiniteVolume.cellCenter dx j) •
              vals k) := by
  rw [gllCellMoment_def, ActiveFlux.cellGLLQuad_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ActiveFlux.cellGLLNode_def, add_sub_cancel_left, monomialBasis_apply]

/-- For $\Delta x \neq 0$, mesh-width scaling cancels out of `gllCellMoment`, reducing it to
the reference symmetric GLL quadrature moment on $[-1/2, 1/2]$. -/
theorem gllCellMoment_eq_refSum {dx : ℝ} (hdx : dx ≠ 0) (r ℓ : ℕ) (vals : Fin (r + 1) → E) :
    gllCellMoment dx r ℓ vals =
      (((ℓ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) •
        ∑ k : Fin (r + 1),
          (ActiveFlux.symmGLLWeight r k * ActiveFlux.symmGLLNode r k ^ ℓ) • vals k := by
  rw [gllCellMoment_def, momentNormConst_def, ActiveFlux.cellGLLQuad_def, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ActiveFlux.cellGLLWeight_def, smul_smul, smul_smul, smul_smul, mul_pow]
  congr 1; rw [pow_succ]; field_simp [hdx]

theorem gllCellMoment_zero (dx : ℝ) (r : ℕ) (vals : Fin (r + 1) → E) :
    gllCellMoment dx r 0 vals = dx⁻¹ • ActiveFlux.cellGLLQuad dx r vals := by
  simp [gllCellMoment_def, one_div]

theorem gllCellMoment_add (dx : ℝ) (r ℓ : ℕ) (u v : Fin (r + 1) → E) :
    gllCellMoment dx r ℓ (fun k ↦ u k + v k) =
      gllCellMoment dx r ℓ u + gllCellMoment dx r ℓ v := by
  simp only [gllCellMoment_def, smul_add, ActiveFlux.cellGLLQuad_add]

theorem gllCellMoment_smul (dx : ℝ) (r ℓ : ℕ) (c : ℝ) (vals : Fin (r + 1) → E) :
    gllCellMoment dx r ℓ (fun k ↦ c • vals k) = c • gllCellMoment dx r ℓ vals := by
  rw [gllCellMoment_def, gllCellMoment_def,
    show (fun k ↦ (dx * ActiveFlux.symmGLLNode r k) ^ ℓ • (c • vals k)) =
      fun k ↦ c • ((dx * ActiveFlux.symmGLLNode r k) ^ ℓ • vals k) from
      funext fun _ ↦ smul_comm _ _ _, ActiveFlux.cellGLLQuad_smul, smul_comm]

/-- Reference moment of the $m$-th symmetric GLL Lagrange basis polynomial equals the weighted
monomial power at the $m$-th GLL node for all $r \ge 2$ and $\ell < r - 1$. -/
theorem refMomentDof_symmGLLBasis {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (r - 1)) (m : Fin (r + 1)) :
    refMomentDof ℓ.1 (ActiveFlux.symmGLLBasis r m) =
      ((ℓ.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ.1 *
        (ActiveFlux.symmGLLWeight r m * ActiveFlux.symmGLLNode r m ^ ℓ.1) := by
  rw [refMomentDof_def]; congr 1
  let q : ℝ[X] := Polynomial.X ^ ℓ.1 * ActiveFlux.symmGLLBasis r m
  have hdeg : q.natDegree ≤ 2 * r - 1 := le_trans Polynomial.natDegree_mul_le (by
    rw [Polynomial.natDegree_X_pow, ActiveFlux.natDegree_symmGLLBasis]; omega)
  rw [show (∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ξ ^ ℓ.1 * (ActiveFlux.symmGLLBasis r m).eval ξ) =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), q.eval ξ by congr 1; ext ξ; simp [q],
    ← ActiveFlux.sum_symmGLLWeight_mul_eval_eq_integral (by omega : 1 ≤ r) hdeg,
    Finset.sum_eq_single m]
  · simp [q, ActiveFlux.eval_symmGLLBasis_self]
  · intro k _ hkm; simp [q, ActiveFlux.eval_symmGLLBasis_of_ne (Ne.symm hkm)]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- **GLL-quadrature-to-moment exactness bridge**: for every $r \ge 2$, $\Delta x \neq 0$, cell
$j$, and module-valued GLL nodal data `vals`, reconstructing from boundary values and discrete
GLL moments coincides identically with the nodal GLL Lagrange reconstruction. -/
theorem cellMomentReconstruct_gllCellMoment_eq_cellGLLReconstruct
    {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} (hr : 2 ≤ r) (vals : Fin (r + 1) → E) (x : ℝ) :
    cellMomentReconstruct dx j r (vals 0) (vals (Fin.last r))
        (fun ℓ ↦ gllCellMoment dx r ℓ.1 vals) x =
      ActiveFlux.cellGLLReconstruct dx j r vals x := by
  classical
  set ξ : ℝ := (x - FiniteVolume.cellCenter dx j) / dx
  have hbasis : ∀ m : Fin (r + 1),
      (ActiveFlux.symmGLLBasis r m).eval ξ =
        (if m = 0 then (refShapeBasis r .leftEdge).eval ξ else 0) +
        (if m = Fin.last r then (refShapeBasis r .rightEdge).eval ξ else 0) +
        ∑ ℓ : Fin (r - 1),
          ((refShapeBasis r (.moment ℓ)).eval ξ *
            (((ℓ.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ.1 *
              (ActiveFlux.symmGLLWeight r m * ActiveFlux.symmGLLNode r m ^ ℓ.1))) := fun m ↦ by
    have hpoly := refMomentReconstruct_eval_poly hr
      (p := ActiveFlux.symmGLLBasis r m) (by rw [ActiveFlux.natDegree_symmGLLBasis]) ξ
    rw [momentReconstruct_def, sum_momentDofIndex] at hpoly
    have hL : refFeDof (r := r) .leftEdge (ActiveFlux.symmGLLBasis r m) =
        if m = 0 then 1 else 0 := by
      rw [refFeDof_leftEdge, ← ActiveFlux.symmGLLNode_zero r]
      split_ifs with hm
      · subst hm; exact ActiveFlux.eval_symmGLLBasis_self r 0
      · exact ActiveFlux.eval_symmGLLBasis_of_ne hm
    have hR : refFeDof (r := r) .rightEdge (ActiveFlux.symmGLLBasis r m) =
        if m = Fin.last r then 1 else 0 := by
      rw [refFeDof_rightEdge, ← ActiveFlux.symmGLLNode_last (by omega : 1 ≤ r)]
      split_ifs with hm
      · subst hm; exact ActiveFlux.eval_symmGLLBasis_self r (Fin.last r)
      · exact ActiveFlux.eval_symmGLLBasis_of_ne hm
    rw [← hpoly, hL, hR]
    simp only [smul_eq_mul, refFeDof_moment, refMomentDof_symmGLLBasis hr, mul_ite, mul_one,
      mul_zero]
  rw [ActiveFlux.cellGLLReconstruct_def, ActiveFlux.symmGLLReconstruct_def,
    cellMomentReconstruct_def]
  change (refShapeBasis r .leftEdge).eval ξ • vals 0 +
      (refShapeBasis r .rightEdge).eval ξ • vals (Fin.last r) +
      ∑ ℓ : Fin (r - 1), (refShapeBasis r (.moment ℓ)).eval ξ • gllCellMoment dx r ℓ.1 vals =
    ∑ k : Fin (r + 1), (ActiveFlux.symmGLLBasis r k).eval ξ • vals k
  simp_rw [hbasis, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
  have hleft : ∑ m : Fin (r + 1),
      (if m = 0 then (refShapeBasis r .leftEdge).eval ξ else 0) • vals m =
      (refShapeBasis r .leftEdge).eval ξ • vals 0 := by
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp
    · intro m _ hm; simp [hm]
    · simp
  have hright : ∑ m : Fin (r + 1),
      (if m = Fin.last r then (refShapeBasis r .rightEdge).eval ξ else 0) • vals m =
      (refShapeBasis r .rightEdge).eval ξ • vals (Fin.last r) := by
    rw [Finset.sum_eq_single (Fin.last r)]
    · simp
    · intro m _ hm; simp [hm]
    · simp
  have hmoms :
      ∑ m : Fin (r + 1), ∑ ℓ : Fin (r - 1),
        ((refShapeBasis r (.moment ℓ)).eval ξ *
          (((ℓ.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ.1 *
            (ActiveFlux.symmGLLWeight r m * ActiveFlux.symmGLLNode r m ^ ℓ.1))) • vals m =
      ∑ ℓ : Fin (r - 1), (refShapeBasis r (.moment ℓ)).eval ξ • gllCellMoment dx r ℓ.1 vals := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [gllCellMoment_eq_refSum hdx, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  rw [hleft, hright, hmoms]

/-- Evaluating the moment-reconstructed polynomial from GLL-quadrature moments at any physical GLL
node $x_{j, k}$ recovers `vals k` exactly. -/
theorem cellMomentReconstruct_gllCellMoment_node
    {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} (hr : 2 ≤ r)
    (vals : Fin (r + 1) → E) (k : Fin (r + 1)) :
    cellMomentReconstruct dx j r (vals 0) (vals (Fin.last r))
        (fun ℓ ↦ gllCellMoment dx r ℓ.1 vals) (ActiveFlux.cellGLLNode dx j r k) =
      vals k := by
  rw [cellMomentReconstruct_gllCellMoment_eq_cellGLLReconstruct hdx j hr,
    ActiveFlux.cellGLLReconstruct_node hdx]

/-- Reconstructing from constant nodal values and their GLL-quadrature moments reproduces the
constant everywhere. -/
theorem cellMomentReconstruct_gllCellMoment_const
    {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ} (hr : 2 ≤ r) (c : E) (x : ℝ) :
    cellMomentReconstruct dx j r c c
        (fun ℓ ↦ gllCellMoment dx r ℓ.1 (fun _ ↦ c)) x = c := by
  rw [cellMomentReconstruct_gllCellMoment_eq_cellGLLReconstruct hdx j hr (fun _ ↦ c),
    ActiveFlux.cellGLLReconstruct_const]

end GLLMomentBridge

/-! ### 5. Explicit Shape Functions for $r = 2, 3, 4$ -/

private theorem refMomentDof_eq_of_deg4 (ℓ : ℕ) (p : ℝ[X]) (a₀ a₁ a₂ a₃ a₄ : ℝ)
    (hp : ∀ ξ : ℝ, p.eval ξ = a₀ + a₁ * ξ + a₂ * ξ ^ 2 + a₃ * ξ ^ 3 + a₄ * ξ ^ 4) :
    refMomentDof ℓ p =
      ((ℓ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ℓ *
        (a₀ * (((1 / 2 : ℝ) ^ (ℓ + 1) - (-1 / 2 : ℝ) ^ (ℓ + 1)) / ((ℓ + 1 : ℕ) : ℝ)) +
         a₁ * (((1 / 2 : ℝ) ^ (ℓ + 2) - (-1 / 2 : ℝ) ^ (ℓ + 2)) / ((ℓ + 2 : ℕ) : ℝ)) +
         a₂ * (((1 / 2 : ℝ) ^ (ℓ + 3) - (-1 / 2 : ℝ) ^ (ℓ + 3)) / ((ℓ + 3 : ℕ) : ℝ)) +
         a₃ * (((1 / 2 : ℝ) ^ (ℓ + 4) - (-1 / 2 : ℝ) ^ (ℓ + 4)) / ((ℓ + 4 : ℕ) : ℝ)) +
         a₄ * (((1 / 2 : ℝ) ^ (ℓ + 5) - (-1 / 2 : ℝ) ^ (ℓ + 5)) / ((ℓ + 5 : ℕ) : ℝ))) := by
  rw [refMomentDof_def]; congr 1
  have hfn : (fun ξ : ℝ ↦ ξ ^ ℓ * p.eval ξ) = fun ξ ↦ a₀ * ξ ^ ℓ + a₁ * ξ ^ (ℓ + 1) +
      a₂ * ξ ^ (ℓ + 2) + a₃ * ξ ^ (ℓ + 3) + a₄ * ξ ^ (ℓ + 4) := by ext ξ; rw [hp ξ]; ring
  have hint : ∀ (c : ℝ) (n : ℕ),
      IntervalIntegrable (fun ξ : ℝ ↦ c * ξ ^ n) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    fun c n ↦ (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
  have h01 := (hint a₀ ℓ).add (hint a₁ (ℓ + 1))
  have h02 := h01.add (hint a₂ (ℓ + 2))
  rw [hfn, intervalIntegral.integral_add (h02.add (hint a₃ (ℓ + 3))) (hint a₄ (ℓ + 4)),
    intervalIntegral.integral_add h02 (hint a₃ (ℓ + 3)),
    intervalIntegral.integral_add h01 (hint a₂ (ℓ + 2)),
    intervalIntegral.integral_add (hint a₀ ℓ) (hint a₁ (ℓ + 1))]
  simp only [intervalIntegral.integral_const_mul, integral_pow]; norm_cast

/-- Explicit quadratic ($r = 2$) dual shape basis polynomials on $[-1/2, 1/2]$. -/
noncomputable def explicitShapeBasis2 : MomentDofIndex 2 → ℝ[X]
  | .leftEdge => Polynomial.C (1 / 4) * (2 * Polynomial.X - 1) * (1 + 6 * Polynomial.X)
  | .rightEdge => Polynomial.C (1 / 4) * (1 + 2 * Polynomial.X) * (6 * Polynomial.X - 1)
  | .moment ⟨0, _⟩ => Polynomial.C (-3 / 2) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X)

@[simp, grind =]
theorem explicitShapeBasis2_leftEdge : explicitShapeBasis2 .leftEdge =
    Polynomial.C (1 / 4) * (2 * Polynomial.X - 1) * (1 + 6 * Polynomial.X) := by rfl

@[simp, grind =]
theorem explicitShapeBasis2_rightEdge : explicitShapeBasis2 .rightEdge =
    Polynomial.C (1 / 4) * (1 + 2 * Polynomial.X) * (6 * Polynomial.X - 1) := by rfl

@[simp, grind =]
theorem explicitShapeBasis2_moment_zero : explicitShapeBasis2 (.moment 0) =
    Polynomial.C (-3 / 2) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) := by rfl

/-- Explicit cubic ($r = 3$) dual shape basis polynomials on $[-1/2, 1/2]$. -/
noncomputable def explicitShapeBasis3 : MomentDofIndex 3 → ℝ[X]
  | .leftEdge =>
      Polynomial.C (-1 / 4) * (2 * Polynomial.X - 1) *
        (-1 + 4 * Polynomial.X + 20 * Polynomial.X ^ 2)
  | .rightEdge =>
      Polynomial.C (1 / 4) * (1 + 2 * Polynomial.X) *
        (-1 - 4 * Polynomial.X + 20 * Polynomial.X ^ 2)
  | .moment ⟨0, _⟩ => Polynomial.C (-3 / 2) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X)
  | .moment ⟨1, _⟩ =>
      Polynomial.C (-15 / 2) * Polynomial.X * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X)

@[simp, grind =]
theorem explicitShapeBasis3_leftEdge : explicitShapeBasis3 .leftEdge =
    Polynomial.C (-1 / 4) * (2 * Polynomial.X - 1) *
      (-1 + 4 * Polynomial.X + 20 * Polynomial.X ^ 2) := by rfl

@[simp, grind =]
theorem explicitShapeBasis3_rightEdge : explicitShapeBasis3 .rightEdge =
    Polynomial.C (1 / 4) * (1 + 2 * Polynomial.X) *
      (-1 - 4 * Polynomial.X + 20 * Polynomial.X ^ 2) := by rfl

@[simp, grind =]
theorem explicitShapeBasis3_moment_zero : explicitShapeBasis3 (.moment 0) =
    Polynomial.C (-3 / 2) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) := by rfl

@[simp, grind =]
theorem explicitShapeBasis3_moment_one : explicitShapeBasis3 (.moment 1) =
    Polynomial.C (-15 / 2) * Polynomial.X * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) := by
  rfl

/-- Explicit quartic ($r = 4$) dual shape basis polynomials on $[-1/2, 1/2]$. -/
noncomputable def explicitShapeBasis4 : MomentDofIndex 4 → ℝ[X]
  | .leftEdge =>
      Polynomial.C (1 / 16) * (2 * Polynomial.X - 1) *
        (-3 - 30 * Polynomial.X + 60 * Polynomial.X ^ 2 + 280 * Polynomial.X ^ 3)
  | .rightEdge =>
      Polynomial.C (1 / 16) * (1 + 2 * Polynomial.X) *
        (3 - 30 * Polynomial.X - 60 * Polynomial.X ^ 2 + 280 * Polynomial.X ^ 3)
  | .moment ⟨0, _⟩ =>
      Polynomial.C (15 / 16) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) *
        (-3 + 28 * Polynomial.X ^ 2)
  | .moment ⟨1, _⟩ =>
      Polynomial.C (-15 / 2) * Polynomial.X * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X)
  | .moment ⟨2, _⟩ =>
      Polynomial.C (-35 / 16) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) *
        (20 * Polynomial.X ^ 2 - 1)

@[simp, grind =]
theorem explicitShapeBasis4_leftEdge : explicitShapeBasis4 .leftEdge =
    Polynomial.C (1 / 16) * (2 * Polynomial.X - 1) *
      (-3 - 30 * Polynomial.X + 60 * Polynomial.X ^ 2 + 280 * Polynomial.X ^ 3) := by rfl

@[simp, grind =]
theorem explicitShapeBasis4_rightEdge : explicitShapeBasis4 .rightEdge =
    Polynomial.C (1 / 16) * (1 + 2 * Polynomial.X) *
      (3 - 30 * Polynomial.X - 60 * Polynomial.X ^ 2 + 280 * Polynomial.X ^ 3) := by rfl

@[simp, grind =]
theorem explicitShapeBasis4_moment_zero : explicitShapeBasis4 (.moment 0) =
    Polynomial.C (15 / 16) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) *
      (-3 + 28 * Polynomial.X ^ 2) := by rfl

@[simp, grind =]
theorem explicitShapeBasis4_moment_one : explicitShapeBasis4 (.moment 1) =
    Polynomial.C (-15 / 2) * Polynomial.X * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) := by
  rfl

@[simp, grind =]
theorem explicitShapeBasis4_moment_two : explicitShapeBasis4 (.moment 2) =
    Polynomial.C (-35 / 16) * (2 * Polynomial.X - 1) * (1 + 2 * Polynomial.X) *
      (20 * Polynomial.X ^ 2 - 1) := by rfl

/-- Exact identification of the quadratic ($r = 2$) reference shape basis. -/
theorem refShapeBasis_two_eq : refShapeBasis 2 = explicitShapeBasis2 := by
  symm; refine eq_refShapeBasis_of_dual (by omega) ?_ ?_
  · rintro (_ | _ | ⟨ℓ, hℓ⟩)
    · simp only [explicitShapeBasis2_leftEdge]; compute_degree!
    · simp only [explicitShapeBasis2_rightEdge]; compute_degree!
    · interval_cases ℓ
      simp only [show (⟨0, hℓ⟩ : Fin 1) = 0 from rfl, explicitShapeBasis2_moment_zero]
      compute_degree!
  · rintro (_ | _ | ⟨k, hk⟩) (_ | _ | ⟨ℓ, hℓ⟩)
    · simp; norm_num
    · simp; norm_num
    · interval_cases ℓ; simp; norm_num
    · simp
    · simp; norm_num
    · interval_cases ℓ; simp
    · interval_cases k
      rw [refFeDof_moment, explicitShapeBasis2_leftEdge,
        refMomentDof_eq_of_deg4 _ _ (-1 / 4) (-1) 3 0 0 (fun ξ ↦ by simp; ring)]; norm_num
    · interval_cases k
      rw [refFeDof_moment, explicitShapeBasis2_rightEdge,
        refMomentDof_eq_of_deg4 _ _ (-1 / 4) 1 3 0 0 (fun ξ ↦ by simp; ring)]; norm_num
    · interval_cases k; interval_cases ℓ
      rw [refFeDof_moment, show (⟨0, hℓ⟩ : Fin 1) = 0 from rfl, explicitShapeBasis2_moment_zero,
        refMomentDof_eq_of_deg4 _ _ (3 / 2) 0 (-6) 0 0 (fun ξ ↦ by simp; ring)]; norm_num

/-- Exact identification of the cubic ($r = 3$) reference shape basis. -/
theorem refShapeBasis_three_eq : refShapeBasis 3 = explicitShapeBasis3 := by
  symm; refine eq_refShapeBasis_of_dual (by omega) ?_ ?_
  · rintro (_ | _ | ⟨ℓ, hℓ⟩)
    · simp only [explicitShapeBasis3_leftEdge]; compute_degree!
    · simp only [explicitShapeBasis3_rightEdge]; compute_degree!
    · interval_cases ℓ
      · simp only [show (⟨0, hℓ⟩ : Fin 2) = 0 from rfl, explicitShapeBasis3_moment_zero]
        compute_degree!
      · simp only [show (⟨1, hℓ⟩ : Fin 2) = 1 from rfl, explicitShapeBasis3_moment_one]
        compute_degree!
  · rintro (_ | _ | ⟨k, hk⟩) (_ | _ | ⟨ℓ, hℓ⟩)
    · simp; norm_num
    · simp; norm_num
    · interval_cases ℓ <;> (simp; norm_num)
    · simp
    · simp; norm_num
    · interval_cases ℓ <;> simp
    · interval_cases k <;>
      · rw [refFeDof_moment, explicitShapeBasis3_leftEdge,
          refMomentDof_eq_of_deg4 _ _ (-1 / 4) (3 / 2) 3 (-10) 0 (fun ξ ↦ by simp; ring)]
        norm_num
    · interval_cases k <;>
      · rw [refFeDof_moment, explicitShapeBasis3_rightEdge,
          refMomentDof_eq_of_deg4 _ _ (-1 / 4) (-3 / 2) 3 10 0 (fun ξ ↦ by simp; ring)]
        norm_num
    · interval_cases ℓ
      · interval_cases k <;>
        · rw [refFeDof_moment, show (⟨0, hℓ⟩ : Fin 2) = 0 from rfl,
            explicitShapeBasis3_moment_zero,
            refMomentDof_eq_of_deg4 _ _ (3 / 2) 0 (-6) 0 0 (fun ξ ↦ by simp; ring)]; norm_num
      · interval_cases k <;>
        · rw [refFeDof_moment, show (⟨1, hℓ⟩ : Fin 2) = 1 from rfl,
            explicitShapeBasis3_moment_one,
            refMomentDof_eq_of_deg4 _ _ 0 (15 / 2) 0 (-30) 0 (fun ξ ↦ by simp; ring)]; norm_num

/-- Exact identification of the quartic ($r = 4$) reference shape basis. -/
theorem refShapeBasis_four_eq : refShapeBasis 4 = explicitShapeBasis4 := by
  symm; refine eq_refShapeBasis_of_dual (by omega) ?_ ?_
  · rintro (_ | _ | ⟨ℓ, hℓ⟩)
    · simp only [explicitShapeBasis4_leftEdge]; compute_degree!
    · simp only [explicitShapeBasis4_rightEdge]; compute_degree!
    · interval_cases ℓ
      · simp only [show (⟨0, hℓ⟩ : Fin 3) = 0 from rfl, explicitShapeBasis4_moment_zero]
        compute_degree!
      · simp only [show (⟨1, hℓ⟩ : Fin 3) = 1 from rfl, explicitShapeBasis4_moment_one]
        compute_degree!
      · simp only [show (⟨2, hℓ⟩ : Fin 3) = 2 from rfl, explicitShapeBasis4_moment_two]
        compute_degree!
  · rintro (_ | _ | ⟨k, hk⟩) (_ | _ | ⟨ℓ, hℓ⟩)
    · simp; norm_num
    · simp; norm_num
    · interval_cases ℓ <;> (simp; norm_num)
    · simp
    · simp; norm_num
    · interval_cases ℓ <;> simp
    · interval_cases k <;>
      · rw [refFeDof_moment, explicitShapeBasis4_leftEdge,
          refMomentDof_eq_of_deg4 _ _ (3 / 16) (3 / 2) (-15 / 2) (-10) 35
            (fun ξ ↦ by simp; ring)]; norm_num
    · interval_cases k <;>
      · rw [refFeDof_moment, explicitShapeBasis4_rightEdge,
          refMomentDof_eq_of_deg4 _ _ (3 / 16) (-3 / 2) (-15 / 2) 10 35
            (fun ξ ↦ by simp; ring)]; norm_num
    · interval_cases ℓ
      · interval_cases k <;>
        · rw [refFeDof_moment, show (⟨0, hℓ⟩ : Fin 3) = 0 from rfl,
            explicitShapeBasis4_moment_zero,
            refMomentDof_eq_of_deg4 _ _ (45 / 16) 0 (-75 / 2) 0 105 (fun ξ ↦ by simp; ring)]
          norm_num
      · interval_cases k <;>
        · rw [refFeDof_moment, show (⟨1, hℓ⟩ : Fin 3) = 1 from rfl,
            explicitShapeBasis4_moment_one,
            refMomentDof_eq_of_deg4 _ _ 0 (15 / 2) 0 (-30) 0 (fun ξ ↦ by simp; ring)]; norm_num
      · interval_cases k <;>
        · rw [refFeDof_moment, show (⟨2, hℓ⟩ : Fin 3) = 2 from rfl,
            explicitShapeBasis4_moment_two,
            refMomentDof_eq_of_deg4 _ _ (-35 / 16) 0 (105 / 2) 0 (-175) (fun ξ ↦ by simp; ring)]
          norm_num

end Papers.arxiv_2404_18124
