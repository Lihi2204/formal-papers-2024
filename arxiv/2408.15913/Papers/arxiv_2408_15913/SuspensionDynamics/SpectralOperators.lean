module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import Papers.arxiv_2408_15913.ContinuumKinematics
public import Papers.arxiv_2408_15913.SpectralSaddlePoint

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Spectral Integration and Differentiation Matrices

This module constructs and verifies the exact spectral collocation integration matrix
$\boldsymbol{\mathcal{X}}$ and differentiation matrix $\mathbf{D}_{N_x}$ of Section 2.2 in
Maxian and Donev (`arXiv:2408.15913v3`), proving their polynomial exactness, invertibility on
arbitrary injective (in particular Type-1 Chebyshev) grids, differentiation–integration
compatibility, nullspace characterizations, discrete bending-force translation invariance, and
exact continuum–discrete Euler–Bernoulli bending energy equivalence on polynomial centerlines.

## Main declarations

- **Spectral integration matrix $\boldsymbol{\mathcal{X}}$** (Section 2.2, Eq. `\eqref{eq:Xmap}`):
  `spectralIntegrationMatrix1D`, `spectralIntegrationMatrix1D_mulVec_sumElim`,
  `spectralIntegrationMatrix1D_mulVec_eval_of_degree_le`,
  `spectralIntegrationMatrix1D_mulVec_injective`, `spectralIntegrationMatrix`,
  `spectralIntegrationMatrix_mulVec_sumElim`, `spectralIntegrationMatrix_mulVec_eval`,
  `exists_poly_of_spectralIntegrationMatrix`, `spectralIntegrationMatrix_mulVec_injective`,
  `isUnit_det_spectralIntegrationMatrix`, `isUnit_det_spectralIntegrationMatrix_chebyshev`,
  `finrank_ker_kinematicMatrix_spectral`, `chebyshevType2Node`, `chebyshevType2Node_zero`,
  `chebyshevType2Node_last`, `chebyshevType2Node_mem_Icc`, `strictMono_chebyshevType2Node`,
  `injective_chebyshevType2Node`, `chebyshevType2Node_eq_cglNode`,
  `isUnit_det_spectralIntegrationMatrix_chebyshevType12`,
  `finrank_ker_kinematicMatrix_spectralType12`.
- **Spectral differentiation matrix $\mathbf{D}_{N_x}$ and bending equivalence** (Section 2.2.2,
  Eq. `\eqref{eq:Edisc}`): `spectralDiffMatrix1D`,
  `spectralDiffMatrix1D_eq_collocationDiffMatrix`,
  `spectralDiffMatrix1D_mulVec_eq_eval_deriv_interpolate`,
  `spectralDiffMatrix1D_mulVec_eval_of_degree_lt`, `spectralDiffMatrix1D_mulVec_eval`,
  `spectralDiffMatrix1D_sq_mulVec_eval`, `spectralDiffMatrix1D_mulVec_const`,
  `spectralDiffMatrix1D_mulVec_spectralIntegrationMatrix1D`,
  `spectralDiffMatrix1D_sq_mulVec_eq_zero_iff`, `spectralDiffMatrix3D`,
  `spectralDiffMatrix3D_mulVec`, `spectralDiffMatrix3D_sq_mulVec`,
  `spectralDiffMatrix3D_mulVec_spectralIntegrationMatrix`, `sum_discreteBendingForce_eq_zero`,
  `discreteBendingEnergy_eq_continuum_bendingEnergy`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v3`),
Section 2.2 (`\label{sec:SpatDisc}`, Eq. `\eqref{eq:Xmap}`, lines 297--302; Eq. `\eqref{eq:Edisc}`,
lines 318--338).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Polynomial MeasureTheory
open scoped Kronecker MatrixOrder InnerProductSpace RealInnerProductSpace Finset

namespace Papers.arxiv_2408_15913

/-! ### 1. Exact Spectral Integration Matrix ($\boldsymbol{\mathcal{X}}$) -/

section SpectralIntegration

/-- One-dimensional exact spectral integration matrix mapping $N$ tangent nodal values and a
midpoint value at $s = L / 2$ to $N + 1$ position nodal values via exact integration of the
degree-$< N$ Lagrange interpolant (Eq. `\eqref{eq:Xmap}`, lines 297--302). -/
def spectralIntegrationMatrix1D {N : ℕ} (L : ℝ) (nodesτ : Fin N → ℝ)
    (nodesX : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin N ⊕ Unit) ℝ :=
  Matrix.of fun j col ↦ match col with
    | Sum.inl p => ∫ s' in (L / 2)..(nodesX j), (Lagrange.basis Finset.univ nodesτ p).eval s'
    | Sum.inr _ => 1

/-- Definitional unfolding of `spectralIntegrationMatrix1D`. -/
theorem spectralIntegrationMatrix1D_def {N : ℕ} (L : ℝ) (nodesτ : Fin N → ℝ)
    (nodesX : Fin (N + 1) → ℝ) :
    spectralIntegrationMatrix1D L nodesτ nodesX =
      Matrix.of fun j col ↦ match col with
        | Sum.inl p => ∫ s' in (L / 2)..(nodesX j), (Lagrange.basis Finset.univ nodesτ p).eval s'
        | Sum.inr _ => 1 := by rfl

/-- Left-block entry `(j, Sum.inl p)` of `spectralIntegrationMatrix1D`. -/
@[simp, grind =] theorem spectralIntegrationMatrix1D_apply_inl {N : ℕ} (L : ℝ)
    (nodesτ : Fin N → ℝ) (nodesX : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (p : Fin N) :
    spectralIntegrationMatrix1D L nodesτ nodesX j (Sum.inl p) =
      ∫ s' in (L / 2)..(nodesX j), (Lagrange.basis Finset.univ nodesτ p).eval s' := by rfl

/-- Right-block entry `(j, Sum.inr u)` of `spectralIntegrationMatrix1D`. -/
@[simp, grind =] theorem spectralIntegrationMatrix1D_apply_inr {N : ℕ} (L : ℝ)
    (nodesτ : Fin N → ℝ) (nodesX : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (u : Unit) :
    spectralIntegrationMatrix1D L nodesτ nodesX j (Sum.inr u) = 1 := by rfl

/-- Action of `spectralIntegrationMatrix1D` on `Sum.elim τ (fun _ ↦ xmp)` integrates the
Lagrange interpolant of `τ` from `L / 2` to each node `nodesX j`. -/
theorem spectralIntegrationMatrix1D_mulVec_sumElim {N : ℕ} (L : ℝ) (nodesτ : Fin N → ℝ)
    (nodesX : Fin (N + 1) → ℝ) (τ : Fin N → ℝ) (xmp : ℝ) (j : Fin (N + 1)) :
    (spectralIntegrationMatrix1D L nodesτ nodesX *ᵥ Sum.elim τ (fun _ ↦ xmp)) j =
      xmp + ∫ s' in (L / 2)..(nodesX j), (Lagrange.interpolate Finset.univ nodesτ τ).eval s' := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
    Sum.elim_inr, spectralIntegrationMatrix1D_apply_inl, spectralIntegrationMatrix1D_apply_inr,
    one_mul]
  rw [add_comm]
  congr 1
  have hfun : (fun s' : ℝ ↦ (Lagrange.interpolate Finset.univ nodesτ τ).eval s') =
      fun s' ↦ ∑ p : Fin N, τ p * (Lagrange.basis Finset.univ nodesτ p).eval s' := by
    ext s'
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, mul_comm]
  · intro p _
    exact (continuous_const.mul (Lagrange.basis Finset.univ nodesτ p).continuous).intervalIntegrable
      _ _

private def polyAntideriv (N : ℕ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range N, Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

private lemma degree_polyAntideriv_lt (N : ℕ) (Q : Polynomial ℝ) :
    (polyAntideriv N Q).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
  unfold polyAntideriv
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))]
  intro k hk
  have hklt : k < N := Finset.mem_range.mp hk
  calc (Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).degree
      ≤ (Polynomial.C (Q.coeff k / ((k : ℝ) + 1))).degree + (Polynomial.X ^ (k + 1)).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ (0 : WithBot ℕ) + ((k + 1 : ℕ) : WithBot ℕ) := by
        gcongr
        · exact Polynomial.degree_C_le
        · rw [Polynomial.degree_X_pow]
    _ = ((k + 1 : ℕ) : WithBot ℕ) := by rw [zero_add]
    _ < WithBot.some (N + 1) := by
        rw [Nat.cast_withBot]; exact WithBot.coe_lt_coe.mpr (by omega)

private lemma derivative_polyAntideriv {N : ℕ} {Q : Polynomial ℝ}
    (hQ : Q.degree < (N : WithBot ℕ)) :
    (polyAntideriv N Q).derivative = Q := by
  unfold polyAntideriv
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range N,
      (Polynomial.C (Q.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).derivative =
        Polynomial.C (Q.coeff k) * Polynomial.X ^ k := fun k _ ↦ by
    rw [Polynomial.derivative_C_mul_X_pow]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    congr 1
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    field_simp [hne]
  rw [Finset.sum_congr rfl hterm]
  have hlt : Q.natDegree < N ∨ Q = 0 := by
    by_cases h0 : Q = 0
    · exact Or.inr h0
    · left
      rw [Polynomial.degree_eq_natDegree h0, Nat.cast_withBot] at hQ
      exact WithBot.coe_lt_coe.mp hQ
  rcases hlt with hdeg | rfl
  · exact (Polynomial.as_sum_range_C_mul_X_pow' Q hdeg).symm
  · simp

private lemma integral_eval_eq_polyAntideriv {N : ℕ} {Q : Polynomial ℝ}
    (hQ : Q.degree < (N : WithBot ℕ)) (a b : ℝ) :
    (∫ s' in a..b, Q.eval s') = (polyAntideriv N Q).eval b - (polyAntideriv N Q).eval a := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ (polyAntideriv N Q).eval t) (Q.eval x) x := fun x _ ↦ by
    simpa [derivative_polyAntideriv hQ] using (polyAntideriv N Q).hasDerivAt x
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Q.continuous.intervalIntegrable a b)

/-- **Exact polynomial integration of `spectralIntegrationMatrix1D`.**
For injective `nodesτ : Fin N → ℝ` and any polynomial `P` with `P.natDegree ≤ N`, applying
`spectralIntegrationMatrix1D L nodesτ nodesX` to `(P'(nodesτ), P(L / 2))` reproduces `P(nodesX)`
with zero integration error (Section 2.2, Eq. `\eqref{eq:Xmap}`). -/
theorem spectralIntegrationMatrix1D_mulVec_eval_of_degree_le {N : ℕ} (L : ℝ)
    {nodesτ : Fin N → ℝ} (hinjτ : Function.Injective nodesτ) (nodesX : Fin (N + 1) → ℝ)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ N) :
    spectralIntegrationMatrix1D L nodesτ nodesX *ᵥ
        Sum.elim (fun p ↦ P.derivative.eval (nodesτ p)) (fun _ ↦ P.eval (L / 2)) =
      fun j ↦ P.eval (nodesX j) := by
  have hdeg' : P.derivative.degree < #(Finset.univ : Finset (Fin N)) := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    by_cases h0 : P.derivative = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
    · have hpos : 0 < P.natDegree := by
        by_contra hle
        have h0' : P.natDegree = 0 := by omega
        exact h0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0', Polynomial.derivative_C])
      rw [Polynomial.degree_eq_natDegree h0]
      have hle := Polynomial.natDegree_derivative_le P
      exact WithBot.coe_lt_coe.mpr (show P.derivative.natDegree < N by omega)
  have hinterp : Lagrange.interpolate Finset.univ nodesτ (fun p ↦ P.derivative.eval (nodesτ p)) =
      P.derivative := (Lagrange.eq_interpolate hinjτ.injOn hdeg').symm
  ext j
  rw [spectralIntegrationMatrix1D_mulVec_sumElim, hinterp]
  have hint : (∫ s' in (L / 2)..(nodesX j), P.derivative.eval s') =
      P.eval (nodesX j) - P.eval (L / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
      (P.derivative.continuous.intervalIntegrable _ _)
  rw [hint]; ring

/-- **Invertibility of `spectralIntegrationMatrix1D`.**
Whenever `nodesτ : Fin N → ℝ` and `nodesX : Fin (N + 1) → ℝ` are injective, multiplication by
`spectralIntegrationMatrix1D L nodesτ nodesX` is injective (Eq. `\eqref{eq:Xmap}`, line 302). -/
theorem spectralIntegrationMatrix1D_mulVec_injective {N : ℕ} (L : ℝ)
    {nodesτ : Fin N → ℝ} {nodesX : Fin (N + 1) → ℝ}
    (hinjτ : Function.Injective nodesτ) (hinjX : Function.Injective nodesX) :
    Function.Injective (spectralIntegrationMatrix1D L nodesτ nodesX).mulVec := by
  intro v₁ v₂ hv
  have hsub : spectralIntegrationMatrix1D L nodesτ nodesX *ᵥ (v₁ - v₂) = 0 := by
    rw [mulVec_sub, hv, sub_self]
  let τ : Fin N → ℝ := fun p ↦ (v₁ - v₂) (Sum.inl p)
  let xmp : ℝ := (v₁ - v₂) (Sum.inr ())
  have hv_eq : v₁ - v₂ = Sum.elim τ (fun _ ↦ xmp) := by
    ext col; cases col with
    | inl p => rfl
    | inr u => cases u; rfl
  let Q : Polynomial ℝ := Lagrange.interpolate Finset.univ nodesτ τ
  have hQdeg : Q.degree < (N : WithBot ℕ) := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) τ hinjτ.injOn
  let P : Polynomial ℝ :=
    Polynomial.C (xmp - (polyAntideriv N Q).eval (L / 2)) + polyAntideriv N Q
  have hPdeg : P.degree < #(Finset.univ : Finset (Fin (N + 1))) := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos N)))
        (degree_polyAntideriv_lt N Q))
  have hPeval : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), P.eval (nodesX j) = 0 := fun j _ ↦ by
    have hj := congrFun hsub j
    rw [hv_eq, spectralIntegrationMatrix1D_mulVec_sumElim, Pi.zero_apply] at hj
    have hint := integral_eval_eq_polyAntideriv hQdeg (L / 2) (nodesX j)
    dsimp only [P]
    simp only [eval_add, eval_C]
    change xmp - (polyAntideriv N Q).eval (L / 2) + (polyAntideriv N Q).eval (nodesX j) = 0
    have hq : xmp + ∫ s' in (L / 2)..(nodesX j), Q.eval s' = 0 := hj
    linarith
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hinjX.injOn hPdeg hPeval
  have hQ0 : Q = 0 := by
    have hd : P.derivative = Q := by
      dsimp only [P]
      rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        derivative_polyAntideriv hQdeg]
    rw [← hd, hP0, Polynomial.derivative_zero]
  have hxmp0 : xmp = 0 := by
    have h0 := congrArg (fun R : Polynomial ℝ ↦ R.eval (L / 2)) hP0
    dsimp only [P] at h0
    simp only [eval_add, eval_C, eval_zero] at h0
    linarith
  have hτ0 : ∀ p : Fin N, τ p = 0 := fun p ↦ by
    have hp := Lagrange.eval_interpolate_at_node τ hinjτ.injOn (Finset.mem_univ p)
    change Q.eval (nodesτ p) = τ p at hp
    rw [hQ0, eval_zero] at hp
    exact hp.symm
  ext col
  have hcol0 : (v₁ - v₂) col = 0 := by
    rw [hv_eq]
    cases col with
    | inl p => exact hτ0 p
    | inr u => cases u; exact hxmp0
  exact sub_eq_zero.mp hcol0

/-- Three-dimensional exact spectral integration matrix
$\boldsymbol{\mathcal{X}} : \mathbb{R}^{3N + 3} \to \mathbb{R}^{3(N + 1)}$ mapping
$(\boldsymbol{\tau}, \mathbf{X}_{\mathrm{MP}})$ to collocation positions $\mathbf{X}$
(Section 2.2, Eq. `\eqref{eq:Xmap}`). -/
def spectralIntegrationMatrix {N : ℕ} (L : ℝ) (nodesτ : Fin N → ℝ)
    (nodesX : Fin (N + 1) → ℝ) : Matrix (NodeIdx (N + 1)) (KinematicIdx N) ℝ :=
  Matrix.of fun (j, a) col ↦ match col with
    | Sum.inl (p, b) => if a = b then spectralIntegrationMatrix1D L nodesτ nodesX j (Sum.inl p)
        else 0
    | Sum.inr b => if a = b then 1 else 0

/-- Definitional unfolding of `spectralIntegrationMatrix`. -/
theorem spectralIntegrationMatrix_def {N : ℕ} (L : ℝ) (nodesτ : Fin N → ℝ)
    (nodesX : Fin (N + 1) → ℝ) :
    spectralIntegrationMatrix L nodesτ nodesX =
      Matrix.of fun (j, a) col ↦ match col with
        | Sum.inl (p, b) =>
            if a = b then spectralIntegrationMatrix1D L nodesτ nodesX j (Sum.inl p) else 0
        | Sum.inr b => if a = b then 1 else 0 := by rfl

/-- Left-block entry `((j, a), Sum.inl (p, b))` of `spectralIntegrationMatrix`. -/
@[simp, grind =] theorem spectralIntegrationMatrix_apply_inl {N : ℕ} (L : ℝ)
    (nodesτ : Fin N → ℝ) (nodesX : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (a : Fin 3) (p : Fin N)
    (b : Fin 3) :
    spectralIntegrationMatrix L nodesτ nodesX (j, a) (Sum.inl (p, b)) =
      if a = b then spectralIntegrationMatrix1D L nodesτ nodesX j (Sum.inl p) else 0 := by rfl

/-- Right-block entry `((j, a), Sum.inr b)` of `spectralIntegrationMatrix`. -/
@[simp, grind =] theorem spectralIntegrationMatrix_apply_inr {N : ℕ} (L : ℝ)
    (nodesτ : Fin N → ℝ) (nodesX : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (a b : Fin 3) :
    spectralIntegrationMatrix L nodesτ nodesX (j, a) (Sum.inr b) =
      if a = b then 1 else 0 := by rfl

/-- Componentwise action of `spectralIntegrationMatrix` reduces to `spectralIntegrationMatrix1D`
in each spatial coordinate `a : Fin 3`. -/
@[simp, grind =] theorem spectralIntegrationMatrix_mulVec_sumElim {N : ℕ} (L : ℝ)
    (nodesτ : Fin N → ℝ) (nodesX : Fin (N + 1) → ℝ) (τ : Fin N × Fin 3 → ℝ) (xmp : Fin 3 → ℝ)
    (j : Fin (N + 1)) (a : Fin 3) :
    (spectralIntegrationMatrix L nodesτ nodesX *ᵥ Sum.elim τ xmp) (j, a) =
      (spectralIntegrationMatrix1D L nodesτ nodesX *ᵥ
        Sum.elim (fun p ↦ τ (p, a)) (fun _ ↦ xmp a)) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, spectralIntegrationMatrix_apply_inl,
    spectralIntegrationMatrix_apply_inr, spectralIntegrationMatrix1D_apply_inl,
    spectralIntegrationMatrix1D_apply_inr, ite_mul, zero_mul, one_mul]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Exact integration of any 3D polynomial curve of componentwise degree `≤ N` by
`spectralIntegrationMatrix`. -/
theorem spectralIntegrationMatrix_mulVec_eval {N : ℕ} (L : ℝ) {nodesτ : Fin N → ℝ}
    (hinjτ : Function.Injective nodesτ) (nodesX : Fin (N + 1) → ℝ) (P : Fin 3 → Polynomial ℝ)
    (hP : ∀ a : Fin 3, (P a).natDegree ≤ N) :
    spectralIntegrationMatrix L nodesτ nodesX *ᵥ
        Sum.elim (fun p : Fin N × Fin 3 ↦ (P p.2).derivative.eval (nodesτ p.1))
          (fun a : Fin 3 ↦ (P a).eval (L / 2)) =
      fun q : NodeIdx (N + 1) ↦ (P q.2).eval (nodesX q.1) := by
  ext ⟨j, a⟩
  rw [spectralIntegrationMatrix_mulVec_sumElim]
  exact congrFun (spectralIntegrationMatrix1D_mulVec_eval_of_degree_le L hinjτ nodesX (hP a)) j

/-- **Polynomial antiderivative representation of `spectralIntegrationMatrix`**: for any injective
tangent grid `nodesτ : Fin N → ℝ`, nodal tangent data `τ : Fin N → Fin 3 → ℝ`, and midpoint
position `xmp : Fin 3 → ℝ`, there exists a componentwise degree-`≤ N` polynomial centerline
`P : Fin 3 → Polynomial ℝ` whose derivative is the Lagrange interpolant of `τ`, whose midpoint
value is `xmp`, and whose evaluations at `nodesX` equal
`spectralIntegrationMatrix L nodesτ nodesX *ᵥ Sum.elim (fun p ↦ τ p.1 p.2) xmp`. -/
theorem exists_poly_of_spectralIntegrationMatrix {N : ℕ} (L : ℝ) {nodesτ : Fin N → ℝ}
    (hinjτ : Function.Injective nodesτ) (nodesX : Fin (N + 1) → ℝ) (τ : Fin N → Fin 3 → ℝ)
    (xmp : Fin 3 → ℝ) :
    ∃ P : Fin 3 → Polynomial ℝ,
      (∀ a, (P a).natDegree ≤ N) ∧
      (∀ a, (P a).derivative = Lagrange.interpolate Finset.univ nodesτ (fun p ↦ τ p a)) ∧
      (∀ a, (P a).eval (L / 2) = xmp a) ∧
      (∀ j a,
        (spectralIntegrationMatrix L nodesτ nodesX *ᵥ
          Sum.elim (fun p : Fin N × Fin 3 ↦ τ p.1 p.2) xmp) (j, a) =
        (P a).eval (nodesX j)) := by
  let Q : Fin 3 → Polynomial ℝ := fun a ↦
    Lagrange.interpolate Finset.univ nodesτ (fun p ↦ τ p a)
  have hQdeg : ∀ a, (Q a).degree < (N : WithBot ℕ) := fun a ↦ by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (fun p ↦ τ p a) hinjτ.injOn
  let P : Fin 3 → Polynomial ℝ := fun a ↦
    Polynomial.C (xmp a - (polyAntideriv N (Q a)).eval (L / 2)) + polyAntideriv N (Q a)
  have hPdeg : ∀ a, (P a).natDegree ≤ N := fun a ↦ by
    have hd : (P a).degree < ((N + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (lt_of_le_of_lt Polynomial.degree_C_le
            (by rw [Nat.cast_withBot]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos N)))
          (degree_polyAntideriv_lt N (Q a)))
    by_cases h0 : P a = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_withBot] at hd
      have hlt : (P a).natDegree < N + 1 := WithBot.coe_lt_coe.mp hd
      omega
  have hPderiv : ∀ a, (P a).derivative = Q a := fun a ↦ by
    dsimp only [P]
    rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      derivative_polyAntideriv (hQdeg a)]
  have hPmp : ∀ a, (P a).eval (L / 2) = xmp a := fun a ↦ by
    dsimp only [P]; simp only [eval_add, eval_C]; ring
  refine ⟨P, hPdeg, hPderiv, hPmp, fun j a ↦ ?_⟩
  have hev := spectralIntegrationMatrix_mulVec_eval L hinjτ nodesX P hPdeg
  have harg : Sum.elim (fun p : Fin N × Fin 3 ↦ (P p.2).derivative.eval (nodesτ p.1))
      (fun b : Fin 3 ↦ (P b).eval (L / 2)) =
      Sum.elim (fun p : Fin N × Fin 3 ↦ τ p.1 p.2) xmp := by
    ext col
    cases col with
    | inl pb =>
      rw [Sum.elim_inl, Sum.elim_inl, hPderiv pb.2]
      exact Lagrange.eval_interpolate_at_node (fun q ↦ τ q pb.2) hinjτ.injOn (Finset.mem_univ pb.1)
    | inr b => exact hPmp b
  rw [harg] at hev
  exact congrFun hev (j, a)

/-- Injectivity of `(spectralIntegrationMatrix L nodesτ nodesX).mulVec` on injective grids. -/
theorem spectralIntegrationMatrix_mulVec_injective {N : ℕ} (L : ℝ)
    {nodesτ : Fin N → ℝ} {nodesX : Fin (N + 1) → ℝ}
    (hinjτ : Function.Injective nodesτ) (hinjX : Function.Injective nodesX) :
    Function.Injective (spectralIntegrationMatrix L nodesτ nodesX).mulVec := by
  intro v₁ v₂ hv
  have h1 := spectralIntegrationMatrix1D_mulVec_injective L hinjτ hinjX
  have hcoord : ∀ a : Fin 3,
      Sum.elim (fun p : Fin N ↦ v₁ (Sum.inl (p, a))) (fun _ : Unit ↦ v₁ (Sum.inr a)) =
        Sum.elim (fun p : Fin N ↦ v₂ (Sum.inl (p, a))) (fun _ : Unit ↦ v₂ (Sum.inr a)) := fun a ↦ by
    apply h1
    ext j
    have hv1 : v₁ = Sum.elim (fun p ↦ v₁ (Sum.inl p)) (fun b ↦ v₁ (Sum.inr b)) := by
      ext x; cases x <;> rfl
    have hv2 : v₂ = Sum.elim (fun p ↦ v₂ (Sum.inl p)) (fun b ↦ v₂ (Sum.inr b)) := by
      ext x; cases x <;> rfl
    have hj := congrFun hv (j, a)
    rw [hv1, hv2, spectralIntegrationMatrix_mulVec_sumElim,
      spectralIntegrationMatrix_mulVec_sumElim] at hj
    exact hj
  ext col
  cases col with
  | inl pa => exact congrFun (hcoord pa.2) (Sum.inl pa.1)
  | inr a => exact congrFun (hcoord a) (Sum.inr ())

/-- Invertibility (unit determinant after reindexing via `nodeKinematicEquiv N`) of
`spectralIntegrationMatrix` on any pair of injective grids (Section 2.2, line 302). -/
theorem isUnit_det_spectralIntegrationMatrix {N : ℕ} (L : ℝ)
    {nodesτ : Fin N → ℝ} {nodesX : Fin (N + 1) → ℝ}
    (hinjτ : Function.Injective nodesτ) (hinjX : Function.Injective nodesX) :
    IsUnit ((spectralIntegrationMatrix L nodesτ nodesX).reindex
      (nodeKinematicEquiv N) (Equiv.refl _)).det :=
  (mulVec_injective_iff_isUnit_det_reindex _).mp
    (spectralIntegrationMatrix_mulVec_injective L hinjτ hinjX)

/-- Type-2 Chebyshev-Gauss-Lobatto collocation node on $[0, L]$ of grid size $N_x$:
$s_j = \frac{L}{2}\bigl(1 - \cos\frac{j\pi}{N_x - 1}\bigr)$, which includes endpoints $0$ and $L$
for $N_x \ge 2$ (Section 2.2, line 297 and Fig. 1). -/
def chebyshevType2Node (L : ℝ) (Nx : ℕ) (j : Fin Nx) : ℝ :=
  (L / 2) * (1 - Real.cos (((j : ℝ) * Real.pi) / ((Nx : ℝ) - 1)))

/-- Definitional unfolding of `chebyshevType2Node`. -/
theorem chebyshevType2Node_def (L : ℝ) (Nx : ℕ) (j : Fin Nx) :
    chebyshevType2Node L Nx j =
      (L / 2) * (1 - Real.cos (((j : ℝ) * Real.pi) / ((Nx : ℝ) - 1))) := by rfl

private lemma chebyshevType2Angle_mem_Icc {Nx : ℕ} (hNx : 2 ≤ Nx) (j : Fin Nx) :
    (((j : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) ∈ Set.Icc 0 Real.pi := by
  have hden : (0 : ℝ) < (Nx : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Nx := Nat.cast_le.mpr hNx
    linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjle : (j : ℝ) ≤ (Nx : ℝ) - 1 := by
    have : (j : ℕ) + 1 ≤ Nx := j.isLt
    have : (j : ℝ) + 1 ≤ Nx := by exact_mod_cast this
    linarith
  exact ⟨div_nonneg (mul_nonneg hj0 Real.pi_pos.le) hden.le,
    (div_le_iff₀ hden).mpr (by nlinarith [Real.pi_pos])⟩

/-- For $2 \le N_x$, the initial Type-2 Chebyshev-Gauss-Lobatto node equals $0$. -/
theorem chebyshevType2Node_zero (L : ℝ) {Nx : ℕ} (hNx : 2 ≤ Nx) :
    chebyshevType2Node L Nx ⟨0, by omega⟩ = 0 := by
  rw [chebyshevType2Node_def]
  simp

/-- For $2 \le N_x$, the final Type-2 Chebyshev-Gauss-Lobatto node equals $L$. -/
theorem chebyshevType2Node_last (L : ℝ) {Nx : ℕ} (hNx : 2 ≤ Nx) :
    chebyshevType2Node L Nx ⟨Nx - 1, by omega⟩ = L := by
  have hden : (Nx : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Nx := Nat.cast_le.mpr hNx
    linarith
  have hcast : ((Nx - 1 : ℕ) : ℝ) = (Nx : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Nx), Nat.cast_one]
  rw [chebyshevType2Node_def]
  dsimp only
  rw [hcast, mul_div_cancel_left₀ Real.pi hden, Real.cos_pi]
  ring

/-- Every Type-2 Chebyshev-Gauss-Lobatto node on $[0, L]$ lies in $[0, L]$ for $0 \le L$ and
$2 \le N_x$. -/
theorem chebyshevType2Node_mem_Icc {L : ℝ} {Nx : ℕ} (hL : 0 ≤ L) (hNx : 2 ≤ Nx)
    (j : Fin Nx) : chebyshevType2Node L Nx j ∈ Set.Icc 0 L := by
  have _ := hNx
  have hcos_le : Real.cos (((j : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) ≤ 1 := Real.cos_le_one _
  have hcos_ge : -1 ≤ Real.cos (((j : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) := Real.neg_one_le_cos _
  rw [chebyshevType2Node_def, Set.mem_Icc]
  constructor <;> nlinarith

/-- The Type-2 Chebyshev-Gauss-Lobatto nodes on $[0, L]$ are strictly increasing for $0 < L$ and
$2 \le N_x$. -/
theorem strictMono_chebyshevType2Node {L : ℝ} {Nx : ℕ} (hL : 0 < L) (hNx : 2 ≤ Nx) :
    StrictMono (chebyshevType2Node L Nx) := by
  intro j₁ j₂ hj
  have h1 := chebyshevType2Angle_mem_Icc hNx j₁
  have h2 := chebyshevType2Angle_mem_Icc hNx j₂
  have hden : (0 : ℝ) < (Nx : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Nx := Nat.cast_le.mpr hNx
    linarith
  have hj_real : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hj
  have hang : (((j₁ : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) <
      (((j₂ : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hj_real Real.pi_pos) hden
  have hcos := Real.strictAntiOn_cos h1 h2 hang
  rw [chebyshevType2Node_def, chebyshevType2Node_def]
  nlinarith

/-- The Type-2 Chebyshev-Gauss-Lobatto nodes on $[0, L]$ are pairwise distinct
(`Function.Injective`) for $0 < L$ and $2 \le N_x$. -/
theorem injective_chebyshevType2Node {L : ℝ} {Nx : ℕ} (hL : 0 < L) (hNx : 2 ≤ Nx) :
    Function.Injective (chebyshevType2Node L Nx) :=
  (strictMono_chebyshevType2Node hL hNx).injective

/-- Relation between `chebyshevType2Node` on $[0, L]$ and the canonical Chebyshev--Gauss--Lobatto
node `Polynomial.Chebyshev.cglNode` on $[-1, 1]$ for $2 \le N_x$. -/
theorem chebyshevType2Node_eq_cglNode (L : ℝ) {Nx : ℕ} (hNx : 2 ≤ Nx) (j : Fin Nx) :
    chebyshevType2Node L Nx j = (L / 2) * (1 + Polynomial.Chebyshev.cglNode Nx j) := by
  rw [chebyshevType2Node_def, Polynomial.Chebyshev.cglNode_of_two_le hNx,
    show ((j : ℝ) * Real.pi) / ((Nx : ℝ) - 1) = (j : ℝ) / ((Nx : ℝ) - 1) * Real.pi by ring]
  ring

/-- Invertibility of `spectralIntegrationMatrix` on the canonical Type-1 Chebyshev grids of sizes
$N$ and $N + 1$ on $[0, L]$ for `0 < L`. -/
theorem isUnit_det_spectralIntegrationMatrix_chebyshev {N : ℕ} {L : ℝ} (hL : 0 < L) :
    IsUnit ((spectralIntegrationMatrix L (chebyshevType1Node L N)
      (chebyshevType1Node L (N + 1))).reindex (nodeKinematicEquiv N) (Equiv.refl _)).det :=
  isUnit_det_spectralIntegrationMatrix L (injective_chebyshevType1Node hL)
    (injective_chebyshevType1Node hL)

/-- Exact nullspace dimension $N$ of the discrete kinematic matrix $\mathbf{K}$ built from the
exact Chebyshev spectral integration matrix $\boldsymbol{\mathcal{X}}$ for any family of nonzero
(e.g., unit-norm) tangent vectors (Section 2.2.3, line 337). -/
theorem finrank_ker_kinematicMatrix_spectral {N : ℕ} {L : ℝ} (hL : 0 < L)
    {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (kinematicMatrix
      (spectralIntegrationMatrix L (chebyshevType1Node L N) (chebyshevType1Node L (N + 1)))
      τ).mulVecLin) = N :=
  finrank_ker_kinematicMatrix
    (spectralIntegrationMatrix_mulVec_injective L (injective_chebyshevType1Node hL)
      (injective_chebyshevType1Node hL)) hτ

/-- Invertibility of `spectralIntegrationMatrix` on the Type-1 Chebyshev tangent grid
`chebyshevType1Node L N` and Type-2 Chebyshev-Gauss-Lobatto position grid
`chebyshevType2Node L (N + 1)` on $[0, L]$ for `0 < L` and `1 ≤ N`
(Section 2.2, line 297 and Fig. 1). -/
theorem isUnit_det_spectralIntegrationMatrix_chebyshevType12 {N : ℕ} {L : ℝ}
    (hL : 0 < L) (hN : 1 ≤ N) :
    IsUnit ((spectralIntegrationMatrix L (chebyshevType1Node L N)
      (chebyshevType2Node L (N + 1))).reindex (nodeKinematicEquiv N) (Equiv.refl _)).det :=
  isUnit_det_spectralIntegrationMatrix L (injective_chebyshevType1Node hL)
    (injective_chebyshevType2Node hL (by omega))

/-- Exact nullspace dimension $N$ of the discrete kinematic matrix $\mathbf{K}$ built from the
Type-1/Type-2 Chebyshev spectral integration matrix $\boldsymbol{\mathcal{X}}$ for any family of
nonzero tangent vectors (Section 2.2.3, line 337). -/
theorem finrank_ker_kinematicMatrix_spectralType12 {N : ℕ} {L : ℝ} (hL : 0 < L) (hN : 1 ≤ N)
    {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (kinematicMatrix
      (spectralIntegrationMatrix L (chebyshevType1Node L N) (chebyshevType2Node L (N + 1)))
      τ).mulVecLin) = N :=
  finrank_ker_kinematicMatrix
    (spectralIntegrationMatrix_mulVec_injective L (injective_chebyshevType1Node hL)
      (injective_chebyshevType2Node hL (by omega))) hτ

end SpectralIntegration

/-! ### 2. Exact Spectral Differentiation Matrix ($\mathbf{D}_{N_x}$) and Bending Energy -/

section SpectralDifferentiation

/-- One-dimensional spectral collocation differentiation matrix $\mathbf{D}_{N_x}$ evaluating
derivatives of the Lagrange basis on `nodesX` (Section 2.2.2, Eq. `\eqref{eq:Edisc}`). -/
def spectralDiffMatrix1D {Nx : ℕ} (nodesX : Fin Nx → ℝ) : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun j i ↦ (Lagrange.basis Finset.univ nodesX i).derivative.eval (nodesX j)

/-- Definitional unfolding of `spectralDiffMatrix1D`. -/
theorem spectralDiffMatrix1D_def {Nx : ℕ} (nodesX : Fin Nx → ℝ) :
    spectralDiffMatrix1D nodesX =
      Matrix.of fun j i ↦ (Lagrange.basis Finset.univ nodesX i).derivative.eval (nodesX j) := by
  rfl

/-- Entry `(j, i)` of `spectralDiffMatrix1D`. -/
@[simp, grind =] theorem spectralDiffMatrix1D_apply {Nx : ℕ} (nodesX : Fin Nx → ℝ)
    (j i : Fin Nx) :
    spectralDiffMatrix1D nodesX j i =
      (Lagrange.basis Finset.univ nodesX i).derivative.eval (nodesX j) := by rfl

/-- `spectralDiffMatrix1D` agrees definitionally with the square Lagrange collocation
differentiation matrix `Lagrange.collocationDiffMatrix nodesX nodesX`. -/
theorem spectralDiffMatrix1D_eq_collocationDiffMatrix {Nx : ℕ} (nodesX : Fin Nx → ℝ) :
    spectralDiffMatrix1D nodesX = Lagrange.collocationDiffMatrix nodesX nodesX := by
  rw [spectralDiffMatrix1D_def, Lagrange.collocationDiffMatrix_def]

/-- Applying `spectralDiffMatrix1D` to nodal values `v` evaluates the derivative of the Lagrange
interpolant of `v` at every node `nodesX j`. -/
theorem spectralDiffMatrix1D_mulVec_eq_eval_deriv_interpolate {Nx : ℕ} (nodesX : Fin Nx → ℝ)
    (v : Fin Nx → ℝ) :
    spectralDiffMatrix1D nodesX *ᵥ v =
      fun j ↦ (Lagrange.interpolate Finset.univ nodesX v).derivative.eval (nodesX j) := by
  ext j
  simp only [mulVec, dotProduct, spectralDiffMatrix1D_apply, Lagrange.interpolate_apply,
    map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
    eval_finsetSum, eval_mul, eval_C, mul_comm]

/-- Exactness of `spectralDiffMatrix1D` on any polynomial `P` with `P.degree < Nx`. -/
theorem spectralDiffMatrix1D_mulVec_eval_of_degree_lt {Nx : ℕ} {nodesX : Fin Nx → ℝ}
    (hinj : Function.Injective nodesX) {P : Polynomial ℝ} (hP : P.degree < (Nx : WithBot ℕ)) :
    spectralDiffMatrix1D nodesX *ᵥ (fun i ↦ P.eval (nodesX i)) =
      fun j ↦ P.derivative.eval (nodesX j) := by
  rw [spectralDiffMatrix1D_mulVec_eq_eval_deriv_interpolate]
  have hcard : P.degree < #(Finset.univ : Finset (Fin Nx)) := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using hP
  have hinterp : P = Lagrange.interpolate Finset.univ nodesX (fun i ↦ P.eval (nodesX i)) :=
    Lagrange.eq_interpolate hinj.injOn hcard
  ext j; rw [← hinterp]

/-- Exactness of `spectralDiffMatrix1D` on any polynomial `P` with `P.natDegree < Nx`. -/
theorem spectralDiffMatrix1D_mulVec_eval {Nx : ℕ} {nodesX : Fin Nx → ℝ}
    (hinj : Function.Injective nodesX) {P : Polynomial ℝ} (hP : P.natDegree < Nx) :
    spectralDiffMatrix1D nodesX *ᵥ (fun i ↦ P.eval (nodesX i)) =
      fun j ↦ P.derivative.eval (nodesX j) :=
  spectralDiffMatrix1D_mulVec_eval_of_degree_lt hinj
    (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by rw [Nat.cast_withBot]; exact WithBot.coe_lt_coe.mpr hP))

/-- Exactness of the squared differentiation matrix `(spectralDiffMatrix1D nodesX) ^ 2` on any
polynomial `P` with `P.natDegree < Nx`. -/
theorem spectralDiffMatrix1D_sq_mulVec_eval {Nx : ℕ} {nodesX : Fin Nx → ℝ}
    (hinj : Function.Injective nodesX) {P : Polynomial ℝ} (hP : P.natDegree < Nx) :
    (spectralDiffMatrix1D nodesX ^ 2) *ᵥ (fun i ↦ P.eval (nodesX i)) =
      fun j ↦ P.derivative.derivative.eval (nodesX j) := by
  rw [sq, ← mulVec_mulVec, spectralDiffMatrix1D_mulVec_eval hinj hP]
  have hle := Polynomial.natDegree_derivative_le P
  exact spectralDiffMatrix1D_mulVec_eval hinj (by omega)

/-- `spectralDiffMatrix1D` annihilates every constant nodal vector on an injective grid. -/
theorem spectralDiffMatrix1D_mulVec_const {Nx : ℕ} {nodesX : Fin Nx → ℝ}
    (hinj : Function.Injective nodesX) (c : ℝ) :
    spectralDiffMatrix1D nodesX *ᵥ (fun _ ↦ c) = 0 := by
  cases Nx with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    have h := spectralDiffMatrix1D_mulVec_eval hinj (P := Polynomial.C c) (by simp)
    ext j
    simpa only [eval_C, Polynomial.derivative_C, eval_zero, Pi.zero_apply] using congrFun h j

/-- **Exact differentiation–integration compatibility**: differentiating the output of
`spectralIntegrationMatrix1D` via `spectralDiffMatrix1D` recovers the polynomial upsampling
`upsampleMatrix1D nodesτ nodesX *ᵥ τ`. -/
theorem spectralDiffMatrix1D_mulVec_spectralIntegrationMatrix1D {N : ℕ} (L : ℝ)
    {nodesτ : Fin N → ℝ} {nodesX : Fin (N + 1) → ℝ}
    (hinjτ : Function.Injective nodesτ) (hinjX : Function.Injective nodesX)
    (τ : Fin N → ℝ) (xmp : ℝ) :
    spectralDiffMatrix1D nodesX *ᵥ
        (spectralIntegrationMatrix1D L nodesτ nodesX *ᵥ Sum.elim τ (fun _ ↦ xmp)) =
      upsampleMatrix1D nodesτ nodesX *ᵥ τ := by
  let Q : Polynomial ℝ := Lagrange.interpolate Finset.univ nodesτ τ
  have hQdeg : Q.degree < (N : WithBot ℕ) := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) τ hinjτ.injOn
  let P : Polynomial ℝ :=
    Polynomial.C (xmp - (polyAntideriv N Q).eval (L / 2)) + polyAntideriv N Q
  have hPdeg : P.degree < ((N + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt Polynomial.degree_C_le
          (by rw [Nat.cast_withBot]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos N)))
        (degree_polyAntideriv_lt N Q))
  have hPderiv : P.derivative = Q := by
    dsimp only [P]
    rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      derivative_polyAntideriv hQdeg]
  have hvec : spectralIntegrationMatrix1D L nodesτ nodesX *ᵥ Sum.elim τ (fun _ ↦ xmp) =
      fun j ↦ P.eval (nodesX j) := by
    ext j
    rw [spectralIntegrationMatrix1D_mulVec_sumElim]
    have hint := integral_eval_eq_polyAntideriv hQdeg (L / 2) (nodesX j)
    dsimp only [P]
    simp only [eval_add, eval_C]
    change xmp + ∫ s' in (L / 2)..(nodesX j), Q.eval s' =
      xmp - (polyAntideriv N Q).eval (L / 2) + (polyAntideriv N Q).eval (nodesX j)
    linarith
  rw [hvec, spectralDiffMatrix1D_mulVec_eval_of_degree_lt hinjX hPdeg, hPderiv,
    upsampleMatrix1D_mulVec_eq_eval_interpolate]

/-- **Kernel of $\mathbf{D}_{N_x}^2$**: on any injective grid `nodesX : Fin Nx → ℝ`, a nodal
vector lies in the kernel of `(spectralDiffMatrix1D nodesX) ^ 2` iff it is the restriction of an
affine function `s ↦ c₀ + c₁ * s` (corresponding to straight zero-bending-energy rods). -/
theorem spectralDiffMatrix1D_sq_mulVec_eq_zero_iff {Nx : ℕ} {nodesX : Fin Nx → ℝ}
    (hinj : Function.Injective nodesX) (v : Fin Nx → ℝ) :
    (spectralDiffMatrix1D nodesX ^ 2) *ᵥ v = 0 ↔
      ∃ c₀ c₁ : ℝ, ∀ i : Fin Nx, v i = c₀ + c₁ * nodesX i := by
  constructor
  · intro hv
    let P : Polynomial ℝ := Lagrange.interpolate Finset.univ nodesX v
    have hPdeg : P.degree < (Nx : WithBot ℕ) := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot] using
        Lagrange.degree_interpolate_lt (s := Finset.univ) v hinj.injOn
    have hPev : (fun i : Fin Nx ↦ P.eval (nodesX i)) = v := by
      ext i; exact Lagrange.eval_interpolate_at_node v hinj.injOn (Finset.mem_univ i)
    have hP''_deg : P.derivative.derivative.degree < #(Finset.univ : Finset (Fin Nx)) := by
      rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
      by_cases h0 : P.derivative.derivative = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe Nx
      · have hP0 : P ≠ 0 := fun h ↦ h0 (by simp [h])
        rw [Polynomial.degree_eq_natDegree h0]
        rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_withBot] at hPdeg
        have hlt : P.natDegree < Nx := WithBot.coe_lt_coe.mp hPdeg
        have hle := Polynomial.natDegree_derivative_le P.derivative
        have hle2 := Polynomial.natDegree_derivative_le P
        exact WithBot.coe_lt_coe.mpr (show P.derivative.derivative.natDegree < Nx by omega)
    have hP''_ev : ∀ j ∈ (Finset.univ : Finset (Fin Nx)),
        P.derivative.derivative.eval (nodesX j) = 0 := fun j _ ↦ by
      have hsq : (spectralDiffMatrix1D nodesX ^ 2) *ᵥ (fun i ↦ P.eval (nodesX i)) =
          fun k ↦ P.derivative.derivative.eval (nodesX k) := by
        rw [sq, ← mulVec_mulVec, spectralDiffMatrix1D_mulVec_eval_of_degree_lt hinj hPdeg]
        refine spectralDiffMatrix1D_mulVec_eval_of_degree_lt hinj ?_
        rw [Nat.cast_withBot]
        by_cases h1 : P.derivative = 0
        · rw [h1, Polynomial.degree_zero]; exact WithBot.bot_lt_coe Nx
        · have hP0 : P ≠ 0 := fun h ↦ h1 (by simp [h])
          rw [Polynomial.degree_eq_natDegree h1]
          rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_withBot] at hPdeg
          have hlt : P.natDegree < Nx := WithBot.coe_lt_coe.mp hPdeg
          have hle := Polynomial.natDegree_derivative_le P
          exact WithBot.coe_lt_coe.mpr (show P.derivative.natDegree < Nx by omega)
      rw [hPev, hv] at hsq
      exact (congrFun hsq j).symm
    have hP''0 : P.derivative.derivative = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hinj.injOn hP''_deg hP''_ev
    have hcoeff : ∀ k : ℕ, 2 ≤ k → P.coeff k = 0 := fun k hk ↦ by
      have h0 := congrArg (fun R : Polynomial ℝ ↦ R.coeff (k - 2)) hP''0
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0
      have h1 : k - 2 + 1 + 1 = k := by omega
      rw [h1] at h0
      have hpos1 : ((k - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hpos2 : ((k - 2 + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hmul : P.coeff k * (((k - 2 + 1 : ℕ) : ℝ) + 1) * (((k - 2 : ℕ) : ℝ) + 1) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using h0
      exact ((mul_eq_zero.mp (mul_eq_zero.mp hmul |>.resolve_right hpos1)).resolve_right hpos2)
    refine ⟨P.coeff 0, P.coeff 1, fun i ↦ ?_⟩
    rw [← congrFun hPev i]
    have hdeg_le : P.natDegree < 2 := by
      by_contra hge
      push Not at hge
      have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0 (hcoeff P.natDegree hge)
    rw [Polynomial.eval_eq_sum_range' hdeg_le, Finset.sum_range_succ, Finset.sum_range_one]
    simp [mul_comm]
  · rintro ⟨c₀, c₁, hv⟩
    cases Nx with
    | zero => ext i; exact Fin.elim0 i
    | succ m =>
      cases m with
      | zero =>
        have hconst : v = fun _ ↦ c₀ + c₁ * nodesX 0 := by
          ext i; rw [Fin.eq_zero i]; exact hv 0
        rw [hconst, sq, ← mulVec_mulVec, spectralDiffMatrix1D_mulVec_const hinj, mulVec_zero]
      | succ m' =>
        let P : Polynomial ℝ := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
        have hPdeg : P.natDegree < m' + 2 := by
          have h1 : P.natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
            exact le_trans Polynomial.natDegree_mul_le (by simp)
          omega
        have hveq : v = fun i ↦ P.eval (nodesX i) := by
          ext i; simp [P, hv i]
        rw [hveq, spectralDiffMatrix1D_sq_mulVec_eval hinj hPdeg]
        ext j
        simp [P, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul]

/-- Three-dimensional spectral collocation differentiation matrix
$\mathbf{D}_{N_x, 3D} = \mathbf{D}_{N_x} \otimes \mathbf{I}_3$ on `NodeIdx Nx`. -/
def spectralDiffMatrix3D {Nx : ℕ} (nodesX : Fin Nx → ℝ) :
    Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ :=
  spectralDiffMatrix1D nodesX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional unfolding of `spectralDiffMatrix3D`. -/
theorem spectralDiffMatrix3D_def {Nx : ℕ} (nodesX : Fin Nx → ℝ) :
    spectralDiffMatrix3D nodesX =
      spectralDiffMatrix1D nodesX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Entrywise formula for `spectralDiffMatrix3D`. -/
@[simp, grind =] theorem spectralDiffMatrix3D_apply {Nx : ℕ} (nodesX : Fin Nx → ℝ)
    (j : Fin Nx) (a : Fin 3) (i : Fin Nx) (b : Fin 3) :
    spectralDiffMatrix3D nodesX (j, a) (i, b) =
      if a = b then spectralDiffMatrix1D nodesX j i else 0 := by
  simp only [spectralDiffMatrix3D_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]

/-- Componentwise action of `spectralDiffMatrix3D`. -/
@[simp, grind =] theorem spectralDiffMatrix3D_mulVec {Nx : ℕ} (nodesX : Fin Nx → ℝ)
    (v : NodeIdx Nx → ℝ) (j : Fin Nx) (a : Fin 3) :
    (spectralDiffMatrix3D nodesX *ᵥ v) (j, a) =
      (spectralDiffMatrix1D nodesX *ᵥ fun i ↦ v (i, a)) j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, spectralDiffMatrix3D_apply, ite_mul,
    zero_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Componentwise action of `(spectralDiffMatrix3D nodesX) ^ 2`. -/
@[simp, grind =] theorem spectralDiffMatrix3D_sq_mulVec {Nx : ℕ} (nodesX : Fin Nx → ℝ)
    (v : NodeIdx Nx → ℝ) (j : Fin Nx) (a : Fin 3) :
    ((spectralDiffMatrix3D nodesX ^ 2) *ᵥ v) (j, a) =
      ((spectralDiffMatrix1D nodesX ^ 2) *ᵥ fun i ↦ v (i, a)) j := by
  rw [sq, ← mulVec_mulVec, spectralDiffMatrix3D_mulVec]
  simp only [spectralDiffMatrix3D_mulVec, sq, ← mulVec_mulVec]

/-- 3D differentiation–integration compatibility:
`spectralDiffMatrix3D nodesX *ᵥ (spectralIntegrationMatrix L nodesτ nodesX *ᵥ Sum.elim τ xmp) =
upsampleMatrix3D nodesτ nodesX *ᵥ τ`. -/
theorem spectralDiffMatrix3D_mulVec_spectralIntegrationMatrix {N : ℕ} (L : ℝ)
    {nodesτ : Fin N → ℝ} {nodesX : Fin (N + 1) → ℝ}
    (hinjτ : Function.Injective nodesτ) (hinjX : Function.Injective nodesX)
    (τ : Fin N × Fin 3 → ℝ) (xmp : Fin 3 → ℝ) :
    spectralDiffMatrix3D nodesX *ᵥ
        (spectralIntegrationMatrix L nodesτ nodesX *ᵥ Sum.elim τ xmp) =
      upsampleMatrix3D nodesτ nodesX *ᵥ τ := by
  ext ⟨j, a⟩
  rw [spectralDiffMatrix3D_mulVec, upsampleMatrix3D_mulVec]
  simp_rw [spectralIntegrationMatrix_mulVec_sumElim]
  exact congrFun
    (spectralDiffMatrix1D_mulVec_spectralIntegrationMatrix1D L hinjτ hinjX (fun p ↦ τ (p, a))
      (xmp a)) j

/-- **Zero net discrete bending force (translation invariance)**: for any injective grid `nodesX`
and symmetric $L^2$ weight matrix `Wt`, the discrete bending force
$\mathbf{F}^{(\kappa)} = -\mathbf{L}\mathbf{X}$ sums to zero over all collocation nodes in every
Cartesian coordinate `a : Fin 3`. -/
theorem sum_discreteBendingForce_eq_zero {Nx : ℕ} {nodesX : Fin Nx → ℝ}
    (hinj : Function.Injective nodesX) (κ : ℝ) {Wt : Matrix (NodeIdx Nx) (NodeIdx Nx) ℝ}
    (hWt : Wt.IsSymm) (X : NodeIdx Nx → ℝ) (a : Fin 3) :
    ∑ i : Fin Nx,
      discreteBendingForce (bendingStiffnessMatrix κ (spectralDiffMatrix3D nodesX) Wt) X (i, a) =
      0 := by
  let e : NodeIdx Nx → ℝ := fun (i, b) ↦ if b = a then 1 else 0
  have hDe : (spectralDiffMatrix3D nodesX ^ 2) *ᵥ e = 0 := by
    ext ⟨j, b⟩
    rw [spectralDiffMatrix3D_sq_mulVec, sq, ← mulVec_mulVec, Pi.zero_apply]
    have hconst : (fun i : Fin Nx ↦ e (i, b)) = fun _ ↦ (if b = a then (1 : ℝ) else 0) := rfl
    rw [hconst, spectralDiffMatrix1D_mulVec_const hinj, mulVec_zero, Pi.zero_apply]
  have hL_symm : (bendingStiffnessMatrix κ (spectralDiffMatrix3D nodesX) Wt).IsSymm :=
    isSymm_bendingStiffnessMatrix κ (spectralDiffMatrix3D nodesX) hWt
  have hLe : bendingStiffnessMatrix κ (spectralDiffMatrix3D nodesX) Wt *ᵥ e = 0 := by
    rw [bendingStiffnessMatrix_def, smul_mulVec, ← mulVec_mulVec, hDe, mulVec_zero, smul_zero]
  have hsum : ∑ i : Fin Nx,
      discreteBendingForce (bendingStiffnessMatrix κ (spectralDiffMatrix3D nodesX) Wt) X (i, a) =
      -(e ⬝ᵥ (bendingStiffnessMatrix κ (spectralDiffMatrix3D nodesX) Wt *ᵥ X)) := by
    simp only [discreteBendingForce_apply, Finset.sum_neg_distrib, neg_inj, dotProduct,
      Fintype.sum_prod_type, e, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [hsum, dotProduct_mulVec, ← mulVec_transpose, hL_symm.eq, hLe, zero_dotProduct, neg_zero]

/-- Second iterated derivative of a polynomial 3D curve `s ↦ (P 0 s, P 1 s, P 2 s)` equals
`s ↦ ((P 0)'' s, (P 1)'' s, (P 2)'' s)` in `Vec3`. -/
theorem iteratedDeriv_two_polyVec3 (P : Fin 3 → Polynomial ℝ) (s : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).eval t)) s =
      WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).derivative.derivative.eval s) := by
  have hd1 : deriv (fun u : ℝ ↦ WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).eval u)) =
      fun t ↦ WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).derivative.eval t) := funext fun t ↦ by
    have hpi : HasDerivAt (fun u : ℝ ↦ fun a : Fin 3 ↦ (P a).eval u)
        (fun a : Fin 3 ↦ (P a).derivative.eval t) t :=
      hasDerivAt_pi.mpr fun a ↦ (P a).hasDerivAt t
    have hlp := (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
    exact hlp.deriv
  have hd2 : deriv (fun t : ℝ ↦ WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).derivative.eval t)) s =
      WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).derivative.derivative.eval s) := by
    have hpi : HasDerivAt (fun u : ℝ ↦ fun a : Fin 3 ↦ (P a).derivative.eval u)
        (fun a : Fin 3 ↦ (P a).derivative.derivative.eval s) s :=
      hasDerivAt_pi.mpr fun a ↦ (P a).derivative.hasDerivAt s
    have hlp := (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s hpi
    exact hlp.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact hd2

/-- **Exact continuum--discrete bending energy equivalence (Section 2.2.2, Eq. `\eqref{eq:Edisc}`
vs. Section 2.1, Eq. `\eqref{eq:BendEnd}`).**
For any injective collocation grid `nodesX : Fin Nx → ℝ`, any quadrature rule `(nodesQ, wQ)` exact
on polynomials with `Q.natDegree + 2 ≤ 2 * Nx` on `[0, L]`, and any 3D polynomial fiber centerline
$\mathbb{X}(s) = (P_0(s), P_1(s), P_2(s))$ with $\deg P_a < N_x$, the discrete bending energy
$\frac{1}{2}\mathbf{X}^T \mathbf{L}\mathbf{X}$ built from $\mathbf{D}_{N_x}$ and
$\widetilde{\mathbf{W}}$ equals the continuum Euler--Bernoulli bending energy
$\mathcal{E}^{(\kappa)}[\mathbb{X}]$ identically. -/
theorem discreteBendingEnergy_eq_continuum_bendingEnergy {Nx Nq : ℕ} {κ L : ℝ}
    {nodesX : Fin Nx → ℝ} (hinj : Function.Injective nodesX)
    {nodesQ : Fin Nq → ℝ} {wQ : Fin Nq → ℝ}
    (hquad : ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * Nx →
      ∑ j : Fin Nq, wQ j * Q.eval (nodesQ j) = ∫ s in (0 : ℝ)..L, Q.eval s)
    (P : Fin 3 → Polynomial ℝ) (hP : ∀ a : Fin 3, (P a).natDegree < Nx) :
    discreteBendingEnergy
        (bendingStiffnessMatrix κ (spectralDiffMatrix3D nodesX) (l2Weights3D nodesX nodesQ wQ))
        (fun p : NodeIdx Nx ↦ (P p.2).eval (nodesX p.1)) =
      bendingEnergy κ L (fun s : ℝ ↦ WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).eval s)) := by
  rw [discreteBendingEnergy_bendingStiffnessMatrix, bendingEnergy_def]
  congr 1
  have hinner : ∀ s : ℝ,
      ⟪iteratedDeriv 2 (fun t : ℝ ↦ WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).eval t)) s,
        iteratedDeriv 2 (fun t : ℝ ↦ WithLp.toLp 2 (fun a : Fin 3 ↦ (P a).eval t)) s⟫_ℝ =
        ∑ a : Fin 3, (P a).derivative.derivative.eval s * (P a).derivative.derivative.eval s :=
    fun s ↦ by
      rw [iteratedDeriv_two_polyVec3 P s, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [sq]
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdeg2 : (P a).derivative.derivative.natDegree < Nx := by
      have h1 := Polynomial.natDegree_derivative_le (P a)
      have h2 := Polynomial.natDegree_derivative_le (P a).derivative
      have h3 := hP a
      omega
    have hlhs : ∑ i : Fin Nx,
          ((spectralDiffMatrix3D nodesX ^ 2) *ᵥ fun p ↦ (P p.2).eval (nodesX p.1)) (i, a) *
          (l2Weights3D nodesX nodesQ wQ *ᵥ
            ((spectralDiffMatrix3D nodesX ^ 2) *ᵥ fun p ↦ (P p.2).eval (nodesX p.1))) (i, a) =
        (fun i ↦ (P a).derivative.derivative.eval (nodesX i)) ⬝ᵥ
          (l2Weights1D nodesX nodesQ wQ *ᵥ
            fun i ↦ (P a).derivative.derivative.eval (nodesX i)) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spectralDiffMatrix3D_sq_mulVec, l2Weights3D_mulVec]
      simp_rw [spectralDiffMatrix3D_sq_mulVec]
      rw [spectralDiffMatrix1D_sq_mulVec_eval hinj (hP a)]
    rw [hlhs]
    exact l2Weights1D_dotProduct_eval_eq_integral hinj hquad hdeg2 hdeg2
  · intro a _
    exact ((P a).derivative.derivative.continuous.mul
      (P a).derivative.derivative.continuous).intervalIntegrable 0 L

end SpectralDifferentiation

end Papers.arxiv_2408_15913
