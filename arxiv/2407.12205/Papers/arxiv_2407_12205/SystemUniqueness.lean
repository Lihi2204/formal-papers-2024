module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2407_12205.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2407_12205.GoursatVolterra
import Papers.arxiv_2407_12205.Transformation
import Papers.arxiv_2407_12205.TransformationExtension

/-!
# Global Coefficient Uniqueness for Evolution Systems and Scalar Specializations

Formalizes `Theorem 1` (`\label{Moon}`), `Corollary 2` (`\label{AX}`), and `Corollary 3`
(`\label{AXX}`) from Section 1 of the paper under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with joint non-vacuity witnesses for each theorem.

## Main declarations

* `Papers.«arxiv-2407.12205».theorem1_moon`: global uniqueness of `P = Q` on `[0, ℓ]` for
  `N × N` evolution systems with homogeneous Neumann data at `x = 0`, Dirichlet observation at
  `x = 0`, and invertible spatial data at `t = 0` or `t = T`.
* `Papers.«arxiv-2407.12205».corollary2_ax`: scalar real-valued parabolic specialization (`N = 1`,
  `σ = 1`) with `H³(0, ℓ)` admissible initial or final data (`AdmissibleSetReal`).
* `Papers.«arxiv-2407.12205».corollary3_axx`, `Papers.«arxiv-2407.12205».corollary3_axx_of_real`:
  scalar complex Schrödinger specialization (`N = 1`, `σ = i`) with complex `H³(0, ℓ; ℂ)`
  admissible initial data (`AdmissibleSetComplex`) or embedded real data (`AdmissibleSetReal`).
* `Papers.«arxiv-2407.12205».theorem1_moon_nonvacuous`,
  `Papers.«arxiv-2407.12205».corollary2_ax_nonvacuous`,
  `Papers.«arxiv-2407.12205».corollary3_axx_nonvacuous`: joint non-vacuity witnesses with
  nonzero potentials.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 1, Theorem 1 (`\label{Moon}`, lines 292–344) and Section 2 (lines 908–925):
    `theorem1_moon`.
  - Section 1, Corollary 2 (`\label{AX}`, lines 360–386): `corollary2_ax`.
  - Section 1, Corollary 3 (`\label{AXX}`, lines 474–509): `corollary3_axx`,
    `corollary3_axx_of_real`.

## Formalization notes

In `main.tex` (`arXiv:2407.12205v1`, line 912), the proof of
Theorem 1 evaluates the PDE at `(0, 0)` and invokes `\tilde u^k(0, 0) > 0` to deduce
`P(0) = Q(0)`. This formalization instead invokes `lemma3_extension` directly at `x₀ = 0`, which
requires neither positivity of `\tilde u^k(0, 0)` nor `P(0) = Q(0)` upfront.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix Set Topology
open scoped ContDiff

/-! ### 1. Matrix Continuity Helper and Real-to-Complex Bridges -/

section Helpers

private lemma eqOn_Icc_of_Ioo_matrix {N : ℕ} {ℓ a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ ℓ) {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    (hPQ : ∀ x ∈ Ioo a b, P x = Q x) :
    ∀ x ∈ Icc a b, P x = Q x := by
  open scoped Matrix.Norms.Operator in
  have hPc : ContinuousOn P (Icc a b) :=
    (isC0MatrixOn_iff_continuousOn.mp hP.isC0MatrixOn).mono (Icc_subset_Icc ha hb)
  open scoped Matrix.Norms.Operator in
  have hQc : ContinuousOn Q (Icc a b) :=
    (isC0MatrixOn_iff_continuousOn.mp hQ.isC0MatrixOn).mono (Icc_subset_Icc ha hb)
  open scoped Matrix.Norms.Operator in
  exact EqOn.of_subset_closure hPQ hPc hQc Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])

private lemma isC12On_ofReal {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {u : ℝ → ℝ → ℝ} (hu : IsC12On T ℓ u) :
    let uC : ℝ → ℝ → ℂ := fun t x ↦ (u t x : ℂ)
    IsC12On T ℓ uC ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T uC t x = ((dt T u t x : ℝ) : ℂ)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ uC t x = ((dx ℓ u t x : ℝ) : ℂ)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ uC t x = ((dxx ℓ u t x : ℝ) : ℂ)) := by
  intro uC
  have hdt_d : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ uC τ x) ((dt T u t x : ℝ) : ℂ) (Icc 0 T) t :=
    fun x hx t ht ↦
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
        (hu.hasDerivWithinAt_t ht hx)).congr_deriv (by simp)
  have hdx_d : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ uC t y) ((dx ℓ u t x : ℝ) : ℂ) (Icc 0 ℓ) x :=
    fun t ht x hx ↦
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x
        (hu.hasDerivWithinAt_x ht hx)).congr_deriv (by simp)
  have hdt : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dt T uC t x = ((dt T u t x : ℝ) : ℂ) :=
    fun t ht x hx ↦ by
      rw [dt_def]
      exact (hdt_d x hx t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ uC t x = ((dx ℓ u t x : ℝ) : ℂ) :=
    fun t ht x hx ↦ by
      rw [dx_def]
      exact (hdx_d t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hdxx_d : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ dx ℓ uC t y) ((dxx ℓ u t x : ℝ) : ℂ) (Icc 0 ℓ) x :=
    fun t ht x hx ↦
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x
        (hu.hasDerivWithinAt_dx ht hx)).congr_deriv (by simp)).congr
        (fun y hy ↦ hdx t ht y hy) (hdx t ht x hx)
  have hdxx : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ uC t x = ((dxx ℓ u t x : ℝ) : ℂ) :=
    fun t ht x hx ↦ by
      rw [dxx_def]
      exact (hdxx_d t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  refine ⟨isC12On_iff.mpr
      ⟨Complex.continuous_ofReal.comp_continuousOn hu.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hdt, hdx, hdxx⟩
  · exact fun x hx t ht ↦ (hdt_d x hx t ht).differentiableWithinAt
  · exact fun t ht x hx ↦ (hdx_d t ht x hx).differentiableWithinAt
  · exact fun t ht x hx ↦ (hdxx_d t ht x hx).differentiableWithinAt
  · exact (Complex.continuous_ofReal.comp_continuousOn hu.continuousOn_dt).congr
      fun p hp ↦ hdt p.1 hp.1 p.2 hp.2
  · exact (Complex.continuous_ofReal.comp_continuousOn hu.continuousOn_dx).congr
      fun p hp ↦ hdx p.1 hp.1 p.2 hp.2
  · exact (Complex.continuous_ofReal.comp_continuousOn hu.continuousOn_dxx).congr
      fun p hp ↦ hdxx p.1 hp.1 p.2 hp.2

private lemma det_finOne_matrix_of (f : Fin 1 → ℝ → ℝ → (Fin 1 → ℂ)) (t₀ x : ℝ) :
    (Matrix.of fun i k : Fin 1 ↦ f k t₀ x i).det = f 0 t₀ x 0 := by
  rw [Matrix.det_fin_one]
  rfl

private lemma scalar_dx_toVec1 {T ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dx ℓ (toVec1 u) t 0 = fun _ ↦ dx ℓ u t 0 := by
  have hpi : ∀ j : Fin 1, IsC12On T ℓ (fun τ y ↦ toVec1 u τ y j) :=
    isC12On_pi_iff.mp hu.toVec1
  ext i
  rw [IsC12On.dx_apply hpi ht (left_mem_Icc.mpr hℓ.le) i]
  exact dx_congr_Icc (T := T) (ℓ := ℓ) (fun τ _ y _ ↦ toVec1_apply u τ y i) ht
    (left_mem_Icc.mpr hℓ.le)

end Helpers

/-! ### 2. Main Uniqueness Theorems (`Theorem 1`, `Corollary 2`, `Corollary 3`) -/

section MainTheorems

/-- **Theorem 1** (`\label{Moon}`): global uniqueness of the `N × N` matrix potential `P` on
`[0, ℓ]` for `σ ∂_t u^k = ∂_x^2 u^k - P(x) u^k` (`σ : ℂ`, generalizing `σ ≠ 0`) with homogeneous
Neumann data `∂_x u^k(t, 0) = 0`, Dirichlet observation `u^k(t, 0) = ũ^k(t, 0)` on `(0, T)`, and
invertible spatial data at `t = 0` or `t = T`. -/
theorem theorem1_moon {N : ℕ} {σ : ℂ} {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ k, IsC12On T ℓ (u k)) (huT : ∀ k, IsC12On T ℓ (uTilde k))
    (hPDE_u : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0)
    (hPDE_uT : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0)
    (hneu_u : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = 0)
    (hneu_uT : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (uTilde k) t 0 = 0)
    (hdir : ∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0)
    (hdata : ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k 0 x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k 0 x = uTilde k 0 x)) ∨
      ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k T x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k T x = uTilde k T x))) :
    ∀ x ∈ Icc 0 ℓ, P x = Q x := by
  rcases Nat.eq_zero_or_pos N with rfl | _hN
  · intro x _; exact Subsingleton.elim _ _
  have hK0_init : ∀ k, ∀ x ∈ Ioo 0 (0 + ℓ / 2), ∀ t ∈ Ioo 0 T,
      goursatKernel ℓ P Q x 0 *ᵥ dx ℓ (u k) t 0 = 0 := fun k _ _ t ht ↦ by
    rw [hneu_u k t ht, Matrix.mulVec_zero]
  have hneu_eq : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = dx ℓ (uTilde k) t 0 := fun k t ht ↦ by
    rw [hneu_u k t ht, hneu_uT k t ht]
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hPQ_ε₁⟩ := lemma3_extension hT hℓ (x₀ := 0) (δ := ℓ / 2)
    ⟨le_rfl, hℓ⟩ ⟨half_pos hℓ, by linarith⟩ hP hQ hu huT hPDE_u hPDE_uT hK0_init
    (fun x hx ↦ absurd hx.1 hx.2.not_gt) hdir hneu_eq hdata
  rw [zero_add] at hε₁_le hPQ_ε₁
  have hPQ_ε₁_Icc : ∀ x ∈ Icc 0 ε₁, P x = Q x :=
    eqOn_Icc_of_Ioo_matrix le_rfl hε₁_pos hε₁_le hP hQ hPQ_ε₁
  let S : Set ℝ := { r ∈ Icc 0 ℓ | ∀ x ∈ Icc 0 r, P x = Q x }
  have hε₁_mem : ε₁ ∈ S := ⟨⟨hε₁_pos.le, hε₁_le⟩, hPQ_ε₁_Icc⟩
  have hS_ne : S.Nonempty := ⟨ε₁, hε₁_mem⟩
  have hS_bdd : BddAbove S := ⟨ℓ, fun _ hr ↦ hr.1.2⟩
  let x₀ : ℝ := sSup S
  have hx₀_pos : 0 < x₀ := hε₁_pos.trans_le (le_csSup hS_bdd hε₁_mem)
  have hx₀_le : x₀ ≤ ℓ := csSup_le hS_ne fun _ hr ↦ hr.1.2
  have hPQ_x₀_Ioo : ∀ x ∈ Ioo 0 x₀, P x = Q x := fun x hx ↦ by
    obtain ⟨r, hr, hxr⟩ := exists_lt_of_lt_csSup hS_ne hx.2
    exact hr.2 x ⟨hx.1.le, hxr.le⟩
  have hPQ_x₀_Icc : ∀ x ∈ Icc 0 x₀, P x = Q x :=
    eqOn_Icc_of_Ioo_matrix le_rfl hx₀_pos hx₀_le hP hQ hPQ_x₀_Ioo
  rcases eq_or_lt_of_le hx₀_le with hx₀_eq | hx₀_lt
  · simpa only [hx₀_eq] using hPQ_x₀_Icc
  · exfalso
    obtain ⟨ε, hε_pos, hx₀ε_le, hPQ_ext⟩ := lemma3_2_9 hT hℓ ⟨hx₀_pos, hx₀_lt⟩
      hP hQ hu huT hPDE_u hPDE_uT hneu_u hneu_uT hPQ_x₀_Ioo hdir hdata
    have hPQ_ext_Icc : ∀ x ∈ Icc x₀ (x₀ + ε), P x = Q x :=
      eqOn_Icc_of_Ioo_matrix hx₀_pos.le (lt_add_of_pos_right x₀ hε_pos) hx₀ε_le hP hQ hPQ_ext
    have hPQ_union : ∀ x ∈ Icc 0 (x₀ + ε), P x = Q x := fun x hx ↦ by
      rcases le_or_gt x x₀ with h | h
      · exact hPQ_x₀_Icc x ⟨hx.1, h⟩
      · exact hPQ_ext_Icc x ⟨h.le, hx.2⟩
    have hx₀ε_mem : x₀ + ε ∈ S := ⟨⟨by linarith, hx₀ε_le⟩, hPQ_union⟩
    linarith [le_csSup hS_bdd hx₀ε_mem]

/-- **Corollary 2** (`\label{AX}`, single parabolic equation): uniqueness of the real-valued
potential `P ∈ C¹([0, ℓ])` in `∂_t u - ∂_x^2 u + P(x) u = 0` (`N = 1`, `σ = 1`) from homogeneous
Neumann data and Dirichlet observation at `x = 0` together with admissible `H³(0, ℓ)` spatial
data `a ∈ AdmissibleSetReal hℓ` at `t = 0` or `t = T`. -/
theorem corollary2_ax {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {P Q : ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (hQ : ContDiffOn ℝ 1 Q (Icc 0 ℓ))
    {u uTilde : ℝ → ℝ → ℝ} (hu : IsC12On T ℓ u) (huT : IsC12On T ℓ uTilde)
    (hPDE_u : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, dt T u t x - dxx ℓ u t x + P x * u t x = 0)
    (hPDE_uT : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      dt T uTilde t x - dxx ℓ uTilde t x + Q x * uTilde t x = 0)
    (hneu_u : ∀ t ∈ Ioo 0 T, dx ℓ u t 0 = 0)
    (hneu_uT : ∀ t ∈ Ioo 0 T, dx ℓ uTilde t 0 = 0)
    (hdir : ∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0)
    {a : Wkp3Real ℓ} (ha : a ∈ AdmissibleSetReal hℓ)
    (hdata : (∀ x (hx : x ∈ Ioo 0 ℓ),
        u 0 x = wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩ ∧
        uTilde 0 x = wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩) ∨
      (∀ x (hx : x ∈ Ioo 0 ℓ),
        u T x = wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩ ∧
        uTilde T x = wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩)) :
    ∀ x ∈ Icc 0 ℓ, P x = Q x := by
  let uC : ℝ → ℝ → ℂ := fun t x ↦ (u t x : ℂ)
  let uTC : ℝ → ℝ → ℂ := fun t x ↦ (uTilde t x : ℂ)
  let PC : ℝ → ℂ := fun x ↦ (P x : ℂ)
  let QC : ℝ → ℂ := fun x ↦ (Q x : ℂ)
  have huC := isC12On_ofReal hT hℓ hu
  have huTC := isC12On_ofReal hT hℓ huT
  have hPC : IsC1MatrixOn ℓ (toScalarMatrix PC) := (isC1MatrixOn_def ℓ _).mpr fun i j ↦
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hP).congr fun x _ ↦ by
      simp [toScalarMatrix_apply, PC]
  have hQC : IsC1MatrixOn ℓ (toScalarMatrix QC) := (isC1MatrixOn_def ℓ _).mpr fun i j ↦
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hQ).congr fun x _ ↦ by
      simp [toScalarMatrix_apply, QC]
  have hPDE_uC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      evolutionOp (1 : ℂ) T ℓ (toScalarMatrix PC) (toVec1 uC) t x = 0 := fun _ t ht x hx ↦ by
    have htI := Ioo_subset_Icc_self ht
    have hxI := Ioo_subset_Icc_self hx
    ext i
    rw [evolutionOp_toVec1_eq huC.1 htI hxI i, scalarEvolutionOp_def,
      huC.2.1 t htI x hxI, huC.2.2.2 t htI x hxI, one_mul]
    have h0 := congrArg (Complex.ofReal) (hPDE_u t ht x hx)
    simpa [PC, uC] using h0
  have hPDE_uTC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      evolutionOp (1 : ℂ) T ℓ (toScalarMatrix QC) (toVec1 uTC) t x = 0 := fun _ t ht x hx ↦ by
    have htI := Ioo_subset_Icc_self ht
    have hxI := Ioo_subset_Icc_self hx
    ext i
    rw [evolutionOp_toVec1_eq huTC.1 htI hxI i, scalarEvolutionOp_def,
      huTC.2.1 t htI x hxI, huTC.2.2.2 t htI x hxI, one_mul]
    have h0 := congrArg (Complex.ofReal) (hPDE_uT t ht x hx)
    simpa [QC, uTC] using h0
  have hneu_uC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, dx ℓ (toVec1 uC) t 0 = 0 := fun _ t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    ext i
    rw [congrFun (scalar_dx_toVec1 hℓ huC.1 htI) i,
      huC.2.2.1 t htI 0 (left_mem_Icc.mpr hℓ.le), hneu_u t ht]
    simp
  have hneu_uTC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, dx ℓ (toVec1 uTC) t 0 = 0 := fun _ t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    ext i
    rw [congrFun (scalar_dx_toVec1 hℓ huTC.1 htI) i,
      huTC.2.2.1 t htI 0 (left_mem_Icc.mpr hℓ.le), hneu_uT t ht]
    simp
  have hdir_C : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, toVec1 uC t 0 = toVec1 uTC t 0 := fun _ t ht ↦ by
    ext; simp [uC, uTC, hdir t ht]
  have hrep_c : ContinuousOn (fun x ↦ wkp3RealRep hℓ a (projIcc 0 ℓ hℓ.le x)) (Icc 0 ℓ) :=
    ((wkp3RealRep hℓ a).continuous.comp continuous_projIcc).continuousOn
  have ha_pos := ((mem_admissibleSetReal_iff hℓ).mp ha).2
  have hmatch : ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T),
      (∀ x (hx : x ∈ Ioo 0 ℓ),
        u t₀ x = wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩ ∧
        uTilde t₀ x = wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩) →
      (∀ x ∈ Icc 0 ℓ, (Matrix.of fun i (_ : Fin 1) ↦ toVec1 uC t₀ x i).det ≠ 0) ∧
        (∀ _ : Fin 1, ∀ x ∈ Ioo 0 ℓ, toVec1 uC t₀ x = toVec1 uTC t₀ x) := by
    intro t₀ ht₀ hxt
    have hu_cont : ContinuousOn (fun x ↦ u t₀ x) (Icc 0 ℓ) :=
      hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht₀, hx⟩
    have hu_eq : EqOn (fun x ↦ u t₀ x)
        (fun x ↦ wkp3RealRep hℓ a (projIcc 0 ℓ hℓ.le x)) (Icc 0 ℓ) :=
      EqOn.of_subset_closure
        (fun x hx ↦ by
          simpa only [projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hx)] using (hxt x hx).1)
        hu_cont hrep_c Ioo_subset_Icc_self (by rw [closure_Ioo hℓ.ne])
    refine ⟨fun x hx ↦ ?_, fun _ x hx ↦ ?_⟩
    · rw [det_finOne_matrix_of (fun _ ↦ toVec1 uC) t₀ x, toVec1_apply]
      have hpos : 0 < u t₀ x := by
        have h1 := hu_eq hx
        simp only [projIcc_of_mem hℓ.le hx] at h1
        rw [h1]
        exact ha_pos ⟨x, hx⟩
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    · ext; simp [uC, uTC, (hxt x hx).1, (hxt x hx).2]
  have hdata_C := hdata.elim
    (fun h0 ↦ Or.inl (hmatch (left_mem_Icc.mpr hT.le) h0))
    (fun hT0 ↦ Or.inr (hmatch (right_mem_Icc.mpr hT.le) hT0))
  have hPQ_mat := theorem1_moon hT hℓ hPC hQC
    (fun _ ↦ huC.1.toVec1) (fun _ ↦ huTC.1.toVec1)
    hPDE_uC hPDE_uTC hneu_uC hneu_uTC hdir_C hdata_C
  intro x hx
  have h00 := congrFun (congrFun (hPQ_mat x hx) 0) 0
  simp only [toScalarMatrix_apply, PC, QC, Complex.ofReal_inj] at h00
  exact h00

/-- **Corollary 3** (`\label{AXX}`, Schrödinger equation): uniqueness of the complex-valued
potential `P ∈ C¹([0, ℓ]; ℂ)` in `i ∂_t u - ∂_x^2 u + P(x) u = 0` (`N = 1`, `σ = i`) from
homogeneous Neumann data and Dirichlet observation at `x = 0` together with admissible
`H³(0, ℓ; ℂ)` initial data `a ∈ AdmissibleSetComplex hℓ` at `t = 0`. -/
theorem corollary3_axx {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {P Q : ℝ → ℂ}
    (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (hQ : ContDiffOn ℝ 1 Q (Icc 0 ℓ))
    {u uTilde : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u) (huT : IsC12On T ℓ uTilde)
    (hPDE_u : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp Complex.I T ℓ P u t x = 0)
    (hPDE_uT : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp Complex.I T ℓ Q uTilde t x = 0)
    (hneu_u : ∀ t ∈ Ioo 0 T, dx ℓ u t 0 = 0)
    (hneu_uT : ∀ t ∈ Ioo 0 T, dx ℓ uTilde t 0 = 0)
    (hdir : ∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0)
    {a : Wkp3Complex ℓ} (ha : a ∈ AdmissibleSetComplex hℓ)
    (hdata : ∀ x (hx : x ∈ Ioo 0 ℓ),
      u 0 x = wkp3ComplexRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩ ∧
      uTilde 0 x = wkp3ComplexRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩) :
    ∀ x ∈ Icc 0 ℓ, P x = Q x := by
  have hPC : IsC1MatrixOn ℓ (toScalarMatrix P) := (isC1MatrixOn_def ℓ _).mpr fun i j ↦
    hP.congr fun x _ ↦ toScalarMatrix_apply P x i j
  have hQC : IsC1MatrixOn ℓ (toScalarMatrix Q) := (isC1MatrixOn_def ℓ _).mpr fun i j ↦
    hQ.congr fun x _ ↦ toScalarMatrix_apply Q x i j
  have hPDE_uC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      evolutionOp Complex.I T ℓ (toScalarMatrix P) (toVec1 u) t x = 0 := fun _ t ht x hx ↦ by
    ext i
    rw [evolutionOp_toVec1_eq hu (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx) i]
    exact hPDE_u t ht x hx
  have hPDE_uTC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
      evolutionOp Complex.I T ℓ (toScalarMatrix Q) (toVec1 uTilde) t x = 0 :=
    fun _ t ht x hx ↦ by
      ext i
      rw [evolutionOp_toVec1_eq huT (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx) i]
      exact hPDE_uT t ht x hx
  have hneu_uC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, dx ℓ (toVec1 u) t 0 = 0 := fun _ t ht ↦ by
    rw [scalar_dx_toVec1 hℓ hu (Ioo_subset_Icc_self ht), hneu_u t ht]; rfl
  have hneu_uTC : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, dx ℓ (toVec1 uTilde) t 0 = 0 := fun _ t ht ↦ by
    rw [scalar_dx_toVec1 hℓ huT (Ioo_subset_Icc_self ht), hneu_uT t ht]; rfl
  have hdir_C : ∀ _ : Fin 1, ∀ t ∈ Ioo 0 T, toVec1 u t 0 = toVec1 uTilde t 0 := fun _ t ht ↦ by
    ext; simp [hdir t ht]
  have hu_cont : ContinuousOn (fun x ↦ u 0 x) (Icc 0 ℓ) :=
    hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨left_mem_Icc.mpr hT.le, hx⟩
  have hrep_c : ContinuousOn (fun x ↦ wkp3ComplexRep hℓ a (projIcc 0 ℓ hℓ.le x)) (Icc 0 ℓ) :=
    ((wkp3ComplexRep hℓ a).continuous.comp continuous_projIcc).continuousOn
  have ha_ne := ((mem_admissibleSetComplex_iff hℓ).mp ha).2
  have hu_eq : EqOn (fun x ↦ u 0 x)
      (fun x ↦ wkp3ComplexRep hℓ a (projIcc 0 ℓ hℓ.le x)) (Icc 0 ℓ) :=
    EqOn.of_subset_closure
      (fun x hx ↦ by
        simpa only [projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hx)] using (hdata x hx).1)
      hu_cont hrep_c Ioo_subset_Icc_self (by rw [closure_Ioo hℓ.ne])
  have hdet0 : ∀ x ∈ Icc 0 ℓ, (Matrix.of fun i (_ : Fin 1) ↦ toVec1 u 0 x i).det ≠ 0 := by
    intro x hx
    rw [det_finOne_matrix_of (fun _ ↦ toVec1 u) 0 x, toVec1_apply]
    have h1 := hu_eq hx
    simp only [projIcc_of_mem hℓ.le hx] at h1
    rw [h1]
    exact ha_ne ⟨x, hx⟩
  have heq0 : ∀ _ : Fin 1, ∀ x ∈ Ioo 0 ℓ, toVec1 u 0 x = toVec1 uTilde 0 x := fun _ x hx ↦ by
    ext; simp [(hdata x hx).1, (hdata x hx).2]
  have hPQ_mat := theorem1_moon hT hℓ hPC hQC (fun _ ↦ hu.toVec1)
    (fun _ ↦ huT.toVec1) hPDE_uC hPDE_uTC hneu_uC hneu_uTC hdir_C (Or.inl ⟨hdet0, heq0⟩)
  intro x hx
  have h00 := congrFun (congrFun (hPQ_mat x hx) 0) 0
  simpa only [toScalarMatrix_apply] using h00

/-- Specialization of `corollary3_axx` to real `H³(0, ℓ)` initial data `a ∈ AdmissibleSetReal hℓ`
embedded via `Wkp3Complex.ofReal`. -/
theorem corollary3_axx_of_real {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {P Q : ℝ → ℂ}
    (hP : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (hQ : ContDiffOn ℝ 1 Q (Icc 0 ℓ))
    {u uTilde : ℝ → ℝ → ℂ} (hu : IsC12On T ℓ u) (huT : IsC12On T ℓ uTilde)
    (hPDE_u : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp Complex.I T ℓ P u t x = 0)
    (hPDE_uT : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp Complex.I T ℓ Q uTilde t x = 0)
    (hneu_u : ∀ t ∈ Ioo 0 T, dx ℓ u t 0 = 0)
    (hneu_uT : ∀ t ∈ Ioo 0 T, dx ℓ uTilde t 0 = 0)
    (hdir : ∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0)
    {a : Wkp3Real ℓ} (ha : a ∈ AdmissibleSetReal hℓ)
    (hdata : ∀ x (hx : x ∈ Ioo 0 ℓ),
      u 0 x = (wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩ : ℂ) ∧
      uTilde 0 x = (wkp3RealRep hℓ a ⟨x, Ioo_subset_Icc_self hx⟩ : ℂ)) :
    ∀ x ∈ Icc 0 ℓ, P x = Q x :=
  corollary3_axx hT hℓ hP hQ hu huT hPDE_u hPDE_uT hneu_u hneu_uT hdir
    (ofReal_mem_admissibleSetComplex hℓ ha) fun x hx ↦ by
      rw [wkp3ComplexRep_ofReal hℓ a ⟨x, Ioo_subset_Icc_self hx⟩]
      exact hdata x hx

end MainTheorems

/-! ### 3. Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma witness_exp_real_isC12On :
    let u : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t)
    IsC12On 1 1 u ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, dt 1 u t x = -Real.exp (-t)) ∧
    (∀ t x : ℝ, dx 1 u t x = 0) ∧
    (∀ t x : ℝ, dxx 1 u t x = 0) := by
  intro u
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hexp_c : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-p.1)) :=
    Real.continuous_exp.comp continuous_fst.neg
  have hdx0 : ∀ t x : ℝ, dx 1 u t x = 0 := fun t x ↦ by
    rw [dx_def]; exact congrFun (derivWithin_const (Icc 0 1) (Real.exp (-t))) x
  have hdxx0 : ∀ t x : ℝ, dxx 1 u t x = 0 := fun t x ↦ by
    rw [dxx_def]
    exact (derivWithin_congr (fun y _ ↦ hdx0 t y) (hdx0 t x)).trans
      (congrFun (derivWithin_const (Icc 0 1) (0 : ℝ)) x)
  have hdt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, dt 1 u t x = -Real.exp (-t) :=
    fun t ht _ _ ↦ by
      rw [dt_def]
      exact (hexp_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  refine ⟨isC12On_iff.mpr ⟨hexp_c.continuousOn,
    fun _ _ t _ ↦ (hexp_d t).differentiableAt.differentiableWithinAt,
    fun _ _ ↦ differentiableOn_const _,
    fun t _ ↦ (differentiableOn_const (0 : ℝ)).congr (fun x _ ↦ hdx0 t x),
    hexp_c.neg.continuousOn.congr fun p hp ↦ hdt p.1 hp.1 p.2 hp.2,
    (continuousOn_const (c := (0 : ℝ))).congr (fun p _ ↦ hdx0 p.1 p.2),
    (continuousOn_const (c := (0 : ℝ))).congr (fun p _ ↦ hdxx0 p.1 p.2)⟩,
    hdt, hdx0, hdxx0⟩

/-- Joint non-vacuity witness for `theorem1_moon` with nonzero potentials `P = Q = 1` and
nonzero solution `u(t, x) = exp(-t)`. -/
theorem theorem1_moon_nonvacuous :
    ∃ (N : ℕ) (σ : ℂ) (T ℓ : ℝ) (_ : σ ≠ 0) (_ : 0 < T) (_ : 0 < ℓ)
      (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (_ : IsC1MatrixOn ℓ P) (_ : IsC1MatrixOn ℓ Q)
      (u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ))
      (_ : ∀ k, IsC12On T ℓ (u k)) (_ : ∀ k, IsC12On T ℓ (uTilde k)),
      P 0 ≠ 0 ∧ (∃ k : Fin N, u k 0 0 ≠ 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (uTilde k) t 0 = 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0) ∧
      (∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k 0 x i).det ≠ 0) ∧
      (∀ k, ∀ x ∈ Ioo 0 ℓ, u k 0 x = uTilde k 0 x) := by
  let P : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let uR : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t)
  let u1 : ℝ → ℝ → (Fin 1 → ℂ) := toVec1 fun t x ↦ (uR t x : ℂ)
  have hw := witness_exp_real_isC12On
  have huC := isC12On_ofReal one_pos one_pos hw.1
  have hu1 : IsC12On 1 1 u1 := huC.1.toVec1
  have hP : IsC1MatrixOn 1 P := (isC1MatrixOn_def 1 P).mpr fun _ _ ↦ contDiffOn_const
  have hPS : P = toScalarMatrix (fun _ ↦ (1 : ℂ)) := by
    ext _ a b
    simp [P, toScalarMatrix_apply, Subsingleton.elim a b]
  have hPDE1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
      evolutionOp (1 : ℂ) 1 1 P u1 t x = 0 := fun t ht x hx ↦ by
    have htI := Ioo_subset_Icc_self ht
    have hxI := Ioo_subset_Icc_self hx
    ext i
    rw [hPS, evolutionOp_toVec1_eq huC.1 htI hxI i, scalarEvolutionOp_def,
      huC.2.1 t htI x hxI, huC.2.2.2 t htI x hxI, hw.2.1 t htI x hxI, hw.2.2.2 t x]
    simp
  have hdx0 : ∀ t ∈ Ioo (0 : ℝ) 1, dx 1 u1 t 0 = 0 := fun t ht ↦ by
    have htI := Ioo_subset_Icc_self ht
    have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    ext i
    rw [congrFun (scalar_dx_toVec1 one_pos huC.1 htI) i, huC.2.2.1 t htI 0 h0, hw.2.2.1 t 0]
    simp
  refine ⟨1, 1, 1, 1, one_ne_zero, one_pos, one_pos, P, P, hP, hP, fun _ ↦ u1, fun _ ↦ u1,
    fun _ ↦ hu1, fun _ ↦ hu1, ?_, ?_, fun _ ↦ hPDE1, fun _ ↦ hPDE1, fun _ ↦ hdx0, fun _ ↦ hdx0,
    fun _ _ _ ↦ rfl, ?_, fun _ _ _ ↦ rfl⟩
  · intro h; have h0 := congrFun (congrFun h 0) 0; simp [P] at h0
  · exact ⟨0, fun h ↦ by have h0 := congrFun h 0; simp [u1, uR] at h0⟩
  · intro x _
    rw [det_finOne_matrix_of (fun _ ↦ u1) 0 x]
    simp [u1, uR]

/-- Joint non-vacuity witness for `corollary2_ax` with nonzero potentials `P = Q = 1`,
`a = 1 ∈ AdmissibleSetReal`, and `u(t, x) = exp(-t)`. -/
theorem corollary2_ax_nonvacuous :
    ∃ (T ℓ : ℝ) (_ : 0 < T) (_ : 0 < ℓ) (P Q : ℝ → ℝ)
      (_ : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (_ : ContDiffOn ℝ 1 Q (Icc 0 ℓ))
      (u uTilde : ℝ → ℝ → ℝ) (_ : IsC12On T ℓ u) (_ : IsC12On T ℓ uTilde)
      (a : Wkp3Real ℓ), a ∈ AdmissibleSetReal ‹0 < ℓ› ∧
      P 0 ≠ 0 ∧ u 0 0 ≠ 0 ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, dt T u t x - dxx ℓ u t x + P x * u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ,
        dt T uTilde t x - dxx ℓ uTilde t x + Q x * uTilde t x = 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ uTilde t 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ x (hx : x ∈ Ioo 0 ℓ),
        u 0 x = wkp3RealRep ‹0 < ℓ› a ⟨x, Ioo_subset_Icc_self hx⟩ ∧
        uTilde 0 x = wkp3RealRep ‹0 < ℓ› a ⟨x, Ioo_subset_Icc_self hx⟩) := by
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_mem_admissibleSetReal one_pos
  have hw := witness_exp_real_isC12On
  let u : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t)
  let P : ℝ → ℝ := fun _ ↦ 1
  refine ⟨1, 1, one_pos, one_pos, P, P, contDiffOn_const, contDiffOn_const, u, u, hw.1, hw.1,
    a, ha_mem, one_ne_zero, by simp [u], ?_, ?_, fun t _ ↦ hw.2.2.1 t 0,
    fun t _ ↦ hw.2.2.1 t 0, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
  · intro t ht x hx
    rw [hw.2.1 t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx), hw.2.2.2 t x]
    simp [P, u]
  · intro t ht x hx
    rw [hw.2.1 t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx), hw.2.2.2 t x]
    simp [P, u]
  · simp [u, ha_eq ⟨x, Ioo_subset_Icc_self hx⟩]

/-- Joint non-vacuity witness for `corollary3_axx` with nonzero potentials `P = Q = -1`,
`a = 1 ∈ AdmissibleSetComplex`, and `u(t, x) = exp(-i t)`. -/
theorem corollary3_axx_nonvacuous :
    ∃ (T ℓ : ℝ) (_ : 0 < T) (_ : 0 < ℓ) (P Q : ℝ → ℂ)
      (_ : ContDiffOn ℝ 1 P (Icc 0 ℓ)) (_ : ContDiffOn ℝ 1 Q (Icc 0 ℓ))
      (u uTilde : ℝ → ℝ → ℂ) (_ : IsC12On T ℓ u) (_ : IsC12On T ℓ uTilde)
      (a : Wkp3Complex ℓ), a ∈ AdmissibleSetComplex ‹0 < ℓ› ∧
      P 0 ≠ 0 ∧ u 0 0 ≠ 0 ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp Complex.I T ℓ P u t x = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, scalarEvolutionOp Complex.I T ℓ Q uTilde t x = 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ u t 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, dx ℓ uTilde t 0 = 0) ∧
      (∀ t ∈ Ioo 0 T, u t 0 = uTilde t 0) ∧
      (∀ x (hx : x ∈ Ioo 0 ℓ),
        u 0 x = wkp3ComplexRep ‹0 < ℓ› a ⟨x, Ioo_subset_Icc_self hx⟩ ∧
        uTilde 0 x = wkp3ComplexRep ‹0 < ℓ› a ⟨x, Ioo_subset_Icc_self hx⟩) := by
  obtain ⟨a_r, ha_r, ha_eq⟩ := exists_mem_admissibleSetReal one_pos
  let a := Wkp3Complex.ofReal a_r
  let u : ℝ → ℝ → ℂ := fun t _ ↦ Complex.exp (-Complex.I * (t : ℂ))
  let ut : ℝ → ℝ → ℂ := fun t _ ↦ -Complex.I * Complex.exp (-Complex.I * (t : ℂ))
  let P : ℝ → ℂ := fun _ ↦ -1
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * (τ : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := fun t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -Complex.I * (τ : ℂ)) (-Complex.I) t := by
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
        (-Complex.I)
      exact hd.congr_deriv (by simp)
    have hc := ((Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t hlin
    exact hc.congr_deriv (by simp)
  have hofReal : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hu_c : Continuous (Function.uncurry u) :=
    Complex.continuous_exp.comp (continuous_const.mul hofReal)
  have hut_c : Continuous (Function.uncurry ut) := continuous_const.mul hu_c
  have hdx0 : ∀ t x : ℝ, dx 1 u t x = 0 := fun t x ↦ by
    rw [dx_def]
    exact congrFun (derivWithin_const (Icc 0 1) (Complex.exp (-Complex.I * (t : ℂ)))) x
  have hdxx0 : ∀ t x : ℝ, dxx 1 u t x = 0 := fun t x ↦ by
    rw [dxx_def]
    exact (derivWithin_congr (fun y _ ↦ hdx0 t y) (hdx0 t x)).trans
      (congrFun (derivWithin_const (Icc 0 1) (0 : ℂ)) x)
  have hdt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, dt 1 u t x = ut t x := fun t ht _ ↦ by
    rw [dt_def]
    exact (hexp_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  have hu_c12 : IsC12On 1 1 u := isC12On_iff.mpr
    ⟨hu_c.continuousOn, fun _ _ t _ ↦ (hexp_d t).differentiableAt.differentiableWithinAt,
      fun _ _ ↦ differentiableOn_const _,
      fun t _ ↦ (differentiableOn_const (0 : ℂ)).congr (fun x _ ↦ hdx0 t x),
      hut_c.continuousOn.congr fun p hp ↦ hdt p.1 hp.1 p.2,
      (continuousOn_const (c := (0 : ℂ))).congr (fun p _ ↦ hdx0 p.1 p.2),
      (continuousOn_const (c := (0 : ℂ))).congr (fun p _ ↦ hdxx0 p.1 p.2)⟩
  have hPDE1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
      scalarEvolutionOp Complex.I 1 1 P u t x = 0 := fun t ht x _ ↦ by
    rw [scalarEvolutionOp_def, hdt t (Ioo_subset_Icc_self ht) x, hdxx0 t x]
    simp only [ut, u, P, sub_zero]
    calc Complex.I * (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) +
          (-1) * Complex.exp (-Complex.I * (t : ℂ))
        = (-(Complex.I * Complex.I) - 1) * Complex.exp (-Complex.I * (t : ℂ)) := by ring
      _ = 0 := by simp [Complex.I_mul_I]
  refine ⟨1, 1, one_pos, one_pos, P, P, contDiffOn_const, contDiffOn_const, u, u, hu_c12,
    hu_c12, a, ofReal_mem_admissibleSetComplex one_pos ha_r, by norm_num [P], by simp [u],
    hPDE1, hPDE1, fun t _ ↦ hdx0 t 0, fun t _ ↦ hdx0 t 0, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
  rw [wkp3ComplexRep_ofReal one_pos a_r ⟨x, Ioo_subset_Icc_self hx⟩,
    ha_eq ⟨x, Ioo_subset_Icc_self hx⟩]
  simp [u]

end NonVacuity

end Papers.arxiv_2407_12205
