module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Igor Kliakhandler, Alexander
   Kurganov, "On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic
   Systems of Conservation Laws", arXiv:2405.04214 (v1), https://arxiv.org/abs/2405.04214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04214.ViscousSaintVenant

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Stability Conjectures, Counterexamples, and Algebraic Perturbation Criteria

This module formalizes under standard Lean axioms Section 5 (`\label{con51}` and `\label{con53}`)
of Chu, Kliakhandler, and Kurganov (`arXiv:2405.04214v1`):

* `Conjecture51` (`\label{con51}`): the conjecture that strict 1-D modal stability of all four
  axis-paired operators $\Omega_1(k) = -ikA - k^2 C$, $\Omega_2(k) = -ikA - k^2 D$,
  $\Omega_3(k) = -ikB - k^2 C$, and $\Omega_4(k) = -ikB - k^2 D$ implies 2-D modal stability of
  $\bm u_t + A\bm u_x + B\bm u_y = C\bm u_{xx} + D\bm u_{yy}$.
* Proof of `Conjecture51` for $N \le 1$ and for diagonal systems (`conjecture51_zero`,
  `conjecture51_one`, `conjecture51_of_diagonal`), together with a formal disproof
  `not_conjecture51_three : ¬ Conjecture51 3` using the authors' Section 3 shallow-water
  matrices ($g = 10, h_0 = 1, \varepsilon = 1, \Delta = 5$), where all four axis-paired 1-D
  operators are strictly modally stable while oblique modes at $\gamma = 1/2$ are unstable.
* `Conjecture53` (`\label{con53}`): the paper's verbatim algebraic 1-D stability conjecture
  stated with $\lambda_{\ell,1} < 0$, its formal disproof for every $N \ge 1$
  (`not_conjecture53_of_pos`, via $C = I_N$ where $\lambda_{\ell,1} = 1 > 0$), the sign-corrected
  formulation `Conjecture53Corrected` ($\lambda_{\ell,1} > 0$), and the unconditional necessity
  theorem `isStrictlyModallyStable1D_imp_nonneg_firstOrderEigenvalueShift`
  ($\lambda_{\ell,1} \ge 0$).

## Main declarations

* `Papers.«arxiv-2405.04214».Conjecture51`, `Papers.«arxiv-2405.04214».Conjecture51Strict`,
  `Papers.«arxiv-2405.04214».not_conjecture51_three`,
  `Papers.«arxiv-2405.04214».conjecture51_one`,
  `Papers.«arxiv-2405.04214».conjecture51_of_diagonal`:
  Conjecture 5.1, its diagonal/$N \le 1$ positive cases, and its $N = 3$ counterexample.
* `Papers.«arxiv-2405.04214».Conjecture53`, `Papers.«arxiv-2405.04214».not_conjecture53_of_pos`,
  `Papers.«arxiv-2405.04214».Conjecture53Corrected`,
  `Papers.«arxiv-2405.04214».isStrictlyModallyStable1D_imp_nonneg_firstOrderEigenvalueShift`,
  `Papers.«arxiv-2405.04214».conjecture53Corrected_of_diagonal`:
  verbatim Conjecture 5.3, its disproof due to the $(-ik)^2 = -k^2$ sign slip, and the
  sign-corrected conjecture with proved necessity and diagonal/$N \le 1$ cases.

## Source correspondence

* Section 5, Conjecture 5.1 and Remark (`\label{con51}`, `Chu_Kliakhandler_Kurganov_Final.tex`,
  lines 456--468): `Conjecture51`, `Conjecture51Strict`, `not_conjecture51_three`,
  `conjecture51_one`, `conjecture51_of_diagonal`.
* Section 5, Conjecture 5.3 (`\label{con53}`, `Chu_Kliakhandler_Kurganov_Final.tex`,
  lines 524--534): `Conjecture53`, `not_conjecture53_of_pos`, `Conjecture53Corrected`,
  `isStrictlyModallyStable1D_imp_nonneg_firstOrderEigenvalueShift`,
  `conjecture53Corrected_of_diagonal`.

## Formalization notes

* Section 5, Conjecture 5.1 (`\label{con51}`, lines 461--464 of `arXiv:2405.04214v1`): testing
  only the four axis-paired operators $\Omega_1(k) = -ikA - k^2 C$, $\Omega_2(k) = -ikA - k^2 D$,
  $\Omega_3(k) = -ikB - k^2 C$, and $\Omega_4(k) = -ikB - k^2 D$ does not imply 2-D modal
  stability; the paper's own Section 3 example ($g = 10, h_0 = 1, \varepsilon = 1, \Delta = 5$)
  satisfies strict 1-D modal stability for all four operators $\Omega_1, \Omega_2, \Omega_3,
  \Omega_4$ while being unstable in the oblique direction $\gamma = 1/2$ (`not_conjecture51_three`).
* Section 5, Conjecture 5.3 (`\label{con53}`, lines 525--532 of `arXiv:2405.04214v1`): because
  $\Omega(k) = (-ik)(A + (-ik)C)$ expands for small $k$ as
  $\omega_\ell(k) = -i\lambda_\ell k - \lambda_{\ell,1} k^2 + o(k^2)$ (since $(-i)^2 = -1$),
  1-D modal stability corresponds to $\lambda_{\ell,1} > 0$ (`Conjecture53Corrected`) rather than
  $\lambda_{\ell,1} < 0$; for $A = \mathrm{diag}(0, \dots, N-1)$ and $C = I_N$ ($N \ge 1$),
  $\Omega(k)$ is strictly modally stable while $\lambda_{\ell,1} = 1 > 0$
  (`not_conjecture53_of_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2405_04214

open Asymptotics Filter Matrix Polynomial

/-! ### 1. Conjecture 5.1 (`\label{con51}`) -/

section Conjecture51Section

/-- Conjecture 5.1 (`\label{con51}` in `arXiv:2405.04214v1`): if all four axis-paired 1-D
stability operators $\Omega_1(k) = -ikA - k^2 C$, $\Omega_2(k) = -ikA - k^2 D$,
$\Omega_3(k) = -ikB - k^2 C$, and $\Omega_4(k) = -ikB - k^2 D$ have eigenvalues with strictly
negative real part for every $k \ne 0$, then the 2-D convection-diffusion system `(1.2)` is
modally stable. -/
def Conjecture51 (N : ℕ) : Prop :=
  ∀ (A B C D : Matrix (Fin N) (Fin N) ℝ),
    IsStrictlyModallyStable1D A C →
    IsStrictlyModallyStable1D A D →
    IsStrictlyModallyStable1D B C →
    IsStrictlyModallyStable1D B D →
    IsModallyStable2D A B C D

/-- Strict variant of Conjecture 5.1 concluding `IsStrictlyModallyStable2D A B C D`. -/
def Conjecture51Strict (N : ℕ) : Prop :=
  ∀ (A B C D : Matrix (Fin N) (Fin N) ℝ),
    IsStrictlyModallyStable1D A C →
    IsStrictlyModallyStable1D A D →
    IsStrictlyModallyStable1D B C →
    IsStrictlyModallyStable1D B D →
    IsStrictlyModallyStable2D A B C D

theorem Conjecture51Strict.conjecture51 {N : ℕ} (h : Conjecture51Strict N) : Conjecture51 N :=
  fun A B C D h1 h2 h3 h4 ↦ (h A B C D h1 h2 h3 h4).isModallyStable2D

/-- For $N = 0$, `Conjecture51Strict 0` (and hence `Conjecture51 0`) holds vacuously. -/
theorem conjecture51Strict_zero : Conjecture51Strict 0 := by
  intro A B C D _ _ _ _ kx ky _ ω hω
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hω
  have hdet : (Matrix.scalar (Fin 0) ω - stabilityOp2D A B C D kx ky).det = 1 :=
    Matrix.det_isEmpty
  rw [hdet] at hω
  exact absurd hω one_ne_zero

theorem conjecture51_zero : Conjecture51 0 := conjecture51Strict_zero.conjecture51

private lemma matrix_fin_one_eq_diagonal {R : Type*} [Zero R] (M : Matrix (Fin 1) (Fin 1) R) :
    M = Matrix.diagonal (fun i ↦ M i i) := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- For scalar ($N = 1$) systems, `Conjecture51Strict 1` (and hence `Conjecture51 1`) holds
unconditionally. -/
theorem conjecture51Strict_one : Conjecture51Strict 1 := by
  intro A B C D hAC _ _ hBD
  have hC_pos : ∀ i : Fin 1, 0 < C i i := fun i ↦ by
    have h1 := hAC 1 one_ne_zero (-(Complex.I * 1 * A i i) - (1 : ℂ) ^ 2 * C i i) ?_
    · have hre : (-(Complex.I * (1 : ℂ) * (A i i : ℂ)) - (1 : ℂ) ^ 2 * (C i i : ℂ)).re =
          -(C i i) := by simp
      rw [hre] at h1; linarith
    · rw [matrix_fin_one_eq_diagonal A, matrix_fin_one_eq_diagonal C]
      have hdiag : stabilityOp1D (Matrix.diagonal fun j ↦ A j j)
          (Matrix.diagonal fun j ↦ C j j) 1 =
          Matrix.diagonal fun j ↦ -(Complex.I * 1 * A j j) - (1 : ℂ) ^ 2 * C j j := by
        ext r s; fin_cases r; fin_cases s; simp [stabilityOp1D_apply]
      rw [hdiag, spectrum_diagonal]; exact ⟨i, by simp⟩
  have hD_pos : ∀ i : Fin 1, 0 < D i i := fun i ↦ by
    have h1 := hBD 1 one_ne_zero (-(Complex.I * 1 * B i i) - (1 : ℂ) ^ 2 * D i i) ?_
    · have hre : (-(Complex.I * (1 : ℂ) * (B i i : ℂ)) - (1 : ℂ) ^ 2 * (D i i : ℂ)).re =
          -(D i i) := by simp
      rw [hre] at h1; linarith
    · rw [matrix_fin_one_eq_diagonal B, matrix_fin_one_eq_diagonal D]
      have hdiag : stabilityOp1D (Matrix.diagonal fun j ↦ B j j)
          (Matrix.diagonal fun j ↦ D j j) 1 =
          Matrix.diagonal fun j ↦ -(Complex.I * 1 * B j j) - (1 : ℂ) ^ 2 * D j j := by
        ext r s; fin_cases r; fin_cases s; simp [stabilityOp1D_apply]
      rw [hdiag, spectrum_diagonal]; exact ⟨i, by simp⟩
  rw [matrix_fin_one_eq_diagonal A, matrix_fin_one_eq_diagonal B,
    matrix_fin_one_eq_diagonal C, matrix_fin_one_eq_diagonal D]
  exact isStrictlyModallyStable2D_diagonal _ _ _ _ hC_pos hD_pos

theorem conjecture51_one : Conjecture51 1 := conjecture51Strict_one.conjecture51

/-- Diagonal systems satisfy the conclusion of `Conjecture51Strict` whenever the diagonal entries
of $C$ and $D$ are strictly positive. -/
theorem conjecture51Strict_of_diagonal {N : ℕ} (a b c d : Fin N → ℝ)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) :
    IsStrictlyModallyStable2D (Matrix.diagonal a) (Matrix.diagonal b)
      (Matrix.diagonal c) (Matrix.diagonal d) :=
  isStrictlyModallyStable2D_diagonal a b c d hc hd

/-- **Disproof of Conjecture 5.1 for $N = 3$**: for the Section 3 linearized shallow-water
system with $g = 10, h_0 = 1, \varepsilon = 1, \Delta = 5$, all four axis-paired 1-D stability
operators $\Omega_1, \Omega_2, \Omega_3, \Omega_4$ are strictly modally stable, yet 2-D modal
stability fails along oblique directions. -/
theorem not_conjecture51_three : ¬ Conjecture51 3 := by
  intro hconj
  exact not_isModallyStable2D_saintVenant_eps_one
    (hconj (saintVenantMatrixA 10 1) (saintVenantMatrixB 10 1) (viscousC 1) (viscousD 1 5)
      (isStrictlyModallyStable1D_saintVenant_x (by norm_num) (by norm_num))
      (isStrictlyModallyStable1D_saintVenant_x_viscousD (by norm_num) (by norm_num) 5)
      (isStrictlyModallyStable1D_saintVenant_y_viscousC (by norm_num) (by norm_num))
      (isStrictlyModallyStable1D_saintVenant_y (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)))

theorem not_conjecture51Strict_three : ¬ Conjecture51Strict 3 :=
  fun h ↦ not_conjecture51_three h.conjecture51

end Conjecture51Section

/-! ### 2. Conjecture 5.3 (`\label{con53}`), Sign Erratum, and Algebraic Perturbation Criterion -/

section Conjecture53Section

/-- Verbatim Conjecture 5.3 (`\label{con53}` in `arXiv:2405.04214v1`): for a matrix $A$ with
distinct real eigenvalues and $C$ with positive real eigenvalues, $\Omega(k) = -ikA - k^2 C$ is
strictly modally stable for all $k \ne 0$ if and only if $\lambda_{\ell,1} < 0$ for every root
$\lambda_\ell$ of $A.\mathrm{charpoly}$. -/
def Conjecture53 (N : ℕ) : Prop :=
  ∀ (A C : Matrix (Fin N) (Fin N) ℝ),
    HasDistinctRealEigenvalues A →
    HasPositiveRealEigenvalues C →
    (IsStrictlyModallyStable1D A C ↔
      ∀ μ : ℝ, A.charpoly.IsRoot μ → firstOrderEigenvalueShift A C μ < 0)

/-- Sign-corrected Conjecture 5.3: accounting for $(-ik)^2 = -k^2$ in
$\omega_\ell(k) = -i\lambda_\ell k - \lambda_{\ell,1} k^2 + o(k^2)$, 1-D strict modal stability
corresponds to $\lambda_{\ell,1} > 0$ for every simple eigenvalue $\lambda_\ell$ of $A$. -/
def Conjecture53Corrected (N : ℕ) : Prop :=
  ∀ (A C : Matrix (Fin N) (Fin N) ℝ),
    HasDistinctRealEigenvalues A →
    HasPositiveRealEigenvalues C →
    (IsStrictlyModallyStable1D A C ↔
      ∀ μ : ℝ, A.charpoly.IsRoot μ → 0 < firstOrderEigenvalueShift A C μ)

/-- **Disproof of verbatim `Conjecture53 N` for every $N \ge 1$**: taking $A = \mathrm{diag}(0,
1, \dots, N-1)$ and $C = I_N$, $A$ has distinct real eigenvalues, $C$ has positive real
eigenvalues, and $\Omega(k) = -ikA - k^2 I_N$ is strictly modally stable, yet
$\lambda_{0,1} = 1 > 0$. -/
theorem not_conjecture53_of_pos {N : ℕ} (hN : 0 < N) : ¬ Conjecture53 N := by
  intro hconj
  let a : Fin N → ℝ := fun i ↦ (i.val : ℝ)
  have ha_inj : Function.Injective a := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hA : HasDistinctRealEigenvalues (Matrix.diagonal a) :=
    (hasDistinctRealEigenvalues_diagonal_iff a).mpr ha_inj
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal (fun _ ↦ 1) :=
    (Matrix.diagonal_one (α := ℝ) (n := Fin N)).symm
  have hC : HasPositiveRealEigenvalues (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [h1, hasPositiveRealEigenvalues_diagonal_iff]; intro _; norm_num
  have hstab : IsStrictlyModallyStable1D (Matrix.diagonal a) (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [h1]; exact isStrictlyModallyStable1D_diagonal a (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  let i₀ : Fin N := ⟨0, hN⟩
  have hroot : (Matrix.diagonal a).charpoly.IsRoot (a i₀) := by
    rw [Polynomial.IsRoot.def, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  have hsep : (Polynomial.derivative (Matrix.diagonal a).charpoly).eval (a i₀) ≠ 0 :=
    eval_derivative_charpoly_ne_zero_of_separable hA.2 hroot
  have hlt := ((hconj (Matrix.diagonal a) 1 hA hC).mp hstab) (a i₀) hroot
  rw [firstOrderEigenvalueShift_one_right hsep hroot] at hlt
  linarith

/-- Explicit $2 \times 2$ counterexample refuting verbatim `Conjecture53 2`. -/
theorem not_conjecture53_two : ¬ Conjecture53 2 :=
  not_conjecture53_of_pos (by norm_num)

/-- **Unconditional necessity direction of `Conjecture53Corrected`**: if $A$ has distinct real
eigenvalues and $\Omega(k) = -ikA - k^2 C$ is strictly modally stable for all $k \ne 0$, then
every simple eigenvalue $\mu$ of $A$ satisfies $\lambda_{\ell,1}(A, C, \mu) \ge 0$. -/
theorem isStrictlyModallyStable1D_imp_nonneg_firstOrderEigenvalueShift {N : ℕ}
    {A C : Matrix (Fin N) (Fin N) ℝ} (hA : HasDistinctRealEigenvalues A)
    (hstab : IsStrictlyModallyStable1D A C) {μ : ℝ} (hroot : A.charpoly.IsRoot μ) :
    0 ≤ firstOrderEigenvalueShift A C μ := by
  by_contra hneg
  push Not at hneg
  have hsep : (Polynomial.derivative A.charpoly).eval μ ≠ 0 :=
    eval_derivative_charpoly_ne_zero_of_separable hA.2 hroot
  obtain ⟨ω_branch, k₀, hk₀, _, hspec, _, htend⟩ :=
    exists_long_wavelength_dispersion_branch A C hroot hsep
  have hev := (tendsto_order.mp htend).1 0 (neg_pos.mpr hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let k : ℝ := min (k₀ / 2) (δ / 2)
  have hk_pos : 0 < k := lt_min (half_pos hk₀) (half_pos hδ_pos)
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hk_lt_k0 : |k| < k₀ := by
    rw [abs_of_pos hk_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hk₀)
  have hk_lt_δ : dist k 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hk_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hre_div_pos : 0 < (ω_branch k).re / k ^ 2 := hδ hk_lt_δ hk_ne
  have hre_pos : 0 < (ω_branch k).re :=
    (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hk_ne)).mp hre_div_pos
  have hmem : ω_branch k ∈ spectrum ℂ (stabilityOp1D A C k) := by
    rw [stabilityOp1D_def]; exact hspec k hk_lt_k0
  exact not_lt.mpr (hstab k hk_ne (ω_branch k) hmem).le hre_pos

/-- `Conjecture53Corrected` holds unconditionally for all diagonal matrices $A = \mathrm{diag}(a)$
and $C = \mathrm{diag}(c)$ with distinct diagonal entries in $A$ and positive entries in $C$. -/
theorem conjecture53Corrected_of_diagonal {N : ℕ} (a c : Fin N → ℝ)
    (ha : Function.Injective a) (hc : ∀ i, 0 < c i) :
    IsStrictlyModallyStable1D (Matrix.diagonal a) (Matrix.diagonal c) ↔
      ∀ μ : ℝ, (Matrix.diagonal a).charpoly.IsRoot μ →
        0 < firstOrderEigenvalueShift (Matrix.diagonal a) (Matrix.diagonal c) μ := by
  refine ⟨fun _ μ hroot ↦ ?_, fun _ ↦ isStrictlyModallyStable1D_diagonal a c hc⟩
  rw [Polynomial.IsRoot.def, Matrix.charpoly_diagonal, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hroot
  rcases hroot with ⟨ℓ, _, hℓ⟩
  have hμ : μ = a ℓ := sub_eq_zero.mp (by simpa using hℓ)
  rw [hμ, firstOrderEigenvalueShift_diagonal ha, Matrix.diagonal_apply_eq]
  exact hc ℓ

/-- `Conjecture53Corrected 0` holds vacuously. -/
theorem conjecture53Corrected_zero : Conjecture53Corrected 0 := by
  intro A C _ _
  refine ⟨fun _ μ hroot ↦ ?_, fun _ k hk ω hω ↦ ?_⟩
  · rw [Polynomial.IsRoot.def, Matrix.charpoly_isEmpty] at hroot; simp at hroot
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
      Matrix.det_isEmpty] at hω
    exact absurd hω one_ne_zero

/-- `Conjecture53Corrected 1` holds unconditionally for all $1 \times 1$ real matrices. -/
theorem conjecture53Corrected_one : Conjecture53Corrected 1 := by
  intro A C hA hC
  rw [matrix_fin_one_eq_diagonal A] at hA ⊢
  rw [matrix_fin_one_eq_diagonal C] at hC ⊢
  have ha : Function.Injective (fun i : Fin 1 ↦ A i i) :=
    (hasDistinctRealEigenvalues_diagonal_iff _).mp hA
  have hc : ∀ i : Fin 1, 0 < C i i :=
    (hasPositiveRealEigenvalues_diagonal_iff _).mp hC
  exact conjecture53Corrected_of_diagonal _ _ ha hc

end Conjecture53Section

end Papers.arxiv_2405_04214
