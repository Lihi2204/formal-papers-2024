module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Glaz, "Efficient pseudometrics for
   data-driven comparisons of nonlinear dynamical systems", arXiv:2409.18681,
   https://arxiv.org/abs/2409.18681, DOI: https://doi.org/10.1007/s11071-025-11085-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.Conjugacy
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Koopman Operators, Topological Conjugacy, and Conjugacy Residuals

This module formalizes the foundational definitions and Proposition 1 of
Bryan Glaz, *Efficient pseudometrics for data-driven comparisons of nonlinear dynamical systems*
(`arXiv:2409.18681`).

## Main declarations

- `koopmanPullback`, `IsKoopmanEigenfunction`: the discrete-time Koopman pullback operator
  $\mathcal{K}(\varphi) = \varphi \circ f$ and its eigenfunctions
  $\varphi \circ f = \lambda \varphi$.
- `IsKoopmanEigenfunction.comp_conjugacy`, `isKoopmanEigenfunction_comp_conjugacy_iff`:
  invariance of Koopman eigenvalues and eigenfunctions under topological conjugacy.
- `obsSystemResidual`, `obsTrajResidual`, `eigSystemResidual`, `unitaryEigSystemResidual`,
  `eigTrajResidual`, `normEigTrajResidual`, `normEigSystemResidual`: Frobenius-norm system and
  trajectory conjugacy residuals in observable ($\Psi$) space and eigenfunction ($\Phi$) space.
- `obsSystemResidual_eq_zero_iff_eigSystemResidual_eq_zero`,
  `obsTrajResidual_eq_zero_iff_eigTrajResidual_eq_zero`: Proposition 1,
  establishing exact equivalence between $\Psi$-space and $\Phi$-space conjugacy conditions under
  $C = W_g T W_f^{-1}$.

## Source correspondence

- `metrics_paper_arxiv.tex`:
  - Eq. `\label{koop_exact}`, `\label{koop_approx_efs}` (lines 191–206)
  - Definition `\label{conj}` and Eq. `\label{eig_conj}` (lines 238–253)
  - Eqs. `\label{sys_conj}`, `\label{traj_conj}` (lines 258–265)
  - Proposition `\label{psi_vs_phi}` (`\label{sys_conj_eig}`,
    lines 269–307)
  - Eqs. `\label{r1scaled}`, `\label{r2scaled}` (lines 346–355)
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2409_18681

section KoopmanDynamics

variable {X Y : Type*}

/-- The discrete-time Koopman pullback operator $(\mathcal{K}_f \varphi)(x) = \varphi(f(x))$
acting on complex-valued observables. -/
@[expose] def koopmanPullback (f : X → X) (φ : X → ℂ) : X → ℂ :=
  φ ∘ f

@[simp]
theorem koopmanPullback_apply (f : X → X) (φ : X → ℂ) (x : X) :
    koopmanPullback f φ x = φ (f x) :=
  rfl

/-- A complex-valued observable $\varphi : X \to \mathbb{C}$ is a Koopman eigenfunction of
$f : X \to X$ with eigenvalue $\lambda \in \mathbb{C}$ if $\varphi(f(x)) = \lambda \varphi(x)$ for
all $x \in X$. -/
@[expose] def IsKoopmanEigenfunction (f : X → X) (lam : ℂ) (φ : X → ℂ) : Prop :=
  ∀ x : X, φ (f x) = lam * φ x

@[simp]
theorem isKoopmanEigenfunction_iff {f : X → X} {lam : ℂ} {φ : X → ℂ} :
    IsKoopmanEigenfunction f lam φ ↔ ∀ x : X, φ (f x) = lam * φ x :=
  Iff.rfl

theorem IsKoopmanEigenfunction.iterate {f : X → X} {lam : ℂ} {φ : X → ℂ}
    (hφ : IsKoopmanEigenfunction f lam φ) (n : ℕ) (x : X) :
    φ (f^[n] x) = lam ^ n * φ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hφ, ih, pow_succ', mul_assoc]

theorem IsKoopmanEigenfunction.smul {f : X → X} {lam : ℂ} {φ : X → ℂ}
    (hφ : IsKoopmanEigenfunction f lam φ) (c : ℂ) :
    IsKoopmanEigenfunction f lam (fun x ↦ c * φ x) := by
  intro x
  dsimp only
  rw [hφ x]
  ring

theorem IsKoopmanEigenfunction.comp_conjugacy [TopologicalSpace X] [TopologicalSpace Y]
    {h : X ≃ₜ Y} {f : X → X} {g : Y → Y} {lam : ℂ} {φ : Y → ℂ}
    (hh : h.IsTopologicalConjugacy f g) (hφ : IsKoopmanEigenfunction g lam φ) :
    IsKoopmanEigenfunction f lam (φ ∘ h) := by
  intro x
  simp only [Function.comp_apply, hh.eq x, hφ (h x)]

theorem isKoopmanEigenfunction_comp_conjugacy_iff [TopologicalSpace X] [TopologicalSpace Y]
    {h : X ≃ₜ Y} {f : X → X} {g : Y → Y} {lam : ℂ} {φ : Y → ℂ}
    (hh : h.IsTopologicalConjugacy f g) :
    IsKoopmanEigenfunction f lam (φ ∘ h) ↔ IsKoopmanEigenfunction g lam φ := by
  refine ⟨fun hcomp ↦ ?_, fun hφ ↦ hφ.comp_conjugacy hh⟩
  intro y
  have hx := hcomp (h.symm y)
  simp only [Function.comp_apply, hh.eq (h.symm y), Homeomorph.apply_symm_apply] at hx
  exact hx

end KoopmanDynamics

section MatrixResiduals

section TrajResiduals

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Observable-space trajectory conjugacy residual $\|\Psi_g - T \Psi_f\|_F$. -/
@[expose] noncomputable def obsTrajResidual (Ψ_f Ψ_g : Matrix ι κ ℂ) (T : Matrix ι ι ℂ) : ℝ :=
  ‖Ψ_g - T * Ψ_f‖

theorem obsTrajResidual_def (Ψ_f Ψ_g : Matrix ι κ ℂ) (T : Matrix ι ι ℂ) :
    obsTrajResidual Ψ_f Ψ_g T = ‖Ψ_g - T * Ψ_f‖ :=
  rfl

/-- Eigenfunction-space trajectory conjugacy residual $r_1(C) = \|\Phi_g - C \Phi_f\|_F$. -/
@[expose] noncomputable def eigTrajResidual (Φ_f Φ_g : Matrix ι κ ℂ) (C : Matrix ι ι ℂ) : ℝ :=
  ‖Φ_g - C * Φ_f‖

theorem eigTrajResidual_def (Φ_f Φ_g : Matrix ι κ ℂ) (C : Matrix ι ι ℂ) :
    eigTrajResidual Φ_f Φ_g C = ‖Φ_g - C * Φ_f‖ :=
  rfl

/-- Reference-normalized trajectory residual
$\|\Phi_g - C \Phi_f\|_F / \|\Phi_{\mathrm{ref}}\|_F$. -/
@[expose] noncomputable def normEigTrajResidual (Φ_ref Φ_f Φ_g : Matrix ι κ ℂ)
    (C : Matrix ι ι ℂ) : ℝ :=
  eigTrajResidual Φ_f Φ_g C / ‖Φ_ref‖

theorem normEigTrajResidual_def (Φ_ref Φ_f Φ_g : Matrix ι κ ℂ) (C : Matrix ι ι ℂ) :
    normEigTrajResidual Φ_ref Φ_f Φ_g C = eigTrajResidual Φ_f Φ_g C / ‖Φ_ref‖ :=
  rfl

end TrajResiduals

section SystemResiduals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Observable-space system conjugacy residual $\|K_f - T^{-1} K_g T\|_F$. -/
@[expose] noncomputable def obsSystemResidual (K_f K_g T : Matrix ι ι ℂ) : ℝ :=
  ‖K_f - T⁻¹ * K_g * T‖

theorem obsSystemResidual_def (K_f K_g T : Matrix ι ι ℂ) :
    obsSystemResidual K_f K_g T = ‖K_f - T⁻¹ * K_g * T‖ :=
  rfl

/-- Eigenfunction-space system conjugacy residual $\|\Lambda_f - C^{-1} \Lambda_g C\|_F$. -/
@[expose] noncomputable def eigSystemResidual (Λ_f Λ_g C : Matrix ι ι ℂ) : ℝ :=
  ‖Λ_f - C⁻¹ * Λ_g * C‖

theorem eigSystemResidual_def (Λ_f Λ_g C : Matrix ι ι ℂ) :
    eigSystemResidual Λ_f Λ_g C = ‖Λ_f - C⁻¹ * Λ_g * C‖ :=
  rfl

/-- Unitary eigenfunction-space system residual $r_2(C) = \|\Lambda_f - C^* \Lambda_g C\|_F$
for $C \in U(N_\Psi)$. -/
@[expose] noncomputable def unitaryEigSystemResidual (Λ_f Λ_g : Matrix ι ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) : ℝ :=
  ‖Λ_f - (C : Matrix ι ι ℂ)ᴴ * Λ_g * C‖

theorem unitaryEigSystemResidual_def (Λ_f Λ_g : Matrix ι ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    unitaryEigSystemResidual Λ_f Λ_g C = ‖Λ_f - (C : Matrix ι ι ℂ)ᴴ * Λ_g * C‖ :=
  rfl

/-- For any unitary matrix $C \in U(N_\Psi)$, the unitary system residual agrees with
`eigSystemResidual`. -/
theorem unitaryEigSystemResidual_eq_eigSystemResidual (Λ_f Λ_g : Matrix ι ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    unitaryEigSystemResidual Λ_f Λ_g C = eigSystemResidual Λ_f Λ_g C := by
  have hCinv : (C : Matrix ι ι ℂ)⁻¹ = (C : Matrix ι ι ℂ)ᴴ := by
    have hmul : (C : Matrix ι ι ℂ)ᴴ * (C : Matrix ι ι ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self C
    exact Matrix.inv_eq_left_inv hmul
  rw [unitaryEigSystemResidual_def, eigSystemResidual_def, hCinv]

/-- Reference-normalized system residual
$\|\Lambda_f - C^* \Lambda_g C\|_F / \|\Lambda_{\mathrm{ref}}\|_F$. -/
@[expose] noncomputable def normEigSystemResidual (Λ_ref Λ_f Λ_g : Matrix ι ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) : ℝ :=
  unitaryEigSystemResidual Λ_f Λ_g C / ‖Λ_ref‖

theorem normEigSystemResidual_def (Λ_ref Λ_f Λ_g : Matrix ι ι ℂ)
    (C : Matrix.unitaryGroup ι ℂ) :
    normEigSystemResidual Λ_ref Λ_f Λ_g C = unitaryEigSystemResidual Λ_f Λ_g C / ‖Λ_ref‖ :=
  rfl

/-- Algebraic similarity identity linking observable-space and eigenfunction-space system
differences: if $K_f = W_f^{-1} \Lambda_f W_f$,
$K_g = W_g^{-1} \Lambda_g W_g$, and $C = W_g T W_f^{-1}$ with $W_f, W_g, T$ invertible, then
$K_f - T^{-1} K_g T = W_f^{-1} (\Lambda_f - C^{-1} \Lambda_g C) W_f$. -/
theorem obsSystemDiff_eq_conj_eigSystemDiff
    {K_f K_g W_f W_g Λ_f Λ_g T : Matrix ι ι ℂ}
    (hKf : K_f = W_f⁻¹ * Λ_f * W_f) (hKg : K_g = W_g⁻¹ * Λ_g * W_g)
    (hWf : IsUnit W_f) (hWg : IsUnit W_g) (hT : IsUnit T) :
    K_f - T⁻¹ * K_g * T =
      W_f⁻¹ * (Λ_f - (W_g * T * W_f⁻¹)⁻¹ * Λ_g * (W_g * T * W_f⁻¹)) * W_f := by
  have hWf_mul : W_f * W_f⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W_f ((Matrix.isUnit_iff_isUnit_det _).mp hWf)
  have hWf_inv_mul : W_f⁻¹ * W_f = 1 :=
    Matrix.nonsing_inv_mul W_f ((Matrix.isUnit_iff_isUnit_det _).mp hWf)
  have hWg_inv_mul : W_g⁻¹ * W_g = 1 :=
    Matrix.nonsing_inv_mul W_g ((Matrix.isUnit_iff_isUnit_det _).mp hWg)
  have hT_inv_mul : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  set C := W_g * T * W_f⁻¹
  have hC_inv : C⁻¹ = W_f * T⁻¹ * W_g⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc (W_f * T⁻¹ * W_g⁻¹) * (W_g * T * W_f⁻¹)
        = W_f * T⁻¹ * (W_g⁻¹ * W_g) * T * W_f⁻¹ := by simp only [Matrix.mul_assoc]
      _ = W_f * (T⁻¹ * T) * W_f⁻¹ := by simp only [hWg_inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by simp only [hT_inv_mul, Matrix.mul_one, hWf_mul]
  rw [hC_inv, hKf, hKg, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  calc T⁻¹ * (W_g⁻¹ * Λ_g * W_g) * T
      = (W_f⁻¹ * W_f) * T⁻¹ * W_g⁻¹ * Λ_g * W_g * T * (W_f⁻¹ * W_f) := by
        simp only [hWf_inv_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = W_f⁻¹ * (W_f * T⁻¹ * W_g⁻¹ * Λ_g * (W_g * T * W_f⁻¹)) * W_f := by
        simp only [Matrix.mul_assoc]

/-- **Proposition 1, Part 1**: for diagonalizable
Koopman operators $K_{f,g} = W_{f,g}^{-1} \Lambda_{f,g} W_{f,g}$ and invertible $T$ with
$C = W_g T W_f^{-1}$, the observable-space system residual vanishes if and only if the
eigenfunction-space system residual vanishes. -/
theorem obsSystemResidual_eq_zero_iff_eigSystemResidual_eq_zero
    {K_f K_g W_f W_g Λ_f Λ_g T : Matrix ι ι ℂ}
    (hKf : K_f = W_f⁻¹ * Λ_f * W_f) (hKg : K_g = W_g⁻¹ * Λ_g * W_g)
    (hWf : IsUnit W_f) (hWg : IsUnit W_g) (hT : IsUnit T) :
    obsSystemResidual K_f K_g T = 0 ↔
      eigSystemResidual Λ_f Λ_g (W_g * T * W_f⁻¹) = 0 := by
  rw [obsSystemResidual_def, eigSystemResidual_def, norm_eq_zero, norm_eq_zero,
    obsSystemDiff_eq_conj_eigSystemDiff hKf hKg hWf hWg hT]
  have hWf_mul : W_f * W_f⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W_f ((Matrix.isUnit_iff_isUnit_det _).mp hWf)
  set D := Λ_f - (W_g * T * W_f⁻¹)⁻¹ * Λ_g * (W_g * T * W_f⁻¹)
  constructor
  · intro h
    calc D = (W_f * W_f⁻¹) * D * (W_f * W_f⁻¹) := by
          rw [hWf_mul, Matrix.one_mul, Matrix.mul_one]
      _ = W_f * (W_f⁻¹ * D * W_f) * W_f⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Algebraic identity linking observable-space and eigenfunction-space trajectory differences:
under $\Phi_f = W_f \Psi_f$, $\Phi_g = W_g \Psi_g$, and
$C = W_g T W_f^{-1}$ with $W_f, W_g$ invertible,
$\Psi_g - T \Psi_f = W_g^{-1} (\Phi_g - C \Phi_f)$. -/
theorem obsTrajDiff_eq_conj_eigTrajDiff
    {κ : Type*}
    {W_f W_g T : Matrix ι ι ℂ} {Ψ_f Ψ_g Φ_f Φ_g : Matrix ι κ ℂ}
    (hΦf : Φ_f = W_f * Ψ_f) (hΦg : Φ_g = W_g * Ψ_g)
    (hWf : IsUnit W_f) (hWg : IsUnit W_g) :
    Ψ_g - T * Ψ_f = W_g⁻¹ * (Φ_g - (W_g * T * W_f⁻¹) * Φ_f) := by
  have hWf_inv_mul : W_f⁻¹ * W_f = 1 :=
    Matrix.nonsing_inv_mul W_f ((Matrix.isUnit_iff_isUnit_det _).mp hWf)
  have hWg_inv_mul : W_g⁻¹ * W_g = 1 :=
    Matrix.nonsing_inv_mul W_g ((Matrix.isUnit_iff_isUnit_det _).mp hWg)
  rw [hΦf, hΦg, Matrix.mul_sub]
  congr 1
  · rw [← Matrix.mul_assoc, hWg_inv_mul, Matrix.one_mul]
  · calc T * Ψ_f = (W_g⁻¹ * W_g) * T * (W_f⁻¹ * W_f) * Ψ_f := by
          rw [hWg_inv_mul, hWf_inv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = W_g⁻¹ * (W_g * T * W_f⁻¹ * (W_f * Ψ_f)) := by simp only [Matrix.mul_assoc]

/-- **Proposition 1, Part 2**: under
$\Phi_{f,g} = W_{f,g} \Psi_{f,g}$ with $W_f, W_g$ invertible and $C = W_g T W_f^{-1}$, the
observable-space trajectory residual vanishes if and only if the eigenfunction-space trajectory
residual vanishes. -/
theorem obsTrajResidual_eq_zero_iff_eigTrajResidual_eq_zero
    {κ : Type*} [Fintype κ]
    {W_f W_g T : Matrix ι ι ℂ} {Ψ_f Ψ_g Φ_f Φ_g : Matrix ι κ ℂ}
    (hΦf : Φ_f = W_f * Ψ_f) (hΦg : Φ_g = W_g * Ψ_g)
    (hWf : IsUnit W_f) (hWg : IsUnit W_g) :
    obsTrajResidual Ψ_f Ψ_g T = 0 ↔
      eigTrajResidual Φ_f Φ_g (W_g * T * W_f⁻¹) = 0 := by
  rw [obsTrajResidual_def, eigTrajResidual_def, norm_eq_zero, norm_eq_zero,
    obsTrajDiff_eq_conj_eigTrajDiff hΦf hΦg hWf hWg]
  have hWg_mul : W_g * W_g⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W_g ((Matrix.isUnit_iff_isUnit_det _).mp hWg)
  set D := Φ_g - (W_g * T * W_f⁻¹) * Φ_f
  constructor
  · intro h
    calc D = (W_g * W_g⁻¹) * D := by rw [hWg_mul, Matrix.one_mul]
      _ = W_g * (W_g⁻¹ * D) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  · intro h
    rw [h, Matrix.mul_zero]

end SystemResiduals

end MatrixResiduals

end Papers.arxiv_2409_18681
