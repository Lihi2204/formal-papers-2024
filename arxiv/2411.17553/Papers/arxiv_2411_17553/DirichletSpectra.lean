module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SturmLiouville.IntervalSpectrum
public import Papers.arxiv_2411_17553.HomogeneousOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Dirichlet Identifiability Spectra and Drift Constraints

This module formalizes the one-dimensional homogeneous Dirichlet boundary-value analysis for
linear-in-parameter reaction--advection--diffusion equations on the unified domain
`openInterval1D ℓ` under standard Lean axioms:

1. **Introductory reaction--diffusion non-identifiability**: `introRDSol`,
   `isLinearParabolicSol_introRDSol`, `introRDSol_indistinguishable_iff`, and
   `introRDSol_fig1b_witness`.
2. **Degenerate diffusion ($d = 0$) and full spectral partition**:
   `dirichlet1D_zero_diffusion_eq_zero`, `dirichletParam1D_zero_mem_identifiableAuxSet`,
   `dirichletParam1D_zero_origin_mem_auxKernelSet`, complete `auxKernelSet` and
   `identifiableAuxSet` classifications (`dirichlet1D_auxKernel_iff`,
   `dirichlet1D_identifiableAuxSet_iff`, `dirichlet1D_noDrift_auxKernel_iff`,
   `dirichlet1D_noDrift_identifiableAuxSet_iff`), and non-modal identifiability
   (`dirichlet1D_noDrift_identifiable_of_not_modal`,
   `dirichlet1D_drift_identifiable_of_not_modal`).
3. **Case I (no drift) & Case II (constant drift) modal trajectories, proportionality, and Step 4**:
   weak Sobolev bridge (`dirichlet1D_noDrift_eigenvalue_iff_weak`), shared modal solutions
   (`dirichletNoDriftModeSol`, `dirichletDriftModeSol`), `auxNonIdentifiableSet` membership,
   nonnegative vs. sign-changing Step 4 classification
   (`dirichlet1D_drift_mem_auxNonIdentifiableNonnegSet_iff`,
   `dirichlet1D_noDrift_mem_auxNonIdentifiableNonnegSet_iff`), general-slice diffusion--drift
   proportionality (`dirichlet1D_drift_proportionality_of_common_sol`), printed formula disproofs,
   and non-transitivity of `AuxRelated` (`auxRelated_dirichlet_not_transitive`).

## Main declarations

* `Papers.«arxiv-2411.17553».introRDSol`, `isLinearParabolicSol_introRDSol`,
  `introRDSol_indistinguishable_iff`, `introRDSol_fig1b_witness`.
* `Papers.«arxiv-2411.17553».dirichlet1D_zero_diffusion_eq_zero`,
  `dirichletParam1D_zero_mem_identifiableAuxSet`, `dirichletParam1D_zero_origin_mem_auxKernelSet`,
  `dirichlet1D_auxKernel_iff`, `dirichlet1D_identifiableAuxSet_iff`,
  `dirichlet1D_noDrift_auxKernel_iff`, `dirichlet1D_noDrift_identifiableAuxSet_iff`,
  `dirichlet1D_noDrift_identifiable_of_not_modal`, `dirichlet1D_drift_identifiable_of_not_modal`.
* `Papers.«arxiv-2411.17553».dirichlet1D_noDrift_eigenvalue_iff`,
  `dirichlet1D_noDrift_eigenvalue_iff_weak`, `dirichletNoDriftModeSol`,
  `isLinearParabolicSol_dirichletNoDriftModeSol_pair`,
  `dirichletParam1D_noDrift_mem_auxNonIdentifiableSet`, `dirichlet1D_noDrift_step4_nonneg`,
  `dirichletNoDriftModeSol_sign_change_of_two_le`,
  `dirichlet1D_noDrift_mem_auxNonIdentifiableNonnegSet_iff`.
* `Papers.«arxiv-2411.17553».dirichlet1D_drift_eigenvalue_iff`,
  `dirichlet_drift_printed_eigenfun_counterexample`, `dirichletDriftModeSol`,
  `isLinearParabolicSol_dirichletDriftModeSol_pair`,
  `dirichletParam1D_drift_mem_auxNonIdentifiableSet`, `dirichlet1D_drift_step4_nonneg`,
  `dirichletDriftModeSol_sign_change_of_two_le`,
  `dirichlet1D_drift_not_mem_auxNonIdentifiableNonnegSet_of_two_le`,
  `dirichlet1D_drift_mem_auxNonIdentifiableNonnegSet_iff`,
  `dirichlet1D_drift_proportionality_of_common_sol`,
  `dirichlet_drift_printed_exponent_counterexample`, `auxRelated_dirichlet_not_transitive`.

## Source correspondence

Formalizes `arXiv:2411.17553` (staged source `main.tex`), Section 1 (Eq. (1.2), Fig. 1b) and
Section 3.3 (Dirichlet eigenpairs, Fig. 3a--b).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open Filter
open scoped Topology

private lemma hasDerivAt_rexp_mul_ds (μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t :=
  (((hasDerivAt_id' t).const_mul μ).congr_deriv (mul_one μ)).exp.congr_deriv (mul_comm _ _)

private lemma iteratedDeriv_two_sin_freq_ds (ω x : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.sin (ω * s)) x = -(ω ^ 2 * Real.sin (ω * x)) := by
  have hd1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sin (ω * r)) (ω * Real.cos (ω * s)) s :=
    fun s ↦ (((hasDerivAt_id' s).const_mul ω).congr_deriv (mul_one ω)).sin.congr_deriv
      (mul_comm _ _)
  have hd2 : HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * s)) (-(ω ^ 2 * Real.sin (ω * x))) x := by
    convert (((hasDerivAt_id' x).const_mul ω).congr_deriv (mul_one ω)).cos.const_mul ω using 1
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ ↦ Real.sin (ω * s)) = fun s : ℝ ↦ ω * Real.cos (ω * s) from
      funext fun s ↦ (hd1 s).deriv]
  exact hd2.deriv

private lemma param1D_eq_triple (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    A = param1D A.1 (A.2.1 0) A.2.2 := by
  refine Prod.ext (param1D_fst ..).symm (Prod.ext ?_ (param1D_growth ..).symm)
  ext i; fin_cases i; exact (param1D_drift_zero ..).symm

private lemma dirichlet1D_ker_to_eigenpair {ℓ d b c : ℝ} (hℓ : 0 < ℓ)
    (hne_p : d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker : MemEllipticKer (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) (param1D d b c) ψ)
    (hne : ∃ x ∈ openInterval1D ℓ, ψ x ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn (unlift1D ψ) g (Set.Icc 0 ℓ) ∧
      SturmLiouville.IsDirichletEigenpair1D ℓ d b c g := by
  obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ := memEllipticKer_openInterval1D_eqOn_contDiff hℓ hne_p hker
  have hbc : dirichletBC (boundary1D ℓ) (lift1D (unlift1D ψ)) := by
    rw [lift1D_unlift1D]; exact ((memEllipticKer_iff _ _ _ _).mp hker).2.2.1
  obtain ⟨h0, hℓ_bc⟩ := (dirichletBC_lift1D_iff ℓ (unlift1D ψ)).mp hbc
  have hg0 : g 0 = 0 := (hg_eq ⟨le_rfl, hℓ.le⟩).symm.trans h0
  have hgℓ : g ℓ = 0 := (hg_eq ⟨hℓ.le, le_rfl⟩).symm.trans hℓ_bc
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hx₀_oo := mem_openInterval1D_iff.mp hx₀
  have hg_ne : g (x₀ 0) ≠ 0 := by
    rw [← hg_eq (Set.Ioo_subset_Icc_self hx₀_oo), unlift1D_apply,
      ← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply]
    exact hx₀_ne
  refine ⟨g, hg_cd, hg_eq, (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mpr
    ⟨hg_cd, fun s _ ↦ hg_ode s, hg0, hgℓ, x₀ 0, hx₀_oo, hg_ne⟩⟩

/-! ### 1. Introductory Unit-Domain Reaction--Diffusion Equation (Eq. (1.2)) -/

/-- Analytical solution $u(x, t) = \mathrm{e}^{(c_1 - d_1 \pi^2)t} \sin(\pi x_0)$ of
$u_t = d_1 u_{xx} + c_1 u$ on $(0, 1)$ with homogeneous Dirichlet boundary conditions. -/
def introRDSol (c₁ d₁ : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  fun x t ↦ Real.exp ((c₁ - d₁ * Real.pi ^ 2) * t) * Real.sin (Real.pi * x 0)

theorem introRDSol_def (c₁ d₁ : ℝ) :
    introRDSol c₁ d₁ =
      fun x t ↦ Real.exp ((c₁ - d₁ * Real.pi ^ 2) * t) * Real.sin (Real.pi * x 0) := by rfl

@[simp, grind =]
theorem introRDSol_apply (c₁ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    introRDSol c₁ d₁ x t =
      Real.exp ((c₁ - d₁ * Real.pi ^ 2) * t) * Real.sin (Real.pi * x 0) := by rfl

/-- `introRDSol c₁ d₁` solves `IsLinearParabolicSol` on $(0, 1) \times (0, T)$ under homogeneous
Dirichlet boundary conditions. -/
theorem isLinearParabolicSol_introRDSol (c₁ d₁ T : ℝ) :
    IsLinearParabolicSol (openInterval1D 1) T (dirichletBC (boundary1D 1))
      (param1D d₁ 0 c₁) (fun x ↦ Real.sin (Real.pi * x 0)) (introRDSol c₁ d₁) := by
  have hsmooth : ContDiff ℝ 2 (fun s : ℝ ↦ Real.sin (Real.pi * s)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsol := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D 1) (T := T)
    (bc := dirichletBC (boundary1D 1)) (d := d₁) (b := 0) (c := c₁) (c₀ := 1)
    (μ := c₁ - d₁ * Real.pi ^ 2) hsmooth
    (fun a ↦ (dirichletBC_lift1D_iff 1 _).mpr ⟨by simp, by simp⟩)
    fun x _ ↦ by rw [SturmLiouville.advDiffOp1D_apply, iteratedDeriv_two_sin_freq_ds]; ring
  simpa only [introRDSol_def, lift1D_def, one_mul, mul_comm (Real.exp _)] using hsol

/-- Trajectory indistinguishability characterization for `introRDSol`: for $T > 0$, distinct
$(c_1, d_1) \neq (c_2, d_2)$ yield identical trajectories on $(0, 1) \times (0, T)$ if and only if
$c_1 - d_1 \pi^2 = c_2 - d_2 \pi^2$. -/
theorem introRDSol_indistinguishable_iff {c₁ d₁ c₂ d₂ T : ℝ} (hT : 0 < T)
    (hne : (c₁, d₁) ≠ (c₂, d₂)) :
    AreIndistinguishableOn (openInterval1D 1) T
      (fun (p : ℝ × ℝ) _ ↦ introRDSol p.1 p.2)
      (fun x ↦ Real.sin (Real.pi * x 0)) (c₁, d₁) (c₂, d₂) ↔
      c₁ - d₁ * Real.pi ^ 2 = c₂ - d₂ * Real.pi ^ 2 := by
  rw [areIndistinguishableOn_iff]
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hμ ↦ ⟨hne, fun x _ t _ ↦ by simp [hμ]⟩⟩
  have hval := heq (euclideanFin1EquivReal.symm (1 / 2)) (by simp; norm_num) (T / 2)
    ⟨half_pos hT, half_lt_self hT⟩
  simp only [introRDSol_apply, euclideanFin1EquivReal_symm_apply,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one] at hval
  exact mul_right_cancel₀ (half_pos hT).ne' (Real.exp_injective hval)

/-- Concrete indistinguishable witness from Figure 1b (Section 1): $(1, 1/20)$ and
$(1 + \pi^2 / 10, 3/20)$ are distinct and indistinguishable on $(0, 1) \times (0, T)$. -/
theorem introRDSol_fig1b_witness {T : ℝ} (hT : 0 < T) :
    AreIndistinguishableOn (openInterval1D 1) T
      (fun (p : ℝ × ℝ) _ ↦ introRDSol p.1 p.2)
      (fun x ↦ Real.sin (Real.pi * x 0)) (1, 1 / 20) (1 + Real.pi ^ 2 / 10, 3 / 20) := by
  have hne : ((1 : ℝ), (1 : ℝ) / 20) ≠ (1 + Real.pi ^ 2 / 10, 3 / 20) := fun h ↦ by
    have h2 := congrArg Prod.snd h; norm_num at h2
  rw [introRDSol_indistinguishable_iff hT hne]; ring

/-! ### 2. Degenerate Diffusion ($d = 0$) and Unified Dirichlet Spectral Characterization -/

/-- Degenerate zero-diffusion uniqueness (`d = 0`) on `openInterval1D ℓ`: for $\ell > 0$ and
$(b, c) \neq (0, 0)$, any classical element $\psi$ of `MemEllipticKer (openInterval1D ℓ)
(dirichletBC (boundary1D ℓ)) (param1D 0 b c)` vanishes identically on $\overline{(0, \ell)}$. -/
theorem dirichlet1D_zero_diffusion_eq_zero {ℓ b c : ℝ} (hℓ : 0 < ℓ) (hbc : b ≠ 0 ∨ c ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker : MemEllipticKer (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) (param1D 0 b c) ψ) :
    ∀ x ∈ closure (openInterval1D ℓ), ψ x = 0 := by
  obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ :=
    memEllipticKer_openInterval1D_eqOn_contDiff hℓ (Or.inr hbc) hker
  have hdir : dirichletBC (boundary1D ℓ) (lift1D (unlift1D ψ)) := by
    rw [lift1D_unlift1D]; exact ((memEllipticKer_iff _ _ _ _).mp hker).2.2.1
  have hg0 : g 0 = 0 :=
    (hg_eq ⟨le_rfl, hℓ.le⟩).symm.trans ((dirichletBC_lift1D_iff ℓ _).mp hdir).1
  have hg_zero : ∀ s ∈ Set.Icc 0 ℓ, g s = 0 :=
    SturmLiouville.not_isDirichletEigenvalue1D_zero_diffusion hℓ (hg_cd.of_le one_le_two)
      (fun s _ ↦ by have h := hg_ode s; rwa [SturmLiouville.advDiffOp1D_apply, zero_mul,
        zero_add] at h) hg0 hbc
  intro x hx
  rw [closure_openInterval1D hℓ] at hx
  have hx' := (hg_eq hx).trans (hg_zero (x 0) hx)
  rwa [unlift1D_apply, ← euclideanFin1EquivReal_apply x,
    euclideanFin1EquivReal.symm_apply_apply] at hx'

/-- Inclusion $\{0\} \times (\mathbb{R}^2 \setminus \{(0, 0)\}) \subseteq \mathcal{R}$ on the
unified 1D Dirichlet domain `openInterval1D ℓ` ($\ell > 0$). -/
theorem dirichletParam1D_zero_mem_identifiableAuxSet {ℓ b c : ℝ} (hℓ : 0 < ℓ)
    (hbc : b ≠ 0 ∨ c ≠ 0) :
    param1D 0 b c ∈ identifiableAuxSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) := by
  rw [mem_identifiableAuxSet_iff, mem_auxKernelSet_iff, param1D_fst]
  refine ⟨le_rfl, fun ⟨_, ψ, hker, x₀, hx₀, hne⟩ ↦ ?_⟩
  exact hne (dirichlet1D_zero_diffusion_eq_zero hℓ hbc hker x₀ (subset_closure hx₀))

/-- Sharpness witness at $(0, 0, 0)$ (`main.tex:494`): for $\ell > 0$, `param1D 0 0 0` belongs to
`auxKernelSet` on `openInterval1D ℓ`. -/
theorem dirichletParam1D_zero_origin_mem_auxKernelSet {ℓ : ℝ} (hℓ : 0 < ℓ) :
    param1D 0 0 0 ∈ auxKernelSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) := by
  let ψ := lift1D (fun s : ℝ ↦ Real.sin (Real.pi * s / ℓ))
  have hsmooth : ContDiff ℝ 2 (fun s : ℝ ↦ Real.sin (Real.pi * s / ℓ)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const ℓ)
  have hbc : dirichletBC (boundary1D ℓ) ψ :=
    (dirichletBC_lift1D_iff ℓ _).mpr
      ⟨by simp, by rw [mul_div_cancel_right₀ _ hℓ.ne', Real.sin_pi]⟩
  have hzero : param1D 0 0 0 = 0 := by
    refine Prod.ext (param1D_fst ..) (Prod.ext ?_ (param1D_growth ..))
    ext i; fin_cases i; exact param1D_drift_zero 0 0 0 0
  let x₀ := euclideanFin1EquivReal.symm (ℓ / 2)
  have hx₀ : x₀ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr
    (by dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨half_pos hℓ, half_lt_self hℓ⟩)
  have hne : ψ x₀ ≠ 0 := by
    simp only [ψ, lift1D_apply, x₀, euclideanFin1EquivReal_symm_apply,
      show Real.pi * (ℓ / 2) / ℓ = Real.pi / 2 by field_simp [hℓ.ne'], Real.sin_pi_div_two]
    exact one_ne_zero
  exact (mem_auxKernelSet_iff ..).mpr
    ⟨by rw [param1D_fst], ψ, (memEllipticKer_iff _ _ _ _).mpr
      ⟨(contDiff_lift1D_iff.mpr hsmooth).continuous.continuousOn, contDiffOn_lift1D hsmooth _, hbc,
        fun x _ ↦ by rw [hzero, ellipticOp_param_zero]⟩,
      x₀, hx₀, hne⟩

/-- Complete classification of the 1D Dirichlet auxiliary kernel set $\mathcal{A}$ on
`openInterval1D ℓ` for $\ell > 0$ and $d \ge 0$: $(d, b, c) \in \mathcal{A}$ iff either
$(d, b, c) = (0, 0, 0)$ or $d > 0$ and $c = \lambda_n^{\mathrm{D}}(\ell, d, b)$ for some $n \ge 1$.
-/
theorem dirichlet1D_auxKernel_iff {ℓ d b c : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) :
    param1D d b c ∈ auxKernelSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) ↔
      (d = 0 ∧ b = 0 ∧ c = 0) ∨
        (0 < d ∧ ∃ n : ℕ, 0 < n ∧ c = SturmLiouville.dirichletEigenval1D ℓ d b n) := by
  constructor
  · intro hmem
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · by_cases hbc : b ≠ 0 ∨ c ≠ 0
      · exact False.elim
          ((mem_identifiableAuxSet_iff.mp (dirichletParam1D_zero_mem_identifiableAuxSet hℓ hbc)).2
            hmem)
      · push Not at hbc; exact Or.inl ⟨rfl, hbc⟩
    · obtain ⟨_, ψ, hker, x₀, hx₀, hne⟩ := (mem_auxKernelSet_iff ..).mp hmem
      obtain ⟨g, _, _, hpair⟩ := dirichlet1D_ker_to_eigenpair hℓ (Or.inl hd_pos.ne') hker
        ⟨x₀, hx₀, hne⟩
      refine Or.inr ⟨hd_pos, (SturmLiouville.isDirichletEigenvalue1D_iff hd_pos hℓ).mp
        ((SturmLiouville.isDirichletEigenvalue1D_iff_exists _ _ _ _).mpr ⟨g, hpair⟩)⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hd_pos, n, hn, rfl⟩)
    · exact dirichletParam1D_zero_origin_mem_auxKernelSet hℓ
    · obtain ⟨hφ_cd, hφ_ode, hφ0, hφℓ, s₀, hs₀, hφ_ne⟩ :=
        (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mp
          (SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D (b := b) hd_pos hℓ hn)
      refine (mem_auxKernelSet_iff ..).mpr ⟨by rw [param1D_fst]; exact hd_pos.le,
        lift1D (SturmLiouville.dirichletEigenfun1D ℓ d b n),
        (memEllipticKer_iff _ _ _ _).mpr ⟨(contDiff_lift1D_iff.mpr hφ_cd).continuous.continuousOn,
          contDiffOn_lift1D hφ_cd _, (dirichletBC_lift1D_iff ℓ _).mpr ⟨hφ0, hφℓ⟩,
          fun x hx ↦ by
            rw [ellipticOp_param1D_lift1D]
            exact hφ_ode (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))⟩,
        euclideanFin1EquivReal.symm s₀,
        mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using hs₀),
        by simpa only [lift1D_apply, euclideanFin1EquivReal_symm_apply] using hφ_ne⟩

/-- Complete classification of the 1D Dirichlet identifiable auxiliary set $\mathcal{R}$ on
`openInterval1D ℓ` for $\ell > 0$ and $d \ge 0$. -/
theorem dirichlet1D_identifiableAuxSet_iff {ℓ d b c : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) :
    param1D d b c ∈ identifiableAuxSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) ↔
      (d = 0 ∧ (b ≠ 0 ∨ c ≠ 0)) ∨
        (0 < d ∧ ∀ n : ℕ, 0 < n → c ≠ SturmLiouville.dirichletEigenval1D ℓ d b n) := by
  rw [mem_identifiableAuxSet_iff, param1D_fst, dirichlet1D_auxKernel_iff hℓ hd]
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun h ↦ ⟨hd, ?_⟩⟩
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · refine Or.inl ⟨rfl, ?_⟩
      by_contra hbc; push Not at hbc; exact hnot (Or.inl ⟨rfl, hbc.1, hbc.2⟩)
    · exact Or.inr ⟨hd_pos, fun n hn hc ↦ hnot (Or.inr ⟨hd_pos, n, hn, hc⟩)⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hd_pos, n, hn, hc⟩)
    · rcases h with ⟨_, hb | hc⟩ | ⟨hlt, _⟩ <;> [exact hb rfl; exact hc rfl; linarith]
    · rcases h with ⟨rfl, _⟩ | ⟨_, hne⟩
      · exact hd_pos.false
      · exact hne n hn hc

/-- Drift-free classification of `auxKernelSet` on `openInterval1D ℓ` ($\ell > 0$, $d \ge 0$). -/
theorem dirichlet1D_noDrift_auxKernel_iff {ℓ d c : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) :
    param1D d 0 c ∈ auxKernelSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) ↔
      (d = 0 ∧ c = 0) ∨ (0 < d ∧ ∃ n : ℕ, 0 < n ∧ c = d * (n * Real.pi / ℓ) ^ 2) := by
  rw [dirichlet1D_auxKernel_iff hℓ hd]
  simp [SturmLiouville.dirichletEigenval1D_apply]

/-- Drift-free classification of `identifiableAuxSet` on `openInterval1D ℓ`
($\ell > 0$, $d \ge 0$). -/
theorem dirichlet1D_noDrift_identifiableAuxSet_iff {ℓ d c : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) :
    param1D d 0 c ∈ identifiableAuxSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) ↔
      (d = 0 ∧ c ≠ 0) ∨ (0 < d ∧ ∀ n : ℕ, 0 < n → c ≠ d * (n * Real.pi / ℓ) ^ 2) := by
  rw [dirichlet1D_identifiableAuxSet_iff hℓ hd]
  simp [SturmLiouville.dirichletEigenval1D_apply]

/-! ### 3. Case I (No Drift), Weak Sobolev Equivalence, and Non-Modal Identifiability -/

/-- Case I (no drift) spectral characterization (Section 3.3, Eq. (3.13)). -/
theorem dirichlet1D_noDrift_eigenvalue_iff {ℓ d c : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    SturmLiouville.IsDirichletEigenvalue1D ℓ d 0 c ↔
      ∃ n : ℕ, 0 < n ∧ c = d * (n * Real.pi / ℓ) ^ 2 := by
  rw [SturmLiouville.isDirichletEigenvalue1D_iff hd hℓ]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    simp [SturmLiouville.dirichletEigenval1D_apply]

/-- Weak Sobolev equivalence for the 1D no-drift Dirichlet spectrum ($d > 0, \ell > 0$). -/
theorem dirichlet1D_noDrift_eigenvalue_iff_weak {ℓ d c : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    SturmLiouville.IsDirichletEigenvalue1D ℓ d 0 c ↔
      TauCeti.PDE.IsDirichletEigenvalue MeasureTheory.volume
        (TauCeti.PDE.intervalDomain 0 ℓ) (fun _ ↦ 1) 0 0 (c / d) := by
  rw [dirichlet1D_noDrift_eigenvalue_iff hd hℓ,
    ← SturmLiouville.isDirichletEigenvalue1D_noDrift_iff_weak hℓ,
    dirichlet1D_noDrift_eigenvalue_iff zero_lt_one hℓ]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [one_mul, div_eq_iff hd.ne', mul_comm]

/-- Case I non-modal identifiability (`main.tex:518`): if $u_0 \in C(\overline{\Omega}) \cap
C^2(\Omega)$ satisfies homogeneous Dirichlet BCs, is nontrivial on $(0, \ell)$, and is not a
scalar multiple of $\sin(n\pi x_0/\ell)$ for any $n \ge 1$, then no distinct drift-free parameters
`param1D d₁ 0 c₁ ≠ param1D d₂ 0 c₂` share a classical solution. -/
theorem dirichlet1D_noDrift_identifiable_of_not_modal {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hu₀_ne : ∃ x ∈ openInterval1D ℓ, u₀ x ≠ 0)
    (hu₀_reg : ContinuousOn u₀ (closure (openInterval1D ℓ)) ∧
      ContDiffOn ℝ 2 u₀ (openInterval1D ℓ))
    (hu₀_bc : dirichletBC (boundary1D ℓ) u₀)
    (hnot_modal : ∀ n : ℕ, 0 < n → ¬ ∃ α : ℝ, ∀ x ∈ openInterval1D ℓ,
      u₀ x = α * Real.sin (n * Real.pi * x 0 / ℓ))
    {d₁ c₁ d₂ c₂ : ℝ} (hne : param1D d₁ 0 c₁ ≠ param1D d₂ 0 c₂)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      (param1D d₁ 0 c₁) u₀ u)
    (h₂ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      (param1D d₂ 0 c₂) u₀ u) :
    False := by
  have hker_sub := thm_main_theorem_1b_initial (isOpen_openInterval1D ℓ) hT hu₀_reg hu₀_bc h₁ h₂
  rw [param1D_sub, sub_zero] at hker_sub
  rcases lt_trichotomy (d₁ - d₂) 0 with hd_neg | hd_zero | hd_pos
  · rw [← memEllipticKer_neg_iff] at hker_sub
    have hneg_eq : -(param1D (d₁ - d₂) 0 (c₁ - c₂)) = param1D (d₂ - d₁) 0 (c₂ - c₁) := by
      rw [show param1D (d₁ - d₂) 0 (c₁ - c₂) = param1D d₁ 0 c₁ - param1D d₂ 0 c₂ by
          rw [param1D_sub, sub_zero],
        neg_sub, param1D_sub, sub_zero]
    rw [hneg_eq] at hker_sub
    obtain ⟨g, _, hg_eq, hpair⟩ := dirichlet1D_ker_to_eigenpair hℓ (Or.inl (by linarith)) hker_sub
      hu₀_ne
    obtain ⟨n, hn, hc⟩ := (SturmLiouville.isDirichletEigenvalue1D_iff (by linarith) hℓ).mp
      ((SturmLiouville.isDirichletEigenvalue1D_iff_exists _ _ _ _).mpr ⟨g, hpair⟩)
    rw [hc] at hpair
    obtain ⟨α, _, hα⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D (by linarith) hℓ hn hpair
    refine hnot_modal n hn ⟨α, fun x hx ↦ ?_⟩
    have hx_oo := mem_openInterval1D_iff.mp hx
    have hx_eq := (hg_eq (Set.Ioo_subset_Icc_self hx_oo)).trans
      (hα (x 0) (Set.Ioo_subset_Icc_self hx_oo))
    conv_lhs at hx_eq =>
      rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
    rw [SturmLiouville.dirichletEigenfun1D_apply] at hx_eq
    simpa only [zero_mul, neg_zero, zero_div, Real.exp_zero, one_mul] using hx_eq
  · have hc_ne : c₁ - c₂ ≠ 0 := fun hc ↦ hne (param1D_inj.mpr
      ⟨sub_eq_zero.mp hd_zero, rfl, sub_eq_zero.mp hc⟩)
    rw [hd_zero] at hker_sub
    obtain ⟨x₀, hx₀, hne0⟩ := hu₀_ne
    exact hne0 (dirichlet1D_zero_diffusion_eq_zero hℓ (Or.inr hc_ne) hker_sub x₀
      (subset_closure hx₀))
  · obtain ⟨g, _, hg_eq, hpair⟩ := dirichlet1D_ker_to_eigenpair hℓ (Or.inl hd_pos.ne') hker_sub
      hu₀_ne
    obtain ⟨n, hn, hc⟩ := (SturmLiouville.isDirichletEigenvalue1D_iff hd_pos hℓ).mp
      ((SturmLiouville.isDirichletEigenvalue1D_iff_exists _ _ _ _).mpr ⟨g, hpair⟩)
    rw [hc] at hpair
    obtain ⟨α, _, hα⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D hd_pos hℓ hn hpair
    refine hnot_modal n hn ⟨α, fun x hx ↦ ?_⟩
    have hx_oo := mem_openInterval1D_iff.mp hx
    have hx_eq := (hg_eq (Set.Ioo_subset_Icc_self hx_oo)).trans
      (hα (x 0) (Set.Ioo_subset_Icc_self hx_oo))
    conv_lhs at hx_eq =>
      rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
    rw [SturmLiouville.dirichletEigenfun1D_apply] at hx_eq
    simpa only [zero_mul, neg_zero, zero_div, Real.exp_zero, one_mul] using hx_eq

/-- Case II non-modal identifiability on `openInterval1D ℓ`: if $u_0 \in C(\overline{\Omega}) \cap
C^2(\Omega)$ satisfies Dirichlet BCs, is nontrivial on $(0, \ell)$, and is not a scalar multiple
of any 1D Dirichlet drift eigenfunction $\phi_n^{\mathrm{D}}(\ell, d, b)$, then no distinct
parameter points $A_1 \neq A_2$ share a classical solution. -/
theorem dirichlet1D_drift_identifiable_of_not_modal {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hu₀_ne : ∃ x ∈ openInterval1D ℓ, u₀ x ≠ 0)
    (hu₀_reg : ContinuousOn u₀ (closure (openInterval1D ℓ)) ∧
      ContDiffOn ℝ 2 u₀ (openInterval1D ℓ))
    (hu₀_bc : dirichletBC (boundary1D ℓ) u₀)
    (hnot_modal : ∀ (d b : ℝ) (n : ℕ), 0 < d → 0 < n → ¬ ∃ α : ℝ, ∀ x ∈ openInterval1D ℓ,
      u₀ x = α * SturmLiouville.dirichletEigenfun1D ℓ d b n (x 0))
    {A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hne : A₁ ≠ A₂)
    {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) A₁ u₀ u)
    (h₂ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) A₂ u₀ u) :
    False := by
  refine thm_main_theorem_1b_identifiable_of_not_memEllipticKer (isOpen_openInterval1D ℓ) hT
    hu₀_ne hu₀_reg hu₀_bc ?_ hne h₁ h₂
  intro A hA hAne hker
  have hd : 0 ≤ A.1 := (mem_auxKernelSet_iff.mp hA).1
  have hA_eq := param1D_eq_triple A
  rw [hA_eq] at hker hAne
  rcases eq_or_lt_of_le hd with hd0 | hd_pos
  · have hzero_p : param1D 0 0 0 = 0 := by
      refine Prod.ext (param1D_fst ..) (Prod.ext ?_ (param1D_growth ..))
      ext i; fin_cases i; exact param1D_drift_zero 0 0 0 0
    have hbc : A.2.1 0 ≠ 0 ∨ A.2.2 ≠ 0 := by
      by_contra hzero; push Not at hzero
      exact hAne ((param1D_inj.mpr ⟨hd0.symm, hzero.1, hzero.2⟩).trans hzero_p)
    rw [← hd0] at hker
    obtain ⟨x₀, hx₀, hne0⟩ := hu₀_ne
    exact hne0 (dirichlet1D_zero_diffusion_eq_zero hℓ hbc hker x₀ (subset_closure hx₀))
  · obtain ⟨g, _, hg_eq, hpair⟩ := dirichlet1D_ker_to_eigenpair hℓ (Or.inl hd_pos.ne') hker
      hu₀_ne
    obtain ⟨n, hn, hc⟩ := (SturmLiouville.isDirichletEigenvalue1D_iff hd_pos hℓ).mp
      ((SturmLiouville.isDirichletEigenvalue1D_iff_exists _ _ _ _).mpr ⟨g, hpair⟩)
    rw [hc] at hpair
    obtain ⟨α, _, hα⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D hd_pos hℓ hn hpair
    refine hnot_modal A.1 (A.2.1 0) n hd_pos hn ⟨α, fun x hx ↦ ?_⟩
    have hx_oo := mem_openInterval1D_iff.mp hx
    have hx_eq := (hg_eq (Set.Ioo_subset_Icc_self hx_oo)).trans
      (hα (x 0) (Set.Ioo_subset_Icc_self hx_oo))
    conv_lhs at hx_eq =>
      rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
    exact hx_eq

/-! ### 4. Shared Modal Trajectories, General-Slice Proportionality, Step 4 & Clarifications -/

/-- Separated $n$-th modal parabolic trajectory for the no-drift Dirichlet equation. -/
def dirichletNoDriftModeSol (ℓ d₁ c₁ c₀ : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  fun x t ↦
    c₀ * Real.exp ((c₁ - d₁ * (n * Real.pi / ℓ) ^ 2) * t) * Real.sin (n * Real.pi * x 0 / ℓ)

theorem dirichletNoDriftModeSol_def (ℓ d₁ c₁ c₀ : ℝ) (n : ℕ) :
    dirichletNoDriftModeSol ℓ d₁ c₁ c₀ n = fun x t ↦
      c₀ * Real.exp ((c₁ - d₁ * (n * Real.pi / ℓ) ^ 2) * t) *
        Real.sin (n * Real.pi * x 0 / ℓ) := by rfl

@[simp, grind =]
theorem dirichletNoDriftModeSol_apply (ℓ d₁ c₁ c₀ : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    dirichletNoDriftModeSol ℓ d₁ c₁ c₀ n x t =
      c₀ * Real.exp ((c₁ - d₁ * (n * Real.pi / ℓ) ^ 2) * t) *
        Real.sin (n * Real.pi * x 0 / ℓ) := by rfl

/-- Case I Step 3 shared modal trajectory for `(d₁, 0, c₁)` and `(d₂, 0, c₂)` when
$c_1 - c_2 = (d_1 - d_2)(n\pi / \ell)^2$. -/
theorem isLinearParabolicSol_dirichletNoDriftModeSol_pair {ℓ d₁ c₁ d₂ c₂ : ℝ} (hℓ : 0 < ℓ)
    (c₀ T : ℝ) (n : ℕ) (hrel : c₁ - c₂ = (d₁ - d₂) * (n * Real.pi / ℓ) ^ 2) :
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ c₀ * Real.sin (n * Real.pi * x 0 / ℓ)
    IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        (param1D d₁ 0 c₁) u₀ (dirichletNoDriftModeSol ℓ d₁ c₁ c₀ n) ∧
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        (param1D d₂ 0 c₂) u₀ (dirichletNoDriftModeSol ℓ d₁ c₁ c₀ n) := by
  have hsingle : ∀ d c : ℝ,
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        (param1D d 0 c) (fun x ↦ c₀ * Real.sin (n * Real.pi * x 0 / ℓ))
        (dirichletNoDriftModeSol ℓ d c c₀ n) := fun d c ↦ by
    have hsmooth : ContDiff ℝ 2 (fun s : ℝ ↦ Real.sin (n * Real.pi * s / ℓ)) :=
      Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const ℓ)
    have hsep := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
      (bc := dirichletBC (boundary1D ℓ)) (d := d) (b := 0) (c := c) (c₀ := c₀)
      (μ := c - d * (n * Real.pi / ℓ) ^ 2) hsmooth
      (fun a ↦ (dirichletBC_lift1D_iff ℓ _).mpr ⟨by simp,
        by simp [mul_div_cancel_right₀ _ hℓ.ne', Real.sin_nat_mul_pi]⟩)
      fun x _ ↦ by
        have hrew : (fun r : ℝ ↦ Real.sin (n * Real.pi * r / ℓ)) =
            fun r : ℝ ↦ Real.sin ((n * Real.pi / ℓ) * r) := by ext r; congr 1; ring
        rw [SturmLiouville.advDiffOp1D_apply, hrew, iteratedDeriv_two_sin_freq_ds,
          show (n : ℝ) * Real.pi * x 0 / ℓ = n * Real.pi / ℓ * x 0 by ring]
        ring
    simpa only [lift1D_def, dirichletNoDriftModeSol_def] using hsep
  have heq : dirichletNoDriftModeSol ℓ d₁ c₁ c₀ n = dirichletNoDriftModeSol ℓ d₂ c₂ c₀ n := by
    ext x t; simp only [dirichletNoDriftModeSol_apply]
    rw [show c₁ - d₁ * (n * Real.pi / ℓ) ^ 2 = c₂ - d₂ * (n * Real.pi / ℓ) ^ 2 by linarith]
  exact ⟨hsingle d₁ c₁, heq ▸ hsingle d₂ c₂⟩

/-- Case II (constant drift) spectral characterization (Section 3.3, Figure 3b). -/
theorem dirichlet1D_drift_eigenvalue_iff {ℓ d b c : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    SturmLiouville.IsDirichletEigenvalue1D ℓ d b c ↔
      ∃ n : ℕ, 0 < n ∧ c = SturmLiouville.dirichletEigenval1D ℓ d b n :=
  SturmLiouville.isDirichletEigenvalue1D_iff hd hℓ

/-- Compiling disproof of the printed Case II eigenfunction formula (`main.tex:597`) at
$\ell = \pi$, $d = 1$, $b = 2$, $n = 1$ ($\lambda_1 = 2$). -/
theorem dirichlet_drift_printed_eigenfun_counterexample :
    SturmLiouville.dirichletEigenval1D Real.pi 1 2 1 = 2 ∧
      Real.exp (-Real.pi) * Real.sin (Real.sqrt 2 * Real.pi) < 0 ∧
      ¬ SturmLiouville.IsDirichletEigenpair1D Real.pi 1 2 2
        (fun x ↦ Real.exp (-x) * Real.sin (Real.sqrt 2 * x)) ∧
      SturmLiouville.IsDirichletEigenpair1D Real.pi 1 2 2
        (SturmLiouville.dirichletEigenfun1D Real.pi 1 2 1) := by
  have heigval : SturmLiouville.dirichletEigenval1D Real.pi 1 2 1 = 2 := by
    rw [SturmLiouville.dirichletEigenval1D_apply]; field_simp [Real.pi_ne_zero]; norm_num
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin (Real.sqrt 2 * Real.pi - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [Real.sin_sub_pi] at hsin_pos
  have hval_neg : Real.exp (-Real.pi) * Real.sin (Real.sqrt 2 * Real.pi) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  have hrep := SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D (b := 2)
    zero_lt_one Real.pi_pos zero_lt_one
  rw [heigval] at hrep
  refine ⟨heigval, hval_neg, fun hp ↦ ?_, hrep⟩
  exact hval_neg.ne ((SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mp hp).2.2.2.1

/-- Repaired separated trajectory
$u(x, t) = c_0 \mathrm{e}^{(c_1 - (d_1 / d)\lambda_n(d, b)) t} \phi_n^{\mathrm{D}}(x_0)$ for
Case II with constant drift (`main.tex:623`). -/
def dirichletDriftModeSol (ℓ d b d₁ c₁ c₀ : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  fun x t ↦
    c₀ * Real.exp ((c₁ - (d₁ / d) * SturmLiouville.dirichletEigenval1D ℓ d b n) * t) *
      SturmLiouville.dirichletEigenfun1D ℓ d b n (x 0)

theorem dirichletDriftModeSol_def (ℓ d b d₁ c₁ c₀ : ℝ) (n : ℕ) :
    dirichletDriftModeSol ℓ d b d₁ c₁ c₀ n = fun x t ↦
      c₀ * Real.exp ((c₁ - (d₁ / d) * SturmLiouville.dirichletEigenval1D ℓ d b n) * t) *
        SturmLiouville.dirichletEigenfun1D ℓ d b n (x 0) := by rfl

@[simp, grind =]
theorem dirichletDriftModeSol_apply (ℓ d b d₁ c₁ c₀ : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    dirichletDriftModeSol ℓ d b d₁ c₁ c₀ n x t =
      c₀ * Real.exp ((c₁ - (d₁ / d) * SturmLiouville.dirichletEigenval1D ℓ d b n) * t) *
        SturmLiouville.dirichletEigenfun1D ℓ d b n (x 0) := by rfl

/-- Case II Step 3 shared drift solution under diffusion--drift proportionality $d_1 b_2 = d_2 b_1$.
-/
theorem isLinearParabolicSol_dirichletDriftModeSol_pair {ℓ d₁ b₁ c₁ d₂ b₂ c₂ : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hd₁ : 0 < d₁) (hd : 0 < d₁ - d₂) (hn : 0 < n) (hprop : d₁ * b₂ = d₂ * b₁)
    (hc : c₁ - c₂ = SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) (b₁ - b₂) n) (c₀ T : ℝ) :
    let d := d₁ - d₂
    let b := b₁ - b₂
    let lam := SturmLiouville.dirichletEigenval1D ℓ d b n
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ c₀ * SturmLiouville.dirichletEigenfun1D ℓ d b n (x 0)
    (c₁ - (d₁ / d) * lam = c₂ - (d₂ / d) * lam ∧
      c₁ - (d₁ / d) * lam = c₁ - SturmLiouville.dirichletEigenval1D ℓ d₁ b₁ n) ∧
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        (param1D d₁ b₁ c₁) u₀ (dirichletDriftModeSol ℓ d b d₁ c₁ c₀ n) ∧
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        (param1D d₂ b₂ c₂) u₀ (dirichletDriftModeSol ℓ d b d₁ c₁ c₀ n) := by
  intro d b lam u₀
  have hb₁ : b₁ * d = d₁ * b := by dsimp [d, b]; linarith
  have hb₂ : b₂ * d = d₂ * b := by dsimp [d, b]; linarith
  have hrate₂ : c₁ - (d₁ / d) * lam = c₂ - (d₂ / d) * lam := by
    have hd_eq : d₁ / d - d₂ / d = 1 := by rw [← sub_div]; exact div_self hd.ne'
    have hlam_eq : c₁ - c₂ = lam := hc
    calc
      c₁ - (d₁ / d) * lam = c₂ + (c₁ - c₂) - (d₁ / d) * lam := by ring
      _ = c₂ - ((d₁ / d - d₂ / d) * lam - lam + (d₂ / d) * lam) := by rw [hlam_eq]; ring
      _ = c₂ - (d₂ / d) * lam := by rw [hd_eq]; ring
  have hrate_eig : (d₁ / d) * lam = SturmLiouville.dirichletEigenval1D ℓ d₁ b₁ n := by
    have hd' : d ≠ 0 := hd.ne'
    have hb₁_div : b₁ = d₁ * b / d := (eq_div_iff hd').mpr hb₁
    dsimp only [lam]
    rw [SturmLiouville.dirichletEigenval1D_apply, SturmLiouville.dirichletEigenval1D_apply, hb₁_div]
    field_simp [hd', hd₁.ne']
  obtain ⟨hφ_smooth, hφ_ode, hφ0, hφℓ, _⟩ := (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _
    _).mp (SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D (b := b) hd hℓ hn)
  have hsol_gen : ∀ di bi ci : ℝ, bi * d = di * b →
      IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
        (param1D di bi ci) u₀ (dirichletDriftModeSol ℓ d b di ci c₀ n) :=
    fun di bi ci hbi ↦ by
      have hsep := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
        (bc := dirichletBC (boundary1D ℓ)) (d := di) (b := bi) (c := ci) (c₀ := c₀)
        (μ := ci - (di / d) * lam) hφ_smooth
        (fun a ↦ (dirichletBC_lift1D_iff ℓ _).mpr ⟨by simp only [hφ0, mul_zero],
          by simp only [hφℓ, mul_zero]⟩)
        fun x hx ↦ by
          have hode_s := hφ_ode (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))
          rw [SturmLiouville.advDiffOp1D_apply] at hode_s ⊢
          have hd_mul : d * (di * iteratedDeriv 2
              (SturmLiouville.dirichletEigenfun1D ℓ d b n) (x 0) +
              bi * deriv (SturmLiouville.dirichletEigenfun1D ℓ d b n) (x 0) +
              ci * SturmLiouville.dirichletEigenfun1D ℓ d b n (x 0) -
              (ci - (di / d) * lam) *
                SturmLiouville.dirichletEigenfun1D ℓ d b n (x 0)) = 0 := by
            have h1 : d * (di / d) = di := mul_div_cancel₀ di hd.ne'
            dsimp only [d, b, lam] at hbi h1 ⊢
            linear_combination di * hode_s +
              deriv (SturmLiouville.dirichletEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n) (x 0) * hbi +
              SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) (b₁ - b₂) n *
                SturmLiouville.dirichletEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n (x 0) * h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hd_mul).resolve_left hd.ne')
      simpa only [lift1D_def, dirichletDriftModeSol_def, u₀, lam] using hsep
  have heq_sol : dirichletDriftModeSol ℓ d b d₁ c₁ c₀ n =
      dirichletDriftModeSol ℓ d b d₂ c₂ c₀ n := by
    ext x t; simp only [dirichletDriftModeSol_apply]; dsimp [lam] at hrate₂; rw [hrate₂]
  exact ⟨⟨hrate₂, by rw [hrate_eig]⟩, hsol_gen d₁ b₁ c₁ hb₁, heq_sol ▸ hsol_gen d₂ b₂ c₂ hb₂⟩

/-- Every constant-drift spectral surface point `(d, b, dirichletEigenval1D ℓ d b n)`
($d > 0, \ell > 0, n \ge 1$) belongs to `auxNonIdentifiableSet` on `(0, ℓ)`. -/
theorem dirichletParam1D_drift_mem_auxNonIdentifiableSet {ℓ d b : ℝ} {n : ℕ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) (T : ℝ) :
    param1D d b (SturmLiouville.dirichletEigenval1D ℓ d b n) ∈
      auxNonIdentifiableSet (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) := by
  rw [mem_auxNonIdentifiableSet_iff]
  let lam := SturmLiouville.dirichletEigenval1D ℓ d b n
  have hker : param1D d b lam ∈ auxKernelSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) :=
    (dirichlet1D_auxKernel_iff hℓ hd.le).mpr (Or.inr ⟨hd, n, hn, rfl⟩)
  have hpair := isLinearParabolicSol_dirichletDriftModeSol_pair (d₁ := 2 * d) (b₁ := 2 * b)
    (c₁ := lam) (d₂ := d) (b₂ := b) (c₂ := 0) (n := n) hℓ (by linarith) (by linarith) hn
    (by ring) (by simp [lam, show 2 * d - d = d by ring, show 2 * b - b = b by ring]) 1 T
  let s₀ := ℓ / (2 * (n : ℝ))
  let x₀ := euclideanFin1EquivReal.symm s₀
  have h2n_gt1 : (1 : ℝ) < 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hx₀ : x₀ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by
    dsimp [x₀, s₀]; rw [euclideanFin1EquivReal_symm_apply]
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩)
  have hφ_ne : SturmLiouville.dirichletEigenfun1D ℓ (2 * d - d) (2 * b - b) n (x₀ 0) ≠ 0 := by
    rw [show 2 * d - d = d by ring, show 2 * b - b = b by ring,
      SturmLiouville.dirichletEigenfun1D_apply]
    simp only [x₀, euclideanFin1EquivReal_symm_apply, s₀,
      show (n : ℝ) * Real.pi * (ℓ / (2 * n)) / ℓ = Real.pi / 2 by
        field_simp [hℓ.ne', Nat.cast_ne_zero.mpr hn.ne'],
      Real.sin_pi_div_two, mul_one]
    exact Real.exp_ne_zero _
  refine ⟨hker, param1D (2 * d) (2 * b) lam, param1D d b 0,
    fun x ↦ 1 * SturmLiouville.dirichletEigenfun1D ℓ (2 * d - d) (2 * b - b) n (x 0),
    dirichletDriftModeSol ℓ (2 * d - d) (2 * b - b) (2 * d) lam 1 n,
    by rw [param1D_fst]; linarith, by rw [param1D_fst]; exact hd,
    fun h ↦ by linarith [(param1D_inj.mp h).1],
    by rw [param1D_sub]; congr 1 <;> ring,
    ⟨x₀, hx₀, by simpa only [one_mul] using hφ_ne⟩, hpair.2.1, hpair.2.2⟩

/-- Every no-drift spectral ray point `(d, 0, d (n\pi / \ell)^2)` ($d > 0, \ell > 0, n \ge 1$)
belongs to `auxNonIdentifiableSet` on `(0, ℓ)`. -/
theorem dirichletParam1D_noDrift_mem_auxNonIdentifiableSet {ℓ d : ℝ} {n : ℕ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hn : 0 < n) (T : ℝ) :
    param1D d 0 (d * (n * Real.pi / ℓ) ^ 2) ∈
      auxNonIdentifiableSet (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) := by
  have h := dirichletParam1D_drift_mem_auxNonIdentifiableSet (b := 0) hd hℓ hn T
  simpa [SturmLiouville.dirichletEigenval1D_apply] using h

/-- Case II Step 4 nonnegative ground-state witness (Figure 3b): for $n = 1$, $d > 0$, and
$\ell > 0$, the shared first-mode drift solution is nonnegative on $(0, \ell) \times [0, T)$. -/
theorem dirichlet1D_drift_step4_nonneg {ℓ d b : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) (T : ℝ) :
    let Ω := openInterval1D ℓ
    let bc := dirichletBC (boundary1D ℓ)
    let A := param1D d b (SturmLiouville.dirichletEigenval1D ℓ d b 1)
    A ∈ auxNonIdentifiableSet Ω T bc ∧
      ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧ (∃ x ∈ Ω, u₀ x ≠ 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
        IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u := by
  intro Ω bc A
  let lam := SturmLiouville.dirichletEigenval1D ℓ d b 1
  have hpair := isLinearParabolicSol_dirichletDriftModeSol_pair (d₁ := 2 * d) (b₁ := 2 * b)
    (c₁ := lam) (d₂ := d) (b₂ := b) (c₂ := 0) (n := 1) hℓ (by linarith) (by linarith) zero_lt_one
    (by ring) (by simp [lam, show 2 * d - d = d by ring, show 2 * b - b = b by ring]) 1 T
  let x₀ := euclideanFin1EquivReal.symm (ℓ / 2)
  have hx₀ : x₀ ∈ Ω := mem_openInterval1D_iff.mpr
    (by dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨half_pos hℓ, half_lt_self hℓ⟩)
  have hpos₀ := SturmLiouville.dirichletEigenfun1D_one_pos (d := d) (b := b) hℓ
    (mem_openInterval1D_iff.mp hx₀)
  refine ⟨dirichletParam1D_drift_mem_auxNonIdentifiableSet hd hℓ zero_lt_one T,
    param1D (2 * d) (2 * b) lam, param1D d b 0,
    fun x ↦ 1 * SturmLiouville.dirichletEigenfun1D ℓ (2 * d - d) (2 * b - b) 1 (x 0),
    dirichletDriftModeSol ℓ (2 * d - d) (2 * b - b) (2 * d) lam 1 1,
    by rw [param1D_fst]; linarith, by rw [param1D_fst]; exact hd,
    fun h ↦ by linarith [(param1D_inj.mp h).1],
    by rw [param1D_sub]; dsimp [A, lam]; congr 1 <;> ring,
    ⟨x₀, hx₀, by simpa only [one_mul, show 2 * d - d = d by ring,
      show 2 * b - b = b by ring] using hpos₀.ne'⟩,
    fun x hx _ _ ↦ ?_, hpair.2.1, hpair.2.2⟩
  simp only [dirichletDriftModeSol_apply, one_mul, show 2 * d - d = d by ring,
    show 2 * b - b = b by ring]
  exact mul_nonneg (Real.exp_pos _).le
    (SturmLiouville.dirichletEigenfun1D_one_pos hℓ (mem_openInterval1D_iff.mp hx)).le

/-- Case I Step 4 nonnegative ground-state witness (Figure 3a). -/
theorem dirichlet1D_noDrift_step4_nonneg {ℓ d : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) (T : ℝ) :
    let Ω := openInterval1D ℓ
    let bc := dirichletBC (boundary1D ℓ)
    let A := param1D d 0 (d * (Real.pi / ℓ) ^ 2)
    A ∈ auxNonIdentifiableSet Ω T bc ∧
      ∃ A₁ A₂ u₀ u, 0 < A₁.1 ∧ 0 < A₂.1 ∧ A₁ ≠ A₂ ∧ A₁ - A₂ = A ∧ (∃ x ∈ Ω, u₀ x ≠ 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ico 0 T, 0 ≤ u x t) ∧
        IsLinearParabolicSol Ω T bc A₁ u₀ u ∧ IsLinearParabolicSol Ω T bc A₂ u₀ u := by
  simpa only [SturmLiouville.dirichletEigenval1D_apply, zero_pow two_ne_zero, zero_div, zero_add,
    Nat.cast_one, one_mul] using dirichlet1D_drift_step4_nonneg (b := 0) hd hℓ T

/-- Case II Step 4 excited-mode sign change (Figure 3b): for $n \ge 2$, $\ell > 0$, $d \neq 0$,
and $c_0 \neq 0$, every spatial slice of `dirichletDriftModeSol` strictly changes sign on
$(0, \ell)$. -/
theorem dirichletDriftModeSol_sign_change_of_two_le {ℓ : ℝ} (hℓ : 0 < ℓ) (d : ℝ) (_hd : d ≠ 0)
    (b d₁ c₁ : ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (∃ x₁ ∈ openInterval1D ℓ, 0 < dirichletDriftModeSol ℓ d b d₁ c₁ c₀ n x₁ t) ∧
      (∃ x₂ ∈ openInterval1D ℓ, dirichletDriftModeSol ℓ d b d₁ c₁ c₀ n x₂ t < 0) := by
  obtain ⟨⟨s₁, hs₁, hpos₁⟩, ⟨s₂, hs₂, hneg₂⟩⟩ :=
    SturmLiouville.exists_pos_and_neg_dirichletEigenfun1D_of_two_le (d := d) (b := b) hℓ hn
  have hexp : 0 < Real.exp ((c₁ - (d₁ / d) * SturmLiouville.dirichletEigenval1D ℓ d b n) * t) :=
    Real.exp_pos _
  rcases lt_or_gt_of_ne hc₀ with hc_neg | hc_pos
  · exact ⟨⟨euclideanFin1EquivReal.symm s₂, by simpa using hs₂,
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hc_neg hexp) (by simpa using hneg₂)⟩,
      ⟨euclideanFin1EquivReal.symm s₁, by simpa using hs₁,
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc_neg hexp) (by simpa using hpos₁)⟩⟩
  · exact ⟨⟨euclideanFin1EquivReal.symm s₁, by simpa using hs₁,
      mul_pos (mul_pos hc_pos hexp) (by simpa using hpos₁)⟩,
      ⟨euclideanFin1EquivReal.symm s₂, by simpa using hs₂,
      mul_neg_of_pos_of_neg (mul_pos hc_pos hexp) (by simpa using hneg₂)⟩⟩

/-- Case I Step 4 excited-mode sign change (Figure 3a) for $n \ge 2$ and $c_0 \neq 0$. -/
theorem dirichletNoDriftModeSol_sign_change_of_two_le {ℓ : ℝ} (hℓ : 0 < ℓ) (d₁ c₁ : ℝ)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (∃ x₁ ∈ openInterval1D ℓ, 0 < dirichletNoDriftModeSol ℓ d₁ c₁ c₀ n x₁ t) ∧
      (∃ x₂ ∈ openInterval1D ℓ, dirichletNoDriftModeSol ℓ d₁ c₁ c₀ n x₂ t < 0) := by
  have h := dirichletDriftModeSol_sign_change_of_two_le hℓ 1 one_ne_zero 0 d₁ c₁ hc₀ hn t
  simpa [dirichletDriftModeSol_apply, dirichletNoDriftModeSol_apply,
    SturmLiouville.dirichletEigenval1D_apply, SturmLiouville.dirichletEigenfun1D_apply] using h

/-- Step 4 exclusion (`main.tex:543, 629`): for $n \ge 2$, $\ell > 0$, $T > 0$, and $d > 0$,
`param1D d b (dirichletEigenval1D ℓ d b n)` does not belong to `auxNonIdentifiableNonnegSet`
on `openInterval1D ℓ` (hence belongs to `auxNonIdentifiableSignChangingSet`). -/
theorem dirichlet1D_drift_not_mem_auxNonIdentifiableNonnegSet_of_two_le {ℓ T d b : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hd : 0 < d) (hn : 2 ≤ n) :
    param1D d b (SturmLiouville.dirichletEigenval1D ℓ d b n) ∉
      auxNonIdentifiableNonnegSet (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) := by
  intro hmem
  rw [mem_auxNonIdentifiableNonnegSet_iff] at hmem
  obtain ⟨_, A₁, A₂, u₀, u, _, _, _, hsub, hu₀_ne, hunn, h₁, h₂⟩ := hmem
  obtain ⟨t₀, ht₀, x₀, hx₀, hu_ne⟩ := exists_slice_ne_zero_of_isLinearParabolicSol hT hu₀_ne h₁
  have hker := memEllipticKer_slice_of_common_sol h₁ h₂ ht₀
  rw [hsub] at hker
  obtain ⟨g, _, hg_eq, hpair⟩ := dirichlet1D_ker_to_eigenpair hℓ (Or.inl hd.ne') hker
    ⟨x₀, hx₀, hu_ne⟩
  obtain ⟨α, hα_ne, hα⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D hd hℓ
    (by omega : 0 < n) hpair
  obtain ⟨⟨s₁, hs₁, hpos₁⟩, ⟨s₂, hs₂, hneg₂⟩⟩ :=
    SturmLiouville.exists_pos_and_neg_dirichletEigenfun1D_of_two_le (d := d) (b := b) hℓ hn
  have hval_eq : ∀ s ∈ Set.Ioo 0 ℓ,
      u (euclideanFin1EquivReal.symm s) t₀ = α * SturmLiouville.dirichletEigenfun1D ℓ d b n s :=
    fun s hs ↦ by
      have h' := (hg_eq (Set.Ioo_subset_Icc_self hs)).trans (hα s (Set.Ioo_subset_Icc_self hs))
      rwa [unlift1D_apply] at h'
  have hnonneg₁ := hunn (euclideanFin1EquivReal.symm s₁)
    (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using hs₁)) t₀
    ⟨ht₀.1.le, ht₀.2⟩
  have hnonneg₂ := hunn (euclideanFin1EquivReal.symm s₂)
    (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using hs₂)) t₀
    ⟨ht₀.1.le, ht₀.2⟩
  rw [hval_eq s₁ hs₁] at hnonneg₁
  rw [hval_eq s₂ hs₂] at hnonneg₂
  rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
  · linarith [mul_neg_of_neg_of_pos hα_neg hpos₁]
  · linarith [mul_neg_of_pos_of_neg hα_pos hneg₂]

/-- Step 4 exact characterization of $\mathcal{A}_{\mathrm{NI}}^+$ for 1D Dirichlet with drift
($d > 0, \ell > 0, T > 0$): only the ground-state eigenvalue $\lambda_1^{\mathrm{D}}(\ell, d, b)$
admits nonnegative nontrivial shared solutions. -/
theorem dirichlet1D_drift_mem_auxNonIdentifiableNonnegSet_iff {ℓ T d b c : ℝ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hd : 0 < d) :
    param1D d b c ∈ auxNonIdentifiableNonnegSet (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) ↔
      c = SturmLiouville.dirichletEigenval1D ℓ d b 1 := by
  constructor
  · intro hmem
    have hker : param1D d b c ∈ auxKernelSet (openInterval1D ℓ) (dirichletBC (boundary1D ℓ)) :=
      (mem_auxNonIdentifiableSet_iff.mp ((mem_auxNonIdentifiableNonnegSet_iff ..).mp hmem).1).1
    rcases (dirichlet1D_auxKernel_iff hℓ hd.le).mp hker with ⟨hd0, _⟩ | ⟨_, n, hn, rfl⟩
    · exact False.elim (hd.ne' hd0)
    · have hn1 : n = 1 := by
        by_contra hne
        have hn2 : 2 ≤ n := by omega
        exact dirichlet1D_drift_not_mem_auxNonIdentifiableNonnegSet_of_two_le hℓ hT hd hn2 hmem
      rw [hn1]
  · rintro rfl
    have hstep := dirichlet1D_drift_step4_nonneg hd hℓ T (b := b)
    exact (mem_auxNonIdentifiableNonnegSet_iff ..).mpr ⟨hstep.1, hstep.2⟩

/-- Step 4 exact characterization of $\mathcal{A}_{\mathrm{NI}}^+$ for drift-free 1D Dirichlet
($d > 0, \ell > 0, T > 0$). -/
theorem dirichlet1D_noDrift_mem_auxNonIdentifiableNonnegSet_iff {ℓ T d c : ℝ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hd : 0 < d) :
    param1D d 0 c ∈ auxNonIdentifiableNonnegSet (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ)) ↔
      c = d * (Real.pi / ℓ) ^ 2 := by
  rw [dirichlet1D_drift_mem_auxNonIdentifiableNonnegSet_iff hℓ hT hd,
    SturmLiouville.dirichletEigenval1D_apply]
  simp

/-- General-slice diffusion--drift proportionality (`main.tex:613-620`): for any nontrivial
classical parabolic trajectory `u` shared by `param1D d₁ b₁ c₁` and `param1D d₂ b₂ c₂` with
$d = d_1 - d_2 > 0$, $u(x_0, t_0) \neq 0$ at some $(x_0, t_0) \in (0, \ell) \times (0, T)$, there
exist $n \ge 1$ and $\gamma : \mathbb{R} \to \mathbb{R}$ with
$c_1 - c_2 = \lambda_n^{\mathrm{D}}(\ell, d, b)$,
$u(x, t) = \gamma(t)\phi_n^{\mathrm{D}}(x_0)$ on $\overline{(0, \ell)} \times (0, T)$,
$\gamma(t_0) \neq 0$, $b_1 d - d_1 b = 0$, $d_1 b_2 = d_2 b_1$,
and strict sign agreement of nonzero $b_1, b_2$ when $d_1, d_2 > 0$. -/
theorem dirichlet1D_drift_proportionality_of_common_sol {ℓ d₁ b₁ c₁ d₂ b₂ c₂ T t₀ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hℓ : 0 < ℓ) (hd : 0 < d₁ - d₂) (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hu_ne : ∃ x₀ ∈ openInterval1D ℓ, u x₀ t₀ ≠ 0)
    (hsol₁ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      (param1D d₁ b₁ c₁) u₀ u)
    (hsol₂ : IsLinearParabolicSol (openInterval1D ℓ) T (dirichletBC (boundary1D ℓ))
      (param1D d₂ b₂ c₂) u₀ u) :
    ∃ n : ℕ, 0 < n ∧
      c₁ - c₂ = SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) (b₁ - b₂) n ∧
      (∃ γ : ℝ → ℝ, γ t₀ ≠ 0 ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ closure (openInterval1D ℓ),
          u x t = γ t * SturmLiouville.dirichletEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n (x 0)) ∧
      b₁ * (d₁ - d₂) - d₁ * (b₁ - b₂) = 0 ∧ d₁ * b₂ = d₂ * b₁ ∧
      (0 < d₁ → 0 < d₂ → b₁ ≠ 0 → 0 < b₁ * b₂) := by
  let d := d₁ - d₂; let b := b₁ - b₂; let c := c₁ - c₂
  have hslice_t₀ := memEllipticKer_slice_of_common_sol hsol₁ hsol₂ ht₀
  rw [param1D_sub] at hslice_t₀
  obtain ⟨g₀, _, _, hpair₀⟩ := dirichlet1D_ker_to_eigenpair hℓ (Or.inl hd.ne') hslice_t₀ hu_ne
  obtain ⟨n, hn, hc_eq⟩ := (SturmLiouville.isDirichletEigenvalue1D_iff hd hℓ).mp
    ((SturmLiouville.isDirichletEigenvalue1D_iff_exists _ _ _ _).mpr ⟨g₀, hpair₀⟩)
  let lam := SturmLiouville.dirichletEigenval1D ℓ d b n
  let φ := SturmLiouville.dirichletEigenfun1D ℓ d b n
  obtain ⟨hφ_smooth, hφ_ode, hφ0, _, _, _, _⟩ :=
    (SturmLiouville.isDirichletEigenpair1D_iff _ _ _ _ _).mp
      (SturmLiouville.isDirichletEigenpair1D_dirichletEigenfun1D (b := b) hd hℓ hn)
  let s₁ : ℝ := ℓ / (2 * (n : ℝ))
  have hs₁_oo : s₁ ∈ Set.Ioo 0 ℓ := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    dsimp [s₁]; exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
  let x₁ := euclideanFin1EquivReal.symm s₁
  have hx₁ : x₁ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr
    (by dsimp [x₁]; rw [euclideanFin1EquivReal_symm_apply]; exact hs₁_oo)
  have hφ_s₁ : φ s₁ ≠ 0 := by
    dsimp only [φ]
    rw [SturmLiouville.dirichletEigenfun1D_apply]
    simp only [s₁, show (n : ℝ) * Real.pi * (ℓ / (2 * n)) / ℓ = Real.pi / 2 by
      field_simp [hℓ.ne', Nat.cast_ne_zero.mpr hn.ne'], Real.sin_pi_div_two, mul_one]
    exact Real.exp_ne_zero _
  let γ : ℝ → ℝ := fun t ↦ u x₁ t / φ s₁
  have hu_sep : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ closure (openInterval1D ℓ),
      u x t = γ t * φ (x 0) := by
    intro t ht x hx
    have hslice := memEllipticKer_slice_of_common_sol hsol₁ hsol₂ ht
    rw [param1D_sub, show c₁ - c₂ = lam from hc_eq] at hslice
    by_cases hnt : ∃ y ∈ openInterval1D ℓ, u y t ≠ 0
    · obtain ⟨g_t, _, hg_eq, hpair_t⟩ :=
        dirichlet1D_ker_to_eigenpair hℓ (Or.inl hd.ne') hslice hnt
      obtain ⟨α, _, hα⟩ := SturmLiouville.eq_const_mul_dirichletEigenfun1D hd hℓ hn hpair_t
      have hs₁_eq : u x₁ t = α * φ s₁ := by
        have h' := (hg_eq (Set.Ioo_subset_Icc_self hs₁_oo)).trans
          (hα s₁ (Set.Ioo_subset_Icc_self hs₁_oo))
        rwa [unlift1D_apply] at h'
      have hα_eq : γ t = α := by dsimp [γ]; rw [hs₁_eq, mul_div_cancel_right₀ _ hφ_s₁]
      rw [closure_openInterval1D hℓ] at hx
      have hx_eq := (hg_eq hx).trans (hα (x 0) hx)
      conv_lhs at hx_eq =>
        rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x,
          euclideanFin1EquivReal.symm_apply_apply]
      rw [hα_eq]; exact hx_eq
    · push Not at hnt
      obtain ⟨g_t, hg_cd, hg_eq, _⟩ :=
        memEllipticKer_openInterval1D_eqOn_contDiff hℓ (Or.inl hd.ne') hslice
      have hg_Ioo : Set.EqOn g_t 0 (Set.Ioo 0 ℓ) := fun s hs ↦ by
        rw [← hg_eq (Set.Ioo_subset_Icc_self hs), unlift1D_apply]
        exact hnt (euclideanFin1EquivReal.symm s) (mem_openInterval1D_iff.mpr
          (by simpa only [euclideanFin1EquivReal_symm_apply] using hs))
      have hg_Icc : Set.EqOn g_t 0 (Set.Icc 0 ℓ) :=
        hg_Ioo.of_subset_closure hg_cd.continuous.continuousOn continuousOn_const
          Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge
      have hux1 : u x₁ t = 0 := by
        have h' := (hg_eq (Set.Ioo_subset_Icc_self hs₁_oo)).trans
          (hg_Icc (Set.Ioo_subset_Icc_self hs₁_oo))
        rwa [unlift1D_apply] at h'
      have hγt : γ t = 0 := by dsimp [γ]; rw [hux1, zero_div]
      rw [closure_openInterval1D hℓ] at hx
      have hux : u x t = 0 := by
        have h' := (hg_eq hx).trans (hg_Icc hx)
        rwa [unlift1D_apply, ← euclideanFin1EquivReal_apply x,
          euclideanFin1EquivReal.symm_apply_apply] at h'
      rw [hux, hγt, zero_mul]
  have hγ_ne : γ t₀ ≠ 0 := by
    obtain ⟨x₀, hx₀, hne0⟩ := hu_ne
    intro h0
    have hval := hu_sep t₀ ht₀ x₀ (subset_closure hx₀)
    rw [h0, zero_mul] at hval
    exact hne0 hval
  have hpde := ((isLinearParabolicSol_iff ..).mp hsol₁).2.2.1
  let γ'₀ : ℝ := ellipticOp (param1D d₁ b₁ c₁) (fun y ↦ u y t₀) x₁ / φ s₁
  have hγ_diff : HasDerivAt γ γ'₀ t₀ :=
    ((hpde x₁ hx₁ t₀ ht₀).div_const (φ s₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hrel_open : Set.EqOn (fun s ↦ γ t₀ * (b₁ * d - d₁ * b) * deriv φ s)
      (fun s ↦ (d * γ'₀ - γ t₀ * (d * c₁ - d₁ * lam)) * φ s) (Set.Ioo 0 ℓ) := fun s hs ↦ by
    let xs := euclideanFin1EquivReal.symm s
    have hxs : xs ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr
      (by dsimp [xs]; rw [euclideanFin1EquivReal_symm_apply]; exact hs)
    have hev : u xs =ᶠ[nhds t₀] fun t ↦ γ t * φ s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
      have h' := hu_sep t ht xs (subset_closure hxs)
      simpa only [xs, euclideanFin1EquivReal_symm_apply] using h'
    have hs_der := hpde xs hxs t₀ ht₀
    have hdt : HasDerivAt (u xs) (γ'₀ * φ s) t₀ :=
      (hγ_diff.mul_const (φ s)).congr_of_eventuallyEq hev
    have hcong : ellipticOp (param1D d₁ b₁ c₁) (fun y ↦ u y t₀) xs =
        ellipticOp (param1D d₁ b₁ c₁) (lift1D (γ t₀ • φ)) xs :=
      ellipticOp_congr_of_isOpen (isOpen_openInterval1D ℓ) (param1D d₁ b₁ c₁)
        (fun y hy ↦ by simpa [lift1D_apply] using hu_sep t₀ ht₀ y (subset_closure hy)) hxs
    have huniq : γ'₀ * φ s = ellipticOp (param1D d₁ b₁ c₁) (lift1D (γ t₀ • φ)) xs :=
      (hdt.unique hs_der).trans hcong
    rw [ellipticOp_param1D_lift1D, show xs 0 = s by simp [xs],
      SturmLiouville.advDiffOp1D_fun_smul _ _ _ _ hφ_smooth.contDiffAt,
      SturmLiouville.advDiffOp1D_apply] at huniq
    have hode_s := hφ_ode s (Set.Ioo_subset_Icc_self hs)
    rw [SturmLiouville.advDiffOp1D_apply] at hode_s
    dsimp only [d, b, φ, lam] at huniq hode_s ⊢
    linear_combination -(d₁ - d₂) * huniq - d₁ * γ t₀ * hode_s
  have h0_eq : γ t₀ * (b₁ * d - d₁ * b) * deriv φ 0 =
      (d * γ'₀ - γ t₀ * (d * c₁ - d₁ * lam)) * φ 0 :=
    hrel_open.of_subset_closure
      (continuous_const.mul (hφ_smooth.deriv' (n := 1)).continuous).continuousOn
      (continuous_const.mul hφ_smooth.continuous).continuousOn
      Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge ⟨le_rfl, hℓ.le⟩
  change _ = _ * SturmLiouville.dirichletEigenfun1D ℓ (d₁ - d₂) b n 0 at h0_eq
  rw [hφ0, mul_zero] at h0_eq
  have hderiv_φ0 : deriv φ 0 = n * Real.pi / ℓ := by
    have hexp0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(b * s / (2 * d)))) (-(b / (2 * d))) 0 := by
      refine ((hasDerivAt_rexp_mul_ds (-(b / (2 * d))) 0).congr_of_eventuallyEq
        ?_).congr_deriv (by simp)
      filter_upwards with s; congr 1; ring
    have hsin0 : HasDerivAt (fun s : ℝ ↦ Real.sin (n * Real.pi * s / ℓ)) (n * Real.pi / ℓ) 0 := by
      have h1 := (((hasDerivAt_id' (0 : ℝ)).const_mul (n * Real.pi / ℓ)).congr_deriv
        (mul_one _)).sin
      refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by simp)
      filter_upwards with s; congr 1; ring
    dsimp only [φ]; rw [SturmLiouville.dirichletEigenfun1D_def]
    exact ((hexp0.fun_mul hsin0).congr_deriv (by simp)).deriv
  rw [hderiv_φ0] at h0_eq
  have hfreq_pos : 0 < (n : ℝ) * Real.pi / ℓ := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  have hdiff_zero : b₁ * d - d₁ * b = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h0_eq).resolve_right hfreq_pos.ne')).resolve_left hγ_ne
  refine ⟨n, hn, hc_eq, ⟨γ, hγ_ne, hu_sep⟩, hdiff_zero, by dsimp [d, b] at hdiff_zero; linarith,
    fun hd₁ hd₂ hb₁_ne ↦ ?_⟩
  have hb₂_eq : b₂ = (d₂ / d₁) * b₁ := by
    rw [div_mul_eq_mul_div, eq_div_iff hd₁.ne']; dsimp [d, b] at hdiff_zero; linarith
  rw [hb₂_eq]
  have hsq : 0 < b₁ ^ 2 := sq_pos_of_ne_zero hb₁_ne
  have hrat : 0 < d₂ / d₁ := div_pos hd₂ hd₁
  nlinarith

/-- Compiling disproof of the printed Case II shared-trajectory exponent (`main.tex:623`). -/
theorem dirichlet_drift_printed_exponent_counterexample :
    let lam := SturmLiouville.dirichletEigenval1D Real.pi 2 0 1
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ 1 * SturmLiouville.dirichletEigenfun1D Real.pi 2 0 1 (x 0)
    let u_printed : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun x t ↦ Real.exp ((3 - 3 * lam) * t) *
        SturmLiouville.dirichletEigenfun1D Real.pi 2 0 1 (x 0)
    lam = 2 ∧
      ¬ IsLinearParabolicSol (openInterval1D Real.pi) 1
        (dirichletBC (boundary1D Real.pi)) (param1D 3 0 3) u₀ u_printed ∧
      IsLinearParabolicSol (openInterval1D Real.pi) 1
        (dirichletBC (boundary1D Real.pi)) (param1D 3 0 3) u₀
        (dirichletDriftModeSol Real.pi 2 0 3 3 1 1) ∧
      IsLinearParabolicSol (openInterval1D Real.pi) 1
        (dirichletBC (boundary1D Real.pi)) (param1D 1 0 1) u₀
        (dirichletDriftModeSol Real.pi 2 0 3 3 1 1) := by
  intro lam u₀ u_printed
  have hlam : lam = 2 := by
    dsimp [lam]; rw [SturmLiouville.dirichletEigenval1D_apply]
    field_simp [Real.pi_ne_zero]; norm_num
  have hpair := isLinearParabolicSol_dirichletDriftModeSol_pair (ℓ := Real.pi)
    (d₁ := 3) (b₁ := 0) (c₁ := 3) (d₂ := 1) (b₂ := 0) (c₂ := 1) (n := 1)
    Real.pi_pos (by norm_num) (by norm_num) zero_lt_one (by ring)
    (by rw [show (3 : ℝ) - 1 = 2 by norm_num, sub_zero]; exact hlam.symm) 1 1
  simp only [show (3 : ℝ) - 1 = 2 by norm_num, sub_zero] at hpair
  refine ⟨hlam, fun hbad ↦ ?_, hpair.2.1, hpair.2.2⟩
  rw [isLinearParabolicSol_iff] at hbad
  let x₀ := euclideanFin1EquivReal.symm (Real.pi / 2)
  have hx₀ : x₀ ∈ openInterval1D Real.pi := mem_openInterval1D_iff.mpr (by
    dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]
    exact ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩)
  have hpde := hbad.2.2.1 x₀ hx₀ (1 / 2) (by norm_num)
  have hφ_eq : SturmLiouville.dirichletEigenfun1D Real.pi 2 0 1 = Real.sin := by
    ext s; rw [SturmLiouville.dirichletEigenfun1D_apply]; simp [Real.pi_ne_zero]
  have hu_eq : (fun y ↦ u_printed y (1 / 2)) =
      lift1D ((Real.exp ((3 - 3 * lam) * (1 / 2))) •
        SturmLiouville.dirichletEigenfun1D Real.pi 2 0 1) := by
    ext y; rw [lift1D_apply]; rfl
  have hspatial : ellipticOp (param1D 3 0 3) (fun y ↦ u_printed y (1 / 2)) x₀ = 0 := by
    rw [hu_eq, hφ_eq, ellipticOp_param1D_lift1D,
      SturmLiouville.advDiffOp1D_fun_smul _ _ _ _ Real.contDiff_sin.contDiffAt,
      SturmLiouville.advDiffOp1D_apply, euclideanFin1EquivReal_symm_apply,
      iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos, Real.sin_pi_div_two]
    ring
  rw [hspatial] at hpde
  have hfun : u_printed x₀ = fun t : ℝ ↦ Real.exp (-3 * t) := by
    ext t
    dsimp [u_printed]
    rw [hlam, hφ_eq, euclideanFin1EquivReal_symm_apply, Real.sin_pi_div_two, mul_one]
    congr 1; ring
  rw [hfun] at hpde
  exact (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))
    ((hasDerivAt_rexp_mul_ds (-3) (1 / 2)).unique hpde)

/-- Non-transitivity of `AuxRelated` under 1D Dirichlet boundary conditions on unified
`openInterval1D Real.pi`: $A_1 = (3, 0, 5)$, $A_2 = (2, 0, 4)$, and $A_3 = (1, 0, 0)$ satisfy
`AuxRelated ... A₁ A₂`, `AuxRelated ... A₂ A₃`, and $A_1 \neq A_3$, yet `¬ AuxRelated ... A₁ A₃`.
-/
theorem auxRelated_dirichlet_not_transitive :
    let Ω := openInterval1D Real.pi
    let bc := dirichletBC (boundary1D Real.pi)
    let A₁ := param1D 3 0 5
    let A₂ := param1D 2 0 4
    let A₃ := param1D 1 0 0
    AuxRelated Ω bc A₁ A₂ ∧ AuxRelated Ω bc A₂ A₃ ∧ A₁ ≠ A₃ ∧ ¬ AuxRelated Ω bc A₁ A₃ := by
  intro Ω bc A₁ A₂ A₃
  have h12 : AuxRelated Ω bc A₁ A₂ := by
    rw [auxRelated_iff_sub_mem_of_le (by dsimp [A₁, A₂]; norm_num),
      show A₁ - A₂ = param1D 1 0 1 by dsimp [A₁, A₂]; rw [param1D_sub]; norm_num,
      dirichlet1D_noDrift_auxKernel_iff Real.pi_pos zero_le_one]
    exact Or.inr ⟨zero_lt_one, 1, zero_lt_one, by field_simp [Real.pi_ne_zero]; norm_num⟩
  have h23 : AuxRelated Ω bc A₂ A₃ := by
    rw [auxRelated_iff_sub_mem_of_le (by dsimp [A₂, A₃]; norm_num),
      show A₂ - A₃ = param1D 1 0 4 by dsimp [A₂, A₃]; rw [param1D_sub]; norm_num,
      dirichlet1D_noDrift_auxKernel_iff Real.pi_pos zero_le_one]
    exact Or.inr ⟨zero_lt_one, 2, by decide, by field_simp [Real.pi_ne_zero]; norm_num⟩
  refine ⟨h12, h23, fun h ↦ by have h1 := (param1D_inj.mp h).1; norm_num at h1, ?_⟩
  rw [auxRelated_iff_sub_mem_of_le (by dsimp [A₁, A₃]; norm_num),
    show A₁ - A₃ = param1D 2 0 5 by dsimp [A₁, A₃]; rw [param1D_sub]; norm_num,
    dirichlet1D_noDrift_auxKernel_iff Real.pi_pos (by norm_num)]
  rintro (⟨h2, _⟩ | ⟨_, n, _, h5⟩)
  · norm_num at h2
  · rw [mul_div_cancel_right₀ _ Real.pi_ne_zero] at h5
    have hn_sq : 2 * (n : ℝ) ^ 2 = 5 := by linarith
    rcases le_or_gt n 1 with hn1 | hn2
    · have : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
      nlinarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith

end Papers.arxiv_2411_17553
