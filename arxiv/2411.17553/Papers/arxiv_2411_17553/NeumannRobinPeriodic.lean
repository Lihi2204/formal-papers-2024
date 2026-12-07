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

public import PaperLib.Analysis.PDE.SturmLiouville.RobinPeriodic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2411_17553.HomogeneousOperator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neumann, Robin, and Periodic Boundary Conditions for 1D Parabolic Identifiability

This module formalizes the one-dimensional homogeneous Neumann, Robin, and $2\pi$-periodic
boundary-value analyses for structural identifiability of constant-coefficient advection--diffusion
--reaction parabolic PDEs on unified `Interval1DBridge` carriers under standard Lean axioms:

1. **Neumann condition**: full unlifted kernel and identifiable set classifications
   (`neumann1D_auxKernel_iff`, `neumann1D_identifiableAuxSet_iff`), constant-IC well-posed flow
   non-identifiability in $(d, b)$ vs. distinguishability in $c$
   (`neumann1D_const_isLinearParabolicSol`, `neumann1D_const_nonidentifiable`,
   `neumann1D_const_nonidentifiable_flow_witness`), excited shared modes
   (`neumann1D_excited_shared_sol`), and Step 4 $\mathcal{A}_{\mathrm{NI}}^+$ vs.
   $\mathcal{A}_{\mathrm{NI}}^-$ classification (`neumann1D_mem_auxNonIdentifiableNonnegSet_iff`).
2. **Robin condition**: co-oriented $d_1 = d_2$ shared trajectory
   (`robin1D_coOriented_zero_diff_shared_sol`), unlifted outward-normal $d = 0, b \neq 0$ kernel
   triviality (`robin1D_outward_zero_diff_trivial`) and direct disproof of $\mathrm{e}^{-x/\sigma}$
   (`robin1D_outward_zero_diff_exp_counterexample`), complete outward-normal `auxKernelSet` and
   `identifiableAuxSet` classifications (`robin1D_outward_auxKernel_iff`,
   `robin1D_outward_identifiableAuxSet_iff`), positivity, simplicity, complete Dirichlet-interlacing
   enumeration (`robin1D_outward_interlacing_seq`), proportional-drift shared mode trajectories
   (`robin1D_outward_shared_mode_sol`), Step 4 ground-state vs. excited-mode classification
   (`robin1D_outward_mem_auxNonIdentifiableNonnegSet_iff`), and the $\sigma = -\ell/2 < 0$
   zero-eigenvalue counterexample (`robin1D_neg_sigma_zero_eigenval_counterexample`).
3. **Periodic condition**: drift-free $2\pi$-periodic kernel classification
   `periodic1D_noDrift_auxKernel_iff`, multiplicity-2 eigenspace
   `periodic1D_pos_eigenspace_cos_sin`, shared mode family `periodic1D_shared_cos_sin_sol`, 2-IC
   failure vs. 3-IC identifiability (`periodic1D_two_independent_ICs_not_identifiable`,
   `periodic1D_three_independent_ICs_identifiable`), and drift spectral collapse to $\{0\}$ when
   $b \neq 0$ (`periodic1D_drift_spectral_collapse_counterexample`).

## Main declarations

* `Papers.«arxiv-2411.17553».neumann1D_auxKernel_iff`,
  `Papers.«arxiv-2411.17553».neumann1D_identifiableAuxSet_iff`,
  `Papers.«arxiv-2411.17553».neumann1D_const_isLinearParabolicSol`,
  `Papers.«arxiv-2411.17553».neumann1D_const_nonidentifiable`,
  `Papers.«arxiv-2411.17553».neumann1D_excited_shared_sol`,
  `Papers.«arxiv-2411.17553».neumann1D_mem_auxNonIdentifiableNonnegSet_iff`.
* `Papers.«arxiv-2411.17553».robin1D_coOriented_zero_diff_shared_sol`,
  `Papers.«arxiv-2411.17553».robin1D_outward_zero_diff_trivial`,
  `Papers.«arxiv-2411.17553».robin1D_outward_zero_diff_exp_counterexample`,
  `Papers.«arxiv-2411.17553».robin1D_outward_pos_of_auxKernel`,
  `Papers.«arxiv-2411.17553».robin1D_outward_zero_not_eigenval`,
  `Papers.«arxiv-2411.17553».robin1D_outward_eigenspace_one_dim`,
  `Papers.«arxiv-2411.17553».robin1D_outward_auxKernel_iff`,
  `Papers.«arxiv-2411.17553».robin1D_outward_identifiableAuxSet_iff`,
  `Papers.«arxiv-2411.17553».robin1D_outward_interlacing_seq`,
  `Papers.«arxiv-2411.17553».robin1D_outward_const_not_memEllipticKer`,
  `Papers.«arxiv-2411.17553».robin1D_outward_shared_mode_sol`,
  `Papers.«arxiv-2411.17553».robin1D_outward_mem_auxNonIdentifiableNonnegSet_iff`,
  `Papers.«arxiv-2411.17553».robin1D_neg_sigma_zero_eigenval_counterexample`.
* `Papers.«arxiv-2411.17553».periodic1D_noDrift_auxKernel_iff`,
  `Papers.«arxiv-2411.17553».periodic1D_pos_eigenspace_cos_sin`,
  `Papers.«arxiv-2411.17553».periodic1D_shared_cos_sin_sol`,
  `Papers.«arxiv-2411.17553».periodic1D_two_independent_ICs_not_identifiable`,
  `Papers.«arxiv-2411.17553».periodic1D_three_independent_ICs_identifiable`,
  `Papers.«arxiv-2411.17553».periodic1D_drift_spectral_collapse_counterexample`.

## Source correspondence

Formalizes `arXiv:2411.17553` (`main.tex`), Section 3.4
(lines 631--687: Neumann lines 635--658, Robin lines 659--679, Periodic lines 680--687).

## Formalization notes

Statement formalization notes (detailed in `README.md#formalization-notes`):
1. Section 3.4.2 (`main.tex:659-671`): $(\mathrm{e}^{-x/\sigma}, b/\sigma)$ satisfies co-oriented
   $\varphi + \sigma\varphi' = 0$ at both endpoints (`robin1D_coOriented_zero_diff_shared_sol`),
   whereas outward-normal `robinBC` rejects $\mathrm{e}^{-x/\sigma}$ at $x = 0$
   (`robin1D_outward_zero_diff_exp_counterexample`) and has trivial classical kernel when
   $d = 0, b \neq 0$ (`robin1D_outward_zero_diff_trivial`).
2. Section 3.4.2 (`main.tex:673-674`): excluding $0$ from the outward-normal Robin spectrum requires
   $\sigma > 0$; at $\sigma = -\ell/2 < 0$ ($b = 0$), $\lambda = 0$ has eigenfunction $x - \ell/2$
   (`robin1D_neg_sigma_zero_eigenval_counterexample`).
3. Section 3.4.3 (`main.tex:684`): when $d > 0$ and $b \neq 0$, no positive real $2\pi$-periodic
   eigenvalue exists and the real periodic spectrum collapses to $\{0\}$
   (`periodic1D_drift_spectral_collapse_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open InnerProductSpace Filter
open scoped RealInnerProductSpace Gradient Topology

private lemma nrp1D_hasDerivAt_rexp_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t :=
  (((hasDerivAt_id' t).const_mul r).congr_deriv (mul_one r)).exp.congr_deriv
    (mul_comm (Real.exp (r * t)) r)

private lemma nrp1D_shared_eigenmode_parabolic {ℓ T d₁ b₁ c₁ d₂ b₂ c₂ lam c₀ : ℝ} {φ : ℝ → ℝ}
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    (hd : 0 < d₁ - d₂) (hratio : d₁ * b₂ = d₂ * b₁) (hc : c₁ - c₂ = lam)
    (hφ : ContDiff ℝ 2 φ) (hbc : ∀ a : ℝ, bc (lift1D (fun s ↦ a * (c₀ * φ s))))
    (hode : ∀ t ∈ Set.Icc 0 ℓ, SturmLiouville.advDiffOp1D (d₁ - d₂) (b₁ - b₂) lam φ t = 0) :
    IsLinearParabolicSol (openInterval1D ℓ) T bc (param1D d₁ b₁ c₁)
      (lift1D (fun s ↦ c₀ * φ s))
      (fun x t ↦ Real.exp ((c₁ - d₁ * lam / (d₁ - d₂)) * t) * (c₀ * φ (x 0))) ∧
    IsLinearParabolicSol (openInterval1D ℓ) T bc (param1D d₂ b₂ c₂)
      (lift1D (fun s ↦ c₀ * φ s))
      (fun x t ↦ Real.exp ((c₁ - d₁ * lam / (d₁ - d₂)) * t) * (c₀ * φ (x 0))) := by
  set d := d₁ - d₂; set b := b₁ - b₂
  let ψ : ℝ → ℝ := fun s ↦ c₀ * φ s
  have hψ_smooth : ContDiff ℝ 2 ψ := hφ.const_smul c₀
  have hb₁ : d * b₁ = d₁ * b := by dsimp [d, b]; linear_combination hratio
  have hb₂ : d * b₂ = d₂ * b := by dsimp [d, b]; linear_combination hratio
  have hscale : ∀ dᵢ bᵢ cᵢ : ℝ, d * bᵢ = dᵢ * b → ∀ x ∈ openInterval1D ℓ,
      SturmLiouville.advDiffOp1D dᵢ bᵢ cᵢ ψ (x 0) = (cᵢ - dᵢ * lam / d) * ψ (x 0) := by
    intro dᵢ bᵢ cᵢ hbi x hx
    have hL := hode (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))
    rw [SturmLiouville.advDiffOp1D_apply] at hL
    have hbi' : bᵢ = dᵢ * b / d := by field_simp [hd.ne']; linarith
    have h2 : d * iteratedDeriv 2 φ (x 0) + b * deriv φ (x 0) = -lam * φ (x 0) := by linarith
    change SturmLiouville.advDiffOp1D dᵢ bᵢ cᵢ (c₀ • φ) (x 0) = _
    rw [SturmLiouville.advDiffOp1D_fun_smul dᵢ bᵢ cᵢ c₀ hφ.contDiffAt,
      SturmLiouville.advDiffOp1D_apply]
    calc
      c₀ * (dᵢ * iteratedDeriv 2 φ (x 0) + bᵢ * deriv φ (x 0) + cᵢ * φ (x 0))
          = c₀ * ((dᵢ / d) * (d * iteratedDeriv 2 φ (x 0) + b * deriv φ (x 0)) +
              cᵢ * φ (x 0)) := by rw [hbi']; field_simp [hd.ne']
      _ = c₀ * ((dᵢ / d) * (-lam * φ (x 0)) + cᵢ * φ (x 0)) := by rw [h2]
      _ = (cᵢ - dᵢ * lam / d) * ψ (x 0) := by dsimp [ψ]; field_simp [hd.ne']; ring
  have hrate_eq : c₂ - d₂ * lam / d = c₁ - d₁ * lam / d := by
    have hcd : c₁ = c₂ + lam := eq_add_of_sub_eq' hc
    field_simp [hd.ne']; rw [hcd]; dsimp [d]; ring
  have hsingle : ∀ dᵢ bᵢ cᵢ : ℝ, d * bᵢ = dᵢ * b →
      IsLinearParabolicSol (openInterval1D ℓ) T bc (param1D dᵢ bᵢ cᵢ) (lift1D ψ)
        (fun x t ↦ Real.exp ((cᵢ - dᵢ * lam / d) * t) * ψ (x 0)) := fun dᵢ bᵢ cᵢ hbi ↦ by
    have hsep := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T) (bc := bc)
      (d := dᵢ) (b := bᵢ) (c := cᵢ) (c₀ := 1) (μ := cᵢ - dᵢ * lam / d) hψ_smooth
      (fun a ↦ by simpa [ψ] using hbc a)
      fun x hx ↦ hscale dᵢ bᵢ cᵢ hbi x hx
    simpa only [lift1D_def, one_mul, ψ] using hsep
  refine ⟨hsingle d₁ b₁ c₁ hb₁, ?_⟩
  have hsol2 := hsingle d₂ b₂ c₂ hb₂
  rwa [hrate_eq] at hsol2

/-! ### 1. Homogeneous Neumann Boundary Condition (`main.tex` Section 3.4.1) -/

private lemma neumann1D_ker_lift_iff {ℓ d b c : ℝ} (hℓ : 0 < ℓ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (MemEllipticKer (openInterval1D ℓ) (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ))
        (param1D d b c) (lift1D φ) ∧
      ∃ x ∈ openInterval1D ℓ, lift1D φ x ≠ 0) ↔
      SturmLiouville.IsNeumannEigenpair1D ℓ d b c φ := by
  rw [memEllipticKer_iff, neumannBC_lift1D_iff_of_diff hℓ
    (hφ.differentiable (by norm_num) 0) (hφ.differentiable (by norm_num) ℓ),
    SturmLiouville.isNeumannEigenpair1D_iff]
  have hd2 : Continuous (iteratedDeriv 2 φ) := by
    rw [show iteratedDeriv 2 φ = deriv (deriv φ) by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact ((hφ.deriv' (n := 1)).deriv' (n := 0)).continuous
  have hcont : Continuous (SturmLiouville.advDiffOp1D d b c φ) := by
    rw [SturmLiouville.advDiffOp1D_def]
    exact ((continuous_const.mul hd2).add
      (continuous_const.mul (hφ.deriv' (n := 1)).continuous)).add
      (continuous_const.mul hφ.continuous)
  constructor
  · rintro ⟨⟨_, _, ⟨h0, hℓ'⟩, hode⟩, x₀, hx₀, hne⟩
    have hIcc : ∀ t ∈ Set.Icc 0 ℓ, SturmLiouville.advDiffOp1D d b c φ t = 0 :=
      Set.EqOn.of_subset_closure (fun t ht ↦ by
        have h' := hode (euclideanFin1EquivReal.symm t)
          (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using ht))
        rwa [ellipticOp_param1D_lift1D, euclideanFin1EquivReal_symm_apply] at h')
        hcont.continuousOn continuousOn_const Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge
    rw [lift1D_apply] at hne
    exact ⟨hφ, hIcc, h0, hℓ', x₀ 0, Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx₀), hne⟩
  · rintro ⟨_, hode, h0, hℓ', s₀, hs₀, hne⟩
    have hne_oo : ∃ t ∈ Set.Ioo 0 ℓ, φ t ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Set.EqOn.of_subset_closure hall hφ.continuous.continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge hs₀)
    obtain ⟨t₀, ht₀, ht₀_ne⟩ := hne_oo
    exact ⟨⟨(contDiff_lift1D_iff.mpr hφ).continuous.continuousOn,
      contDiffOn_lift1D hφ _, ⟨h0, hℓ'⟩, fun x hx ↦ by
        rw [ellipticOp_param1D_lift1D]
        exact hode (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))⟩,
      euclideanFin1EquivReal.symm t₀,
      mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using ht₀),
      by simpa only [lift1D_apply, euclideanFin1EquivReal_symm_apply] using ht₀_ne⟩

private lemma neumann1D_memEllipticKer_to_eigenpair {ℓ d b c : ℝ} (hℓ : 0 < ℓ)
    (hne_p : d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker : MemEllipticKer (openInterval1D ℓ)
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (param1D d b c) ψ)
    (hne : ∃ x ∈ openInterval1D ℓ, ψ x ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn (unlift1D ψ) g (Set.Icc 0 ℓ) ∧
      SturmLiouville.IsNeumannEigenpair1D ℓ d b c g := by
  obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ := memEllipticKer_openInterval1D_eqOn_contDiff hℓ hne_p hker
  have hbc : neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D (unlift1D ψ)) := by
    rw [lift1D_unlift1D]; exact ((memEllipticKer_iff _ _ _ _).mp hker).2.2.1
  obtain ⟨⟨hd0, hderiv0⟩, ⟨hdℓ, hderivℓ⟩⟩ := (neumannBC_lift1D_iff hℓ (unlift1D ψ)).mp hbc
  have hg_d0 : deriv g 0 = 0 :=
    (deriv_eq_of_eqOn_Icc_left hℓ hg_eq hd0 (hg_cd.differentiable (by norm_num) 0)).symm.trans
      hderiv0
  have hg_dℓ : deriv g ℓ = 0 :=
    (deriv_eq_of_eqOn_Icc_right hℓ hg_eq hdℓ (hg_cd.differentiable (by norm_num) ℓ)).symm.trans
      hderivℓ
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hx₀_oo := mem_openInterval1D_iff.mp hx₀
  have hg_ne : g (x₀ 0) ≠ 0 := by
    rw [← hg_eq (Set.Ioo_subset_Icc_self hx₀_oo), unlift1D_apply,
      ← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply]
    exact hx₀_ne
  exact ⟨g, hg_cd, hg_eq, (SturmLiouville.isNeumannEigenpair1D_iff _ _ _ _ _).mpr
    ⟨hg_cd, fun s _ ↦ hg_ode s, hg_d0, hg_dℓ, x₀ 0, Set.Ioo_subset_Icc_self hx₀_oo, hg_ne⟩⟩

/-- Complete unlifted spectral characterization of the homogeneous Neumann auxiliary kernel set
$\mathcal{A}$ on `openInterval1D ℓ` for $\ell > 0$ and $d \ge 0$. -/
theorem neumann1D_auxKernel_iff {ℓ d b c : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) :
    param1D d b c ∈ auxKernelSet (openInterval1D ℓ)
        (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) ↔
      c = 0 ∨ (0 < d ∧ ∃ n : ℕ, 1 ≤ n ∧ c = SturmLiouville.dirichletEigenval1D ℓ d b n) := by
  have hequiv :
      param1D d b c ∈ auxKernelSet (openInterval1D ℓ)
          (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) ↔
        SturmLiouville.IsNeumannEigenvalue1D ℓ d b c := by
    rw [mem_auxKernelSet_iff, SturmLiouville.isNeumannEigenvalue1D_iff_exists]
    simp only [param1D_fst, hd, true_and]
    constructor
    · rintro ⟨ψ, hker, hne⟩
      by_cases hzero : d = 0 ∧ b = 0 ∧ c = 0
      · rcases hzero with ⟨rfl, rfl, rfl⟩
        exact ⟨fun _ ↦ 1, SturmLiouville.isNeumannEigenpair1D_zero hℓ⟩
      · have hne_p : d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by tauto
        obtain ⟨g, _, _, hpair⟩ := neumann1D_memEllipticKer_to_eigenpair hℓ hne_p hker hne
        exact ⟨g, hpair⟩
    · rintro ⟨φ, heig⟩
      have hφ := (SturmLiouville.isNeumannEigenpair1D_iff _ _ _ _ _).mp heig |>.1
      obtain ⟨hker, hne⟩ := (neumann1D_ker_lift_iff hℓ hφ).mpr heig
      exact ⟨lift1D φ, hker, hne⟩
  rw [hequiv]
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [SturmLiouville.isNeumannEigenvalue1D_zero_diffusion_iff hℓ]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hlt, _⟩ ↦ False.elim (lt_irrefl 0 hlt)⟩
  · rw [SturmLiouville.isNeumannEigenvalue1D_iff hd_pos hℓ]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨n, hn, hc⟩ ↦ Or.inr ⟨hd_pos, n, hn, hc⟩,
      fun h ↦ h.elim Or.inl fun ⟨_, n, hn, hc⟩ ↦ Or.inr ⟨n, hn, hc⟩⟩

/-- Complete unlifted classification of the homogeneous Neumann identifiable auxiliary set
$\mathcal{R}$ on `openInterval1D ℓ` ($\ell > 0, d \ge 0$). -/
theorem neumann1D_identifiableAuxSet_iff {ℓ d b c : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) :
    param1D d b c ∈ identifiableAuxSet (openInterval1D ℓ)
        (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) ↔
      c ≠ 0 ∧ (d = 0 ∨ ∀ n : ℕ, 1 ≤ n → c ≠ SturmLiouville.dirichletEigenval1D ℓ d b n) := by
  rw [mem_identifiableAuxSet_iff, param1D_fst, neumann1D_auxKernel_iff hℓ hd]
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun ⟨hc, hne⟩ ↦ ⟨hd, ?_⟩⟩
  · refine ⟨fun hc0 ↦ hnot (Or.inl hc0), ?_⟩
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · exact Or.inl rfl
    · exact Or.inr fun n hn hce ↦ hnot (Or.inr ⟨hd_pos, n, hn, hce⟩)
  · rintro (hc0 | ⟨hd_pos, n, hn, hce⟩)
    · exact hc hc0
    · rcases hne with rfl | hfor
      · exact hd_pos.false
      · exact hfor n hn hce

/-- Spatially constant ODE trajectory under homogeneous Neumann boundary conditions:
$u(x, t) = y_0 \mathrm{e}^{c t}$ solves `IsLinearParabolicSol` simultaneously for all $(d, b)$. -/
theorem neumann1D_const_isLinearParabolicSol {ℓ T d b c y₀ : ℝ} (hℓ : 0 < ℓ) :
    IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (param1D d b c)
      (fun _ ↦ y₀) (fun _ t ↦ y₀ * Real.exp (c * t)) := by
  have hsol := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
    (bc := neumannBC (boundary1D ℓ) (outwardNormal1D ℓ))
    (d := d) (b := b) (c := c) (c₀ := 1) (μ := c) (φ := fun _ ↦ y₀) contDiff_const
    (fun a ↦ (neumannBC_lift1D_iff hℓ _).mpr
      ⟨⟨differentiable_const _ 0, by simp⟩, ⟨differentiable_const _ ℓ, by simp⟩⟩)
    (fun x _ ↦ by
      rw [SturmLiouville.advDiffOp1D_apply, iteratedDeriv_succ, iteratedDeriv_one]; simp)
  have hlift : lift1D (fun s : ℝ ↦ 1 * y₀) = fun _ ↦ y₀ := by ext; simp
  have hmul : (fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦ 1 * Real.exp (c * t) * y₀) =
      fun _ t ↦ y₀ * Real.exp (c * t) := funext fun _ ↦ funext fun _ ↦ by ring
  rwa [hlift, hmul] at hsol

/-- Non-identifiability of $(d, b) \in (0, \infty) \times \mathbb{R}$ and distinguishability of
distinct growth rates $c_1 \neq c_2$ from spatially constant initial data $u_0 \equiv y_0 \neq 0$
under homogeneous Neumann boundary conditions, derived strictly from PDE well-posedness
(`hflow` + `eq_of_isLinearParabolicSol_interval1D`). -/
theorem neumann1D_const_nonidentifiable {ℓ T y₀ : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (hy₀ : y₀ ≠ 0)
    {flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
      (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hflow : ∀ A ∈ posDiffDomain 1, IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) A (fun _ ↦ y₀) (flow A (fun _ ↦ y₀))) :
    (∀ d b c, 0 < d →
      ∀ x ∈ closure (openInterval1D ℓ), ∀ t ∈ Set.Ico 0 T,
        flow (param1D d b c) (fun _ ↦ y₀) x t = y₀ * Real.exp (c * t)) ∧
    (∀ d₁ b₁ d₂ b₂ c, 0 < d₁ → 0 < d₂ → (d₁, b₁) ≠ (d₂, b₂) →
      AreIndistinguishableOn (openInterval1D ℓ) T flow (fun _ ↦ y₀)
        (param1D d₁ b₁ c) (param1D d₂ b₂ c)) ∧
    (∀ d₁ b₁ c₁ d₂ b₂ c₂, 0 < d₁ → 0 < d₂ → c₁ ≠ c₂ →
      AreDistinguishableOn (openInterval1D ℓ) T flow (fun _ ↦ y₀)
        (param1D d₁ b₁ c₁) (param1D d₂ b₂ c₂)) := by
  have hformula : ∀ d b c, 0 < d → ∀ x ∈ closure (openInterval1D ℓ), ∀ t ∈ Set.Ico 0 T,
      flow (param1D d b c) (fun _ ↦ y₀) x t = y₀ * Real.exp (c * t) := fun d b c hd ↦
    eq_of_isLinearParabolicSol_interval1D hℓ (Or.inr (Or.inl rfl)) (by rw [param1D_fst]; exact hd)
      (hflow (param1D d b c) (mem_posDiffDomain_iff.mpr (by rw [param1D_fst]; exact hd)))
      (neumann1D_const_isLinearParabolicSol hℓ)
  refine ⟨hformula, ?_, ?_⟩
  · intro d₁ b₁ d₂ b₂ c hd₁ hd₂ hne
    rw [areIndistinguishableOn_iff]
    refine ⟨fun heq ↦ ?_, fun x hx t ht ↦ ?_⟩
    · obtain ⟨rfl, rfl, _⟩ := param1D_inj.mp heq; exact hne rfl
    · rw [hformula d₁ b₁ c hd₁ x (subset_closure hx) t ⟨ht.1.le, ht.2⟩,
        hformula d₂ b₂ c hd₂ x (subset_closure hx) t ⟨ht.1.le, ht.2⟩]
  · intro d₁ b₁ c₁ d₂ b₂ c₂ hd₁ hd₂ hc_ne
    rw [areDistinguishableOn_iff]
    let x₀ := euclideanFin1EquivReal.symm (ℓ / 2)
    have hx₀ : x₀ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr
      (by dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨half_pos hℓ, half_lt_self hℓ⟩)
    have ht₀ : T / 2 ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    refine ⟨fun heq ↦ hc_ne (param1D_inj.mp heq).2.2, x₀, hx₀, T / 2, ht₀, ?_⟩
    rw [hformula d₁ b₁ c₁ hd₁ x₀ (subset_closure hx₀) (T / 2) ⟨ht₀.1.le, ht₀.2⟩,
      hformula d₂ b₂ c₂ hd₂ x₀ (subset_closure hx₀) (T / 2) ⟨ht₀.1.le, ht₀.2⟩]
    exact fun hmul ↦ hc_ne (mul_right_cancel₀ (half_pos hT).ne'
      (Real.exp_injective (mul_left_cancel₀ hy₀ hmul)))

/-- Satisfiability witness showing that `hflow` in `neumann1D_const_nonidentifiable` is jointly
non-vacuous. -/
theorem neumann1D_const_nonidentifiable_flow_witness {ℓ T y₀ : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
    (hy₀ : y₀ ≠ 0) :
    let flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) →
        (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun A u₀ x t ↦ u₀ x * Real.exp (A.2.2 * t)
    (∀ A ∈ posDiffDomain 1, IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) A (fun _ ↦ y₀) (flow A (fun _ ↦ y₀))) ∧
    (∀ d₁ b₁ d₂ b₂ c, 0 < d₁ → 0 < d₂ → (d₁, b₁) ≠ (d₂, b₂) →
      AreIndistinguishableOn (openInterval1D ℓ) T flow (fun _ ↦ y₀)
        (param1D d₁ b₁ c) (param1D d₂ b₂ c)) := by
  intro flow
  have hflow : ∀ A ∈ posDiffDomain 1, IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) A (fun _ ↦ y₀) (flow A (fun _ ↦ y₀)) :=
    fun A _ ↦ by
      have heq : A = param1D A.1 (A.2.1 0) A.2.2 := by
        refine Prod.ext (param1D_fst ..).symm (Prod.ext ?_ (param1D_growth ..).symm)
        ext i; fin_cases i; exact (param1D_drift_zero ..).symm
      rw [heq]
      have hsol : IsLinearParabolicSol (openInterval1D ℓ) T
          (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (param1D A.1 (A.2.1 0) A.2.2)
          (fun _ ↦ y₀) (fun _ t ↦ y₀ * Real.exp (A.2.2 * t)) :=
        neumann1D_const_isLinearParabolicSol hℓ
      have hflow_eq : flow (param1D A.1 (A.2.1 0) A.2.2) (fun _ ↦ y₀) =
          fun _ t ↦ y₀ * Real.exp (A.2.2 * t) := by
        ext x t; dsimp [flow]; rw [param1D_growth]
      rwa [hflow_eq]
  exact ⟨hflow, (neumann1D_const_nonidentifiable hℓ hT hy₀ hflow).2.1⟩

/-- Excited Neumann mode shared parabolic trajectory ($n \ge 1$) when $d = d_1 - d_2 > 0$,
$d_1 b_2 = d_2 b_1$, and $c_1 - c_2 = \lambda_n^{\mathrm{D}}(d_1 - d_2, b_1 - b_2)$. -/
theorem neumann1D_excited_shared_sol {ℓ T d₁ b₁ c₁ d₂ b₂ c₂ c₀ : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hd : 0 < d₁ - d₂) (hn : 1 ≤ n) (hratio : d₁ * b₂ = d₂ * b₁)
    (hc : c₁ - c₂ = SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) (b₁ - b₂) n) :
    IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (param1D d₁ b₁ c₁)
      (lift1D (fun s ↦ c₀ * SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n s))
      (fun x t ↦ Real.exp ((c₁ - d₁ *
        SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) (b₁ - b₂) n / (d₁ - d₂)) * t) *
        (c₀ * SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n (x 0))) ∧
    IsLinearParabolicSol (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) (param1D d₂ b₂ c₂)
      (lift1D (fun s ↦ c₀ * SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n s))
      (fun x t ↦ Real.exp ((c₁ - d₁ *
        SturmLiouville.dirichletEigenval1D ℓ (d₁ - d₂) (b₁ - b₂) n / (d₁ - d₂)) * t) *
        (c₀ * SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n (x 0))) := by
  obtain ⟨hφ_smooth, hφ_ode, hφ'0, hφ'ℓ, _⟩ :=
    (SturmLiouville.isNeumannEigenpair1D_iff _ _ _ _ _).mp
      (SturmLiouville.isNeumannEigenpair1D_neumannEigenfun1D (b := b₁ - b₂) hd hℓ hn)
  refine nrp1D_shared_eigenmode_parabolic hd hratio hc hφ_smooth (fun a ↦ ?_) hφ_ode
  have hdiff_s : ∀ s, DifferentiableAt ℝ
      (fun t ↦ a * (c₀ * SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n t)) s :=
    fun s ↦ ((hφ_smooth.differentiable (by norm_num) s).const_mul c₀).const_mul a
  have hd_s : ∀ s, deriv
      (fun t ↦ a * (c₀ * SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n t)) s =
      a * (c₀ * deriv (SturmLiouville.neumannEigenfun1D ℓ (d₁ - d₂) (b₁ - b₂) n) s) :=
    fun s ↦ (((hφ_smooth.differentiable (by norm_num) s).hasDerivAt.const_mul c₀).const_mul a).deriv
  rw [neumannBC_lift1D_iff_of_diff hℓ (hdiff_s 0) (hdiff_s ℓ), hd_s 0, hd_s ℓ, hφ'0, hφ'ℓ,
    mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Neumann Step 4 nonnegative witness (`main.tex:573`, Figure 3a): for any nonzero pair
$(d, b) \neq (0, 0)$ with $d \ge 0$, `param1D d b 0 ∈ auxNonIdentifiableNonnegSet` on
`openInterval1D ℓ`. -/
theorem neumann1D_zero_mem_auxNonIdentifiableNonnegSet {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    (hne : d ≠ 0 ∨ b ≠ 0) (T : ℝ) :
    param1D d b 0 ∈ auxNonIdentifiableNonnegSet (openInterval1D ℓ) T
      (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) := by
  let Ω := openInterval1D ℓ
  let bc := neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)
  have hker : param1D d b 0 ∈ auxKernelSet Ω bc :=
    (neumann1D_auxKernel_iff hℓ hd).mpr (Or.inl rfl)
  have h1 := neumann1D_const_isLinearParabolicSol (ℓ := ℓ) (T := T) (d := d + 1) (b := b)
    (c := 0) (y₀ := 1) hℓ
  have h2 := neumann1D_const_isLinearParabolicSol (ℓ := ℓ) (T := T) (d := 1) (b := 0)
    (c := 0) (y₀ := 1) hℓ
  have hsub : param1D (d + 1) b 0 - param1D 1 0 0 = param1D d b 0 := by
    rw [param1D_sub]; congr 1 <;> ring
  have hdiff : param1D (d + 1) b 0 ≠ param1D 1 0 0 := fun heq ↦ by
    obtain ⟨hd0, hb0, _⟩ := param1D_inj.mp heq
    exact hne.elim (fun h ↦ h (by linarith)) (fun h ↦ h hb0)
  have hx₀ : euclideanFin1EquivReal.symm (ℓ / 2) ∈ Ω := mem_openInterval1D_iff.mpr (by
    rw [euclideanFin1EquivReal_symm_apply]; exact ⟨half_pos hℓ, half_lt_self hℓ⟩)
  refine (mem_auxNonIdentifiableNonnegSet_iff ..).mpr
    ⟨(mem_auxNonIdentifiableSet_iff ..).mpr ⟨hker, param1D (d + 1) b 0, param1D 1 0 0,
      fun _ ↦ 1, fun _ t ↦ 1 * Real.exp (0 * t),
      by rw [param1D_fst]; linarith, by rw [param1D_fst]; exact zero_lt_one,
      hdiff, hsub, ⟨_, hx₀, one_ne_zero⟩, h1, h2⟩,
      param1D (d + 1) b 0, param1D 1 0 0, fun _ ↦ 1, fun _ t ↦ 1 * Real.exp (0 * t),
      by rw [param1D_fst]; linarith, by rw [param1D_fst]; exact zero_lt_one,
      hdiff, hsub, ⟨_, hx₀, one_ne_zero⟩,
      fun _ _ _ _ ↦ mul_nonneg zero_le_one (Real.exp_pos _).le, h1, h2⟩

/-- Neumann Step 4 excited-mode exclusion: for $d > 0$, $\ell > 0$, $T > 0$, and $n \ge 1$,
`param1D d b (dirichletEigenval1D ℓ d b n)` never belongs to `auxNonIdentifiableNonnegSet`. -/
theorem neumann1D_pos_not_mem_auxNonIdentifiableNonnegSet {ℓ T d b : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hd : 0 < d) (hn : 1 ≤ n) :
    param1D d b (SturmLiouville.dirichletEigenval1D ℓ d b n) ∉
      auxNonIdentifiableNonnegSet (openInterval1D ℓ) T
        (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) := by
  intro hmem
  obtain ⟨_, _, _, u₀, u, _, _, _, hsub, hu₀_ne, hunn, h₁, h₂⟩ :=
    (mem_auxNonIdentifiableNonnegSet_iff ..).mp hmem
  obtain ⟨t₀, ht₀, x₀, hx₀, hu_ne⟩ := exists_slice_ne_zero_of_isLinearParabolicSol hT hu₀_ne h₁
  have hker := memEllipticKer_slice_of_common_sol h₁ h₂ ht₀
  rw [hsub] at hker
  obtain ⟨g, _, hg_eq, hpair⟩ := neumann1D_memEllipticKer_to_eigenpair hℓ (Or.inl hd.ne') hker
    ⟨x₀, hx₀, hu_ne⟩
  obtain ⟨α, hα_ne, hα⟩ := SturmLiouville.eq_const_mul_neumannEigenfun1D hd hℓ hn hpair
  obtain ⟨⟨s₁, hs₁, hpos₁⟩, ⟨s₂, hs₂, hneg₂⟩⟩ :=
    SturmLiouville.exists_pos_and_neg_neumannEigenfun1D_of_pos hd hℓ hn
  have hval_eq : ∀ s ∈ Set.Ioo 0 ℓ,
      u (euclideanFin1EquivReal.symm s) t₀ = α * SturmLiouville.neumannEigenfun1D ℓ d b n s :=
    fun s hs ↦ by
      have h' := (hg_eq (Set.Ioo_subset_Icc_self hs)).trans (hα s (Set.Ioo_subset_Icc_self hs))
      rwa [unlift1D_apply] at h'
  have hnn₁ := hunn (euclideanFin1EquivReal.symm s₁)
    (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using hs₁)) t₀
    ⟨ht₀.1.le, ht₀.2⟩
  have hnn₂ := hunn (euclideanFin1EquivReal.symm s₂)
    (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using hs₂)) t₀
    ⟨ht₀.1.le, ht₀.2⟩
  rw [hval_eq s₁ hs₁] at hnn₁
  rw [hval_eq s₂ hs₂] at hnn₂
  rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
  · linarith [mul_neg_of_neg_of_pos hα_neg hpos₁]
  · linarith [mul_neg_of_pos_of_neg hα_pos hneg₂]

/-- Neumann Step 4 exact characterization of $\mathcal{A}_{\mathrm{NI}}^+$ for $d > 0$:
only $\lambda_0 = 0$ (constant eigenfunction) yields nonnegative nontrivial shared solutions. -/
theorem neumann1D_mem_auxNonIdentifiableNonnegSet_iff {ℓ T d b c : ℝ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hd : 0 < d) :
    param1D d b c ∈ auxNonIdentifiableNonnegSet (openInterval1D ℓ) T
        (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) ↔
      c = 0 := by
  constructor
  · intro hmem
    have hker : param1D d b c ∈ auxKernelSet (openInterval1D ℓ)
        (neumannBC (boundary1D ℓ) (outwardNormal1D ℓ)) :=
      (mem_auxNonIdentifiableSet_iff.mp ((mem_auxNonIdentifiableNonnegSet_iff ..).mp hmem).1).1
    rcases (neumann1D_auxKernel_iff hℓ hd.le).mp hker with rfl | ⟨_, n, hn, hc⟩
    · rfl
    · rw [hc] at hmem
      exact False.elim (neumann1D_pos_not_mem_auxNonIdentifiableNonnegSet hℓ hT hd hn hmem)
  · rintro rfl
    exact neumann1D_zero_mem_auxNonIdentifiableNonnegSet hℓ hd.le (Or.inl hd.ne') T

/-! ### 2. Homogeneous Robin Boundary Condition (`main.tex` Section 3.4.2) -/

/-- Co-oriented Robin shared parabolic trajectory along $d_1 = d_2$ and
$c_1 - c_2 = (b_1 - b_2)/\sigma$ ($\sigma \neq 0$). -/
theorem robin1D_coOriented_zero_diff_shared_sol {ℓ T σ d₁ b₁ c₁ d₂ b₂ c₂ : ℝ}
    (hσ : σ ≠ 0) (hd : d₁ = d₂) (hc : c₁ - c₂ = (b₁ - b₂) / σ) :
    (∀ x : EuclideanSpace ℝ (Fin 1), ∀ t : ℝ,
      0 < Real.exp ((d₁ / σ ^ 2 - b₁ / σ + c₁) * t) * Real.exp (-(x 0 / σ))) ∧
    IsLinearParabolicSol (openInterval1D ℓ) T
      (robinBC (boundary1D ℓ) coOrientedNormal1D σ) (param1D d₁ b₁ c₁)
      (lift1D (fun s ↦ Real.exp (-(s / σ))))
      (fun x t ↦ Real.exp ((d₁ / σ ^ 2 - b₁ / σ + c₁) * t) * Real.exp (-(x 0 / σ))) ∧
    IsLinearParabolicSol (openInterval1D ℓ) T
      (robinBC (boundary1D ℓ) coOrientedNormal1D σ) (param1D d₂ b₂ c₂)
      (lift1D (fun s ↦ Real.exp (-(s / σ))))
      (fun x t ↦ Real.exp ((d₁ / σ ^ 2 - b₁ / σ + c₁) * t) * Real.exp (-(x 0 / σ))) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-(s / σ))
  have hφ_smooth : ContDiff ℝ 2 φ := Real.contDiff_exp.comp (contDiff_id.div_const σ).neg
  have hφ_d1 : ∀ s : ℝ, deriv φ s = -(1 / σ) * φ s := fun s ↦ by
    have h := nrp1D_hasDerivAt_rexp_mul (-(1 / σ)) s
    have hfn : (fun t : ℝ ↦ Real.exp (-(1 / σ) * t)) = φ := funext fun _ ↦ by
      dsimp only [φ]; congr 1; ring
    rw [hfn, congr_fun hfn s] at h; exact h.deriv
  have hφ_d2 : ∀ s : ℝ, iteratedDeriv 2 φ s = (1 / σ ^ 2) * φ s := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hφ_d1]
    have h := ((hφ_smooth.differentiable (by norm_num) s).hasDerivAt.const_mul (-(1 / σ))).deriv
    change deriv (fun x ↦ -(1 / σ) * φ x) s = _ at h; rw [h, hφ_d1 s]; field_simp [hσ]
  have hbc : ∀ a : ℝ,
      robinBC (boundary1D ℓ) coOrientedNormal1D σ (lift1D (fun s ↦ a * φ s)) := by
    intro a; rw [robinBC_coOriented_lift1D_iff]
    have hd_a : ∀ s : ℝ, deriv (fun t ↦ a * φ t) s = a * (-(1 / σ) * φ s) := fun s ↦ by
      change deriv (a • φ) s = _
      rw [deriv_const_smul a (hφ_smooth.differentiable (by norm_num) s), hφ_d1 s]; rfl
    have hda0 : DifferentiableAt ℝ (fun t ↦ a * φ t) 0 :=
      (hφ_smooth.const_smul a).differentiable (by norm_num) 0
    have hdaℓ : DifferentiableAt ℝ (fun t ↦ a * φ t) ℓ :=
      (hφ_smooth.const_smul a).differentiable (by norm_num) ℓ
    rw [hd_a 0, hd_a ℓ]
    exact ⟨⟨fun _ ↦ hda0, by field_simp [hσ]; ring⟩,
      ⟨fun _ ↦ hdaℓ, by field_simp [hσ]; ring⟩⟩
  have hode : ∀ dᵢ bᵢ cᵢ : ℝ, ∀ x ∈ openInterval1D ℓ,
      SturmLiouville.advDiffOp1D dᵢ bᵢ cᵢ φ (x 0) =
        (dᵢ / σ ^ 2 - bᵢ / σ + cᵢ) * φ (x 0) := fun dᵢ bᵢ cᵢ x _ ↦ by
    rw [SturmLiouville.advDiffOp1D_apply, hφ_d2 (x 0), hφ_d1 (x 0)]; field_simp [hσ]; ring
  have hr_eq : d₂ / σ ^ 2 - b₂ / σ + c₂ = d₁ / σ ^ 2 - b₁ / σ + c₁ := by
    have hb : b₁ - b₂ = (c₁ - c₂) * σ := by field_simp [hσ] at hc; linarith
    rw [← hd]; field_simp [hσ]; linear_combination σ * hb
  have hsingle : ∀ dᵢ bᵢ cᵢ : ℝ,
      IsLinearParabolicSol (openInterval1D ℓ) T (robinBC (boundary1D ℓ) coOrientedNormal1D σ)
        (param1D dᵢ bᵢ cᵢ) (lift1D φ)
        (fun x t ↦ Real.exp ((dᵢ / σ ^ 2 - bᵢ / σ + cᵢ) * t) * φ (x 0)) := fun dᵢ bᵢ cᵢ ↦ by
    have hsep := interval1D_isLinearParabolicSol_sep (Ω := openInterval1D ℓ) (T := T)
      (bc := robinBC (boundary1D ℓ) coOrientedNormal1D σ) (d := dᵢ) (b := bᵢ) (c := cᵢ) (c₀ := 1)
      (μ := dᵢ / σ ^ 2 - bᵢ / σ + cᵢ) hφ_smooth
      (fun a ↦ by simpa [one_mul] using hbc a) (hode dᵢ bᵢ cᵢ)
    simpa only [lift1D_def, one_mul] using hsep
  refine ⟨fun x t ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _), hsingle d₁ b₁ c₁, ?_⟩
  have hsol2 := hsingle d₂ b₂ c₂
  rwa [hr_eq] at hsol2

private lemma robin1D_outward_ker_lift_iff {ℓ σ d b c : ℝ} (hℓ : 0 < ℓ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    (MemEllipticKer (openInterval1D ℓ) (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
        (param1D d b c) (lift1D φ) ∧
      ∃ x ∈ openInterval1D ℓ, lift1D φ x ≠ 0) ↔
      SturmLiouville.IsRobinEigenpair1D ℓ σ d b c φ := by
  rw [memEllipticKer_iff, robinBC_outward_lift1D_iff_of_diff hℓ σ
    (hφ.differentiable (by norm_num) 0) (hφ.differentiable (by norm_num) ℓ),
    SturmLiouville.isRobinEigenpair1D_iff]
  have hd2 : Continuous (iteratedDeriv 2 φ) := by
    rw [show iteratedDeriv 2 φ = deriv (deriv φ) by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact ((hφ.deriv' (n := 1)).deriv' (n := 0)).continuous
  have hcont : Continuous (SturmLiouville.advDiffOp1D d b c φ) := by
    rw [SturmLiouville.advDiffOp1D_def]
    exact ((continuous_const.mul hd2).add
      (continuous_const.mul (hφ.deriv' (n := 1)).continuous)).add
      (continuous_const.mul hφ.continuous)
  constructor
  · rintro ⟨⟨_, _, ⟨h0, hℓ'⟩, hode⟩, x₀, hx₀, hne⟩
    have hIcc : ∀ t ∈ Set.Icc 0 ℓ, SturmLiouville.advDiffOp1D d b c φ t = 0 :=
      Set.EqOn.of_subset_closure (fun t ht ↦ by
        have h' := hode (euclideanFin1EquivReal.symm t)
          (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using ht))
        rwa [ellipticOp_param1D_lift1D, euclideanFin1EquivReal_symm_apply] at h')
        hcont.continuousOn continuousOn_const Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge
    rw [lift1D_apply] at hne
    exact ⟨hφ, hIcc, h0, hℓ', x₀ 0, Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx₀), hne⟩
  · rintro ⟨_, hode, h0, hℓ', s₀, hs₀, hne⟩
    have hne_oo : ∃ t ∈ Set.Ioo 0 ℓ, φ t ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Set.EqOn.of_subset_closure hall hφ.continuous.continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge hs₀)
    obtain ⟨t₀, ht₀, ht₀_ne⟩ := hne_oo
    exact ⟨⟨(contDiff_lift1D_iff.mpr hφ).continuous.continuousOn,
      contDiffOn_lift1D hφ _, ⟨h0, hℓ'⟩, fun x hx ↦ by
        rw [ellipticOp_param1D_lift1D]
        exact hode (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx))⟩,
      euclideanFin1EquivReal.symm t₀,
      mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using ht₀),
      by simpa only [lift1D_apply, euclideanFin1EquivReal_symm_apply] using ht₀_ne⟩

private lemma robin1D_outward_memEllipticKer_to_eigenpair {ℓ σ d b c : ℝ} (hℓ : 0 < ℓ)
    (hσ : σ ≠ 0) (hne_p : d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker : MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d b c) ψ)
    (hne : ∃ x ∈ openInterval1D ℓ, ψ x ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn (unlift1D ψ) g (Set.Icc 0 ℓ) ∧
      SturmLiouville.IsRobinEigenpair1D ℓ σ d b c g := by
  obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ := memEllipticKer_openInterval1D_eqOn_contDiff hℓ hne_p hker
  have hbc : robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D (unlift1D ψ)) := by
    rw [lift1D_unlift1D]; exact ((memEllipticKer_iff _ _ _ _).mp hker).2.2.1
  obtain ⟨⟨hd0, hbc0⟩, ⟨hdℓ, hbcℓ⟩⟩ := (robinBC_outward_lift1D_iff hℓ σ (unlift1D ψ)).mp hbc
  have hg_d0 : deriv g 0 = deriv (unlift1D ψ) 0 :=
    (deriv_eq_of_eqOn_Icc_left hℓ hg_eq (hd0 hσ) (hg_cd.differentiable (by norm_num) 0)).symm
  have hg_dℓ : deriv g ℓ = deriv (unlift1D ψ) ℓ :=
    (deriv_eq_of_eqOn_Icc_right hℓ hg_eq (hdℓ hσ) (hg_cd.differentiable (by norm_num) ℓ)).symm
  have hg0 : g 0 - σ * deriv g 0 = 0 := by
    rw [← hg_eq ⟨le_rfl, hℓ.le⟩, hg_d0]; exact hbc0
  have hgℓ : g ℓ + σ * deriv g ℓ = 0 := by
    rw [← hg_eq ⟨hℓ.le, le_rfl⟩, hg_dℓ]; exact hbcℓ
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hx₀_oo := mem_openInterval1D_iff.mp hx₀
  have hg_ne : g (x₀ 0) ≠ 0 := by
    rw [← hg_eq (Set.Ioo_subset_Icc_self hx₀_oo), unlift1D_apply,
      ← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply]
    exact hx₀_ne
  exact ⟨g, hg_cd, hg_eq, (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mpr
    ⟨hg_cd, fun s _ ↦ hg_ode s, hg0, hgℓ, x₀ 0, Set.Ioo_subset_Icc_self hx₀_oo, hg_ne⟩⟩

/-- Unlifted outward-normal zero-diffusion contrast: when $\ell > 0$, $d = 0$, and $b \neq 0$,
every classical element of `MemEllipticKer (openInterval1D ℓ) (robinBC (boundary1D ℓ)
(outwardNormal1D ℓ) σ) (param1D 0 b c)` vanishes on $\overline{(0, \ell)}$ for any
$\sigma \in \mathbb{R}$. -/
theorem robin1D_outward_zero_diff_trivial {ℓ σ b c : ℝ} (hℓ : 0 < ℓ) (hb : b ≠ 0)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker : MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D 0 b c) ψ) :
    ∀ x ∈ closure (openInterval1D ℓ), ψ x = 0 := by
  intro x hx
  by_contra hx_ne
  have hne_oo : ∃ x₀ ∈ openInterval1D ℓ, ψ x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hcont : ContinuousOn ψ (closure (openInterval1D ℓ)) :=
      ((memEllipticKer_iff _ _ _ _).mp hker).1
    exact hx_ne (Set.EqOn.of_subset_closure hall hcont continuousOn_const
      subset_closure subset_rfl hx)
  rcases eq_or_ne σ 0 with rfl | hσ
  · obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ :=
      memEllipticKer_openInterval1D_eqOn_contDiff hℓ (Or.inr (Or.inl hb)) hker
    have hbc_d : dirichletBC (boundary1D ℓ) (lift1D (unlift1D ψ)) := by
      rw [lift1D_unlift1D, ← robinBC_zero_iff_dirichletBC (boundary1D ℓ) (outwardNormal1D ℓ)]
      exact ((memEllipticKer_iff _ _ _ _).mp hker).2.2.1
    have hg0 : g 0 = 0 :=
      (hg_eq ⟨le_rfl, hℓ.le⟩).symm.trans ((dirichletBC_lift1D_iff ℓ _).mp hbc_d).1
    have hg_zero : ∀ s ∈ Set.Icc 0 ℓ, g s = 0 :=
      SturmLiouville.not_isDirichletEigenvalue1D_zero_diffusion hℓ (hg_cd.of_le one_le_two)
        (fun s _ ↦ by have h := hg_ode s; rwa [SturmLiouville.advDiffOp1D_apply, zero_mul,
          zero_add] at h) hg0 (Or.inl hb)
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne_oo
    have hx₀_oo := mem_openInterval1D_iff.mp hx₀
    have h0 := (hg_eq (Set.Ioo_subset_Icc_self hx₀_oo)).trans
      (hg_zero (x₀ 0) (Set.Ioo_subset_Icc_self hx₀_oo))
    rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x₀,
      euclideanFin1EquivReal.symm_apply_apply] at h0
    exact hx₀_ne h0
  · obtain ⟨g, _, _, hpair⟩ :=
      robin1D_outward_memEllipticKer_to_eigenpair hℓ hσ (Or.inr (Or.inl hb)) hker hne_oo
    exact SturmLiouville.not_isRobinEigenvalue1D_zero_diffusion_of_ne hℓ hb
      ((SturmLiouville.isRobinEigenvalue1D_iff _ _ _ _ _).mpr ⟨g, hpair⟩)

/-- Direct disproof of $\varphi_0(x) = \mathrm{e}^{-x/\sigma}$ under the outward-normal Robin
boundary condition at $x = 0$ (`main.tex:420-423, 659-671`): for $\ell > 0$ and $\sigma \neq 0$,
$\varphi_0(0) - \sigma\varphi_0'(0) = 2 \neq 0$. -/
theorem robin1D_outward_zero_diff_exp_counterexample {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : σ ≠ 0) :
    ¬ robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ
      (lift1D (fun s ↦ Real.exp (-(s / σ)))) := by
  have hsm : ContDiff ℝ 2 (fun s : ℝ ↦ Real.exp (-(s / σ))) :=
    Real.contDiff_exp.comp (contDiff_id.div_const σ).neg
  rw [robinBC_outward_lift1D_iff_of_diff hℓ σ
    (hsm.differentiable (by norm_num) 0) (hsm.differentiable (by norm_num) ℓ)]
  rintro ⟨h0, _⟩
  have hderiv : deriv (fun s : ℝ ↦ Real.exp (-(s / σ))) 0 = -(1 / σ) := by
    have h := nrp1D_hasDerivAt_rexp_mul (-(1 / σ)) 0
    have hfn : (fun s : ℝ ↦ Real.exp (-(1 / σ) * s)) = fun s ↦ Real.exp (-(s / σ)) :=
      funext fun s ↦ by congr 1; ring
    rw [hfn] at h
    have h' := h.deriv
    simp only [mul_zero, Real.exp_zero, mul_one] at h'
    exact h'
  rw [zero_div, neg_zero, Real.exp_zero, hderiv] at h0
  have h2 : (2 : ℝ) = 0 := by
    have hmul : σ * -(1 / σ) = -1 := by field_simp [hσ]
    linarith
  norm_num at h2

/-- Strict positivity of every classical outward-normal Robin kernel growth rate $c$ when
$\ell > 0$, $\sigma > 0$, and $d > 0$. -/
theorem robin1D_outward_pos_of_auxKernel {ℓ σ d b c : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker : MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d b c) ψ)
    (hne : ∃ x ∈ openInterval1D ℓ, ψ x ≠ 0) :
    0 < c := by
  obtain ⟨g, _, _, hpair⟩ :=
    robin1D_outward_memEllipticKer_to_eigenpair hℓ hσ.ne' (Or.inl hd.ne') hker hne
  exact SturmLiouville.pos_of_isRobinEigenvalue1D hℓ hσ hd
    ((SturmLiouville.isRobinEigenvalue1D_iff ℓ σ d b c).mpr ⟨g, hpair⟩)

/-- Zero is never an outward-normal Robin auxiliary kernel growth rate when
$\ell > 0$, $\sigma > 0$, and $d > 0$. -/
theorem robin1D_outward_zero_not_eigenval {ℓ σ d b : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) :
    param1D d b 0 ∉
      auxKernelSet (openInterval1D ℓ) (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) := by
  intro hmem
  obtain ⟨_, ψ, hker, hne⟩ := (mem_auxKernelSet_iff ..).mp hmem
  exact (robin1D_outward_pos_of_auxKernel hℓ hσ hd hker hne).false

/-- One-dimensional simplicity of unlifted outward-normal Robin eigenspaces on
$\overline{(0, \ell)}$ for $\ell > 0$, $\sigma \neq 0$, and $d > 0$. -/
theorem robin1D_outward_eigenspace_one_dim {ℓ σ d b c : ℝ} (hℓ : 0 < ℓ) (hσ : σ ≠ 0) (hd : 0 < d)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker₁ : MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d b c) ψ₁)
    (hne₁ : ∃ x ∈ openInterval1D ℓ, ψ₁ x ≠ 0)
    (hker₂ : MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d b c) ψ₂) :
    ∃ α : ℝ, ∀ x ∈ closure (openInterval1D ℓ), ψ₂ x = α * ψ₁ x := by
  obtain ⟨g₁, _, hg₁, hpair₁⟩ :=
    robin1D_outward_memEllipticKer_to_eigenpair hℓ hσ (Or.inl hd.ne') hker₁ hne₁
  by_cases hne₂ : ∃ x ∈ openInterval1D ℓ, ψ₂ x ≠ 0
  · obtain ⟨g₂, _, hg₂, hpair₂⟩ :=
      robin1D_outward_memEllipticKer_to_eigenpair hℓ hσ (Or.inl hd.ne') hker₂ hne₂
    obtain ⟨α, hα⟩ := SturmLiouville.exists_smul_eq_of_isRobinEigenpair1D hℓ hd hpair₁ hpair₂
    refine ⟨α, fun x hx ↦ ?_⟩
    rw [closure_openInterval1D hℓ] at hx
    have hx₁ : ψ₁ x = g₁ (x 0) := by
      have h' := hg₁ hx
      conv_lhs at h' =>
        rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x,
          euclideanFin1EquivReal.symm_apply_apply]
      exact h'
    have hx₂ : ψ₂ x = g₂ (x 0) := by
      have h' := hg₂ hx
      conv_lhs at h' =>
        rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x,
          euclideanFin1EquivReal.symm_apply_apply]
      exact h'
    rw [hx₁, hx₂, hα (x 0) hx]
  · push Not at hne₂
    have hcont₂ : ContinuousOn ψ₂ (closure (openInterval1D ℓ)) :=
      ((memEllipticKer_iff _ _ _ _).mp hker₂).1
    exact ⟨0, fun x hx ↦ by
      rw [zero_mul]
      exact Set.EqOn.of_subset_closure hne₂ hcont₂ continuousOn_const subset_closure subset_rfl hx⟩

/-- Origin witness at $(0, 0, 0)$ for the outward-normal Robin auxiliary kernel set on
`openInterval1D ℓ` ($\ell > 0$, any $\sigma \in \mathbb{R}$). -/
theorem robin1D_outward_zero_origin_mem_auxKernelSet {ℓ σ : ℝ} (hℓ : 0 < ℓ) :
    param1D 0 0 0 ∈
      auxKernelSet (openInterval1D ℓ) (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) := by
  let φ : ℝ → ℝ := fun s ↦ s ^ 2 * (ℓ - s) ^ 2
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)
  have hderiv : ∀ s : ℝ, deriv φ s = 2 * s * (ℓ - s) ^ 2 - 2 * s ^ 2 * (ℓ - s) := fun s ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s :=
      (hasDerivAt_pow 2 s).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun r : ℝ ↦ (ℓ - r) ^ 2) (2 * (ℓ - s) * (-1)) s :=
      ((hasDerivAt_pow 2 (ℓ - s)).comp s ((hasDerivAt_const s ℓ).sub (hasDerivAt_id s)))
        |>.congr_deriv (by ring)
    exact ((hd1.mul hd2).congr_deriv (by ring)).deriv
  have hbc : robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D φ) := by
    rw [robinBC_outward_lift1D_iff_of_diff hℓ σ
      (hφ_cd.differentiable (by norm_num) 0) (hφ_cd.differentiable (by norm_num) ℓ)]
    simp [φ, hderiv]
  let x₀ := euclideanFin1EquivReal.symm (ℓ / 2)
  have hx₀ : x₀ ∈ openInterval1D ℓ := mem_openInterval1D_iff.mpr (by
    dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨half_pos hℓ, half_lt_self hℓ⟩)
  have hne : lift1D φ x₀ ≠ 0 := by
    have hhalf : ℓ - ℓ / 2 = ℓ / 2 := by ring
    simp only [lift1D_apply, x₀, euclideanFin1EquivReal_symm_apply, φ, hhalf]
    have hp : 0 < (ℓ / 2) ^ 2 * (ℓ / 2) ^ 2 := by positivity
    exact hp.ne'
  have hzero : param1D 0 0 0 = 0 := by
    refine Prod.ext (param1D_fst ..) (Prod.ext ?_ (param1D_growth ..))
    ext i; fin_cases i; exact param1D_drift_zero 0 0 0 0
  exact (mem_auxKernelSet_iff ..).mpr ⟨by rw [param1D_fst], lift1D φ,
    (memEllipticKer_iff _ _ _ _).mpr ⟨(contDiff_lift1D_iff.mpr hφ_cd).continuous.continuousOn,
      contDiffOn_lift1D hφ_cd _, hbc, fun x _ ↦ by rw [hzero, ellipticOp_param_zero]⟩,
    x₀, hx₀, hne⟩

/-- Complete unlifted characterization of the outward-normal Robin auxiliary kernel set
$\mathcal{A}$ on `openInterval1D ℓ` for $\ell > 0$, $\sigma > 0$, and $d \ge 0$. -/
theorem robin1D_outward_auxKernel_iff {ℓ σ d b c : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 ≤ d) :
    param1D d b c ∈ auxKernelSet (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) ↔
      (d = 0 ∧ b = 0 ∧ c = 0) ∨
        (0 < d ∧ SturmLiouville.IsRobinEigenvalue1D ℓ σ d b c) := by
  constructor
  · intro hmem
    obtain ⟨_, ψ, hker, hne⟩ := (mem_auxKernelSet_iff ..).mp hmem
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · by_cases hb : b ≠ 0
      · obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
        exact False.elim (hx₀_ne (robin1D_outward_zero_diff_trivial hℓ hb hker x₀
          (subset_closure hx₀)))
      · push Not at hb
        subst hb
        by_cases hc : c = 0
        · exact Or.inl ⟨rfl, rfl, hc⟩
        · obtain ⟨g, _, hg_eq, hg_ode⟩ :=
            memEllipticKer_openInterval1D_eqOn_contDiff hℓ (Or.inr (Or.inr hc)) hker
          obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
          have h0 := hg_ode (x₀ 0)
          rw [SturmLiouville.advDiffOp1D_apply, zero_mul, zero_mul, add_zero, zero_add] at h0
          have hg_ne : g (x₀ 0) ≠ 0 := by
            rw [← hg_eq (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx₀)), unlift1D_apply,
              ← euclideanFin1EquivReal_apply x₀, euclideanFin1EquivReal.symm_apply_apply]
            exact hx₀_ne
          exact False.elim (hg_ne ((mul_eq_zero.mp h0).resolve_left hc))
    · obtain ⟨g, _, _, hpair⟩ :=
        robin1D_outward_memEllipticKer_to_eigenpair hℓ hσ.ne' (Or.inl hd_pos.ne') hker hne
      exact Or.inr ⟨hd_pos, (SturmLiouville.isRobinEigenvalue1D_iff _ _ _ _ _).mpr ⟨g, hpair⟩⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hd_pos, heig⟩)
    · exact robin1D_outward_zero_origin_mem_auxKernelSet hℓ
    · obtain ⟨φ, hφ_pair⟩ := (SturmLiouville.isRobinEigenvalue1D_iff _ _ _ _ _).mp heig
      have hφ_cd := ((SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hφ_pair).1
      obtain ⟨hker, hne⟩ := (robin1D_outward_ker_lift_iff hℓ hφ_cd).mpr hφ_pair
      exact (mem_auxKernelSet_iff ..).mpr ⟨by rw [param1D_fst]; exact hd_pos.le,
        lift1D φ, hker, hne⟩

/-- Complete unlifted classification of the outward-normal Robin identifiable auxiliary set
$\mathcal{R}$ on `openInterval1D ℓ` ($\ell > 0, \sigma > 0, d \ge 0$). -/
theorem robin1D_outward_identifiableAuxSet_iff {ℓ σ d b c : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hd : 0 ≤ d) :
    param1D d b c ∈ identifiableAuxSet (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) ↔
      (d = 0 ∧ (b ≠ 0 ∨ c ≠ 0)) ∨
        (0 < d ∧ ¬ SturmLiouville.IsRobinEigenvalue1D ℓ σ d b c) := by
  rw [mem_identifiableAuxSet_iff, param1D_fst, robin1D_outward_auxKernel_iff hℓ hσ hd]
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun h ↦ ⟨hd, ?_⟩⟩
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · refine Or.inl ⟨rfl, ?_⟩
      by_contra hbc; push Not at hbc; exact hnot (Or.inl ⟨rfl, hbc.1, hbc.2⟩)
    · exact Or.inr ⟨hd_pos, fun heig ↦ hnot (Or.inr ⟨hd_pos, heig⟩)⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hd_pos, heig⟩)
    · rcases h with ⟨_, hb | hc⟩ | ⟨hlt, _⟩ <;> [exact hb rfl; exact hc rfl; linarith]
    · rcases h with ⟨rfl, _⟩ | ⟨_, hne⟩
      · exact hd_pos.false
      · exact hne heig

/-- Complete strictly increasing sequence of outward-normal Robin eigenvalues
$(\lambda_n^{\mathrm{R}})_{n \in \mathbb{N}}$ interlacing the Dirichlet spectrum
($0 < \lambda_0^{\mathrm{R}} < \lambda_1^{\mathrm{D}}$ and
$\lambda_{n+1}^{\mathrm{D}} < \lambda_{n+1}^{\mathrm{R}} < \lambda_{n+2}^{\mathrm{D}}$) and
exhausting the auxiliary kernel set for $d > 0, \sigma > 0, \ell > 0$. -/
theorem robin1D_outward_interlacing_seq {ℓ σ d : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (b : ℝ) :
    ∃ lam : ℕ → ℝ, StrictMono lam ∧ 0 < lam 0 ∧
      lam 0 < SturmLiouville.dirichletEigenval1D ℓ d b 1 ∧
      (∀ n : ℕ, param1D d b (lam n) ∈ auxKernelSet (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)) ∧
      (∀ n : ℕ, SturmLiouville.dirichletEigenval1D ℓ d b (n + 1) < lam (n + 1) ∧
        lam (n + 1) < SturmLiouville.dirichletEigenval1D ℓ d b (n + 2)) ∧
      (∀ c : ℝ, param1D d b c ∈ auxKernelSet (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) ↔ ∃ n : ℕ, c = lam n) := by
  obtain ⟨lam, hmono, hpos0, hlt1, heig, hinter, hexh⟩ :=
    SturmLiouville.exists_robinEigenvalue1D_seq hℓ hσ hd b
  refine ⟨lam, hmono, hpos0, hlt1, fun n ↦ ?_, hinter, fun c ↦ ?_⟩
  · exact (robin1D_outward_auxKernel_iff hℓ hσ hd.le).mpr (Or.inr ⟨hd, heig n⟩)
  · rw [robin1D_outward_auxKernel_iff hℓ hσ hd.le]
    refine ⟨?_, fun ⟨n, hc⟩ ↦ Or.inr ⟨hd, hc ▸ heig n⟩⟩
    rintro (⟨hd0, _⟩ | ⟨_, hc_eig⟩)
    · exact False.elim (hd.ne' hd0)
    · exact (hexh c).mp hc_eig

/-- Nonzero spatially constant profiles $u_0 \equiv \kappa \neq 0$ never belong to any homogeneous
outward-normal Robin elliptic kernel on $(0, \ell)$ ($\ell > 0$). -/
theorem robin1D_outward_const_not_memEllipticKer {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : ℝ)
    (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ MemEllipticKer (openInterval1D ℓ)
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) A (fun _ ↦ κ) := by
  intro hker
  have hbc : robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D (fun _ : ℝ ↦ κ)) := by
    have h' := ((memEllipticKer_iff _ _ _ _).mp hker).2.2.1
    rwa [show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ κ) = lift1D (fun _ : ℝ ↦ κ) from
      funext fun x ↦ (lift1D_apply (fun _ : ℝ ↦ κ) x).symm] at h'
  have h0 := (robinBC_outward_lift1D_iff_of_diff hℓ σ (differentiable_const κ 0)
    (differentiable_const κ ℓ)).mp hbc |>.1
  simp only [deriv_const, mul_zero, sub_zero] at h0
  exact hκ h0

/-- Shared parabolic mode trajectory for any outward-normal Robin eigenpair $(\lambda, \varphi)$
under proportional drift $d_1 b_2 = d_2 b_1$ with $d_1 - d_2 > 0$ and $c_1 - c_2 = \lambda$. -/
theorem robin1D_outward_shared_mode_sol {ℓ T σ d₁ b₁ c₁ d₂ b₂ c₂ lam c₀ : ℝ} {φ : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hd : 0 < d₁ - d₂) (hratio : d₁ * b₂ = d₂ * b₁) (hc : c₁ - c₂ = lam)
    (hφ : SturmLiouville.IsRobinEigenpair1D ℓ σ (d₁ - d₂) (b₁ - b₂) lam φ) :
    IsLinearParabolicSol (openInterval1D ℓ) T
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d₁ b₁ c₁)
      (lift1D (fun s ↦ c₀ * φ s))
      (fun x t ↦ Real.exp ((c₁ - d₁ * lam / (d₁ - d₂)) * t) * (c₀ * φ (x 0))) ∧
    IsLinearParabolicSol (openInterval1D ℓ) T
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) (param1D d₂ b₂ c₂)
      (lift1D (fun s ↦ c₀ * φ s))
      (fun x t ↦ Real.exp ((c₁ - d₁ * lam / (d₁ - d₂)) * t) * (c₀ * φ (x 0))) := by
  obtain ⟨hφ_smooth, hφ_ode, hbc0, hbcℓ, _⟩ :=
    (SturmLiouville.isRobinEigenpair1D_iff _ _ _ _ _ _).mp hφ
  refine nrp1D_shared_eigenmode_parabolic hd hratio hc hφ_smooth (fun a ↦ ?_) hφ_ode
  have hdiff_s : ∀ s, DifferentiableAt ℝ (fun t ↦ a * (c₀ * φ t)) s :=
    fun s ↦ ((hφ_smooth.differentiable (by norm_num) s).const_mul c₀).const_mul a
  have hd_s : ∀ s, deriv (fun t ↦ a * (c₀ * φ t)) s = a * (c₀ * deriv φ s) :=
    fun s ↦ (((hφ_smooth.differentiable (by norm_num) s).hasDerivAt.const_mul c₀).const_mul a).deriv
  rw [robinBC_outward_lift1D_iff_of_diff hℓ σ (hdiff_s 0) (hdiff_s ℓ), hd_s 0, hd_s ℓ]
  exact ⟨by linear_combination (a * c₀) * hbc0, by linear_combination (a * c₀) * hbcℓ⟩

/-- Robin Step 4 ground-state nonnegative witness (`0 < lam < dirichletEigenval1D ℓ d b 1`):
for $\ell, \sigma, d > 0$, `param1D d b lam ∈ auxNonIdentifiableNonnegSet` on `openInterval1D ℓ`. -/
theorem robin1D_outward_step4_nonneg {ℓ σ d b lam : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlam_pos : 0 < lam) (hlam_lt : lam < SturmLiouville.dirichletEigenval1D ℓ d b 1)
    (heig : SturmLiouville.IsRobinEigenvalue1D ℓ σ d b lam) (T : ℝ) :
    param1D d b lam ∈ auxNonIdentifiableNonnegSet (openInterval1D ℓ) T
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) := by
  let Ω := openInterval1D ℓ
  let bc := robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ
  obtain ⟨φ, hpair⟩ := (SturmLiouville.isRobinEigenvalue1D_iff _ _ _ _ _).mp heig
  have hsign := SturmLiouville.exists_pos_or_neg_of_isRobinEigenpair1D_groundState hℓ hσ hd
    hlam_pos hlam_lt hpair
  suffices hwith : ∀ c₀ : ℝ, (∀ s ∈ Set.Icc 0 ℓ, 0 ≤ c₀ * φ s) → c₀ * φ (ℓ / 2) ≠ 0 →
      param1D d b lam ∈ auxNonIdentifiableNonnegSet Ω T bc by
    have hmid : ℓ / 2 ∈ Set.Icc 0 ℓ := ⟨(half_pos hℓ).le, (half_lt_self hℓ).le⟩
    rcases hsign with hp | hn'
    · exact hwith 1 (fun s hs ↦ by rw [one_mul]; exact (hp s hs).le)
        (by rw [one_mul]; exact (hp _ hmid).ne')
    · exact hwith (-1) (fun s hs ↦ by rw [neg_one_mul, neg_nonneg]; exact (hn' s hs).le)
        (by rw [neg_one_mul, neg_ne_zero]; exact (hn' _ hmid).ne)
  intro c₀ hnonneg hpos_mid
  have hpair' : SturmLiouville.IsRobinEigenpair1D ℓ σ (2 * d - d) (2 * b - b) lam φ := by
    simpa only [show 2 * d - d = d by ring, show 2 * b - b = b by ring] using hpair
  have hshared := robin1D_outward_shared_mode_sol (T := T) (d₁ := 2 * d) (b₁ := 2 * b)
    (c₁ := lam) (d₂ := d) (b₂ := b) (c₂ := 0) (c₀ := c₀) hℓ (by linarith) (by ring)
    (by simp) hpair'
  have hker : param1D d b lam ∈ auxKernelSet Ω bc :=
    (robin1D_outward_auxKernel_iff hℓ hσ hd.le).mpr (Or.inr ⟨hd, heig⟩)
  have hsub : param1D (2 * d) (2 * b) lam - param1D d b 0 = param1D d b lam := by
    rw [param1D_sub]; congr 1 <;> ring
  have hdiff : param1D (2 * d) (2 * b) lam ≠ param1D d b 0 := fun h ↦ by
    linarith [(param1D_inj.mp h).1]
  let x₀ := euclideanFin1EquivReal.symm (ℓ / 2)
  have hx₀ : x₀ ∈ Ω := mem_openInterval1D_iff.mpr (by
    dsimp [x₀]; rw [euclideanFin1EquivReal_symm_apply]; exact ⟨half_pos hℓ, half_lt_self hℓ⟩)
  have hu₀_ne : lift1D (fun s ↦ c₀ * φ s) x₀ ≠ 0 := by
    simpa only [lift1D_apply, x₀, euclideanFin1EquivReal_symm_apply] using hpos_mid
  refine (mem_auxNonIdentifiableNonnegSet_iff ..).mpr
    ⟨(mem_auxNonIdentifiableSet_iff ..).mpr ⟨hker, param1D (2 * d) (2 * b) lam, param1D d b 0,
      lift1D (fun s ↦ c₀ * φ s), _,
      by rw [param1D_fst]; linarith, by rw [param1D_fst]; exact hd,
      hdiff, hsub, ⟨x₀, hx₀, hu₀_ne⟩, hshared.1, hshared.2⟩,
    param1D (2 * d) (2 * b) lam, param1D d b 0, lift1D (fun s ↦ c₀ * φ s), _,
    by rw [param1D_fst]; linarith, by rw [param1D_fst]; exact hd,
    hdiff, hsub, ⟨x₀, hx₀, hu₀_ne⟩, fun x hx t _ ↦ ?_, hshared.1, hshared.2⟩
  exact mul_nonneg (Real.exp_pos _).le
    (hnonneg (x 0) (Set.Ioo_subset_Icc_self (mem_openInterval1D_iff.mp hx)))

/-- Robin Step 4 excited-mode exclusion: for $\ell, \sigma, d, T > 0$ and any $\lambda$ in
$(\lambda_{n+1}^{\mathrm{D}}, \lambda_{n+2}^{\mathrm{D}})$, `param1D d b lam` never belongs to
`auxNonIdentifiableNonnegSet`. -/
theorem robin1D_outward_excited_not_mem_auxNonIdentifiableNonnegSet {ℓ σ T d b lam : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hT : 0 < T) (hd : 0 < d)
    (hlo : SturmLiouville.dirichletEigenval1D ℓ d b (n + 1) < lam)
    (hhi : lam < SturmLiouville.dirichletEigenval1D ℓ d b (n + 2)) :
    param1D d b lam ∉ auxNonIdentifiableNonnegSet (openInterval1D ℓ) T
      (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) := by
  intro hmem
  obtain ⟨_, _, _, u₀, u, _, _, _, hsub, hu₀_ne, hunn, h₁, h₂⟩ :=
    (mem_auxNonIdentifiableNonnegSet_iff ..).mp hmem
  obtain ⟨t₀, ht₀, x₀, hx₀, hu_ne⟩ := exists_slice_ne_zero_of_isLinearParabolicSol hT hu₀_ne h₁
  have hker := memEllipticKer_slice_of_common_sol h₁ h₂ ht₀
  rw [hsub] at hker
  obtain ⟨g, _, hg_eq, hpair⟩ :=
    robin1D_outward_memEllipticKer_to_eigenpair hℓ hσ.ne' (Or.inl hd.ne') hker ⟨x₀, hx₀, hu_ne⟩
  obtain ⟨⟨s₁, hs₁, hpos₁⟩, ⟨s₂, hs₂, hneg₂⟩⟩ :=
    SturmLiouville.exists_pos_and_neg_robinEigenpair1D_succ hℓ hσ hd hlo hhi hpair
  have hval_eq : ∀ s ∈ Set.Ioo 0 ℓ, u (euclideanFin1EquivReal.symm s) t₀ = g s := fun s hs ↦ by
    have h' := hg_eq (Set.Ioo_subset_Icc_self hs)
    rwa [unlift1D_apply] at h'
  have hnn₁ := hunn (euclideanFin1EquivReal.symm s₁)
    (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using hs₁)) t₀
    ⟨ht₀.1.le, ht₀.2⟩
  have hnn₂ := hunn (euclideanFin1EquivReal.symm s₂)
    (mem_openInterval1D_iff.mpr (by simpa only [euclideanFin1EquivReal_symm_apply] using hs₂)) t₀
    ⟨ht₀.1.le, ht₀.2⟩
  rw [hval_eq s₁ hs₁] at hnn₁
  rw [hval_eq s₂ hs₂] at hnn₂
  linarith

/-- Robin Step 4 exact characterization of $\mathcal{A}_{\mathrm{NI}}^+$ for $d, \sigma > 0$:
along the interlacing Robin eigenvalue sequence `lam`, only the ground state `lam 0` belongs to
`auxNonIdentifiableNonnegSet`. -/
theorem robin1D_outward_mem_auxNonIdentifiableNonnegSet_iff {ℓ σ T d : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hT : 0 < T) (hd : 0 < d) (b : ℝ) :
    ∃ lam : ℕ → ℝ, StrictMono lam ∧ 0 < lam 0 ∧
      lam 0 < SturmLiouville.dirichletEigenval1D ℓ d b 1 ∧
      (∀ c : ℝ, param1D d b c ∈ auxNonIdentifiableNonnegSet (openInterval1D ℓ) T
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) ↔ c = lam 0) := by
  obtain ⟨lam, hmono, hpos0, hlt1, haux_n, hinter, haux_iff⟩ :=
    robin1D_outward_interlacing_seq hℓ hσ hd b
  refine ⟨lam, hmono, hpos0, hlt1, fun c ↦ ⟨fun hmem ↦ ?_, fun hc ↦ ?_⟩⟩
  · have hker : param1D d b c ∈ auxKernelSet (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ) :=
      (mem_auxNonIdentifiableSet_iff.mp ((mem_auxNonIdentifiableNonnegSet_iff ..).mp hmem).1).1
    obtain ⟨n, rfl⟩ := (haux_iff c).mp hker
    cases n with
    | zero => rfl
    | succ k =>
      exact False.elim (robin1D_outward_excited_not_mem_auxNonIdentifiableNonnegSet hℓ hσ hT hd
        (hinter k).1 (hinter k).2 hmem)
  · rw [hc]
    have heig0 : SturmLiouville.IsRobinEigenvalue1D ℓ σ d b (lam 0) := by
      rcases (robin1D_outward_auxKernel_iff hℓ hσ hd.le).mp (haux_n 0) with ⟨hd0, _⟩ | ⟨_, heig⟩
      · exact False.elim (hd.ne' hd0)
      · exact heig
    exact robin1D_outward_step4_nonneg hℓ hσ hd hpos0 hlt1 heig0 T

/-- Negative-$\sigma$ counterexample: at $\sigma = -\ell/2 < 0$ ($\ell > 0$, $d \ge 0$),
$\lambda = 0$ is an outward-normal Robin eigenvalue with nontrivial affine kernel element
$x_0 - \ell/2$. -/
theorem robin1D_neg_sigma_zero_eigenval_counterexample {ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) :
    -(ℓ / 2) < 0 ∧
      SturmLiouville.IsRobinEigenpair1D ℓ (-(ℓ / 2)) d 0 0 (fun s ↦ s - ℓ / 2) ∧
      param1D d 0 0 ∈ auxKernelSet (openInterval1D ℓ)
        (robinBC (boundary1D ℓ) (outwardNormal1D ℓ) (-(ℓ / 2))) := by
  have hpair := SturmLiouville.isRobinEigenpair1D_zero_neg_half_length (d := d) hℓ
  obtain ⟨hker, hne⟩ :=
    (robin1D_outward_ker_lift_iff hℓ (contDiff_id.sub contDiff_const)).mpr hpair
  exact ⟨neg_lt_zero.mpr (half_pos hℓ), hpair,
    (mem_auxKernelSet_iff ..).mpr ⟨by rw [param1D_fst]; exact hd,
      lift1D (fun s ↦ s - ℓ / 2), hker, hne⟩⟩

/-! ### 3. Periodic Boundary Condition (`main.tex` Section 3.4.3) -/

private lemma periodic1D_memEllipticKer_iff {P d b c : ℝ} {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} :
    MemEllipticKer Set.univ (periodicBC (fun _ : Fin 1 ↦ P)) (param1D d b c) ψ ↔
      ContDiff ℝ 2 (unlift1D ψ) ∧ Function.Periodic (unlift1D ψ) P ∧
        ∀ t : ℝ, SturmLiouville.advDiffOp1D d b c (unlift1D ψ) t = 0 := by
  rw [memEllipticKer_iff, contDiffOn_univ, ← lift1D_unlift1D ψ, contDiff_lift1D_iff,
    periodicBC_lift1D_iff, unlift1D_lift1D, closure_univ, continuousOn_univ]
  refine ⟨fun ⟨_, hcd, hper, hode⟩ ↦ ⟨hcd, hper, fun t ↦ ?_⟩,
      fun ⟨hcd, hper, hode⟩ ↦ ⟨(contDiff_lift1D_iff.mpr hcd).continuous, hcd, hper, fun x _ ↦ ?_⟩⟩
  · have h' := hode (euclideanFin1EquivReal.symm t) (Set.mem_univ _)
    rwa [ellipticOp_param1D_lift1D, euclideanFin1EquivReal_symm_apply] at h'
  · rw [ellipticOp_param1D_lift1D]; exact hode (x 0)

private lemma periodic1D_mem_auxKernelSet_iff {P d b c : ℝ} (hd : 0 ≤ d) :
    param1D d b c ∈ auxKernelSet Set.univ (periodicBC (fun _ : Fin 1 ↦ P)) ↔
      SturmLiouville.IsPeriodicEigenvalue1D P d b c := by
  rw [mem_auxKernelSet_iff, SturmLiouville.isPeriodicEigenvalue1D_iff]
  simp only [param1D_fst, hd, true_and, Set.mem_univ]
  constructor
  · rintro ⟨ψ, hker, ⟨x, hne⟩⟩
    obtain ⟨hreg, hper, hode⟩ := periodic1D_memEllipticKer_iff.mp hker
    refine ⟨unlift1D ψ, (SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mpr
      ⟨hreg, hper, hode, x 0, ?_⟩⟩
    rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
    exact hne
  · rintro ⟨φ, heig⟩
    obtain ⟨hreg, hper, hode, t, hne⟩ :=
      (SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mp heig
    refine ⟨lift1D φ, periodic1D_memEllipticKer_iff.mpr ?_,
      ⟨euclideanFin1EquivReal.symm t, by simpa using hne⟩⟩
    simpa only [unlift1D_lift1D] using ⟨hreg, hper, hode⟩

private lemma periodic1D_cos_sin_props (n : ℕ) (α β : ℝ) :
    let φ : ℝ → ℝ := fun s ↦ α * Real.cos (n * s) + β * Real.sin (n * s)
    ContDiff ℝ 2 φ ∧ Function.Periodic φ (2 * Real.pi) ∧
      ∀ s : ℝ, iteratedDeriv 2 φ s = -((n : ℝ) ^ 2 * φ s) := by
  intro φ
  let fc : ℝ → ℝ := fun s ↦ Real.cos (n * s)
  let fs : ℝ → ℝ := fun s ↦ Real.sin (n * s)
  obtain ⟨hc_reg0, _, hc_ode, _⟩ :=
    (SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mp
      (SturmLiouville.isPeriodicEigenpair1D_cos 1 n)
  have hc_reg : ContDiff ℝ 2 fc := hc_reg0
  have hs_reg : ContDiff ℝ 2 fs := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hs_ode : ∀ s : ℝ, SturmLiouville.advDiffOp1D 1 0 ((n : ℝ) ^ 2) fs s = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro s; simp [fs, SturmLiouville.advDiffOp1D_apply]
    · intro s
      have h := ((SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mp
        (SturmLiouville.isPeriodicEigenpair1D_sin 1 hn)).2.2.1 s
      rwa [one_mul] at h
  refine ⟨(hc_reg.const_smul α).add (hs_reg.const_smul β), fun s ↦ ?_, fun s ↦ ?_⟩
  · dsimp [φ]; rw [mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · have hc_ode' : SturmLiouville.advDiffOp1D 1 0 ((n : ℝ) ^ 2) fc s = 0 := by
      have h := hc_ode s; rwa [one_mul] at h
    have ha_reg : ContDiff ℝ 2 (α • fc) := hc_reg.const_smul α
    have hb_reg : ContDiff ℝ 2 (β • fs) := hs_reg.const_smul β
    have hsum : SturmLiouville.advDiffOp1D 1 0 ((n : ℝ) ^ 2) (α • fc + β • fs) s = 0 := by
      rw [SturmLiouville.advDiffOp1D_fun_add _ _ _ ha_reg.contDiffAt hb_reg.contDiffAt,
        SturmLiouville.advDiffOp1D_fun_smul _ _ _ α hc_reg.contDiffAt,
        SturmLiouville.advDiffOp1D_fun_smul _ _ _ β hs_reg.contDiffAt,
        hc_ode', hs_ode s, mul_zero, mul_zero, add_zero]
    change SturmLiouville.advDiffOp1D 1 0 ((n : ℝ) ^ 2) φ s = 0 at hsum
    rw [SturmLiouville.advDiffOp1D_apply] at hsum; linarith

/-- Complete classification of the drift-free $2\pi$-periodic auxiliary kernel set for $d > 0$:
$(d, 0, c) \in \mathcal{A}$ if and only if $c = d n^2$ for some $n \in \mathbb{N}$. -/
theorem periodic1D_noDrift_auxKernel_iff {d c : ℝ} (hd : 0 < d) :
    param1D d 0 c ∈ auxKernelSet Set.univ (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi)) ↔
      ∃ n : ℕ, c = d * (n : ℝ) ^ 2 := by
  rw [periodic1D_mem_auxKernelSet_iff hd.le, SturmLiouville.isPeriodicEigenvalue1D_noDrift_iff hd]

/-- Multiplicity-2 trigonometric eigenspace characterization for positive $2\pi$-periodic
eigenvalues ($d > 0$, $n \ge 1$). -/
theorem periodic1D_pos_eigenspace_cos_sin {d : ℝ} {n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) :
    MemEllipticKer Set.univ (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
      (param1D d 0 (d * (n : ℝ) ^ 2)) ψ ↔
      ∃ α β : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
        ψ x = α * Real.cos (n * x 0) + β * Real.sin (n * x 0) := by
  constructor
  · intro hker
    obtain ⟨hreg, hper, hode⟩ := periodic1D_memEllipticKer_iff.mp hker
    by_cases hne : ∃ t : ℝ, unlift1D ψ t ≠ 0
    · obtain ⟨α, β, _, hform⟩ := SturmLiouville.exists_cos_sin_of_isPeriodicEigenpair1D hd hn
        ((SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mpr ⟨hreg, hper, hode, hne⟩)
      refine ⟨α, β, fun x ↦ ?_⟩
      have h' := hform (x 0)
      conv_lhs at h' =>
        rw [unlift1D_apply, ← euclideanFin1EquivReal_apply x,
          euclideanFin1EquivReal.symm_apply_apply]
      exact h'
    · push Not at hne
      exact ⟨0, 0, fun x ↦ by
        rw [zero_mul, zero_mul, add_zero, ← lift1D_unlift1D ψ, lift1D_apply, hne (x 0)]⟩
  · rintro ⟨α, β, hform⟩
    obtain ⟨hφ_reg, hφ_per, hid2⟩ := periodic1D_cos_sin_props n α β
    rw [show ψ = lift1D (fun t ↦ α * Real.cos (n * t) + β * Real.sin (n * t)) from
        funext fun x ↦ by rw [lift1D_apply]; exact hform x,
      periodic1D_memEllipticKer_iff, unlift1D_lift1D]
    exact ⟨hφ_reg, hφ_per, fun t ↦ by rw [SturmLiouville.advDiffOp1D_apply, hid2 t]; ring⟩

/-- Two-parameter family of shared $2\pi$-periodic parabolic trajectories when
$c_1 - c_2 = (d_1 - d_2) n^2$. -/
theorem periodic1D_shared_cos_sin_sol {T d₁ c₁ d₂ c₂ : ℝ} (n : ℕ) (α β : ℝ)
    (hc : c₁ - c₂ = (d₁ - d₂) * (n : ℝ) ^ 2) :
    IsLinearParabolicSol Set.univ T (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
      (param1D d₁ 0 c₁)
      (lift1D (fun s ↦ α * Real.cos (n * s) + β * Real.sin (n * s)))
      (fun x t ↦ Real.exp ((c₁ - d₁ * (n : ℝ) ^ 2) * t) *
        (α * Real.cos (n * x 0) + β * Real.sin (n * x 0))) ∧
    IsLinearParabolicSol Set.univ T (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
      (param1D d₂ 0 c₂)
      (lift1D (fun s ↦ α * Real.cos (n * s) + β * Real.sin (n * s)))
      (fun x t ↦ Real.exp ((c₁ - d₁ * (n : ℝ) ^ 2) * t) *
        (α * Real.cos (n * x 0) + β * Real.sin (n * x 0))) := by
  obtain ⟨hφ_reg, hφ_per, hid2⟩ := periodic1D_cos_sin_props n α β
  have hbc : ∀ a : ℝ, periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi)
      (lift1D (fun s ↦ a * (α * Real.cos (n * s) + β * Real.sin (n * s)))) :=
    fun a ↦ (periodicBC_lift1D_iff _ _).mpr fun s ↦ congrArg (a * ·) (hφ_per s)
  have hode : ∀ dᵢ cᵢ : ℝ, ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      SturmLiouville.advDiffOp1D dᵢ 0 cᵢ (fun s ↦ α * Real.cos (n * s) + β * Real.sin (n * s))
        (x 0) = (cᵢ - dᵢ * (n : ℝ) ^ 2) * (α * Real.cos (n * x 0) + β * Real.sin (n * x 0)) :=
    fun dᵢ cᵢ x _ ↦ by rw [SturmLiouville.advDiffOp1D_apply, hid2 (x 0)]; ring
  have hrate_eq : c₂ - d₂ * (n : ℝ) ^ 2 = c₁ - d₁ * (n : ℝ) ^ 2 := by linear_combination -hc
  have hsingle : ∀ dᵢ cᵢ : ℝ,
      IsLinearParabolicSol Set.univ T (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
        (param1D dᵢ 0 cᵢ)
        (lift1D (fun s ↦ α * Real.cos (n * s) + β * Real.sin (n * s)))
        (fun x t ↦ Real.exp ((cᵢ - dᵢ * (n : ℝ) ^ 2) * t) *
          (α * Real.cos (n * x 0) + β * Real.sin (n * x 0))) := fun dᵢ cᵢ ↦ by
    have hsep := interval1D_isLinearParabolicSol_sep
      (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (T := T)
      (bc := periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi)) (d := dᵢ) (b := 0) (c := cᵢ) (c₀ := 1)
      (μ := cᵢ - dᵢ * (n : ℝ) ^ 2) hφ_reg
      (fun a ↦ by simpa only [one_mul] using hbc a) (hode dᵢ cᵢ)
    simpa only [lift1D_def, one_mul] using hsep
  refine ⟨hsingle d₁ c₁, ?_⟩
  have hsol2 := hsingle d₂ c₂
  rwa [hrate_eq] at hsol2

/-- Multiplicity-2 failure of two-experiment identifiability under $2\pi$-periodic boundary
conditions: $\cos(n x_0)$ and $\sin(n x_0)$ ($n \ge 1$) are linearly independent, yet any distinct
$(d_1, 0, c_1) \neq (d_2, 0, c_2)$ with $c_1 - c_2 = (d_1 - d_2) n^2$ admit shared classical
parabolic trajectories from both initial conditions simultaneously. -/
theorem periodic1D_two_independent_ICs_not_identifiable {T d₁ c₁ d₂ c₂ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hne : (d₁, c₁) ≠ (d₂, c₂)) (hc : c₁ - c₂ = (d₁ - d₂) * (n : ℝ) ^ 2) :
    param1D d₁ 0 c₁ ≠ param1D d₂ 0 c₂ ∧
      LinearIndependent ℝ
        ![lift1D (fun s ↦ Real.cos (n * s)), lift1D (fun s ↦ Real.sin (n * s))] ∧
      (∃ u₁, IsLinearParabolicSol Set.univ T (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
          (param1D d₁ 0 c₁) (lift1D (fun s ↦ Real.cos (n * s))) u₁ ∧
        IsLinearParabolicSol Set.univ T (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
          (param1D d₂ 0 c₂) (lift1D (fun s ↦ Real.cos (n * s))) u₁) ∧
      (∃ u₂, IsLinearParabolicSol Set.univ T (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
          (param1D d₁ 0 c₁) (lift1D (fun s ↦ Real.sin (n * s))) u₂ ∧
        IsLinearParabolicSol Set.univ T (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
          (param1D d₂ 0 c₂) (lift1D (fun s ↦ Real.sin (n * s))) u₂) := by
  have hparam_ne : param1D d₁ 0 c₁ ≠ param1D d₂ 0 c₂ := fun heq ↦ by
    obtain ⟨rfl, _, rfl⟩ := param1D_inj.mp heq; exact hne rfl
  have hlin : LinearIndependent ℝ
      ![lift1D (fun s ↦ Real.cos (n * s)), lift1D (fun s ↦ Real.sin (n * s))] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congr_fun hg (euclideanFin1EquivReal.symm 0)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lift1D_apply,
      euclideanFin1EquivReal_symm_apply, mul_zero, Real.cos_zero, Real.sin_zero, mul_one,
      add_zero] at h0
    have hpi := congr_fun hg (euclideanFin1EquivReal.symm (Real.pi / (2 * n)))
    have harg : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lift1D_apply,
      euclideanFin1EquivReal_symm_apply, harg, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero,
      mul_one, zero_add] at hpi
    fin_cases i <;> assumption
  have hsol1 := periodic1D_shared_cos_sin_sol (T := T) n 1 0 hc
  have hsol2 := periodic1D_shared_cos_sin_sol (T := T) n 0 1 hc
  rw [show lift1D (fun s ↦ 1 * Real.cos (n * s) + 0 * Real.sin (n * s)) =
    lift1D (fun s ↦ Real.cos (n * s)) by ext x; simp] at hsol1
  rw [show lift1D (fun s ↦ 0 * Real.cos (n * s) + 1 * Real.sin (n * s)) =
    lift1D (fun s ↦ Real.sin (n * s)) by ext x; simp] at hsol2
  exact ⟨hparam_ne, hlin, ⟨_, hsol1⟩, ⟨_, hsol2⟩⟩

/-- Three-experiment identifiability under $2\pi$-periodic boundary conditions: if
$u_1, u_2, u_3 : \mathbb{R} \to \mathbb{R}$ are linearly independent over $\mathbb{R}$, no nonzero
drift-free parameter $(d, 0, c) \neq 0$ ($d \ge 0$) annihilates all three lifted profiles in its
$2\pi$-periodic classical kernel simultaneously. -/
theorem periodic1D_three_independent_ICs_identifiable {d c : ℝ} {u₁ u₂ u₃ : ℝ → ℝ}
    (hd : 0 ≤ d) (hne : d ≠ 0 ∨ c ≠ 0) (hlin : LinearIndependent ℝ ![u₁, u₂, u₃])
    (hker : ∀ i : Fin 3, MemEllipticKer Set.univ (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
      (param1D d 0 c) (lift1D (![u₁, u₂, u₃] i))) :
    False := by
  let v : Fin 3 → ℝ → ℝ := ![u₁, u₂, u₃]
  have hv_ne : ∀ i : Fin 3, ∃ t : ℝ, v i t ≠ 0 := fun i ↦ by
    by_contra hall; push Not at hall; exact hlin.ne_zero i (funext hall)
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · obtain ⟨_, _, hode0⟩ := periodic1D_memEllipticKer_iff.mp (hker 0)
    obtain ⟨t₀, ht₀⟩ := hv_ne 0; have h0 := hode0 t₀
    rw [unlift1D_lift1D, SturmLiouville.advDiffOp1D_apply, zero_mul, zero_mul, add_zero,
      zero_add] at h0
    exact ht₀ ((mul_eq_zero.mp h0).resolve_left (hne.resolve_left (not_not.mpr rfl)))
  · have heig_i : ∀ i : Fin 3,
        SturmLiouville.IsPeriodicEigenpair1D (2 * Real.pi) d 0 c (v i) := fun i ↦ by
      obtain ⟨hreg, hper, hode⟩ := periodic1D_memEllipticKer_iff.mp (hker i)
      rw [unlift1D_lift1D] at hreg hper hode
      exact (SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mpr ⟨hreg, hper, hode, hv_ne i⟩
    obtain ⟨n, rfl⟩ := (SturmLiouville.isPeriodicEigenvalue1D_noDrift_iff hd_pos).mp
      ((SturmLiouville.isPeriodicEigenvalue1D_iff _ _ _ _).mpr ⟨v 0, heig_i 0⟩)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at heig_i
      have h0_c := SturmLiouville.eq_const_of_isPeriodicEigenpair1D_zero (by positivity) hd_pos
        (heig_i 0)
      have h1_c := SturmLiouville.eq_const_of_isPeriodicEigenpair1D_zero (by positivity) hd_pos
        (heig_i 1)
      let g : Fin 3 → ℝ := ![v 1 0, -(v 0 0), 0]
      have hsum : ∑ i : Fin 3, g i • v i = 0 := by
        ext t
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h0_c t, h1_c t]
        ring
      have hv00 : v 0 0 = 0 := neg_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin g hsum 1)
      obtain ⟨t₀, ht₀⟩ := hv_ne 0; exact ht₀ ((h0_c t₀).trans hv00)
    · choose α β hαβ_ne hform using fun i : Fin 3 ↦
        SturmLiouville.exists_cos_sin_of_isPeriodicEigenpair1D hd_pos hn (heig_i i)
      have hrel : ∀ g : Fin 3 → ℝ, g 0 * α 0 + g 1 * α 1 + g 2 * α 2 = 0 →
          g 0 * β 0 + g 1 * β 1 + g 2 * β 2 = 0 → ∀ i : Fin 3, g i = 0 := fun g hα hβ ↦ by
        refine Fintype.linearIndependent_iff.mp hlin g ?_; ext t
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        change g 0 * v 0 t + g 1 * v 1 t + g 2 * v 2 t = 0
        rw [hform 0 t, hform 1 t, hform 2 t]
        linear_combination Real.cos (n * t) * hα + Real.sin (n * t) * hβ
      let m₀₁ : ℝ := α 0 * β 1 - β 0 * α 1
      let m₁₂ : ℝ := α 1 * β 2 - β 1 * α 2
      let m₂₀ : ℝ := α 2 * β 0 - β 2 * α 0
      have hm₀₁ : m₀₁ = 0 :=
        hrel ![m₁₂, m₂₀, m₀₁] (by dsimp [m₀₁, m₁₂, m₂₀]; ring) (by dsimp [m₀₁, m₁₂, m₂₀]; ring) 2
      have hα0 : α 0 = 0 :=
        hrel ![-α 1, α 0, 0] (by simp; ring) (by simp; linear_combination hm₀₁) 1
      have hβ0 : β 0 = 0 :=
        hrel ![-β 1, β 0, 0] (by simp; linear_combination -hm₀₁) (by simp; ring) 1
      exact (hαβ_ne 0).elim (fun h ↦ h hα0) (fun h ↦ h hβ0)

/-- Drift-induced real spectral collapse counterexample on $\mathbb{R} / 2\pi\mathbb{Z}$: when
$d > 0$ and $b \neq 0$, no positive real $2\pi$-periodic eigenvalue exists, the auxiliary kernel
spectrum collapses to $c = 0$ with constant kernel elements only, and every non-constant profile
$u_0 : \mathbb{R} \to \mathbb{R}$ avoids $\ker(L[(d, b, c)])$ for all $c \in \mathbb{R}$. -/
theorem periodic1D_drift_spectral_collapse_counterexample {d b : ℝ} (hd : 0 < d) (hb : b ≠ 0) :
    (∀ c : ℝ, 0 < c →
      param1D d b c ∉ auxKernelSet Set.univ (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))) ∧
    (∀ c : ℝ,
      param1D d b c ∈ auxKernelSet Set.univ (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi)) ↔
        c = 0) ∧
    (∀ c : ℝ, ∀ ψ,
      MemEllipticKer Set.univ (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi)) (param1D d b c) ψ →
        ∀ x, ψ x = ψ 0) ∧
    (∀ c : ℝ, ∀ u₀ : ℝ → ℝ, (∃ t₁ t₂ : ℝ, u₀ t₁ ≠ u₀ t₂) →
      ¬ MemEllipticKer Set.univ (periodicBC (fun _ : Fin 1 ↦ 2 * Real.pi))
        (param1D d b c) (lift1D u₀)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun c hc ↦ ?_, fun c ↦ ?_, ?_, ?_⟩
  · rw [periodic1D_mem_auxKernelSet_iff hd.le]
    exact SturmLiouville.not_isPeriodicEigenvalue1D_pos_of_drift_ne_zero h2pi hd hb hc
  · rw [periodic1D_mem_auxKernelSet_iff hd.le]
    exact SturmLiouville.isPeriodicEigenvalue1D_of_drift_ne_zero h2pi hd hb
  · intro c ψ hker x
    obtain ⟨hreg, hper, hode⟩ := periodic1D_memEllipticKer_iff.mp hker
    have hx_eq : ψ x = unlift1D ψ (x 0) := by
      conv_lhs => rw [← lift1D_unlift1D ψ]
      rw [lift1D_apply]
    have h0_eq : ψ 0 = unlift1D ψ 0 := by rw [unlift1D_apply, map_zero]
    rw [hx_eq, h0_eq]
    by_cases hne : ∃ t : ℝ, unlift1D ψ t ≠ 0
    · exact (SturmLiouville.eq_const_and_zero_of_isPeriodicEigenpair1D_of_drift_ne_zero
        h2pi hd hb ((SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mpr
          ⟨hreg, hper, hode, hne⟩)).2 (x 0)
    · push Not at hne; rw [hne (x 0), hne 0]
  · intro c u₀ ⟨t₁, t₂, hne⟩ hker
    obtain ⟨hreg, hper, hode⟩ := periodic1D_memEllipticKer_iff.mp hker
    rw [unlift1D_lift1D] at hreg hper hode
    have hu_ne : ∃ t : ℝ, u₀ t ≠ 0 := by
      by_contra hall; push Not at hall; exact hne ((hall t₁).trans (hall t₂).symm)
    have hconst := (SturmLiouville.eq_const_and_zero_of_isPeriodicEigenpair1D_of_drift_ne_zero
      h2pi hd hb ((SturmLiouville.isPeriodicEigenpair1D_iff _ _ _ _ _).mpr
        ⟨hreg, hper, hode, hu_ne⟩)).2
    exact hne ((hconst t₁).trans (hconst t₂).symm)

end Papers.arxiv_2411_17553
