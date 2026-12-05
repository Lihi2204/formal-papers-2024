module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convolution.Commutator
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Elliptic Solvers, Level-Set Cutoffs, Smooth Truncation, and Harmonic Derivative Bounds

Classical $C^{2,\kappa}$ Poisson and harmonic Dirichlet solvers, positivity via the strong
interior minimum principle, interior ball containment, smooth mollified level-set cutoffs $\eta_q$,
smooth truncations $\psi_q$, and the interior third-derivative bound for harmonic functions in
`EuclideanSpace ℝ (Fin n)` (`main.tex`).

## Main declarations

- **Classical Poisson and harmonic Dirichlet solvers**:
  `Papers.«arxiv-2403.09356».exists_poisson_c2alpha_solution`,
  `Papers.«arxiv-2403.09356».pos_on_of_neg_laplacian_pos_and_zero_frontier`,
  `Papers.«arxiv-2403.09356».exists_harmonic_c2alpha_dirichlet_solution`.
- **Interior ball containment and smooth level-set cutoffs**:
  `Papers.«arxiv-2403.09356».ball_subset_of_pos_on_and_zero_frontier`,
  `Papers.«arxiv-2403.09356».levelSetCutoff`,
  `Papers.«arxiv-2403.09356».levelSetCutoff_def`,
  `Papers.«arxiv-2403.09356».levelSetCutoff_apply`,
  `Papers.«arxiv-2403.09356».contDiff_levelSetCutoff`,
  `Papers.«arxiv-2403.09356».levelSetCutoff_nonneg`,
  `Papers.«arxiv-2403.09356».levelSetCutoff_le_one`,
  `Papers.«arxiv-2403.09356».levelSetCutoff_eq_one_of_ge`,
  `Papers.«arxiv-2403.09356».levelSetCutoff_eq_zero_of_le`,
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_levelSetCutoff_le`.
- **Smooth truncation $\psi_q$**:
  `Papers.«arxiv-2403.09356».smoothTrunc`,
  `Papers.«arxiv-2403.09356».smoothTrunc_def`,
  `Papers.«arxiv-2403.09356».smoothTrunc_apply`,
  `Papers.«arxiv-2403.09356».smoothTrunc_eq_delta_of_one`,
  `Papers.«arxiv-2403.09356».smoothTrunc_eq_psi_of_zero`,
  `Papers.«arxiv-2403.09356».smoothTrunc_ge_of_ge`,
  `Papers.«arxiv-2403.09356».smoothTrunc_le_of_le`,
  `Papers.«arxiv-2403.09356».contDiffOn_smoothTrunc`,
  `Papers.«arxiv-2403.09356».norm_fderiv_smoothTrunc_le`,
  `Papers.«arxiv-2403.09356».smoothTrunc_bounds_on_domain`.
- **Interior third-derivative bound for harmonic functions**:
  `Papers.«arxiv-2403.09356».norm_iteratedFDeriv_three_le_of_harmonicOnNhd`,
  `Papers.«arxiv-2403.09356».exists_harm_d3_bound_const`.

## Source correspondence

- Section 3, Part 1 (`main.tex`, lines 297–307):
  `exists_poisson_c2alpha_solution`.
- Section 4, Part 1 and Step 1 (`main.tex`, lines 860–946,
  1082–1099): `exists_harmonic_c2alpha_dirichlet_solution`,
  `pos_on_of_neg_laplacian_pos_and_zero_frontier`, `ball_subset_of_pos_on_and_zero_frontier`,
  `levelSetCutoff`, `smoothTrunc`, and `exists_harm_d3_bound_const`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-! ### Classical Poisson and harmonic Dirichlet solvers -/

section EllipticSolvers

private lemma laplacian_coeffs_bounds {n : ℕ} {κ : ℝ≥0}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (∀ i j : Fin n,
      (∀ _ ∈ Ω, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal κ
        (fun _ : EuclideanSpace ℝ (Fin n) ↦
          (1 : Matrix (Fin n) (Fin n) ℝ) i j) Ω) ∧
    ((∀ _ ∈ Ω, ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal κ
        (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Ω) ∧
    ((∀ _ ∈ Ω, |(0 : ℝ)| ≤ (1 : ℝ)) ∧
      HolderOnWith (1 : ℝ).toNNReal κ (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ω) := by
  refine ⟨fun i j ↦ ⟨fun _ _ ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
    fun _ _ _ _ ↦ by simp⟩, ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩,
    ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩⟩

/-- Classical $C^{2,\kappa}$ Poisson Dirichlet solver on a bounded $C^{2,\kappa}$ domain
$\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$): solves $-(2n - 2)\Delta \psi = h$ in $\Omega$ with
$\psi = 0$ on $\partial \Omega$. -/
theorem exists_poisson_c2alpha_solution {n : ℕ} (hn : 2 ≤ n) {κ : ℝ≥0}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {Mh : ℝ} (hMh : 0 ≤ Mh)
    (hh_bdd : ∀ x ∈ Ω, |h x| ≤ Mh) (hh_hol : HolderOnWith Mh.toNNReal κ h Ω) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn ψ (closure Ω) ∧
      ContDiffOn ℝ 2 ψ Ω ∧
      (∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Ω,
        |ψ x| ≤ M ∧ ‖fderiv ℝ ψ x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M) ∧
      (∃ K : ℝ≥0, HolderOnWith K κ (iteratedFDeriv ℝ 2 ψ) Ω) ∧
      (∀ x ∈ Ω, -(2 * ((n : ℝ) - 1)) * Δ ψ x = h x) ∧
      (∀ z ∈ frontier Ω, ψ z = 0) := by
  let cn : ℝ := -(2 * ((n : ℝ) - 1))
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcn_neg : cn ≤ -2 := by dsimp [cn]; linarith
  have hcn_ne : cn ≠ 0 := by linarith
  have hcn_inv_abs : |cn⁻¹| ≤ 1 := by
    rw [abs_inv, inv_le_one_iff₀]
    right
    rw [abs_of_neg (by linarith)]
    linarith
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ cn⁻¹ * h x
  have hf_bdd : ∀ x ∈ Ω, |f x| ≤ Mh := fun x hx ↦ by
    dsimp [f]
    rw [abs_mul]
    calc |cn⁻¹| * |h x| ≤ 1 * Mh :=
          mul_le_mul hcn_inv_abs (hh_bdd x hx) (abs_nonneg _) zero_le_one
      _ = Mh := one_mul Mh
  have hf_hol : HolderOnWith Mh.toNNReal κ f Ω := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    dsimp [f]
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
    have hhd := hh_hol.dist_le hx hy
    rw [Real.coe_toNNReal _ hMh] at hhd
    rw [max_eq_left hMh]
    calc |cn⁻¹| * dist (h x) (h y)
        ≤ 1 * (Mh * dist x y ^ (κ : ℝ)) :=
          mul_le_mul hcn_inv_abs hhd dist_nonneg zero_le_one
      _ = Mh * dist x y ^ (κ : ℝ) := one_mul _
  obtain ⟨ha, hb, hc⟩ := laplacian_coeffs_bounds Ω
  have h0_bdd : ∀ x ∈ Ω, |(0 : ℝ)| ≤ (0 : ℝ) ∧
      ‖fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ 0 ∧
      ‖iteratedFDeriv ℝ 2 (0 : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ 0 := fun x _ ↦ by
    simp
  have h0_hol : HolderOnWith (0 : ℝ).toNNReal κ
      (iteratedFDeriv ℝ 2 (0 : EuclideanSpace ℝ (Fin n) → ℝ)) Ω := by
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    have hz : ∀ z : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ 2 (0 : EuclideanSpace ℝ (Fin n) → ℝ) z = 0 := fun z ↦ by
      change iteratedFDeriv ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) z = 0
      rw [iteratedFDeriv_const_of_ne (by decide)]
      simp
    simp [hz]
  obtain ⟨ψ, hψ_cont, hψ_cd, ⟨M_u, hψ_bdd⟩, ⟨K_u, hψ_hol⟩, hψ_eq, hψ_bdry⟩ :=
    TauCeti.PDE.schauder_boundary_dirichlet_exists_aux (by omega) hκ0 hκ1 hΩ
      (TauCeti.PDE.uniformlyEllipticOn_const_one_one Ω) zero_le_one hMh le_rfl
      ha hb hc (fun _ _ ↦ le_rfl) ⟨hf_bdd, hf_hol⟩
      continuousOn_const contDiffOn_const h0_bdd h0_hol
  refine ⟨ψ, hψ_cont, hψ_cd, ⟨max 1 M_u, le_max_left 1 M_u, fun x hx ↦ ?_⟩,
    ⟨K_u, hψ_hol⟩, fun x hx ↦ ?_, fun z hz ↦ by simpa using hψ_bdry z hz⟩
  · refine ⟨(hψ_bdd x hx).1.trans (le_max_right _ _),
      (hψ_bdd x hx).2.1.trans (le_max_right _ _),
      (hψ_bdd x hx).2.2.trans (le_max_right _ _)⟩
  · have hΔ := hψ_eq x hx
    change TauCeti.PDE.nonDivergenceOp (fun _ ↦ 1) 0 0 ψ x = f x at hΔ
    rw [TauCeti.PDE.nonDivergenceOp_one_zero_zero_eq_laplacian] at hΔ
    calc cn * Δ ψ x = cn * (cn⁻¹ * h x) := by rw [hΔ]
      _ = h x := mul_inv_cancel_left₀ hcn_ne (h x)

/-- Interior positivity of a $C^2(\Omega) \cap C(\overline{\Omega})$ function satisfying
$\Delta \psi < 0$ in a bounded open set $\Omega$ and $\psi = 0$ on $\partial \Omega$. -/
theorem pos_on_of_neg_laplacian_pos_and_zero_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 2 ψ Ω)
    (hΔ : ∀ x ∈ Ω, Δ ψ x < 0) (hbdry : ∀ z ∈ frontier Ω, ψ z = 0) :
    ∀ x ∈ Ω, 0 < ψ x := by
  intro x hx
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
    hΩ_bdd.isCompact_closure.exists_isMinOn ⟨x, subset_closure hx⟩ hψ_cont
  have hmin_le : ψ x₀ ≤ ψ x := isMinOn_iff.mp hx₀_min x (subset_closure hx)
  have hx₀_not : x₀ ∉ Ω := by
    intro hx₀_in
    have hloc : IsLocalMin ψ x₀ := by
      refine Filter.eventually_of_mem (hΩ_open.mem_nhds hx₀_in) fun y hy ↦ ?_
      exact isMinOn_iff.mp hx₀_min y (subset_closure hy)
    have hlap := TauCeti.laplacian_nonneg_of_isLocalMin
      (hψ_cd.contDiffAt (hΩ_open.mem_nhds hx₀_in)) hloc
    linarith [hΔ x₀ hx₀_in]
  have hx₀_fr : x₀ ∈ frontier Ω := ⟨hx₀_cl, by rwa [hΩ_open.interior_eq]⟩
  have hψ_x₀ : ψ x₀ = 0 := hbdry x₀ hx₀_fr
  by_contra! hle
  have hx_eq : ψ x = 0 := le_antisymm hle (hψ_x₀ ▸ hmin_le)
  have hloc_x : IsLocalMin ψ x := by
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ ?_
    rw [hx_eq, ← hψ_x₀]
    exact isMinOn_iff.mp hx₀_min y (subset_closure hy)
  have hlap_x := TauCeti.laplacian_nonneg_of_isLocalMin
    (hψ_cd.contDiffAt (hΩ_open.mem_nhds hx)) hloc_x
  linarith [hΔ x hx]

/-- Classical $C^{2,\kappa}$ harmonic Dirichlet solver on a bounded $C^{2,\kappa}$ domain
$\Omega \subseteq \mathbb{R}^n$: solves $\Delta v^b = 0$ in $\Omega$ with $v^b = g$ on
$\partial \Omega$, upgrading interior regularity to $C^\infty(\Omega)$ via real-analyticity of
harmonic functions. -/
theorem exists_harmonic_c2alpha_dirichlet_solution {n : ℕ} (hn : 0 < n) {κ : ℝ≥0}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsC2AlphaDomain hn Ω κ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hg_cont : ContinuousOn g (closure Ω)) (hg_cd : ContDiffOn ℝ 2 g Ω)
    (hg_bdd : ∀ x ∈ Ω,
      |g x| ≤ Mg ∧ ‖fderiv ℝ g x‖ ≤ Mg ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ Mg)
    (hg_hol : HolderOnWith Mg.toNNReal κ (iteratedFDeriv ℝ 2 g) Ω) :
    ∃ vb : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn vb (closure Ω) ∧
      ContDiffOn ℝ 2 vb Ω ∧
      ContDiffOn ℝ ∞ vb Ω ∧
      (∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Ω,
        |vb x| ≤ M ∧ ‖fderiv ℝ vb x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 vb x‖ ≤ M) ∧
      (∃ K : ℝ≥0, HolderOnWith K κ (iteratedFDeriv ℝ 2 vb) Ω) ∧
      (∀ x ∈ Ω, Δ vb x = 0) ∧
      (∀ z ∈ frontier Ω, vb z = g z) := by
  obtain ⟨ha, hb, hc⟩ := laplacian_coeffs_bounds Ω
  have hf : (∀ _ ∈ Ω, |(0 : ℝ)| ≤ (0 : ℝ)) ∧
      HolderOnWith (0 : ℝ).toNNReal κ (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ω :=
    ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  obtain ⟨vb, hvb_cont, hvb_cd2, ⟨M_u, hvb_bdd⟩, ⟨K_u, hvb_hol⟩, hvb_eq, hvb_bdry⟩ :=
    TauCeti.PDE.schauder_boundary_dirichlet_exists_aux hn hκ0 hκ1 hΩ
      (TauCeti.PDE.uniformlyEllipticOn_const_one_one Ω) zero_le_one le_rfl hMg
      ha hb hc (fun _ _ ↦ le_rfl) hf hg_cont hg_cd hg_bdd hg_hol
  have hΔ : ∀ x ∈ Ω, Δ vb x = 0 := fun x hx ↦ by
    have h := hvb_eq x hx
    change TauCeti.PDE.nonDivergenceOp (fun _ ↦ 1) 0 0 vb x = 0 at h
    rwa [TauCeti.PDE.nonDivergenceOp_one_zero_zero_eq_laplacian] at h
  have hHarm : HarmonicOnNhd vb Ω := fun x hx ↦
    ⟨hvb_cd2.contDiffAt (hΩ.isOpen.mem_nhds hx),
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) hΔ⟩
  have hvb_cd_infty : ContDiffOn ℝ ∞ vb Ω :=
    hHarm.analyticOnNhd.contDiffOn_of_completeSpace
  refine ⟨vb, hvb_cont, hvb_cd2, hvb_cd_infty,
    ⟨max 1 M_u, le_max_left 1 M_u, fun x hx ↦
      ⟨(hvb_bdd x hx).1.trans (le_max_right _ _),
       (hvb_bdd x hx).2.1.trans (le_max_right _ _),
       (hvb_bdd x hx).2.2.trans (le_max_right _ _)⟩⟩,
    ⟨K_u, hvb_hol⟩, hΔ, hvb_bdry⟩

end EllipticSolvers

/-! ### Interior ball containment and smooth level-set cutoffs -/

section LevelSetCutoffs

/-- If $\psi \in C^1(\Omega) \cap C(\overline{\Omega})$ vanishes on $\partial \Omega$ with
$\|D\psi\| \le M_\psi$ in $\Omega$, and $\psi(x) \ge c > 0$ at $x \in \Omega$, then
$B_{c / M_\psi}(x) \subseteq \Omega$ and $|\psi(y) - \psi(x)| \le M_\psi \|y - x\|$ on
$B_{c / M_\psi}(x)$. -/
theorem ball_subset_of_pos_on_and_zero_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Mψ c : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hψ_cd : ContDiffOn ℝ 1 ψ Ω) (hbdry : ∀ z ∈ frontier Ω, ψ z = 0)
    (hMψ : 0 < Mψ) (hψ_bnd : ∀ z ∈ Ω, ‖fderiv ℝ ψ z‖ ≤ Mψ)
    (hx : x ∈ Ω) (hc : 0 < c) (hcx : c ≤ ψ x) :
    Metric.ball x (c / Mψ) ⊆ Ω ∧
      ∀ y ∈ Metric.ball x (c / Mψ), |ψ y - ψ x| ≤ Mψ * ‖y - x‖ := by
  have hsub : Metric.ball x (c / Mψ) ⊆ Ω := by
    intro y hy
    by_contra hy_not
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    let S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Ωᶜ
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hγ_cont)
    have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hy_not⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 (fun h0 ↦ ?_)
      have hγ0 : γ 0 ∈ Ω := by simpa [γ] using hx
      exact ht₀_mem.2 (h0 ▸ hγ0)
    have hIco_mem : ∀ t ∈ Ico 0 t₀, γ t ∈ Ω := fun t ht ↦ by
      by_contra hnot
      have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hnot⟩
      exact (csInf_le hS_bdd ht_S).not_gt ht.2
    have hbound : ∀ t ∈ Ico 0 t₀, |ψ (γ t) - ψ x| ≤ Mψ * ‖y - x‖ := fun t ht ↦ by
      have hseg_sub : segment ℝ x (γ t) ⊆ Ω := fun z hz ↦ by
        obtain ⟨a, b, ha, hb, hab, hzeq⟩ := hz
        have h_eq : z = γ (b * t) := by
          simp only [γ]
          rw [← hzeq]
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]
          module
        have hbt_mem : b * t ∈ Ico 0 t₀ := by
          refine ⟨mul_nonneg hb ht.1, ?_⟩
          have hb1 : b ≤ 1 := by linarith
          calc b * t ≤ 1 * t := mul_le_mul_of_nonneg_right hb1 ht.1
            _ = t := one_mul t
            _ < t₀ := ht.2
        rw [h_eq]
        exact hIco_mem (b * t) hbt_mem
      have hdiff : ∀ z ∈ segment ℝ x (γ t), DifferentiableAt ℝ ψ z := fun z hz ↦
        (hψ_cd.contDiffAt (hΩ_open.mem_nhds (hseg_sub hz))).differentiableAt one_ne_zero
      have hmv := (convex_segment x (γ t)).norm_image_sub_le_of_norm_fderiv_le
        hdiff (fun z hz ↦ hψ_bnd z (hseg_sub hz))
        (left_mem_segment ℝ x (γ t)) (right_mem_segment ℝ x (γ t))
      rw [Real.norm_eq_abs] at hmv
      have hnorm : ‖γ t - x‖ ≤ ‖y - x‖ := by
        have hsub_eq : γ t - x = t • (y - x) := by simp [γ]
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) (ht.2.le.trans ht₀_mem.1.2)
      exact hmv.trans (mul_le_mul_of_nonneg_left hnorm hMψ.le)
    let seq : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * t₀
    have hseq_mem : ∀ k : ℕ, seq k ∈ Ico 0 t₀ := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk2 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one hk1]
        linarith
      have hfac_pos : 0 < 1 - 1 / ((k : ℝ) + 2) := sub_pos.mpr hk2
      refine ⟨mul_nonneg hfac_pos.le ht₀_pos.le, ?_⟩
      nlinarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 t₀) := by
      have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        refine h.congr fun k ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have hfac : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hinv
      simpa [seq] using hfac.mul tendsto_const_nhds
    have hγ_lim : Filter.Tendsto (fun k ↦ γ (seq k)) Filter.atTop (𝓝 (γ t₀)) :=
      (hγ_cont.tendsto t₀).comp hseq_lim
    have hγ_t₀_cl : γ t₀ ∈ closure Ω := by
      refine mem_closure_of_tendsto hγ_lim ?_
      exact Filter.Eventually.of_forall fun k ↦ hIco_mem (seq k) (hseq_mem k)
    have hγ_t₀_fr : γ t₀ ∈ frontier Ω := ⟨hγ_t₀_cl, by
      rw [hΩ_open.interior_eq]
      exact ht₀_mem.2⟩
    have hψ_t₀_zero : ψ (γ t₀) = 0 := hbdry (γ t₀) hγ_t₀_fr
    have hψ_lim : Filter.Tendsto (fun k ↦ |ψ (γ (seq k)) - ψ x|) Filter.atTop
        (𝓝 |ψ (γ t₀) - ψ x|) := by
      have hcont := (hψ_cont.continuousWithinAt hγ_t₀_cl).tendsto
      have hmem : ∀ᶠ k in Filter.atTop, γ (seq k) ∈ closure Ω :=
        Filter.Eventually.of_forall fun k ↦ subset_closure (hIco_mem (seq k) (hseq_mem k))
      exact ((hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hγ_lim hmem)).sub_const (ψ x)).abs
    have hle_lim : |ψ (γ t₀) - ψ x| ≤ Mψ * ‖y - x‖ :=
      le_of_tendsto hψ_lim (Filter.Eventually.of_forall fun k ↦ hbound (seq k) (hseq_mem k))
    rw [hψ_t₀_zero, zero_sub, abs_neg] at hle_lim
    have hy_dist : ‖y - x‖ < c / Mψ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hstrict : Mψ * ‖y - x‖ < c := by
      calc Mψ * ‖y - x‖ < Mψ * (c / Mψ) := mul_lt_mul_of_pos_left hy_dist hMψ
        _ = c := mul_div_cancel₀ c hMψ.ne'
    linarith [le_abs_self (ψ x)]
  refine ⟨hsub, fun y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ Metric.ball x (c / Mψ), DifferentiableAt ℝ ψ z := fun z hz ↦
    (hψ_cd.contDiffAt (hΩ_open.mem_nhds (hsub hz))).differentiableAt one_ne_zero
  have hc_pos : 0 < c / Mψ := div_pos hc hMψ
  simpa only [Real.norm_eq_abs] using
    (convex_ball x (c / Mψ)).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz ↦ hψ_bnd z (hsub hz)) (Metric.mem_ball_self hc_pos) hy

/-- Smooth mollified level-set cutoff $\eta$ adapted to $\{x \in \Omega : \psi(x) > a\}$ and
$\{x \in \Omega : \psi(x) > b\}$ ($0 < a < b$), obtained by radially mollifying the indicator of
$\{x \in \Omega : \psi(x) > (a + b) / 2\}$ at radius $\min((b - a) / (4 M_\psi), a / (2 M_\psi))$.
-/
def levelSetCutoff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (a b Mψ : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump
    (min ((b - a) / (4 * Mψ)) (a / (2 * Mψ)))
    ({x ∈ Ω | (a + b) / 2 < ψ x}.indicator (fun _ ↦ (1 : ℝ)))

/-- Definitional formula for `Papers.«arxiv-2403.09356».levelSetCutoff`. -/
theorem levelSetCutoff_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (a b Mψ : ℝ) :
    levelSetCutoff Ω ψ a b Mψ =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump
        (min ((b - a) / (4 * Mψ)) (a / (2 * Mψ)))
        ({x ∈ Ω | (a + b) / 2 < ψ x}.indicator (fun _ ↦ (1 : ℝ))) := by
  rw [levelSetCutoff]

/-- Pointwise evaluation of `Papers.«arxiv-2403.09356».levelSetCutoff`. -/
@[simp, grind =]
theorem levelSetCutoff_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (a b Mψ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    levelSetCutoff Ω ψ a b Mψ x =
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump
        (min ((b - a) / (4 * Mψ)) (a / (2 * Mψ)))
        ({x ∈ Ω | (a + b) / 2 < ψ x}.indicator (fun _ ↦ (1 : ℝ))) x := by
  rw [levelSetCutoff]

private lemma levelSetCutoff_radius_pos {a b Mψ : ℝ} (hMψ : 0 < Mψ) (ha : 0 < a) (hab : a < b) :
    0 < min ((b - a) / (4 * Mψ)) (a / (2 * Mψ)) :=
  lt_min (div_pos (sub_pos.mpr hab) (by positivity)) (div_pos ha (by positivity))

private lemma locallyIntegrable_levelSetIndicator {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cd : ContDiffOn ℝ 1 ψ Ω) (a b : ℝ) :
    LocallyIntegrable
      ({x ∈ Ω | (a + b) / 2 < ψ x}.indicator (fun _ ↦ (1 : ℝ))) volume := by
  have hS_open : IsOpen {x ∈ Ω | (a + b) / 2 < ψ x} :=
    hψ_cd.continuousOn.isOpen_inter_preimage hΩ_open isOpen_Ioi
  exact (locallyIntegrable_const (1 : ℝ)).indicator hS_open.measurableSet

/-- Infinite smoothness of `Papers.«arxiv-2403.09356».levelSetCutoff`. -/
theorem contDiff_levelSetCutoff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {a b Mψ : ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cd : ContDiffOn ℝ 1 ψ Ω)
    (hMψ : 0 < Mψ) (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (levelSetCutoff Ω ψ a b Mψ) := by
  rw [levelSetCutoff_def]
  exact MeasureTheory.contDiff_radialMollification (levelSetCutoff_radius_pos hMψ ha hab)
    (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump
    (locallyIntegrable_levelSetIndicator hΩ_open hψ_cd a b)

/-- Nonnegativity $0 \le \eta(x)$ of `Papers.«arxiv-2403.09356».levelSetCutoff`. -/
theorem levelSetCutoff_nonneg {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) {a b Mψ : ℝ}
    (hMψ : 0 < Mψ) (ha : 0 < a) (hab : a < b) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ levelSetCutoff Ω ψ a b Mψ x := by
  rw [levelSetCutoff_apply]
  exact MeasureTheory.radialMollification_nonneg
    (levelSetCutoff_radius_pos hMψ ha hab).le
    MeasureTheory.normalizedRadialBump_nonneg
    (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) x

/-- Upper bound $\eta(x) \le 1$ of `Papers.«arxiv-2403.09356».levelSetCutoff`. -/
theorem levelSetCutoff_le_one {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) {a b Mψ : ℝ}
    (hMψ : 0 < Mψ) (ha : 0 < a) (hab : a < b) (x : EuclideanSpace ℝ (Fin n)) :
    levelSetCutoff Ω ψ a b Mψ x ≤ 1 := by
  let r := min ((b - a) / (4 * Mψ)) (a / (2 * Mψ))
  have hr : 0 < r := levelSetCutoff_radius_pos hMψ ha hab
  let χ : EuclideanSpace ℝ (Fin n) → ℝ :=
    {x ∈ Ω | (a + b) / 2 < ψ x}.indicator (fun _ ↦ (1 : ℝ))
  have hint : Integrable
      (MeasureTheory.rescaledMollifier
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) r) volume :=
    MeasureTheory.integrable_rescaledMollifier hr MeasureTheory.integrable_normalizedRadialBump
  have hnorm : ‖levelSetCutoff Ω ψ a b Mψ x‖ ≤ 1 := by
    rw [levelSetCutoff_apply, MeasureTheory.radialMollification_apply]
    refine (MeasureTheory.norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y ↦ ?_))
      |>.trans_eq ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
        (MeasureTheory.rescaledMollifier_nonneg hr.le
          MeasureTheory.normalizedRadialBump_nonneg y)]
      have hχ : |χ (x - y)| ≤ 1 := by
        dsimp [χ]
        by_cases hy : x - y ∈ {z ∈ Ω | (a + b) / 2 < ψ z} <;> simp [hy]
      exact mul_le_of_le_one_left (MeasureTheory.rescaledMollifier_nonneg hr.le
        MeasureTheory.normalizedRadialBump_nonneg y) hχ
    · exact (MeasureTheory.integral_rescaledMollifier hr).trans
        MeasureTheory.integral_normalizedRadialBump
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hnorm)

/-- `Papers.«arxiv-2403.09356».levelSetCutoff` equals $1$ at every point $x \in \Omega$ with
$\psi(x) \ge b$. -/
theorem levelSetCutoff_eq_one_of_ge {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {a b Mψ : ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hψ_cd : ContDiffOn ℝ 1 ψ Ω) (hbdry : ∀ z ∈ frontier Ω, ψ z = 0)
    (hMψ : 0 < Mψ) (hψ_bnd : ∀ z ∈ Ω, ‖fderiv ℝ ψ z‖ ≤ Mψ)
    (ha : 0 < a) (hab : a < b) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hbx : b ≤ ψ x) :
    levelSetCutoff Ω ψ a b Mψ x = 1 := by
  let r := min ((b - a) / (4 * Mψ)) (a / (2 * Mψ))
  have hr : 0 < r := levelSetCutoff_radius_pos hMψ ha hab
  have hb_pos : 0 < b := ha.trans hab
  obtain ⟨hball_sub, hball_lip⟩ :=
    ball_subset_of_pos_on_and_zero_frontier hΩ_open hψ_cont hψ_cd hbdry hMψ hψ_bnd hx hb_pos hbx
  have hr_lt : r < b / Mψ := by
    have h1 : r ≤ a / (2 * Mψ) := min_le_right _ _
    have h2 : a / (2 * Mψ) < b / (2 * Mψ) := div_lt_div_of_pos_right hab (by positivity)
    have h3 : b / (2 * Mψ) < b / Mψ := by
      rw [div_lt_div_iff₀ (by positivity) hMψ]
      nlinarith
    exact h1.trans_lt (h2.trans h3)
  rw [levelSetCutoff_apply, MeasureTheory.radialMollification_apply]
  have heq :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ({z ∈ Ω | (a + b) / 2 < ψ z}.indicator (fun _ ↦ (1 : ℝ)) (x - y)) *
          MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump r y) =
      fun y : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.rescaledMollifier
          (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) r y := by
    funext y
    by_cases hy : r ≤ ‖y‖
    · rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hr
        (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy, mul_zero]
    · push Not at hy
      have hmem_ball : x - y ∈ Metric.ball x (b / Mψ) := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hy.trans hr_lt
      have hmem_Ω : x - y ∈ Ω := hball_sub hmem_ball
      have hdiff := hball_lip (x - y) hmem_ball
      rw [sub_sub_cancel_left, norm_neg] at hdiff
      have hMr : Mψ * ‖y‖ ≤ (b - a) / 4 := by
        have hy_le : ‖y‖ ≤ (b - a) / (4 * Mψ) := hy.le.trans (min_le_left _ _)
        calc Mψ * ‖y‖ ≤ Mψ * ((b - a) / (4 * Mψ)) := mul_le_mul_of_nonneg_left hy_le hMψ.le
          _ = (b - a) / 4 := by field_simp [hMψ.ne']
      have hψ_gt : (a + b) / 2 < ψ (x - y) := by
        have h1 := (abs_le.mp hdiff).1
        linarith
      have hmem_set : x - y ∈ {z ∈ Ω | (a + b) / 2 < ψ z} := ⟨hmem_Ω, hψ_gt⟩
      rw [Set.indicator_of_mem hmem_set, one_mul]
  rw [heq, MeasureTheory.integral_rescaledMollifier hr,
    MeasureTheory.integral_normalizedRadialBump]

/-- `Papers.«arxiv-2403.09356».levelSetCutoff` vanishes at every point $x$ outside $\Omega$ or with
$\psi(x) \le a$. -/
theorem levelSetCutoff_eq_zero_of_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {a b Mψ : ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hψ_cd : ContDiffOn ℝ 1 ψ Ω) (hbdry : ∀ z ∈ frontier Ω, ψ z = 0)
    (hMψ : 0 < Mψ) (hψ_bnd : ∀ z ∈ Ω, ‖fderiv ℝ ψ z‖ ≤ Mψ)
    (ha : 0 < a) (hab : a < b) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ Ω ∨ ψ x ≤ a) :
    levelSetCutoff Ω ψ a b Mψ x = 0 := by
  let r := min ((b - a) / (4 * Mψ)) (a / (2 * Mψ))
  have hr : 0 < r := levelSetCutoff_radius_pos hMψ ha hab
  rw [levelSetCutoff_apply, MeasureTheory.radialMollification_apply]
  have hzero : ∀ y : EuclideanSpace ℝ (Fin n),
      ({z ∈ Ω | (a + b) / 2 < ψ z}.indicator (fun _ ↦ (1 : ℝ)) (x - y)) *
        MeasureTheory.rescaledMollifier MeasureTheory.normalizedRadialBump r y = 0 := by
    intro y
    by_cases hy : r ≤ ‖y‖
    · rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hr
        (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy, mul_zero]
    · push Not at hy
      have hnot : x - y ∉ {z ∈ Ω | (a + b) / 2 < ψ z} := by
        intro hmem
        rcases hmem with ⟨hxy_Ω, hxy_ψ⟩
        have hc_pos : 0 < (a + b) / 2 := by linarith
        obtain ⟨hball_sub, hball_lip⟩ := ball_subset_of_pos_on_and_zero_frontier
          hΩ_open hψ_cont hψ_cd hbdry hMψ hψ_bnd hxy_Ω hc_pos hxy_ψ.le
        have hx_ball : x ∈ Metric.ball (x - y) (((a + b) / 2) / Mψ) := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel]
          have h1 : ‖y‖ < a / (2 * Mψ) := hy.trans_le (min_le_right _ _)
          have h2 : a / (2 * Mψ) < ((a + b) / 2) / Mψ := by
            rw [div_div]
            exact div_lt_div_of_pos_right (by linarith) (by positivity)
          exact h1.trans h2
        have hx_Ω : x ∈ Ω := hball_sub hx_ball
        have hdiff := hball_lip x hx_ball
        rw [sub_sub_cancel] at hdiff
        have hMr : Mψ * ‖y‖ ≤ (b - a) / 4 := by
          have hy_le : ‖y‖ ≤ (b - a) / (4 * Mψ) := hy.le.trans (min_le_left _ _)
          calc Mψ * ‖y‖ ≤ Mψ * ((b - a) / (4 * Mψ)) := mul_le_mul_of_nonneg_left hy_le hMψ.le
            _ = (b - a) / 4 := by field_simp [hMψ.ne']
        have hψ_gt : a < ψ x := by
          have h1 := (abs_le.mp hdiff).1
          linarith
        rcases hx with hx_not | hx_le
        · exact hx_not hx_Ω
        · linarith
      rw [Set.indicator_of_notMem hnot, zero_mul]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hzero),
    MeasureTheory.integral_zero]

/-- Derivative bound $\|D^k \eta(x)\| \le C_k(\widetilde{\Phi}) ((b - a) / (4 M_\psi))^{-k}$
for `Papers.«arxiv-2403.09356».levelSetCutoff` when $b - a \le 2a$. -/
theorem norm_iteratedFDeriv_levelSetCutoff_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {a b Mψ : ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cd : ContDiffOn ℝ 1 ψ Ω)
    (hMψ : 0 < Mψ) (ha : 0 < a) (hab : a < b) (hba : b - a ≤ 2 * a)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (levelSetCutoff Ω ψ a b Mψ) x‖ ≤
      MeasureTheory.mollifierDerivConst
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) k *
        ((b - a) / (4 * Mψ)) ^ (-(k : ℝ)) := by
  have hmin : min ((b - a) / (4 * Mψ)) (a / (2 * Mψ)) = (b - a) / (4 * Mψ) := by
    refine min_eq_left ?_
    calc (b - a) / (4 * Mψ) ≤ (2 * a) / (4 * Mψ) :=
          div_le_div_of_nonneg_right hba (by positivity)
      _ = a / (2 * Mψ) := by ring
  have hr : 0 < (b - a) / (4 * Mψ) := by
    rw [← hmin]
    exact levelSetCutoff_radius_pos hMψ ha hab
  rw [levelSetCutoff_def, hmin]
  have h := MeasureTheory.norm_iteratedFDeriv_radialMollification_le (m := k) (M := 1) (x := x)
    hr (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    MeasureTheory.contDiff_normalizedRadialBump
    (locallyIntegrable_levelSetIndicator hΩ_open hψ_cd a b)
    (fun y _ ↦ by
      by_cases hy : y ∈ {z ∈ Ω | (a + b) / 2 < ψ z} <;> simp [hy])
  simpa only [mul_one] using h

end LevelSetCutoffs

/-! ### Smooth truncation $\psi_q$ -/

section SmoothTrunc

/-- Smooth level-set truncation $\psi_q(x) = \eta(x)^2 \delta + (1 - \eta(x)^2)\psi(x)$ at
threshold $\delta$. -/
def smoothTrunc {n : ℕ} (η ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (η x) ^ 2 * δ + (1 - (η x) ^ 2) * ψ x

/-- Definitional formula for `Papers.«arxiv-2403.09356».smoothTrunc`. -/
theorem smoothTrunc_def {n : ℕ} (η ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) :
    smoothTrunc η ψ δ = fun x ↦ (η x) ^ 2 * δ + (1 - (η x) ^ 2) * ψ x := by
  ext x
  rw [smoothTrunc]

/-- Pointwise evaluation of `Papers.«arxiv-2403.09356».smoothTrunc`. -/
@[simp, grind =]
theorem smoothTrunc_apply {n : ℕ} (η ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothTrunc η ψ δ x = (η x) ^ 2 * δ + (1 - (η x) ^ 2) * ψ x := by
  rw [smoothTrunc]

/-- Where $\eta(x) = 1$, `Papers.«arxiv-2403.09356».smoothTrunc` equals $\delta$. -/
theorem smoothTrunc_eq_delta_of_one {n : ℕ} {η ψ : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hη : η x = 1) :
    smoothTrunc η ψ δ x = δ := by
  simp [hη]

/-- Where $\eta(x) = 0$, `Papers.«arxiv-2403.09356».smoothTrunc` equals $\psi(x)$. -/
theorem smoothTrunc_eq_psi_of_zero {n : ℕ} {η ψ : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hη : η x = 0) :
    smoothTrunc η ψ δ x = ψ x := by
  simp [hη]

/-- Convex-combination lower bound: if $0 \le \eta(x) \le 1$ and $\psi(x) \ge \delta$, then
`smoothTrunc η ψ δ x ≥ δ`. -/
theorem smoothTrunc_ge_of_ge {n : ℕ} {η ψ : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hη0 : 0 ≤ η x) (hη1 : η x ≤ 1) (hψ : δ ≤ ψ x) :
    δ ≤ smoothTrunc η ψ δ x := by
  have hsq_le : (η x) ^ 2 ≤ 1 := by nlinarith
  have h1sq : 0 ≤ 1 - (η x) ^ 2 := sub_nonneg.mpr hsq_le
  rw [smoothTrunc_apply]
  nlinarith

/-- Convex-combination upper bound: if $0 \le \eta(x) \le 1$, $\delta \ge 0$, and
$\psi(x) \le 2\delta$, then `smoothTrunc η ψ δ x ≤ 2 * δ`. -/
theorem smoothTrunc_le_of_le {n : ℕ} {η ψ : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hη0 : 0 ≤ η x) (hη1 : η x ≤ 1)
    (hδ : 0 ≤ δ) (hψ : ψ x ≤ 2 * δ) :
    smoothTrunc η ψ δ x ≤ 2 * δ := by
  have hsq_nonneg : 0 ≤ (η x) ^ 2 := sq_nonneg (η x)
  have hsq_le : (η x) ^ 2 ≤ 1 := by nlinarith
  have h1sq : 0 ≤ 1 - (η x) ^ 2 := sub_nonneg.mpr hsq_le
  rw [smoothTrunc_apply]
  nlinarith

/-- `Papers.«arxiv-2403.09356».smoothTrunc` inherits `ContDiffOn ℝ m` regularity on $\Omega$. -/
theorem contDiffOn_smoothTrunc {n : ℕ} {m : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {η ψ : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
    (hη : ContDiffOn ℝ m η Ω) (hψ : ContDiffOn ℝ m ψ Ω) :
    ContDiffOn ℝ m (smoothTrunc η ψ δ) Ω := by
  rw [smoothTrunc_def]
  exact ((hη.pow 2).mul contDiffOn_const).add ((contDiffOn_const.sub (hη.pow 2)).mul hψ)

private lemma hasFDerivAt_smoothTrunc {n : ℕ} {η ψ : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hη : DifferentiableAt ℝ η x)
    (hψ : DifferentiableAt ℝ ψ x) :
    HasFDerivAt (smoothTrunc η ψ δ)
      ((1 - (η x) ^ 2) • fderiv ℝ ψ x + (2 * η x * (δ - ψ x)) • fderiv ℝ η x) x := by
  have hη2 : HasFDerivAt (fun y ↦ (η y) ^ 2) ((2 * η x) • fderiv ℝ η x) x := by
    have h := hη.hasFDerivAt.pow 2
    simpa [pow_one, mul_comm (2 : ℝ) (η x)] using h
  have h1 : HasFDerivAt (fun y ↦ (η y) ^ 2 * δ) ((2 * η x * δ) • fderiv ℝ η x) x := by
    have h := hη2.mul_const δ
    convert h using 1
    ext v
    simp [mul_assoc, mul_comm]
  have hsub : HasFDerivAt (fun y ↦ 1 - (η y) ^ 2) ((-(2 * η x)) • fderiv ℝ η x) x := by
    have h := (hasFDerivAt_const (1 : ℝ) x).sub hη2
    convert h using 1
    ext v
    simp [neg_smul]
  have h2 : HasFDerivAt (fun y ↦ (1 - (η y) ^ 2) * ψ y)
      ((1 - (η x) ^ 2) • fderiv ℝ ψ x + (-(2 * η x * ψ x)) • fderiv ℝ η x) x := by
    have h := hsub.mul hψ.hasFDerivAt
    convert h using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum := h1.add h2
  convert hsum using 1
  · ext y
    rw [smoothTrunc_apply, Pi.add_apply]
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-- Uniform gradient bound $\|D\psi_q(x)\| \le (1 + 16 C_1(\widetilde{\Phi})) M_\psi$ on
$\Omega$, independent of $\delta > 0$, when $\eta = \mathrm{levelSetCutoff}\ \Omega\ \psi\
(\frac{3}{2}\delta)\ (2\delta)\ M_\psi$. -/
theorem norm_fderiv_smoothTrunc_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ δ : ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hψ_cd : ContDiffOn ℝ 1 ψ Ω) (hbdry : ∀ z ∈ frontier Ω, ψ z = 0)
    (hMψ : 0 < Mψ) (hψ_bnd : ∀ z ∈ Ω, ‖fderiv ℝ ψ z‖ ≤ Mψ) (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ‖fderiv ℝ (smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ) (2 * δ) Mψ) ψ δ) x‖ ≤
      (1 + 16 * MeasureTheory.mollifierDerivConst
        (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) 1) * Mψ := by
  let η : EuclideanSpace ℝ (Fin n) → ℝ := levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ) (2 * δ) Mψ
  have ha : 0 < (3 / 2 : ℝ) * δ := by positivity
  have hab : (3 / 2 : ℝ) * δ < 2 * δ := by linarith
  have hba : 2 * δ - (3 / 2 : ℝ) * δ ≤ 2 * ((3 / 2 : ℝ) * δ) := by linarith
  have hC_nonneg : 0 ≤ MeasureTheory.mollifierDerivConst
      (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) 1 :=
    MeasureTheory.mollifierDerivConst_nonneg _ 1
  by_cases hgt : 2 * δ < ψ x
  · have hU_open : IsOpen (Ω ∩ ψ ⁻¹' Ioi (2 * δ)) :=
      hψ_cd.continuousOn.isOpen_inter_preimage hΩ_open isOpen_Ioi
    have hev : smoothTrunc η ψ δ =ᶠ[𝓝 x] fun _ ↦ δ := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds ⟨hx, hgt⟩) fun y hy ↦ ?_
      have hη1 : η y = 1 := levelSetCutoff_eq_one_of_ge hΩ_open hψ_cont hψ_cd hbdry hMψ hψ_bnd
        ha hab hy.1 (le_of_lt hy.2)
      exact smoothTrunc_eq_delta_of_one hη1
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  · push Not at hgt
    have hη_diff : DifferentiableAt ℝ η x :=
      ((contDiff_levelSetCutoff hΩ_open hψ_cd hMψ ha hab).differentiable (by simp)) x
    have hψ_diff : DifferentiableAt ℝ ψ x :=
      (hψ_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero
    have hfderiv := (hasFDerivAt_smoothTrunc (δ := δ) hη_diff hψ_diff).fderiv
    by_cases hle : ψ x ≤ (3 / 2 : ℝ) * δ
    · have hη0 : η x = 0 := levelSetCutoff_eq_zero_of_le hΩ_open hψ_cont hψ_cd hbdry hMψ hψ_bnd
        ha hab (Or.inr hle)
      rw [hfderiv, hη0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_smul,
        mul_zero, zero_mul, zero_smul, add_zero]
      exact (hψ_bnd x hx).trans (le_mul_of_one_le_left hMψ.le (by linarith))
    · push Not at hle
      have hη0 : 0 ≤ η x := levelSetCutoff_nonneg Ω ψ hMψ ha hab x
      have hη1 : η x ≤ 1 := levelSetCutoff_le_one Ω ψ hMψ ha hab x
      have h1_eta : |1 - (η x) ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by nlinarith))]
        linarith [sq_nonneg (η x)]
      have hdiff_δ : |δ - ψ x| ≤ δ := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      have hdη : ‖fderiv ℝ η x‖ ≤
          MeasureTheory.mollifierDerivConst
            (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) 1 *
            (8 * Mψ / δ) := by
        have h1 := norm_iteratedFDeriv_levelSetCutoff_le hΩ_open hψ_cd hMψ ha hab hba 1 x
        rw [norm_iteratedFDeriv_one] at h1
        simp only [Nat.cast_one] at h1
        have hpow : ((2 * δ - (3 / 2 : ℝ) * δ) / (4 * Mψ)) ^ (-(1 : ℝ)) = 8 * Mψ / δ := by
          rw [Real.rpow_neg_one]
          field_simp [hδ.ne', hMψ.ne']
          ring
        rwa [hpow] at h1
      rw [hfderiv]
      calc ‖(1 - (η x) ^ 2) • fderiv ℝ ψ x + (2 * η x * (δ - ψ x)) • fderiv ℝ η x‖
          ≤ ‖(1 - (η x) ^ 2) • fderiv ℝ ψ x‖ + ‖(2 * η x * (δ - ψ x)) • fderiv ℝ η x‖ :=
            norm_add_le _ _
        _ = |1 - (η x) ^ 2| * ‖fderiv ℝ ψ x‖ + |2 * η x * (δ - ψ x)| * ‖fderiv ℝ η x‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * Mψ + (2 * 1 * δ) *
              (MeasureTheory.mollifierDerivConst
                (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) 1 *
                (8 * Mψ / δ)) := by
            refine add_le_add
              (mul_le_mul h1_eta (hψ_bnd x hx) (norm_nonneg _) zero_le_one) ?_
            have hcoeff : |2 * η x * (δ - ψ x)| ≤ 2 * 1 * δ := by
              rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hη0]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hη1 zero_le_two) hdiff_δ
                (abs_nonneg _) (by positivity)
            exact mul_le_mul hcoeff hdη (norm_nonneg _) (by positivity)
        _ = (1 + 16 * MeasureTheory.mollifierDerivConst
              (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) 1) * Mψ := by
            field_simp [hδ.ne']
            ring

/-- Pointwise bounds on `smoothTrunc η ψ δ` when $\eta = \mathrm{levelSetCutoff}\ \Omega\ \psi\
(\frac{3}{2}\delta)\ (2\delta)\ M_\psi$: $\psi_q \ge \delta$ where $\psi \ge \delta$,
$\psi_q = \psi$ where $\psi \le \frac{3}{2}\delta$, and $\psi_q \le 2\delta$ where
$\psi \le 2\delta$. -/
theorem smoothTrunc_bounds_on_domain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ δ : ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hψ_cd : ContDiffOn ℝ 1 ψ Ω) (hbdry : ∀ z ∈ frontier Ω, ψ z = 0)
    (hMψ : 0 < Mψ) (hψ_bnd : ∀ z ∈ Ω, ‖fderiv ℝ ψ z‖ ≤ Mψ) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (δ ≤ ψ x →
      δ ≤ smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ) (2 * δ) Mψ) ψ δ x) ∧
    (ψ x ≤ (3 / 2 : ℝ) * δ →
      smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ) (2 * δ) Mψ) ψ δ x = ψ x) ∧
    (ψ x ≤ 2 * δ →
      smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ) (2 * δ) Mψ) ψ δ x ≤ 2 * δ) := by
  have ha : 0 < (3 / 2 : ℝ) * δ := by positivity
  have hab : (3 / 2 : ℝ) * δ < 2 * δ := by linarith
  have hη0 := levelSetCutoff_nonneg Ω ψ hMψ ha hab x
  have hη1 := levelSetCutoff_le_one Ω ψ hMψ ha hab x
  refine ⟨fun hge ↦ smoothTrunc_ge_of_ge hη0 hη1 hge, fun hle ↦ ?_,
    fun hle2 ↦ smoothTrunc_le_of_le hη0 hη1 hδ.le hle2⟩
  exact smoothTrunc_eq_psi_of_zero (levelSetCutoff_eq_zero_of_le hΩ_open hψ_cont hψ_cd hbdry
    hMψ hψ_bnd ha hab (Or.inr hle))

end SmoothTrunc

/-! ### Interior third-derivative bound for harmonic functions -/

section HarmonicThirdDeriv

/-- Interior third-derivative bound for harmonic functions: if $u$ is harmonic on an open set
$\Omega \subseteq \mathbb{R}^n$ with $\|D^2 u(y)\| \le M$ on $\Omega$, and
$B_{2\rho}(x) \subseteq \Omega$ ($\rho > 0$), then
$\|D^3 u(x)\| \le 2^n n M / \rho$. -/
theorem norm_iteratedFDeriv_three_le_of_harmonicOnNhd {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {M ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hu : HarmonicOnNhd u Ω) (hM : 0 ≤ M)
    (hu_bnd : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) (hρ : 0 < ρ)
    (hball : Metric.ball x (2 * ρ) ⊆ Ω) :
    ‖iteratedFDeriv ℝ 3 u x‖ ≤ 2 ^ n * (n : ℝ) * M / ρ := by
  have hx_Ω : x ∈ Ω := hball (Metric.mem_ball_self (by positivity))
  have hu_at : ContDiffAt ℝ (3 : ℕ) u x := (hu x hx_Ω).analyticAt.contDiffAt
  have hd2_at : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 u) x :=
    hu_at.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (by decide))
  have h2_cd : ContDiffOn ℝ 2 u Ω := hu.contDiffOn
  have hdf_cd : ContDiffOn ℝ 1 (fderiv ℝ u) Ω :=
    h2_cd.fderiv_of_isOpen hΩ_open (m := 1) le_rfl
  refine (iteratedFDeriv ℝ 3 u x).opNorm_le_bound (by positivity) fun m ↦ ?_
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (m 2)) y (m 1)
  have hg_harm : HarmonicOnNhd g (Metric.ball x (2 * ρ)) :=
    ((hu.fderiv_apply (m 2)).fderiv_apply (m 1)).mono hball
  have hg_eq : ∀ y ∈ Ω, g y = iteratedFDeriv ℝ 2 u y (Fin.tail m) := fun y hy ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) y :=
      (hdf_cd.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt one_ne_zero
    have hfd := fderiv_clm_apply hdiff (differentiableAt_const (m 2))
    have hfd_eval : g y = fderiv ℝ (fderiv ℝ u) y (m 1) (m 2) := by
      dsimp [g]
      rw [hfd, add_apply, fderiv_const_apply, ContinuousLinearMap.comp_zero,
        zero_apply, zero_add, ContinuousLinearMap.flip_apply]
    rw [hfd_eval, iteratedFDeriv_two_apply]
    rfl
  have hg_bnd : ∀ y ∈ Metric.ball x (2 * ρ), ‖g y‖ ≤ M * (‖m 1‖ * ‖m 2‖) := fun y hy ↦ by
    rw [hg_eq y (hball hy)]
    calc ‖iteratedFDeriv ℝ 2 u y (Fin.tail m)‖
        ≤ ‖iteratedFDeriv ℝ 2 u y‖ * ∏ i : Fin 2, ‖Fin.tail m i‖ :=
          (iteratedFDeriv ℝ 2 u y).le_opNorm (Fin.tail m)
      _ = ‖iteratedFDeriv ℝ 2 u y‖ * (‖m 1‖ * ‖m 2‖) := by
          simp [Fin.prod_univ_two, Fin.tail]
      _ ≤ M * (‖m 1‖ * ‖m 2‖) :=
          mul_le_mul_of_nonneg_right (hu_bnd y (hball hy)) (by positivity)
  have hg_grad := hg_harm.norm_fderiv_le_of_norm_le hg_bnd hρ
  rw [finrank_euclideanSpace_fin] at hg_grad
  have hev : (fun y ↦ iteratedFDeriv ℝ 2 u y (Fin.tail m)) =ᶠ[𝓝 x] g := by
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds hx_Ω) fun y hy ↦ ?_
    exact (hg_eq y hy).symm
  have h3_eq : iteratedFDeriv ℝ 3 u x m = fderiv ℝ g x (m 0) := by
    rw [hd2_at.iteratedFDeriv_succ_apply_left', hev.fderiv_eq]
  rw [h3_eq]
  calc ‖fderiv ℝ g x (m 0)‖
      ≤ ‖fderiv ℝ g x‖ * ‖m 0‖ := (fderiv ℝ g x).le_opNorm (m 0)
    _ ≤ (2 ^ n * (n : ℝ) / ρ * (M * (‖m 1‖ * ‖m 2‖))) * ‖m 0‖ :=
        mul_le_mul_of_nonneg_right hg_grad (norm_nonneg _)
    _ = (2 ^ n * (n : ℝ) * M / ρ) * ∏ k : Fin 3, ‖m k‖ := by
        simp only [Fin.prod_univ_three]
        ring

/-- Existence of a dimension-dependent constant $C \ge 1$ for the interior third-derivative
bound $\|D^3 u(x)\| \le C M / \rho$ on harmonic functions with $\|D^2 u\| \le M$ on $\Omega$ and
$B_{2\rho}(x) \subseteq \Omega$. -/
theorem exists_harm_d3_bound_const (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
      {u : EuclideanSpace ℝ (Fin n) → ℝ} {M ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)},
      IsOpen Ω → HarmonicOnNhd u Ω → 0 ≤ M →
      (∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) → 0 < ρ → Metric.ball x (2 * ρ) ⊆ Ω →
      ‖iteratedFDeriv ℝ 3 u x‖ ≤ C * M / ρ := by
  refine ⟨max 1 (2 ^ n * (n : ℝ)), le_max_left 1 _,
    fun hΩ_open hu hM hu_bnd hρ hball ↦ ?_⟩
  refine (norm_iteratedFDeriv_three_le_of_harmonicOnNhd hΩ_open hu hM hu_bnd hρ hball).trans ?_
  gcongr
  exact le_max_right 1 _

end HarmonicThirdDeriv

end Papers.arxiv_2403_09356

end
end
