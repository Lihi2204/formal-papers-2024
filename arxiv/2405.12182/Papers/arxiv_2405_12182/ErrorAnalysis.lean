module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Gattiglio, Lyudmila Grigoryeva,
   Massimiliano Tamborrino, "Nearest Neighbors GParareal: Improving Scalability of Gaussian
   Processes for Parallel-in-Time Solvers", arXiv:2405.12182, https://arxiv.org/abs/2405.12182,
   DOI: https://doi.org/10.1137/24m1663648. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12182.LocalConsistency

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Multi-Iteration Error Analysis of Nearest Neighbors GParareal

This module formalizes the autonomous flow assumptions, smooth local truncation Lipschitz bounds,
multi-iteration `nnGParareal` error recurrence, closed-form binomial error bounds (both noiseless
$\sigma_{\mathrm{reg}}^2 = 0$ — including automatic pairwise distinctness for deduplicated
Euclidean $m$-nearest-neighbor selection `dedupNngpSelector` — and Tikhonov-regularized
$\sigma_{\mathrm{reg}}^2 \ge 0$), and the joint intended-domain non-vacuity witness on
`StateSpace 2` from Section 4.6 of Gattiglio, Grigoryeva, and Tamborrino (`arXiv:2405.12182`). All
proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_12182.IsExactAutonomousPropagator`,
  `Papers.arxiv_2405_12182.autonomous_ivp_grid_eq_exactTraj`,
  `Papers.arxiv_2405_12182.exists_autonomous_ivp_solution_on_grid`,
  `Papers.arxiv_2405_12182.lipschitz_solverDiscrepancy_of_smooth_truncation`,
  `Papers.arxiv_2405_12182.exists_lipschitzOn_solverDiscrepancy_of_contDiff`,
  `Papers.arxiv_2405_12182.exists_lipschitz_solverDiscrepancy_unitHypercube_of_contDiff`,
  `Papers.arxiv_2405_12182.norm_solverDiscrepancy_le_of_smooth_truncation`: exact autonomous
  flow propagators, grid-to-ODE equivalence, global and compact-convex $\mathcal{C}^\infty$ local
  truncation Lipschitz bounds, and uniform truncation norm bounds.
* `Papers.arxiv_2405_12182.sliceError_nngpTraj_succ_le_step_decomp`,
  `Papers.arxiv_2405_12182.norm_solverDiscrepancy_sub_nngp_le_norm_iter_sub`,
  `Papers.arxiv_2405_12182.norm_solverDiscrepancy_sub_nngp_le_sliceError`,
  `Papers.arxiv_2405_12182.sliceError_nngpTraj_zero_succ_le`,
  `Papers.arxiv_2405_12182.nngParareal_error_bound_reg`,
  `Papers.arxiv_2405_12182.nngParareal_error_bound_zero_reg`,
  `Papers.arxiv_2405_12182.nngParareal_error_bound_zero_reg_dedup`: predictor-corrector stepwise
  triangle decomposition, local-density surrogate defect bounds, coarse initialization error
  recurrence, general and noiseless multi-iteration `nnGParareal` error bounds, and the
  deduplicated Euclidean $m$-nearest-neighbor specialization discharging `hinj` automatically.
* `Papers.arxiv_2405_12182.isExactAutonomousPropagator_const`,
  `Papers.arxiv_2405_12182.exists_joint_intended_domain_nngParareal_witness`: affine flow of
  constant autonomous vector fields and joint intended-domain witness on $\mathbb{R}^2$ using
  genuine deduplicated Euclidean $2$-nearest-neighbor selection `dedupNngpSelector`.

## Source correspondence

`nngpara.tex` (`arXiv:2405.12182`, Section 4.6):
* Assumption 1 (`\label{ass:1}`, `nngpara.tex:343-349`): `IsExactAutonomousPropagator`,
  `exactTraj_succ_eq_propagator`, `autonomous_ivp_grid_eq_exactTraj`,
  `exists_autonomous_ivp_solution_on_grid`.
* Assumption 2 (`\label{ass:2}`, `nngpara.tex:351-363`):
  `lipschitz_solverDiscrepancy_of_smooth_truncation`,
  `lipschitz_solverDiscrepancy_of_leading_term`,
  `exists_lipschitzOn_solverDiscrepancy_of_contDiff`,
  `exists_lipschitz_solverDiscrepancy_unitHypercube_of_contDiff`,
  `norm_solverDiscrepancy_le_of_smooth_truncation`.
* Assumption 3 (`\label{ass:3}`, `nngpara.tex:365-373`) and Theorem 4.3
  (`\label{error bound}`, `nngpara.tex:408-488`):
  `sliceError_nngpTraj_succ_le_step_decomp`,
  `norm_solverDiscrepancy_sub_nngp_le_norm_iter_sub`,
  `norm_solverDiscrepancy_sub_nngp_le_sliceError`,
  `sliceError_nngpTraj_zero_succ_le`, `nngParareal_error_bound_zero_reg`,
  `nngParareal_error_bound_zero_reg_dedup`, `nngParareal_error_bound_reg`,
  `exists_joint_intended_domain_nngParareal_witness`.

## Formalization Notes

When $\sigma_{\mathrm{reg}}^2 > 0$, the local surrogate bias
$\Lambda = \sqrt{\sigma_{\mathrm{reg}}^2} \|f\|_{H_{\mathcal{K}}(\mathcal{U})}$ enters the
predictor-corrector recurrence inhomogeneously (`nngParareal_error_bound_reg`), whereas under
exact noiseless interpolation ($\sigma_{\mathrm{reg}}^2 = 0$, `nngParareal_error_bound_zero_reg`
and `nngParareal_error_bound_zero_reg_dedup`) $\Lambda = 0$ and the homogeneous binomial sum holds
verbatim. See `README.md#formalization-notes` and `Papers.arxiv_2405_12182.Errata` for
genuine-carrier counterexamples at $\sigma_{\mathrm{reg}}^2 > 0$.
-/

public section

namespace Papers.arxiv_2405_12182

open Matrix Finset
open scoped InnerProductSpace Topology ContDiff

/-! ### 1. Exact Autonomous Propagators and Smooth Truncation Lipschitz Bounds -/

/-- Exact autonomous time-$\Delta t$ flow propagator predicate: for every initial state
$u \in \mathbb{R}^d$, the autonomous initial value problem $y'(t) = h(y(t))$ on $[0, \Delta t]$
with $y(0) = u$ admits a classical solution reaching $F(u)$ at $t = \Delta t$, and every classical
solution on $[0, \Delta t]$ starting at $u$ evaluates to $F(u)$ at $t = \Delta t$. -/
def IsExactAutonomousPropagator {d : ℕ} (h : StateSpace d → StateSpace d) (Δt : ℝ)
    (F : StateSpace d → StateSpace d) : Prop :=
  (∀ u : StateSpace d, ∃ y : ℝ → StateSpace d,
    IsIVPSolutionOn (fun x _ ↦ h x) 0 Δt u y ∧ y Δt = F u) ∧
  (∀ (u : StateSpace d) (y : ℝ → StateSpace d),
    IsIVPSolutionOn (fun x _ ↦ h x) 0 Δt u y → y Δt = F u)

theorem isExactAutonomousPropagator_def {d : ℕ} (h : StateSpace d → StateSpace d) (Δt : ℝ)
    (F : StateSpace d → StateSpace d) :
    IsExactAutonomousPropagator h Δt F =
      ((∀ u : StateSpace d, ∃ y : ℝ → StateSpace d,
        IsIVPSolutionOn (fun x _ ↦ h x) 0 Δt u y ∧ y Δt = F u) ∧
      (∀ (u : StateSpace d) (y : ℝ → StateSpace d),
        IsIVPSolutionOn (fun x _ ↦ h x) 0 Δt u y → y Δt = F u)) := by rfl

@[simp, grind =]
theorem isExactAutonomousPropagator_iff {d : ℕ} {h : StateSpace d → StateSpace d} {Δt : ℝ}
    {F : StateSpace d → StateSpace d} :
    IsExactAutonomousPropagator h Δt F ↔
      (∀ u : StateSpace d, ∃ y : ℝ → StateSpace d,
        IsIVPSolutionOn (fun x _ ↦ h x) 0 Δt u y ∧ y Δt = F u) ∧
      (∀ (u : StateSpace d) (y : ℝ → StateSpace d),
        IsIVPSolutionOn (fun x _ ↦ h x) 0 Δt u y → y Δt = F u) := by rfl

/-- One-step exact fine propagator recurrence $U_{i+1} = \mathscr{F}(U_i)$ along `exactTraj`. -/
theorem exactTraj_succ_eq_propagator {d : ℕ} (F : StateSpace d → StateSpace d)
    (u₀ : StateSpace d) (i : ℕ) :
    exactTraj F u₀ (i + 1) = F (exactTraj F u₀ i) :=
  exactTraj_succ F u₀ i

/-- Any classical solution `uSol` of the autonomous ODE $u'(t) = h(u(t))$ on
$[t_0, t_0 + N \Delta t]$ advances across each subinterval $[t_i, t_{i+1}]$ via the exact
propagator $F$. -/
theorem autonomous_ivp_succ_eq_propagator {d : ℕ} {h : StateSpace d → StateSpace d} {Δt : ℝ}
    {F : StateSpace d → StateSpace d} (hF : IsExactAutonomousPropagator h Δt F) (hΔt : 0 ≤ Δt)
    {t₀ : ℝ} {N : ℕ} {u₀ : StateSpace d} {uSol : ℝ → StateSpace d}
    (hSol : IsIVPSolutionOn (fun x _ ↦ h x) t₀ (t₀ + (N : ℝ) * Δt) u₀ uSol)
    {i : ℕ} (hi : i < N) :
    uSol (t₀ + ((i + 1 : ℕ) : ℝ) * Δt) = F (uSol (t₀ + (i : ℝ) * Δt)) := by
  rw [isIVPSolutionOn_iff] at hSol
  let y : ℝ → StateSpace d := fun s ↦ uSol (t₀ + (i : ℝ) * Δt + s)
  have hy : IsIVPSolutionOn (fun x _ ↦ h x) 0 Δt (uSol (t₀ + (i : ℝ) * Δt)) y := by
    rw [isIVPSolutionOn_iff]
    refine ⟨by simp [y], fun s hs ↦ ?_⟩
    have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have hmem : t₀ + (i : ℝ) * Δt + s ∈ Set.Icc t₀ (t₀ + (N : ℝ) * Δt) := by
      refine ⟨?_, ?_⟩
      · have : 0 ≤ (i : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg i) hΔt
        linarith [hs.1]
      · nlinarith [hs.2]
    have hderiv := hSol.2 (t₀ + (i : ℝ) * Δt + s) hmem
    have hshift : HasDerivAt (fun r : ℝ ↦ t₀ + (i : ℝ) * Δt + r) 1 s :=
      (hasDerivAt_id s).const_add (t₀ + (i : ℝ) * Δt)
    simpa only [Function.comp_def, one_smul, y] using hderiv.scomp s hshift
  have hstep := (isExactAutonomousPropagator_iff.mp hF).2 _ y hy
  simpa [y, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using hstep

/-- Every classical solution of $u'(t) = h(u(t))$ on $[t_0, t_0 + N \Delta t]$ starting at $u_0$
agrees at all grid points $t_0 + i \Delta t$ ($i \le N$) with `exactTraj F u₀ i`. -/
theorem autonomous_ivp_grid_eq_exactTraj {d : ℕ} {h : StateSpace d → StateSpace d} {Δt : ℝ}
    {F : StateSpace d → StateSpace d} (hF : IsExactAutonomousPropagator h Δt F) (hΔt : 0 ≤ Δt)
    {t₀ : ℝ} {N : ℕ} {u₀ : StateSpace d} {uSol : ℝ → StateSpace d}
    (hSol : IsIVPSolutionOn (fun x _ ↦ h x) t₀ (t₀ + (N : ℝ) * Δt) u₀ uSol) :
    ∀ i ≤ N, uSol (t₀ + (i : ℝ) * Δt) = exactTraj F u₀ i := by
  intro i hi
  induction i with
  | zero =>
    have h0 := (isIVPSolutionOn_iff.mp hSol).1
    simpa using h0
  | succ i ih =>
    rw [autonomous_ivp_succ_eq_propagator hF hΔt hSol (Nat.lt_of_succ_le hi),
      ih (Nat.le_of_succ_le hi), exactTraj_succ]

/-- Gluing existence on $[t_0, t_0 + N \Delta t]$: if `IsExactAutonomousPropagator h Δt F` holds
with $\Delta t > 0$, there exists a classical solution `uSol` of $u'(t) = h(u(t))$ on
$[t_0, t_0 + N \Delta t]$ whose grid values coincide with `exactTraj F u₀`. -/
theorem exists_autonomous_ivp_solution_on_grid {d : ℕ} {h : StateSpace d → StateSpace d}
    {Δt : ℝ} {F : StateSpace d → StateSpace d} (hF : IsExactAutonomousPropagator h Δt F)
    (hΔt : 0 < Δt) (t₀ : ℝ) (N : ℕ) (u₀ : StateSpace d) :
    ∃ uSol : ℝ → StateSpace d,
      IsIVPSolutionOn (fun x _ ↦ h x) t₀ (t₀ + (N : ℝ) * Δt) u₀ uSol ∧
        ∀ i ≤ N, uSol (t₀ + (i : ℝ) * Δt) = exactTraj F u₀ i := by
  suffices hzero : ∃ uSol : ℝ → StateSpace d,
      IsIVPSolutionOn (fun x _ ↦ h x) 0 ((N : ℝ) * Δt) u₀ uSol ∧
        ∀ i ≤ N, uSol ((i : ℝ) * Δt) = exactTraj F u₀ i by
    obtain ⟨v, hv, hgrid⟩ := hzero
    refine ⟨fun t ↦ v (t - t₀), ?_, fun i hi ↦ by simpa using hgrid i hi⟩
    rw [isIVPSolutionOn_iff] at hv ⊢
    refine ⟨by simpa using hv.1, fun t ht ↦ ?_⟩
    have hmem : t - t₀ ∈ Set.Icc 0 ((N : ℝ) * Δt) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hshift : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa only [Function.comp_def, one_smul] using (hv.2 (t - t₀) hmem).scomp t hshift
  induction N with
  | zero =>
    obtain ⟨y, hy, -⟩ := (isExactAutonomousPropagator_iff.mp hF).1 u₀
    rw [isIVPSolutionOn_iff] at hy
    refine ⟨y, ?_, ?_⟩
    · rw [isIVPSolutionOn_iff]
      refine ⟨hy.1, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0
      exact hy.2 0 ⟨le_rfl, hΔt.le⟩
    · intro i hi
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      simpa using hy.1
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨y, hy, hyF⟩ := (isExactAutonomousPropagator_iff.mp hF).1 u₀
      refine ⟨y, by simpa using hy, fun i hi ↦ ?_⟩
      interval_cases i
      · simpa using (isIVPSolutionOn_iff.mp hy).1
      · simpa using hyF
    · obtain ⟨y₁, hy₁, _⟩ := ih
      set T : ℝ := (n : ℝ) * Δt
      have hT : 0 < T := mul_pos (Nat.cast_pos.mpr hn) hΔt
      obtain ⟨y₂, hy₂, _⟩ := (isExactAutonomousPropagator_iff.mp hF).1 (y₁ T)
      rw [isIVPSolutionOn_iff] at hy₁ hy₂
      let uSol : ℝ → StateSpace d := fun t ↦ if t ≤ T then y₁ t else y₂ (t - T)
      have huT : uSol T = y₁ T := by simp [uSol]
      have hSol : IsIVPSolutionOn (fun x _ ↦ h x) 0 (((n + 1 : ℕ) : ℝ) * Δt) u₀ uSol := by
        rw [isIVPSolutionOn_iff]
        refine ⟨by simp [uSol, hT.le, hy₁.1], fun t ht ↦ ?_⟩
        have ht_end : ((n + 1 : ℕ) : ℝ) * Δt = T + Δt := by simp [T, Nat.cast_add, add_mul]
        rcases lt_trichotomy t T with hlt | rfl | hgt
        · have hev : uSol =ᶠ[𝓝 t] y₁ := by
            filter_upwards [Iio_mem_nhds hlt] with s hs
            exact ite_eq_left_iff.mpr fun hns ↦ absurd hs.le hns
          have hut : uSol t = y₁ t := ite_eq_left_iff.mpr fun hnt ↦ absurd hlt.le hnt
          rw [hut]
          exact (hy₁.2 t ⟨ht.1, hlt.le⟩).congr_of_eventuallyEq hev
        · have hleft : HasDerivWithinAt uSol (h (uSol T)) (Set.Iic T) T := by
            have hd1 := (hy₁.2 T ⟨hT.le, le_rfl⟩).hasDerivWithinAt (s := Set.Iic T)
            rw [← huT] at hd1
            exact hd1.congr (fun s hs ↦ ite_eq_left_iff.mpr fun hns ↦ absurd hs hns) huT
          have hright : HasDerivWithinAt uSol (h (uSol T)) (Set.Ici T) T := by
            have hshift : HasDerivAt (fun s : ℝ ↦ s - T) 1 T := (hasDerivAt_id T).sub_const T
            have hd0 : HasDerivAt y₂ (h (y₂ (T - T))) (T - T) := by
              simpa [sub_self] using hy₂.2 0 ⟨le_rfl, hΔt.le⟩
            have hd2 : HasDerivAt (fun s : ℝ ↦ y₂ (s - T)) (h (y₂ 0)) T := by
              simpa only [Function.comp_def, one_smul, sub_self] using
                HasDerivAt.scomp (g₁ := y₂) (h := fun s : ℝ ↦ s - T) T hd0 hshift
            have hd2w := hd2.hasDerivWithinAt (s := Set.Ici T)
            rw [hy₂.1, ← huT] at hd2w
            refine hd2w.congr (fun s hs ↦ ?_) (by simp [uSol, hy₂.1])
            rcases hs.eq_or_lt with rfl | hs_gt
            · simp [uSol, hy₂.1]
            · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs_gt)
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici] at hunion
          exact hasDerivWithinAt_univ.mp hunion
        · have hev : uSol =ᶠ[𝓝 t] fun s ↦ y₂ (s - T) := by
            filter_upwards [Ioi_mem_nhds hgt] with s hs
            exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs)
          have hmem2 : t - T ∈ Set.Icc 0 Δt := ⟨by linarith, by linarith [ht.2, ht_end]⟩
          have hshift : HasDerivAt (fun s : ℝ ↦ s - T) 1 t := (hasDerivAt_id t).sub_const T
          have hd2 : HasDerivAt (fun s : ℝ ↦ y₂ (s - T)) (h (y₂ (t - T))) t := by
            simpa only [Function.comp_def, one_smul] using (hy₂.2 (t - T) hmem2).scomp t hshift
          have hut : uSol t = y₂ (t - T) :=
            ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)
          rw [hut]
          exact hd2.congr_of_eventuallyEq hev
      refine ⟨uSol, hSol, ?_⟩
      have hgrid := autonomous_ivp_grid_eq_exactTraj hF hΔt.le (t₀ := 0) (N := n + 1)
        (by simpa only [zero_add] using hSol)
      intro i hi
      simpa only [zero_add] using hgrid i hi

/-- If the one-step solver discrepancy splits into leading and remainder terms
$\mathscr{F}(u) - \mathscr{G}(u) = \Delta t^{p+1} c_{\mathrm{lead}}(u) +
\Delta t^{p+2} c_{\mathrm{rem}}(u)$ with Lipschitz constants $L_1, L_2$ satisfying
$L_1 + \Delta t L_2 \le C_1$, then $\mathscr{F} - \mathscr{G}$ is $C_1 \Delta t^{p+1}$-Lipschitz.
-/
theorem lipschitz_solverDiscrepancy_of_smooth_truncation {d : ℕ}
    {F G cLead cRem : StateSpace d → StateSpace d} {Δt : ℝ} {p : ℕ} {L₁ L₂ C₁ : ℝ}
    (hΔt : 0 ≤ Δt)
    (hexp : ∀ u : StateSpace d,
      solverDiscrepancy F G u = Δt ^ (p + 1) • cLead u + Δt ^ (p + 2) • cRem u)
    (hL₁ : ∀ u u' : StateSpace d, ‖cLead u - cLead u'‖ ≤ L₁ * ‖u - u'‖)
    (hL₂ : ∀ u u' : StateSpace d, ‖cRem u - cRem u'‖ ≤ L₂ * ‖u - u'‖)
    (hC₁ : L₁ + Δt * L₂ ≤ C₁) (u u' : StateSpace d) :
    ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖ := by
  have hpow1 : 0 ≤ Δt ^ (p + 1) := pow_nonneg hΔt (p + 1)
  have hpow2 : 0 ≤ Δt ^ (p + 2) := pow_nonneg hΔt (p + 2)
  have hsplit : solverDiscrepancy F G u - solverDiscrepancy F G u' =
      Δt ^ (p + 1) • (cLead u - cLead u') + Δt ^ (p + 2) • (cRem u - cRem u') := by
    rw [hexp u, hexp u', smul_sub, smul_sub]
    abel
  rw [hsplit]
  calc
    ‖Δt ^ (p + 1) • (cLead u - cLead u') + Δt ^ (p + 2) • (cRem u - cRem u')‖
      ≤ ‖Δt ^ (p + 1) • (cLead u - cLead u')‖ + ‖Δt ^ (p + 2) • (cRem u - cRem u')‖ :=
        norm_add_le _ _
    _ = Δt ^ (p + 1) * ‖cLead u - cLead u'‖ + Δt ^ (p + 2) * ‖cRem u - cRem u'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpow1, Real.norm_of_nonneg hpow2]
    _ ≤ Δt ^ (p + 1) * (L₁ * ‖u - u'‖) + Δt ^ (p + 2) * (L₂ * ‖u - u'‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hL₁ u u') hpow1)
          (mul_le_mul_of_nonneg_left (hL₂ u u') hpow2)
    _ = (L₁ + Δt * L₂) * Δt ^ (p + 1) * ‖u - u'‖ := by ring
    _ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hpow1) (norm_nonneg _)

/-- Leading-term specialization: when $\mathscr{F}(u) - \mathscr{G}(u) = \Delta t^{p+1} c(u)$ with
$C_1$-Lipschitz coefficient $c$, $\mathscr{F} - \mathscr{G}$ is $C_1 \Delta t^{p+1}$-Lipschitz. -/
theorem lipschitz_solverDiscrepancy_of_leading_term {d : ℕ}
    {F G cLead : StateSpace d → StateSpace d} {Δt : ℝ} {p : ℕ} {C₁ : ℝ}
    (hΔt : 0 ≤ Δt)
    (hexp : ∀ u : StateSpace d, solverDiscrepancy F G u = Δt ^ (p + 1) • cLead u)
    (hC₁ : ∀ u u' : StateSpace d, ‖cLead u - cLead u'‖ ≤ C₁ * ‖u - u'‖)
    (u u' : StateSpace d) :
    ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖ :=
  lipschitz_solverDiscrepancy_of_smooth_truncation (cRem := 0) (L₁ := C₁) (L₂ := 0)
    hΔt (fun x ↦ by rw [hexp x]; simp) hC₁ (fun _ _ ↦ by simp) (by linarith) u u'

private theorem exists_pos_lipschitzOn_of_contDiff_convex_compact {d : ℕ}
    {c : StateSpace d → StateSpace d} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    {s : Set (StateSpace d)} (hs_conv : Convex ℝ s) (hs_cpt : IsCompact s) :
    ∃ L > 0, ∀ u ∈ s, ∀ u' ∈ s, ‖c u - c u'‖ ≤ L * ‖u - u'‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ hu ↦ False.elim hu⟩
  · have hcont : Continuous fun x : StateSpace d ↦ ‖fderiv ℝ c x‖ :=
      (hc.continuous_fderiv (by simp)).norm
    have hdiff : Differentiable ℝ c := hc.differentiable (by simp)
    obtain ⟨x₀, -, hx₀⟩ := hs_cpt.exists_isMaxOn hne hcont.continuousOn
    refine ⟨max 1 ‖fderiv ℝ c x₀‖, lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
      fun u hu u' hu' ↦ ?_⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ ↦ hdiff x)
      (fun x hx ↦ (hx₀ hx).trans (le_max_right 1 _))
      hs_conv hu' hu

/-- On any convex compact state domain $s \subseteq \mathbb{R}^d$, infinitely differentiable
($\mathcal{C}^\infty$) truncation coefficients $c_{\mathrm{lead}}, c_{\mathrm{rem}}$ automatically
yield a positive Lipschitz constant $C_1 > 0$ such that
$\|(\mathscr{F} - \mathscr{G})(u) - (\mathscr{F} - \mathscr{G})(u')\| \le C_1 \Delta t^{p+1}
\|u - u'\|$ for all $u, u' \in s$. -/
theorem exists_lipschitzOn_solverDiscrepancy_of_contDiff {d : ℕ}
    {F G cLead cRem : StateSpace d → StateSpace d} {Δt : ℝ} {p : ℕ}
    (hΔt : 0 ≤ Δt) (hcLead : ContDiff ℝ (⊤ : ℕ∞) cLead) (hcRem : ContDiff ℝ (⊤ : ℕ∞) cRem)
    {s : Set (StateSpace d)} (hs_conv : Convex ℝ s) (hs_cpt : IsCompact s)
    (hexp : ∀ u ∈ s,
      solverDiscrepancy F G u = Δt ^ (p + 1) • cLead u + Δt ^ (p + 2) • cRem u) :
    ∃ C₁ > 0, ∀ u ∈ s, ∀ u' ∈ s,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖ := by
  obtain ⟨L₁, hL₁_pos, hL₁⟩ :=
    exists_pos_lipschitzOn_of_contDiff_convex_compact hcLead hs_conv hs_cpt
  obtain ⟨L₂, hL₂_pos, hL₂⟩ :=
    exists_pos_lipschitzOn_of_contDiff_convex_compact hcRem hs_conv hs_cpt
  have hpow1 : 0 ≤ Δt ^ (p + 1) := pow_nonneg hΔt (p + 1)
  have hpow2 : 0 ≤ Δt ^ (p + 2) := pow_nonneg hΔt (p + 2)
  refine ⟨L₁ + Δt * L₂, by positivity, fun u hu u' hu' ↦ ?_⟩
  have hsplit : solverDiscrepancy F G u - solverDiscrepancy F G u' =
      Δt ^ (p + 1) • (cLead u - cLead u') + Δt ^ (p + 2) • (cRem u - cRem u') := by
    rw [hexp u hu, hexp u' hu', smul_sub, smul_sub]
    abel
  rw [hsplit]
  calc
    ‖Δt ^ (p + 1) • (cLead u - cLead u') + Δt ^ (p + 2) • (cRem u - cRem u')‖
      ≤ ‖Δt ^ (p + 1) • (cLead u - cLead u')‖ + ‖Δt ^ (p + 2) • (cRem u - cRem u')‖ :=
        norm_add_le _ _
    _ = Δt ^ (p + 1) * ‖cLead u - cLead u'‖ + Δt ^ (p + 2) * ‖cRem u - cRem u'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpow1, Real.norm_of_nonneg hpow2]
    _ ≤ Δt ^ (p + 1) * (L₁ * ‖u - u'‖) + Δt ^ (p + 2) * (L₂ * ‖u - u'‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hL₁ u hu u' hu') hpow1)
          (mul_le_mul_of_nonneg_left (hL₂ u hu u' hu') hpow2)
    _ = (L₁ + Δt * L₂) * Δt ^ (p + 1) * ‖u - u'‖ := by ring

/-- Specialization of `exists_lipschitzOn_solverDiscrepancy_of_contDiff` to the normalized state
hypercube `unitHypercube d` $= [-1, 1]^d$. -/
theorem exists_lipschitz_solverDiscrepancy_unitHypercube_of_contDiff {d : ℕ}
    {F G cLead cRem : StateSpace d → StateSpace d} {Δt : ℝ} {p : ℕ}
    (hΔt : 0 ≤ Δt) (hcLead : ContDiff ℝ (⊤ : ℕ∞) cLead) (hcRem : ContDiff ℝ (⊤ : ℕ∞) cRem)
    (hexp : ∀ u ∈ unitHypercube d,
      solverDiscrepancy F G u = Δt ^ (p + 1) • cLead u + Δt ^ (p + 2) • cRem u) :
    ∃ C₁ > 0, ∀ u ∈ unitHypercube d, ∀ u' ∈ unitHypercube d,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖ :=
  exists_lipschitzOn_solverDiscrepancy_of_contDiff hΔt hcLead hcRem
    (convex_unitHypercube d) (isCompact_unitHypercube d) hexp

/-- Uniform truncation norm bound from an order-$p$ expansion
$\mathscr{F}(u) - \mathscr{G}(u) = \Delta t^{p+1} c_{\mathrm{lead}}(u) +
\Delta t^{p+2} c_{\mathrm{rem}}(u)$. -/
theorem norm_solverDiscrepancy_le_of_smooth_truncation {d : ℕ}
    {F G cLead cRem : StateSpace d → StateSpace d} {Δt : ℝ} {p : ℕ} {M₁ M₂ C₃ : ℝ}
    (hΔt : 0 ≤ Δt)
    (hexp : ∀ u : StateSpace d,
      solverDiscrepancy F G u = Δt ^ (p + 1) • cLead u + Δt ^ (p + 2) • cRem u)
    {u : StateSpace d} (hM₁ : ‖cLead u‖ ≤ M₁) (hM₂ : ‖cRem u‖ ≤ M₂)
    (hC₃ : M₁ + Δt * M₂ ≤ C₃) :
    ‖solverDiscrepancy F G u‖ ≤ C₃ * Δt ^ (p + 1) := by
  have hpow1 : 0 ≤ Δt ^ (p + 1) := pow_nonneg hΔt (p + 1)
  have hpow2 : 0 ≤ Δt ^ (p + 2) := pow_nonneg hΔt (p + 2)
  rw [hexp u]
  calc
    ‖Δt ^ (p + 1) • cLead u + Δt ^ (p + 2) • cRem u‖
      ≤ ‖Δt ^ (p + 1) • cLead u‖ + ‖Δt ^ (p + 2) • cRem u‖ := norm_add_le _ _
    _ = Δt ^ (p + 1) * ‖cLead u‖ + Δt ^ (p + 2) * ‖cRem u‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hpow1, Real.norm_of_nonneg hpow2]
    _ ≤ Δt ^ (p + 1) * M₁ + Δt ^ (p + 2) * M₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hM₁ hpow1) (mul_le_mul_of_nonneg_left hM₂ hpow2)
    _ = (M₁ + Δt * M₂) * Δt ^ (p + 1) := by ring
    _ ≤ C₃ * Δt ^ (p + 1) := mul_le_mul_of_nonneg_right hC₃ hpow1

/-! ### 2. Multi-Iteration `nnGParareal` Error Recurrence and Closed-Form Bounds -/

/-- Single-step predictor-corrector triangle decomposition for `nngpTraj`:
$$E_{i+1}^{k+1} \le (1 + C_2 \Delta t) E_i^{k+1} + C_1 \Delta t^{p+1} E_i^{k+1} +
\|(\mathscr{F} - \mathscr{G})(U_i^{k+1}) - \widehat{f}_{\mathrm{nnGPara}}(U_i^{k+1})\|.$$ -/
theorem sliceError_nngpTraj_succ_le_step_decomp {d m N : ℕ}
    {F G : StateSpace d → StateSpace d} {Δt C₁ C₂ : ℝ} {p : ℕ}
    (hFG_lip : ∀ u u' : StateSpace d,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖)
    (hG_lip : ∀ u u' : StateSpace d, ‖G u - G u'‖ ≤ (1 + C₂ * Δt) * ‖u - u'‖)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k : ℕ) (i : Fin N) :
    let uIter := nngpTraj F G N θ sel u₀
    let x := datasetInput uIter (N := N) (k := k + 1)
    let y := datasetOutput F G uIter (N := N) (k := k + 1)
    let fHat := nngpVecPredict (θ k i) x y (sel k i x (uIter (k + 1) i.1)) (uIter (k + 1) i.1)
    sliceError (exactTraj F u₀) uIter (k + 1) (i.1 + 1) ≤
      (1 + C₂ * Δt) * sliceError (exactTraj F u₀) uIter (k + 1) i.1 +
        C₁ * Δt ^ (p + 1) * sliceError (exactTraj F u₀) uIter (k + 1) i.1 +
        ‖solverDiscrepancy F G (uIter (k + 1) i.1) - fHat‖ := by
  intro uIter x y fHat
  rw [sliceError_apply, sliceError_apply, exactTraj_succ]
  have hstep : uIter (k + 1) (i.1 + 1) = G (uIter (k + 1) i.1) + fHat :=
    nngpTraj_succ_succ F G θ sel u₀ k i.2
  rw [hstep]
  set u := exactTraj F u₀ i.1
  set v := uIter (k + 1) i.1
  have hsplit : F u - (G v + fHat) =
      (G u - G v) + (solverDiscrepancy F G u - solverDiscrepancy F G v) +
        (solverDiscrepancy F G v - fHat) := by
    rw [solverDiscrepancy_apply, solverDiscrepancy_apply]
    abel
  rw [hsplit]
  have htri1 := norm_add_le
    ((G u - G v) + (solverDiscrepancy F G u - solverDiscrepancy F G v))
    (solverDiscrepancy F G v - fHat)
  have htri2 := norm_add_le (G u - G v) (solverDiscrepancy F G u - solverDiscrepancy F G v)
  linarith [hG_lip u v, hFG_lip u v]

/-- Local-density surrogate defect bound along consecutive iterates $U_i^{k+1}$ and $U_i^k$ when
$U_i^k$ belongs to the selected $m$-neighbor input set: choosing localization radius
$\delta = \|U_i^{k+1} - U_i^k\| \ge 0$ yields $d_\delta(U_i^{k+1}) \le 2 \|U_i^{k+1} - U_i^k\|$
and hence
$$\|(\mathscr{F} - \mathscr{G})(U_i^{k+1}) - \widehat{f}_{\mathrm{nnGPara}}(U_i^{k+1})\| \le
2 \sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} \|f\|_{H_{\mathcal{K}}(\mathcal{U})}
\|U_i^{k+1} - U_i^k\| + \sqrt{\sigma_{\mathrm{reg}}^2} \|f\|_{H_{\mathcal{K}}(\mathcal{U})}.$$ -/
theorem norm_solverDiscrepancy_sub_nngp_le_norm_iter_sub {d m N : ℕ} {H : Type*}
    {𝒰 : Set (StateSpace d)} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H 𝒰 ℝ] {F G : StateSpace d → StateSpace d} {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 ≤ θ.σRegSq) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1)}
    {u₀ : StateSpace d} {k : ℕ} {i : Fin N}
    (h𝒰 : ∀ j n, n ≤ N → nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ j n ∈ 𝒰)
    (hPosDef :
      (gpRegMatrix θ
        (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
          sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
            (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1))).PosDef)
    (hAss4 :
      nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ k i.1 ∈
        Set.range
          (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
            sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
              (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1))) :
    let uIter := nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀
    let x := datasetInput uIter (N := N) (k := k + 1)
    let y := datasetOutput F G uIter (N := N) (k := k + 1)
    let fHat := nngpVecPredict (fun _ ↦ θ) x y (sel k i x (uIter (k + 1) i.1)) (uIter (k + 1) i.1)
    ‖solverDiscrepancy F G (uIter (k + 1) i.1) - fHat‖ ≤
      (2 * Real.sqrt (2 * θ.σOutSq / θ.σInSq) * vecRKHSNorm fRKHS) *
          ‖uIter (k + 1) i.1 - uIter k i.1‖ +
        Real.sqrt θ.σRegSq * vecRKHSNorm fRKHS := by
  intro uIter x y fHat
  set δ : ℝ := ‖uIter (k + 1) i.1 - uIter k i.1‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hx_mem : ∀ p : DatasetIdx N (k + 1), x p ∈ 𝒰 := fun p ↦ by
    dsimp only [x]
    rw [datasetInput_def]
    exact h𝒰 p.1.1 p.2.1 p.2.2.le
  have hy_eq : ∀ p : DatasetIdx N (k + 1), y p = solverDiscrepancy F G (x p) := fun p ↦
    datasetOutput_def F G uIter p
  let uTest : 𝒰 := ⟨uIter (k + 1) i.1, h𝒰 (k + 1) i.1 i.2.le⟩
  have hcons := nngp_consistency_reg hOut hIn hReg hm hK hx_mem hy_eq hPosDef hf hδ uTest
  have hdens :
      localObsDensity (Set.range (x ∘ sel k i x (uIter (k + 1) i.1))) 𝒰 δ (uIter (k + 1) i.1) ≤
        2 * δ := by
    have htri := localObsDensity_le_add_norm_sub 𝒰 (uIter (k + 1) i.1) hAss4 hδ
    linarith
  have hC : 0 ≤ Real.sqrt (2 * θ.σOutSq / θ.σInSq) := Real.sqrt_nonneg _
  have hN : 0 ≤ vecRKHSNorm fRKHS := vecRKHSNorm_nonneg fRKHS
  calc
    ‖solverDiscrepancy F G (uIter (k + 1) i.1) - fHat‖
      ≤ (Real.sqrt (2 * θ.σOutSq / θ.σInSq) *
          localObsDensity (Set.range (x ∘ sel k i x (uIter (k + 1) i.1))) 𝒰 δ
            (uIter (k + 1) i.1) + Real.sqrt θ.σRegSq) * vecRKHSNorm fRKHS := hcons
    _ ≤ (Real.sqrt (2 * θ.σOutSq / θ.σInSq) * (2 * δ) + Real.sqrt θ.σRegSq) *
          vecRKHSNorm fRKHS :=
        mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hdens hC) _) hN
    _ = (2 * Real.sqrt (2 * θ.σOutSq / θ.σInSq) * vecRKHSNorm fRKHS) * δ +
          Real.sqrt θ.σRegSq * vecRKHSNorm fRKHS := by ring

/-- Surrogate defect bound in terms of slice errors $E_i^k + E_i^{k+1}$:
$$\|(\mathscr{F} - \mathscr{G})(U_i^{k+1}) - \widehat{f}_{\mathrm{nnGPara}}(U_i^{k+1})\| \le
\eta (E_i^k + E_i^{k+1}) + \sqrt{\sigma_{\mathrm{reg}}^2} \|f\|_{H_{\mathcal{K}}(\mathcal{U})}.$$
-/
theorem norm_solverDiscrepancy_sub_nngp_le_sliceError {d m N : ℕ} {H : Type*}
    {𝒰 : Set (StateSpace d)} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H 𝒰 ℝ] {F G : StateSpace d → StateSpace d} {θ : GPHyperparams}
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 ≤ θ.σRegSq) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1)}
    {u₀ : StateSpace d} {k : ℕ} {i : Fin N}
    (h𝒰 : ∀ j n, n ≤ N → nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ j n ∈ 𝒰)
    (hPosDef :
      (gpRegMatrix θ
        (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
          sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
            (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1))).PosDef)
    (hAss4 :
      nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ k i.1 ∈
        Set.range
          (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
            sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
              (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1))) :
    let uIter := nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀
    let x := datasetInput uIter (N := N) (k := k + 1)
    let y := datasetOutput F G uIter (N := N) (k := k + 1)
    let fHat := nngpVecPredict (fun _ ↦ θ) x y (sel k i x (uIter (k + 1) i.1)) (uIter (k + 1) i.1)
    let η := 2 * Real.sqrt (2 * θ.σOutSq / θ.σInSq) * vecRKHSNorm fRKHS
    ‖solverDiscrepancy F G (uIter (k + 1) i.1) - fHat‖ ≤
      η * (sliceError (exactTraj F u₀) uIter k i.1 +
        sliceError (exactTraj F u₀) uIter (k + 1) i.1) +
        Real.sqrt θ.σRegSq * vecRKHSNorm fRKHS := by
  intro uIter x y fHat η
  have h1 := norm_solverDiscrepancy_sub_nngp_le_norm_iter_sub hOut hIn hReg hm hK hf h𝒰 hPosDef
    hAss4
  have hη : 0 ≤ η := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (vecRKHSNorm_nonneg fRKHS)
  have hdiff : uIter (k + 1) i.1 - uIter k i.1 =
      (exactTraj F u₀ i.1 - uIter k i.1) - (exactTraj F u₀ i.1 - uIter (k + 1) i.1) := by abel
  have htri : ‖uIter (k + 1) i.1 - uIter k i.1‖ ≤
      sliceError (exactTraj F u₀) uIter k i.1 +
        sliceError (exactTraj F u₀) uIter (k + 1) i.1 := by
    rw [sliceError_apply, sliceError_apply, hdiff]
    exact norm_sub_le _ _
  linarith [mul_le_mul_of_nonneg_left htri hη]

/-- Coarse initialization error recurrence $E_{i+1}^0 \le (1 + C_2 \Delta t) E_i^0 +
C_3 \Delta t^{p+1}$ at iteration $k = 0$. -/
theorem sliceError_nngpTraj_zero_succ_le {d m N : ℕ} {F G : StateSpace d → StateSpace d}
    {Δt C₂ C₃ : ℝ} {p : ℕ} {u₀ : StateSpace d}
    (hFG_trunc : ∀ i < N, ‖solverDiscrepancy F G (exactTraj F u₀ i)‖ ≤ C₃ * Δt ^ (p + 1))
    (hG_lip : ∀ u u' : StateSpace d, ‖G u - G u'‖ ≤ (1 + C₂ * Δt) * ‖u - u'‖)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    {i : ℕ} (hi : i < N) :
    let uIter := nngpTraj F G N θ sel u₀
    sliceError (exactTraj F u₀) uIter 0 (i + 1) ≤
      (1 + C₂ * Δt) * sliceError (exactTraj F u₀) uIter 0 i + C₃ * Δt ^ (p + 1) := by
  intro uIter
  rw [sliceError_apply, sliceError_apply, exactTraj_succ]
  have h0_succ : uIter 0 (i + 1) = G (uIter 0 i) := by
    dsimp [uIter]
    rw [nngpTraj_zero_iter, nngpTraj_zero_iter, coarseInitTraj_succ]
  rw [h0_succ]
  set u := exactTraj F u₀ i
  have hsplit : F u - G (uIter 0 i) = (G u - G (uIter 0 i)) + solverDiscrepancy F G u := by
    rw [solverDiscrepancy_apply]
    abel
  rw [hsplit]
  linarith [norm_add_le (G u - G (uIter 0 i)) (solverDiscrepancy F G u),
    hG_lip u (uIter 0 i), hFG_trunc i hi]

/-- Repaired regularized ($\sigma_{\mathrm{reg}}^2 \ge 0$) `nnGParareal` error bound across all
iterations $k \in \mathbb{N}$ and intervals $i \le N$: whenever the $m \times m$ regularized
covariance matrices are positive definite (which holds unconditionally whenever
$\sigma_{\mathrm{reg}}^2 > 0$, or when $\sigma_{\mathrm{reg}}^2 = 0$ and the $m$ selected neighbor
inputs are pairwise distinct), the trajectory error against both `exactTraj F u₀` and any
classical autonomous IVP solution satisfies
$$E_i^k \le \mathcal{B}_{\eta, \alpha + \beta + \eta, \gamma,
\sqrt{\sigma_{\mathrm{reg}}^2} \|f\|_{H_{\mathcal{K}}(\mathcal{U})}}(k, i).$$ -/
theorem nngParareal_error_bound_reg {d m N : ℕ} {H : Type*} {𝒰 : Set (StateSpace d)}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {h F G : StateSpace d → StateSpace d} {Δt C₁ C₂ C₃ : ℝ} {p : ℕ} {θ : GPHyperparams}
    (hF : IsExactAutonomousPropagator h Δt F)
    (hΔt : 0 < Δt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hFG_lip : ∀ u u' : StateSpace d,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖)
    {u₀ : StateSpace d}
    (hFG_trunc : ∀ i < N, ‖solverDiscrepancy F G (exactTraj F u₀ i)‖ ≤ C₃ * Δt ^ (p + 1))
    (hG_lip : ∀ u u' : StateSpace d, ‖G u - G u'‖ ≤ (1 + C₂ * Δt) * ‖u - u'‖)
    (hOut : 0 ≤ θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : 0 ≤ θ.σRegSq) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1)}
    (h𝒰 : ∀ k i, i ≤ N → nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ k i ∈ 𝒰)
    (hPosDef : ∀ (k : ℕ) (i : Fin N),
      (gpRegMatrix θ
        (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
          sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
            (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1))).PosDef)
    (hAss4 : ∀ (k : ℕ) (i : Fin N),
      nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ k i.1 ∈
        Set.range
          (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
            sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
              (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1))) :
    let uIter := nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀
    let C := Real.sqrt (2 * θ.σOutSq / θ.σInSq)
    let α := C₁ * Δt ^ (p + 1)
    let β := 1 + C₂ * Δt
    let γ := C₃ * Δt ^ (p + 1)
    let η := 2 * C * vecRKHSNorm fRKHS
    let Λ := Real.sqrt θ.σRegSq * vecRKHSNorm fRKHS
    (∃ uSol : ℝ → StateSpace d,
      IsIVPSolutionOn (fun x _ ↦ h x) 0 ((N : ℝ) * Δt) u₀ uSol ∧
        ∀ i ≤ N, uSol ((i : ℝ) * Δt) = exactTraj F u₀ i) ∧
    (∀ k : ℕ, sliceError (exactTraj F u₀) uIter k 0 = 0) ∧
    (∀ (k i : ℕ), i ≤ N →
      sliceError (exactTraj F u₀) uIter k i ≤
        NumericalAnalysis.pararealRecurrenceBound η (α + β + η) γ Λ k i) := by
  intro uIter C α β γ η Λ
  refine ⟨by simpa only [zero_add] using exists_autonomous_ivp_solution_on_grid hF hΔt 0 N u₀,
    ?_, ?_⟩
  · intro k
    dsimp only [uIter]
    rw [sliceError_apply, exactTraj_zero, nngpTraj_zero_slice, sub_self, norm_zero]
  · intro k i hi
    let fHatMap : ℕ → ℕ → StateSpace d → StateSpace d := fun m n u' ↦
      if hn : n < N then
        nngpVecPredict (fun _ ↦ θ)
          (datasetInput uIter (N := N) (k := m + 1))
          (datasetOutput F G uIter (N := N) (k := m + 1))
          (sel m ⟨n, hn⟩ (datasetInput uIter (N := N) (k := m + 1)) u') u'
      else 0
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by positivity
    have hη : 0 ≤ η := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (vecRKHSNorm_nonneg fRKHS)
    have hFG' : ∀ u v : StateSpace d, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖ := fun u v ↦ by
      simpa only [solverDiscrepancy_apply] using hFG_lip u v
    have hcons : ∀ n < N,
        ‖F (seqTraj (fun _ ↦ F) u₀ n) - G (seqTraj (fun _ ↦ F) u₀ n)‖ ≤ γ := fun n hn ↦ by
      simpa only [exactTraj_def, solverDiscrepancy_apply] using hFG_trunc n hn
    have hfHat : ∀ m n, n < N →
        ‖(F (uIter (m + 1) n) - G (uIter (m + 1) n)) - fHatMap m n (uIter (m + 1) n)‖ ≤
          η * ‖uIter (m + 1) n - uIter m n‖ + Λ := by
      intro m n hn
      have hd := norm_solverDiscrepancy_sub_nngp_le_norm_iter_sub hOut hIn hReg hm hK hf h𝒰
        (hPosDef m ⟨n, hn⟩) (hAss4 m ⟨n, hn⟩)
      simpa only [fHatMap, hn, ↓reduceDIte, solverDiscrepancy_apply] using hd
    have hU0 : ∀ m, uIter m 0 = u₀ := nngpTraj_zero_slice F G N (fun _ _ _ ↦ θ) sel u₀
    have hUinit : ∀ n < N, uIter 0 (n + 1) = G (uIter 0 n) := fun n _ ↦ by
      dsimp [uIter]
      rw [nngpTraj_zero_iter, nngpTraj_zero_iter, coarseInitTraj_succ]
    have hUstep : ∀ m n, n < N →
        uIter (m + 1) (n + 1) = G (uIter (m + 1) n) + fHatMap m n (uIter (m + 1) n) := by
      intro m n hn
      simpa only [fHatMap, hn, ↓reduceDIte] using
        nngpTraj_succ_succ F G (fun _ _ _ ↦ θ) sel u₀ m hn
    rw [sliceError_apply, exactTraj_def]
    exact NumericalAnalysis.norm_sub_seqTraj_pararealPredictor_le (fHat := fHatMap)
      hα hβ hη hG_lip hFG' hcons hfHat hU0 hUinit hUstep k hi

/-- Noiseless ($\sigma_{\mathrm{reg}}^2 = 0$) `nnGParareal` error bound: under exact Gaussian RBF
interpolation on distinct $m$-neighbor inputs, `nnGParareal` achieves exact finite-step
convergence $E_i^k = 0$ for $i \le k \le N$ and satisfies the homogeneous binomial bound
$$E_i^k \le \gamma \eta^k \sum_{l=0}^{i - k - 1} \binom{l + k}{l} (\alpha + \beta + \eta)^l$$
for all $k + 1 \le i \le N$, with explicit Gaussian RKHS constant
$C = \sqrt{2 \sigma_{\mathrm{o}}^2 / \sigma_{\mathrm{i}}^2} > 0$. -/
theorem nngParareal_error_bound_zero_reg {d m N : ℕ} {H : Type*} {𝒰 : Set (StateSpace d)}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {h F G : StateSpace d → StateSpace d} {Δt C₁ C₂ C₃ : ℝ} {p : ℕ} {θ : GPHyperparams}
    (hF : IsExactAutonomousPropagator h Δt F)
    (hΔt : 0 < Δt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hFG_lip : ∀ u u' : StateSpace d,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖)
    {u₀ : StateSpace d}
    (hFG_trunc : ∀ i < N, ‖solverDiscrepancy F G (exactTraj F u₀ i)‖ ≤ C₃ * Δt ^ (p + 1))
    (hG_lip : ∀ u u' : StateSpace d, ‖G u - G u'‖ ≤ (1 + C₂ * Δt) * ‖u - u'‖)
    (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : θ.σRegSq = 0) (hm : 0 < m)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    {sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1)}
    (h𝒰 : ∀ k i, i ≤ N → nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ k i ∈ 𝒰)
    (hinj : ∀ (k : ℕ) (i : Fin N),
      Function.Injective
        (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
          sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
            (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1)))
    (hAss4 : ∀ (k : ℕ) (i : Fin N),
      nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ k i.1 ∈
        Set.range
          (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1) ∘
            sel k i (datasetInput (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀) (N := N) (k := k + 1))
              (nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀ (k + 1) i.1))) :
    let uIter := nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀
    let C := Real.sqrt (2 * θ.σOutSq / θ.σInSq)
    let α := C₁ * Δt ^ (p + 1)
    let β := 1 + C₂ * Δt
    let γ := C₃ * Δt ^ (p + 1)
    let η := 2 * C * vecRKHSNorm fRKHS
    (∃ uSol : ℝ → StateSpace d,
      IsIVPSolutionOn (fun x _ ↦ h x) 0 ((N : ℝ) * Δt) u₀ uSol ∧
        ∀ i ≤ N, uSol ((i : ℝ) * Δt) = exactTraj F u₀ i) ∧
    (∀ k : ℕ, sliceError (exactTraj F u₀) uIter k 0 = 0) ∧
    (∀ (k i : ℕ), i ≤ k → i ≤ N → sliceError (exactTraj F u₀) uIter k i = 0) ∧
    (∀ (k i : ℕ), k + 1 ≤ i → i ≤ N →
      sliceError (exactTraj F u₀) uIter k i ≤
        γ * η ^ k *
          ∑ l ∈ Finset.Icc 0 (i - k - 1), ((l + k).choose l : ℝ) * (α + β + η) ^ l) := by
  intro uIter C α β γ η
  have hPosDef : ∀ (k : ℕ) (i : Fin N),
      (gpRegMatrix θ
        (datasetInput uIter (N := N) (k := k + 1) ∘
          sel k i (datasetInput uIter (N := N) (k := k + 1)) (uIter (k + 1) i.1))).PosDef :=
    fun k i ↦ posDef_gpRegMatrix_of_injective hOut hIn (le_of_eq hReg.symm) (hinj k i)
  obtain ⟨hSol, h0, hrec⟩ := nngParareal_error_bound_reg hF hΔt hC₁ hC₂ hFG_lip hFG_trunc
    hG_lip hOut.le hIn (le_of_eq hReg.symm) hm hK hf h𝒰 hPosDef hAss4
  have hΛ0 : Real.sqrt θ.σRegSq * vecRKHSNorm fRKHS = 0 := by simp [hReg]
  refine ⟨hSol, h0, ?_, ?_⟩
  · intro k i hik hiN
    have hle := hrec k i hiN
    rw [hΛ0, NumericalAnalysis.pararealRecurrenceBound_zero_inhomog,
      NumericalAnalysis.pararealHomogBound_of_le _ _ _ hik] at hle
    exact le_antisymm hle (sliceError_nonneg _ _ _ _)
  · intro k i hki hiN
    have hle := hrec k i hiN
    rw [hΛ0, NumericalAnalysis.pararealRecurrenceBound_zero_inhomog,
      NumericalAnalysis.pararealHomogBound_eq_Icc _ _ _ hki] at hle
    exact hle

/-- Specialization of `nngParareal_error_bound_zero_reg` to canonical deduplicated Euclidean
$m$-nearest-neighbor selection `dedupNngpSelector`: whenever the initial coarse trajectory visits
at least $m$ distinct states on $\{0, \dots, N - 1\}$, pairwise distinctness of selected neighbor
states and `IsDistinctNearestNeighborEmbedding` hold automatically at every iteration $k$ and
interval $i$ without assuming `hinj`. -/
theorem nngParareal_error_bound_zero_reg_dedup {d m N : ℕ} {H : Type*} {𝒰 : Set (StateSpace d)}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒰 ℝ]
    {h F G : StateSpace d → StateSpace d} {Δt C₁ C₂ C₃ : ℝ} {p : ℕ} {θ : GPHyperparams}
    (hF : IsExactAutonomousPropagator h Δt F)
    (hΔt : 0 < Δt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hFG_lip : ∀ u u' : StateSpace d,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤ C₁ * Δt ^ (p + 1) * ‖u - u'‖)
    {u₀ : StateSpace d}
    (hFG_trunc : ∀ i < N, ‖solverDiscrepancy F G (exactTraj F u₀ i)‖ ≤ C₃ * Δt ^ (p + 1))
    (hG_lip : ∀ u u' : StateSpace d, ‖G u - G u'‖ ≤ (1 + C₂ * Δt) * ‖u - u'‖)
    (hOut : 0 < θ.σOutSq) (hIn : 0 < θ.σInSq) (hReg : θ.σRegSq = 0)
    (hm : 0 < m) (hmN : m ≤ N)
    (hK : ∀ a b : 𝒰, RKHS.kernel H a b 1 = gpKernel θ a.1 b.1)
    {fRKHS : Fin d → H} (hf : ∀ (u : 𝒰) (s : Fin d), solverDiscrepancy F G u.1 s = fRKHS s u)
    (hm_coarse : m ≤ (Set.range fun r : Fin N ↦ coarseInitTraj G u₀ r.1).ncard)
    (h𝒰 : ∀ k i, i ≤ N →
      nngpTraj F G N (fun _ _ _ ↦ θ) (fun _ _ x u' ↦ dedupNngpSelector hmN x u') u₀ k i ∈ 𝒰)
    (hAss4 : ∀ (k : ℕ) (i : Fin N),
      let uIter := nngpTraj F G N (fun _ _ _ ↦ θ) (fun _ _ x u' ↦ dedupNngpSelector hmN x u') u₀
      let x := datasetInput uIter (N := N) (k := k + 1)
      uIter k i.1 ∈ Set.range (x ∘ dedupNngpSelector hmN x (uIter (k + 1) i.1))) :
    let sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
        StateSpace d → Fin m ↪ DatasetIdx N (k + 1) :=
      fun _ _ x u' ↦ dedupNngpSelector hmN x u'
    let uIter := nngpTraj F G N (fun _ _ _ ↦ θ) sel u₀
    let η := 2 * Real.sqrt (2 * θ.σOutSq / θ.σInSq) * vecRKHSNorm fRKHS
    (∀ (k : ℕ) (i : Fin N),
      IsDistinctNearestNeighborEmbedding
        (datasetInput uIter (N := N) (k := k + 1)) (uIter (k + 1) i.1)
        (sel k i (datasetInput uIter (N := N) (k := k + 1)) (uIter (k + 1) i.1))) ∧
    (∃ uSol : ℝ → StateSpace d,
      IsIVPSolutionOn (fun x _ ↦ h x) 0 ((N : ℝ) * Δt) u₀ uSol ∧
        ∀ i ≤ N, uSol ((i : ℝ) * Δt) = exactTraj F u₀ i) ∧
    (∀ k : ℕ, sliceError (exactTraj F u₀) uIter k 0 = 0) ∧
    (∀ (k i : ℕ), i ≤ k → i ≤ N → sliceError (exactTraj F u₀) uIter k i = 0) ∧
    (∀ (k i : ℕ), k + 1 ≤ i → i ≤ N →
      sliceError (exactTraj F u₀) uIter k i ≤
        (C₃ * Δt ^ (p + 1)) * η ^ k *
          ∑ l ∈ Finset.Icc 0 (i - k - 1),
            ((l + k).choose l : ℝ) * (C₁ * Δt ^ (p + 1) + (1 + C₂ * Δt) + η) ^ l) := by
  intro sel uIter η
  have hnn : ∀ (k : ℕ) (i : Fin N),
      IsDistinctNearestNeighborEmbedding
        (datasetInput uIter (N := N) (k := k + 1)) (uIter (k + 1) i.1)
        (sel k i (datasetInput uIter (N := N) (k := k + 1)) (uIter (k + 1) i.1)) := by
    intro k i
    have h0_eq : (fun r : Fin N ↦ uIter 0 r.1) = fun r : Fin N ↦ coarseInitTraj G u₀ r.1 := by
      funext r
      exact nngpTraj_zero_iter F G N (fun _ _ _ ↦ θ) sel u₀ r.1
    have hdist : m ≤ (Set.range (datasetInput uIter (N := N) (k := k + 1))).ncard :=
      hm_coarse.trans (h0_eq ▸ ncard_range_zero_le_datasetInput uIter)
    exact isDistinctNearestNeighborEmbedding_dedupNngpSelector hmN hdist (uIter (k + 1) i.1)
  exact ⟨hnn, nngParareal_error_bound_zero_reg hF hΔt hC₁ hC₂ hFG_lip hFG_trunc hG_lip hOut hIn
    hReg hm hK hf h𝒰 (fun k i ↦ (hnn k i).injective) hAss4⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness on `StateSpace 2` -/

private theorem eq_of_hasDerivAt_const_on_Icc {d : ℕ} {c : StateSpace d} {Δt : ℝ} (hΔt : 0 < Δt)
    {u : StateSpace d} {y : ℝ → StateSpace d}
    (hy : IsIVPSolutionOn (fun _ _ ↦ c) 0 Δt u y) :
    y Δt = u + Δt • c := by
  rw [isIVPSolutionOn_iff] at hy
  let z : ℝ → StateSpace d := y - fun t ↦ id t • c
  have hz := fun t (ht : t ∈ Set.Icc 0 Δt) ↦ (hy.2 t ht).sub ((hasDerivAt_id t).smul_const c)
  have hzeq : z Δt = z 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (s := Set.Icc 0 Δt)
      (convex_Icc 0 Δt)
      (fun t ht ↦ (hz t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have hfd := (hz t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 Δt)
        rw [hfd.fderivWithin (uniqueDiffOn_Icc hΔt t ht)]
        ext
        simp)
      ⟨hΔt.le, le_rfl⟩ ⟨le_rfl, hΔt.le⟩
  have hz0 : z 0 = u := by simp [z, hy.1]
  have hzΔt : z Δt = y Δt - Δt • c := rfl
  rw [hz0, hzΔt] at hzeq
  exact sub_eq_iff_eq_add.mp hzeq

/-- Constant autonomous vector fields $h(u) = c$ admit the exact affine flow propagator
$\mathscr{F}(u) = u + \Delta t \cdot c$ for every $\Delta t > 0$. -/
theorem isExactAutonomousPropagator_const {d : ℕ} (c : StateSpace d) {Δt : ℝ}
    (hΔt : 0 < Δt) :
    IsExactAutonomousPropagator (fun _ ↦ c) Δt (fun u ↦ u + Δt • c) := by
  rw [isExactAutonomousPropagator_iff]
  refine ⟨fun u ↦ ⟨fun t ↦ u + t • c, ?_, rfl⟩, fun u y hy ↦
    eq_of_hasDerivAt_const_on_Icc hΔt hy⟩
  rw [isIVPSolutionOn_iff]
  refine ⟨by simp, fun t _ ↦ ?_⟩
  simpa using ((hasDerivAt_id t).smul_const c).const_add u

private theorem ncard_le_two_of_subset_pair {α : Type*} {S : Set α} (a b : α)
    (hsub : S ⊆ ({a, b} : Set α)) : S.ncard ≤ 2 := by
  have hfin : ({a, b} : Set α).Finite := (Set.finite_singleton b).insert a
  have h1 : S.ncard ≤ ({a, b} : Set α).ncard := Set.ncard_le_ncard hsub hfin
  have h2 : ({a, b} : Set α).ncard ≤ ({b} : Set α).ncard + 1 := Set.ncard_insert_le a {b}
  rw [Set.ncard_singleton] at h2
  omega

/-- **Joint intended-domain non-vacuity witness on `StateSpace 2`**: there exist a smooth
non-stationary autonomous ODE vector field $h : \mathbb{R}^2 \to \mathbb{R}^2$, an exact flow
propagator $\mathscr{F}$, a distinct order-$1$ coarse propagator $\mathscr{G} \ne \mathscr{F}$
with smooth discrepancy $\mathscr{F} - \mathscr{G} = \Delta t^2 c_{\mathrm{lead}} \ne 0$ belonging
to the canonical Kolmogorov Gaussian RKHS on $\mathcal{U} = \mathbb{R}^2$
(`vecRKHSNorm fRKHS > 0`), parameters $\Delta t = 1/4$, $p = 1$, $N = 3$, $m = 2$,
$C_1 = C_2 = C_3 = 1$, and hyperparameters $\boldsymbol{\theta} = (2, 1, 0)$ such that canonical
deduplicated Euclidean $2$-nearest-neighbor selection `dedupNngpSelector` satisfies
`IsDistinctNearestNeighborEmbedding` (hence `Function.Injective`) and previous-iterate inclusion
simultaneously across every iteration $k \in \mathbb{N}$ and interval $i \in \mathrm{Fin}\,3$. -/
theorem exists_joint_intended_domain_nngParareal_witness :
    let θ : GPHyperparams := ⟨2, 1, 0⟩
    let hk := posSemidef_gpKernelOn (d := 2) (θ := θ) zero_le_one (by norm_num) Set.univ
    let _ : RKHS ℝ hk.KolmogorovSpace (Set.univ : Set (StateSpace 2)) ℝ := hk.rkhs
    let sel : ∀ k : ℕ, Fin 3 → (DatasetIdx 3 (k + 1) → StateSpace 2) →
        StateSpace 2 → Fin 2 ↪ DatasetIdx 3 (k + 1) :=
      fun _ _ x u' ↦ dedupNngpSelector (by decide : 2 ≤ 3) x u'
    ∃ (h F G cLead : StateSpace 2 → StateSpace 2)
      (fRKHS : Fin 2 → hk.KolmogorovSpace),
      let uIter := nngpTraj F G 3 (fun _ _ _ ↦ θ) sel 0
      F ≠ G ∧
      solverDiscrepancy F G 0 ≠ 0 ∧
      0 < vecRKHSNorm fRKHS ∧
      2 ≤ (Set.range fun r : Fin 3 ↦ coarseInitTraj G 0 r.1).ncard ∧
      IsExactAutonomousPropagator h (1 / 4 : ℝ) F ∧
      ContDiff ℝ (⊤ : ℕ∞) cLead ∧
      (∀ u : StateSpace 2, solverDiscrepancy F G u = (1 / 4 : ℝ) ^ (1 + 1) • cLead u) ∧
      (∀ u u' : StateSpace 2,
        ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤
          1 * (1 / 4 : ℝ) ^ (1 + 1) * ‖u - u'‖) ∧
      (∀ i < 3, ‖solverDiscrepancy F G (exactTraj F 0 i)‖ ≤ 1 * (1 / 4 : ℝ) ^ (1 + 1)) ∧
      (∀ u u' : StateSpace 2, ‖G u - G u'‖ ≤ (1 + 1 * (1 / 4 : ℝ)) * ‖u - u'‖) ∧
      (∀ (u : (Set.univ : Set (StateSpace 2))) (s : Fin 2),
        solverDiscrepancy F G u.1 s = fRKHS s u) ∧
      (∀ (k : ℕ) (i : Fin 3),
        IsDistinctNearestNeighborEmbedding
          (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1)
          (sel k i (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1))) ∧
      (∀ (k : ℕ) (i : Fin 3),
        Function.Injective
          (datasetInput uIter (N := 3) (k := k + 1) ∘
            sel k i (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1))) ∧
      (∀ (k : ℕ) (i : Fin 3),
        uIter k i.1 ∈
          Set.range
            (datasetInput uIter (N := 3) (k := k + 1) ∘
              sel k i (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1))) := by
  intro θ hk _ sel
  let H := hk.KolmogorovSpace
  have hK : ∀ a b : (Set.univ : Set (StateSpace 2)),
      RKHS.kernel H a b 1 = gpKernel θ a.1 b.1 :=
    fun a b ↦ (hk.rkhs_kernel_one a b).trans (gpKernelOn_apply θ Set.univ a b)
  have hK_rbf : ∀ a b : (Set.univ : Set (StateSpace 2)),
      RKHS.kernel H a b 1 = RadialBasis.sqExpKernel 1 2 a.1 b.1 := fun a b ↦ by
    rw [hK a b, gpKernel_def]
  let e₀ : StateSpace 2 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).1 0
  have hdist_smul : ∀ a b : ℝ, dist (a • e₀) (b • e₀) = |a - b| := fun a b ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
  let h : StateSpace 2 → StateSpace 2 := fun _ ↦ e₀
  let F : StateSpace 2 → StateSpace 2 := fun u ↦ u + (1 / 4 : ℝ) • e₀
  let cLead : StateSpace 2 → StateSpace 2 := fun u ↦ gpKernel θ u 0 • e₀
  let G : StateSpace 2 → StateSpace 2 := fun u ↦ F u - (1 / 4 : ℝ) ^ (1 + 1) • cLead u
  let z₀ : (Set.univ : Set (StateSpace 2)) := ⟨0, Set.mem_univ 0⟩
  let fRKHS : Fin 2 → H := ![((1 / 4 : ℝ) ^ 2) • RKHS.kerFun H z₀ 1, 0]
  have hdisc : ∀ u : StateSpace 2, solverDiscrepancy F G u = (1 / 4 : ℝ) ^ (1 + 1) • cLead u :=
    fun u ↦ by simp [solverDiscrepancy_apply, G]
  have hker0_norm : ‖RKHS.kerFun H z₀ 1‖ = 1 := by
    have hsq : ‖RKHS.kerFun H z₀ 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← RKHS.kernel_one_eq_inner, hK z₀ z₀, gpKernel_self]
    nlinarith [norm_nonneg (RKHS.kerFun H z₀ 1)]
  have hker_lip : ∀ u u' : StateSpace 2, |gpKernel θ u 0 - gpKernel θ u' 0| ≤ ‖u - u'‖ := by
    intro u u'
    let zu : (Set.univ : Set (StateSpace 2)) := ⟨u, Set.mem_univ u⟩
    let zu' : (Set.univ : Set (StateSpace 2)) := ⟨u', Set.mem_univ u'⟩
    have hinner : gpKernel θ u 0 - gpKernel θ u' 0 =
        ⟪RKHS.kerFun H z₀ 1, RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1⟫_ℝ := by
      rw [inner_sub_right, ← RKHS.kernel_one_eq_inner, ← RKHS.kernel_one_eq_inner,
        hK z₀ zu, hK z₀ zu', gpKernel_symm θ 0 u, gpKernel_symm θ 0 u']
    rw [hinner]
    calc
      |⟪RKHS.kerFun H z₀ 1, RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1⟫_ℝ|
        ≤ ‖RKHS.kerFun H z₀ 1‖ * ‖RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖RKHS.kerFun H zu 1 - RKHS.kerFun H zu' 1‖ := by rw [hker0_norm, one_mul]
      _ ≤ Real.sqrt (2 * (1 : ℝ) / 2) * ‖u - u'‖ :=
          RKHS.norm_kerFun_sub_le_of_sqExpKernel (ι := Subtype.val) zero_le_one (by norm_num)
            hK_rbf zu zu'
      _ = ‖u - u'‖ := by norm_num
  have hcLead_lip : ∀ u u' : StateSpace 2, ‖cLead u - cLead u'‖ ≤ 1 * ‖u - u'‖ := by
    intro u u'
    dsimp [cLead]
    rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, one_mul]
    exact hker_lip u u'
  have hcLead_smooth : ContDiff ℝ (⊤ : ℕ∞) cLead := by
    let π0 : StateSpace 2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0
    let π1 : StateSpace 2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1
    have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun u : StateSpace 2 ↦ u 0) := π0.contDiff
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : StateSpace 2 ↦ u 1) := π1.contDiff
    have hscalar : ContDiff ℝ (⊤ : ℕ∞) (fun u : StateSpace 2 ↦ gpKernel θ u 0) := by
      have heq : (fun u : StateSpace 2 ↦ gpKernel θ u 0) =
          fun u : StateSpace 2 ↦ Real.exp (-((u 0 ^ 2 + u 1 ^ 2) / 2)) := by
        funext u
        rw [gpKernel_def, RadialBasis.sqExpKernel_def, sub_zero, PiLp.norm_sq_eq_of_L2,
          Fin.sum_univ_two]
        simp [θ, Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact (((hp0.pow 2).add (hp1.pow 2)).div_const 2).neg.exp
    exact hscalar.smul_const e₀
  have hFG_lip : ∀ u u' : StateSpace 2,
      ‖solverDiscrepancy F G u - solverDiscrepancy F G u'‖ ≤
        1 * (1 / 4 : ℝ) ^ (1 + 1) * ‖u - u'‖ :=
    lipschitz_solverDiscrepancy_of_leading_term (by norm_num) hdisc hcLead_lip
  have hFG_trunc : ∀ i < 3,
      ‖solverDiscrepancy F G (exactTraj F 0 i)‖ ≤ 1 * (1 / 4 : ℝ) ^ (1 + 1) := by
    intro i _
    rw [hdisc, norm_smul, Real.norm_of_nonneg (by positivity)]
    dsimp [cLead]
    rw [norm_smul, he₀_norm, mul_one, gpKernel_def,
      Real.norm_of_nonneg (RadialBasis.sqExpKernel_nonneg zero_le_one 2 _ _)]
    have hle : RadialBasis.sqExpKernel 1 2 (exactTraj F 0 i) 0 ≤ 1 :=
      RadialBasis.sqExpKernel_le_self zero_le_one (by norm_num) _ _
    change (1 / 4 : ℝ) ^ (1 + 1) * RadialBasis.sqExpKernel 1 2 (exactTraj F 0 i) 0 ≤ _
    nlinarith
  have hG_lip : ∀ u u' : StateSpace 2, ‖G u - G u'‖ ≤ (1 + 1 * (1 / 4 : ℝ)) * ‖u - u'‖ := by
    intro u u'
    have hsplit : G u - G u' =
        (u - u') - (solverDiscrepancy F G u - solverDiscrepancy F G u') := by
      dsimp [G, F]
      rw [solverDiscrepancy_apply, solverDiscrepancy_apply]
      abel
    rw [hsplit]
    have htri := norm_sub_le (u - u') (solverDiscrepancy F G u - solverDiscrepancy F G u')
    have hd := hFG_lip u u'
    have h16 : 1 * (1 / 4 : ℝ) ^ (1 + 1) = 1 / 16 := by norm_num
    have h54 : 1 + 1 * (1 / 4 : ℝ) = 5 / 4 := by norm_num
    rw [h16] at hd
    rw [h54]
    linarith [norm_nonneg (u - u')]
  have hf_eval : ∀ (u : (Set.univ : Set (StateSpace 2))) (s : Fin 2),
      solverDiscrepancy F G u.1 s = fRKHS s u := by
    intro u s
    rw [hdisc]
    fin_cases s <;> dsimp
    · have hk_eval : (((1 / 4 : ℝ) ^ 2) • RKHS.kerFun H z₀ 1) u =
          (1 / 4 : ℝ) ^ 2 * gpKernel θ u.1 0 := by
        have hmap := ContinuousLinearMap.map_smul (RKHS.eval H u) ((1 / 4 : ℝ) ^ 2)
          (RKHS.kerFun H z₀ 1)
        simp only [RKHS.eval_apply, smul_eq_mul, RKHS.kerFun_apply, hK u z₀] at hmap
        exact hmap
      rw [show fRKHS 0 u = (((1 / 4 : ℝ) ^ 2) • RKHS.kerFun H z₀ 1) u from rfl, hk_eval]
      simp [cLead, e₀, EuclideanSpace.single]
    · simp [cLead, fRKHS, e₀, EuclideanSpace.single]
  have hf_norm_eq : vecRKHSNorm fRKHS = 1 / 16 := by
    rw [vecRKHSNorm_def, Fin.sum_univ_two]
    dsimp [fRKHS]
    rw [norm_smul, hker0_norm, mul_one, norm_zero]
    norm_num
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hf_norm_pos : 0 < vecRKHSNorm fRKHS := by rw [hf_norm_eq]; norm_num
  have hdisc0_ne : solverDiscrepancy F G 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : StateSpace 2 ↦ v 0) h0
    rw [hdisc 0] at h00
    simp [cLead, θ, e₀, EuclideanSpace.single] at h00
  have hFG_ne : F ≠ G := fun hFG ↦ hdisc0_ne (by simp [solverDiscrepancy_apply, hFG])
  have hG0_eq : G 0 = (3 / 16 : ℝ) • e₀ := by
    ext s
    fin_cases s <;> simp [G, F, cLead, θ, e₀, EuclideanSpace.single]; norm_num
  have hneG0 : (0 : StateSpace 2) ≠ G 0 := by
    intro hc
    have hc0 := congrArg (fun v : StateSpace 2 ↦ v 0) hc
    rw [hG0_eq] at hc0
    simp [e₀, EuclideanSpace.single] at hc0
    norm_num at hc0
  have hcoarse_ncard : 2 ≤ (Set.range fun r : Fin 3 ↦ coarseInitTraj G 0 r.1).ncard := by
    have hsub : ({0, G 0} : Set (StateSpace 2)) ⊆
        Set.range fun r : Fin 3 ↦ coarseInitTraj G 0 r.1 := by
      rintro z (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, coarseInitTraj_zero G 0⟩
      · refine ⟨⟨1, by decide⟩, ?_⟩
        simp [coarseInitTraj_succ, coarseInitTraj_zero]
    have hle := Set.ncard_le_ncard hsub (Set.finite_range _)
    rwa [Set.ncard_pair hneG0] at hle
  let uIter := nngpTraj F G 3 (fun _ _ _ ↦ θ) sel 0
  have hu0_eq : (fun r : Fin 3 ↦ uIter 0 r.1) = fun r : Fin 3 ↦ coarseInitTraj G 0 r.1 := by
    funext r
    exact nngpTraj_zero_iter F G 3 (fun _ _ _ ↦ θ) sel 0 r.1
  have hdist_all : ∀ k : ℕ, 2 ≤ (Set.range (datasetInput uIter (N := 3) (k := k + 1))).ncard :=
    fun k ↦ hcoarse_ncard.trans (hu0_eq ▸ ncard_range_zero_le_datasetInput uIter)
  have hnn : ∀ (k : ℕ) (i : Fin 3),
      IsDistinctNearestNeighborEmbedding
        (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1)
        (sel k i (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1)) :=
    fun k i ↦ isDistinctNearestNeighborEmbedding_dedupNngpSelector (by decide) (hdist_all k) _
  have hstep_exact : ∀ (k : ℕ) (i : Fin 3),
      uIter (k + 1) i.1 ∈ Set.range (datasetInput uIter (N := 3) (k := k + 1)) →
      uIter (k + 1) i.1 ∈
          Set.range
            (datasetInput uIter (N := 3) (k := k + 1) ∘
              sel k i (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1)) ∧
        uIter (k + 1) (i.1 + 1) = F (uIter (k + 1) i.1) := by
    intro k i hmem_range
    have hmem_sel :
        uIter (k + 1) i.1 ∈
          Set.range
            (datasetInput uIter (N := 3) (k := k + 1) ∘
              sel k i (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1)) :=
      mem_range_comp_self_of_isDistinctNearestNeighborEmbedding (hnn k i) (by decide) hmem_range
    refine ⟨hmem_sel, ?_⟩
    have hstep : uIter (k + 1) (i.1 + 1) = G (uIter (k + 1) i.1) +
        nngpVecPredict (fun _ ↦ θ) (datasetInput uIter (N := 3) (k := k + 1))
          (datasetOutput F G uIter (N := 3) (k := k + 1))
          (sel k i (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) i.1))
          (uIter (k + 1) i.1) :=
      nngpTraj_succ_succ F G (fun _ _ _ ↦ θ) sel 0 k i.2
    have hpred := nngpVecPredict_eq_solverDiscrepancy_of_mem_range (𝒰 := Set.univ)
      (θ := θ) (F := F) (G := G) (by dsimp [θ]; norm_num) (by dsimp [θ]; norm_num) rfl (by decide)
      hK (fun _ ↦ Set.mem_univ _) (fun p ↦ datasetOutput_def F G uIter p) (hnn k i).injective
      hf_eval (u' := ⟨uIter (k + 1) i.1, Set.mem_univ _⟩) hmem_sel
    dsimp only at hpred
    rw [hstep, hpred, solverDiscrepancy_apply, add_sub_cancel]
  have hu_slice0 : ∀ k : ℕ, uIter k 0 = 0 := nngpTraj_zero_slice F G 3 (fun _ _ _ ↦ θ) sel 0
  have hAss4_i0 : ∀ k : ℕ,
      uIter k 0 ∈
        Set.range
          (datasetInput uIter (N := 3) (k := k + 1) ∘
            sel k ⟨0, by decide⟩ (datasetInput uIter (N := 3) (k := k + 1)) (uIter (k + 1) 0)) ∧
        uIter (k + 1) 1 = (1 / 4 : ℝ) • e₀ := by
    intro k
    have hmem0 : uIter (k + 1) 0 ∈ Set.range (datasetInput uIter (N := 3) (k := k + 1)) := by
      refine ⟨(0, ⟨0, by decide⟩), ?_⟩
      simp [datasetInput_mk, hu_slice0]
    obtain ⟨hsel0, hnext⟩ := hstep_exact k ⟨0, by decide⟩ hmem0
    rw [hu_slice0 (k + 1)] at hnext
    exact ⟨Set.mem_of_eq_of_mem (by rw [hu_slice0, hu_slice0]) hsel0, by simpa [F] using hnext⟩
  have hu_slice1 : ∀ k : ℕ, uIter (k + 1) 1 = (1 / 4 : ℝ) • e₀ := fun k ↦ (hAss4_i0 k).2
  have hAss4_i1_succ : ∀ m : ℕ,
      uIter (m + 1) 1 ∈
        Set.range
          (datasetInput uIter (N := 3) (k := m + 2) ∘
            sel (m + 1) ⟨1, by decide⟩ (datasetInput uIter (N := 3) (k := m + 2))
              (uIter (m + 2) 1)) ∧
        uIter (m + 2) 2 = (1 / 2 : ℝ) • e₀ := by
    intro m
    have hmem1 : uIter (m + 2) 1 ∈ Set.range (datasetInput uIter (N := 3) (k := m + 2)) := by
      refine ⟨(Fin.last (m + 1), ⟨1, by decide⟩), ?_⟩
      simp [datasetInput_mk, hu_slice1]
    obtain ⟨hsel1, hnext⟩ := hstep_exact (m + 1) ⟨1, by decide⟩ hmem1
    rw [hu_slice1 (m + 1)] at hnext
    refine ⟨Set.mem_of_eq_of_mem (by rw [hu_slice1, hu_slice1]) hsel1, ?_⟩
    rw [hnext]
    dsimp [F]
    rw [← add_smul]
    norm_num
  have hAss4_i2_succ2 : ∀ m : ℕ,
      uIter (m + 2) 2 ∈
        Set.range
          (datasetInput uIter (N := 3) (k := m + 3) ∘
            sel (m + 2) ⟨2, by decide⟩ (datasetInput uIter (N := 3) (k := m + 3))
              (uIter (m + 3) 2)) := by
    intro m
    have hmem2 : uIter (m + 3) 2 ∈ Set.range (datasetInput uIter (N := 3) (k := m + 3)) := by
      refine ⟨(Fin.last (m + 2), ⟨2, by decide⟩), ?_⟩
      simp [datasetInput_mk, (hAss4_i1_succ (m + 1)).2, (hAss4_i1_succ m).2]
    obtain ⟨hsel2, -⟩ := hstep_exact (m + 2) ⟨2, by decide⟩ hmem2
    exact Set.mem_of_eq_of_mem (by rw [(hAss4_i1_succ m).2, (hAss4_i1_succ (m + 1)).2]) hsel2
  have hu01 : uIter 0 1 = (3 / 16 : ℝ) • e₀ := by
    have h01 : uIter 0 1 = G 0 := by
      dsimp [uIter]
      rw [nngpTraj_zero_iter, coarseInitTraj_succ, coarseInitTraj_zero]
    rw [h01, hG0_eq]
  set c₂ : ℝ := 7 / 16 - (1 / 16 : ℝ) * gpKernel θ ((3 / 16 : ℝ) • e₀) 0
  have hc₂_bounds : 3 / 8 ≤ c₂ ∧ c₂ ≤ 7 / 16 := by
    have hk_nn : 0 ≤ gpKernel θ ((3 / 16 : ℝ) • e₀) 0 := by
      rw [gpKernel_def]
      exact RadialBasis.sqExpKernel_nonneg zero_le_one 2 _ _
    have hk_le : gpKernel θ ((3 / 16 : ℝ) • e₀) 0 ≤ 1 := by
      rw [gpKernel_def]
      exact RadialBasis.sqExpKernel_le_self zero_le_one (by norm_num) _ _
    dsimp [c₂]
    exact ⟨by linarith, by linarith⟩
  have hu02 : uIter 0 2 = c₂ • e₀ := by
    have h02 : uIter 0 2 = G (uIter 0 1) := by
      dsimp [uIter]
      rw [nngpTraj_zero_iter, coarseInitTraj_succ, ← nngpTraj_zero_iter]
    rw [h02, hu01]
    ext s
    fin_cases s <;> simp [G, F, cLead, c₂, e₀, EuclideanSpace.single]; ring
  have hAss4_0_1 :
      uIter 0 1 ∈
        Set.range
          (datasetInput uIter (N := 3) (k := 1) ∘
            sel 0 ⟨1, by decide⟩ (datasetInput uIter (N := 3) (k := 1)) (uIter 1 1)) := by
    refine prevIter_mem_range_dedupNngpSelector (by decide) uIter ⟨1, by decide⟩ (uIter 1 1)
      (hdist_all 0) (ncard_le_two_of_subset_pair (uIter 0 1) (uIter 0 2) ?_)
    rintro z ⟨⟨⟨j, r⟩, rfl⟩, hz⟩
    fin_cases j
    fin_cases r
    · exfalso
      rw [datasetInput_mk, hu_slice0 0, hu01, hu_slice1 0,
        show (0 : StateSpace 2) = (0 : ℝ) • e₀ by simp, hdist_smul, hdist_smul] at hz
      norm_num at hz
    · simp [datasetInput_mk]
    · simp [datasetInput_mk]
  have hu12_dist : dist (uIter 1 2) ((1 / 2 : ℝ) • e₀) ≤ 1 / 128 := by
    have hstep : uIter 1 2 = G (uIter 1 1) +
        nngpVecPredict (fun _ ↦ θ) (datasetInput uIter (N := 3) (k := 1))
          (datasetOutput F G uIter (N := 3) (k := 1))
          (sel 0 ⟨1, by decide⟩ (datasetInput uIter (N := 3) (k := 1)) (uIter 1 1))
          (uIter 1 1) :=
      nngpTraj_succ_succ F G (fun _ _ _ ↦ θ) sel 0 0 (i := 1) (by decide)
    have hPosDef01 :
        (gpRegMatrix θ
          (datasetInput uIter (N := 3) (k := 1) ∘
            sel 0 ⟨1, by decide⟩ (datasetInput uIter (N := 3) (k := 1)) (uIter 1 1))).PosDef :=
      posDef_gpRegMatrix_of_injective (by dsimp [θ]; norm_num) (by dsimp [θ]; norm_num) le_rfl
        (hnn 0 ⟨1, by decide⟩).injective
    have hd := norm_solverDiscrepancy_sub_nngp_le_norm_iter_sub (m := 2) (N := 3) (𝒰 := Set.univ)
      (θ := θ) (sel := sel) (u₀ := 0) (k := 0) (i := ⟨1, by decide⟩)
      (by dsimp [θ]; norm_num) (by dsimp [θ]; norm_num) (by dsimp [θ]; exact le_rfl)
      (by decide) hK hf_eval (fun _ _ _ ↦ Set.mem_univ _) hPosDef01 hAss4_0_1
    have hF11 : F (uIter 1 1) = (1 / 2 : ℝ) • e₀ := by
      rw [hu_slice1 0]
      dsimp [F]
      rw [← add_smul]
      norm_num
    have hdiff_eq : (1 / 2 : ℝ) • e₀ - uIter 1 2 =
        solverDiscrepancy F G (uIter 1 1) -
          nngpVecPredict (fun _ ↦ θ) (datasetInput uIter (N := 3) (k := 1))
            (datasetOutput F G uIter (N := 3) (k := 1))
            (sel 0 ⟨1, by decide⟩ (datasetInput uIter (N := 3) (k := 1)) (uIter 1 1))
            (uIter 1 1) := by
      rw [← hF11, hstep, solverDiscrepancy_apply]
      abel
    rw [dist_comm, dist_eq_norm, hdiff_eq]
    have hnorm_diff : ‖uIter 1 1 - uIter 0 1‖ = 1 / 16 := by
      rw [← dist_eq_norm, hu_slice1 0, hu01, hdist_smul]
      norm_num
    have hC_eq : Real.sqrt (2 * θ.σOutSq / θ.σInSq) = 1 := by dsimp [θ]; norm_num
    have hReg_eq : Real.sqrt θ.σRegSq = 0 := by dsimp [θ]; simp
    dsimp only at hd
    rw [hC_eq, hf_norm_eq, hnorm_diff, hReg_eq] at hd
    linarith
  have hAss4_0_2 :
      uIter 0 2 ∈
        Set.range
          (datasetInput uIter (N := 3) (k := 1) ∘
            sel 0 ⟨2, by decide⟩ (datasetInput uIter (N := 3) (k := 1)) (uIter 1 2)) := by
    refine prevIter_mem_range_dedupNngpSelector (by decide) uIter ⟨2, by decide⟩ (uIter 1 2)
      (hdist_all 0) (ncard_le_two_of_subset_pair (uIter 0 1) (uIter 0 2) ?_)
    rintro z ⟨⟨⟨j, r⟩, rfl⟩, hz⟩
    fin_cases j
    fin_cases r
    · exfalso
      rw [datasetInput_mk, hu_slice0 0] at hz
      have hd_upper : dist (uIter 0 2) (uIter 1 2) ≤ 17 / 128 := by
        calc
          dist (uIter 0 2) (uIter 1 2)
            ≤ dist (uIter 0 2) ((1 / 2 : ℝ) • e₀) + dist ((1 / 2 : ℝ) • e₀) (uIter 1 2) :=
              dist_triangle _ _ _
          _ ≤ 1 / 8 + 1 / 128 := by
              rw [hu02, hdist_smul, dist_comm ((1 / 2 : ℝ) • e₀)]
              have habs : |c₂ - 1 / 2| ≤ 1 / 8 :=
                abs_le.mpr ⟨by linarith [hc₂_bounds.1], by linarith [hc₂_bounds.2]⟩
              linarith
          _ = 17 / 128 := by norm_num
      have hd_lower : 63 / 128 ≤ dist (0 : StateSpace 2) (uIter 1 2) := by
        have htri := dist_triangle (0 : StateSpace 2) (uIter 1 2) ((1 / 2 : ℝ) • e₀)
        have h0_half : dist (0 : StateSpace 2) ((1 / 2 : ℝ) • e₀) = 1 / 2 := by
          rw [show (0 : StateSpace 2) = (0 : ℝ) • e₀ by simp, hdist_smul]
          norm_num
        linarith
      linarith
    · simp [datasetInput_mk]
    · simp [datasetInput_mk]
  have hAss4_1_2 :
      uIter 1 2 ∈
        Set.range
          (datasetInput uIter (N := 3) (k := 2) ∘
            sel 1 ⟨2, by decide⟩ (datasetInput uIter (N := 3) (k := 2)) (uIter 2 2)) := by
    refine prevIter_mem_range_dedupNngpSelector (by decide) uIter ⟨2, by decide⟩ (uIter 2 2)
      (hdist_all 1) (ncard_le_two_of_subset_pair (uIter 1 2) (uIter 1 2) ?_)
    have hu22 : uIter 2 2 = (1 / 2 : ℝ) • e₀ := (hAss4_i1_succ 0).2
    rintro z ⟨⟨⟨j, r⟩, rfl⟩, hz⟩
    rw [hu22] at hz
    have hd12 : dist (uIter 1 2) ((1 / 2 : ℝ) • e₀) ≤ 1 / 128 := hu12_dist
    fin_cases j <;> fin_cases r
    · exfalso
      rw [datasetInput_mk, hu_slice0 0, show (0 : StateSpace 2) = (0 : ℝ) • e₀ by simp,
        hdist_smul] at hz
      norm_num at hz
      linarith
    · exfalso
      rw [datasetInput_mk, hu01, hdist_smul] at hz
      norm_num at hz
      linarith
    · exfalso
      rw [datasetInput_mk, hu02, hdist_smul] at hz
      have habs : 1 / 16 ≤ |c₂ - 1 / 2| := by
        have hneg : c₂ - 1 / 2 ≤ -1 / 16 := by linarith [hc₂_bounds.2]
        exact (by linarith : 1 / 16 ≤ -(c₂ - 1 / 2)).trans (neg_le_abs _)
      linarith
    · exfalso
      rw [datasetInput_mk, hu_slice0 1, show (0 : StateSpace 2) = (0 : ℝ) • e₀ by simp,
        hdist_smul] at hz
      norm_num at hz
      linarith
    · exfalso
      rw [datasetInput_mk, hu_slice1 0, hdist_smul] at hz
      norm_num at hz
      linarith
    · simp [datasetInput_mk]
  refine ⟨h, F, G, cLead, fRKHS, hFG_ne, hdisc0_ne, hf_norm_pos, hcoarse_ncard,
    isExactAutonomousPropagator_const e₀ (by norm_num), hcLead_smooth, hdisc, hFG_lip, hFG_trunc,
    hG_lip, hf_eval, hnn, fun k i ↦ (hnn k i).injective, fun k i ↦ ?_⟩
  fin_cases i
  · exact (hAss4_i0 k).1
  · rcases k with _ | m
    · exact hAss4_0_1
    · exact (hAss4_i1_succ m).1
  · rcases k with _ | (_ | m)
    · exact hAss4_0_2
    · exact hAss4_1_2
    · exact hAss4_i2_succ2 m

end Papers.arxiv_2405_12182
