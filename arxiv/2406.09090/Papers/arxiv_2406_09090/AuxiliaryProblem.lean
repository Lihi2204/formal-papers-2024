module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09090.AuxiliarySolvers
public import PaperLib.Optimization.MonotoneOperator.CoerciveSurjectivity

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Auxiliary Solution Operators, Endpoint Continuity, and Maximal Monotonicity of $\theta$

Chosen solution operators $\overline{u}_{x, y}$ and $u_{x, y}$, integral endpoint
representations, continuity of the Neumann endpoint trace (Proposition 2.5), maximal monotonicity
and set-coercivity of the Dirichlet-to-Neumann operator $\theta$ (Proposition 2.6, Remark 2.7),
and existence and uniqueness for $[\mathcal{P}_\gamma(h)]$ (Theorem 2.8, Remark 2.9) from
Section 2 of Petru Jebelean, *Potential systems with singular $\phi$-Laplacian*,
`arXiv:2406.09090v2` (`main.tex`, lines 246–479). All declarations
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Chosen solution operators & endpoint continuity (Proposition 2.5)**: `neumannAuxSol`,
  `neumannAuxSol_def`, `neumannAuxSol_spec`, `eq_neumannAuxSol_of_isNeumannAuxSolution`,
  `dirichletAuxSol`, `dirichletAuxSol_def`, `dirichletAuxSol_spec`,
  `eq_dirichletAuxSol_of_isDirichletAuxSolution`, `integral_neumannAuxSol`,
  `neumannAuxSol_zero_eq`, `neumannAuxSol_T_eq`, `prop_2_5_continuous_neumannEndpointTrace`.
- **Dirichlet-to-Neumann operator $\theta$, $W^{1,\infty}$ estimate, and Theorem 2.8
  (Proposition 2.6, Remark 2.7, Theorem 2.8, Remark 2.9)**: `thetaOp`, `thetaOp_def`,
  `mem_thetaOp_iff`, `effectiveDomain_thetaOp`, `remark_2_7_w1infty_bound`,
  `prop_2_6_thetaOp_isMaximalMonotone`, `prop_2_6_thetaOp_isSetCoercive`,
  `thm_2_8_existsUnique_auxSolution`, `existsUnique_auxSolution_of_monotone_homeomorph`,
  `remark_2_9_scalar_existsUnique_auxSolution`.

## Source correspondence

- Proposition 2.5 `\label{contubar}`, `\label{soneu}`, `\label{medneu}`, `\label{ubar0}`,
  `\label{ubarT}`, `\label{primconv}` (`main.tex` lines 246–302): `neumannAuxSol`,
  `dirichletAuxSol`, `integral_neumannAuxSol`, `neumannAuxSol_zero_eq`, `neumannAuxSol_T_eq`,
  `prop_2_5_continuous_neumannEndpointTrace`.
- Proposition 2.6 `\label{maxmonteta}` & Remark 2.7 `\label{remark22}`, `\label{ineqw1}`
  (`main.tex` lines 307–429): `thetaOp`, `prop_2_6_thetaOp_isMaximalMonotone`,
  `remark_2_7_w1infty_bound`, `prop_2_6_thetaOp_isSetCoercive`.
- Theorem 2.8 `\label{rpmax}` & Remark 2.9 `\label{remark3}` (`main.tex` lines 435–478):
  `thm_2_8_existsUnique_auxSolution`, `existsUnique_auxSolution_of_monotone_homeomorph`,
  `remark_2_9_scalar_existsUnique_auxSolution`.
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 3. Chosen Solution Operators and Endpoint Continuity (Proposition 2.5) -/

/-- The unique solution $\overline{u}_{x, y} \in C^1([0, T]; \mathbb{R}^N)$ of the auxiliary
Neumann problem $(\mathcal{N}_{x, y})$ (`\label{teu}`). -/
@[expose] noncomputable def neumannAuxSol {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    (x y : VecN N) : PathSpace T N := (prop_2_3_neumann_existsUnique hΦ hT h x y).choose

theorem neumannAuxSol_def {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    neumannAuxSol hΦ hT h x y = (prop_2_3_neumann_existsUnique hΦ hT h x y).choose := rfl

theorem neumannAuxSol_spec {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    IsNeumannAuxSolution T a ϕ h x y (neumannAuxSol hΦ hT h x y) :=
  (prop_2_3_neumann_existsUnique hΦ hT h x y).choose_spec.1

theorem eq_neumannAuxSol_of_isNeumannAuxSolution {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {x y : VecN N} {u : PathSpace T N} (hu : IsNeumannAuxSolution T a ϕ h x y u) :
    u = neumannAuxSol hΦ hT h x y :=
  (prop_2_3_neumann_existsUnique hΦ hT h x y).choose_spec.2 u hu

/-- The unique solution $u_{x, y} \in C^1([0, T]; \mathbb{R}^N)$ of the auxiliary Dirichlet
problem $(\mathcal{D}_{x, y})$ when $\|y - x\| < T a$ (`\label{teu}`). -/
@[expose] noncomputable def dirichletAuxSol {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {x y : VecN N} (hyx : ‖y - x‖ < T * a) : PathSpace T N :=
  ((prop_2_3_dirichlet_iff hΦ hT h x y).mpr hyx).choose

theorem dirichletAuxSol_def {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {x y : VecN N} (hyx : ‖y - x‖ < T * a) :
    dirichletAuxSol hΦ hT h hyx = ((prop_2_3_dirichlet_iff hΦ hT h x y).mpr hyx).choose := rfl

theorem dirichletAuxSol_spec {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {x y : VecN N} (hyx : ‖y - x‖ < T * a) :
    IsDirichletAuxSolution T a ϕ h x y (dirichletAuxSol hΦ hT h hyx) :=
  ((prop_2_3_dirichlet_iff hΦ hT h x y).mpr hyx).choose_spec

theorem eq_dirichletAuxSol_of_isDirichletAuxSolution {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {x y : VecN N} (hyx : ‖y - x‖ < T * a) {u : PathSpace T N}
    (hu : IsDirichletAuxSolution T a ϕ h x y u) : u = dirichletAuxSol hΦ hT h hyx :=
  prop_2_3_dirichlet_unique (monotoneOn_ball_phi hΦ) hu (dirichletAuxSol_spec hΦ hT h hyx)

private lemma norm_integral_extIcc_le_l1 {N : ℕ} {T : ℝ} (hT : 0 < T) (w : PathSpace T N)
    {a₀ s : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ‖∫ τ in a₀..s, extIcc T w τ‖ ≤ ∫ τ in (0 : ℝ)..T, ‖extIcc T w τ‖ := by
  have hint := (continuous_extIcc hT.le w).norm.intervalIntegrable (μ := volume) 0 T
  rcases le_total a₀ s with hle | hle
  · refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hT.le]
    exact MeasureTheory.setIntegral_mono_set hint.1
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioc ha₀.1 hs.2 hx)
  · rw [intervalIntegral.integral_symm s a₀, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hT.le]
    exact MeasureTheory.setIntegral_mono_set hint.1
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioc hs.1 ha₀.2 hx)

private lemma norm_double_integral_phiInv_le {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T)
    {a₀ : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) T) (g : ℝ → VecN N) :
    ‖∫ t in (0 : ℝ)..T, ∫ s in a₀..t, phiInv hΦ (g s)‖ ≤ T * (a * T) :=
  norm_double_integral_le hΦ.1.le hT ha₀ (g := fun s ↦ phiInv hΦ (g s))
    fun _ ↦ (norm_phiInv_lt hΦ _).le

private lemma integral_double_phiInv_t_T {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (g : ℝ → VecN N) :
    (∫ t in (0 : ℝ)..T, ∫ s in t..T, phiInv hΦ (g s)) =
      -(∫ t in (0 : ℝ)..T, ∫ s in T..t, phiInv hΦ (g s)) := by
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_symm T t

private lemma neumannAuxSol_sub_left_eq_integral {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    (x y : VecN N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ϕ (pathDeriv T (neumannAuxSol hΦ hT h x y) s) - x =
      ∫ τ in (0 : ℝ)..s, (extIcc T (neumannAuxSol hΦ hT h x y) τ - extIcc T h τ) := by
  let u := neumannAuxSol hΦ hT h x y
  have hspec := neumannAuxSol_spec hΦ hT h x y; rw [isNeumannAuxSolution_def] at hspec
  obtain ⟨_, _, _, hd, hcd, heq, hx0, _⟩ := hspec
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hd.mono (Set.Icc_subset_Icc_right hs.2)).continuousOn
    (fun τ hτ ↦ (hd τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 hs.2)))
    ((hcd.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
  have hcongr : (∫ τ in (0 : ℝ)..s, derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) τ) =
      ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ; have e := heq τ ⟨hτ.1, hτ.2.trans hs.2⟩; rw [← e]; abel
  simp only [Function.comp_apply, hx0] at hftc; rw [hcongr] at hftc; exact hftc.symm

/-- Mean integral identity `\label{medneu}`:
$\int_0^T \overline{u}_{x, y}(t)\,dt = y - x + \int_0^T h(t)\,dt$. -/
theorem integral_neumannAuxSol {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    (∫ t in (0 : ℝ)..T, extIcc T (neumannAuxSol hΦ hT h x y) t) =
      y - x + ∫ t in (0 : ℝ)..T, extIcc T h t := by
  have hsub := neumannAuxSol_sub_left_eq_integral hΦ hT h x y (Set.right_mem_Icc.mpr hT.le)
  have hspec := neumannAuxSol_spec hΦ hT h x y; rw [isNeumannAuxSolution_def] at hspec
  rw [hspec.2.2.2.2.2.2.2, integral_extIcc_sub_eq hT _ h 0 T] at hsub
  exact eq_add_of_sub_eq hsub.symm

private lemma neumannAuxSol_phi_pathDeriv_eq {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    (x y : VecN N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ϕ (pathDeriv T (neumannAuxSol hΦ hT h x y) s) =
      x + ∫ τ in (0 : ℝ)..s, (extIcc T (neumannAuxSol hΦ hT h x y) τ - extIcc T h τ) :=
  (eq_add_of_sub_eq (neumannAuxSol_sub_left_eq_integral hΦ hT h x y hs)).trans (add_comm _ _)

/-- Left-endpoint representation `\label{ubar0}` for $\overline{u}_{x, y}(0)$. -/
theorem neumannAuxSol_zero_eq {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    endLeft hT.le (neumannAuxSol hΦ hT h x y) =
      T⁻¹ • (y - x + (∫ t in (0 : ℝ)..T, extIcc T h t) - ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          phiInv hΦ (x + ∫ τ in (0 : ℝ)..s,
            (extIcc T (neumannAuxSol hΦ hT h x y) τ - extIcc T h τ))) := by
  let u := neumannAuxSol hΦ hT h x y
  have hspec := neumannAuxSol_spec hΦ hT h x y; rw [isNeumannAuxSolution_def] at hspec
  obtain ⟨_, hc1, hbd, _, _, _, _, _⟩ := hspec
  have hu_t : ∀ t ∈ Set.Icc (0 : ℝ) T, extIcc T u t = endLeft hT.le u + ∫ s in (0 : ℝ)..t,
        phiInv hΦ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ)) := fun t ht ↦ by
    have hftc := isC1Path_integral_pathDeriv_eq hT hc1 (Set.left_mem_Icc.mpr hT.le) ht ht.1
    rw [extIcc_of_mem hT.le u (Set.left_mem_Icc.mpr hT.le), ← endLeft_def hT.le u] at hftc
    have hcongr : (∫ s in (0 : ℝ)..t, pathDeriv T u s) = ∫ s in (0 : ℝ)..t,
        phiInv hΦ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs; have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [← neumannAuxSol_phi_pathDeriv_eq hΦ hT h x y hs',
          phiInv_apply hΦ (by simpa using hbd s hs')]
    rw [hcongr] at hftc; rw [← hftc]; abel
  have hint_tot : (∫ t in (0 : ℝ)..T, extIcc T u t) =
      ∫ t in (0 : ℝ)..T, (endLeft hT.le u + ∫ s in (0 : ℝ)..t,
        phiInv hΦ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ))) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht; exact hu_t t ht
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_integral_phiInv_add_sub hΦ hT u h x 0).intervalIntegrable 0 T)] at hint_tot
  simp only [intervalIntegral.integral_const, sub_zero] at hint_tot
  rw [show u = neumannAuxSol hΦ hT h x y from rfl, integral_neumannAuxSol hΦ hT h x y] at hint_tot
  have hsolve : T • endLeft hT.le (neumannAuxSol hΦ hT h x y) =
      y - x + (∫ t in (0 : ℝ)..T, extIcc T h t) - ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          phiInv hΦ (x + ∫ τ in (0 : ℝ)..s,
            (extIcc T (neumannAuxSol hΦ hT h x y) τ - extIcc T h τ)) := by rw [hint_tot]; abel
  rw [← hsolve, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hT.ne', one_smul]

/-- Right-endpoint representation `\label{ubarT}` for $\overline{u}_{x, y}(T)$. -/
theorem neumannAuxSol_T_eq {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) (x y : VecN N) :
    endRight hT.le (neumannAuxSol hΦ hT h x y) =
      T⁻¹ • (y - x + (∫ t in (0 : ℝ)..T, extIcc T h t) + ∫ t in (0 : ℝ)..T, ∫ s in t..T,
          phiInv hΦ (y + ∫ τ in T..s,
            (extIcc T (neumannAuxSol hΦ hT h x y) τ - extIcc T h τ))) := by
  let u := neumannAuxSol hΦ hT h x y
  let g : ℝ → VecN N := fun s ↦ phiInv hΦ (y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ))
  have hspec := neumannAuxSol_spec hΦ hT h x y; rw [isNeumannAuxSolution_def] at hspec
  obtain ⟨_, hc1, hbd, _, _, _, _, _⟩ := hspec
  have hy_eq : y = x + ∫ τ in (0 : ℝ)..T, (extIcc T u τ - extIcc T h τ) := by
    rw [integral_extIcc_sub_eq hT u h 0 T, integral_neumannAuxSol hΦ hT h x y]; abel
  have hshift : ∀ s : ℝ, x + (∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ)) =
        y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ) := fun s ↦ by
    rw [hy_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_extIcc_sub hT u h 0 T) (intervalIntegrable_extIcc_sub hT u h T s),
      add_assoc]
  have h0_eq : endLeft hT.le u = endRight hT.le u - ∫ s in (0 : ℝ)..T, g s := by
    have hftc := hc1.integral_pathDeriv_eq hT.le
    have hcongr : (∫ s in (0 : ℝ)..T, pathDeriv T u s) = ∫ s in (0 : ℝ)..T, g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hT.le] at hs
      dsimp only [g]; rw [← hshift s, ← neumannAuxSol_phi_pathDeriv_eq hΦ hT h x y hs,
        phiInv_apply hΦ (by simpa using hbd s hs)]
    rw [hcongr] at hftc
    exact (sub_eq_iff_eq_add.mpr ((eq_add_of_sub_eq hftc.symm).trans (add_comm _ _))).symm
  have hint_g : ∀ p q : ℝ, IntervalIntegrable g volume p q := fun p q ↦
    intervalIntegrable_phiInv_comp hΦ
      ((continuous_const (y := y)).add (continuous_integral_sub_extIcc hT u h T)) p q
  have hint_out : (∫ t in (0 : ℝ)..T, ∫ s in t..T, g s) =
      T • (∫ s in (0 : ℝ)..T, g s) - ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s := by
    rw [intervalIntegral.integral_congr (a := 0) (b := T) fun t _ ↦ eq_sub_of_add_eq'
          (intervalIntegral.integral_add_adjacent_intervals (hint_g 0 t) (hint_g t T)),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((intervalIntegral.continuous_primitive hint_g 0).intervalIntegrable 0 T)]
    simp [sub_zero]
  have h0_repr := neumannAuxSol_zero_eq hΦ hT h x y
  change endLeft hT.le u = T⁻¹ • ((y - x + ∫ t in (0 : ℝ)..T, extIcc T h t) -
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      phiInv hΦ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ))) at h0_repr
  simp_rw [hshift] at h0_repr
  change endLeft hT.le u = T⁻¹ • ((y - x + ∫ t in (0 : ℝ)..T, extIcc T h t) -
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s) at h0_repr
  rw [h0_eq] at h0_repr; have h1 := congrArg (fun w : VecN N ↦ T • w) h0_repr
  rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hT.ne', one_smul, smul_sub] at h1
  have htot := congrArg₂ (· - ·) h1 hint_out
  have hsub_eq : T • endRight hT.le u - ∫ t in (0 : ℝ)..T, ∫ s in t..T, g s =
      y - x + ∫ t in (0 : ℝ)..T, extIcc T h t := by
    calc T • endRight hT.le u - ∫ t in (0 : ℝ)..T, ∫ s in t..T, g s
        = ((T • endRight hT.le u - T • ∫ s in (0 : ℝ)..T, g s) -
            ∫ t in (0 : ℝ)..T, ∫ s in t..T, g s) + T • ∫ s in (0 : ℝ)..T, g s := by abel
      _ = (((y - x + ∫ t in (0 : ℝ)..T, extIcc T h t) -
            ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s) - ((T • ∫ s in (0 : ℝ)..T, g s) -
            ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s)) +
          T • ∫ s in (0 : ℝ)..T, g s := congrArg (· + _) htot
      _ = y - x + ∫ t in (0 : ℝ)..T, extIcc T h t := by abel
  have hsolve : T • endRight hT.le u =
      y - x + (∫ t in (0 : ℝ)..T, extIcc T h t) + ∫ t in (0 : ℝ)..T, ∫ s in t..T, g s :=
    eq_add_of_sub_eq hsub_eq
  change T • endRight hT.le (neumannAuxSol hΦ hT h x y) = _ at hsolve
  rw [← hsolve, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hT.ne', one_smul]

private lemma norm_integral_le_sqrt_mul_l2NormSq {N : ℕ} {T : ℝ} (hT : 0 < T)
    (w : PathSpace T N) :
    (∫ t in (0 : ℝ)..T, ‖extIcc T w t‖) ≤ Real.sqrt T * Real.sqrt (l2NormSq T w) := by
  have hcont : Continuous (fun t ↦ ‖extIcc T w t‖) := (continuous_extIcc hT.le w).norm
  let A : ℝ := ∫ t in (0 : ℝ)..T, ‖extIcc T w t‖; let c : ℝ := T⁻¹ * A
  have hsq_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (‖extIcc T w t‖ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hexp : (∫ t in (0 : ℝ)..T, (‖extIcc T w t‖ - c) ^ 2) =
      l2NormSq T w - 2 * c * A + T * c ^ 2 := by
    rw [show (fun t ↦ (‖extIcc T w t‖ - c) ^ 2) =
        fun t ↦ ‖extIcc T w t‖ ^ 2 - (2 * c) * ‖extIcc T w t‖ + c ^ 2 from funext fun t ↦ by ring,
      intervalIntegral.integral_add
        (f := fun t ↦ ‖extIcc T w t‖ ^ 2 - (2 * c) * ‖extIcc T w t‖) (g := fun _ ↦ c ^ 2)
        (((hcont.pow 2).sub (continuous_const.mul hcont)).intervalIntegrable 0 T)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun t ↦ ‖extIcc T w t‖ ^ 2)
        (g := fun t ↦ (2 * c) * ‖extIcc T w t‖) ((hcont.pow 2).intervalIntegrable 0 T)
        ((continuous_const.mul hcont).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, l2NormSq_def]
  have hAsq : A ^ 2 ≤ T * l2NormSq T w := by
    rw [hexp] at hsq_nonneg; have hmul := mul_nonneg hT.le hsq_nonneg
    have : T * (l2NormSq T w - 2 * c * A + T * c ^ 2) = T * l2NormSq T w - A ^ 2 := by
      dsimp [c]; field_simp [hT.ne']; ring
    linarith
  calc A = Real.sqrt (A ^ 2) :=
      (Real.sqrt_sq (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)).symm
    _ ≤ Real.sqrt (T * l2NormSq T w) := Real.sqrt_le_sqrt hAsq
    _ = Real.sqrt T * Real.sqrt (l2NormSq T w) := Real.sqrt_mul hT.le _

private noncomputable def doublePhiInv {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (h : PathSpace T N)
    (a₀ : ℝ) (q : VecN N) (w : PathSpace T N) : VecN N :=
  ∫ t in (0 : ℝ)..T, ∫ s in a₀..t, phiInv hΦ (q + ∫ τ in a₀..s, (extIcc T w τ - extIcc T h τ))

private lemma tendsto_double_integral_phiInv {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {p : ℕ → VecN N} {p₀ : VecN N} (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → PathSpace T N} {u₀ : PathSpace T N}
    (hu : Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..T, ‖extIcc T (u n - u₀) τ‖) atTop (𝓝 0))
    {a₀ : ℝ} (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) T) : Tendsto (fun n ↦ doublePhiInv hΦ h a₀ (p n) (u n))
      atTop (𝓝 (doublePhiInv hΦ h a₀ p₀ u₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hη_pos : 0 < ε / (T ^ 2 + 1) := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall (continuous_phiInv hΦ)
    (‖p₀‖ + 1 + T * (‖u₀‖ + ‖h‖)) hη_pos
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp (min (1 / 2) (δ / 2))
    (lt_min (by norm_num) (half_pos hδ_pos))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu (min (1 / 2) (δ / 2))
    (lt_min (by norm_num) (half_pos hδ_pos))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hpn := lt_min_iff.mp (hN₁ n (le_of_max_le_left hn))
  have hun := lt_min_iff.mp (hN₂ n (le_of_max_le_right hn)); rw [dist_eq_norm] at hpn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)] at hun
  let A : VecN N → PathSpace T N → ℝ → VecN N :=
    fun q w s ↦ q + ∫ τ in a₀..s, (extIcc T w τ - extIcc T h τ)
  have harg_diff : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A (p n) (u n) s - A p₀ u₀ s‖ ≤
      ‖p n - p₀‖ + ∫ τ in (0 : ℝ)..T, ‖extIcc T (u n - u₀) τ‖ := by
    intro s hs
    have hint_sub : (∫ τ in a₀..s, (extIcc T (u n) τ - extIcc T h τ)) -
        (∫ τ in a₀..s, (extIcc T u₀ τ - extIcc T h τ)) = ∫ τ in a₀..s, extIcc T (u n - u₀) τ := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_extIcc_sub hT (u n) h a₀ s)
        (intervalIntegrable_extIcc_sub hT u₀ h a₀ s),
        intervalIntegral.integral_congr fun τ _ ↦ by
          rw [show extIcc T (u n) τ - extIcc T h τ - (extIcc T u₀ τ - extIcc T h τ) =
            extIcc T (u n) τ - extIcc T u₀ τ by abel, ← extIcc_sub]]
    rw [show A (p n) (u n) s - A p₀ u₀ s =
      (p n - p₀) + ∫ τ in a₀..s, extIcc T (u n - u₀) τ by dsimp [A]; rw [← hint_sub]; abel]
    exact (norm_add_le _ _).trans
      (add_le_add_right (norm_integral_extIcc_le_l1 hT (u n - u₀) ha₀ hs) _)
  have hnorm0 : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A p₀ u₀ s‖ ≤ ‖p₀‖ + T * (‖u₀‖ + ‖h‖) := fun s hs ↦ by
    dsimp [A]; linarith [norm_add_le p₀ (∫ τ in a₀..s, (extIcc T u₀ τ - extIcc T h τ)),
      norm_integral_sub_extIcc_le hT u₀ h ha₀ hs]
  have hmem0 : ∀ s ∈ Set.Icc (0 : ℝ) T,
      A p₀ u₀ s ∈ Metric.closedBall (0 : VecN N) (‖p₀‖ + 1 + T * (‖u₀‖ + ‖h‖)) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hnorm0 s hs]
  have hmemn : ∀ s ∈ Set.Icc (0 : ℝ) T,
      A (p n) (u n) s ∈ Metric.closedBall (0 : VecN N) (‖p₀‖ + 1 + T * (‖u₀‖ + ‖h‖)) := by
    intro s hs; rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (A (p n) (u n) s - A p₀ u₀ s) (A p₀ u₀ s)
    rw [sub_add_cancel] at htri; have := harg_diff s hs; have := hnorm0 s hs
    linarith [hpn.1, hun.1]
  dsimp [doublePhiInv]; rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((continuous_integral_phiInv_add_sub hΦ hT (u n) h (p n) a₀).intervalIntegrable 0 T)
    ((continuous_integral_phiInv_add_sub hΦ hT u₀ h p₀ a₀).intervalIntegrable 0 T)]
  have hint := norm_integral_const_bound
    (f := fun t ↦ (∫ s in a₀..t, phiInv hΦ (A (p n) (u n) s)) -
      ∫ s in a₀..t, phiInv hΦ (A p₀ u₀ s))
    (by positivity : 0 ≤ T * (ε / (T ^ 2 + 1)))
    (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le) fun t ht ↦ by
      rw [Set.uIoc_of_le hT.le] at ht
      rw [← intervalIntegral.integral_sub
        (f := fun s ↦ phiInv hΦ (A (p n) (u n) s)) (g := fun s ↦ phiInv hΦ (A p₀ u₀ s))
        (intervalIntegrable_phiInv_comp hΦ
          ((continuous_const (y := p n)).add (continuous_integral_sub_extIcc hT (u n) h a₀)) a₀ t)
        (intervalIntegrable_phiInv_comp hΦ
          ((continuous_const (y := p₀)).add (continuous_integral_sub_extIcc hT u₀ h a₀)) a₀ t)]
      exact norm_integral_const_bound hη_pos.le ha₀ ⟨ht.1.le, ht.2⟩ fun s hs ↦ by
        have hs' := Set.uIcc_subset_Icc ha₀ ⟨ht.1.le, ht.2⟩ (Set.Ioc_subset_Icc_self hs)
        exact (hδ _ (hmemn s hs') _ (hmem0 s hs')
          (lt_of_le_of_lt (harg_diff s hs') (by linarith [hpn.2, hun.2]))).le
  exact hint.trans_lt
    (by nlinarith [hη_pos, mul_div_cancel₀ ε (show T ^ 2 + 1 ≠ 0 by positivity)])

/-- **Proposition 2.5** (`\label{contubar}`): the endpoint trace map
$(x, y) \mapsto (\overline{u}_{x, y}(0), \overline{u}_{x, y}(T))$ of the auxiliary Neumann
solution is continuous on $\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem prop_2_5_continuous_neumannEndpointTrace {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) :
    Continuous fun z : EndpointSpace N ↦
      endpointTrace hT.le (neumannAuxSol hΦ hT h z.ofLp.1 z.ofLp.2) := by
  rw [continuous_iff_seqContinuous]; intro zs z₀ hzs
  let x : ℕ → VecN N := fun n ↦ (zs n).ofLp.1; let y : ℕ → VecN N := fun n ↦ (zs n).ofLp.2
  let x₀ : VecN N := z₀.ofLp.1; let y₀ : VecN N := z₀.ofLp.2
  have hx_tend : Tendsto x atTop (𝓝 x₀) :=
    ((WithLp.continuous_fst 2 (VecN N) (VecN N)).continuousAt.tendsto).comp hzs
  have hy_tend : Tendsto y atTop (𝓝 y₀) :=
    ((WithLp.continuous_snd 2 (VecN N) (VecN N)).continuousAt.tendsto).comp hzs
  let u : ℕ → PathSpace T N := fun n ↦ neumannAuxSol hΦ hT h (x n) (y n)
  let u₀ : PathSpace T N := neumannAuxSol hΦ hT h x₀ y₀
  have h_end_bound : ∀ n : ℕ, ‖endLeft hT.le (u n)‖ ≤
      T⁻¹ * (‖y n - x n‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) ∧
      ‖endRight hT.le (u n)‖ ≤
      T⁻¹ * (‖y n - x n‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) := fun n ↦ by
    refine ⟨?_, ?_⟩
    · rw [neumannAuxSol_zero_eq hΦ hT h (x n) (y n), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
      have := norm_sub_le (y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t)
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          phiInv hΦ (x n + ∫ τ in (0 : ℝ)..s, (extIcc T (u n) τ - extIcc T h τ)))
      have := norm_add_le (y n - x n) (∫ t in (0 : ℝ)..T, extIcc T h t)
      have := norm_double_integral_phiInv_le hΦ hT (Set.left_mem_Icc.mpr hT.le)
        (fun s ↦ x n + ∫ τ in (0 : ℝ)..s, (extIcc T (u n) τ - extIcc T h τ))
      linarith
    · rw [neumannAuxSol_T_eq hΦ hT h (x n) (y n), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
      have := norm_add_le (y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t)
        (∫ t in (0 : ℝ)..T, ∫ s in t..T,
          phiInv hΦ (y n + ∫ τ in T..s, (extIcc T (u n) τ - extIcc T h τ)))
      have := norm_add_le (y n - x n) (∫ t in (0 : ℝ)..T, extIcc T h t)
      have := norm_double_integral_phiInv_le hΦ hT (Set.right_mem_Icc.mpr hT.le)
        (fun s ↦ y n + ∫ τ in T..s, (extIcc T (u n) τ - extIcc T h τ))
      rw [integral_double_phiInv_t_T hΦ, norm_neg] at *; linarith
  have hl2_le : ∀ n : ℕ, l2NormSq T (u n - u₀) ≤
      ⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ -
        ⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ := fun n ↦ by
    have hsp_n := neumannAuxSol_spec hΦ hT h (x n) (y n)
    have hsp_0 := neumannAuxSol_spec hΦ hT h x₀ y₀; rw [isNeumannAuxSolution_def] at hsp_n hsp_0
    obtain ⟨_, hcn, hbdn, hdn, hcdn, heqn, hx0n, hyTn⟩ := hsp_n
    obtain ⟨_, hc0, hbd0, hd0, hcd0, heq0, hx00, hyT0⟩ := hsp_0
    have hle := aux_ode_l2_le hT (monotoneOn_ball_phi hΦ)
      hcn hbdn hdn hcdn heqn hc0 hbd0 hd0 hcd0 heq0
    rwa [hyTn, hyT0, hx0n, hx00] at hle
  have hl2_tend : Tendsto (fun n ↦ l2NormSq T (u n - u₀)) atTop (𝓝 0) := by
    obtain ⟨Mxy, hMxy_nonneg, hxy_bd⟩ := exists_norm_le_of_tendsto (hy_tend.sub hx_tend)
    let Mu : ℝ := T⁻¹ * (Mxy + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) +
      ‖endLeft hT.le u₀‖ + ‖endRight hT.le u₀‖
    have ha_pos : 0 < a := hΦ.1; have hMu_pos : 0 < Mu := by dsimp [Mu]; positivity
    have hrhs_tend : Tendsto (fun n ↦ ⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ -
          ⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy_tend (ε / (2 * Mu))
        (div_pos hε (by positivity))
      obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hx_tend (ε / (2 * Mu))
        (div_pos hε (by positivity))
      refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
      have hy_lt := hN₂ n (le_of_max_le_left hn); have hx_lt := hN₃ n (le_of_max_le_right hn)
      rw [dist_eq_norm] at hy_lt hx_lt
      have hbd_step : T⁻¹ * (‖y n - x n‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) ≤
          T⁻¹ * (Mxy + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) :=
        mul_le_mul_of_nonneg_left (by linarith [hxy_bd n]) (inv_nonneg.mpr hT.le)
      have hdiffT : ‖endRight hT.le (u n) - endRight hT.le u₀‖ ≤ Mu := by
        have := norm_sub_le (endRight hT.le (u n)) (endRight hT.le u₀)
        have := (h_end_bound n).2; have := norm_nonneg (endLeft hT.le u₀)
        dsimp only [Mu]; linarith
      have hdiff0 : ‖endLeft hT.le (u n) - endLeft hT.le u₀‖ ≤ Mu := by
        have := norm_sub_le (endLeft hT.le (u n)) (endLeft hT.le u₀)
        have := (h_end_bound n).1; have := norm_nonneg (endRight hT.le u₀)
        dsimp only [Mu]; linarith
      have ht1 := (abs_real_inner_le_norm (y n - y₀)
        (endRight hT.le (u n) - endRight hT.le u₀)).trans
        (mul_le_mul_of_nonneg_left hdiffT (norm_nonneg _))
      have ht2 := (abs_real_inner_le_norm (x n - x₀)
        (endLeft hT.le (u n) - endLeft hT.le u₀)).trans
        (mul_le_mul_of_nonneg_left hdiff0 (norm_nonneg _))
      calc |⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ -
            ⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ|
          ≤ |⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ| +
              |⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ| := abs_sub _ _
        _ < (ε / (2 * Mu)) * Mu + (ε / (2 * Mu)) * Mu := by nlinarith
        _ = ε := by field_simp [hMu_pos.ne']; ring
    exact squeeze_zero (fun n ↦ l2NormSq_nonneg hT.le _) hl2_le hrhs_tend
  have hl1_tend : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖extIcc T (u n - u₀) t‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)
      (fun n ↦ norm_integral_le_sqrt_mul_l2NormSq hT (u n - u₀)) ?_
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hl2_tend
    rw [Real.sqrt_zero] at hsqrt; simpa using tendsto_const_nhds.mul hsqrt
  have h0_tend : Tendsto (fun n ↦ endLeft hT.le (u n)) atTop (𝓝 (endLeft hT.le u₀)) := by
    have hlim := (tendsto_const_nhds (x := T⁻¹)).smul
      (((hy_tend.sub hx_tend).add (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, extIcc T h t))).sub
        (tendsto_double_integral_phiInv hΦ hT h hx_tend hl1_tend (Set.left_mem_Icc.mpr hT.le)))
    change Tendsto (fun n ↦ T⁻¹ • ((y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t) -
        doublePhiInv hΦ h 0 (x n) (u n))) atTop
      (𝓝 (T⁻¹ • ((y₀ - x₀ + ∫ t in (0 : ℝ)..T, extIcc T h t) -
        doublePhiInv hΦ h 0 x₀ u₀))) at hlim
    rw [show T⁻¹ • ((y₀ - x₀ + ∫ t in (0 : ℝ)..T, extIcc T h t) - doublePhiInv hΦ h 0 x₀ u₀) =
      endLeft hT.le u₀ from (neumannAuxSol_zero_eq hΦ hT h x₀ y₀).symm] at hlim
    exact hlim.congr' (Filter.Eventually.of_forall fun n ↦
      (neumannAuxSol_zero_eq hΦ hT h (x n) (y n)).symm)
  have hT_tend : Tendsto (fun n ↦ endRight hT.le (u n)) atTop (𝓝 (endRight hT.le u₀)) := by
    have hlim := (tendsto_const_nhds (x := T⁻¹)).smul
      (((hy_tend.sub hx_tend).add (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, extIcc T h t))).sub
        (tendsto_double_integral_phiInv hΦ hT h hy_tend hl1_tend (Set.right_mem_Icc.mpr hT.le)))
    change Tendsto (fun n ↦ T⁻¹ • ((y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t) -
        doublePhiInv hΦ h T (y n) (u n))) atTop
      (𝓝 (T⁻¹ • ((y₀ - x₀ + ∫ t in (0 : ℝ)..T, extIcc T h t) -
        doublePhiInv hΦ h T y₀ u₀))) at hlim
    have hrew : ∀ x' y' : VecN N, T⁻¹ • ((y' - x' + ∫ t in (0 : ℝ)..T, extIcc T h t) -
          doublePhiInv hΦ h T y' (neumannAuxSol hΦ hT h x' y')) =
        endRight hT.le (neumannAuxSol hΦ hT h x' y') := fun x' y' ↦ by
      dsimp only [doublePhiInv]
      rw [neumannAuxSol_T_eq hΦ hT h x' y', integral_double_phiInv_t_T hΦ]
      module
    rw [hrew x₀ y₀] at hlim
    exact hlim.congr' (Filter.Eventually.of_forall fun n ↦ hrew (x n) (y n))
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (VecN N)
    (VecN N)).symm.continuous.continuousAt.tendsto).comp (h0_tend.prodMk_nhds hT_tend)

/-! ### 4. Operator $\theta$, $W^{1, \infty}$ Bound, and Main Existence Theorem 2.8 -/

/-- The Dirichlet-to-Neumann operator $\theta : \mathbb{R}^N \times \mathbb{R}^N \to
2^{\mathbb{R}^N \times \mathbb{R}^N}$ with effective domain $D(\theta) = D_{T a}$ and
$\theta(x, y) = \{(-\phi(u'_{x, y})(0), \phi(u'_{x, y})(T))\}$ (`main.tex` line 307). -/
@[expose] noncomputable def thetaOp {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    (z : EndpointSpace N) : Set (EndpointSpace N) := {w | ∃ hz : z ∈ openStrip N (T * a),
    let u := dirichletAuxSol hΦ hT h (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz);
    w = endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T))}

theorem thetaOp_def {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    (z : EndpointSpace N) :
    thetaOp hΦ hT h z = {w | ∃ hz : z ∈ openStrip N (T * a),
        let u := dirichletAuxSol hΦ hT h
          (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz);
        w = endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T))} := rfl

@[simp] theorem mem_thetaOp_iff {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {z w : EndpointSpace N} : w ∈ thetaOp hΦ hT h z ↔
      ∃ hz : z ∈ openStrip N (T * a),
        let u := dirichletAuxSol hΦ hT h
          (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz);
        w = endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T)) := Iff.rfl

/-- Effective domain $D(\theta) = D_{T a}$ (`main.tex` line 307). -/
theorem effectiveDomain_thetaOp {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) :
    MonotoneOperator.effectiveDomain (thetaOp hΦ hT h) = openStrip N (T * a) := by
  ext z; simp only [MonotoneOperator.mem_effectiveDomain_iff, Set.Nonempty, mem_thetaOp_iff]
  exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩

/-- **Remark 2.7** (i) (`\label{remark22}`, `\label{ineqw1}`): any $C^1$ path $v$ on $[0, T]$
($T > 0$) with $\|v'(t)\| \le a$ for all $t \in [0, T]$ satisfies
$\|v(t)\| \le T^{-1/2} \|v\|_{L^2} + T a$ for every $t \in [0, T]$. -/
theorem remark_2_7_w1infty_bound {N : ℕ} {T a : ℝ} (hT : 0 < T) {v : PathSpace T N}
    (hv : IsC1Path T v) (hderiv : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T v t‖ ≤ a)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖extIcc T v t‖ ≤ (Real.sqrt T)⁻¹ * Real.sqrt (l2NormSq T v) + T * a := by
  have ha_nonneg : 0 ≤ a := le_trans (norm_nonneg _) (hderiv 0 (Set.left_mem_Icc.mpr hT.le))
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le)
    (continuous_extIcc hT.le v).norm.continuousOn
  have hint_ge : T * ‖extIcc T v t₀‖ ≤ ∫ s in (0 : ℝ)..T, ‖extIcc T v s‖ := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_const (μ := volume))
      ((continuous_extIcc hT.le v).norm.intervalIntegrable 0 T) fun s hs ↦ ht₀_min hs
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hvt₀ : ‖extIcc T v t₀‖ ≤ (Real.sqrt T)⁻¹ * Real.sqrt (l2NormSq T v) := by
    have hle : (Real.sqrt T * Real.sqrt T) * ‖extIcc T v t₀‖ ≤
        Real.sqrt T * Real.sqrt (l2NormSq T v) := by
      rw [Real.mul_self_sqrt hT.le]; exact hint_ge.trans (norm_integral_le_sqrt_mul_l2NormSq hT v)
    exact (le_inv_mul_iff₀ hsqrtT_pos).mpr (le_of_mul_le_mul_left (by nlinarith) hsqrtT_pos)
  have hftc : extIcc T v t - extIcc T v t₀ = ∫ s in t₀..t, pathDeriv T v s := by
    rcases le_total t₀ t with hle | hle
    · exact isC1Path_integral_pathDeriv_eq hT hv ht₀_mem ht hle
    · rw [intervalIntegral.integral_symm t t₀,
        ← isC1Path_integral_pathDeriv_eq hT hv ht ht₀_mem hle]; abel
  have hdiff_le : ‖extIcc T v t - extIcc T v t₀‖ ≤ T * a := by
    rw [hftc]; simpa [mul_comm] using norm_integral_const_bound ha_nonneg ht₀_mem ht fun s hs ↦
      hderiv s (Set.uIcc_subset_Icc ht₀_mem ht (Set.Ioc_subset_Icc_self hs))
  have htri := norm_add_le (extIcc T v t₀) (extIcc T v t - extIcc T v t₀)
  rw [add_sub_cancel] at htri; linarith

/-- **Proposition 2.6** (Part 1, `\label{maxmonteta}`): the operator $\theta$ is maximally
monotone on $\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem prop_2_6_thetaOp_isMaximalMonotone {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) :
    MonotoneOperator.IsMaximalMonotone (thetaOp hΦ hT h) := by
  have hmono : MonotoneOperator.IsSetMonotone (thetaOp hΦ hT h) := by
    rintro z₁ z₂ w₁ w₂ ⟨hz₁, rfl⟩ ⟨hz₂, rfl⟩
    let u₁ := dirichletAuxSol hΦ hT h
      (norm_sub_rev z₁.ofLp.2 z₁.ofLp.1 ▸ mem_openStrip_iff.mp hz₁)
    let u₂ := dirichletAuxSol hΦ hT h
      (norm_sub_rev z₂.ofLp.2 z₂.ofLp.1 ▸ mem_openStrip_iff.mp hz₂)
    have hsp₁ := dirichletAuxSol_spec hΦ hT h
      (norm_sub_rev z₁.ofLp.2 z₁.ofLp.1 ▸ mem_openStrip_iff.mp hz₁)
    have hsp₂ := dirichletAuxSol_spec hΦ hT h
      (norm_sub_rev z₂.ofLp.2 z₂.ofLp.1 ▸ mem_openStrip_iff.mp hz₂)
    rw [isDirichletAuxSolution_def] at hsp₁ hsp₂
    obtain ⟨_, hc₁, hb₁, hd₁, hcd₁, heq₁, hx₁, hy₁⟩ := hsp₁
    obtain ⟨_, hc₂, hb₂, hd₂, hcd₂, heq₂, hx₂, hy₂⟩ := hsp₂
    have hle := aux_ode_l2_le hT (monotoneOn_ball_phi hΦ)
      hc₁ hb₁ hd₁ hcd₁ heq₁ hc₂ hb₂ hd₂ hcd₂ heq₂
    rw [hx₁, hx₂, hy₁, hy₂] at hle
    have hz_eq : z₁ - z₂ = endpointPair (z₁.ofLp.1 - z₂.ofLp.1) (z₁.ofLp.2 - z₂.ofLp.2) := rfl
    rw [hz_eq, ← endpointPair_sub, inner_endpointPair,
      real_inner_comm _ (z₁.ofLp.1 - z₂.ofLp.1), real_inner_comm _ (z₁.ofLp.2 - z₂.ofLp.2),
      show -ϕ (pathDeriv T u₁ 0) - -ϕ (pathDeriv T u₂ 0) =
        -(ϕ (pathDeriv T u₁ 0) - ϕ (pathDeriv T u₂ 0)) by abel, inner_neg_left]
    linarith [l2NormSq_nonneg hT.le (u₁ - u₂)]
  refine hmono.isMaximalMonotone_of_surjective_id_add fun w₀ ↦ ?_
  let ξ : VecN N := w₀.ofLp.1; let η : VecN N := w₀.ofLp.2
  let Λ : EndpointSpace N → EndpointSpace N := fun z ↦
    endpointTrace hT.le (neumannAuxSol hΦ hT h (z.ofLp.1 - ξ) (η - z.ofLp.2))
  have hΛ_cont : Continuous Λ := (prop_2_5_continuous_neumannEndpointTrace hΦ hT h).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (VecN N) (VecN N)).symm.continuous.comp
        (((WithLp.continuous_fst 2 (VecN N) (VecN N)).sub continuous_const).prodMk
          (continuous_const.sub (WithLp.continuous_snd 2 (VecN N) (VecN N)))))
  have hΛ_comp : ∀ s : Set (EndpointSpace N), Bornology.IsBounded s →
      IsCompact (closure (Λ '' s)) := fun s hs ↦ by
    obtain ⟨R, hR⟩ := hs.subset_closedBall 0
    exact ((isCompact_closedBall (0 : EndpointSpace N) R).image hΛ_cont).of_isClosed_subset
      isClosed_closure (closure_minimal (Set.image_mono hR)
        ((isCompact_closedBall (0 : EndpointSpace N) R).image hΛ_cont).isClosed)
  let Qbar : ℝ := T⁻¹ * (‖ξ‖ + ‖η‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T))
  have ha_pos : 0 < a := hΦ.1; have hQbar_nonneg : 0 ≤ Qbar := by dsimp [Qbar]; positivity
  have hΛ_bd : Bornology.IsBounded {z | ∃ μ ∈ Set.Ioo (0 : ℝ) 1, z = μ • Λ z} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EndpointSpace N)]; refine ⟨4 * Qbar, ?_⟩
    rintro z ⟨μ, ⟨hμ_pos, hμ_lt⟩, hμz⟩; rw [Metric.mem_closedBall, dist_zero_right]
    let x : VecN N := z.ofLp.1; let y : VecN N := z.ofLp.2
    let u := neumannAuxSol hΦ hT h (x - ξ) (η - y)
    let I₁ : VecN N := ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      phiInv hΦ (x - ξ + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ))
    let I₂ : VecN N := ∫ t in (0 : ℝ)..T, ∫ s in t..T,
      phiInv hΦ (η - y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ))
    let Q₁ : VecN N := T⁻¹ • (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) - I₁)
    let Q₂ : VecN N := T⁻¹ • (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) + I₂)
    have hI₁_le : ‖I₁‖ ≤ T * (a * T) :=
      norm_double_integral_phiInv_le hΦ hT (Set.left_mem_Icc.mpr hT.le) _
    have hI₂_le : ‖I₂‖ ≤ T * (a * T) := by
      rw [show I₂ = -(∫ t in (0 : ℝ)..T, ∫ s in T..t,
          phiInv hΦ (η - y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ))) from
        integral_double_phiInv_t_T hΦ _, norm_neg]
      exact norm_double_integral_phiInv_le hΦ hT (Set.right_mem_Icc.mpr hT.le) _
    have hQ_le : ‖Q₁‖ ≤ Qbar ∧ ‖Q₂‖ ≤ Qbar := by
      refine ⟨?_, ?_⟩ <;>
      · dsimp [Q₁, Q₂, Qbar]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
        have := norm_sub_le (ξ + η + ∫ t in (0 : ℝ)..T, extIcc T h t) I₁
        have := norm_add_le (ξ + η + ∫ t in (0 : ℝ)..T, extIcc T h t) I₂
        have := norm_add_le (ξ + η) (∫ t in (0 : ℝ)..T, extIcc T h t); have := norm_add_le ξ η
        linarith
    have hsys1 : (μ⁻¹ + T⁻¹) • x + T⁻¹ • y = Q₁ := by
      have h1 : μ⁻¹ • x = endLeft hT.le u := by
        dsimp only [x]; rw [congrArg (fun p : EndpointSpace N ↦ p.ofLp.1) hμz, WithLp.ofLp_smul,
          Prod.smul_fst, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hμ_pos.ne', one_smul]; rfl
      rw [add_smul, h1, show u = neumannAuxSol hΦ hT h (x - ξ) (η - y) from rfl,
        neumannAuxSol_zero_eq hΦ hT h (x - ξ) (η - y)]
      dsimp [Q₁, I₁, u]; rw [show (η - y) - (x - ξ) + (∫ t in (0 : ℝ)..T, extIcc T h t) - I₁ =
        (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) - I₁) - (x + y) by abel,
        smul_sub, smul_add]; module
    have hsys2 : T⁻¹ • x + (μ⁻¹ + T⁻¹) • y = Q₂ := by
      have h2 : μ⁻¹ • y = endRight hT.le u := by
        dsimp only [y]; rw [congrArg (fun p : EndpointSpace N ↦ p.ofLp.2) hμz, WithLp.ofLp_smul,
          Prod.smul_snd, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hμ_pos.ne', one_smul]; rfl
      rw [add_smul, h2, show u = neumannAuxSol hΦ hT h (x - ξ) (η - y) from rfl,
        neumannAuxSol_T_eq hΦ hT h (x - ξ) (η - y)]
      dsimp [Q₂, I₂, u]; rw [show (η - y) - (x - ξ) + (∫ t in (0 : ℝ)..T, extIcc T h t) + I₂ =
        (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) + I₂) - (x + y) by abel,
        smul_sub, smul_add]; module
    have hsum_le : ‖x + y‖ ≤ 2 * Qbar := by
      have h1 := congrArg norm (congrArg₂ (· + ·) hsys1 hsys2)
      rw [show ((μ⁻¹ + T⁻¹) • x + T⁻¹ • y) + (T⁻¹ • x + (μ⁻¹ + T⁻¹) • y) =
        (μ⁻¹ + 2 * T⁻¹) • (x + y) by module, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith [(one_lt_inv₀ hμ_pos).mpr hμ_lt, inv_nonneg.mpr hT.le] :
          1 ≤ μ⁻¹ + 2 * T⁻¹) (norm_nonneg (x + y))
      have := norm_add_le Q₁ Q₂; linarith [hQ_le.1, hQ_le.2]
    have hdiff_le : ‖x - y‖ ≤ 2 * Qbar := by
      have h1 := congrArg norm (congrArg₂ (· - ·) hsys1 hsys2)
      rw [show ((μ⁻¹ + T⁻¹) • x + T⁻¹ • y) - (T⁻¹ • x + (μ⁻¹ + T⁻¹) • y) =
        μ⁻¹ • (x - y) by module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)] at h1
      have h2 := mul_le_mul_of_nonneg_right
        ((one_lt_inv₀ hμ_pos).mpr hμ_lt).le (norm_nonneg (x - y))
      have := norm_sub_le Q₁ Q₂; linarith [hQ_le.1, hQ_le.2]
    have hx_le : ‖x‖ ≤ 2 * Qbar := by
      have h1 := congrArg norm (show (2 : ℝ) • x = (x + y) + (x - y) by rw [two_smul]; abel)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      have := norm_add_le (x + y) (x - y); linarith
    have hy_le : ‖y‖ ≤ 2 * Qbar := by
      have h1 := congrArg norm (show (2 : ℝ) • y = (x + y) - (x - y) by rw [two_smul]; abel)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      have := norm_sub_le (x + y) (x - y); linarith
    have hznorm : ‖z‖ ≤ ‖x‖ + ‖y‖ := by
      rw [← endpointPair_eta z]; refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
      rw [← sq, norm_endpointPair_sq]; nlinarith [norm_nonneg x, norm_nonneg y]
    linarith
  obtain ⟨z, hz_fix⟩ := TauCeti.schaeferFixedPoint hΛ_cont hΛ_comp hΛ_bd
  let x : VecN N := z.ofLp.1; let y : VecN N := z.ofLp.2
  let u := neumannAuxSol hΦ hT h (x - ξ) (η - y)
  have hneu_spec := neumannAuxSol_spec hΦ hT h (x - ξ) (η - y)
  rw [isNeumannAuxSolution_def] at hneu_spec
  obtain ⟨_, hc1, hbd, hd, hcd, heq, hϕ0, hϕT⟩ := hneu_spec
  have hdir_sol : IsDirichletAuxSolution T a ϕ h x y u := by
    rw [isDirichletAuxSolution_def]
    exact ⟨hT, hc1, hbd, hd, hcd, heq, congrArg (fun p : EndpointSpace N ↦ p.ofLp.1) hz_fix.eq,
      congrArg (fun p : EndpointSpace N ↦ p.ofLp.2) hz_fix.eq⟩
  have hz_strip : z ∈ openStrip N (T * a) := by
    rw [mem_openStrip_iff, norm_sub_rev]
    exact (prop_2_3_dirichlet_iff hΦ hT h x y).mp ⟨u, hdir_sol⟩
  have hu_eq : dirichletAuxSol hΦ hT h
      (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz_strip) = u :=
    (eq_dirichletAuxSol_of_isDirichletAuxSolution hΦ hT h _ hdir_sol).symm
  refine ⟨z, (mem_thetaOp_iff hΦ hT h).mpr ⟨hz_strip, ?_⟩⟩
  rw [hu_eq]; dsimp [u]; rw [hϕ0, hϕT]
  conv_lhs => rw [← endpointPair_eta w₀, ← endpointPair_eta z]
  rw [← endpointPair_sub, endpointPair_inj]; exact ⟨(neg_sub x ξ).symm, rfl⟩

/-- **Proposition 2.6** (Part 2, `\label{maxmonteta}`): the operator $\theta$ is set-coercive
on $\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem prop_2_6_thetaOp_isSetCoercive {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N) :
    MonotoneOperator.IsSetCoercive (thetaOp hΦ hT h) := by
  rw [MonotoneOperator.isSetCoercive_iff]; intro M
  let R₀ : ℝ := Real.sqrt 2 * (2 * T * a + ‖h‖ + (2 * Real.sqrt 2 * max M 0) / T + 1)
  refine ⟨max R₀ 1, fun z w hw hzR ↦ ?_⟩
  obtain ⟨hz, rfl⟩ := (mem_thetaOp_iff hΦ hT h).mp hw
  let u := dirichletAuxSol hΦ hT h (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz)
  have hsp := dirichletAuxSol_spec hΦ hT h
    (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz)
  rw [isDirichletAuxSolution_def] at hsp
  obtain ⟨_, hc1, hbd, hd, hcd, heq, hx0, hyT⟩ := hsp
  have h0_dw : ∀ t ∈ Set.Icc (0 : ℝ) T,
      derivWithin (fun _ : ℝ ↦ (0 : VecN N)) (Set.Icc 0 T) t = 0 :=
    fun t ht ↦ (hasDerivWithinAt_const t (Set.Icc 0 T) (0 : VecN N)).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hibp := integral_inner_derivWithin_sub_add_pathDeriv hT hd hcd
    (differentiableOn_const (0 : VecN N)) (continuousOn_const.congr fun t ht ↦ h0_dw t ht) hc1
  simp only [Function.comp_apply, sub_zero] at hibp
  have hcongr0 : (∫ x in (0 : ℝ)..T,
      ⟪derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) x -
        derivWithin (fun _ : ℝ ↦ (0 : VecN N)) (Set.Icc 0 T) x, extIcc T u x⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t, extIcc T u t⟫_ℝ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht; rw [h0_dw t ht, sub_zero]
  rw [hcongr0] at hibp
  have hfirst : (∫ t in (0 : ℝ)..T,
      ⟪derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t, extIcc T u t⟫_ℝ) =
      l2NormSq T u - ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ := by
    rw [l2NormSq_def]; symm
    rw [← intervalIntegral.integral_sub
      (f := fun t ↦ ‖extIcc T u t‖ ^ 2) (g := fun t ↦ ⟪extIcc T h t, extIcc T u t⟫_ℝ)
      (((continuous_extIcc hT.le u).norm.pow 2).intervalIntegrable 0 T)
      (((continuous_extIcc hT.le h).inner (continuous_extIcc hT.le u)).intervalIntegrable 0 T)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht; have e := heq t ht
    rw [show derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t = extIcc T u t - extIcc T h t by
      rw [← e]; abel, inner_sub_left, real_inner_self_eq_norm_sq]
  have hmid_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ⟪ϕ (pathDeriv T u t), pathDeriv T u t⟫_ℝ := by
    refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_
    rcases eq_or_ne (pathDeriv T u t) 0 with he | hne
    · simp [he]
    · dsimp only [u]; simpa [hΦ.2.2.1] using
        monotoneOn_ball_phi hΦ (by simpa using hbd t ht) (Metric.mem_ball_self hΦ.1)
  have hinner_zw : ⟪z, endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T))⟫_ℝ =
      ⟪ϕ (pathDeriv T u T), endRight hT.le u⟫_ℝ - ⟪ϕ (pathDeriv T u 0), endLeft hT.le u⟫_ℝ := by
    rw [← endpointPair_eta z, inner_endpointPair, hx0, hyT, inner_neg_right,
      real_inner_comm z.ofLp.1, real_inner_comm z.ofLp.2]; ring
  have hh_bound : (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ) ≤
      ‖h‖ * Real.sqrt T * Real.sqrt (l2NormSq T u) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (((continuous_extIcc hT.le h).inner (continuous_extIcc hT.le u)).intervalIntegrable 0 T)
      (((continuous_const : Continuous fun _ : ℝ ↦ ‖h‖).mul
        (continuous_extIcc hT.le u).norm).intervalIntegrable 0 T)
      fun t _ ↦ (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_extIcc_le_norm hT.le h t) (norm_nonneg _))
    simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (norm_integral_le_sqrt_mul_l2NormSq hT u) (norm_nonneg h)
    linarith [show ‖h‖ * (Real.sqrt T * Real.sqrt (l2NormSq T u)) =
      ‖h‖ * Real.sqrt T * Real.sqrt (l2NormSq T u) by ring]
  let L : ℝ := Real.sqrt (l2NormSq T u); have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hL_sq : L ^ 2 = l2NormSq T u := Real.sq_sqrt (l2NormSq_nonneg hT.le u)
  have hzw_ge : L ^ 2 - ‖h‖ * Real.sqrt T * L ≤
      ⟪z, endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T))⟫_ℝ := by
    change (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ) ≤ ‖h‖ * Real.sqrt T * L at hh_bound
    rw [← hL_sq] at hfirst; linarith
  have h0_le : ‖z.ofLp.1‖ ≤ (Real.sqrt T)⁻¹ * L + T * a := by
    rw [← hx0, endLeft_def, ← extIcc_of_mem hT.le u (Set.left_mem_Icc.mpr hT.le)]
    exact remark_2_7_w1infty_bound hT hc1 (fun t ht ↦ (hbd t ht).le) (Set.left_mem_Icc.mpr hT.le)
  have hT_le : ‖z.ofLp.2‖ ≤ (Real.sqrt T)⁻¹ * L + T * a := by
    rw [← hyT, endRight_def, ← extIcc_of_mem hT.le u (Set.right_mem_Icc.mpr hT.le)]
    exact remark_2_7_w1infty_bound hT hc1 (fun t ht ↦ (hbd t ht).le) (Set.right_mem_Icc.mpr hT.le)
  have hrhs_nn : 0 ≤ Real.sqrt 2 * ((Real.sqrt T)⁻¹ * L + T * a) :=
    mul_nonneg (Real.sqrt_nonneg 2)
      (add_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg T)) hL_nonneg)
        (mul_nonneg hT.le hΦ.1.le))
  have hznorm : ‖z‖ ≤ Real.sqrt 2 * ((Real.sqrt T)⁻¹ * L + T * a) := by
    rw [← endpointPair_eta z]
    refine nonneg_le_nonneg_of_sq_le_sq hrhs_nn ?_
    rw [← sq, ← sq, norm_endpointPair_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg z.ofLp.1, norm_nonneg z.ofLp.2]
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hz_ge_R0 : R₀ ≤ ‖z‖ := (le_max_left R₀ 1).trans hzR
  have hL_ge : Real.sqrt T * ((Real.sqrt 2)⁻¹ * ‖z‖ - T * a) ≤ L := by
    have h1 : (Real.sqrt 2)⁻¹ * ‖z‖ ≤ (Real.sqrt T)⁻¹ * L + T * a :=
      (inv_mul_le_iff₀ hsqrt2_pos).mpr hznorm
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : (Real.sqrt 2)⁻¹ * ‖z‖ - T * a ≤ (Real.sqrt T)⁻¹ * L) hsqrtT_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrtT_pos.ne', one_mul] at h2
  have hL_lin : Real.sqrt T * (Real.sqrt 2)⁻¹ * (‖z‖ / 2) ≤ L := by
    have hdiv_nn : 0 ≤ 2 * Real.sqrt 2 * max M 0 / T := div_nonneg (by positivity) hT.le
    have hmul : 2 * (Real.sqrt 2 * (T * a)) ≤ R₀ := by
      dsimp only [R₀]; rw [show 2 * (Real.sqrt 2 * (T * a)) = Real.sqrt 2 * (2 * T * a) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg h]) hsqrt2_pos.le
    have h1 : T * a ≤ (Real.sqrt 2)⁻¹ * (‖z‖ / 2) := by rw [le_inv_mul_iff₀ hsqrt2_pos]; linarith
    have hhalf : (Real.sqrt 2)⁻¹ * ‖z‖ = 2 * ((Real.sqrt 2)⁻¹ * (‖z‖ / 2)) := by ring
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (by linarith) hsqrtT_pos.le).trans hL_ge
  have hL_sub : Real.sqrt T * ((2 * Real.sqrt 2 * max M 0) / T) ≤ L - ‖h‖ * Real.sqrt T := by
    have h1 : ‖h‖ + (2 * Real.sqrt 2 * max M 0) / T ≤ (Real.sqrt 2)⁻¹ * ‖z‖ - T * a := by
      rw [le_sub_iff_add_le, le_inv_mul_iff₀ hsqrt2_pos]
      exact (show Real.sqrt 2 * (‖h‖ + (2 * Real.sqrt 2 * max M 0) / T + T * a) ≤ R₀ from
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hT.le hΦ.1.le])
          hsqrt2_pos.le).trans hz_ge_R0
    linarith [mul_le_mul_of_nonneg_left h1 hsqrtT_pos.le]
  have hprod : max M 0 * ‖z‖ ≤ L * (L - ‖h‖ * Real.sqrt T) := by
    have h1 := mul_le_mul hL_lin hL_sub (by positivity) hL_nonneg
    have hid : (Real.sqrt T * (Real.sqrt 2)⁻¹ * (‖z‖ / 2)) *
        (Real.sqrt T * ((2 * Real.sqrt 2 * max M 0) / T)) = max M 0 * ‖z‖ := by
      calc (Real.sqrt T * (Real.sqrt 2)⁻¹ * (‖z‖ / 2)) *
              (Real.sqrt T * ((2 * Real.sqrt 2 * max M 0) / T))
          = (Real.sqrt T * Real.sqrt T) * T⁻¹ *
              ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * max M 0 * ‖z‖ := by ring
        _ = T * T⁻¹ * 1 * max M 0 * ‖z‖ := by
            rw [Real.mul_self_sqrt hT.le, inv_mul_cancel₀ hsqrt2_pos.ne']
        _ = max M 0 * ‖z‖ := by rw [mul_inv_cancel₀ hT.ne']; ring
    linarith
  have := mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg z); linarith

/-- Potential-free form of Theorem 2.8: if $\phi : B_a \simeq \mathbb{R}^N$ is a monotone
homeomorphism (without requiring a potential $\Phi$ or $\phi(0) = 0$) for which the auxiliary
Dirichlet problem $(\mathcal{D}_{x, y})$ is solvable whenever $\|y - x\| < T a$, then
$[\mathcal{P}_\gamma(h)]$ has a unique solution for every maximally monotone $\gamma$ with
$0 \in \gamma(0)$ and every $h \in C([0, T]; \mathbb{R}^N)$ ($T > 0$). -/
theorem existsUnique_auxSolution_of_monotone_homeomorph {N : ℕ} {T a : ℝ} (ha : 0 < a)
    {ϕ : VecN N → VecN N} (e : Metric.ball (0 : VecN N) a ≃ₜ VecN N)
    (he : ∀ y : Metric.ball (0 : VecN N) a, e y = ϕ y)
    (hϕ_mono : ∀ ⦃u v : VecN N⦄, u ∈ Metric.ball 0 a → v ∈ Metric.ball 0 a →
      0 ≤ ⟪ϕ u - ϕ v, u - v⟫_ℝ)
    (hT : 0 < T) (h : PathSpace T N)
    (hdir : ∀ x y : VecN N, ‖y - x‖ < T * a → ∃ u, IsDirichletAuxSolution T a ϕ h x y u)
    {γ : EndpointSpace N → Set (EndpointSpace N)}
    (hγ_mm : MonotoneOperator.IsMaximalMonotone γ) (hγ_zero : (0 : EndpointSpace N) ∈ γ 0) :
    ∃! u, IsAuxSolution T a ϕ h γ u := by
  let ψ : VecN N → VecN N := fun z ↦ (e.symm z : VecN N)
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp e.symm.continuous
  have hψ_norm : ∀ z : VecN N, ‖ψ z‖ < a := fun z ↦ by
    have hz : ψ z ∈ Metric.ball (0 : VecN N) a := (e.symm z).2
    rwa [Metric.mem_ball, dist_zero_right] at hz
  have hψϕ : ∀ {w : VecN N} (hw : w ∈ Metric.ball 0 a), ψ (ϕ w) = w := fun {w} hw ↦ by
    have h1 : e.symm (e ⟨w, hw⟩) = ⟨w, hw⟩ := e.symm_apply_apply ⟨w, hw⟩
    rw [he ⟨w, hw⟩] at h1; exact congrArg Subtype.val h1
  have hint_ψ : ∀ {g : ℝ → VecN N}, Continuous g → ∀ p q : ℝ,
      IntervalIntegrable (fun s ↦ ψ (g s)) volume p q :=
    fun hg p q ↦ (hψ_cont.comp hg).intervalIntegrable p q
  have hcont_int_ψ : ∀ (w : PathSpace T N) (q : VecN N) (a₀ : ℝ), Continuous fun t ↦
      ∫ s in a₀..t, ψ (q + ∫ τ in a₀..s, (extIcc T w τ - extIcc T h τ)) := fun w q a₀ ↦
    intervalIntegral.continuous_primitive
      (fun p' q' ↦ hint_ψ ((continuous_const (y := q)).add
        (continuous_integral_sub_extIcc hT w h a₀)) p' q') a₀
  have hnorm_dbl : ∀ {a₀ : ℝ}, a₀ ∈ Set.Icc (0 : ℝ) T → ∀ g : ℝ → VecN N,
      ‖∫ t in (0 : ℝ)..T, ∫ s in a₀..t, ψ (g s)‖ ≤ T * (a * T) :=
    fun ha₀ g ↦ norm_double_integral_le ha.le hT ha₀ (g := fun s ↦ ψ (g s))
      fun _ ↦ (hψ_norm _).le
  have hint_dbl_t_T : ∀ g : ℝ → VecN N,
      (∫ t in (0 : ℝ)..T, ∫ s in t..T, ψ (g s)) =
        -(∫ t in (0 : ℝ)..T, ∫ s in T..t, ψ (g s)) := fun g ↦ by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ intervalIntegral.integral_symm T t
  let uBar : VecN N → VecN N → PathSpace T N := fun x y ↦
    (remark_2_4_neumann_of_monotone_homeomorph ha e he hϕ_mono hT h x y).choose
  have huBar_spec : ∀ x y : VecN N, IsNeumannAuxSolution T a ϕ h x y (uBar x y) := fun x y ↦
    (remark_2_4_neumann_of_monotone_homeomorph ha e he hϕ_mono hT h x y).choose_spec.1
  have huBar_sub : ∀ (x y : VecN N) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T →
      ϕ (pathDeriv T (uBar x y) s) - x =
        ∫ τ in (0 : ℝ)..s, (extIcc T (uBar x y) τ - extIcc T h τ) := fun x y {s} hs ↦ by
    have hsp := huBar_spec x y; rw [isNeumannAuxSolution_def] at hsp
    obtain ⟨_, _, _, hd, hcd, heq, hx0, _⟩ := hsp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hd.mono (Set.Icc_subset_Icc_right hs.2)).continuousOn
      (fun τ hτ ↦ (hd τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 hs.2)))
      ((hcd.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    have hcongr : (∫ τ in (0 : ℝ)..s, derivWithin (ϕ ∘ pathDeriv T (uBar x y)) (Set.Icc 0 T) τ) =
        ∫ τ in (0 : ℝ)..s, (extIcc T (uBar x y) τ - extIcc T h τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hτ; have e' := heq τ ⟨hτ.1, hτ.2.trans hs.2⟩; rw [← e']; abel
    simp only [Function.comp_apply, hx0] at hftc; rw [hcongr] at hftc; exact hftc.symm
  have huBar_int : ∀ x y : VecN N,
      (∫ t in (0 : ℝ)..T, extIcc T (uBar x y) t) = y - x + ∫ t in (0 : ℝ)..T, extIcc T h t :=
    fun x y ↦ by
      have hsub := huBar_sub x y (Set.right_mem_Icc.mpr hT.le)
      have hsp := huBar_spec x y; rw [isNeumannAuxSolution_def] at hsp
      rw [hsp.2.2.2.2.2.2.2, integral_extIcc_sub_eq hT _ h 0 T] at hsub
      exact eq_add_of_sub_eq hsub.symm
  have huBar_phi : ∀ (x y : VecN N) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T →
      ϕ (pathDeriv T (uBar x y) s) =
        x + ∫ τ in (0 : ℝ)..s, (extIcc T (uBar x y) τ - extIcc T h τ) :=
    fun x y {s} hs ↦ (eq_add_of_sub_eq (huBar_sub x y hs)).trans (add_comm _ _)
  have huBar_zero : ∀ x y : VecN N, endLeft hT.le (uBar x y) =
      T⁻¹ • (y - x + (∫ t in (0 : ℝ)..T, extIcc T h t) - ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        ψ (x + ∫ τ in (0 : ℝ)..s, (extIcc T (uBar x y) τ - extIcc T h τ))) := fun x y ↦ by
    let u := uBar x y; have hsp := huBar_spec x y; rw [isNeumannAuxSolution_def] at hsp
    obtain ⟨_, hc1, hbd, _, _, _, _, _⟩ := hsp
    have hu_t : ∀ t ∈ Set.Icc (0 : ℝ) T, extIcc T u t = endLeft hT.le u + ∫ s in (0 : ℝ)..t,
          ψ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ)) := fun t ht ↦ by
      have hftc := isC1Path_integral_pathDeriv_eq hT hc1 (Set.left_mem_Icc.mpr hT.le) ht ht.1
      rw [extIcc_of_mem hT.le u (Set.left_mem_Icc.mpr hT.le), ← endLeft_def hT.le u] at hftc
      have hcongr : (∫ s in (0 : ℝ)..t, pathDeriv T u s) = ∫ s in (0 : ℝ)..t,
          ψ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le ht.1] at hs; have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          rw [← huBar_phi x y hs', hψϕ (by simpa using hbd s hs')]
      rw [hcongr] at hftc; rw [← hftc]; abel
    have hint_tot : (∫ t in (0 : ℝ)..T, extIcc T u t) =
        ∫ t in (0 : ℝ)..T, (endLeft hT.le u + ∫ s in (0 : ℝ)..t,
          ψ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ))) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht; exact hu_t t ht
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hcont_int_ψ u x 0).intervalIntegrable 0 T)] at hint_tot
    simp only [intervalIntegral.integral_const, sub_zero] at hint_tot
    rw [show u = uBar x y from rfl, huBar_int x y] at hint_tot
    have hsolve : T • endLeft hT.le (uBar x y) =
        y - x + (∫ t in (0 : ℝ)..T, extIcc T h t) - ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          ψ (x + ∫ τ in (0 : ℝ)..s, (extIcc T (uBar x y) τ - extIcc T h τ)) := by
      rw [hint_tot]; abel
    rw [← hsolve, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hT.ne', one_smul]
  have huBar_T : ∀ x y : VecN N, endRight hT.le (uBar x y) =
      T⁻¹ • (y - x + (∫ t in (0 : ℝ)..T, extIcc T h t) + ∫ t in (0 : ℝ)..T, ∫ s in t..T,
        ψ (y + ∫ τ in T..s, (extIcc T (uBar x y) τ - extIcc T h τ))) := fun x y ↦ by
    let u := uBar x y
    let g : ℝ → VecN N := fun s ↦ ψ (y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ))
    have hsp := huBar_spec x y; rw [isNeumannAuxSolution_def] at hsp
    obtain ⟨_, hc1, hbd, _, _, _, _, _⟩ := hsp
    have hy_eq : y = x + ∫ τ in (0 : ℝ)..T, (extIcc T u τ - extIcc T h τ) := by
      rw [integral_extIcc_sub_eq hT u h 0 T, huBar_int x y]; abel
    have hshift : ∀ s : ℝ, x + (∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ)) =
          y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ) := fun s ↦ by
      rw [hy_eq, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_extIcc_sub hT u h 0 T) (intervalIntegrable_extIcc_sub hT u h T s),
        add_assoc]
    have h0_eq : endLeft hT.le u = endRight hT.le u - ∫ s in (0 : ℝ)..T, g s := by
      have hftc := hc1.integral_pathDeriv_eq hT.le
      have hcongr : (∫ s in (0 : ℝ)..T, pathDeriv T u s) = ∫ s in (0 : ℝ)..T, g s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT.le] at hs
        dsimp only [g]; rw [← hshift s, ← huBar_phi x y hs, hψϕ (by simpa using hbd s hs)]
      rw [hcongr] at hftc
      exact (sub_eq_iff_eq_add.mpr ((eq_add_of_sub_eq hftc.symm).trans (add_comm _ _))).symm
    have hint_g : ∀ p q : ℝ, IntervalIntegrable g volume p q := fun p q ↦
      hint_ψ ((continuous_const (y := y)).add (continuous_integral_sub_extIcc hT u h T)) p q
    have hint_out : (∫ t in (0 : ℝ)..T, ∫ s in t..T, g s) =
        T • (∫ s in (0 : ℝ)..T, g s) - ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s := by
      rw [intervalIntegral.integral_congr (a := 0) (b := T) fun t _ ↦ eq_sub_of_add_eq'
            (intervalIntegral.integral_add_adjacent_intervals (hint_g 0 t) (hint_g t T)),
        intervalIntegral.integral_sub intervalIntegrable_const
          ((intervalIntegral.continuous_primitive hint_g 0).intervalIntegrable 0 T)]
      simp [sub_zero]
    have h0_repr := huBar_zero x y
    change endLeft hT.le u = T⁻¹ • ((y - x + ∫ t in (0 : ℝ)..T, extIcc T h t) -
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        ψ (x + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ))) at h0_repr
    simp_rw [hshift] at h0_repr
    change endLeft hT.le u = T⁻¹ • ((y - x + ∫ t in (0 : ℝ)..T, extIcc T h t) -
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s) at h0_repr
    rw [h0_eq] at h0_repr; have h1 := congrArg (fun w : VecN N ↦ T • w) h0_repr
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hT.ne', one_smul, smul_sub] at h1
    have htot := congrArg₂ (· - ·) h1 hint_out
    have hsub_eq : T • endRight hT.le u - ∫ t in (0 : ℝ)..T, ∫ s in t..T, g s =
        y - x + ∫ t in (0 : ℝ)..T, extIcc T h t := by
      calc T • endRight hT.le u - ∫ t in (0 : ℝ)..T, ∫ s in t..T, g s
          = ((T • endRight hT.le u - T • ∫ s in (0 : ℝ)..T, g s) -
              ∫ t in (0 : ℝ)..T, ∫ s in t..T, g s) + T • ∫ s in (0 : ℝ)..T, g s := by abel
        _ = (((y - x + ∫ t in (0 : ℝ)..T, extIcc T h t) -
              ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s) - ((T • ∫ s in (0 : ℝ)..T, g s) -
              ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, g s)) +
            T • ∫ s in (0 : ℝ)..T, g s := congrArg (· + _) htot
        _ = y - x + ∫ t in (0 : ℝ)..T, extIcc T h t := by abel
    have hsolve := eq_add_of_sub_eq hsub_eq
    change T • endRight hT.le (uBar x y) = _ at hsolve
    rw [← hsolve, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hT.ne', one_smul]
  let dblΨ : ℝ → VecN N → PathSpace T N → VecN N := fun a₀ q w ↦
    ∫ t in (0 : ℝ)..T, ∫ s in a₀..t, ψ (q + ∫ τ in a₀..s, (extIcc T w τ - extIcc T h τ))
  have htend_dbl : ∀ {p : ℕ → VecN N} {p₀ : VecN N}, Tendsto p atTop (𝓝 p₀) →
      ∀ {u : ℕ → PathSpace T N} {u₀ : PathSpace T N},
      Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..T, ‖extIcc T (u n - u₀) τ‖) atTop (𝓝 0) →
      ∀ {a₀ : ℝ}, a₀ ∈ Set.Icc (0 : ℝ) T →
      Tendsto (fun n ↦ dblΨ a₀ (p n) (u n)) atTop (𝓝 (dblΨ a₀ p₀ u₀)) :=
    fun {p p₀} hp {u u₀} hu {a₀} ha₀ ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hη_pos : 0 < ε / (T ^ 2 + 1) := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_of_continuous_on_closedBall hψ_cont
        (‖p₀‖ + 1 + T * (‖u₀‖ + ‖h‖)) hη_pos
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp (min (1 / 2) (δ / 2))
        (lt_min (by norm_num) (half_pos hδ_pos))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu (min (1 / 2) (δ / 2))
        (lt_min (by norm_num) (half_pos hδ_pos))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hpn := lt_min_iff.mp (hN₁ n (le_of_max_le_left hn))
      have hun := lt_min_iff.mp (hN₂ n (le_of_max_le_right hn)); rw [dist_eq_norm] at hpn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)] at hun
      let A : VecN N → PathSpace T N → ℝ → VecN N :=
        fun q w s ↦ q + ∫ τ in a₀..s, (extIcc T w τ - extIcc T h τ)
      have harg_diff : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A (p n) (u n) s - A p₀ u₀ s‖ ≤
          ‖p n - p₀‖ + ∫ τ in (0 : ℝ)..T, ‖extIcc T (u n - u₀) τ‖ := fun s hs ↦ by
        have hint_sub : (∫ τ in a₀..s, (extIcc T (u n) τ - extIcc T h τ)) -
            (∫ τ in a₀..s, (extIcc T u₀ τ - extIcc T h τ)) =
            ∫ τ in a₀..s, extIcc T (u n - u₀) τ := by
          rw [← intervalIntegral.integral_sub (intervalIntegrable_extIcc_sub hT (u n) h a₀ s)
            (intervalIntegrable_extIcc_sub hT u₀ h a₀ s),
            intervalIntegral.integral_congr fun τ _ ↦ by
              rw [show extIcc T (u n) τ - extIcc T h τ - (extIcc T u₀ τ - extIcc T h τ) =
                extIcc T (u n) τ - extIcc T u₀ τ by abel, ← extIcc_sub]]
        rw [show A (p n) (u n) s - A p₀ u₀ s =
          (p n - p₀) + ∫ τ in a₀..s, extIcc T (u n - u₀) τ by dsimp [A]; rw [← hint_sub]; abel]
        exact (norm_add_le _ _).trans
          (add_le_add_right (norm_integral_extIcc_le_l1 hT (u n - u₀) ha₀ hs) _)
      have hnorm0 : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A p₀ u₀ s‖ ≤ ‖p₀‖ + T * (‖u₀‖ + ‖h‖) :=
        fun s hs ↦ by
          dsimp [A]; linarith [norm_add_le p₀ (∫ τ in a₀..s, (extIcc T u₀ τ - extIcc T h τ)),
            norm_integral_sub_extIcc_le hT u₀ h ha₀ hs]
      have hmem0 : ∀ s ∈ Set.Icc (0 : ℝ) T,
          A p₀ u₀ s ∈ Metric.closedBall (0 : VecN N) (‖p₀‖ + 1 + T * (‖u₀‖ + ‖h‖)) :=
        fun s hs ↦ by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hnorm0 s hs]
      have hmemn : ∀ s ∈ Set.Icc (0 : ℝ) T,
          A (p n) (u n) s ∈ Metric.closedBall (0 : VecN N) (‖p₀‖ + 1 + T * (‖u₀‖ + ‖h‖)) := by
        intro s hs; rw [Metric.mem_closedBall, dist_zero_right]
        have htri := norm_add_le (A (p n) (u n) s - A p₀ u₀ s) (A p₀ u₀ s)
        rw [sub_add_cancel] at htri; have := harg_diff s hs; have := hnorm0 s hs
        linarith [hpn.1, hun.1]
      dsimp [dblΨ]; rw [dist_eq_norm, ← intervalIntegral.integral_sub
        ((hcont_int_ψ (u n) (p n) a₀).intervalIntegrable 0 T)
        ((hcont_int_ψ u₀ p₀ a₀).intervalIntegrable 0 T)]
      have hint := norm_integral_const_bound
        (f := fun t ↦ (∫ s in a₀..t, ψ (A (p n) (u n) s)) - ∫ s in a₀..t, ψ (A p₀ u₀ s))
        (by positivity : 0 ≤ T * (ε / (T ^ 2 + 1)))
        (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le) fun t ht ↦ by
          rw [Set.uIoc_of_le hT.le] at ht
          rw [← intervalIntegral.integral_sub
            (f := fun s ↦ ψ (A (p n) (u n) s)) (g := fun s ↦ ψ (A p₀ u₀ s))
            (hint_ψ ((continuous_const (y := p n)).add
              (continuous_integral_sub_extIcc hT (u n) h a₀)) a₀ t)
            (hint_ψ ((continuous_const (y := p₀)).add
              (continuous_integral_sub_extIcc hT u₀ h a₀)) a₀ t)]
          exact norm_integral_const_bound hη_pos.le ha₀ ⟨ht.1.le, ht.2⟩ fun s hs ↦ by
            have hs' := Set.uIcc_subset_Icc ha₀ ⟨ht.1.le, ht.2⟩ (Set.Ioc_subset_Icc_self hs)
            exact (hδ _ (hmemn s hs') _ (hmem0 s hs')
              (lt_of_le_of_lt (harg_diff s hs') (by linarith [hpn.2, hun.2]))).le
      exact hint.trans_lt
        (by nlinarith [hη_pos, mul_div_cancel₀ ε (show T ^ 2 + 1 ≠ 0 by positivity)])
  have huBar_cont : Continuous fun z : EndpointSpace N ↦
      endpointTrace hT.le (uBar z.ofLp.1 z.ofLp.2) := by
    rw [continuous_iff_seqContinuous]; intro zs z₀ hzs
    let x : ℕ → VecN N := fun n ↦ (zs n).ofLp.1; let y : ℕ → VecN N := fun n ↦ (zs n).ofLp.2
    let x₀ : VecN N := z₀.ofLp.1; let y₀ : VecN N := z₀.ofLp.2
    have hx_tend := ((WithLp.continuous_fst 2 (VecN N) (VecN N)).continuousAt.tendsto).comp hzs
    have hy_tend := ((WithLp.continuous_snd 2 (VecN N) (VecN N)).continuousAt.tendsto).comp hzs
    let u : ℕ → PathSpace T N := fun n ↦ uBar (x n) (y n); let u₀ : PathSpace T N := uBar x₀ y₀
    have h_end_bound : ∀ n : ℕ, ‖endLeft hT.le (u n)‖ ≤
        T⁻¹ * (‖y n - x n‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) ∧
        ‖endRight hT.le (u n)‖ ≤
        T⁻¹ * (‖y n - x n‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) := fun n ↦ by
      refine ⟨?_, ?_⟩
      · rw [huBar_zero (x n) (y n), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
        have := norm_sub_le (y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t)
          (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
            ψ (x n + ∫ τ in (0 : ℝ)..s, (extIcc T (u n) τ - extIcc T h τ)))
        have := norm_add_le (y n - x n) (∫ t in (0 : ℝ)..T, extIcc T h t)
        have := hnorm_dbl (Set.left_mem_Icc.mpr hT.le)
          (fun s ↦ x n + ∫ τ in (0 : ℝ)..s, (extIcc T (u n) τ - extIcc T h τ))
        linarith
      · rw [huBar_T (x n) (y n), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
        have := norm_add_le (y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t)
          (∫ t in (0 : ℝ)..T, ∫ s in t..T,
            ψ (y n + ∫ τ in T..s, (extIcc T (u n) τ - extIcc T h τ)))
        have := norm_add_le (y n - x n) (∫ t in (0 : ℝ)..T, extIcc T h t)
        have := hnorm_dbl (Set.right_mem_Icc.mpr hT.le)
          (fun s ↦ y n + ∫ τ in T..s, (extIcc T (u n) τ - extIcc T h τ))
        rw [hint_dbl_t_T, norm_neg] at *; linarith
    have hl2_le : ∀ n : ℕ, l2NormSq T (u n - u₀) ≤
        ⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ -
          ⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ := fun n ↦ by
      have hsp_n := huBar_spec (x n) (y n); have hsp_0 := huBar_spec x₀ y₀
      rw [isNeumannAuxSolution_def] at hsp_n hsp_0
      obtain ⟨_, hcn, hbdn, hdn, hcdn, heqn, hx0n, hyTn⟩ := hsp_n
      obtain ⟨_, hc0, hbd0, hd0, hcd0, heq0, hx00, hyT0⟩ := hsp_0
      have hle := aux_ode_l2_le hT hϕ_mono hcn hbdn hdn hcdn heqn hc0 hbd0 hd0 hcd0 heq0
      rwa [hyTn, hyT0, hx0n, hx00] at hle
    have hl2_tend : Tendsto (fun n ↦ l2NormSq T (u n - u₀)) atTop (𝓝 0) := by
      obtain ⟨Mxy, hMxy_nonneg, hxy_bd⟩ := exists_norm_le_of_tendsto (hy_tend.sub hx_tend)
      let Mu : ℝ := T⁻¹ * (Mxy + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) +
        ‖endLeft hT.le u₀‖ + ‖endRight hT.le u₀‖
      have hMu_pos : 0 < Mu := by dsimp [Mu]; positivity
      have hrhs_tend : Tendsto (fun n ↦ ⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ -
            ⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hεMu : 0 < ε / (2 * Mu) := div_pos hε (by positivity)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy_tend _ hεMu
        obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hx_tend _ hεMu
        refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
        have hy_lt : ‖y n - y₀‖ < ε / (2 * Mu) := by
          have h1 := hN₂ n (le_of_max_le_left hn); rwa [dist_eq_norm] at h1
        have hx_lt : ‖x n - x₀‖ < ε / (2 * Mu) := by
          have h1 := hN₃ n (le_of_max_le_right hn); rwa [dist_eq_norm] at h1
        have hxy_n : ‖y n - x n‖ ≤ Mxy := hxy_bd n
        have hbd_step : T⁻¹ * (‖y n - x n‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) ≤
            T⁻¹ * (Mxy + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hT.le)
        have hdiffT : ‖endRight hT.le (u n) - endRight hT.le u₀‖ ≤ Mu := by
          have := norm_sub_le (endRight hT.le (u n)) (endRight hT.le u₀)
          have := (h_end_bound n).2; have := norm_nonneg (endLeft hT.le u₀)
          dsimp only [Mu]; linarith
        have hdiff0 : ‖endLeft hT.le (u n) - endLeft hT.le u₀‖ ≤ Mu := by
          have := norm_sub_le (endLeft hT.le (u n)) (endLeft hT.le u₀)
          have := (h_end_bound n).1; have := norm_nonneg (endRight hT.le u₀)
          dsimp only [Mu]; linarith
        have ht1 := ((abs_real_inner_le_norm (y n - y₀)
          (endRight hT.le (u n) - endRight hT.le u₀)).trans
          (mul_le_mul_of_nonneg_left hdiffT (norm_nonneg _))).trans_lt
          (mul_lt_mul_of_pos_right hy_lt hMu_pos)
        have ht2 := ((abs_real_inner_le_norm (x n - x₀)
          (endLeft hT.le (u n) - endLeft hT.le u₀)).trans
          (mul_le_mul_of_nonneg_left hdiff0 (norm_nonneg _))).trans_lt
          (mul_lt_mul_of_pos_right hx_lt hMu_pos)
        calc |⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ -
              ⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ|
            ≤ |⟪y n - y₀, endRight hT.le (u n) - endRight hT.le u₀⟫_ℝ| +
                |⟪x n - x₀, endLeft hT.le (u n) - endLeft hT.le u₀⟫_ℝ| := abs_sub _ _
          _ < (ε / (2 * Mu)) * Mu + (ε / (2 * Mu)) * Mu := add_lt_add ht1 ht2
          _ = ε := by field_simp [hMu_pos.ne']; ring
      exact squeeze_zero (fun n ↦ l2NormSq_nonneg hT.le _) hl2_le hrhs_tend
    have hl1_tend : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖extIcc T (u n - u₀) t‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _)
        (fun n ↦ norm_integral_le_sqrt_mul_l2NormSq hT (u n - u₀)) ?_
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hl2_tend
      rw [Real.sqrt_zero] at hsqrt; simpa using tendsto_const_nhds.mul hsqrt
    have h0_tend : Tendsto (fun n ↦ endLeft hT.le (u n)) atTop (𝓝 (endLeft hT.le u₀)) := by
      have hlim := (tendsto_const_nhds (x := T⁻¹)).smul
        (((hy_tend.sub hx_tend).add
          (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, extIcc T h t))).sub
          (htend_dbl hx_tend hl1_tend (Set.left_mem_Icc.mpr hT.le)))
      change Tendsto (fun n ↦ T⁻¹ • ((y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t) -
          dblΨ 0 (x n) (u n))) atTop
        (𝓝 (T⁻¹ • ((y₀ - x₀ + ∫ t in (0 : ℝ)..T, extIcc T h t) - dblΨ 0 x₀ u₀))) at hlim
      rw [show T⁻¹ • ((y₀ - x₀ + ∫ t in (0 : ℝ)..T, extIcc T h t) - dblΨ 0 x₀ u₀) =
        endLeft hT.le u₀ from (huBar_zero x₀ y₀).symm] at hlim
      exact hlim.congr' (Filter.Eventually.of_forall fun n ↦ (huBar_zero (x n) (y n)).symm)
    have hT_tend : Tendsto (fun n ↦ endRight hT.le (u n)) atTop (𝓝 (endRight hT.le u₀)) := by
      have hlim := (tendsto_const_nhds (x := T⁻¹)).smul
        (((hy_tend.sub hx_tend).add
          (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..T, extIcc T h t))).sub
          (htend_dbl hy_tend hl1_tend (Set.right_mem_Icc.mpr hT.le)))
      change Tendsto (fun n ↦ T⁻¹ • ((y n - x n + ∫ t in (0 : ℝ)..T, extIcc T h t) -
          dblΨ T (y n) (u n))) atTop
        (𝓝 (T⁻¹ • ((y₀ - x₀ + ∫ t in (0 : ℝ)..T, extIcc T h t) - dblΨ T y₀ u₀))) at hlim
      have hrew : ∀ x' y' : VecN N, T⁻¹ • ((y' - x' + ∫ t in (0 : ℝ)..T, extIcc T h t) -
            dblΨ T y' (uBar x' y')) = endRight hT.le (uBar x' y') := fun x' y' ↦ by
        dsimp only [dblΨ]; rw [huBar_T x' y', hint_dbl_t_T]; module
      rw [hrew x₀ y₀] at hlim
      exact hlim.congr' (Filter.Eventually.of_forall fun n ↦ hrew (x n) (y n))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (VecN N)
      (VecN N)).symm.continuous.continuousAt.tendsto).comp (h0_tend.prodMk_nhds hT_tend)
  let uDir : ∀ (x y : VecN N), ‖y - x‖ < T * a → PathSpace T N :=
    fun x y hyx ↦ (hdir x y hyx).choose
  have huDir_spec : ∀ {x y : VecN N} (hyx : ‖y - x‖ < T * a),
      IsDirichletAuxSolution T a ϕ h x y (uDir x y hyx) := fun hyx ↦ (hdir _ _ hyx).choose_spec
  let θ : EndpointSpace N → Set (EndpointSpace N) := fun z ↦
    {w | ∃ hz : z ∈ openStrip N (T * a),
      let u := uDir z.ofLp.1 z.ofLp.2 (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz);
      w = endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T))}
  have hθ_dom : MonotoneOperator.effectiveDomain θ = openStrip N (T * a) := by
    ext z; simp only [MonotoneOperator.mem_effectiveDomain_iff, Set.Nonempty, θ, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩
  have hθ_mm : MonotoneOperator.IsMaximalMonotone θ := by
    have hmono : MonotoneOperator.IsSetMonotone θ := by
      rintro z₁ z₂ w₁ w₂ ⟨hz₁, rfl⟩ ⟨hz₂, rfl⟩
      let u₁ := uDir z₁.ofLp.1 z₁.ofLp.2
        (norm_sub_rev z₁.ofLp.2 z₁.ofLp.1 ▸ mem_openStrip_iff.mp hz₁)
      let u₂ := uDir z₂.ofLp.1 z₂.ofLp.2
        (norm_sub_rev z₂.ofLp.2 z₂.ofLp.1 ▸ mem_openStrip_iff.mp hz₂)
      have hsp₁ := huDir_spec (norm_sub_rev z₁.ofLp.2 z₁.ofLp.1 ▸ mem_openStrip_iff.mp hz₁)
      have hsp₂ := huDir_spec (norm_sub_rev z₂.ofLp.2 z₂.ofLp.1 ▸ mem_openStrip_iff.mp hz₂)
      rw [isDirichletAuxSolution_def] at hsp₁ hsp₂
      obtain ⟨_, hc₁, hb₁, hd₁, hcd₁, heq₁, hx₁, hy₁⟩ := hsp₁
      obtain ⟨_, hc₂, hb₂, hd₂, hcd₂, heq₂, hx₂, hy₂⟩ := hsp₂
      have hle := aux_ode_l2_le hT hϕ_mono hc₁ hb₁ hd₁ hcd₁ heq₁ hc₂ hb₂ hd₂ hcd₂ heq₂
      rw [hx₁, hx₂, hy₁, hy₂] at hle
      have hz_eq : z₁ - z₂ = endpointPair (z₁.ofLp.1 - z₂.ofLp.1) (z₁.ofLp.2 - z₂.ofLp.2) := rfl
      rw [hz_eq, ← endpointPair_sub, inner_endpointPair,
        real_inner_comm _ (z₁.ofLp.1 - z₂.ofLp.1), real_inner_comm _ (z₁.ofLp.2 - z₂.ofLp.2),
        show -ϕ (pathDeriv T u₁ 0) - -ϕ (pathDeriv T u₂ 0) =
          -(ϕ (pathDeriv T u₁ 0) - ϕ (pathDeriv T u₂ 0)) by abel, inner_neg_left]
      linarith [l2NormSq_nonneg hT.le (u₁ - u₂)]
    refine hmono.isMaximalMonotone_of_surjective_id_add fun w₀ ↦ ?_
    let ξ : VecN N := w₀.ofLp.1; let η : VecN N := w₀.ofLp.2
    let Λ : EndpointSpace N → EndpointSpace N := fun z ↦
      endpointTrace hT.le (uBar (z.ofLp.1 - ξ) (η - z.ofLp.2))
    have hΛ_cont : Continuous Λ := huBar_cont.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (VecN N) (VecN N)).symm.continuous.comp
          (((WithLp.continuous_fst 2 (VecN N) (VecN N)).sub continuous_const).prodMk
            (continuous_const.sub (WithLp.continuous_snd 2 (VecN N) (VecN N)))))
    have hΛ_comp : ∀ s : Set (EndpointSpace N), Bornology.IsBounded s →
        IsCompact (closure (Λ '' s)) := fun s hs ↦ by
      obtain ⟨R, hR⟩ := hs.subset_closedBall 0
      exact ((isCompact_closedBall (0 : EndpointSpace N) R).image hΛ_cont).of_isClosed_subset
        isClosed_closure (closure_minimal (Set.image_mono hR)
          ((isCompact_closedBall (0 : EndpointSpace N) R).image hΛ_cont).isClosed)
    let Qbar : ℝ := T⁻¹ * (‖ξ‖ + ‖η‖ + ‖∫ t in (0 : ℝ)..T, extIcc T h t‖ + T * (a * T))
    have hQbar_nonneg : 0 ≤ Qbar := by dsimp [Qbar]; positivity
    have hΛ_bd : Bornology.IsBounded {z | ∃ μ ∈ Set.Ioo (0 : ℝ) 1, z = μ • Λ z} := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : EndpointSpace N)]; refine ⟨4 * Qbar, ?_⟩
      rintro z ⟨μ, ⟨hμ_pos, hμ_lt⟩, hμz⟩; rw [Metric.mem_closedBall, dist_zero_right]
      let x : VecN N := z.ofLp.1; let y : VecN N := z.ofLp.2; let u := uBar (x - ξ) (η - y)
      let I₁ : VecN N := ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        ψ (x - ξ + ∫ τ in (0 : ℝ)..s, (extIcc T u τ - extIcc T h τ))
      let I₂ : VecN N := ∫ t in (0 : ℝ)..T, ∫ s in t..T,
        ψ (η - y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ))
      let Q₁ : VecN N := T⁻¹ • (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) - I₁)
      let Q₂ : VecN N := T⁻¹ • (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) + I₂)
      have hI₁_le : ‖I₁‖ ≤ T * (a * T) := hnorm_dbl (Set.left_mem_Icc.mpr hT.le) _
      have hI₂_le : ‖I₂‖ ≤ T * (a * T) := by
        rw [show I₂ = -(∫ t in (0 : ℝ)..T, ∫ s in T..t,
            ψ (η - y + ∫ τ in T..s, (extIcc T u τ - extIcc T h τ))) from hint_dbl_t_T _, norm_neg]
        exact hnorm_dbl (Set.right_mem_Icc.mpr hT.le) _
      have hQ_le : ‖Q₁‖ ≤ Qbar ∧ ‖Q₂‖ ≤ Qbar := by
        refine ⟨?_, ?_⟩ <;>
        · dsimp [Q₁, Q₂, Qbar]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
          have := norm_sub_le (ξ + η + ∫ t in (0 : ℝ)..T, extIcc T h t) I₁
          have := norm_add_le (ξ + η + ∫ t in (0 : ℝ)..T, extIcc T h t) I₂
          have := norm_add_le (ξ + η) (∫ t in (0 : ℝ)..T, extIcc T h t); have := norm_add_le ξ η
          linarith
      have hsys1 : (μ⁻¹ + T⁻¹) • x + T⁻¹ • y = Q₁ := by
        have h1 : μ⁻¹ • x = endLeft hT.le u := by
          dsimp only [x]; rw [congrArg (fun p : EndpointSpace N ↦ p.ofLp.1) hμz, WithLp.ofLp_smul,
            Prod.smul_fst, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hμ_pos.ne', one_smul]; rfl
        rw [add_smul, h1, show u = uBar (x - ξ) (η - y) from rfl, huBar_zero (x - ξ) (η - y)]
        dsimp [Q₁, I₁, u]; rw [show (η - y) - (x - ξ) + (∫ t in (0 : ℝ)..T, extIcc T h t) - I₁ =
          (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) - I₁) - (x + y) by abel,
          smul_sub, smul_add]; module
      have hsys2 : T⁻¹ • x + (μ⁻¹ + T⁻¹) • y = Q₂ := by
        have h2 : μ⁻¹ • y = endRight hT.le u := by
          dsimp only [y]; rw [congrArg (fun p : EndpointSpace N ↦ p.ofLp.2) hμz, WithLp.ofLp_smul,
            Prod.smul_snd, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hμ_pos.ne', one_smul]; rfl
        rw [add_smul, h2, show u = uBar (x - ξ) (η - y) from rfl, huBar_T (x - ξ) (η - y)]
        dsimp [Q₂, I₂, u]; rw [show (η - y) - (x - ξ) + (∫ t in (0 : ℝ)..T, extIcc T h t) + I₂ =
          (ξ + η + (∫ t in (0 : ℝ)..T, extIcc T h t) + I₂) - (x + y) by abel,
          smul_sub, smul_add]; module
      have hsum_le : ‖x + y‖ ≤ 2 * Qbar := by
        have h1 := congrArg norm (congrArg₂ (· + ·) hsys1 hsys2)
        rw [show ((μ⁻¹ + T⁻¹) • x + T⁻¹ • y) + (T⁻¹ • x + (μ⁻¹ + T⁻¹) • y) =
          (μ⁻¹ + 2 * T⁻¹) • (x + y) by module, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith [(one_lt_inv₀ hμ_pos).mpr hμ_lt, inv_nonneg.mpr hT.le] :
            1 ≤ μ⁻¹ + 2 * T⁻¹) (norm_nonneg (x + y))
        have := norm_add_le Q₁ Q₂; linarith [hQ_le.1, hQ_le.2]
      have hdiff_le : ‖x - y‖ ≤ 2 * Qbar := by
        have h1 := congrArg norm (congrArg₂ (· - ·) hsys1 hsys2)
        rw [show ((μ⁻¹ + T⁻¹) • x + T⁻¹ • y) - (T⁻¹ • x + (μ⁻¹ + T⁻¹) • y) =
          μ⁻¹ • (x - y) by module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)] at h1
        have h2 := mul_le_mul_of_nonneg_right
          ((one_lt_inv₀ hμ_pos).mpr hμ_lt).le (norm_nonneg (x - y))
        have := norm_sub_le Q₁ Q₂; linarith [hQ_le.1, hQ_le.2]
      have hx_le : ‖x‖ ≤ 2 * Qbar := by
        have h1 := congrArg norm (show (2 : ℝ) • x = (x + y) + (x - y) by rw [two_smul]; abel)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
        have := norm_add_le (x + y) (x - y); linarith
      have hy_le : ‖y‖ ≤ 2 * Qbar := by
        have h1 := congrArg norm (show (2 : ℝ) • y = (x + y) - (x - y) by rw [two_smul]; abel)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
        have := norm_sub_le (x + y) (x - y); linarith
      have hznorm : ‖z‖ ≤ ‖x‖ + ‖y‖ := by
        rw [← endpointPair_eta z]; refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
        rw [← sq, norm_endpointPair_sq]; nlinarith [norm_nonneg x, norm_nonneg y]
      linarith
    obtain ⟨z, hz_fix⟩ := TauCeti.schaeferFixedPoint hΛ_cont hΛ_comp hΛ_bd
    let x : VecN N := z.ofLp.1; let y : VecN N := z.ofLp.2; let u := uBar (x - ξ) (η - y)
    have hneu_spec := huBar_spec (x - ξ) (η - y); rw [isNeumannAuxSolution_def] at hneu_spec
    obtain ⟨_, hc1, hbd, hd, hcd, heq, hϕ0, hϕT⟩ := hneu_spec
    have hdir_sol : IsDirichletAuxSolution T a ϕ h x y u := by
      rw [isDirichletAuxSolution_def]
      exact ⟨hT, hc1, hbd, hd, hcd, heq, congrArg (fun p : EndpointSpace N ↦ p.ofLp.1) hz_fix.eq,
        congrArg (fun p : EndpointSpace N ↦ p.ofLp.2) hz_fix.eq⟩
    have hz_strip : z ∈ openStrip N (T * a) := by
      rw [mem_openStrip_iff, norm_sub_rev]; rw [isDirichletAuxSolution_def] at hdir_sol
      obtain ⟨_, hc1', hbd', _, _, _, hx', hy'⟩ := hdir_sol
      change ‖y - x‖ < T * a; rw [← hx', ← hy']; exact norm_endRight_sub_endLeft_lt hT hc1' hbd'
    have hu_eq : uDir z.ofLp.1 z.ofLp.2
        (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz_strip) = u :=
      prop_2_3_dirichlet_unique hϕ_mono
        (huDir_spec (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz_strip)) hdir_sol
    refine ⟨z, hz_strip, ?_⟩; rw [hu_eq]; dsimp [u]; rw [hϕ0, hϕT]
    conv_lhs => rw [← endpointPair_eta w₀, ← endpointPair_eta z]
    rw [← endpointPair_sub, endpointPair_inj]; exact ⟨(neg_sub x ξ).symm, rfl⟩
  have hθ_coerc : MonotoneOperator.IsSetCoercive θ := by
    rw [MonotoneOperator.isSetCoercive_iff]; intro M
    let C₀ : ℝ := T * (‖ϕ 0‖ * a)
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg hT.le (mul_nonneg (norm_nonneg _) ha.le)
    let M' : ℝ := max M 0 + C₀; have hM'_nn : 0 ≤ M' := add_nonneg (le_max_right M 0) hC₀_nn
    let R₀ : ℝ := Real.sqrt 2 * (2 * T * a + ‖h‖ + (2 * Real.sqrt 2 * M') / T + 1)
    refine ⟨max R₀ 1, fun z w hw hzR ↦ ?_⟩; obtain ⟨hz, rfl⟩ := hw
    let u := uDir z.ofLp.1 z.ofLp.2 (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz)
    have hsp := huDir_spec (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz)
    rw [isDirichletAuxSolution_def] at hsp
    obtain ⟨_, hc1, hbd, hd, hcd, heq, hx0, hyT⟩ := hsp
    have h0_dw : ∀ t ∈ Set.Icc (0 : ℝ) T,
        derivWithin (fun _ : ℝ ↦ (0 : VecN N)) (Set.Icc 0 T) t = 0 :=
      fun t ht ↦ (hasDerivWithinAt_const t (Set.Icc 0 T) (0 : VecN N)).derivWithin
        (uniqueDiffOn_Icc hT t ht)
    have hibp := integral_inner_derivWithin_sub_add_pathDeriv hT hd hcd
      (differentiableOn_const (0 : VecN N)) (continuousOn_const.congr fun t ht ↦ h0_dw t ht) hc1
    simp only [Function.comp_apply, sub_zero] at hibp
    have hcongr0 : (∫ x in (0 : ℝ)..T,
        ⟪derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) x -
          derivWithin (fun _ : ℝ ↦ (0 : VecN N)) (Set.Icc 0 T) x, extIcc T u x⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, ⟪derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t, extIcc T u t⟫_ℝ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht; rw [h0_dw t ht, sub_zero]
    rw [hcongr0] at hibp
    have hfirst : (∫ t in (0 : ℝ)..T,
        ⟪derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t, extIcc T u t⟫_ℝ) =
        l2NormSq T u - ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ := by
      rw [l2NormSq_def]; symm
      rw [← intervalIntegral.integral_sub
        (f := fun t ↦ ‖extIcc T u t‖ ^ 2) (g := fun t ↦ ⟪extIcc T h t, extIcc T u t⟫_ℝ)
        (((continuous_extIcc hT.le u).norm.pow 2).intervalIntegrable 0 T)
        (((continuous_extIcc hT.le h).inner (continuous_extIcc hT.le u)).intervalIntegrable 0 T)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht; have e' := heq t ht
      rw [show derivWithin (ϕ ∘ pathDeriv T u) (Set.Icc 0 T) t = extIcc T u t - extIcc T h t by
        rw [← e']; abel, inner_sub_left, real_inner_self_eq_norm_sq]
    have hmid_ge : -C₀ ≤ ∫ t in (0 : ℝ)..T, ⟪ϕ (pathDeriv T u t), pathDeriv T u t⟫_ℝ := by
      have hint := intervalIntegral.integral_mono_on (μ := volume) hT.le
        intervalIntegrable_const ((hd.continuousOn.inner hc1.2).intervalIntegrable_of_Icc hT.le)
        (f := fun _ ↦ -(‖ϕ 0‖ * a)) fun t ht ↦ by
          change -(‖ϕ 0‖ * a) ≤ ⟪ϕ (pathDeriv T u t), pathDeriv T u t⟫_ℝ
          have hu_ball : pathDeriv T u t ∈ Metric.ball (0 : VecN N) a := by
            rw [Metric.mem_ball, dist_zero_right]; exact hbd t ht
          have h0m := hϕ_mono hu_ball (Metric.mem_ball_self ha)
          rw [sub_zero, inner_sub_left] at h0m
          have hcs := neg_le_of_abs_le ((abs_real_inner_le_norm (ϕ 0) (pathDeriv T u t)).trans
            (mul_le_mul_of_nonneg_left (hbd t ht).le (norm_nonneg (ϕ 0))))
          linarith
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg] at hint
      exact hint
    have hinner_zw : ⟪z, endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T))⟫_ℝ =
        ⟪ϕ (pathDeriv T u T), endRight hT.le u⟫_ℝ -
          ⟪ϕ (pathDeriv T u 0), endLeft hT.le u⟫_ℝ := by
      rw [← endpointPair_eta z, inner_endpointPair, hx0, hyT, inner_neg_right,
        real_inner_comm z.ofLp.1, real_inner_comm z.ofLp.2]; ring
    have hh_bound : (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ) ≤
        ‖h‖ * Real.sqrt T * Real.sqrt (l2NormSq T u) := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hT.le
        (((continuous_extIcc hT.le h).inner (continuous_extIcc hT.le u)).intervalIntegrable 0 T)
        (((continuous_const : Continuous fun _ : ℝ ↦ ‖h‖).mul
          (continuous_extIcc hT.le u).norm).intervalIntegrable 0 T)
        fun t _ ↦ (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_extIcc_le_norm hT.le h t) (norm_nonneg _))
      simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (norm_integral_le_sqrt_mul_l2NormSq hT u) (norm_nonneg h)
      linarith [show ‖h‖ * (Real.sqrt T * Real.sqrt (l2NormSq T u)) =
        ‖h‖ * Real.sqrt T * Real.sqrt (l2NormSq T u) by ring]
    let L : ℝ := Real.sqrt (l2NormSq T u); have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
    have hL_sq : L ^ 2 = l2NormSq T u := Real.sq_sqrt (l2NormSq_nonneg hT.le u)
    have hzw_ge : L ^ 2 - ‖h‖ * Real.sqrt T * L - C₀ ≤
        ⟪z, endpointPair (-ϕ (pathDeriv T u 0)) (ϕ (pathDeriv T u T))⟫_ℝ := by
      change (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ) ≤ ‖h‖ * Real.sqrt T * L at hh_bound
      rw [← hL_sq] at hfirst; linarith
    have h0_le : ‖z.ofLp.1‖ ≤ (Real.sqrt T)⁻¹ * L + T * a := by
      rw [← hx0, endLeft_def, ← extIcc_of_mem hT.le u (Set.left_mem_Icc.mpr hT.le)]
      exact remark_2_7_w1infty_bound hT hc1 (fun t ht ↦ (hbd t ht).le) (Set.left_mem_Icc.mpr hT.le)
    have hT_le : ‖z.ofLp.2‖ ≤ (Real.sqrt T)⁻¹ * L + T * a := by
      rw [← hyT, endRight_def, ← extIcc_of_mem hT.le u (Set.right_mem_Icc.mpr hT.le)]
      exact remark_2_7_w1infty_bound hT hc1 (fun t ht ↦ (hbd t ht).le) (Set.right_mem_Icc.mpr hT.le)
    have hrhs_nn : 0 ≤ Real.sqrt 2 * ((Real.sqrt T)⁻¹ * L + T * a) :=
      mul_nonneg (Real.sqrt_nonneg 2)
        (add_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg T)) hL_nonneg)
          (mul_nonneg hT.le ha.le))
    have hznorm : ‖z‖ ≤ Real.sqrt 2 * ((Real.sqrt T)⁻¹ * L + T * a) := by
      rw [← endpointPair_eta z]; refine nonneg_le_nonneg_of_sq_le_sq hrhs_nn ?_
      rw [← sq, ← sq, norm_endpointPair_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [norm_nonneg z.ofLp.1, norm_nonneg z.ofLp.2]
    have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hz_ge_R0 : R₀ ≤ ‖z‖ := (le_max_left R₀ 1).trans hzR
    have hz_ge_1 : 1 ≤ ‖z‖ := (le_max_right R₀ 1).trans hzR
    have hL_ge : Real.sqrt T * ((Real.sqrt 2)⁻¹ * ‖z‖ - T * a) ≤ L := by
      have h1 : (Real.sqrt 2)⁻¹ * ‖z‖ ≤ (Real.sqrt T)⁻¹ * L + T * a :=
        (inv_mul_le_iff₀ hsqrt2_pos).mpr hznorm
      have h2 := mul_le_mul_of_nonneg_left
        (by linarith : (Real.sqrt 2)⁻¹ * ‖z‖ - T * a ≤ (Real.sqrt T)⁻¹ * L) hsqrtT_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsqrtT_pos.ne', one_mul] at h2
    have hL_lin : Real.sqrt T * (Real.sqrt 2)⁻¹ * (‖z‖ / 2) ≤ L := by
      have hdiv_nn : 0 ≤ 2 * Real.sqrt 2 * M' / T := div_nonneg (by positivity) hT.le
      have hmul : 2 * (Real.sqrt 2 * (T * a)) ≤ R₀ := by
        dsimp only [R₀]; rw [show 2 * (Real.sqrt 2 * (T * a)) = Real.sqrt 2 * (2 * T * a) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg h]) hsqrt2_pos.le
      have h1 : T * a ≤ (Real.sqrt 2)⁻¹ * (‖z‖ / 2) := by rw [le_inv_mul_iff₀ hsqrt2_pos]; linarith
      have hhalf : (Real.sqrt 2)⁻¹ * ‖z‖ = 2 * ((Real.sqrt 2)⁻¹ * (‖z‖ / 2)) := by ring
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (by linarith) hsqrtT_pos.le).trans hL_ge
    have hL_sub : Real.sqrt T * ((2 * Real.sqrt 2 * M') / T) ≤ L - ‖h‖ * Real.sqrt T := by
      have h1 : ‖h‖ + (2 * Real.sqrt 2 * M') / T ≤ (Real.sqrt 2)⁻¹ * ‖z‖ - T * a := by
        rw [le_sub_iff_add_le, le_inv_mul_iff₀ hsqrt2_pos]
        exact (show Real.sqrt 2 * (‖h‖ + (2 * Real.sqrt 2 * M') / T + T * a) ≤ R₀ from
          mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hT.le ha.le])
            hsqrt2_pos.le).trans hz_ge_R0
      linarith [mul_le_mul_of_nonneg_left h1 hsqrtT_pos.le]
    have hprod : M' * ‖z‖ ≤ L * (L - ‖h‖ * Real.sqrt T) := by
      have h1 := mul_le_mul hL_lin hL_sub (by positivity) hL_nonneg
      have hid : (Real.sqrt T * (Real.sqrt 2)⁻¹ * (‖z‖ / 2)) *
          (Real.sqrt T * ((2 * Real.sqrt 2 * M') / T)) = M' * ‖z‖ := by
        calc (Real.sqrt T * (Real.sqrt 2)⁻¹ * (‖z‖ / 2)) *
                (Real.sqrt T * ((2 * Real.sqrt 2 * M') / T))
            = (Real.sqrt T * Real.sqrt T) * T⁻¹ *
                ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * M' * ‖z‖ := by ring
          _ = T * T⁻¹ * 1 * M' * ‖z‖ := by
              rw [Real.mul_self_sqrt hT.le, inv_mul_cancel₀ hsqrt2_pos.ne']
          _ = M' * ‖z‖ := by rw [mul_inv_cancel₀ hT.ne']; ring
      linarith
    have hMz : M * ‖z‖ + C₀ ≤ M' * ‖z‖ := by
      dsimp only [M']; rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg z))
        (by nlinarith)
    linarith
  let Γ := MonotoneOperator.opAdd γ θ
  have hΓ_mm : MonotoneOperator.IsMaximalMonotone Γ :=
    hγ_mm.opAdd_of_mem_interior hθ_mm
      ⟨0, MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨0, hγ_zero⟩, by
        rw [hθ_dom, (isOpen_openStrip N (T * a)).interior_eq]
        exact zero_mem_openStrip (mul_pos hT ha)⟩
  obtain ⟨z, hz0⟩ := hΓ_mm.zero_mem_range_of_isSetCoercive
    (hθ_coerc.of_monotone_add_zero_mem hγ_mm.isSetMonotone hγ_zero)
  rw [MonotoneOperator.mem_zeroSet_iff] at hz0
  obtain ⟨ζ, hζ, w, ⟨hz_strip, rfl⟩, hsum⟩ := MonotoneOperator.mem_opAdd_iff.mp hz0
  let u := uDir z.ofLp.1 z.ofLp.2 (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz_strip)
  have hsp := huDir_spec (norm_sub_rev z.ofLp.2 z.ofLp.1 ▸ mem_openStrip_iff.mp hz_strip)
  rw [isDirichletAuxSolution_def] at hsp
  obtain ⟨_, hc1, hbd, hd, hcd, heq, hx0, hyT⟩ := hsp
  have hζ_eq : ζ = endpointPair (ϕ (pathDeriv T u 0)) (-ϕ (pathDeriv T u T)) := by
    rw [eq_neg_of_add_eq_zero_left hsum, ← endpointPair_neg, neg_neg]
  have htr_eq : endpointTrace hT.le u = z := by rw [endpointTrace_def, hx0, hyT, endpointPair_eta]
  have hsol : IsAuxSolution T a ϕ h γ u := by
    rw [isAuxSolution_def]; refine ⟨hT, hc1, hbd, hd, hcd, heq, ?_⟩
    rw [htr_eq, ← hζ_eq]; exact hζ
  exact ⟨u, hsol, fun v hv ↦ prop_2_1_unique hϕ_mono hγ_mm.isSetMonotone hv hsol⟩

/-- **Theorem 2.8** (`\label{rpmax}`): under $(H_\Phi)$,
if $\gamma : \mathbb{R}^N \times \mathbb{R}^N \to 2^{\mathbb{R}^N \times \mathbb{R}^N}$ is
maximally monotone with $0 \in \gamma(0)$, then for every $h \in C([0, T]; \mathbb{R}^N)$
($T > 0$), the auxiliary boundary-value problem $[\mathcal{P}_\gamma(h)]$ has a unique
solution. -/
theorem thm_2_8_existsUnique_auxSolution {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T) (h : PathSpace T N)
    {γ : EndpointSpace N → Set (EndpointSpace N)}
    (hγ_mm : MonotoneOperator.IsMaximalMonotone γ) (hγ_zero : (0 : EndpointSpace N) ∈ γ 0) :
    ∃! u, IsAuxSolution T a ϕ h γ u :=
  existsUnique_auxSolution_of_monotone_homeomorph hΦ.1 (phiHomeomorph hΦ) (phiHomeomorph_apply hΦ)
    (monotoneOn_ball_phi hΦ) hT h (fun x y hyx ↦ (prop_2_3_dirichlet_iff hΦ hT h x y).mpr hyx)
    hγ_mm hγ_zero

/-- **Remark 2.9** (Scalar case $N = 1$, `\label{remark3}`, `main.tex` lines 477–478): when
$\phi : (-a, a) \to \mathbb{R}$ is an increasing homeomorphism (without requiring a potential
$\Phi$ or $\phi(0) = 0$) and $\gamma$ is maximally monotone on $\mathbb{R}^1 \times \mathbb{R}^1$
with $0 \in \gamma(0)$, the auxiliary boundary-value problem $[\mathcal{P}_\gamma(h)]$ has a
unique solution for every $h \in C([0, T]; \mathbb{R}^1)$ ($T > 0$). -/
theorem remark_2_9_scalar_existsUnique_auxSolution {T a : ℝ} (ha : 0 < a)
    {ϕ : VecN 1 → VecN 1} (e : Metric.ball (0 : VecN 1) a ≃ₜ VecN 1)
    (he : ∀ y : Metric.ball (0 : VecN 1) a, e y = ϕ y)
    (hϕ_inc : ∀ ⦃u v : VecN 1⦄, u ∈ Metric.ball 0 a → v ∈ Metric.ball 0 a →
      u.ofLp 0 < v.ofLp 0 → (ϕ u).ofLp 0 < (ϕ v).ofLp 0)
    (hT : 0 < T) (h : PathSpace T 1)
    {γ : EndpointSpace 1 → Set (EndpointSpace 1)}
    (hγ_mm : MonotoneOperator.IsMaximalMonotone γ) (hγ_zero : (0 : EndpointSpace 1) ∈ γ 0) :
    ∃! u, IsAuxSolution T a ϕ h γ u :=
  existsUnique_auxSolution_of_monotone_homeomorph ha e he
    (monotoneOn_ball_of_scalar_increasing hϕ_inc) hT h
    (fun x y hyx ↦ ((remark_2_4_scalar_increasing_homeomorph ha e he hϕ_inc hT h x y).1.1).mpr hyx)
    hγ_mm hγ_zero

end Papers.arxiv_2406_09090
