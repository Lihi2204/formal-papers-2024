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

public import Papers.arxiv_2405_12182.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Benchmark ODE/PDE Systems and Analytical Properties

This module formalizes the non-autonomous and autonomous ODE benchmarks, semi-discrete finite
difference PDE systems, structural symmetries, global Lipschitz and regularity bounds, discrete
conservation laws, and exact analytical heat-equation solutions studied in Nearest Neighbors
GParareal (`arXiv:2405.12182`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_12182.hopfNonAutRHS`, `Papers.arxiv_2405_12182.hopfAutRHS`,
  `Papers.arxiv_2405_12182.hopf_autonomous_reduction`,
  `Papers.arxiv_2405_12182.hopf_autonomous_proj`,
  `Papers.arxiv_2405_12182.hopf_radius_sq_hasDerivAt`: Hopf bifurcation lift and radius ODE.
* `Papers.arxiv_2405_12182.thomasLabyrinthRHS`, `Papers.arxiv_2405_12182.cyclicShift3`,
  `Papers.arxiv_2405_12182.thomasLabyrinthRHS_cyclicShift3`,
  `Papers.arxiv_2405_12182.norm_thomasLabyrinthRHS_sub_le`: Thomas labyrinth and Lipschitz bound.
* `Papers.arxiv_2405_12182.fhnOdeRHS`, `Papers.arxiv_2405_12182.rosslerRHS`,
  `Papers.arxiv_2405_12182.brusselatorRHS`,
  `Papers.arxiv_2405_12182.brusselatorRHS_eq_zero_iff`,
  `Papers.arxiv_2405_12182.lorenzRHS`, `Papers.arxiv_2405_12182.lorenzInvolution`,
  `Papers.arxiv_2405_12182.lorenzRHS_lorenzInvolution`,
  `Papers.arxiv_2405_12182.doublePendulumDenom`, `Papers.arxiv_2405_12182.doublePendulumRHS`,
  `Papers.arxiv_2405_12182.one_le_doublePendulumDenom`,
  `Papers.arxiv_2405_12182.doublePendulumRHS_zero`: ODE benchmarks and analytical properties.
* `Papers.arxiv_2405_12182.periodicShiftEquiv`,
  `Papers.arxiv_2405_12182.viscousBurgersSemiDiscreteRHS`,
  `Papers.arxiv_2405_12182.periodic_diffusion_stencil_sum_eq_zero`,
  `Papers.arxiv_2405_12182.viscousBurgersSemiDiscreteRHS_sum_eq_zero`,
  `Papers.arxiv_2405_12182.fhnPdeIndexEquiv`, `Papers.arxiv_2405_12182.discreteLaplacian2D`,
  `Papers.arxiv_2405_12182.fhnPdeSemiDiscreteRHS`: semi-discrete Burgers and 2D FHN PDEs.
* `Papers.arxiv_2405_12182.heatModeSol`, `Papers.arxiv_2405_12182.heatBenchmarkSol`,
  `Papers.arxiv_2405_12182.heatBenchmarkSol_eq_heatModeSol`,
  `Papers.arxiv_2405_12182.hasDerivAt_deriv_heatBenchmarkSol`,
  `Papers.arxiv_2405_12182.hasDerivAt_time_heatBenchmarkSol_eq_spatial_laplacian`: exact 1D heat
  equation solution with homogeneous Dirichlet boundary conditions.

## Source correspondence

`nngpara.tex` and `8_Appendix.tex`
(`arXiv:2405.12182`):
* Section 5.2 (`nngpara.tex:530-539`): Hopf bifurcation lift.
* Section 5.3 (`nngpara.tex:635-650`): Thomas labyrinth.
* Appendix A (`8_Appendix.tex:7-141`): FHN, Rössler, Brusselator, pendulum, Lorenz ODEs.
* Section 5.4 (`nngpara.tex:678-686`): semi-discrete Burgers PDE.
* Section 5.5 and Appendix A (`nngpara.tex:727-732`, `8_Appendix.tex:190-214`): semi-discrete 2D
  FHN PDE.
* Appendix H (`8_Appendix.tex:546-560`): exact 1D heat PDE solution.

See `README.md#formalization-notes` for formalization notes covering other sections.
-/

public section

namespace Papers.arxiv_2405_12182

open Finset

private theorem hasDerivAt_stateSpace_iff {d : ℕ} {u : ℝ → StateSpace d} {u' : StateSpace d}
    {t : ℝ} :
    HasDerivAt u u' t ↔ ∀ i : Fin d, HasDerivAt (fun s ↦ u s i) (u' i) t := by
  constructor
  · intro hu i
    exact (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hu
  · intro hCoord
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hCoord)

/-! ### 1. Non-Linear Hopf Bifurcation and Autonomous Reduction -/

/-- Non-autonomous planar Hopf bifurcation vector field
$(-u_2 + u_1(t / T - u_1^2 - u_2^2),\; u_1 + u_2(t / T - u_1^2 - u_2^2))$. -/
noncomputable def hopfNonAutRHS (T : ℝ) (u : StateSpace 2) (t : ℝ) : StateSpace 2 :=
  WithLp.toLp 2 ![-u 1 + u 0 * (t / T - u 0 ^ 2 - u 1 ^ 2),
    u 0 + u 1 * (t / T - u 0 ^ 2 - u 1 ^ 2)]

theorem hopfNonAutRHS_def (T : ℝ) (u : StateSpace 2) (t : ℝ) :
    hopfNonAutRHS T u t = WithLp.toLp 2 ![-u 1 + u 0 * (t / T - u 0 ^ 2 - u 1 ^ 2),
      u 0 + u 1 * (t / T - u 0 ^ 2 - u 1 ^ 2)] := by rfl

@[simp, grind =] theorem hopfNonAutRHS_apply_zero (T : ℝ) (u : StateSpace 2) (t : ℝ) :
    hopfNonAutRHS T u t 0 = -u 1 + u 0 * (t / T - u 0 ^ 2 - u 1 ^ 2) := by rfl

@[simp, grind =] theorem hopfNonAutRHS_apply_one (T : ℝ) (u : StateSpace 2) (t : ℝ) :
    hopfNonAutRHS T u t 1 = u 0 + u 1 * (t / T - u 0 ^ 2 - u 1 ^ 2) := by rfl

/-- Three-dimensional autonomous lift of the Hopf bifurcation vector field appending time as the
third coordinate $w_3' = 1$. -/
noncomputable def hopfAutRHS (T : ℝ) (w : StateSpace 3) : StateSpace 3 :=
  WithLp.toLp 2 ![-w 1 + w 0 * (w 2 / T - w 0 ^ 2 - w 1 ^ 2),
    w 0 + w 1 * (w 2 / T - w 0 ^ 2 - w 1 ^ 2), 1]

theorem hopfAutRHS_def (T : ℝ) (w : StateSpace 3) :
    hopfAutRHS T w = WithLp.toLp 2 ![-w 1 + w 0 * (w 2 / T - w 0 ^ 2 - w 1 ^ 2),
      w 0 + w 1 * (w 2 / T - w 0 ^ 2 - w 1 ^ 2), 1] := by rfl

@[simp, grind =] theorem hopfAutRHS_apply_zero (T : ℝ) (w : StateSpace 3) :
    hopfAutRHS T w 0 = -w 1 + w 0 * (w 2 / T - w 0 ^ 2 - w 1 ^ 2) := by rfl

@[simp, grind =] theorem hopfAutRHS_apply_one (T : ℝ) (w : StateSpace 3) :
    hopfAutRHS T w 1 = w 0 + w 1 * (w 2 / T - w 0 ^ 2 - w 1 ^ 2) := by rfl

@[simp, grind =] theorem hopfAutRHS_apply_two (T : ℝ) (w : StateSpace 3) :
    hopfAutRHS T w 2 = 1 := by rfl

/-- Exact equivalence between classical solutions of the non-autonomous planar Hopf IVP and
lifted trajectories of the 3D autonomous Hopf IVP. -/
theorem hopf_autonomous_reduction (T t₀ tN : ℝ) (u₀ : StateSpace 2) (u : ℝ → StateSpace 2) :
    IsIVPSolutionOn (hopfNonAutRHS T) t₀ tN u₀ u ↔
      ∃ w : ℝ → StateSpace 3,
        IsIVPSolutionOn (fun x _ ↦ hopfAutRHS T x) t₀ tN (WithLp.toLp 2 ![u₀ 0, u₀ 1, t₀]) w ∧
          ∀ t : ℝ, w t 0 = u t 0 ∧ w t 1 = u t 1 ∧ w t 2 = t := by
  rw [isIVPSolutionOn_iff]
  constructor
  · rintro ⟨hu₀, hDeriv⟩
    refine ⟨fun t ↦ WithLp.toLp 2 ![u t 0, u t 1, t], ?_, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
    rw [isIVPSolutionOn_iff]
    refine ⟨by ext i; fin_cases i <;> simp [hu₀], fun t ht ↦ ?_⟩
    have hu := hasDerivAt_stateSpace_iff.mp (hDeriv t ht)
    refine hasDerivAt_stateSpace_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact hu 0
    · exact hu 1
    · exact hasDerivAt_id' t
  · rintro ⟨w, hw, hEq⟩
    rw [isIVPSolutionOn_iff] at hw
    rcases hw with ⟨hw₀, hwDeriv⟩
    have h0 : (fun s ↦ u s 0) = fun s ↦ w s 0 := funext fun s ↦ ((hEq s).1).symm
    have h1 : (fun s ↦ u s 1) = fun s ↦ w s 1 := funext fun s ↦ ((hEq s).2.1).symm
    refine ⟨?_, fun t ht ↦ ?_⟩
    · ext i; fin_cases i
      · simpa [(hEq t₀).1] using congrArg (fun x : StateSpace 3 ↦ x 0) hw₀
      · simpa [(hEq t₀).2.1] using congrArg (fun x : StateSpace 3 ↦ x 1) hw₀
    · have hw_t := hasDerivAt_stateSpace_iff.mp (hwDeriv t ht)
      rcases hEq t with ⟨hw0t, hw1t, hw2t⟩
      refine hasDerivAt_stateSpace_iff.mpr fun i ↦ ?_
      fin_cases i
      · dsimp; rw [h0]; simpa [hw0t, hw1t, hw2t] using hw_t 0
      · dsimp; rw [h1]; simpa [hw0t, hw1t, hw2t] using hw_t 1

/-- Any classical solution $w$ of the 3D autonomous Hopf IVP initialized at $(u_{0,1}, u_{0,2},
t_0)$ satisfies $w_3(t) = t$ on $[t_0, t_N]$ and projects to a classical solution of the
non-autonomous planar Hopf IVP. -/
theorem hopf_autonomous_proj (T t₀ tN : ℝ) (u₀ : StateSpace 2) {w : ℝ → StateSpace 3}
    (hw : IsIVPSolutionOn (fun x _ ↦ hopfAutRHS T x) t₀ tN
      (WithLp.toLp 2 ![u₀ 0, u₀ 1, t₀]) w) :
    (∀ t ∈ Set.Icc t₀ tN, w t 2 = t) ∧
      IsIVPSolutionOn (hopfNonAutRHS T) t₀ tN u₀ (fun t ↦ WithLp.toLp 2 ![w t 0, w t 1]) := by
  rw [isIVPSolutionOn_iff] at hw
  rcases hw with ⟨hw₀, hwDeriv⟩
  have hw2 : ∀ t ∈ Set.Icc t₀ tN, w t 2 = t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hLt
    · exact congrArg (fun x : StateSpace 3 ↦ x 2) hw₀
    · let g : ℝ → ℝ := (fun s ↦ w s 2) - fun s ↦ s
      have hgDeriv : ∀ s ∈ Set.Icc t₀ t, HasDerivAt g 0 s := by
        intro s hs
        have h2 : HasDerivAt (fun τ ↦ w τ 2) 1 s := by
          simpa using (hasDerivAt_stateSpace_iff.mp (hwDeriv s ⟨hs.1, le_trans hs.2 ht.2⟩)) 2
        simpa only [sub_self] using h2.sub (hasDerivAt_id' s)
      have hCont : ContinuousOn g (Set.Icc t₀ t) :=
        fun s hs ↦ (hgDeriv s hs).continuousAt.continuousWithinAt
      rcases exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hLt hCont
          (fun s hs ↦ hgDeriv s (Set.Ioo_subset_Icc_self hs)) with ⟨_, _, hc⟩
      have hSlopeZero : g t - g t₀ = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hLt.ne')
      have hwt₀ : w t₀ 2 = t₀ := congrArg (fun x : StateSpace 3 ↦ x 2) hw₀
      dsimp [g] at hSlopeZero; linarith
  refine ⟨hw2, ?_⟩
  rw [isIVPSolutionOn_iff]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · ext i; fin_cases i
    · exact congrArg (fun x : StateSpace 3 ↦ x 0) hw₀
    · exact congrArg (fun x : StateSpace 3 ↦ x 1) hw₀
  · have hwt := hasDerivAt_stateSpace_iff.mp (hwDeriv t ht)
    have h2t := hw2 t ht
    refine hasDerivAt_stateSpace_iff.mpr fun i ↦ ?_
    fin_cases i
    · dsimp; simpa [h2t] using hwt 0
    · dsimp; simpa [h2t] using hwt 1

/-- Polar squared-radius evolution $d(u_1^2 + u_2^2)/dt = 2(u_1^2 + u_2^2)(t/T - u_1^2 - u_2^2)$
along any trajectory tangent to `hopfNonAutRHS`. -/
theorem hopf_radius_sq_hasDerivAt {T t : ℝ} {u : ℝ → StateSpace 2}
    (hu : HasDerivAt u (hopfNonAutRHS T (u t) t) t) :
    HasDerivAt (fun s ↦ (u s 0) ^ 2 + (u s 1) ^ 2)
      (2 * ((u t 0) ^ 2 + (u t 1) ^ 2) * (t / T - (u t 0) ^ 2 - (u t 1) ^ 2)) t := by
  have hc := hasDerivAt_stateSpace_iff.mp hu
  convert ((hc 0).pow 2).add ((hc 1).pow 2) using 1
  simp only [hopfNonAutRHS_apply_zero, hopfNonAutRHS_apply_one, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

/-! ### 2. Chaotic and Stiff Benchmark ODE Systems -/

/-- Chaotic Thomas labyrinth vector field
$(b \sin u_2 - a u_1,\; b \sin u_3 - a u_2,\; b \sin u_1 - a u_3)$. -/
noncomputable def thomasLabyrinthRHS (a b : ℝ) (u : StateSpace 3) : StateSpace 3 :=
  WithLp.toLp 2
    ![b * Real.sin (u 1) - a * u 0, b * Real.sin (u 2) - a * u 1, b * Real.sin (u 0) - a * u 2]

theorem thomasLabyrinthRHS_def (a b : ℝ) (u : StateSpace 3) :
    thomasLabyrinthRHS a b u =
      WithLp.toLp 2 ![b * Real.sin (u 1) - a * u 0, b * Real.sin (u 2) - a * u 1,
        b * Real.sin (u 0) - a * u 2] := by rfl

@[simp, grind =] theorem thomasLabyrinthRHS_apply_zero (a b : ℝ) (u : StateSpace 3) :
    thomasLabyrinthRHS a b u 0 = b * Real.sin (u 1) - a * u 0 := by rfl

@[simp, grind =] theorem thomasLabyrinthRHS_apply_one (a b : ℝ) (u : StateSpace 3) :
    thomasLabyrinthRHS a b u 1 = b * Real.sin (u 2) - a * u 1 := by rfl

@[simp, grind =] theorem thomasLabyrinthRHS_apply_two (a b : ℝ) (u : StateSpace 3) :
    thomasLabyrinthRHS a b u 2 = b * Real.sin (u 0) - a * u 2 := by rfl

/-- Cyclic coordinate permutation $(u_1, u_2, u_3) \mapsto (u_2, u_3, u_1)$ on `StateSpace 3`. -/
def cyclicShift3 (u : StateSpace 3) : StateSpace 3 := WithLp.toLp 2 ![u 1, u 2, u 0]

theorem cyclicShift3_def (u : StateSpace 3) : cyclicShift3 u = WithLp.toLp 2 ![u 1, u 2, u 0] := by
  rfl

@[simp, grind =] theorem cyclicShift3_apply_zero (u : StateSpace 3) : cyclicShift3 u 0 = u 1 := by
  rfl

@[simp, grind =] theorem cyclicShift3_apply_one (u : StateSpace 3) : cyclicShift3 u 1 = u 2 := by
  rfl

@[simp, grind =] theorem cyclicShift3_apply_two (u : StateSpace 3) : cyclicShift3 u 2 = u 0 := by
  rfl

/-- Cyclic $\mathbb{Z}_3$-equivariance of the Thomas labyrinth vector field. -/
theorem thomasLabyrinthRHS_cyclicShift3 (a b : ℝ) (u : StateSpace 3) :
    thomasLabyrinthRHS a b (cyclicShift3 u) = cyclicShift3 (thomasLabyrinthRHS a b u) := by
  ext i; fin_cases i <;> rfl

/-- Global Euclidean Lipschitz bound $\|F(u) - F(v)\|_2 \le (|a| + |b|) \|u - v\|_2$ for the
Thomas labyrinth vector field. -/
theorem norm_thomasLabyrinthRHS_sub_le (a b : ℝ) (u v : StateSpace 3) :
    ‖thomasLabyrinthRHS a b u - thomasLabyrinthRHS a b v‖ ≤ (|a| + |b|) * ‖u - v‖ := by
  let s : StateSpace 3 → StateSpace 3 :=
    fun x ↦ WithLp.toLp 2 ![Real.sin (x 1), Real.sin (x 2), Real.sin (x 0)]
  have hDecomp : thomasLabyrinthRHS a b u - thomasLabyrinthRHS a b v =
      b • (s u - s v) - a • (u - v) := by ext i; fin_cases i <;> simp [s] <;> ring
  have hSinNorm : ‖s u - s v‖ ≤ ‖u - v‖ := by
    have hSq : ‖s u - s v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, s]
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (u 0) (v 0)) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (u 1) (v 1)) 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le (u 2) (v 2)) 2
      dsimp; linarith
    nlinarith [norm_nonneg (s u - s v), norm_nonneg (u - v)]
  rw [hDecomp]
  refine le_trans (norm_sub_le _ _) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left hSinNorm (abs_nonneg b)]

/-- Deterministic FitzHugh-Nagumo nerve-axon ODE vector field
$(c(u_1 - u_1^3 / 3 + u_2),\; -(u_1 - a + b u_2) / c)$. -/
noncomputable def fhnOdeRHS (a b c : ℝ) (u : StateSpace 2) : StateSpace 2 :=
  WithLp.toLp 2 ![c * (u 0 - u 0 ^ 3 / 3 + u 1), -(1 / c) * (u 0 - a + b * u 1)]

theorem fhnOdeRHS_def (a b c : ℝ) (u : StateSpace 2) :
    fhnOdeRHS a b c u =
      WithLp.toLp 2 ![c * (u 0 - u 0 ^ 3 / 3 + u 1), -(1 / c) * (u 0 - a + b * u 1)] := by rfl

@[simp, grind =] theorem fhnOdeRHS_apply_zero (a b c : ℝ) (u : StateSpace 2) :
    fhnOdeRHS a b c u 0 = c * (u 0 - u 0 ^ 3 / 3 + u 1) := by rfl

@[simp, grind =] theorem fhnOdeRHS_apply_one (a b c : ℝ) (u : StateSpace 2) :
    fhnOdeRHS a b c u 1 = -(1 / c) * (u 0 - a + b * u 1) := by rfl

/-- Rössler chaotic attractor ODE vector field
$(-u_2 - u_3,\; u_1 + a u_2,\; b + u_3(u_1 - c))$. -/
def rosslerRHS (a b c : ℝ) (u : StateSpace 3) : StateSpace 3 :=
  WithLp.toLp 2 ![-u 1 - u 2, u 0 + a * u 1, b + u 2 * (u 0 - c)]

theorem rosslerRHS_def (a b c : ℝ) (u : StateSpace 3) :
    rosslerRHS a b c u = WithLp.toLp 2 ![-u 1 - u 2, u 0 + a * u 1, b + u 2 * (u 0 - c)] := by rfl

@[simp, grind =] theorem rosslerRHS_apply_zero (a b c : ℝ) (u : StateSpace 3) :
    rosslerRHS a b c u 0 = -u 1 - u 2 := by rfl

@[simp, grind =] theorem rosslerRHS_apply_one (a b c : ℝ) (u : StateSpace 3) :
    rosslerRHS a b c u 1 = u 0 + a * u 1 := by rfl

@[simp, grind =] theorem rosslerRHS_apply_two (a b c : ℝ) (u : StateSpace 3) :
    rosslerRHS a b c u 2 = b + u 2 * (u 0 - c) := by rfl

/-- Brusselator autocatalytic reaction ODE vector field
$(a + u_1^2 u_2 - (b + 1) u_1,\; b u_1 - u_1^2 u_2)$. -/
def brusselatorRHS (a b : ℝ) (u : StateSpace 2) : StateSpace 2 :=
  WithLp.toLp 2 ![a + u 0 ^ 2 * u 1 - (b + 1) * u 0, b * u 0 - u 0 ^ 2 * u 1]

theorem brusselatorRHS_def (a b : ℝ) (u : StateSpace 2) :
    brusselatorRHS a b u =
      WithLp.toLp 2 ![a + u 0 ^ 2 * u 1 - (b + 1) * u 0, b * u 0 - u 0 ^ 2 * u 1] := by rfl

@[simp, grind =] theorem brusselatorRHS_apply_zero (a b : ℝ) (u : StateSpace 2) :
    brusselatorRHS a b u 0 = a + u 0 ^ 2 * u 1 - (b + 1) * u 0 := by rfl

@[simp, grind =] theorem brusselatorRHS_apply_one (a b : ℝ) (u : StateSpace 2) :
    brusselatorRHS a b u 1 = b * u 0 - u 0 ^ 2 * u 1 := by rfl

/-- For $a \ne 0$, the Brusselator system possesses the unique equilibrium $(a, b / a)$. -/
theorem brusselatorRHS_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) (u : StateSpace 2) :
    brusselatorRHS a b u = 0 ↔ u = WithLp.toLp 2 ![a, b / a] := by
  constructor
  · intro hZero
    have h0 : a + u 0 ^ 2 * u 1 - (b + 1) * u 0 = 0 :=
      congrArg (fun x : StateSpace 2 ↦ x 0) hZero
    have h1 : b * u 0 - u 0 ^ 2 * u 1 = 0 := congrArg (fun x : StateSpace 2 ↦ x 1) hZero
    have hu0 : u 0 = a := by linarith
    rw [hu0] at h1
    have hba : b - a * u 1 = 0 :=
      (mul_eq_zero.mp (show a * (b - a * u 1) = 0 by linarith)).resolve_left ha
    have hu1 : u 1 = b / a := (eq_div_iff ha).mpr (by linarith)
    ext i; fin_cases i <;> simp [hu0, hu1]
  · rintro rfl; ext i; fin_cases i <;> (simp; field_simp [ha]; ring)

/-- Lorenz convection ODE vector field
$(\gamma_1(u_2 - u_1),\; \gamma_2 u_1 - u_1 u_3 - u_2,\; u_1 u_2 - \gamma_3 u_3)$. -/
def lorenzRHS (γ₁ γ₂ γ₃ : ℝ) (u : StateSpace 3) : StateSpace 3 :=
  WithLp.toLp 2 ![γ₁ * (u 1 - u 0), γ₂ * u 0 - u 0 * u 2 - u 1, u 0 * u 1 - γ₃ * u 2]

theorem lorenzRHS_def (γ₁ γ₂ γ₃ : ℝ) (u : StateSpace 3) :
    lorenzRHS γ₁ γ₂ γ₃ u =
      WithLp.toLp 2 ![γ₁ * (u 1 - u 0), γ₂ * u 0 - u 0 * u 2 - u 1, u 0 * u 1 - γ₃ * u 2] := by
  rfl

@[simp, grind =] theorem lorenzRHS_apply_zero (γ₁ γ₂ γ₃ : ℝ) (u : StateSpace 3) :
    lorenzRHS γ₁ γ₂ γ₃ u 0 = γ₁ * (u 1 - u 0) := by rfl

@[simp, grind =] theorem lorenzRHS_apply_one (γ₁ γ₂ γ₃ : ℝ) (u : StateSpace 3) :
    lorenzRHS γ₁ γ₂ γ₃ u 1 = γ₂ * u 0 - u 0 * u 2 - u 1 := by rfl

@[simp, grind =] theorem lorenzRHS_apply_two (γ₁ γ₂ γ₃ : ℝ) (u : StateSpace 3) :
    lorenzRHS γ₁ γ₂ γ₃ u 2 = u 0 * u 1 - γ₃ * u 2 := by rfl

/-- Planar $\pi$-rotation involution $(u_1, u_2, u_3) \mapsto (-u_1, -u_2, u_3)$ of the Lorenz
system. -/
def lorenzInvolution (u : StateSpace 3) : StateSpace 3 := WithLp.toLp 2 ![-u 0, -u 1, u 2]

theorem lorenzInvolution_def (u : StateSpace 3) :
    lorenzInvolution u = WithLp.toLp 2 ![-u 0, -u 1, u 2] := by rfl

@[simp, grind =] theorem lorenzInvolution_apply_zero (u : StateSpace 3) :
    lorenzInvolution u 0 = -u 0 := by rfl

@[simp, grind =] theorem lorenzInvolution_apply_one (u : StateSpace 3) :
    lorenzInvolution u 1 = -u 1 := by rfl

@[simp, grind =] theorem lorenzInvolution_apply_two (u : StateSpace 3) :
    lorenzInvolution u 2 = u 2 := by rfl

@[simp, grind =] theorem lorenzInvolution_involutive (u : StateSpace 3) :
    lorenzInvolution (lorenzInvolution u) = u := by ext i; fin_cases i <;> simp

/-- $\mathbb{Z}_2$-symmetry equivariance of the Lorenz vector field under `lorenzInvolution`. -/
theorem lorenzRHS_lorenzInvolution (γ₁ γ₂ γ₃ : ℝ) (u : StateSpace 3) :
    lorenzRHS γ₁ γ₂ γ₃ (lorenzInvolution u) = lorenzInvolution (lorenzRHS γ₁ γ₂ γ₃ u) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Mass-matrix denominator $f_2(u_1, u_2) = 2 - \cos^2(u_1 - u_2)$ of the dimensionless double
pendulum system. -/
noncomputable def doublePendulumDenom (u₁ u₂ : ℝ) : ℝ := 2 - Real.cos (u₁ - u₂) ^ 2

theorem doublePendulumDenom_def (u₁ u₂ : ℝ) :
    doublePendulumDenom u₁ u₂ = 2 - Real.cos (u₁ - u₂) ^ 2 := by rfl

@[simp, grind =] theorem doublePendulumDenom_apply (u₁ u₂ : ℝ) :
    doublePendulumDenom u₁ u₂ = 2 - Real.cos (u₁ - u₂) ^ 2 := by rfl

/-- Uniform lower bound $1 \le 2 - \cos^2(u_1 - u_2)$ guarding against division by zero across all
pendulum configurations $(u_1, u_2) \in \mathbb{R}^2$. -/
theorem one_le_doublePendulumDenom (u₁ u₂ : ℝ) : 1 ≤ doublePendulumDenom u₁ u₂ := by
  rw [doublePendulumDenom_def]; linarith [Real.cos_sq_le_one (u₁ - u₂)]

/-- Global non-vanishing of `doublePendulumDenom`. -/
theorem doublePendulumDenom_ne_zero (u₁ u₂ : ℝ) : doublePendulumDenom u₁ u₂ ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (one_le_doublePendulumDenom u₁ u₂)).ne'

/-- Dimensionless four-state double pendulum vector field on `StateSpace 4`. -/
noncomputable def doublePendulumRHS (u : StateSpace 4) : StateSpace 4 :=
  let Δ := u 0 - u 1
  let f₁ := Real.sin Δ * Real.cos Δ
  let f₂ := doublePendulumDenom (u 0) (u 1)
  WithLp.toLp 2 ![u 2, u 3,
    (-(u 2) ^ 2 * f₁ - (u 3) ^ 2 * Real.sin Δ - 2 * Real.sin (u 0) +
        Real.cos Δ * Real.sin (u 1)) / f₂,
    (2 * (u 2) ^ 2 * Real.sin Δ + (u 3) ^ 2 * f₁ +
        2 * Real.cos Δ * Real.sin (u 0) - 2 * Real.sin (u 1)) / f₂]

theorem doublePendulumRHS_def (u : StateSpace 4) :
    doublePendulumRHS u =
      WithLp.toLp 2 ![u 2, u 3,
        (-(u 2) ^ 2 * (Real.sin (u 0 - u 1) * Real.cos (u 0 - u 1)) -
            (u 3) ^ 2 * Real.sin (u 0 - u 1) - 2 * Real.sin (u 0) +
            Real.cos (u 0 - u 1) * Real.sin (u 1)) / doublePendulumDenom (u 0) (u 1),
        (2 * (u 2) ^ 2 * Real.sin (u 0 - u 1) +
            (u 3) ^ 2 * (Real.sin (u 0 - u 1) * Real.cos (u 0 - u 1)) +
            2 * Real.cos (u 0 - u 1) * Real.sin (u 0) - 2 * Real.sin (u 1)) /
          doublePendulumDenom (u 0) (u 1)] := by rfl

/-- Downward rest state $u = 0$ is an equilibrium of `doublePendulumRHS`. -/
@[simp, grind =] theorem doublePendulumRHS_zero : doublePendulumRHS 0 = 0 := by
  ext i; fin_cases i <;> simp [doublePendulumRHS]

/-! ### 3. Semi-Discrete PDEs and Exact 1D Heat Equation Solution -/

/-- Periodic unit grid shift $j \mapsto (j + 1) \bmod d$ on `Fin d` with inverse
$j \mapsto (j + d - 1) \bmod d$. -/
def periodicShiftEquiv (d : ℕ) : Fin d ≃ Fin d where
  toFun j := ⟨(j.1 + 1) % d, Nat.mod_lt _ j.pos⟩
  invFun j := ⟨(j.1 + d - 1) % d, Nat.mod_lt _ j.pos⟩
  left_inv j := by
    have hd : 0 < d := j.pos
    ext; dsimp
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hLt | hEq
    · rw [Nat.mod_eq_of_lt hLt, show j.1 + 1 + d - 1 = j.1 + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
    · rw [show j.1 + 1 = d by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (a := d - 1) (by omega)]
      omega
  right_inv j := by
    have hd : 0 < d := j.pos
    ext; dsimp
    rcases Nat.eq_zero_or_pos j.1 with h0 | hPos
    · rw [h0, zero_add, Nat.mod_eq_of_lt (a := d - 1) (by omega),
        show d - 1 + 1 = d by omega, Nat.mod_self]
    · rw [show j.1 + d - 1 = (j.1 - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (a := j.1 - 1) (by omega), show j.1 - 1 + 1 = j.1 by omega,
        Nat.mod_eq_of_lt j.isLt]

/-- Centered finite-difference semi-discretization of the 1D periodic viscous Burgers equation
$v_t = \nu v_{xx} - v v_x$ on `StateSpace d`. -/
noncomputable def viscousBurgersSemiDiscreteRHS (ν Δx : ℝ) {d : ℕ}
    (u : StateSpace d) : StateSpace d :=
  WithLp.toLp 2 fun j ↦
    ν * (u (periodicShiftEquiv d j) - 2 * u j + u ((periodicShiftEquiv d).symm j)) / Δx ^ 2 -
      u j * (u (periodicShiftEquiv d j) - u ((periodicShiftEquiv d).symm j)) / (2 * Δx)

theorem viscousBurgersSemiDiscreteRHS_def (ν Δx : ℝ) {d : ℕ} (u : StateSpace d) :
    viscousBurgersSemiDiscreteRHS ν Δx u =
      WithLp.toLp 2 fun j ↦
        ν * (u (periodicShiftEquiv d j) - 2 * u j + u ((periodicShiftEquiv d).symm j)) / Δx ^ 2 -
          u j * (u (periodicShiftEquiv d j) - u ((periodicShiftEquiv d).symm j)) / (2 * Δx) := by
  rfl

@[simp, grind =]
theorem viscousBurgersSemiDiscreteRHS_apply (ν Δx : ℝ) {d : ℕ} (u : StateSpace d) (j : Fin d) :
    viscousBurgersSemiDiscreteRHS ν Δx u j =
      ν * (u (periodicShiftEquiv d j) - 2 * u j + u ((periodicShiftEquiv d).symm j)) / Δx ^ 2 -
        u j * (u (periodicShiftEquiv d j) - u ((periodicShiftEquiv d).symm j)) / (2 * Δx) := by
  rfl

/-- Discrete diffusion conservation on a periodic 1D grid: the centered second-difference stencil
sums to zero across `Fin d`. -/
theorem periodic_diffusion_stencil_sum_eq_zero {d : ℕ} (u : StateSpace d) :
    ∑ j : Fin d,
      (u ⟨(j.1 + 1) % d, Nat.mod_lt _ j.pos⟩ - 2 * u j +
        u ⟨(j.1 + d - 1) % d, Nat.mod_lt _ j.pos⟩) = 0 := by
  have hNext : ∑ j : Fin d, u (periodicShiftEquiv d j) = ∑ j : Fin d, u j :=
    Equiv.sum_comp (periodicShiftEquiv d) (fun j ↦ u j)
  have hPrev : ∑ j : Fin d, u ((periodicShiftEquiv d).symm j) = ∑ j : Fin d, u j :=
    Equiv.sum_comp (periodicShiftEquiv d).symm (fun j ↦ u j)
  change ∑ j : Fin d,
    (u (periodicShiftEquiv d j) - 2 * u j + u ((periodicShiftEquiv d).symm j)) = 0
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hNext, hPrev]
  ring

/-- Total discrete mass conservation for the periodic semi-discrete viscous Burgers RHS. -/
theorem viscousBurgersSemiDiscreteRHS_sum_eq_zero (ν Δx : ℝ) {d : ℕ} (u : StateSpace d) :
    ∑ j : Fin d, viscousBurgersSemiDiscreteRHS ν Δx u j = 0 := by
  have hDiff : ∑ j : Fin d,
      ν * (u (periodicShiftEquiv d j) - 2 * u j + u ((periodicShiftEquiv d).symm j)) / Δx ^ 2 =
        0 := by
    have hR : (fun j : Fin d ↦
        ν * (u (periodicShiftEquiv d j) - 2 * u j + u ((periodicShiftEquiv d).symm j)) / Δx ^ 2) =
      fun j : Fin d ↦ (ν / Δx ^ 2) *
        (u (periodicShiftEquiv d j) - 2 * u j + u ((periodicShiftEquiv d).symm j)) :=
      funext fun _ ↦ by ring
    rw [hR, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (periodic_diffusion_stencil_sum_eq_zero u)
  have hAdv : ∑ j : Fin d,
      u j * (u (periodicShiftEquiv d j) - u ((periodicShiftEquiv d).symm j)) / (2 * Δx) = 0 := by
    have hPair : ∑ j : Fin d, u j * u ((periodicShiftEquiv d).symm j) =
        ∑ j : Fin d, u j * u (periodicShiftEquiv d j) := by
      simpa [mul_comm] using (Equiv.sum_comp (periodicShiftEquiv d)
        (fun k ↦ u k * u ((periodicShiftEquiv d).symm k))).symm
    have hSub : ∑ j : Fin d,
        u j * (u (periodicShiftEquiv d j) - u ((periodicShiftEquiv d).symm j)) = 0 := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hPair, sub_self]
    have hF : (fun j : Fin d ↦
        u j * (u (periodicShiftEquiv d j) - u ((periodicShiftEquiv d).symm j)) / (2 * Δx)) =
      fun j : Fin d ↦ (2 * Δx)⁻¹ *
        (u j * (u (periodicShiftEquiv d j) - u ((periodicShiftEquiv d).symm j))) :=
      funext fun _ ↦ by ring
    rw [hF, ← Finset.mul_sum, hSub, mul_zero]
  simp only [viscousBurgersSemiDiscreteRHS_apply, Finset.sum_sub_distrib, hDiff, hAdv, sub_zero]

/-- Flattening bijection between `(component, xIdx, yIdx) : Fin 2 × Fin dTil × Fin dTil` and the
$2 \widetilde{d}^2$ state coordinates of the semi-discrete 2D FitzHugh-Nagumo PDE. -/
def fhnPdeIndexEquiv (dTil : ℕ) : Fin 2 × Fin dTil × Fin dTil ≃ Fin (2 * dTil ^ 2) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

/-- Five-point periodic finite-difference 2D Laplacian on `Fin dTil × Fin dTil` with grid spacing
$\Delta x$. -/
noncomputable def discreteLaplacian2D {dTil : ℕ} (Δx : ℝ) (g : Fin dTil → Fin dTil → ℝ)
    (i j : Fin dTil) : ℝ :=
  (g (periodicShiftEquiv dTil i) j + g ((periodicShiftEquiv dTil).symm i) j +
      g i (periodicShiftEquiv dTil j) + g i ((periodicShiftEquiv dTil).symm j) - 4 * g i j) / Δx ^ 2

theorem discreteLaplacian2D_def {dTil : ℕ} (Δx : ℝ) (g : Fin dTil → Fin dTil → ℝ)
    (i j : Fin dTil) :
    discreteLaplacian2D Δx g i j =
      (g (periodicShiftEquiv dTil i) j + g ((periodicShiftEquiv dTil).symm i) j +
          g i (periodicShiftEquiv dTil j) + g i ((periodicShiftEquiv dTil).symm j) -
            4 * g i j) / Δx ^ 2 := by rfl

@[simp, grind =] theorem discreteLaplacian2D_apply {dTil : ℕ} (Δx : ℝ) (g : Fin dTil → Fin dTil → ℝ)
    (i j : Fin dTil) :
    discreteLaplacian2D Δx g i j =
      (g (periodicShiftEquiv dTil i) j + g ((periodicShiftEquiv dTil).symm i) j +
          g i (periodicShiftEquiv dTil j) + g i ((periodicShiftEquiv dTil).symm j) -
            4 * g i j) / Δx ^ 2 := by rfl

/-- Semi-discrete five-point periodic finite-difference vector field for the two-dimensional
FitzHugh-Nagumo reaction-diffusion PDE on `StateSpace (2 * dTil ^ 2)`. -/
noncomputable def fhnPdeSemiDiscreteRHS (a b c τ Δx : ℝ) {dTil : ℕ}
    (u : StateSpace (2 * dTil ^ 2)) : StateSpace (2 * dTil ^ 2) :=
  let vGrid : Fin dTil → Fin dTil → ℝ := fun i j ↦ u (fhnPdeIndexEquiv dTil (0, i, j))
  let wGrid : Fin dTil → Fin dTil → ℝ := fun i j ↦ u (fhnPdeIndexEquiv dTil (1, i, j))
  WithLp.toLp 2 fun idx ↦
    let p := (fhnPdeIndexEquiv dTil).symm idx
    if p.1 = 0 then
      a * discreteLaplacian2D Δx vGrid p.2.1 p.2.2 + vGrid p.2.1 p.2.2 -
        (vGrid p.2.1 p.2.2) ^ 3 - wGrid p.2.1 p.2.2 - c
    else
      τ * (b * discreteLaplacian2D Δx wGrid p.2.1 p.2.2 + vGrid p.2.1 p.2.2 - wGrid p.2.1 p.2.2)

theorem fhnPdeSemiDiscreteRHS_def (a b c τ Δx : ℝ) {dTil : ℕ} (u : StateSpace (2 * dTil ^ 2)) :
    fhnPdeSemiDiscreteRHS a b c τ Δx u = WithLp.toLp 2 fun idx ↦
      let vGrid : Fin dTil → Fin dTil → ℝ := fun i j ↦ u (fhnPdeIndexEquiv dTil (0, i, j))
      let wGrid : Fin dTil → Fin dTil → ℝ := fun i j ↦ u (fhnPdeIndexEquiv dTil (1, i, j))
      let p := (fhnPdeIndexEquiv dTil).symm idx
      if p.1 = 0 then
        a * discreteLaplacian2D Δx vGrid p.2.1 p.2.2 + vGrid p.2.1 p.2.2 -
          (vGrid p.2.1 p.2.2) ^ 3 - wGrid p.2.1 p.2.2 - c
      else
        τ * (b * discreteLaplacian2D Δx wGrid p.2.1 p.2.2 + vGrid p.2.1 p.2.2 -
          wGrid p.2.1 p.2.2) := by rfl

/-- Activator ($v$) component evaluation of `fhnPdeSemiDiscreteRHS` at grid node $(i, j)$. -/
@[simp, grind =] theorem fhnPdeSemiDiscreteRHS_apply_activator (a b c τ Δx : ℝ) {dTil : ℕ}
    (u : StateSpace (2 * dTil ^ 2)) (i j : Fin dTil) :
    fhnPdeSemiDiscreteRHS a b c τ Δx u (fhnPdeIndexEquiv dTil (0, i, j)) =
      let v : Fin dTil → Fin dTil → ℝ := fun x y ↦ u (fhnPdeIndexEquiv dTil (0, x, y))
      let w : Fin dTil → Fin dTil → ℝ := fun x y ↦ u (fhnPdeIndexEquiv dTil (1, x, y))
      a * discreteLaplacian2D Δx v i j + v i j - (v i j) ^ 3 - w i j - c := by
  simp [fhnPdeSemiDiscreteRHS]

/-- Inhibitor ($w$) component evaluation of `fhnPdeSemiDiscreteRHS` at grid node $(i, j)$. -/
@[simp, grind =] theorem fhnPdeSemiDiscreteRHS_apply_inhibitor (a b c τ Δx : ℝ) {dTil : ℕ}
    (u : StateSpace (2 * dTil ^ 2)) (i j : Fin dTil) :
    fhnPdeSemiDiscreteRHS a b c τ Δx u (fhnPdeIndexEquiv dTil (1, i, j)) =
      let v : Fin dTil → Fin dTil → ℝ := fun x y ↦ u (fhnPdeIndexEquiv dTil (0, x, y))
      let w : Fin dTil → Fin dTil → ℝ := fun x y ↦ u (fhnPdeIndexEquiv dTil (1, x, y))
      τ * (b * discreteLaplacian2D Δx w i j + v i j - w i j) := by
  simp [fhnPdeSemiDiscreteRHS]

/-- Fundamental sinusoidal eigenmode solution
$\exp(-\alpha (2 \pi / L)^2 t) \sin(2 \pi x / L)$ of the 1D heat equation $u_t = \alpha u_{xx}$ on
$[0, L]$. -/
noncomputable def heatModeSol (α L t x : ℝ) : ℝ :=
  Real.exp (-α * (2 * Real.pi / L) ^ 2 * t) * Real.sin (2 * Real.pi * x / L)

theorem heatModeSol_def (α L t x : ℝ) :
    heatModeSol α L t x =
      Real.exp (-α * (2 * Real.pi / L) ^ 2 * t) * Real.sin (2 * Real.pi * x / L) := by rfl

@[simp, grind =] theorem heatModeSol_apply (α L t x : ℝ) :
    heatModeSol α L t x =
      Real.exp (-α * (2 * Real.pi / L) ^ 2 * t) * Real.sin (2 * Real.pi * x / L) := by rfl

/-- Exact analytical heat-equation benchmark solution
$u(t, x) = \exp(-0.4 \pi^2 t) \sin(2 \pi x)$ for $\alpha = 0.1$ and $L = 1$. -/
noncomputable def heatBenchmarkSol (t x : ℝ) : ℝ :=
  Real.exp (-0.4 * Real.pi ^ 2 * t) * Real.sin (2 * Real.pi * x)

theorem heatBenchmarkSol_def (t x : ℝ) :
    heatBenchmarkSol t x = Real.exp (-0.4 * Real.pi ^ 2 * t) * Real.sin (2 * Real.pi * x) := by rfl

/-- Specialization identity connecting `heatBenchmarkSol` to `heatModeSol` at diffusivity
$\alpha = 0.1$ and domain length $L = 1$. -/
theorem heatBenchmarkSol_eq_heatModeSol (t x : ℝ) :
    heatBenchmarkSol t x = heatModeSol 0.1 1 t x := by
  rw [heatBenchmarkSol_def, heatModeSol_def]; congr 1 <;> (congr 1; ring)

/-- Initial condition $u(0, x) = \sin(2 \pi x)$ of `heatBenchmarkSol`. -/
@[simp, grind =] theorem heatBenchmarkSol_zero_time (x : ℝ) :
    heatBenchmarkSol 0 x = Real.sin (2 * Real.pi * x) := by simp [heatBenchmarkSol_def]

/-- Homogeneous left Dirichlet boundary condition $u(t, 0) = 0$. -/
@[simp, grind =] theorem heatBenchmarkSol_zero_left (t : ℝ) : heatBenchmarkSol t 0 = 0 := by
  simp [heatBenchmarkSol_def]

/-- Homogeneous right Dirichlet boundary condition $u(t, 1) = 0$. -/
@[simp, grind =] theorem heatBenchmarkSol_one_right (t : ℝ) : heatBenchmarkSol t 1 = 0 := by
  simp [heatBenchmarkSol_def, Real.sin_two_pi]

private theorem hasDerivAt_lin_div (c L x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y / L) (c / L) x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul c).div_const L

private theorem hasDerivAt_spatial_heatModeSol (α L t x : ℝ) :
    HasDerivAt (heatModeSol α L t)
      ((2 * Real.pi / L) * Real.exp (-α * (2 * Real.pi / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * x / L)) x := by
  change HasDerivAt
    (fun y : ℝ ↦ Real.exp (-α * (2 * Real.pi / L) ^ 2 * t) * Real.sin (2 * Real.pi * y / L)) _ x
  convert ((hasDerivAt_lin_div (2 * Real.pi) L x).sin).const_mul
    (Real.exp (-α * (2 * Real.pi / L) ^ 2 * t)) using 1
  ring

private theorem deriv_spatial_heatModeSol (α L t : ℝ) :
    deriv (heatModeSol α L t) =
      fun x ↦ (2 * Real.pi / L) * Real.exp (-α * (2 * Real.pi / L) ^ 2 * t) *
        Real.cos (2 * Real.pi * x / L) :=
  funext fun x ↦ (hasDerivAt_spatial_heatModeSol α L t x).deriv

private theorem hasDerivAt_deriv_heatModeSol (α L t x : ℝ) :
    HasDerivAt (deriv (heatModeSol α L t)) (-(2 * Real.pi / L) ^ 2 * heatModeSol α L t x) x := by
  rw [deriv_spatial_heatModeSol]
  change HasDerivAt (fun y : ℝ ↦ ((2 * Real.pi / L) * Real.exp (-α * (2 * Real.pi / L) ^ 2 * t)) *
    Real.cos (2 * Real.pi * y / L)) _ x
  convert ((hasDerivAt_lin_div (2 * Real.pi) L x).cos).const_mul
    ((2 * Real.pi / L) * Real.exp (-α * (2 * Real.pi / L) ^ 2 * t)) using 1
  rw [heatModeSol_def]; ring

/-- General exact PDE satisfaction $\partial_t u = \alpha \partial_{xx} u$ for `heatModeSol`. -/
theorem hasDerivAt_time_heatModeSol_eq_spatial_laplacian (α L t x : ℝ) :
    HasDerivAt (fun s ↦ heatModeSol α L s x) (α * deriv (deriv (heatModeSol α L t)) x) t := by
  rw [(hasDerivAt_deriv_heatModeSol α L t x).deriv]
  have hL : HasDerivAt (fun s : ℝ ↦ -α * (2 * Real.pi / L) ^ 2 * s)
      (-α * (2 * Real.pi / L) ^ 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-α * (2 * Real.pi / L) ^ 2)
  change HasDerivAt
    (fun s : ℝ ↦ Real.exp (-α * (2 * Real.pi / L) ^ 2 * s) * Real.sin (2 * Real.pi * x / L)) _ t
  convert hL.exp.mul_const (Real.sin (2 * Real.pi * x / L)) using 1
  rw [heatModeSol_def]; ring

/-- Second spatial derivative $\partial_{xx} u(t, x) = -4 \pi^2 u(t, x)$ of `heatBenchmarkSol`. -/
theorem hasDerivAt_deriv_heatBenchmarkSol (t x : ℝ) :
    HasDerivAt (deriv (heatBenchmarkSol t)) (-4 * Real.pi ^ 2 * heatBenchmarkSol t x) x := by
  rw [funext (heatBenchmarkSol_eq_heatModeSol t)]
  convert hasDerivAt_deriv_heatModeSol 0.1 1 t x using 1; ring

/-- Exact heat PDE satisfaction $\partial_t u = 0.1 \partial_{xx} u$ for `heatBenchmarkSol`. -/
theorem hasDerivAt_time_heatBenchmarkSol_eq_spatial_laplacian (t x : ℝ) :
    HasDerivAt (fun s ↦ heatBenchmarkSol s x) (0.1 * deriv (deriv (heatBenchmarkSol t)) x) t := by
  rw [show (fun s ↦ heatBenchmarkSol s x) = fun s ↦ heatModeSol 0.1 1 s x from
      funext fun s ↦ heatBenchmarkSol_eq_heatModeSol s x,
    show heatBenchmarkSol t = heatModeSol 0.1 1 t from funext (heatBenchmarkSol_eq_heatModeSol t)]
  exact hasDerivAt_time_heatModeSol_eq_spatial_laplacian 0.1 1 t x

end Papers.arxiv_2405_12182
