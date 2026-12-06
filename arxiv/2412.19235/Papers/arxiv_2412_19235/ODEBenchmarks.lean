module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Alexey O. Malkhanov,
   Mikhail E. Smorkalov, "Are Two Hidden Layers Still Enough for the Physics-Informed Neural
   Networks?", arXiv:2412.19235, https://arxiv.org/abs/2412.19235, DOI:
   https://doi.org/10.1016/j.jcp.2025.114085. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ODE Benchmark Systems and Analytical Solutions (`arXiv:2412.19235v1`)

Formalization of the first-order initial-value problem framework and all six ODE benchmark systems
studied in Vasiliy A. Es'kin, Alexey O. Malkhanov, and Mikhail E. Smorkalov, *Are Two Hidden Layers
Still Enough for the Physics-Informed Neural Networks?* (`arXiv:2412.19235v1`,
`Eskin_tinyPINN_2024_arxiv.tex`), under standard Lean axioms:

1. **General ODE IVP & PINN collocation loss**: `odeResidual`, `scalarODEResidual`, bridges to
   `NeuralNetwork.physicsResidual`, `NeuralNetwork.physicsLoss`,
   `NeuralNetwork.dirichletBoundaryLoss`, and `NeuralNetwork.pinnLoss`, `IsODESolutionOn`,
   `IsScalarODESolutionOn`, and global optimality (`IsMinOn`).
2. **Harmonic oscillator**: `harmonicOp`, `harmonicFreqOp`, `harmonicExact`, energy conservation,
   global uniqueness on `[0, T]`, unit specialization on `[0, 100]`, and the exact characterization
   and counterexample for `harmonicUnscaledCandidate`.
3. **Scalar benchmarks**: `chargedSphereOp`, `chargedSphereExact`, `chargedPlaneOp`,
   `chargedPlaneExact`, `expGrowthOp`, global uniqueness, scale ratio `Real.exp T`, and `pinnLoss`.
4. **Relativistic slingshot**: `relGamma`, `lightConeH`, velocity reconstruction, `slingshotB`,
   `laserAy`, `laserAz`, `foilEx`, `normFoilEx`, coordinate change `ξ = t - x(t) → t`, and
   `slingshotScale` normalization equivalence.
5. **Chaotic Lorenz system**: `lorenzField`, `lorenzOp`, constant divergence `-(σ_p + 1 + β)`
   (`= -41 / 3 < 0` at `(10, 28, 8 / 3)`), `ℤ/2` symmetry `lorenzFlip`, equilibrium classification,
   and Lyapunov trapping for `lorenzLyapunov`.

## Main declarations

- `Papers.arxiv_2412_19235.vec2`, `Papers.arxiv_2412_19235.vec3`, `Papers.arxiv_2412_19235.vec4`,
  `Papers.arxiv_2412_19235.odeResidual`,
  `Papers.arxiv_2412_19235.odeResidual_eq_physicsResidual`,
  `Papers.arxiv_2412_19235.scalarODEResidual`, `Papers.arxiv_2412_19235.IsODESolutionOn`,
  `Papers.arxiv_2412_19235.IsScalarODESolutionOn`,
  `Papers.arxiv_2412_19235.odeResidual_eq_zero_of_isODESolutionOn`,
  `Papers.arxiv_2412_19235.physicsLoss_eq_zero_of_isODESolutionOn`,
  `Papers.arxiv_2412_19235.dirichletBoundaryLoss_singleton_eq`,
  `Papers.arxiv_2412_19235.isMinOn_pinnLoss_of_isODESolutionOn`,
  `Papers.arxiv_2412_19235.isMinOn_pinnLoss_of_isScalarODESolutionOn`.
- `Papers.arxiv_2412_19235.harmonicOp`, `Papers.arxiv_2412_19235.harmonicFreqOp`,
  `Papers.arxiv_2412_19235.harmonicOp_eq_harmonicFreqOp`,
  `Papers.arxiv_2412_19235.harmonicExact`,
  `Papers.arxiv_2412_19235.isODESolutionOn_harmonicExact`,
  `Papers.arxiv_2412_19235.harmonicEnergy_eq_initial_of_hasDerivAt`,
  `Papers.arxiv_2412_19235.eqOn_harmonicExact_of_isODESolutionOn`,
  `Papers.arxiv_2412_19235.isODESolutionOn_harmonic_unit`,
  `Papers.arxiv_2412_19235.harmonicUnscaledCandidate`,
  `Papers.arxiv_2412_19235.isODESolutionOn_harmonicUnscaledCandidate_iff`,
  `Papers.arxiv_2412_19235.not_isODESolutionOn_harmonicUnscaledCandidate_of_mem_Icc`,
  `Papers.arxiv_2412_19235.harmonicUnscaledCandidate_counterexample_two`.
- `Papers.arxiv_2412_19235.chargedSphereOp`, `Papers.arxiv_2412_19235.chargedSphereExact`,
  `Papers.arxiv_2412_19235.eqOn_chargedSphereExact_of_isScalarODESolutionOn`,
  `Papers.arxiv_2412_19235.chargedPlaneOp`, `Papers.arxiv_2412_19235.chargedPlaneExact`,
  `Papers.arxiv_2412_19235.eqOn_chargedPlaneExact_of_isScalarODESolutionOn`,
  `Papers.arxiv_2412_19235.expGrowthOp`,
  `Papers.arxiv_2412_19235.eqOn_exp_of_isScalarODESolutionOn`,
  `Papers.arxiv_2412_19235.endpoint_ratio_of_isScalarODESolutionOn_expGrowth`.
- `Papers.arxiv_2412_19235.relGamma`, `Papers.arxiv_2412_19235.lightConeH`,
  `Papers.arxiv_2412_19235.lightConeH_pos`, `Papers.arxiv_2412_19235.ux_eq_of_lightConeH`,
  `Papers.arxiv_2412_19235.relGamma_eq_of_lightConeH`, `Papers.arxiv_2412_19235.slingshotB`,
  `Papers.arxiv_2412_19235.one_add_slingshotB_pos`,
  `Papers.arxiv_2412_19235.one_sub_slingshotB_div_one_add`,
  `Papers.arxiv_2412_19235.eq_mul_one_sub_iff_eq_div`, `Papers.arxiv_2412_19235.laserAy`,
  `Papers.arxiv_2412_19235.laserAz`, `Papers.arxiv_2412_19235.foilEx`,
  `Papers.arxiv_2412_19235.normFoilEx`, `Papers.arxiv_2412_19235.slingshotXiField`,
  `Papers.arxiv_2412_19235.slingshotField`, `Papers.arxiv_2412_19235.slingshotOp`,
  `Papers.arxiv_2412_19235.slingshotNormField`, `Papers.arxiv_2412_19235.slingshotNormOp`,
  `Papers.arxiv_2412_19235.hasDerivAt_slingshot_of_xi`, `Papers.arxiv_2412_19235.slingshotScale`,
  `Papers.arxiv_2412_19235.bijective_slingshotScale`,
  `Papers.arxiv_2412_19235.hasDerivAt_slingshot_on_iff_norm`,
  `Papers.arxiv_2412_19235.isODESolutionOn_slingshot_benchmark_iff`.
- `Papers.arxiv_2412_19235.lorenzField`, `Papers.arxiv_2412_19235.lorenzOp`,
  `Papers.arxiv_2412_19235.lorenzField_coord_divergence`,
  `Papers.arxiv_2412_19235.lorenzField_coord_divergence_benchmark`,
  `Papers.arxiv_2412_19235.lorenzFlip`, `Papers.arxiv_2412_19235.lorenzField_lorenzFlip`,
  `Papers.arxiv_2412_19235.lorenzField_eq_zero_iff`, `Papers.arxiv_2412_19235.lorenzLyapunov`,
  `Papers.arxiv_2412_19235.hasDerivAt_lorenzLyapunov`,
  `Papers.arxiv_2412_19235.lorenzLyapunov_deriv_neg_outside_ellipsoid`.

## Source correspondence

- Section 2 (Eqs. (1)–(2), (4)–(7)): `odeResidual`,
  `scalarODEResidual`, `IsODESolutionOn`, `IsScalarODESolutionOn`,
  `odeResidual_eq_zero_of_isODESolutionOn`, `isMinOn_pinnLoss_of_isODESolutionOn`.
- Section 2.1, Example 1 (Eqs. (9)–(11)) & Section 4.4, Example 17
  (Eqs. (58)–(59)): `harmonicOp`, `harmonicFreqOp`, `harmonicExact`,
  `eqOn_harmonicExact_of_isODESolutionOn`, `harmonicUnscaledCandidate`,
  `isODESolutionOn_harmonicUnscaledCandidate_iff`.
- Section 2.1, Example 2 (Eqs. (12)–(13)), Section 3.5, Example 7 (Eq. (38))
  & Example 11 (Eqs. (39)–(40)): `chargedSphereOp`, `chargedSphereExact`,
  `chargedPlaneOp`, `chargedPlaneExact`, `expGrowthOp`, `isScalarODESolutionOn_exp`.
- Section 2.2, Example 5 (Eqs. (17), (19)–(20)):
  `relGamma`, `lightConeH`, `slingshotB`, `slingshotXiField`, `slingshotField`,
  `slingshotNormField`, `hasDerivAt_slingshot_of_xi`, `hasDerivAt_slingshot_on_iff_norm`.
- Section 4.2, Example 16 (Eq. (54)): `lorenzField`, `lorenzField_coord_divergence`,
  `lorenzField_lorenzFlip`, `lorenzField_eq_zero_iff`, `hasDerivAt_lorenzLyapunov`.

## Formalization notes

- **Section 4.4, Example 17 (Eqs. (58)–(59), line 1661)**: Line 1661 states
  `u₁^{\mathrm{ref}} = \cos(\omega t)`, `u₂^{\mathrm{ref}} = -\sin(\omega t)` for `ω ∈ [1, 10]`,
  omitting `ω` in `u₂^{\mathrm{ref}}`. The unique solution is `(cos(ω t), -ω sin(ω t))`, whereas
  `harmonicUnscaledCandidate ω` solves the IVP on `[0, T]` (`0 ≤ T`) iff `ω = 0 ∨ ω = 1` and has
  initial residual `ω² - ω ≠ 0` for every `ω ∈ [1, 10]` with `ω ≠ 1`.
-/

public section

namespace Papers.arxiv_2412_19235

section EuclideanVectors

/-- Two-component vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
lemma vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := rfl
@[simp, grind =] lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp, grind =] lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl
private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

/-- Three-component vector in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
lemma vec3_def (a b c : ℝ) : vec3 a b c = WithLp.toLp 2 ![a, b, c] := rfl
@[simp, grind =] lemma vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp, grind =] lemma vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp, grind =] lemma vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl
private lemma ext_fin3 {u v : EuclideanSpace ℝ (Fin 3)} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v := by ext i; fin_cases i <;> assumption

/-- Four-component vector in `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] def vec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![a, b, c, d]
lemma vec4_def (a b c d : ℝ) : vec4 a b c d = WithLp.toLp 2 ![a, b, c, d] := rfl
@[simp, grind =] lemma vec4_zero (a b c d : ℝ) : vec4 a b c d 0 = a := rfl
@[simp, grind =] lemma vec4_one (a b c d : ℝ) : vec4 a b c d 1 = b := rfl
@[simp, grind =] lemma vec4_two (a b c d : ℝ) : vec4 a b c d 2 = c := rfl
@[simp, grind =] lemma vec4_three (a b c d : ℝ) : vec4 a b c d 3 = d := rfl
private lemma ext_fin4 {u v : EuclideanSpace ℝ (Fin 4)} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by ext i; fin_cases i <;> assumption

private lemma hasDerivAt_euclidean_iff {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {x : ℝ} :
    HasDerivAt u v x ↔ ∀ i : Fin d, HasDerivAt (fun t ↦ u t i) (v i) x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  exact ⟨fun h i ↦ hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h) i,
    fun h ↦ e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.mpr h)⟩

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) : HasDerivAt (fun t ↦ vec2 (f t) (g t)) (vec2 a b) x := by
  rw [hasDerivAt_euclidean_iff]; intro i; fin_cases i <;> assumption

private lemma eq_of_hasDerivAt_zero_on_Icc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b x y : ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f y = f x := by
  have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ 0) (C := 0) (fun t ht ↦ (hf t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) hx hy
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

end EuclideanVectors

section GeneralODE

/-- Pointwise residual `deriv u x + N_op (u x) x` of a first-order ODE system. -/
@[expose] noncomputable def odeResidual {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv u x + N_op (u x) x
lemma odeResidual_def {n : ℕ} (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    odeResidual N_op u x = deriv u x + N_op (u x) x := rfl
@[simp, grind =] lemma odeResidual_apply {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    odeResidual N_op u x = deriv u x + N_op (u x) x := rfl

/-- Bridge identifying `odeResidual N_op` with `NeuralNetwork.physicsResidual`. -/
theorem odeResidual_eq_physicsResidual {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    odeResidual N_op u x = NeuralNetwork.physicsResidual (odeResidual N_op) 0 u x := by simp

/-- Pointwise residual `deriv u x + N_op (u x) x` of a scalar first-order ODE. -/
@[expose] noncomputable def scalarODEResidual (N_op : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x + N_op (u x) x
lemma scalarODEResidual_def (N_op : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    scalarODEResidual N_op u x = deriv u x + N_op (u x) x := rfl
@[simp, grind =] lemma scalarODEResidual_apply (N_op : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    scalarODEResidual N_op u x = deriv u x + N_op (u x) x := rfl

/-- Bridge identifying `scalarODEResidual N_op` with `NeuralNetwork.physicsResidual`. -/
theorem scalarODEResidual_eq_physicsResidual (N_op : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    scalarODEResidual N_op u x = NeuralNetwork.physicsResidual (scalarODEResidual N_op) 0 u x := by
  simp

/-- Classical solution predicate on `[x₀, X]` for `u(x₀) = g` and `du/dx + N_op(u(x), x) = 0`. -/
@[expose] def IsODESolutionOn {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ X : ℝ) (g : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  u x₀ = g ∧ ∀ x ∈ Set.Icc x₀ X, HasDerivAt u (-N_op (u x) x) x
@[grind =] lemma isODESolutionOn_iff {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ X : ℝ) (g : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsODESolutionOn N_op x₀ X g u ↔
      u x₀ = g ∧ ∀ x ∈ Set.Icc x₀ X, HasDerivAt u (-N_op (u x) x) x := Iff.rfl

/-- Classical scalar solution predicate on `[x₀, X]` for `u(x₀) = g` and `du/dx + N_op = 0`. -/
@[expose] def IsScalarODESolutionOn (N_op : ℝ → ℝ → ℝ) (x₀ X g : ℝ) (u : ℝ → ℝ) : Prop :=
  u x₀ = g ∧ ∀ x ∈ Set.Icc x₀ X, HasDerivAt u (-N_op (u x) x) x
@[grind =] lemma isScalarODESolutionOn_iff (N_op : ℝ → ℝ → ℝ) (x₀ X g : ℝ) (u : ℝ → ℝ) :
    IsScalarODESolutionOn N_op x₀ X g u ↔
      u x₀ = g ∧ ∀ x ∈ Set.Icc x₀ X, HasDerivAt u (-N_op (u x) x) x := Iff.rfl

/-- Every `IsODESolutionOn` solution has identically zero `odeResidual` on `Set.Icc x₀ X`. -/
theorem odeResidual_eq_zero_of_isODESolutionOn {n : ℕ}
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {x₀ X : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsODESolutionOn N_op x₀ X g u) {x : ℝ} (hx : x ∈ Set.Icc x₀ X) :
    odeResidual N_op u x = 0 := by rw [odeResidual_def, (hu.2 x hx).deriv, neg_add_cancel]

/-- Every `IsScalarODESolutionOn` solution has zero `scalarODEResidual` on `Set.Icc x₀ X`. -/
theorem scalarODEResidual_eq_zero_of_isScalarODESolutionOn {N_op : ℝ → ℝ → ℝ} {x₀ X g : ℝ}
    {u : ℝ → ℝ} (hu : IsScalarODESolutionOn N_op x₀ X g u) {x : ℝ} (hx : x ∈ Set.Icc x₀ X) :
    scalarODEResidual N_op u x = 0 := by
  rw [scalarODEResidual_def, (hu.2 x hx).deriv, neg_add_cancel]

/-- Every `IsODESolutionOn` solution has zero `NeuralNetwork.physicsLoss` on `Set.Icc x₀ X`. -/
theorem physicsLoss_eq_zero_of_isODESolutionOn {n : ℕ} {ι_p : Type*} [Fintype ι_p]
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {x₀ X : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsODESolutionOn N_op x₀ X g u) {pts_p : ι_p → ℝ} (hpts : ∀ i, pts_p i ∈ Set.Icc x₀ X) :
    NeuralNetwork.physicsLoss (odeResidual N_op) 0 pts_p u = 0 :=
  NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts_p
    fun i ↦ odeResidual_eq_zero_of_isODESolutionOn hu (hpts i)

/-- On a singleton grid `Unit → ℝ` at `x₀`, `dirichletBoundaryLoss` equals `‖u x₀ - g‖ ^ 2`. -/
theorem dirichletBoundaryLoss_singleton_eq {Y : Type*} [SeminormedAddCommGroup Y]
    (x₀ : ℝ) (g : Y) (u : ℝ → Y) :
    NeuralNetwork.dirichletBoundaryLoss (fun _ ↦ g) (fun _ : Unit ↦ x₀) u = ‖u x₀ - g‖ ^ 2 := by
  rw [NeuralNetwork.dirichletBoundaryLoss_eq]; simp

/-- Every `IsODESolutionOn` solution achieves zero `NeuralNetwork.pinnLoss` on `Set.Icc x₀ X`. -/
theorem pinnLoss_eq_zero_of_isODESolutionOn {n : ℕ} {ι_p : Type*} [Fintype ι_p] (w_p w_b : ℝ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {x₀ X : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsODESolutionOn N_op x₀ X g u) {pts_p : ι_p → ℝ} (hpts : ∀ i, pts_p i ∈ Set.Icc x₀ X) :
    NeuralNetwork.pinnLoss w_p w_b (odeResidual N_op) 0 id (fun _ ↦ g)
      pts_p (fun _ : Unit ↦ x₀) u = 0 := by
  rw [NeuralNetwork.pinnLoss_def, physicsLoss_eq_zero_of_isODESolutionOn hu hpts,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ (fun _ ↦ hu.1), mul_zero, mul_zero, add_zero]

/-- Global optimality (`IsMinOn`) of any `IsODESolutionOn` solution for `NeuralNetwork.pinnLoss`. -/
theorem isMinOn_pinnLoss_of_isODESolutionOn {n : ℕ} {ι_p : Type*} [Fintype ι_p] {w_p w_b : ℝ}
    (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {x₀ X : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsODESolutionOn N_op x₀ X g u) {pts_p : ι_p → ℝ} (hpts : ∀ i, pts_p i ∈ Set.Icc x₀ X) :
    IsMinOn (NeuralNetwork.pinnLoss w_p w_b (odeResidual N_op) 0 id (fun _ ↦ g)
      pts_p (fun _ : Unit ↦ x₀)) Set.univ u :=
  NeuralNetwork.isMinOn_pinnLoss_of_exact hwp hwb (odeResidual N_op) 0 id (fun _ ↦ g)
    pts_p (fun _ : Unit ↦ x₀) (fun i ↦ odeResidual_eq_zero_of_isODESolutionOn hu (hpts i))
    (fun _ ↦ hu.1)

/-- Zero `pinnLoss` and global optimality (`IsMinOn`) for any `IsScalarODESolutionOn` solution. -/
theorem isMinOn_pinnLoss_of_isScalarODESolutionOn {ι_p : Type*} [Fintype ι_p] {w_p w_b : ℝ}
    (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) {N_op : ℝ → ℝ → ℝ} {x₀ X g : ℝ} {u : ℝ → ℝ}
    (hu : IsScalarODESolutionOn N_op x₀ X g u) {pts_p : ι_p → ℝ}
    (hpts : ∀ i, pts_p i ∈ Set.Icc x₀ X) :
    NeuralNetwork.pinnLoss w_p w_b (scalarODEResidual N_op) 0 id (fun _ ↦ g)
        pts_p (fun _ : Unit ↦ x₀) u = 0 ∧
      IsMinOn (NeuralNetwork.pinnLoss w_p w_b (scalarODEResidual N_op) 0 id (fun _ ↦ g)
        pts_p (fun _ : Unit ↦ x₀)) Set.univ u := by
  have hp := fun i ↦ scalarODEResidual_eq_zero_of_isScalarODESolutionOn hu (hpts i)
  refine ⟨?_, NeuralNetwork.isMinOn_pinnLoss_of_exact hwp hwb (scalarODEResidual N_op) 0 id
    (fun _ ↦ g) pts_p (fun _ : Unit ↦ x₀) hp (fun _ ↦ hu.1)⟩
  rw [NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ pts_p hp,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ (fun _ ↦ hu.1), mul_zero, mul_zero, add_zero]

end GeneralODE

section HarmonicOscillator

/-- Differential operator `N_op(u, t) = (-u₁, (k / m) u₀)` for the spring-mass oscillator. -/
@[expose] noncomputable def harmonicOp (k m : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun u _ ↦ vec2 (-u 1) ((k / m) * u 0)
lemma harmonicOp_def (k m : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOp k m u t = vec2 (-u 1) ((k / m) * u 0) := rfl
@[simp, grind =] lemma harmonicOp_apply (k m : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOp k m u t = vec2 (-u 1) ((k / m) * u 0) := rfl

/-- Differential operator `N_op(u, t) = (-u₁, ω² u₀)` for the frequency-parameterized oscillator. -/
@[expose] noncomputable def harmonicFreqOp (ω : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun u _ ↦ vec2 (-u 1) (ω ^ 2 * u 0)
lemma harmonicFreqOp_def (ω : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicFreqOp ω u t = vec2 (-u 1) (ω ^ 2 * u 0) := rfl
@[simp, grind =] lemma harmonicFreqOp_apply (ω : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicFreqOp ω u t = vec2 (-u 1) (ω ^ 2 * u 0) := rfl

/-- For `0 ≤ k` and `0 < m`, `harmonicOp k m` equals `harmonicFreqOp ω` at `ω = √(k / m)`. -/
theorem harmonicOp_eq_harmonicFreqOp {k m ω : ℝ} (hk : 0 ≤ k) (hm : 0 < m)
    (hω : ω = Real.sqrt (k / m)) : harmonicOp k m = harmonicFreqOp ω := by
  ext u t i; rw [hω, harmonicOp_apply, harmonicFreqOp_apply, Real.sq_sqrt (div_nonneg hk hm.le)]

/-- Exact analytical trajectory `(cos(ω t), -ω sin(ω t))` of the harmonic oscillator. -/
@[expose] noncomputable def harmonicExact (ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.cos (ω * t)) (-ω * Real.sin (ω * t))
lemma harmonicExact_def (ω t : ℝ) :
    harmonicExact ω t = vec2 (Real.cos (ω * t)) (-ω * Real.sin (ω * t)) := rfl
@[simp, grind =] lemma harmonicExact_apply_zero (ω t : ℝ) :
    harmonicExact ω t 0 = Real.cos (ω * t) := rfl
@[simp, grind =] lemma harmonicExact_apply_one (ω t : ℝ) :
    harmonicExact ω t 1 = -ω * Real.sin (ω * t) := rfl

private lemma hasDerivAt_harmonicExact (ω t : ℝ) :
    HasDerivAt (harmonicExact ω) (-harmonicFreqOp ω (harmonicExact ω t) t) t := by
  have hlin : HasDerivAt (fun s ↦ ω * s) ω t :=
    ((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω)
  have h0 : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t hlin).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s ↦ -ω * Real.sin (ω * s)) (-ω ^ 2 * Real.cos (ω * t)) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul (-ω)).congr_deriv (by ring)
  exact (hasDerivAt_vec2 h0 h1).congr_deriv (ext_fin2 (by simp) (by simp))

/-- For all `ω T : ℝ`, `harmonicExact ω` solves `harmonicFreqOp ω` on `[0, T]` from `vec2 1 0`. -/
theorem isODESolutionOn_harmonicExact (ω T : ℝ) :
    IsODESolutionOn (harmonicFreqOp ω) 0 T (vec2 1 0) (harmonicExact ω) :=
  ⟨ext_fin2 (by simp) (by simp), fun t _ ↦ hasDerivAt_harmonicExact ω t⟩

/-- Conservation of mechanical energy `u t 1 ^ 2 + ω ^ 2 * u t 0 ^ 2` on `[0, T]` (`0 ≤ T`). -/
theorem harmonicEnergy_eq_initial_of_hasDerivAt {ω T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (-harmonicFreqOp ω (u t) t) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t 1 ^ 2 + ω ^ 2 * u t 0 ^ 2 = u 0 1 ^ 2 + ω ^ 2 * u 0 0 ^ 2 := by
  refine eq_of_hasDerivAt_zero_on_Icc (f := fun s ↦ u s 1 ^ 2 + ω ^ 2 * u s 0 ^ 2)
    (fun s hs ↦ ?_) ⟨le_rfl, hT⟩ ht
  have hs' := hasDerivAt_euclidean_iff.mp (hu s hs)
  exact (((hs' 1).pow 2).add (((hs' 0).pow 2).const_mul (ω ^ 2))).congr_deriv (by simp; ring)

/-- Global uniqueness on `[0, T]` (`0 ≤ T`) for all `ω : ℝ`: every solution of `harmonicFreqOp ω`
with initial state `vec2 1 0` coincides with `harmonicExact ω` on `Set.Icc 0 T`. -/
theorem eqOn_harmonicExact_of_isODESolutionOn {ω T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : IsODESolutionOn (harmonicFreqOp ω) 0 T (vec2 1 0) u) :
    Set.EqOn u (harmonicExact ω) (Set.Icc 0 T) := by
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ u s - harmonicExact ω s
  have hw0 : w 0 = 0 := by simp [w, hu.1, (isODESolutionOn_harmonicExact ω T).1]
  have hw_d : ∀ s ∈ Set.Icc 0 T, HasDerivAt w (-harmonicFreqOp ω (w s) s) s := fun s hs ↦
    ((hu.2 s hs).sub (hasDerivAt_harmonicExact ω s)).congr_deriv
      (ext_fin2 (by simp [w]) (by simp [w]; ring))
  intro t ht
  have he := harmonicEnergy_eq_initial_of_hasDerivAt hT hw_d ht
  have hw0_e : w 0 1 ^ 2 + ω ^ 2 * w 0 0 ^ 2 = 0 := by simp [hw0]
  rw [hw0_e] at he
  have hw1 : w t 1 = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [mul_nonneg (sq_nonneg ω) (sq_nonneg (w t 0))]) (sq_nonneg _))
  refine sub_eq_zero.mp (ext_fin2 ?_ hw1)
  by_cases hω : ω = 0
  · have hd0 : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun r ↦ w r 0) 0 s := fun s hs ↦ by
      have hs_e := harmonicEnergy_eq_initial_of_hasDerivAt hT hw_d hs
      rw [hw0_e, hω] at hs_e
      have hs1 : w s 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      exact ((hasDerivAt_euclidean_iff.mp (hw_d s hs)) 0).congr_deriv (by simp [hs1])
    have heq := eq_of_hasDerivAt_zero_on_Icc hd0 ⟨le_rfl, hT⟩ ht
    rwa [hw0, PiLp.zero_apply] at heq
  · have hsq : ω ^ 2 * w t 0 ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (w t 1)]) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hω))

private lemma harmonicExact_one_eq : harmonicExact 1 = fun t ↦ vec2 (Real.cos t) (-Real.sin t) := by
  ext t i; fin_cases i <;> simp [harmonicExact_def]

/-- Unit-parameter harmonic oscillator (`k = 1, m = 1, T = 100`): `(cos t, -sin t)` solves the
IVP. -/
theorem isODESolutionOn_harmonic_unit :
    IsODESolutionOn (harmonicOp 1 1) 0 100 (vec2 1 0)
      (fun t ↦ vec2 (Real.cos t) (-Real.sin t)) := by
  rw [harmonicOp_eq_harmonicFreqOp zero_le_one zero_lt_one (by simp : (1 : ℝ) = Real.sqrt (1 / 1)),
    ← harmonicExact_one_eq]; exact isODESolutionOn_harmonicExact 1 100

/-- Global uniqueness on `[0, 100]` for the unit-parameter harmonic oscillator (`k = 1, m = 1`). -/
theorem eqOn_harmonic_unit_of_isODESolutionOn {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsODESolutionOn (harmonicOp 1 1) 0 100 (vec2 1 0) u) :
    Set.EqOn u (fun t ↦ vec2 (Real.cos t) (-Real.sin t)) (Set.Icc 0 100) := by
  rw [harmonicOp_eq_harmonicFreqOp zero_le_one zero_lt_one (by simp : (1 : ℝ) = Real.sqrt (1 / 1))]
    at hu
  rw [← harmonicExact_one_eq]; exact eqOn_harmonicExact_of_isODESolutionOn (by norm_num) hu

/-- Zero `pinnLoss` and global optimality (`IsMinOn`) of `(cos t, -sin t)` on `[0, 100]`. -/
theorem isMinOn_pinnLoss_harmonic_unit {ι_p : Type*} [Fintype ι_p] {w_p w_b : ℝ}
    (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) {pts_p : ι_p → ℝ} (hpts : ∀ i, pts_p i ∈ Set.Icc (0 : ℝ) 100) :
    NeuralNetwork.pinnLoss w_p w_b (odeResidual (harmonicOp 1 1)) 0 id (fun _ ↦ vec2 1 0)
        pts_p (fun _ : Unit ↦ 0) (fun t ↦ vec2 (Real.cos t) (-Real.sin t)) = 0 ∧
      IsMinOn (NeuralNetwork.pinnLoss w_p w_b (odeResidual (harmonicOp 1 1)) 0 id
        (fun _ ↦ vec2 1 0) pts_p (fun _ : Unit ↦ 0)) Set.univ
        (fun t ↦ vec2 (Real.cos t) (-Real.sin t)) :=
  ⟨pinnLoss_eq_zero_of_isODESolutionOn w_p w_b isODESolutionOn_harmonic_unit hpts,
   isMinOn_pinnLoss_of_isODESolutionOn hwp hwb isODESolutionOn_harmonic_unit hpts⟩

/-- Unscaled velocity candidate `(cos(ω t), -sin(ω t))` omitting the `ω` prefactor. -/
@[expose] noncomputable def harmonicUnscaledCandidate (ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.cos (ω * t)) (-Real.sin (ω * t))
lemma harmonicUnscaledCandidate_def (ω t : ℝ) :
    harmonicUnscaledCandidate ω t = vec2 (Real.cos (ω * t)) (-Real.sin (ω * t)) := rfl
@[simp, grind =] lemma harmonicUnscaledCandidate_apply_zero (ω t : ℝ) :
    harmonicUnscaledCandidate ω t 0 = Real.cos (ω * t) := rfl
@[simp, grind =] lemma harmonicUnscaledCandidate_apply_one (ω t : ℝ) :
    harmonicUnscaledCandidate ω t 1 = -Real.sin (ω * t) := rfl

/-- Exact ODE residual of `harmonicUnscaledCandidate ω` under `harmonicFreqOp ω`. -/
theorem odeResidual_harmonicUnscaledCandidate (ω t : ℝ) :
    odeResidual (harmonicFreqOp ω) (harmonicUnscaledCandidate ω) t =
      vec2 ((1 - ω) * Real.sin (ω * t)) ((ω ^ 2 - ω) * Real.cos (ω * t)) := by
  have hlin : HasDerivAt (fun s ↦ ω * s) ω t :=
    ((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω)
  have h0 : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t hlin).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s ↦ -Real.sin (ω * s)) (-ω * Real.cos (ω * t)) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hlin).neg).congr_deriv (by ring)
  have hd : HasDerivAt (harmonicUnscaledCandidate ω)
      (vec2 (-ω * Real.sin (ω * t)) (-ω * Real.cos (ω * t))) t := hasDerivAt_vec2 h0 h1
  rw [odeResidual_def, hd.deriv]; exact ext_fin2 (by simp; ring) (by simp; ring)

/-- At `t = 0`, the second residual component of `harmonicUnscaledCandidate ω` is `ω ^ 2 - ω`. -/
theorem odeResidual_harmonicUnscaledCandidate_zero_one (ω : ℝ) :
    odeResidual (harmonicFreqOp ω) (harmonicUnscaledCandidate ω) 0 1 = ω ^ 2 - ω := by
  rw [odeResidual_harmonicUnscaledCandidate]; simp

/-- For `0 ≤ T`, `harmonicUnscaledCandidate ω` solves `harmonicFreqOp ω` on `[0, T]` from `vec2 1 0`
if and only if `ω = 0 ∨ ω = 1`. -/
theorem isODESolutionOn_harmonicUnscaledCandidate_iff {ω T : ℝ} (hT : 0 ≤ T) :
    IsODESolutionOn (harmonicFreqOp ω) 0 T (vec2 1 0) (harmonicUnscaledCandidate ω) ↔
      ω = 0 ∨ ω = 1 := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hres1 : odeResidual (harmonicFreqOp ω) (harmonicUnscaledCandidate ω) 0 1 = 0 := by
      rw [odeResidual_eq_zero_of_isODESolutionOn hu ⟨le_rfl, hT⟩]; simp
    rw [odeResidual_harmonicUnscaledCandidate_zero_one] at hres1
    exact (mul_eq_zero.mp (show ω * (ω - 1) = 0 by linarith)).imp id sub_eq_zero.mp
  · rintro (rfl | rfl)
    · have heq : harmonicUnscaledCandidate 0 = harmonicExact 0 := by
        ext t i; fin_cases i <;> simp [harmonicUnscaledCandidate_def, harmonicExact_def]
      exact heq ▸ isODESolutionOn_harmonicExact 0 T
    · have heq : harmonicUnscaledCandidate 1 = harmonicExact 1 := by
        ext t i; fin_cases i <;> simp [harmonicUnscaledCandidate_def, harmonicExact_def]
      exact heq ▸ isODESolutionOn_harmonicExact 1 T

/-- For every `ω ∈ [1, 10]` with `ω ≠ 1`, `harmonicUnscaledCandidate ω` fails to solve
`harmonicFreqOp ω` on `[0, 12]` and has nonzero initial second-component residual. -/
theorem not_isODESolutionOn_harmonicUnscaledCandidate_of_mem_Icc {ω : ℝ}
    (hω : ω ∈ Set.Icc (1 : ℝ) 10) (hne : ω ≠ 1) :
    ¬ IsODESolutionOn (harmonicFreqOp ω) 0 12 (vec2 1 0) (harmonicUnscaledCandidate ω) ∧
      odeResidual (harmonicFreqOp ω) (harmonicUnscaledCandidate ω) 0 1 ≠ 0 := by
  have hω0 : ω ≠ 0 := by linarith [hω.1]
  rw [isODESolutionOn_harmonicUnscaledCandidate_iff (by norm_num),
    odeResidual_harmonicUnscaledCandidate_zero_one]
  refine ⟨by rintro (h0 | h1); exacts [hω0 h0, hne h1], fun hsub ↦ ?_⟩
  exact (mul_eq_zero.mp (show ω * (ω - 1) = 0 by linarith)).elim hω0 (hne ∘ sub_eq_zero.mp)

/-- Concrete counterexample at `ω = 2 ∈ [1, 10]` and `T = 12`. -/
theorem harmonicUnscaledCandidate_counterexample_two :
    (2 : ℝ) ∈ Set.Icc 1 10 ∧
      ¬ IsODESolutionOn (harmonicFreqOp 2) 0 12 (vec2 1 0) (harmonicUnscaledCandidate 2) ∧
      odeResidual (harmonicFreqOp 2) (harmonicUnscaledCandidate 2) 0 1 = 2 :=
  ⟨by norm_num,
   (not_isODESolutionOn_harmonicUnscaledCandidate_of_mem_Icc (by norm_num) (by norm_num)).1,
   by rw [odeResidual_harmonicUnscaledCandidate_zero_one]; norm_num⟩

end HarmonicOscillator

section ScalarBenchmarks

/-- Scalar ODE operator `N_op(u, r) = 1 / r²` for the charged-sphere radial potential equation. -/
@[expose] noncomputable def chargedSphereOp : ℝ → ℝ → ℝ := fun _ r ↦ 1 / r ^ 2
lemma chargedSphereOp_def (u r : ℝ) : chargedSphereOp u r = 1 / r ^ 2 := rfl
@[simp, grind =] lemma chargedSphereOp_apply (u r : ℝ) : chargedSphereOp u r = 1 / r ^ 2 := rfl

/-- Exact radial Coulomb potential `1 / r` outside a charged sphere. -/
@[expose] noncomputable def chargedSphereExact (r : ℝ) : ℝ := 1 / r
lemma chargedSphereExact_def (r : ℝ) : chargedSphereExact r = 1 / r := rfl
@[simp, grind =] lemma chargedSphereExact_apply (r : ℝ) : chargedSphereExact r = 1 / r := rfl

/-- For `0 < a`, `chargedSphereExact` solves `chargedSphereOp` on `[a, R]` with `u(a) = 1 / a`. -/
theorem isScalarODESolutionOn_chargedSphereExact {a : ℝ} (ha : 0 < a) (R : ℝ) :
    IsScalarODESolutionOn chargedSphereOp a R (1 / a) chargedSphereExact := by
  refine ⟨rfl, fun r hr ↦ ?_⟩
  have heq : chargedSphereExact = Inv.inv := funext one_div
  rw [heq]; exact (hasDerivAt_inv (lt_of_lt_of_le ha hr.1).ne').congr_deriv (by simp [one_div])

/-- Global uniqueness on `[a, R]` (`0 < a`, `a ≤ R`) for the charged-sphere potential IVP. -/
theorem eqOn_chargedSphereExact_of_isScalarODESolutionOn {a R : ℝ} (ha : 0 < a) (haR : a ≤ R)
    {u : ℝ → ℝ} (hu : IsScalarODESolutionOn chargedSphereOp a R (1 / a) u) :
    Set.EqOn u chargedSphereExact (Set.Icc a R) := by
  have hex := isScalarODESolutionOn_chargedSphereExact ha R
  intro r hr
  have hd : ∀ s ∈ Set.Icc a R, HasDerivAt (u - chargedSphereExact) 0 s := fun s hs ↦
    ((hu.2 s hs).sub (hex.2 s hs)).congr_deriv (sub_self _)
  simpa [Pi.sub_apply, hu.1, hex.1, sub_eq_zero] using
    eq_of_hasDerivAt_zero_on_Icc hd ⟨le_rfl, haR⟩ hr

/-- Benchmark instantiation of the charged-sphere IVP at `a = 1 / 100` and `R = 10`. -/
theorem isScalarODESolutionOn_chargedSphere_benchmark :
    IsScalarODESolutionOn chargedSphereOp (1 / 100) 10 100 chargedSphereExact ∧
      ∀ u : ℝ → ℝ, IsScalarODESolutionOn chargedSphereOp (1 / 100) 10 100 u →
        Set.EqOn u chargedSphereExact (Set.Icc (1 / 100) 10) := by
  have ha : (0 : ℝ) < 1 / 100 := by norm_num
  have hex := isScalarODESolutionOn_chargedSphereExact ha 10; norm_num at hex
  refine ⟨hex, fun u hu ↦ eqOn_chargedSphereExact_of_isScalarODESolutionOn ha (by norm_num) ?_⟩
  norm_num; exact hu

/-- Zero `NeuralNetwork.pinnLoss` and global optimality (`IsMinOn`) of `chargedSphereExact`. -/
theorem isMinOn_pinnLoss_chargedSphereExact {ι_p : Type*} [Fintype ι_p] {a R w_p w_b : ℝ}
    (ha : 0 < a) (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) {pts_p : ι_p → ℝ}
    (hpts : ∀ i, pts_p i ∈ Set.Icc a R) :
    NeuralNetwork.pinnLoss w_p w_b (scalarODEResidual chargedSphereOp) 0 id
        (fun _ ↦ 1 / a) pts_p (fun _ : Unit ↦ a) chargedSphereExact = 0 ∧
      IsMinOn (NeuralNetwork.pinnLoss w_p w_b (scalarODEResidual chargedSphereOp) 0 id
        (fun _ ↦ 1 / a) pts_p (fun _ : Unit ↦ a)) Set.univ chargedSphereExact :=
  isMinOn_pinnLoss_of_isScalarODESolutionOn hwp hwb (isScalarODESolutionOn_chargedSphereExact ha R)
    hpts

/-- Scalar ODE operator `N_op(u, x) = -Ω` for the charged-plane potential equation `du/dx = Ω`. -/
@[expose] def chargedPlaneOp (Ω : ℝ) : ℝ → ℝ → ℝ := fun _ _ ↦ -Ω
lemma chargedPlaneOp_def (Ω u x : ℝ) : chargedPlaneOp Ω u x = -Ω := rfl
@[simp, grind =] lemma chargedPlaneOp_apply (Ω u x : ℝ) : chargedPlaneOp Ω u x = -Ω := rfl

/-- Exact linear potential `Ω * x` of a uniformly charged plane. -/
@[expose] def chargedPlaneExact (Ω x : ℝ) : ℝ := Ω * x
lemma chargedPlaneExact_def (Ω x : ℝ) : chargedPlaneExact Ω x = Ω * x := rfl
@[simp, grind =] lemma chargedPlaneExact_apply (Ω x : ℝ) : chargedPlaneExact Ω x = Ω * x := rfl

/-- `chargedPlaneExact Ω` solves `chargedPlaneOp Ω` on `[0, X]` with `u(0) = 0`. -/
theorem isScalarODESolutionOn_chargedPlaneExact (Ω X : ℝ) :
    IsScalarODESolutionOn (chargedPlaneOp Ω) 0 X 0 (chargedPlaneExact Ω) :=
  ⟨by simp, fun x _ ↦ ((hasDerivAt_id x).const_mul Ω).congr_deriv (by simp)⟩

/-- Global uniqueness on `[0, X]` (`0 ≤ X`) for the charged-plane potential IVP. -/
theorem eqOn_chargedPlaneExact_of_isScalarODESolutionOn {Ω X : ℝ} (hX : 0 ≤ X) {u : ℝ → ℝ}
    (hu : IsScalarODESolutionOn (chargedPlaneOp Ω) 0 X 0 u) :
    Set.EqOn u (chargedPlaneExact Ω) (Set.Icc 0 X) := by
  have hex := isScalarODESolutionOn_chargedPlaneExact Ω X
  intro x hx
  have hd : ∀ s ∈ Set.Icc 0 X, HasDerivAt (u - chargedPlaneExact Ω) 0 s := fun s hs ↦
    ((hu.2 s hs).sub (hex.2 s hs)).congr_deriv (sub_self _)
  simpa [Pi.sub_apply, hu.1, hex.1, sub_eq_zero] using
    eq_of_hasDerivAt_zero_on_Icc hd ⟨le_rfl, hX⟩ hx

/-- Benchmark instantiation of the charged-plane IVP at `Ω = 10` and `X = 100`. -/
theorem isScalarODESolutionOn_chargedPlane_benchmark :
    IsScalarODESolutionOn (chargedPlaneOp 10) 0 100 0 (chargedPlaneExact 10) ∧
      ∀ u : ℝ → ℝ, IsScalarODESolutionOn (chargedPlaneOp 10) 0 100 0 u →
        Set.EqOn u (chargedPlaneExact 10) (Set.Icc 0 100) :=
  ⟨isScalarODESolutionOn_chargedPlaneExact 10 100,
   fun _ hu ↦ eqOn_chargedPlaneExact_of_isScalarODESolutionOn (by norm_num) hu⟩

/-- Zero `NeuralNetwork.pinnLoss` and global optimality (`IsMinOn`) of `chargedPlaneExact Ω`. -/
theorem isMinOn_pinnLoss_chargedPlaneExact {ι_p : Type*} [Fintype ι_p] (Ω X : ℝ) {w_p w_b : ℝ}
    (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) {pts_p : ι_p → ℝ} (hpts : ∀ i, pts_p i ∈ Set.Icc 0 X) :
    NeuralNetwork.pinnLoss w_p w_b (scalarODEResidual (chargedPlaneOp Ω)) 0 id
        (fun _ ↦ 0) pts_p (fun _ : Unit ↦ 0) (chargedPlaneExact Ω) = 0 ∧
      IsMinOn (NeuralNetwork.pinnLoss w_p w_b (scalarODEResidual (chargedPlaneOp Ω)) 0 id
        (fun _ ↦ 0) pts_p (fun _ : Unit ↦ 0)) Set.univ (chargedPlaneExact Ω) :=
  isMinOn_pinnLoss_of_isScalarODESolutionOn hwp hwb (isScalarODESolutionOn_chargedPlaneExact Ω X)
    hpts

/-- Scalar ODE operator `N_op(u, t) = -u` for the exponential growth equation `du/dt = u`. -/
@[expose] def expGrowthOp : ℝ → ℝ → ℝ := fun u _ ↦ -u
lemma expGrowthOp_def (u t : ℝ) : expGrowthOp u t = -u := rfl
@[simp, grind =] lemma expGrowthOp_apply (u t : ℝ) : expGrowthOp u t = -u := rfl

/-- `Real.exp` solves `expGrowthOp` on `[0, T]` with `u(0) = 1` for every `T : ℝ`. -/
theorem isScalarODESolutionOn_exp (T : ℝ) : IsScalarODESolutionOn expGrowthOp 0 T 1 Real.exp :=
  ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).congr_deriv (by simp)⟩

/-- Global uniqueness on `[0, T]` (`0 ≤ T`) for `expGrowthOp` via `t ↦ Real.exp (-t) * u t`. -/
theorem eqOn_exp_of_isScalarODESolutionOn {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : IsScalarODESolutionOn expGrowthOp 0 T 1 u) : Set.EqOn u Real.exp (Set.Icc 0 T) := by
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun r ↦ Real.exp (-r) * u r) 0 s := fun s hs ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    exact (hexp.mul ((hu.2 s hs).congr_deriv (neg_neg _))).congr_deriv (by ring)
  intro t ht
  have heq := eq_of_hasDerivAt_zero_on_Icc hd ⟨le_rfl, hT⟩ ht
  simp only [neg_zero, Real.exp_zero, one_mul, hu.1] at heq
  rw [show u t = Real.exp t * (Real.exp (-t) * u t) by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul], heq, mul_one]

/-- Multi-scale endpoint ratio `u T / u 0 = Real.exp T` for any `expGrowthOp` solution (`0 ≤ T`). -/
theorem endpoint_ratio_of_isScalarODESolutionOn_expGrowth {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : IsScalarODESolutionOn expGrowthOp 0 T 1 u) : u T / u 0 = Real.exp T := by
  rw [eqOn_exp_of_isScalarODESolutionOn hT hu ⟨hT, le_rfl⟩, hu.1, div_one]

/-- Instantiation of the exponential-growth benchmark at `T = 5`. -/
theorem isScalarODESolutionOn_exp_five :
    IsScalarODESolutionOn expGrowthOp 0 5 1 Real.exp ∧ Real.exp 5 / Real.exp 0 = Real.exp 5 :=
  ⟨isScalarODESolutionOn_exp 5,
   endpoint_ratio_of_isScalarODESolutionOn_expGrowth (by norm_num) (isScalarODESolutionOn_exp 5)⟩

/-- Instantiation of the exponential-growth benchmark at `T = 10`. -/
theorem isScalarODESolutionOn_exp_ten :
    IsScalarODESolutionOn expGrowthOp 0 10 1 Real.exp ∧ Real.exp 10 / Real.exp 0 = Real.exp 10 :=
  ⟨isScalarODESolutionOn_exp 10,
   endpoint_ratio_of_isScalarODESolutionOn_expGrowth (by norm_num) (isScalarODESolutionOn_exp 10)⟩

end ScalarBenchmarks

section RelativisticSlingshot

/-- Relativistic Lorentz factor `γ = √(1 + (u_y² + u_z²) + u_x²)`. -/
@[expose]
noncomputable def relGamma (ux uy uz : ℝ) : ℝ := Real.sqrt (1 + (uy ^ 2 + uz ^ 2) + ux ^ 2)
lemma relGamma_def (ux uy uz : ℝ) :
    relGamma ux uy uz = Real.sqrt (1 + (uy ^ 2 + uz ^ 2) + ux ^ 2) := rfl
private lemma relGamma_sq (ux uy uz : ℝ) :
    relGamma ux uy uz ^ 2 = 1 + (uy ^ 2 + uz ^ 2) + ux ^ 2 := Real.sq_sqrt (by positivity)

/-- Light-cone momentum invariant `h = γ - u_x`. -/
@[expose] noncomputable def lightConeH (ux uy uz : ℝ) : ℝ := relGamma ux uy uz - ux
lemma lightConeH_def (ux uy uz : ℝ) : lightConeH ux uy uz = relGamma ux uy uz - ux := rfl

/-- Strict positivity `0 < lightConeH ux uy uz` for all `ux uy uz : ℝ`. -/
theorem lightConeH_pos (ux uy uz : ℝ) : 0 < lightConeH ux uy uz := by
  rw [lightConeH_def]
  have hnonneg : 0 ≤ relGamma ux uy uz := Real.sqrt_nonneg _
  by_contra! hle; nlinarith [relGamma_sq ux uy uz, sq_nonneg uy, sq_nonneg uz]

/-- Reconstruction of longitudinal four-velocity `ux` from `lightConeH ux uy uz`. -/
theorem ux_eq_of_lightConeH (ux uy uz : ℝ) :
    ux = (1 + (uy ^ 2 + uz ^ 2) - lightConeH ux uy uz ^ 2) / (2 * lightConeH ux uy uz) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero (lightConeH_pos ux uy uz).ne'), lightConeH_def]
  linear_combination relGamma_sq ux uy uz

/-- Reconstruction of `relGamma ux uy uz` from `lightConeH ux uy uz` and `uy ^ 2 + uz ^ 2`. -/
theorem relGamma_eq_of_lightConeH (ux uy uz : ℝ) :
    relGamma ux uy uz =
      (1 + (uy ^ 2 + uz ^ 2) + lightConeH ux uy uz ^ 2) / (2 * lightConeH ux uy uz) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero (lightConeH_pos ux uy uz).ne'), lightConeH_def]
  linear_combination relGamma_sq ux uy uz

/-- Auxiliary longitudinal phase-velocity ratio `b = (1 + uPerpSq - h²) / (2 h²)`. -/
@[expose] noncomputable def slingshotB (uPerpSq h : ℝ) : ℝ := (1 + uPerpSq - h ^ 2) / (2 * h ^ 2)
lemma slingshotB_def (uPerpSq h : ℝ) :
    slingshotB uPerpSq h = (1 + uPerpSq - h ^ 2) / (2 * h ^ 2) := rfl
@[simp, grind =] lemma slingshotB_apply (uPerpSq h : ℝ) :
    slingshotB uPerpSq h = (1 + uPerpSq - h ^ 2) / (2 * h ^ 2) := rfl

/-- Identity `1 + slingshotB uPerpSq h = (1 + uPerpSq + h²) / (2 h²)` for `h ≠ 0`. -/
theorem one_add_slingshotB_eq {h : ℝ} (hh : h ≠ 0) (uPerpSq : ℝ) :
    1 + slingshotB uPerpSq h = (1 + uPerpSq + h ^ 2) / (2 * h ^ 2) := by
  rw [slingshotB_def]; field_simp [hh]; ring

/-- Strict positivity `0 < 1 + slingshotB uPerpSq h` whenever `0 ≤ uPerpSq` and `h ≠ 0`. -/
theorem one_add_slingshotB_pos {uPerpSq h : ℝ} (hu : 0 ≤ uPerpSq) (hh : h ≠ 0) :
    0 < 1 + slingshotB uPerpSq h := by
  rw [one_add_slingshotB_eq hh]
  have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  exact div_pos (by linarith) (by linarith)

/-- Identity `1 - b / (1 + b) = 1 / (1 + b)` for `b = slingshotB uPerpSq h` (`0 ≤ uPerpSq`,
`h ≠ 0`). -/
theorem one_sub_slingshotB_div_one_add {uPerpSq h : ℝ} (hu : 0 ≤ uPerpSq) (hh : h ≠ 0) :
    1 - slingshotB uPerpSq h / (1 + slingshotB uPerpSq h) = 1 / (1 + slingshotB uPerpSq h) := by
  have hne : 1 + slingshotB uPerpSq h ≠ 0 := (one_add_slingshotB_pos hu hh).ne'
  field_simp [hne]; ring

/-- Subluminal positivity `0 < 1 - b / (1 + b)` for `b = slingshotB uPerpSq h` (`0 ≤ uPerpSq`,
`h ≠ 0`). -/
theorem one_sub_slingshotB_div_pos {uPerpSq h : ℝ} (hu : 0 ≤ uPerpSq) (hh : h ≠ 0) :
    0 < 1 - slingshotB uPerpSq h / (1 + slingshotB uPerpSq h) := by
  rw [one_sub_slingshotB_div_one_add hu hh]; exact one_div_pos.mpr (one_add_slingshotB_pos hu hh)

/-- Implicit-velocity equivalence `v = b * (1 - v) ↔ v = b / (1 + b)` whenever `1 + b ≠ 0`. -/
theorem eq_mul_one_sub_iff_eq_div {v b : ℝ} (hb : 1 + b ≠ 0) :
    v = b * (1 - v) ↔ v = b / (1 + b) := by rw [eq_div_iff hb]; constructor <;> intro h <;> linarith

/-- `y`-component `a₀ sin(2π t / T_L) sin²(π t / T)` of the circularly polarized laser pulse. -/
@[expose] noncomputable def laserAy (a₀ T_L T t : ℝ) : ℝ :=
  a₀ * Real.sin (2 * Real.pi * t / T_L) * Real.sin (Real.pi * t / T) ^ 2
lemma laserAy_def (a₀ T_L T t : ℝ) :
    laserAy a₀ T_L T t = a₀ * Real.sin (2 * Real.pi * t / T_L) * Real.sin (Real.pi * t / T) ^ 2 :=
  rfl

/-- `z`-component `a₀ cos(2π t / T_L) sin²(π t / T)` of the circularly polarized laser pulse. -/
@[expose] noncomputable def laserAz (a₀ T_L T t : ℝ) : ℝ :=
  a₀ * Real.cos (2 * Real.pi * t / T_L) * Real.sin (Real.pi * t / T) ^ 2
lemma laserAz_def (a₀ T_L T t : ℝ) :
    laserAz a₀ T_L T t = a₀ * Real.cos (2 * Real.pi * t / T_L) * Real.sin (Real.pi * t / T) ^ 2 :=
  rfl

/-- Longitudinal electrostatic restoring field `E_x(x) = ε tanh(x / (4 l'))` of the plasma foil. -/
@[expose] noncomputable def foilEx (ε l' x : ℝ) : ℝ := ε * Real.tanh (x / (4 * l'))
lemma foilEx_def (ε l' x : ℝ) : foilEx ε l' x = ε * Real.tanh (x / (4 * l')) := rfl

/-- Normalized longitudinal electrostatic field `Ẽ_x(x) = tanh(x / (4 l'))`. -/
@[expose] noncomputable def normFoilEx (l' x : ℝ) : ℝ := Real.tanh (x / (4 * l'))
lemma normFoilEx_def (l' x : ℝ) : normFoilEx l' x = Real.tanh (x / (4 * l')) := rfl
@[simp, grind =] lemma foilEx_eq_mul_normFoilEx (ε l' x : ℝ) :
    foilEx ε l' x = ε * normFoilEx l' x := rfl

/-- Right-hand side vector field of the relativistic slingshot system in light-cone phase `ξ`. -/
@[expose] noncomputable def slingshotXiField (ε l' : ℝ) (ay az : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (ξ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let uPerpSq := (ay ξ - ε * v 2) ^ 2 + (az ξ - ε * v 3) ^ 2
  vec4 (foilEx ε l' (v 1) - ε * (uPerpSq / (1 + uPerpSq))) (slingshotB uPerpSq (v 0))
    ((ay ξ - ε * v 2) / v 0) ((az ξ - ε * v 3) / v 0)
lemma slingshotXiField_def (ε l' : ℝ) (ay az : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (ξ : ℝ) :
    slingshotXiField ε l' ay az v ξ =
      let uPerpSq := (ay ξ - ε * v 2) ^ 2 + (az ξ - ε * v 3) ^ 2
      vec4 (foilEx ε l' (v 1) - ε * (uPerpSq / (1 + uPerpSq))) (slingshotB uPerpSq (v 0))
        ((ay ξ - ε * v 2) / v 0) ((az ξ - ε * v 3) / v 0) := rfl

/-- Right-hand side vector field of the unnormalized laboratory-time (`t`) slingshot system. -/
@[expose] noncomputable def slingshotField (ε l' : ℝ) (ay az : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let uPerpSq := (ay t - ε * v 2) ^ 2 + (az t - ε * v 3) ^ 2
  let b := slingshotB uPerpSq (v 0)
  vec4 ((foilEx ε l' (v 1) - ε * (uPerpSq / (1 + uPerpSq))) * (1 / (1 + b))) (b / (1 + b))
    ((ay t - ε * v 2) / (v 0 * (1 + b))) ((az t - ε * v 3) / (v 0 * (1 + b)))
lemma slingshotField_def (ε l' : ℝ) (ay az : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    slingshotField ε l' ay az v t =
      let uPerpSq := (ay t - ε * v 2) ^ 2 + (az t - ε * v 3) ^ 2
      let b := slingshotB uPerpSq (v 0)
      vec4 ((foilEx ε l' (v 1) - ε * (uPerpSq / (1 + uPerpSq))) * (1 / (1 + b))) (b / (1 + b))
        ((ay t - ε * v 2) / (v 0 * (1 + b))) ((az t - ε * v 3) / (v 0 * (1 + b))) := rfl

/-- ODE operator `N_op(v, t) = -slingshotField ε l' ay az v t` for the unnormalized slingshot. -/
@[expose] noncomputable def slingshotOp (ε l' : ℝ) (ay az : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4) :=
  fun v t ↦ -slingshotField ε l' ay az v t
lemma slingshotOp_def (ε l' : ℝ) (ay az : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    slingshotOp ε l' ay az v t = -slingshotField ε l' ay az v t := rfl

/-- Right-hand side vector field of the `ε`-normalized laboratory-time slingshot system. -/
@[expose] noncomputable def slingshotNormField (ε l' : ℝ) (ay az : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let uPerpSq := (ay t - v 2) ^ 2 + (az t - v 3) ^ 2
  let b := slingshotB uPerpSq (ε * v 0)
  vec4 ((normFoilEx l' (v 1) - uPerpSq / (1 + uPerpSq)) * (1 / (1 + b))) (b / (1 + b))
    ((ay t - v 2) / (v 0 * (1 + b))) ((az t - v 3) / (v 0 * (1 + b)))
lemma slingshotNormField_def (ε l' : ℝ) (ay az : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    slingshotNormField ε l' ay az v t =
      let uPerpSq := (ay t - v 2) ^ 2 + (az t - v 3) ^ 2
      let b := slingshotB uPerpSq (ε * v 0)
      vec4 ((normFoilEx l' (v 1) - uPerpSq / (1 + uPerpSq)) * (1 / (1 + b))) (b / (1 + b))
        ((ay t - v 2) / (v 0 * (1 + b))) ((az t - v 3) / (v 0 * (1 + b))) := rfl

/-- ODE operator `N_op(ṽ, t) = -slingshotNormField ε l' ay az ṽ t` for the normalized
slingshot. -/
@[expose] noncomputable def slingshotNormOp (ε l' : ℝ) (ay az : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4) :=
  fun v t ↦ -slingshotNormField ε l' ay az v t
lemma slingshotNormOp_def (ε l' : ℝ) (ay az : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    slingshotNormOp ε l' ay az v t = -slingshotNormField ε l' ay az v t := rfl

/-- Coordinate change from `ξ(t) = t - x(t)` to laboratory time `t`: if `U = (H, X, Y, Z)` solves
`slingshotXiField` at `ξ t` with `U (ξ t) 0 ≠ 0`, `U (ξ t) 1 = x t`, and
`HasDerivAt x (b / (1 + b)) t`, then `(H ∘ ξ, x, Y ∘ ξ, Z ∘ ξ)` satisfies `slingshotField`
at `t`. -/
theorem hasDerivAt_slingshot_of_xi {ε l' t : ℝ} {ay az : ℝ → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin 4)} {x : ℝ → ℝ}
    (hU : HasDerivAt U (slingshotXiField ε l' ay az (U (t - x t)) (t - x t)) (t - x t))
    (hh : U (t - x t) 0 ≠ 0) (hx_val : U (t - x t) 1 = x t)
    (hx : HasDerivAt x
      (let uPerpSq := (ay (t - x t) - ε * U (t - x t) 2) ^ 2 +
        (az (t - x t) - ε * U (t - x t) 3) ^ 2
       let b := slingshotB uPerpSq (U (t - x t) 0)
       b / (1 + b)) t) :
    HasDerivAt (fun s ↦ vec4 (U (s - x s) 0) (x s) (U (s - x s) 2) (U (s - x s) 3))
      (slingshotField ε l' (fun s ↦ ay (s - x s)) (fun s ↦ az (s - x s))
        (vec4 (U (t - x t) 0) (x t) (U (t - x t) 2) (U (t - x t) 3)) t) t := by
  set ξ : ℝ → ℝ := fun s ↦ s - x s
  set uPerpSq : ℝ := (ay (ξ t) - ε * U (ξ t) 2) ^ 2 + (az (ξ t) - ε * U (ξ t) 3) ^ 2
  set b : ℝ := slingshotB uPerpSq (U (ξ t) 0)
  have hξ : HasDerivAt ξ (1 / (1 + b)) t := ((hasDerivAt_id t).sub hx).congr_deriv
    (one_sub_slingshotB_div_one_add (by positivity) hh)
  have hcomp := hasDerivAt_euclidean_iff.mp (hU.scomp t hξ)
  have hv4 : HasDerivAt (fun s ↦ vec4 (U (ξ s) 0) (x s) (U (ξ s) 2) (U (ξ s) 3))
      (vec4 (((1 / (1 + b)) • slingshotXiField ε l' ay az (U (ξ t)) (ξ t)) 0) (b / (1 + b))
        (((1 / (1 + b)) • slingshotXiField ε l' ay az (U (ξ t)) (ξ t)) 2)
        (((1 / (1 + b)) • slingshotXiField ε l' ay az (U (ξ t)) (ξ t)) 3)) t := by
    rw [hasDerivAt_euclidean_iff]; intro i; fin_cases i; exacts [hcomp 0, hx, hcomp 2, hcomp 3]
  refine hv4.congr_deriv (ext_fin4 ?_ rfl ?_ ?_)
  · simp only [PiLp.smul_apply, smul_eq_mul, slingshotXiField, slingshotField, vec4_zero,
      vec4_one, vec4_two, vec4_three, hx_val, ξ, uPerpSq, b]; ring
  · simp only [PiLp.smul_apply, smul_eq_mul, slingshotXiField, slingshotField, vec4_zero,
      vec4_two, vec4_three, ξ, uPerpSq, b]; rw [div_mul_div_comm, one_mul, mul_comm (1 + b)]
  · simp only [PiLp.smul_apply, smul_eq_mul, slingshotXiField, slingshotField, vec4_zero,
      vec4_two, vec4_three, ξ, uPerpSq, b]; rw [div_mul_div_comm, one_mul, mul_comm (1 + b)]

/-- Diagonal normalization `(h, x, y, z) ↦ (h / ε, x, ε y, ε z)` on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] noncomputable def slingshotScale (ε : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) := vec4 (v 0 / ε) (v 1) (ε * v 2) (ε * v 3)
lemma slingshotScale_def (ε : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    slingshotScale ε v = vec4 (v 0 / ε) (v 1) (ε * v 2) (ε * v 3) := rfl
@[simp, grind =] lemma slingshotScale_apply_zero (ε : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    slingshotScale ε v 0 = v 0 / ε := rfl
@[simp, grind =] lemma slingshotScale_apply_one (ε : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    slingshotScale ε v 1 = v 1 := rfl
@[simp, grind =] lemma slingshotScale_apply_two (ε : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    slingshotScale ε v 2 = ε * v 2 := rfl
@[simp, grind =] lemma slingshotScale_apply_three (ε : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    slingshotScale ε v 3 = ε * v 3 := rfl
@[simp, grind =] theorem slingshotScale_inv_left {ε : ℝ} (hε : ε ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) : slingshotScale ε⁻¹ (slingshotScale ε v) = v :=
  ext_fin4 (by simp [div_inv_eq_mul, div_mul_cancel₀ _ hε]) rfl
    (by simp [inv_mul_cancel_left₀ hε]) (by simp [inv_mul_cancel_left₀ hε])
@[simp, grind =] theorem slingshotScale_inv_right {ε : ℝ} (hε : ε ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) : slingshotScale ε (slingshotScale ε⁻¹ v) = v := by
  simpa using slingshotScale_inv_left (inv_ne_zero hε) v

/-- For `ε ≠ 0`, `slingshotScale ε` is a bijection with inverse `slingshotScale ε⁻¹`. -/
theorem bijective_slingshotScale {ε : ℝ} (hε : ε ≠ 0) : Function.Bijective (slingshotScale ε) :=
  ⟨Function.LeftInverse.injective (slingshotScale_inv_left hε),
   Function.RightInverse.surjective (slingshotScale_inv_right hε)⟩

private lemma slingshotScale_slingshotField {ε : ℝ} (hε : ε ≠ 0) (l' : ℝ) (ay az : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    slingshotScale ε (slingshotField ε l' ay az v t) =
      slingshotNormField ε l' ay az (slingshotScale ε v) t := by
  have hmul : ε * (v 0 / ε) = v 0 := mul_div_cancel₀ (v 0) hε
  refine ext_fin4 ?_ (by simp [slingshotField, slingshotNormField, hmul]) ?_ ?_
  · simp only [slingshotScale_apply_zero, slingshotField, slingshotNormField, foilEx_def,
      normFoilEx_def, slingshotScale_apply_one, slingshotScale_apply_two,
      slingshotScale_apply_three, vec4_zero, hmul]; field_simp [hε]
  · simp only [slingshotScale_apply_two, slingshotField, slingshotNormField,
      slingshotScale_apply_zero, slingshotScale_apply_three, vec4_two, hmul]
    rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_comm (ay t - ε * v 2) ε, mul_div_assoc]
  · simp only [slingshotScale_apply_three, slingshotField, slingshotNormField,
      slingshotScale_apply_zero, slingshotScale_apply_two, vec4_three, hmul]
    rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_comm (az t - ε * v 3) ε, mul_div_assoc]

private lemma hasDerivAt_slingshotScale_comp (ε : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} {w : EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (h : HasDerivAt u w t) : HasDerivAt (slingshotScale ε ∘ u) (slingshotScale ε w) t := by
  simp only [hasDerivAt_euclidean_iff, Function.comp_def] at h ⊢
  intro i; fin_cases i; exacts [(h 0).div_const ε, h 1, (h 2).const_mul ε, (h 3).const_mul ε]

/-- Normalization equivalence on any set `S : Set ℝ` for `ε ≠ 0`. -/
theorem hasDerivAt_slingshot_on_iff_norm {ε : ℝ} (hε : ε ≠ 0) (l' : ℝ) (ay az : ℝ → ℝ)
    (S : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    ((∀ t ∈ S, HasDerivAt u (-slingshotOp ε l' ay az (u t) t) t) ∧ ∀ t ∈ S, u t 0 ≠ 0) ↔
      ((∀ t ∈ S, HasDerivAt (slingshotScale ε ∘ u)
          (-slingshotNormOp ε l' ay az ((slingshotScale ε ∘ u) t) t) t) ∧
        ∀ t ∈ S, (slingshotScale ε (u t)) 0 ≠ 0) := by
  refine and_congr (forall₂_congr fun t _ ↦ ?_)
    (forall₂_congr fun t _ ↦ ⟨fun h0 ↦ div_ne_zero h0 hε, fun h0 hu0 ↦ h0 (by simp [hu0])⟩)
  simp only [slingshotOp, slingshotNormOp, neg_neg, Function.comp_apply,
    ← slingshotScale_slingshotField hε l' ay az (u t) t]
  refine ⟨hasDerivAt_slingshotScale_comp ε, fun h ↦ ?_⟩
  have h' := hasDerivAt_slingshotScale_comp ε⁻¹ h
  have hfun : slingshotScale ε⁻¹ ∘ (slingshotScale ε ∘ u) = u :=
    funext fun s ↦ slingshotScale_inv_left hε (u s)
  rwa [hfun, slingshotScale_inv_left hε] at h'

/-- Benchmark instantiation at `ε = 4π`, `l' = (1 / 100) * (2π)`, `T_L = 1`, `T = 4`, and initial
rest state `vec4 1 0 0 0`. -/
theorem isODESolutionOn_slingshot_benchmark_iff (a₀ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    (IsODESolutionOn
        (slingshotOp (4 * Real.pi) ((1 / 100) * (2 * Real.pi))
          (laserAy a₀ 1 4) (laserAz a₀ 1 4)) 0 4 (vec4 1 0 0 0) u ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 4, u t 0 ≠ 0) ↔
    (IsODESolutionOn
        (slingshotNormOp (4 * Real.pi) ((1 / 100) * (2 * Real.pi))
          (laserAy a₀ 1 4) (laserAz a₀ 1 4))
        0 4 (vec4 (1 / (4 * Real.pi)) 0 0 0) (slingshotScale (4 * Real.pi) ∘ u) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 4, (slingshotScale (4 * Real.pi) (u t)) 0 ≠ 0) := by
  have hε : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hinit : slingshotScale (4 * Real.pi) (vec4 1 0 0 0) = vec4 (1 / (4 * Real.pi)) 0 0 0 :=
    ext_fin4 rfl rfl (by simp) (by simp)
  simp only [isODESolutionOn_iff, Function.comp_apply, ← hinit,
    (bijective_slingshotScale hε).injective.eq_iff, and_assoc]
  exact and_congr_right fun _ ↦ hasDerivAt_slingshot_on_iff_norm hε ((1 / 100) * (2 * Real.pi))
    (laserAy a₀ 1 4) (laserAz a₀ 1 4) (Set.Icc 0 4) u

end RelativisticSlingshot

section LorenzSystem

/-- Vector field `(σ_p (y - x), x (ρ - z) - y, x y - β z)` of the Lorenz convection system. -/
@[expose] def lorenzField (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (σ_p * (u 1 - u 0)) (u 0 * (ρ - u 2) - u 1) (u 0 * u 1 - β * u 2)
lemma lorenzField_def (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ_p ρ β u =
      vec3 (σ_p * (u 1 - u 0)) (u 0 * (ρ - u 2) - u 1) (u 0 * u 1 - β * u 2) := rfl
@[simp, grind =] lemma lorenzField_apply_zero (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ_p ρ β u 0 = σ_p * (u 1 - u 0) := rfl
@[simp, grind =] lemma lorenzField_apply_one (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ_p ρ β u 1 = u 0 * (ρ - u 2) - u 1 := rfl
@[simp, grind =] lemma lorenzField_apply_two (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ_p ρ β u 2 = u 0 * u 1 - β * u 2 := rfl

/-- ODE operator `N_op(u, t) = -lorenzField σ_p ρ β u` for the Lorenz system. -/
@[expose] def lorenzOp (σ_p ρ β : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun u _ ↦ -lorenzField σ_p ρ β u
lemma lorenzOp_def (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lorenzOp σ_p ρ β u t = -lorenzField σ_p ρ β u := rfl
@[simp, grind =] lemma lorenzOp_apply (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lorenzOp σ_p ρ β u t = -lorenzField σ_p ρ β u := rfl

/-- Constant coordinate divergence `-(σ_p + 1 + β)` of `lorenzField` at every state `u`. -/
theorem lorenzField_coord_divergence (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3,
      deriv (fun s ↦ lorenzField σ_p ρ β (WithLp.toLp 2 (Function.update u.ofLp i s)) i)
        (u i)) = -(σ_p + 1 + β) := by
  rw [Fin.sum_univ_three]
  have hd0 : HasDerivAt (fun s ↦ σ_p * (u 1 - s)) (-σ_p) (u 0) :=
    (((hasDerivAt_const (u 0) (u 1)).sub (hasDerivAt_id (u 0))).const_mul σ_p).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun s ↦ u 0 * (ρ - u 2) - s) (-1) (u 1) :=
    ((hasDerivAt_const (u 1) (u 0 * (ρ - u 2))).sub (hasDerivAt_id (u 1))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s ↦ u 0 * u 1 - β * s) (-β) (u 2) :=
    ((hasDerivAt_const (u 2) (u 0 * u 1)).sub
      ((hasDerivAt_id (u 2)).const_mul β)).congr_deriv (by ring)
  change deriv (fun s ↦ σ_p * (u 1 - s)) (u 0) + deriv (fun s ↦ u 0 * (ρ - u 2) - s) (u 1) +
    deriv (fun s ↦ u 0 * u 1 - β * s) (u 2) = -(σ_p + 1 + β)
  rw [hd0.deriv, hd1.deriv, hd2.deriv]; ring

/-- At `(σ_p, ρ, β) = (10, 28, 8 / 3)`, `lorenzField` has constant divergence `-41 / 3 < 0`. -/
theorem lorenzField_coord_divergence_benchmark (u : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3,
      deriv (fun s ↦ lorenzField 10 28 (8 / 3) (WithLp.toLp 2 (Function.update u.ofLp i s)) i)
        (u i)) = -41 / 3 ∧ (-41 / 3 : ℝ) < 0 := by
  rw [lorenzField_coord_divergence]; norm_num

/-- Half-turn rotation `(x, y, z) ↦ (-x, -y, z)` around the `z`-axis on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
def lorenzFlip (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := vec3 (-u 0) (-u 1) (u 2)
lemma lorenzFlip_def (u : EuclideanSpace ℝ (Fin 3)) : lorenzFlip u = vec3 (-u 0) (-u 1) (u 2) := rfl
@[simp, grind =] lemma lorenzFlip_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzFlip u 0 = -u 0 := rfl
@[simp, grind =] lemma lorenzFlip_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzFlip u 1 = -u 1 := rfl
@[simp, grind =] lemma lorenzFlip_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzFlip u 2 = u 2 := rfl
@[simp, grind =] theorem lorenzFlip_lorenzFlip (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzFlip (lorenzFlip u) = u := ext_fin3 (neg_neg _) (neg_neg _) rfl

/-- Rotational `ℤ/2`-equivariance of `lorenzField` under `lorenzFlip`. -/
theorem lorenzField_lorenzFlip (σ_p ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ_p ρ β (lorenzFlip u) = lorenzFlip (lorenzField σ_p ρ β u) :=
  ext_fin3 (by simp; ring) (by simp; ring) (by simp)

/-- Equilibrium classification in the supercritical regime `0 < σ_p`, `0 < β`, `1 < ρ`. -/
theorem lorenzField_eq_zero_iff {σ_p ρ β : ℝ} (hσ : 0 < σ_p) (hβ : 0 < β) (hρ : 1 < ρ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ_p ρ β u = 0 ↔
      u = 0 ∨
      u = vec3 (Real.sqrt (β * (ρ - 1))) (Real.sqrt (β * (ρ - 1))) (ρ - 1) ∨
      u = vec3 (-Real.sqrt (β * (ρ - 1))) (-Real.sqrt (β * (ρ - 1))) (ρ - 1) := by
  have hpos : 0 ≤ β * (ρ - 1) := mul_nonneg hβ.le (sub_nonneg.mpr hρ.le)
  constructor
  · intro h
    have h0 : σ_p * (u 1 - u 0) = 0 := by simpa using congrArg (fun v ↦ v 0) h
    have h1 : u 0 * (ρ - u 2) - u 1 = 0 := by simpa using congrArg (fun v ↦ v 1) h
    have h2 : u 0 * u 1 - β * u 2 = 0 := by simpa using congrArg (fun v ↦ v 2) h
    have hu10 : u 1 = u 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hσ.ne')
    rcases mul_eq_zero.mp (show u 0 * (ρ - 1 - u 2) = 0 by linarith) with hu0 | hu2
    · left; rw [hu0, zero_mul] at h2
      exact ext_fin3 hu0 (hu10.trans hu0) ((mul_eq_zero.mp (by linarith)).resolve_left hβ.ne')
    · right
      have hz : u 2 = ρ - 1 := by linarith
      rw [hu10, hz] at h2
      have hsq : u 0 ^ 2 = Real.sqrt (β * (ρ - 1)) ^ 2 := by
        rw [Real.sq_sqrt hpos]; linarith [sq (u 0)]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp
        (fun hp ↦ ext_fin3 hp (hu10.trans hp) hz) (fun hm ↦ ext_fin3 hm (hu10.trans hm) hz)
  · rintro (rfl | rfl | rfl)
    · exact ext_fin3 (by simp) (by simp) (by simp)
    · exact ext_fin3 (by simp) (by simp) (by simp [← sq, Real.sq_sqrt hpos])
    · refine ext_fin3 (by simp) (by simp) ?_
      have hsq : (-Real.sqrt (β * (ρ - 1))) * (-Real.sqrt (β * (ρ - 1))) = β * (ρ - 1) := by
        rw [neg_mul_neg, ← sq, Real.sq_sqrt hpos]
      simpa [lorenzField_apply_two] using sub_eq_zero.mpr hsq

/-- Quadratic Lyapunov function `V(x, y, z) = ρ x² + σ_p y² + σ_p (z - 2 ρ)²` for Lorenz
trapping. -/
@[expose] def lorenzLyapunov (σ_p ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ρ * u 0 ^ 2 + σ_p * u 1 ^ 2 + σ_p * (u 2 - 2 * ρ) ^ 2
lemma lorenzLyapunov_def (σ_p ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunov σ_p ρ u = ρ * u 0 ^ 2 + σ_p * u 1 ^ 2 + σ_p * (u 2 - 2 * ρ) ^ 2 := rfl
@[simp, grind =] lemma lorenzLyapunov_apply (σ_p ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunov σ_p ρ u = ρ * u 0 ^ 2 + σ_p * u 1 ^ 2 + σ_p * (u 2 - 2 * ρ) ^ 2 := rfl

/-- Exact orbital derivative identity for `lorenzLyapunov` along any trajectory of `lorenzField`. -/
theorem hasDerivAt_lorenzLyapunov {σ_p ρ β t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : HasDerivAt u (lorenzField σ_p ρ β (u t)) t) :
    HasDerivAt (lorenzLyapunov σ_p ρ ∘ u)
      (-2 * σ_p * (ρ * u t 0 ^ 2 + u t 1 ^ 2 + β * (u t 2 - ρ) ^ 2 - β * ρ ^ 2)) t := by
  rw [hasDerivAt_euclidean_iff] at hu
  have hz : HasDerivAt (fun s ↦ u s 2 - 2 * ρ) (u t 0 * u t 1 - β * u t 2) t :=
    (hu 2).sub_const (2 * ρ)
  exact ((((hu 0).pow 2).const_mul ρ).add (((hu 1).pow 2).const_mul σ_p) |>.add
    ((hz.pow 2).const_mul σ_p)).congr_deriv (by simp; ring)

/-- Strict Lyapunov dissipation outside `ρ x² + y² + β (z - ρ)² ≤ β ρ²` whenever `0 < σ_p`. -/
theorem lorenzLyapunov_deriv_neg_outside_ellipsoid {σ_p ρ β t : ℝ} (hσ : 0 < σ_p)
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : HasDerivAt u (lorenzField σ_p ρ β (u t)) t)
    (hout : β * ρ ^ 2 < ρ * u t 0 ^ 2 + u t 1 ^ 2 + β * (u t 2 - ρ) ^ 2) :
    deriv (lorenzLyapunov σ_p ρ ∘ u) t < 0 := by
  rw [(hasDerivAt_lorenzLyapunov hu).deriv]; nlinarith

end LorenzSystem

end Papers.arxiv_2412_19235
