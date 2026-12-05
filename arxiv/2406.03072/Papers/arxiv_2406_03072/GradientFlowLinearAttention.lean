module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03072.LinearAttentionLoss
public import Papers.arxiv_2406_03072.EnergyFunction
public import PaperLib.Optimization.VariationalAnalysis.AnalyticGradientFlow

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

/-!
# 3D Linear-Attention Gradient Flow: Conservation, Bounded Convergence, and Unbounded Separatrix

This module formalizes, under standard Lean axioms, the continuous-time gradient flow
$\dot{\theta}_t = -\nabla L(\theta_t)$ of the optimal-bias 3D linear-attention loss
`linearAttnLoss3D` on `EuclideanSpace ℝ (Fin 3)` for interior Markov switching probabilities
`p, q ∈ (0, 1)` and context length `1 ≤ N`. It establishes `C¹` regularity, coordinate ODEs, loss
antitonicity, the 2D `ea`-plane reduction bridge, unconditional Grönwall sign/plane invariance and
conservation of `flowEnergy3D` off `eaPlane3D`, Kurdyka–Łojasiewicz convergence and limit-point
energy conservation for every bounded trajectory, and a formal counterexample proving that
unbounded non-convergent trajectories exist on `eaPlane3D` whenever `1 < p + q`.

## Main declarations

- `IsGradientFlow3D`, `isGradientFlow3D_def`, `continuous_gradient_linearAttnLoss3D`,
  `continuousOn_of_isGradientFlow3D`, `hasDerivAt_of_isGradientFlow3D`,
  `contDiffOn_of_isGradientFlow3D`, `isGradientFlow3D_iff_contDiffOn_and_derivWithin`:
  3D linear-attention gradient-flow predicate and equivalence with `C¹` curves on `[0, ∞)`.
- `hasDerivWithinAt_coord0_of_isGradientFlow3D`, `hasDerivWithinAt_coord1_of_isGradientFlow3D`,
  `hasDerivWithinAt_coord2_of_isGradientFlow3D`,
  `hasDerivWithinAt_linearAttnLoss3D_of_isGradientFlow3D`,
  `antitoneOn_linearAttnLoss3D_of_isGradientFlow3D`,
  `linearAttnLoss3D_le_init_of_isGradientFlow3D`, `gradient_linearAttnLoss3D_eaPlane`:
  coordinate ODEs, loss dissipation, and exact reduction of `∇L` to the `{w = 0}` plane.
- `coord1_eq_zero_of_isGradientFlow3D`, `coord1_pos_of_isGradientFlow3D`,
  `coord1_neg_of_isGradientFlow3D`, `mem_eaPlane3D_of_isGradientFlow3D`,
  `not_mem_eaPlane3D_of_isGradientFlow3D`, `flowEnergy3D_eq_init_of_isGradientFlow3D`,
  `flowEnergy3D_constant_and_eaPlane3D`: unconditional `w`-sign invariance, `eaPlane3D`
  invariance, and exact conservation of `flowEnergy3D` off `eaPlane3D`.
- `abs_coord1_pos_lower_bound_of_isBounded_off_eaPlane3D`,
  `gradientFlow3D_convergence_of_isBounded`, `flowEnergy3D_lim_and_eaPlane3D_of_isBounded`,
  `main_attn_of_isBounded`: positive lower bound on `|w_t|`, finite-length Kurdyka–Łojasiewicz
  convergence to a stationary point, and limit-point energy/plane conservation for every bounded
  trajectory.
- `exists_unbounded_gradientFlow3D_eaPlane`, `unbounded_gradientFlow3D_counterexample`:
  separatrix construction of an unbounded, non-convergent global forward trajectory in `eaPlane3D`
  for every `(p, q) ∈ (0, 1)²` with `1 < p + q` and `1 ≤ N`, with a concrete witness at
  `p = q = 3 / 4, N = 1`.

## Source correspondence

- `arXiv:2406.03072v1`, `learning_dynamics.tex`.
- `arXiv:2406.03072v1`, `gf_analysis_linear_attn.tex`.
- `arXiv:2406.03072v1`, `conserved_quantities.tex`.

## Formalization Notes

- In `arXiv:2406.03072v1`, `gf_analysis_linear_attn.tex` and
  `learning_dynamics.tex`, the paper asserts that for every
  `(p, q) ∈ (0, 1)²` and every initialization `θ₀ ∈ ℝ³`, the `(GF-Attention)` trajectory is bounded
  and converges to a critical point `θ_lim ∈ ℝ³`. This unrestricted claim is false whenever
  `1 < p + q`: on the invariant plane `eaPlane3D = {w = 0}`, a connectedness (shooting) argument
  produces a separatrix initialization `θ₀ = (e₀⋆, 0, -2)` whose global forward solution satisfies
  `a_t → -∞` at rate `(-a_t)³ ≥ 8 + c t` (`exists_unbounded_gradientFlow3D_eaPlane`, witnessed at
  `p = q = 3 / 4, N = 1` by `unbounded_gradientFlow3D_counterexample`). Adding boundedness of the
  forward orbit `Bornology.IsBounded (θ '' Set.Ici 0)` yields the sharp repaired convergence and
  limit-energy theorems (`gradientFlow3D_convergence_of_isBounded`,
  `flowEnergy3D_lim_and_eaPlane3D_of_isBounded`, `main_attn_of_isBounded`).
-/

public section

namespace Papers.arxiv_2406_03072

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace InnerProductSpace

/-! ### Private Euclidean, Grönwall, and `eaPlane3D` projection helpers -/

section PrivateHelpers3D

private lemma norm_coord_le_norm3D (θ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |θ i| ≤ ‖θ‖ := by
  have hsq : |θ i| ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs] <;>
      nlinarith [sq_nonneg |θ 0|, sq_nonneg |θ 1|, sq_nonneg |θ 2|]
  nlinarith [abs_nonneg (θ i), norm_nonneg θ]

private lemma norm_le_abs_add_abs2D (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y‖ ≤ |y 0| + |y 1| := by
  have hsq : ‖y‖ ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
  nlinarith [norm_nonneg y, abs_nonneg (y 0), abs_nonneg (y 1)]

private lemma vec3_eq_sum_single (x y z : ℝ) :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) =
      x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
        z • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp

private lemma gronwall_sign_on_Icc {u u' : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt u (u' s) (Set.Icc 0 T) s)
    (hbnd : ∀ s ∈ Set.Icc 0 T, |u' s| ≤ C * |u s|) :
    (u 0 = 0 → u T = 0) ∧ (0 < u 0 → 0 < u T) ∧ (u 0 < 0 → u T < 0) := by
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun s hs ↦ (hu s hs).continuousWithinAt
  have hmul_le : ∀ s ∈ Set.Icc 0 T, |u s * u' s| ≤ C * u s ^ 2 := fun s hs ↦ by
    calc |u s * u' s| = |u s| * |u' s| := abs_mul (u s) (u' s)
      _ ≤ |u s| * (C * |u s|) := mul_le_mul_of_nonneg_left (hbnd s hs) (abs_nonneg _)
      _ = C * u s ^ 2 := by rw [← sq_abs]; ring
  let gPos : ℝ → ℝ := fun s ↦ Real.exp (-2 * C * s) * u s ^ 2
  have hgPos_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt gPos
        (2 * Real.exp (-2 * C * s) * (u s * u' s - C * u s ^ 2)) (Set.Icc 0 T) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-2 * C * r))
        (-2 * C * Real.exp (-2 * C * s)) (Set.Icc 0 T) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * C * r) (-2 * C) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * C)
      exact (((Real.hasDerivAt_exp (-2 * C * s)).comp s hlin).congr_deriv (by ring))
        |>.hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun r ↦ u r ^ 2) (2 * u s * u' s) (Set.Icc 0 T) s :=
      (((hu s hs).pow 2).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
    exact (hexp.mul hsq).congr_deriv (by ring)
  have hgPos_anti : AntitoneOn gPos (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hgPos_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hgPos_deriv s (Ioo_subset_Icc_self (interior_Icc.subset hs))).mono
        interior_subset)
      fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (interior_Icc.subset hs)
    have hle : u s * u' s ≤ C * u s ^ 2 := (le_abs_self _).trans (hmul_le s hs')
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
  let gNeg : ℝ → ℝ := fun s ↦ Real.exp (2 * C * s) * u s ^ 2
  have hgNeg_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt gNeg
        (2 * Real.exp (2 * C * s) * (u s * u' s + C * u s ^ 2)) (Set.Icc 0 T) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (2 * C * r))
        (2 * C * Real.exp (2 * C * s)) (Set.Icc 0 T) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * C * r) (2 * C) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * C)
      exact (((Real.hasDerivAt_exp (2 * C * s)).comp s hlin).congr_deriv (by ring))
        |>.hasDerivWithinAt
    have hsq : HasDerivWithinAt (fun r ↦ u r ^ 2) (2 * u s * u' s) (Set.Icc 0 T) s :=
      (((hu s hs).pow 2).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
    exact (hexp.mul hsq).congr_deriv (by ring)
  have hgNeg_mono : MonotoneOn gNeg (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hgNeg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hgNeg_deriv s (Ioo_subset_Icc_self (interior_Icc.subset hs))).mono
        interior_subset)
      fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (interior_Icc.subset hs)
    have hge : -(C * u s ^ 2) ≤ u s * u' s :=
      (neg_le_neg (hmul_le s hs')).trans (neg_abs_le _)
    exact mul_nonneg (by positivity) (by linarith)
  have hzero : u 0 = 0 → u T = 0 := fun hu0 ↦ by
    have hle := hgPos_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    dsimp only [gPos] at hle
    rw [hu0, zero_pow two_ne_zero, mul_zero] at hle
    have hsq0 : u T ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hne_on : u 0 ≠ 0 → ∀ s ∈ Set.Icc 0 T, u s ≠ 0 := fun hu0 s hs hus ↦ by
    have hge := hgNeg_mono ⟨le_rfl, hT⟩ hs hs.1
    dsimp only [gNeg] at hge
    rw [mul_zero, Real.exp_zero, one_mul, hus, zero_pow two_ne_zero, mul_zero] at hge
    exact hu0 (sq_eq_zero_iff.mp (le_antisymm hge (sq_nonneg _)))
  refine ⟨hzero, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hltT : u T < 0 := lt_of_le_of_ne hle (hne_on hpos.ne' T ⟨hT, le_rfl⟩)
    obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' hT hu_cont ⟨hltT.le, hpos.le⟩
    exact hne_on hpos.ne' s hs hus
  · by_contra hge
    push Not at hge
    have hgtT : 0 < u T := lt_of_le_of_ne hge (hne_on hneg.ne T ⟨hT, le_rfl⟩).symm
    obtain ⟨s, hs, hus⟩ := intermediate_value_Icc hT hu_cont ⟨hneg.le, hgtT.le⟩
    exact hne_on hneg.ne s hs hus

private noncomputable def embedEA :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.isometryOfInner
    { toFun := fun y ↦ !₂[y 0, 0, y 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp }
    fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_three, Fin.sum_univ_two]
      change y 0 * x 0 + 0 * 0 + y 1 * x 1 = y 0 * x 0 + y 1 * x 1
      ring

private lemma embedEA_apply (y : EuclideanSpace ℝ (Fin 2)) :
    embedEA y = !₂[y 0, 0, y 1] := rfl

private noncomputable def projEA :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 0, x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private lemma projEA_apply (x : EuclideanSpace ℝ (Fin 3)) :
    projEA x = !₂[x 0, x 2] := rfl

private lemma embedEA_projEA_of_mem_eaPlane3D {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ eaPlane3D) :
    embedEA (projEA x) = x := by
  ext i
  fin_cases i
  · rfl
  · exact (mem_eaPlane3D_iff x |>.mp hx).symm
  · rfl

private lemma hasGradientAt_linearAttnLoss3D_eaPlane {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (y : EuclideanSpace ℝ (Fin 2)) :
    let e := y 0
    let a := y 1
    let d := deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2))
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ linearAttnLoss3D p q hp hq N !₂[z 0, 0, z 1])
      !₂[d * (2 * e * (1 + 2 * a * e ^ 2)), d * e ^ 4] y := by
  intro e a d
  have hcomp := (hasGradientAt_linearAttnLoss3D_phi hp hq hN (embedEA y)).hasFDerivAt.comp y
    embedEA.toContinuousLinearMap.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Fin.sum_univ_two,
    PiLp.smul_apply, smul_eq_mul, LinearIsometry.coe_toContinuousLinearMap, embedEA_apply,
    linearAttnEnergyGrad_def, linearAttnEnergy_def]
  change (v 0 * (deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) *
      (2 * e * (1 + 2 * a * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|))) +
    0 * (deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) *
      (4 * e ^ 2 * (1 + a * e ^ 2) * |(0 : ℝ)|)) +
    v 1 * (deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) *
      (e ^ 4 * (1 + 2 * 0 * |(0 : ℝ)|)))) =
    v 0 * (d * (2 * e * (1 + 2 * a * e ^ 2))) + v 1 * (d * e ^ 4)
  simp only [abs_zero, mul_zero, add_zero, mul_one, d]

end PrivateHelpers3D

/-! ### Section 1: 3D gradient-flow predicate, regularity, coordinate ODEs, and loss dissipation -/

section GradientFlow3DRegularity

/-- Forward `[0, ∞)` gradient-flow trajectory `dθ_t / dt = -∇L(θ_t)` of `linearAttnLoss3D`
starting at `θ₀ ∈ EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def IsGradientFlow3D (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ₀ : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  θ 0 = θ₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt θ (-gradient (linearAttnLoss3D p q hp hq N) (θ t)) (Set.Ici 0) t

/-- Unfolding characterization of `IsGradientFlow3D`. -/
theorem isGradientFlow3D_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ₀ : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsGradientFlow3D p q hp hq N θ₀ θ ↔
      θ 0 = θ₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt θ (-gradient (linearAttnLoss3D p q hp hq N) (θ t)) (Set.Ici 0) t :=
  Iff.rfl

/-- `gradient (linearAttnLoss3D p q hp hq N)` is globally continuous on `EuclideanSpace ℝ (Fin 3)`
for `1 ≤ N`. -/
theorem continuous_gradient_linearAttnLoss3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (gradient (linearAttnLoss3D p q hp hq N)) := by
  have hfn : gradient (linearAttnLoss3D p q hp hq N) = fun θ : EuclideanSpace ℝ (Fin 3) ↦
      (deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) *
        (2 * θ 0 * (1 + 2 * θ 2 * θ 0 ^ 2) * (1 + 2 * θ 1 * |θ 1|))) •
          EuclideanSpace.single 0 1 +
      (deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) *
        (4 * θ 0 ^ 2 * (1 + θ 2 * θ 0 ^ 2) * |θ 1|)) •
          EuclideanSpace.single 1 1 +
      (deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) *
        (θ 0 ^ 4 * (1 + 2 * θ 1 * |θ 1|))) •
          EuclideanSpace.single 2 1 := by
    ext θ i
    rw [(hasGradientAt_linearAttnLoss3D_phi hp hq hN θ).gradient]
    simp only [linearAttnEnergyGrad_def, vec3_eq_sum_single, smul_add, smul_smul]
  rw [hfn]
  have hc0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ 0 : ℝ)) :=
    PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ 1 : ℝ)) :=
    PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ 2 : ℝ)) :=
    PiLp.continuous_apply 2 _ 2
  have h1w : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦ 1 + 2 * θ 1 * |θ 1|) :=
    continuous_const.add ((continuous_const.mul hc1).mul hc1.abs)
  have h1a : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦ 1 + θ 2 * θ 0 ^ 2) :=
    continuous_const.add (hc2.mul (hc0.pow 2))
  have hcE : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      linearAttnEnergy (θ 0) (θ 1) (θ 2)) := by
    have h : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦
        θ 0 ^ 2 * (1 + θ 2 * θ 0 ^ 2) * (1 + 2 * θ 1 * |θ 1|)) :=
      ((hc0.pow 2).mul h1a).mul h1w
    exact h.congr fun θ ↦ (linearAttnEnergy_def (θ 0) (θ 1) (θ 2)).symm
  have hcd : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2))) :=
    (continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_deriv_phi hp hq E).continuousAt).comp hcE
  have h0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) *
        (2 * θ 0 * (1 + 2 * θ 2 * θ 0 ^ 2) * (1 + 2 * θ 1 * |θ 1|))) :=
    hcd.mul ((((continuous_const.mul hc0).mul
      (continuous_const.add ((continuous_const.mul hc2).mul (hc0.pow 2)))).mul h1w))
  have h1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) *
        (4 * θ 0 ^ 2 * (1 + θ 2 * θ 0 ^ 2) * |θ 1|)) :=
    hcd.mul (((continuous_const.mul (hc0.pow 2)).mul h1a).mul hc1.abs)
  have h2 : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2)) *
        (θ 0 ^ 4 * (1 + 2 * θ 1 * |θ 1|))) :=
    hcd.mul ((hc0.pow 4).mul h1w)
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

/-- Every `IsGradientFlow3D` trajectory is continuous on `[0, ∞)`. -/
theorem continuousOn_of_isGradientFlow3D {p q : ℝ} {hp : p ∈ Set.Ioo (0 : ℝ) 1}
    {hq : q ∈ Set.Ioo (0 : ℝ) 1} {N : ℕ} {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ) :
    ContinuousOn θ (Set.Ici 0) :=
  fun t ht ↦ (hθ.2 t ht).continuousWithinAt

/-- At every strictly positive time `0 < t`, an `IsGradientFlow3D` trajectory has two-sided
derivative `-gradient (linearAttnLoss3D p q hp hq N) (θ t)`. -/
theorem hasDerivAt_of_isGradientFlow3D {p q : ℝ} {hp : p ∈ Set.Ioo (0 : ℝ) 1}
    {hq : q ∈ Set.Ioo (0 : ℝ) 1} {N : ℕ} {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt θ (-gradient (linearAttnLoss3D p q hp hq N) (θ t)) t :=
  (hθ.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Every `IsGradientFlow3D` trajectory for `1 ≤ N` is `C¹` (`ContDiffOn ℝ 1`) on `[0, ∞)`. -/
theorem contDiffOn_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ) :
    ContDiffOn ℝ 1 θ (Set.Ici 0) := by
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun t ht ↦ (hθ.2 t ht).differentiableWithinAt) (by simp) ?_
  rw [contDiffOn_zero]
  let Lmap : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 3)) (1 : ℝ →L[ℝ] ℝ)
  have hcont_rhs : ContinuousOn
      (fun t : ℝ ↦ Lmap (-gradient (linearAttnLoss3D p q hp hq N) (θ t))) (Set.Ici 0) :=
    (Lmap.continuous.comp (continuous_gradient_linearAttnLoss3D hp hq hN).neg).comp_continuousOn
      (continuousOn_of_isGradientFlow3D hθ)
  refine hcont_rhs.congr fun t ht ↦ ?_
  rw [((hθ.2 t ht).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_Ici 0 t ht)]
  rfl

/-- Equivalence between `IsGradientFlow3D` and continuously differentiable (`ContDiffOn ℝ 1`)
curves on `[0, ∞)` satisfying `θ 0 = θ₀` and `derivWithin θ (Set.Ici 0) t = -∇L(θ t)` (`1 ≤ N`). -/
theorem isGradientFlow3D_iff_contDiffOn_and_derivWithin {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ₀ : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsGradientFlow3D p q hp hq N θ₀ θ ↔
      ContDiffOn ℝ 1 θ (Set.Ici 0) ∧ θ 0 = θ₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
        derivWithin θ (Set.Ici 0) t = -gradient (linearAttnLoss3D p q hp hq N) (θ t) := by
  constructor
  · intro hθ
    exact ⟨contDiffOn_of_isGradientFlow3D hp hq hN hθ, hθ.1,
      fun t ht ↦ (hθ.2 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  · rintro ⟨hcd, h0, hderiv⟩
    refine ⟨h0, fun t ht ↦ ?_⟩
    rw [← hderiv t ht]
    exact (hcd.differentiableOn one_ne_zero t ht).hasDerivWithinAt

/-- Coordinate `0` (`e_t`) ODE along any `IsGradientFlow3D` trajectory (`1 ≤ N`):
`de_t / dt = -2 * deriv (phi p q) (E_t) * e_t * (1 + 2 * a_t * e_t ^ 2) * (1 + 2 * w_t * |w_t|)`.
-/
theorem hasDerivWithinAt_coord0_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ θ s 0)
      (-deriv (phi p q) (linearAttnEnergy (θ t 0) (θ t 1) (θ t 2)) *
        (2 * θ t 0 * (1 + 2 * θ t 2 * θ t 0 ^ 2) * (1 + 2 * θ t 1 * |θ t 1|)))
      (Set.Ici 0) t := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t (hθ.2 t ht)
  refine hp0.congr_deriv ?_
  change (-gradient (linearAttnLoss3D p q hp hq N) (θ t)) 0 = _
  rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_phi hp hq hN (θ t)).gradient]
  simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def]
  change -(deriv (phi p q) (linearAttnEnergy (θ t 0) (θ t 1) (θ t 2)) *
    (2 * θ t 0 * (1 + 2 * θ t 2 * θ t 0 ^ 2) * (1 + 2 * θ t 1 * |θ t 1|))) = _
  ring

/-- Coordinate `1` (`w_t`) ODE along any `IsGradientFlow3D` trajectory (`1 ≤ N`):
`dw_t / dt = -4 * deriv (phi p q) (E_t) * e_t ^ 2 * (1 + a_t * e_t ^ 2) * |w_t|`. -/
theorem hasDerivWithinAt_coord1_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ θ s 1)
      (-deriv (phi p q) (linearAttnEnergy (θ t 0) (θ t 1) (θ t 2)) *
        (4 * θ t 0 ^ 2 * (1 + θ t 2 * θ t 0 ^ 2) * |θ t 1|))
      (Set.Ici 0) t := by
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt t (hθ.2 t ht)
  refine hp1.congr_deriv ?_
  change (-gradient (linearAttnLoss3D p q hp hq N) (θ t)) 1 = _
  rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_phi hp hq hN (θ t)).gradient]
  simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def]
  change -(deriv (phi p q) (linearAttnEnergy (θ t 0) (θ t 1) (θ t 2)) *
    (4 * θ t 0 ^ 2 * (1 + θ t 2 * θ t 0 ^ 2) * |θ t 1|)) = _
  ring

/-- Coordinate `2` (`a_t`) ODE along any `IsGradientFlow3D` trajectory (`1 ≤ N`):
`da_t / dt = -deriv (phi p q) (E_t) * e_t ^ 4 * (1 + 2 * w_t * |w_t|)`. -/
theorem hasDerivWithinAt_coord2_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ θ s 2)
      (-deriv (phi p q) (linearAttnEnergy (θ t 0) (θ t 1) (θ t 2)) *
        (θ t 0 ^ 4 * (1 + 2 * θ t 1 * |θ t 1|)))
      (Set.Ici 0) t := by
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.comp_hasDerivWithinAt t (hθ.2 t ht)
  refine hp2.congr_deriv ?_
  change (-gradient (linearAttnLoss3D p q hp hq N) (θ t)) 2 = _
  rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_phi hp hq hN (θ t)).gradient]
  simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def]
  change -(deriv (phi p q) (linearAttnEnergy (θ t 0) (θ t 1) (θ t 2)) *
    (θ t 0 ^ 4 * (1 + 2 * θ t 1 * |θ t 1|))) = _
  ring

/-- Loss dissipation identity along `IsGradientFlow3D`:
`d/dt L(θ t) = -‖gradient L (θ t)‖ ^ 2`. -/
theorem hasDerivWithinAt_linearAttnLoss3D_of_isGradientFlow3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ}
    {θ₀ : EuclideanSpace ℝ (Fin 3)} {θ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : IsGradientFlow3D p q hp hq N θ₀ θ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ linearAttnLoss3D p q hp hq N (θ s))
      (-‖gradient (linearAttnLoss3D p q hp hq N) (θ t)‖ ^ 2) (Set.Ici 0) t := by
  have hfd := hasGradientAt_iff_hasFDerivAt.mp
    (differentiable_linearAttnLoss3D hp hq N (θ t)).hasGradientAt
  refine (hfd.comp_hasDerivWithinAt t (hθ.2 t ht)).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- `linearAttnLoss3D` is antitone along every `IsGradientFlow3D` trajectory. -/
theorem antitoneOn_linearAttnLoss3D_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ) :
    AntitoneOn (fun t ↦ linearAttnLoss3D p q hp hq N (θ t)) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ HasDerivWithinAt.continuousWithinAt
      (hasDerivWithinAt_linearAttnLoss3D_of_isGradientFlow3D hp hq hθ ht))
    (fun t ht ↦ (hasDerivWithinAt_linearAttnLoss3D_of_isGradientFlow3D hp hq hθ
      (Ioi_subset_Ici_self (interior_Ici.subset ht))).mono interior_subset)
    fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)

/-- At every `t ≥ 0`, `linearAttnLoss3D p q hp hq N (θ t) ≤ linearAttnLoss3D p q hp hq N θ₀`. -/
theorem linearAttnLoss3D_le_init_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    linearAttnLoss3D p q hp hq N (θ t) ≤ linearAttnLoss3D p q hp hq N θ₀ := by
  simpa only [hθ.1] using
    antitoneOn_linearAttnLoss3D_of_isGradientFlow3D hp hq hθ le_rfl ht ht

/-- On `eaPlane3D = {w = 0}`, `gradient (linearAttnLoss3D p q hp hq N) !₂[e, 0, a]` has vanishing
middle coordinate and 0th/2nd coordinates equal to the 2D gradient of the plane restriction
`y ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]` (`1 ≤ N`). -/
theorem gradient_linearAttnLoss3D_eaPlane {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (e a : ℝ) :
    let f2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]
    gradient (linearAttnLoss3D p q hp hq N) !₂[e, 0, a] =
      !₂[gradient f2D !₂[e, a] 0, 0, gradient f2D !₂[e, a] 1] := by
  intro f2D
  rw [(hasGradientAt_linearAttnLoss3D_phi hp hq hN !₂[e, 0, a]).gradient,
    (hasGradientAt_linearAttnLoss3D_eaPlane hp hq hN !₂[e, a]).gradient]
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def, linearAttnEnergy_def]
    change deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) *
        (2 * e * (1 + 2 * a * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) =
      deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2)) * (2 * e * (1 + 2 * a * e ^ 2))
    simp
  · simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def]
    change deriv (phi p q) (linearAttnEnergy e 0 a) *
        (4 * e ^ 2 * (1 + a * e ^ 2) * |(0 : ℝ)|) = 0
    simp
  · simp only [PiLp.smul_apply, smul_eq_mul, linearAttnEnergyGrad_def, linearAttnEnergy_def]
    change deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2) * (1 + 2 * 0 * |(0 : ℝ)|)) *
        (e ^ 4 * (1 + 2 * 0 * |(0 : ℝ)|)) =
      deriv (phi p q) (e ^ 2 * (1 + a * e ^ 2)) * e ^ 4
    simp

end GradientFlow3DRegularity

/-! ### Section 2: Unconditional `w`-sign invariance and `flowEnergy3D` conservation -/

section EnergyConservation3D

private lemma coord1_sign_on_Icc {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    {t : ℝ} (ht : 0 ≤ t) :
    (θ₀ 1 = 0 → θ t 1 = 0) ∧ (0 < θ₀ 1 → 0 < θ t 1) ∧ (θ₀ 1 < 0 → θ t 1 < 0) := by
  have hθ_cont : ContinuousOn θ (Set.Icc 0 t) :=
    (continuousOn_of_isGradientFlow3D hθ).mono Set.Icc_subset_Ici_self
  have hc0 : ContinuousOn (fun s ↦ θ s 0) (Set.Icc 0 t) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hθ_cont
  have hc1 : ContinuousOn (fun s ↦ θ s 1) (Set.Icc 0 t) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn hθ_cont
  have hc2 : ContinuousOn (fun s ↦ θ s 2) (Set.Icc 0 t) :=
    (PiLp.continuous_apply 2 _ 2).comp_continuousOn hθ_cont
  have h1a : ContinuousOn (fun s ↦ 1 + θ s 2 * θ s 0 ^ 2) (Set.Icc 0 t) :=
    continuousOn_const.add (hc2.mul (hc0.pow 2))
  have h1w : ContinuousOn (fun s ↦ 1 + 2 * θ s 1 * |θ s 1|) (Set.Icc 0 t) :=
    continuousOn_const.add ((continuousOn_const.mul hc1).mul hc1.abs)
  have hcE : ContinuousOn (fun s ↦ linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) (Set.Icc 0 t) := by
    have h : ContinuousOn (fun s ↦
        θ s 0 ^ 2 * (1 + θ s 2 * θ s 0 ^ 2) * (1 + 2 * θ s 1 * |θ s 1|)) (Set.Icc 0 t) :=
      ((hc0.pow 2).mul h1a).mul h1w
    exact h.congr fun s _ ↦ linearAttnEnergy_def (θ s 0) (θ s 1) (θ s 2)
  have hcd : ContinuousOn
      (fun s ↦ deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2))) (Set.Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_deriv_phi hp hq E).continuousAt)
      |>.comp_continuousOn hcE
  have hk_cont : ContinuousOn (fun s ↦
      -deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) *
        (4 * θ s 0 ^ 2 * (1 + θ s 2 * θ s 0 ^ 2))) (Set.Icc 0 t) :=
    hcd.neg.mul ((continuousOn_const.mul (hc0.pow 2)).mul h1a)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_cont
  have hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (fun r ↦ θ r 1)
      ((-deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) *
        (4 * θ s 0 ^ 2 * (1 + θ s 2 * θ s 0 ^ 2))) * |θ s 1|) (Set.Icc 0 t) s := fun s hs ↦ by
    exact ((hasDerivWithinAt_coord1_of_isGradientFlow3D hp hq hN hθ hs.1).mono
      Set.Icc_subset_Ici_self).congr_deriv (by ring)
  have hg := gronwall_sign_on_Icc (C := max C 0) ht hd fun s hs ↦ by
    rw [abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _ ▸ hC s hs).trans (le_max_left _ _)) (abs_nonneg _)
  simpa only [hθ.1] using hg

/-- Invariance of `w_t = 0` along `IsGradientFlow3D` (`1 ≤ N`). -/
theorem coord1_eq_zero_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hw0 : θ₀ 1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    θ t 1 = 0 :=
  (coord1_sign_on_Icc hp hq hN hθ ht).1 hw0

/-- Invariance of `0 < w_t` along `IsGradientFlow3D` (`1 ≤ N`). -/
theorem coord1_pos_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hw0 : 0 < θ₀ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < θ t 1 :=
  (coord1_sign_on_Icc hp hq hN hθ ht).2.1 hw0

/-- Invariance of `w_t < 0` along `IsGradientFlow3D` (`1 ≤ N`). -/
theorem coord1_neg_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hw0 : θ₀ 1 < 0) {t : ℝ} (ht : 0 ≤ t) :
    θ t 1 < 0 :=
  (coord1_sign_on_Icc hp hq hN hθ ht).2.2 hw0

/-- Forward invariance of `eaPlane3D = {θ | θ 1 = 0}` under `IsGradientFlow3D` (`1 ≤ N`). -/
theorem mem_eaPlane3D_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∈ eaPlane3D) {t : ℝ} (ht : 0 ≤ t) :
    θ t ∈ eaPlane3D :=
  coord1_eq_zero_of_isGradientFlow3D hp hq hN hθ hθ₀ ht

/-- Forward invariance of `eaPlane3Dᶜ = {θ | θ 1 ≠ 0}` under `IsGradientFlow3D` (`1 ≤ N`). -/
theorem not_mem_eaPlane3D_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∉ eaPlane3D) {t : ℝ} (ht : 0 ≤ t) :
    θ t ∉ eaPlane3D := by
  rw [mem_eaPlane3D_iff] at hθ₀ ⊢
  rcases lt_or_gt_of_ne hθ₀ with hlt | hgt
  · exact (coord1_neg_of_isGradientFlow3D hp hq hN hθ hlt ht).ne
  · exact (coord1_pos_of_isGradientFlow3D hp hq hN hθ hgt ht).ne'

/-- Exact conservation of `flowEnergy3D` off `eaPlane3D` (`1 ≤ N`, unconditional on boundedness):
for every `θ₀ ∉ eaPlane3D`, `flowEnergy3D (θ t 0) (θ t 1) (θ t 2) = flowEnergy3D (θ₀ 0) (θ₀ 1)
(θ₀ 2)` for all `t ≥ 0`. -/
theorem flowEnergy3D_eq_init_of_isGradientFlow3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hθ₀ : θ₀ ∉ eaPlane3D) {t : ℝ} (ht : 0 ≤ t) :
    flowEnergy3D (θ t 0) (θ t 1) (θ t 2) = flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2) := by
  rcases eq_or_lt_of_le ht with h0t | h0t
  · rw [← h0t, hθ.1]
  · have hderiv : ∀ s ∈ Set.Icc 0 t,
        HasDerivWithinAt (fun r ↦ flowEnergy3D (θ r 0) (θ r 1) (θ r 2)) 0 (Set.Icc 0 t) s := by
      intro s hs
      have hw_ne : θ s 1 ≠ 0 :=
        not_mem_eaPlane3D_of_isGradientFlow3D hp hq hN hθ hθ₀ hs.1
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := Set.Icc_subset_Ici_self
      have hd0 := (hasDerivWithinAt_coord0_of_isGradientFlow3D hp hq hN hθ hs.1).mono hsub
      have he2 : HasDerivWithinAt (fun r ↦ θ r 0 ^ 2)
          (2 * θ s 0 * (-deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) *
            (2 * θ s 0 * (1 + 2 * θ s 2 * θ s 0 ^ 2) * (1 + 2 * θ s 1 * |θ s 1|))))
          (Set.Icc 0 t) s :=
        ((hd0.pow 2).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
      have hd1 := (hasDerivWithinAt_coord1_of_isGradientFlow3D hp hq hN hθ hs.1).mono hsub
      have hw_term : HasDerivWithinAt
          (fun r ↦ θ r 1 ^ 2 + Real.sign (θ r 1) * Real.log |θ r 1|)
          (((1 + 2 * θ s 1 * |θ s 1|) / |θ s 1|) *
            (-deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) *
              (4 * θ s 0 ^ 2 * (1 + θ s 2 * θ s 0 ^ 2) * |θ s 1|)))
          (Set.Icc 0 t) s := by
        simpa only [Function.comp_def] using
          (hasDerivAt_sq_add_sign_mul_log_abs hw_ne).comp_hasDerivWithinAt s hd1
      have hd2 := (hasDerivWithinAt_coord2_of_isGradientFlow3D hp hq hN hθ hs.1).mono hsub
      have ha2 : HasDerivWithinAt (fun r ↦ 2 * θ r 2 ^ 2)
          (2 * (2 * θ s 2 * (-deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) *
            (θ s 0 ^ 4 * (1 + 2 * θ s 1 * |θ s 1|)))))
          (Set.Icc 0 t) s := by
        have hsq : HasDerivWithinAt (fun r ↦ θ r 2 ^ 2)
            (2 * θ s 2 * (-deriv (phi p q) (linearAttnEnergy (θ s 0) (θ s 1) (θ s 2)) *
              (θ s 0 ^ 4 * (1 + 2 * θ s 1 * |θ s 1|)))) (Set.Icc 0 t) s :=
          ((hd2.pow 2).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
        exact hsq.const_mul 2
      have habs_ne : |θ s 1| ≠ 0 := abs_ne_zero.mpr hw_ne
      refine ((he2.sub hw_term).sub ha2).congr_deriv ?_
      field_simp [habs_ne]
      ring
    have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun r ↦ flowEnergy3D (θ r 0) (θ r 1) (θ r 2))
      (fun s hs ↦ (hderiv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        have hf := (hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
    simpa only [hθ.1] using hconst

/-- Combined unconditional conservation and barrier invariance (`1 ≤ N`): off `eaPlane3D`,
`flowEnergy3D` is constant along every `IsGradientFlow3D` trajectory; on `eaPlane3D`, the
trajectory stays in `eaPlane3D` for all `t ≥ 0`. -/
theorem flowEnergy3D_constant_and_eaPlane3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ) :
    (θ₀ ∉ eaPlane3D → ∀ t ≥ (0 : ℝ),
      flowEnergy3D (θ t 0) (θ t 1) (θ t 2) = flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2)) ∧
    (θ₀ ∈ eaPlane3D → ∀ t ≥ (0 : ℝ), θ t ∈ eaPlane3D) :=
  ⟨fun hnot _ ht ↦ flowEnergy3D_eq_init_of_isGradientFlow3D hp hq hN hθ hnot ht,
    fun hmem _ ht ↦ mem_eaPlane3D_of_isGradientFlow3D hp hq hN hθ hmem ht⟩

end EnergyConservation3D

/-! ### Section 3: Repaired bounded Kurdyka–Łojasiewicz convergence and limit-point energy -/

section BoundedConvergence3D

/-- Quantitative separation from the energy barrier `eaPlane3D = {w = 0}` along any bounded 3D
gradient-flow trajectory initialized off `eaPlane3D` (`1 ≤ N`): there exists `δ > 0` with
`δ ≤ |θ t 1|` for all `t ≥ 0`, and hence `closure (θ '' Set.Ici 0) ⊆ eaPlane3Dᶜ`. -/
theorem abs_coord1_pos_lower_bound_of_isBounded_off_eaPlane3D {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ₀ : EuclideanSpace ℝ (Fin 3)} {θ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : IsGradientFlow3D p q hp hq N θ₀ θ) (hθ₀ : θ₀ ∉ eaPlane3D)
    (hbdd : Bornology.IsBounded (θ '' Set.Ici 0)) :
    (∃ δ > (0 : ℝ), ∀ t ≥ (0 : ℝ), δ ≤ |θ t 1|) ∧
      closure (θ '' Set.Ici 0) ⊆ eaPlane3Dᶜ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))).mp hbdd
  let E₀ : ℝ := flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2)
  let δ : ℝ := Real.exp (-(|E₀| + 3 * R ^ 2))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hbound : ∀ t ≥ (0 : ℝ), δ ≤ |θ t 1| := by
    intro t ht
    have hnorm : ‖θ t‖ ≤ R := by
      have hm := hR ⟨t, ht, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hR0 : 0 ≤ R := (norm_nonneg (θ t)).trans hnorm
    have he_sq : θ t 0 ^ 2 ≤ R ^ 2 := by
      have h := (norm_coord_le_norm3D (θ t) 0).trans hnorm
      rw [← sq_abs (θ t 0)]
      nlinarith [abs_nonneg (θ t 0)]
    have hw_sq : θ t 1 ^ 2 ≤ R ^ 2 := by
      have h := (norm_coord_le_norm3D (θ t) 1).trans hnorm
      rw [← sq_abs (θ t 1)]
      nlinarith [abs_nonneg (θ t 1)]
    have ha_sq : θ t 2 ^ 2 ≤ R ^ 2 := by
      have h := (norm_coord_le_norm3D (θ t) 2).trans hnorm
      rw [← sq_abs (θ t 2)]
      nlinarith [abs_nonneg (θ t 2)]
    have henergy : flowEnergy3D (θ t 0) (θ t 1) (θ t 2) = E₀ :=
      flowEnergy3D_eq_init_of_isGradientFlow3D hp hq hN hθ hθ₀ ht
    have hw_ne : θ t 1 ≠ 0 := not_mem_eaPlane3D_of_isGradientFlow3D hp hq hN hθ hθ₀ ht
    rcases lt_or_gt_of_ne hw_ne with hneg | hpos
    · have hfe : E₀ = θ t 0 ^ 2 - θ t 1 ^ 2 + Real.log (-θ t 1) - 2 * θ t 2 ^ 2 := by
        rw [← henergy, flowEnergy3D_eq_flowEnergy2D_sub, flowEnergy2D_of_neg hneg]
      have hlog : -(|E₀| + 3 * R ^ 2) ≤ Real.log (-θ t 1) := by
        nlinarith [neg_abs_le E₀, sq_nonneg (θ t 1), sq_nonneg (θ t 2), sq_nonneg R]
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (neg_pos.mpr hneg)] at hexp
      rwa [abs_of_neg hneg]
    · have hfe : E₀ = θ t 0 ^ 2 - θ t 1 ^ 2 - Real.log (θ t 1) - 2 * θ t 2 ^ 2 := by
        rw [← henergy, flowEnergy3D_eq_flowEnergy2D_sub, flowEnergy2D_of_pos hpos]
      have hlog : -(|E₀| + 3 * R ^ 2) ≤ Real.log (θ t 1) := by
        nlinarith [le_abs_self E₀, sq_nonneg (θ t 0), sq_nonneg R]
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hpos] at hexp
      rwa [abs_of_pos hpos]
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 3) | δ ≤ |v 1|} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1).abs
  have himg_sub : θ '' Set.Ici 0 ⊆ {v : EuclideanSpace ℝ (Fin 3) | δ ≤ |v 1|} := by
    rintro _ ⟨t, ht, rfl⟩
    exact hbound t ht
  have hsub_compl : {v : EuclideanSpace ℝ (Fin 3) | δ ≤ |v 1|} ⊆ eaPlane3Dᶜ := fun v hv h0 ↦ by
    rw [mem_eaPlane3D_iff] at h0
    have hle : δ ≤ |v 1| := hv
    rw [h0, abs_zero] at hle
    exact not_lt_of_ge hle hδ_pos
  exact ⟨⟨δ, hδ_pos, hbound⟩, (closure_minimal himg_sub hclosed).trans hsub_compl⟩

/-- Bounded Kurdyka–Łojasiewicz convergence of the 3D linear-attention gradient flow (`1 ≤ N`):
every bounded `IsGradientFlow3D` trajectory converges with finite metric length to a stationary
point `θ_lim` of `linearAttnLoss3D`, with `‖∇L(θ_t)‖ → 0`. -/
theorem gradientFlow3D_convergence_of_isBounded {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hbdd : Bornology.IsBounded (θ '' Set.Ici 0)) :
    ∃ θ_lim : EuclideanSpace ℝ (Fin 3),
      Tendsto θ atTop (𝓝 θ_lim) ∧
      Tendsto (fun t ↦ ‖gradient (linearAttnLoss3D p q hp hq N) (θ t)‖) atTop (𝓝 0) ∧
      gradient (linearAttnLoss3D p q hp hq N) θ_lim = 0 ∧
      HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ_lim ∧
      ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative θ t < ⊤ := by
  by_cases hθ₀ : θ₀ ∈ eaPlane3D
  · let f2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ projEA (θ t)
    have hmem : ∀ t ≥ (0 : ℝ), θ t ∈ eaPlane3D := fun t ht ↦
      mem_eaPlane3D_of_isGradientFlow3D hp hq hN hθ hθ₀ ht
    have hθ_eq : ∀ t ≥ (0 : ℝ), θ t = embedEA (u t) := fun t ht ↦
      (embedEA_projEA_of_mem_eaPlane3D (hmem t ht)).symm
    have hbdd_u : Bornology.IsBounded (u '' Set.Ici 0) := by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
        (0 : EuclideanSpace ℝ (Fin 3))).mp hbdd
      rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
      refine ⟨R, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← embedEA.norm_map (u t), ← hθ_eq t ht]
      have hm := hR ⟨t, ht, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (-gradient f2D (u t)) (Set.Ici 0) t := by
      intro t ht
      have hd := projEA.hasFDerivAt.comp_hasDerivWithinAt t (hθ.2 t ht)
      refine hd.congr_deriv ?_
      have hgrad := gradient_linearAttnLoss3D_eaPlane hp hq hN (θ t 0) (θ t 2)
      have hθt : θ t = !₂[θ t 0, 0, θ t 2] := hθ_eq t ht
      have hut : u t = !₂[θ t 0, θ t 2] := rfl
      rw [hθt, hgrad, hut]
      ext i
      fin_cases i <;> rfl
    obtain ⟨y_lim, hy_lim, hgrad2_zero, hlen_u⟩ :=
      VariationalAnalysis.tendsto_of_hasDerivWithinAt_neg_gradient_univ_of_isBounded
        (analyticOnNhd_linearAttnLoss3D_eaPlane hp hq N) hu_deriv hbdd_u
    let θ_lim : EuclideanSpace ℝ (Fin 3) := embedEA y_lim
    have hlim_θ : Tendsto θ atTop (𝓝 θ_lim) :=
      (embedEA.continuous.tendsto y_lim |>.comp hy_lim).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hθ_eq t ht).symm)
    have hgrad_lim : gradient (linearAttnLoss3D p q hp hq N) θ_lim = 0 := by
      have hgrad := gradient_linearAttnLoss3D_eaPlane hp hq hN (y_lim 0) (y_lim 1)
      have hy_eq : (!₂[y_lim 0, y_lim 1] : EuclideanSpace ℝ (Fin 2)) = y_lim := by
        ext i; fin_cases i <;> rfl
      change gradient (linearAttnLoss3D p q hp hq N) !₂[y_lim 0, 0, y_lim 1] = 0
      rw [hgrad, hy_eq, hgrad2_zero]
      ext i
      fin_cases i <;> rfl
    have hhasGrad_lim : HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ_lim := by
      rw [← hgrad_lim]
      exact (differentiable_linearAttnLoss3D hp hq N θ_lim).hasGradientAt
    have hgrad_tendsto :
        Tendsto (fun t ↦ ‖gradient (linearAttnLoss3D p q hp hq N) (θ t)‖) atTop (𝓝 0) := by
      have h := ((continuous_gradient_linearAttnLoss3D hp hq hN).norm.tendsto θ_lim).comp hlim_θ
      simpa only [Function.comp_def, hgrad_lim, norm_zero] using h
    have hlen_eq : ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative θ t =
        ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative u t := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      have hd_θ := hasDerivAt_of_isGradientFlow3D hθ ht_pos
      have hd_u : HasDerivAt u (-gradient f2D (u t)) t :=
        (hu_deriv t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      rw [hd_θ.metricDerivative_eq, hd_u.metricDerivative_eq]
      have hgrad := gradient_linearAttnLoss3D_eaPlane hp hq hN (θ t 0) (θ t 2)
      have hθt : θ t = !₂[θ t 0, 0, θ t 2] := hθ_eq t ht_pos.le
      have hut : u t = !₂[θ t 0, θ t 2] := rfl
      have hneg_eq : -gradient (linearAttnLoss3D p q hp hq N) (θ t) =
          embedEA (-gradient f2D (u t)) := by
        rw [hθt, hgrad, hut]
        ext i
        fin_cases i <;> simp [embedEA_apply, f2D]
      rw [hneg_eq, ← ofReal_norm, ← ofReal_norm, embedEA.norm_map]
    exact ⟨θ_lim, hlim_θ, hgrad_tendsto, hgrad_lim, hhasGrad_lim, hlen_eq ▸ hlen_u⟩
  · have hclos_sub : closure (θ '' Set.Ici 0) ⊆ eaPlane3Dᶜ :=
      (abs_coord1_pos_lower_bound_of_isBounded_off_eaPlane3D hp hq hN hθ hθ₀ hbdd).2
    obtain ⟨θ_lim, _, hlim_θ, hgrad_lim, hlen_θ⟩ :=
      VariationalAnalysis.tendsto_of_hasDerivWithinAt_neg_gradient_of_isBounded
        isOpen_compl_eaPlane3D (analyticOnNhd_linearAttnLoss3D_off_w_zero hp hq N)
        (fun t ht ↦ hθ.2 t ht) hbdd hclos_sub
    have hhasGrad_lim : HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ_lim := by
      rw [← hgrad_lim]
      exact (differentiable_linearAttnLoss3D hp hq N θ_lim).hasGradientAt
    have hgrad_tendsto :
        Tendsto (fun t ↦ ‖gradient (linearAttnLoss3D p q hp hq N) (θ t)‖) atTop (𝓝 0) := by
      have h := ((continuous_gradient_linearAttnLoss3D hp hq hN).norm.tendsto θ_lim).comp hlim_θ
      simpa only [Function.comp_def, hgrad_lim, norm_zero] using h
    exact ⟨θ_lim, hlim_θ, hgrad_tendsto, hgrad_lim, hhasGrad_lim, hlen_θ⟩

/-- Limit-point energy and barrier conservation for bounded 3D gradient-flow trajectories (`1 ≤ N`):
if `θ₀ ∉ eaPlane3D` and `θ` is bounded with `θ t → θ_lim`, then `θ_lim ∉ eaPlane3D` and
`flowEnergy3D (θ_lim 0) (θ_lim 1) (θ_lim 2) = flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2)`; if
`θ₀ ∈ eaPlane3D`, then `θ_lim ∈ eaPlane3D`. -/
theorem flowEnergy3D_lim_and_eaPlane3D_of_isBounded {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ θ_lim : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hbdd : Bornology.IsBounded (θ '' Set.Ici 0)) (hlim : Tendsto θ atTop (𝓝 θ_lim)) :
    (θ₀ ∉ eaPlane3D →
      θ_lim ∉ eaPlane3D ∧
      flowEnergy3D (θ_lim 0) (θ_lim 1) (θ_lim 2) = flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2)) ∧
    (θ₀ ∈ eaPlane3D → θ_lim ∈ eaPlane3D) := by
  refine ⟨fun hnot ↦ ?_, fun hmem ↦ ?_⟩
  · have hclos_sub : closure (θ '' Set.Ici 0) ⊆ eaPlane3Dᶜ :=
      (abs_coord1_pos_lower_bound_of_isBounded_off_eaPlane3D hp hq hN hθ hnot hbdd).2
    have hlim_clos : θ_lim ∈ closure (θ '' Set.Ici 0) :=
      isClosed_closure.mem_of_tendsto hlim
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ subset_closure ⟨t, ht, rfl⟩)
    have hlim_not : θ_lim ∉ eaPlane3D := hclos_sub hlim_clos
    have hcont_at : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 3) ↦
        flowEnergy3D (v 0) (v 1) (v 2)) θ_lim :=
      continuousOn_flowEnergy3D.continuousAt (isOpen_compl_eaPlane3D.mem_nhds hlim_not)
    have htend_E : Tendsto (fun t ↦ flowEnergy3D (θ t 0) (θ t 1) (θ t 2)) atTop
        (𝓝 (flowEnergy3D (θ_lim 0) (θ_lim 1) (θ_lim 2))) :=
      hcont_at.tendsto.comp hlim
    have htend_const : Tendsto (fun t ↦ flowEnergy3D (θ t 0) (θ t 1) (θ t 2)) atTop
        (𝓝 (flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2))) :=
      tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          (flowEnergy3D_eq_init_of_isGradientFlow3D hp hq hN hθ hnot ht).symm)
    exact ⟨hlim_not, tendsto_nhds_unique htend_E htend_const⟩
  · exact isClosed_eaPlane3D.mem_of_tendsto hlim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        mem_eaPlane3D_of_isGradientFlow3D hp hq hN hθ hmem ht)

/-- Repaired main theorem for 3D linear-attention gradient-flow dynamics (`1 ≤ N`): every bounded
`IsGradientFlow3D` trajectory converges with finite length to a stationary point `θ_lim`,
conserving `flowEnergy3D` along the trajectory and at the limit when `θ₀ ∉ eaPlane3D`, and
remaining in `eaPlane3D` up to the limit when `θ₀ ∈ eaPlane3D`. -/
theorem main_attn_of_isBounded {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ₀ : EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : IsGradientFlow3D p q hp hq N θ₀ θ)
    (hbdd : Bornology.IsBounded (θ '' Set.Ici 0)) :
    ∃ θ_lim : EuclideanSpace ℝ (Fin 3),
      Tendsto θ atTop (𝓝 θ_lim) ∧
      Tendsto (fun t ↦ ‖gradient (linearAttnLoss3D p q hp hq N) (θ t)‖) atTop (𝓝 0) ∧
      gradient (linearAttnLoss3D p q hp hq N) θ_lim = 0 ∧
      HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ_lim ∧
      ∫⁻ t in Set.Ioi (0 : ℝ), TauCeti.metricDerivative θ t < ⊤ ∧
      (θ₀ ∉ eaPlane3D →
        θ_lim ∉ eaPlane3D ∧
        flowEnergy3D (θ_lim 0) (θ_lim 1) (θ_lim 2) = flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2) ∧
        ∀ t ≥ (0 : ℝ),
          flowEnergy3D (θ t 0) (θ t 1) (θ t 2) = flowEnergy3D (θ₀ 0) (θ₀ 1) (θ₀ 2)) ∧
      (θ₀ ∈ eaPlane3D →
        (∀ t ≥ (0 : ℝ), θ t ∈ eaPlane3D) ∧ θ_lim ∈ eaPlane3D) := by
  obtain ⟨θ_lim, hlim, hgrad_t, hgrad0, hhasGrad0, hlen⟩ :=
    gradientFlow3D_convergence_of_isBounded hp hq hN hθ hbdd
  obtain ⟨hlim_off, hlim_on⟩ :=
    flowEnergy3D_lim_and_eaPlane3D_of_isBounded hp hq hN hθ hbdd hlim
  exact ⟨θ_lim, hlim, hgrad_t, hgrad0, hhasGrad0, hlen,
    fun hnot ↦ ⟨(hlim_off hnot).1, (hlim_off hnot).2,
      fun _ ht ↦ flowEnergy3D_eq_init_of_isGradientFlow3D hp hq hN hθ hnot ht⟩,
    fun hmem ↦ ⟨fun _ ht ↦ mem_eaPlane3D_of_isGradientFlow3D hp hq hN hθ hmem ht, hlim_on hmem⟩⟩

end BoundedConvergence3D

/-! ### Section 4: Unbounded separatrix counterexample on `eaPlane3D` (`1 < p + q`) -/

section UnboundedCounterexample

private lemma eStar_neg_of_one_lt_add {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) :
    eStar p q < 0 := by
  rw [eStar_def]
  have hnum_pos : 0 < (1 - p) * (1 - q) := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have hden_pos : 0 < p * q := mul_pos hp.1 hq.1
  exact Real.log_neg (div_pos hnum_pos hden_pos) ((div_lt_one hden_pos).mpr (by nlinarith))

private lemma neg_gradient_eaPlane_contDiffOn {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ linearAttnLoss3D p q hp hq N !₂[z 0, 0, z 1])
          y)
      Set.univ :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp_contDiffOn
    (analyticOnNhd_linearAttnLoss3D_eaPlane hp hq N).fderiv.contDiffOn_of_completeSpace).neg

private lemma eaPlane_coord_derivs {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {s : Set ℝ} {t : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : HasDerivWithinAt γ
      (-gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1])
        (γ t)) s t) :
    HasDerivWithinAt (fun r ↦ γ r 0)
      (-deriv (phi p q) (γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)) *
        (2 * γ t 0 * (1 + 2 * γ t 1 * γ t 0 ^ 2))) s t ∧
    HasDerivWithinAt (fun r ↦ γ r 1)
      (-deriv (phi p q) (γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)) * γ t 0 ^ 4) s t := by
  refine ⟨?_, ?_⟩
  · refine ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt t hγ).congr_deriv ?_
    change (-gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
      linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]) (γ t)) 0 = _
    rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_eaPlane hp hq hN (γ t)).gradient]
    change -(deriv (phi p q) (γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)) *
      (2 * γ t 0 * (1 + 2 * γ t 1 * γ t 0 ^ 2))) = _; ring
  · refine ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt t hγ).congr_deriv ?_
    change (-gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
      linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]) (γ t)) 1 = _
    rw [PiLp.neg_apply, (hasGradientAt_linearAttnLoss3D_eaPlane hp hq hN (γ t)).gradient]
    change -(deriv (phi p q) (γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)) * γ t 0 ^ 4) = _; ring

/-- Scalar a priori bounds for a 2D `ea`-plane trajectory `γ` on `[0, T)` starting at `!₂[e₀, -2]`
with `e₀ ∈ [1/4, √(3/8)]` and `1 < p + q`. -/
private lemma eaPlane_apriori_bounds_Ico {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {e₀ T : ℝ} (he₀ : e₀ ∈ Set.Icc (1 / 4 : ℝ) (Real.sqrt (3 / 8)))
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ0 : γ 0 = !₂[e₀, -2])
    (hγ : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt γ
        (-gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1])
          (γ t))
        (Set.Ici 0) t) :
    let Mu : ℝ := 1 + Real.sqrt (-eStar p q)
    let Cs : ℝ := deriv (phi p q) (1 / 8) * Mu ^ 2
    ∀ t ∈ Set.Ico 0 T,
      let S := γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)
      eStar p q ≤ S ∧ S ≤ 1 / 8 ∧ 0 ≤ deriv (phi p q) S ∧
        2 ≤ -γ t 1 ∧ -γ t 1 ≤ 2 + Cs * t ∧ γ t 0 ^ 2 ≤ Mu := by
  intro Mu Cs
  have hEstar_neg : eStar p q < 0 := eStar_neg_of_one_lt_add hp hq hpq
  have hMu_pos : 0 < Mu := by dsimp [Mu]; linarith [Real.sqrt_nonneg (-eStar p q)]
  let Sfn : ℝ → ℝ := fun t ↦ γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)
  have hSfn_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt Sfn
        (-deriv (phi p q) (Sfn t) *
          ((2 * γ t 0 * (1 + 2 * γ t 1 * γ t 0 ^ 2)) ^ 2 + (γ t 0 ^ 4) ^ 2))
        (Set.Ici 0) t := by
    intro t ht
    obtain ⟨hd0, hd1⟩ := eaPlane_coord_derivs hp hq hN (hγ t ht)
    have hu : HasDerivWithinAt (fun r ↦ γ r 0 ^ 2)
        (2 * γ t 0 * (-deriv (phi p q) (Sfn t) * (2 * γ t 0 * (1 + 2 * γ t 1 * γ t 0 ^ 2))))
        (Set.Ici 0) t :=
      ((hd0.pow 2).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
    have h1au : HasDerivWithinAt (fun r ↦ 1 + γ r 1 * γ r 0 ^ 2)
        ((-deriv (phi p q) (Sfn t) * γ t 0 ^ 4) * γ t 0 ^ 2 +
          γ t 1 * (2 * γ t 0 * (-deriv (phi p q) (Sfn t) *
            (2 * γ t 0 * (1 + 2 * γ t 1 * γ t 0 ^ 2))))) (Set.Ici 0) t :=
      ((hd1.mul hu).const_add 1).congr_deriv (by ring)
    exact (hu.mul h1au).congr_deriv (by ring)
  have hS0 : Sfn 0 = e₀ ^ 2 * (1 - 2 * e₀ ^ 2) := by
    dsimp [Sfn]; rw [hγ0]; change e₀ ^ 2 * (1 + (-2 : ℝ) * e₀ ^ 2) = _; ring
  have he0_sq : e₀ ^ 2 ∈ Set.Icc (1 / 16 : ℝ) (3 / 8) := by
    refine ⟨by nlinarith [he₀.1], ?_⟩
    have hle := mul_self_le_mul_self (by linarith [he₀.1]) he₀.2
    rw [Real.mul_self_sqrt (by norm_num)] at hle; nlinarith
  have hS0_pos : 0 < Sfn 0 := by rw [hS0]; nlinarith [he0_sq.1, he0_sq.2]
  have hS0_le : Sfn 0 ≤ 1 / 8 := by rw [hS0]; nlinarith [sq_nonneg (e₀ ^ 2 - 1 / 4)]
  have hS_cont : ContinuousOn Sfn (Set.Ico 0 T) := fun t ht ↦
    (hSfn_deriv t ht).continuousWithinAt.mono Set.Ico_subset_Ici_self
  have hS_ge : ∀ t ∈ Set.Ico 0 T, eStar p q ≤ Sfn t := by
    have hneg := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (y := fun r ↦ -Sfn r)
      (y' := fun r ↦ deriv (phi p q) (Sfn r) *
        ((2 * γ r 0 * (1 + 2 * γ r 1 * γ r 0 ^ 2)) ^ 2 + (γ r 0 ^ 4) ^ 2))
      (T := T) (B := -eStar p q) hS_cont.neg
      (fun s hs ↦ ((hSfn_deriv s hs).neg.congr_deriv (by ring)).mono (Set.Ici_subset_Ici.mpr hs.1))
      (by linarith)
      (fun s _ hgt ↦ mul_nonpos_of_nonpos_of_nonneg
        ((deriv_phi_neg_iff hp hq (Sfn s)).mpr (by linarith)).le (by positivity))
    intro t ht; linarith [hneg t ht]
  have hS_le : ∀ t ∈ Set.Ico 0 T, Sfn t ≤ 1 / 8 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt (T := T) (B := 1 / 8) hS_cont
      (fun s hs ↦ (hSfn_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs.1)) hS0_le
      (fun s _ hgt ↦ mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ((deriv_phi_pos_iff hp hq (Sfn s)).mpr (by linarith)).le) (by positivity))
  have hdphi_nn : ∀ t ∈ Set.Ico 0 T, 0 ≤ deriv (phi p q) (Sfn t) := fun t ht ↦ by
    rw [← deriv_phi_eStar hp hq]; exact (strictMono_deriv_phi hp hq).monotone (hS_ge t ht)
  have hdphi_le : ∀ t ∈ Set.Ico 0 T, deriv (phi p q) (Sfn t) ≤ deriv (phi p q) (1 / 8) :=
    fun t ht ↦ (strictMono_deriv_phi hp hq).monotone (hS_le t ht)
  have hs_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun r ↦ -γ r 1) (deriv (phi p q) (Sfn t) * γ t 0 ^ 4) (Set.Ici 0) t :=
    fun t ht ↦ ((eaPlane_coord_derivs hp hq hN (hγ t ht)).2.neg).congr_deriv (by ring)
  have hs_ge2 : ∀ t ∈ Set.Ico 0 T, 2 ≤ -γ t 1 := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hmono : MonotoneOn (fun r ↦ -γ r 1) (Set.Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (fun r hr ↦ (hs_deriv r (hsub hr)).continuousWithinAt.mono Set.Icc_subset_Ici_self)
        (fun r hr ↦ (hs_deriv r (hsub (Ioo_subset_Icc_self (interior_Icc.subset hr)))).mono
          (interior_subset.trans Set.Icc_subset_Ici_self))
        (fun r hr ↦ mul_nonneg (hdphi_nn r (hsub (Ioo_subset_Icc_self (interior_Icc.subset hr))))
          (by positivity))
    have h0 : -(γ 0 1) = 2 := by rw [hγ0]; change -(-2 : ℝ) = 2; norm_num
    simpa only [h0] using hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hu_le : ∀ t ∈ Set.Ico 0 T, γ t 0 ^ 2 ≤ Mu := fun t ht ↦ by
    by_contra hgt; push Not at hgt
    have h2 : 2 ≤ -γ t 1 := hs_ge2 t ht
    have hS_neg : γ t 0 ^ 2 * (γ t 0 ^ 2 * (-γ t 1) - 1) ≤ -eStar p q := by
      have hge := hS_ge t ht; dsimp [Sfn] at hge; nlinarith
    have hroot : Real.sqrt (-eStar p q) ^ 2 = -eStar p q := Real.sq_sqrt (by linarith)
    have hroot_nn : 0 ≤ Real.sqrt (-eStar p q) := Real.sqrt_nonneg _
    have h1 : 2 * γ t 0 ^ 2 - 1 ≤ γ t 0 ^ 2 * (-γ t 1) - 1 := by nlinarith [sq_nonneg (γ t 0)]
    have h2' : Mu * (2 * Mu - 1) < γ t 0 ^ 2 * (2 * γ t 0 ^ 2 - 1) := by nlinarith
    have h3 : -eStar p q < Mu * (2 * Mu - 1) := by dsimp [Mu]; nlinarith [hroot, hroot_nn]
    have h4 : γ t 0 ^ 2 * (2 * γ t 0 ^ 2 - 1) ≤ γ t 0 ^ 2 * (γ t 0 ^ 2 * (-γ t 1) - 1) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    linarith
  have hs_le : ∀ t ∈ Set.Ico 0 T, -γ t 1 ≤ 2 + Cs * t := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hdiff : ∀ r ∈ Set.Icc 0 t,
        HasDerivWithinAt (fun x ↦ (-γ x 1) - (2 + Cs * x))
          (deriv (phi p q) (Sfn r) * γ r 0 ^ 4 - Cs) (Set.Icc 0 t) r := fun r hr ↦
      ((hs_deriv r (hsub hr)).mono Set.Icc_subset_Ici_self).sub
        (by simpa using (((hasDerivAt_id r).const_mul Cs).const_add 2).hasDerivWithinAt)
    have hanti : AntitoneOn (fun x ↦ (-γ x 1) - (2 + Cs * x)) (Set.Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun r hr ↦ (hdiff r hr).continuousWithinAt)
        (fun r hr ↦ (hdiff r (Ioo_subset_Icc_self (interior_Icc.subset hr))).mono interior_subset)
        fun r hr ↦ by
          have hr' : r ∈ Set.Ico 0 T := hsub (Ioo_subset_Icc_self (interior_Icc.subset hr))
          have hu4 : γ r 0 ^ 4 ≤ Mu ^ 2 := by have h1 := hu_le r hr'; nlinarith [sq_nonneg (γ r 0)]
          have hprod : deriv (phi p q) (Sfn r) * γ r 0 ^ 4 ≤ deriv (phi p q) (1 / 8) * Mu ^ 2 :=
            mul_le_mul (hdphi_le r hr') hu4 (by positivity)
              ((hdphi_nn r hr').trans (hdphi_le r hr'))
          dsimp [Cs]; linarith
    have h0 : (-γ 0 1) - (2 + Cs * 0) = 0 := by
      rw [hγ0]; change -(-2 : ℝ) - (2 + Cs * 0) = 0; ring
    have hle := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    linarith
  exact fun t ht ↦ ⟨hS_ge t ht, hS_le t ht, hdphi_nn t ht, hs_ge2 t ht, hs_le t ht, hu_le t ht⟩

/-- Global forward existence on `[0, ∞)` for every `e₀ ∈ [1/4, √(3/8)]` in the 2D `ea`-plane
gradient flow when `1 < p + q`, together with the global a priori bounds. -/
private lemma eaPlane_exists_globalForward {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N)
    {e₀ : ℝ} (he₀ : e₀ ∈ Set.Icc (1 / 4 : ℝ) (Real.sqrt (3 / 8))) :
    let f2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]
    let Mu : ℝ := 1 + Real.sqrt (-eStar p q)
    let Cs : ℝ := deriv (phi p q) (1 / 8) * Mu ^ 2
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = !₂[e₀, -2] ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt γ (-gradient f2D (γ t)) t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        let S := γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)
        eStar p q ≤ S ∧ S ≤ 1 / 8 ∧ 0 ≤ deriv (phi p q) S ∧
          2 ≤ -γ t 1 ∧ -γ t 1 ≤ 2 + Cs * t ∧ γ t 0 ^ 2 ≤ Mu := by
  intro f2D Mu Cs
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ (neg_gradient_eaPlane_contDiffOn hp hq N)
      (Set.mem_univ !₂[e₀, -2])
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hb_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Set.Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hbnds := eaPlane_apriori_bounds_Ico hp hq hpq hN he₀ (T := sSup J) hγ0
        (fun t ht ↦ (hγ_sol t (hIco_sub ht)).2.hasDerivWithinAt)
      have hCs_nn : 0 ≤ Cs :=
        mul_nonneg ((deriv_phi_pos_iff hp hq (1 / 8)).mpr
          (by linarith [eStar_neg_of_one_lt_add hp hq hpq])).le (sq_nonneg _)
      let R : ℝ := Real.sqrt Mu + (2 + Cs * sSup J)
      have hesc :=
        hescape hbdd (Metric.closedBall 0 R) (isCompact_closedBall 0 R) (Set.subset_univ _)
      obtain ⟨t, ht_notK, ht_Ioo⟩ := (hesc.and (Ioo_mem_nhdsLT hb_pos)).exists
      obtain ⟨-, -, -, hs_ge2, hs_le, hu_le⟩ := hbnds t ⟨ht_Ioo.1.le, ht_Ioo.2⟩
      apply ht_notK
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0_le : |γ t 0| ≤ Real.sqrt Mu := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu_le
      have h1_le : |γ t 1| ≤ 2 + Cs * sSup J := by
        rw [abs_of_neg (by linarith)]
        linarith [mul_le_mul_of_nonneg_left ht_Ioo.2.le hCs_nn]
      exact (norm_le_abs_add_abs2D (γ t)).trans (add_le_add h0_le h1_le)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨γ, hγ0, fun t ht ↦ (hγ_sol t (hIci_sub ht)).2, fun t ht ↦ ?_⟩
  exact eaPlane_apriori_bounds_Ico hp hq hpq hN he₀ (T := t + 1) hγ0
    (fun s hs ↦ (hγ_sol s (hIci_sub hs.1)).2.hasDerivWithinAt) t ⟨ht, by linarith⟩

/-- Forward invariance of the strict regions `2 u s > 1` and `4 u s < 1` along any `ea`-plane
solution satisfying the a priori bounds (`1 < p + q`). -/
private lemma eaPlane_strict_regions_invariant {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt γ
        (-gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1])
          (γ t)) t)
    (hbnds : ∀ t ∈ Set.Ici (0 : ℝ),
      0 ≤ deriv (phi p q) (γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)) ∧ 2 ≤ -γ t 1) :
    (∀ t₀ ≥ (0 : ℝ), 1 < 2 * γ t₀ 0 ^ 2 * (-γ t₀ 1) →
      ∀ t ≥ t₀, 1 < 2 * γ t 0 ^ 2 * (-γ t 1)) ∧
    (∀ t₀ ≥ (0 : ℝ), 4 * γ t₀ 0 ^ 2 * (-γ t₀ 1) < 1 →
      ∀ t ≥ t₀, 4 * γ t 0 ^ 2 * (-γ t 1) < 1) := by
  let P : ℝ → ℝ := fun t ↦ γ t 0 ^ 2 * (-γ t 1)
  have hP_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt P
        (deriv (phi p q) (γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)) * γ t 0 ^ 2 *
          (4 * (-γ t 1) * (2 * γ t 0 ^ 2 * (-γ t 1) - 1) + γ t 0 ^ 4)) t := by
    intro t ht
    obtain ⟨hd0w, hd1w⟩ := eaPlane_coord_derivs hp hq hN (hγ t ht).hasDerivWithinAt
    have hd0 := hd0w.hasDerivAt Filter.univ_mem
    have hd1 := (hd1w.hasDerivAt Filter.univ_mem).neg
    have hu : HasDerivAt (fun r ↦ γ r 0 ^ 2)
        (2 * γ t 0 * (-deriv (phi p q) (γ t 0 ^ 2 * (1 + γ t 1 * γ t 0 ^ 2)) *
          (2 * γ t 0 * (1 + 2 * γ t 1 * γ t 0 ^ 2)))) t :=
      ((hd0.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ((hu.mul hd1).congr_deriv (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨fun t₀ ht₀ hgt t ht ↦ ?_, fun t₀ ht₀ hlt t ht ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hcont : ContinuousOn P (Set.Icc t₀ t) := fun r hr ↦
      (hP_deriv r (ht₀.trans hr.1)).continuousAt.continuousWithinAt
    let E : Set ℝ := {r ∈ Set.Icc t₀ t | 2 * P r ≤ 1}
    have hE_closed : IsClosed E :=
      (continuousOn_const.mul hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hE_ne : E.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by dsimp [P]; linarith⟩
    have hE_bdd : BddBelow E := ⟨t₀, fun _ hr ↦ hr.1.1⟩
    let t₁ : ℝ := sInf E
    have ht₁_mem : t₁ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ by
      have hm := ht₁_mem.2; dsimp [P] at hm; rw [← h] at hm; linarith)
    have hmono : MonotoneOn P (Set.Icc t₀ t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
        (fun r hr ↦ (hP_deriv r (ht₀.trans hr.1)).continuousAt.continuousWithinAt)
        (fun r hr ↦ HasDerivAt.hasDerivWithinAt
          (hP_deriv r (ht₀.trans (Ioo_subset_Icc_self (interior_Icc.subset hr)).1)))
        fun r hr ↦ ?_
      have hr_Ioo : r ∈ Set.Ioo t₀ t₁ := interior_Icc.subset hr
      have hr_gt : 1 < 2 * P r := by
        by_contra hr_le; push Not at hr_le
        exact (not_le_of_gt hr_Ioo.2)
          (csInf_le hE_bdd ⟨⟨hr_Ioo.1.le, hr_Ioo.2.le.trans ht₁_mem.1.2⟩, hr_le⟩)
      obtain ⟨hdphi_nn, hs_ge2⟩ := hbnds r (ht₀.trans hr_Ioo.1.le)
      have hfac : 0 ≤ 4 * (-γ r 1) * (2 * γ r 0 ^ 2 * (-γ r 1) - 1) + γ r 0 ^ 4 := by
        dsimp [P] at hr_gt; nlinarith [sq_nonneg (γ r 0 ^ 2)]
      exact mul_nonneg (mul_nonneg hdphi_nn (sq_nonneg _)) hfac
    have hP_le : P t₀ ≤ P t₁ := hmono ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
    dsimp [P] at hgt hP_le; linarith [ht₁_mem.2]
  · by_contra hge; push Not at hge
    have hcont : ContinuousOn P (Set.Icc t₀ t) := fun r hr ↦
      (hP_deriv r (ht₀.trans hr.1)).continuousAt.continuousWithinAt
    let E : Set ℝ := {r ∈ Set.Icc t₀ t | 1 ≤ 4 * P r}
    have hE_closed : IsClosed E :=
      (continuousOn_const.mul hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hE_ne : E.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by dsimp [P]; linarith⟩
    have hE_bdd : BddBelow E := ⟨t₀, fun _ hr ↦ hr.1.1⟩
    let t₁ : ℝ := sInf E
    have ht₁_mem : t₁ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ by
      have hm := ht₁_mem.2; dsimp [P] at hm; rw [← h] at hm; linarith)
    have hanti : AntitoneOn P (Set.Icc t₀ t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
        (fun r hr ↦ (hP_deriv r (ht₀.trans hr.1)).continuousAt.continuousWithinAt)
        (fun r hr ↦ HasDerivAt.hasDerivWithinAt
          (hP_deriv r (ht₀.trans (Ioo_subset_Icc_self (interior_Icc.subset hr)).1)))
        fun r hr ↦ ?_
      have hr_Ioo : r ∈ Set.Ioo t₀ t₁ := interior_Icc.subset hr
      have hr_lt : 4 * P r < 1 := by
        by_contra hr_ge; push Not at hr_ge
        exact (not_le_of_gt hr_Ioo.2)
          (csInf_le hE_bdd ⟨⟨hr_Ioo.1.le, hr_Ioo.2.le.trans ht₁_mem.1.2⟩, hr_ge⟩)
      obtain ⟨hdphi_nn, hs_ge2⟩ := hbnds r (ht₀.trans hr_Ioo.1.le)
      have hu_le : γ r 0 ^ 2 ≤ 1 / 8 := by dsimp [P] at hr_lt; nlinarith [sq_nonneg (γ r 0)]
      have hfac : 4 * (-γ r 1) * (2 * γ r 0 ^ 2 * (-γ r 1) - 1) + γ r 0 ^ 4 ≤ 0 := by
        dsimp [P] at hr_lt; nlinarith [sq_nonneg (γ r 0)]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdphi_nn (sq_nonneg _)) hfac
    have hP_ge : P t₁ ≤ P t₀ := hanti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
    dsimp [P] at hlt hP_ge; linarith [ht₁_mem.2]

/-- **Separatrix counterexample to unrestricted boundedness and convergence** (`1 < p + q`,
`1 ≤ N`): for every `(p, q) ∈ (0, 1)²` with `1 < p + q` and every `1 ≤ N`, there exists an
initialization `θ₀ ∈ eaPlane3D` and a global `[0, ∞)` `IsGradientFlow3D` trajectory `θ` starting at
`θ₀` such that `-θ t 2 → +∞`, `θ '' Set.Ici 0` is unbounded, and `θ` does not converge to any point
in `ℝ³`. -/
theorem exists_unbounded_gradientFlow3D_eaPlane {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : 1 < p + q) {N : ℕ} (hN : 1 ≤ N) :
    ∃ θ₀ ∈ eaPlane3D, ∃ θ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGradientFlow3D p q hp hq N θ₀ θ ∧
      Tendsto (fun t ↦ -θ t 2) atTop atTop ∧
      ¬ Bornology.IsBounded (θ '' Set.Ici 0) ∧
      ¬ ∃ θ_lim : EuclideanSpace ℝ (Fin 3), Tendsto θ atTop (𝓝 θ_lim) := by
  let f2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ linearAttnLoss3D p q hp hq N !₂[y 0, 0, y 1]
  let Mu : ℝ := 1 + Real.sqrt (-eStar p q)
  let Cs : ℝ := deriv (phi p q) (1 / 8) * Mu ^ 2
  let I0 : Set ℝ := Set.Icc (1 / 4 : ℝ) (Real.sqrt (3 / 8))
  have hEstar_neg : eStar p q < 0 := eStar_neg_of_one_lt_add hp hq hpq
  have hCs_nn : 0 ≤ Cs :=
    mul_nonneg ((deriv_phi_pos_iff hp hq (1 / 8)).mpr (by linarith)).le (sq_nonneg _)
  have hI0_le : (1 / 4 : ℝ) ≤ Real.sqrt (3 / 8) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
      Real.sqrt_le_sqrt (by norm_num : (1 / 4 : ℝ) ^ 2 ≤ 3 / 8)
  choose γ hγ0 hγ_deriv hγ_bnds using
    fun e₀ : I0 ↦ eaPlane_exists_globalForward hp hq hpq hN e₀.2
  have hcont_at_t : ∀ t ≥ (0 : ℝ), Continuous (fun e₀ : I0 ↦ γ e₀ t) := by
    intro t ht
    let R : ℝ := Real.sqrt Mu + (2 + Cs * t)
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
    obtain ⟨K, hK⟩ := ((neg_gradient_eaPlane_contDiffOn hp hq N).mono
      (Set.subset_univ B)).exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
      (isCompact_closedBall 0 R)
    have hmem_B : ∀ (e₀ : I0) (r : ℝ), r ∈ Set.Ico 0 t → γ e₀ r ∈ B := by
      intro e₀ r hr
      obtain ⟨-, -, -, hs_ge2, hs_le, hu_le⟩ := hγ_bnds e₀ r hr.1
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0_le : |γ e₀ r 0| ≤ Real.sqrt Mu := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu_le
      have h1_le : |γ e₀ r 1| ≤ 2 + Cs * t := by
        rw [abs_of_neg (by linarith)]; linarith [mul_le_mul_of_nonneg_left hr.2.le hCs_nn]
      exact (norm_le_abs_add_abs2D (γ e₀ r)).trans (add_le_add h0_le h1_le)
    rw [Metric.continuous_iff]
    intro e₁ ε hε
    let L : ℝ := Real.exp ((K : ℝ) * t)
    have hL_pos : 0 < L := Real.exp_pos _
    refine ⟨ε / L, div_pos hε hL_pos, fun e₂ hdist ↦ ?_⟩
    have hinit_dist : dist (γ e₁ 0) (γ e₂ 0) ≤ dist e₁ e₂ := by
      rw [hγ0 e₁, hγ0 e₂, dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
      have hdiff : (!₂[e₁.1, (-2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) - !₂[e₂.1, -2] =
          !₂[e₁.1 - e₂.1, 0] := by ext i; fin_cases i <;> simp
      rw [hdiff]
      have hsq : ‖(!₂[e₁.1 - e₂.1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          |e₁.1 - e₂.1| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖e₁.1 - e₂.1‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _; simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg (!₂[e₁.1 - e₂.1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)),
        abs_nonneg (e₁.1 - e₂.1)]
    have hgron := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ y ↦ -gradient f2D y) (s := fun _ ↦ B) (K := K) (a := 0) (b := t)
      (δ := dist e₁ e₂) (fun _ _ ↦ hK)
      (fun r hr ↦ (hγ_deriv e₁ r hr.1).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hγ_deriv e₁ r hr.1).hasDerivWithinAt) (fun r hr ↦ hmem_B e₁ r hr)
      (fun r hr ↦ (hγ_deriv e₂ r hr.1).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hγ_deriv e₂ r hr.1).hasDerivWithinAt) (fun r hr ↦ hmem_B e₂ r hr)
      hinit_dist t ⟨ht, le_rfl⟩
    rw [sub_zero] at hgron
    rw [dist_comm] at hdist ⊢
    exact lt_of_le_of_lt hgron ((lt_div_iff₀ hL_pos).mp hdist)
  let Uplus : Set I0 := {e₀ | ∃ t ≥ (0 : ℝ), 1 < 2 * γ e₀ t 0 ^ 2 * (-γ e₀ t 1)}
  let Uminus : Set I0 := {e₀ | ∃ t ≥ (0 : ℝ), 4 * γ e₀ t 0 ^ 2 * (-γ e₀ t 1) < 1}
  have hUplus_open : IsOpen Uplus := by
    rw [show Uplus = ⋃ t : {r : ℝ // 0 ≤ r},
        {e₀ : I0 | 1 < 2 * γ e₀ t.1 0 ^ 2 * (-γ e₀ t.1 1)} by ext e₀; simp [Uplus]]
    refine isOpen_iUnion fun t ↦ isOpen_lt continuous_const
      ((continuous_const.mul (((PiLp.continuous_apply 2 _ 0).comp (hcont_at_t t.1 t.2)).pow 2)).mul
        ((PiLp.continuous_apply 2 _ 1).comp (hcont_at_t t.1 t.2)).neg)
  have hUminus_open : IsOpen Uminus := by
    rw [show Uminus = ⋃ t : {r : ℝ // 0 ≤ r},
        {e₀ : I0 | 4 * γ e₀ t.1 0 ^ 2 * (-γ e₀ t.1 1) < 1} by ext e₀; simp [Uminus]]
    refine isOpen_iUnion fun t ↦ isOpen_lt
      ((continuous_const.mul (((PiLp.continuous_apply 2 _ 0).comp (hcont_at_t t.1 t.2)).pow 2)).mul
        ((PiLp.continuous_apply 2 _ 1).comp (hcont_at_t t.1 t.2)).neg) continuous_const
  have hdisj : Disjoint Uplus Uminus := by
    rw [Set.disjoint_left]
    intro e₀ ⟨t₁, ht₁, hgt⟩ ⟨t₂, ht₂, hlt⟩
    have hinv := eaPlane_strict_regions_invariant hp hq hN (hγ_deriv e₀)
      (fun r hr ↦ ⟨(hγ_bnds e₀ r hr).2.2.1, (hγ_bnds e₀ r hr).2.2.2.1⟩)
    linarith [hinv.1 t₁ ht₁ hgt (max t₁ t₂) (le_max_left t₁ t₂),
      hinv.2 t₂ ht₂ hlt (max t₁ t₂) (le_max_right t₁ t₂)]
  have hright_mem : (⟨Real.sqrt (3 / 8), ⟨hI0_le, le_rfl⟩⟩ : I0) ∈ Uplus := by
    refine ⟨0, le_rfl, ?_⟩
    rw [hγ0]; change (1 : ℝ) < 2 * (Real.sqrt (3 / 8)) ^ 2 * (-(-2 : ℝ))
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hleft_mem : (⟨1 / 4, ⟨le_rfl, hI0_le⟩⟩ : I0) ∈ Uminus := by
    refine ⟨0, le_rfl, ?_⟩
    rw [hγ0]; change 4 * (1 / 4 : ℝ) ^ 2 * (-(-2 : ℝ)) < 1; norm_num
  have hexists_sep : ∃ e₀ : I0, e₀ ∉ Uplus ∧ e₀ ∉ Uminus := by
    by_contra hall; push Not at hall
    have hcov : (Set.univ : Set I0) ⊆ Uplus ∪ Uminus := fun e₀ _ ↦ by
      by_cases hp0 : e₀ ∈ Uplus
      · exact Or.inl hp0
      · exact Or.inr (hall e₀ hp0)
    have _ : PreconnectedSpace I0 :=
      (isPreconnected_iff_preconnectedSpace (s := I0)).mp isPreconnected_Icc
    obtain ⟨e₀, _, hp0, hm0⟩ := isPreconnected_univ (α := I0) Uplus Uminus hUplus_open hUminus_open
      hcov ⟨⟨Real.sqrt (3 / 8), ⟨hI0_le, le_rfl⟩⟩, trivial, hright_mem⟩
      ⟨⟨1 / 4, ⟨le_rfl, hI0_le⟩⟩, trivial, hleft_mem⟩
    exact Set.disjoint_left.mp hdisj hp0 hm0
  obtain ⟨e₀, hnot_plus, hnot_minus⟩ := hexists_sep
  let θ₀ : EuclideanSpace ℝ (Fin 3) := embedEA !₂[e₀.1, -2]
  let θ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ embedEA (γ e₀ t)
  have hθ_gf : IsGradientFlow3D p q hp hq N θ₀ θ := by
    refine ⟨by dsimp [θ, θ₀]; rw [hγ0 e₀], fun t ht ↦ ?_⟩
    refine (embedEA.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv e₀ t ht)).hasDerivWithinAt.congr_deriv ?_
    have hgrad := gradient_linearAttnLoss3D_eaPlane hp hq hN (γ e₀ t 0) (γ e₀ t 1)
    have hγeq : (!₂[γ e₀ t 0, γ e₀ t 1] : EuclideanSpace ℝ (Fin 2)) = γ e₀ t := by
      ext i; fin_cases i <;> rfl
    change embedEA (-gradient f2D (γ e₀ t)) = -gradient (linearAttnLoss3D p q hp hq N)
      !₂[γ e₀ t 0, 0, γ e₀ t 1]
    rw [hgrad, hγeq]; ext i; fin_cases i <;> simp [embedEA_apply, f2D]
  have hband : ∀ t ≥ (0 : ℝ),
      1 ≤ 4 * γ e₀ t 0 ^ 2 * (-γ e₀ t 1) ∧ 2 * γ e₀ t 0 ^ 2 * (-γ e₀ t 1) ≤ 1 := fun t ht ↦
    ⟨by by_contra hlt; push Not at hlt; exact hnot_minus ⟨t, ht, hlt⟩,
      by by_contra hgt; push Not at hgt; exact hnot_plus ⟨t, ht, hgt⟩⟩
  have hdphi0_pos : 0 < deriv (phi p q) 0 := (deriv_phi_pos_iff hp hq 0).mpr hEstar_neg
  have hs_cube_lb : ∀ t ≥ (0 : ℝ), 8 + (3 * deriv (phi p q) 0 / 16) * t ≤ (-γ e₀ t 1) ^ 3 := by
    intro t ht
    let g : ℝ → ℝ := fun r ↦ (-γ e₀ r 1) ^ 3 - (8 + (3 * deriv (phi p q) 0 / 16) * r)
    have hg_deriv : ∀ r ≥ (0 : ℝ),
        HasDerivAt g
          (3 * (-γ e₀ r 1) ^ 2 * (deriv (phi p q) (γ e₀ r 0 ^ 2 * (1 + γ e₀ r 1 * γ e₀ r 0 ^ 2)) *
            γ e₀ r 0 ^ 4) - 3 * deriv (phi p q) 0 / 16) r := by
      intro r hr
      have hd1 := ((eaPlane_coord_derivs hp hq hN
        (hγ_deriv e₀ r hr).hasDerivWithinAt).2.hasDerivAt Filter.univ_mem).neg
      have hcube : HasDerivAt (fun x ↦ (-γ e₀ x 1) ^ 3)
          (3 * (-γ e₀ r 1) ^ 2 * (deriv (phi p q) (γ e₀ r 0 ^ 2 * (1 + γ e₀ r 1 * γ e₀ r 0 ^ 2)) *
            γ e₀ r 0 ^ 4)) r :=
        ((hd1.pow 3).congr_deriv (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact hcube.sub
        (by simpa using ((hasDerivAt_id r).const_mul (3 * deriv (phi p q) 0 / 16)).const_add 8)
    have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (fun r hr ↦ (hg_deriv r hr.1).continuousAt.continuousWithinAt)
        (fun r hr ↦ HasDerivAt.hasDerivWithinAt
          (hg_deriv r (Ioo_subset_Icc_self (interior_Icc.subset hr)).1))
        fun r hr ↦ ?_
      have hr0 : 0 ≤ r := (Ioo_subset_Icc_self (interior_Icc.subset hr)).1
      obtain ⟨hlow, hhigh⟩ := hband r hr0
      have hS_pos : 0 ≤ γ e₀ r 0 ^ 2 * (1 + γ e₀ r 1 * γ e₀ r 0 ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith)
      have hdphi_ge : deriv (phi p q) 0 ≤
          deriv (phi p q) (γ e₀ r 0 ^ 2 * (1 + γ e₀ r 1 * γ e₀ r 0 ^ 2)) :=
        (strictMono_deriv_phi hp hq).monotone hS_pos
      have hsu_sq : (1 / 16 : ℝ) ≤ (-γ e₀ r 1) ^ 2 * γ e₀ r 0 ^ 4 := by
        nlinarith [sq_nonneg (4 * γ e₀ r 0 ^ 2 * (-γ e₀ r 1) - 1)]
      have h1 := mul_le_mul hdphi_ge hsu_sq (by norm_num) (hdphi0_pos.le.trans hdphi_ge)
      linarith
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [hγ0 e₀]; change (-(-2 : ℝ)) ^ 3 - (8 + (3 * deriv (phi p q) 0 / 16) * 0) = 0
      ring
    have hge := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp [g] at hge; linarith
  have htend_cube : Tendsto (fun t ↦ (-θ t 2) ^ 3) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hs_cube_lb t ht)
      (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop (by positivity)))
  have htend_a : Tendsto (fun t ↦ -θ t 2) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at htend_cube ⊢
    intro M
    obtain ⟨T, hT⟩ := htend_cube ((max M 0) ^ 3)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have hge := hT t ((le_max_left T 0).trans ht)
    have ha_nn : 0 ≤ -θ t 2 := by
      have h2 := (hγ_bnds e₀ t ((le_max_right T 0).trans ht)).2.2.2.1
      change 0 ≤ -γ e₀ t 1; linarith
    have hle_max : max M 0 ≤ -θ t 2 := by
      by_contra hlt; push Not at hlt
      exact (pow_lt_pow_left₀ hlt ha_nn (by norm_num : 3 ≠ 0)).not_ge hge
    exact (le_max_left M 0).trans hle_max
  have hnot_bdd : ¬ Bornology.IsBounded (θ '' Set.Ici 0) := by
    intro hbdd
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
      (0 : EuclideanSpace ℝ (Fin 3))).mp hbdd
    obtain ⟨t, ht0, htR⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (htend_a.eventually (eventually_gt_atTop R))).exists
    have hnorm : ‖θ t‖ ≤ R := by
      have hm := hR ⟨t, ht0, rfl⟩; rwa [Metric.mem_closedBall, dist_zero_right] at hm
    linarith [(norm_coord_le_norm3D (θ t) 2).trans hnorm, neg_le_abs (θ t 2)]
  have hnot_lim : ¬ ∃ θ_lim : EuclideanSpace ℝ (Fin 3), Tendsto θ atTop (𝓝 θ_lim) := by
    rintro ⟨θ_lim, hlim⟩
    have ha_lim : Tendsto (fun t ↦ -θ t 2) atTop (𝓝 (-θ_lim 2)) :=
      ((PiLp.continuous_apply 2 _ 2).neg.tendsto θ_lim).comp hlim
    obtain ⟨t, ht1, ht2⟩ :=
      ((ha_lim.eventually (Iio_mem_nhds (by linarith : -θ_lim 2 < -θ_lim 2 + 1))).and
        (htend_a.eventually (eventually_gt_atTop (-θ_lim 2 + 1)))).exists
    linarith [show -θ t 2 < -θ_lim 2 + 1 from ht1, show -θ_lim 2 + 1 < -θ t 2 from ht2]
  exact ⟨θ₀, rfl, θ, hθ_gf, htend_a, hnot_bdd, hnot_lim⟩

/-- Concrete unbounded counterexample witness at `p = 3 / 4`, `q = 3 / 4`, `N = 1`: there exists
an initialization `θ₀ ∈ eaPlane3D` and a global forward `IsGradientFlow3D` trajectory whose
`a`-coordinate diverges to `-∞`, disproving unrestricted boundedness and convergence. -/
theorem unbounded_gradientFlow3D_counterexample :
    let hp : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    ∃ θ₀ ∈ eaPlane3D, ∃ θ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGradientFlow3D (3 / 4) (3 / 4) hp hp 1 θ₀ θ ∧
      Tendsto (fun t ↦ -θ t 2) atTop atTop ∧
      ¬ Bornology.IsBounded (θ '' Set.Ici 0) ∧
      ¬ ∃ θ_lim : EuclideanSpace ℝ (Fin 3), Tendsto θ atTop (𝓝 θ_lim) :=
  exists_unbounded_gradientFlow3D_eaPlane ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) le_rfl

end UnboundedCounterexample

end Papers.arxiv_2406_03072
