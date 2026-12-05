module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Pozharskiy, Armin Nurkanović, Moritz
   Diehl, "Finite Elements with Switch Detection for Numerical Optimal Control of Projected
   Dynamical Systems", arXiv:2404.05367, https://arxiv.org/abs/2404.05367. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_05367.Defs
public import Papers.arxiv_2404_05367.Equivalence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousOn

/-!
# Analytical Examples and Concrete Applications

This module formalizes the illustrative two-dimensional Projected Dynamical System (Example 1),
its exact three-section analytical trajectory and switching behavior, and the six-dimensional
nonconvex collaborative planar manipulation system, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_05367.ex1F`, `Papers.arxiv_2404_05367.ex1C`: vector field and scalar
  constraint of the two-dimensional rotational PDS on the half-plane `x₂ + 1 ≥ 0`.
- `Papers.arxiv_2404_05367.ex1_hasLICQAt`, `Papers.arxiv_2404_05367.ex1_tangentCone_boundary`,
  `Papers.arxiv_2404_05367.ex1_regularNormalCone_boundary`,
  `Papers.arxiv_2404_05367.ex1_literal_normalCone_sign_counterexample`,
  `Papers.arxiv_2404_05367.ex1_dcs_equiv`: LICQ, tangent/normal cones, erratum counterexample
  for the outward-normal sign, and DCS equivalence for Example 1.
- `Papers.arxiv_2404_05367.ex1T1`, `Papers.arxiv_2404_05367.ex1T2`,
  `Papers.arxiv_2404_05367.ex1T`, `Papers.arxiv_2404_05367.ex1Sol`,
  `Papers.arxiv_2404_05367.ex1Lam`: exact three-section analytical trajectory and multiplier.
- `Papers.arxiv_2404_05367.ex1Sol_isDCSTrajectory`,
  `Papers.arxiv_2404_05367.ex1Sol_isPDSTrajectory`,
  `Papers.arxiv_2404_05367.ex1Sol_isMinNormFOSwPTrajectory`,
  `Papers.arxiv_2404_05367.ex1Sol_becomesActive_t1`,
  `Papers.arxiv_2404_05367.ex1Sol_becomesInactive_t2`: verification of all three dynamical
  system formulations and the two switching events.
- `Papers.arxiv_2404_05367.coopC`, `Papers.arxiv_2404_05367.coopF`,
  `Papers.arxiv_2404_05367.coopX0`, `Papers.arxiv_2404_05367.coop_hasLICQAt`,
  `Papers.arxiv_2404_05367.coop_not_convex`: six-dimensional nonconvex collaborative
  manipulation PDS satisfying LICQ everywhere on its feasible set.

## Source correspondence

Corresponds to Example 1 (`\label{ex:simple-pds}`, `cdc2024_fesd_pds.tex:278-287`), Section IV-A
(`cdc2024_fesd_pds.tex:558-564`), and Section IV-B (`cdc2024_fesd_pds.tex:569-588`) of
`cdc2024_fesd_pds.tex` (`arXiv:2404.05367`).

## Formalization Notes

In Example 1 (`cdc2024_fesd_pds.tex:281`), the source writes the boundary normal cone of
`C = {x ∈ ℝ² | x₂ + 1 ≥ 0}` as `{(0, λ) | λ ≥ 0}` with a positive sign; the true regular normal
cone is `{(0, -λ) | λ ≥ 0} = {v | v₀ = 0 ∧ v₁ ≤ 0}`, established in
`ex1_regularNormalCone_boundary` and witnessed by `ex1_literal_normalCone_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2404_05367

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Part 1: Example 1 (2D rotational PDS on a half-plane) -/

/-- Unconstrained rotational vector field `f(x) = (x₂, -x₁)` on `ℝ²`. -/
def ex1F (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -x 0]

/-- Definitional unfolding of `ex1F`. -/
theorem ex1F_def : ex1F = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 1, -x 0] := by rfl

/-- Evaluation of `ex1F`. -/
@[simp] theorem ex1F_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1F x = WithLp.toLp 2 ![x 1, -x 0] := by rfl

/-- Single half-plane constraint `c(x) = x₂ + 1 ≥ 0` on `ℝ²`. -/
def ex1C : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ x ↦ x 1 + 1

/-- Definitional unfolding of `ex1C`. -/
theorem ex1C_def : ex1C = fun (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) ↦ x 1 + 1 := by rfl

/-- Evaluation of `ex1C`. -/
@[simp] theorem ex1C_apply (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1C i x = x 1 + 1 := by rfl

private lemma ex1C_eq_proj_add (i : Fin 1) :
    ex1C i = fun x : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x + 1 := by
  funext x; rfl

/-- Every constraint function of `ex1C` is `C²`. -/
theorem ex1C_contDiff : ∀ i : Fin 1, ContDiff ℝ 2 (ex1C i) := by
  intro i
  rw [ex1C_eq_proj_add i]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add contDiff_const

/-- The rotational vector field `ex1F` is `C²`. -/
theorem ex1F_contDiff : ContDiff ℝ 2 ex1F := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := ex1F
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [ex1F_apply]; ring
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp [ex1F_apply] }
  have hEq : ex1F = L.toContinuousLinearMap := rfl
  rw [hEq]
  exact L.toContinuousLinearMap.contDiff

/-- The gradient of `ex1C 0` at every `x` is the second standard basis vector `(0, 1)`. -/
theorem ex1C_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex1C 0) x = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have hproj :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hfderiv : HasFDerivAt (ex1C 0) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    rw [ex1C_eq_proj_add 0]
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add_const (1 : ℝ)
  have hgrad : HasGradientAt (ex1C 0) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hproj]
    exact hfderiv
  exact hgrad.gradient

/-- LICQ holds at every point of `feasibleSet ex1C`. -/
theorem ex1_hasLICQAt : ∀ x ∈ feasibleSet ex1C, HasLICQAt ex1C x := by
  intro x _
  rw [hasLICQAt_iff, Fintype.linearIndependent_iff]
  intro a hsum j
  have hsingle :
      (∑ k : {k : Fin 1 // ex1C k x = 0}, a k • gradient (ex1C k.1) x) =
        a j • gradient (ex1C j.1) x := by
    rw [Finset.sum_eq_single j]
    · intro k _ hkj
      exact absurd (Subtype.ext (Subsingleton.elim k.1 j.1)) hkj
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsingle, Subsingleton.elim j.1 0, ex1C_gradient] at hsum
  have hinner := congr_arg (fun v ↦ ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), v⟫_ℝ) hsum
  simpa [EuclideanSpace.inner_single_left] using hinner

/-- The half-plane `feasibleSet ex1C` is convex. -/
theorem ex1_convex_feasibleSet : Convex ℝ (feasibleSet ex1C) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSet_iff] at hx hy ⊢
  intro i
  have hxi : 0 ≤ x 1 + 1 := hx i
  have hyi : 0 ≤ y 1 + 1 := hy i
  simp only [ex1C_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

/-- The half-plane `feasibleSet ex1C` is closed. -/
theorem ex1_isClosed_feasibleSet : IsClosed (feasibleSet ex1C) :=
  isClosed_feasibleSet fun i ↦ (ex1C_contDiff i).continuous

/-- At a boundary point `x₂ + 1 = 0`, the Bouligand tangent cone of `feasibleSet ex1C` is
`{v | 0 ≤ v₁}`. -/
theorem ex1_tangentCone_boundary {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ feasibleSet ex1C)
    (hb : x 1 + 1 = 0) :
    posTangentConeAt (feasibleSet ex1C) x = {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1} := by
  have hc1 : ∀ i : Fin 1, ContDiffAt ℝ 1 (ex1C i) x :=
    fun i ↦ ((ex1C_contDiff i).of_le (by decide)).contDiffAt
  rw [posTangentConeAt_feasibleSet_eq_linearized hx hc1 (ex1_hasLICQAt x hx)]
  ext v
  simp only [mem_linearizedTangentCone_iff, mem_ofPred_eq]
  constructor
  · intro hv
    have h0 := hv 0 (by simpa [ex1C_apply] using hb)
    simpa [ex1C_gradient, EuclideanSpace.inner_single_left] using h0
  · intro hv i _
    rw [Subsingleton.elim i 0]
    simpa [ex1C_gradient, EuclideanSpace.inner_single_left] using hv

/-- At an interior point `x₂ + 1 > 0`, the Bouligand tangent cone of `feasibleSet ex1C` is `ℝ²`. -/
theorem ex1_tangentCone_interior {x : EuclideanSpace ℝ (Fin 2)} (hint : 0 < x 1 + 1) :
    posTangentConeAt (feasibleSet ex1C) x = univ := by
  have hx : x ∈ feasibleSet ex1C := by
    rw [mem_feasibleSet_iff]; intro _; exact hint.le
  have hc1 : ∀ i : Fin 1, ContDiffAt ℝ 1 (ex1C i) x :=
    fun i ↦ ((ex1C_contDiff i).of_le (by decide)).contDiffAt
  rw [posTangentConeAt_feasibleSet_eq_linearized hx hc1 (ex1_hasLICQAt x hx)]
  ext v
  simp only [mem_linearizedTangentCone_iff, mem_univ, iff_true]
  intro i hi
  exact absurd hi hint.ne'

/-- At a boundary point `x₂ + 1 = 0`, the regular normal cone of `feasibleSet ex1C` is
`{v | v₀ = 0 ∧ v₁ ≤ 0}`, i.e. `{(0, -λ) | λ ≥ 0}`. -/
theorem ex1_regularNormalCone_boundary {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ feasibleSet ex1C)
    (hb : x 1 + 1 = 0) :
    regularNormalCone (feasibleSet ex1C) x =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ v 1 ≤ 0} := by
  ext v
  rw [mem_regularNormalCone_iff, ex1_tangentCone_boundary hx hb]
  simp only [hx, true_and, mem_ofPred_eq]
  constructor
  · intro hv
    have hpos0 : ⟪v, WithLp.toLp 2 ![(1 : ℝ), 0]⟫_ℝ ≤ 0 := hv _ (by simp)
    have hneg0 : ⟪v, WithLp.toLp 2 ![(-1 : ℝ), 0]⟫_ℝ ≤ 0 := hv _ (by simp)
    have hpos1 : ⟪v, WithLp.toLp 2 ![(0 : ℝ), 1]⟫_ℝ ≤ 0 := hv _ (by simp)
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hpos0 hneg0 hpos1
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hpos0 hneg0 hpos1
    constructor <;> linarith
  · rintro ⟨hv0, hv1⟩ d hd
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hv0, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hd hv1

/-- At an interior point `x₂ + 1 > 0`, the regular normal cone of `feasibleSet ex1C` is `{0}`. -/
theorem ex1_regularNormalCone_interior {x : EuclideanSpace ℝ (Fin 2)} (hint : 0 < x 1 + 1) :
    regularNormalCone (feasibleSet ex1C) x = {0} := by
  have hx : x ∈ feasibleSet ex1C := by
    rw [mem_feasibleSet_iff]; intro _; exact hint.le
  ext v
  rw [mem_regularNormalCone_iff, ex1_tangentCone_interior hint]
  simp only [hx, true_and, mem_univ, forall_true_left, mem_singleton_iff]
  constructor
  · intro hv
    have hvv : ⟪v, v⟫_ℝ ≤ 0 := hv v
    have hsq : ‖v‖ ^ 2 ≤ 0 := by rwa [real_inner_self_eq_norm_sq] at hvv
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  · rintro rfl d
    simp

/-- At the boundary point `x = (0, -1)` where `x₂ + 1 = 0`, the inward vector `(0, 1)` does not
belong to the regular normal cone `N_C(x)`. -/
theorem ex1_literal_normalCone_sign_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    x ∈ feasibleSet ex1C ∧ x 1 + 1 = 0 ∧
      WithLp.toLp 2 ![(0 : ℝ), 1] ∉ regularNormalCone (feasibleSet ex1C) x := by
  intro x
  have hx : x ∈ feasibleSet ex1C := by
    rw [mem_feasibleSet_iff]; intro _; simp [x]
  have hb : x 1 + 1 = 0 := by simp [x]
  refine ⟨hx, hb, ?_⟩
  rw [ex1_regularNormalCone_boundary hx hb]
  simp

/-- Three-way `List.TFAE` equivalence between PDS, minimum-norm FOSwP, and DCS trajectories for
`(ex1C, ex1F)`. -/
theorem ex1_systems_tfae {T : ℝ} (hT : 0 < T) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    List.TFAE [
      IsPDSTrajectory ex1C ex1F T x,
      IsMinNormFOSwPTrajectory ex1C ex1F T x,
      ∃ lam : ℝ → Fin 1 → ℝ, IsDCSTrajectory ex1C ex1F T x lam
    ] :=
  prop1_systems_tfae hT (fun i ↦ (ex1C_contDiff i).of_le (by decide)) ex1_hasLICQAt

/-- Equivalence of the rotational half-plane PDS and its DCS formulation `x' = (x₂, -x₁ + λ)`,
`0 ≤ x₂ + 1 ⊥ λ ≥ 0`. -/
theorem ex1_dcs_equiv {T : ℝ} (hT : 0 < T) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsPDSTrajectory ex1C ex1F T x ↔
      ∃ lam : ℝ → Fin 1 → ℝ, IsDCSTrajectory ex1C ex1F T x lam :=
  (ex1_systems_tfae hT x).out 1 3

/-! ### Part 2: Analytical three-section trajectory of Example 1 -/

/-- First switching time `t₁ = 5π / 12` where the trajectory hits the boundary `x₂ = -1`. -/
noncomputable def ex1T1 : ℝ := 5 * Real.pi / 12

/-- Definitional unfolding of `ex1T1`. -/
theorem ex1T1_def : ex1T1 = 5 * Real.pi / 12 := by rfl

/-- Second switching time `t₂ = 5π / 12 + √3` where the trajectory leaves the sliding mode. -/
noncomputable def ex1T2 : ℝ := 5 * Real.pi / 12 + Real.sqrt 3

/-- Definitional unfolding of `ex1T2`. -/
theorem ex1T2_def : ex1T2 = 5 * Real.pi / 12 + Real.sqrt 3 := by rfl

/-- Terminal time `T = 11π / 12 + √3`. -/
noncomputable def ex1T : ℝ := 11 * Real.pi / 12 + Real.sqrt 3

/-- Definitional unfolding of `ex1T`. -/
theorem ex1T_def : ex1T = 11 * Real.pi / 12 + Real.sqrt 3 := by rfl

/-- Exact three-section analytical trajectory of `(ex1C, ex1F)` starting at `(√2, √2)`. -/
noncomputable def ex1Sol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ ex1T1 then
    WithLp.toLp 2 ![2 * Real.cos (Real.pi / 4 - t), 2 * Real.sin (Real.pi / 4 - t)]
  else if t ≤ ex1T2 then
    WithLp.toLp 2 ![Real.sqrt 3 - (t - ex1T1), -1]
  else
    WithLp.toLp 2 ![-Real.sin (t - ex1T2), -Real.cos (t - ex1T2)]

/-- Definitional unfolding of `ex1Sol`. -/
theorem ex1Sol_def :
    ex1Sol = fun t : ℝ ↦
      if t ≤ ex1T1 then
        WithLp.toLp 2 ![2 * Real.cos (Real.pi / 4 - t), 2 * Real.sin (Real.pi / 4 - t)]
      else if t ≤ ex1T2 then
        WithLp.toLp 2 ![Real.sqrt 3 - (t - ex1T1), -1]
      else
        WithLp.toLp 2 ![-Real.sin (t - ex1T2), -Real.cos (t - ex1T2)] := by rfl

/-- Evaluation of `ex1Sol`. -/
@[simp] theorem ex1Sol_apply (t : ℝ) :
    ex1Sol t =
      if t ≤ ex1T1 then
        WithLp.toLp 2 ![2 * Real.cos (Real.pi / 4 - t), 2 * Real.sin (Real.pi / 4 - t)]
      else if t ≤ ex1T2 then
        WithLp.toLp 2 ![Real.sqrt 3 - (t - ex1T1), -1]
      else
        WithLp.toLp 2 ![-Real.sin (t - ex1T2), -Real.cos (t - ex1T2)] := by rfl

/-- Exact complementarity multiplier associated with `ex1Sol`. -/
noncomputable def ex1Lam (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if ex1T1 ≤ t ∧ t ≤ ex1T2 then Real.sqrt 3 - (t - ex1T1) else 0

/-- Definitional unfolding of `ex1Lam`. -/
theorem ex1Lam_def :
    ex1Lam = fun t _ ↦ if ex1T1 ≤ t ∧ t ≤ ex1T2 then Real.sqrt 3 - (t - ex1T1) else 0 := by rfl

/-- Evaluation of `ex1Lam`. -/
@[simp] theorem ex1Lam_apply (t : ℝ) (i : Fin 1) :
    ex1Lam t i = if ex1T1 ≤ t ∧ t ≤ ex1T2 then Real.sqrt 3 - (t - ex1T1) else 0 := by rfl

private lemma ex1T1_pos : 0 < ex1T1 := by
  rw [ex1T1_def]; positivity [Real.pi_pos]

private lemma ex1T1_lt_ex1T2 : ex1T1 < ex1T2 := by
  rw [ex1T1_def, ex1T2_def]
  linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]

private lemma ex1T2_lt_ex1T : ex1T2 < ex1T := by
  rw [ex1T2_def, ex1T_def]; linarith [Real.pi_pos]

private lemma ex1T_pos : 0 < ex1T :=
  lt_trans (lt_trans ex1T1_pos ex1T1_lt_ex1T2) ex1T2_lt_ex1T

private lemma ex1_toLp_pair_continuous {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t : ℝ ↦ WithLp.toLp 2 ![a t, b t]) := by
  have hpi : Continuous (fun t : ℝ ↦ (![a t, b t] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> simpa
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private lemma ex1_toLp_pair_hasDerivAt {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![a s, b s]) (WithLp.toLp 2 ![a', b']) t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hfun :
      (fun s : ℝ ↦ WithLp.toLp 2 ![a s, b s]) = fun s : ℝ ↦ a s • e0 + b s • e1 := by
    funext s
    ext i
    fin_cases i <;> simp [e0, e1]
  have hval : WithLp.toLp 2 ![a', b'] = a' • e0 + b' • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  rw [hfun, hval]
  exact (ha.smul_const e0).add (hb.smul_const e1)

/-- Initial state `ex1Sol 0 = (√2, √2)`. -/
theorem ex1Sol_zero : ex1Sol 0 = WithLp.toLp 2 ![Real.sqrt 2, Real.sqrt 2] := by
  rw [ex1Sol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ex1T1_pos.le h)]
  ext i
  fin_cases i
  · simp [Real.cos_pi_div_four]; ring
  · simp [Real.sin_pi_div_four]; ring

/-- First switching state `ex1Sol ex1T1 = (√3, -1)`. -/
theorem ex1Sol_at_t1 : ex1Sol ex1T1 = WithLp.toLp 2 ![Real.sqrt 3, -1] := by
  rw [ex1Sol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
  have hang : Real.pi / 4 - ex1T1 = -(Real.pi / 6) := by rw [ex1T1_def]; ring
  rw [hang, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ext i
  fin_cases i
  · simp; ring
  · simp

/-- Second switching state `ex1Sol ex1T2 = (0, -1)`. -/
theorem ex1Sol_at_t2 : ex1Sol ex1T2 = WithLp.toLp 2 ![0, -1] := by
  rw [ex1Sol_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 ex1T1_lt_ex1T2)),
    ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
  have hsub : Real.sqrt 3 - (ex1T2 - ex1T1) = 0 := by rw [ex1T1_def, ex1T2_def]; ring
  rw [hsub]

/-- Terminal state `ex1Sol ex1T = (-1, 0)`. -/
theorem ex1Sol_terminal : ex1Sol ex1T = WithLp.toLp 2 ![-1, 0] := by
  rw [ex1Sol_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 (lt_trans ex1T1_lt_ex1T2 ex1T2_lt_ex1T))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 ex1T2_lt_ex1T))]
  have hang : ex1T - ex1T2 = Real.pi / 2 := by rw [ex1T_def, ex1T2_def]; ring
  rw [hang, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ext i
  fin_cases i <;> simp

/-- The three-section analytical trajectory `ex1Sol` is globally continuous. -/
theorem ex1Sol_continuous : Continuous ex1Sol := by
  let f1 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![2 * Real.cos (Real.pi / 4 - t), 2 * Real.sin (Real.pi / 4 - t)]
  let f2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![Real.sqrt 3 - (t - ex1T1), -1]
  let f3 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![-Real.sin (t - ex1T2), -Real.cos (t - ex1T2)]
  have hf1 : Continuous f1 :=
    ex1_toLp_pair_continuous
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.sub continuous_id)))
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id)))
  have hf2 : Continuous f2 :=
    ex1_toLp_pair_continuous
      (continuous_const.sub (continuous_id.sub continuous_const)) continuous_const
  have hf3 : Continuous f3 :=
    ex1_toLp_pair_continuous
      ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).neg)
      ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).neg)
  have hf23 : Continuous (fun t ↦ if t ≤ ex1T2 then f2 t else f3 t) := by
    refine Continuous.if_le hf2 hf3 continuous_id continuous_const fun t ht ↦ ?_
    subst ht
    have hsub : Real.sqrt 3 - (ex1T2 - ex1T1) = 0 := by rw [ex1T1_def, ex1T2_def]; ring
    ext i
    fin_cases i <;> simp [f2, f3, hsub]
  refine Continuous.if_le hf1 hf23 continuous_id continuous_const fun t ht ↦ ?_
  subst ht
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ex1T1_lt_ex1T2.le h)]
  have hang : Real.pi / 4 - ex1T1 = -(Real.pi / 6) := by rw [ex1T1_def]; ring
  dsimp only [f1, f2]
  rw [hang, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ext i
  fin_cases i
  · simp; ring
  · simp

private lemma ex1C_pos_piece1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < ex1T1) :
    0 < ex1C 0 (ex1Sol t) := by
  rw [ex1C_apply, ex1Sol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht1.le h)]
  have hlo : -(Real.pi / 6) < Real.pi / 4 - t := by rw [ex1T1_def] at ht1; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : Real.sin (-(Real.pi / 6)) < Real.sin (Real.pi / 4 - t) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlo
  rw [Real.sin_neg, Real.sin_pi_div_six] at hsin
  change 0 < 2 * Real.sin (Real.pi / 4 - t) + 1
  linarith

private lemma ex1C_eq_zero_piece2 {t : ℝ} (ht1 : ex1T1 ≤ t) (ht2 : t ≤ ex1T2) :
    ex1C 0 (ex1Sol t) = 0 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rw [ex1C_apply, ex1Sol_at_t1]; simp
  · rw [ex1C_apply, ex1Sol_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hlt)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h)]
    simp

private lemma ex1C_pos_piece3 {t : ℝ} (ht2 : ex1T2 < t) (htT : t ≤ ex1T) :
    0 < ex1C 0 (ex1Sol t) := by
  have ht1 : ¬ t ≤ ex1T1 := not_le.2 (lt_trans ex1T1_lt_ex1T2 ht2)
  rw [ex1C_apply, ex1Sol_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 ht2))]
  have hpos : 0 < t - ex1T2 := sub_pos.2 ht2
  have hle : t - ex1T2 ≤ Real.pi / 2 := by
    rw [ex1T_def] at htT
    rw [ex1T2_def]
    linarith
  have hcos : Real.cos (t - ex1T2) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos
  rw [Real.cos_zero] at hcos
  change 0 < -Real.cos (t - ex1T2) + 1
  linarith

/-- Algebraic complementarity `0 ≤ c(x(t)) ⊥ λ(t) ≥ 0` holds everywhere on `[0, T]`. -/
theorem ex1Sol_complementarity :
    ∀ t ∈ Icc 0 ex1T, ∀ i : Fin 1, complementarity (ex1C i (ex1Sol t)) (ex1Lam t i) := by
  intro t ⟨ht0, htT⟩ i
  rw [Subsingleton.elim i 0, complementarity_iff]
  by_cases h1 : t < ex1T1
  · have hpos := ex1C_pos_piece1 ht0 h1
    have hlam : ex1Lam t 0 = 0 := by
      rw [ex1Lam_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]
    rw [hlam]
    exact ⟨hpos.le, le_rfl, mul_zero _⟩
  · push Not at h1
    by_cases h2 : t ≤ ex1T2
    · have hc0 := ex1C_eq_zero_piece2 h1 h2
      have hlam : ex1Lam t 0 = Real.sqrt 3 - (t - ex1T1) := by
        rw [ex1Lam_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h)]
      have hlam_nonneg : 0 ≤ ex1Lam t 0 := by
        rw [hlam]; rw [ex1T2_def] at h2; rw [ex1T1_def]; linarith
      rw [hc0]
      exact ⟨le_rfl, hlam_nonneg, zero_mul _⟩
    · push Not at h2
      have hpos := ex1C_pos_piece3 h2 htT
      have hlam : ex1Lam t 0 = 0 := by
        rw [ex1Lam_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2])]
      rw [hlam]
      exact ⟨hpos.le, le_rfl, mul_zero _⟩

private lemma ex1_rhs_eq (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ) :
    ex1F x + gradSum ex1C x lam = WithLp.toLp 2 ![x 1, -x 0 + lam 0] := by
  rw [gradSum_apply, Fin.sum_univ_one, ex1C_gradient]
  ext i
  fin_cases i
  · simp [ex1F_apply, EuclideanSpace.single]
  · simp [ex1F_apply, EuclideanSpace.single]

/-- Derivative along the first circular arc `t ∈ (0, t₁)`. -/
theorem ex1Sol_hasDerivAt_piece1 :
    ∀ t ∈ Ioo 0 ex1T1,
      HasDerivAt ex1Sol (ex1F (ex1Sol t) + gradSum ex1C (ex1Sol t) (ex1Lam t)) t := by
  intro t ⟨_, ht1⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    WithLp.toLp 2 ![2 * Real.cos (Real.pi / 4 - s), 2 * Real.sin (Real.pi / 4 - s)]
  have hev : ex1Sol =ᶠ[𝓝 t] g := by
    filter_upwards [Iio_mem_nhds ht1] with s hs
    rw [ex1Sol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hs) h)]
  have hsub : HasDerivAt (fun s : ℝ ↦ Real.pi / 4 - s) (-1) t :=
    (hasDerivAt_id t).const_sub (Real.pi / 4)
  have hda : HasDerivAt (fun s : ℝ ↦ 2 * Real.cos (Real.pi / 4 - s))
      (2 * Real.sin (Real.pi / 4 - t)) t := by
    have h := ((Real.hasDerivAt_cos (Real.pi / 4 - t)).comp t hsub).const_mul (2 : ℝ)
    exact h.congr_deriv (by ring)
  have hdb : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (Real.pi / 4 - s))
      (-(2 * Real.cos (Real.pi / 4 - t))) t := by
    have h := ((Real.hasDerivAt_sin (Real.pi / 4 - t)).comp t hsub).const_mul (2 : ℝ)
    exact h.congr_deriv (by ring)
  have hg : HasDerivAt g
      (WithLp.toLp 2 ![2 * Real.sin (Real.pi / 4 - t), -(2 * Real.cos (Real.pi / 4 - t))]) t :=
    ex1_toLp_pair_hasDerivAt hda hdb
  have hlam : ex1Lam t 0 = 0 := by
    rw [ex1Lam_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]
  have hrhs :
      ex1F (ex1Sol t) + gradSum ex1C (ex1Sol t) (ex1Lam t) =
        WithLp.toLp 2 ![2 * Real.sin (Real.pi / 4 - t), -(2 * Real.cos (Real.pi / 4 - t))] := by
    rw [ex1_rhs_eq, hlam, ex1Sol_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht1.le h)]
    ext i
    fin_cases i <;> simp
  rw [hrhs]
  exact hg.congr_of_eventuallyEq hev

/-- Derivative along the boundary sliding mode `t ∈ (t₁, t₂)`. -/
theorem ex1Sol_hasDerivAt_piece2 :
    ∀ t ∈ Ioo ex1T1 ex1T2,
      HasDerivAt ex1Sol (ex1F (ex1Sol t) + gradSum ex1C (ex1Sol t) (ex1Lam t)) t := by
  intro t ⟨ht1, ht2⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    WithLp.toLp 2 ![Real.sqrt 3 - (s - ex1T1), -1]
  have hev : ex1Sol =ᶠ[𝓝 t] g := by
    filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
    rw [ex1Sol_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hs.1)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hs.2.le h)]
  have hda : HasDerivAt (fun s : ℝ ↦ Real.sqrt 3 - (s - ex1T1)) (-1) t :=
    ((hasDerivAt_id t).sub_const ex1T1).const_sub (Real.sqrt 3)
  have hdb : HasDerivAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 t := hasDerivAt_const t (-1)
  have hg : HasDerivAt g (WithLp.toLp 2 ![-1, 0]) t :=
    ex1_toLp_pair_hasDerivAt hda hdb
  have hlam : ex1Lam t 0 = Real.sqrt 3 - (t - ex1T1) := by
    rw [ex1Lam_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht1.le, ht2.le⟩ h)]
  have hrhs :
      ex1F (ex1Sol t) + gradSum ex1C (ex1Sol t) (ex1Lam t) = WithLp.toLp 2 ![-1, 0] := by
    rw [ex1_rhs_eq, hlam, ex1Sol_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 ht1)),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht2.le h)]
    ext i
    fin_cases i <;> simp
  rw [hrhs]
  exact hg.congr_of_eventuallyEq hev

/-- Derivative along the second circular arc `t ∈ (t₂, T)`. -/
theorem ex1Sol_hasDerivAt_piece3 :
    ∀ t ∈ Ioo ex1T2 ex1T,
      HasDerivAt ex1Sol (ex1F (ex1Sol t) + gradSum ex1C (ex1Sol t) (ex1Lam t)) t := by
  intro t ⟨ht2, _⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    WithLp.toLp 2 ![-Real.sin (s - ex1T2), -Real.cos (s - ex1T2)]
  have hev : ex1Sol =ᶠ[𝓝 t] g := by
    filter_upwards [Ioi_mem_nhds ht2] with s hs
    rw [ex1Sol_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 (lt_trans ex1T1_lt_ex1T2 hs))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hs))]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - ex1T2) 1 t := (hasDerivAt_id t).sub_const ex1T2
  have hda : HasDerivAt (fun s : ℝ ↦ -Real.sin (s - ex1T2)) (-Real.cos (t - ex1T2)) t := by
    have h := ((Real.hasDerivAt_sin (t - ex1T2)).comp t hsub).neg
    exact h.congr_deriv (by ring)
  have hdb : HasDerivAt (fun s : ℝ ↦ -Real.cos (s - ex1T2)) (Real.sin (t - ex1T2)) t := by
    have h := ((Real.hasDerivAt_cos (t - ex1T2)).comp t hsub).neg
    exact h.congr_deriv (by ring)
  have hg : HasDerivAt g (WithLp.toLp 2 ![-Real.cos (t - ex1T2), Real.sin (t - ex1T2)]) t :=
    ex1_toLp_pair_hasDerivAt hda hdb
  have hlam : ex1Lam t 0 = 0 := by
    rw [ex1Lam_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2])]
  have hrhs :
      ex1F (ex1Sol t) + gradSum ex1C (ex1Sol t) (ex1Lam t) =
        WithLp.toLp 2 ![-Real.cos (t - ex1T2), Real.sin (t - ex1T2)] := by
    rw [ex1_rhs_eq, hlam, ex1Sol_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 (lt_trans ex1T1_lt_ex1T2 ht2))),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 ht2))]
    ext i
    fin_cases i <;> simp
  rw [hrhs]
  exact hg.congr_of_eventuallyEq hev

/-- `(ex1Sol, ex1Lam)` is a Dynamic Complementarity System trajectory on `[0, ex1T]`. -/
theorem ex1Sol_isDCSTrajectory : IsDCSTrajectory ex1C ex1F ex1T ex1Sol ex1Lam := by
  rw [isDCSTrajectory_def]
  refine ⟨ex1Sol_continuous.continuousOn, ex1Sol_complementarity, ?_⟩
  have hne1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 ex1T)), t ≠ ex1T1 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hne2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 ex1T)), t ≠ ex1T2 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hmem : ∀ᵐ t ∂(volume.restrict (Ioo 0 ex1T)), t ∈ Ioo 0 ex1T :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, hne1, hne2] with t ⟨ht0, htT⟩ h1 h2
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · exact ex1Sol_hasDerivAt_piece1 t ⟨ht0, hlt1⟩
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · exact ex1Sol_hasDerivAt_piece2 t ⟨hgt1, hlt2⟩
    · exact ex1Sol_hasDerivAt_piece3 t ⟨hgt2, htT⟩

/-- `ex1Sol` is a Projected Dynamical System trajectory on `[0, ex1T]`. -/
theorem ex1Sol_isPDSTrajectory : IsPDSTrajectory ex1C ex1F ex1T ex1Sol :=
  (ex1_dcs_equiv ex1T_pos ex1Sol).2 ⟨ex1Lam, ex1Sol_isDCSTrajectory⟩

/-- `ex1Sol` is a minimum-norm First-Order Sweeping Process trajectory on `[0, ex1T]`. -/
theorem ex1Sol_isMinNormFOSwPTrajectory : IsMinNormFOSwPTrajectory ex1C ex1F ex1T ex1Sol :=
  ((ex1_systems_tfae ex1T_pos ex1Sol).out 1 2).1 ex1Sol_isPDSTrajectory

/-- At `t₁ = 5π / 12`, the constraint becomes active, the unconstrained vector field points
outside the tangent cone, and the multiplier jumps discontinuously from `0` to `√3`. -/
theorem ex1Sol_becomesActive_t1 :
    BecomesActiveAt ex1C ex1Sol ex1Lam 0 ex1T1 ∧
      ex1F (ex1Sol ex1T1) ∉ posTangentConeAt (feasibleSet ex1C) (ex1Sol ex1T1) ∧
      ¬ ContinuousAt (fun t ↦ ex1Lam t 0) ex1T1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [becomesActiveAt_def]
    refine ⟨min ex1T1 (Real.sqrt 3), lt_min ex1T1_pos (Real.sqrt_pos.2 (by norm_num)), ?_, ?_⟩
    · intro t ⟨hlo, hhi⟩
      rw [mem_inactiveSet_iff]
      have ht0 : 0 ≤ t := by linarith [min_le_left ex1T1 (Real.sqrt 3)]
      have hlam : ex1Lam t 0 = 0 := by
        rw [ex1Lam_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]
      exact ⟨ex1C_pos_piece1 ht0 hhi, hlam⟩
    · intro t ⟨hlo, hhi⟩
      rw [mem_union, mem_stronglyActiveSet_iff, mem_weaklyActiveSet_iff]
      have ht2 : t < ex1T2 := by
        have hmin : min ex1T1 (Real.sqrt 3) ≤ Real.sqrt 3 := min_le_right _ _
        have hdiff : ex1T2 = ex1T1 + Real.sqrt 3 := by rw [ex1T1_def, ex1T2_def]
        linarith
      refine Or.inl ⟨ex1C_eq_zero_piece2 hlo ht2.le, ?_⟩
      rw [ex1Lam_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlo, ht2.le⟩ h)]
      have hdiff : ex1T2 = ex1T1 + Real.sqrt 3 := by rw [ex1T1_def, ex1T2_def]
      linarith
  · have hx : ex1Sol ex1T1 ∈ feasibleSet ex1C := by
      rw [mem_feasibleSet_iff]
      intro i
      rw [Subsingleton.elim i 0, ex1C_eq_zero_piece2 le_rfl ex1T1_lt_ex1T2.le]
    have hb : (ex1Sol ex1T1) 1 + 1 = 0 := by rw [ex1Sol_at_t1]; simp
    rw [ex1_tangentCone_boundary hx hb, mem_ofPred_eq, ex1Sol_at_t1, ex1F_apply]
    change ¬ 0 ≤ -Real.sqrt 3
    linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  · intro hcont
    rw [Metric.continuousAt_iff] at hcont
    have hsq : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    obtain ⟨δ, hδpos, hδ⟩ := hcont (Real.sqrt 3) hsq
    have hdist : dist (ex1T1 - δ / 2) ex1T1 < δ := by
      rw [Real.dist_eq, show ex1T1 - δ / 2 - ex1T1 = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδpos)]
      linarith
    have hval := hδ hdist
    have hleft : ex1Lam (ex1T1 - δ / 2) 0 = 0 := by
      rw [ex1Lam_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]
    have hright : ex1Lam ex1T1 0 = Real.sqrt 3 := by
      rw [ex1Lam_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, ex1T1_lt_ex1T2.le⟩ h)]
      ring
    rw [hleft, hright, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hsq] at hval
    exact lt_irrefl _ hval

/-- At `t₂ = 5π / 12 + √3`, the constraint becomes inactive and the multiplier is continuous. -/
theorem ex1Sol_becomesInactive_t2 :
    BecomesInactiveAt ex1C ex1Sol ex1Lam 0 ex1T2 ∧
      ContinuousAt (fun t ↦ ex1Lam t 0) ex1T2 := by
  constructor
  · rw [becomesInactiveAt_def]
    refine ⟨min (Real.sqrt 3) (Real.pi / 2),
      lt_min (Real.sqrt_pos.2 (by norm_num)) (half_pos Real.pi_pos), ?_, ?_⟩
    · intro t ⟨hlo, hhi⟩
      rw [mem_inactiveSet_iff]
      have ht1 : ex1T1 ≤ t := by
        have hmin : min (Real.sqrt 3) (Real.pi / 2) ≤ Real.sqrt 3 := min_le_left _ _
        have hdiff : ex1T2 = ex1T1 + Real.sqrt 3 := by rw [ex1T1_def, ex1T2_def]
        linarith
      intro h
      linarith [ex1C_eq_zero_piece2 ht1 hhi.le, h.1]
    · intro t ⟨hlo, hhi⟩
      rw [mem_inactiveSet_iff]
      have htT : t ≤ ex1T := by
        have hmin : min (Real.sqrt 3) (Real.pi / 2) ≤ Real.pi / 2 := min_le_right _ _
        have hdiff : ex1T = ex1T2 + Real.pi / 2 := by rw [ex1T2_def, ex1T_def]; ring
        linarith
      have hlam : ex1Lam t 0 = 0 := by
        rw [ex1Lam_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2])]
      exact ⟨ex1C_pos_piece3 hlo htT, hlam⟩
  · let g : ℝ → ℝ := fun t ↦ if t ≤ ex1T2 then Real.sqrt 3 - (t - ex1T1) else 0
    have hg : Continuous g := by
      refine Continuous.if_le
        (continuous_const.sub (continuous_id.sub continuous_const))
        continuous_const continuous_id continuous_const fun t ht ↦ ?_
      subst ht
      rw [ex1T1_def, ex1T2_def]; ring
    have hev : (fun t ↦ ex1Lam t 0) =ᶠ[𝓝 ex1T2] g := by
      filter_upwards [Ioi_mem_nhds ex1T1_lt_ex1T2] with t ht
      rw [ex1Lam_apply]
      by_cases h2 : t ≤ ex1T2 <;> simp [g, ht.le, h2]
    exact hg.continuousAt.congr hev.symm

/-! ### Part 3: 6D nonconvex collaborative planar manipulation system -/

/-- Non-overlapping disc constraints `c_j(x) = ‖x₃ - x_j‖² - (R₃ + R_j)² ≥ 0` with `R₁ = R₂ = 1`
and `R₃ = 2` on `EuclideanSpace ℝ (Fin 6)`. -/
def coopC : Fin 2 → EuclideanSpace ℝ (Fin 6) → ℝ := fun j x ↦
  if j = 0 then (x 4 - x 0) ^ 2 + (x 5 - x 1) ^ 2 - 9
  else (x 4 - x 2) ^ 2 + (x 5 - x 3) ^ 2 - 9

/-- Definitional unfolding of `coopC`. -/
theorem coopC_def :
    coopC = fun j x ↦
      if j = 0 then (x 4 - x 0) ^ 2 + (x 5 - x 1) ^ 2 - 9
      else (x 4 - x 2) ^ 2 + (x 5 - x 3) ^ 2 - 9 := by rfl

/-- Evaluation of the first actuator-object separation constraint. -/
@[simp] theorem coopC_zero (x : EuclideanSpace ℝ (Fin 6)) :
    coopC 0 x = (x 4 - x 0) ^ 2 + (x 5 - x 1) ^ 2 - 9 := by rfl

/-- Evaluation of the second actuator-object separation constraint. -/
@[simp] theorem coopC_one (x : EuclideanSpace ℝ (Fin 6)) :
    coopC 1 x = (x 4 - x 2) ^ 2 + (x 5 - x 3) ^ 2 - 9 := by rfl

/-- Controlled unconstrained dynamics `f(x, u) = (u₁, u₂, 0, 0)` of the manipulation system. -/
def coopF (_x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![u 0, u 1, u 2, u 3, 0, 0]

/-- Definitional unfolding of `coopF`. -/
theorem coopF_def :
    coopF = fun (_x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) ↦
      WithLp.toLp 2 ![u 0, u 1, u 2, u 3, 0, 0] := by rfl

/-- Evaluation of `coopF`. -/
@[simp] theorem coopF_apply (x : EuclideanSpace ℝ (Fin 6)) (u : EuclideanSpace ℝ (Fin 4)) :
    coopF x u = WithLp.toLp 2 ![u 0, u 1, u 2, u 3, 0, 0] := by rfl

/-- Initial state `x₀ = (-10, 10, 5, -5, 0, 0)` of the collaborative manipulation problem. -/
def coopX0 : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![-10, 10, 5, -5, 0, 0]

/-- Definitional unfolding of `coopX0`. -/
theorem coopX0_def : coopX0 = WithLp.toLp 2 ![-10, 10, 5, -5, 0, 0] := by rfl

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma contDiff_sq_proj_sub (i j : Fin 6) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 6) ↦ (x i - x j) ^ 2) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2

/-- Both separation constraints of the collaborative manipulation problem are `C²`. -/
theorem coopC_contDiff : ∀ j : Fin 2, ContDiff ℝ 2 (coopC j) := by
  intro j
  rcases fin_two_cases j with rfl | rfl
  · exact ((contDiff_sq_proj_sub 4 0).add (contDiff_sq_proj_sub 5 1)).sub contDiff_const
  · exact ((contDiff_sq_proj_sub 4 2).add (contDiff_sq_proj_sub 5 3)).sub contDiff_const

/-- The initial state `coopX0` lies in the topological interior of `feasibleSet coopC`. -/
theorem coopX0_mem_interior : coopX0 ∈ interior (feasibleSet coopC) := by
  let U : Set (EuclideanSpace ℝ (Fin 6)) := {x | 0 < coopC 0 x ∧ 0 < coopC 1 x}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const (coopC_contDiff 0).continuous).inter
      (isOpen_lt continuous_const (coopC_contDiff 1).continuous)
  have hUsub : U ⊆ feasibleSet coopC := by
    intro x ⟨h0, h1⟩
    rw [mem_feasibleSet_iff]
    intro j
    rcases fin_two_cases j with rfl | rfl
    · exact h0.le
    · exact h1.le
  have hmem : coopX0 ∈ U := by
    refine ⟨?_, ?_⟩
    · change 0 < ((0 : ℝ) - (-10)) ^ 2 + (0 - 10) ^ 2 - 9; norm_num
    · change 0 < ((0 : ℝ) - 5) ^ 2 + (0 - (-5)) ^ 2 - 9; norm_num
  exact mem_interior.2 ⟨U, hUsub, hUopen, hmem⟩

private lemma hasFDerivAt_sq_proj_sub (i j : Fin 6) (x : EuclideanSpace ℝ (Fin 6)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ (y i - y j) ^ 2)
      ((2 * (x i - x j)) •
        (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ y i - y j)
      (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hmul := hlin.mul hlin
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin 6) ↦ (y i - y j) ^ 2) =
        fun y : EuclideanSpace ℝ (Fin 6) ↦ (y i - y j) * (y i - y j) := by
    funext y; exact sq _
  have hder :
      (2 * (x i - x j)) • (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j) =
        (x i - x j) • (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j) +
          (x i - x j) • (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j) := by
    ext v
    have hp : ∀ k : Fin 6, EuclideanSpace.proj (𝕜 := ℝ) k v = v k := fun _ ↦ rfl
    simp only [add_apply, smul_apply, sub_apply, hp, smul_eq_mul]
    ring
  rw [hfun, hder]
  exact hmul

private lemma coopC_zero_gradient (x : EuclideanSpace ℝ (Fin 6)) :
    gradient (coopC 0) x =
      WithLp.toLp 2
        ![-2 * (x 4 - x 0), -2 * (x 5 - x 1), 0, 0, 2 * (x 4 - x 0), 2 * (x 5 - x 1)] := by
  set g0 : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2
      ![-2 * (x 4 - x 0), -2 * (x 5 - x 1), 0, 0, 2 * (x 4 - x 0), 2 * (x 5 - x 1)]
  have hfderiv : HasFDerivAt (coopC 0)
      ((2 * (x 4 - x 0)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)) +
        (2 * (x 5 - x 1)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)))
      x :=
    ((hasFDerivAt_sq_proj_sub 4 0 x).add (hasFDerivAt_sq_proj_sub 5 1 x)).sub_const (9 : ℝ)
  have hdual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) g0 =
        (2 * (x 4 - x 0)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)) +
          (2 * (x 5 - x 1)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)) :=
    by
      ext v
      have hp : ∀ k : Fin 6, EuclideanSpace.proj (𝕜 := ℝ) k v = v k := fun _ ↦ rfl
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_six]
      simp only [g0, RCLike.inner_apply, conj_trivial, add_apply, smul_apply, sub_apply, hp,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ hfderiv)).gradient

private lemma coopC_one_gradient (x : EuclideanSpace ℝ (Fin 6)) :
    gradient (coopC 1) x =
      WithLp.toLp 2
        ![0, 0, -2 * (x 4 - x 2), -2 * (x 5 - x 3), 2 * (x 4 - x 2), 2 * (x 5 - x 3)] := by
  set g1 : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2
      ![0, 0, -2 * (x 4 - x 2), -2 * (x 5 - x 3), 2 * (x 4 - x 2), 2 * (x 5 - x 3)]
  have hfderiv : HasFDerivAt (coopC 1)
      ((2 * (x 4 - x 2)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)) +
        (2 * (x 5 - x 3)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)))
      x :=
    ((hasFDerivAt_sq_proj_sub 4 2 x).add (hasFDerivAt_sq_proj_sub 5 3 x)).sub_const (9 : ℝ)
  have hdual :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) g1 =
        (2 * (x 4 - x 2)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)) +
          (2 * (x 5 - x 3)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6) - EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)) :=
    by
      ext v
      have hp : ∀ k : Fin 6, EuclideanSpace.proj (𝕜 := ℝ) k v = v k := fun _ ↦ rfl
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_six]
      simp only [g1, RCLike.inner_apply, conj_trivial, add_apply, smul_apply, sub_apply, hp,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ hfderiv)).gradient

/-- LICQ holds at every point of the nonconvex feasible set of the 6D collaborative manipulation
system. -/
theorem coop_hasLICQAt : ∀ x ∈ feasibleSet coopC, HasLICQAt coopC x := by
  intro x _
  rw [hasLICQAt_iff, Fintype.linearIndependent_iff]
  intro a hsum j
  have hcoord : ∀ idx : Fin 6,
      (∑ k : {k : Fin 2 // coopC k x = 0}, a k * (gradient (coopC k.1) x) idx) = 0 := by
    intro idx
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v idx) hsum
    simpa [PiLp.zero_apply] using h
  rcases j with ⟨j, hj⟩
  rcases fin_two_cases j with rfl | rfl
  · have hc0 := hcoord 0
    have hc1 := hcoord 1
    have hsum0 :
        (∑ k : {k : Fin 2 // coopC k x = 0}, a k * (gradient (coopC k.1) x) 0) =
          a ⟨0, hj⟩ * (-2 * (x 4 - x 0)) := by
      rw [Finset.sum_eq_single ⟨0, hj⟩]
      · simp [coopC_zero_gradient]
      · intro k _ hkne
        rcases k with ⟨k, hk⟩
        rcases fin_two_cases k with rfl | rfl
        · exact absurd rfl hkne
        · simp [coopC_one_gradient]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsum1 :
        (∑ k : {k : Fin 2 // coopC k x = 0}, a k * (gradient (coopC k.1) x) 1) =
          a ⟨0, hj⟩ * (-2 * (x 5 - x 1)) := by
      rw [Finset.sum_eq_single ⟨0, hj⟩]
      · simp [coopC_zero_gradient]
      · intro k _ hkne
        rcases k with ⟨k, hk⟩
        rcases fin_two_cases k with rfl | rfl
        · exact absurd rfl hkne
        · simp [coopC_one_gradient]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum0] at hc0; rw [hsum1] at hc1; rw [coopC_zero] at hj
    have hsq : (a ⟨0, hj⟩) ^ 2 * ((x 4 - x 0) ^ 2 + (x 5 - x 1) ^ 2) = 0 := by nlinarith
    nlinarith
  · have hc2 := hcoord 2
    have hc3 := hcoord 3
    have hsum2 :
        (∑ k : {k : Fin 2 // coopC k x = 0}, a k * (gradient (coopC k.1) x) 2) =
          a ⟨1, hj⟩ * (-2 * (x 4 - x 2)) := by
      rw [Finset.sum_eq_single ⟨1, hj⟩]
      · simp [coopC_one_gradient]
      · intro k _ hkne
        rcases k with ⟨k, hk⟩
        rcases fin_two_cases k with rfl | rfl
        · simp [coopC_zero_gradient]
        · exact absurd rfl hkne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsum3 :
        (∑ k : {k : Fin 2 // coopC k x = 0}, a k * (gradient (coopC k.1) x) 3) =
          a ⟨1, hj⟩ * (-2 * (x 5 - x 3)) := by
      rw [Finset.sum_eq_single ⟨1, hj⟩]
      · simp [coopC_one_gradient]
      · intro k _ hkne
        rcases k with ⟨k, hk⟩
        rcases fin_two_cases k with rfl | rfl
        · simp [coopC_zero_gradient]
        · exact absurd rfl hkne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum2] at hc2; rw [hsum3] at hc3; rw [coopC_one] at hj
    have hsq : (a ⟨1, hj⟩) ^ 2 * ((x 4 - x 2) ^ 2 + (x 5 - x 3) ^ 2) = 0 := by nlinarith
    nlinarith

/-- The feasible set of the 6D collaborative manipulation problem is nonconvex. -/
theorem coop_not_convex : ¬ Convex ℝ (feasibleSet coopC) := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![-3, 0, 10, 0, 0, 0]
  let q : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![3, 0, 10, 0, 0, 0]
  have hp : p ∈ feasibleSet coopC := by
    rw [mem_feasibleSet_iff]
    intro j
    rcases fin_two_cases j with rfl | rfl
    · change 0 ≤ ((0 : ℝ) - (-3)) ^ 2 + (0 - 0) ^ 2 - 9; norm_num
    · change 0 ≤ ((0 : ℝ) - 10) ^ 2 + (0 - 0) ^ 2 - 9; norm_num
  have hq : q ∈ feasibleSet coopC := by
    rw [mem_feasibleSet_iff]
    intro j
    rcases fin_two_cases j with rfl | rfl
    · change 0 ≤ ((0 : ℝ) - 3) ^ 2 + (0 - 0) ^ 2 - 9; norm_num
    · change 0 ≤ ((0 : ℝ) - 10) ^ 2 + (0 - 0) ^ 2 - 9; norm_num
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ feasibleSet coopC :=
    hconv hp hq (by norm_num) (by norm_num) (by norm_num)
  have h0 := (mem_feasibleSet_iff.1 hmid) 0
  rw [coopC_zero] at h0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
  change 0 ≤ (1 / 2 * 0 + 1 / 2 * 0 - (1 / 2 * (-3) + 1 / 2 * 3)) ^ 2 +
    (1 / 2 * 0 + 1 / 2 * 0 - (1 / 2 * 0 + 1 / 2 * 0)) ^ 2 - 9 at h0
  norm_num at h0

/-- Three-way `List.TFAE` equivalence between PDS, minimum-norm FOSwP, and DCS trajectories for
the nonconvex 6D collaborative manipulation system with any constant control `u`. -/
theorem coop_systems_tfae {T : ℝ} (hT : 0 < T) (u : EuclideanSpace ℝ (Fin 4))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) :
    List.TFAE [
      IsPDSTrajectory coopC (fun y ↦ coopF y u) T x,
      IsMinNormFOSwPTrajectory coopC (fun y ↦ coopF y u) T x,
      ∃ lam : ℝ → Fin 2 → ℝ, IsDCSTrajectory coopC (fun y ↦ coopF y u) T x lam
    ] :=
  prop1_systems_tfae hT (fun j ↦ (coopC_contDiff j).of_le (by decide)) coop_hasLICQAt

end Papers.arxiv_2404_05367
