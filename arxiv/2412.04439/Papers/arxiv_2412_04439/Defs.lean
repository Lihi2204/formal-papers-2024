module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.ScalarHeteroclinic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp

/-!
# Core Definitions for Three-Phase Corey Flow and Undercompressive Shocks

Foundational definitions and structural lemmas corresponding to Sections 2 and 3 of
`arXiv:2412.04439` (*Structure of undercompressive shock waves in three-phase flow in porous
media* by L. F. Lozano, I. Ledoino, B. J. Plohr, and D. Marchesin).

## Main declarations

* **Saturation space**: `satGas`, `satBary`, `satTriangle`, `satTriangleInterior`, vertices
  `vertexG`, `vertexW`, `vertexO`, and `umbilicPoint`.
* **Corey quadratic model**: `phaseMobility`, `totalMobility`, `coreyFracW`, `coreyFracO`,
  `coreyFracG`, `coreyFlux`, `coreyJacobian`, `hasFDerivAt_coreyFlux`, `jacDiscr`, `slowSpeed`,
  `fastSpeed`, hyperbolicity (`jacDiscr_nonneg_of_mem_satTriangle`) and strict hyperbolicity away
  from the umbilic point (`slowSpeed_lt_fastSpeed_of_mem_satTriangleInterior`).
* **Shocks, admissibility, and capillary diffusion**: `hugoniotLocus`, `IsLaxSlowShock`,
  `IsLaxFastShock`, `IsCrossingDiscontinuity`, `IsOvercompressiveShock`, `capillaryQ`,
  `capillaryP'`, `capillaryB`, `IsViscousProfile`, `IsRescaledViscousProfile`,
  `equilibrium_of_satisfiesRankineHugoniot`.
* **Equilibria, characteristic shocks, compatibility, and bifurcations**: `IsPlanarRepeller`,
  `IsPlanarSaddle`, `IsPlanarAttractor`, `IsPlanarRepellerSaddle`, `IsPlanarSaddleAttractor`,
  `typeEqui_of_lax_id`, `IsLeftCharSShock`, `IsRightCharFShock`, `IsLeftCharUShock`,
  `typeEqui_of_char_id`, `IsSpeedCompatible`, `InSecondaryBifurcationLocus`,
  `InDoubleContactLocus`, `InFastDoubleContactLocus`, `InMixedDoubleContactLocus`,
  `leftExtension`, `rightExtension`.
* **Wave manifold and undercompressive map**: `undercompressiveSurface`,
  `undercompressiveDomain`, `undercompressiveCodomain`, `undercompressiveMap`,
  `undercompressiveSpeedMap`, `undercompressiveInvMap`.

## Source correspondence

* `main.tex` Section 2:
  * Eqs. `\eqref{eq:system1}`–`\eqref{eq:CoordUm}`: Corey quadratic model and umbilic point.
  * `\label{def:Laxshocks}`: `IsLaxSlowShock`, `IsLaxFastShock`, `IsCrossingDiscontinuity`,
    `IsOvercompressiveShock`.
  * Section `\label{sec:viscousprofile}` (`\eqref{system6}`–`\eqref{V9}`): `capillaryQ`,
    `capillaryP'`, `capillaryB`, `IsViscousProfile`, `IsRescaledViscousProfile`.
  * `\label{def:typeEqui}`: equilibrium classification and `typeEqui_of_lax_id`.
  * `\label{def:charequilibium}`, `\eqref{eq:Cond_Compat}`: characteristic shocks and
    `IsSpeedCompatible`.
  * `\label{def:seconBif}`, `\label{def:iLRExt}`: bifurcation loci.
* Section 3 (`\label{sec:geomUSS}`, `\eqref{eq:projPim}`–`\eqref{eq:tranMapinv}`): undercompressive
  surface projections and map.

## Formalization Notes

* Line 435 prose example in `main.tex` mentions $\sigma(M; N) = \lambda_s(M)$ for a left-char.
  $u$-shock, whereas Definition `\label{def:charequilibium}` item (3) specifies $\sigma =
  \lambda_f(U^-)$. Here `IsLeftCharUShock` follows Definition `\label{def:charequilibium}` item (3).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Saturation Space and Vertices -/

section SaturationSpace

/-- Gas saturation `s_g = 1 - s_w - s_o` for a planar state `U = (s_w, s_o) : Fin 2 → ℝ`. -/
def satGas (U : Fin 2 → ℝ) : ℝ := 1 - U 0 - U 1

lemma satGas_def : satGas = fun U ↦ 1 - U 0 - U 1 := (rfl)

@[simp] lemma satGas_apply (U : Fin 2 → ℝ) : satGas U = 1 - U 0 - U 1 := (rfl)

/-- Barycentric triple `(s_w, s_o, s_g) : Fin 3 → ℝ` associated with `U = (s_w, s_o)`. -/
def satBary (U : Fin 2 → ℝ) : Fin 3 → ℝ := ![U 0, U 1, satGas U]

lemma satBary_def : satBary = fun U ↦ ![U 0, U 1, satGas U] := (rfl)

@[simp] lemma satBary_zero (U : Fin 2 → ℝ) : satBary U 0 = U 0 := (rfl)

@[simp] lemma satBary_one (U : Fin 2 → ℝ) : satBary U 1 = U 1 := (rfl)

@[simp] lemma satBary_two (U : Fin 2 → ℝ) : satBary U 2 = 1 - U 0 - U 1 := (rfl)

/-- The saturation triangle `Ω ⊆ ℝ²` represented via `Convexity.StdSimplex ℝ (Fin 3)`. -/
def satTriangle : Set (Fin 2 → ℝ) :=
  {U | satBary U ∈
    Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ))}

lemma satTriangle_def :
    satTriangle =
      {U | satBary U ∈
        Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ))} :=
  (rfl)

@[simp] theorem mem_satTriangle_iff {U : Fin 2 → ℝ} :
    U ∈ satTriangle ↔ 0 ≤ U 0 ∧ 0 ≤ U 1 ∧ U 0 + U 1 ≤ 1 := by
  have hrange := Convexity.StdSimplex.range_toFun_comp_weights (R := ℝ) (X := Fin 3)
  simp only [satTriangle_def, mem_ofPred_eq]
  rw [hrange]
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Fin.sum_univ_three, satBary_zero,
    satBary_one, satBary_two]
  constructor
  · rintro ⟨hnonneg, _⟩
    have h2 := hnonneg 2
    rw [satBary_two] at h2
    exact ⟨hnonneg 0, hnonneg 1, by linarith⟩
  · rintro ⟨hw, ho, hsum⟩
    refine ⟨fun i ↦ ?_, by ring⟩
    fin_cases i
    · exact hw
    · exact ho
    · simp only [Fin.reduceFinMk, satBary_two]
      linarith

/-- Open interior `int(Ω)` of the saturation triangle. -/
def satTriangleInterior : Set (Fin 2 → ℝ) := {U | 0 < U 0 ∧ 0 < U 1 ∧ U 0 + U 1 < 1}

lemma satTriangleInterior_def :
    satTriangleInterior = {U | 0 < U 0 ∧ 0 < U 1 ∧ U 0 + U 1 < 1} := (rfl)

@[simp] theorem mem_satTriangleInterior_iff {U : Fin 2 → ℝ} :
    U ∈ satTriangleInterior ↔ 0 < U 0 ∧ 0 < U 1 ∧ U 0 + U 1 < 1 := (Iff.rfl)

theorem satTriangleInterior_subset : satTriangleInterior ⊆ satTriangle := fun _ h ↦
  mem_satTriangle_iff.mpr ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem isOpen_satTriangleInterior : IsOpen satTriangleInterior := by
  have h1 : IsOpen {U : Fin 2 → ℝ | 0 < U 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {U : Fin 2 → ℝ | 0 < U 1} :=
    isOpen_lt continuous_const (continuous_apply 1)
  have h3 : IsOpen {U : Fin 2 → ℝ | U 0 + U 1 < 1} :=
    isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const
  simpa only [satTriangleInterior_def, ofPred_and] using h1.inter (h2.inter h3)

theorem satTriangleInterior_eq_interior : satTriangleInterior = interior satTriangle := by
  apply Subset.antisymm
  · exact interior_maximal satTriangleInterior_subset isOpen_satTriangleInterior
  · intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior U hU
    have hmem : ∀ δ : ℝ, |δ| < ε → (fun i ↦ U i + δ) ∈ satTriangle := fun δ hδ ↦
      interior_subset (hball (by
        rw [mem_ball, dist_pi_lt_iff hε]
        intro i
        simpa [Real.dist_eq] using hδ))
    have hw_neg : U 0 - ε / 2 ≥ 0 := by
      have := (mem_satTriangle_iff.mp (hmem (-(ε / 2)) (by
        rw [abs_neg, abs_of_pos (half_pos hε)]; linarith))).1
      linarith
    have ho_neg : U 1 - ε / 2 ≥ 0 := by
      have := (mem_satTriangle_iff.mp (hmem (-(ε / 2)) (by
        rw [abs_neg, abs_of_pos (half_pos hε)]; linarith))).2.1
      linarith
    have hsum_pos : (U 0 + ε / 2) + (U 1 + ε / 2) ≤ 1 := by
      have := (mem_satTriangle_iff.mp (hmem (ε / 2) (by
        rw [abs_of_pos (half_pos hε)]; linarith))).2.2
      linarith
    exact mem_satTriangleInterior_iff.mpr ⟨by linarith, by linarith, by linarith⟩

/-- Pure-gas vertex `G = (0, 0)` (`s_g = 1`). -/
def vertexG : Fin 2 → ℝ := ![0, 0]

/-- Pure-water vertex `W = (1, 0)` (`s_w = 1`). -/
def vertexW : Fin 2 → ℝ := ![1, 0]

/-- Pure-oil vertex `O = (0, 1)` (`s_o = 1`). -/
def vertexO : Fin 2 → ℝ := ![0, 1]

@[simp] lemma vertexG_zero : vertexG 0 = 0 := (rfl)
@[simp] lemma vertexG_one : vertexG 1 = 0 := (rfl)
@[simp] lemma vertexW_zero : vertexW 0 = 1 := (rfl)
@[simp] lemma vertexW_one : vertexW 1 = 0 := (rfl)
@[simp] lemma vertexO_zero : vertexO 0 = 0 := (rfl)
@[simp] lemma vertexO_one : vertexO 1 = 1 := (rfl)

theorem vertexG_mem_satTriangle : vertexG ∈ satTriangle := by simp
theorem vertexW_mem_satTriangle : vertexW ∈ satTriangle := by simp
theorem vertexO_mem_satTriangle : vertexO ∈ satTriangle := by simp

/-- Closed line segment `[A, B]` in planar saturation coordinates. -/
def stateSegment (A B : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {U | ∃ t ∈ Icc (0 : ℝ) 1, U = fun i ↦ (1 - t) * A i + t * B i}

lemma stateSegment_def (A B : Fin 2 → ℝ) :
    stateSegment A B = {U | ∃ t ∈ Icc (0 : ℝ) 1, U = fun i ↦ (1 - t) * A i + t * B i} := (rfl)

lemma mem_stateSegment_iff {A B U : Fin 2 → ℝ} :
    U ∈ stateSegment A B ↔ ∃ t ∈ Icc (0 : ℝ) 1, U = fun i ↦ (1 - t) * A i + t * B i := (Iff.rfl)

theorem stateSegment_subset_satTriangle {A B : Fin 2 → ℝ}
    (hA : A ∈ satTriangle) (hB : B ∈ satTriangle) : stateSegment A B ⊆ satTriangle := by
  rw [stateSegment_def]
  rintro U ⟨t, ht, rfl⟩
  rw [mem_satTriangle_iff] at hA hB ⊢
  refine ⟨by nlinarith [ht.1, ht.2, hA.1, hB.1], by nlinarith [ht.1, ht.2, hA.2.1, hB.2.1], ?_⟩
  nlinarith [ht.1, ht.2, hA.2.2, hB.2.2]

end SaturationSpace

/-! ### 2. Corey Quadratic Model, Flux Jacobian, Characteristic Speeds, and Umbilic Point -/

section CoreyModel

/-- Relative mobility `λ_i(s_i) = k * s_i^2 / μ_i` of a phase with Corey exponent `2`. -/
def phaseMobility (k μ s : ℝ) : ℝ := k * s ^ 2 / μ

lemma phaseMobility_def : phaseMobility = fun k μ s ↦ k * s ^ 2 / μ := (rfl)

@[simp] lemma phaseMobility_apply (k μ s : ℝ) : phaseMobility k μ s = k * s ^ 2 / μ := (rfl)

/-- Total normalized mobility `λ_T(U) = s_w^2/μ_w + s_o^2/μ_o + s_g^2/μ_g` (with `k = 1`). -/
def totalMobility (μw μo μg : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  (U 0) ^ 2 / μw + (U 1) ^ 2 / μo + (satGas U) ^ 2 / μg

lemma totalMobility_def :
    totalMobility = fun μw μo μg U ↦ (U 0) ^ 2 / μw + (U 1) ^ 2 / μo + (satGas U) ^ 2 / μg :=
  (rfl)

@[simp] lemma totalMobility_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    totalMobility μw μo μg U = (U 0) ^ 2 / μw + (U 1) ^ 2 / μo + (satGas U) ^ 2 / μg := (rfl)

theorem totalMobility_pos {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    0 < totalMobility μw μo μg U := by
  rw [totalMobility_apply]
  have hsum : U 0 + U 1 + satGas U = 1 := by simp [satGas_apply]
  have hmax : (1 / 3 : ℝ) ≤ U 0 ∨ (1 / 3 : ℝ) ≤ U 1 ∨ (1 / 3 : ℝ) ≤ satGas U := by
    by_contra h
    push Not at h
    linarith
  have ht1 : 0 ≤ (U 0) ^ 2 / μw := div_nonneg (sq_nonneg _) hμw.le
  have ht2 : 0 ≤ (U 1) ^ 2 / μo := div_nonneg (sq_nonneg _) hμo.le
  have ht3 : 0 ≤ (satGas U) ^ 2 / μg := div_nonneg (sq_nonneg _) hμg.le
  rcases hmax with h | h | h
  · have : 0 < (U 0) ^ 2 / μw := div_pos (sq_pos_of_pos (by linarith)) hμw
    linarith
  · have : 0 < (U 1) ^ 2 / μo := div_pos (sq_pos_of_pos (by linarith)) hμo
    linarith
  · have : 0 < (satGas U) ^ 2 / μg := div_pos (sq_pos_of_pos (by linarith)) hμg
    linarith

/-- Fractional flow function `f_w(U)` for the water phase. -/
def coreyFracW (μw μo μg : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  ((U 0) ^ 2 / μw) / totalMobility μw μo μg U

/-- Fractional flow function `f_o(U)` for the oil phase. -/
def coreyFracO (μw μo μg : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  ((U 1) ^ 2 / μo) / totalMobility μw μo μg U

/-- Fractional flow function `f_g(U)` for the gas phase. -/
def coreyFracG (μw μo μg : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  ((satGas U) ^ 2 / μg) / totalMobility μw μo μg U

lemma coreyFracW_def (μw μo μg : ℝ) :
    coreyFracW μw μo μg = fun U ↦ ((U 0) ^ 2 / μw) / totalMobility μw μo μg U := (rfl)

lemma coreyFracO_def (μw μo μg : ℝ) :
    coreyFracO μw μo μg = fun U ↦ ((U 1) ^ 2 / μo) / totalMobility μw μo μg U := (rfl)

lemma coreyFracG_def (μw μo μg : ℝ) :
    coreyFracG μw μo μg = fun U ↦ ((satGas U) ^ 2 / μg) / totalMobility μw μo μg U := (rfl)

@[simp] lemma coreyFracW_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    coreyFracW μw μo μg U = ((U 0) ^ 2 / μw) / totalMobility μw μo μg U := (rfl)

@[simp] lemma coreyFracO_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    coreyFracO μw μo μg U = ((U 1) ^ 2 / μo) / totalMobility μw μo μg U := (rfl)

@[simp] lemma coreyFracG_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    coreyFracG μw μo μg U = ((satGas U) ^ 2 / μg) / totalMobility μw μo μg U := (rfl)

theorem coreyFrac_sum_eq_one {μw μo μg : ℝ} {U : Fin 2 → ℝ}
    (hT : totalMobility μw μo μg U ≠ 0) :
    coreyFracW μw μo μg U + coreyFracO μw μo μg U + coreyFracG μw μo μg U = 1 := by
  simp only [coreyFracW_apply, coreyFracO_apply, coreyFracG_apply, totalMobility_apply] at hT ⊢
  field_simp [hT]

theorem coreyFracW_eq_of_permeability {k μw μo μg : ℝ} (hk : k ≠ 0) (U : Fin 2 → ℝ) :
    phaseMobility k μw (U 0) /
      (phaseMobility k μw (U 0) + phaseMobility k μo (U 1) + phaseMobility k μg (satGas U)) =
      coreyFracW μw μo μg U := by
  simp only [phaseMobility_apply, coreyFracW_apply, totalMobility_apply]
  have h1 : k * U 0 ^ 2 / μw = k * (U 0 ^ 2 / μw) := by ring
  have h2 : k * U 1 ^ 2 / μo = k * (U 1 ^ 2 / μo) := by ring
  have h3 : k * satGas U ^ 2 / μg = k * (satGas U ^ 2 / μg) := by ring
  rw [h1, h2, h3, ← mul_add, ← mul_add, mul_div_mul_left _ _ hk]

/-- Corey quadratic two-component flux `F(U) = (f_w(U), f_o(U))`. -/
def coreyFlux (μw μo μg : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![coreyFracW μw μo μg U, coreyFracO μw μo μg U]

lemma coreyFlux_def (μw μo μg : ℝ) :
    coreyFlux μw μo μg = fun U ↦ ![coreyFracW μw μo μg U, coreyFracO μw μo μg U] := (rfl)

@[simp] lemma coreyFlux_zero (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    coreyFlux μw μo μg U 0 = coreyFracW μw μo μg U := (rfl)

@[simp] lemma coreyFlux_one (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    coreyFlux μw μo μg U 1 = coreyFracO μw μo μg U := (rfl)

/-- Umbilic point `U = (μ_w, μ_o) / (μ_w + μ_o + μ_g)` in planar saturation coordinates. -/
def umbilicPoint (μw μo μg : ℝ) : Fin 2 → ℝ :=
  ![μw / (μw + μo + μg), μo / (μw + μo + μg)]

lemma umbilicPoint_def :
    umbilicPoint = fun μw μo μg ↦ ![μw / (μw + μo + μg), μo / (μw + μo + μg)] := (rfl)

@[simp] lemma umbilicPoint_zero (μw μo μg : ℝ) :
    umbilicPoint μw μo μg 0 = μw / (μw + μo + μg) := (rfl)

@[simp] lemma umbilicPoint_one (μw μo μg : ℝ) :
    umbilicPoint μw μo μg 1 = μo / (μw + μo + μg) := (rfl)

theorem satGas_umbilicPoint {μw μo μg : ℝ} (hsum : μw + μo + μg ≠ 0) :
    satGas (umbilicPoint μw μo μg) = μg / (μw + μo + μg) := by
  simp only [satGas_apply, umbilicPoint_zero, umbilicPoint_one]
  field_simp [hsum]
  ring

theorem umbilicPoint_mem_satTriangleInterior {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) :
    umbilicPoint μw μo μg ∈ satTriangleInterior := by
  have hsum : 0 < μw + μo + μg := by linarith
  refine mem_satTriangleInterior_iff.mpr ⟨div_pos hμw hsum, div_pos hμo hsum, ?_⟩
  rw [umbilicPoint_zero, umbilicPoint_one, ← add_div, div_lt_one hsum]
  linarith

theorem coreyFlux_umbilicPoint {μw μo μg : ℝ} (hμw : μw ≠ 0) (hμo : μo ≠ 0)
    (hsum : μw + μo + μg ≠ 0) :
    coreyFlux μw μo μg (umbilicPoint μw μo μg) = umbilicPoint μw μo μg := by
  have hT : totalMobility μw μo μg (umbilicPoint μw μo μg) = 1 / (μw + μo + μg) := by
    simp only [totalMobility_apply, satGas_umbilicPoint hsum, umbilicPoint_zero, umbilicPoint_one]
    field_simp [hμw, hμo, hsum]
  ext i
  fin_cases i
  · simp only [Fin.reduceFinMk, coreyFlux_zero, coreyFracW_apply, hT, umbilicPoint_zero]
    field_simp [hμw, hsum]
  · simp only [Fin.reduceFinMk, coreyFlux_one, coreyFracO_apply, hT, umbilicPoint_one]
    field_simp [hμo, hsum]

/-- Explicit Jacobian matrix `DF(U)` of the Corey quadratic flux. -/
def coreyJacobian (μw μo μg : ℝ) (U : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let sw := U 0
  let so := U 1
  let sg := satGas U
  let lw := sw ^ 2 / μw
  let lo := so ^ 2 / μo
  let lg := sg ^ 2 / μg
  let lT := lw + lo + lg
  Matrix.of
    ![![2 * ((sw / μw) * (lo + lg) + (sg / μg) * lw) / lT ^ 2,
        -(2 * lw * (so / μo - sg / μg) / lT ^ 2)],
      ![-(2 * lo * (sw / μw - sg / μg) / lT ^ 2),
        2 * ((so / μo) * (lw + lg) + (sg / μg) * lo) / lT ^ 2]]

lemma coreyJacobian_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    coreyJacobian μw μo μg U =
      let sw := U 0
      let so := U 1
      let sg := satGas U
      let lw := sw ^ 2 / μw
      let lo := so ^ 2 / μo
      let lg := sg ^ 2 / μg
      let lT := lw + lo + lg
      Matrix.of
        ![![2 * ((sw / μw) * (lo + lg) + (sg / μg) * lw) / lT ^ 2,
            -(2 * lw * (so / μo - sg / μg) / lT ^ 2)],
          ![-(2 * lo * (sw / μw - sg / μg) / lT ^ 2),
            2 * ((so / μo) * (lw + lg) + (sg / μg) * lo) / lT ^ 2]] := (rfl)

theorem hasFDerivAt_coreyFlux {μw μo μg : ℝ}
    (hμw : μw ≠ 0) (hμo : μo ≠ 0) (hμg : μg ≠ 0)
    {U : Fin 2 → ℝ} (hT : totalMobility μw μo μg U ≠ 0) :
    HasFDerivAt (coreyFlux μw μo μg) (coreyJacobian μw μo μg U).mulVecLin.toContinuousLinearMap
      U := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 U := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 U := p1.hasFDerivAt
  have hsg : HasFDerivAt satGas (-p0 - p1) U := by
    rw [show satGas = fun x ↦ 1 - x 0 - x 1 from satGas_def]
    convert ((hasFDerivAt_const (1 : ℝ) U).sub hp0).sub hp1 using 1
    ext h
    simp [p0, p1]
  have hlw : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 / μw) ((2 * U 0 / μw) • p0) U := by
    have hmul := (hp0.pow 2).mul_const μw⁻¹
    have hfn : (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 * μw⁻¹) = fun x ↦ (x 0) ^ 2 / μw :=
      funext fun x ↦ (div_eq_mul_inv _ _).symm
    rw [hfn] at hmul
    convert hmul using 1
    ext h
    simp [p0]
    ring
  have hlo : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 1) ^ 2 / μo) ((2 * U 1 / μo) • p1) U := by
    have hmul := (hp1.pow 2).mul_const μo⁻¹
    have hfn : (fun x : Fin 2 → ℝ ↦ (x 1) ^ 2 * μo⁻¹) = fun x ↦ (x 1) ^ 2 / μo :=
      funext fun x ↦ (div_eq_mul_inv _ _).symm
    rw [hfn] at hmul
    convert hmul using 1
    ext h
    simp [p1]
    ring
  have hlg : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (satGas x) ^ 2 / μg)
      ((2 * satGas U / μg) • (-p0 - p1)) U := by
    have hmul := (hsg.pow 2).mul_const μg⁻¹
    have hfn : (fun x : Fin 2 → ℝ ↦ (satGas x) ^ 2 * μg⁻¹) = fun x ↦ (satGas x) ^ 2 / μg :=
      funext fun x ↦ (div_eq_mul_inv _ _).symm
    rw [hfn] at hmul
    convert hmul using 1
    ext h
    simp [p0, p1]
    ring
  have hlT : HasFDerivAt (totalMobility μw μo μg)
      ((2 * U 0 / μw - 2 * satGas U / μg) • p0 + (2 * U 1 / μo - 2 * satGas U / μg) • p1) U := by
    rw [totalMobility_def]
    have hadd := (hlw.add hlo).add hlg
    convert hadd using 1
    ext h
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, p0, p1,
      ContinuousLinearMap.proj_apply]
    ring
  have hinvT : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (totalMobility μw μo μg x)⁻¹)
      ((-(totalMobility μw μo μg U ^ 2)⁻¹) •
        ((2 * U 0 / μw - 2 * satGas U / μg) • p0 +
          (2 * U 1 / μo - 2 * satGas U / μg) • p1)) U := by
    have hi := (hasFDerivAt_inv (𝕜 := ℝ) hT).comp U hlT
    rw [show (fun x : Fin 2 → ℝ ↦ (totalMobility μw μo μg x)⁻¹) =
      (fun x ↦ x⁻¹) ∘ totalMobility μw μo μg from rfl]
    refine hi.congr_fderiv ?_
    ext h
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    ring
  have hfw : HasFDerivAt (coreyFracW μw μo μg)
      ((coreyJacobian μw μo μg U 0 0) • p0 + (coreyJacobian μw μo μg U 0 1) • p1) U := by
    have hfn : coreyFracW μw μo μg = fun x ↦ ((x 0) ^ 2 / μw) * (totalMobility μw μo μg x)⁻¹ :=
      funext fun x ↦ by rw [coreyFracW_apply, div_eq_mul_inv]
    rw [hfn]
    have hmul := hlw.mul hinvT
    convert hmul using 1
    ext h
    simp only [add_apply, smul_apply, smul_eq_mul, p0, p1,
      ContinuousLinearMap.proj_apply, coreyJacobian_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [totalMobility_apply] at hT ⊢
    field_simp [hμw, hμo, hμg, hT]
    ring
  have hfo : HasFDerivAt (coreyFracO μw μo μg)
      ((coreyJacobian μw μo μg U 1 0) • p0 + (coreyJacobian μw μo μg U 1 1) • p1) U := by
    have hfn : coreyFracO μw μo μg = fun x ↦ ((x 1) ^ 2 / μo) * (totalMobility μw μo μg x)⁻¹ :=
      funext fun x ↦ by rw [coreyFracO_apply, div_eq_mul_inv]
    rw [hfn]
    have hmul := hlo.mul hinvT
    convert hmul using 1
    ext h
    simp only [add_apply, smul_apply, smul_eq_mul, p0, p1,
      ContinuousLinearMap.proj_apply, coreyJacobian_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [totalMobility_apply] at hT ⊢
    field_simp [hμw, hμo, hμg, hT]
    ring
  let row0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (coreyJacobian μw μo μg U 0 0) • p0 + (coreyJacobian μw μo μg U 0 1) • p1
  let row1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (coreyJacobian μw μo μg U 1 0) • p0 + (coreyJacobian μw μo μg U 1 1) • p1
  have hpi : HasFDerivAt (fun x ↦ ![coreyFracW μw μo μg x, coreyFracO μw μo μg x])
      (ContinuousLinearMap.pi ![row0, row1]) U := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · change HasFDerivAt (coreyFracW μw μo μg) row0 U
      exact hfw
    · change HasFDerivAt (coreyFracO μw μo μg) row1 U
      exact hfo
  rw [coreyFlux_def]
  convert hpi using 1
  ext h i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p0, p1, row0, row1]

theorem coreyJacobian_umbilicPoint {μw μo μg : ℝ} (hμw : μw ≠ 0) (hμo : μo ≠ 0) (hμg : μg ≠ 0)
    (hsum : μw + μo + μg ≠ 0) :
    coreyJacobian μw μo μg (umbilicPoint μw μo μg) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  simp only [coreyJacobian_apply, satGas_umbilicPoint hsum, umbilicPoint_zero, umbilicPoint_one]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul,
    mul_one, mul_zero] <;> field_simp [hμw, hμo, hμg, hsum] <;> ring

/-- Characteristic discriminant `(tr DF(U))^2 - 4 det DF(U)` of the Corey Jacobian. -/
def jacDiscr (μw μo μg : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  (coreyJacobian μw μo μg U).trace ^ 2 - 4 * (coreyJacobian μw μo μg U).det

lemma jacDiscr_def :
    jacDiscr = fun μw μo μg U ↦
      (coreyJacobian μw μo μg U).trace ^ 2 - 4 * (coreyJacobian μw μo μg U).det := (rfl)

@[simp] lemma jacDiscr_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    jacDiscr μw μo μg U =
      (coreyJacobian μw μo μg U).trace ^ 2 - 4 * (coreyJacobian μw μo μg U).det := (rfl)

/-- Slow characteristic speed `λ_s(U) = (tr DF(U) - √Δ) / 2`. -/
def slowSpeed (μw μo μg : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  ((coreyJacobian μw μo μg U).trace - Real.sqrt (jacDiscr μw μo μg U)) / 2

/-- Fast characteristic speed `λ_f(U) = (tr DF(U) + √Δ) / 2`. -/
def fastSpeed (μw μo μg : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  ((coreyJacobian μw μo μg U).trace + Real.sqrt (jacDiscr μw μo μg U)) / 2

lemma slowSpeed_def :
    slowSpeed = fun μw μo μg U ↦
      ((coreyJacobian μw μo μg U).trace - Real.sqrt (jacDiscr μw μo μg U)) / 2 := (rfl)

lemma fastSpeed_def :
    fastSpeed = fun μw μo μg U ↦
      ((coreyJacobian μw μo μg U).trace + Real.sqrt (jacDiscr μw μo μg U)) / 2 := (rfl)

@[simp] lemma slowSpeed_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    slowSpeed μw μo μg U =
      ((coreyJacobian μw μo μg U).trace - Real.sqrt (jacDiscr μw μo μg U)) / 2 := (rfl)

@[simp] lemma fastSpeed_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    fastSpeed μw μo μg U =
      ((coreyJacobian μw μo μg U).trace + Real.sqrt (jacDiscr μw μo μg U)) / 2 := (rfl)

lemma slowSpeed_le_fastSpeed (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    slowSpeed μw μo μg U ≤ fastSpeed μw μo μg U := by
  simp only [slowSpeed_apply, fastSpeed_apply]
  linarith [Real.sqrt_nonneg (jacDiscr μw μo μg U)]

private lemma jacDiscr_factor_identity (pw po pg u v lT : ℝ) (hlT : lT ≠ 0) :
    (2 * (u * (po + pg) - v * (pw + pg)) / lT ^ 2) ^ 2 +
      4 * (-(2 * pw * v / lT ^ 2)) * (-(2 * po * u / lT ^ 2)) =
      4 / lT ^ 4 * ((u * (po + pg) - v * (pw + pg)) ^ 2 + 4 * pw * po * u * v) := by
  field_simp [hlT]
  ring

private lemma jacDiscr_core_identity (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    let sw := U 0
    let so := U 1
    let sg := satGas U
    let lw := sw ^ 2 / μw
    let lo := so ^ 2 / μo
    let lg := sg ^ 2 / μg
    let lT := lw + lo + lg
    lT ≠ 0 →
      jacDiscr μw μo μg U =
        4 / lT ^ 4 * (((sw / μw - sg / μg) * (lo + lg) - (so / μo - sg / μg) * (lw + lg)) ^ 2 +
          4 * lw * lo * (sw / μw - sg / μg) * (so / μo - sg / μg)) := by
  intro sw so sg lw lo lg lT hlT
  simp only [jacDiscr_apply, coreyJacobian_apply]
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 :
      (2 * (sw / μw * (lo + lg) + sg / μg * lw) / lT ^ 2 +
        2 * (so / μo * (lw + lg) + sg / μg * lo) / lT ^ 2) ^ 2 -
        4 * (2 * (sw / μw * (lo + lg) + sg / μg * lw) / lT ^ 2 *
          (2 * (so / μo * (lw + lg) + sg / μg * lo) / lT ^ 2) -
          -(2 * lw * (so / μo - sg / μg) / lT ^ 2) *
            -(2 * lo * (sw / μw - sg / μg) / lT ^ 2)) =
      (2 * ((sw / μw - sg / μg) * (lo + lg) - (so / μo - sg / μg) * (lw + lg)) / lT ^ 2) ^ 2 +
        4 * (-(2 * lw * (so / μo - sg / μg) / lT ^ 2)) *
          (-(2 * lo * (sw / μw - sg / μg) / lT ^ 2)) := by
    field_simp [hlT]
    ring
  rw [h1]
  have hf := jacDiscr_factor_identity lw lo lg (sw / μw - sg / μg) (so / μo - sg / μg) lT hlT
  simpa only [mul_assoc] using hf

private lemma discr_quad_nonneg {pw po pg : ℝ} (u v : ℝ) (hpw : 0 ≤ pw) (hpo : 0 ≤ po)
    (hpg : 0 ≤ pg) :
    0 ≤ (u * (po + pg) - v * (pw + pg)) ^ 2 + 4 * pw * po * u * v := by
  rcases le_or_gt 0 (u * v) with huv | huv
  · have h1 : 0 ≤ 4 * pw * po * (u * v) := mul_nonneg (by positivity) huv
    linarith [sq_nonneg (u * (po + pg) - v * (pw + pg))]
  · have hid :
        (u * (po + pg) - v * (pw + pg)) ^ 2 + 4 * pw * po * u * v =
          (u * po + v * pw) ^ 2 + 2 * pg * (u ^ 2 * po + v ^ 2 * pw + (-u * v) * (pw + po)) +
            pg ^ 2 * (u - v) ^ 2 := by ring
    rw [hid]
    have hnuv : 0 ≤ -u * v := by linarith
    have ht1 : 0 ≤ (u * po + v * pw) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ 2 * pg * (u ^ 2 * po + v ^ 2 * pw + (-u * v) * (pw + po)) := by
      refine mul_nonneg (by positivity) ?_
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hpo) (mul_nonneg (sq_nonneg _) hpw))
        (mul_nonneg hnuv (add_nonneg hpw hpo))
    have ht3 : 0 ≤ pg ^ 2 * (u - v) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith

theorem jacDiscr_nonneg_of_mem_satTriangle {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    0 ≤ jacDiscr μw μo μg U := by
  have hT := (totalMobility_pos hμw hμo hμg U).ne'
  rw [totalMobility_apply] at hT
  rw [jacDiscr_core_identity μw μo μg U hT]
  refine mul_nonneg (div_nonneg (by norm_num) (by positivity)) ?_
  have hq := discr_quad_nonneg (U 0 / μw - satGas U / μg) (U 1 / μo - satGas U / μg)
    (div_nonneg (sq_nonneg (U 0)) hμw.le) (div_nonneg (sq_nonneg (U 1)) hμo.le)
    (div_nonneg (sq_nonneg (satGas U)) hμg.le)
  simpa only [mul_assoc] using hq

theorem slowSpeed_lt_fastSpeed_of_mem_satTriangleInterior {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) {U : Fin 2 → ℝ}
    (hU : U ∈ satTriangleInterior) (hne : U ≠ umbilicPoint μw μo μg) :
    slowSpeed μw μo μg U < fastSpeed μw μo μg U := by
  have hT := totalMobility_pos hμw hμo hμg U
  rw [totalMobility_apply] at hT
  have hU' := mem_satTriangleInterior_iff.mp hU
  have hsg_pos : 0 < satGas U := by simp only [satGas_apply]; linarith
  have hlw : 0 < (U 0) ^ 2 / μw := div_pos (sq_pos_of_pos hU'.1) hμw
  have hlo : 0 < (U 1) ^ 2 / μo := div_pos (sq_pos_of_pos hU'.2.1) hμo
  have hlg : 0 < (satGas U) ^ 2 / μg := div_pos (sq_pos_of_pos hsg_pos) hμg
  let u := U 0 / μw - satGas U / μg
  let v := U 1 / μo - satGas U / μg
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    have hsum : μw + μo + μg ≠ 0 := by linarith
    have hcw : U 0 / μw = satGas U / μg := sub_eq_zero.mp h.1
    have hco : U 1 / μo = satGas U / μg := sub_eq_zero.mp h.2
    have hsg_eq : satGas U = μg / (μw + μo + μg) := by
      have hw : U 0 = μw * (satGas U / μg) := by field_simp [hμw.ne'] at hcw ⊢; linarith
      have ho : U 1 = μo * (satGas U / μg) := by field_simp [hμo.ne'] at hco ⊢; linarith
      have htot : U 0 + U 1 + satGas U = 1 := by simp [satGas_apply]
      rw [hw, ho] at htot
      field_simp [hμg.ne', hsum] at htot ⊢
      linarith
    ext i
    fin_cases i
    · simp only [Fin.reduceFinMk, umbilicPoint_zero]
      rw [hsg_eq] at hcw
      field_simp [hμw.ne', hμg.ne', hsum] at hcw ⊢
      linarith
    · simp only [Fin.reduceFinMk, umbilicPoint_one]
      rw [hsg_eq] at hco
      field_simp [hμo.ne', hμg.ne', hsum] at hco ⊢
      linarith
  have hdisc_pos : 0 < jacDiscr μw μo μg U := by
    rw [jacDiscr_core_identity μw μo μg U hT.ne']
    refine mul_pos (div_pos (by norm_num) (pow_pos hT 4)) ?_
    rcases le_or_gt 0 (u * v) with huv | huv
    · by_cases hzero : u * v = 0
      · have hsq : 0 < (u * ((U 1) ^ 2 / μo + (satGas U) ^ 2 / μg) -
            v * ((U 0) ^ 2 / μw + (satGas U) ^ 2 / μg)) ^ 2 := by
          refine sq_pos_of_ne_zero fun heq ↦ ?_
          rcases mul_eq_zero.mp hzero with hu | hv
          · simp only [hu, zero_mul, zero_sub, neg_eq_zero] at heq
            rcases mul_eq_zero.mp heq with hv0 | hpos0
            · exact huv_ne.elim (fun ha ↦ ha hu) (fun hb ↦ hb hv0)
            · linarith
          · simp only [hv, zero_mul, sub_zero] at heq
            rcases mul_eq_zero.mp heq with hu0 | hpos0
            · exact huv_ne.elim (fun ha ↦ ha hu0) (fun hb ↦ hb hv)
            · linarith
        have hm : 0 ≤ 4 * ((U 0) ^ 2 / μw) * ((U 1) ^ 2 / μo) * u * v := by
          rw [mul_assoc]
          exact mul_nonneg (by positivity) huv
        linarith
      · have huv_pos : 0 < u * v := lt_of_le_of_ne huv (Ne.symm hzero)
        have h1 : 0 < 4 * ((U 0) ^ 2 / μw) * ((U 1) ^ 2 / μo) * (u * v) := by positivity
        have h2 : 0 ≤ (u * ((U 1) ^ 2 / μo + (satGas U) ^ 2 / μg) -
            v * ((U 0) ^ 2 / μw + (satGas U) ^ 2 / μg)) ^ 2 := sq_nonneg _
        linarith
    · have hid :
          (u * ((U 1) ^ 2 / μo + (satGas U) ^ 2 / μg) -
              v * ((U 0) ^ 2 / μw + (satGas U) ^ 2 / μg)) ^ 2 +
            4 * ((U 0) ^ 2 / μw) * ((U 1) ^ 2 / μo) * u * v =
            (u * ((U 1) ^ 2 / μo) + v * ((U 0) ^ 2 / μw)) ^ 2 +
              2 * ((satGas U) ^ 2 / μg) *
                (u ^ 2 * ((U 1) ^ 2 / μo) + v ^ 2 * ((U 0) ^ 2 / μw) +
                  (-u * v) * ((U 0) ^ 2 / μw + (U 1) ^ 2 / μo)) +
              ((satGas U) ^ 2 / μg) ^ 2 * (u - v) ^ 2 := by ring
      rw [hid]
      have hnuv : 0 < -u * v := by linarith
      have hmid : 0 < 2 * ((satGas U) ^ 2 / μg) *
          (u ^ 2 * ((U 1) ^ 2 / μo) + v ^ 2 * ((U 0) ^ 2 / μw) +
            (-u * v) * ((U 0) ^ 2 / μw + (U 1) ^ 2 / μo)) := by
        refine mul_pos (by positivity) ?_
        have ha : 0 ≤ u ^ 2 * ((U 1) ^ 2 / μo) + v ^ 2 * ((U 0) ^ 2 / μw) := by positivity
        have hb : 0 < (-u * v) * ((U 0) ^ 2 / μw + (U 1) ^ 2 / μo) := by positivity
        linarith
      linarith [sq_nonneg (u * ((U 1) ^ 2 / μo) + v * ((U 0) ^ 2 / μw)),
        mul_nonneg (sq_nonneg ((satGas U) ^ 2 / μg)) (sq_nonneg (u - v))]
  simp only [slowSpeed_apply, fastSpeed_apply]
  linarith [Real.sqrt_pos.mpr hdisc_pos]

theorem slowSpeed_umbilicPoint {μw μo μg : ℝ} (hμw : μw ≠ 0) (hμo : μo ≠ 0) (hμg : μg ≠ 0)
    (hsum : μw + μo + μg ≠ 0) :
    slowSpeed μw μo μg (umbilicPoint μw μo μg) = 2 := by
  simp only [slowSpeed_apply, jacDiscr_apply, coreyJacobian_umbilicPoint hμw hμo hμg hsum]
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

theorem fastSpeed_umbilicPoint {μw μo μg : ℝ} (hμw : μw ≠ 0) (hμo : μo ≠ 0) (hμg : μg ≠ 0)
    (hsum : μw + μo + μg ≠ 0) :
    fastSpeed μw μo μg (umbilicPoint μw μo μg) = 2 := by
  simp only [fastSpeed_apply, jacDiscr_apply, coreyJacobian_umbilicPoint hμw hμo hμg hsum]
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

theorem isPlanarCharRoot_slowSpeed {μw μo μg : ℝ} {U : Fin 2 → ℝ}
    (hdisc : 0 ≤ jacDiscr μw μo μg U) :
    let A := coreyJacobian μw μo μg U
    ODE.IsPlanarCharRoot (A 0 0) (A 0 1) (A 1 0) (A 1 1) (slowSpeed μw μo μg U) := by
  intro A
  rw [ODE.isPlanarCharRoot_iff]
  simp only [slowSpeed_apply, jacDiscr_apply] at hdisc ⊢
  have htr : A 0 0 + A 1 1 = A.trace := (Matrix.trace_fin_two A).symm
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A.det := (Matrix.det_fin_two A).symm
  norm_cast
  rw [htr, hdet]
  have hsq : Real.sqrt (A.trace ^ 2 - 4 * A.det) ^ 2 = A.trace ^ 2 - 4 * A.det :=
    Real.sq_sqrt hdisc
  nlinarith

theorem isPlanarCharRoot_fastSpeed {μw μo μg : ℝ} {U : Fin 2 → ℝ}
    (hdisc : 0 ≤ jacDiscr μw μo μg U) :
    let A := coreyJacobian μw μo μg U
    ODE.IsPlanarCharRoot (A 0 0) (A 0 1) (A 1 0) (A 1 1) (fastSpeed μw μo μg U) := by
  intro A
  rw [ODE.isPlanarCharRoot_iff]
  simp only [fastSpeed_apply, jacDiscr_apply] at hdisc ⊢
  have htr : A 0 0 + A 1 1 = A.trace := (Matrix.trace_fin_two A).symm
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A.det := (Matrix.det_fin_two A).symm
  norm_cast
  rw [htr, hdet]
  have hsq : Real.sqrt (A.trace ^ 2 - 4 * A.det) ^ 2 = A.trace ^ 2 - 4 * A.det :=
    Real.sq_sqrt hdisc
  nlinarith

/-- A nonzero vector `r : Fin 2 → ℝ` is a right eigenvector of `A` for eigenvalue `λ`. -/
def IsRightEigenvec (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (r : Fin 2 → ℝ) : Prop :=
  r ≠ 0 ∧ A *ᵥ r = lam • r

/-- A nonzero row vector `l : Fin 2 → ℝ` is a left eigenvector of `A` for eigenvalue `λ`. -/
def IsLeftEigenvec (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (l : Fin 2 → ℝ) : Prop :=
  l ≠ 0 ∧ l ᵥ* A = lam • l

@[simp] lemma isRightEigenvec_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ} {r : Fin 2 → ℝ} :
    IsRightEigenvec A lam r ↔ r ≠ 0 ∧ A *ᵥ r = lam • r := (Iff.rfl)

@[simp] lemma isLeftEigenvec_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ} {l : Fin 2 → ℝ} :
    IsLeftEigenvec A lam l ↔ l ≠ 0 ∧ l ᵥ* A = lam • l := (Iff.rfl)

end CoreyModel

/-! ### 3. Hugoniot Locus, Lax Criteria, Capillary Matrices, and Viscous Profiles -/

section ShocksAndViscosity

/-- Hugoniot locus `H(U⁻) = {U ∈ Ω | ∃ σ, F(U) - F(U⁻) = σ (U - U⁻)}`. -/
def hugoniotLocus (μw μo μg : ℝ) (Uminus : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {U ∈ satTriangle |
    ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus U}

lemma mem_hugoniotLocus_iff {μw μo μg : ℝ} {Uminus U : Fin 2 → ℝ} :
    U ∈ hugoniotLocus μw μo μg Uminus ↔
      U ∈ satTriangle ∧
        ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus U :=
  (Iff.rfl)

/-- Lax slow-shock inequalities (`def:Laxshocks`): `λ_s(U⁺) < σ < λ_s(U⁻)` and `σ < λ_f(U⁺)`. -/
def IsLaxSlowShock (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
    slowSpeed μw μo μg Uplus < σ ∧ σ < slowSpeed μw μo μg Uminus ∧
    σ < fastSpeed μw μo μg Uplus

lemma isLaxSlowShock_iff {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsLaxSlowShock μw μo μg σ Uminus Uplus ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
        slowSpeed μw μo μg Uplus < σ ∧ σ < slowSpeed μw μo μg Uminus ∧
        σ < fastSpeed μw μo μg Uplus := (Iff.rfl)

/-- Lax fast-shock inequalities (`def:Laxshocks`): `λ_f(U⁺) < σ < λ_f(U⁻)` and `λ_s(U⁻) < σ`. -/
def IsLaxFastShock (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
    fastSpeed μw μo μg Uplus < σ ∧ σ < fastSpeed μw μo μg Uminus ∧
    slowSpeed μw μo μg Uminus < σ

lemma isLaxFastShock_iff {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsLaxFastShock μw μo μg σ Uminus Uplus ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
        fastSpeed μw μo μg Uplus < σ ∧ σ < fastSpeed μw μo μg Uminus ∧
        slowSpeed μw μo μg Uminus < σ := (Iff.rfl)

/-- Crossing discontinuity (`def:Laxshocks`): distinct states `U⁻ ≠ U⁺` satisfying
Rankine–Hugoniot and `λ_s < σ < λ_f` at both `U⁻` and `U⁺`. -/
def IsCrossingDiscontinuity (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  Uminus ≠ Uplus ∧
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
    slowSpeed μw μo μg Uminus < σ ∧ σ < fastSpeed μw μo μg Uminus ∧
    slowSpeed μw μo μg Uplus < σ ∧ σ < fastSpeed μw μo μg Uplus

lemma isCrossingDiscontinuity_iff {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsCrossingDiscontinuity μw μo μg σ Uminus Uplus ↔
      Uminus ≠ Uplus ∧
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
        slowSpeed μw μo μg Uminus < σ ∧ σ < fastSpeed μw μo μg Uminus ∧
        slowSpeed μw μo μg Uplus < σ ∧ σ < fastSpeed μw μo μg Uplus := (Iff.rfl)

/-- Overcompressive shock inequalities (`def:Laxshocks`): `λ_f(U⁺) < σ < λ_s(U⁻)`. -/
def IsOvercompressiveShock (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
    fastSpeed μw μo μg Uplus < σ ∧ σ < slowSpeed μw μo μg Uminus

lemma isOvercompressiveShock_iff {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsOvercompressiveShock μw μo μg σ Uminus Uplus ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
        fastSpeed μw μo μg Uplus < σ ∧ σ < slowSpeed μw μo μg Uminus := (Iff.rfl)

/-- Mobility factor `Q(U)` in the capillary viscosity matrix `B(U) = Q(U) P'(U)`
(`\eqref{system6}`). -/
def capillaryQ (μw μo μg : ℝ) (U : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lw := (U 0) ^ 2 / μw
  let lo := (U 1) ^ 2 / μo
  let fw := coreyFracW μw μo μg U
  let fo := coreyFracO μw μo μg U
  Matrix.of ![![lw * (1 - fw), -(lw * fo)], ![-(lo * fw), lo * (1 - fo)]]

/-- Capillary-pressure Jacobian matrix `P'(U)` (`\eqref{PUprima}`). -/
def capillaryP' (cow cog : ℝ) (U : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let sw := U 0
  let sg := satGas U
  let varsigma := (cow / 2) * (1 + sw) / (sw * Real.sqrt sw)
  let tau := (cog / 2) * (1 + sg) / (sg * Real.sqrt sg)
  Matrix.of ![![varsigma + tau, tau], ![tau, tau]]

/-- Realistic capillary viscosity matrix `B(U) = Q(U) P'(U)`. -/
def capillaryB (μw μo μg cow cog : ℝ) (U : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  capillaryQ μw μo μg U * capillaryP' cow cog U

lemma capillaryQ_apply (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    capillaryQ μw μo μg U =
      let lw := (U 0) ^ 2 / μw
      let lo := (U 1) ^ 2 / μo
      let fw := coreyFracW μw μo μg U
      let fo := coreyFracO μw μo μg U
      Matrix.of ![![lw * (1 - fw), -(lw * fo)], ![-(lo * fw), lo * (1 - fo)]] := (rfl)

lemma capillaryP'_apply (cow cog : ℝ) (U : Fin 2 → ℝ) :
    capillaryP' cow cog U =
      let sw := U 0
      let sg := satGas U
      let varsigma := (cow / 2) * (1 + sw) / (sw * Real.sqrt sw)
      let tau := (cog / 2) * (1 + sg) / (sg * Real.sqrt sg)
      Matrix.of ![![varsigma + tau, tau], ![tau, tau]] := (rfl)

lemma capillaryB_apply (μw μo μg cow cog : ℝ) (U : Fin 2 → ℝ) :
    capillaryB μw μo μg cow cog U = capillaryQ μw μo μg U * capillaryP' cow cog U := (rfl)

/-- Vector field of the adjugate-rescaled traveling-wave ODE `\eqref{V9}`:
`V(U) = adj(B(U)) (F(U) - F(U⁻) - σ (U - U⁻))`. -/
def rescaledViscousField (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Uminus : Fin 2 → ℝ) (σ : ℝ)
    (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (B U).adjugate *ᵥ (F U - F Uminus - σ • (U - Uminus))

@[simp] lemma rescaledViscousField_apply (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Uminus : Fin 2 → ℝ) (σ : ℝ)
    (U : Fin 2 → ℝ) :
    rescaledViscousField F B Uminus σ U =
      (B U).adjugate *ᵥ (F U - F Uminus - σ • (U - Uminus)) := (rfl)

/-- Traveling-wave viscous profile solving the unrescaled ODE `\eqref{V8}` inside `Ω`. -/
def IsViscousProfile (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (Uminus Uplus : Fin 2 → ℝ)
    (γ : ℝ → Fin 2 → ℝ) : Prop :=
  (∀ ξ : ℝ, γ ξ ∈ satTriangle ∧ ∃ dγ : Fin 2 → ℝ, HasDerivAt γ dγ ξ ∧
      B (γ ξ) *ᵥ dγ = F (γ ξ) - F Uminus - σ • (γ ξ - Uminus)) ∧
    Tendsto γ atBot (𝓝 Uminus) ∧
    Tendsto γ atTop (𝓝 Uplus)

lemma isViscousProfile_iff {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    {γ : ℝ → Fin 2 → ℝ} :
    IsViscousProfile F B σ Uminus Uplus γ ↔
      (∀ ξ : ℝ, γ ξ ∈ satTriangle ∧ ∃ dγ : Fin 2 → ℝ, HasDerivAt γ dγ ξ ∧
          B (γ ξ) *ᵥ dγ = F (γ ξ) - F Uminus - σ • (γ ξ - Uminus)) ∧
        Tendsto γ atBot (𝓝 Uminus) ∧
        Tendsto γ atTop (𝓝 Uplus) := (Iff.rfl)

/-- Traveling-wave viscous profile solving the adjugate-rescaled ODE `\eqref{V9}` inside `Ω`. -/
def IsRescaledViscousProfile (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (Uminus Uplus : Fin 2 → ℝ)
    (γ : ℝ → Fin 2 → ℝ) : Prop :=
  (∀ η : ℝ, γ η ∈ satTriangle ∧
      HasDerivAt γ (rescaledViscousField F B Uminus σ (γ η)) η) ∧
    Tendsto γ atBot (𝓝 Uminus) ∧
    Tendsto γ atTop (𝓝 Uplus)

lemma isRescaledViscousProfile_iff {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    {γ : ℝ → Fin 2 → ℝ} :
    IsRescaledViscousProfile F B σ Uminus Uplus γ ↔
      (∀ η : ℝ, γ η ∈ satTriangle ∧
          HasDerivAt γ (rescaledViscousField F B Uminus σ (γ η)) η) ∧
        Tendsto γ atBot (𝓝 Uminus) ∧
        Tendsto γ atTop (𝓝 Uplus) := (Iff.rfl)

theorem isViscousProfile_id_iff_isRescaledViscousProfile
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (σ : ℝ) (Uminus Uplus : Fin 2 → ℝ)
    (γ : ℝ → Fin 2 → ℝ) :
    IsViscousProfile F (fun _ ↦ 1) σ Uminus Uplus γ ↔
      IsRescaledViscousProfile F (fun _ ↦ 1) σ Uminus Uplus γ := by
  simp only [IsViscousProfile, IsRescaledViscousProfile, rescaledViscousField_apply,
    Matrix.adjugate_one, Matrix.one_mulVec]
  constructor
  · rintro ⟨h, hb, ht⟩
    refine ⟨fun ξ ↦ ?_, hb, ht⟩
    obtain ⟨hmem, dγ, hd, heq⟩ := h ξ
    exact ⟨hmem, heq ▸ hd⟩
  · rintro ⟨h, hb, ht⟩
    refine ⟨fun ξ ↦ ?_, hb, ht⟩
    obtain ⟨hmem, hd⟩ := h ξ
    exact ⟨hmem, _, hd, rfl⟩

theorem equilibrium_of_satisfiesRankineHugoniot (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) {σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    (hRH : MeasureTheory.SatisfiesRankineHugoniot F σ Uminus Uplus) :
    rescaledViscousField F B Uminus σ Uminus = 0 ∧
      rescaledViscousField F B Uminus σ Uplus = 0 := by
  rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH
  simp [rescaledViscousField_apply, hRH]

/-- Admissible undercompressive shock (`def:Laxshocks` crossing + viscous profile). -/
def IsAdmissibleUndercompressiveShock (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  Uminus ∈ satTriangle ∧ Uplus ∈ satTriangle ∧
    IsCrossingDiscontinuity μw μo μg σ Uminus Uplus ∧
    ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) B σ Uminus Uplus γ

lemma isAdmissibleUndercompressiveShock_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsAdmissibleUndercompressiveShock μw μo μg B σ Uminus Uplus ↔
      Uminus ∈ satTriangle ∧ Uplus ∈ satTriangle ∧
        IsCrossingDiscontinuity μw μo μg σ Uminus Uplus ∧
        ∃ γ : ℝ → Fin 2 → ℝ,
          IsRescaledViscousProfile (coreyFlux μw μo μg) B σ Uminus Uplus γ := (Iff.rfl)

end ShocksAndViscosity

/-! ### 4. Planar Equilibrium Classification, Characteristic Shocks, and Bifurcation Loci -/

section EquilibriaAndBifurcations

/-- Planar hyperbolic repeller: all eigenvalues of linearization `A` have strictly positive
real part. -/
def IsPlanarRepeller (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ μ : ℂ, ODE.IsPlanarCharRoot (A 0 0) (A 0 1) (A 1 0) (A 1 1) μ → 0 < μ.re

lemma isPlanarRepeller_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPlanarRepeller A =
      ∀ μ : ℂ, ODE.IsPlanarCharRoot (A 0 0) (A 0 1) (A 1 0) (A 1 1) μ → 0 < μ.re := (rfl)

/-- Planar hyperbolic saddle: `det A < 0` (one positive and one negative real eigenvalue). -/
def IsPlanarSaddle (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := A.det < 0

lemma isPlanarSaddle_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlanarSaddle A ↔ A.det < 0 := (Iff.rfl)

/-- Planar hyperbolic attractor: all eigenvalues of `A` have strictly negative real part. -/
def IsPlanarAttractor (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ μ : ℂ, ODE.IsPlanarCharRoot (A 0 0) (A 0 1) (A 1 0) (A 1 1) μ → μ.re < 0

lemma isPlanarAttractor_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPlanarAttractor A =
      ∀ μ : ℂ, ODE.IsPlanarCharRoot (A 0 0) (A 0 1) (A 1 0) (A 1 1) μ → μ.re < 0 := (rfl)

/-- Planar saddle-node repeller-saddle: zero determinant and strictly positive trace. -/
def IsPlanarRepellerSaddle (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := A.det = 0 ∧ 0 < A.trace

lemma isPlanarRepellerSaddle_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlanarRepellerSaddle A ↔ A.det = 0 ∧ 0 < A.trace := (Iff.rfl)

/-- Planar saddle-node saddle-attractor: zero determinant and strictly negative trace. -/
def IsPlanarSaddleAttractor (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := A.det = 0 ∧ A.trace < 0

lemma isPlanarSaddleAttractor_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlanarSaddleAttractor A ↔ A.det = 0 ∧ A.trace < 0 := (Iff.rfl)

theorem isPlanarRepeller_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPlanarRepeller A ↔ 0 < A.trace ∧ 0 < A.det := by
  have hiff := ODE.forall_re_neg_of_isPlanarCharRoot_iff (-A 0 0) (-A 0 1) (-A 1 0) (-A 1 1)
  constructor
  · intro h
    have hneg : ∀ μ : ℂ, ODE.IsPlanarCharRoot (-A 0 0) (-A 0 1) (-A 1 0) (-A 1 1) μ →
        μ.re < 0 := by
      intro μ hμ
      have hroot : ODE.IsPlanarCharRoot (A 0 0) (A 0 1) (A 1 0) (A 1 1) (-μ) := by
        rw [ODE.isPlanarCharRoot_iff] at hμ ⊢
        push_cast at hμ ⊢
        linear_combination hμ
      simpa using h (-μ) hroot
    obtain ⟨htr, hdet⟩ := hiff.mp hneg
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htr, hdet⟩ μ hμ
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdet
    have hneg : ODE.IsPlanarCharRoot (-A 0 0) (-A 0 1) (-A 1 0) (-A 1 1) (-μ) := by
      rw [ODE.isPlanarCharRoot_iff] at hμ ⊢
      push_cast at hμ ⊢
      linear_combination hμ
    have htr' : -A 0 0 + -A 1 1 < 0 := by linarith
    have hdet' : 0 < -A 0 0 * -A 1 1 - -A 0 1 * -A 1 0 := by linarith
    have := (hiff.mpr ⟨htr', hdet'⟩) (-μ) hneg
    simpa using this

theorem isPlanarAttractor_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPlanarAttractor A ↔ A.trace < 0 ∧ 0 < A.det := by
  simpa [IsPlanarAttractor, Matrix.trace_fin_two, Matrix.det_fin_two] using
    ODE.forall_re_neg_of_isPlanarCharRoot_iff (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-- Linearized vector field `DF(U) - σ I` for identity viscosity `B = I`. -/
def linearizedIdField (μw μo μg σ : ℝ) (U : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  coreyJacobian μw μo μg U - σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma linearizedIdField_apply (μw μo μg σ : ℝ) (U : Fin 2 → ℝ) :
    linearizedIdField μw μo μg σ U =
      coreyJacobian μw μo μg U - σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)

private lemma char_poly_det_trace_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (σ s f : ℝ)
    (hs : s = (A.trace - Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2)
    (hf : f = (A.trace + Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2)
    (hdisc : 0 ≤ A.trace ^ 2 - 4 * A.det) :
    (A - σ • 1).trace = (s - σ) + (f - σ) ∧ (A - σ • 1).det = (s - σ) * (f - σ) := by
  have htr : (A - σ • 1).trace = A.trace - 2 * σ := by
    simp [Matrix.trace_fin_two]; ring
  have hdet : (A - σ • 1).det = A.det - A.trace * σ + σ ^ 2 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  have hsq : Real.sqrt (A.trace ^ 2 - 4 * A.det) ^ 2 = A.trace ^ 2 - 4 * A.det :=
    Real.sq_sqrt hdisc
  rw [hs, hf]
  constructor <;> linarith

/-- Equivalence between Lax shock types (`def:Laxshocks`) and equilibrium types (`def:typeEqui`)
for identity viscosity `B = I`. -/
theorem typeEqui_of_lax_id {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    (hdiscMinus : 0 ≤ jacDiscr μw μo μg Uminus) (hdiscPlus : 0 ≤ jacDiscr μw μo μg Uplus) :
    (IsLaxSlowShock μw μo μg σ Uminus Uplus →
      IsPlanarRepeller (linearizedIdField μw μo μg σ Uminus) ∧
        IsPlanarSaddle (linearizedIdField μw μo μg σ Uplus)) ∧
    (IsLaxFastShock μw μo μg σ Uminus Uplus →
      IsPlanarSaddle (linearizedIdField μw μo μg σ Uminus) ∧
        IsPlanarAttractor (linearizedIdField μw μo μg σ Uplus)) ∧
    (IsCrossingDiscontinuity μw μo μg σ Uminus Uplus →
      IsPlanarSaddle (linearizedIdField μw μo μg σ Uminus) ∧
        IsPlanarSaddle (linearizedIdField μw μo μg σ Uplus)) ∧
    (IsOvercompressiveShock μw μo μg σ Uminus Uplus →
      IsPlanarRepeller (linearizedIdField μw μo μg σ Uminus) ∧
        IsPlanarAttractor (linearizedIdField μw μo μg σ Uplus)) := by
  obtain ⟨htm, hdm⟩ := char_poly_det_trace_eq (coreyJacobian μw μo μg Uminus) σ
    (slowSpeed μw μo μg Uminus) (fastSpeed μw μo μg Uminus)
    (slowSpeed_apply _ _ _ _) (fastSpeed_apply _ _ _ _) hdiscMinus
  obtain ⟨htp, hdp⟩ := char_poly_det_trace_eq (coreyJacobian μw μo μg Uplus) σ
    (slowSpeed μw μo μg Uplus) (fastSpeed μw μo μg Uplus)
    (slowSpeed_apply _ _ _ _) (fastSpeed_apply _ _ _ _) hdiscPlus
  have hm_le := slowSpeed_le_fastSpeed μw μo μg Uminus
  have hp_le := slowSpeed_le_fastSpeed μw μo μg Uplus
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hs1, hs2, hf1⟩
    simp only [isPlanarRepeller_iff, IsPlanarSaddle, linearizedIdField_apply, htm, hdm, hdp]
    exact ⟨⟨by linarith, mul_pos (by linarith) (by linarith)⟩,
      mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  · rintro ⟨_, hf1, hf2, hs1⟩
    simp only [IsPlanarSaddle, isPlanarAttractor_iff, linearizedIdField_apply, hdm, htp, hdp]
    exact ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith),
      ⟨by linarith, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩⟩
  · rintro ⟨_, _, hm1, hm2, hp1, hp2⟩
    simp only [IsPlanarSaddle, linearizedIdField_apply, hdm, hdp]
    exact ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith),
      mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  · rintro ⟨_, hp1, hm1⟩
    simp only [isPlanarRepeller_iff, isPlanarAttractor_iff, linearizedIdField_apply,
      htm, hdm, htp, hdp]
    exact ⟨⟨by linarith, mul_pos (by linarith) (by linarith)⟩,
      ⟨by linarith, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩⟩

/-- Left-characteristic `s`-shock (`def:charequilibium`(1)): `λ_s(U⁺) < σ = λ_s(U⁻)` and
`σ < λ_f(U⁺)`. -/
def IsLeftCharSShock (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
    slowSpeed μw μo μg Uplus < σ ∧ σ = slowSpeed μw μo μg Uminus ∧
    σ < fastSpeed μw μo μg Uplus

lemma isLeftCharSShock_iff {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsLeftCharSShock μw μo μg σ Uminus Uplus ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
        slowSpeed μw μo μg Uplus < σ ∧ σ = slowSpeed μw μo μg Uminus ∧
        σ < fastSpeed μw μo μg Uplus := (Iff.rfl)

/-- Right-characteristic `f`-shock (`def:charequilibium`(2)): `λ_f(U⁺) = σ < λ_f(U⁻)` and
`λ_s(U⁻) < σ`. -/
def IsRightCharFShock (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
    fastSpeed μw μo μg Uplus = σ ∧ σ < fastSpeed μw μo μg Uminus ∧
    slowSpeed μw μo μg Uminus < σ

lemma isRightCharFShock_iff {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsRightCharFShock μw μo μg σ Uminus Uplus ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
        fastSpeed μw μo μg Uplus = σ ∧ σ < fastSpeed μw μo μg Uminus ∧
        slowSpeed μw μo μg Uminus < σ := (Iff.rfl)

/-- Left-characteristic `u`-shock (`def:charequilibium`(3)): `λ_s(U⁻) < σ = λ_f(U⁻)` and
`λ_s(U⁺) < σ < λ_f(U⁺)`. -/
def IsLeftCharUShock (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) : Prop :=
  MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
    slowSpeed μw μo μg Uminus < σ ∧ σ = fastSpeed μw μo μg Uminus ∧
    slowSpeed μw μo μg Uplus < σ ∧ σ < fastSpeed μw μo μg Uplus

lemma isLeftCharUShock_iff {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ} :
    IsLeftCharUShock μw μo μg σ Uminus Uplus ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
        slowSpeed μw μo μg Uminus < σ ∧ σ = fastSpeed μw μo μg Uminus ∧
        slowSpeed μw μo μg Uplus < σ ∧ σ < fastSpeed μw μo μg Uplus := (Iff.rfl)

/-- Equilibrium classification for characteristic shocks (`def:charequilibium`) with `B = I`. -/
theorem typeEqui_of_char_id {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    (hdiscMinus : 0 ≤ jacDiscr μw μo μg Uminus) (hdiscPlus : 0 ≤ jacDiscr μw μo μg Uplus) :
    (IsLeftCharSShock μw μo μg σ Uminus Uplus →
      slowSpeed μw μo μg Uminus < fastSpeed μw μo μg Uminus →
      IsPlanarRepellerSaddle (linearizedIdField μw μo μg σ Uminus) ∧
        IsPlanarSaddle (linearizedIdField μw μo μg σ Uplus)) ∧
    (IsRightCharFShock μw μo μg σ Uminus Uplus →
      slowSpeed μw μo μg Uplus < fastSpeed μw μo μg Uplus →
      IsPlanarSaddle (linearizedIdField μw μo μg σ Uminus) ∧
        IsPlanarSaddleAttractor (linearizedIdField μw μo μg σ Uplus)) ∧
    (IsLeftCharUShock μw μo μg σ Uminus Uplus →
      IsPlanarSaddleAttractor (linearizedIdField μw μo μg σ Uminus) ∧
        IsPlanarSaddle (linearizedIdField μw μo μg σ Uplus)) := by
  obtain ⟨htm, hdm⟩ := char_poly_det_trace_eq (coreyJacobian μw μo μg Uminus) σ
    (slowSpeed μw μo μg Uminus) (fastSpeed μw μo μg Uminus)
    (slowSpeed_apply _ _ _ _) (fastSpeed_apply _ _ _ _) hdiscMinus
  obtain ⟨htp, hdp⟩ := char_poly_det_trace_eq (coreyJacobian μw μo μg Uplus) σ
    (slowSpeed μw μo μg Uplus) (fastSpeed μw μo μg Uplus)
    (slowSpeed_apply _ _ _ _) (fastSpeed_apply _ _ _ _) hdiscPlus
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, hs1, hs2, hf1⟩ hstrict
    simp only [IsPlanarRepellerSaddle, IsPlanarSaddle, linearizedIdField_apply,
      htm, hdm, hdp]
    refine ⟨⟨by rw [hs2]; simp, by linarith⟩, mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  · rintro ⟨_, hf1, hf2, hs1⟩ hstrict
    simp only [IsPlanarSaddle, IsPlanarSaddleAttractor, linearizedIdField_apply,
      hdm, htp, hdp]
    refine ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith),
      ⟨by rw [hf1]; simp, by linarith⟩⟩
  · rintro ⟨_, hm1, hm2, hp1, hp2⟩
    simp only [IsPlanarSaddleAttractor, IsPlanarSaddle, linearizedIdField_apply,
      htm, hdm, hdp]
    exact ⟨⟨by rw [hm2]; simp, by linarith⟩,
      mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩

/-- Wave speed compatibility condition (`\eqref{eq:Cond_Compat}`): `v_f^a ≤ v_i^b`. -/
def IsSpeedCompatible (vFinalA vInitB : ℝ) : Prop := vFinalA ≤ vInitB

@[simp] lemma isSpeedCompatible_iff {vFinalA vInitB : ℝ} :
    IsSpeedCompatible vFinalA vInitB ↔ vFinalA ≤ vInitB := (Iff.rfl)

/-- Characteristic speed selector indexed by `Bool`: `false` = slow (`s`), `true` = fast (`f`). -/
def familySpeed (μw μo μg : ℝ) (isFast : Bool) (U : Fin 2 → ℝ) : ℝ :=
  if isFast then fastSpeed μw μo μg U else slowSpeed μw μo μg U

lemma familySpeed_def (μw μo μg : ℝ) (isFast : Bool) (U : Fin 2 → ℝ) :
    familySpeed μw μo μg isFast U =
      if isFast then fastSpeed μw μo μg U else slowSpeed μw μo μg U := (rfl)

@[simp] lemma familySpeed_false (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    familySpeed μw μo μg false U = slowSpeed μw μo μg U := (rfl)

@[simp] lemma familySpeed_true (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    familySpeed μw μo μg true U = fastSpeed μw μo μg U := (rfl)

/-- Secondary bifurcation locus for family `i` (`def:seconBif`): there exists `U' ∈ H(U) \ {U}`
and left eigenvector `l_i(U')` with `σ = λ_i(U')` and `l_i(U') · (U' - U) = 0`. -/
def InSecondaryBifurcationLocus (μw μo μg : ℝ) (isFast : Bool) (U : Fin 2 → ℝ) : Prop :=
  U ∈ satTriangle ∧ ∃ U' ∈ satTriangle, U' ≠ U ∧
    ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ U U' ∧
      familySpeed μw μo μg isFast U' = σ ∧
      ∃ l : Fin 2 → ℝ, IsLeftEigenvec (coreyJacobian μw μo μg U') σ l ∧
        (l ⬝ᵥ (U' - U)) = 0

lemma inSecondaryBifurcationLocus_iff {μw μo μg : ℝ} {isFast : Bool} {U : Fin 2 → ℝ} :
    InSecondaryBifurcationLocus μw μo μg isFast U ↔
      U ∈ satTriangle ∧ ∃ U' ∈ satTriangle, U' ≠ U ∧
        ∃ σ : ℝ, MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ U U' ∧
          familySpeed μw μo μg isFast U' = σ ∧
          ∃ l : Fin 2 → ℝ, IsLeftEigenvec (coreyJacobian μw μo μg U') σ l ∧
            (l ⬝ᵥ (U' - U)) = 0 := (Iff.rfl)

/-- `(i, j)`-Double contact locus (`def;DobleContact`): `U' ∈ H(U) \ {U}` with
`λ_i(U) = σ(U; U') = λ_j(U')`. -/
def InDoubleContactLocus (μw μo μg : ℝ) (isFastI isFastJ : Bool) (U : Fin 2 → ℝ) : Prop :=
  U ∈ satTriangle ∧ ∃ U' ∈ satTriangle, U' ≠ U ∧ ∃ σ : ℝ,
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ U U' ∧
      familySpeed μw μo μg isFastI U = σ ∧
      σ = familySpeed μw μo μg isFastJ U'

lemma inDoubleContactLocus_iff {μw μo μg : ℝ} {isFastI isFastJ : Bool} {U : Fin 2 → ℝ} :
    InDoubleContactLocus μw μo μg isFastI isFastJ U ↔
      U ∈ satTriangle ∧ ∃ U' ∈ satTriangle, U' ≠ U ∧ ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ U U' ∧
          familySpeed μw μo μg isFastI U = σ ∧
          σ = familySpeed μw μo μg isFastJ U' := (Iff.rfl)

/-- Fast double contact locus: `(f, f)`-double contact. -/
def InFastDoubleContactLocus (μw μo μg : ℝ) (U : Fin 2 → ℝ) : Prop :=
  InDoubleContactLocus μw μo μg true true U

lemma inFastDoubleContactLocus_iff {μw μo μg : ℝ} {U : Fin 2 → ℝ} :
    InFastDoubleContactLocus μw μo μg U ↔ InDoubleContactLocus μw μo μg true true U := (Iff.rfl)

/-- Mixed double contact locus: `(s, f)` or `(f, s)`-double contact. -/
def InMixedDoubleContactLocus (μw μo μg : ℝ) (U : Fin 2 → ℝ) : Prop :=
  InDoubleContactLocus μw μo μg false true U ∨ InDoubleContactLocus μw μo μg true false U

lemma inMixedDoubleContactLocus_iff {μw μo μg : ℝ} {U : Fin 2 → ℝ} :
    InMixedDoubleContactLocus μw μo μg U ↔
      InDoubleContactLocus μw μo μg false true U ∨
        InDoubleContactLocus μw μo μg true false U := (Iff.rfl)

/-- `i`-left-extension of a set `C ⊆ Ω` (`def:iLRExt`): states `U⁺ ∈ Ω` reached by a
characteristic shock `σ = λ_i(U⁻)` from some `U⁻ ∈ C`. -/
def leftExtension (μw μo μg : ℝ) (isFast : Bool) (C : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  {Uplus ∈ satTriangle | ∃ Uminus ∈ C, ∃ σ : ℝ,
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
      σ = familySpeed μw μo μg isFast Uminus}

lemma mem_leftExtension_iff {μw μo μg : ℝ} {isFast : Bool} {C : Set (Fin 2 → ℝ)}
    {Uplus : Fin 2 → ℝ} :
    Uplus ∈ leftExtension μw μo μg isFast C ↔
      Uplus ∈ satTriangle ∧ ∃ Uminus ∈ C, ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
          σ = familySpeed μw μo μg isFast Uminus := (Iff.rfl)

/-- `i`-right-extension of a set `C ⊆ Ω` (`def:iLRExt`): states `U⁺ ∈ Ω` reached by a
characteristic shock `σ = λ_i(U⁺)` from some `U⁻ ∈ C`. -/
def rightExtension (μw μo μg : ℝ) (isFast : Bool) (C : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  {Uplus ∈ satTriangle | ∃ Uminus ∈ C, ∃ σ : ℝ,
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
      σ = familySpeed μw μo μg isFast Uplus}

lemma mem_rightExtension_iff {μw μo μg : ℝ} {isFast : Bool} {C : Set (Fin 2 → ℝ)}
    {Uplus : Fin 2 → ℝ} :
    Uplus ∈ rightExtension μw μo μg isFast C ↔
      Uplus ∈ satTriangle ∧ ∃ Uminus ∈ C, ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus ∧
          σ = familySpeed μw μo μg isFast Uplus := (Iff.rfl)

end EquilibriaAndBifurcations

/-! ### 5. Wave Manifold Projections and Undercompressive Map -/

section WaveManifoldAndMap

/-- Undercompressive surface `T ⊆ Ω × Ω × ℝ` for diffusion matrix `B`. -/
def undercompressiveSurface (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p | IsAdmissibleUndercompressiveShock μw μo μg B p.2.2 p.1 p.2.1}

lemma mem_undercompressiveSurface_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ undercompressiveSurface μw μo μg B ↔
      IsAdmissibleUndercompressiveShock μw μo μg B p.2.2 p.1 p.2.1 := (Iff.rfl)

/-- Left projection `π⁻(U⁻, U⁺, σ) = U⁻` (`\eqref{eq:projPim}`). -/
def projLeft (p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) : Fin 2 → ℝ := p.1

/-- Right projection `π⁺(U⁻, U⁺, σ) = U⁺`. -/
def projRight (p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) : Fin 2 → ℝ := p.2.1

/-- Speed projection `(U⁻, U⁺, σ) ↦ σ`. -/
def projSpeed (p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) : ℝ := p.2.2

@[simp] lemma projLeft_apply (p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) : projLeft p = p.1 := (rfl)
@[simp] lemma projRight_apply (p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) : projRight p = p.2.1 := (rfl)
@[simp] lemma projSpeed_apply (p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) : projSpeed p = p.2.2 := (rfl)

/-- Undercompressive domain `D_T = π⁻[T]`. -/
def undercompressiveDomain (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  projLeft '' undercompressiveSurface μw μo μg B

lemma undercompressiveDomain_def (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    undercompressiveDomain μw μo μg B = projLeft '' undercompressiveSurface μw μo μg B := (rfl)

lemma mem_undercompressiveDomain_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uminus : Fin 2 → ℝ} :
    Uminus ∈ undercompressiveDomain μw μo μg B ↔
      ∃ p ∈ undercompressiveSurface μw μo μg B, p.1 = Uminus := (Iff.rfl)

/-- Undercompressive codomain `D'_T = π⁺[T]`. -/
def undercompressiveCodomain (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  projRight '' undercompressiveSurface μw μo μg B

lemma undercompressiveCodomain_def (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    undercompressiveCodomain μw μo μg B = projRight '' undercompressiveSurface μw μo μg B := (rfl)

lemma mem_undercompressiveCodomain_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uplus : Fin 2 → ℝ} :
    Uplus ∈ undercompressiveCodomain μw μo μg B ↔
      ∃ p ∈ undercompressiveSurface μw μo μg B, p.2.1 = Uplus := (Iff.rfl)

/-- Undercompressive map `T : U⁻ ↦ U⁺` (`\eqref{eq:tranMap}`) when `π⁻|_T` determines a unique
right state `U⁺` over `D_T`. -/
def undercompressiveMap (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Uminus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  @dite _ (∃ p ∈ undercompressiveSurface μw μo μg B, p.1 = Uminus) (Classical.propDecidable _)
    (fun h ↦ h.choose.2.1) (fun _ ↦ Uminus)

/-- Undercompressive speed map `σ_T : U⁻ ↦ σ` (`\eqref{eq:tranMapsspeed}`). -/
def undercompressiveSpeedMap (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Uminus : Fin 2 → ℝ) : ℝ :=
  @dite _ (∃ p ∈ undercompressiveSurface μw μo μg B, p.1 = Uminus) (Classical.propDecidable _)
    (fun h ↦ h.choose.2.2) (fun _ ↦ 0)

/-- Inverse undercompressive map `T⁻¹ : U⁺ ↦ U⁻` (`\eqref{eq:tranMapinv}`) when `π⁺|_T` determines
a unique left state `U⁻` over `D'_T`. -/
def undercompressiveInvMap (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Uplus : Fin 2 → ℝ) : Fin 2 → ℝ :=
  @dite _ (∃ p ∈ undercompressiveSurface μw μo μg B, p.2.1 = Uplus) (Classical.propDecidable _)
    (fun h ↦ h.choose.1) (fun _ ↦ Uplus)

/-- Over `D_T`, `(U⁻, T(U⁻), σ_T(U⁻))` belongs to the undercompressive surface `T`. -/
theorem mem_undercompressiveSurface_map {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uminus : Fin 2 → ℝ}
    (hdom : Uminus ∈ undercompressiveDomain μw μo μg B) :
    (Uminus, undercompressiveMap μw μo μg B Uminus,
      undercompressiveSpeedMap μw μo μg B Uminus) ∈ undercompressiveSurface μw μo μg B := by
  obtain ⟨p, hpT, hp1⟩ := hdom
  have hex : ∃ q ∈ undercompressiveSurface μw μo μg B, q.1 = Uminus := ⟨p, hpT, hp1⟩
  unfold undercompressiveMap undercompressiveSpeedMap
  rw [dite_eq_left hex, dite_eq_left hex]
  obtain ⟨hqT, hq1⟩ := hex.choose_spec
  have htriple : (Uminus, hex.choose.2.1, hex.choose.2.2) = hex.choose :=
    Prod.ext hq1.symm rfl
  rwa [htriple]

/-- When `(U⁻, U⁺, σ)` is the unique point of `T` with left state `U⁻`, `T(U⁻) = U⁺` and
`σ_T(U⁻) = σ`. -/
theorem undercompressiveMap_eq_of_unique {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uminus Uplus : Fin 2 → ℝ} {σ : ℝ}
    (hp : (Uminus, Uplus, σ) ∈ undercompressiveSurface μw μo μg B)
    (huniq : ∀ q ∈ undercompressiveSurface μw μo μg B, q.1 = Uminus → q = (Uminus, Uplus, σ)) :
    undercompressiveMap μw μo μg B Uminus = Uplus ∧
      undercompressiveSpeedMap μw μo μg B Uminus = σ := by
  have hex : ∃ q ∈ undercompressiveSurface μw μo μg B, q.1 = Uminus :=
    ⟨(Uminus, Uplus, σ), hp, rfl⟩
  unfold undercompressiveMap undercompressiveSpeedMap
  rw [dite_eq_left hex, dite_eq_left hex]
  have hch := huniq hex.choose hex.choose_spec.1 hex.choose_spec.2
  simp [hch]

/-- Graph characterization `\eqref{eq:setUngraphi}` when `π⁻|_T` is injective. -/
theorem undercompressiveSurface_eq_graph {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hinj : ∀ p ∈ undercompressiveSurface μw μo μg B,
      ∀ q ∈ undercompressiveSurface μw μo μg B, p.1 = q.1 → p = q) :
    undercompressiveSurface μw μo μg B =
      {p | ∃ Uminus ∈ undercompressiveDomain μw μo μg B,
        p = (Uminus, undercompressiveMap μw μo μg B Uminus,
          undercompressiveSpeedMap μw μo μg B Uminus)} := by
  ext ⟨Uminus, Uplus, σ⟩
  constructor
  · intro hp
    have hdom : Uminus ∈ undercompressiveDomain μw μo μg B :=
      ⟨(Uminus, Uplus, σ), hp, rfl⟩
    obtain ⟨hT, hσ⟩ := undercompressiveMap_eq_of_unique hp fun q hq hq1 ↦
      hinj q hq (Uminus, Uplus, σ) hp hq1
    exact ⟨Uminus, hdom, by simp [hT, hσ]⟩
  · rintro ⟨U', hdom, heq⟩
    have hmem := mem_undercompressiveSurface_map hdom
    rwa [heq]

/-- Over `D'_T`, `(T⁻¹(U⁺), U⁺, σ)` belongs to the undercompressive surface for some `σ`. -/
theorem mem_undercompressiveSurface_invMap {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uplus : Fin 2 → ℝ}
    (hcod : Uplus ∈ undercompressiveCodomain μw μo μg B) :
    ∃ σ : ℝ, (undercompressiveInvMap μw μo μg B Uplus, Uplus, σ) ∈
      undercompressiveSurface μw μo μg B := by
  obtain ⟨p, hpT, hp2⟩ := hcod
  have hex : ∃ q ∈ undercompressiveSurface μw μo μg B, q.2.1 = Uplus := ⟨p, hpT, hp2⟩
  unfold undercompressiveInvMap
  rw [dite_eq_left hex]
  obtain ⟨hqT, hq2⟩ := hex.choose_spec
  refine ⟨hex.choose.2.2, ?_⟩
  have htriple : (hex.choose.1, Uplus, hex.choose.2.2) = hex.choose :=
    Prod.ext rfl (Prod.ext hq2.symm rfl)
  rwa [htriple]

end WaveManifoldAndMap

end Papers.arxiv_2412_04439
