module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rhoslyn Coles, Myfanwy E. Evans, "Can
   solvents tie knots? Helical folds of biopolymers in liquid environments", arXiv:2412.20181
   (v1), https://arxiv.org/abs/2412.20181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20181.Defs
public import Papers.arxiv_2412_20181.LensMeasures

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Morphometric Measures of Simple Tubes and Hard-Sphere Solvation (`arXiv:2412.20181v1`)

Main formalization (under standard Lean axioms) of the mathematical propositions and properties in
Coles--Evans (`arXiv:2412.20181v1`):

1. **Proposition `prop:embeddedMeasuresOfThreadedBead`** (`suppliementary_material.tex:58-68`):
   exact closed-form formulas for `\mathrm{V}`, `\mathrm{A}`, `\mathrm{C}`, and `\mathrm{X}`
   (and `\chi = 1`) of the tubular body `\bigcup_{i=1}^n \overline{B}_r(v_i)` of any open
   equilateral polygonal curve with `n ≥ 1`, edge length `e ≥ 0`, and ball radius `r > e / 2`
   satisfying the simple-tube property `\eqref{cond:simple_tube_property}`.
2. **Shape independence, solute-volume constancy, and fully solvated baseline energy
   `\mathbf{F}_{\mathrm{sol}}^0`** (`main.tex:282-292`, `suppliementary_material.tex:51-56`).
3. **Hard-sphere fluid thermodynamic coefficients** (`main.tex:73, 148, 321-326`): positivity of
   pressure `\mathrm{p} > 0`, negativity of planar surface tension `\sigma < 0`, positivity of
   `\kappa > 0` for all `\eta \in (0, 1)` and `r_s > 0`, and sign change of `\bar{\kappa}(\eta)`
   within the physiological packing-fraction regime `\eta \in (0, 0.494)`.
4. **Non-vacuity and sharpness witnesses**: arbitrary-length straight equilateral chains, a
   non-collinear bent 3-vertex equilateral chain that is a physical arrangement at `r_t = 4/5`
   yet not fully solvated at `r_t + r_s = 9/5` (`main.tex:292`), and a right-angle 3-vertex
   equilateral chain violating the simple-tube property at `r = 1`.
-/

public section

namespace Papers.arxiv_2412_20181

open MeasureTheory Metric Set
open scoped Pointwise

/-! ### Section 1: Proposition `prop:embeddedMeasuresOfThreadedBead` -/

/-- Exact volume `\mathrm{V}` of a simple tubular body (`suppliementary_material.tex:62`). -/
theorem tubularBody_morphometricV {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e r : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hr : e / 2 < r) (htube : IsSimpleTube v r) :
    morphometricV (tubularBody v r) =
      Real.pi * ((n - 1 : ℕ) : ℝ) * (r ^ 2 * e - e ^ 3 / 12) + (4 * Real.pi / 3) * r ^ 3 := by
  have hr_pos : 0 < r := by linarith [hcurve.edge_nonneg]
  have her : e < 2 * r := by linarith
  rw [tubularBody_def,
    morphometricV_chain_telescoping hn (fun i ↦ Metric.closedBall (v i) r)
      (fun i ↦ isConvexRing_closedBall (v i) r)
      (fun i j k hik hkj ↦ (isSimpleTube_def v r).mp htube i k j hik hkj)]
  have h1 : ∀ i : Fin n, morphometricV (Metric.closedBall (v i) r) = (4 * Real.pi / 3) * r ^ 3 :=
    fun i ↦ morphometricV_closedBall (v i) hr_pos.le
  have h2 : ∀ i : Fin (n - 1),
      morphometricV (Metric.closedBall (v ⟨i.1, by omega⟩) r ∩
          Metric.closedBall (v ⟨i.1 + 1, by omega⟩) r) =
        (4 * Real.pi / 3) * r ^ 3 - Real.pi * (r ^ 2 * e - e ^ 3 / 12) := fun i ↦ by
    rw [morphometricV_def]
    exact volume_real_closedBall_inter_closedBall_fin_three hcurve.edge_nonneg her
      (hcurve.dist_succ i)
  simp_rw [h1, h2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn_cast]
  ring

/-- Exact surface area `\mathrm{A}` of a simple tubular body (`suppliementary_material.tex:63`). -/
theorem tubularBody_morphometricA {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e r : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hr : e / 2 < r) (htube : IsSimpleTube v r) :
    morphometricA (tubularBody v r) =
      2 * ((n - 1 : ℕ) : ℝ) * Real.pi * r * e + 4 * Real.pi * r ^ 2 := by
  have hr_pos : 0 < r := by linarith [hcurve.edge_nonneg]
  have her : e < 2 * r := by linarith
  rw [tubularBody_def,
    morphometricA_chain_telescoping hn (fun i ↦ Metric.closedBall (v i) r)
      (fun i ↦ isConvexRing_closedBall (v i) r)
      (fun i j k hik hkj ↦ (isSimpleTube_def v r).mp htube i k j hik hkj)]
  have h1 : ∀ i : Fin n, morphometricA (Metric.closedBall (v i) r) = 4 * Real.pi * r ^ 2 :=
    fun i ↦ morphometricA_closedBall (v i) hr_pos.le
  have h2 : ∀ i : Fin (n - 1),
      morphometricA (Metric.closedBall (v ⟨i.1, by omega⟩) r ∩
          Metric.closedBall (v ⟨i.1 + 1, by omega⟩) r) =
        4 * Real.pi * r ^ 2 - 2 * Real.pi * r * e := fun i ↦ by
    have hdist := hcurve.dist_succ i
    let L := lensConvexBody (v₁ := v ⟨i.1, by omega⟩) (v₂ := v ⟨i.1 + 1, by omega⟩) (r := r)
      (by linarith) hr_pos.le
    rw [morphometricA_def, show Metric.closedBall (v ⟨i.1, by omega⟩) r ∩
        Metric.closedBall (v ⟨i.1 + 1, by omega⟩) r = (L : Set (EuclideanSpace ℝ (Fin 3))) from
      (coe_lensConvexBody _ _).symm,
      IntegralGeometry.croftonSurfaceArea3D_eq_three_mul_quermassintegralMixed L]
    exact three_mul_quermassintegralMixed_lens hcurve.edge_nonneg her hdist
  simp_rw [h1, h2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn_cast]
  ring

/-- Exact integrated mean curvature `\mathrm{C}` of a simple tubular body
(`suppliementary_material.tex:64`). -/
theorem tubularBody_morphometricC {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e r : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hr : e / 2 < r) (htube : IsSimpleTube v r) :
    morphometricC (tubularBody v r) =
      2 * ((n - 1 : ℕ) : ℝ) * Real.pi *
        (e - Real.sqrt (r ^ 2 - (e / 2) ^ 2) *
          (Real.pi / 2 - Real.arccos (e / (2 * r)))) + 4 * Real.pi * r := by
  have hr_pos : 0 < r := by linarith [hcurve.edge_nonneg]
  have her : e < 2 * r := by linarith
  rw [tubularBody_def,
    morphometricC_chain_telescoping hn (fun i ↦ Metric.closedBall (v i) r)
      (fun i ↦ isConvexRing_closedBall (v i) r)
      (fun i j k hik hkj ↦ (isSimpleTube_def v r).mp htube i k j hik hkj)]
  have h1 : ∀ i : Fin n, morphometricC (Metric.closedBall (v i) r) = 4 * Real.pi * r :=
    fun i ↦ morphometricC_closedBall (v i) hr_pos.le
  have h2 : ∀ i : Fin (n - 1),
      morphometricC (Metric.closedBall (v ⟨i.1, by omega⟩) r ∩
          Metric.closedBall (v ⟨i.1 + 1, by omega⟩) r) =
        4 * Real.pi * r - 2 * Real.pi *
          (e - Real.sqrt (r ^ 2 - (e / 2) ^ 2) *
            (Real.pi / 2 - Real.arccos (e / (2 * r)))) := fun i ↦ by
    have hdist := hcurve.dist_succ i
    let L := lensConvexBody (v₁ := v ⟨i.1, by omega⟩) (v₂ := v ⟨i.1 + 1, by omega⟩) (r := r)
      (by linarith) hr_pos.le
    rw [morphometricC_def, show Metric.closedBall (v ⟨i.1, by omega⟩) r ∩
        Metric.closedBall (v ⟨i.1 + 1, by omega⟩) r = (L : Set (EuclideanSpace ℝ (Fin 3))) from
      (coe_lensConvexBody _ _).symm,
      IntegralGeometry.croftonMeanCurvature3D_eq_four_mul_pi_mul_meanRadius L]
    exact four_mul_pi_mul_meanRadius_lens hcurve.edge_nonneg her hdist
  simp_rw [h1, h2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn_cast]
  ring

/-- The 3D Hadwiger Euler characteristic of a simple tubular body equals `1`
(`suppliementary_material.tex:113`). -/
theorem hadwigerEuler3D_tubularBody {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e r : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hr : e / 2 < r) (htube : IsSimpleTube v r) :
    IntegralGeometry.hadwigerEuler3D (tubularBody v r) = 1 := by
  have hr_pos : 0 < r := by linarith [hcurve.edge_nonneg]
  rw [tubularBody_def,
    IntegralGeometry.hadwigerEuler3D_chain_telescoping hn (fun i ↦ Metric.closedBall (v i) r)
      (fun i ↦ isConvexRing_closedBall (v i) r)
      (fun i j k hik hkj ↦ (isSimpleTube_def v r).mp htube i k j hik hkj)]
  have h1 : ∀ i : Fin n, IntegralGeometry.hadwigerEuler3D (Metric.closedBall (v i) r) = 1 :=
    fun i ↦ IntegralGeometry.hadwigerEuler3D_closedBall (v i) hr_pos.le
  have h2 : ∀ i : Fin (n - 1),
      IntegralGeometry.hadwigerEuler3D (Metric.closedBall (v ⟨i.1, by omega⟩) r ∩
        Metric.closedBall (v ⟨i.1 + 1, by omega⟩) r) = 1 := fun i ↦
    hadwigerEuler3D_closedBall_inter_closedBall hr_pos.le (by rw [hcurve.dist_succ i]; linarith)
  simp_rw [h1, h2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  omega

/-- Exact integrated Gaussian curvature `\mathrm{X} = 4\pi` of a simple tubular body
(`suppliementary_material.tex:65`). -/
theorem tubularBody_morphometricX {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e r : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hr : e / 2 < r) (htube : IsSimpleTube v r) :
    morphometricX (tubularBody v r) = 4 * Real.pi := by
  rw [morphometricX_def, hadwigerEuler3D_tubularBody hn hcurve hr htube]
  simp

/-- **Proposition `prop:embeddedMeasuresOfThreadedBead`** (`suppliementary_material.tex:58-68`):
all four morphometric valuations (`V`, `A`, `C`, `X`) of an open equilateral polygonal curve of
`n ≥ 1` vertices, edge length `e ≥ 0`, and ball radius `r > e / 2` satisfying the simple-tube
property `\eqref{cond:simple_tube_property}` are given by closed-form expressions depending only
on `n`, `e`, and `r`. -/
theorem embeddedMeasuresOfThreadedBead {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e r : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hr : e / 2 < r) (htube : IsSimpleTube v r) :
    morphometricV (tubularBody v r) =
        Real.pi * ((n - 1 : ℕ) : ℝ) * (r ^ 2 * e - e ^ 3 / 12) + (4 * Real.pi / 3) * r ^ 3 ∧
      morphometricA (tubularBody v r) =
        2 * ((n - 1 : ℕ) : ℝ) * Real.pi * r * e + 4 * Real.pi * r ^ 2 ∧
      morphometricC (tubularBody v r) =
        2 * ((n - 1 : ℕ) : ℝ) * Real.pi *
          (e - Real.sqrt (r ^ 2 - (e / 2) ^ 2) *
            (Real.pi / 2 - Real.arccos (e / (2 * r)))) + 4 * Real.pi * r ∧
      morphometricX (tubularBody v r) = 4 * Real.pi :=
  ⟨tubularBody_morphometricV hn hcurve hr htube,
    tubularBody_morphometricA hn hcurve hr htube,
    tubularBody_morphometricC hn hcurve hr htube,
    tubularBody_morphometricX hn hcurve hr htube⟩

/-! ### Section 2: Shape Independence, Solute-Volume Constancy, and Baseline Free Energy -/

/-- Shape independence (`main.tex:282-283`, `suppliementary_material.tex:54`): any two open
equilateral curves of the same parameters `(n, e, r)` satisfying the simple-tube property have
identical morphometric measures and identical solvation free energy. -/
theorem tubularBody_measures_eq_of_isSimpleTube {n : ℕ} (hn : 1 ≤ n)
    {v₁ v₂ : Fin n → EuclideanSpace ℝ (Fin 3)} {e r : ℝ}
    (hcurve₁ : IsOpenEquilateralCurve v₁ e) (hcurve₂ : IsOpenEquilateralCurve v₂ e)
    (hr : e / 2 < r) (htube₁ : IsSimpleTube v₁ r) (htube₂ : IsSimpleTube v₂ r)
    (p σ κ κBar : ℝ) :
    morphometricV (tubularBody v₁ r) = morphometricV (tubularBody v₂ r) ∧
      morphometricA (tubularBody v₁ r) = morphometricA (tubularBody v₂ r) ∧
      morphometricC (tubularBody v₁ r) = morphometricC (tubularBody v₂ r) ∧
      morphometricX (tubularBody v₁ r) = morphometricX (tubularBody v₂ r) ∧
      solvationFreeEnergy p σ κ κBar (tubularBody v₁ r) =
        solvationFreeEnergy p σ κ κBar (tubularBody v₂ r) := by
  have hV : morphometricV (tubularBody v₁ r) = morphometricV (tubularBody v₂ r) := by
    rw [tubularBody_morphometricV hn hcurve₁ hr htube₁,
      tubularBody_morphometricV hn hcurve₂ hr htube₂]
  have hA : morphometricA (tubularBody v₁ r) = morphometricA (tubularBody v₂ r) := by
    rw [tubularBody_morphometricA hn hcurve₁ hr htube₁,
      tubularBody_morphometricA hn hcurve₂ hr htube₂]
  have hC : morphometricC (tubularBody v₁ r) = morphometricC (tubularBody v₂ r) := by
    rw [tubularBody_morphometricC hn hcurve₁ hr htube₁,
      tubularBody_morphometricC hn hcurve₂ hr htube₂]
  have hX : morphometricX (tubularBody v₁ r) = morphometricX (tubularBody v₂ r) := by
    rw [tubularBody_morphometricX hn hcurve₁ hr htube₁,
      tubularBody_morphometricX hn hcurve₂ hr htube₂]
  refine ⟨hV, hA, hC, hX, ?_⟩
  simp only [solvationFreeEnergy_def, hV, hA, hC, hX]

/-- Solute-volume constancy for physical arrangements (`main.tex:284-286`,
`suppliementary_material.tex:56`). -/
theorem physicalArrangement_solute_volume_const {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e rₜ : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hrₜ : e / 2 < rₜ)
    (hphys : IsPhysicalArrangement v rₜ) :
    morphometricV (tubularBody v rₜ) =
      Real.pi * ((n - 1 : ℕ) : ℝ) * (rₜ ^ 2 * e - e ^ 3 / 12) + (4 * Real.pi / 3) * rₜ ^ 3 :=
  tubularBody_morphometricV hn hcurve hrₜ ((isPhysicalArrangement_def v rₜ).mp hphys)

/-- Closed-form solvation free energy `\mathbf{F}_{\mathrm{sol}}^0` of any fully solvated
configuration (`main.tex:288-290`, `suppliementary_material.tex:51-53`). -/
noncomputable def baselineSolvationFreeEnergy (p σ κ κBar : ℝ)
    (n : ℕ) (e rₜ rₛ : ℝ) : ℝ :=
  let r := rₜ + rₛ
  p * (Real.pi * ((n - 1 : ℕ) : ℝ) * (r ^ 2 * e - e ^ 3 / 12) + (4 * Real.pi / 3) * r ^ 3) +
    σ * (2 * ((n - 1 : ℕ) : ℝ) * Real.pi * r * e + 4 * Real.pi * r ^ 2) +
    κ * (2 * ((n - 1 : ℕ) : ℝ) * Real.pi *
      (e - Real.sqrt (r ^ 2 - (e / 2) ^ 2) *
        (Real.pi / 2 - Real.arccos (e / (2 * r)))) + 4 * Real.pi * r) +
    κBar * (4 * Real.pi)

/-- Definitional unfolding of `baselineSolvationFreeEnergy`. -/
theorem baselineSolvationFreeEnergy_def (p σ κ κBar : ℝ) (n : ℕ) (e rₜ rₛ : ℝ) :
    baselineSolvationFreeEnergy p σ κ κBar n e rₜ rₛ =
      p * (Real.pi * ((n - 1 : ℕ) : ℝ) * ((rₜ + rₛ) ^ 2 * e - e ^ 3 / 12) +
          (4 * Real.pi / 3) * (rₜ + rₛ) ^ 3) +
        σ * (2 * ((n - 1 : ℕ) : ℝ) * Real.pi * (rₜ + rₛ) * e + 4 * Real.pi * (rₜ + rₛ) ^ 2) +
        κ * (2 * ((n - 1 : ℕ) : ℝ) * Real.pi *
          (e - Real.sqrt ((rₜ + rₛ) ^ 2 - (e / 2) ^ 2) *
            (Real.pi / 2 - Real.arccos (e / (2 * (rₜ + rₛ))))) + 4 * Real.pi * (rₜ + rₛ)) +
        κBar * (4 * Real.pi) := by
  rfl

/-- Constancy of the solvation free energy `\mathbf{F}_{\mathrm{sol}}^0` on all fully solvated
configurations (`main.tex:288-290`, `suppliementary_material.tex:51-53`). -/
theorem fullySolvated_freeEnergy_eq_baseline {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin 3)} {e rₜ rₛ : ℝ}
    (hcurve : IsOpenEquilateralCurve v e) (hrₜ : e / 2 < rₜ) (hrₛ : 0 < rₛ)
    (hfull : IsFullySolvated v rₜ rₛ) (p σ κ κBar : ℝ) :
    solvationFreeEnergy p σ κ κBar (solventAccessibleBody v rₜ rₛ) =
      baselineSolvationFreeEnergy p σ κ κBar n e rₜ rₛ := by
  have hr : e / 2 < rₜ + rₛ := by linarith
  have htube : IsSimpleTube v (rₜ + rₛ) := (isFullySolvated_def v rₜ rₛ).mp hfull
  rw [solvationFreeEnergy_def, solventAccessibleBody_def,
    tubularBody_morphometricV hn hcurve hr htube,
    tubularBody_morphometricA hn hcurve hr htube,
    tubularBody_morphometricC hn hcurve hr htube,
    tubularBody_morphometricX hn hcurve hr htube,
    baselineSolvationFreeEnergy_def]

/-- Exact simulation-parameter length ratio (`main.tex:272`: `n = 101`, `e = 0.25`, `r_t = 1.00778`,
giving `25 / 1.00778 ≈ 24.8070`, reported in the paper as `24.8065`). -/
theorem scaleInvariantLength_paper_params :
    (24.806 : ℝ) < scaleInvariantLength 101 (0.25 : ℝ) (1.00778 : ℝ) ∧
      scaleInvariantLength 101 (0.25 : ℝ) (1.00778 : ℝ) < (24.808 : ℝ) := by
  rw [scaleInvariantLength_def]
  norm_num

/-! ### Section 3: Signs and Behavior of the Hard-Sphere Fluid Coefficients -/

/-- Pressure coefficient `\mathrm{p}(\eta, r_s) > 0` for `\eta \in (0, 1)` and `r_s > 0`
(`main.tex:73, 322`). -/
theorem hardSpherePressure_pos {η rₛ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hrₛ : 0 < rₛ) :
    0 < hardSpherePressure η rₛ := by
  rw [hardSpherePressure_def]
  have hnum : 0 < 1 + η + η ^ 2 - η ^ 3 := by
    have h1 : 0 < 1 - η := sub_pos.mpr hη1
    nlinarith [sq_nonneg η]
  have hden : 0 < (1 - η) ^ 3 := pow_pos (sub_pos.mpr hη1) 3
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr3 : 0 < rₛ ^ 3 := pow_pos hrₛ 3
  positivity

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
  (hasDerivAt_id' t).const_sub (1 : ℝ)

private lemma hasDerivAt_sigmaCore {t : ℝ} (ht1 : t < 1) :
    HasDerivAt
      (fun x ↦ x * (1 + 2 * x + 8 * x ^ 2 - 5 * x ^ 3) / (1 - x) ^ 3 + Real.log (1 - x))
      (t * (18 - 4 * (1 - t) ^ 2 - 5 * (1 - t) ^ 3) / (1 - t) ^ 4) t := by
  have h1mt : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hnum : HasDerivAt (fun x ↦ x * (1 + 2 * x + 8 * x ^ 2 - 5 * x ^ 3))
      (1 + 4 * t + 24 * t ^ 2 - 20 * t ^ 3) t := by
    have hp1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 t := by
      convert ((hasDerivAt_id' t).const_mul 2).const_add (1 : ℝ) using 1; ring
    have hp2 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x + 8 * x ^ 2) (2 + 16 * t) t := by
      convert hp1.add ((hasDerivAt_pow 2 t).const_mul 8) using 1; ring
    have hp3 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x + 8 * x ^ 2 - 5 * x ^ 3)
        (2 + 16 * t - 15 * t ^ 2) t := by
      convert hp2.sub ((hasDerivAt_pow 3 t).const_mul 5) using 1; ring
    convert (hasDerivAt_id' t).mul hp3 using 1; ring
  have hden : HasDerivAt (fun x ↦ (1 - x) ^ 3) (-3 * (1 - t) ^ 2) t := by
    convert (hasDerivAt_one_sub t).pow 3 using 1; ring
  have hdiv : HasDerivAt (fun x ↦ x * (1 + 2 * x + 8 * x ^ 2 - 5 * x ^ 3) / (1 - x) ^ 3)
      (((1 + 4 * t + 24 * t ^ 2 - 20 * t ^ 3) * (1 - t) ^ 3 -
          t * (1 + 2 * t + 8 * t ^ 2 - 5 * t ^ 3) * (-3 * (1 - t) ^ 2)) / ((1 - t) ^ 3) ^ 2) t :=
    hnum.div hden (pow_ne_zero 3 h1mt)
  have hlog : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - t)) t :=
    (hasDerivAt_one_sub t).log h1mt
  convert hdiv.add hlog using 1
  field_simp [h1mt]
  ring

/-- Planar surface tension `\sigma(\eta, r_s) < 0` for all `\eta \in (0, 1)` and `r_s > 0`
(`main.tex:73, 323`). -/
theorem hardSphereSurfaceTension_neg {η rₛ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hrₛ : 0 < rₛ) :
    hardSphereSurfaceTension η rₛ < 0 := by
  let f : ℝ → ℝ := fun x ↦
    x * (1 + 2 * x + 8 * x ^ 2 - 5 * x ^ 3) / (1 - x) ^ 3 + Real.log (1 - x)
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : ContinuousAt (fun t ↦ t * (1 + 2 * t + 8 * t ^ 2 - 5 * t ^ 3) / (1 - t) ^ 3) x :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 h1mx)
    have h2 : ContinuousAt (fun t ↦ Real.log (1 - t)) x :=
      (Real.continuousAt_log h1mx).comp (continuous_const.sub continuous_id).continuousAt
    exact (h1.add h2).continuousWithinAt
  have hmono : StrictMonoOn f (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hasDerivAt_sigmaCore hx.2).deriv]
    have hu0 : 0 < 1 - x := sub_pos.mpr hx.2
    have hu1 : 1 - x < 1 := by linarith [hx.1]
    have hfac : 0 < 18 - 4 * (1 - x) ^ 2 - 5 * (1 - x) ^ 3 := by
      have hsq : (1 - x) ^ 2 < 1 := by nlinarith
      have hcu : (1 - x) ^ 3 < 1 := by nlinarith
      linarith
    have hden : 0 < (1 - x) ^ 4 := pow_pos hu0 4
    exact div_pos (mul_pos hx.1 hfac) hden
  have hfpos : 0 < f η := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨hη0.le, hη1⟩ hη0
  rw [hardSphereSurfaceTension_eq_simplified hη0.ne' rₛ]
  have hcoef : 0 < 1 / (4 * Real.pi * rₛ ^ 2) := by positivity
  nlinarith

private lemma hasDerivAt_kappaCore {t : ℝ} (ht1 : t < 1) :
    HasDerivAt
      (fun x ↦ x * (4 - 10 * x + 20 * x ^ 2 - 8 * x ^ 3) / (1 - x) ^ 3 + 4 * Real.log (1 - x))
      (t ^ 2 * (18 + 12 * (1 - t) + 8 * (1 - t) ^ 2) / (1 - t) ^ 4) t := by
  have h1mt : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have hnum : HasDerivAt (fun x ↦ x * (4 - 10 * x + 20 * x ^ 2 - 8 * x ^ 3))
      (4 - 20 * t + 60 * t ^ 2 - 32 * t ^ 3) t := by
    have hp1 : HasDerivAt (fun x : ℝ ↦ 4 - 10 * x) (-10) t := by
      convert ((hasDerivAt_id' t).const_mul 10).const_sub (4 : ℝ) using 1; ring
    have hp2 : HasDerivAt (fun x : ℝ ↦ 4 - 10 * x + 20 * x ^ 2) (-10 + 40 * t) t := by
      convert hp1.add ((hasDerivAt_pow 2 t).const_mul 20) using 1; ring
    have hp3 : HasDerivAt (fun x : ℝ ↦ 4 - 10 * x + 20 * x ^ 2 - 8 * x ^ 3)
        (-10 + 40 * t - 24 * t ^ 2) t := by
      convert hp2.sub ((hasDerivAt_pow 3 t).const_mul 8) using 1; ring
    convert (hasDerivAt_id' t).mul hp3 using 1; ring
  have hden : HasDerivAt (fun x ↦ (1 - x) ^ 3) (-3 * (1 - t) ^ 2) t := by
    convert (hasDerivAt_one_sub t).pow 3 using 1; ring
  have hdiv : HasDerivAt (fun x ↦ x * (4 - 10 * x + 20 * x ^ 2 - 8 * x ^ 3) / (1 - x) ^ 3)
      (((4 - 20 * t + 60 * t ^ 2 - 32 * t ^ 3) * (1 - t) ^ 3 -
          t * (4 - 10 * t + 20 * t ^ 2 - 8 * t ^ 3) * (-3 * (1 - t) ^ 2)) / ((1 - t) ^ 3) ^ 2) t :=
    hnum.div hden (pow_ne_zero 3 h1mt)
  have hlog : HasDerivAt (fun x ↦ 4 * Real.log (1 - x)) (4 * (-1 / (1 - t))) t :=
    ((hasDerivAt_one_sub t).log h1mt).const_mul 4
  convert hdiv.add hlog using 1
  field_simp [h1mt]
  ring

/-- Mean-curvature coefficient `\kappa(\eta, r_s) > 0` for all `\eta \in (0, 1)` and `r_s > 0`
(`main.tex:324`). -/
theorem hardSphereKappa_pos {η rₛ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hrₛ : 0 < rₛ) :
    0 < hardSphereKappa η rₛ := by
  let f : ℝ → ℝ := fun x ↦
    x * (4 - 10 * x + 20 * x ^ 2 - 8 * x ^ 3) / (1 - x) ^ 3 + 4 * Real.log (1 - x)
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : ContinuousAt (fun t ↦ t * (4 - 10 * t + 20 * t ^ 2 - 8 * t ^ 3) / (1 - t) ^ 3) x :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 h1mx)
    have h2 : ContinuousAt (fun t ↦ 4 * Real.log (1 - t)) x :=
      continuousAt_const.mul ((Real.continuousAt_log h1mx).comp
        (continuous_const.sub continuous_id).continuousAt)
    exact (h1.add h2).continuousWithinAt
  have hmono : StrictMonoOn f (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hasDerivAt_kappaCore hx.2).deriv]
    have hu0 : 0 < 1 - x := sub_pos.mpr hx.2
    have hfac : 0 < 18 + 12 * (1 - x) + 8 * (1 - x) ^ 2 := by positivity
    have hden : 0 < (1 - x) ^ 4 := pow_pos hu0 4
    exact div_pos (mul_pos (sq_pos_of_pos hx.1) hfac) hden
  have hfpos : 0 < f η := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨hη0.le, hη1⟩ hη0
  rw [hardSphereKappa_eq_simplified hη0.ne' rₛ]
  have hcoef : 0 < 1 / (4 * Real.pi * rₛ) := by positivity
  exact mul_pos hcoef hfpos

private lemma hasDerivAt_negLogCubic {x : ℝ} (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3))
      (x ^ 3 / (1 - x)) x := by
  have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (-(-1 / (1 - x))) x :=
    ((hasDerivAt_one_sub x).log h1mx).neg
  have h2a : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + x) x := by
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    exact (hasDerivAt_id' x).add hb
  have h2 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2 + t ^ 3 / 3) (1 + x + x ^ 2) x := by
    have hc : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
    exact h2a.add hc
  convert h1.sub h2 using 1
  field_simp [h1mx]
  ring

private lemma neg_log_one_sub_ge_cubic {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    η + η ^ 2 / 2 + η ^ 3 / 3 ≤ -Real.log (1 - η) := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - (x + x ^ 2 / 2 + x ^ 3 / 3)
  have hcont : ContinuousOn g (Set.Ico 0 1) := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have h1 : ContinuousAt (fun t ↦ -Real.log (1 - t)) x :=
      ((Real.continuousAt_log h1mx).comp (continuous_const.sub continuous_id).continuousAt).neg
    have h2 : ContinuousAt (fun t ↦ t + t ^ 2 / 2 + t ^ 3 / 3) x := by fun_prop
    exact (h1.sub h2).continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ico 0 1)) := by
    intro x hx
    rw [interior_Ico] at hx
    exact (hasDerivAt_negLogCubic hx.2).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hdiff fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hasDerivAt_negLogCubic hx.2).deriv]
    exact div_nonneg (pow_nonneg hx.1.le 3) (sub_pos.mpr hx.2).le
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hη0, hη1⟩ hη0
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at hle
  dsimp only [g] at hle
  linarith

/-- Sign change of `\bar{\kappa}(\eta)` inside the physiological packing-fraction interval
`(0, 0.494)` (`main.tex:73, 148, 325`): `\bar{\kappa}(1/10) > 0` while
`\bar{\kappa}(49/100) < 0`. -/
theorem hardSphereKappaBar_sign_change_physiological :
    (∃ η₁ ∈ Set.Ioo (0 : ℝ) 0.494, 0 < hardSphereKappaBar η₁) ∧
      (∃ η₂ ∈ Set.Ioo (0 : ℝ) 0.494, hardSphereKappaBar η₂ < 0) := by
  have hcoef : 0 < 1 / (4 * Real.pi) := by positivity
  constructor
  · refine ⟨1 / 10, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hardSphereKappaBar_eq_simplified (by norm_num : (1 / 10 : ℝ) ≠ 0)]
    have hlog := neg_log_one_sub_ge_cubic (η := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
    refine mul_pos hcoef ?_
    linarith
  · refine ⟨49 / 100, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hardSphereKappaBar_eq_simplified (by norm_num : (49 / 100 : ℝ) ≠ 0)]
    have hlog_upper : -Real.log (1 - (49 / 100 : ℝ)) ≤ (49 / 100 : ℝ) / (1 - 49 / 100) := by
      have hpos : (0 : ℝ) < (1 - 49 / 100 : ℝ)⁻¹ := by norm_num
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_inv] at hle
      linarith
    have hneg : (49 / 100 : ℝ) *
        (-4 + 11 * (49 / 100) - 13 * (49 / 100) ^ 2 + 4 * (49 / 100) ^ 3) /
          (1 - 49 / 100) ^ 3 - 4 * Real.log (1 - 49 / 100) < 0 := by
      linarith
    nlinarith

/-- Combined physiological-regime coefficient signs (`main.tex:73, 148, 321-326`). -/
theorem hardSphereCoeffs_physiological_regime {η rₛ : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 0.494) (hrₛ : rₛ ∈ Set.Ico (0.02 : ℝ) 0.2) :
    0 < hardSpherePressure η rₛ ∧
      hardSphereSurfaceTension η rₛ < 0 ∧
      0 < hardSphereKappa η rₛ :=
  ⟨hardSpherePressure_pos hη.1 (by linarith [hη.2]) (by linarith [hrₛ.1]),
    hardSphereSurfaceTension_neg hη.1 (by linarith [hη.2]) (by linarith [hrₛ.1]),
    hardSphereKappa_pos hη.1 (by linarith [hη.2]) (by linarith [hrₛ.1])⟩

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

/-- Straight open equilateral polygonal chain of `n` vertices and edge length `e` along the
first coordinate axis in `ℝ³`. -/
noncomputable def straightChain (n : ℕ) (e : ℝ) : Fin n → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ IntegralGeometry.spatialPt ((i.1 : ℝ) * e) 0 0

/-- Definitional unfolding of `straightChain`. -/
theorem straightChain_def (n : ℕ) (e : ℝ) (i : Fin n) :
    straightChain n e i = IntegralGeometry.spatialPt ((i.1 : ℝ) * e) 0 0 := by rfl

/-- `straightChain n e` is an open equilateral polygonal curve for every `e ≥ 0`. -/
theorem straightChain_isOpenEquilateralCurve (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    IsOpenEquilateralCurve (straightChain n e) e := by
  rw [isOpenEquilateralCurve_def]
  refine ⟨he, fun i ↦ ?_⟩
  rw [straightChain_def, straightChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [IntegralGeometry.spatialPt_apply_zero, IntegralGeometry.spatialPt_apply_one,
    IntegralGeometry.spatialPt_apply_two, Real.dist_eq, sub_self, abs_zero, zero_pow two_ne_zero,
    add_zero]
  have hsub : ((i.1 : ℝ) * e - (((i.1 + 1 : ℕ) : ℝ) * e)) = -e := by push_cast; ring
  rw [hsub, abs_neg, abs_of_nonneg he, Real.sqrt_sq he]

/-- Every straight equilateral chain satisfies the simple-tube property for every radius `r ≥ 0`. -/
theorem straightChain_isSimpleTube (n : ℕ) {e r : ℝ} (he : 0 ≤ e) :
    IsSimpleTube (straightChain n e) r := by
  rw [isSimpleTube_def]
  intro i k j hik hkj x ⟨hxi, hxj⟩
  rw [Metric.mem_closedBall] at hxi hxj ⊢
  have hxi2 : (x 0 - (i.1 : ℝ) * e) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ r ^ 2 := by
    have hsq : dist x (straightChain n e i) ^ 2 ≤ r ^ 2 := by
      nlinarith [dist_nonneg (x := x) (y := straightChain n e i)]
    rw [straightChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Real.sq_sqrt (by positivity)] at hsq
    simpa [Real.dist_eq] using hsq
  have hxj2 : (x 0 - (j.1 : ℝ) * e) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ r ^ 2 := by
    have hsq : dist x (straightChain n e j) ^ 2 ≤ r ^ 2 := by
      nlinarith [dist_nonneg (x := x) (y := straightChain n e j)]
    rw [straightChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Real.sq_sqrt (by positivity)] at hsq
    simpa [Real.dist_eq] using hsq
  have hi_le : (i.1 : ℝ) * e ≤ (k.1 : ℝ) * e :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hik)) he
  have hk_le : (k.1 : ℝ) * e ≤ (j.1 : ℝ) * e :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hkj)) he
  have hmid : (x 0 - (k.1 : ℝ) * e) ^ 2 ≤
      max ((x 0 - (i.1 : ℝ) * e) ^ 2) ((x 0 - (j.1 : ℝ) * e) ^ 2) := by
    rcases le_total (x 0) ((k.1 : ℝ) * e) with hx | hx
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hxk2 : (x 0 - (k.1 : ℝ) * e) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ r ^ 2 := by
    rcases max_choice ((x 0 - (i.1 : ℝ) * e) ^ 2) ((x 0 - (j.1 : ℝ) * e) ^ 2) with h | h <;>
      rw [h] at hmid <;> linarith
  have hr0 : 0 ≤ r := le_trans dist_nonneg hxi
  rw [straightChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [IntegralGeometry.spatialPt_apply_zero, IntegralGeometry.spatialPt_apply_one,
    IntegralGeometry.spatialPt_apply_two]
  have hsum : (x 0 - (k.1 : ℝ) * e) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 =
      dist (x 0) ((k.1 : ℝ) * e) ^ 2 + dist (x 1) 0 ^ 2 + dist (x 2) 0 ^ 2 := by
    simp [Real.dist_eq]
  rw [← hsum]
  exact (Real.sqrt_le_iff.mpr ⟨hr0, hxk2⟩)

/-- Non-collinear 3-vertex Pythagorean bent equilateral curve in `ℝ³` with edge length `1`:
`v₀ = (-24/25, 7/25, 0)`, `v₁ = (0, 0, 0)`, `v₂ = (24/25, 7/25, 0)`. -/
noncomputable def bentSimpleTubeChain : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![IntegralGeometry.spatialPt (-24 / 25) (7 / 25) 0,
    IntegralGeometry.spatialPt 0 0 0,
    IntegralGeometry.spatialPt (24 / 25) (7 / 25) 0]

/-- Definitional unfolding of `bentSimpleTubeChain`. -/
theorem bentSimpleTubeChain_def :
    bentSimpleTubeChain =
      ![IntegralGeometry.spatialPt (-24 / 25) (7 / 25) 0,
        IntegralGeometry.spatialPt 0 0 0,
        IntegralGeometry.spatialPt (24 / 25) (7 / 25) 0] := by rfl

/-- `bentSimpleTubeChain` is a non-collinear open equilateral curve of edge length `1`. -/
theorem bentSimpleTubeChain_isOpenEquilateralCurve :
    IsOpenEquilateralCurve bentSimpleTubeChain 1 ∧
      dist (bentSimpleTubeChain 0) (bentSimpleTubeChain 2) < 2 := by
  rw [isOpenEquilateralCurve_def]
  refine ⟨⟨zero_le_one, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · rw [bentSimpleTubeChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      norm_num [Real.dist_eq]
    · rw [bentSimpleTubeChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      norm_num [Real.dist_eq]
  · rw [bentSimpleTubeChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      IntegralGeometry.spatialPt_apply_zero, IntegralGeometry.spatialPt_apply_one,
      IntegralGeometry.spatialPt_apply_two, Real.dist_eq]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Non-vacuity witness for the folding regime (`main.tex:292`): the non-collinear bent curve
`bentSimpleTubeChain` is a physical arrangement at `rₜ = 4 / 5 > 1 / 2` (so Proposition
`prop:embeddedMeasuresOfThreadedBead` applies), yet is NOT fully solvated when expanded by
solvent radius `rₛ = 1`. -/
theorem bentSimpleTubeChain_physical_not_fullySolvated :
    IsPhysicalArrangement bentSimpleTubeChain (4 / 5) ∧
      ¬ IsFullySolvated bentSimpleTubeChain (4 / 5) 1 := by
  constructor
  · rw [isPhysicalArrangement_def, isSimpleTube_def]
    intro i k j hik hkj x ⟨hxi, hxj⟩
    have hi : i = 0 := by omega
    have hk : k = 1 := by omega
    have hj : j = 2 := by omega
    subst hi; subst hk; subst hj
    rw [Metric.mem_closedBall] at hxi hxj ⊢
    have h1 : (x 0 + 24 / 25) ^ 2 + (x 1 - 7 / 25) ^ 2 + (x 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
      have hsq : dist x (bentSimpleTubeChain 0) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
        nlinarith [dist_nonneg (x := x) (y := bentSimpleTubeChain 0)]
      rw [bentSimpleTubeChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three,
        Real.sq_sqrt (by positivity)] at hsq
      simp only [Matrix.cons_val_zero, IntegralGeometry.spatialPt_apply_zero,
        IntegralGeometry.spatialPt_apply_one, IntegralGeometry.spatialPt_apply_two,
        Real.dist_eq, sq_abs] at hsq
      linarith
    have h2 : (x 0 - 24 / 25) ^ 2 + (x 1 - 7 / 25) ^ 2 + (x 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
      have hsq : dist x (bentSimpleTubeChain 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
        nlinarith [dist_nonneg (x := x) (y := bentSimpleTubeChain 2)]
      rw [bentSimpleTubeChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three,
        Real.sq_sqrt (by positivity)] at hsq
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        IntegralGeometry.spatialPt_apply_zero, IntegralGeometry.spatialPt_apply_one,
        IntegralGeometry.spatialPt_apply_two, Real.dist_eq, sq_abs] at hsq
      linarith
    have hx1_le : x 1 ≤ 4 / 5 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have hnorm : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith
    rw [bentSimpleTubeChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, IntegralGeometry.spatialPt_apply_zero,
      IntegralGeometry.spatialPt_apply_one, IntegralGeometry.spatialPt_apply_two,
      Real.dist_eq, sub_zero, sq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hnorm⟩
  · intro hfull
    rw [isFullySolvated_def, isSimpleTube_def] at hfull
    have hsub := hfull 0 1 2 (by decide) (by decide)
    let p : EuclideanSpace ℝ (Fin 3) := IntegralGeometry.spatialPt 0 (901 / 500) 0
    have hp0 : p ∈ Metric.closedBall (bentSimpleTubeChain 0) (4 / 5 + 1) := by
      rw [Metric.mem_closedBall, bentSimpleTubeChain_def, EuclideanSpace.dist_eq,
        Fin.sum_univ_three]
      simp only [p, Matrix.cons_val_zero, IntegralGeometry.spatialPt_apply_zero,
        IntegralGeometry.spatialPt_apply_one, IntegralGeometry.spatialPt_apply_two, Real.dist_eq]
      rw [Real.sqrt_le_iff]
      norm_num
    have hp2 : p ∈ Metric.closedBall (bentSimpleTubeChain 2) (4 / 5 + 1) := by
      rw [Metric.mem_closedBall, bentSimpleTubeChain_def, EuclideanSpace.dist_eq,
        Fin.sum_univ_three]
      simp only [p, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        IntegralGeometry.spatialPt_apply_zero, IntegralGeometry.spatialPt_apply_one,
        IntegralGeometry.spatialPt_apply_two, Real.dist_eq]
      rw [Real.sqrt_le_iff]
      norm_num
    have hp1 : p ∈ Metric.closedBall (bentSimpleTubeChain 1) (4 / 5 + 1) := hsub ⟨hp0, hp2⟩
    rw [Metric.mem_closedBall, bentSimpleTubeChain_def, EuclideanSpace.dist_eq,
      Fin.sum_univ_three] at hp1
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero,
      IntegralGeometry.spatialPt_apply_zero, IntegralGeometry.spatialPt_apply_one,
      IntegralGeometry.spatialPt_apply_two, Real.dist_eq] at hp1
    rw [Real.sqrt_le_iff] at hp1
    norm_num at hp1

/-- Right-angle 3-vertex equilateral curve in `ℝ³` violating `IsSimpleTube` at `r = 1`. -/
noncomputable def rightAngleChain : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![IntegralGeometry.spatialPt 0 0 0,
    IntegralGeometry.spatialPt 1 0 0,
    IntegralGeometry.spatialPt 1 1 0]

/-- Definitional unfolding of `rightAngleChain`. -/
theorem rightAngleChain_def :
    rightAngleChain =
      ![IntegralGeometry.spatialPt 0 0 0,
        IntegralGeometry.spatialPt 1 0 0,
        IntegralGeometry.spatialPt 1 1 0] := by rfl

/-- Negative witness: `rightAngleChain` is an open equilateral curve of edge length `1` that
violates the simple-tube property at radius `r = 1` (witnessed by `(0, 1, 0)`). -/
theorem rightAngleChain_not_isSimpleTube :
    IsOpenEquilateralCurve rightAngleChain 1 ∧ ¬ IsSimpleTube rightAngleChain 1 := by
  rw [isOpenEquilateralCurve_def]
  refine ⟨⟨zero_le_one, fun i ↦ ?_⟩, fun htube ↦ ?_⟩
  · fin_cases i
    · rw [rightAngleChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      norm_num [Real.dist_eq]
    · rw [rightAngleChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      norm_num [Real.dist_eq]
  · have hsub := (isSimpleTube_def rightAngleChain 1).mp htube 0 1 2 (by decide) (by decide)
    let q : EuclideanSpace ℝ (Fin 3) := IntegralGeometry.spatialPt 0 1 0
    have hq0 : q ∈ Metric.closedBall (rightAngleChain 0) 1 := by
      rw [Metric.mem_closedBall, rightAngleChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      norm_num [q, Real.dist_eq]
    have hq2 : q ∈ Metric.closedBall (rightAngleChain 2) 1 := by
      rw [Metric.mem_closedBall, rightAngleChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      norm_num [q, Real.dist_eq]
    have hq1 := hsub ⟨hq0, hq2⟩
    rw [Metric.mem_closedBall, rightAngleChain_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      at hq1
    simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero,
      IntegralGeometry.spatialPt_apply_zero, IntegralGeometry.spatialPt_apply_one,
      IntegralGeometry.spatialPt_apply_two, Real.dist_eq] at hq1
    rw [Real.sqrt_le_iff] at hq1
    norm_num at hq1

end Papers.arxiv_2412_20181
