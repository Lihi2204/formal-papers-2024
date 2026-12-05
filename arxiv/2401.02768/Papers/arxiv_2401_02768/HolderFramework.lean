module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Convex.SchauderFixedPoint
public import TauCeti.Analysis.PDE.Parabolic.Holder.CompSpatial
public import TauCeti.Analysis.PDE.Parabolic.Holder.One

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Parabolic Hölder Framework, Schaefer Fixed Point, Truncation, and Linear Solution Map

Formalizes Section 3 of Jeffres & Solanilla (`arXiv:2401.02768`):
1. The parabolic space-time norm `parabolicPtNorm x t = max |x| (√|t|)` and its equivalence to
   the `TauCeti.ParabolicSpaceTime ℝ` metric.
2. Canonical linear-isometry and continuous-linear-equivalence bridges between `ℝ` and
   `EuclideanSpace ℝ (Fin 1)` for `CkHolderSpace 2 α` and `ParabolicC2HolderSpace α`.
3. Schaefer's fixed-point theorem over `σ ∈ [0, 1]`, derived from `TauCeti.schaeferFixedPoint`.
4. The smooth even diffusivity truncation `smoothTruncG m : ℝ → ℝ` (`g ≥ m / 4`, `g = m / 4` on
   `[-m / 4, m / 4]`, `g(z) = z` for `z ≥ m / 2`, nondecreasing on `[0, ∞)`).
5. The modified quasilinear operator `modifiedParabolicOp`, the auxiliary operator
   `linearizedParabolicOp`, and the linear Cauchy solution operators `linearCauchyC2Map` and
   `linearCauchyMap` on `TauCeti.ParabolicC1HolderSpace`.
6. Reusable finite-interval parabolic comparison lemmas on `[a, b] × [0, T]`.

## Source correspondence

* Section 3 (`main.tex` L123–191): parabolic norm (`L129`), `H_{2+α}` and `H_{1+β}` (`L130–143`),
  Schaefer's Theorem (`L147–150`), truncation `g` (`L156–165`), `P` and `T` (`L163–188`).
* Section 4 (`main.tex` L207, L215): operators `P` and `\overline{P}`.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

/-! ### 1. Parabolic Norm and Canonical 1D Bridges -/

/-- Parabolic space-time norm `|X| = max |x| (√|t|)` from Section 3 (`L129`). -/
def parabolicPtNorm (x t : ℝ) : ℝ :=
  max |x| (Real.sqrt |t|)

theorem parabolicPtNorm_def (x t : ℝ) :
    parabolicPtNorm x t = max |x| (Real.sqrt |t|) := by rfl

@[simp]
theorem parabolicPtNorm_nonneg (x t : ℝ) : 0 ≤ parabolicPtNorm x t :=
  le_max_of_le_left (abs_nonneg x)

theorem parabolicPtNorm_eq_zero {x t : ℝ} :
    parabolicPtNorm x t = 0 ↔ x = 0 ∧ t = 0 := by
  rw [parabolicPtNorm_def]
  constructor
  · intro h
    have hx : |x| ≤ 0 := (le_max_left _ _).trans_eq h
    have ht : Real.sqrt |t| ≤ 0 := (le_max_right _ _).trans_eq h
    have hx0 : x = 0 := abs_nonpos_iff.mp hx
    have htsq : Real.sqrt |t| = 0 := le_antisymm ht (Real.sqrt_nonneg _)
    have ht0 : |t| = 0 := (Real.sqrt_eq_zero (abs_nonneg t)).mp htsq
    exact ⟨hx0, abs_eq_zero.mp ht0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Equivalence between `parabolicPtNorm` and `TauCeti.ParabolicSpaceTime ℝ` distance. -/
theorem parabolicPtNorm_le_dist_ofCoords (x₁ x₂ t₁ t₂ : ℝ) :
    parabolicPtNorm (x₁ - x₂) (t₁ - t₂) ≤
      dist (TauCeti.ParabolicSpaceTime.ofCoords x₁ t₁)
        (TauCeti.ParabolicSpaceTime.ofCoords x₂ t₂) := by
  rw [TauCeti.ParabolicSpaceTime.dist_ofCoords, Real.dist_eq, parabolicPtNorm_def]
  exact max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))

theorem dist_ofCoords_le_two_mul_parabolicPtNorm (x₁ x₂ t₁ t₂ : ℝ) :
    dist (TauCeti.ParabolicSpaceTime.ofCoords x₁ t₁)
        (TauCeti.ParabolicSpaceTime.ofCoords x₂ t₂) ≤
      2 * parabolicPtNorm (x₁ - x₂) (t₁ - t₂) := by
  rw [TauCeti.ParabolicSpaceTime.dist_ofCoords, Real.dist_eq, parabolicPtNorm_def]
  have h1 : |x₁ - x₂| ≤ max |x₁ - x₂| (Real.sqrt |t₁ - t₂|) := le_max_left _ _
  have h2 : Real.sqrt |t₁ - t₂| ≤ max |x₁ - x₂| (Real.sqrt |t₁ - t₂|) := le_max_right _ _
  linarith

/-- Canonical linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
def realToEuclFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ ↦ x)
  invFun v := v 0
  map_add' x y := by ext i; fin_cases i; rfl
  map_smul' c x := by ext i; fin_cases i; rfl
  left_inv x := rfl
  right_inv v := by ext i; fin_cases i; rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

@[simp]
theorem realToEuclFin1_apply (x : ℝ) (i : Fin 1) :
    realToEuclFin1 x i = x := by rfl

@[simp]
theorem realToEuclFin1_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    realToEuclFin1.symm v = v 0 := by rfl

theorem realToEuclFin1_symm_single (x : ℝ) :
    realToEuclFin1.symm (EuclideanSpace.single (0 : Fin 1) x) = x := by
  rw [realToEuclFin1_symm_apply]
  simp

/-- Equivalence between 1D parabolic `C^{2+α}` spaces on `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
def parabolicC2ToFin1CLE {α : ℝ≥0} {a b : ℝ} (ht : a < b) :
    TauCeti.ParabolicC2HolderSpace α ℝ ℝ ht ≃L[ℝ]
      TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ ht :=
  TauCeti.ParabolicC2HolderSpace.compSpatialCLE α ℝ ht realToEuclFin1.symm.toContinuousLinearEquiv

@[simp]
theorem parabolicC2ToFin1CLE_apply {α : ℝ≥0} {a b : ℝ} (ht : a < b)
    (u : TauCeti.ParabolicC2HolderSpace α ℝ ℝ ht)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) a b) :
    parabolicC2ToFin1CLE ht u p =
      u (TauCeti.ParabolicSpaceTime.slabSpaceMap
        (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p) := by
  simp [parabolicC2ToFin1CLE, TauCeti.ParabolicC2HolderSpace.compSpatialCLE_apply,
    TauCeti.ParabolicC2HolderSpace.compSpatialL_apply]

@[simp]
theorem parabolicC2ToFin1CLE_symm_apply {α : ℝ≥0} {a b : ℝ} (ht : a < b)
    (v : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ ht)
    (p : TauCeti.ParabolicSpaceTime.slab (E := ℝ) a b) :
    (parabolicC2ToFin1CLE ht).symm v p =
      v (TauCeti.ParabolicSpaceTime.slabSpaceMap
        (realToEuclFin1 : ℝ → EuclideanSpace ℝ (Fin 1)) p) := by
  simp [parabolicC2ToFin1CLE, TauCeti.ParabolicC2HolderSpace.compSpatialCLE_symm_apply,
    TauCeti.ParabolicC2HolderSpace.compSpatialL_apply]

@[simp]
theorem timeDerivL_parabolicC2ToFin1CLE {α : ℝ≥0} {a b : ℝ} (ht : a < b)
    (u : TauCeti.ParabolicC2HolderSpace α ℝ ℝ ht)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) a b) :
    TauCeti.ParabolicC2HolderSpace.timeDerivL (parabolicC2ToFin1CLE ht u) p =
      TauCeti.ParabolicC2HolderSpace.timeDerivL u
        (TauCeti.ParabolicSpaceTime.slabSpaceMap
          (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p) := by
  simp [parabolicC2ToFin1CLE]

@[simp]
theorem timeDerivL_parabolicC2ToFin1CLE_symm {α : ℝ≥0} {a b : ℝ} (ht : a < b)
    (v : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ ht)
    (p : TauCeti.ParabolicSpaceTime.slab (E := ℝ) a b) :
    TauCeti.ParabolicC2HolderSpace.timeDerivL ((parabolicC2ToFin1CLE ht).symm v) p =
      TauCeti.ParabolicC2HolderSpace.timeDerivL v
        (TauCeti.ParabolicSpaceTime.slabSpaceMap
          (realToEuclFin1 : ℝ → EuclideanSpace ℝ (Fin 1)) p) := by
  simp [parabolicC2ToFin1CLE]

@[simp]
theorem spatialSecondFDerivL_parabolicC2ToFin1CLE {α : ℝ≥0} {a b : ℝ} (ht : a < b)
    (u : TauCeti.ParabolicC2HolderSpace α ℝ ℝ ht)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) a b) :
    TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL (parabolicC2ToFin1CLE ht u) p =
      (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL u
        (TauCeti.ParabolicSpaceTime.slabSpaceMap
          (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p)).bilinearComp
        realToEuclFin1.symm.toContinuousLinearMap realToEuclFin1.symm.toContinuousLinearMap := by
  simp [parabolicC2ToFin1CLE]; rfl

@[simp]
theorem spatialSecondFDerivL_parabolicC2ToFin1CLE_symm {α : ℝ≥0} {a b : ℝ} (ht : a < b)
    (v : TauCeti.ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin 1)) ℝ ht)
    (p : TauCeti.ParabolicSpaceTime.slab (E := ℝ) a b) :
    TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL ((parabolicC2ToFin1CLE ht).symm v) p =
      (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v
        (TauCeti.ParabolicSpaceTime.slabSpaceMap
          (realToEuclFin1 : ℝ → EuclideanSpace ℝ (Fin 1)) p)).bilinearComp
        realToEuclFin1.toContinuousLinearMap realToEuclFin1.toContinuousLinearMap := by
  simp [parabolicC2ToFin1CLE]; rfl

/-- Equivalence between `CkHolderSpace 2 α ℝ ℝ` and `CkHolderSpace 2 α (Fin 1) ℝ`. -/
def ckHolderToFin1CLE {α : ℝ≥0} :
    TauCeti.CkHolderSpace 2 α ℝ ℝ ≃L[ℝ]
      TauCeti.CkHolderSpace 2 α (EuclideanSpace ℝ (Fin 1)) ℝ :=
  TauCeti.CkHolderSpace.compLinearCLE realToEuclFin1.symm.toContinuousLinearEquiv

@[simp]
theorem ckHolderToFin1CLE_apply {α : ℝ≥0} (f : TauCeti.CkHolderSpace 2 α ℝ ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ckHolderToFin1CLE f x = f (x 0) := by
  simp [ckHolderToFin1CLE, TauCeti.CkHolderSpace.compLinearCLE_apply,
    TauCeti.CkHolderSpace.compLinearL_apply]

@[simp]
theorem ckHolderToFin1CLE_symm_apply {α : ℝ≥0}
    (g : TauCeti.CkHolderSpace 2 α (EuclideanSpace ℝ (Fin 1)) ℝ) (x : ℝ) :
    ckHolderToFin1CLE.symm g x = g (realToEuclFin1 x) := by
  simp [ckHolderToFin1CLE, TauCeti.CkHolderSpace.compLinearCLE_symm_apply,
    TauCeti.CkHolderSpace.compLinearL_apply]

/-! ### 2. Schaefer's Fixed Point Theorem (Section 3) -/

/-- **Schaefer's Theorem (Section 3, Evans [9])**: if `T : B → B` is continuous and compact
on a real Banach space `B`, and `{u | ∃ σ ∈ [0, 1], u = σ • T u}` is bounded, then `T` has a
fixed point. -/
theorem schaeferFixedPoint_paper {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : B → B} (hT : Continuous T)
    (hK : ∀ s, Bornology.IsBounded s → IsCompact (closure (T '' s)))
    (hbd : Bornology.IsBounded {u : B | ∃ σ ∈ Set.Icc (0 : ℝ) 1, u = σ • T u}) :
    ∃ u : B, T u = u := by
  obtain ⟨u, hu⟩ := TauCeti.schaeferFixedPoint hT hK
    (hbd.subset fun u ⟨σ, hσ, h⟩ ↦ ⟨σ, Set.Ioo_subset_Icc_self hσ, h⟩)
  exact ⟨u, hu.eq⟩

/-! ### 3. Smooth Even Diffusivity Cutoff `g` (Section 3) -/

/-- Smooth even truncation `g : ℝ → ℝ` from Section 3 (`L156–165`): `g(z) = m / 4` for
`|z| ≤ m / 4`, `g(z) = z` for `z ≥ m / 2`, nondecreasing on `[0, ∞)`, and `g(-z) = g(z)`. -/
def smoothTruncG (m z : ℝ) : ℝ :=
  let φ := Real.smoothTransition ((|z| - m / 4) / (m / 4))
  (1 - φ) * (m / 4) + φ * |z|

theorem smoothTruncG_def (m z : ℝ) :
    smoothTruncG m z =
      let φ := Real.smoothTransition ((|z| - m / 4) / (m / 4))
      (1 - φ) * (m / 4) + φ * |z| := by rfl

@[simp]
theorem smoothTruncG_even (m z : ℝ) : smoothTruncG m (-z) = smoothTruncG m z := by
  simp [smoothTruncG]

theorem smoothTruncG_eq_quarter {m z : ℝ} (hm : 0 < m) (hz : |z| ≤ m / 4) :
    smoothTruncG m z = m / 4 := by
  have hle : (|z| - m / 4) / (m / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [smoothTruncG, Real.smoothTransition.zero_of_nonpos hle]

theorem smoothTruncG_eq_id {m z : ℝ} (hm : 0 < m) (hz : m / 2 ≤ z) :
    smoothTruncG m z = z := by
  have hz_pos : 0 ≤ z := le_trans (by positivity) hz
  have h1 : 1 ≤ (z - m / 4) / (m / 4) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [smoothTruncG_def, abs_of_nonneg hz_pos, Real.smoothTransition.one_of_one_le h1]
  ring

theorem smoothTruncG_ge_quarter {m z : ℝ} (hm : 0 < m) : m / 4 ≤ smoothTruncG m z := by
  dsimp only [smoothTruncG]
  set φ := Real.smoothTransition ((|z| - m / 4) / (m / 4))
  have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
  have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
  by_cases hz : m / 4 ≤ |z|
  · nlinarith
  · push Not at hz
    have hle : (|z| - m / 4) / (m / 4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hφz : φ = 0 := Real.smoothTransition.zero_of_nonpos hle
    simp [hφz]

theorem smoothTruncG_le_max {m z : ℝ} (hm : 0 < m) :
    smoothTruncG m z ≤ max (m / 2) |z| := by
  dsimp only [smoothTruncG]
  set φ := Real.smoothTransition ((|z| - m / 4) / (m / 4))
  have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
  have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
  have hm1 : m / 4 ≤ max (m / 2) |z| := le_trans (by linarith) (le_max_left _ _)
  have hm2 : |z| ≤ max (m / 2) |z| := le_max_right _ _
  nlinarith

theorem smoothTruncG_mono_nonneg {m z₁ z₂ : ℝ} (hm : 0 < m) (hz₁ : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    smoothTruncG m z₁ ≤ smoothTruncG m z₂ := by
  dsimp only [smoothTruncG]
  have hz₂ : 0 ≤ z₂ := hz₁.trans hle
  rw [abs_of_nonneg hz₁, abs_of_nonneg hz₂]
  set φ₁ := Real.smoothTransition ((z₁ - m / 4) / (m / 4))
  set φ₂ := Real.smoothTransition ((z₂ - m / 4) / (m / 4))
  have hφ₁0 : 0 ≤ φ₁ := Real.smoothTransition.nonneg _
  have hφ₂0 : 0 ≤ φ₂ := Real.smoothTransition.nonneg _
  have hφ₁₂ : φ₁ ≤ φ₂ :=
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity))
  by_cases h1 : z₁ ≤ m / 4
  · have hzero : φ₁ = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rw [hzero]
    by_cases h2 : z₂ ≤ m / 4
    · have hzero2 : φ₂ = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      simp [hzero2]
    · push Not at h2
      nlinarith
  · push Not at h1
    have hdiff : (1 - φ₂) * (m / 4) + φ₂ * z₂ - ((1 - φ₁) * (m / 4) + φ₁ * z₁) =
        (φ₂ - φ₁) * (z₁ - m / 4) + φ₂ * (z₂ - z₁) := by ring
    nlinarith

/-- Smoothness of `smoothTruncG m` on all of `ℝ` when `0 < m`. -/
theorem contDiff_smoothTruncG {m : ℝ} (hm : 0 < m) : ContDiff ℝ ∞ (smoothTruncG m) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let gPos : ℝ → ℝ := fun r ↦
    (1 - Real.smoothTransition ((r - m / 4) / (m / 4))) * (m / 4) +
      Real.smoothTransition ((r - m / 4) / (m / 4)) * r
  have hgPos_cd : ContDiff ℝ ∞ gPos := by
    have hlin : ContDiff ℝ ∞ (fun r : ℝ ↦ (r - m / 4) / (m / 4)) :=
      (contDiff_id.sub contDiff_const).div_const (m / 4)
    have htr : ContDiff ℝ ∞ (fun r : ℝ ↦ Real.smoothTransition ((r - m / 4) / (m / 4))) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hlin
    exact ((contDiff_const.sub htr).mul contDiff_const).add (htr.mul contDiff_id)
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hev : smoothTruncG m =ᶠ[𝓝 z] fun r ↦ gPos (-r) := by
      filter_upwards [Iio_mem_nhds hz] with r hr
      simp [smoothTruncG, gPos, abs_of_neg hr]
    exact (hgPos_cd.comp contDiff_neg).contDiffAt.congr_of_eventuallyEq hev
  · subst hz
    have hev : smoothTruncG m =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ m / 4 := by
      filter_upwards [Ioo_mem_nhds (by linarith : -(m / 4) < 0) (by positivity : 0 < m / 4)]
        with r hr
      exact smoothTruncG_eq_quarter hm (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : smoothTruncG m =ᶠ[𝓝 z] gPos := by
      filter_upwards [Ioi_mem_nhds hz] with r hr
      simp [smoothTruncG, gPos, abs_of_pos hr]
    exact hgPos_cd.contDiffAt.congr_of_eventuallyEq hev

/-- Global Lipschitz derivative bound for `smoothTruncG m`. -/
theorem exists_lipschitz_smoothTruncG {m : ℝ} (hm : 0 < m) :
    ∃ K : ℝ≥0, LipschitzWith K (smoothTruncG m) := by
  obtain ⟨M₁, _, _, hM₁_nn, _, _, hderiv_tr, _, _⟩ := TauCeti.PDE.smoothTransition_deriv_bounds
  have hm4 : 0 < m / 4 := by positivity
  let L : ℝ := M₁ * 1 + 1
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  let K_nn : ℝ≥0 := ⟨L, hL_nn⟩
  refine ⟨K_nn, lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_smoothTruncG hm).differentiable (by simp)) fun z ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  change |deriv (smoothTruncG m) z| ≤ L
  rcases lt_or_ge (|z|) (m / 4) with hz_lt | hz_ge
  · have hev : smoothTruncG m =ᶠ[𝓝 z] fun _ ↦ m / 4 := by
      filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hz_lt] with r hr
      exact smoothTruncG_eq_quarter hm hr.le
    rw [hev.deriv_eq, deriv_const]
    simpa [abs_zero] using hL_nn
  · by_cases hz_hi : m / 2 < |z|
    · rcases lt_or_gt_of_ne (show z ≠ 0 by intro h0; rw [h0, abs_zero] at hz_hi; linarith)
        with hz_neg | hz_pos
      · have hev2 : smoothTruncG m =ᶠ[𝓝 z] fun r ↦ -r := by
          filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hz_hi,
            Iio_mem_nhds hz_neg] with r hr1 hr2
          have hnr : m / 2 ≤ -r := by
            have : |r| = -r := abs_of_neg hr2
            linarith
          calc smoothTruncG m r = smoothTruncG m (-r) := (smoothTruncG_even m r).symm
            _ = -r := smoothTruncG_eq_id hm hnr
        rw [hev2.deriv_eq, deriv_neg', abs_neg, abs_one]
        dsimp only [L]
        linarith
      · have hev2 : smoothTruncG m =ᶠ[𝓝 z] fun r ↦ r := by
          filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hz_hi,
            Ioi_mem_nhds hz_pos] with r hr1 hr2
          have hpr : m / 2 ≤ r := by
            have : |r| = r := abs_of_pos hr2
            linarith
          exact smoothTruncG_eq_id hm hpr
        rw [hev2.deriv_eq, deriv_id'', abs_one]
        dsimp only [L]
        linarith
    · push Not at hz_hi
      have hz_ne : z ≠ 0 := by intro h0; rw [h0, abs_zero] at hz_ge; linarith
      let φ : ℝ → ℝ := fun r ↦ Real.smoothTransition ((|r| - m / 4) / (m / 4))
      have habs_d : HasDerivAt (fun r : ℝ ↦ |r|) (if 0 < z then 1 else -1) z := by
        split_ifs with hzp
        · exact (hasDerivAt_id z).congr_of_eventuallyEq
            ((eventually_gt_nhds hzp).mono fun r hr ↦ abs_of_pos hr)
        · have hzn : z < 0 := lt_of_le_of_ne (not_lt.mp hzp) hz_ne
          exact (hasDerivAt_id z).neg.congr_of_eventuallyEq
            ((eventually_lt_nhds hzn).mono fun r hr ↦ abs_of_neg hr)
      have harg_d : HasDerivAt (fun r ↦ (|r| - m / 4) / (m / 4))
          ((if 0 < z then 1 else -1) / (m / 4)) z :=
        (habs_d.sub_const _).div_const _
      have htr_d : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((|z| - m / 4) / (m / 4))) ((|z| - m / 4) / (m / 4)) :=
        ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero _).hasDerivAt
      have hφ_d : HasDerivAt φ
          (deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
            ((if 0 < z then 1 else -1) / (m / 4))) z := by
        simpa only [φ, Function.comp_def] using htr_d.comp z harg_d
      have hg_d : HasDerivAt (smoothTruncG m)
          ((-(deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
            ((if 0 < z then 1 else -1) / (m / 4)))) * (m / 4) +
            ((deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
              ((if 0 < z then 1 else -1) / (m / 4))) * |z| +
              φ z * (if 0 < z then 1 else -1))) z :=
        ((hφ_d.const_sub 1).mul_const (m / 4)).add (hφ_d.mul habs_d)
      rw [hg_d.deriv]
      have hsimpl :
          -(deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
            ((if 0 < z then 1 else -1) / (m / 4))) * (m / 4) +
          (deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
            ((if 0 < z then 1 else -1) / (m / 4)) * |z| +
            φ z * (if 0 < z then 1 else -1)) =
          deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
            ((if 0 < z then 1 else -1) * ((|z| - m / 4) / (m / 4))) +
            φ z * (if 0 < z then 1 else -1) := by
        field_simp [hm4.ne']
        ring
      rw [hsimpl]
      have hsgn : |if (0 : ℝ) < z then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      have harg_bd : |(|z| - m / 4) / (m / 4)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (by linarith) hm4.le), div_le_one hm4]
        linarith
      have hφ_nn : 0 ≤ φ z := Real.smoothTransition.nonneg _
      have hφ_bd : |φ z| ≤ 1 := abs_le.mpr ⟨by linarith, Real.smoothTransition.le_one _⟩
      have htr_bd := hderiv_tr ((|z| - m / 4) / (m / 4))
      calc
        |deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
            ((if 0 < z then (1 : ℝ) else -1) * ((|z| - m / 4) / (m / 4))) +
            φ z * (if 0 < z then (1 : ℝ) else -1)|
          ≤ |deriv Real.smoothTransition ((|z| - m / 4) / (m / 4)) *
              ((if 0 < z then (1 : ℝ) else -1) * ((|z| - m / 4) / (m / 4)))| +
            |φ z * (if 0 < z then (1 : ℝ) else -1)| := abs_add_le _ _
        _ ≤ M₁ * (1 * 1) + 1 * 1 := by
            rw [abs_mul, abs_mul, abs_mul, hsgn]
            gcongr
        _ = L := by dsimp only [L]; ring

/-! ### 4. Modified Parabolic Operators and Linear Cauchy Operator (Section 3) -/

/-- Modified quasilinear diffusivity coefficient `1 / (g(z) * (1 + p^2) ^ (3/2))` (`L163`). -/
def modifiedDiffusivity (m z p : ℝ) : ℝ :=
  1 / (smoothTruncG m z * (1 + p ^ 2) ^ (3 / 2 : ℝ))

theorem modifiedDiffusivity_def (m z p : ℝ) :
    modifiedDiffusivity m z p = 1 / (smoothTruncG m z * (1 + p ^ 2) ^ (3 / 2 : ℝ)) := by rfl

theorem modifiedDiffusivity_pos {m : ℝ} (hm : 0 < m) (z p : ℝ) :
    0 < modifiedDiffusivity m z p := by
  rw [modifiedDiffusivity_def]
  have hg : 0 < smoothTruncG m z := lt_of_lt_of_le (by positivity) (smoothTruncG_ge_quarter hm)
  have hp : 0 < (1 + p ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  positivity

theorem modifiedDiffusivity_le_four_div {m : ℝ} (hm : 0 < m) (z p : ℝ) :
    modifiedDiffusivity m z p ≤ 4 / m := by
  rw [modifiedDiffusivity_def, div_le_div_iff₀
    (mul_pos (lt_of_lt_of_le (by positivity) (smoothTruncG_ge_quarter hm))
      (Real.rpow_pos_of_pos (by positivity) _)) hm]
  have hg : m / 4 ≤ smoothTruncG m z := smoothTruncG_ge_quarter hm
  have hp : (1 : ℝ) ≤ (1 + p ^ 2) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith [sq_nonneg p])
    (by norm_num)
  nlinarith

theorem modifiedDiffusivity_ge_of_bounds {m M B₁ z p : ℝ} (hm : 0 < m)
    (hz : |z| ≤ M) (hp : |p| ≤ B₁) :
    1 / (max (m / 2) M * (1 + B₁ ^ 2) ^ (3 / 2 : ℝ)) ≤ modifiedDiffusivity m z p := by
  rw [modifiedDiffusivity_def]
  have h1 : smoothTruncG m z ≤ max (m / 2) M :=
    (smoothTruncG_le_max hm).trans (max_le_max_left _ hz)
  have h2 : p ^ 2 ≤ B₁ ^ 2 := by
    have : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
    rw [this]; exact pow_le_pow_left₀ (abs_nonneg p) hp 2
  have h3 : (1 + p ^ 2) ^ (3 / 2 : ℝ) ≤ (1 + B₁ ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hden : smoothTruncG m z * (1 + p ^ 2) ^ (3 / 2 : ℝ) ≤
      max (m / 2) M * (1 + B₁ ^ 2) ^ (3 / 2 : ℝ) :=
    mul_le_mul h1 h3 (by positivity) (le_trans (by positivity) (le_max_left _ _))
  exact one_div_le_one_div_of_le
    (mul_pos (lt_of_lt_of_le (by positivity) (smoothTruncG_ge_quarter hm))
      (Real.rpow_pos_of_pos (by positivity) _)) hden

theorem modifiedDiffusivity_lipschitz {m : ℝ} (hm : 0 < m) :
    ∃ K : ℝ≥0, ∀ z₁ p₁ z₂ p₂ : ℝ,
      |modifiedDiffusivity m z₁ p₁ - modifiedDiffusivity m z₂ p₂| ≤
        K * (|z₁ - z₂| + |p₁ - p₂|) := by
  obtain ⟨Kg, hKg⟩ := exists_lipschitz_smoothTruncG hm
  have hq : 0 < m / 4 := by positivity
  let C_g : ℝ := (4 / m) ^ 2 * Kg
  let C_p : ℝ := (4 / m) * 3
  let K : ℝ := max C_g C_p
  have hK_nn : 0 ≤ K := le_trans (by dsimp only [C_p]; positivity) (le_max_right _ _)
  refine ⟨⟨K, hK_nn⟩, fun z₁ p₁ z₂ p₂ ↦ ?_⟩
  have hinv_g : |1 / smoothTruncG m z₁ - 1 / smoothTruncG m z₂| ≤ C_g * |z₁ - z₂| := by
    have hg1 : m / 4 ≤ smoothTruncG m z₁ := smoothTruncG_ge_quarter hm
    have hg2 : m / 4 ≤ smoothTruncG m z₂ := smoothTruncG_ge_quarter hm
    have hg1_pos : 0 < smoothTruncG m z₁ := by linarith
    have hg2_pos : 0 < smoothTruncG m z₂ := by linarith
    have heq : 1 / smoothTruncG m z₁ - 1 / smoothTruncG m z₂ =
        (smoothTruncG m z₂ - smoothTruncG m z₁) / (smoothTruncG m z₁ * smoothTruncG m z₂) := by
      field_simp [hg1_pos.ne', hg2_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hg1_pos hg2_pos)]
    have hnum : |smoothTruncG m z₂ - smoothTruncG m z₁| ≤ Kg * |z₁ - z₂| := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using hKg.dist_le_mul z₁ z₂
    have hden : (m / 4) ^ 2 ≤ smoothTruncG m z₁ * smoothTruncG m z₂ := by nlinarith
    calc |smoothTruncG m z₂ - smoothTruncG m z₁| / (smoothTruncG m z₁ * smoothTruncG m z₂)
        ≤ (Kg * |z₁ - z₂|) / (m / 4) ^ 2 :=
          div_le_div₀ (mul_nonneg Kg.coe_nonneg (abs_nonneg _)) hnum (sq_pos_of_pos hq) hden
      _ = C_g * |z₁ - z₂| := by dsimp only [C_g]; ring
  let q : ℝ → ℝ := fun p ↦ (1 + p ^ 2) ^ (-(3 / 2 : ℝ))
  have hq_cd : ∀ p : ℝ, HasDerivAt q (-3 * p * (1 + p ^ 2) ^ (-(5 / 2 : ℝ))) p := fun p ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).const_add (1 : ℝ)
    have h2 := h1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (by positivity))
    convert h2 using 1
    have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hq_lip : ∀ p₁ p₂ : ℝ, |q p₁ - q p₂| ≤ 3 * |p₁ - p₂| := by
    have hderiv_bd : ∀ p : ℝ, ‖-3 * p * (1 + p ^ 2) ^ (-(5 / 2 : ℝ))‖ ≤ 3 := fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have h1 : |p| ≤ (1 + p ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have h52 : (1 + p ^ 2) ^ (1 / 2 : ℝ) ≤ (1 + p ^ 2) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg p]) (by norm_num)
      have hinv : |p| * (1 + p ^ 2) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
        exact h1.trans h52
      linarith
    have hq_l : LipschitzWith 3 q := lipschitzWith_of_nnNorm_deriv_le
      (fun p ↦ (hq_cd p).differentiableAt) fun p ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, (hq_cd p).deriv]
        exact hderiv_bd p
    intro p₁ p₂
    simpa [Real.dist_eq] using hq_l.dist_le_mul p₁ p₂
  have hq_eq : ∀ p : ℝ, (1 + p ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / (1 + p ^ 2) ^ (3 / 2 : ℝ) :=
    fun p ↦ by rw [Real.rpow_neg (by positivity), one_div]
  have hq_bd : ∀ p : ℝ, |q p| ≤ 1 := fun p ↦ by
    dsimp only [q]
    rw [hq_eq p, abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)),
      one_div_le (Real.rpow_pos_of_pos (by positivity) _) zero_lt_one, div_one]
    exact Real.one_le_rpow (by linarith [sq_nonneg p]) (by norm_num)
  have hg_inv_bd : ∀ z : ℝ, |1 / smoothTruncG m z| ≤ 4 / m := fun z ↦ by
    have hgz := smoothTruncG_ge_quarter hm (z := z)
    rw [abs_of_pos (one_div_pos.mpr (by linarith)), div_le_div_iff₀ (by linarith) hm]
    nlinarith
  have hm1 : modifiedDiffusivity m z₁ p₁ = (1 / smoothTruncG m z₁) * q p₁ := by
    rw [modifiedDiffusivity_def]
    dsimp only [q]
    rw [hq_eq p₁]
    ring
  have hm2 : modifiedDiffusivity m z₂ p₂ = (1 / smoothTruncG m z₂) * q p₂ := by
    rw [modifiedDiffusivity_def]
    dsimp only [q]
    rw [hq_eq p₂]
    ring
  rw [hm1, hm2, show (1 / smoothTruncG m z₁) * q p₁ - (1 / smoothTruncG m z₂) * q p₂ =
    (1 / smoothTruncG m z₁ - 1 / smoothTruncG m z₂) * q p₁ +
      (1 / smoothTruncG m z₂) * (q p₁ - q p₂) by ring]
  calc |(1 / smoothTruncG m z₁ - 1 / smoothTruncG m z₂) * q p₁ +
        (1 / smoothTruncG m z₂) * (q p₁ - q p₂)|
      ≤ |(1 / smoothTruncG m z₁ - 1 / smoothTruncG m z₂) * q p₁| +
          |(1 / smoothTruncG m z₂) * (q p₁ - q p₂)| := abs_add_le _ _
    _ = |1 / smoothTruncG m z₁ - 1 / smoothTruncG m z₂| * |q p₁| +
          |1 / smoothTruncG m z₂| * |q p₁ - q p₂| := by simp [abs_mul]
    _ ≤ (C_g * |z₁ - z₂|) * 1 + (4 / m) * (3 * |p₁ - p₂|) := by
        gcongr
        · exact hq_bd p₁
        · exact hg_inv_bd z₂
        · exact hq_lip p₁ p₂
    _ = C_g * |z₁ - z₂| + C_p * |p₁ - p₂| := by dsimp only [C_p]; ring
    _ ≤ K * |z₁ - z₂| + K * |p₁ - p₂| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = K * (|z₁ - z₂| + |p₁ - p₂|) := by ring

/-- Modified nonlinear parabolic operator `P u = -u_t + u_xx / (g(u) (1 + u_x^2)^(3/2))`
(`L163, 207`). -/
def modifiedParabolicOp (m : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv (u x) t +
    modifiedDiffusivity m (u x t) (deriv (fun y ↦ u y t) x) *
      deriv (deriv (fun y ↦ u y t)) x

theorem modifiedParabolicOp_def (m : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    modifiedParabolicOp m u x t =
      -deriv (u x) t +
        modifiedDiffusivity m (u x t) (deriv (fun y ↦ u y t) x) *
          deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Auxiliary linearized-coefficient operator
`\overline{P} w = -w_t + w_xx / (g(u) (1 + w_x^2)^(3/2))` (`L215`). -/
def linearizedParabolicOp (m : ℝ) (u w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv (w x) t +
    modifiedDiffusivity m (u x t) (deriv (fun y ↦ w y t) x) *
      deriv (deriv (fun y ↦ w y t)) x

theorem linearizedParabolicOp_def (m : ℝ) (u w : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearizedParabolicOp m u w x t =
      -deriv (w x) t +
        modifiedDiffusivity m (u x t) (deriv (fun y ↦ w y t) x) *
          deriv (deriv (fun y ↦ w y t)) x := by rfl

@[simp]
theorem linearizedParabolicOp_self (m : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearizedParabolicOp m u u x t = modifiedParabolicOp m u x t := by rfl

/-- Frozen diffusivity coefficient `a(v)` in `HolderSpace β (slab 0 T) ℝ` associated to
`v ∈ ParabolicC1HolderSpace β ℝ ℝ 0 T`. -/
def cauchyDiffusivityHolder {β : ℝ≥0} (hβ : β ≤ 1) {m T : ℝ} (hm : 0 < m)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T) :
    TauCeti.HolderSpace β (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
  let toSlab1 :
      TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T →
        TauCeti.ParabolicSpaceTime.slab (E := ℝ) 0 T :=
    TauCeti.ParabolicSpaceTime.slabSpaceMap (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ)
  let fn : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T → ℝ :=
    fun p ↦ modifiedDiffusivity m (v (toSlab1 p))
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p) 1)
  have hLip : ∃ K : ℝ≥0, ∀ z₁ p₁ z₂ p₂ : ℝ,
      |modifiedDiffusivity m z₁ p₁ - modifiedDiffusivity m z₂ p₂| ≤
        K * (|z₁ - z₂| + |p₁ - p₂|) := modifiedDiffusivity_lipschitz hm
  let K : ℝ≥0 := Classical.choose hLip
  let hK := Classical.choose_spec hLip
  have hToSlab_lip : LipschitzWith 1 toSlab1 := by
    have h1 := TauCeti.ParabolicSpaceTime.lipschitzWith_slabSpaceMap
      (a := 0) (b := T) (f := (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ))
      realToEuclFin1.symm.isometry.lipschitzWith
    simpa [toSlab1] using h1
  have hmem_v : MemHolder β (fun p ↦ v (toSlab1 p)) := by
    obtain ⟨Cv, hCv⟩ := (TauCeti.ParabolicC1HolderSpace.valueHolderL hβ v).memHolder
    refine ⟨Cv, fun p₁ p₂ ↦ ?_⟩
    have h1 := hCv (toSlab1 p₁) (toSlab1 p₂)
    have h2 : edist (toSlab1 p₁) (toSlab1 p₂) ≤ edist p₁ p₂ := by simpa using hToSlab_lip p₁ p₂
    simp only [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
      TauCeti.ParabolicC1HolderSpace.valueHolderL_apply] at h1
    refine h1.trans ?_
    gcongr
  have hmem_vx : MemHolder β
      (fun p ↦ TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p) 1) := by
    obtain ⟨Cvx, hCvx⟩ := (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v).memHolder
    refine ⟨Cvx, fun p₁ p₂ ↦ ?_⟩
    have h1 := hCvx (toSlab1 p₁) (toSlab1 p₂)
    have h2 : edist (toSlab1 p₁) (toSlab1 p₂) ≤ edist p₁ p₂ := by simpa using hToSlab_lip p₁ p₂
    simp only [TauCeti.HolderSpace.toBoundedContinuousFunction_apply] at h1
    have hclm : edist (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₁) 1)
        (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₂) 1) ≤
        edist (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₁))
          (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₂)) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa using ContinuousLinearMap.le_opNorm
        (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₁) -
          TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₂)) (1 : ℝ)
    refine hclm.trans (h1.trans ?_)
    gcongr
  have hmem_fn : MemHolder β fn := by
    obtain ⟨Cv, hCv⟩ := hmem_v
    obtain ⟨Cvx, hCvx⟩ := hmem_vx
    refine ⟨K * (Cv + Cvx), fun p₁ p₂ ↦ ?_⟩
    rw [edist_dist, Real.dist_eq]
    have hdiff := hK (v (toSlab1 p₁))
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₁) 1)
      (v (toSlab1 p₂))
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₂) 1)
    have d1 : ENNReal.ofReal |v (toSlab1 p₁) - v (toSlab1 p₂)| ≤ Cv * edist p₁ p₂ ^ (β : ℝ) := by
      simpa [edist_dist, Real.dist_eq] using hCv p₁ p₂
    have d2 : ENNReal.ofReal |TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₁) 1 -
        TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₂) 1| ≤
        Cvx * edist p₁ p₂ ^ (β : ℝ) := by
      simpa [edist_dist, Real.dist_eq] using hCvx p₁ p₂
    calc ENNReal.ofReal |fn p₁ - fn p₂|
        ≤ ENNReal.ofReal (↑K * (|v (toSlab1 p₁) - v (toSlab1 p₂)| +
            |TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₁) 1 -
              TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₂) 1|)) :=
          ENNReal.ofReal_le_ofReal hdiff
      _ = ↑K * (ENNReal.ofReal |v (toSlab1 p₁) - v (toSlab1 p₂)| +
            ENNReal.ofReal |TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₁) 1 -
              TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p₂) 1|) := by
          rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ↑K * (Cv * edist p₁ p₂ ^ (β : ℝ) + Cvx * edist p₁ p₂ ^ (β : ℝ)) := by gcongr
      _ = ↑(K * (Cv + Cvx)) * edist p₁ p₂ ^ (β : ℝ) := by push_cast; ring
  have hcont_fn : Continuous fn := by
    have hcont_g : Continuous (smoothTruncG m) := (contDiff_smoothTruncG hm).continuous
    have hcont_den : Continuous fun r : ℝ × ℝ ↦
        smoothTruncG m r.1 * (1 + r.2 ^ 2) ^ (3 / 2 : ℝ) :=
      (hcont_g.comp continuous_fst).mul
        ((continuous_const.add (continuous_snd.pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num))
    have hcont_mod : Continuous fun r : ℝ × ℝ ↦ modifiedDiffusivity m r.1 r.2 := by
      simp only [modifiedDiffusivity_def]
      exact continuous_const.div hcont_den fun r ↦
        (mul_pos (lt_of_lt_of_le (by positivity) (smoothTruncG_ge_quarter hm))
          (Real.rpow_pos_of_pos (by positivity) _)).ne'
    have hfn_eq : fn = (fun r : ℝ × ℝ ↦ modifiedDiffusivity m r.1 r.2) ∘
        (fun p ↦ (TauCeti.ParabolicC1HolderSpace.valueL v (toSlab1 p),
          TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p) 1)) := by
      ext p; simp [fn, TauCeti.ParabolicC1HolderSpace.valueL_apply]
    rw [hfn_eq]
    exact hcont_mod.comp
      (((TauCeti.ParabolicC1HolderSpace.valueL v).continuous.comp hToSlab_lip.continuous).prodMk
        (((TauCeti.ParabolicC1HolderSpace.spatialFDerivL v).continuous.comp
          hToSlab_lip.continuous).clm_apply continuous_const))
  have hbd_fn : ∀ p q, dist (fn p) (fn q) ≤ 4 / m := fun p q ↦ by
    rw [Real.dist_eq, abs_le]
    have hp0 := (modifiedDiffusivity_pos hm (v (toSlab1 p))
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p) 1)).le
    have hp1 := modifiedDiffusivity_le_four_div hm (v (toSlab1 p))
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 p) 1)
    have hq0 := (modifiedDiffusivity_pos hm (v (toSlab1 q))
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 q) 1)).le
    have hq1 := modifiedDiffusivity_le_four_div hm (v (toSlab1 q))
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v (toSlab1 q) 1)
    change -(4 / m) ≤ fn p - fn q ∧ fn p - fn q ≤ 4 / m
    change 0 ≤ fn p at hp0
    change fn p ≤ 4 / m at hp1
    change 0 ≤ fn q at hq0
    change fn q ≤ 4 / m at hq1
    constructor <;> linarith
  let bcf := BoundedContinuousFunction.mkOfBound ⟨fn, hcont_fn⟩ (4 / m) hbd_fn
  have hmem_bcf : MemHolder β (bcf : _ → ℝ) := by
    simpa [bcf] using hmem_fn
  TauCeti.HolderSpace.ofBoundedContinuousFunction bcf hmem_bcf

@[simp]
theorem cauchyDiffusivityHolder_apply {β : ℝ≥0} (hβ : β ≤ 1) {m T : ℝ} (hm : 0 < m)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :
    cauchyDiffusivityHolder hβ hm v p =
      modifiedDiffusivity m
        (v (TauCeti.ParabolicSpaceTime.slabSpaceMap
          (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p))
        (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabSpaceMap
            (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p) 1) := by
  unfold cauchyDiffusivityHolder
  dsimp only
  rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

private theorem cauchyDiffusivity_uniformLower {β : ℝ≥0} (hβ : β ≤ 1) {m T : ℝ} (hm : 0 < m)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T) :
    ∃ lam_v : ℝ, 0 < lam_v ∧
      ∀ p (ξ : EuclideanSpace ℝ (Fin 1)),
        lam_v * ‖ξ‖ ^ 2 ≤
          (Matrix.of fun (_ _ : Fin 1) ↦ cauchyDiffusivityHolder hβ hm v p).toQuadraticForm' ξ := by
  let M_v : ℝ := ‖TauCeti.ParabolicC1HolderSpace.valueL v‖
  let B_v : ℝ := ‖TauCeti.ParabolicC1HolderSpace.spatialFDerivL v‖
  let lam_v : ℝ := 1 / (max (m / 2) M_v * (1 + B_v ^ 2) ^ (3 / 2 : ℝ))
  have hlam_pos : 0 < lam_v := by
    dsimp only [lam_v]
    have hmax : 0 < max (m / 2) M_v := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hp : 0 < (1 + B_v ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨lam_v, hlam_pos, fun p ξ ↦ ?_⟩
  let p1 := TauCeti.ParabolicSpaceTime.slabSpaceMap
    (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) p
  have hz : |v p1| ≤ M_v := by
    simpa [M_v, Real.norm_eq_abs] using
      (TauCeti.ParabolicC1HolderSpace.valueL v).norm_coe_le_norm p1
  have hp_bd : |TauCeti.ParabolicC1HolderSpace.spatialFDerivL v p1 1| ≤ B_v := by
    have h1 := ContinuousLinearMap.le_opNorm
      (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v p1) (1 : ℝ)
    have h2 : ‖TauCeti.ParabolicC1HolderSpace.spatialFDerivL v p1‖ ≤ B_v :=
      TauCeti.HolderSpace.norm_apply_le _ p1
    simpa [Real.norm_eq_abs] using h1.trans (by simpa using h2)
  have hge : lam_v ≤ cauchyDiffusivityHolder hβ hm v p := by
    rw [cauchyDiffusivityHolder_apply]
    exact modifiedDiffusivity_ge_of_bounds hm hz hp_bd
  have hquad :
      (Matrix.of fun (_ _ : Fin 1) ↦ cauchyDiffusivityHolder hβ hm v p).toQuadraticForm' ξ =
      cauchyDiffusivityHolder hβ hm v p * ‖ξ‖ ^ 2 := by
    simp only [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Fin.isValue]
    have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]
    rw [hnorm]; ring
  rw [hquad]
  exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)

/-- Linear Cauchy solution operator into `ParabolicC2HolderSpace β ℝ ℝ hT` (`L169–179`),
solving `-u_t + a(v) u_{xx} = 0` on `ℝ × [0, T]` with `u(·, 0) = f`. -/
def linearCauchyC2Map {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {m T : ℝ} (hm : 0 < m)
    (hT : 0 < T) (f : TauCeti.CkHolderSpace 2 β ℝ ℝ)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T) :
    TauCeti.ParabolicC2HolderSpace β ℝ ℝ hT :=
  let aMat : Fin 1 → Fin 1 →
      TauCeti.HolderSpace β (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T)
        ℝ := fun _ _ ↦ cauchyDiffusivityHolder hβ1.le hm v
  let hlow := cauchyDiffusivity_uniformLower hβ1.le hm v
  let uEucl := (TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE hT hβ0 hβ1
    aMat 0 0 hlow.choose_spec.1 hlow.choose_spec.2).symm (0, ckHolderToFin1CLE f)
  (parabolicC2ToFin1CLE hT).symm uEucl

/-- Linear solution operator `T : H_{1+β}(Ω) → H_{1+β}(Ω)` (`L176–179`). -/
def linearCauchyMap {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {m T : ℝ} (hm : 0 < m)
    (hT : 0 < T) (f : TauCeti.CkHolderSpace 2 β ℝ ℝ)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T) :
    TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T :=
  TauCeti.ParabolicC2HolderSpace.toC1L hβ1.le (linearCauchyC2Map hβ0 hβ1 hm hT f v)

theorem linearCauchyMap_def {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {m T : ℝ} (hm : 0 < m)
    (hT : 0 < T) (f : TauCeti.CkHolderSpace 2 β ℝ ℝ) :
    linearCauchyMap hβ0 hβ1 hm hT f =
      fun v ↦ TauCeti.ParabolicC2HolderSpace.toC1L hβ1.le
        (linearCauchyC2Map hβ0 hβ1 hm hT f v) := by
  rfl

theorem linearCauchyMap_apply {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {m T : ℝ} (hm : 0 < m)
    (hT : 0 < T) (f : TauCeti.CkHolderSpace 2 β ℝ ℝ)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T) :
    linearCauchyMap hβ0 hβ1 hm hT f v =
      TauCeti.ParabolicC2HolderSpace.toC1L hβ1.le (linearCauchyC2Map hβ0 hβ1 hm hT f v) := by
  rfl

theorem linearCauchyC2Map_pde_and_init {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {m T : ℝ}
    (hm : 0 < m) (hT : 0 < T) (f : TauCeti.CkHolderSpace 2 β ℝ ℝ)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T) :
    (∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T),
      TauCeti.ParabolicC2HolderSpace.timeDerivL (linearCauchyC2Map hβ0 hβ1 hm hT f v)
          (TauCeti.ParabolicSpaceTime.slabMk x t) =
        modifiedDiffusivity m (v (TauCeti.ParabolicSpaceTime.slabMk x t))
          (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x t) 1) *
          TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL
            (linearCauchyC2Map hβ0 hβ1 hm hT f v)
            (TauCeti.ParabolicSpaceTime.slabMk x t) 1 1) ∧
    (∀ x : ℝ,
      linearCauchyC2Map hβ0 hβ1 hm hT f v
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = f x) := by
  dsimp only [linearCauchyC2Map]
  set aMat : Fin 1 → Fin 1 →
      TauCeti.HolderSpace β (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T)
        ℝ := fun _ _ ↦ cauchyDiffusivityHolder hβ1.le hm v
  set hlow := cauchyDiffusivity_uniformLower hβ1.le hm v
  set uEucl := (TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE hT hβ0 hβ1
    aMat 0 0 hlow.choose_spec.1 hlow.choose_spec.2).symm (0, ckHolderToFin1CLE f)
  have hsol : TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL hβ1.le aMat 0 0 uEucl =
        0 ∧
      uEucl.spatialTrace ⟨0, left_mem_Icc.mpr hT.le⟩ = ckHolderToFin1CLE f :=
    (TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE_symm_eq_iff
      hT hβ0 hβ1 aMat 0 0 hlow.choose_spec.1 hlow.choose_spec.2
      0 (ckHolderToFin1CLE f) uEucl).mp rfl
  constructor
  · intro x t
    have heval := congrArg
      (fun g : TauCeti.HolderSpace β _ ℝ ↦
        g (TauCeti.ParabolicSpaceTime.slabMk (realToEuclFin1 x) t)) hsol.1
    rw [TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply,
      TauCeti.HolderSpace.zero_apply] at heval
    simp only [Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, TauCeti.HolderSpace.zero_apply,
      zero_mul, add_zero, sub_eq_zero] at heval
    have hcomp_t : TauCeti.ParabolicC2HolderSpace.timeDerivL ((parabolicC2ToFin1CLE hT).symm uEucl)
        (TauCeti.ParabolicSpaceTime.slabMk x t) =
        TauCeti.ParabolicC2HolderSpace.timeDerivL uEucl
          (TauCeti.ParabolicSpaceTime.slabMk (realToEuclFin1 x) t) := by
      simp [parabolicC2ToFin1CLE, TauCeti.ParabolicC2HolderSpace.compSpatialCLE_symm_apply,
        TauCeti.ParabolicC2HolderSpace.timeDerivL_compSpatialL]
    have h1eq : (realToEuclFin1.symm.toContinuousLinearEquiv.symm (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 1) 1 := by
      ext i; fin_cases i; simp [realToEuclFin1]
    have hxeq : (realToEuclFin1.symm.toContinuousLinearEquiv.symm x) = realToEuclFin1 x := by
      ext i; fin_cases i; simp [realToEuclFin1]
    have hcomp_xx : TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL
        ((parabolicC2ToFin1CLE hT).symm uEucl) (TauCeti.ParabolicSpaceTime.slabMk x t) 1 1 =
        TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL uEucl
          (TauCeti.ParabolicSpaceTime.slabMk (realToEuclFin1 x) t)
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
      simp only [parabolicC2ToFin1CLE, TauCeti.ParabolicC2HolderSpace.compSpatialCLE_symm_apply,
        TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL_compSpatialL,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
        TauCeti.ParabolicSpaceTime.slabSpaceMap_slabMk, hxeq, h1eq]
    have ha_eq : aMat 0 0 (TauCeti.ParabolicSpaceTime.slabMk (realToEuclFin1 x) t) =
        modifiedDiffusivity m (v (TauCeti.ParabolicSpaceTime.slabMk x t))
          (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x t) 1) := by
      rw [show aMat 0 0 = cauchyDiffusivityHolder hβ1.le hm v from rfl,
        cauchyDiffusivityHolder_apply, TauCeti.ParabolicSpaceTime.slabSpaceMap_slabMk,
        realToEuclFin1.symm_apply_apply]
    rw [hcomp_t, hcomp_xx, ← ha_eq]
    exact heval
  · intro x
    rw [parabolicC2ToFin1CLE_symm_apply]
    have ht0 := congrArg (fun g : TauCeti.CkHolderSpace 2 β (EuclideanSpace ℝ (Fin 1)) ℝ ↦
      g (realToEuclFin1 x)) hsol.2
    simpa [TauCeti.ParabolicC2HolderSpace.spatialTrace_apply, ckHolderToFin1CLE_apply,
      realToEuclFin1] using ht0

/-- Section 3 scaling property (`L180–188`): if `u = linearCauchyC2Map ... f v`, then `σ • u`
solves the same linear equation with initial condition `σ • f`. -/
theorem smul_linearCauchyC2Map_pde_and_init {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {m T : ℝ}
    (hm : 0 < m) (hT : 0 < T) (f : TauCeti.CkHolderSpace 2 β ℝ ℝ)
    (v : TauCeti.ParabolicC1HolderSpace β ℝ ℝ 0 T) (σ : ℝ) :
    (∀ (x : ℝ) (t : Set.Icc (0 : ℝ) T),
      TauCeti.ParabolicC2HolderSpace.timeDerivL
          (σ • linearCauchyC2Map hβ0 hβ1 hm hT f v)
          (TauCeti.ParabolicSpaceTime.slabMk x t) =
        modifiedDiffusivity m (v (TauCeti.ParabolicSpaceTime.slabMk x t))
          (TauCeti.ParabolicC1HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x t) 1) *
          TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL
            (σ • linearCauchyC2Map hβ0 hβ1 hm hT f v)
            (TauCeti.ParabolicSpaceTime.slabMk x t) 1 1) ∧
    (∀ x : ℝ,
      (σ • linearCauchyC2Map hβ0 hβ1 hm hT f v)
        (TauCeti.ParabolicSpaceTime.slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) = σ * f x) := by
  obtain ⟨hpde, hinit⟩ := linearCauchyC2Map_pde_and_init hβ0 hβ1 hm hT f v
  refine ⟨fun x t ↦ ?_, fun x ↦ ?_⟩
  · simp only [map_smul, TauCeti.HolderSpace.smul_apply, smul_apply, smul_eq_mul]
    rw [hpde x t]
    ring
  · rw [TauCeti.ParabolicC2HolderSpace.smul_apply, smul_eq_mul, hinit x]

/-! ### 5. Finite-Interval Parabolic Comparison Lemma -/

private lemma hasDerivWithinAt_Icc_nonneg_of_isMaxOn {g : ℝ → ℝ} {T t₀ gt : ℝ}
    (ht0 : 0 < t₀) (htT : t₀ ≤ T) (hgt : HasDerivWithinAt g gt (Set.Icc 0 T) t₀)
    (hmax : IsMaxOn g (Set.Icc 0 T) t₀) : 0 ≤ gt := by
  have hsub : Set.Ioo 0 t₀ ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htT⟩
  have hle_nhds : 𝓝[<] t₀ ≤ 𝓝[Set.Icc 0 T \ {t₀}] t₀ := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    exact ⟨hsub hs, hs.2.ne⟩
  have htend : Tendsto (fun s ↦ (g s - g t₀) / (s - t₀)) (𝓝[<] t₀) (𝓝 gt) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hgt).mono_left hle_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    simp [slope_def_field]
  have hnonneg : ∀ᶠ s in 𝓝[<] t₀, 0 ≤ (g s - g t₀) / (s - t₀) := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax (hsub hs))) (sub_nonpos.mpr hs.2.le)
  exact ge_of_tendsto htend hnonneg

/-- Strict finite-interval parabolic maximum principle on `[a, b] × [0, T]`:
if `-w_t + A w_xx + B w_x > 0` on `(a, b) × (0, T]` with `A ≥ 0`, then `w` cannot attain a
maximum `> C₀` at any interior spatial point and positive time. -/
theorem finiteInterval_parabolic_le_of_strict_subsolution {a b T C₀ : ℝ}
    (hab : a < b) (hT : 0 < T) {w A B wt : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hA_nn : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T, 0 ≤ A x t)
    (hw_x1 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_x2 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hw_t : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt (w x) (wt x t) (Set.Icc 0 T) t)
    (hpde : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      0 < -wt x t + A x t * deriv (deriv (fun y ↦ w y t)) x +
        B x t * deriv (fun y ↦ w y t) x)
    (hinit : ∀ x ∈ Set.Icc a b, w x 0 ≤ C₀)
    (hleft : ∀ t ∈ Set.Icc 0 T, w a t ≤ C₀)
    (hright : ∀ t ∈ Set.Icc 0 T, w b t ≤ C₀) :
    ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, w x t ≤ C₀ := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc a b ×ˢ Set.Icc 0 T).Nonempty :=
    ⟨(a, 0), ⟨le_rfl, hab.le⟩, ⟨le_rfl, hT.le⟩⟩
  obtain ⟨⟨x₀, t₀⟩, hp₀, hmax⟩ := hcomp.exists_isMaxOn hne hw_cont
  rcases hp₀ with ⟨hx₀, ht₀⟩
  dsimp only at hx₀ ht₀
  by_contra! hnot
  rcases hnot with ⟨x, hx, t, ht, hgt⟩
  have hmax_gt : C₀ < w x₀ t₀ :=
    hgt.trans_le (hmax (show (x, t) ∈ Set.Icc a b ×ˢ Set.Icc 0 T from ⟨hx, ht⟩))
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
    · exfalso; rw [← h0] at hmax_gt; linarith [hinit x₀ hx₀]
    · exact hpos
  have hx₀_int : x₀ ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hx₀.1 ?_, lt_of_le_of_ne hx₀.2 ?_⟩
    · rintro rfl; linarith [hleft t₀ ht₀]
    · rintro rfl; linarith [hright t₀ ht₀]
  have ht₀_mem : t₀ ∈ Set.Ioc 0 T := ⟨ht₀_pos, ht₀.2⟩
  have hmax_x : IsMaxOn (fun y ↦ w y t₀) (Set.Icc a b) x₀ :=
    fun y hy ↦ hmax (show (y, t₀) ∈ Set.Icc a b ×ˢ Set.Icc 0 T from ⟨hy, ht₀⟩)
  have hmax_t : IsMaxOn (w x₀) (Set.Icc 0 T) t₀ :=
    fun s hs ↦ hmax (show (x₀, s) ∈ Set.Icc a b ×ˢ Set.Icc 0 T from ⟨hx₀, hs⟩)
  have hwt_nn : 0 ≤ wt x₀ t₀ :=
    hasDerivWithinAt_Icc_nonneg_of_isMaxOn ht₀_pos ht₀.2 (hw_t x₀ hx₀_int t₀ ht₀_mem) hmax_t
  have hwx_zero : deriv (fun y ↦ w y t₀) x₀ = 0 :=
    (hmax_x.isLocalMax (Icc_mem_nhds hx₀_int.1 hx₀_int.2)).deriv_eq_zero
  have hwxx_np : deriv (deriv (fun y ↦ w y t₀)) x₀ ≤ 0 := by
    have hloc : IsLocalMax (fun y ↦ w y t₀) x₀ :=
      hmax_x.isLocalMax (Icc_mem_nhds hx₀_int.1 hx₀_int.2)
    have hdiff_nhds : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (fun z ↦ w z t₀) y := by
      filter_upwards [Ioo_mem_nhds hx₀_int.1 hx₀_int.2] with y hy
      exact hw_x1 y hy t₀ ht₀_mem
    have hd2 := hw_x2 x₀ hx₀_int t₀ ht₀_mem
    by_contra! hpos
    have hderiv_inc : ∀ᶠ y in 𝓝 x₀, x₀ < y → 0 < deriv (fun z ↦ w z t₀) y := by
      have htend := hd2.hasDerivAt.tendsto_slope_zero
      have hpos_slope : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
          0 < r⁻¹ * (deriv (fun z ↦ w z t₀) (x₀ + r) - deriv (fun z ↦ w z t₀) x₀) := by
        simpa [smul_eq_mul] using htend.eventually (Ioi_mem_nhds hpos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_slope
      obtain ⟨δ, hδ, hslope⟩ := hpos_slope
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with y hy hxy
      rw [Metric.mem_ball] at hy
      have hr_pos : 0 < y - x₀ := sub_pos.mpr hxy
      have hr_dist : dist (y - x₀) 0 < δ := by simpa [Real.dist_eq] using hy
      have hs := hslope hr_dist hr_pos.ne'
      rw [add_sub_cancel, hwx_zero, sub_zero] at hs
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hr_pos)).mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hloc.and (hdiff_nhds.and hderiv_inc))
    let y := x₀ + ε / 2
    have hy_eq : y = x₀ + ε / 2 := rfl
    have hy_mem : ∀ z ∈ Set.Icc x₀ y, dist z x₀ < ε := fun z hz ↦ by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
      linarith [hz.2, hy_eq]
    have hdiff_on : ∀ z ∈ Set.Icc x₀ y, DifferentiableAt ℝ (fun r ↦ w r t₀) z :=
      fun z hz ↦ (hball (hy_mem z hz)).2.1
    obtain ⟨ξ, hξ_mem, hξ_mvt⟩ := exists_hasDerivAt_eq_slope (fun r ↦ w r t₀)
      (deriv (fun r ↦ w r t₀)) (by linarith [hy_eq] : x₀ < y)
      (fun z hz ↦ (hdiff_on z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff_on z (Set.Ioo_subset_Icc_self hz)).hasDerivAt)
    have hξ_pos : 0 < deriv (fun r ↦ w r t₀) ξ :=
      (hball (hy_mem ξ (Set.Ioo_subset_Icc_self hξ_mem))).2.2 hξ_mem.1
    have hy_dist : dist y x₀ < ε := by
      dsimp only [y]
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
    have hy_le : w y t₀ ≤ w x₀ t₀ := (hball hy_dist).1
    have hslope_le : (w y t₀ - w x₀ t₀) / (y - x₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy_le) (by linarith [hy_eq])
    linarith [hξ_mvt, hξ_pos, hslope_le]
  have hstrict := hpde x₀ hx₀_int t₀ ht₀_mem
  have hA := hA_nn x₀ hx₀_int t₀ ht₀_mem
  rw [hwx_zero, mul_zero, add_zero] at hstrict
  have hmul_np : A x₀ t₀ * deriv (deriv (fun y ↦ w y t₀)) x₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA hwxx_np
  linarith

/-- Non-strict finite-interval parabolic maximum principle on `[a, b] × [0, T]`, obtained
by perturbing `w` by `-ε * t` (`ε → 0⁺`). -/
theorem finiteInterval_parabolic_le_of_subsolution {a b T C₀ : ℝ}
    (hab : a < b) (hT : 0 < T) {w A B wt : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hA_nn : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T, 0 ≤ A x t)
    (hw_x1 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_x2 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hw_t : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt (w x) (wt x t) (Set.Icc 0 T) t)
    (hpde : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioc 0 T,
      0 ≤ -wt x t + A x t * deriv (deriv (fun y ↦ w y t)) x +
        B x t * deriv (fun y ↦ w y t) x)
    (hinit : ∀ x ∈ Set.Icc a b, w x 0 ≤ C₀)
    (hleft : ∀ t ∈ Set.Icc 0 T, w a t ≤ C₀)
    (hright : ∀ t ∈ Set.Icc 0 T, w b t ≤ C₀) :
    ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, w x t ≤ C₀ := by
  intro x hx t ht
  suffices h : ∀ ε > 0, w x t - ε * t ≤ C₀ by
    by_contra! hgt
    let ε := (w x t - C₀) / (2 * (T + 1))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have ht_le : t ≤ T + 1 := by linarith [ht.2]
    have hbad := h ε hε
    have hmul : ε * t ≤ ε * (T + 1) := mul_le_mul_of_nonneg_left ht_le hε.le
    have heq : ε * (T + 1) = (w x t - C₀) / 2 := by dsimp only [ε]; field_simp
    linarith
  intro ε hε
  refine finiteInterval_parabolic_le_of_strict_subsolution hab hT
    (w := fun y s ↦ w y s - ε * s) (A := A) (B := B) (wt := fun y s ↦ wt y s - ε)
    ?_ hA_nn ?_ ?_ ?_ ?_
    (fun y hy ↦ by simpa using hinit y hy)
    (fun s hs ↦ by
      have h1 := hleft s hs
      have h2 : 0 ≤ ε * s := mul_nonneg hε.le hs.1
      linarith)
    (fun s hs ↦ by
      have h1 := hright s hs
      have h2 : 0 ≤ ε * s := mul_nonneg hε.le hs.1
      linarith) x hx t ht
  · exact hw_cont.sub (continuous_const.mul continuous_snd).continuousOn
  · intro y hy s hs
    exact (hw_x1 y hy s hs).sub_const _
  · intro y hy s hs
    have heq : deriv (fun z ↦ w z s - ε * s) = deriv (fun z ↦ w z s) :=
      funext fun r ↦ deriv_sub_const (ε * s)
    rw [heq]
    exact hw_x2 y hy s hs
  · intro y hy s hs
    have hd_lin : HasDerivWithinAt (fun r : ℝ ↦ ε * r) ε (Set.Icc 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul ε).hasDerivWithinAt
    exact ((hw_t y hy s hs).sub hd_lin).congr (fun _ _ ↦ rfl) rfl
  · intro y hy s hs
    have hd1 : deriv (fun r ↦ w r s - ε * s) y = deriv (fun r ↦ w r s) y :=
      deriv_sub_const (ε * s)
    have hd2 : deriv (deriv (fun r ↦ w r s - ε * s)) y = deriv (deriv (fun r ↦ w r s)) y := by
      have : deriv (fun z ↦ w z s - ε * s) = deriv (fun z ↦ w z s) :=
        funext fun r ↦ deriv_sub_const (ε * s)
      rw [this]
    rw [hd1, hd2]
    linarith [hpde y hy s hs]

end

end Papers.arxiv_2401_02768
