module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Bendall, James Kent, "SWIFT: A
   Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant
   Numbers", arXiv:2405.20006 (v3), https://arxiv.org/abs/2405.20006v3. Original paper (c) 2024
   Crown Copyright, Met Office, and the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or copyright holders is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# One-Dimensional Flux-Form Semi-Lagrangian Core: Mesh, Departure Points, PPM & Fluxes

This module formalizes the foundational one-dimensional Flux-Form Semi-Lagrangian (FFSL)
building blocks from Sections 1.2, 2.1.1–2.1.3, and Appendix A of Bendall & Kent
(`arXiv:2405.20006v3`):

* 1D non-uniform mesh geometry, facet normal velocity (`facetNormalVelocity`), discrete divergence
  (`div1D`) with periodic and rigid-boundary conservation, uniform positivity
  (`IsUniformlyPositive`), and facet Lipschitz non-crossing equivalence (`facetLipschitz`).
* Eulerian departure-point and integer/fractional Courant number decomposition on general
  non-uniform positive meshes (`sweptCellsPos`, `sweptCellsNeg`, `intCourant`, `fracWind`,
  `fracCourant`).
* Appendix A Piecewise Parabolic Method (PPM) quadratic subgrid reconstruction (`QuadPoly`,
  `ppmQuadOfEdges`), 4th-order cubic-exact facet interpolation (`ppmFacetInterp4`), strict
  monotonic limiter with pointwise local bounds (`clampBetween`, `ppmStationaryPoint`,
  `ppmLimitedQuadOfEdges`, `ppmLimitedSubgrid`), and equivalent facet reconstruction formulas
  (`ppmFacetReconOfEdges`, `ppmUnlimitedFacetRecon`, `ppmLimitedFacetRecon`).
* The 1D FFSL flux operator (`SubgridScheme`, `ffslIntFlux`, `ffslFracFlux`, `ffslFlux1D`) with
  repaired negative-velocity sign and departure-cell index, constant-preservation, linearity, and
  periodicity (with explicit Erratum 1 counterexamples in `Papers.arxiv_2405_20006.OneDimFFSL`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open MeasureTheory Finset

/-! ## 1. 1D Mesh, Facet Normal Velocity, Discrete Divergence & Facet Lipschitz Number -/
section MeshAndDiv

/-- Facet normal velocity computed as the normalized surface integral of the normal wind component
over a facet of finite positive measure. -/
noncomputable def facetNormalVelocity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (un : α → ℝ) : ℝ :=
  (∫ x, un x ∂μ) / (μ Set.univ).toReal

@[simp, grind =]
lemma facetNormalVelocity_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (un : α → ℝ) :
    facetNormalVelocity μ un = (∫ x, un x ∂μ) / (μ Set.univ).toReal := rfl

lemma facetNormalVelocity_mul_area {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (un : α → ℝ) (hμ : 0 < (μ Set.univ).toReal) :
    facetNormalVelocity μ un * (μ Set.univ).toReal = ∫ x, un x ∂μ := by
  rw [facetNormalVelocity_def, div_mul_cancel₀ _ hμ.ne']

/-- Discrete 1D divergence of a staggered facet field `F` with facet areas `S` and cell
volumes `V` at cell `i`, where facet `i` separates cell `i` and cell `i + 1`. -/
noncomputable def div1D (F S V : ℤ → ℝ) (i : ℤ) : ℝ :=
  (F i * S i - F (i - 1) * S (i - 1)) / V i

@[simp, grind =]
lemma div1D_def (F S V : ℤ → ℝ) (i : ℤ) :
    div1D F S V i = (F i * S i - F (i - 1) * S (i - 1)) / V i := rfl

@[grind =]
lemma div1D_zero (S V : ℤ → ℝ) (i : ℤ) : div1D (fun _ ↦ 0) S V i = 0 := by simp [div1D_def]

lemma div1D_add (F G S V : ℤ → ℝ) (i : ℤ) :
    div1D (fun k ↦ F k + G k) S V i = div1D F S V i + div1D G S V i := by
  simp only [div1D_def]; ring

lemma div1D_sub (F G S V : ℤ → ℝ) (i : ℤ) :
    div1D (fun k ↦ F k - G k) S V i = div1D F S V i - div1D G S V i := by
  simp only [div1D_def]; ring

lemma div1D_neg (F S V : ℤ → ℝ) (i : ℤ) :
    div1D (fun k ↦ -F k) S V i = -div1D F S V i := by
  simp only [div1D_def]; ring

lemma div1D_smul (c : ℝ) (F S V : ℤ → ℝ) (i : ℤ) :
    div1D (fun k ↦ c * F k) S V i = c * div1D F S V i := by
  simp only [div1D_def]; ring

lemma div1D_congr {F₁ F₂ S₁ S₂ V₁ V₂ : ℤ → ℝ} {i : ℤ}
    (hFi : F₁ i = F₂ i) (hFpred : F₁ (i - 1) = F₂ (i - 1))
    (hSi : S₁ i = S₂ i) (hSpred : S₁ (i - 1) = S₂ (i - 1)) (hVi : V₁ i = V₂ i) :
    div1D F₁ S₁ V₁ i = div1D F₂ S₂ V₂ i := by
  simp only [div1D_def, hFi, hFpred, hSi, hSpred, hVi]

lemma mul_div1D_eq {F S V : ℤ → ℝ} {i : ℤ} (hV : V i ≠ 0) :
    V i * div1D F S V i = F i * S i - F (i - 1) * S (i - 1) := by
  rw [div1D_def, mul_div_cancel₀ _ hV]

/-- Finite-interval telescoping for the discrete 1D divergence over `[a, b]`. -/
theorem sum_Icc_mul_div1D {F S V : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hV : ∀ i ∈ Finset.Icc a b, V i ≠ 0) :
    ∑ i ∈ Finset.Icc a b, V i * div1D F S V i = F b * S b - F (a - 1) * S (a - 1) := by
  rw [Finset.sum_congr rfl fun i hi ↦ mul_div1D_eq (hV i hi)]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (n : ℤ) := by linarith
  subst hb
  clear hab hn
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + ((k + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (k : ℤ))) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : a + ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (k : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    have hV' : ∀ i ∈ Finset.Icc a (a + (k : ℤ)), V i ≠ 0 := fun i hi ↦
      hV i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        by have := (Finset.mem_Icc.mp hi).2; omega⟩)
    rw [hsplit, Finset.sum_insert hnot, ih hV']
    have hsub : a + ((k + 1 : ℕ) : ℤ) - 1 = a + (k : ℤ) := by push_cast; ring
    rw [hsub]; ring

lemma periodic_div1D {M : ℕ} {F S V : ℤ → ℝ}
    (hF : Function.Periodic F (M : ℤ)) (hS : Function.Periodic S (M : ℤ))
    (hV : Function.Periodic V (M : ℤ)) :
    Function.Periodic (div1D F S V) (M : ℤ) := fun i ↦ by
  simp only [div1D_def]
  have h1 : i + (M : ℤ) - 1 = i - 1 + (M : ℤ) := by ring
  rw [hF i, hS i, hV i, h1, hF (i - 1), hS (i - 1)]

/-- Periodic global mass conservation: the volume-weighted discrete divergence sums to zero over
one full period `[0, N)`. -/
theorem sum_Ico_mul_div1D_eq_zero {F S V : ℤ → ℝ} {N : ℕ} (hN : 0 < N)
    (hF : Function.Periodic F (N : ℤ)) (hS : Function.Periodic S (N : ℤ))
    (hV : ∀ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (N : ℤ), V i * div1D F S V i = 0 := by
  have hIco : Finset.Ico (0 : ℤ) (N : ℤ) = Finset.Icc (0 : ℤ) ((N : ℤ) - 1) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  rw [sum_Icc_mul_div1D (by omega) (fun i hi ↦ hV i (by simpa [hIco] using hi))]
  have hFp := hF (-1); have hSp := hS (-1)
  have h1 : (-1 : ℤ) + (N : ℤ) = (N : ℤ) - 1 := by ring
  rw [h1] at hFp hSp
  have h0 : (0 : ℤ) - 1 = -1 := by ring
  rw [hFp, hSp, h0]; ring

/-- Rigid-boundary conservation on a finite interval `[a, b]` when boundary fluxes vanish. -/
theorem sum_Icc_mul_div1D_eq_zero_of_boundary {F S V : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hV : ∀ i ∈ Finset.Icc a b, V i ≠ 0) (hFa : F (a - 1) = 0) (hFb : F b = 0) :
    ∑ i ∈ Finset.Icc a b, V i * div1D F S V i = 0 := by
  rw [sum_Icc_mul_div1D hab hV, hFa, hFb]; ring

/-- Uniform positivity of a cell volume or mass field across the infinite 1D mesh, ensuring
unbounded cumulative mass sums in both directions. -/
def IsUniformlyPositive (V : ℤ → ℝ) : Prop :=
  ∃ vMin : ℝ, 0 < vMin ∧ ∀ i : ℤ, vMin ≤ V i

@[simp, grind =]
lemma isUniformlyPositive_def (V : ℤ → ℝ) :
    IsUniformlyPositive V ↔ ∃ vMin : ℝ, 0 < vMin ∧ ∀ i : ℤ, vMin ≤ V i := Iff.rfl

lemma IsUniformlyPositive.pos {V : ℤ → ℝ} (hV : IsUniformlyPositive V) (i : ℤ) : 0 < V i := by
  rcases hV with ⟨vMin, hv, hle⟩; exact lt_of_lt_of_le hv (hle i)

lemma IsUniformlyPositive.ne_zero {V : ℤ → ℝ} (hV : IsUniformlyPositive V) (i : ℤ) : V i ≠ 0 :=
  (hV.pos i).ne'

lemma isUniformlyPositive_const {c : ℝ} (hc : 0 < c) : IsUniformlyPositive (fun _ ↦ c) :=
  ⟨c, hc, fun _ ↦ le_rfl⟩

lemma IsUniformlyPositive.mul {V W : ℤ → ℝ}
    (hV : IsUniformlyPositive V) (hW : IsUniformlyPositive W) :
    IsUniformlyPositive (fun i ↦ V i * W i) := by
  rcases hV with ⟨vMin, hv, hVle⟩; rcases hW with ⟨wMin, hw, hWle⟩
  exact ⟨vMin * wMin, mul_pos hv hw, fun i ↦
    mul_le_mul (hVle i) (hWle i) hw.le (lt_of_lt_of_le hv (hVle i)).le⟩

lemma isUniformlyPositive_of_periodic {M : ℕ} {V : ℤ → ℝ} (hM : 0 < M)
    (hper : Function.Periodic V (M : ℤ)) (hpos : ∀ i : ℤ, 0 < V i) : IsUniformlyPositive V := by
  classical
  have hne : (Finset.Ico (0 : ℤ) (M : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hM⟩⟩
  let vMin := (Finset.Ico (0 : ℤ) (M : ℤ)).inf' hne V
  obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' hne V
  have hvPos : 0 < vMin := by
    have hk0' : vMin = V k0 := hk0
    rw [hk0']; exact hpos k0
  refine ⟨vMin, hvPos, fun i ↦ ?_⟩
  have hmPos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hrem_mem : i % (M : ℤ) ∈ Finset.Ico (0 : ℤ) (M : ℤ) :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg i hmPos.ne', Int.emod_lt_of_pos i hmPos⟩
  have hmod : V (i % (M : ℤ)) = V i := by
    have hdiv : i % (M : ℤ) + (i / (M : ℤ)) * (M : ℤ) = i := by
      linarith [Int.emod_add_mul_ediv i (M : ℤ)]
    have hp := hper.int_mul (i / (M : ℤ)) (i % (M : ℤ))
    simpa [Int.cast_id, hdiv] using hp.symm
  rw [← hmod]; exact Finset.inf'_le V hrem_mem

/-- Departure displacement between flux point `xFlux` and departure point `xDep`. -/
def depDisplacement (xFlux xDep : ℝ) : ℝ := xFlux - xDep

@[simp, grind =]
lemma depDisplacement_def (xFlux xDep : ℝ) : depDisplacement xFlux xDep = xFlux - xDep := rfl

/-- One-dimensional facet Lipschitz number `(c - c^\dagger) \mathrm{sign}(c)` measuring discrete
velocity divergence and particle trajectory crossing at facet `i`. -/
noncomputable def facetLipschitz (c : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 0 < c i then c i - c (i - 1)
  else if c i < 0 then c (i + 1) - c i
  else 0

@[simp, grind =]
lemma facetLipschitz_def (c : ℤ → ℝ) (i : ℤ) :
    facetLipschitz c i =
      if 0 < c i then c i - c (i - 1) else if c i < 0 then c (i + 1) - c i else 0 := rfl

/-- Uniform-grid trajectory non-crossing equivalence (Smolarkiewicz & Pudykiewicz 1992): adjacent
departure points preserve order `xDep (i - 1) < xDep i` if and only if `c i - c (i - 1) < 1`. -/
theorem uniform_trajectory_noncrossing_iff (c : ℤ → ℝ) {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    let xFlux : ℤ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) * dx
    let xDep : ℤ → ℝ := fun k ↦ xFlux k - c k * dx
    xDep (i - 1) < xDep i ↔ c i - c (i - 1) < 1 := by
  intro xFlux xDep
  have h1 : xDep i - xDep (i - 1) = (1 - (c i - c (i - 1))) * dx := by
    simp only [xDep, xFlux, Int.cast_sub, Int.cast_one]; ring
  rw [← sub_pos, h1, mul_pos_iff_of_pos_right hdx]
  constructor <;> intro h <;> linarith

lemma uniform_trajectory_noncrossing_of_facetLipschitz {c : ℤ → ℝ} {dx : ℝ} (hdx : 0 < dx)
    {i : ℤ} (hci : 0 < c i) (hlip : facetLipschitz c i < 1) :
    let xFlux : ℤ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) * dx
    let xDep : ℤ → ℝ := fun k ↦ xFlux k - c k * dx
    xDep (i - 1) < xDep i :=
  (uniform_trajectory_noncrossing_iff c hdx i).mpr (by simpa [facetLipschitz_def, hci] using hlip)

end MeshAndDiv

/-! ## 2. Departure Points & Courant Number Decomposition on General Non-Uniform Meshes -/
section DeparturePoints

/-- Number of complete upwind cells swept for non-negative velocity (`u i ≥ 0`) by swept volume or
mass `mass` starting at cell `i` and stepping leftward `i, i - 1, ...`. -/
noncomputable def sweptCellsPos (mass : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℕ :=
  sSup {N : ℕ | (∑ j ∈ Finset.range N, V (i - (j : ℤ))) ≤ mass}

/-- Number of complete upwind cells swept for negative velocity (`u i < 0`) by swept volume or
mass `mass` starting at cell `i + 1` and stepping rightward `i + 1, i + 2, ...`. -/
noncomputable def sweptCellsNeg (mass : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℕ :=
  sSup {N : ℕ | (∑ j ∈ Finset.range N, V (i + 1 + (j : ℤ))) ≤ mass}

lemma sweptCellsPos_def (mass : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    sweptCellsPos mass V i =
      sSup {N : ℕ | (∑ j ∈ Finset.range N, V (i - (j : ℤ))) ≤ mass} := rfl

lemma sweptCellsNeg_def (mass : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    sweptCellsNeg mass V i =
      sSup {N : ℕ | (∑ j ∈ Finset.range N, V (i + 1 + (j : ℤ))) ≤ mass} := rfl

lemma sweptCellsPos_bddAbove {mass : ℝ} {V : ℤ → ℝ} (hV : IsUniformlyPositive V) (i : ℤ) :
    BddAbove {N : ℕ | (∑ j ∈ Finset.range N, V (i - (j : ℤ))) ≤ mass} := by
  rcases hV with ⟨vMin, hv, hle⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (mass / vMin)
  refine ⟨M, fun N hN ↦ ?_⟩
  by_contra hgt
  have hsum_lb : (N : ℝ) * vMin ≤ ∑ j ∈ Finset.range N, V (i - (j : ℤ)) := by
    calc (N : ℝ) * vMin = ∑ _ ∈ Finset.range N, vMin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, V (i - (j : ℤ)) := Finset.sum_le_sum fun j _ ↦ hle _
  have hmass_lt : mass < (N : ℝ) * vMin :=
    (div_lt_iff₀ hv).mp (lt_trans hM (by exact_mod_cast (not_le.mp hgt)))
  exact absurd (le_trans hsum_lb hN) (not_le.mpr hmass_lt)

lemma sweptCellsNeg_bddAbove {mass : ℝ} {V : ℤ → ℝ} (hV : IsUniformlyPositive V) (i : ℤ) :
    BddAbove {N : ℕ | (∑ j ∈ Finset.range N, V (i + 1 + (j : ℤ))) ≤ mass} := by
  rcases hV with ⟨vMin, hv, hle⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (mass / vMin)
  refine ⟨M, fun N hN ↦ ?_⟩
  by_contra hgt
  have hsum_lb : (N : ℝ) * vMin ≤ ∑ j ∈ Finset.range N, V (i + 1 + (j : ℤ)) := by
    calc (N : ℝ) * vMin = ∑ _ ∈ Finset.range N, vMin := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, V (i + 1 + (j : ℤ)) := Finset.sum_le_sum fun j _ ↦ hle _
  have hmass_lt : mass < (N : ℝ) * vMin :=
    (div_lt_iff₀ hv).mp (lt_trans hM (by exact_mod_cast (not_le.mp hgt)))
  exact absurd (le_trans hsum_lb hN) (not_le.mpr hmass_lt)

lemma sweptCellsPos_sum_le {mass : ℝ} (hm : 0 ≤ mass) {V : ℤ → ℝ}
    (hV : IsUniformlyPositive V) (i : ℤ) :
    (∑ j ∈ Finset.range (sweptCellsPos mass V i), V (i - (j : ℤ))) ≤ mass :=
  Nat.sSup_mem ⟨0, by simp [hm]⟩ (sweptCellsPos_bddAbove hV i)

lemma sweptCellsNeg_sum_le {mass : ℝ} (hm : 0 ≤ mass) {V : ℤ → ℝ}
    (hV : IsUniformlyPositive V) (i : ℤ) :
    (∑ j ∈ Finset.range (sweptCellsNeg mass V i), V (i + 1 + (j : ℤ))) ≤ mass :=
  Nat.sSup_mem ⟨0, by simp [hm]⟩ (sweptCellsNeg_bddAbove hV i)

lemma sweptCellsPos_lt_sum_succ (mass : ℝ) {V : ℤ → ℝ} (hV : IsUniformlyPositive V) (i : ℤ) :
    mass < ∑ j ∈ Finset.range (sweptCellsPos mass V i + 1), V (i - (j : ℤ)) := by
  by_contra hle
  exact Nat.not_succ_le_self _ (le_csSup (sweptCellsPos_bddAbove hV i) (not_lt.mp hle))

lemma sweptCellsNeg_lt_sum_succ (mass : ℝ) {V : ℤ → ℝ} (hV : IsUniformlyPositive V) (i : ℤ) :
    mass < ∑ j ∈ Finset.range (sweptCellsNeg mass V i + 1), V (i + 1 + (j : ℤ)) := by
  by_contra hle
  exact Nat.not_succ_le_self _ (le_csSup (sweptCellsNeg_bddAbove hV i) (not_lt.mp hle))

lemma sweptCellsPos_eq_iff {mass : ℝ} (hm : 0 ≤ mass) {V : ℤ → ℝ}
    (hV : IsUniformlyPositive V) (i : ℤ) (N : ℕ) :
    sweptCellsPos mass V i = N ↔
      (∑ j ∈ Finset.range N, V (i - (j : ℤ))) ≤ mass ∧
        mass < ∑ j ∈ Finset.range (N + 1), V (i - (j : ℤ)) := by
  constructor
  · rintro rfl; exact ⟨sweptCellsPos_sum_le hm hV i, sweptCellsPos_lt_sum_succ mass hV i⟩
  · rintro ⟨h1, h2⟩
    have hle : N ≤ sweptCellsPos mass V i := le_csSup (sweptCellsPos_bddAbove hV i) h1
    have hlt : sweptCellsPos mass V i < N + 1 := by
      by_contra hge
      have hsum_mono : ∑ j ∈ Finset.range (N + 1), V (i - (j : ℤ)) ≤
          ∑ j ∈ Finset.range (sweptCellsPos mass V i), V (i - (j : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (not_lt.mp hge))
          fun _ _ _ ↦ (hV.pos _).le
      linarith [sweptCellsPos_sum_le hm hV i]
    omega

lemma sweptCellsNeg_eq_iff {mass : ℝ} (hm : 0 ≤ mass) {V : ℤ → ℝ}
    (hV : IsUniformlyPositive V) (i : ℤ) (N : ℕ) :
    sweptCellsNeg mass V i = N ↔
      (∑ j ∈ Finset.range N, V (i + 1 + (j : ℤ))) ≤ mass ∧
        mass < ∑ j ∈ Finset.range (N + 1), V (i + 1 + (j : ℤ)) := by
  constructor
  · rintro rfl; exact ⟨sweptCellsNeg_sum_le hm hV i, sweptCellsNeg_lt_sum_succ mass hV i⟩
  · rintro ⟨h1, h2⟩
    have hle : N ≤ sweptCellsNeg mass V i := le_csSup (sweptCellsNeg_bddAbove hV i) h1
    have hlt : sweptCellsNeg mass V i < N + 1 := by
      by_contra hge
      have hsum_mono : ∑ j ∈ Finset.range (N + 1), V (i + 1 + (j : ℤ)) ≤
          ∑ j ∈ Finset.range (sweptCellsNeg mass V i), V (i + 1 + (j : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (not_lt.mp hge))
          fun _ _ _ ↦ (hV.pos _).le
      linarith [sweptCellsNeg_sum_le hm hV i]
    omega

/-- Integer Courant number `c^{int}_{i+1/2}` on a general non-uniform mesh. -/
noncomputable def intCourant (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℤ :=
  if 0 ≤ u i then (sweptCellsPos (|u i| * S i * dt) V i : ℤ)
  else -(sweptCellsNeg (|u i| * S i * dt) V i : ℤ)

@[simp, grind =]
lemma intCourant_def (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    intCourant u S dt V i =
      if 0 ≤ u i then (sweptCellsPos (|u i| * S i * dt) V i : ℤ)
      else -(sweptCellsNeg (|u i| * S i * dt) V i : ℤ) := rfl

/-- Fractional wind `\widehat{u}^{frac}_{i+1/2}` relative to the Courant number decomposition. -/
noncomputable def fracWind (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ u i then
    u i - (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs, V (i - (j : ℤ))) / (S i * dt)
  else
    u i + (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs, V (i + 1 + (j : ℤ))) / (S i * dt)

@[simp, grind =]
lemma fracWind_def (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    fracWind u S dt V i =
      if 0 ≤ u i then
        u i - (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs, V (i - (j : ℤ))) / (S i * dt)
      else
        u i + (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
          V (i + 1 + (j : ℤ))) / (S i * dt) := rfl

/-- Fractional Courant number `c^{frac}_{i+1/2}` inside the departure cell. -/
noncomputable def fracCourant (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ u i then fracWind u S dt V i * (S i * dt) / V (i - intCourant u S dt V i)
  else fracWind u S dt V i * (S i * dt) / V (i + 1 - intCourant u S dt V i)

@[simp, grind =]
lemma fracCourant_def (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    fracCourant u S dt V i =
      if 0 ≤ u i then fracWind u S dt V i * (S i * dt) / V (i - intCourant u S dt V i)
      else fracWind u S dt V i * (S i * dt) / V (i + 1 - intCourant u S dt V i) := rfl

lemma intCourant_nonneg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ} (hu : 0 ≤ u i) :
    0 ≤ intCourant u S dt V i := by simp [intCourant_def, hu]

lemma intCourant_nonpos {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ} (hu : u i < 0) :
    intCourant u S dt V i ≤ 0 := by simp [intCourant_def, not_le.mpr hu]

lemma intCourant_natAbs_of_nonneg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ} (hu : 0 ≤ u i) :
    (intCourant u S dt V i).natAbs = sweptCellsPos (|u i| * S i * dt) V i := by
  simp [intCourant_def, hu]

lemma intCourant_natAbs_of_neg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ} (hu : u i < 0) :
    (intCourant u S dt V i).natAbs = sweptCellsNeg (|u i| * S i * dt) V i := by
  simp [intCourant_def, not_le.mpr hu]

lemma fracWind_bounds_of_nonneg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ}
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) (hu : 0 ≤ u i) :
    0 ≤ fracWind u S dt V i ∧
      fracWind u S dt V i * (S i * dt) < V (i - intCourant u S dt V i) := by
  have hSdt : 0 < S i * dt := mul_pos hS hdt
  have hmass : 0 ≤ |u i| * S i * dt := by positivity
  have habs : |u i| = u i := abs_of_nonneg hu
  have hle := sweptCellsPos_sum_le hmass hV i
  have hlt := sweptCellsPos_lt_sum_succ (|u i| * S i * dt) hV i
  rw [Finset.sum_range_succ] at hlt
  have hN : (intCourant u S dt V i).natAbs = sweptCellsPos (|u i| * S i * dt) V i :=
    intCourant_natAbs_of_nonneg hu
  have hcInt : i - intCourant u S dt V i =
      i - ((sweptCellsPos (|u i| * S i * dt) V i : ℕ) : ℤ) := by simp [intCourant_def, hu]
  have hfw : fracWind u S dt V i * (S i * dt) =
      |u i| * S i * dt -
        ∑ j ∈ Finset.range (sweptCellsPos (|u i| * S i * dt) V i), V (i - (j : ℤ)) := by
    rw [fracWind_def, ite_eq_left hu, hN, sub_mul, div_mul_cancel₀ _ hSdt.ne', habs]; ring
  have h1 : 0 ≤ fracWind u S dt V i * (S i * dt) := by linarith
  have h2 : fracWind u S dt V i * (S i * dt) < V (i - intCourant u S dt V i) := by
    rw [hcInt]; linarith
  exact ⟨nonneg_of_mul_nonneg_left h1 hSdt, h2⟩

lemma fracWind_bounds_of_neg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ}
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) (hu : u i < 0) :
    fracWind u S dt V i ≤ 0 ∧
      -V (i + 1 - intCourant u S dt V i) < fracWind u S dt V i * (S i * dt) := by
  have hSdt : 0 < S i * dt := mul_pos hS hdt
  have hmass : 0 ≤ |u i| * S i * dt := by positivity
  have habs : |u i| = -u i := abs_of_neg hu
  have hle := sweptCellsNeg_sum_le hmass hV i
  have hlt := sweptCellsNeg_lt_sum_succ (|u i| * S i * dt) hV i
  rw [Finset.sum_range_succ] at hlt
  have hN : (intCourant u S dt V i).natAbs = sweptCellsNeg (|u i| * S i * dt) V i :=
    intCourant_natAbs_of_neg hu
  have hcInt : i + 1 - intCourant u S dt V i =
      i + 1 + ((sweptCellsNeg (|u i| * S i * dt) V i : ℕ) : ℤ) := by
    simp [intCourant_def, not_le.mpr hu, sub_neg_eq_add]
  have hfw : fracWind u S dt V i * (S i * dt) =
      -(|u i| * S i * dt) +
        ∑ j ∈ Finset.range (sweptCellsNeg (|u i| * S i * dt) V i), V (i + 1 + (j : ℤ)) := by
    rw [fracWind_def, ite_eq_right (not_le.mpr hu), hN, add_mul, div_mul_cancel₀ _ hSdt.ne',
      habs]; ring
  have h1 : fracWind u S dt V i * (S i * dt) ≤ 0 := by linarith
  have h2 : -V (i + 1 - intCourant u S dt V i) < fracWind u S dt V i * (S i * dt) := by
    rw [hcInt]; linarith
  exact ⟨nonpos_of_mul_nonpos_left h1 hSdt, h2⟩

lemma fracWind_nonneg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ}
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) (hu : 0 ≤ u i) :
    0 ≤ fracWind u S dt V i := (fracWind_bounds_of_nonneg hV hS hdt hu).1

lemma fracWind_nonpos {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ}
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) (hu : u i < 0) :
    fracWind u S dt V i ≤ 0 := (fracWind_bounds_of_neg hV hS hdt hu).1

lemma fracCourant_range_of_nonneg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ}
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) (hu : 0 ≤ u i) :
    0 ≤ fracCourant u S dt V i ∧ fracCourant u S dt V i < 1 := by
  have hb := fracWind_bounds_of_nonneg hV hS hdt hu
  have hSdt : 0 < S i * dt := mul_pos hS hdt
  have hVpos : 0 < V (i - intCourant u S dt V i) := hV.pos _
  rw [fracCourant_def, ite_eq_left hu]
  exact ⟨div_nonneg (mul_nonneg hb.1 hSdt.le) hVpos.le, (div_lt_one hVpos).mpr hb.2⟩

lemma fracCourant_range_of_neg {u S : ℤ → ℝ} {dt : ℝ} {V : ℤ → ℝ} {i : ℤ}
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) (hu : u i < 0) :
    -1 < fracCourant u S dt V i ∧ fracCourant u S dt V i ≤ 0 := by
  have hb := fracWind_bounds_of_neg hV hS hdt hu
  have hSdt : 0 < S i * dt := mul_pos hS hdt
  have hVpos : 0 < V (i + 1 - intCourant u S dt V i) := hV.pos _
  rw [fracCourant_def, ite_eq_right (not_le.mpr hu)]
  exact ⟨(lt_div_iff₀ hVpos).mpr (by linarith),
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hb.1 hSdt.le) hVpos.le⟩

lemma uniform_courant_decomposition (u : ℤ → ℝ) {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    (i : ℤ) :
    let V : ℤ → ℝ := fun _ ↦ dx
    let S : ℤ → ℝ := fun _ ↦ 1
    (intCourant u S dt V i : ℝ) + fracCourant u S dt V i =
      NumericalAnalysis.courantNumber (u i) dt dx := by
  intro V S
  by_cases hu : 0 ≤ u i
  · have hN : (intCourant u S dt V i).natAbs = sweptCellsPos (|u i| * S i * dt) V i :=
      intCourant_natAbs_of_nonneg hu
    have hcInt : (intCourant u S dt V i : ℝ) = (sweptCellsPos (|u i| * S i * dt) V i : ℝ) := by
      simp [intCourant_def, hu]
    have hsum : ∑ j ∈ Finset.range (intCourant u S dt V i).natAbs, V (i - (j : ℤ)) =
        ((intCourant u S dt V i).natAbs : ℝ) * dx := by
      simp [V, Finset.sum_const, nsmul_eq_mul]
    rw [fracCourant_def, ite_eq_left hu, fracWind_def, ite_eq_left hu, hsum, hN]
    simp only [S, V, one_mul] at hcInt ⊢
    rw [hcInt, NumericalAnalysis.courantNumber_apply]; field_simp [hdx.ne', hdt.ne']; ring
  · have hu' : u i < 0 := not_le.mp hu
    have hN : (intCourant u S dt V i).natAbs = sweptCellsNeg (|u i| * S i * dt) V i :=
      intCourant_natAbs_of_neg hu'
    have hcInt : (intCourant u S dt V i : ℝ) = -(sweptCellsNeg (|u i| * S i * dt) V i : ℝ) := by
      simp [intCourant_def, hu]
    have hsum : ∑ j ∈ Finset.range (intCourant u S dt V i).natAbs, V (i + 1 + (j : ℤ)) =
        ((intCourant u S dt V i).natAbs : ℝ) * dx := by
      simp [V, Finset.sum_const, nsmul_eq_mul]
    rw [fracCourant_def, ite_eq_right hu, fracWind_def, ite_eq_right hu, hsum, hN]
    simp only [S, V, one_mul] at hcInt ⊢
    rw [hcInt, NumericalAnalysis.courantNumber_apply]; field_simp [hdx.ne', hdt.ne']; ring

lemma intCourant_scale {K : ℝ} (hK : 0 < K) (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    intCourant (fun k ↦ K * u k) S dt (fun k ↦ K * V k) i = intCourant u S dt V i := by
  have hu_iff : 0 ≤ K * u i ↔ 0 ≤ u i := mul_nonneg_iff_of_pos_left hK
  have habs : |K * u i| * S i * dt = K * (|u i| * S i * dt) := by
    rw [abs_mul, abs_of_pos hK]; ring
  have hsetPos :
      {N : ℕ | (∑ j ∈ Finset.range N, K * V (i - (j : ℤ))) ≤ |K * u i| * S i * dt} =
        {N : ℕ | (∑ j ∈ Finset.range N, V (i - (j : ℤ))) ≤ |u i| * S i * dt} := by
    ext N; simp only [Set.mem_ofPred_eq, ← Finset.mul_sum, habs]; exact mul_le_mul_iff_right₀ hK
  have hsetNeg :
      {N : ℕ | (∑ j ∈ Finset.range N, K * V (i + 1 + (j : ℤ))) ≤ |K * u i| * S i * dt} =
        {N : ℕ | (∑ j ∈ Finset.range N, V (i + 1 + (j : ℤ))) ≤ |u i| * S i * dt} := by
    ext N; simp only [Set.mem_ofPred_eq, ← Finset.mul_sum, habs]; exact mul_le_mul_iff_right₀ hK
  simp only [intCourant_def, hu_iff, sweptCellsPos, sweptCellsNeg, hsetPos, hsetNeg]

lemma fracWind_scale {K : ℝ} (hK : 0 < K) (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    fracWind (fun k ↦ K * u k) S dt (fun k ↦ K * V k) i = K * fracWind u S dt V i := by
  have hInt : intCourant (fun k ↦ K * u k) S dt (fun k ↦ K * V k) i = intCourant u S dt V i :=
    intCourant_scale hK u S dt V i
  rw [fracWind_def, fracWind_def, hInt]
  by_cases hu : 0 ≤ u i
  · have hKu : 0 ≤ K * u i := mul_nonneg hK.le hu
    rw [ite_eq_left hKu, ite_eq_left hu]; simp only [← Finset.mul_sum]; ring
  · have hKu : ¬ 0 ≤ K * u i := fun h ↦ hu (nonneg_of_mul_nonneg_right h hK)
    rw [ite_eq_right hKu, ite_eq_right hu]; simp only [← Finset.mul_sum]; ring

lemma fracCourant_scale {K : ℝ} (hK : 0 < K) (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    fracCourant (fun k ↦ K * u k) S dt (fun k ↦ K * V k) i = fracCourant u S dt V i := by
  have hInt := intCourant_scale hK u S dt V i
  have hfw := fracWind_scale hK u S dt V i
  rw [fracCourant_def, fracCourant_def, hInt, hfw]
  by_cases hu : 0 ≤ u i
  · rw [ite_eq_left (mul_nonneg hK.le hu), ite_eq_left hu]; field_simp [hK.ne']
  · have hKu : ¬ 0 ≤ K * u i := fun h ↦ hu (nonneg_of_mul_nonneg_right h hK)
    rw [ite_eq_right hKu, ite_eq_right hu]; field_simp [hK.ne']

lemma intCourant_shift {u S V : ℤ → ℝ} {dt : ℝ} (d i : ℤ) :
    intCourant (fun k ↦ u (k + d)) (fun k ↦ S (k + d)) dt (fun k ↦ V (k + d)) i =
      intCourant u S dt V (i + d) := by
  have hpos : ∀ j : ℤ, i - j + d = (i + d) - j := fun j ↦ by ring
  have hneg : ∀ j : ℤ, i + 1 + j + d = (i + d) + 1 + j := fun j ↦ by ring
  simp only [intCourant_def, sweptCellsPos_def, sweptCellsNeg_def, hpos, hneg]

lemma fracWind_shift {u S V : ℤ → ℝ} {dt : ℝ} (d i : ℤ) :
    fracWind (fun k ↦ u (k + d)) (fun k ↦ S (k + d)) dt (fun k ↦ V (k + d)) i =
      fracWind u S dt V (i + d) := by
  have hInt := intCourant_shift (u := u) (S := S) (V := V) (dt := dt) d i
  have hpos : ∀ j : ℤ, i - j + d = (i + d) - j := fun j ↦ by ring
  have hneg : ∀ j : ℤ, i + 1 + j + d = (i + d) + 1 + j := fun j ↦ by ring
  simp only [fracWind_def, hInt, hpos, hneg]

lemma fracCourant_shift {u S V : ℤ → ℝ} {dt : ℝ} (d i : ℤ) :
    fracCourant (fun k ↦ u (k + d)) (fun k ↦ S (k + d)) dt (fun k ↦ V (k + d)) i =
      fracCourant u S dt V (i + d) := by
  have hInt := intCourant_shift (u := u) (S := S) (V := V) (dt := dt) d i
  have hfw := fracWind_shift (u := u) (S := S) (V := V) (dt := dt) d i
  have hpos : i - intCourant u S dt V (i + d) + d =
      (i + d) - intCourant u S dt V (i + d) := by ring
  have hneg : i + 1 - intCourant u S dt V (i + d) + d =
      (i + d) + 1 - intCourant u S dt V (i + d) := by ring
  simp only [fracCourant_def, hInt, hfw, hpos, hneg]

end DeparturePoints

/-! ## 3. Appendix A: PPM Subgrid Reconstruction & Strict Monotonic Limiter -/
section AppendixAPPM

/-- Quadratic polynomial `\mathcal{Q}(\xi) = a_0 + a_1 \xi + a_2 \xi^2` representing a subgrid
reconstruction on the reference cell `\xi \in [0, 1]`. -/
@[ext]
structure QuadPoly where
  /-- Constant term (left-edge value at `ξ = 0`). -/
  a0 : ℝ
  /-- Linear coefficient in `ξ`. -/
  a1 : ℝ
  /-- Quadratic coefficient in `ξ^2`. -/
  a2 : ℝ

/-- Evaluate a quadratic subgrid polynomial at reference coordinate `ξ`. -/
noncomputable def QuadPoly.eval (P : QuadPoly) (ξ : ℝ) : ℝ :=
  P.a0 + P.a1 * ξ + P.a2 * ξ ^ 2

@[simp, grind =]
lemma QuadPoly.eval_def (P : QuadPoly) (ξ : ℝ) :
    P.eval ξ = P.a0 + P.a1 * ξ + P.a2 * ξ ^ 2 := rfl

@[grind =]
lemma QuadPoly.eval_zero (P : QuadPoly) : P.eval 0 = P.a0 := by simp [QuadPoly.eval_def]

@[grind =]
lemma QuadPoly.eval_one (P : QuadPoly) : P.eval 1 = P.a0 + P.a1 + P.a2 := by
  simp [QuadPoly.eval_def]

@[grind =]
lemma QuadPoly.eval_const (K ξ : ℝ) : (QuadPoly.mk K 0 0).eval ξ = K := by
  simp [QuadPoly.eval_def]

lemma QuadPoly.integral_interval (P : QuadPoly) (a b : ℝ) :
    ∫ ξ in a..b, P.eval ξ =
      P.a0 * (b - a) + P.a1 * (b ^ 2 - a ^ 2) / 2 + P.a2 * (b ^ 3 - a ^ 3) / 3 := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ P.a0) volume a b := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun ξ : ℝ ↦ P.a1 * ξ) volume a b :=
    (intervalIntegral.intervalIntegrable_id).const_mul P.a1
  have h2 : IntervalIntegrable (fun ξ : ℝ ↦ P.a2 * ξ ^ 2) volume a b :=
    (intervalIntegral.intervalIntegrable_pow 2).const_mul P.a2
  have heq : (fun ξ : ℝ ↦ P.eval ξ) = fun ξ ↦ (P.a0 + P.a1 * ξ) + P.a2 * ξ ^ 2 := by
    ext ξ; simp [QuadPoly.eval_def]
  rw [heq, intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num; ring

lemma QuadPoly.integral_unit (P : QuadPoly) :
    ∫ ξ in (0 : ℝ)..1, P.eval ξ = P.a0 + P.a1 / 2 + P.a2 / 3 := by
  rw [P.integral_interval]; ring

lemma QuadPoly.integral_right_tail (P : QuadPoly) (c : ℝ) :
    ∫ ξ in (1 - c)..1, P.eval ξ =
      c * (P.a0 + P.a1 * (2 - c) / 2 + P.a2 * (3 - 3 * c + c ^ 2) / 3) := by
  rw [P.integral_interval]; ring

lemma QuadPoly.integral_left_head (P : QuadPoly) (c : ℝ) :
    ∫ ξ in (0 : ℝ)..c, P.eval ξ = c * (P.a0 + P.a1 * c / 2 + P.a2 * c ^ 2 / 3) := by
  rw [P.integral_interval]; ring

/-- Quadratic PPM polynomial determined by left edge `q0`, cell average `qi`, and right edge
`q1`. -/
noncomputable def ppmQuadOfEdges (q0 qi q1 : ℝ) : QuadPoly :=
  ⟨q0, -4 * q0 - 2 * q1 + 6 * qi, 3 * q0 + 3 * q1 - 6 * qi⟩

@[simp, grind =]
lemma ppmQuadOfEdges_def (q0 qi q1 : ℝ) :
    ppmQuadOfEdges q0 qi q1 =
      ⟨q0, -4 * q0 - 2 * q1 + 6 * qi, 3 * q0 + 3 * q1 - 6 * qi⟩ := rfl

lemma ppmQuadOfEdges_eval_zero (q0 qi q1 : ℝ) : (ppmQuadOfEdges q0 qi q1).eval 0 = q0 := by
  simp [ppmQuadOfEdges_def]

lemma ppmQuadOfEdges_eval_one (q0 qi q1 : ℝ) : (ppmQuadOfEdges q0 qi q1).eval 1 = q1 := by
  simp only [ppmQuadOfEdges_def, QuadPoly.eval_def]; ring

lemma ppmQuadOfEdges_integral_unit (q0 qi q1 : ℝ) :
    ∫ ξ in (0 : ℝ)..1, (ppmQuadOfEdges q0 qi q1).eval ξ = qi := by
  rw [QuadPoly.integral_unit, ppmQuadOfEdges_def]; ring

lemma ppmQuadOfEdges_const (K : ℝ) : ppmQuadOfEdges K K K = ⟨K, 0, 0⟩ := by
  ext <;> simp [ppmQuadOfEdges_def] <;> ring

lemma ppmQuadOfEdges_linear (a b q0₁ q0₂ qi₁ qi₂ q1₁ q1₂ : ℝ) :
    ppmQuadOfEdges (a * q0₁ + b * q0₂) (a * qi₁ + b * qi₂) (a * q1₁ + b * q1₂) =
      ⟨a * (ppmQuadOfEdges q0₁ qi₁ q1₁).a0 + b * (ppmQuadOfEdges q0₂ qi₂ q1₂).a0,
       a * (ppmQuadOfEdges q0₁ qi₁ q1₁).a1 + b * (ppmQuadOfEdges q0₂ qi₂ q1₂).a1,
       a * (ppmQuadOfEdges q0₁ qi₁ q1₁).a2 + b * (ppmQuadOfEdges q0₂ qi₂ q1₂).a2⟩ := by
  ext <;> simp [ppmQuadOfEdges_def] <;> ring

theorem ppmQuadOfEdges_unique {P : QuadPoly} {q0 qi q1 : ℝ}
    (h0 : P.eval 0 = q0) (h1 : P.eval 1 = q1) (havg : ∫ ξ in (0 : ℝ)..1, P.eval ξ = qi) :
    P = ppmQuadOfEdges q0 qi q1 := by
  rw [QuadPoly.eval_zero] at h0; rw [QuadPoly.eval_one] at h1; rw [QuadPoly.integral_unit] at havg
  ext <;> simp only [ppmQuadOfEdges_def] <;> linarith

/-- Uniform 4th-order facet interpolation
`q_{i+1/2} = (-q_{i-1} + 7 q_i + 7 q_{i+1} - q_{i+2}) / 12` at facet `i` separating cell `i`
and cell `i + 1`. -/
noncomputable def ppmFacetInterp4 (q : ℤ → ℝ) (i : ℤ) : ℝ :=
  (-q (i - 1) + 7 * q i + 7 * q (i + 1) - q (i + 2)) / 12

@[simp, grind =]
lemma ppmFacetInterp4_def (q : ℤ → ℝ) (i : ℤ) :
    ppmFacetInterp4 q i = (-q (i - 1) + 7 * q i + 7 * q (i + 1) - q (i + 2)) / 12 := rfl

lemma ppmFacetInterp4_const (K : ℝ) (i : ℤ) : ppmFacetInterp4 (fun _ ↦ K) i = K := by
  simp only [ppmFacetInterp4_def]; ring

lemma ppmFacetInterp4_linear (a b : ℝ) (q1 q2 : ℤ → ℝ) (i : ℤ) :
    ppmFacetInterp4 (fun k ↦ a * q1 k + b * q2 k) i =
      a * ppmFacetInterp4 q1 i + b * ppmFacetInterp4 q2 i := by
  simp only [ppmFacetInterp4_def]; ring

lemma ppmFacetInterp4_shift (q : ℤ → ℝ) (d i : ℤ) :
    ppmFacetInterp4 (fun k ↦ q (k + d)) i = ppmFacetInterp4 q (i + d) := by
  simp only [ppmFacetInterp4_def]
  have h1 : i - 1 + d = i + d - 1 := by ring
  have h2 : i + 1 + d = i + d + 1 := by ring
  have h3 : i + 2 + d = i + d + 2 := by ring
  rw [h1, h2, h3]

lemma cubic_cell_average (c0 c1 c2 c3 dx : ℝ) (hdx : dx ≠ 0) (k : ℤ) :
    (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx),
      c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) / dx =
      c0 + c1 * (((k : ℝ) + 1 / 2) * dx) +
        c2 * (((k : ℝ) ^ 2 + (k : ℝ) + 1 / 3) * dx ^ 2) +
        c3 * (((k : ℝ) ^ 3 + 3 / 2 * (k : ℝ) ^ 2 + (k : ℝ) + 1 / 4) * dx ^ 3) := by
  let a := (k : ℝ) * dx; let b := ((k : ℝ) + 1) * dx
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume a b := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun x : ℝ ↦ c1 * x) volume a b :=
    (intervalIntegral.intervalIntegrable_id).const_mul c1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ c2 * x ^ 2) volume a b :=
    (intervalIntegral.intervalIntegrable_pow 2).const_mul c2
  have h3 : IntervalIntegrable (fun x : ℝ ↦ c3 * x ^ 3) volume a b :=
    (intervalIntegral.intervalIntegrable_pow 3).const_mul c3
  have hfn : (fun x : ℝ ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) =
      fun x ↦ ((c0 + c1 * x) + c2 * x ^ 2) + c3 * x ^ 3 := by ext x; ring
  change (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) / dx = _
  rw [hfn, intervalIntegral.integral_add ((h0.add h1).add h2) h3,
    intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  norm_num; dsimp only [a, b]; field_simp [hdx]; ring

/-- Fourth-order accuracy of `ppmFacetInterp4`: exact reproduction at facet `x_{i+1/2} = (i + 1) dx`
for cell averages of any cubic polynomial. -/
theorem ppmFacetInterp4_exact_cubic (c0 c1 c2 c3 dx : ℝ) (hdx : dx ≠ 0) (i : ℤ) :
    let p : ℝ → ℝ := fun x ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3
    let qBar : ℤ → ℝ := fun k ↦ (∫ x in ((k : ℝ) * dx)..(((k : ℝ) + 1) * dx), p x) / dx
    ppmFacetInterp4 qBar i = p (((i : ℝ) + 1) * dx) := by
  intro p qBar
  have hq : ∀ k : ℤ, qBar k = _ := fun k ↦ cubic_cell_average c0 c1 c2 c3 dx hdx k
  rw [ppmFacetInterp4_def, hq (i - 1), hq i, hq (i + 1), hq (i + 2)]
  push_cast; dsimp only [p]; ring

/-- Unlimited PPM subgrid polynomial for cell `i`, using `ppmFacetInterp4 q (i - 1)` as left edge
and `ppmFacetInterp4 q i` as right edge. -/
noncomputable def ppmUnlimitedSubgrid (q : ℤ → ℝ) (i : ℤ) : QuadPoly :=
  ppmQuadOfEdges (ppmFacetInterp4 q (i - 1)) (q i) (ppmFacetInterp4 q i)

@[simp, grind =]
lemma ppmUnlimitedSubgrid_def (q : ℤ → ℝ) (i : ℤ) :
    ppmUnlimitedSubgrid q i =
      ppmQuadOfEdges (ppmFacetInterp4 q (i - 1)) (q i) (ppmFacetInterp4 q i) := rfl

lemma ppmUnlimitedSubgrid_const (K : ℝ) (i : ℤ) :
    ppmUnlimitedSubgrid (fun _ ↦ K) i = ⟨K, 0, 0⟩ := by
  rw [ppmUnlimitedSubgrid_def, ppmFacetInterp4_const, ppmFacetInterp4_const, ppmQuadOfEdges_const]

lemma ppmUnlimitedSubgrid_integral_unit (q : ℤ → ℝ) (i : ℤ) :
    ∫ ξ in (0 : ℝ)..1, (ppmUnlimitedSubgrid q i).eval ξ = q i := by
  rw [ppmUnlimitedSubgrid_def, ppmQuadOfEdges_integral_unit]

lemma ppmUnlimitedSubgrid_shift (q : ℤ → ℝ) (d i : ℤ) :
    ppmUnlimitedSubgrid (fun k ↦ q (k + d)) i = ppmUnlimitedSubgrid q (i + d) := by
  simp only [ppmUnlimitedSubgrid_def, ppmFacetInterp4_shift]
  have h : i - 1 + d = i + d - 1 := by ring
  rw [h]

/-- Clamp a facet value `x` to the closed interval `[min a b, max a b]` spanned by neighboring cell
averages `a` and `b`. -/
noncomputable def clampBetween (a b x : ℝ) : ℝ := min (max a b) (max x (min a b))

@[simp, grind =]
lemma clampBetween_def (a b x : ℝ) : clampBetween a b x = min (max a b) (max x (min a b)) := rfl

lemma clampBetween_mem_Icc (a b x : ℝ) :
    min a b ≤ clampBetween a b x ∧ clampBetween a b x ≤ max a b := by
  rw [clampBetween_def]; exact ⟨le_min min_le_max (le_max_right _ _), min_le_left _ _⟩

lemma clampBetween_eq_self_of_mem_Icc {a b x : ℝ} (h1 : min a b ≤ x) (h2 : x ≤ max a b) :
    clampBetween a b x = x := by rw [clampBetween_def, max_eq_left h1, min_eq_right h2]

lemma clampBetween_self (a x : ℝ) : clampBetween a a x = a := by simp [clampBetween_def]

lemma clampBetween_eq_if_mul_neg (a b x : ℝ) :
    (if (x - a) * (b - x) < 0 then clampBetween a b x else x) = clampBetween a b x := by
  split_ifs with h
  · rfl
  · have hge : 0 ≤ (x - a) * (b - x) := not_lt.mp h
    have hmem : min a b ≤ x ∧ x ≤ max a b := by
      rcases le_total a b with hab | hba
      · by_cases hxa : a ≤ x
        · have hxb : x ≤ b := by
            by_contra hlt; have hxlt : b < x := not_le.mp hlt
            rcases eq_or_lt_of_le hxa with rfl | _ <;> nlinarith
          exact ⟨by simpa [min_eq_left hab], by simpa [max_eq_right hab]⟩
        · have : x < a := not_le.mp hxa; nlinarith
      · by_cases hxb : b ≤ x
        · have hxa : x ≤ a := by
            by_contra hlt; have hxlt : a < x := not_le.mp hlt
            rcases eq_or_lt_of_le hxb with rfl | _ <;> nlinarith
          exact ⟨by simpa [min_eq_right hba], by simpa [max_eq_left hba]⟩
        · have : x < b := not_le.mp hxb; nlinarith
    exact (clampBetween_eq_self_of_mem_Icc hmem.1 hmem.2).symm

/-- Stationary point `\tau = (2 q_0 + q_1 - 3 q_i) / (3 q_0 + 3 q_1 - 6 q_i)` of the PPM
quadratic determined by `(q0, qi, q1)`. -/
noncomputable def ppmStationaryPoint (q0 qi q1 : ℝ) : ℝ :=
  (2 * q0 + q1 - 3 * qi) / (3 * q0 + 3 * q1 - 6 * qi)

@[simp, grind =]
lemma ppmStationaryPoint_def (q0 qi q1 : ℝ) :
    ppmStationaryPoint q0 qi q1 = (2 * q0 + q1 - 3 * qi) / (3 * q0 + 3 * q1 - 6 * qi) := rfl

lemma ppmStationaryPoint_eq_coeff_ratio (q0 qi q1 : ℝ) :
    ppmStationaryPoint q0 qi q1 =
      -(ppmQuadOfEdges q0 qi q1).a1 / (2 * (ppmQuadOfEdges q0 qi q1).a2) := by
  simp only [ppmStationaryPoint_def, ppmQuadOfEdges_def]
  have hnum : -(-4 * q0 - 2 * q1 + 6 * qi) = 2 * (2 * q0 + q1 - 3 * qi) := by ring
  have hden : 2 * (3 * q0 + 3 * q1 - 6 * qi) = 2 * (3 * q0 + 3 * q1 - 6 * qi) := rfl
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

lemma ppmStationaryPoint_const (K : ℝ) : ppmStationaryPoint K K K = 0 := by
  have h : 3 * K + 3 * K - 6 * K = 0 := by ring
  have h2 : 2 * K + K - 3 * K = 0 := by ring
  rw [ppmStationaryPoint_def, h, h2, zero_div]

/-- Monotonically limited quadratic PPM polynomial given edge values `q0, q1` and cell average `qi`.
Reverts to the constant polynomial `qi` whenever the parabola's stationary point lies strictly
inside `(0, 1)`. -/
noncomputable def ppmLimitedQuadOfEdges (q0 qi q1 : ℝ) : QuadPoly :=
  let τ := ppmStationaryPoint q0 qi q1
  if 0 < τ * (1 - τ) then ⟨qi, 0, 0⟩ else ppmQuadOfEdges q0 qi q1

@[simp, grind =]
lemma ppmLimitedQuadOfEdges_def (q0 qi q1 : ℝ) :
    ppmLimitedQuadOfEdges q0 qi q1 =
      let τ := ppmStationaryPoint q0 qi q1
      if 0 < τ * (1 - τ) then ⟨qi, 0, 0⟩ else ppmQuadOfEdges q0 qi q1 := rfl

lemma ppmLimitedQuadOfEdges_const (K : ℝ) : ppmLimitedQuadOfEdges K K K = ⟨K, 0, 0⟩ := by
  rw [ppmLimitedQuadOfEdges_def]; dsimp only
  rw [ppmStationaryPoint_const, zero_mul, ite_eq_right (by norm_num), ppmQuadOfEdges_const]

lemma ppmLimitedQuadOfEdges_integral_unit (q0 qi q1 : ℝ) :
    ∫ ξ in (0 : ℝ)..1, (ppmLimitedQuadOfEdges q0 qi q1).eval ξ = qi := by
  rw [ppmLimitedQuadOfEdges_def]; dsimp only
  split_ifs
  · rw [QuadPoly.integral_unit]; simp
  · exact ppmQuadOfEdges_integral_unit q0 qi q1

/-- Strict monotonic PPM subgrid polynomial for cell `i`: clamps both edge interpolants into the
range of the adjacent cell averages and applies `ppmLimitedQuadOfEdges`. -/
noncomputable def ppmLimitedSubgrid (q : ℤ → ℝ) (i : ℤ) : QuadPoly :=
  let q0c := clampBetween (q (i - 1)) (q i) (ppmFacetInterp4 q (i - 1))
  let q1c := clampBetween (q (i + 1)) (q i) (ppmFacetInterp4 q i)
  ppmLimitedQuadOfEdges q0c (q i) q1c

@[simp, grind =]
lemma ppmLimitedSubgrid_def (q : ℤ → ℝ) (i : ℤ) :
    ppmLimitedSubgrid q i =
      let q0c := clampBetween (q (i - 1)) (q i) (ppmFacetInterp4 q (i - 1))
      let q1c := clampBetween (q (i + 1)) (q i) (ppmFacetInterp4 q i)
      ppmLimitedQuadOfEdges q0c (q i) q1c := rfl

lemma ppmLimitedSubgrid_const (K : ℝ) (i : ℤ) :
    ppmLimitedSubgrid (fun _ ↦ K) i = ⟨K, 0, 0⟩ := by
  simp only [ppmLimitedSubgrid_def, ppmFacetInterp4_const, clampBetween_self,
    ppmLimitedQuadOfEdges_const]

lemma ppmLimitedSubgrid_integral_unit (q : ℤ → ℝ) (i : ℤ) :
    ∫ ξ in (0 : ℝ)..1, (ppmLimitedSubgrid q i).eval ξ = q i := by
  rw [ppmLimitedSubgrid_def, ppmLimitedQuadOfEdges_integral_unit]

lemma ppmLimitedSubgrid_shift (q : ℤ → ℝ) (d i : ℤ) :
    ppmLimitedSubgrid (fun k ↦ q (k + d)) i = ppmLimitedSubgrid q (i + d) := by
  simp only [ppmLimitedSubgrid_def, ppmFacetInterp4_shift]
  have h1 : i - 1 + d = i + d - 1 := by ring
  have h2 : i + 1 + d = i + d + 1 := by ring
  rw [h1, h2]

private lemma ppmLimitedQuadOfEdges_eval_mem_Icc {q0 qi q1 ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    min q0 q1 ≤ (ppmLimitedQuadOfEdges q0 qi q1).eval ξ ∧
      (ppmLimitedQuadOfEdges q0 qi q1).eval ξ ≤ max q0 q1 ∨
        (ppmLimitedQuadOfEdges q0 qi q1).eval ξ = qi := by
  rw [ppmLimitedQuadOfEdges_def]; dsimp only
  set τ := ppmStationaryPoint q0 qi q1
  split_ifs with hτ
  · right; simp
  · left
    have hτ_le : τ * (1 - τ) ≤ 0 := not_lt.mp hτ
    set P := ppmQuadOfEdges q0 qi q1
    by_cases ha2 : P.a2 = 0
    · have hqi : qi = (q0 + q1) / 2 := by
        have hsum : 3 * q0 + 3 * q1 - 6 * qi = 0 := by simpa [P, ppmQuadOfEdges_def] using ha2
        linarith
      have hlin : P.eval ξ = (1 - ξ) * q0 + ξ * q1 := by
        simp only [QuadPoly.eval_def, P, ppmQuadOfEdges_def, hqi]; ring
      rw [hlin]
      exact ⟨by nlinarith [min_le_left q0 q1, min_le_right q0 q1],
        by nlinarith [le_max_left q0 q1, le_max_right q0 q1]⟩
    · have ha1 : P.a1 = -2 * P.a2 * τ := by
        have hτ_eq : τ = -P.a1 / (2 * P.a2) := ppmStationaryPoint_eq_coeff_ratio q0 qi q1
        field_simp [ha2] at hτ_eq; linarith
      have hleft : P.eval ξ - q0 = ξ * (2 * P.a2 * (ξ / 2 - τ)) := by
        calc P.eval ξ - q0 = ξ * (P.a1 + P.a2 * ξ) := by
              simp [QuadPoly.eval_def, P, ppmQuadOfEdges_def]; ring
          _ = ξ * (2 * P.a2 * (ξ / 2 - τ)) := by rw [ha1]; ring
      have hright : q1 - P.eval ξ = (1 - ξ) * (2 * P.a2 * ((1 + ξ) / 2 - τ)) := by
        calc q1 - P.eval ξ = P.eval 1 - P.eval ξ := by rw [ppmQuadOfEdges_eval_one q0 qi q1]
          _ = (1 - ξ) * (P.a1 + P.a2 * (1 + ξ)) := by simp [QuadPoly.eval_def]; ring
          _ = (1 - ξ) * (2 * P.a2 * ((1 + ξ) / 2 - τ)) := by rw [ha1]; ring
      have hτ_cases : τ ≤ 0 ∨ 1 ≤ τ := by
        by_contra hnot; push Not at hnot
        linarith [mul_pos hnot.1 (sub_pos.mpr hnot.2)]
      have hmid_sign : 0 ≤ (ξ / 2 - τ) * ((1 + ξ) / 2 - τ) := by
        rcases hτ_cases with hτ0 | hτ1
        · exact mul_nonneg (by linarith) (by linarith)
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hprod : 0 ≤ (P.eval ξ - q0) * (q1 - P.eval ξ) := by
        rw [hleft, hright]
        have heq : ξ * (2 * P.a2 * (ξ / 2 - τ)) * ((1 - ξ) * (2 * P.a2 * ((1 + ξ) / 2 - τ))) =
            (ξ * (1 - ξ)) * ((2 * P.a2) ^ 2 * ((ξ / 2 - τ) * ((1 + ξ) / 2 - τ))) := by ring
        rw [heq]
        exact mul_nonneg (mul_nonneg hξ0 (sub_nonneg.mpr hξ1)) (mul_nonneg (sq_nonneg _) hmid_sign)
      rcases le_total q0 q1 with h01 | h10
      · have hmem : q0 ≤ P.eval ξ ∧ P.eval ξ ≤ q1 := by
          by_contra hnot
          rcases lt_or_ge (P.eval ξ) q0 with hlt | hge
          · nlinarith
          · have hgt : q1 < P.eval ξ := by by_contra hle; exact hnot ⟨hge, not_lt.mp hle⟩
            nlinarith
        exact ⟨by simpa [min_eq_left h01] using hmem.1, by simpa [max_eq_right h01] using hmem.2⟩
      · have hmem : q1 ≤ P.eval ξ ∧ P.eval ξ ≤ q0 := by
          by_contra hnot
          rcases lt_or_ge (P.eval ξ) q1 with hlt | hge
          · nlinarith
          · have hgt : q0 < P.eval ξ := by by_contra hle; exact hnot ⟨hge, not_lt.mp hle⟩
            nlinarith
        exact ⟨by simpa [min_eq_right h10] using hmem.1, by simpa [max_eq_left h10] using hmem.2⟩

/-- Pointwise local monotonicity of the strict PPM limiter: on `[0, 1]`, the limited subgrid
polynomial remains bounded by the minimum and maximum of `{q_{i-1}, q_i, q_{i+1}}`. -/
theorem ppmLimitedSubgrid_eval_mem_Icc (q : ℤ → ℝ) (i : ℤ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    min (q (i - 1)) (min (q i) (q (i + 1))) ≤ (ppmLimitedSubgrid q i).eval ξ ∧
      (ppmLimitedSubgrid q i).eval ξ ≤ max (q (i - 1)) (max (q i) (q (i + 1))) := by
  rw [ppmLimitedSubgrid_def]; dsimp only
  set q0c := clampBetween (q (i - 1)) (q i) (ppmFacetInterp4 q (i - 1))
  set q1c := clampBetween (q (i + 1)) (q i) (ppmFacetInterp4 q i)
  set lo := min (q (i - 1)) (min (q i) (q (i + 1)))
  set hi := max (q (i - 1)) (max (q i) (q (i + 1)))
  have h0c := clampBetween_mem_Icc (q (i - 1)) (q i) (ppmFacetInterp4 q (i - 1))
  have h1c := clampBetween_mem_Icc (q (i + 1)) (q i) (ppmFacetInterp4 q i)
  have hlo0 : lo ≤ q0c := le_trans (min_le_min_left _ (min_le_left _ _)) h0c.1
  have hhi0 : q0c ≤ hi := le_trans h0c.2 (max_le_max_left _ (le_max_left _ _))
  have hlo1 : lo ≤ q1c :=
    le_trans (min_le_right _ _) (le_trans (by rw [min_comm]) h1c.1)
  have hhi1 : q1c ≤ hi :=
    le_trans h1c.2 (le_trans (by rw [max_comm]) (le_max_right (q (i - 1)) _))
  rcases ppmLimitedQuadOfEdges_eval_mem_Icc (q0 := q0c) (qi := q i) (q1 := q1c) hξ.1 hξ.2 with
    h | heq
  · exact ⟨le_trans (le_min hlo0 hlo1) h.1, le_trans h.2 (max_le hhi0 hhi1)⟩
  · rw [heq]; exact ⟨le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩

/-- Equivalent facet reconstruction `\mathcal{R}(q, c)` from edge values `q0, q1` and cell
average `qi` at fractional Courant number `c`, matching the integrated subgrid quadratic. -/
noncomputable def ppmFacetReconOfEdges (q0 qi q1 c : ℝ) : ℝ :=
  if 0 ≤ c then (1 - 2 * c + c ^ 2) * q1 + (3 * c - 2 * c ^ 2) * qi + (-c + c ^ 2) * q0
  else (c + c ^ 2) * q1 + (-3 * c - 2 * c ^ 2) * qi + (1 + 2 * c + c ^ 2) * q0

@[simp, grind =]
lemma ppmFacetReconOfEdges_def (q0 qi q1 c : ℝ) :
    ppmFacetReconOfEdges q0 qi q1 c =
      if 0 ≤ c then (1 - 2 * c + c ^ 2) * q1 + (3 * c - 2 * c ^ 2) * qi + (-c + c ^ 2) * q0
      else (c + c ^ 2) * q1 + (-3 * c - 2 * c ^ 2) * qi + (1 + 2 * c + c ^ 2) * q0 := rfl

lemma ppmFacetReconOfEdges_const (K c : ℝ) : ppmFacetReconOfEdges K K K c = K := by
  rw [ppmFacetReconOfEdges_def]; split_ifs <;> ring

lemma ppmFacetReconOfEdges_eq_integral (q0 qi q1 c : ℝ) :
    c * ppmFacetReconOfEdges q0 qi q1 c =
      if 0 ≤ c then ∫ ξ in (1 - c)..1, (ppmQuadOfEdges q0 qi q1).eval ξ
      else -∫ ξ in (0 : ℝ)..(-c), (ppmQuadOfEdges q0 qi q1).eval ξ := by
  rw [ppmFacetReconOfEdges_def]
  split_ifs
  · rw [QuadPoly.integral_right_tail, ppmQuadOfEdges_def]; ring
  · rw [QuadPoly.integral_left_head, ppmQuadOfEdges_def]; ring

/-- Unlimited PPM facet reconstruction `\mathcal{R}(q, c)` in the upwind cell. -/
noncomputable def ppmUnlimitedFacetRecon (q : ℤ → ℝ) (i : ℤ) (c : ℝ) : ℝ :=
  ppmFacetReconOfEdges (ppmFacetInterp4 q (i - 1)) (q i) (ppmFacetInterp4 q i) c

@[simp, grind =]
lemma ppmUnlimitedFacetRecon_def (q : ℤ → ℝ) (i : ℤ) (c : ℝ) :
    ppmUnlimitedFacetRecon q i c =
      ppmFacetReconOfEdges (ppmFacetInterp4 q (i - 1)) (q i) (ppmFacetInterp4 q i) c := rfl

lemma ppmUnlimitedFacetRecon_const (K : ℝ) (i : ℤ) (c : ℝ) :
    ppmUnlimitedFacetRecon (fun _ ↦ K) i c = K := by
  rw [ppmUnlimitedFacetRecon_def, ppmFacetInterp4_const, ppmFacetInterp4_const,
    ppmFacetReconOfEdges_const]

lemma ppmUnlimitedFacetRecon_eq_integral (q : ℤ → ℝ) (i : ℤ) (c : ℝ) :
    c * ppmUnlimitedFacetRecon q i c =
      if 0 ≤ c then ∫ ξ in (1 - c)..1, (ppmUnlimitedSubgrid q i).eval ξ
      else -∫ ξ in (0 : ℝ)..(-c), (ppmUnlimitedSubgrid q i).eval ξ := by
  rw [ppmUnlimitedFacetRecon_def, ppmUnlimitedSubgrid_def, ppmFacetReconOfEdges_eq_integral]

/-- Limited PPM facet reconstruction `\mathcal{R}(q, c)` with edge clamping and stationary-point
constant fallback. -/
noncomputable def ppmLimitedFacetRecon (q : ℤ → ℝ) (i : ℤ) (c : ℝ) : ℝ :=
  let q0c := clampBetween (q (i - 1)) (q i) (ppmFacetInterp4 q (i - 1))
  let q1c := clampBetween (q (i + 1)) (q i) (ppmFacetInterp4 q i)
  let τ := ppmStationaryPoint q0c (q i) q1c
  if 0 < τ * (1 - τ) then q i else ppmFacetReconOfEdges q0c (q i) q1c c

@[simp, grind =]
lemma ppmLimitedFacetRecon_def (q : ℤ → ℝ) (i : ℤ) (c : ℝ) :
    ppmLimitedFacetRecon q i c =
      let q0c := clampBetween (q (i - 1)) (q i) (ppmFacetInterp4 q (i - 1))
      let q1c := clampBetween (q (i + 1)) (q i) (ppmFacetInterp4 q i)
      let τ := ppmStationaryPoint q0c (q i) q1c
      if 0 < τ * (1 - τ) then q i else ppmFacetReconOfEdges q0c (q i) q1c c := rfl

lemma ppmLimitedFacetRecon_const (K : ℝ) (i : ℤ) (c : ℝ) :
    ppmLimitedFacetRecon (fun _ ↦ K) i c = K := by
  simp only [ppmLimitedFacetRecon_def, ppmFacetInterp4_const, clampBetween_self,
    ppmStationaryPoint_const, zero_mul, lt_self_iff_false, ↓reduceIte,
    ppmFacetReconOfEdges_const]

lemma ppmLimitedFacetRecon_eq_integral (q : ℤ → ℝ) (i : ℤ) (c : ℝ) :
    c * ppmLimitedFacetRecon q i c =
      if 0 ≤ c then ∫ ξ in (1 - c)..1, (ppmLimitedSubgrid q i).eval ξ
      else -∫ ξ in (0 : ℝ)..(-c), (ppmLimitedSubgrid q i).eval ξ := by
  rw [ppmLimitedFacetRecon_def, ppmLimitedSubgrid_def, ppmLimitedQuadOfEdges_def]; dsimp only
  by_cases hτ : 0 < ppmStationaryPoint (clampBetween (q (i - 1)) (q i)
      (ppmFacetInterp4 q (i - 1))) (q i) (clampBetween (q (i + 1)) (q i)
      (ppmFacetInterp4 q i)) * (1 - ppmStationaryPoint (clampBetween (q (i - 1)) (q i)
      (ppmFacetInterp4 q (i - 1))) (q i) (clampBetween (q (i + 1)) (q i) (ppmFacetInterp4 q i)))
  · rw [ite_eq_left hτ, ite_eq_left hτ]
    by_cases hc : 0 ≤ c
    · rw [ite_eq_left hc, QuadPoly.integral_right_tail]
      simp only; ring
    · rw [ite_eq_right hc, QuadPoly.integral_left_head]
      simp only; ring
  · rw [ite_eq_right hτ, ite_eq_right hτ]
    exact ppmFacetReconOfEdges_eq_integral _ _ _ c

end AppendixAPPM

/-! ## 4. 1D FFSL Flux Operator, Repaired Sign/Index & Consistency -/
section FFSLFlux

/-- Type of 1D subgrid reconstruction schemes mapping cell averages `q : ℤ → ℝ` and cell index
`i : ℤ` to a quadratic polynomial on `[0, 1]`. -/
abbrev SubgridScheme := (ℤ → ℝ) → ℤ → QuadPoly

/-- First-order piecewise constant (upwind) subgrid reconstruction. -/
noncomputable def upwindSubgrid : SubgridScheme := fun q i ↦ ⟨q i, 0, 0⟩

@[simp, grind =]
lemma upwindSubgrid_def (q : ℤ → ℝ) (i : ℤ) : upwindSubgrid q i = ⟨q i, 0, 0⟩ := rfl

/-- Constant preservation property for a subgrid reconstruction scheme. -/
def IsConstPreservingSubgrid (subgrid : SubgridScheme) : Prop :=
  ∀ (K : ℝ) (i : ℤ), subgrid (fun _ ↦ K) i = ⟨K, 0, 0⟩

@[simp, grind =]
lemma isConstPreservingSubgrid_def (subgrid : SubgridScheme) :
    IsConstPreservingSubgrid subgrid ↔ ∀ (K : ℝ) (i : ℤ), subgrid (fun _ ↦ K) i = ⟨K, 0, 0⟩ :=
  Iff.rfl

/-- Linearity of a subgrid reconstruction scheme with respect to cell averages. -/
def IsLinearSubgrid (subgrid : SubgridScheme) : Prop :=
  ∀ (a b : ℝ) (q1 q2 : ℤ → ℝ) (i : ℤ),
    subgrid (fun k ↦ a * q1 k + b * q2 k) i =
      ⟨a * (subgrid q1 i).a0 + b * (subgrid q2 i).a0,
       a * (subgrid q1 i).a1 + b * (subgrid q2 i).a1,
       a * (subgrid q1 i).a2 + b * (subgrid q2 i).a2⟩

@[simp, grind =]
lemma isLinearSubgrid_def (subgrid : SubgridScheme) :
    IsLinearSubgrid subgrid ↔
      ∀ (a b : ℝ) (q1 q2 : ℤ → ℝ) (i : ℤ),
        subgrid (fun k ↦ a * q1 k + b * q2 k) i =
          ⟨a * (subgrid q1 i).a0 + b * (subgrid q2 i).a0,
           a * (subgrid q1 i).a1 + b * (subgrid q2 i).a1,
           a * (subgrid q1 i).a2 + b * (subgrid q2 i).a2⟩ := Iff.rfl

/-- Exact cell-average conservation of a subgrid reconstruction scheme over `[0, 1]`. -/
def IsCellAvgSubgrid (subgrid : SubgridScheme) : Prop :=
  ∀ (q : ℤ → ℝ) (i : ℤ), ∫ ξ in (0 : ℝ)..1, (subgrid q i).eval ξ = q i

@[simp, grind =]
lemma isCellAvgSubgrid_def (subgrid : SubgridScheme) :
    IsCellAvgSubgrid subgrid ↔
      ∀ (q : ℤ → ℝ) (i : ℤ), ∫ ξ in (0 : ℝ)..1, (subgrid q i).eval ξ = q i := Iff.rfl

/-- Global range-boundedness (monotonicity / positivity preservation) of a subgrid reconstruction
scheme on `[0, 1]`. -/
def IsRangeBoundedSubgrid (subgrid : SubgridScheme) : Prop :=
  ∀ (q : ℤ → ℝ) (mMin mMax : ℝ), (∀ k : ℤ, mMin ≤ q k ∧ q k ≤ mMax) →
    ∀ (i : ℤ) (ξ : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 →
      mMin ≤ (subgrid q i).eval ξ ∧ (subgrid q i).eval ξ ≤ mMax

@[simp, grind =]
lemma isRangeBoundedSubgrid_def (subgrid : SubgridScheme) :
    IsRangeBoundedSubgrid subgrid ↔
      ∀ (q : ℤ → ℝ) (mMin mMax : ℝ), (∀ k : ℤ, mMin ≤ q k ∧ q k ≤ mMax) →
        ∀ (i : ℤ) (ξ : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 →
          mMin ≤ (subgrid q i).eval ξ ∧ (subgrid q i).eval ξ ≤ mMax := Iff.rfl

/-- Translation equivariance of a subgrid reconstruction scheme on 1D integer shifts. -/
def IsShiftEquivariantSubgrid (subgrid : SubgridScheme) : Prop :=
  ∀ (q : ℤ → ℝ) (d i : ℤ), subgrid (fun k ↦ q (k + d)) i = subgrid q (i + d)

@[simp, grind =]
lemma isShiftEquivariantSubgrid_def (subgrid : SubgridScheme) :
    IsShiftEquivariantSubgrid subgrid ↔
      ∀ (q : ℤ → ℝ) (d i : ℤ), subgrid (fun k ↦ q (k + d)) i = subgrid q (i + d) := Iff.rfl

lemma isConstPreservingSubgrid_upwind : IsConstPreservingSubgrid upwindSubgrid := fun _ _ ↦ rfl
lemma isLinearSubgrid_upwind : IsLinearSubgrid upwindSubgrid :=
  fun _ _ _ _ _ ↦ by ext <;> simp [upwindSubgrid_def]
lemma isCellAvgSubgrid_upwind : IsCellAvgSubgrid upwindSubgrid :=
  fun _ _ ↦ by simp [upwindSubgrid_def]
lemma isRangeBoundedSubgrid_upwind : IsRangeBoundedSubgrid upwindSubgrid :=
  fun q _ _ hq i _ _ ↦ by simpa [upwindSubgrid_def] using hq i
lemma isShiftEquivariantSubgrid_upwind : IsShiftEquivariantSubgrid upwindSubgrid := fun _ _ _ ↦ rfl
lemma isConstPreservingSubgrid_ppmUnlimited : IsConstPreservingSubgrid ppmUnlimitedSubgrid :=
  ppmUnlimitedSubgrid_const
lemma isLinearSubgrid_ppmUnlimited : IsLinearSubgrid ppmUnlimitedSubgrid := by
  intro a b q1 q2 i
  rw [ppmUnlimitedSubgrid_def, ppmFacetInterp4_linear, ppmFacetInterp4_linear,
    ppmQuadOfEdges_linear]
  simp only [ppmUnlimitedSubgrid_def]
lemma isCellAvgSubgrid_ppmUnlimited : IsCellAvgSubgrid ppmUnlimitedSubgrid :=
  ppmUnlimitedSubgrid_integral_unit
lemma isShiftEquivariantSubgrid_ppmUnlimited : IsShiftEquivariantSubgrid ppmUnlimitedSubgrid :=
  ppmUnlimitedSubgrid_shift
lemma isConstPreservingSubgrid_ppmLimited : IsConstPreservingSubgrid ppmLimitedSubgrid :=
  ppmLimitedSubgrid_const
lemma isCellAvgSubgrid_ppmLimited : IsCellAvgSubgrid ppmLimitedSubgrid :=
  ppmLimitedSubgrid_integral_unit
lemma isRangeBoundedSubgrid_ppmLimited : IsRangeBoundedSubgrid ppmLimitedSubgrid := by
  intro q mMin mMax hq i ξ hξ
  have hloc := ppmLimitedSubgrid_eval_mem_Icc q i hξ
  exact ⟨le_trans (le_min (hq _).1 (le_min (hq _).1 (hq _).1)) hloc.1,
    le_trans hloc.2 (max_le (hq _).2 (max_le (hq _).2 (hq _).2))⟩
lemma isShiftEquivariantSubgrid_ppmLimited : IsShiftEquivariantSubgrid ppmLimitedSubgrid :=
  ppmLimitedSubgrid_shift

/-- Repaired integer part of the 1D FFSL mass flux at facet `i`, carrying the upwind sign `-`
in the negative-velocity branch (`u i < 0`). -/
noncomputable def ffslIntFlux (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ u i then
    (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs, q (i - (j : ℤ)) * V (i - (j : ℤ))) /
      (S i * dt)
  else
    -(∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
      q (i + 1 + (j : ℤ)) * V (i + 1 + (j : ℤ))) / (S i * dt)

@[simp, grind =]
lemma ffslIntFlux_def (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslIntFlux q u S dt V i =
      if 0 ≤ u i then
        (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
          q (i - (j : ℤ)) * V (i - (j : ℤ))) / (S i * dt)
      else
        -(∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
          q (i + 1 + (j : ℤ)) * V (i + 1 + (j : ℤ))) / (S i * dt) := rfl

/-- Repaired fractional part of the 1D FFSL mass flux at facet `i`, integrating the subgrid
reconstruction over the departure cell (`i - cInt` for `u ≥ 0`, `i + 1 - cInt` for `u < 0`). -/
noncomputable def ffslFracFlux (subgrid : SubgridScheme) (q u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  let cInt := intCourant u S dt V i
  let cFrac := fracCourant u S dt V i
  if 0 ≤ u i then (V (i - cInt) / (S i * dt)) * ∫ ξ in (1 - cFrac)..1, (subgrid q (i - cInt)).eval ξ
  else -(V (i + 1 - cInt) / (S i * dt)) *
    ∫ ξ in (0 : ℝ)..(|cFrac|), (subgrid q (i + 1 - cInt)).eval ξ

@[simp, grind =]
lemma ffslFracFlux_def (subgrid : SubgridScheme) (q u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslFracFlux subgrid q u S dt V i =
      let cInt := intCourant u S dt V i
      let cFrac := fracCourant u S dt V i
      if 0 ≤ u i then
        (V (i - cInt) / (S i * dt)) * ∫ ξ in (1 - cFrac)..1, (subgrid q (i - cInt)).eval ξ
      else
        -(V (i + 1 - cInt) / (S i * dt)) *
          ∫ ξ in (0 : ℝ)..(|cFrac|), (subgrid q (i + 1 - cInt)).eval ξ := rfl

/-- Total 1D FFSL flux `\mathcal{F}^x(q, u, V)` at facet `i`: sum of integer and fractional
fluxes. -/
noncomputable def ffslFlux1D (subgrid : SubgridScheme) (q u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  ffslIntFlux q u S dt V i + ffslFracFlux subgrid q u S dt V i

@[simp, grind =]
lemma ffslFlux1D_def (subgrid : SubgridScheme) (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslFlux1D subgrid q u S dt V i =
      ffslIntFlux q u S dt V i + ffslFracFlux subgrid q u S dt V i := rfl

lemma ffslIntFlux_const (K : ℝ) (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslIntFlux (fun _ ↦ K) u S dt V i = K * (u i - fracWind u S dt V i) := by
  rw [ffslIntFlux_def, fracWind_def]
  split_ifs <;> simp only [← Finset.mul_sum] <;> ring

private lemma ffslFracFlux_eq_recon_helper (recon : (ℤ → ℝ) → ℤ → ℝ → ℝ)
    (subgrid : SubgridScheme)
    (hrecon : ∀ q j c, c * recon q j c =
      if 0 ≤ c then ∫ ξ in (1 - c)..1, (subgrid q j).eval ξ
      else -∫ ξ in (0 : ℝ)..(-c), (subgrid q j).eval ξ)
    (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) :
    ffslFracFlux subgrid q u S dt V i =
      fracWind u S dt V i *
        if 0 ≤ u i then recon q (i - intCourant u S dt V i) (fracCourant u S dt V i)
        else recon q (i + 1 - intCourant u S dt V i) (fracCourant u S dt V i) := by
  rw [ffslFracFlux_def]; dsimp only
  have hSdt : S i * dt ≠ 0 := (mul_pos hS hdt).ne'
  by_cases hu : 0 ≤ u i
  · rw [ite_eq_left hu, ite_eq_left hu]
    have hcFrac := fracCourant_range_of_nonneg hV hS hdt hu
    have hVne : V (i - intCourant u S dt V i) ≠ 0 := hV.ne_zero _
    have hmul : fracWind u S dt V i =
        fracCourant u S dt V i * V (i - intCourant u S dt V i) / (S i * dt) := by
      rw [fracCourant_def, ite_eq_left hu]; field_simp [hVne, hSdt]
    have hint := hrecon q (i - intCourant u S dt V i) (fracCourant u S dt V i)
    rw [ite_eq_left hcFrac.1] at hint
    rw [hmul, ← hint]; ring
  · have hu' : u i < 0 := not_le.mp hu
    rw [ite_eq_right hu, ite_eq_right hu]
    have hcFrac := fracCourant_range_of_neg hV hS hdt hu'
    have hVne : V (i + 1 - intCourant u S dt V i) ≠ 0 := hV.ne_zero _
    have hmul : fracWind u S dt V i =
        fracCourant u S dt V i * V (i + 1 - intCourant u S dt V i) / (S i * dt) := by
      rw [fracCourant_def, ite_eq_right hu]; field_simp [hVne, hSdt]
    have hint := hrecon q (i + 1 - intCourant u S dt V i) (fracCourant u S dt V i)
    rcases eq_or_lt_of_le hcFrac.2 with h0 | hcneg
    · have hfw0 : fracWind u S dt V i = 0 := by rw [hmul, h0]; ring
      rw [h0, hfw0]; simp
    · rw [ite_eq_right (not_le.mpr hcneg)] at hint
      rw [abs_of_neg hcneg, hmul]
      calc -(V (i + 1 - intCourant u S dt V i) / (S i * dt)) *
            ∫ ξ in (0 : ℝ)..(-fracCourant u S dt V i),
              (subgrid q (i + 1 - intCourant u S dt V i)).eval ξ =
          (V (i + 1 - intCourant u S dt V i) / (S i * dt)) *
            (-∫ ξ in (0 : ℝ)..(-fracCourant u S dt V i),
              (subgrid q (i + 1 - intCourant u S dt V i)).eval ξ) := by ring
        _ = (V (i + 1 - intCourant u S dt V i) / (S i * dt)) *
              (fracCourant u S dt V i *
                recon q (i + 1 - intCourant u S dt V i) (fracCourant u S dt V i)) := by rw [← hint]
        _ = fracCourant u S dt V i * V (i + 1 - intCourant u S dt V i) / (S i * dt) *
              recon q (i + 1 - intCourant u S dt V i) (fracCourant u S dt V i) := by ring

lemma ffslFracFlux_ppmUnlimited_eq_recon (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) :
    ffslFracFlux ppmUnlimitedSubgrid q u S dt V i =
      fracWind u S dt V i *
        if 0 ≤ u i then
          ppmUnlimitedFacetRecon q (i - intCourant u S dt V i) (fracCourant u S dt V i)
        else
          ppmUnlimitedFacetRecon q (i + 1 - intCourant u S dt V i) (fracCourant u S dt V i) :=
  ffslFracFlux_eq_recon_helper ppmUnlimitedFacetRecon ppmUnlimitedSubgrid
    ppmUnlimitedFacetRecon_eq_integral q u S dt V i hV hS hdt

lemma ffslFracFlux_ppmLimited_eq_recon (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) :
    ffslFracFlux ppmLimitedSubgrid q u S dt V i =
      fracWind u S dt V i *
        if 0 ≤ u i then
          ppmLimitedFacetRecon q (i - intCourant u S dt V i) (fracCourant u S dt V i)
        else
          ppmLimitedFacetRecon q (i + 1 - intCourant u S dt V i) (fracCourant u S dt V i) :=
  ffslFracFlux_eq_recon_helper ppmLimitedFacetRecon ppmLimitedSubgrid
    ppmLimitedFacetRecon_eq_integral q u S dt V i hV hS hdt

lemma ffslFracFlux_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) :
    ffslFracFlux subgrid (fun _ ↦ K) u S dt V i = K * fracWind u S dt V i := by
  rw [ffslFracFlux_def]; dsimp only
  have hSdt : S i * dt ≠ 0 := (mul_pos hS hdt).ne'
  by_cases hu : 0 ≤ u i
  · rw [ite_eq_left hu, hconst, intervalIntegral.integral_congr (g := fun _ ↦ K)
      (fun ξ _ ↦ QuadPoly.eval_const K ξ), intervalIntegral.integral_const, smul_eq_mul]
    rw [fracCourant_def, ite_eq_left hu]
    field_simp [hV.ne_zero _, hSdt]; ring
  · have hu' : u i < 0 := not_le.mp hu
    have hcFrac := fracCourant_range_of_neg hV hS hdt hu'
    rw [ite_eq_right hu, hconst, intervalIntegral.integral_congr (g := fun _ ↦ K)
      (fun ξ _ ↦ QuadPoly.eval_const K ξ), intervalIntegral.integral_const, smul_eq_mul,
      abs_of_nonpos hcFrac.2, fracCourant_def, ite_eq_right hu]
    field_simp [hV.ne_zero _, hSdt]; ring

/-- Constant preservation of the 1D FFSL flux operator: if `q ≡ K`, then `ffslFlux1D = K * u`
irrespective of the positive mesh weights `V`. -/
theorem ffslFlux1D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) :
    ffslFlux1D subgrid (fun _ ↦ K) u S dt V i = K * u i := by
  rw [ffslFlux1D_def, ffslIntFlux_const, ffslFracFlux_const hconst K u S dt V i hV hS hdt]; ring

lemma ffslFlux1D_zero {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ)
    (hV : IsUniformlyPositive V) (hS : 0 < S i) (hdt : 0 < dt) :
    ffslFlux1D subgrid (fun _ ↦ 0) u S dt V i = 0 := by
  simpa using ffslFlux1D_const hconst 0 u S dt V i hV hS hdt

lemma ffslIntFlux_linear (a b : ℝ) (q1 q2 u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslIntFlux (fun k ↦ a * q1 k + b * q2 k) u S dt V i =
      a * ffslIntFlux q1 u S dt V i + b * ffslIntFlux q2 u S dt V i := by
  rw [ffslIntFlux_def, ffslIntFlux_def, ffslIntFlux_def]
  split_ifs
  · have heq : ∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
        (a * q1 (i - (j : ℤ)) + b * q2 (i - (j : ℤ))) * V (i - (j : ℤ)) =
        a * (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
          q1 (i - (j : ℤ)) * V (i - (j : ℤ))) +
        b * (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
          q2 (i - (j : ℤ)) * V (i - (j : ℤ))) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [heq]; ring
  · have heq : ∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
        (a * q1 (i + 1 + (j : ℤ)) + b * q2 (i + 1 + (j : ℤ))) * V (i + 1 + (j : ℤ)) =
        a * (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
          q1 (i + 1 + (j : ℤ)) * V (i + 1 + (j : ℤ))) +
        b * (∑ j ∈ Finset.range (intCourant u S dt V i).natAbs,
          q2 (i + 1 + (j : ℤ)) * V (i + 1 + (j : ℤ))) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [heq]; ring

lemma ffslFracFlux_linear {subgrid : SubgridScheme} (hlin : IsLinearSubgrid subgrid)
    (a b : ℝ) (q1 q2 u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslFracFlux subgrid (fun k ↦ a * q1 k + b * q2 k) u S dt V i =
      a * ffslFracFlux subgrid q1 u S dt V i + b * ffslFracFlux subgrid q2 u S dt V i := by
  rw [ffslFracFlux_def, ffslFracFlux_def, ffslFracFlux_def]; dsimp only
  have hint_lin : ∀ (k : ℤ) (x y : ℝ),
      ∫ ξ in x..y, (subgrid (fun m ↦ a * q1 m + b * q2 m) (i + k)).eval ξ =
        a * (∫ ξ in x..y, (subgrid q1 (i + k)).eval ξ) +
          b * (∫ ξ in x..y, (subgrid q2 (i + k)).eval ξ) := by
    intro k x y
    have hpoly := hlin a b q1 q2 (i + k)
    have hev : (fun ξ : ℝ ↦ (subgrid (fun m ↦ a * q1 m + b * q2 m) (i + k)).eval ξ) =
        fun ξ ↦ a * (subgrid q1 (i + k)).eval ξ + b * (subgrid q2 (i + k)).eval ξ := by
      ext ξ; simp only [QuadPoly.eval_def, hpoly]; ring
    have hi : ∀ (q : ℤ → ℝ) (c : ℝ),
        IntervalIntegrable (fun ξ ↦ c * (subgrid q (i + k)).eval ξ) volume x y := by
      intro q c
      have hp : (fun ξ ↦ c * (subgrid q (i + k)).eval ξ) =
          fun ξ ↦ c * (((subgrid q (i + k)).a0 + (subgrid q (i + k)).a1 * ξ) +
            (subgrid q (i + k)).a2 * ξ ^ 2) := by ext ξ; simp [QuadPoly.eval_def]
      rw [hp]
      exact (((intervalIntegrable_const).add
        ((intervalIntegral.intervalIntegrable_id).const_mul _)).add
        ((intervalIntegral.intervalIntegrable_pow 2).const_mul _)).const_mul c
    rw [hev, intervalIntegral.integral_add (hi q1 a) (hi q2 b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  split_ifs
  · have hk := hint_lin (-intCourant u S dt V i) (1 - fracCourant u S dt V i) 1
    have hi : i + (-intCourant u S dt V i) = i - intCourant u S dt V i := by ring
    rw [hi] at hk; rw [hk]; ring
  · have hk := hint_lin (1 - intCourant u S dt V i) 0 |fracCourant u S dt V i|
    have hi : i + (1 - intCourant u S dt V i) = i + 1 - intCourant u S dt V i := by ring
    rw [hi] at hk; rw [hk]; ring

/-- Linearity of the 1D FFSL flux operator in its field argument `q` for linear subgrid schemes
(such as unlimited PPM or upwind). -/
theorem ffslFlux1D_linear {subgrid : SubgridScheme} (hlin : IsLinearSubgrid subgrid)
    (a b : ℝ) (q1 q2 u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslFlux1D subgrid (fun k ↦ a * q1 k + b * q2 k) u S dt V i =
      a * ffslFlux1D subgrid q1 u S dt V i + b * ffslFlux1D subgrid q2 u S dt V i := by
  rw [ffslFlux1D_def, ffslFlux1D_def, ffslFlux1D_def,
    ffslIntFlux_linear, ffslFracFlux_linear hlin]; ring

lemma ffslIntFlux_shift {q u S V : ℤ → ℝ} {dt : ℝ} (d i : ℤ) :
    ffslIntFlux (fun k ↦ q (k + d)) (fun k ↦ u (k + d)) (fun k ↦ S (k + d)) dt
      (fun k ↦ V (k + d)) i = ffslIntFlux q u S dt V (i + d) := by
  have hInt := intCourant_shift (u := u) (S := S) (V := V) (dt := dt) d i
  have hpos : ∀ j : ℤ, i - j + d = (i + d) - j := fun j ↦ by ring
  have hneg : ∀ j : ℤ, i + 1 + j + d = (i + d) + 1 + j := fun j ↦ by ring
  simp only [ffslIntFlux_def, hInt, hpos, hneg]

lemma ffslFracFlux_shift {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {q u S V : ℤ → ℝ} {dt : ℝ} (d i : ℤ) :
    ffslFracFlux subgrid (fun k ↦ q (k + d)) (fun k ↦ u (k + d)) (fun k ↦ S (k + d)) dt
      (fun k ↦ V (k + d)) i = ffslFracFlux subgrid q u S dt V (i + d) := by
  have hInt := intCourant_shift (u := u) (S := S) (V := V) (dt := dt) d i
  have hcFrac := fracCourant_shift (u := u) (S := S) (V := V) (dt := dt) d i
  have hpos : i - intCourant u S dt V (i + d) + d =
      (i + d) - intCourant u S dt V (i + d) := by ring
  have hneg : i + 1 - intCourant u S dt V (i + d) + d =
      (i + d) + 1 - intCourant u S dt V (i + d) := by ring
  have hsub1 : subgrid (fun k ↦ q (k + d)) (i - intCourant u S dt V (i + d)) =
      subgrid q (i + d - intCourant u S dt V (i + d)) := by rw [hsh q d _, hpos]
  have hsub2 : subgrid (fun k ↦ q (k + d)) (i + 1 - intCourant u S dt V (i + d)) =
      subgrid q (i + d + 1 - intCourant u S dt V (i + d)) := by rw [hsh q d _, hneg]
  simp only [ffslFracFlux_def, hInt, hcFrac, hpos, hneg, hsub1, hsub2]

lemma ffslFlux1D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {M : ℕ} {q u S V : ℤ → ℝ} {dt : ℝ}
    (hq : Function.Periodic q (M : ℤ)) (hu : Function.Periodic u (M : ℤ))
    (hS : Function.Periodic S (M : ℤ)) (hV : Function.Periodic V (M : ℤ)) :
    Function.Periodic (ffslFlux1D subgrid q u S dt V) (M : ℤ) := by
  intro i
  have h1 := ffslIntFlux_shift (q := q) (u := u) (S := S) (V := V) (dt := dt) (M : ℤ) i
  have h2 := ffslFracFlux_shift hsh (q := q) (u := u) (S := S) (V := V) (dt := dt) (M : ℤ) i
  rw [funext hq, funext hu, funext hS, funext hV] at h1 h2
  simp only [ffslFlux1D_def, h1, h2]

end FFSLFlux

end Papers.arxiv_2405_20006
