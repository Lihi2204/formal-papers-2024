module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartan Choulakian, "Geometric
   Interpretation of the Robustness of Taxicab Singular Value Decomposition of High-Dimensional
   Sparse Data", arXiv:2410.15231, https://arxiv.org/abs/2410.15231. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2410_15231.LpProjections

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# High-Dimensional Geometry of Hypercubes, Hyperspheres, and TSVD

This module formalizes Section 7 of Vartan Choulakian's "Geometric Interpretation of the
Robustness of Taxicab Singular Value Decomposition of High-Dimensional Sparse Data"
(`arXiv:2410.15231`), under standard Lean axioms.

## Main declarations

* `hypercube`, `hypersphereBall`, `ballToCubeRatio`: the solid hypercube `[-a, a]^d` and
  Euclidean closed ball `closedBall 0 a` in `EuclideanSpace ℝ (Fin d)`, together with their
  Lebesgue volume ratio.
* `volume_hypercube_eq`, `hypercube_volume_tendsto_atTop`, `hypercube_volume_eq_one`,
  `hypercube_volume_tendsto_zero`: exact volume `(2 * a)^d` and its trichotomy as `d → ∞`.
* `volume_hypersphereBall_eq`, `stirling_gamma_nat_isEquivalent`, `stirling_gamma_tendsto_one`,
  `stirling_gamma_real_isEquivalent`, `stirling_gamma_real_tendsto_one`: exact Euclidean ball
  volume `a^d π^{d/2} / Γ(d/2 + 1)` and Stirling's approximation for `Γ(x + 1)`.
* `hypersphereBall_subset_hypercube`, `volume_hypersphereBall_le_volume_hypercube`,
  `volume_hypersphereBall_eq_volume_hypercube_one`, `volume_hypersphereBall_lt_volume_hypercube`,
  `ballToCubeRatio_eq`, `tendsto_ballToCubeRatio_zero`, `tendsto_volume_hypersphereBall_zero`,
  `ballToCubeRatio_three`, `ballToCubeRatio_seven`: inscription of the hypersphere inside the
  hypercube, decay of the ratio `f_d` and ball volume to `0`, and exact checks at `d = 3, 7`.
* `IsCornerVec`, `tendsto_hypercube_collar_ratio_one`,
  `tendsto_hypercube_outside_ball_ratio_one`, `exists_isCornerVec_dotProduct_eq_l1VecNorm`,
  `exists_isCornerVec_l1VecNorm_mulVec_le`: corner concentration of hypercubes and corner
  attainment of the `l_1`/Grothendieck projection norm.
* `hypersphereThinShell_volume_ratio_eq`, `tendsto_hypersphereThinShell_volume_ratio_one`:
  thin-shell concentration of hypersphere volume.
* `sparsePrefixVec`, `IsCornerPrefixVec`, `l2Proj_sparsePrefixVec_of_isCornerPrefixVec`,
  `isL1MinCoeff_sparsePrefixVec_one_iff`, `corner_sparse_l2_pythagorean`,
  `corner_sparse_l1_pythagorean`, `corner_sparse_l2_cosine_eq`, `corner_sparse_l1_cosine_eq`,
  `tendsto_arccos_sqrt_div_atTop`, `l2Proj_sparsePrefixVec_norm_ratio_le`,
  `isL1MinCoeff_sparsePrefixVec_norm_ratio_le`, `l1Proj_corner_of_orthant`,
  `volume_hypercube_orthant_eq`: projections, Pythagorean relations, asymptotic orthogonality
  (`θ_d → π / 2`), and orthant symmetry for hypercube corner vectors vs. sparse axes.

## Source correspondence

* Section 7.1–7.2 (`GeoRobTSVDneg.tex`): hypercube and hypersphere volumes, Stirling asymptotics,
  inscribed ratio `f_d → 0`, and Scott's values `f_3 ≈ 0.524`, `f_7 ≈ 0.037`.
* Section 7.2.1–7.2.2: corner concentration of hypercubes, corner attainment, and thin-shell
  concentration of hyperspheres.
* Section 7.2.3: angle `θ_d` between `(1_k, ±1_{d-k})` and `(1_k, 0_{d-k})`, projections, and
  asymptotic collapse of projections onto sparse axes vs. corner-axis orthant symmetry.
-/

@[expose] public section

namespace Papers.arxiv_2410_15231

open Asymptotics Filter Matrix MeasureTheory Real Set Topology
open scoped Nat

noncomputable section

section HypercubeAndHypersphere

/-- The `d`-dimensional solid hypercube `[-a, a]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def hypercube (d : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-a) a

/-- Definitional unfolding of `hypercube`. -/
lemma hypercube_def (d : ℕ) (a : ℝ) :
    hypercube d a = WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-a) a := rfl

/-- Membership characterization of `hypercube` via coordinate intervals. -/
lemma mem_hypercube_iff {d : ℕ} {a : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ hypercube d a ↔ ∀ i : Fin d, y i ∈ Set.Icc (-a) a := by
  simp [hypercube, Pi.le_def, forall_and]

/-- Membership characterization of `hypercube` via coordinate absolute values. -/
lemma mem_hypercube_iff_abs {d : ℕ} {a : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ hypercube d a ↔ ∀ i : Fin d, |y i| ≤ a := by
  simp [hypercube, Pi.le_def, abs_le, forall_and]

/-- Membership in `hypercube` expressed via `linftyVecNorm` when `0 ≤ a`. -/
lemma mem_hypercube_iff_linftyVecNorm {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ hypercube d a ↔ linftyVecNorm y.ofLp ≤ a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [mem_hypercube_iff_abs, linftyVecNorm_eq_ciSup, ha]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [mem_hypercube_iff_abs, linftyVecNorm_eq_ciSup]
    constructor
    · intro h
      exact ciSup_le fun i ↦ h i
    · intro h i
      exact (le_ciSup (Finite.bddAbove_range _) i).trans h

/-- Every `hypercube d a` is measurable. -/
lemma measurableSet_hypercube (d : ℕ) (a : ℝ) : MeasurableSet (hypercube d a) := by
  refine MeasurableSet.preimage ?_ (PiLp.volume_preserving_ofLp (Fin d)).measurable
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- `hypercube d` is monotone in its half-side length `a`. -/
lemma hypercube_mono {d : ℕ} {a b : ℝ} (hab : a ≤ b) : hypercube d a ⊆ hypercube d b := by
  intro y hy
  rw [mem_hypercube_iff_abs] at hy ⊢
  exact fun i ↦ (hy i).trans hab

/-- The `d`-dimensional solid Euclidean ball of radius `a` centered at `0`. -/
def hypersphereBall (d : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 a

/-- Definitional unfolding of `hypersphereBall`. -/
lemma hypersphereBall_def (d : ℕ) (a : ℝ) :
    hypersphereBall d a = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a := rfl

/-- Membership characterization of `hypersphereBall` via `l2VecNorm`. -/
lemma mem_hypersphereBall_iff {d : ℕ} {a : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ hypersphereBall d a ↔ l2VecNorm y.ofLp ≤ a := by
  change dist y 0 ≤ a ↔ ‖WithLp.toLp 2 y.ofLp‖ ≤ a
  rw [dist_zero_right, WithLp.toLp_ofLp]

/-- Membership characterization of `hypersphereBall` via sum of squares for `0 ≤ a`. -/
lemma mem_hypersphereBall_iff_sq {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ hypersphereBall d a ↔ ∑ i : Fin d, y i ^ 2 ≤ a ^ 2 := by
  rw [mem_hypersphereBall_iff, ← l2VecNorm_sq_eq_sum]
  constructor
  · intro h
    exact pow_le_pow_left₀ (l2VecNorm_nonneg _) h 2
  · intro h
    exact (abs_le_of_sq_le_sq' h ha).2

/-- Every `hypersphereBall d a` is measurable. -/
lemma measurableSet_hypersphereBall (d : ℕ) (a : ℝ) : MeasurableSet (hypersphereBall d a) :=
  Metric.isClosed_closedBall.measurableSet

/-- `hypersphereBall d` is monotone in its radius `a`. -/
lemma hypersphereBall_mono {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    hypersphereBall d a ⊆ hypersphereBall d b :=
  Metric.closedBall_subset_closedBall hab

/-- The Euclidean closed ball of radius `a` is inscribed inside the hypercube `[-a, a]^d`. -/
theorem hypersphereBall_subset_hypercube (d : ℕ) (a : ℝ) :
    hypersphereBall d a ⊆ hypercube d a := by
  intro y hy
  rw [mem_hypersphereBall_iff] at hy
  rw [mem_hypercube_iff_abs]
  intro i
  have hle : |y i| ≤ l2VecNorm y.ofLp := by
    rw [l2VecNorm_eq_sqrt_sum]
    have hsq : y i ^ 2 ≤ ∑ j : Fin d, y j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
    calc
      |y i| = √(y i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(∑ j : Fin d, y j ^ 2) := Real.sqrt_le_sqrt hsq
  exact hle.trans hy

/-- In dimension `d ≥ 1`, the Euclidean boundary sphere has Lebesgue measure zero. -/
theorem volume_sphere_eq_zero {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    MeasureTheory.volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) a) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    omega
  exact Measure.addHaar_sphere MeasureTheory.volume 0 a

/-- In dimension `d ≥ 1`, the open Euclidean ball `Metric.ball 0 a` and closed ball
`hypersphereBall d a` have identical Lebesgue volume. -/
theorem volume_ball_eq_volume_hypersphereBall {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) =
      MeasureTheory.volume (hypersphereBall d a) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    omega
  exact (Measure.addHaar_closedBall_eq_addHaar_ball MeasureTheory.volume 0 a).symm

/-- For a data matrix `X` with `|X i j| ≤ a` for all `i, j`, every row of `X` lies in the
`d`-dimensional hypercube `[-a, a]^d`. -/
theorem row_mem_hypercube_of_abs_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {a : ℝ}
    (ha : ∀ i : Fin n, ∀ j : Fin d, |X i j| ≤ a) (i : Fin n) :
    WithLp.toLp 2 (X i) ∈ hypercube d a := by
  rw [mem_hypercube_iff_abs]
  intro j
  exact ha i j

/-- The boundary of the hypercube `[-a, a]^d` has Lebesgue measure zero. -/
theorem volume_hypercube_boundary_eq_zero (d : ℕ) (a : ℝ) :
    MeasureTheory.volume {y ∈ hypercube d a | ∃ i : Fin d, |y i| = a} = 0 := by
  have hsub : {y ∈ hypercube d a | ∃ i : Fin d, |y i| = a} ⊆
      ⋃ i : Fin d, ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' {a} ∪
        (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' {-a}) := by
    intro y hy
    obtain ⟨_, i, hi⟩ := hy
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rcases le_total 0 (y i) with hyi | hyi
    · exact Or.inl (by rwa [abs_of_nonneg hyi] at hi)
    · exact Or.inr (by rwa [abs_of_nonpos hyi, neg_eq_iff_eq_neg] at hi)
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hplane : ∀ c : ℝ,
      MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' {c}) = 0 := by
    intro c
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.ker (EuclideanSpace.proj i).toLinearMap
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.mk' (c • v) S
    have hv_apply : (EuclideanSpace.proj i) v = 1 := by
      simp [v, PiLp.proj_apply]
    have hA_ne : A ≠ ⊤ := by
      intro hU
      have hv_in : (c + 1) • v ∈ A := hU ▸ trivial
      rw [AffineSubspace.mem_mk'] at hv_in
      have hker : (EuclideanSpace.proj i) ((c + 1) • v - c • v) = 0 := by
        simpa [A, S, vsub_eq_sub] using hv_in
      rw [← sub_smul, add_sub_cancel_left, one_smul, hv_apply] at hker
      norm_num at hker
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' {c} = A := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
        AffineSubspace.mem_mk', LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        vsub_eq_sub, map_sub, map_smul, PiLp.proj_apply, hv_apply, smul_eq_mul,
        mul_one, sub_eq_zero, A, S]
    rw [hpre]
    exact Measure.addHaar_affineSubspace MeasureTheory.volume A hA_ne
  exact measure_union_null (hplane a) (hplane (-a))

end HypercubeAndHypersphere

section VolumesAndLimits

/-- Extended volume of `hypercube d a`: `(ENNReal.ofReal (2 * a)) ^ d`. -/
theorem volume_hypercube_ennreal (d : ℕ) (a : ℝ) :
    MeasureTheory.volume (hypercube d a) = (ENNReal.ofReal (2 * a)) ^ d := by
  have hbox : MeasurableSet (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-a) a) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hypercube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hbox.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]

/-- Exact real volume of the hypercube `[-a, a]^d`: `V_∞^d(a) = (2a)^d`. -/
theorem volume_hypercube_eq (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (MeasureTheory.volume (hypercube d a)).toReal = (2 * a) ^ d := by
  rw [volume_hypercube_ennreal d a, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]

/-- When `a > 1/2`, the hypercube volume `V_∞^d(a)` diverges to `∞` as `d → ∞`. -/
theorem hypercube_volume_tendsto_atTop {a : ℝ} (ha : 1 / 2 < a) :
    Tendsto (fun d : ℕ ↦ (MeasureTheory.volume (hypercube d a)).toReal) atTop atTop := by
  have h1 : 1 < 2 * a := by linarith
  simpa only [volume_hypercube_eq _ (by linarith : 0 ≤ a)] using
    tendsto_pow_atTop_atTop_of_one_lt h1

/-- When `a = 1/2`, the hypercube volume `V_∞^d(1/2)` equals `1` in every dimension `d`. -/
theorem hypercube_volume_eq_one (d : ℕ) :
    (MeasureTheory.volume (hypercube d (1 / 2))).toReal = 1 := by
  rw [volume_hypercube_eq d (by norm_num)]
  norm_num

/-- When `a = 1/2`, the hypercube volume `V_∞^d(1/2)` tends to `1` as `d → ∞`. -/
theorem hypercube_volume_tendsto_one :
    Tendsto (fun d : ℕ ↦ (MeasureTheory.volume (hypercube d (1 / 2))).toReal) atTop (𝓝 1) := by
  simp only [hypercube_volume_eq_one, tendsto_const_nhds]

/-- When `0 ≤ a < 1/2`, the hypercube volume `V_∞^d(a)` tends to `0` as `d → ∞`. -/
theorem hypercube_volume_tendsto_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 2) :
    Tendsto (fun d : ℕ ↦ (MeasureTheory.volume (hypercube d a)).toReal) atTop (𝓝 0) := by
  have h0 : 0 ≤ 2 * a := by linarith
  have h1 : 2 * a < 1 := by linarith
  simpa only [volume_hypercube_eq _ ha0] using tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

/-- Extended volume of `hypersphereBall d a` for `0 ≤ a`. -/
theorem volume_hypersphereBall_ennreal (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    MeasureTheory.volume (hypersphereBall d a) =
      ENNReal.ofReal (a ^ d * π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : hypersphereBall 0 a = Set.univ := by
      ext y
      simp only [hypersphereBall, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
      have hy : y = 0 := Subsingleton.elim y 0
      simpa [hy] using ha
    rw [huniv, volume_euclideanSpace_eq_dirac]
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [hypersphereBall, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin]
    have hsqrt : √π ^ d = π ^ ((d : ℝ) / 2) := Real.pow_sqrt_eq_rpow pi_pos.le d
    rw [hsqrt, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (pow_nonneg ha d),
      mul_div_assoc']

/-- Exact real volume of `hypersphereBall d a`: `V_2^d(a) = a^d π^{d/2} / Γ(d/2 + 1)`. -/
theorem volume_hypersphereBall_eq (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (MeasureTheory.volume (hypersphereBall d a)).toReal =
      a ^ d * π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rw [volume_hypersphereBall_ennreal d ha, ENNReal.toReal_ofReal]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For `0 < a`, the Euclidean ball `hypersphereBall d a` has strictly positive real volume. -/
theorem volume_hypersphereBall_pos (d : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < (MeasureTheory.volume (hypersphereBall d a)).toReal := by
  rw [volume_hypersphereBall_eq d ha.le]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Stirling's asymptotic equivalence for `Γ(n + 1) = n!` as `n → ∞`. -/
theorem stirling_gamma_nat_isEquivalent :
    (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + 1)) ~[atTop]
      fun n ↦ (n : ℝ) ^ n * Real.exp (-n) * √(2 * π * n) := by
  refine (Stirling.factorial_isEquivalent_stirling.congr_left
    (Eventually.of_forall fun n ↦ (Real.Gamma_nat_eq_factorial n).symm)).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg,
    show √(2 * (n : ℝ) * π) = √(2 * π * n) by ring_nf]
  ring

/-- Ratio form of Stirling's formula for `Γ(n + 1)` as `n → ∞`. -/
theorem stirling_gamma_tendsto_one :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + 1) /
      ((n : ℝ) ^ n * Real.exp (-n) * √(2 * π * n))) atTop (𝓝 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp stirling_gamma_nat_isEquivalent
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- Stirling's asymptotic ratio convergence `Γ(x + 1) / (x^x e^{-x} √(2 π x)) → 1` as `x → ∞`. -/
theorem stirling_gamma_real_tendsto_one :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + 1) / (x ^ x * Real.exp (-x) * √(2 * π * x)))
      atTop (𝓝 1) := by
  have hdiff : Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1)) -
      Real.log (x ^ x * Real.exp (-x) * √(2 * π * x))) atTop (𝓝 0) := by
    have hst : Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1)) -
        ((x + 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * π) / 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hden : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hlim : Tendsto (fun x : ℝ ↦ (2 : ℝ) / (x + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have harg : |((x + 1 : ℝ) : ℂ).arg| ≤ π - π / 2 := by
        rw [Complex.arg_ofReal_of_nonneg (by linarith)]
        norm_num
        positivity
      have hs0 : ((x + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hb := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := ((x + 1 : ℝ) : ℂ))
        (δ := π / 2) (by positivity) (by linarith [Real.pi_pos]) harg hs0
      have hnorm : ‖((x + 1 : ℝ) : ℂ)‖ = x + 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hG : ‖Complex.Gamma ((x + 1 : ℝ) : ℂ)‖ = Real.Gamma (x + 1) := by
        rw [Complex.Gamma_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]
      have him : ((x + 1 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
      have hre : ((x + 1 : ℝ) : ℂ).re = x + 1 := Complex.ofReal_re _
      have hcos : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
      rw [hnorm, hG, him, hre, hcos, Complex.arg_ofReal_of_nonneg (by linarith)] at hb
      simp only [sub_zero, one_pow, one_mul, mul_zero] at hb
      rw [Real.norm_eq_abs]
      convert hb using 2
      ring
    have hlog1 : Tendsto (fun x : ℝ ↦ Real.log (1 + 1 / x)) atTop (𝓝 0) := by
      have h := ((Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp
        (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_add (1 : ℝ)))
      simpa [Function.comp_def] using h
    have hmul : Tendsto (fun x : ℝ ↦ x * Real.log (1 + 1 / x)) atTop (𝓝 1) :=
      tendsto_mul_log_one_add_div_atTop 1
    have herr : Tendsto (fun x : ℝ ↦
        (x + 1 / 2) * Real.log (1 + 1 / x) - 1) atTop (𝓝 0) := by
      have h := (hmul.add (hlog1.const_mul (1 / 2))).sub_const 1
      rw [mul_zero, add_zero, sub_self] at h
      refine h.congr fun x ↦ ?_
      ring
    have htot := hst.add herr
    rw [add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx1 : 0 < x + 1 := by linarith
    have h1x : 1 + 1 / x = (x + 1) / x := by field_simp
    have hlog_st : Real.log (x ^ x * Real.exp (-x) * √(2 * π * x)) =
        (x + 1 / 2) * Real.log x - x + Real.log (2 * π) / 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_rpow hx, Real.log_exp, Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) hx.ne']
      ring
    rw [hlog_st, h1x, Real.log_div hx1.ne' hx.ne']
    ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hdiff
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hGpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hSpos : 0 < x ^ x * Real.exp (-x) * √(2 * π * x) := by positivity
  simp only [Function.comp_apply, Real.exp_sub, Real.exp_log hGpos, Real.exp_log hSpos]

/-- Stirling's asymptotic equivalence `Γ(x + 1) ~ x^x e^{-x} √(2 π x)` as `x → ∞` on `ℝ`. -/
theorem stirling_gamma_real_isEquivalent :
    (fun x : ℝ ↦ Real.Gamma (x + 1)) ~[atTop]
      fun x ↦ x ^ x * Real.exp (-x) * √(2 * π * x) :=
  Asymptotics.isEquivalent_of_tendsto_one stirling_gamma_real_tendsto_one

/-- The ratio `f_d = V_2^d(a) / V_∞^d(a)` of the inscribed hypersphere volume to the
hypercube volume in `ℝ^d`. -/
def ballToCubeRatio (d : ℕ) (a : ℝ) : ℝ :=
  (MeasureTheory.volume (hypersphereBall d a)).toReal /
    (MeasureTheory.volume (hypercube d a)).toReal

/-- Definitional unfolding of `ballToCubeRatio`. -/
lemma ballToCubeRatio_def (d : ℕ) (a : ℝ) :
    ballToCubeRatio d a =
      (MeasureTheory.volume (hypersphereBall d a)).toReal /
        (MeasureTheory.volume (hypercube d a)).toReal := rfl

/-- Closed formula for `ballToCubeRatio d a`, independent of `a > 0`:
`f_d = (π / 4)^{d/2} / Γ(d/2 + 1)`. -/
theorem ballToCubeRatio_eq (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ballToCubeRatio d a = (π / 4) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rw [ballToCubeRatio, volume_hypersphereBall_eq d ha.le, volume_hypercube_eq d ha.le]
  have ha0 : a ^ d ≠ 0 := pow_ne_zero d ha.ne'
  have h24 : (2 : ℝ) ^ d = (4 : ℝ) ^ ((d : ℝ) / 2) := by
    calc
      (2 : ℝ) ^ d = (2 : ℝ) ^ (d : ℝ) := (Real.rpow_natCast (2 : ℝ) d).symm
      _ = (2 : ℝ) ^ ((2 : ℝ) * ((d : ℝ) / 2)) := by ring_nf
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((d : ℝ) / 2) := Real.rpow_mul (by norm_num) _ _
      _ = (4 : ℝ) ^ ((d : ℝ) / 2) := by norm_num
  have h4 : (4 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [mul_pow, h24, Real.div_rpow pi_pos.le (by norm_num)]
  field_simp [ha0, h4]

/-- Relation `f_d = V_2^d(1/2)` for `0 < a`. -/
theorem ballToCubeRatio_eq_volume_half (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ballToCubeRatio d a = (MeasureTheory.volume (hypersphereBall d (1 / 2))).toReal := by
  calc
    ballToCubeRatio d a = (π / 4) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) :=
      ballToCubeRatio_eq d ha
    _ = ballToCubeRatio d (1 / 2) := (ballToCubeRatio_eq d (by norm_num)).symm
    _ = (MeasureTheory.volume (hypersphereBall d (1 / 2))).toReal := by
      rw [ballToCubeRatio, hypercube_volume_eq_one d, div_one]

/-- For `d ≥ 1` and `a > 0`, `f_d < 1 / Γ(d/2 + 1)`. -/
theorem ballToCubeRatio_lt_inv_gamma {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    ballToCubeRatio d a < 1 / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rw [ballToCubeRatio_eq d ha]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : (π / 4) ^ ((d : ℝ) / 2) < 1 := by
    refine Real.rpow_lt_one (by positivity) ?_ (by positivity : (0 : ℝ) < (d : ℝ) / 2)
    linarith [Real.pi_lt_four]
  exact div_lt_div_of_pos_right hpow hG

/-- Weak inequality `V_2^d(a) ≤ V_∞^d(a)` for all dimensions `d` and radii `a`. -/
theorem volume_hypersphereBall_le_volume_hypercube (d : ℕ) (a : ℝ) :
    (MeasureTheory.volume (hypersphereBall d a)).toReal ≤
      (MeasureTheory.volume (hypercube d a)).toReal := by
  have htop : MeasureTheory.volume (hypercube d a) ≠ ⊤ := by
    rw [volume_hypercube_ennreal d a]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono htop (measure_mono (hypersphereBall_subset_hypercube d a))

/-- In dimension `d = 1`, `V_2^1(a) = V_∞^1(a) = 2a` for `a ≥ 0`. -/
theorem volume_hypersphereBall_eq_volume_hypercube_one {a : ℝ} (ha : 0 ≤ a) :
    (MeasureTheory.volume (hypersphereBall 1 a)).toReal =
      (MeasureTheory.volume (hypercube 1 a)).toReal := by
  rw [volume_hypersphereBall_eq 1 ha, volume_hypercube_eq 1 ha]
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = √π / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [Nat.cast_one, pow_one, pow_one, hG, ← Real.sqrt_eq_rpow]
  have hsq : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  field_simp

/-- In dimension `d ≥ 2`, the inscribed hypersphere volume is strictly smaller than the
hypercube volume: `V_2^d(a) < V_∞^d(a)` for `a > 0`. -/
theorem volume_hypersphereBall_lt_volume_hypercube {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.volume (hypersphereBall d a)).toReal <
      (MeasureTheory.volume (hypercube d a)).toReal := by
  have hvol_pos : 0 < (MeasureTheory.volume (hypercube d a)).toReal := by
    rw [volume_hypercube_eq d ha.le]
    positivity
  have hG : 1 ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) / 2 + 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    nth_rewrite 1 [← Real.Gamma_two]
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd2) hd2
  have hratio : ballToCubeRatio d a < 1 :=
    (ballToCubeRatio_lt_inv_gamma (by omega) ha).trans_le ((div_le_one (by positivity)).mpr hG)
  rwa [ballToCubeRatio, div_lt_one hvol_pos] at hratio

private lemma tendsto_rpow_div_gamma_half_zero (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun d : ℕ ↦ c ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun m : ℕ ↦ ((c + 1) ^ 2) ^ m / (m ! : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop ((c + 1) ^ 2)
  have hhalf : Tendsto (fun d : ℕ ↦ d / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun d hd ↦ by omega⟩
  have hdom : Tendsto (fun d : ℕ ↦ (c + 1) * (((c + 1) ^ 2) ^ (d / 2) / ((d / 2)! : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hbase.comp hhalf).const_mul (c + 1)
  refine squeeze_zero' ?_ ?_ hdom
  · refine Eventually.of_forall fun d ↦ ?_
    have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hm1 : 1 ≤ d / 2 := by omega
    have hm2 : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) + 1 := by
      have : (1 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
      linarith
    have hmd : ((d / 2 : ℕ) : ℝ) + 1 ≤ (d : ℝ) / 2 + 1 := by
      have : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
      have hcast : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast this
      linarith
    have hG_le : ((d / 2)! : ℝ) ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
      rw [← Real.Gamma_nat_eq_factorial]
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn hm2 (hm2.trans hmd) hmd
    have hnum : c ^ d ≤ (c + 1) * ((c + 1) ^ 2) ^ (d / 2) := by
      have h1 : c ^ d ≤ (c + 1) ^ d := pow_le_pow_left₀ hc (by linarith) d
      have h2 : d ≤ 2 * (d / 2) + 1 := by omega
      have h3 : (c + 1) ^ d ≤ (c + 1) ^ (2 * (d / 2) + 1) :=
        pow_le_pow_right₀ (by linarith) h2
      have h4 : (c + 1) ^ (2 * (d / 2) + 1) = (c + 1) * ((c + 1) ^ 2) ^ (d / 2) := by
        rw [pow_succ', pow_mul]
      exact h1.trans (h3.trans_eq h4)
    have hGpos : 0 < ((d / 2)! : ℝ) := by positivity
    calc
      c ^ d / Real.Gamma ((d : ℝ) / 2 + 1) ≤ c ^ d / ((d / 2)! : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hc d) hGpos hG_le
      _ ≤ ((c + 1) * ((c + 1) ^ 2) ^ (d / 2)) / ((d / 2)! : ℝ) :=
        div_le_div_of_nonneg_right hnum hGpos.le
      _ = (c + 1) * (((c + 1) ^ 2) ^ (d / 2) / ((d / 2)! : ℝ)) := by ring

/-- The hypersphere-to-hypercube volume ratio `f_d` tends to `0` as `d → ∞`. -/
theorem tendsto_ballToCubeRatio_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ ↦ ballToCubeRatio d a) atTop (𝓝 0) := by
  have ht := tendsto_rpow_div_gamma_half_zero (√(π / 4)) (Real.sqrt_nonneg _)
  refine ht.congr fun d ↦ ?_
  rw [ballToCubeRatio_eq d ha, Real.pow_sqrt_eq_rpow (by positivity)]

/-- For every fixed radius `a ≥ 0`, the Euclidean ball volume `V_2^d(a)` tends to `0` as
`d → ∞`. -/
theorem tendsto_volume_hypersphereBall_zero {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun d : ℕ ↦ (MeasureTheory.volume (hypersphereBall d a)).toReal) atTop (𝓝 0) := by
  have ht := tendsto_rpow_div_gamma_half_zero (a * √π) (by positivity)
  refine ht.congr fun d ↦ ?_
  rw [volume_hypersphereBall_eq d ha, mul_pow, Real.pow_sqrt_eq_rpow pi_pos.le]

/-- Exact volume ratio in dimension `d = 3`: `f_3 = π / 6`. -/
theorem ballToCubeRatio_three {a : ℝ} (ha : 0 < a) : ballToCubeRatio 3 a = π / 6 := by
  rw [ballToCubeRatio_eq 3 ha]
  have hpow : (π / 4) ^ (((3 : ℕ) : ℝ) / 2) = π * √π / 8 := by
    rw [← Real.pow_sqrt_eq_rpow (by positivity) 3, Real.sqrt_div pi_pos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), div_pow,
      show √π ^ 3 = π * √π by rw [pow_succ, Real.sq_sqrt pi_pos.le]]
    ring
  have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) = (3 / 4) * √π := by
    simp only [Nat.cast_ofNat]
    rw [Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hsq : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  rw [hpow, hG]
  field_simp
  ring

/-- Exact volume ratio in dimension `d = 7`: `f_7 = π^3 / 840`. -/
theorem ballToCubeRatio_seven {a : ℝ} (ha : 0 < a) : ballToCubeRatio 7 a = π ^ 3 / 840 := by
  rw [ballToCubeRatio_eq 7 ha]
  have hpow : (π / 4) ^ (((7 : ℕ) : ℝ) / 2) = π ^ 3 * √π / 128 := by
    rw [← Real.pow_sqrt_eq_rpow (by positivity) 7, Real.sqrt_div pi_pos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), div_pow]
    have h7 : √π ^ 7 = π ^ 3 * √π := by
      calc
        √π ^ 7 = (√π ^ 2) ^ 3 * √π := by ring
        _ = π ^ 3 * √π := by rw [Real.sq_sqrt pi_pos.le]
    rw [h7]
    norm_num
  have hG : Real.Gamma (((7 : ℕ) : ℝ) / 2 + 1) = (105 / 16) * √π := by
    simp only [Nat.cast_ofNat]
    rw [Real.Gamma_add_one (by norm_num),
      show (7 : ℝ) / 2 = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsq : √π ≠ 0 := Real.sqrt_ne_zero'.mpr pi_pos
  rw [hpow, hG]
  field_simp
  ring

/-- Scott's numerical check at `d = 3`: `|f_3 - 0.524| < 10^{-3}`. -/
theorem abs_ballToCubeRatio_three_sub_approx {a : ℝ} (ha : 0 < a) :
    |ballToCubeRatio 3 a - 0.524| < 1 / 1000 := by
  rw [ballToCubeRatio_three ha, abs_lt]
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

/-- Scott's numerical check at `d = 7`: `|f_7 - 0.037| < 10^{-3}`. -/
theorem abs_ballToCubeRatio_seven_sub_approx {a : ℝ} (ha : 0 < a) :
    |ballToCubeRatio 7 a - 0.037| < 1 / 1000 := by
  rw [ballToCubeRatio_seven ha, abs_lt]
  have hlo : (3.1415 : ℝ) ^ 3 < π ^ 3 :=
    pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
  have hhi : π ^ 3 < (3.1416 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 pi_pos.le (by norm_num)
  constructor <;> linarith

end VolumesAndLimits

section CornerConcentrationAndThinShell

/-- A hypercube corner vector `c ∈ {-1, 1}^d`. -/
def IsCornerVec {d : ℕ} (c : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, c i = 1 ∨ c i = -1

/-- Definitional unfolding of `IsCornerVec`. -/
lemma isCornerVec_def {d : ℕ} (c : Fin d → ℝ) :
    IsCornerVec c ↔ ∀ i : Fin d, c i = 1 ∨ c i = -1 := Iff.rfl

/-- Every coordinate of a corner vector has absolute value `1`. -/
lemma abs_of_isCornerVec {d : ℕ} {c : Fin d → ℝ} (hc : IsCornerVec c) (i : Fin d) :
    |c i| = 1 := by
  rcases hc i with h | h <;> simp [h]

/-- Every coordinate of a corner vector squares to `1`. -/
lemma sq_of_isCornerVec {d : ℕ} {c : Fin d → ℝ} (hc : IsCornerVec c) (i : Fin d) :
    c i ^ 2 = 1 := by
  rcases hc i with h | h <;> simp [h]

/-- Taxicab norm of a corner vector: `‖c‖_1 = d`. -/
theorem l1VecNorm_of_isCornerVec {d : ℕ} {c : Fin d → ℝ} (hc : IsCornerVec c) :
    l1VecNorm c = d := by
  rw [l1VecNorm_eq_sum]
  simp [abs_of_isCornerVec hc]

/-- Squared Euclidean norm of a corner vector: `‖c‖_2^2 = d`. -/
theorem l2VecNorm_sq_of_isCornerVec {d : ℕ} {c : Fin d → ℝ} (hc : IsCornerVec c) :
    l2VecNorm c ^ 2 = d := by
  rw [l2VecNorm_sq_eq_sum]
  simp [sq_of_isCornerVec hc]

/-- Euclidean norm of a corner vector: `‖c‖_2 = √d`. -/
theorem l2VecNorm_of_isCornerVec {d : ℕ} {c : Fin d → ℝ} (hc : IsCornerVec c) :
    l2VecNorm c = √d := by
  rw [l2VecNorm_eq_sqrt_sum]
  simp [sq_of_isCornerVec hc]

/-- Supremum norm of a nonempty-dimensional corner vector: `‖c‖_∞ = 1`. -/
theorem linftyVecNorm_of_isCornerVec {d : ℕ} (hd : 1 ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerVec c) : linftyVecNorm c = 1 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [linftyVecNorm_eq_sup']
  simp [abs_of_isCornerVec hc]

/-- The dual sign vector of a corner vector is the corner vector itself. -/
theorem l1Dual_of_isCornerVec {d : ℕ} {c : Fin d → ℝ} (hc : IsCornerVec c) :
    l1Dual c = c := by
  ext i
  rcases hc i with h | h
  · simp [l1Dual_apply, h]
  · simp [l1Dual_apply, h, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]

/-- Scaled corners `a • c` belong to `hypercube d a` whenever `0 ≤ a`. -/
theorem smul_corner_mem_hypercube {d : ℕ} {a : ℝ} (ha : 0 ≤ a) {c : Fin d → ℝ}
    (hc : IsCornerVec c) : WithLp.toLp 2 (a • c) ∈ hypercube d a := by
  rw [mem_hypercube_iff_abs]
  intro i
  simp [abs_mul, abs_of_nonneg ha, abs_of_isCornerVec hc i]

/-- Ratio of an inner concentric hypercube `[-r a, r a]^d` to `[-a, a]^d`. -/
theorem hypercube_inner_ratio_eq (d : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (MeasureTheory.volume (hypercube d (r * a))).toReal /
      (MeasureTheory.volume (hypercube d a)).toReal = r ^ d := by
  rw [volume_hypercube_eq d (mul_nonneg hr ha.le), volume_hypercube_eq d ha.le,
    show 2 * (r * a) = r * (2 * a) by ring, mul_pow]
  have hden : (2 * a) ^ d ≠ 0 := pow_ne_zero d (by linarith)
  field_simp

/-- Ratio of the outer hypercube collar `[-a, a]^d \ [-r a, r a]^d` to `[-a, a]^d`. -/
theorem hypercube_collar_ratio_eq (d : ℕ) {a r : ℝ} (ha : 0 < a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (MeasureTheory.volume (hypercube d a \ hypercube d (r * a))).toReal /
      (MeasureTheory.volume (hypercube d a)).toReal = 1 - r ^ d := by
  have hsub : hypercube d (r * a) ⊆ hypercube d a :=
    hypercube_mono (mul_le_of_le_one_left ha.le hr1)
  have htop : MeasureTheory.volume (hypercube d (r * a)) ≠ ⊤ := by
    rw [volume_hypercube_ennreal d (r * a)]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have htop_a : MeasureTheory.volume (hypercube d a) ≠ ⊤ := by
    rw [volume_hypercube_ennreal d a]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub (measurableSet_hypercube d (r * a)).nullMeasurableSet htop,
    ENNReal.toReal_sub_of_le (measure_mono hsub) htop_a, sub_div,
    div_self ((ENNReal.toReal_pos (by
      rw [volume_hypercube_ennreal d a]
      exact pow_ne_zero d (ENNReal.ofReal_pos.mpr (by linarith)).ne') htop_a).ne'),
    hypercube_inner_ratio_eq d ha hr0]

/-- As `d → ∞`, almost all of the volume of `[-a, a]^d` leaves any inner cube `[-r a, r a]^d`
(`0 ≤ r < 1`). -/
theorem tendsto_hypercube_collar_ratio_one {a r : ℝ} (ha : 0 < a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun d : ℕ ↦
      (MeasureTheory.volume (hypercube d a \ hypercube d (r * a))).toReal /
        (MeasureTheory.volume (hypercube d a)).toReal) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rw [sub_zero] at ht
  exact ht.congr fun d ↦ (hypercube_collar_ratio_eq d ha hr0 hr1.le).symm

/-- Exact fraction of the hypercube lying outside its inscribed hypersphere: `1 - f_d`. -/
theorem hypercube_outside_ball_ratio_eq (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.volume (hypercube d a \ hypersphereBall d a)).toReal /
      (MeasureTheory.volume (hypercube d a)).toReal = 1 - ballToCubeRatio d a := by
  have hsub := hypersphereBall_subset_hypercube d a
  have htop_ball : MeasureTheory.volume (hypersphereBall d a) ≠ ⊤ := by
    rw [volume_hypersphereBall_ennreal d ha.le]
    exact ENNReal.ofReal_ne_top
  have htop_cube : MeasureTheory.volume (hypercube d a) ≠ ⊤ := by
    rw [volume_hypercube_ennreal d a]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hpos_cube : (MeasureTheory.volume (hypercube d a)).toReal ≠ 0 := by
    rw [volume_hypercube_eq d ha.le]
    exact pow_ne_zero d (by linarith)
  rw [measure_sdiff hsub (measurableSet_hypersphereBall d a).nullMeasurableSet htop_ball,
    ENNReal.toReal_sub_of_le (measure_mono hsub) htop_cube, sub_div, div_self hpos_cube,
    ballToCubeRatio_def]

/-- As `d → ∞`, the fraction of the hypercube lying outside the inscribed hypersphere (in the
corner regions) tends to `1`. -/
theorem tendsto_hypercube_outside_ball_ratio_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun d : ℕ ↦
      (MeasureTheory.volume (hypercube d a \ hypersphereBall d a)).toReal /
        (MeasureTheory.volume (hypercube d a)).toReal) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ballToCubeRatio_zero ha)
  rw [sub_zero] at ht
  exact ht.congr fun d ↦ (hypercube_outside_ball_ratio_eq d ha).symm

/-- Dual Hölder bound on the unit hypercube: `|u ⬝ᵥ x| ≤ ‖x‖_1` whenever `u ∈ [-1, 1]^d`. -/
theorem abs_dotProduct_le_l1VecNorm_of_mem_hypercube {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ hypercube d 1) (x : Fin d → ℝ) : |u.ofLp ⬝ᵥ x| ≤ l1VecNorm x := by
  rw [mem_hypercube_iff_abs] at hu
  rw [dotProduct, l1VecNorm_eq_sum]
  calc
    |∑ i : Fin d, u i * x i| ≤ ∑ i : Fin d, |u i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |u i| * |x i| := by simp [abs_mul]
    _ ≤ ∑ i : Fin d, 1 * |x i| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)
    _ = ∑ i : Fin d, |x i| := by simp

/-- Every vector `x : Fin d → ℝ` attains its `l_1` norm as an inner product with a hypercube
corner vector `c ∈ {-1, 1}^d`. -/
theorem exists_isCornerVec_dotProduct_eq_l1VecNorm {d : ℕ} (x : Fin d → ℝ) :
    ∃ c : Fin d → ℝ, IsCornerVec c ∧ c ⬝ᵥ x = l1VecNorm x := by
  refine ⟨fun i ↦ if 0 ≤ x i then 1 else -1, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [dotProduct, l1VecNorm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- Grothendieck-norm vertex attainment for matrix-vector `l_1` norms: the maximum of
`‖X u‖_1` over `u ∈ [-1, 1]^d` is dominated by a hypercube corner `c ∈ {-1, 1}^d`. -/
theorem exists_isCornerVec_l1VecNorm_mulVec_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ hypercube d 1) :
    ∃ c : Fin d → ℝ, IsCornerVec c ∧ l1VecNorm (X *ᵥ u.ofLp) ≤ l1VecNorm (X *ᵥ c) := by
  let v : Fin n → ℝ := l1Dual (X *ᵥ u.ofLp)
  obtain ⟨c, hc_corner, hc_eq⟩ := exists_isCornerVec_dotProduct_eq_l1VecNorm (v ᵥ* X)
  refine ⟨c, hc_corner, ?_⟩
  calc
    l1VecNorm (X *ᵥ u.ofLp) = v ⬝ᵥ (X *ᵥ u.ofLp) := (l1Dual_dotProduct_self _).symm
    _ = (v ᵥ* X) ⬝ᵥ u.ofLp := Matrix.dotProduct_mulVec v X u.ofLp
    _ = u.ofLp ⬝ᵥ (v ᵥ* X) := dotProduct_comm _ _
    _ ≤ |u.ofLp ⬝ᵥ (v ᵥ* X)| := le_abs_self _
    _ ≤ l1VecNorm (v ᵥ* X) := abs_dotProduct_le_l1VecNorm_of_mem_hypercube hu _
    _ = c ⬝ᵥ (v ᵥ* X) := hc_eq.symm
    _ = v ⬝ᵥ (X *ᵥ c) := by rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    _ ≤ ∑ i : Fin n, |v i * (X *ᵥ c) i| := by
      rw [dotProduct]
      exact (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ l1VecNorm (X *ᵥ c) := by
      rw [l1VecNorm_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      have hv : |v i| ≤ 1 := by
        rcases Real.sign_apply_eq ((X *ᵥ u.ofLp) i) with h | h | h <;>
          simp [v, l1Dual_apply, h]
      simpa using mul_le_mul_of_nonneg_right hv (abs_nonneg _)

/-- Exact thin-shell ratio `(V_2^d(a) - V_2^d(a - ε)) / V_2^d(a) = 1 - ((a - ε) / a)^d` for
`0 ≤ ε ≤ a` and `0 < a`. -/
theorem hypersphereThinShell_volume_ratio_eq (d : ℕ) {a ε : ℝ} (ha : 0 < a)
    (hε0 : 0 ≤ ε) (hεa : ε ≤ a) :
    (MeasureTheory.volume (hypersphereBall d a \ hypersphereBall d (a - ε))).toReal /
      (MeasureTheory.volume (hypersphereBall d a)).toReal = (a ^ d - (a - ε) ^ d) / a ^ d ∧
      (a ^ d - (a - ε) ^ d) / a ^ d = 1 - ((a - ε) / a) ^ d := by
  have hsub : hypersphereBall d (a - ε) ⊆ hypersphereBall d a :=
    hypersphereBall_mono (by linarith)
  have htop_inner : MeasureTheory.volume (hypersphereBall d (a - ε)) ≠ ⊤ := by
    rw [volume_hypersphereBall_ennreal d (by linarith)]
    exact ENNReal.ofReal_ne_top
  have htop_outer : MeasureTheory.volume (hypersphereBall d a) ≠ ⊤ := by
    rw [volume_hypersphereBall_ennreal d ha.le]
    exact ENNReal.ofReal_ne_top
  have hratio :
      (MeasureTheory.volume (hypersphereBall d a \ hypersphereBall d (a - ε))).toReal /
        (MeasureTheory.volume (hypersphereBall d a)).toReal =
          (a ^ d - (a - ε) ^ d) / a ^ d := by
    rw [measure_sdiff hsub (measurableSet_hypersphereBall d (a - ε)).nullMeasurableSet htop_inner,
      ENNReal.toReal_sub_of_le (measure_mono hsub) htop_outer,
      volume_hypersphereBall_eq d ha.le, volume_hypersphereBall_eq d (by linarith)]
    have hconst : 0 < π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
      have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have ha_pow : a ^ d ≠ 0 := pow_ne_zero d ha.ne'
    have hconst_ne : π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := hconst.ne'
    have h1 : a ^ d * π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) =
        a ^ d * (π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by ring
    have h2 : (a - ε) ^ d * π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) =
        (a - ε) ^ d * (π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by ring
    rw [h1, h2]
    field_simp [ha_pow, hconst_ne]
  refine ⟨hratio, ?_⟩
  have ha_pow : a ^ d ≠ 0 := pow_ne_zero d ha.ne'
  rw [div_pow]
  field_simp [ha_pow]

/-- As `d → ∞`, virtually all the volume of the Euclidean hypersphere `H_2^d(a)` concentrates in
the thin shell of width `ε > 0` near its surface. -/
theorem tendsto_hypersphereThinShell_volume_ratio_one {a ε : ℝ} (ha : 0 < a) (hε0 : 0 < ε)
    (hεa : ε ≤ a) :
    Tendsto (fun d : ℕ ↦
      (MeasureTheory.volume (hypersphereBall d a \ hypersphereBall d (a - ε))).toReal /
        (MeasureTheory.volume (hypersphereBall d a)).toReal) atTop (𝓝 1) := by
  have hbase0 : 0 ≤ (a - ε) / a := div_nonneg (by linarith) ha.le
  have hbase1 : (a - ε) / a < 1 := (div_lt_one ha).mpr (by linarith)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hbase0 hbase1)
  rw [sub_zero] at ht
  refine ht.congr fun d ↦ ?_
  have heq := hypersphereThinShell_volume_ratio_eq d ha hε0.le hεa
  exact (heq.1.trans heq.2).symm

end CornerConcentrationAndThinShell

section AngleAndProjections

/-- The `k`-sparse indicator vector `a = (1_k, 0_{d-k})'` in `Fin d → ℝ`. -/
def sparsePrefixVec (d k : ℕ) : Fin d → ℝ := fun i ↦ if i.1 < k then 1 else 0

/-- Definitional unfolding of `sparsePrefixVec`. -/
lemma sparsePrefixVec_def (d k : ℕ) :
    sparsePrefixVec d k = fun i ↦ if i.1 < k then 1 else 0 := rfl

@[simp, grind =]
lemma sparsePrefixVec_apply (d k : ℕ) (i : Fin d) :
    sparsePrefixVec d k i = if i.1 < k then 1 else 0 := rfl

/-- `sparsePrefixVec d k` equals the sum of the first `k` standard unit basis vectors when
`k ≤ d`. -/
theorem sparsePrefixVec_eq_sum_single {d k : ℕ} (hkd : k ≤ d) :
    sparsePrefixVec d k =
      ∑ j : Fin k, Pi.single (⟨j.1, j.2.trans_le hkd⟩ : Fin d) (1 : ℝ) := by
  classical
  ext i
  rw [Finset.sum_apply]
  simp only [sparsePrefixVec_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩
      (fun j _ hj ↦ by
        split_ifs with h
        · exact False.elim (hj (Fin.ext h.symm))
        · rfl)
      (fun h ↦ by simp at h)]
    simp
  · symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact False.elim (hi (h ▸ j.2))
    · rfl

/-- Predicate for a corner vector `c = (1_k, ±1_{d-k})'` agreeing with `+1` on the first `k`
coordinates and taking `±1` on all remaining coordinates. -/
def IsCornerPrefixVec (k : ℕ) {d : ℕ} (c : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, i.1 < k → c i = 1) ∧ IsCornerVec c

/-- Definitional unfolding of `IsCornerPrefixVec`. -/
lemma isCornerPrefixVec_def (k : ℕ) {d : ℕ} (c : Fin d → ℝ) :
    IsCornerPrefixVec k c ↔ (∀ i : Fin d, i.1 < k → c i = 1) ∧ IsCornerVec c := Iff.rfl

private lemma sum_ite_lt_one {d k : ℕ} (hkd : k ≤ d) :
    (∑ i : Fin d, if i.1 < k then (1 : ℝ) else 0) = k := by
  have h1 : (∑ i : Fin d, if i.1 < k then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin d ↦ i.1 < k).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [h1]
  congr 1
  suffices h : (Finset.univ.filter fun i : Fin d ↦ i.1 < k).card = (Finset.range k).card by
    rw [h, Finset.card_range]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · have hm' : m < k := Finset.mem_range.mp hm
    refine ⟨⟨m, hm'.trans_le hkd⟩, ?_, rfl⟩
    simp [hm']

/-- When `1 ≤ k ≤ d`, `sparsePrefixVec d k` is nonzero. -/
theorem sparsePrefixVec_ne_zero {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    sparsePrefixVec d k ≠ 0 := by
  intro h0
  have h := congrFun h0 ⟨0, Nat.lt_of_lt_of_le hk hkd⟩
  simp [sparsePrefixVec_apply, Nat.pos_of_ne_zero (by omega : k ≠ 0)] at h

/-- Taxicab norm of `sparsePrefixVec d k`: `‖a‖_1 = k` for `k ≤ d`. -/
theorem l1VecNorm_sparsePrefixVec {d k : ℕ} (hkd : k ≤ d) :
    l1VecNorm (sparsePrefixVec d k) = k := by
  rw [l1VecNorm_eq_sum]
  have hsum : ∑ i : Fin d, |sparsePrefixVec d k i| =
      ∑ i : Fin d, if i.1 < k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sparsePrefixVec_apply]
    split_ifs <;> simp
  rw [hsum, sum_ite_lt_one hkd]

/-- Squared Euclidean norm of `sparsePrefixVec d k`: `‖a‖_2^2 = k` for `k ≤ d`. -/
theorem l2VecNorm_sq_sparsePrefixVec {d k : ℕ} (hkd : k ≤ d) :
    l2VecNorm (sparsePrefixVec d k) ^ 2 = k := by
  rw [l2VecNorm_sq_eq_sum]
  have hsum : ∑ i : Fin d, sparsePrefixVec d k i ^ 2 =
      ∑ i : Fin d, if i.1 < k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sparsePrefixVec_apply]
    split_ifs <;> simp
  rw [hsum, sum_ite_lt_one hkd]

/-- Euclidean norm of `sparsePrefixVec d k`: `‖a‖_2 = √k` for `k ≤ d`. -/
theorem l2VecNorm_sparsePrefixVec {d k : ℕ} (hkd : k ≤ d) :
    l2VecNorm (sparsePrefixVec d k) = √k := by
  rw [← Real.sqrt_sq (l2VecNorm_nonneg _), l2VecNorm_sq_sparsePrefixVec hkd]

/-- Dot product `sparsePrefixVec d k ⬝ᵥ c = k` when `k ≤ d` and `IsCornerPrefixVec k c`. -/
theorem dotProduct_sparsePrefixVec_of_isCornerPrefixVec {d k : ℕ} (hkd : k ≤ d)
    {c : Fin d → ℝ} (hc : IsCornerPrefixVec k c) :
    sparsePrefixVec d k ⬝ᵥ c = k := by
  rw [dotProduct]
  have hsum : ∑ i : Fin d, sparsePrefixVec d k i * c i =
      ∑ i : Fin d, if i.1 < k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < k
    · simp [sparsePrefixVec_apply, hi, hc.1 i hi]
    · simp [sparsePrefixVec_apply, hi]
  rw [hsum, sum_ite_lt_one hkd]

/-- For `1 ≤ k ≤ d` and `c = (1_k, ±1_{d-k})'`, `a = (1_k, 0_{d-k})'` is the orthogonal
Euclidean projection of `c` onto `a`: `l2Proj a c = a`. -/
theorem l2Proj_sparsePrefixVec_of_isCornerPrefixVec {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {c : Fin d → ℝ} (hc : IsCornerPrefixVec k c) :
    l2Proj (sparsePrefixVec d k) c = sparsePrefixVec d k := by
  have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [l2Proj_eq_smul, dotProduct_sparsePrefixVec_of_isCornerPrefixVec hkd hc,
    l2VecNorm_sq_sparsePrefixVec hkd, div_self hkpos, one_smul]

/-- For `1 ≤ k ≤ d` and `c = (1_k, ±1_{d-k})'`, `a = (1_k, 0_{d-k})'` is also the Taxicab
operator projection of `c` onto `a`: `l1Proj a c = a`. -/
theorem l1Proj_sparsePrefixVec_of_isCornerPrefixVec {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {c : Fin d → ℝ} (hc : IsCornerPrefixVec k c) :
    l1Proj (sparsePrefixVec d k) c = sparsePrefixVec d k := by
  have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hdual : l1Dual (sparsePrefixVec d k) = sparsePrefixVec d k := by
    ext i
    simp [l1Dual_apply, sparsePrefixVec_apply]
    split_ifs <;> simp
  rw [l1Proj_eq_smul, hdual, dotProduct_sparsePrefixVec_of_isCornerPrefixVec hkd hc,
    l1VecNorm_sparsePrefixVec hkd, div_self hkpos, one_smul]

/-- Explicit `l_1`-regression objective `‖c - β a‖_1 = k |1 - β| + (d - k)` for
`c = (1_k, ±1_{d-k})'` and `a = (1_k, 0_{d-k})'`. -/
theorem l1VecNorm_sub_smul_sparsePrefixVec {d k : ℕ} (hkd : k ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerPrefixVec k c) (β : ℝ) :
    l1VecNorm (c - β • sparsePrefixVec d k) = (k : ℝ) * |1 - β| + ((d : ℝ) - k) := by
  rw [l1VecNorm_eq_sum]
  have hsum : ∑ i : Fin d, |(c - β • sparsePrefixVec d k) i| =
      ∑ i : Fin d, ((if i.1 < k then |1 - β| else 0) + (if i.1 < k then 0 else 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sparsePrefixVec_apply]
    by_cases hi : i.1 < k
    · simp [hi, hc.1 i hi]
    · simp [hi, abs_of_isCornerVec hc.2 i]
  rw [hsum, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin d, if i.1 < k then |1 - β| else 0) = (k : ℝ) * |1 - β| := by
    have hmul : (∑ i : Fin d, if i.1 < k then |1 - β| else 0) =
        ∑ i : Fin d, (if i.1 < k then (1 : ℝ) else 0) * |1 - β| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hmul, ← Finset.sum_mul, sum_ite_lt_one hkd, mul_comm]
  have hs2 : (∑ i : Fin d, if i.1 < k then (0 : ℝ) else 1) = (d : ℝ) - k := by
    have hsplit : (∑ i : Fin d, if i.1 < k then (0 : ℝ) else 1) =
        ∑ i : Fin d, ((1 : ℝ) - if i.1 < k then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sum_ite_lt_one hkd]
  rw [hs1, hs2]

/-- For `1 ≤ k ≤ d` and `c = (1_k, ±1_{d-k})'`, `β = 1` is the unique `l_1`-min regression
coefficient of `c` onto `a = (1_k, 0_{d-k})'` (so `a` is the unique `l_{1 min}` projection). -/
theorem isL1MinCoeff_sparsePrefixVec_one_iff {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {c : Fin d → ℝ} (hc : IsCornerPrefixVec k c) (β : ℝ) :
    IsL1MinCoeff (sparsePrefixVec d k) c β ↔ β = 1 := by
  constructor
  · intro hβ
    have hle := hβ 1
    rw [l1VecNorm_sub_smul_sparsePrefixVec hkd hc β,
      l1VecNorm_sub_smul_sparsePrefixVec hkd hc 1, sub_self, abs_zero, mul_zero, zero_add] at hle
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have habs : |1 - β| ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hkpos
    have h0 : 1 - β = 0 := abs_nonpos_iff.mp habs
    linarith
  · rintro rfl γ
    rw [l1VecNorm_sub_smul_sparsePrefixVec hkd hc 1,
      l1VecNorm_sub_smul_sparsePrefixVec hkd hc γ, sub_self, abs_zero, mul_zero, zero_add]
    have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [mul_nonneg hkpos (abs_nonneg (1 - γ))]

/-- Taxicab norm of the residual `c - a`: `‖c - a‖_1 = d - k`. -/
theorem l1VecNorm_sub_sparsePrefixVec {d k : ℕ} (hkd : k ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerPrefixVec k c) :
    l1VecNorm (c - sparsePrefixVec d k) = (d : ℝ) - k := by
  simpa using l1VecNorm_sub_smul_sparsePrefixVec hkd hc 1

/-- Squared Euclidean norm of the residual `c - a`: `‖c - a‖_2^2 = d - k`. -/
theorem l2VecNorm_sq_sub_sparsePrefixVec {d k : ℕ} (hkd : k ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerPrefixVec k c) :
    l2VecNorm (c - sparsePrefixVec d k) ^ 2 = (d : ℝ) - k := by
  rw [l2VecNorm_sq_eq_sum]
  have hsum : ∑ i : Fin d, (c - sparsePrefixVec d k) i ^ 2 =
      ∑ i : Fin d, ((1 : ℝ) - if i.1 < k then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, sparsePrefixVec_apply]
    by_cases hi : i.1 < k
    · simp [hi, hc.1 i hi]
    · simp [hi, sq_of_isCornerVec hc.2 i]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    sum_ite_lt_one hkd]

/-- Euclidean Pythagorean decomposition `‖c‖_2^2 = ‖a‖_2^2 + ‖c - a‖_2^2 = k + (d - k) = d`. -/
theorem corner_sparse_l2_pythagorean {d k : ℕ} (hkd : k ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerPrefixVec k c) :
    l2VecNorm c ^ 2 =
        l2VecNorm (sparsePrefixVec d k) ^ 2 + l2VecNorm (c - sparsePrefixVec d k) ^ 2 ∧
      l2VecNorm c ^ 2 = d ∧
      l2VecNorm (sparsePrefixVec d k) ^ 2 = k ∧
      l2VecNorm (c - sparsePrefixVec d k) ^ 2 = (d : ℝ) - k := by
  have hc2 := l2VecNorm_sq_of_isCornerVec hc.2
  have ha2 := l2VecNorm_sq_sparsePrefixVec hkd
  have hr2 := l2VecNorm_sq_sub_sparsePrefixVec hkd hc
  refine ⟨?_, hc2, ha2, hr2⟩
  linarith

/-- Taxicab Pythagorean decomposition `‖c‖_1 = ‖a‖_1 + ‖c - a‖_1 = k + (d - k) = d`. -/
theorem corner_sparse_l1_pythagorean {d k : ℕ} (hkd : k ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerPrefixVec k c) :
    l1VecNorm c = l1VecNorm (sparsePrefixVec d k) + l1VecNorm (c - sparsePrefixVec d k) ∧
      l1VecNorm c = d ∧
      l1VecNorm (sparsePrefixVec d k) = k ∧
      l1VecNorm (c - sparsePrefixVec d k) = (d : ℝ) - k := by
  have hc1 := l1VecNorm_of_isCornerVec hc.2
  have ha1 := l1VecNorm_sparsePrefixVec hkd
  have hr1 := l1VecNorm_sub_sparsePrefixVec hkd hc
  refine ⟨?_, hc1, ha1, hr1⟩
  linarith

/-- Euclidean cosine between corner `c` and sparse vector `a`:
`cos θ_d = (a ⬝ᵥ c) / (‖a‖_2 ‖c‖_2) = ‖a‖_2 / ‖c‖_2 = √(k / d)`. -/
theorem corner_sparse_l2_cosine_eq {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerPrefixVec k c) :
    (sparsePrefixVec d k ⬝ᵥ c) / (l2VecNorm (sparsePrefixVec d k) * l2VecNorm c) =
        l2VecNorm (sparsePrefixVec d k) / l2VecNorm c ∧
      l2VecNorm (sparsePrefixVec d k) / l2VecNorm c = √((k : ℝ) / d) := by
  have ha := l2VecNorm_sparsePrefixVec hkd
  have hc2 := l2VecNorm_of_isCornerVec hc.2
  have hdot := dotProduct_sparsePrefixVec_of_isCornerPrefixVec hkd hc
  have hkpos : (0 : ℝ) < √k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hdpos : (0 : ℝ) < √d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  refine ⟨?_, ?_⟩
  · rw [hdot, ha, hc2]
    have hmul : (k : ℝ) = √k * √k := (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm
    nth_rewrite 1 [hmul]
    field_simp [hkpos.ne', hdpos.ne']
  · rw [ha, hc2, Real.sqrt_div (Nat.cast_nonneg k)]

/-- Taxicab ratio between corner `c` and sparse vector `a`: `‖a‖_1 / ‖c‖_1 = k / d`. -/
theorem corner_sparse_l1_cosine_eq {d k : ℕ} (hkd : k ≤ d) {c : Fin d → ℝ}
    (hc : IsCornerPrefixVec k c) :
    l1VecNorm (sparsePrefixVec d k) / l1VecNorm c = (k : ℝ) / d := by
  rw [l1VecNorm_sparsePrefixVec hkd, l1VecNorm_of_isCornerVec hc.2]

/-- As `d → ∞`, the Euclidean cosine `√(k / d)` tends to `0`. -/
theorem tendsto_sqrt_div_atTop_zero (k : ℕ) :
    Tendsto (fun d : ℕ ↦ √((k : ℝ) / d)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun d : ℕ ↦ (k : ℝ) / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
  simpa only [Function.comp_def, Real.sqrt_zero] using hsqrt

/-- As `d → ∞`, the Euclidean angle `θ_d = arccos √(k / d)` tends to `π / 2`. -/
theorem tendsto_arccos_sqrt_div_atTop (k : ℕ) :
    Tendsto (fun d : ℕ ↦ Real.arccos √((k : ℝ) / d)) atTop (𝓝 (π / 2)) := by
  have h := Real.continuous_arccos.continuousAt.tendsto.comp (tendsto_sqrt_div_atTop_zero k)
  simpa only [Function.comp_def, Real.arccos_zero] using h

/-- As `d → ∞`, the Taxicab cosine `k / d` tends to `0`. -/
theorem tendsto_nat_div_atTop_zero (k : ℕ) :
    Tendsto (fun d : ℕ ↦ (k : ℝ) / d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Item (a), Euclidean projection collapse: for any corner vector `c ∈ {-1, 1}^d`, its
Euclidean projection onto `a = (1_k, 0_{d-k})'` satisfies `‖Q_a c‖_2 / ‖c‖_2 ≤ √(k / d)`. -/
theorem l2Proj_sparsePrefixVec_norm_ratio_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {c : Fin d → ℝ} (hc : IsCornerVec c) :
    l2VecNorm (l2Proj (sparsePrefixVec d k) c) / l2VecNorm c ≤ √((k : ℝ) / d) := by
  have ha_sq : l2VecNorm (sparsePrefixVec d k) ^ 2 = k := l2VecNorm_sq_sparsePrefixVec hkd
  have ha : l2VecNorm (sparsePrefixVec d k) = √k := l2VecNorm_sparsePrefixVec hkd
  have hc_norm : l2VecNorm c = √d := l2VecNorm_of_isCornerVec hc
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hnorm_proj :
      l2VecNorm (l2Proj (sparsePrefixVec d k) c) = |sparsePrefixVec d k ⬝ᵥ c| / √k := by
    rw [l2Proj_eq_smul, l2VecNorm_smul, abs_div, ha_sq, abs_of_pos hkpos, ha]
    have hsq : √k ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
    have hk_eq : (k : ℝ) = √k * √k := (Real.mul_self_sqrt hkpos.le).symm
    nth_rewrite 1 [hk_eq]
    field_simp [hsq]
  have hdot_le : |sparsePrefixVec d k ⬝ᵥ c| ≤ k := by
    rw [dotProduct]
    calc
      |∑ i : Fin d, sparsePrefixVec d k i * c i|
        ≤ ∑ i : Fin d, |sparsePrefixVec d k i * c i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, if i.1 < k then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_isCornerVec hc i, mul_one, sparsePrefixVec_apply]
          split_ifs <;> simp
      _ = k := sum_ite_lt_one hkd
  rw [hnorm_proj, hc_norm, div_div, Real.sqrt_div hkpos.le]
  calc
    |sparsePrefixVec d k ⬝ᵥ c| / (√k * √d) ≤ k / (√k * √d) :=
      div_le_div_of_nonneg_right hdot_le (by positivity)
    _ = √k / √d := by
      have hsq : √k ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
      have hk_eq : (k : ℝ) = √k * √k := (Real.mul_self_sqrt hkpos.le).symm
      nth_rewrite 1 [hk_eq]
      field_simp [hsq]

/-- Any `l_1`-min regression coefficient of a corner vector `c ∈ {-1, 1}^d` onto
`a = (1_k, 0_{d-k})'` satisfies `|β| ≤ 1`. -/
theorem isL1MinCoeff_sparsePrefixVec_abs_le_one {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {c : Fin d → ℝ} (hc : IsCornerVec c) {β : ℝ}
    (hβ : IsL1MinCoeff (sparsePrefixVec d k) c β) : |β| ≤ 1 := by
  have hdecomp (γ : ℝ) : l1VecNorm (c - γ • sparsePrefixVec d k) =
      (∑ i : Fin d, if i.1 < k then |c i - γ| else 0) + ((d : ℝ) - k) := by
    rw [l1VecNorm_eq_sum]
    have hsplit : ∑ i : Fin d, |(c - γ • sparsePrefixVec d k) i| =
        ∑ i : Fin d, ((if i.1 < k then |c i - γ| else 0) + (if i.1 < k then 0 else 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sparsePrefixVec_apply]
      by_cases hi : i.1 < k
      · simp [hi]
      · simp [hi, abs_of_isCornerVec hc i]
    have htail : (∑ i : Fin d, if i.1 < k then (0 : ℝ) else 1) = (d : ℝ) - k := by
      have hs : (∑ i : Fin d, if i.1 < k then (0 : ℝ) else 1) =
          ∑ i : Fin d, ((1 : ℝ) - if i.1 < k then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        sum_ite_lt_one hkd]
    rw [hsplit, Finset.sum_add_distrib, htail]
  by_contra hgt
  rw [not_le] at hgt
  have hβ_ne : β ≠ 0 := abs_pos.mp (by linarith)
  have h0d : 0 < d := by omega
  have h0k : (⟨0, h0d⟩ : Fin d).1 < k := by simp; omega
  rcases hβ_ne.lt_or_gt with hneg | hpos
  · have hlt : β < -1 := by
      have h1 := hgt
      rw [abs_of_neg hneg] at h1
      linarith
    have hcmp := hβ (-1)
    rw [hdecomp β, hdecomp (-1)] at hcmp
    have hpt (i : Fin d) :
        (if i.1 < k then |c i - (-1)| else 0) ≤ (if i.1 < k then |c i - β| else 0) := by
      split_ifs
      · rcases hc i with h1 | hm1
        · rw [h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [hm1, sub_self, abs_zero, abs_of_nonneg (by linarith)]
          linarith
      · exact le_rfl
    have hstrict :
        (if (⟨0, h0d⟩ : Fin d).1 < k then |c ⟨0, h0d⟩ - (-1)| else 0) <
          (if (⟨0, h0d⟩ : Fin d).1 < k then |c ⟨0, h0d⟩ - β| else 0) := by
      simp only [h0k, ↓reduceIte]
      rcases hc ⟨0, h0d⟩ with h1 | hm1
      · rw [h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [hm1, sub_self, abs_zero, abs_of_nonneg (by linarith)]
        linarith
    have hlt_sum := Finset.sum_lt_sum (fun i _ ↦ hpt i)
      ⟨⟨0, h0d⟩, Finset.mem_univ _, hstrict⟩
    linarith
  · have hgt1 : 1 < β := by
      have h1 := hgt
      rw [abs_of_pos hpos] at h1
      linarith
    have hcmp := hβ 1
    rw [hdecomp β, hdecomp 1] at hcmp
    have hpt (i : Fin d) :
        (if i.1 < k then |c i - 1| else 0) ≤ (if i.1 < k then |c i - β| else 0) := by
      split_ifs
      · rcases hc i with h1 | hm1
        · rw [h1, sub_self, abs_zero, abs_of_nonpos (by linarith)]
          linarith
        · rw [hm1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
      · exact le_rfl
    have hstrict :
        (if (⟨0, h0d⟩ : Fin d).1 < k then |c ⟨0, h0d⟩ - 1| else 0) <
          (if (⟨0, h0d⟩ : Fin d).1 < k then |c ⟨0, h0d⟩ - β| else 0) := by
      simp only [h0k, ↓reduceIte]
      rcases hc ⟨0, h0d⟩ with h1 | hm1
      · rw [h1, sub_self, abs_zero, abs_of_nonpos (by linarith)]
        linarith
      · rw [hm1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have hlt_sum := Finset.sum_lt_sum (fun i _ ↦ hpt i)
      ⟨⟨0, h0d⟩, Finset.mem_univ _, hstrict⟩
    linarith

/-- Item (a), `l_1`-min projection collapse: for any corner vector `c ∈ {-1, 1}^d` and any
`l_1`-min regression coefficient `β` of `c` onto `a = (1_k, 0_{d-k})'`, both `‖β a‖_2 / ‖c‖_2 ≤
√(k / d)` and `‖β a‖_1 / ‖c‖_1 ≤ k / d`. -/
theorem isL1MinCoeff_sparsePrefixVec_norm_ratio_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {c : Fin d → ℝ} (hc : IsCornerVec c) {β : ℝ}
    (hβ : IsL1MinCoeff (sparsePrefixVec d k) c β) :
    l2VecNorm (β • sparsePrefixVec d k) / l2VecNorm c ≤ √((k : ℝ) / d) ∧
      l1VecNorm (β • sparsePrefixVec d k) / l1VecNorm c ≤ (k : ℝ) / d := by
  have habs := isL1MinCoeff_sparsePrefixVec_abs_le_one hk hkd hc hβ
  have ha2 := l2VecNorm_sparsePrefixVec hkd
  have hc2 := l2VecNorm_of_isCornerVec hc
  have ha1 := l1VecNorm_sparsePrefixVec hkd
  have hc1 := l1VecNorm_of_isCornerVec hc
  constructor
  · rw [l2VecNorm_smul, ha2, hc2, Real.sqrt_div (Nat.cast_nonneg k)]
    have hle : |β| * √k ≤ 1 * √k := mul_le_mul_of_nonneg_right habs (Real.sqrt_nonneg _)
    rw [one_mul] at hle
    exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
  · rw [l1VecNorm_smul, ha1, hc1]
    have hle : |β| * k ≤ 1 * k := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg k)
    rw [one_mul] at hle
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- On the sparse axis `a = (1_k, 0_{d-k})'` itself, the normalized projection ratio is `1`, in
contrast with the `O(√(k / d))` collapse for corner vectors. -/
theorem l2Proj_sparsePrefixVec_self_norm_ratio {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    l2VecNorm (l2Proj (sparsePrefixVec d k) (sparsePrefixVec d k)) /
      l2VecNorm (sparsePrefixVec d k) = 1 := by
  have hne := sparsePrefixVec_ne_zero hk hkd
  rw [l2Proj_self hne, div_self (l2VecNorm_pos_of_ne_zero hne).ne']

/-- Item (b), TSVD corner axis alignment: a corner principal axis `c₁ ∈ {-1, 1}^d` recovers
itself at unit norm ratio under Euclidean projection, and its `l_1` projection captures the full
`l_1` norm of every vector `y` in the `c₁`-orthant (`∀ i, 0 ≤ c₁ i * y i`). -/
theorem l2Proj_corner_self_norm_ratio {d : ℕ} (hd : 1 ≤ d) {c₁ : Fin d → ℝ}
    (hc : IsCornerVec c₁) :
    l2VecNorm (l2Proj c₁ c₁) / l2VecNorm c₁ = 1 := by
  have hne : c₁ ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, hd⟩
    simp only [Pi.zero_apply] at h
    rcases hc ⟨0, hd⟩ with h1 | hm1 <;> linarith
  rw [l2Proj_self hne, div_self (l2VecNorm_pos_of_ne_zero hne).ne']

/-- In TSVD, projecting a vector `y` lying in the `c₁`-orthant (`∀ i, 0 ≤ c₁ i * y i`) onto
the corner vector `c₁ ∈ {-1, 1}^d` preserves the entire `l_1` norm: `‖Q_{c₁} y‖_1 = ‖y‖_1`. -/
theorem l1Proj_corner_of_orthant {d : ℕ} (hd : 1 ≤ d) {c₁ y : Fin d → ℝ}
    (hc : IsCornerVec c₁) (hy : ∀ i : Fin d, 0 ≤ c₁ i * y i) :
    l1VecNorm (l1Proj c₁ y) = l1VecNorm y := by
  have hne : c₁ ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, hd⟩
    simp only [Pi.zero_apply] at h
    rcases hc ⟨0, hd⟩ with h1 | hm1 <;> linarith
  rw [l1VecNorm_l1Proj hne y, l1Dual_of_isCornerVec hc, l1VecNorm_eq_sum, dotProduct]
  have hsum : ∑ i : Fin d, c₁ i * y i = ∑ i : Fin d, |y i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnonneg : 0 ≤ c₁ i * y i := hy i
    rw [← abs_of_nonneg hnonneg, abs_mul, abs_of_isCornerVec hc i, one_mul]
  rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]

private noncomputable def cornerSignFlip {d : ℕ} {c₁ : Fin d → ℝ} (hc : IsCornerVec c₁) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 (fun i ↦ c₁ i * y i)
  invFun y := WithLp.toLp 2 (fun i ↦ c₁ i * y i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]
  left_inv y := by
    ext i
    simp [← mul_assoc, ← sq, sq_of_isCornerVec hc i]
  right_inv y := by
    ext i
    simp [← mul_assoc, ← sq, sq_of_isCornerVec hc i]
  norm_map' y := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |c₁ i * y i| ^ 2 = |y i| ^ 2
    rw [sq_abs, sq_abs, mul_pow, sq_of_isCornerVec hc i, one_mul]

/-- The `2^d` corner orthants `{y ∈ hypercube d a | ∀ i, 0 ≤ c₁ i * y i}` are congruent via a
volume-preserving sign-flip involution and each has Lebesgue volume `a ^ d`. -/
theorem volume_hypercube_orthant_eq (d : ℕ) {a : ℝ} (ha : 0 ≤ a) {c₁ : Fin d → ℝ}
    (hc : IsCornerVec c₁) :
    (MeasureTheory.volume
      {y ∈ hypercube d a | ∀ i : Fin d, 0 ≤ c₁ i * y i}).toReal = a ^ d := by
  let e := cornerSignFlip hc
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    LinearIsometryEquiv.measurePreserving e
  let posOrth : Set (EuclideanSpace ℝ (Fin d)) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc 0 a
  have hmeas : MeasurableSet posOrth := by
    refine MeasurableSet.preimage ?_ (PiLp.volume_preserving_ofLp (Fin d)).measurable
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have he (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) : (e y) i = c₁ i * y i := rfl
  have hpre : {y ∈ hypercube d a | ∀ i : Fin d, 0 ≤ c₁ i * y i} = e ⁻¹' posOrth := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_hypercube_iff_abs, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, true_implies, posOrth]
    simp_rw [he]
    constructor
    · rintro ⟨habs, hpos⟩ i
      refine ⟨hpos i, ?_⟩
      calc
        c₁ i * y i ≤ |c₁ i * y i| := le_abs_self _
        _ = |y i| := by rw [abs_mul, abs_of_isCornerVec hc i, one_mul]
        _ ≤ a := habs i
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ (h i).1⟩
      obtain ⟨h0, ha_le⟩ := h i
      rw [← one_mul |y i|, ← abs_of_isCornerVec hc i, ← abs_mul, abs_of_nonneg h0]
      exact ha_le
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal ha]

end AngleAndProjections

end

end Papers.arxiv_2410_15231
