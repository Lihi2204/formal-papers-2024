module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Bar, Vladimir Pozdnyakov, "High
   Dimensional Space Oddity", arXiv:2409.13046 (v2), https://arxiv.org/abs/2409.13046. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_13046.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Geometry.Sphere.Cap
import PaperLib.Geometry.Sphere.CapMeasure
import PaperLib.Geometry.Sphere.CapVolume
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Beta
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Cube-Vertex Ball Arrangements, Spherical Caps, and Light Shadows

Formalizes Sections 1–4 of Bar and Pozdnyakov, *High Dimensional Space Oddity*
(`arXiv:2409.13046v2`), under standard Lean axioms.

## Main declarations
* `norm_of_mem_cubeVertices`, `unitCube_subset_closedBall_sqrt`,
  `unitCube_inter_circumscribingSphere_eq_cubeVertices`,
  `vertexBallArrangement_one_subset_outerCube`, `innerTangentSphere_inter_sphere_vertex`,
  `innerTangentBall_subset_outerCube_iff`, `innerTangentSphere_subset_outerCube_iff`,
  `tendsto_volume_innerTangentBall_inter_outerCube_div`,
  `tendsto_volume_innerTangentBall_diff_outerCube_div`.
* `originLine_inter_vertexBallArrangement_nonempty_iff`, `totalShadow_eq_biUnion_ballRayShadow`,
  `pairwise_disjoint_closedBall_cubeVertices_iff`, `blockedLightFraction_one_one`,
  `blockedLightFraction_two_one`.
* `sphereDotCap_eq_sphereAngleCap`, `sphereChordCap_eq_sphereAngleCap`, `hypersphereArea_eq`,
  `smallCapArea_eq`, `ballRayShadow_eq_sphereAngleCap`, `singleBallShadowFraction_eq`,
  `blockedLightFraction_three_one`, `blockedLightFraction_three_one_mem_Ioo`,
  `regularizedIncompleteBeta_half_le`, `tendsto_blockedLightFraction_of_fixed_radius`,
  `singleBallShadowFraction_le_half_or_eq_one`,
  `not_exists_radii_tendsto_singleBallShadowFraction_three_quarters`.

## Source correspondence
* `SpaceOddity.tex` lines 99–168, 191–268: cube-vertex arrangements, Steele's tangent ball and
  sphere, spherical cap formulas, single-ball and total shadows, and fixed-radius vanishing.

## Formalization Notes
* `arXiv:2409.13046v2`: `unnormalized_dotCap_ne_chordCap_counterexample`,
  `unnormalized_angleCap_ne_chordCap_counterexample`,
  `singleBallShadowFraction_ne_linear_arg_counterexample`,
  `regularizedIncompleteBeta_gt_unadjusted_bound_counterexample`, and
  `not_exists_radii_tendsto_singleBallShadowFraction_three_quarters`; see
  `Papers/arxiv_2409_13046/README.md`.
-/

public section

namespace Papers.arxiv_2409_13046

open MeasureTheory ProbabilityTheory Filter Set Metric TauCeti TauCeti.Probability
open scoped Real InnerProductSpace ENNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem sqrt_nat_pos {n : ℕ} (hn : 1 ≤ n) : 0 < √n :=
  Real.sqrt_pos.mpr (by exact_mod_cast hn)

private def boolToVertex {n : ℕ} (b : Fin n → Bool) : Euc n :=
  euclideanOfCoords fun i ↦ if b i then 1 else -1

private theorem boolToVertex_injective (n : ℕ) : Function.Injective (boolToVertex (n := n)) := by
  intro b₁ b₂ h
  funext i
  have hi := congrArg (· i) h
  simp only [boolToVertex, euclideanOfCoords_apply] at hi
  cases h₁ : b₁ i
  · cases h₂ : b₂ i
    · rfl
    · simp only [h₁, h₂] at hi
      norm_num at hi
  · cases h₂ : b₂ i
    · simp only [h₁, h₂] at hi
      norm_num at hi
    · rfl

private theorem range_boolToVertex (n : ℕ) : range (boolToVertex (n := n)) = cubeVertices n := by
  ext v
  simp only [mem_range, mem_cubeVertices_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩ i
    subst hb
    simp only [boolToVertex, euclideanOfCoords_apply]
    cases b i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro hv
    refine ⟨fun i ↦ decide (v i = 1), ?_⟩
    ext i
    rcases hv i with hi | hi
    · simp [boolToVertex, hi]
    · simp only [boolToVertex, euclideanOfCoords_apply, hi]
      norm_num

private theorem finite_cubeVertices (n : ℕ) : (cubeVertices n).Finite :=
  range_boolToVertex n ▸ finite_range _

private theorem ncard_cubeVertices (n : ℕ) : (cubeVertices n).ncard = 2 ^ n := by
  rw [← range_boolToVertex, ncard_range_of_injective (boolToVertex_injective n)]
  simp [Nat.card_eq_fintype_card]

/-- Every vertex in `cubeVertices n` has Euclidean norm $\sqrt{n}$. -/
theorem norm_of_mem_cubeVertices {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) : ‖v‖ = √n := by
  have hsq (i : Fin n) : (v i) ^ 2 = 1 := by
    rcases mem_cubeVertices_iff.mp hv i with h | h
    · simp [h]
    · simp [h]
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs, hsq]

private theorem mem_sphere_of_mem_cubeVertices {n : ℕ} {v : Euc n} (hv : v ∈ cubeVertices n) :
    v ∈ sphere 0 (√n) := by
  rw [mem_sphere, dist_zero_right]
  exact norm_of_mem_cubeVertices hv

private theorem cubeVertices_subset_circumscribingSphere (n : ℕ) :
    cubeVertices n ⊆ circumscribingSphere n :=
  fun _ hv ↦ mem_circumscribingSphere_iff.mpr (norm_of_mem_cubeVertices hv)

/-- Every vertex in `cubeVertices n` belongs to `unitCube n`. -/
theorem cubeVertices_subset_unitCube (n : ℕ) : cubeVertices n ⊆ unitCube n := by
  intro v hv
  refine mem_unitCube_iff.mpr fun i ↦ ?_
  rcases mem_cubeVertices_iff.mp hv i with h | h
  · simp [h]
  · simp [h]

/-- The cube `unitCube n = [-1, 1]^n` is contained in the closed ball of radius $\sqrt{n}$. -/
theorem unitCube_subset_closedBall_sqrt (n : ℕ) :
    unitCube n ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (√n) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hcoord (i : Fin n) : ‖x i‖ ^ 2 ≤ (1 : ℝ) := by
    rcases mem_unitCube_iff.mp hx i with ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
  simp

/-- The circumscribing sphere $S^{n-1}(\sqrt{n})$ intersects `unitCube n = [-1, 1]^n` in
`cubeVertices n`. -/
theorem unitCube_inter_circumscribingSphere_eq_cubeVertices (n : ℕ) :
    unitCube n ∩ circumscribingSphere n = cubeVertices n := by
  ext x
  simp only [mem_inter_iff, mem_circumscribingSphere_iff]
  refine ⟨fun ⟨hx_cube, hx_norm⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hcoord_le (i : Fin n) : 0 ≤ 1 - x i ^ 2 := by
      rcases mem_unitCube_iff.mp hx_cube i with ⟨hlo, hhi⟩
      nlinarith
    have hsum_sq : ∑ i : Fin n, x i ^ 2 = (n : ℝ) := by
      have hsq : ‖x‖ ^ 2 = (n : ℝ) := by
        rw [hx_norm, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hzero : ∑ i : Fin n, (1 - x i ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_sq]
      simp
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hcoord_le i).mp hzero
    refine mem_cubeVertices_iff.mpr fun i ↦ ?_
    have hi : x i ^ 2 = 1 := by
      linarith [hall i (Finset.mem_univ i)]
    exact sq_eq_one_iff.mp hi
  · exact ⟨cubeVertices_subset_unitCube n hx, norm_of_mem_cubeVertices hx⟩

/-- Unit closed balls at `cubeVertices n` lie inside `outerCube n`. -/
theorem vertexBallArrangement_one_subset_outerCube (n : ℕ) :
    vertexBallArrangement n 1 ⊆ outerCube n := by
  intro x hx
  rcases mem_vertexBallArrangement_iff.mp hx with ⟨v, hv, hxv⟩
  rw [mem_closedBall, dist_eq_norm] at hxv
  rw [mem_outerCube_iff]
  intro i
  rcases abs_le.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - v) i).trans hxv)
    with ⟨hl, hu⟩
  rcases mem_cubeVertices_iff.mp hv i with hvi | hvi
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- The open origin ball of radius $\sqrt{n} - 1$ is disjoint from every unit vertex ball. -/
theorem disjoint_openInnerBall_closedBall_vertex {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) :
    Disjoint (ball (0 : EuclideanSpace ℝ (Fin n)) (√n - 1)) (closedBall v 1) := by
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_ball, dist_zero_right] at hx₁
  rw [mem_closedBall, dist_eq_norm] at hx₂
  have htri : ‖v‖ ≤ ‖x‖ + ‖x - v‖ := by
    simpa [norm_sub_rev] using norm_add_le x (v - x)
  linarith [norm_of_mem_cubeVertices hv, htri]

/-- Tangency of `innerTangentSphere n` with each unit vertex sphere at $(1 - n^{-1/2}) v$. -/
theorem innerTangentSphere_inter_sphere_vertex {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ cubeVertices n) :
    innerTangentSphere n ∩ sphere v 1 = {(1 - (√n)⁻¹) • v} := by
  have hsqrt_pos := sqrt_nat_pos hn
  have hvn := norm_of_mem_cubeVertices hv
  have h1 : 1 ≤ √n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  let p := (1 - (√n)⁻¹) • v
  have hp_norm : ‖p‖ = √n - 1 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)), hvn,
      sub_mul, one_mul, inv_mul_cancel₀ hsqrt_pos.ne']
  ext x
  simp only [mem_inter_iff, mem_innerTangentSphere_iff, mem_sphere, dist_eq_norm, mem_singleton_iff]
  refine ⟨fun ⟨hx_norm, hxv⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hinner : ⟪x, v⟫_ℝ = √n * (√n - 1) := by
      have hsub := norm_sub_sq_real x v
      rw [hxv, hx_norm, hvn] at hsub
      linarith
    have hxp_sq : ‖x - p‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx_norm, hp_norm, inner_smul_right, hinner]
      field_simp [hsqrt_pos.ne']
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hxp_sq))
  · subst h
    refine ⟨hp_norm, ?_⟩
    have hpv : p - v = -((√n)⁻¹ • v) := by
      simp only [p, sub_smul, one_smul]
      abel
    rw [hpv, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), hvn,
      inv_mul_cancel₀ hsqrt_pos.ne']

/-- `innerTangentBall n` is contained in `outerCube n = [-2, 2]^n` if and only if $n \le 9$. -/
theorem innerTangentBall_subset_outerCube_iff (n : ℕ) :
    innerTangentBall n ⊆ outerCube n ↔ n ≤ 9 := by
  have hsqrt9 : √9 = (3 : ℝ) := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun hsub ↦ ?_, fun hn x hx ↦ ?_⟩
  · by_contra hn
    let i₀ : Fin n := ⟨0, by omega⟩
    have hgt : 3 < √n :=
      (Real.lt_sqrt (by norm_num)).mpr (by exact_mod_cast (show 9 < n by omega))
    let x : Euc n := (√n - 1) • EuclideanSpace.single i₀ (1 : ℝ)
    have hx_mem : x ∈ innerTangentBall n := by
      rw [mem_innerTangentBall_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have hx_coord : x i₀ = √n - 1 := by
      simp [x]
    linarith [(mem_outerCube_iff.mp (hsub hx_mem) i₀).2, hx_coord]
  · rw [mem_innerTangentBall_iff] at hx
    rw [mem_outerCube_iff]
    intro i
    have hle : √n ≤ 3 := (Real.sqrt_le_sqrt (by exact_mod_cast hn)).trans_eq hsqrt9
    have hi_le : |x i| ≤ ‖x‖ := by
      simpa using PiLp.norm_apply_le x i
    exact abs_le.mp (by linarith)

/-- `innerTangentSphere n` is contained in `outerCube n = [-2, 2]^n` if and only if $n \le 9$. -/
theorem innerTangentSphere_subset_outerCube_iff (n : ℕ) :
    innerTangentSphere n ⊆ outerCube n ↔ n ≤ 9 := by
  refine ⟨fun hsub ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hn
    let i₀ : Fin n := ⟨0, by omega⟩
    have hgt : 3 < √n :=
      (Real.lt_sqrt (by norm_num)).mpr (by exact_mod_cast (show 9 < n by omega))
    let x : Euc n := (√n - 1) • EuclideanSpace.single i₀ (1 : ℝ)
    have hx_mem : x ∈ innerTangentSphere n := by
      rw [mem_innerTangentSphere_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have hx_coord : x i₀ = √n - 1 := by
      simp [x]
    linarith [(mem_outerCube_iff.mp (hsub hx_mem) i₀).2, hx_coord]
  · refine Subset.trans ?_ ((innerTangentBall_subset_outerCube_iff n).mpr hn)
    rw [innerTangentSphere_def, innerTangentBall_def]
    exact sphere_subset_closedBall

private theorem measurableSet_outerCube (n : ℕ) : MeasurableSet (outerCube n) := by
  have hpre : outerCube n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.pi univ (fun _ : Fin n ↦ Icc (-2 : ℝ) 2) := by
    ext x
    simp only [mem_outerCube_iff, mem_preimage, Set.mem_pi, mem_univ, forall_const]
    rfl
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable

private theorem volume_outerCube (n : ℕ) : volume (outerCube n) = ENNReal.ofReal 4 ^ n := by
  have hpre : outerCube n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.pi univ (fun _ : Fin n ↦ Icc (-2 : ℝ) 2) := by
    ext x
    simp only [mem_outerCube_iff, mem_preimage, Set.mem_pi, mem_univ, forall_const]
    rfl
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)
  rw [hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc, show (2 : ℝ) - -2 = 4 by norm_num]

private theorem gamma_half_add_one_le (n : ℕ) : Real.Gamma ((n : ℝ) / 2 + 1) ≤
    ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n / 2 + 1 : ℕ) / rexp 1) ^ (n / 2) := by
  let k := n / 2
  let m := k + 1
  have hfact : Real.Gamma ((n : ℝ) / 2 + 1) ≤ (Nat.factorial m : ℝ) := by
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have heven : ((2 * k : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 := by
        push_cast
        ring
      rw [show j = k by omega, heven, Real.Gamma_nat_eq_factorial]
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    · have hodd : ((2 * k + 1 : ℕ) : ℝ) / 2 + 1 = ((k : ℝ) + 1) + 1 / 2 := by
        push_cast
        ring
      rw [show j = k by omega, hodd]
      have h := (div_le_iff₀ (Real.Gamma_pos_of_pos (by positivity))).mp
        (Gamma_add_half_div_Gamma_le_sqrt (by positivity : (0 : ℝ) < (k : ℝ) + 1))
      have hsq : √((k : ℝ) + 1) ≤ m :=
        (Real.sqrt_le_left (by positivity)).mpr (by
          dsimp only [m]
          push_cast
          nlinarith)
      rw [Real.Gamma_nat_eq_factorial] at h
      refine h.trans ((mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq ?_)
      dsimp only [m]
      push_cast [Nat.factorial_succ]
      ring
  have hst := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at hst
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hst
  have hm_sq : √m ≤ (m : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr (by
      dsimp only [m]
      push_cast
      nlinarith)
  refine hfact.trans (hst.trans ?_)
  have hrew : (rexp 1 / √2) * (√2 * √m * ((m / rexp 1) * (m / rexp 1) ^ k)) =
      m * √m * (m / rexp 1) ^ k := by
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.exp_pos 1).ne']
  rw [Real.sqrt_mul zero_le_two, pow_succ', hrew, sq]
  dsimp only [m]
  gcongr

/-- As $n \to \infty$, the fraction of `innerTangentBall n` inside `outerCube n` tends to `0`. -/
theorem tendsto_volume_innerTangentBall_inter_outerCube_div : Tendsto (fun n : ℕ ↦
    volume.real (innerTangentBall n ∩ outerCube n) / volume.real (innerTangentBall n))
    atTop (𝓝 0) := by
  let q : ℝ := 160032 / 166617
  have hsq_lt : √q < 1 := by
    simpa using Real.sqrt_lt_sqrt (by positivity) (by norm_num [q] : q < 1)
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg q) hsq_lt
  have h1 := tendsto_self_mul_const_pow_of_lt_one (Real.sqrt_nonneg q) hsq_lt
  have hlim_k : Tendsto (fun k : ℕ ↦ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k) atTop (𝓝 0) := by
    refine (show Tendsto (fun k : ℕ ↦ 4 * ((k : ℝ) * √q ^ k + √q ^ k) ^ 2) atTop (𝓝 0) by
      simpa using ((h1.add h0).pow 2).const_mul 4).congr fun k ↦ ?_
    rw [show ((k : ℝ) * √q ^ k + √q ^ k) ^ 2 = (k + 1) ^ 2 * (√q ^ 2) ^ k by ring,
      Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hlim : Tendsto (fun n : ℕ ↦ 4 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * q ^ (n / 2)) atTop (𝓝 0) :=
    hlim_k.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 10000] with n hn
  let k := n / 2
  have hk : 5000 ≤ k := by omega
  have hk_real : (5000 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt_ge : (100 : ℝ) ≤ √(2 * k : ℕ) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)).symm ▸
      Real.sqrt_le_sqrt (by exact_mod_cast (show 10000 ≤ 2 * k by omega))
  have hrad_ge : √(2 * k : ℕ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_div_le n 2)
  have hnum : volume.real (innerTangentBall n ∩ outerCube n) ≤ 4 * (16 : ℝ) ^ k := by
    refine (measureReal_mono inter_subset_right ?_).trans ?_
    · rw [volume_outerCube]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · rw [Measure.real_def, volume_outerCube, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num)]
      refine (pow_le_pow_right₀ (by norm_num) (show n ≤ 2 * k + 1 by omega)).trans_eq ?_
      rw [pow_succ', pow_mul]
      norm_num
  have hden : π ^ k * ((9801 / 5000 : ℝ) * k) ^ k / Real.Gamma ((n : ℝ) / 2 + 1) ≤
      volume.real (innerTangentBall n) := by
    have hpi : π ^ k ≤ π ^ ((n : ℝ) / 2) :=
      Real.rpow_natCast π k ▸
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
          (by linarith [show (2 * k : ℝ) ≤ n by exact_mod_cast Nat.mul_div_le n 2])
    have hrpow : ((9801 / 5000 : ℝ) * k) ^ k ≤ (√n - 1) ^ n := by
      have hrew : ((9801 / 5000 : ℝ) * k) ^ k = ((99 / 100 : ℝ) * √(2 * k : ℕ)) ^ (2 * k) := by
        rw [pow_mul, mul_pow (99 / 100), Real.sq_sqrt (by positivity)]
        congr 1
        push_cast
        ring
      rw [hrew]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) (2 * k)).trans
        (pow_le_pow_right₀ (by linarith) (Nat.mul_div_le n 2))
    have hball : unitBallVolume n * (√n - 1) ^ n ≤ volume.real (innerTangentBall n) := by
      rw [innerTangentBall_def, ← volume_real_ball_euclideanSpace_of_pos n (by linarith)]
      exact measureReal_mono ball_subset_closedBall (isCompact_closedBall _ _).measure_lt_top.ne
    refine ((div_le_div_of_nonneg_right (mul_le_mul hpi hrpow (by positivity) (by positivity))
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2 + 1)).le).trans_eq ?_).trans
      hball
    rw [unitBallVolume_def]
    ring
  have hpie : (17 / 2 : ℝ) ≤ π * rexp 1 := by
    have hexp := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    nlinarith [Real.pi_gt_d4]
  have hk_step : ((k + 1 : ℕ) : ℝ) ≤ (5001 / 5000 : ℝ) * k := by
    push_cast
    linarith
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 * (((5001 / 5000 : ℝ) * k) / rexp 1) ^ k :=
    (gamma_half_add_one_le n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hk_step (by positivity)) k) (by positivity))
  refine (div_le_div₀ (by positivity) hnum (div_pos (by positivity)
    (Real.Gamma_pos_of_pos (by positivity))) hden).trans ?_
  rw [div_div_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity))
    (by positivity)).trans ?_
  have hfrac : 16 * (((5001 / 5000 : ℝ) * k) / rexp 1) / (π * ((9801 / 5000 : ℝ) * k)) =
      (80016 / 9801) / (π * rexp 1) := by
    field_simp [(show (k : ℝ) ≠ 0 by positivity), (Real.exp_pos 1).ne', Real.pi_pos.ne']
    ring
  have hcomb : 4 * (16 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) ^ 2 *
      (((5001 / 5000 : ℝ) * k) / rexp 1) ^ k) / (π ^ k * ((9801 / 5000 : ℝ) * k) ^ k) =
      4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (16 * (((5001 / 5000 : ℝ) * k) / rexp 1) /
        (π * ((9801 / 5000 : ℝ) * k))) ^ k := by
    simp only [div_pow, mul_pow]
    ring
  rw [hcomb, hfrac]
  gcongr
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpie).trans_eq (by norm_num [q])

/-- As $n \to \infty$, the volume fraction of `innerTangentBall n` lying outside `outerCube n`
tends to `1`. -/
theorem tendsto_volume_innerTangentBall_diff_outerCube_div : Tendsto (fun n : ℕ ↦
    volume.real (innerTangentBall n \ outerCube n) / volume.real (innerTangentBall n))
    atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ 1 -
      volume.real (innerTangentBall n ∩ outerCube n) / volume.real (innerTangentBall n))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_volume_innerTangentBall_inter_outerCube_div
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1lt : (1 : ℝ) < √n :=
    (Real.lt_sqrt zero_le_one).mpr (by exact_mod_cast (show 1 < n by omega))
  have hrad : 0 < √n - 1 := sub_pos.mpr h1lt
  have hfin_ball : volume (innerTangentBall n) ≠ ⊤ := by
    rw [innerTangentBall_def]
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  have hfin_diff : volume (innerTangentBall n \ outerCube n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_ball (measure_mono sdiff_subset)
  have hfin_inter : volume (innerTangentBall n ∩ outerCube n) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_ball (measure_mono inter_subset_left)
  have hinter_meas : MeasurableSet (innerTangentBall n ∩ outerCube n) := by
    rw [innerTangentBall_def]
    exact isClosed_closedBall.measurableSet.inter (measurableSet_outerCube n)
  have hunit_pos : 0 < unitBallVolume n := by
    rw [unitBallVolume_def]
    exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hball_pos : 0 < volume.real (innerTangentBall n) := by
    have hle : unitBallVolume n * (√n - 1) ^ n ≤ volume.real (innerTangentBall n) := by
      rw [innerTangentBall_def, ← volume_real_ball_euclideanSpace_of_pos n hrad]
      exact measureReal_mono ball_subset_closedBall (isCompact_closedBall _ _).measure_lt_top.ne
    exact (mul_pos hunit_pos (pow_pos hrad n)).trans_le hle
  have hdisj : Disjoint (innerTangentBall n \ outerCube n) (innerTangentBall n ∩ outerCube n) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
  have hsum : volume.real (innerTangentBall n) =
      volume.real (innerTangentBall n \ outerCube n) +
        volume.real (innerTangentBall n ∩ outerCube n) := by
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_add hfin_diff hfin_inter,
      ← measure_union hdisj hinter_meas, sdiff_union_inter]
  have hball_ne : volume.real (innerTangentBall n) ≠ 0 := hball_pos.ne'
  field_simp [hball_ne]
  linarith

/-- `originLine x` meets `vertexBallArrangement n r` iff `originRay x` meets a vertex ball. -/
theorem originLine_inter_vertexBallArrangement_nonempty_iff {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    (originLine x ∩ vertexBallArrangement n r).Nonempty ↔
      ∃ v ∈ cubeVertices n, (originRay x ∩ closedBall v r).Nonempty := by
  refine ⟨fun ⟨_, hz_line, hz_arr⟩ ↦ ?_, fun ⟨v, hv, _, hz_ray, hzv⟩ ↦ ?_⟩
  · rcases mem_originLine_iff.mp hz_line with ⟨t, rfl⟩
    rcases mem_vertexBallArrangement_iff.mp hz_arr with ⟨v, hv, hzv⟩
    rcases le_or_gt 0 t with ht | ht
    · exact ⟨v, hv, t • x, mem_originRay_iff.mpr ⟨t, ht, rfl⟩, hzv⟩
    · refine ⟨-v, neg_mem_cubeVertices_iff.mpr hv, (-t) • x,
        mem_originRay_iff.mpr ⟨-t, by linarith, rfl⟩, ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hzv ⊢
      have hneg : (-t) • x - -v = -(t • x - v) := by
        rw [neg_smul]
        abel
      rwa [hneg, norm_neg]
  · rcases mem_originRay_iff.mp hz_ray with ⟨t, _, rfl⟩
    exact ⟨t • x, mem_originLine_iff.mpr ⟨t, rfl⟩, mem_vertexBallArrangement_iff.mpr ⟨v, hv, hzv⟩⟩

/-- `totalShadow n r` is the union over `v ∈ cubeVertices n` of `ballRayShadow v r`. -/
theorem totalShadow_eq_biUnion_ballRayShadow (n : ℕ) (r : ℝ) :
    totalShadow n r = ⋃ v ∈ cubeVertices n, ballRayShadow v r := by
  ext x
  simp only [mem_totalShadow_iff, originLine_inter_vertexBallArrangement_nonempty_iff,
    mem_iUnion, mem_ballRayShadow_iff]
  exact ⟨fun ⟨hx, v, hv, hray⟩ ↦ ⟨v, hv, hx, hray⟩, fun ⟨v, hv, hx, hray⟩ ↦ ⟨hx, v, hv, hray⟩⟩

/-- Distinct vertices of `cubeVertices n` lie at Euclidean distance at least `2`. -/
theorem two_le_dist_of_mem_cubeVertices {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ cubeVertices n) (hv : v ∈ cubeVertices n) (huv : u ≠ v) : 2 ≤ dist u v := by
  have ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ v i := by
    by_contra hall
    push Not at hall
    exact huv (PiLp.ext hall)
  have habs : |u i - v i| = 2 := by
    rcases mem_cubeVertices_iff.mp hu i with hui | hui
    · rcases mem_cubeVertices_iff.mp hv i with hvi | hvi
      · exact absurd (hui.trans hvi.symm) hi
      · rw [hui, hvi]
        norm_num
    · rcases mem_cubeVertices_iff.mp hv i with hvi | hvi
      · rw [hui, hvi]
        norm_num
      · exact absurd (hui.trans hvi.symm) hi
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs, habs] using PiLp.norm_apply_le (u - v) i

/-- Any two vertices in `cubeVertices n` have Euclidean distance at most $2\sqrt{n}$. -/
theorem dist_le_two_mul_sqrt_of_mem_cubeVertices {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ cubeVertices n) (hv : v ∈ cubeVertices n) : dist u v ≤ 2 * √n := by
  rw [dist_eq_norm]
  linarith [norm_sub_le u v, norm_of_mem_cubeVertices hu, norm_of_mem_cubeVertices hv]

/-- Antipodal vertices `v` and `-v` in `cubeVertices n` achieve distance $2\sqrt{n}$. -/
theorem dist_neg_self_of_mem_cubeVertices {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ cubeVertices n) : dist v (-v) = 2 * √n := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_of_nonneg zero_le_two,
    norm_of_mem_cubeVertices hv]

/-- For $n \ge 1$, there exist adjacent vertices in `cubeVertices n` at Euclidean distance `2`. -/
theorem exists_mem_cubeVertices_dist_eq_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ u ∈ cubeVertices n, ∃ v ∈ cubeVertices n, u ≠ v ∧ dist u v = 2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let u := onesVertex n
  let v : Euc n := euclideanOfCoords fun i ↦ if i = i₀ then -1 else 1
  have hv : v ∈ cubeVertices n := by
    refine mem_cubeVertices_iff.mpr fun i ↦ ?_
    simp only [v, euclideanOfCoords_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have huv : u ≠ v := by
    intro h
    have hi := congrArg (· i₀) h
    simp only [u, onesVertex_apply, v, euclideanOfCoords_apply, ↓reduceIte] at hi
    norm_num at hi
  have hterm (i : Fin n) : (u i - v i) ^ 2 = if i = i₀ then 4 else 0 := by
    simp only [u, onesVertex_apply, v, euclideanOfCoords_apply]
    split_ifs
    · norm_num
    · norm_num
  refine ⟨u, onesVertex_mem_cubeVertices n, v, hv, huv, ?_⟩
  have hsum : (∑ i : Fin n, ‖(u - v) i‖ ^ 2) = 2 ^ 2 := by
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hterm]
    norm_num
  rw [dist_eq_norm, EuclideanSpace.norm_eq, hsum, Real.sqrt_sq (by norm_num)]

/-- For $n \ge 1$, closed radius-`r` balls at distinct vertices are disjoint iff $r < 1$. -/
theorem pairwise_disjoint_closedBall_cubeVertices_iff {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    (∀ u ∈ cubeVertices n, ∀ v ∈ cubeVertices n, u ≠ v →
      Disjoint (closedBall u r) (closedBall v r)) ↔ r < 1 := by
  refine ⟨fun hdisj ↦ ?_, fun hr u hu v hv huv ↦ disjoint_left.mpr fun x hxu hxv ↦ ?_⟩
  · by_contra hr
    obtain ⟨u, hu, v, hv, huv, hdist⟩ := exists_mem_cubeVertices_dist_eq_two hn
    have hm (a b : Euc n) (hab : dist a b = 2) : (1 / 2 : ℝ) • (a + b) ∈ closedBall a r := by
      have hmid : (1 / 2 : ℝ) • (a + b) - a = (1 / 2 : ℝ) • (b - a) := by
        ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        ring
      rw [mem_closedBall, dist_eq_norm, hmid, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_sub_rev, ← dist_eq_norm, hab]
      linarith
    exact disjoint_left.mp (hdisj u hu v hv huv) (hm u v hdist)
      (by simpa [add_comm] using hm v u (dist_comm u v ▸ hdist))
  · rw [mem_closedBall] at hxu hxv
    have htri := dist_triangle u x v
    rw [dist_comm u x] at htri
    linarith [two_le_dist_of_mem_cubeVertices hu hv huv]

/-- Whenever $r \ge \sqrt{n}$, `totalShadow n r` equals `circumscribingSphere n`. -/
theorem totalShadow_eq_circumscribingSphere_of_sqrt_le (n : ℕ) {r : ℝ} (hr : √n ≤ r) :
    totalShadow n r = circumscribingSphere n := by
  ext x
  simp only [mem_totalShadow_iff]
  refine ⟨And.left, fun hx ↦ ⟨hx, 0, mem_originLine_iff.mpr ⟨0, zero_smul ℝ x⟩, ?_⟩⟩
  refine mem_vertexBallArrangement_iff.mpr ⟨onesVertex n, onesVertex_mem_cubeVertices n, ?_⟩
  rwa [mem_closedBall, dist_zero_left, norm_of_mem_cubeVertices (onesVertex_mem_cubeVertices n)]

/-- In dimension $n = 1$, unit balls at $\{-1, 1\}$ cover `circumscribingSphere 1`. -/
theorem totalShadow_one_one : totalShadow 1 1 = circumscribingSphere 1 :=
  totalShadow_eq_circumscribingSphere_of_sqrt_le 1 (by norm_num)

/-- In dimension $n = 2$, unit balls at $\{-1, 1\}^2$ cover `circumscribingSphere 2`. -/
theorem totalShadow_two_one : totalShadow 2 1 = circumscribingSphere 2 := by
  ext x
  simp only [mem_totalShadow_iff]
  refine ⟨And.left, fun hx ↦ ⟨hx, ?_⟩⟩
  rw [mem_circumscribingSphere_iff] at hx
  have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
    rw [hx]
    norm_num
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 2 := by
    have h1 := hx_norm_sq
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  let v : Euc 2 := euclideanOfCoords (fun i ↦ if 0 ≤ x i then (1 : ℝ) else -1)
  have hv : v ∈ cubeVertices 2 := by
    refine mem_cubeVertices_iff.mpr fun i ↦ ?_
    simp only [v, euclideanOfCoords_apply]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hxv (i : Fin 2) : x i * v i = |x i| := by
    simp only [v, euclideanOfCoords_apply]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h
      simp [abs_of_neg h]
  have hinner : ⟪x, v⟫_ℝ = |x 0| + |x 1| := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith [hxv 0, hxv 1]
  let t : ℝ := ⟪x, v⟫_ℝ / 2
  refine ⟨t • x, mem_originLine_iff.mpr ⟨t, rfl⟩, mem_vertexBallArrangement_iff.mpr ⟨v, hv, ?_⟩⟩
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sub_sq_real,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, RCLike.conj_to_real,
    hx_norm_sq, norm_of_mem_cubeVertices hv]
  simp only [t]
  have hinner_sq : ⟪x, v⟫_ℝ ^ 2 = 2 + 2 * (|x 0| * |x 1|) := by
    rw [hinner]
    nlinarith [sq_abs (x 0), sq_abs (x 1)]
  nlinarith [Real.sq_sqrt zero_le_two, hinner_sq, mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

/-- Equivalence of `sphereDotCap R (R * cos θ) v` and `sphereAngleCap R θ v` on $[0, \pi / 2]$. -/
theorem sphereDotCap_eq_sphereAngleCap {n : ℕ} {R θ : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ sphere 0 R) (hθ : θ ∈ Icc 0 (π / 2)) :
    sphereDotCap R (R * Real.cos θ) v = sphereAngleCap R θ v := by
  rw [mem_sphere, dist_zero_right] at hv
  ext x
  simp only [mem_sphereDotCap_iff, mem_sphereAngleCap_iff, and_congr_right_iff]
  intro hx
  rw [mem_sphere, dist_zero_right] at hx
  let y : ℝ := ⟪x, v⟫_ℝ / R ^ 2
  have hy_abs : |y| ≤ 1 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hR), div_le_one (sq_pos_of_pos hR)]
    refine (abs_real_inner_le_norm x v).trans_eq ?_
    rw [hx, hv]
    ring
  rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
  have hθ_pi : θ ≤ π := by linarith [hθ.2, Real.pi_pos]
  have hcos_iff : Real.cos θ ≤ y ↔ Real.arccos y ≤ θ :=
    ⟨fun hle ↦ (Real.arccos_le_arccos hle).trans_eq (Real.arccos_cos hθ.1 hθ_pi),
     fun hle ↦ (Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg y) hθ_pi hle).trans_eq
       (Real.cos_arccos hy_lo hy_hi)⟩
  rw [← hcos_iff, inner_smul_right, inv_mul_eq_div, le_div_iff₀ hR,
    show R * Real.cos θ * R = Real.cos θ * R ^ 2 by ring, ← le_div_iff₀ (sq_pos_of_pos hR)]

/-- Equivalence of `sphereChordCap R (2 * R * sin (θ / 2)) v` and `sphereAngleCap R θ v`. -/
theorem sphereChordCap_eq_sphereAngleCap {n : ℕ} {R θ : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ sphere 0 R) (hθ : θ ∈ Icc 0 (π / 2)) :
    sphereChordCap R (2 * R * Real.sin (θ / 2)) v = sphereAngleCap R θ v := by
  rw [← sphereDotCap_eq_sphereAngleCap hR hv hθ]
  rw [mem_sphere, dist_zero_right] at hv
  ext x
  simp only [mem_sphereChordCap_iff, mem_sphereDotCap_iff, and_congr_right_iff]
  intro hx
  rw [mem_sphere, dist_zero_right] at hx
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos] : θ / 2 ≤ π)
  have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul', Real.sin_sq]
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, hx, hv, inner_smul_right,
    inv_mul_eq_div, le_div_iff₀ hR, hcos_double]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Omitting pole normalization in the inner-product cap yields a set distinct from the chord cap
at $n = 2, R = 2, \theta = \pi / 3, v = (2, 0)$. -/
theorem unnormalized_dotCap_ne_chordCap_counterexample :
    let v : EuclideanSpace ℝ (Fin 2) := euclideanOfCoords ![2, 0]
    v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 ∧
      {x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 | 2 * Real.cos (π / 3) ≤ ⟪x, v⟫_ℝ} ≠
      sphereChordCap 2 (2 * 2 * Real.sin ((π / 3) / 2)) v := by
  intro v
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      show ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 2 ^ 2 by norm_num [v], Real.sqrt_sq (by norm_num)]
  let x : Euc 2 := euclideanOfCoords ![14 / 25, 48 / 25]
  have hx_sph : x ∈ sphere (0 : Euc 2) 2 := by
    rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      show ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 2 ^ 2 by norm_num [x], Real.sqrt_sq (by norm_num)]
  have hx_dot : x ∈ {y ∈ sphere (0 : Euc 2) 2 | 2 * Real.cos (π / 3) ≤ ⟪y, v⟫_ℝ} := by
    refine ⟨hx_sph, ?_⟩
    rw [Real.cos_pi_div_three, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [x, v]
  have hx_chord : x ∈ sphereChordCap 2 (2 * 2 * Real.sin ((π / 3) / 2)) v := heq ▸ hx_dot
  rw [mem_sphereChordCap_iff, show (π / 3) / 2 = π / 6 by ring, Real.sin_pi_div_six] at hx_chord
  have hx_dist : ‖x - v‖ = 12 / 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
      show ‖(x - v) 0‖ ^ 2 + ‖(x - v) 1‖ ^ 2 = (12 / 5) ^ 2 by norm_num [x, v],
      Real.sqrt_sq (by norm_num)]
  linarith [hx_chord.2, hx_dist]

/-- Omitting pole normalization in the angular cap also yields a set distinct from the chord cap
at $n = 2, R = 2, \theta = \pi / 3, v = (2, 0)$, and at $\theta = \pi / 2$ the chord radius
$2 R \sin(\theta / 2)$ exceeds $\sqrt{R}$. -/
theorem unnormalized_angleCap_ne_chordCap_counterexample :
    let v : EuclideanSpace ℝ (Fin 2) := euclideanOfCoords ![2, 0]
    v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 ∧
      {x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 | Real.arccos ⟪x, v⟫_ℝ ≤ π / 3} ≠
      sphereChordCap 2 (2 * 2 * Real.sin ((π / 3) / 2)) v ∧
      √(2 : ℝ) < 2 * 2 * Real.sin ((π / 2) / 2) := by
  intro v
  refine ⟨?_, fun heq ↦ ?_, ?_⟩
  · rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      show ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 2 ^ 2 by norm_num [v], Real.sqrt_sq (by norm_num)]
  · let x : Euc 2 := euclideanOfCoords ![14 / 25, 48 / 25]
    have hx_sph : x ∈ sphere (0 : Euc 2) 2 := by
      rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        show ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 2 ^ 2 by norm_num [x], Real.sqrt_sq (by norm_num)]
    have hinner : (1 : ℝ) ≤ ⟪x, v⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [x, v]
    have hx_ang : x ∈ {y ∈ sphere (0 : Euc 2) 2 | Real.arccos ⟪y, v⟫_ℝ ≤ π / 3} := by
      refine ⟨hx_sph, ?_⟩
      rw [Real.arccos_eq_zero.mpr hinner]
      linarith [Real.pi_pos]
    have hx_chord : x ∈ sphereChordCap 2 (2 * 2 * Real.sin ((π / 3) / 2)) v := heq ▸ hx_ang
    rw [mem_sphereChordCap_iff, show (π / 3) / 2 = π / 6 by ring, Real.sin_pi_div_six] at hx_chord
    have hx_dist : ‖x - v‖ = 12 / 5 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
        show ‖(x - v) 0‖ ^ 2 + ‖(x - v) 1‖ ^ 2 = (12 / 5) ^ 2 by norm_num [x, v],
        Real.sqrt_sq (by norm_num)]
    linarith [hx_chord.2, hx_dist]
  · rw [show (π / 2) / 2 = π / 4 by ring, Real.sin_pi_div_four]
    linarith [Real.sqrt_pos.mpr (zero_lt_two : (0 : ℝ) < 2)]

/-- Closed form `hypersphereArea n R = 2 * π ^ (n / 2) / Γ(n / 2) * R ^ (n - 1)` ($n \ge 1$). -/
theorem hypersphereArea_eq {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    hypersphereArea n R = 2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) * R ^ (n - 1) := by
  have hs := euclideanHausdorffMeasure_sphere (0 : Euc n) hR
  rw [← euclideanHausdorffMeasure_sphere_zero_one (E := Euc n),
    euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := Euc n),
    finrank_euclideanSpace_fin] at hs
  have hc_pos : 0 ≤ 2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) :=
    div_nonneg (by positivity)
      (Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hn) zero_lt_two)).le
  rw [hypersphereArea_def, hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le]

/-- For $n \ge 1$ and $R > 0$, `hypersphereArea n R` is strictly positive. -/
theorem hypersphereArea_pos {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    0 < hypersphereArea n R := by
  rw [hypersphereArea_eq hn hR]
  have := Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hn : (0 : ℝ) < n) zero_lt_two)
  positivity

/-- For $n \ge 1$ and $r \ge \sqrt{n}$, the fraction of blocked light equals `1`. -/
theorem blockedLightFraction_eq_one_of_sqrt_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : √n ≤ r) :
    blockedLightFraction n r = 1 := by
  rw [blockedLightFraction_def, totalShadow_eq_circumscribingSphere_of_sqrt_le n hr,
    circumscribingSphere_def, ← hypersphereArea_def,
    div_self (hypersphereArea_pos hn (sqrt_nat_pos hn)).ne']

/-- In dimension $n = 1$, unit balls at $\{-1, 1\}$ block a fraction `1` of the light. -/
theorem blockedLightFraction_one_one : blockedLightFraction 1 1 = 1 :=
  blockedLightFraction_eq_one_of_sqrt_le (by omega) (by norm_num)

/-- In dimension $n = 2$, unit balls at $\{-1, 1\}^2$ block a fraction `1` of the light. -/
theorem blockedLightFraction_two_one : blockedLightFraction 2 1 = 1 := by
  rw [blockedLightFraction_def, totalShadow_two_one, circumscribingSphere_def,
    ← hypersphereArea_def, div_self (hypersphereArea_pos (by omega) (by positivity)).ne']

/-- Euler beta integral representation of `regularizedIncompleteBeta` on $(0, 1)$. -/
theorem regularizedIncompleteBeta_eq_mul_intervalIntegral {α β z : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hz : z ∈ Ioo 0 1) :
    regularizedIncompleteBeta α β z = Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β) *
      ∫ u in (0 : ℝ)..z, u ^ (α - 1) * (1 - u) ^ (β - 1) := by
  rw [regularizedIncompleteBeta_def_of_mem_Icc hα hβ ⟨hz.1.le, hz.2.le⟩, beta,
    div_div_eq_mul_div]
  ring

private theorem measurableSet_sphereDotCap {n : ℕ} (R ε : ℝ) (v : Euc n) :
    MeasurableSet (sphereDotCap R ε v) := by
  rw [sphereDotCap_def]
  have hf : Continuous fun x : Euc n ↦ ⟪x, R⁻¹ • v⟫_ℝ := continuous_id.inner continuous_const
  exact isClosed_sphere.measurableSet.inter (isClosed_le continuous_const hf).measurableSet

private theorem preimage_smul_sphereDotCap {n : ℕ} {R ε : ℝ} (hR : 0 < R) (v : Euc n) :
    {u : sphere (0 : Euc n) 1 | R • (u : Euc n) ∈ sphereDotCap R ε v} =
      {u : sphere (0 : Euc n) 1 | ε ≤ ⟪v, (u : Euc n)⟫_ℝ} := by
  ext u
  have hRsph : R • (u : Euc n) ∈ sphere 0 R := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      show ‖(u : Euc n)‖ = 1 by simp, mul_one]
  change R • (u : Euc n) ∈ sphereDotCap R ε v ↔ ε ≤ ⟪v, (u : Euc n)⟫_ℝ
  rw [mem_sphereDotCap_iff, and_iff_right hRsph, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

private theorem hausdorff_sphere_toReal_eq_mul_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) {S : Set (Euc n)} (hSm : MeasurableSet S) (hS : S ⊆ sphere 0 R) :
    (μHE[n - 1] S).toReal = hypersphereArea n R *
      (uniformSphereMeasure (Euc n) {u : sphere (0 : Euc n) 1 | R • (u : Euc n) ∈ S}).toReal := by
  have hdim : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have hsph_rest := euclideanHausdorffMeasure_restrict_sphere (E := Euc n)
  rw [hdim] at hsph_rest
  have hpre_zero : ((fun u : Euc n ↦ (0 : Euc n) + R • u) ⁻¹' S) = (fun u ↦ R • u) ⁻¹' S := by
    ext u
    simp
  rw [show μHE[n - 1] S = ((μHE[n - 1] : Measure (Euc n)).restrict (sphere 0 R)) S by
      rw [Measure.restrict_apply hSm, inter_eq_self_of_subset_left hS],
    euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (n - 1) (0 : Euc n) hR, smul_apply,
    smul_eq_mul, Measure.map_apply (by fun_prop) hSm, hpre_zero,
    hsph_rest, Measure.map_apply measurable_subtype_coe (hSm.preimage (by fun_prop))]
  let A : Set (sphere (0 : Euc n) 1) := {u | R • (u : Euc n) ∈ S}
  change (ENNReal.ofReal R ^ (n - 1) * (volume : Measure (Euc n)).toSphere A).toReal =
    hypersphereArea n R * (uniformSphereMeasure (Euc n) A).toReal
  let c0 : ℝ := 2 * π ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)
  have hc0 : 0 < c0 :=
    div_pos (by positivity) (Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hn) zero_lt_two))
  have htoSph : (volume : Measure (Euc n)).toSphere A =
      ENNReal.ofReal c0 * uniformSphereMeasure (Euc n) A := by
    rw [show uniformSphereMeasure (Euc n) A = _ by
      simpa [hdim, c0] using uniformSphereMeasure_apply (E := Euc n) A, mul_comm,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hc0).ne' ENNReal.ofReal_ne_top]
  rw [htoSph, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hc0.le, hypersphereArea_eq hn hR]
  ring

private theorem uniformSphereMeasure_inner_ge_eq {n : ℕ} (hn : 2 ≤ n) {w : Euc n} (hw : ‖w‖ = 1)
    {c : ℝ} (hc0 : 0 ≤ c) :
    (uniformSphereMeasure (Euc n) {u : sphere (0 : Euc n) 1 | c ≤ ⟪w, (u : Euc n)⟫_ℝ}).toReal =
      (1 / 2) * regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) (1 - c ^ 2) := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by
    simpa [finrank_euclideanSpace_fin] using hn
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    linarith [show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega)]
  let σ := uniformSphereMeasure (Euc n)
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hhem : {u : sphere (0 : Euc n) 1 | (0 : ℝ) ≤ ⟪w, (u : Euc n)⟫_ℝ} =
        closedHemisphere w := by
      ext u
      simp [mem_closedHemisphere, real_inner_comm]
    rw [hhem, uniformSphereMeasure_closedHemisphere hdim (fun h0 ↦ by simp [h0] at hw),
      show (1 : ℝ) - 0 ^ 2 = 1 by norm_num,
      regularizedIncompleteBeta_eq_one_of_one_le ha.le (by norm_num) le_rfl]
    norm_num
  · let Apos : Set (sphere (0 : Euc n) 1) := {u | c ≤ ⟪w, (u : Euc n)⟫_ℝ}
    let Aneg : Set (sphere (0 : Euc n) 1) := {u | ⟪w, (u : Euc n)⟫_ℝ ≤ -c}
    have hApos_m : MeasurableSet Apos :=
      (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
    have hAneg_m : MeasurableSet Aneg :=
      (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
    have hdisj : Disjoint Apos Aneg := by
      refine disjoint_left.mpr fun u h1 h2 ↦ ?_
      change c ≤ ⟪w, (u : Euc n)⟫_ℝ at h1
      change ⟪w, (u : Euc n)⟫_ℝ ≤ -c at h2
      linarith
    have hsym : σ Aneg = σ Apos := by
      let f : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.neg ℝ
      let g : sphere (0 : Euc n) 1 → sphere (0 : Euc n) 1 :=
        Subtype.map f fun _ hx ↦ by simpa using hx
      have hpre : g ⁻¹' Apos = Aneg := by
        ext u
        have hgu : (g u : Euc n) = -(u : Euc n) := rfl
        simp only [mem_preimage, Apos, Aneg, mem_ofPred_eq, hgu, inner_neg_right]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [← hpre, ← Measure.map_apply (f.continuous.measurable.subtype_map _) hApos_m]
      exact congrArg (· Apos) f.map_uniformSphereMeasure
    have hunion : Apos ∪ Aneg =
        (fun u : sphere (0 : Euc n) 1 ↦ ⟪w, (u : Euc n)⟫_ℝ ^ 2) ⁻¹' Ici (c ^ 2) := by
      ext u
      simp only [mem_union, Apos, Aneg, mem_preimage, mem_Ici, mem_ofPred_eq,
        sq_le_sq, abs_of_pos hc_pos]
      exact ⟨fun h ↦ h.elim (fun h ↦ le_abs.mpr (Or.inl h)) (fun h ↦ le_abs.mpr (Or.inr
        (by linarith))), fun h ↦ (le_abs.mp h).elim Or.inl (fun h ↦ Or.inr (by linarith))⟩
    have hsum : 2 * (σ Apos).toReal = (σ (Apos ∪ Aneg)).toReal := by
      rw [measure_union hdisj hAneg_m, hsym, ENNReal.toReal_add (measure_ne_top σ Apos)
        (measure_ne_top σ Apos)]
      ring
    let μ := betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)
    have hIci_split : Ici (c ^ 2) = Ioi (c ^ 2) ∪ {c ^ 2} := by
      ext t
      simp [mem_Ici, le_iff_lt_or_eq, eq_comm]
    have hIci : (σ (Apos ∪ Aneg)).toReal =
        regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) (1 - c ^ 2) := by
      rw [hunion, ← Measure.map_apply (by fun_prop) measurableSet_Ici,
        show σ.map (fun u : sphere (0 : Euc n) 1 ↦ ⟪w, (u : Euc n)⟫_ℝ ^ 2) = μ by
          simpa [finrank_euclideanSpace_fin, hw, μ] using map_sq_inner_uniformSphereMeasure hdim w,
        hIci_split,
        measure_union (disjoint_singleton_right.mpr (lt_irrefl _)) (measurableSet_singleton _),
        show μ {c ^ 2} = 0 by
          simp [μ, betaMeasure, withDensity_apply _ (measurableSet_singleton _)],
        add_zero, ← Measure.real_def, measureReal_Ioi_betaMeasure (by norm_num) ha (c ^ 2),
        regularizedIncompleteBeta_symm ha (by norm_num : (0 : ℝ) < 1 / 2) (1 - c ^ 2),
        sub_sub_cancel]
    linarith

/-- Surface area of `smallCapArea R θ v` in terms of `regularizedIncompleteBeta`. -/
theorem smallCapArea_eq {n : ℕ} (hn : 2 ≤ n) {R θ : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ sphere 0 R) (hθ : θ ∈ Icc 0 (π / 2)) :
    smallCapArea R θ v = (1 / 2) * hypersphereArea n R *
      regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) (Real.sin θ ^ 2) := by
  rw [smallCapArea_def, ← sphereDotCap_eq_sphereAngleCap hR hv hθ,
    hausdorff_sphere_toReal_eq_mul_uniformSphereMeasure (by omega) hR
      (measurableSet_sphereDotCap _ _ _) (fun _ hx ↦ (mem_sphereDotCap_iff.mp hx).1),
    preimage_smul_sphereDotCap hR]
  have hw : ‖R⁻¹ • v‖ = 1 := by
    rw [mem_sphere, dist_zero_right] at hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hv, inv_mul_cancel₀ hR.ne']
  have hset : {u : sphere (0 : Euc n) 1 | R * Real.cos θ ≤ ⟪v, (u : Euc n)⟫_ℝ} =
      {u : sphere (0 : Euc n) 1 | Real.cos θ ≤ ⟪R⁻¹ • v, (u : Euc n)⟫_ℝ} := by
    ext u
    simp only [mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real]
    exact ⟨fun h ↦ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)).trans_eq'
        (by field_simp [hR.ne']),
      fun h ↦ (mul_le_mul_of_nonneg_left h hR.le).trans_eq (by field_simp [hR.ne'])⟩
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [hset, uniformSphereMeasure_inner_ge_eq hn hw hc0, ← Real.sin_sq]
  ring

private theorem arcsin_div_sqrt_mem_Icc {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) :
    Real.arcsin (r / √n) ∈ Icc 0 (π / 2) :=
  ⟨Real.arcsin_nonneg.mpr (div_nonneg hr0 (Real.sqrt_nonneg _)), Real.arcsin_le_pi_div_two _⟩

/-- For $n \ge 1$, $v \in \{-1, 1\}^n$, and $0 \le r < \sqrt{n}$, `ballRayShadow v r` equals
`sphereAngleCap (√n) (arcsin (r / √n)) v`. -/
theorem ballRayShadow_eq_sphereAngleCap {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ cubeVertices n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < √n) :
    ballRayShadow v r = sphereAngleCap (√n) (Real.arcsin (r / √n)) v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_pos := sqrt_nat_pos hn
  rw [← sphereDotCap_eq_sphereAngleCap hsqrt_pos (mem_sphere_of_mem_cubeVertices hv)
    (arcsin_div_sqrt_mem_Icc r hr0)]
  ext x
  simp only [mem_ballRayShadow_iff, mem_circumscribingSphere_iff, mem_sphereDotCap_iff,
    mem_sphere, dist_zero_right]
  refine and_congr_right fun hx ↦ ?_
  have hx_sq : ‖x‖ ^ 2 = n := by
    rw [hx, Real.sq_sqrt hn_pos.le]
  have hv_sq : ‖v‖ ^ 2 = n := by
    rw [norm_of_mem_cubeVertices hv, Real.sq_sqrt hn_pos.le]
  have hrhs : √n * Real.cos (Real.arcsin (r / √n)) ≤ ⟪x, (√n)⁻¹ • v⟫_ℝ ↔
      0 ≤ ⟪x, v⟫_ℝ ∧ (n : ℝ) * ((n : ℝ) - r ^ 2) ≤ ⟪x, v⟫_ℝ ^ 2 := by
    rw [Real.cos_arcsin, ← Real.sqrt_mul hn_pos.le, div_pow, Real.sq_sqrt hn_pos.le,
      show (n : ℝ) * (1 - r ^ 2 / n) = (n : ℝ) - r ^ 2 by field_simp [hn_pos.ne'],
      inner_smul_right, le_inv_mul_iff₀ hsqrt_pos, ← Real.sqrt_mul hn_pos.le]
    exact ⟨fun h ↦ ⟨(Real.sqrt_nonneg _).trans h, (Real.sqrt_le_left
      ((Real.sqrt_nonneg _).trans h)).mp h⟩, fun ⟨h0, h⟩ ↦ (Real.sqrt_le_left h0).mpr h⟩
  rw [hrhs]
  refine ⟨fun ⟨z, hz_ray, hzv⟩ ↦ ?_, fun ⟨hxv0, hsq_ge⟩ ↦ ?_⟩
  · rcases mem_originRay_iff.mp hz_ray with ⟨t, ht0, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hzv
    have hquad := (sq_le_sq₀ (norm_nonneg _) hr0).mpr hzv
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left,
      RCLike.conj_to_real, hx_sq, hv_sq] at hquad
    have hnn : 0 ≤ ⟪x, v⟫_ℝ := by
      by_contra h
      have hr_sq_lt : r ^ 2 < n := by
        simpa [Real.sq_sqrt hn_pos.le] using (sq_lt_sq₀ hr0 hsqrt_pos.le).mpr hr
      nlinarith [mul_nonneg (sq_nonneg t) hn_pos.le]
    exact ⟨hnn, by nlinarith [sq_nonneg (t * n - ⟪x, v⟫_ℝ)]⟩
  · let t : ℝ := ⟪x, v⟫_ℝ / n
    refine ⟨t • x, mem_originRay_iff.mpr ⟨t, div_nonneg hxv0 hn_pos.le, rfl⟩, ?_⟩
    have hquad_id : t ^ 2 * n - 2 * (t * ⟪x, v⟫_ℝ) + n = (n : ℝ) - ⟪x, v⟫_ℝ ^ 2 / n := by
      simp only [t]
      field_simp [hn_pos.ne']
      ring
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr0, norm_sub_sq_real,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, RCLike.conj_to_real, hx_sq,
      hv_sq, hquad_id]
    linarith [(le_div_iff₀ hn_pos).mpr (by linarith : ((n : ℝ) - r ^ 2) * n ≤ ⟪x, v⟫_ℝ ^ 2)]

/-- Specialization of `ballRayShadow_eq_sphereAngleCap` to `onesVertex n`. -/
theorem ballRayShadow_onesVertex_eq_sphereAngleCap {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < √n) : ballRayShadow (onesVertex n) r =
      sphereAngleCap (√n) (Real.arcsin (r / √n)) (onesVertex n) :=
  ballRayShadow_eq_sphereAngleCap hn (onesVertex_mem_cubeVertices n) hr0 hr

private theorem measurableSet_ballRayShadow {n : ℕ} (hn : 1 ≤ n) {v : Euc n}
    (hv : v ∈ cubeVertices n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < √n) :
    MeasurableSet (ballRayShadow v r) := by
  rw [ballRayShadow_eq_sphereAngleCap hn hv hr0 hr, ← sphereDotCap_eq_sphereAngleCap
    (sqrt_nat_pos hn) (mem_sphere_of_mem_cubeVertices hv) (arcsin_div_sqrt_mem_Icc r hr0)]
  exact measurableSet_sphereDotCap _ _ _

private theorem area_ballRayShadow_eq {n : ℕ} (hn : 2 ≤ n) {v : Euc n} (hv : v ∈ cubeVertices n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < √n) : (μHE[n - 1] (ballRayShadow v r)).toReal =
    (1 / 2) * hypersphereArea n (√n) *
      regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) (r ^ 2 / n) := by
  have hsqrt_pos := sqrt_nat_pos (by omega : 1 ≤ n)
  rw [ballRayShadow_eq_sphereAngleCap (by omega) hv hr0 hr, ← smallCapArea_def,
    smallCapArea_eq hn hsqrt_pos (mem_sphere_of_mem_cubeVertices hv)
      (arcsin_div_sqrt_mem_Icc r hr0), Real.sin_arcsin (by linarith [div_nonneg hr0 hsqrt_pos.le])
      ((div_lt_one hsqrt_pos).mpr hr).le, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Closed form of `singleBallShadowFraction n r` for $n \ge 2$ and $0 \le r < \sqrt{n}$. -/
theorem singleBallShadowFraction_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < √n) :
    singleBallShadowFraction n r =
      (1 / 2) * regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) (r ^ 2 / n) := by
  rw [singleBallShadowFraction_def,
    area_ballRayShadow_eq hn (onesVertex_mem_cubeVertices n) hr0 hr]
  have hpos := hypersphereArea_pos (by omega : 1 ≤ n) (sqrt_nat_pos (n := n) (by omega))
  field_simp [hpos.ne']

/-- For $n \ge 2$ and every radius $r \in \mathbb{R}$, the single-ball shadow fraction $P_n(r)$
satisfies either $P_n(r) \le 1 / 2$ (when $r < \sqrt{n}$) or $P_n(r) = 1$ (when $r \ge \sqrt{n}$,
where the ball contains the origin). -/
theorem singleBallShadowFraction_le_half_or_eq_one {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    singleBallShadowFraction n r ≤ 1 / 2 ∨ singleBallShadowFraction n r = 1 := by
  rcases lt_or_ge r 0 with hr_neg | hr0
  · left
    have hemp : ballRayShadow (onesVertex n) r = ∅ := by
      ext x
      simp [mem_ballRayShadow_iff, closedBall_eq_empty.mpr hr_neg]
    rw [singleBallShadowFraction_def, hemp]
    simp
  · rcases lt_or_ge r (√n) with hr_lt | hr_ge
    · left
      rw [singleBallShadowFraction_eq hn hr0 hr_lt]
      have hle := regularizedIncompleteBeta_le_one (((n : ℝ) - 1) / 2) (1 / 2) (r ^ 2 / n)
      linarith
    · right
      have hfull : ballRayShadow (onesVertex n) r = circumscribingSphere n := by
        ext x
        rw [mem_ballRayShadow_iff]
        refine ⟨And.left, fun hx ↦ ⟨hx, 0, mem_originRay_iff.mpr ⟨0, le_rfl, zero_smul ℝ x⟩, ?_⟩⟩
        rw [mem_closedBall, dist_zero_left,
          norm_of_mem_cubeVertices (onesVertex_mem_cubeVertices n)]
        exact hr_ge
      rw [singleBallShadowFraction_def, hfull, circumscribingSphere_def, ← hypersphereArea_def]
      exact div_self (hypersphereArea_pos (by omega) (sqrt_nat_pos (by omega))).ne'

/-- Unlike the total multi-ball blocked-light fraction `blockedLightFraction`, the literal
single-ball shadow fraction `singleBallShadowFraction` never takes values in $(1/2, 1)$ for
$n \ge 2$ and therefore cannot converge to $3 / 4 \in (0, 1)$. -/
theorem not_exists_radii_tendsto_singleBallShadowFraction_three_quarters :
    ¬ ∃ r : ℕ → ℝ, Tendsto (fun n ↦ singleBallShadowFraction n (r n)) atTop (𝓝 (3 / 4)) := by
  rintro ⟨r, hr⟩
  have hev := hr.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1))
  obtain ⟨n, hn2, hmem⟩ := (eventually_ge_atTop 2 |>.and hev).exists
  rcases singleBallShadowFraction_le_half_or_eq_one hn2 (r n) with hle | heq
  · linarith [hmem.1]
  · linarith [hmem.2]

private theorem uniformSphereMeasure_ballRayShadow_eq {n : ℕ} (hn : 2 ≤ n) {v : Euc n}
    (hv : v ∈ cubeVertices n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < √n) : (uniformSphereMeasure (Euc n)
      {u : sphere (0 : Euc n) 1 | √n • (u : Euc n) ∈ ballRayShadow v r}).toReal =
      singleBallShadowFraction n r := by
  have hsqrt_pos := sqrt_nat_pos (by omega : 1 ≤ n)
  have h1 := hausdorff_sphere_toReal_eq_mul_uniformSphereMeasure (by omega : 1 ≤ n) hsqrt_pos
    (measurableSet_ballRayShadow (by omega) hv hr0 hr) fun _ hx ↦ by
      simpa [circumscribingSphere_def] using (mem_ballRayShadow_iff.mp hx).1
  rw [area_ballRayShadow_eq hn hv hr0 hr] at h1
  rw [singleBallShadowFraction_eq hn hr0 hr]
  exact (mul_right_inj' (hypersphereArea_pos (by omega : 1 ≤ n) hsqrt_pos).ne').mp (by linarith)

private theorem blockedLightFraction_eq_uniform_biUnion {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < √n) : blockedLightFraction n r = (uniformSphereMeasure (Euc n)
      (⋃ v ∈ (finite_cubeVertices n).toFinset,
        {u : sphere (0 : Euc n) 1 | √n • (u : Euc n) ∈ ballRayShadow v r})).toReal := by
  have hsqrt_pos := sqrt_nat_pos hn
  have hS_meas : MeasurableSet (totalShadow n r) :=
    totalShadow_eq_biUnion_ballRayShadow n r ▸
      MeasurableSet.biUnion (finite_cubeVertices n).countable fun _ hv ↦
        measurableSet_ballRayShadow hn hv hr0 hr
  rw [blockedLightFraction_def, hausdorff_sphere_toReal_eq_mul_uniformSphereMeasure hn hsqrt_pos
      hS_meas (fun _ hx ↦ by
        simpa [circumscribingSphere_def] using (mem_totalShadow_iff.mp hx).1),
    mul_div_cancel_left₀ _ (hypersphereArea_pos hn hsqrt_pos).ne']
  congr 2
  ext u
  simp [totalShadow_eq_biUnion_ballRayShadow]

/-- At $n = 3, r = 1 / 2$, `singleBallShadowFraction 3 (1 / 2)` equals
$\frac{1}{2}(1 - \sqrt{11 / 12})$ and differs from the un-squared formula at argument $1 / 6$. -/
theorem singleBallShadowFraction_ne_linear_arg_counterexample :
    singleBallShadowFraction 3 (1 / 2) = (1 / 2) * (1 - √(11 / 12)) ∧
      singleBallShadowFraction 3 (1 / 2) ≠ (1 / 2) *
        regularizedIncompleteBeta ((3 - 1 : ℝ) / 2) (1 / 2) ((1 / 2 : ℝ) / 3) := by
  have hr_lt : (1 / 2 : ℝ) < √(3 : ℕ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hval : singleBallShadowFraction 3 (1 / 2) =
      (1 / 2) * regularizedIncompleteBeta 1 (1 / 2) (1 / 12) := by
    rw [singleBallShadowFraction_eq (by omega) (by norm_num) hr_lt]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hval, regularizedIncompleteBeta_one_left (by norm_num) (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow]
    norm_num
  · rw [hval, show ((3 - 1 : ℝ) / 2) = 1 by norm_num, show ((1 / 2 : ℝ) / 3) = 1 / 6 by norm_num]
    linarith [strictMonoOn_regularizedIncompleteBeta zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 12 : ℝ) ∈ Icc 0 1) (by norm_num : (1 / 6 : ℝ) ∈ Icc 0 1) (by norm_num)]

/-- At $n = 3$ and $r = 1$, `singleBallShadowFraction 3 1` is $\frac{1}{2}(1 - \sqrt{2/3})$. -/
theorem singleBallShadowFraction_three_one :
    singleBallShadowFraction 3 1 = (1 / 2) * (1 - √(2 / 3)) := by
  rw [singleBallShadowFraction_eq (by omega) zero_le_one ((Real.lt_sqrt zero_le_one).mpr
      (by norm_num)), show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    show (1 : ℝ) ^ 2 / (3 : ℕ) = 1 / 3 by norm_num,
    regularizedIncompleteBeta_one_left (by norm_num) (by norm_num) (by norm_num),
    ← Real.sqrt_eq_rpow]
  norm_num

/-- In dimension $n = 3$ at radius $r = 1$, `blockedLightFraction 3 1 = 4 * (1 - √(2 / 3))`. -/
theorem blockedLightFraction_three_one : blockedLightFraction 3 1 = 4 * (1 - √(2 / 3)) := by
  let σ := uniformSphereMeasure (Euc 3)
  have hdim : 2 ≤ Module.finrank ℝ (Euc 3) := by
    simp [Euc]
  have hr_lt : (1 : ℝ) < √(3 : ℕ) := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  let C (v : Euc 3) : Set (sphere (0 : Euc 3) 1) :=
    {u | √(3 : ℕ) • (u : Euc 3) ∈ ballRayShadow v 1}
  have hC_eq : ∀ v ∈ cubeVertices 3,
      C v = {u : sphere (0 : Euc 3) 1 | √2 ≤ ⟪v, (u : Euc 3)⟫_ℝ} := by
    intro v hv
    dsimp only [C]
    rw [ballRayShadow_eq_sphereAngleCap (by omega) hv zero_le_one hr_lt,
      ← sphereDotCap_eq_sphereAngleCap (sqrt_nat_pos (by omega))
        (mem_sphere_of_mem_cubeVertices hv) (arcsin_div_sqrt_mem_Icc 1 zero_le_one),
      preimage_smul_sphereDotCap (sqrt_nat_pos (by omega)), Real.cos_arcsin,
      ← Real.sqrt_mul (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [blockedLightFraction_eq_uniform_biUnion (by omega) zero_le_one hr_lt]
  let F := (finite_cubeVertices 3).toFinset
  have hae : (F : Set (Euc 3)).Pairwise (Function.onFun (AEDisjoint σ) C) := by
    intro v₁ hv₁ v₂ hv₂ hv_ne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hv₁ hv₂
    have hsub : (C v₁ ∩ C v₂).Subsingleton := by
      rintro u₁ ⟨hu₁_1, hu₁_2⟩ u₂ ⟨hu₂_1, hu₂_2⟩
      rw [hC_eq v₁ hv₁] at hu₁_1 hu₂_1
      rw [hC_eq v₂ hv₂] at hu₁_2 hu₂_2
      have ⟨i₀, hi₀⟩ : ∃ i : Fin 3, v₁ i ≠ v₂ i := by
        by_contra hall
        push Not at hall
        exact hv_ne (PiLp.ext hall)
      have hzero : (v₁ i₀ + v₂ i₀) ^ 2 = 0 := by
        rcases mem_cubeVertices_iff.mp hv₁ i₀ with h1 | h1
        · rcases mem_cubeVertices_iff.mp hv₂ i₀ with h2 | h2
          · exact absurd (h1.trans h2.symm) hi₀
          · rw [h1, h2]
            norm_num
        · rcases mem_cubeVertices_iff.mp hv₂ i₀ with h2 | h2
          · rw [h1, h2]
            norm_num
          · exact absurd (h1.trans h2.symm) hi₀
      have hle4 (i : Fin 3) : (v₁ i + v₂ i) ^ 2 ≤ 4 := by
        rcases mem_cubeVertices_iff.mp hv₁ i with h1 | h1
        · rcases mem_cubeVertices_iff.mp hv₂ i with h2 | h2
          · rw [h1, h2]
            norm_num
          · rw [h1, h2]
            norm_num
        · rcases mem_cubeVertices_iff.mp hv₂ i with h2 | h2
          · rw [h1, h2]
            norm_num
          · rw [h1, h2]
            norm_num
      have hsum_sq_le : ‖v₁ + v₂‖ ^ 2 ≤ 8 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        change (v₁ 0 + v₂ 0) ^ 2 + (v₁ 1 + v₂ 1) ^ 2 + (v₁ 2 + v₂ 2) ^ 2 ≤ 8
        fin_cases i₀
        · dsimp at hzero
          linarith [hzero, hle4 0, hle4 1, hle4 2]
        · dsimp at hzero
          linarith [hzero, hle4 0, hle4 1, hle4 2]
        · dsimp at hzero
          linarith [hzero, hle4 0, hle4 1, hle4 2]
      have hcs : 4 * √2 ≤ ‖v₁ + v₂‖ * ‖(u₁ : Euc 3) + (u₂ : Euc 3)‖ := by
        refine (show 4 * √2 ≤ ⟪v₁ + v₂, (u₁ : Euc 3) + (u₂ : Euc 3)⟫_ℝ by
          change √2 ≤ _ at hu₁_1 hu₁_2 hu₂_1 hu₂_2
          rw [inner_add_left, inner_add_right, inner_add_right]
          linarith).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
      have hsq32 : 32 ≤ ‖v₁ + v₂‖ ^ 2 * ‖(u₁ : Euc 3) + (u₂ : Euc 3)‖ ^ 2 := by
        have h := mul_self_le_mul_self (by positivity) hcs
        nlinarith [Real.sq_sqrt zero_le_two]
      have hsub0 : ‖(u₁ : Euc 3) - (u₂ : Euc 3)‖ ^ 2 = 0 := by
        nlinarith [norm_add_sq_real (u₁ : Euc 3) (u₂ : Euc 3),
          norm_sub_sq_real (u₁ : Euc 3) (u₂ : Euc 3), show ‖(u₁ : Euc 3)‖ ^ 2 = 1 by simp,
          show ‖(u₂ : Euc 3)‖ ^ 2 = 1 by simp, sq_nonneg ‖(u₁ : Euc 3) + (u₂ : Euc 3)‖,
          sq_nonneg ‖(u₁ : Euc 3) - (u₂ : Euc 3)‖]
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0)))
    rcases hsub.eq_empty_or_singleton with hemp | ⟨u₀, hsing⟩
    · simp [AEDisjoint, hemp]
    · change σ _ = 0
      rw [hsing]
      exact uniformSphereMeasure_singleton hdim u₀
  have hC_meas : ∀ v ∈ F, NullMeasurableSet (C v) σ := by
    intro v hv
    rw [hC_eq v ((Set.Finite.mem_toFinset _).mp hv)]
    exact (isClosed_le continuous_const
      (continuous_const.inner continuous_subtype_val)).measurableSet.nullMeasurableSet
  have hC_val : ∀ v ∈ F, (σ (C v)).toReal = (1 / 2) * (1 - √(2 / 3)) := by
    intro v hv
    rw [uniformSphereMeasure_ballRayShadow_eq (by omega) ((Set.Finite.mem_toFinset _).mp hv)
      zero_le_one hr_lt, singleBallShadowFraction_three_one]
  have hcard : F.card = 8 :=
    ncard_coe_finset F ▸ by simpa [F] using ncard_cubeVertices 3
  change (σ (⋃ v ∈ F, C v)).toReal = _
  rw [measure_biUnion_finset₀ hae hC_meas, ENNReal.toReal_sum fun v _ ↦ measure_ne_top σ (C v),
    Finset.sum_congr rfl hC_val, Finset.sum_const, hcard]
  norm_num
  ring

/-- Numerical enclosure $0.73 < 4(1 - \sqrt{2/3}) < 0.74$ for `blockedLightFraction 3 1`. -/
theorem blockedLightFraction_three_one_mem_Ioo :
    blockedLightFraction 3 1 ∈ Ioo (73 / 100 : ℝ) (74 / 100) := by
  rw [blockedLightFraction_three_one, mem_Ioo]
  have hlo : √(2 / 3 : ℝ) < 327 / 400 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hhi : (326 / 400 : ℝ) < √(2 / 3 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- Along each coordinate axis in $\mathbb{R}^3$, $\sqrt{3} e_i$ escapes all eight unit balls. -/
theorem axis_notMem_totalShadow_three_one (i : Fin 3) :
    √(3 : ℕ) • EuclideanSpace.single i (1 : ℝ) ∈ circumscribingSphere 3 \ totalShadow 3 1 := by
  let x : Euc 3 := √(3 : ℕ) • EuclideanSpace.single i (1 : ℝ)
  refine ⟨?_, fun hx_tot ↦ ?_⟩
  · rw [mem_circumscribingSphere_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rcases (mem_totalShadow_iff.mp hx_tot).2 with ⟨_, hz_line, hz_arr⟩
    rcases mem_originLine_iff.mp hz_line with ⟨t, rfl⟩
    rcases mem_vertexBallArrangement_iff.mp hz_arr with ⟨v, hv, hzv⟩
    rw [mem_closedBall, dist_eq_norm] at hzv
    have hsq : ‖t • x - v‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (t • x - v)]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three] at hsq
    have hv_sq (j : Fin 3) : (v j) ^ 2 = 1 := by
      rcases mem_cubeVertices_iff.mp hv j with h | h
      · simp [h]
      · simp [h]
    fin_cases i
    · simp only [PiLp.sub_apply, PiLp.smul_apply, x, PiLp.single_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsq
      norm_num at hsq
      nlinarith [hv_sq 0, hv_sq 1, hv_sq 2, sq_nonneg (t * √3 - v 0)]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, x, PiLp.single_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsq
      norm_num at hsq
      nlinarith [hv_sq 0, hv_sq 1, hv_sq 2, sq_nonneg (t * √3 - v 1)]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, x, PiLp.single_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsq
      norm_num at hsq
      nlinarith [hv_sq 0, hv_sq 1, hv_sq 2, sq_nonneg (t * √3 - v 2)]

/-- In dimension $n = 3$, unit vertex balls leave a positive fraction of light unblocked. -/
theorem blockedLightFraction_three_one_lt_one : blockedLightFraction 3 1 < 1 := by
  rw [blockedLightFraction_three_one]
  have hgt : (3 / 4 : ℝ) < √(2 / 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Upper bound on `regularizedIncompleteBeta ((n - 1) / 2) (1 / 2) z` ($n \ge 3, z \in [0, 1)$). -/
theorem regularizedIncompleteBeta_half_le {n : ℕ} (hn : 3 ≤ n) {z : ℝ} (hz : z ∈ Ico 0 1) :
    regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (1 / 2) z ≤
      1 / √(π * (1 - z)) * z ^ (((n : ℝ) - 1) / 2) := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha1 : 1 ≤ a := by
    simp only [a]
    linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have ha_pos : 0 < a := by linarith
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · rw [regularizedIncompleteBeta_eq_zero_of_nonpos ha_pos.ne' _ le_rfl,
      Real.zero_rpow ha_pos.ne', mul_zero]
  · rw [regularizedIncompleteBeta_def_of_mem_Icc ha_pos (by norm_num) ⟨hz.1, hz.2.le⟩]
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
    have hfi := intervalIntegrable_rpow_mul_one_sub_rpow ha_pos (by norm_num : (0 : ℝ) < 1 / 2)
      ⟨le_rfl, zero_le_one⟩ ⟨hz.1, hz.2.le⟩
    have hgi : IntervalIntegrable (fun u ↦ (√(1 - z))⁻¹ * u ^ (a - 1)) volume 0 z := by
      simpa using (intervalIntegrable_rpow_mul_one_sub_rpow ha_pos zero_lt_one
        ⟨le_rfl, zero_le_one⟩ ⟨hz.1, hz.2.le⟩).const_mul (√(1 - z))⁻¹
    have hint_le : ∫ u in (0 : ℝ)..z, u ^ (a - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) ≤
        (√(1 - z))⁻¹ * (z ^ a / a) := by
      refine (intervalIntegral.integral_mono_on hz.1 hfi hgi fun u hu ↦ ?_).trans_eq ?_
      · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith [hu.2]),
          ← Real.sqrt_eq_rpow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr h1z_pos) (Real.sqrt_le_sqrt (by linarith [hu.2])))
          (Real.rpow_nonneg hu.1 _)
      · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel, Real.zero_rpow ha_pos.ne', sub_zero]
    have hbeta_pos : 0 < beta a (1 / 2) := by
      rw [beta]
      exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha_pos)
        (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by linarith))
    have hinv_beta : (beta a (1 / 2))⁻¹ ≤ a / √π := by
      rw [beta, inv_div, Real.Gamma_one_half_eq, ← div_div]
      exact div_le_div_of_nonneg_right ((Gamma_add_half_div_Gamma_le_sqrt ha_pos).trans
        ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq ha_pos.le)))
        (Real.sqrt_nonneg _)
    rw [div_eq_mul_inv]
    refine (mul_le_mul hint_le hinv_beta (inv_nonneg.mpr hbeta_pos.le)
      (by positivity)).trans_eq ?_
    change (√(1 - z))⁻¹ * (z ^ a / a) * (a / √π) = 1 / √(π * (1 - z)) * z ^ a
    rw [Real.sqrt_mul Real.pi_pos.le]
    field_simp [ha_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr h1z_pos).ne']

/-- At $n = 3, z = 8 / 9$, `regularizedIncompleteBeta` exceeds the unadjusted bound. -/
theorem regularizedIncompleteBeta_gt_unadjusted_bound_counterexample :
    (1 / √π) * (8 / 9 : ℝ) ^ (((3 : ℝ) - 1) / 2) <
      regularizedIncompleteBeta ((3 - 1 : ℝ) / 2) (1 / 2) (8 / 9) := by
  have hsqrt19 : √(1 - 8 / 9 : ℝ) = 1 / 3 := by
    rw [show (1 : ℝ) - 8 / 9 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one,
    regularizedIncompleteBeta_one_left (by norm_num) (by norm_num) (by norm_num),
    ← Real.sqrt_eq_rpow, hsqrt19]
  have hpi_gt : (4 / 3 : ℝ) < √π := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 8 / 9) (by norm_num) hpi_gt
  linarith [show (1 / √π) * (8 / 9) = (8 / 9) / √π by ring]

/-- For every fixed radius $r$, $2^n P_n(r) \to 0$ as $n \to \infty$. -/
theorem tendsto_two_pow_mul_singleBallShadowFraction (r : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * singleBallShadowFraction n r) atTop (𝓝 0) := by
  rcases lt_or_ge r 0 with hr_neg | hr0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hemp : ballRayShadow (onesVertex n) r = ∅ := by
      ext x
      simp [mem_ballRayShadow_iff, closedBall_eq_empty.mpr hr_neg]
    simp [singleBallShadowFraction_def, hemp]
  · let c : ℝ := 2 / √(π / 2)
    have hlim : Tendsto (fun n : ℕ ↦ c * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [singleBallShadowFraction_def]
      exact mul_nonneg (by positivity)
        (div_nonneg ENNReal.toReal_nonneg (hypersphereArea_pos hn (sqrt_nat_pos hn)).le)
    · filter_upwards [eventually_ge_atTop (max 3 (Nat.ceil (16 * r ^ 2) + 1))] with n hn
      have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
      have hn_ceil : Nat.ceil (16 * r ^ 2) < n := by
        have := le_trans (le_max_right 3 _) hn
        omega
      have hn_gt : 16 * r ^ 2 < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_ceil)
      have hz_lt : r ^ 2 / n < 1 / 16 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      rw [singleBallShadowFraction_eq (by omega) hr0 ((Real.lt_sqrt hr0).mpr
        (by nlinarith [sq_nonneg r]))]
      have hbeta := regularizedIncompleteBeta_half_le (z := r ^ 2 / n) hn3
        ⟨by positivity, by linarith⟩
      have hpref : 1 / √(π * (1 - r ^ 2 / n)) ≤ 1 / √(π / 2) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
      have hrpow_le : (r ^ 2 / n) ^ (((n : ℝ) - 1) / 2) ≤ 4 * (1 / 4 : ℝ) ^ n := by
        refine (Real.rpow_le_rpow (by positivity) hz_lt.le
          (by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3])).trans_eq ?_
        have hexp : ((2 : ℕ) : ℝ) * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 := by
          push_cast
          ring
        rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast (1 / 4) 2, ← Real.rpow_mul (by norm_num),
          hexp, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
        ring
      have hpow : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      have hprod := hbeta.trans (mul_le_mul hpref hrpow_le (by positivity) (by positivity))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by norm_num))
        (by positivity)).trans_eq ?_
      simp only [c]
      linear_combination (2 / √(π / 2)) * hpow

/-- For every fixed radius $r$, `blockedLightFraction n r` tends to `0` as $n \to \infty$. -/
theorem tendsto_blockedLightFraction_of_fixed_radius (r : ℝ) :
    Tendsto (fun n : ℕ ↦ blockedLightFraction n r) atTop (𝓝 0) := by
  rcases lt_or_ge r 0 with hr_neg | hr0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hemp : ∀ v : Euc n, ballRayShadow v r = ∅ := by
      intro v
      ext x
      simp [mem_ballRayShadow_iff, closedBall_eq_empty.mpr hr_neg]
    simp [blockedLightFraction_def, totalShadow_eq_biUnion_ballRayShadow, hemp]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_two_pow_mul_singleBallShadowFraction r) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [blockedLightFraction_def]
      exact div_nonneg ENNReal.toReal_nonneg (hypersphereArea_pos hn (sqrt_nat_pos hn)).le
    · filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (r ^ 2) + 1))] with n hn
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hn_ceil : Nat.ceil (r ^ 2) < n := by
        have := le_trans (le_max_right 2 _) hn
        omega
      have hr_lt : r < √n :=
        (Real.lt_sqrt hr0).mpr ((Nat.le_ceil _).trans_lt (by exact_mod_cast hn_ceil))
      let σ := uniformSphereMeasure (Euc n)
      let F := (finite_cubeVertices n).toFinset
      let C (v : Euc n) : Set (sphere (0 : Euc n) 1) :=
        {u | √n • (u : Euc n) ∈ ballRayShadow v r}
      have hC_val : ∀ v ∈ F, σ.real (C v) = singleBallShadowFraction n r := fun v hv ↦
        uniformSphereMeasure_ballRayShadow_eq hn2 ((Set.Finite.mem_toFinset _).mp hv) hr0 hr_lt
      have hcard : F.card = 2 ^ n := ncard_coe_finset F ▸ by simpa [F] using ncard_cubeVertices n
      rw [blockedLightFraction_eq_uniform_biUnion (by omega) hr0 hr_lt, ← Measure.real_def]
      refine (measureReal_biUnion_finset_le F C).trans_eq ?_
      rw [Finset.sum_congr rfl hC_val, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]

end Papers.arxiv_2409_13046
