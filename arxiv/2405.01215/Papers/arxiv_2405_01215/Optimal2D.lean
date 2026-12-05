module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Ma, Lipeng Zhu, Rui Zhang, "Movable
   Antenna Enhanced Wireless Sensing Via Antenna Position Optimization", arXiv:2405.01215 (v1),
   https://arxiv.org/abs/2405.01215. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01215.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Optimal 2D Circular Antenna Positioning and General-Region Cramér–Rao Bounds

Optimal 2D movable-antenna positioning on circular domains, inscribed/circumscribed disk bounds
for general 2D regions, sharp radii and Cramér–Rao bounds for square regions, and uniform planar
array (UPAH/UPAF) moment comparisons, under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2405.01215».sampleCovariance_add_const`,
  `isFeasibleP2_closedBall_iff_circularRegion`,
  `delta_le_of_isFeasibleP2_circularRegion`, `min_max_crb2D_ge_of_circularRegion`,
  `min_condSampleVar_eq_iff_of_circularRegion`: shift invariance, circular bound, and equality.
* `Papers.«arxiv-2405.01215».dist_le_two_mul_sin_pi_div_of_on_circle`,
  `isFeasibleP2_circularOptimalAPV`, `uniformCircularAngles`, `exists_isValidCircularAngles`,
  `circularOptimalAPV_example_ne`, `optDelta2D`, `minMaxCRB2D`,
  `inscribed_circumscribed_minMaxCRB2D_bounds`,
  `circularRegion_optDelta2D_and_minMaxCRB2D_four_mul`, `squareRegion_radii_sharp`,
  `optDelta2D_squareRegion_le`, `minMaxCRB2D_squareRegion_ge`, `squareRegion_bounds_four_mul`,
  `sectionVB_condSampleVar_comparison`.

## Source correspondence
* Wenyan Ma, Lipeng Zhu, and Rui Zhang, `arXiv:2405.01215v1` (`manuscript.tex`): Sections III-C
  (`264–284`), III-D (`285–310`), V-B (`539–549`), and Appendix B (`687–753`).
-/
public section
namespace Papers.arxiv_2405_01215
open ProbabilityTheory
/-! ### Translation Invariance of 2D Empirical Moments and Problem (P2) -/
/-- Shifting both sample vectors by additive constants leaves `sampleCovariance` unchanged. -/
theorem sampleCovariance_add_const {ι : Type*} [Fintype ι] (x y : ι → ℝ) (cx cy : ℝ) :
    sampleCovariance (fun i ↦ x i + cx) (fun i ↦ y i + cy) = sampleCovariance x y := by
  rw [sampleCovariance_add_const_left, sampleCovariance_add_const_right]
/-- Shifting both sample vectors by additive constants leaves `condSampleVar` unchanged. -/
theorem condSampleVar_add_const {N : ℕ} (x y : Fin N → ℝ) (cx cy : ℝ) :
    condSampleVar (fun n ↦ x n + cx) (fun n ↦ y n + cy) = condSampleVar x y := by
  rw [condSampleVar_def, condSampleVar_def, sampleVariance_add_const, sampleVariance_add_const,
    sampleCovariance_add_const]
/-- Translating 2D positions by `c` preserves variances, covariance, and `condSampleVar`. -/
theorem moments_coord_add_const {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    sampleVariance (xCoord fun n ↦ r n + c) = sampleVariance (xCoord r) ∧
      sampleVariance (yCoord fun n ↦ r n + c) = sampleVariance (yCoord r) ∧
      sampleCovariance (xCoord fun n ↦ r n + c) (yCoord fun n ↦ r n + c) =
        sampleCovariance (xCoord r) (yCoord r) ∧
      condSampleVar (xCoord fun n ↦ r n + c) (yCoord fun n ↦ r n + c) =
        condSampleVar (xCoord r) (yCoord r) ∧
      condSampleVar (yCoord fun n ↦ r n + c) (xCoord fun n ↦ r n + c) =
        condSampleVar (yCoord r) (xCoord r) := by
  have hx : (xCoord fun n ↦ r n + c) = fun n ↦ xCoord r n + c 0 := by ext n; simp
  have hy : (yCoord fun n ↦ r n + c) = fun n ↦ yCoord r n + c 1 := by ext n; simp
  simp only [hx, hy, sampleVariance_add_const, sampleCovariance_add_const,
    condSampleVar_add_const, and_self]
/-- Translating 2D antenna positions by `c` preserves `crb2DU`, `crb2DV`, and pairwise norms. -/
theorem crb2D_add_const {N : ℕ} (σ lam P : ℝ) (T : ℕ) (β : ℂ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 2)) :
    crb2DU σ lam P T β (fun n ↦ r n + c) = crb2DU σ lam P T β r ∧
      crb2DV σ lam P T β (fun n ↦ r n + c) = crb2DV σ lam P T β r ∧
      ∀ k l : Fin N, ‖(r k + c) - (r l + c)‖ = ‖r k - r l‖ := by
  have hm := moments_coord_add_const r c; rw [crb2DU_def, crb2DU_def, crb2DV_def, crb2DV_def,
    hm.2.2.2.1, hm.2.2.2.2]; exact ⟨rfl, rfl, fun k l ↦ by rw [add_sub_add_right_eq_sub]⟩
/-- Feasibility in `Metric.closedBall c R` iff `r - c` is feasible in `circularRegion R`. -/
theorem isFeasibleP2_closedBall_iff_circularRegion {N : ℕ} (c : EuclideanSpace ℝ (Fin 2))
    (R D : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    IsFeasibleP2 (Metric.closedBall c R) D r δ ↔
      IsFeasibleP2 (circularRegion R) D (fun n ↦ r n - c) δ := by
  have hsub : (fun n ↦ r n - c) = fun n ↦ r n + (-c) := funext fun n ↦ sub_eq_add_neg (r n) c
  have hm := moments_coord_add_const r (-c)
  simp only [hsub, isFeasibleP2_iff, hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2, circularRegion_def,
    Metric.mem_closedBall, dist_eq_norm, ← sub_eq_add_neg, sub_zero, sub_sub_sub_cancel_right]
/-! ### Circular-Region Upper Bound, Min-Max CRB Lower Bound, and Equality Conditions -/
/-- Second-moment decomposition of the average horizontal and vertical empirical variance. -/
theorem avg_sampleVariance_eq {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (sampleVariance (xCoord r) + sampleVariance (yCoord r)) / 2 =
      (∑ n : Fin N, (r n 0 ^ 2 + r n 1 ^ 2)) / (2 * (N : ℝ)) -
        (sampleMean (xCoord r) ^ 2 + sampleMean (yCoord r) ^ 2) / 2 := by
  rw [sampleVariance_eq_mean_sq_sub_sq, sampleVariance_eq_mean_sq_sub_sq]; simp only [
    Fintype.card_fin, xCoord_apply, yCoord_apply]; rw [Finset.sum_add_distrib]
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN']; ring
/-- Chain of inequalities bounding the minimum conditional sample variance on `circularRegion A`. -/
theorem circularRegion_variance_ineq_chain {N : ℕ} {A : ℝ} {r : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hN : 0 < N) (hA : 0 ≤ A) (hr : ∀ n, r n ∈ circularRegion A) :
    min (condSampleVar (xCoord r) (yCoord r)) (condSampleVar (yCoord r) (xCoord r)) ≤
        min (sampleVariance (xCoord r)) (sampleVariance (yCoord r)) ∧
      min (sampleVariance (xCoord r)) (sampleVariance (yCoord r)) ≤
        (sampleVariance (xCoord r) + sampleVariance (yCoord r)) / 2 ∧
      (sampleVariance (xCoord r) + sampleVariance (yCoord r)) / 2 ≤
        (∑ n : Fin N, (r n 0 ^ 2 + r n 1 ^ 2)) / (2 * (N : ℝ)) ∧
      (∑ n : Fin N, (r n 0 ^ 2 + r n 1 ^ 2)) / (2 * (N : ℝ)) ≤ A ^ 2 / 2 := by
  refine ⟨inf_le_inf (condSampleVar_le_sampleVariance _ _) (condSampleVar_le_sampleVariance _ _),
    by linarith [min_le_left (sampleVariance (xCoord r)) (sampleVariance (yCoord r)),
      min_le_right (sampleVariance (xCoord r)) (sampleVariance (yCoord r))],
    by rw [avg_sampleVariance_eq]; linarith [show
      0 ≤ (sampleMean (xCoord r) ^ 2 + sampleMean (yCoord r) ^ 2) / 2 by positivity], ?_⟩
  have hsum := (Finset.sum_le_sum fun n _ ↦ (mem_circularRegion_iff hA (r n)).mp (hr n)).trans
    (by simp : ∑ _n : Fin N, A ^ 2 ≤ (N : ℝ) * A ^ 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
/-- On `circularRegion A` (`0 < N`, `0 ≤ A`), `min (condSampleVar ...) ≤ A ^ 2 / 2`. -/
theorem min_condSampleVar_le_of_mem_circularRegion {N : ℕ} {A : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hN : 0 < N) (hA : 0 ≤ A)
    (hr : ∀ n, r n ∈ circularRegion A) :
    min (condSampleVar (xCoord r) (yCoord r)) (condSampleVar (yCoord r) (xCoord r)) ≤ A ^ 2 / 2 :=
  let hc := circularRegion_variance_ineq_chain hN hA hr
  hc.1.trans (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2))
/-- Every feasible pair `(r, δ)` for problem (P2) on `circularRegion A` has `δ ≤ A ^ 2 / 2`. -/
theorem delta_le_of_isFeasibleP2_circularRegion {N : ℕ} {A D δ : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hA : 0 ≤ A)
    (hfeas : IsFeasibleP2 (circularRegion A) D r δ) : δ ≤ A ^ 2 / 2 := by
  rw [isFeasibleP2_iff] at hfeas; exact (le_min hfeas.2.2.1 hfeas.2.2.2.1).trans
    (min_condSampleVar_le_of_mem_circularRegion
      (Fin.pos_iff_nonempty.mpr (nonempty_of_sampleVariance_pos hfeas.1)) hA hfeas.2.2.2.2.1)
private lemma crbPrefactor_div_half_sq (σ lam P : ℝ) (T N : ℕ) (β : ℂ) (A : ℝ) :
    crbPrefactor σ lam P T N β / (A ^ 2 / 2) =
      σ ^ 2 * lam ^ 2 / (4 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2 * A ^ 2) := by
  rw [crbPrefactor_def]; ring
/-- Circular-region min-max Cramér–Rao lower bound for arrays with positive `condSampleVar`. -/
theorem min_max_crb2D_ge_of_circularRegion {N : ℕ} {σ lam P A : ℝ} {T : ℕ} {β : ℂ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P)
    (hβ : β ≠ 0) (hA : 0 ≤ A) (hr : ∀ n, r n ∈ circularRegion A)
    (hxy : 0 < condSampleVar (xCoord r) (yCoord r))
    (hyx : 0 < condSampleVar (yCoord r) (xCoord r)) :
    σ ^ 2 * lam ^ 2 / (4 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2 * A ^ 2) ≤
      max (crb2DU σ lam P T β r) (crb2DV σ lam P T β r) := by
  have hN := Fin.pos_iff_nonempty.mpr <|
    nonempty_of_sampleVariance_pos (lt_of_lt_of_le hxy (condSampleVar_le_sampleVariance _ _))
  have hc := crbPrefactor_pos hσ hlam hT hP hN hβ; rw [← crbPrefactor_div_half_sq,
    max_crb2D_eq_div_min hc hxy hyx]
  exact div_le_div_of_nonneg_left hc.le (lt_min hxy hyx)
    (min_condSampleVar_le_of_mem_circularRegion hN hA hr)
/-- Circular-region min-max Cramér–Rao lower bound for problem (P2) feasible pairs (`0 < δ`). -/
theorem min_max_crb2D_ge_of_isFeasibleP2_circularRegion {N : ℕ} {σ lam P A D δ : ℝ} {T : ℕ} {β : ℂ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P)
    (hβ : β ≠ 0) (hA : 0 ≤ A) (hδ : 0 < δ) (hfeas : IsFeasibleP2 (circularRegion A) D r δ) :
    σ ^ 2 * lam ^ 2 / (4 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2 * A ^ 2) ≤
      max (crb2DU σ lam P T β r) (crb2DV σ lam P T β r) := by
  rw [isFeasibleP2_iff] at hfeas; exact min_max_crb2D_ge_of_circularRegion hσ hlam hT hP hβ hA
    hfeas.2.2.2.2.1 (lt_of_lt_of_le hδ hfeas.2.2.1) (lt_of_lt_of_le hδ hfeas.2.2.2.1)
/-- Exact equality characterization for the circular-region upper bound `A ^ 2 / 2`. -/
theorem min_condSampleVar_eq_iff_of_circularRegion {N : ℕ} {A : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hN : 0 < N) (hA : 0 < A)
    (hr : ∀ n, r n ∈ circularRegion A) :
    min (condSampleVar (xCoord r) (yCoord r)) (condSampleVar (yCoord r) (xCoord r)) = A ^ 2 / 2 ↔
      sampleCovariance (xCoord r) (yCoord r) = 0 ∧
        sampleVariance (xCoord r) = sampleVariance (yCoord r) ∧ sampleMean (xCoord r) = 0 ∧
        sampleMean (yCoord r) = 0 ∧ ∀ n : Fin N, r n 0 ^ 2 + r n 1 ^ 2 = A ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  constructor
  · intro hmin; obtain ⟨h1, h2, _, h4⟩ := circularRegion_variance_ineq_chain hN hA.le hr
    have h3 := avg_sampleVariance_eq r; have hsqx := sq_nonneg (sampleMean (xCoord r))
    have hsqy := sq_nonneg (sampleMean (yCoord r))
    have hdiv : (∑ n : Fin N, (r n 0 ^ 2 + r n 1 ^ 2)) / (2 * (N : ℝ)) = A ^ 2 / 2 := by linarith
    rw [div_eq_iff (by positivity)] at hdiv
    have hdiff : ∑ n : Fin N, (A ^ 2 - (r n 0 ^ 2 + r n 1 ^ 2)) = 0 := by
      simp [Finset.sum_sub_distrib, show ∑ n, (r n 0 ^ 2 + r n 1 ^ 2) = (N : ℝ) * A ^ 2 by linarith]
    have hbd : ∀ n : Fin N, r n 0 ^ 2 + r n 1 ^ 2 = A ^ 2 := fun n ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun m _ ↦
        sub_nonneg.mpr ((mem_circularRegion_iff hA.le (r m)).mp (hr m))).mp hdiff n
        (Finset.mem_univ n)
      linarith
    have hvar : sampleVariance (xCoord r) = sampleVariance (yCoord r) := by
      rcases le_total (sampleVariance (xCoord r)) (sampleVariance (yCoord r)) with hle | hge <;>
        [have hm := min_eq_left hle; have hm := min_eq_right hge] <;> linarith
    have hc : condSampleVar (xCoord r) (yCoord r) = A ^ 2 / 2 := le_antisymm
      ((condSampleVar_le_sampleVariance _ _).trans (by linarith)) (hmin ▸ min_le_left _ _)
    rw [condSampleVar_def, hvar, show sampleVariance (yCoord r) = A ^ 2 / 2 by linarith] at hc
    exact ⟨sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right
      (by positivity : (0 : ℝ) < A ^ 2 / 2).ne'), hvar, sq_eq_zero_iff.mp (by nlinarith),
      sq_eq_zero_iff.mp (by nlinarith), hbd⟩
  · rintro ⟨hcov, hvar_eq, hmx, hmy, hbd⟩
    have havg : (sampleVariance (xCoord r) + sampleVariance (yCoord r)) / 2 = A ^ 2 / 2 := by
      rw [avg_sampleVariance_eq, hmx, hmy]; simp_rw [hbd]; simp only [Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne']; ring
    rw [condSampleVar_def, condSampleVar_def, show sampleVariance (xCoord r) = A ^ 2 / 2 by
      linarith, show sampleVariance (yCoord r) = A ^ 2 / 2 by linarith, hcov,
      sampleCovariance_comm, hcov]; simp
/-! ### Circle Chord Pigeonhole Necessity `D ≤ 2 A sin(π / N)` -/
private lemma norm_sub_of_angle {A θ₁ θ₂ : ℝ} (hA : 0 ≤ A) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁0 : p₁ 0 = A * Real.cos θ₁) (hp₁1 : p₁ 1 = A * Real.sin θ₁)
    (hp₂0 : p₂ 0 = A * Real.cos θ₂) (hp₂1 : p₂ 1 = A * Real.sin θ₂) :
    ‖p₁ - p₂‖ = 2 * A * |Real.sin ((θ₁ - θ₂) / 2)| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [norm_sq_euclideanSpace_fin2]
  change (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 = _; rw [hp₁0, hp₁1, hp₂0, hp₂1, mul_pow, sq_abs]
  rw [show (A * Real.cos θ₁ - A * Real.cos θ₂) ^ 2 + (A * Real.sin θ₁ - A * Real.sin θ₂) ^ 2 =
    A ^ 2 * ((Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) + (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) -
      2 * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂)) by ring,
    Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub,
    congrArg Real.cos (show θ₁ - θ₂ = 2 * ((θ₁ - θ₂) / 2) by ring), Real.cos_two_mul,
    Real.cos_sq']; ring
/-- Pigeonhole bound: `N ≥ 2` circle points at distance `≥ D` satisfy `D ≤ 2 * A * sin(π / N)`. -/
theorem dist_le_two_mul_sin_pi_div_of_on_circle {N : ℕ} {A D : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hN : 2 ≤ N) (hA : 0 ≤ A)
    (hcir : ∀ n, r n 0 ^ 2 + r n 1 ^ 2 = A ^ 2) (hsep : ∀ k l, k ≠ l → D ≤ ‖r k - r l‖) :
    D ≤ 2 * A * Real.sin (Real.pi / (N : ℝ)) := by
  have hpi := Real.pi_pos; have hpi_le : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left hpi.le zero_lt_two (by exact_mod_cast hN)
  rcases le_or_gt D 0 with hD | hD
  · exact hD.trans (mul_nonneg (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)))
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hr0 : ∀ n, r n = 0 := fun n ↦ norm_eq_zero.mp <|
      sq_eq_zero_iff.mp (by rw [norm_sq_euclideanSpace_fin2, hcir n]; ring)
    have hle0 := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h ↦ by simpa using congrArg Fin.val h)
    rw [hr0, hr0, sub_self, norm_zero] at hle0; linarith
  · let z : Fin N → ℂ := fun n ↦ ⟨r n 0, r n 1⟩
    have hz : ∀ n, ‖z n‖ = A := fun n ↦ by rw [Complex.norm_def, show Complex.normSq (z n) = A ^ 2
      by simp only [z, Complex.normSq_mk]; linarith [hcir n], Real.sqrt_sq hA_pos.le]
    let α : Fin N → ℝ := fun n ↦ if 0 ≤ (z n).arg then (z n).arg else (z n).arg + 2 * Real.pi
    have hα_bd : ∀ n, 0 ≤ α n ∧ α n < 2 * Real.pi := fun n ↦ by
      dsimp only [α]; split_ifs with h
      exacts [⟨h, by linarith [Complex.arg_le_pi (z n)]⟩,
        ⟨by linarith [Complex.neg_pi_lt_arg (z n)], by linarith⟩]
    have hα_cs : ∀ n, r n 0 = A * Real.cos (α n) ∧ r n 1 = A * Real.sin (α n) := fun n ↦ by
      have hzne : z n ≠ 0 := fun h0 ↦ by have h1 := hz n; rw [h0, norm_zero] at h1; linarith
      have hc := Complex.cos_arg hzne; have hs := Complex.sin_arg (z n)
      rw [hz n] at hc hs; dsimp only [α]; split_ifs <;>
        simp [z, Real.cos_add_two_pi, Real.sin_add_two_pi, hc, hs, mul_div_cancel₀ _ hA_pos.ne']
    let perm := Tuple.sort α; let idx : ℕ → Fin N := fun m ↦ perm ⟨m % N, Nat.mod_lt _ (by omega)⟩
    let γ : ℕ → ℝ := fun m ↦ α (idx m) + ((m / N : ℕ) : ℝ) * (2 * Real.pi)
    have hγ_cs : ∀ m : ℕ, r (idx m) 0 = A * Real.cos (γ m) ∧ r (idx m) 1 = A * Real.sin (γ m) :=
      fun m ↦ by
        dsimp only [γ]; rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
        exact hα_cs _
    have hγ_sum : ∑ k ∈ Finset.range N, (γ (k + 1) - γ k) = 2 * Real.pi := by
      rw [Finset.sum_range_sub]; dsimp only [γ]; rw [show idx N = idx 0 from
        congrArg perm (Fin.ext (by simp)), Nat.div_self (by omega), Nat.zero_div]; push_cast; ring
    obtain ⟨k, hk_mem, hk_le⟩ : ∃ k ∈ Finset.range N, γ (k + 1) - γ k ≤ 2 * Real.pi / (N : ℝ) := by
      by_contra hall; push Not at hall
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity),
        hγ_sum] at hlt; exact lt_irrefl _ hlt
    have hk : k < N := Finset.mem_range.mp hk_mem
    have hgap_nn : 0 ≤ γ (k + 1) - γ k := by
      dsimp only [γ]; rw [Nat.div_eq_of_lt hk]; by_cases hk1 : k + 1 < N
      · rw [Nat.div_eq_of_lt hk1]; simp only [Nat.cast_zero, zero_mul, add_zero]
        exact sub_nonneg.mpr <| Tuple.monotone_sort α <|
          Fin.le_iff_val_le_val.mpr <| by simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk1]
      · rw [show k + 1 = N by omega, Nat.div_self (by omega),
          show idx N = idx 0 from congrArg perm (Fin.ext (by simp))]
        push_cast; linarith [(hα_bd (idx 0)).1, (hα_bd (idx k)).2]
    have hhalf_le : (γ (k + 1) - γ k) / 2 ≤ Real.pi / (N : ℝ) := by
      linarith [show 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / (N : ℝ)) by ring]
    have hne : idx (k + 1) ≠ idx k := perm.injective.ne fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv; by_cases hk1 : k + 1 < N <;>
        [rw [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk] at hv;
          rw [show k + 1 = N by omega, Nat.mod_self, Nat.mod_eq_of_lt hk] at hv] <;> omega
    have hnorm := norm_sub_of_angle hA_pos.le (hγ_cs (k + 1)).1 (hγ_cs (k + 1)).2
      (hγ_cs k).1 (hγ_cs k).2
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))] at hnorm
    exact (hsep _ _ hne).trans (hnorm.trans_le <| mul_le_mul_of_nonneg_left
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi_le hhalf_le) (by positivity))
/-- Necessity of `D ≤ 2 * A * sin(π / N)` for attaining `δ = A ^ 2 / 2` in problem (P2). -/
theorem dist_le_two_mul_sin_pi_div_of_isFeasibleP2_tight {N : ℕ} {A D : ℝ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hN : 2 ≤ N) (hA : 0 < A)
    (hfeas : IsFeasibleP2 (circularRegion A) D r (A ^ 2 / 2)) :
    D ≤ 2 * A * Real.sin (Real.pi / (N : ℝ)) := by
  have hf := (isFeasibleP2_iff (circularRegion A) D r (A ^ 2 / 2)).mp hfeas
  have hmin := le_antisymm (min_condSampleVar_le_of_mem_circularRegion (by omega) hA.le
    hf.2.2.2.2.1) (le_min hf.2.2.1 hf.2.2.2.1)
  exact dist_le_two_mul_sin_pi_div_of_on_circle hN hA.le
    ((min_condSampleVar_eq_iff_of_circularRegion (by omega) hA hf.2.2.2.2.1).mp hmin).2.2.2.2
    hf.2.2.2.2.2
/-! ### Four-Fold Symmetric Circular Optimum for `N = 4 * K` -/
private lemma zero_mean_uncorrelated_moments {N : ℕ} (hN : 0 < N) (v : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (hx : ∑ n, r n 0 = 0) (hy : ∑ n, r n 1 = 0)
    (hx2 : ∑ n, r n 0 ^ 2 = (N : ℝ) * v) (hy2 : ∑ n, r n 1 ^ 2 = (N : ℝ) * v)
    (hxy : ∑ n, r n 0 * r n 1 = 0) :
    sampleMean (xCoord r) = 0 ∧ sampleMean (yCoord r) = 0 ∧ sampleVariance (xCoord r) = v ∧
      sampleVariance (yCoord r) = v ∧ sampleCovariance (xCoord r) (yCoord r) = 0 ∧
      condSampleVar (xCoord r) (yCoord r) = v ∧ condSampleVar (yCoord r) (xCoord r) = v := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmx : sampleMean (xCoord r) = 0 := by simp [sampleMean_apply, hx]
  have hmy : sampleMean (yCoord r) = 0 := by simp [sampleMean_apply, hy]
  have hvx : sampleVariance (xCoord r) = v := by
    rw [sampleVariance_eq_mean_sq_sub_sq, hmx]; simp [hx2, hN']
  have hvy : sampleVariance (yCoord r) = v := by
    rw [sampleVariance_eq_mean_sq_sub_sq, hmy]; simp [hy2, hN']
  have hcov : sampleCovariance (xCoord r) (yCoord r) = 0 := by
    rw [sampleCovariance_eq_mean_mul_sub_mul, hmx, hmy]; simp [hxy]
  exact ⟨hmx, hmy, hvx, hvy, hcov, by simp [condSampleVar_def, hvx, hcov],
    by simp [condSampleVar_def, hvy, sampleCovariance_comm, hcov]⟩
private lemma circularGroupPoint_sums (A ρ : ℝ) :
    (∑ i : Fin 4, circularGroupPoint A ρ i 0 = 0) ∧ (∑ i : Fin 4, circularGroupPoint A ρ i 1 = 0) ∧
      (∑ i : Fin 4, circularGroupPoint A ρ i 0 ^ 2 = 2 * A ^ 2) ∧
      (∑ i : Fin 4, circularGroupPoint A ρ i 1 ^ 2 = 2 * A ^ 2) ∧
      (∑ i : Fin 4, circularGroupPoint A ρ i 0 * circularGroupPoint A ρ i 1 = 0) := by
  simp only [Fin.sum_univ_four, (circularGroupPoint_zero A ρ).1, (circularGroupPoint_zero A ρ).2,
    (circularGroupPoint_one A ρ).1, (circularGroupPoint_one A ρ).2,
    (circularGroupPoint_two A ρ).1, (circularGroupPoint_two A ρ).2,
    (circularGroupPoint_three A ρ).1, (circularGroupPoint_three A ρ).2]
  have hcs := Real.cos_sq_add_sin_sq ρ
  exact ⟨by ring, by ring, by nlinarith [sq_nonneg A], by nlinarith [sq_nonneg A], by ring⟩
/-- Empirical means, variances, and covariance of `circularGroupPoint A ρ`. -/
theorem moments_circularGroupPoint (A ρ : ℝ) :
    sampleMean (xCoord (circularGroupPoint A ρ)) = 0 ∧
      sampleMean (yCoord (circularGroupPoint A ρ)) = 0 ∧
      sampleVariance (xCoord (circularGroupPoint A ρ)) = A ^ 2 / 2 ∧
      sampleVariance (yCoord (circularGroupPoint A ρ)) = A ^ 2 / 2 ∧
      sampleCovariance (xCoord (circularGroupPoint A ρ)) (yCoord (circularGroupPoint A ρ)) = 0 := by
  obtain ⟨hsx, hsy, hsx2, hsy2, hsxy⟩ := circularGroupPoint_sums A ρ
  have hm := zero_mean_uncorrelated_moments (by norm_num) (A ^ 2 / 2) (circularGroupPoint A ρ)
    hsx hsy (by rw [hsx2]; push_cast; ring) (by rw [hsy2]; push_cast; ring) hsxy
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩
private def blockEquiv4 (K : ℕ) : Fin K × Fin 4 ≃ Fin (4 * K) where
  toFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  invFun n := (⟨n.val / 4, Nat.div_lt_of_lt_mul (by linarith [n.isLt])⟩,
    ⟨n.val % 4, Nat.mod_lt _ (by norm_num)⟩)
  left_inv p := by ext <;> dsimp only <;> omega
  right_inv n := by ext; dsimp only; omega
private lemma sum_circularOptimalAPV {K : ℕ} (A : ℝ) (ρ : Fin K → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ∑ n : Fin (4 * K), f (circularOptimalAPV A ρ n) =
      ∑ k : Fin K, ∑ i : Fin 4, f (circularGroupPoint A (ρ k) i) := by
  rw [← (blockEquiv4 K).sum_comp (fun n ↦ f (circularOptimalAPV A ρ n)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  change f (circularOptimalAPV A ρ ⟨4 * k.val + i.val, _⟩) = _; rw [circularOptimalAPV_mul_add]
/-- Every point of `circularOptimalAPV A ρ` belongs to `circularRegion A` when `0 ≤ A`. -/
theorem circularOptimalAPV_mem_circularRegion {K : ℕ} {A : ℝ} (hA : 0 ≤ A) (ρ : Fin K → ℝ)
    (n : Fin (4 * K)) : circularOptimalAPV A ρ n ∈ circularRegion A :=
  (mem_circularRegion_iff hA _).mpr
    (by rw [circularOptimalAPV_apply]; exact (circularGroupPoint_sq_add_sq A _ _).le)
/-- Full-array empirical moments and `condSampleVar` of `circularOptimalAPV A ρ`. -/
theorem moments_circularOptimalAPV {K : ℕ} (hK : 0 < K) (A : ℝ) (ρ : Fin K → ℝ) :
    sampleMean (xCoord (circularOptimalAPV A ρ)) = 0 ∧
      sampleMean (yCoord (circularOptimalAPV A ρ)) = 0 ∧
      sampleVariance (xCoord (circularOptimalAPV A ρ)) = A ^ 2 / 2 ∧
      sampleVariance (yCoord (circularOptimalAPV A ρ)) = A ^ 2 / 2 ∧
      sampleCovariance (xCoord (circularOptimalAPV A ρ)) (yCoord (circularOptimalAPV A ρ)) = 0 ∧
      condSampleVar (xCoord (circularOptimalAPV A ρ)) (yCoord (circularOptimalAPV A ρ)) =
        A ^ 2 / 2 ∧
      condSampleVar (yCoord (circularOptimalAPV A ρ)) (xCoord (circularOptimalAPV A ρ)) =
        A ^ 2 / 2 := by
  refine zero_mean_uncorrelated_moments (by omega) (A ^ 2 / 2) _ ?_ ?_ ?_ ?_ ?_
  · rw [sum_circularOptimalAPV A ρ (fun p ↦ p 0)]
    simp only [(circularGroupPoint_sums A _).1, Finset.sum_const_zero]
  · rw [sum_circularOptimalAPV A ρ (fun p ↦ p 1)]
    simp only [(circularGroupPoint_sums A _).2.1, Finset.sum_const_zero]
  · rw [sum_circularOptimalAPV A ρ (fun p ↦ p 0 ^ 2)]; simp only [
      (circularGroupPoint_sums A _).2.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  · rw [sum_circularOptimalAPV A ρ (fun p ↦ p 1 ^ 2)]; simp only [
      (circularGroupPoint_sums A _).2.2.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  · rw [sum_circularOptimalAPV A ρ (fun p ↦ p 0 * p 1)]
    simp only [(circularGroupPoint_sums A _).2.2.2.2, Finset.sum_const_zero]
private lemma add_step_lower {g : ℕ → ℝ} {c : ℝ} (hstep : ∀ s : ℕ, c ≤ g (s + 1) - g s)
    (a d : ℕ) : (d : ℝ) * c ≤ g (a + d) - g a := by
  induction d with
  | zero => simp
  | succ m ih => have hm := hstep (a + m); rw [← add_assoc]; push_cast; linarith
/-- Under `IsValidCircularAngles A D ρ`, distinct points of `circularOptimalAPV` are `≥ D` apart. -/
theorem dist_ge_of_isValidCircularAngles {K : ℕ} {A D : ℝ} {ρ : Fin K → ℝ}
    (hK : 0 < K) (hA : 0 < A) (hD : 0 ≤ D) (hρ : IsValidCircularAngles A D ρ)
    {m n : Fin (4 * K)} (hmn : m ≠ n) :
    D ≤ ‖circularOptimalAPV A ρ m - circularOptimalAPV A ρ n‖ := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos; · exact norm_nonneg _
  obtain ⟨_, _, hρ_adj, hρ_wrap⟩ := (isValidCircularAngles_iff A D ρ).mp hρ
  let φ := Real.arcsin (D / (2 * A)); have hφ_nn : 0 ≤ φ := Real.arcsin_nonneg.mpr (by positivity)
  let ψ : ℕ → ℝ := fun t ↦ ρ ⟨t % K, Nat.mod_lt _ hK⟩ + ((t / K : ℕ) : ℝ) * (Real.pi / 2)
  have hψ_eval : ∀ q r (hr : r < K), ψ (K * q + r) = ρ ⟨r, hr⟩ + (q : ℝ) * (Real.pi / 2) :=
    fun q r hr ↦ by
      dsimp only [ψ]; rw [show (⟨(K * q + r) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨r, hr⟩ from
        Fin.ext (by simp [Nat.mod_eq_of_lt hr]), Nat.mul_add_div hK, Nat.div_eq_of_lt hr, add_zero]
  have hψ_step : ∀ s : ℕ, 2 * φ ≤ ψ (s + 1) - ψ s := fun s ↦ by
    let q := s / K; let r := s % K; have hr : r < K := Nat.mod_lt s hK
    have hqr : K * q + r = s := Nat.div_add_mod s K
    have hs0 := hψ_eval q r hr; rw [hqr] at hs0; by_cases hr1 : r + 1 < K
    · have hs1 := hψ_eval q (r + 1) hr1
      rw [show K * q + (r + 1) = s + 1 by omega] at hs1
      linarith [hρ_adj ⟨r, hr⟩ ⟨r + 1, hr1⟩ rfl]
    · have hs1 := hψ_eval (q + 1) 0 hK
      have hkq : K * (q + 1) + 0 = s + 1 := by rw [mul_add, mul_one]; omega
      rw [hkq] at hs1; rw [show (⟨r, hr⟩ : Fin K) = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ from
        Fin.ext (show r = K - 1 by omega)] at hs0; push_cast at hs1; linarith [hρ_wrap hK]
  have hψ_per : ∀ t : ℕ, ψ (t + 4 * K) = ψ t + 2 * Real.pi := fun t ↦ by
    have ht0 := hψ_eval (t / K) (t % K) (Nat.mod_lt t hK); rw [Nat.div_add_mod] at ht0
    have ht1 := hψ_eval (t / K + 4) (t % K) (Nat.mod_lt t hK)
    rw [show K * (t / K + 4) + t % K = t + 4 * K by linarith [Nat.div_add_mod t K]] at ht1
    rw [ht0, ht1]; push_cast; ring
  have hφ_lt : φ < Real.pi / 2 := by
    have h := add_step_lower hψ_step 0 (4 * K); rw [hψ_per 0, Nat.cast_mul, Nat.cast_ofNat] at h
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK]
  have hsin_φ : Real.sin φ = D / (2 * A) := Real.sin_arcsin
    (by linarith [show 0 ≤ D / (2 * A) by positivity])
    (by by_contra hgt; push Not at hgt; linarith [Real.arcsin_of_one_le hgt.le])
  have hgap : ∀ {a b : ℕ}, a < b → 2 * φ ≤ ψ b - ψ a := fun {a b} hab ↦ by
    have h := add_step_lower hψ_step a (b - a); rw [Nat.add_sub_of_le hab.le] at h
    nlinarith [show (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) by exact_mod_cast Nat.sub_pos_of_lt hab]
  let e4 := (blockEquiv4 K).symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  have he4_cs : ∀ p : Fin (4 * K), circularOptimalAPV A ρ p 0 = A * Real.cos (ψ (e4 p).val) ∧
      circularOptimalAPV A ρ p 1 = A * Real.sin (ψ (e4 p).val) := fun p ↦ by
    rw [circularOptimalAPV_apply, circularGroupPoint_coord_zero, circularGroupPoint_coord_one,
      show (e4 p).val = K * (p.val % 4) + p.val / 4 from add_comm _ _,
      hψ_eval (p.val % 4) (p.val / 4) (Nat.div_lt_of_lt_mul (by linarith [p.isLt]))]
    exact ⟨rfl, rfl⟩
  have harc : ∀ {p q : Fin (4 * K)}, (e4 p).val < (e4 q).val →
      D ≤ ‖circularOptimalAPV A ρ q - circularOptimalAPV A ρ p‖ := fun {p q} hlt ↦ by
    have hlow := hgap hlt
    have hhigh := hgap (show (e4 q).val < (e4 p).val + 4 * K by linarith [(e4 q).isLt])
    rw [hψ_per] at hhigh; set δ := (ψ (e4 q).val - ψ (e4 p).val) / 2 with hδ
    have hsin_le : D / (2 * A) ≤ |Real.sin δ| := by
      refine (?_ : D / (2 * A) ≤ Real.sin δ).trans (le_abs_self _)
      rw [← hsin_φ]; rcases le_total δ (Real.pi / 2) with hh | hh
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hh (by linarith)
      · rw [← Real.sin_pi_sub δ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [norm_sub_of_angle hA.le (he4_cs q).1 (he4_cs q).2 (he4_cs p).1 (he4_cs p).2]
    exact (show D = 2 * A * (D / (2 * A)) by field_simp [hA.ne']).trans_le
      (mul_le_mul_of_nonneg_left hsin_le (by positivity))
  rcases lt_trichotomy (e4 m).val (e4 n).val with hlt | heq | hgt
  exacts [by rw [norm_sub_rev]; exact harc hlt, absurd (e4.injective (Fin.ext heq)) hmn, harc hgt]
/-- Under `IsValidCircularAngles A D ρ`, `circularOptimalAPV A ρ` is feasible at `δ = A ^ 2 / 2`. -/
theorem isFeasibleP2_circularOptimalAPV {K : ℕ} {A D : ℝ} {ρ : Fin K → ℝ}
    (hK : 0 < K) (hA : 0 < A) (hD : 0 ≤ D) (hρ : IsValidCircularAngles A D ρ) :
    IsFeasibleP2 (circularRegion A) D (circularOptimalAPV A ρ) (A ^ 2 / 2) := by
  rw [isFeasibleP2_iff]; have hm := moments_circularOptimalAPV hK A ρ
  exact ⟨by rw [hm.2.2.1]; positivity, by rw [hm.2.2.2.1]; positivity, hm.2.2.2.2.2.1.ge,
    hm.2.2.2.2.2.2.ge, circularOptimalAPV_mem_circularRegion hA.le ρ,
    fun _ _ hmn ↦ dist_ge_of_isValidCircularAngles hK hA hD hρ hmn⟩
/-- For `0 < K`, `circularOptimalAPV A ρ` achieves the circular-region min-max Cramér–Rao bound. -/
theorem max_crb2D_circularOptimalAPV {K : ℕ} {σ lam P : ℝ} {T : ℕ} {β : ℂ} (hK : 0 < K)
    (A : ℝ) (ρ : Fin K → ℝ) : max (crb2DU σ lam P T β (circularOptimalAPV A ρ))
      (crb2DV σ lam P T β (circularOptimalAPV A ρ)) = σ ^ 2 * lam ^ 2 /
        (4 * Real.pi ^ 2 * (T : ℝ) * P * ((4 * K : ℕ) : ℝ) * ‖β‖ ^ 2 * A ^ 2) := by
  have hm := moments_circularOptimalAPV hK A ρ
  rw [crb2DU_def, crb2DV_def, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2, max_self, crbPrefactor_div_half_sq]
/-- Uniform first-quadrant rotation angles `ρ_k = k * π / (2 K)`. -/
noncomputable def uniformCircularAngles (K : ℕ) (k : Fin K) : ℝ :=
  (k : ℝ) * (Real.pi / (2 * (K : ℝ)))
theorem uniformCircularAngles_def (K : ℕ) :
    uniformCircularAngles K = fun (k : Fin K) ↦ (k : ℝ) * (Real.pi / (2 * (K : ℝ))) := by rfl
@[simp] theorem uniformCircularAngles_apply (K : ℕ) (k : Fin K) :
    uniformCircularAngles K k = (k : ℝ) * (Real.pi / (2 * (K : ℝ))) := by rfl
/-- `uniformCircularAngles K` satisfies `IsValidCircularAngles A D` when `D ≤ 2 A sin(π / 4K)`. -/
theorem isValidCircularAngles_uniformCircularAngles {K : ℕ} {A D : ℝ} (hK : 0 < K) (hA : 0 < A)
    (hD : D ≤ 2 * A * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ))) :
    IsValidCircularAngles A D (uniformCircularAngles K) := by
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hstep : 0 < Real.pi / (2 * (K : ℝ)) := by positivity
  have hle_pi2 : Real.pi / ((4 * K : ℕ) : ℝ) ≤ Real.pi / 2 := div_le_div_of_nonneg_left
    Real.pi_pos.le zero_lt_two (by exact_mod_cast (show 2 ≤ 4 * K by omega))
  have harcsin : 2 * Real.arcsin (D / (2 * A)) ≤ Real.pi / (2 * (K : ℝ)) := by
    have hdiv : D / (2 * A) ≤ Real.sin (Real.pi / ((4 * K : ℕ) : ℝ)) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h1 := Real.arcsin_le_arcsin hdiv
    rw [Real.arcsin_sin (by linarith [show 0 ≤ Real.pi / ((4 * K : ℕ) : ℝ) by positivity]) hle_pi2,
      show Real.pi / ((4 * K : ℕ) : ℝ) = (Real.pi / (2 * (K : ℝ))) / 2 by push_cast; ring] at h1
    linarith
  rw [isValidCircularAngles_iff]
  refine ⟨fun k ↦ ?_, fun _ _ hij ↦ ?_, fun i j hij ↦ ?_, fun hK' ↦ ?_⟩
  · rw [uniformCircularAngles_apply]; have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt.le
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right hk_le hstep.le).trans_eq (by field_simp)⟩
  · simp only [uniformCircularAngles_apply]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep
  · simp only [uniformCircularAngles_apply]
    rw [show (j : ℝ) = (i : ℝ) + 1 by exact_mod_cast hij.symm]; linarith
  · simp only [uniformCircularAngles_apply, Nat.cast_zero, zero_mul]
    change 2 * Real.arcsin (D / (2 * A)) ≤ 0 - ((K - 1 : ℕ) : ℝ) * (Real.pi / (2 * (K : ℝ))) + _
    rw [Nat.cast_sub hK', Nat.cast_one]
    linarith [show 0 - ((K : ℝ) - 1) * (Real.pi / (2 * (K : ℝ))) + Real.pi / 2 =
      Real.pi / (2 * (K : ℝ)) by field_simp [hKne]; ring]
/-- Existence of valid circular rotation angles whenever `0 ≤ D ≤ 2 * A * sin(π / (4 * K))`. -/
theorem exists_isValidCircularAngles {K : ℕ} {A D : ℝ} (hK : 0 < K) (hA : 0 < A) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * A * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ))) :
    ∃ ρ : Fin K → ℝ, IsValidCircularAngles A D ρ ∧
      IsFeasibleP2 (circularRegion A) D (circularOptimalAPV A ρ) (A ^ 2 / 2) :=
  ⟨uniformCircularAngles K, isValidCircularAngles_uniformCircularAngles hK hA hD,
    isFeasibleP2_circularOptimalAPV hK hA hD0
      (isValidCircularAngles_uniformCircularAngles hK hA hD)⟩
private lemma isValidCircularAngles_fin2_pi12 {A a b : ℝ} (hA : 0 < A) (ha : 0 ≤ a)
    (hab : Real.pi / 6 ≤ b - a) (hb : b ≤ Real.pi / 2) (hw : Real.pi / 6 ≤ a - b + Real.pi / 2) :
    IsValidCircularAngles A (2 * A * Real.sin (Real.pi / 12)) ![a, b] := by
  have hpi := Real.pi_pos
  have harcsin : 2 * Real.arcsin (2 * A * Real.sin (Real.pi / 12) / (2 * A)) = Real.pi / 6 := by
    rw [mul_div_cancel_left₀ _ (by positivity : (2 * A : ℝ) ≠ 0),
      Real.arcsin_sin (by linarith) (by linarith)]; ring
  rw [isValidCircularAngles_iff]
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ by simp [harcsin]; linarith⟩
  · fin_cases k; exacts [(⟨ha, by linarith⟩ : 0 ≤ a ∧ a ≤ Real.pi / 2),
      (⟨by linarith, hb⟩ : 0 ≤ b ∧ b ≤ Real.pi / 2)]
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
  · rw [harcsin]; fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
/-- First explicit `N = 8` (`K = 2`) valid circular-angle solution `![π / 6, π / 3]`. -/
theorem isValidCircularAngles_example_left {A : ℝ} (hA : 0 < A) :
    IsValidCircularAngles A (2 * A * Real.sin (Real.pi / 12)) ![Real.pi / 6, Real.pi / 3] :=
  have := Real.pi_pos
  isValidCircularAngles_fin2_pi12 hA (by positivity) (by linarith) (by linarith) (by linarith)
/-- Second explicit `N = 8` (`K = 2`) valid circular-angle solution `![0, π / 4]`. -/
theorem isValidCircularAngles_example_right {A : ℝ} (hA : 0 < A) :
    IsValidCircularAngles A (2 * A * Real.sin (Real.pi / 12)) ![0, Real.pi / 4] :=
  have := Real.pi_pos
  isValidCircularAngles_fin2_pi12 hA le_rfl (by linarith) (by linarith) (by linarith)
/-- Distinctness of the two explicit `N = 8` circular optimal antenna position vectors. -/
theorem circularOptimalAPV_example_ne {A : ℝ} (hA : 0 < A) :
    circularOptimalAPV A ![Real.pi / 6, Real.pi / 3] ≠
      circularOptimalAPV A ![0, Real.pi / 4] := by
  intro h
  have h0 := congrArg (fun r : Fin (4 * 2) → EuclideanSpace ℝ (Fin 2) ↦ r 0 0) h
  dsimp only at h0
  have hl : circularOptimalAPV A ![Real.pi / 6, Real.pi / 3] 0 0 = A * Real.cos (Real.pi / 6) := by
    rw [circularOptimalAPV_apply]; simp
  have hr : circularOptimalAPV A ![0, Real.pi / 4] 0 0 = A * Real.cos 0 := by
    rw [circularOptimalAPV_apply]; simp
  rw [hl, hr, Real.cos_pi_div_six, Real.cos_zero] at h0
  have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith
/-! ### General 2D Region Bounds and Square-Region Specializations -/
/-- Supremum objective value `δ(C)` of problem (P2) over movement region `C`. -/
noncomputable def optDelta2D (N : ℕ) (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ) : ℝ :=
  sSup {δ : ℝ | ∃ r : Fin N → EuclideanSpace ℝ (Fin 2), IsFeasibleP2 C D r δ}
theorem optDelta2D_def (N : ℕ) (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ) : optDelta2D N C D =
    sSup {δ : ℝ | ∃ r : Fin N → EuclideanSpace ℝ (Fin 2), IsFeasibleP2 C D r δ} := by rfl
/-- Infimum worst-case Cramér–Rao bound `CRB̄(C)` over non-degenerate feasible arrays in `C`. -/
noncomputable def minMaxCRB2D (σ lam P : ℝ) (T N : ℕ) (β : ℂ)
    (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ),
    0 < δ ∧ IsFeasibleP2 C D r δ ∧ v = max (crb2DU σ lam P T β r) (crb2DV σ lam P T β r)}
theorem minMaxCRB2D_def (σ lam P : ℝ) (T N : ℕ) (β : ℂ) (C : Set (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) : minMaxCRB2D σ lam P T N β C D =
      sInf {v : ℝ | ∃ (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ),
        0 < δ ∧ IsFeasibleP2 C D r δ ∧
          v = max (crb2DU σ lam P T β r) (crb2DV σ lam P T β r)} := by rfl
/-- Every feasible pair `(r, δ)` in `C ⊆ Metric.closedBall cCir ACir` has `δ ≤ ACir ^ 2 / 2`. -/
theorem delta_le_of_isFeasibleP2_subset_closedBall {N : ℕ} {ACir D δ : ℝ}
    {cCir : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hACir : 0 ≤ ACir)
    (hC : C ⊆ Metric.closedBall cCir ACir) (hfeas : IsFeasibleP2 C D r δ) : δ ≤ ACir ^ 2 / 2 :=
  delta_le_of_isFeasibleP2_circularRegion hACir
    ((isFeasibleP2_closedBall_iff_circularRegion cCir ACir D r δ).mp (hfeas.mono_set hC))
/-- Circumscribed-disk upper bound on `optDelta2D`. -/
theorem optDelta2D_le_of_subset_closedBall {N : ℕ} {ACir D : ℝ} {cCir : EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hACir : 0 ≤ ACir) (hC : C ⊆ Metric.closedBall cCir ACir)
    (hne : ∃ (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ), IsFeasibleP2 C D r δ) :
    optDelta2D N C D ≤ optDelta2D N (Metric.closedBall cCir ACir) D ∧
      optDelta2D N (Metric.closedBall cCir ACir) D ≤ ACir ^ 2 / 2 := by
  obtain ⟨r₀, δ₀, h₀⟩ := hne; rw [optDelta2D_def, optDelta2D_def]
  have hbd : ∀ _x ∈ {δ | ∃ r : Fin N → EuclideanSpace ℝ (Fin 2),
      IsFeasibleP2 (Metric.closedBall cCir ACir) D r δ}, _x ≤ ACir ^ 2 / 2 :=
    fun _ ⟨_, hr⟩ ↦ delta_le_of_isFeasibleP2_subset_closedBall hACir Set.Subset.rfl hr
  exact ⟨csSup_le_csSup ⟨ACir ^ 2 / 2, hbd⟩ ⟨δ₀, r₀, h₀⟩ (fun _ ⟨r, hr⟩ ↦ ⟨r, hr.mono_set hC⟩),
    csSup_le ⟨δ₀, r₀, h₀.mono_set hC⟩ hbd⟩
/-- Circumscribed-disk lower bound on individual feasible 2D Cramér–Rao bounds. -/
theorem max_crb2D_ge_of_subset_closedBall {N : ℕ} {σ lam P ACir D δ : ℝ} {T : ℕ} {β : ℂ}
    {cCir : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P)
    (hβ : β ≠ 0) (hACir : 0 ≤ ACir) (hC : C ⊆ Metric.closedBall cCir ACir) (hδ : 0 < δ)
    (hfeas : IsFeasibleP2 C D r δ) :
    σ ^ 2 * lam ^ 2 / (4 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2 * ACir ^ 2) ≤
      max (crb2DU σ lam P T β r) (crb2DV σ lam P T β r) := by
  have hb := min_max_crb2D_ge_of_isFeasibleP2_circularRegion hσ hlam hT hP hβ hACir hδ
    ((isFeasibleP2_closedBall_iff_circularRegion cCir ACir D r δ).mp (hfeas.mono_set hC))
  have hc := crb2D_add_const σ lam P T β r (-cCir)
  rwa [show (fun n ↦ r n - cCir) = fun n ↦ r n + (-cCir) from funext fun _ ↦ sub_eq_add_neg _ _,
    hc.1, hc.2.1] at hb
/-- Circumscribed-disk lower bound on `minMaxCRB2D`. -/
theorem minMaxCRB2D_ge_of_subset_closedBall {N : ℕ} {σ lam P ACir D : ℝ} {T : ℕ} {β : ℂ}
    {cCir : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))} (hσ : 0 < σ)
    (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P) (hβ : β ≠ 0) (hACir : 0 ≤ ACir)
    (hC : C ⊆ Metric.closedBall cCir ACir)
    (hne : ∃ (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ), 0 < δ ∧ IsFeasibleP2 C D r δ) :
    σ ^ 2 * lam ^ 2 / (4 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2 * ACir ^ 2) ≤
      minMaxCRB2D σ lam P T N β C D := by
  obtain ⟨r₀, δ₀, hδ₀, h₀⟩ := hne; rw [minMaxCRB2D_def]
  exact le_csInf ⟨_, r₀, δ₀, hδ₀, h₀, rfl⟩ fun _ ⟨_, _, hδ, hr, hv⟩ ↦
    hv ▸ max_crb2D_ge_of_subset_closedBall hσ hlam hT hP hβ hACir hC hδ hr
private lemma isFeasibleP2_shifted_inscribed {K : ℕ} {AIns D : ℝ}
    {cIns : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))} (hK : 0 < K)
    (hAIns : 0 < AIns) (hD0 : 0 ≤ D) (hD : D ≤ 2 * AIns * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ)))
    (hIns : Metric.closedBall cIns AIns ⊆ C) :
    IsFeasibleP2 C D (fun n ↦ circularOptimalAPV AIns (uniformCircularAngles K) n + cIns)
      (AIns ^ 2 / 2) := by
  refine IsFeasibleP2.mono_set hIns ?_
  have hsub : (fun n ↦ circularOptimalAPV AIns (uniformCircularAngles K) n + cIns - cIns) =
      circularOptimalAPV AIns (uniformCircularAngles K) := funext fun _ ↦ add_sub_cancel_right _ _
  rw [isFeasibleP2_closedBall_iff_circularRegion, hsub]
  exact isFeasibleP2_circularOptimalAPV hK hAIns hD0
    (isValidCircularAngles_uniformCircularAngles hK hAIns hD)
/-- Two-sided inscribed and circumscribed disk bounds on `optDelta2D (4 * K) C D`. -/
theorem inscribed_circumscribed_optDelta2D_bounds {K : ℕ} {AIns ACir D : ℝ}
    {cIns cCir : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))} (hK : 0 < K)
    (hAIns : 0 < AIns) (hACir : 0 ≤ ACir) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * AIns * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ)))
    (hIns : Metric.closedBall cIns AIns ⊆ C) (hCir : C ⊆ Metric.closedBall cCir ACir) :
    (∃ r : Fin (4 * K) → EuclideanSpace ℝ (Fin 2), IsFeasibleP2 C D r (AIns ^ 2 / 2)) ∧
      optDelta2D (4 * K) (Metric.closedBall cIns AIns) D = AIns ^ 2 / 2 ∧
      AIns ^ 2 / 2 ≤ optDelta2D (4 * K) C D ∧ optDelta2D (4 * K) C D ≤ ACir ^ 2 / 2 := by
  have hfIns := isFeasibleP2_shifted_inscribed (cIns := cIns) hK hAIns hD0 hD Set.Subset.rfl
  have hfC := hfIns.mono_set hIns
  have hupIns := optDelta2D_le_of_subset_closedBall hAIns.le Set.Subset.rfl ⟨_, _, hfIns⟩
  have hupC := optDelta2D_le_of_subset_closedBall hACir hCir ⟨_, _, hfC⟩
  have hloIns : AIns ^ 2 / 2 ≤ optDelta2D (4 * K) (Metric.closedBall cIns AIns) D := by
    rw [optDelta2D_def]; exact le_csSup ⟨AIns ^ 2 / 2, fun _ ⟨_, hr⟩ ↦
      delta_le_of_isFeasibleP2_subset_closedBall hAIns.le Set.Subset.rfl hr⟩ ⟨_, hfIns⟩
  exact ⟨⟨_, hfC⟩, le_antisymm hupIns.2 hloIns, hloIns.trans
    (optDelta2D_def _ _ _ ▸ optDelta2D_def _ _ _ ▸ csSup_le_csSup ⟨ACir ^ 2 / 2, fun _ ⟨_, hr⟩ ↦
      delta_le_of_isFeasibleP2_subset_closedBall hACir hCir hr⟩ ⟨_, _, hfIns⟩
      fun _ ⟨r, hr⟩ ↦ ⟨r, hr.mono_set hIns⟩), hupC.1.trans hupC.2⟩
/-- Two-sided inscribed and circumscribed disk bounds on `minMaxCRB2D` for `N = 4 * K`. -/
theorem inscribed_circumscribed_minMaxCRB2D_bounds {K : ℕ} {σ lam P AIns ACir D : ℝ} {T : ℕ} {β : ℂ}
    {cIns cCir : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))} (hσ : 0 < σ)
    (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P) (hβ : β ≠ 0) (hK : 0 < K) (hAIns : 0 < AIns)
    (hACir : 0 ≤ ACir) (hD0 : 0 ≤ D) (hD : D ≤ 2 * AIns * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ)))
    (hIns : Metric.closedBall cIns AIns ⊆ C) (hCir : C ⊆ Metric.closedBall cCir ACir) :
    σ ^ 2 * lam ^ 2 / (4 * Real.pi ^ 2 * (T : ℝ) * P * ((4 * K : ℕ) : ℝ) * ‖β‖ ^ 2 * ACir ^ 2) ≤
      minMaxCRB2D σ lam P T (4 * K) β C D ∧
    minMaxCRB2D σ lam P T (4 * K) β C D ≤ σ ^ 2 * lam ^ 2 /
      (4 * Real.pi ^ 2 * (T : ℝ) * P * ((4 * K : ℕ) : ℝ) * ‖β‖ ^ 2 * AIns ^ 2) := by
  have hfeas_C := isFeasibleP2_shifted_inscribed hK hAIns hD0 hD hIns
  have hc := crb2D_add_const σ lam P T β (circularOptimalAPV AIns (uniformCircularAngles K)) cIns
  refine ⟨minMaxCRB2D_ge_of_subset_closedBall hσ hlam hT hP hβ hACir hCir
    ⟨_, AIns ^ 2 / 2, by positivity, hfeas_C⟩, ?_⟩
  rw [minMaxCRB2D_def, ← max_crb2D_circularOptimalAPV hK AIns (uniformCircularAngles K),
    ← hc.1, ← hc.2.1]
  exact csInf_le ⟨_, fun _ ⟨_, _, hδ, hr, hv⟩ ↦
    hv ▸ max_crb2D_ge_of_subset_closedBall hσ hlam hT hP hβ hACir hCir hδ hr⟩
    ⟨_, AIns ^ 2 / 2, by positivity, hfeas_C, rfl⟩
/-- Exact optimal objective and min-max Cramér–Rao bound on `circularRegion A` for `N = 4 * K`. -/
theorem circularRegion_optDelta2D_and_minMaxCRB2D_four_mul {K : ℕ} {σ lam P A D : ℝ} {T : ℕ}
    {β : ℂ} (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P) (hβ : β ≠ 0) (hK : 0 < K)
    (hA : 0 < A) (hD0 : 0 ≤ D) (hD : D ≤ 2 * A * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ))) :
    optDelta2D (4 * K) (circularRegion A) D = A ^ 2 / 2 ∧
      minMaxCRB2D σ lam P T (4 * K) β (circularRegion A) D = σ ^ 2 * lam ^ 2 /
        (4 * Real.pi ^ 2 * (T : ℝ) * P * ((4 * K : ℕ) : ℝ) * ‖β‖ ^ 2 * A ^ 2) := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) A ⊆ circularRegion A := by
    rw [circularRegion_def]
  have hsup : circularRegion A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) A := by
    rw [circularRegion_def]
  have hopt := inscribed_circumscribed_optDelta2D_bounds hK hA hA.le hD0 hD hsub hsup
  have hcrb := inscribed_circumscribed_minMaxCRB2D_bounds hσ hlam hT hP hβ hK hA hA.le hD0 hD
    hsub hsup
  exact ⟨le_antisymm hopt.2.2.2 hopt.2.2.1, le_antisymm hcrb.2 hcrb.1⟩
/-- The inscribed disk `circularRegion (A / 2)` is contained in `squareRegion A` (`0 ≤ A`). -/
theorem circularRegion_half_subset_squareRegion {A : ℝ} (hA : 0 ≤ A) :
    circularRegion (A / 2) ⊆ squareRegion A := fun p hp ↦ by
  rw [mem_circularRegion_iff (by positivity)] at hp; rw [mem_squareRegion_iff]
  exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [sq_abs]; nlinarith),
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [sq_abs]; nlinarith)⟩
/-- `squareRegion A` is contained in the circumscribed disk `circularRegion (A / √2)` (`0 ≤ A`). -/
theorem squareRegion_subset_circularRegion_div_sqrt_two {A : ℝ} (hA : 0 ≤ A) :
    squareRegion A ⊆ circularRegion (A / Real.sqrt 2) := fun p hp ↦ by
  rw [mem_squareRegion_iff] at hp; rw [mem_circularRegion_iff (by positivity), div_pow,
    Real.sq_sqrt (by norm_num)]
  linarith [sq_abs (p 0) ▸ pow_le_pow_left₀ (abs_nonneg _) hp.1 2,
    sq_abs (p 1) ▸ pow_le_pow_left₀ (abs_nonneg _) hp.2 2]
/-- Sharpness of both the inscribed radius `A / 2` and circumscribed radius `A / √2` for arbitrary
disk centers `c`. -/
theorem squareRegion_radii_sharp {A : ℝ} :
    (0 ≤ A → ∀ (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}, A / 2 < R →
      ¬(Metric.closedBall c R ⊆ squareRegion A)) ∧
    (0 < A → ∀ (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}, R < A / Real.sqrt 2 →
      ¬(squareRegion A ⊆ Metric.closedBall c R)) := by
  refine ⟨fun hA c R hR hsub ↦ ?_, fun hA c R hR hsub ↦ ?_⟩
  · let p : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![if 0 ≤ c 0 then c 0 + R else c 0 - R, c 1]
    have hp_ball : p ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖p - c‖ ^ 2 = R ^ 2 := by
        rw [norm_sq_euclideanSpace_fin2]
        change (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = R ^ 2
        change ((if 0 ≤ c 0 then c 0 + R else c 0 - R) - c 0) ^ 2 + (c 1 - c 1) ^ 2 = R ^ 2
        split_ifs <;> ring
      exact ((sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hsq).le
    have hp := (mem_squareRegion_iff A p).mp (hsub hp_ball)
    change |if 0 ≤ c 0 then c 0 + R else c 0 - R| ≤ A / 2 ∧ |c 1| ≤ A / 2 at hp
    split_ifs at hp with hc0
    · linarith [le_abs_self (c 0 + R)]
    · linarith [neg_le_abs (c 0 - R)]
  · let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![if 0 ≤ c 0 then -(A / 2) else A / 2, if 0 ≤ c 1 then -(A / 2) else A / 2]
    have hp_squ : p ∈ squareRegion A := (mem_squareRegion_iff A p).mpr <| by
      change |if 0 ≤ c 0 then -(A / 2) else A / 2| ≤ A / 2 ∧
        |if 0 ≤ c 1 then -(A / 2) else A / 2| ≤ A / 2
      constructor <;> split_ifs <;> simp [abs_of_pos (half_pos hA)]
    have hp_ball : ‖p - c‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hp_squ
    have h0 : (A / 2) ^ 2 ≤ (p 0 - c 0) ^ 2 := by
      change (A / 2) ^ 2 ≤ ((if 0 ≤ c 0 then -(A / 2) else A / 2) - c 0) ^ 2
      split_ifs <;> nlinarith
    have h1 : (A / 2) ^ 2 ≤ (p 1 - c 1) ^ 2 := by
      change (A / 2) ^ 2 ≤ ((if 0 ≤ c 1 then -(A / 2) else A / 2) - c 1) ^ 2
      split_ifs <;> nlinarith
    have hnorm_sq : (A / Real.sqrt 2) ^ 2 ≤ ‖p - c‖ ^ 2 := by
      rw [norm_sq_euclideanSpace_fin2, div_pow, Real.sq_sqrt (by norm_num)]
      change A ^ 2 / 2 ≤ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2
      linarith
    have hlt : ‖p - c‖ < A / Real.sqrt 2 := lt_of_le_of_lt hp_ball hR
    have hsq_lt : ‖p - c‖ ^ 2 < (A / Real.sqrt 2) ^ 2 := by
      nlinarith [norm_nonneg (p - c), show (0 : ℝ) < A / Real.sqrt 2 by positivity]
    linarith
/-- Upper bound `δ ≤ A ^ 2 / 4` and CRB lower bound for feasible pairs in `squareRegion A`. -/
theorem isFeasibleP2_squareRegion_bounds {N : ℕ} {σ lam P A D δ : ℝ} {T : ℕ} {β : ℂ}
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} (hA : 0 ≤ A)
    (hfeas : IsFeasibleP2 (squareRegion A) D r δ) :
    δ ≤ A ^ 2 / 4 ∧ (0 < σ → 0 < lam → 0 < T → 0 < P → β ≠ 0 → 0 < δ →
      σ ^ 2 * lam ^ 2 / (2 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2 * A ^ 2) ≤
        max (crb2DU σ lam P T β r) (crb2DV σ lam P T β r)) := by
  have hsub := hfeas.mono_set (squareRegion_subset_circularRegion_div_sqrt_two hA)
  have hle := delta_le_of_isFeasibleP2_circularRegion (by positivity) hsub
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hle; refine ⟨by linarith, fun h1 h2 h3 h4 h5 h6 ↦ ?_⟩
  have hb := min_max_crb2D_ge_of_isFeasibleP2_circularRegion h1 h2 h3 h4 h5 (by positivity) h6 hsub
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hb; convert hb using 2; ring
/-- General-`N` circumscribed-disk upper bound `optDelta2D N (squareRegion A) D ≤ A ^ 2 / 4`. -/
theorem optDelta2D_squareRegion_le {N : ℕ} {A D : ℝ} (hA : 0 ≤ A)
    (hne : ∃ (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ), IsFeasibleP2 (squareRegion A) D r δ) :
    optDelta2D N (squareRegion A) D ≤ A ^ 2 / 4 := by
  have hCir : squareRegion A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (A / Real.sqrt 2) :=
    circularRegion_def _ ▸ squareRegion_subset_circularRegion_div_sqrt_two hA
  have hup := optDelta2D_le_of_subset_closedBall (by positivity) hCir hne
  have hsq : (A / Real.sqrt 2) ^ 2 / 2 = A ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  linarith [hup.1, hup.2]
/-- General-`N` circumscribed-disk lower bound on `minMaxCRB2D` over `squareRegion A`. -/
theorem minMaxCRB2D_squareRegion_ge {N : ℕ} {σ lam P A D : ℝ} {T : ℕ} {β : ℂ} (hσ : 0 < σ)
    (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P) (hβ : β ≠ 0) (hA : 0 ≤ A)
    (hne : ∃ (r : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ),
      0 < δ ∧ IsFeasibleP2 (squareRegion A) D r δ) :
    σ ^ 2 * lam ^ 2 / (2 * Real.pi ^ 2 * (T : ℝ) * P * (N : ℝ) * ‖β‖ ^ 2 * A ^ 2) ≤
      minMaxCRB2D σ lam P T N β (squareRegion A) D := by
  have hCir : squareRegion A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (A / Real.sqrt 2) :=
    circularRegion_def _ ▸ squareRegion_subset_circularRegion_div_sqrt_two hA
  have hlb := minMaxCRB2D_ge_of_subset_closedBall hσ hlam hT hP hβ (by positivity) hCir hne
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hlb; convert hlb using 2; ring
/-- Two-sided objective and min-max CRB bounds on `squareRegion A` for `N = 4 * K`. -/
theorem squareRegion_bounds_four_mul {K : ℕ} {σ lam P A D : ℝ} {T : ℕ} {β : ℂ} (hσ : 0 < σ)
    (hlam : 0 < lam) (hT : 0 < T) (hP : 0 < P) (hβ : β ≠ 0) (hK : 0 < K) (hA : 0 < A)
    (hD0 : 0 ≤ D) (hD : D ≤ A * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ))) :
    IsFeasibleP2 (squareRegion A) D
        (circularOptimalAPV (A / 2) (uniformCircularAngles K)) (A ^ 2 / 8) ∧
      (A ^ 2 / 8 ≤ optDelta2D (4 * K) (squareRegion A) D ∧
        optDelta2D (4 * K) (squareRegion A) D ≤ A ^ 2 / 4) ∧
      (σ ^ 2 * lam ^ 2 / (2 * Real.pi ^ 2 * (T : ℝ) * P * ((4 * K : ℕ) : ℝ) * ‖β‖ ^ 2 * A ^ 2) ≤
        minMaxCRB2D σ lam P T (4 * K) β (squareRegion A) D ∧
      minMaxCRB2D σ lam P T (4 * K) β (squareRegion A) D ≤
        σ ^ 2 * lam ^ 2 / (Real.pi ^ 2 * (T : ℝ) * P * ((4 * K : ℕ) : ℝ) * ‖β‖ ^ 2 * A ^ 2)) := by
  have hIns := circularRegion_def (A / 2) ▸ circularRegion_half_subset_squareRegion hA.le
  have hCir := circularRegion_def _ ▸ squareRegion_subset_circularRegion_div_sqrt_two hA.le
  have hD' : D ≤ 2 * (A / 2) * Real.sin (Real.pi / ((4 * K : ℕ) : ℝ)) := by linarith
  have hfeas := (isFeasibleP2_circularOptimalAPV hK (half_pos hA) hD0
    (isValidCircularAngles_uniformCircularAngles hK (half_pos hA) hD')).mono_set
    (circularRegion_half_subset_squareRegion hA.le)
  have hopt :=
    inscribed_circumscribed_optDelta2D_bounds hK (half_pos hA) (by positivity) hD0 hD' hIns hCir
  have hcrb := inscribed_circumscribed_minMaxCRB2D_bounds hσ hlam hT hP hβ hK (half_pos hA)
    (by positivity) hD0 hD' hIns hCir
  simp only [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at hopt hcrb
  exact ⟨by convert hfeas using 1; ring, ⟨by linarith [hopt.2.2.1], by linarith [hopt.2.2.2]⟩,
    ⟨by convert hcrb.1 using 2; ring, by convert hcrb.2 using 2; ring⟩⟩
/-! ### Uniform Planar Array (UPAH / UPAF) Moments and Benchmark Comparison -/
private lemma sum_fin_powers (M : ℕ) : (∑ i : Fin M, (i : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2) ∧
    (∑ i : Fin M, (i : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6) := by
  induction M with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, ih.1, ih.2]; exact ⟨by ring, by ring⟩
private lemma sum_centered_fin (M : ℕ) (d : ℝ) :
    (∑ i : Fin M, (((i : ℝ) - ((M : ℝ) - 1) / 2) * d) = 0) ∧
      (∑ i : Fin M, (((i : ℝ) - ((M : ℝ) - 1) / 2) * d) ^ 2 =
        (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 12 * d ^ 2) := by
  obtain ⟨h1, h2⟩ := sum_fin_powers M
  refine ⟨by rw [← Finset.sum_mul, Finset.sum_sub_distrib, h1, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring, ?_⟩
  simp_rw [show ∀ i : Fin M, (((i : ℝ) - ((M : ℝ) - 1) / 2) * d) ^ 2 =
    ((i : ℝ) ^ 2 - ((M : ℝ) - 1) * (i : ℝ) + (((M : ℝ) - 1) / 2) ^ 2) * d ^ 2 from fun _ ↦ by ring,
    ← Finset.sum_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h1, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
private lemma centered_grid_moments {M : ℕ} (hM : 1 ≤ M) (d : ℝ)
    (r : Fin (M * M) → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ n, r n 0 = (((n.val / M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * d)
    (hy : ∀ n, r n 1 = (((n.val % M : ℕ) : ℝ) - ((M : ℝ) - 1) / 2) * d) :
    sampleCovariance (xCoord r) (yCoord r) = 0 ∧
      sampleVariance (xCoord r) = ((M : ℝ) ^ 2 - 1) / 12 * d ^ 2 ∧
      sampleVariance (yCoord r) = ((M : ℝ) ^ 2 - 1) / 12 * d ^ 2 ∧
      condSampleVar (xCoord r) (yCoord r) = ((M : ℝ) ^ 2 - 1) / 12 * d ^ 2 ∧
      condSampleVar (yCoord r) (xCoord r) = ((M : ℝ) ^ 2 - 1) / 12 * d ^ 2 := by
  let e : Fin M × Fin M ≃ Fin (M * M) := finProdFinEquiv
  let u : Fin M → ℝ := fun i ↦ ((i : ℝ) - ((M : ℝ) - 1) / 2) * d
  obtain ⟨hu1, hu2⟩ : (∑ i, u i = 0) ∧ (∑ i, u i ^ 2 = (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 12 * d ^ 2) :=
    sum_centered_fin M d
  have hsum (f : ℝ → ℝ → ℝ) : ∑ n, f (r n 0) (r n 1) = ∑ i, ∑ j, f (u i) (u j) := by
    rw [← e.sum_comp (fun n ↦ f (r n 0) (r n 1)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h := (finProdFinEquiv_symm_apply (e (i, j))).symm.trans (e.symm_apply_apply (i, j))
    rw [hx, hy, show (e (i, j)).val / M = i.val from congrArg (·.1.val) h,
      show (e (i, j)).val % M = j.val from congrArg (·.2.val) h]
  have hm := zero_mean_uncorrelated_moments (Nat.mul_pos hM hM) (((M : ℝ) ^ 2 - 1) / 12 * d ^ 2) r
    (by rw [hsum (fun x _ ↦ x)]; simp [← Finset.mul_sum, hu1])
    (by rw [hsum (fun _ y ↦ y)]; simp [hu1])
    (by rw [hsum (fun x _ ↦ x ^ 2)]; simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hu2]; push_cast; ring)
    (by rw [hsum (fun _ y ↦ y ^ 2)]; simp only [hu2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    (by rw [hsum (· * ·)]; simp_rw [← Finset.mul_sum, hu1, mul_zero, Finset.sum_const_zero])
  exact ⟨hm.2.2.2.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
/-- Empirical covariance, variances, and `condSampleVar` of `upahAPV M lam` (`1 ≤ M`). -/
theorem condSampleVar_upahAPV {M : ℕ} (hM : 1 ≤ M) (lam : ℝ) :
    sampleCovariance (xCoord (upahAPV M lam)) (yCoord (upahAPV M lam)) = 0 ∧
      sampleVariance (xCoord (upahAPV M lam)) = ((M : ℝ) ^ 2 - 1) / 12 * (lam / 2) ^ 2 ∧
      sampleVariance (yCoord (upahAPV M lam)) = ((M : ℝ) ^ 2 - 1) / 12 * (lam / 2) ^ 2 ∧
      condSampleVar (xCoord (upahAPV M lam)) (yCoord (upahAPV M lam)) =
        ((M : ℝ) ^ 2 - 1) / 12 * (lam / 2) ^ 2 ∧
      condSampleVar (yCoord (upahAPV M lam)) (xCoord (upahAPV M lam)) =
        ((M : ℝ) ^ 2 - 1) / 12 * (lam / 2) ^ 2 :=
  centered_grid_moments hM (lam / 2) (upahAPV M lam) (fun _ ↦ by simp) (fun _ ↦ by simp)
/-- Empirical covariance, variances, and `condSampleVar` of `upafAPV M A` (`2 ≤ M`). -/
theorem condSampleVar_upafAPV {M : ℕ} (hM : 2 ≤ M) (A : ℝ) :
    sampleCovariance (xCoord (upafAPV M A)) (yCoord (upafAPV M A)) = 0 ∧
      sampleVariance (xCoord (upafAPV M A)) = ((M : ℝ) ^ 2 - 1) / 12 * (A / ((M : ℝ) - 1)) ^ 2 ∧
      sampleVariance (yCoord (upafAPV M A)) = ((M : ℝ) ^ 2 - 1) / 12 * (A / ((M : ℝ) - 1)) ^ 2 ∧
      condSampleVar (xCoord (upafAPV M A)) (yCoord (upafAPV M A)) =
        ((M : ℝ) + 1) / (12 * ((M : ℝ) - 1)) * A ^ 2 ∧
      condSampleVar (yCoord (upafAPV M A)) (xCoord (upafAPV M A)) =
        ((M : ℝ) + 1) / (12 * ((M : ℝ) - 1)) * A ^ 2 := by
  have hm := centered_grid_moments (by omega) (A / ((M : ℝ) - 1)) (upafAPV M A)
    (fun n ↦ by rw [upafAPV_apply, Matrix.cons_val_zero, upafSpacing_mul_self])
    (fun n ↦ by rw [upafAPV_apply, Matrix.cons_val_one, Matrix.cons_val_zero, upafSpacing_mul_self])
  have hsimp : ((M : ℝ) ^ 2 - 1) / 12 * (A / ((M : ℝ) - 1)) ^ 2 =
      ((M : ℝ) + 1) / (12 * ((M : ℝ) - 1)) * A ^ 2 := by
    field_simp [show (M : ℝ) - 1 ≠ 0 by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM]]; ring
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1.trans hsimp, hm.2.2.2.2.trans hsimp⟩
/-- Numerical benchmark comparison on `squareRegion (5 * lam)` (`M = 6`, `N = 36`, `0 < lam`). -/
theorem sectionVB_condSampleVar_comparison {lam : ℝ} (hlam : 0 < lam) :
    condSampleVar (xCoord (upahAPV 6 lam)) (yCoord (upahAPV 6 lam)) = 35 / 48 * lam ^ 2 ∧
      condSampleVar (xCoord (upafAPV 6 (5 * lam))) (yCoord (upafAPV 6 (5 * lam))) =
        35 / 12 * lam ^ 2 ∧
      condSampleVar (xCoord (circularOptimalAPV (5 * lam / 2) (uniformCircularAngles 9)))
        (yCoord (circularOptimalAPV (5 * lam / 2) (uniformCircularAngles 9))) =
        25 / 8 * lam ^ 2 ∧
      condSampleVar (xCoord (upahAPV 6 lam)) (yCoord (upahAPV 6 lam)) <
        condSampleVar (xCoord (upafAPV 6 (5 * lam))) (yCoord (upafAPV 6 (5 * lam))) ∧
      condSampleVar (xCoord (upafAPV 6 (5 * lam))) (yCoord (upafAPV 6 (5 * lam))) <
        condSampleVar (xCoord (circularOptimalAPV (5 * lam / 2) (uniformCircularAngles 9)))
          (yCoord (circularOptimalAPV (5 * lam / 2) (uniformCircularAngles 9))) := by
  have h1 : condSampleVar (xCoord (upahAPV 6 lam)) (yCoord (upahAPV 6 lam)) = 35 / 48 * lam ^ 2 :=
    (condSampleVar_upahAPV (M := 6) (by norm_num) lam).2.2.2.1.trans (by norm_num; ring)
  have h2 : condSampleVar (xCoord (upafAPV 6 (5 * lam))) (yCoord (upafAPV 6 (5 * lam))) =
      35 / 12 * lam ^ 2 :=
    (condSampleVar_upafAPV (M := 6) (by norm_num) (5 * lam)).2.2.2.1.trans (by norm_num; ring)
  have h3 : condSampleVar (xCoord (circularOptimalAPV (5 * lam / 2) (uniformCircularAngles 9)))
      (yCoord (circularOptimalAPV (5 * lam / 2) (uniformCircularAngles 9))) = 25 / 8 * lam ^ 2 :=
    (moments_circularOptimalAPV (K := 9) (by norm_num) (5 * lam / 2)
      (uniformCircularAngles 9)).2.2.2.2.2.1.trans (by ring)
  exact ⟨h1, h2, h3, by nlinarith [sq_pos_of_pos hlam], by nlinarith [sq_pos_of_pos hlam]⟩
end Papers.arxiv_2405_01215
