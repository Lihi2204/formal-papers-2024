module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03637.ScalarVariational

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz

/-!
# Primal Radial Boundedness, Dual Slater Truncation, and Mean-Width Concentration Transfer

This module formalizes in Lean under standard Lean axioms the direction-independent feasibility,
Slater interiority, exact finite-radius truncation, and spherical mean-width concentration
transfer bridging the truncated CGMT minimax programs to the untruncated random linear program and
Gaussian polyhedron mean width in Stojnic (`arXiv:2403.03637v1`):

1. **High-probability primal radial boundedness (`2 < α`)**: deterministic lower bound
   `rlpFeasAuxVal_ge` on the auxiliary feasibility functional, Gordon lower-tail decay
   `tendsto_measureReal_rlpFeasVal_lt`, and uniform closed-ball containment
   `tendsto_measureReal_not_subset_closedBall` for `rlpPolyhedron A (a n)`.
2. **Transposed dual Slater functional and exact LP truncation**: transposed Gordon functional
   `rlpDualSlaterVal` on `-Aᵀ`, Gaussian law invariance
   `measurePreserving_neg_transpose_stdGaussianMatrix`, Hahn–Banach polyhedron nonemptiness
   `nonempty_rlpPolyhedron_of_rlpDualSlaterVal`, LP dual optimal multiplier norm bound
   `exists_dualOptimal_norm_le_of_rlpDualSlaterVal`, exact untruncated-to-truncated identities
   `sInf_rlpPolyhedron_eq_rlpTruncPrimalVal_of_slater` and
   `rlpPrimalEReal_eq_rlpTruncPrimalVal_of_slater`, and high-probability positivity
   `tendsto_measureReal_rlpDualSlaterVal_lt`.
3. **Polyhedron mean-width concentration transfer**: exact spherical integral identity
   `polyhedronMeanWidth_eq_on_good_event` on the direction-independent good event, centered
   Poincaré `L¹` concentration `integral_abs_rlpTruncPrimalVal_sub_integral_le`, Fubini and
   right-orthogonal-invariance `L¹` transfer `integral_abs_spherical_rlpTruncPrimalVal_sub_le`,
   and convergence in probability of the spherical integral and `polyhedronMeanWidth` to `-2 * ξ`.

## Source correspondence

* Section 1 (`eq:linconsa0`), Section 2 (`eq:randlincons1`, `eq:randlincons2`), and Section 3
  (`eq:thm2a11a0`–`eq:thm2a11a1`) of `randlppltwdth.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal InnerProductSpace Topology

namespace Papers.arxiv_2403_03637

/-! ### 1. High-probability primal radial boundedness for `2 < α` -/

section PrimalRadialBoundedness

private lemma tendsto_subgamma_poincare_bound {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(t - c / Real.sqrt (n : ℝ)) ^ 2 /
      ((c / Real.sqrt (n : ℝ)) ^ 2 + (c / Real.sqrt (n : ℝ)) * t))) atTop (nhds 0) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu_zero : Tendsto (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hdom : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-((t / (6 * c)) * Real.sqrt (n : ℝ))))
      atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -((t / (6 * c)) * Real.sqrt (n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (by positivity) hsqrt_top)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ hdom
  filter_upwards [eventually_gt_atTop 0,
    hu_zero.eventually (gt_mem_nhds (half_pos ht))] with n hn hu_lt
  have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set u := c / Real.sqrt (n : ℝ)
  have hu_pos : 0 < u := div_pos hc hn_pos
  have hnum : (t / 2) ^ 2 ≤ (t - u) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hquot : (t / (6 * c)) * Real.sqrt (n : ℝ) ≤ (t - u) ^ 2 / (u ^ 2 + u * t) := by
    have h1 : (t / 2) ^ 2 / ((3 / 2 * t) * u) ≤ (t - u) ^ 2 / (u ^ 2 + u * t) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)
    have heq : (t / 2) ^ 2 / ((3 / 2 * t) * u) = (t / (6 * c)) * Real.sqrt (n : ℝ) := by
      dsimp only [u]; field_simp [ht.ne', hc.ne', hn_pos.ne']; ring
    exact heq.symm.le.trans h1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  rw [neg_div]; linarith

/-- Deterministic lower bound on `rlpFeasAuxVal g h` for `0 < n`. -/
theorem rlpFeasAuxVal_ge {m n : ℕ} (hn : 0 < n) (g : Fin m → ℝ) (h : Fin n → ℝ) :
    (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 g)‖ -
        (Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 h‖ ≤ rlpFeasAuxVal g h := by
  let S_x : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  let r_y : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let S_y : Set (EuclideanSpace ℝ (Fin m)) := nonnegClosedBall m r_y
  let gE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 g
  let hE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 h
  have hr_y : 0 ≤ r_y := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have : Nonempty S_x := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [S_x, PiLp.norm_single]⟩
  have : Nonempty S_y := (nonempty_nonnegClosedBall_iff.mpr hr_y).to_subtype
  rw [rlpFeasAuxVal_def, ProbabilityTheory.gordonAuxVal_def, ProbabilityTheory.gordonMinMax_def]
  refine le_ciInf fun u ↦ ?_
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hbdd : BddAbove (Set.range fun y : S_y ↦
      ProbabilityTheory.gordonAuxKernel (fun _ _ ↦ 0) g h u.1 y.1) := by
    refine ⟨r_y * ‖gE‖ + r_y * ‖hE‖, Set.forall_mem_range.mpr fun y ↦ ?_⟩
    rw [ProbabilityTheory.gordonAuxKernel_def, hu_norm, one_mul, add_zero]
    have h1 : ⟪y.1, gE⟫_ℝ ≤ r_y * ‖gE‖ :=
      (real_inner_le_norm y.1 gE).trans (mul_le_mul_of_nonneg_right y.2.2 (norm_nonneg _))
    have h2 : ‖y.1‖ * ⟪u.1, hE⟫_ℝ ≤ r_y * ‖hE‖ := by
      rcases le_total 0 ⟪u.1, hE⟫_ℝ with hnn | hnp
      · exact (mul_le_mul_of_nonneg_right y.2.2 hnn).trans (mul_le_mul_of_nonneg_left
          ((real_inner_le_norm u.1 hE).trans_eq (by rw [hu_norm, one_mul])) hr_y)
      · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hnp).trans (by positivity)
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (posPartVec gE)) with hzero | hpos
  · rw [← hzero, mul_zero, zero_sub]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ S_y :=
      mem_nonnegClosedBall_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using hr_y⟩
    have hle := le_ciSup hbdd ⟨0, h0_mem⟩
    have hval : ProbabilityTheory.gordonAuxKernel (fun _ _ ↦ 0) g h u.1 0 = 0 := by simp
    linarith [mul_nonneg hr_y (norm_nonneg hE)]
  · let y₀ : EuclideanSpace ℝ (Fin m) := (r_y / ‖posPartVec gE‖) • posPartVec gE
    have hy₀_norm : ‖y₀‖ = r_y := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_y hpos.le), div_mul_cancel₀ _ hpos.ne']
    have hy₀_mem : y₀ ∈ S_y := mem_nonnegClosedBall_iff.mpr
      ⟨fun i ↦ mul_nonneg (div_nonneg hr_y hpos.le) (nonneg_posPartVec gE i), hy₀_norm.le⟩
    have hinner_sq : ⟪posPartVec gE, gE⟫_ℝ = ‖posPartVec gE‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Real.norm_eq_abs, sq_abs, posPartVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_total (gE i) 0 with hgi | hgi <;> simp [hgi, sq]
    have hy₀_g : ⟪y₀, gE⟫_ℝ = r_y * ‖posPartVec gE‖ := by
      dsimp only [y₀]; rw [real_inner_smul_left, hinner_sq, sq]; field_simp [hpos.ne']
    have hu_h : -‖hE‖ ≤ ⟪u.1, hE⟫_ℝ := by
      have habs := (neg_le_abs _).trans (abs_real_inner_le_norm u.1 hE)
      rw [hu_norm, one_mul] at habs; linarith
    have hkern : r_y * ‖posPartVec gE‖ - r_y * ‖hE‖ ≤
        ProbabilityTheory.gordonAuxKernel (fun _ _ ↦ 0) g h u.1 y₀ := by
      rw [ProbabilityTheory.gordonAuxKernel_def, hu_norm, one_mul, hy₀_g, hy₀_norm, add_zero]
      linarith [mul_le_mul_of_nonneg_left hu_h hr_y]
    exact hkern.trans (le_ciSup hbdd ⟨y₀, hy₀_mem⟩)

/-- High-probability lower bound on `rlpFeasVal A` below `√(α / 2) - 1` when `m n / n → α`. -/
theorem tendsto_measureReal_rlpFeasVal_lt_of_lt {m : ℕ → ℕ} {α δ : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α))
    (hδ : δ < Real.sqrt (α / 2) - 1) :
    Tendsto (fun n : ℕ ↦
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real {A | rlpFeasVal A < δ})
      atTop (nhds 0) := by
  set η : ℝ := (Real.sqrt (α / 2) - 1 - δ) / 3
  have hη : 0 < η := by dsimp only [η]; linarith
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt ((m n : ℝ) / (2 * n))) atTop
      (nhds (Real.sqrt (α / 2))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (2 * n)) atTop (nhds (α / 2)) := by
      simpa [div_div, mul_comm (2 : ℝ)] using hm.div_const 2
    exact (Real.continuous_sqrt.tendsto _).comp hdiv
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let B₁ : ℕ → ℝ := fun n ↦ 2 * Real.exp (-(η - 1 / Real.sqrt (n : ℝ)) ^ 2 /
    ((1 / Real.sqrt (n : ℝ)) ^ 2 + (1 / Real.sqrt (n : ℝ)) * η))
  have hB₁_lim : Tendsto B₁ atTop (nhds 0) := tendsto_subgamma_poincare_bound zero_lt_one hη
  have hB₁ : Tendsto (fun n : ℕ ↦ 2 * (B₁ n + B₁ n)) atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using (hB₁_lim.add hB₁_lim).const_mul 2
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hB₁
  filter_upwards [eventually_gt_atTop 0,
    hsqrt_lim.eventually (lt_mem_nhds (by linarith : Real.sqrt (α / 2) - η < Real.sqrt (α / 2))),
    hinv_zero.eventually (ge_mem_nhds hη)] with n hn hmn_gt hinv_le
  set μg : Measure (Fin (m n) → ℝ) := Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1
  set μh : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let E₁ : Set (Fin (m n) → ℝ) := {g | η ≤ |(Real.sqrt (n : ℝ))⁻¹ *
    ‖posPartVec (WithLp.toLp 2 g)‖ - Real.sqrt ((m n : ℝ) / (2 * n))|}
  let E₂ : Set (Fin n → ℝ) := {h | η ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 h‖ - 1|}
  have hsub : {p : (Fin (m n) → ℝ) × (Fin n → ℝ) | rlpFeasAuxVal p.1 p.2 < δ} ⊆
      Prod.fst ⁻¹' E₁ ∪ Prod.snd ⁻¹' E₂ := by
    intro p hp; simp only [mem_ofPred_eq, mem_union, mem_preimage, E₁, E₂] at hp ⊢
    have hlow := (rlpFeasAuxVal_ge hn p.1 p.2).trans_lt hp
    by_contra hnot; push Not at hnot
    have hδ_eq : δ = Real.sqrt (α / 2) - 1 - 3 * η := by dsimp only [η]; ring
    linarith [(abs_lt.mp hnot.1).1, (abs_lt.mp hnot.2).2]
  have hE₁_meas : MeasurableSet E₁ := measurableSet_le measurable_const
    ((lipschitzWith_one_posPartVec.continuous.comp (by fun_prop)).norm.const_mul _
      |>.sub continuous_const |>.abs.measurable)
  have hE₂_meas : MeasurableSet E₂ := measurableSet_le measurable_const (by fun_prop)
  have hmp_g : MeasurePreserving (WithLp.toLp 2) μg
      (stdGaussian (EuclideanSpace ℝ (Fin (m n)))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hmp_h : MeasurePreserving (WithLp.toLp 2) μh
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hprob₁ : (μg.prod μh).real (Prod.fst ⁻¹' E₁) ≤ B₁ n := by
    rw [MeasureTheory.measurePreserving_fst.measureReal_preimage hE₁_meas.nullMeasurableSet]
    let S₁ : Set (EuclideanSpace ℝ (Fin (m n))) := {g | η ≤ |(Real.sqrt (n : ℝ))⁻¹ *
      ‖WithLp.toLp 2 (fun i : Fin (m n) ↦ max (1 * g i - 0) 0)‖ -
      Real.sqrt ((n : ℝ)⁻¹ * ∑ _i : Fin (m n), 1 ^ 2 * gaussianPosPartSqMean (0 / 1))|}
    have hS₁_meas : MeasurableSet S₁ := measurableSet_le measurable_const (by fun_prop)
    have hrms : (n : ℝ)⁻¹ * ∑ _i : Fin (m n), (1 : ℝ) ^ 2 * gaussianPosPartSqMean (0 / 1) =
        (m n : ℝ) / (2 * n) := by
      simp only [zero_div, one_pow, one_mul, gaussianPosPartSqMean_zero, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]; ring
    have hE₁_eq : E₁ = WithLp.toLp 2 ⁻¹' S₁ := by
      ext g
      simp only [E₁, S₁, mem_preimage, mem_ofPred_eq, one_mul, sub_zero, hrms, posPartVec_def]
    rw [hE₁_eq, hmp_g.measureReal_preimage hS₁_meas.nullMeasurableSet]
    exact measureReal_abs_div_sqrt_norm_posPart_sub_ge_le one_pos (fun _ ↦ 0) hinv_le
  have hprob₂ : (μg.prod μh).real (Prod.snd ⁻¹' E₂) ≤ B₁ n := by
    rw [MeasureTheory.measurePreserving_snd.measureReal_preimage hE₂_meas.nullMeasurableSet]
    let S₂ : Set (EuclideanSpace ℝ (Fin n)) := {h | η ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖h‖ - 1|}
    have hS₂_meas : MeasurableSet S₂ := measurableSet_le measurable_const (by fun_prop)
    rw [show E₂ = WithLp.toLp 2 ⁻¹' S₂ from rfl,
      hmp_h.measureReal_preimage hS₂_meas.nullMeasurableSet]
    have hinv_eq : (Real.sqrt (n : ℝ))⁻¹ ≤ η := by simpa only [one_div] using hinv_le
    refine (measureReal_abs_div_sqrt_norm_sub_one_ge_le hn hinv_eq).trans_eq ?_
    simp only [B₁, one_div]
  have haux_union : (μg.prod μh).real {p | rlpFeasAuxVal p.1 p.2 < δ} ≤
      (μg.prod μh).real (Prod.fst ⁻¹' E₁) + (μg.prod μh).real (Prod.snd ⁻¹' E₂) :=
    (measureReal_mono (μ := μg.prod μh) hsub).trans (measureReal_union_le _ _)
  linarith [rlpFeas_gordon_measureReal_lt_le (m := m n) hn δ]

/-- High-probability radial feasibility lower bound at `δ = (√(α / 2) - 1) / 2 > 0`
for `2 < α`. -/
theorem tendsto_measureReal_rlpFeasVal_lt {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | rlpFeasVal A < (Real.sqrt (α / 2) - 1) / 2}) atTop (nhds 0) := by
  have hgt1 : 1 < Real.sqrt (α / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  exact tendsto_measureReal_rlpFeasVal_lt_of_lt hm (by linarith)

/-- High-probability containment of `rlpPolyhedron A (a n)` in `Metric.closedBall 0 R_x` when
`2 < α` and `n⁻¹ ∑ᵢ (a n i)^2 ≤ M` eventually. -/
theorem tendsto_measureReal_not_subset_closedBall {m : ℕ → ℕ} {α M R_x : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 2 < α)
    {a : ∀ n : ℕ, Fin (m n) → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin (m n), (a n i) ^ 2 ≤ M)
    (hRx : Real.sqrt M / ((Real.sqrt (α / 2) - 1) / 2) ≤ R_x) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ¬ (rlpPolyhedron A (a n) ⊆ Metric.closedBall 0 R_x)}) atTop (nhds 0) := by
  set δ : ℝ := (Real.sqrt (α / 2) - 1) / 2
  have hδ_pos : 0 < δ := by
    have hgt1 : 1 < Real.sqrt (α / 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    dsimp only [δ]; linarith
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_rlpFeasVal_lt hm hα)
  filter_upwards [eventually_gt_atTop 0, ha] with n hn ha_le
  refine measureReal_mono fun A hnot ↦ ?_
  simp only [mem_ofPred_eq] at hnot ⊢
  by_contra hge; push Not at hge
  refine hnot fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx_le := rlpPolyhedron_subset_closedBall_of_feas hn hδ_pos hge x hx
  have hnorm_le : (Real.sqrt (n : ℝ))⁻¹ * ‖posPartVec (WithLp.toLp 2 (a n))‖ ≤ Real.sqrt M := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))) ha_le
    simp only [Real.norm_eq_abs, sq_abs, posPartVec_apply]
    rcases le_total (a n i) 0 with hni | hni
    · rw [max_eq_right hni, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hni]
  exact (hx_le.trans (div_le_div_of_nonneg_right hnorm_le hδ_pos.le)).trans hRx

end PrimalRadialBoundedness

/-! ### 2. Transposed dual Slater functional, polyhedron nonemptiness, and LP dual norm bound -/

section TransposedDualSlater

/-- Linear coupling `ψ(v, u) = ⟪v, a⟫_ℝ` for the transposed dual Slater Gordon functional. -/
def rlpDualSlaterPsi {m n : ℕ} (a : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (_u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪v, WithLp.toLp 2 a⟫_ℝ

/-- Definitional unfolding of `rlpDualSlaterPsi`. -/
theorem rlpDualSlaterPsi_def {m n : ℕ} (a : Fin m → ℝ) :
    rlpDualSlaterPsi (n := n) a = fun v _u ↦ ⟪v, WithLp.toLp 2 a⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `rlpDualSlaterPsi`. -/
@[simp, grind =]
theorem rlpDualSlaterPsi_apply {m n : ℕ} (a : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    rlpDualSlaterPsi a v u = ⟪v, WithLp.toLp 2 a⟫_ℝ := by
  rfl

/-- Joint continuity of `rlpDualSlaterPsi a`. -/
theorem continuous_rlpDualSlaterPsi {m n : ℕ} (a : Fin m → ℝ) :
    Continuous (Function.uncurry (rlpDualSlaterPsi (n := n) a)) := by
  change Continuous fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
    ⟪q.1, WithLp.toLp 2 a⟫_ℝ
  fun_prop

/-- Transposed dual Slater Gordon min-max value
`min_{v ∈ nonnegSphere m (√n)⁻¹} max_{‖u‖ ≤ x₀} ⟪v, a - A u⟫_ℝ`. -/
def rlpDualSlaterVal {m n : ℕ} (x₀ : ℝ) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ProbabilityTheory.gordonPrimalVal (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
    (Metric.closedBall 0 x₀) (rlpDualSlaterPsi a) (-Aᵀ)

/-- Definitional unfolding of `rlpDualSlaterVal`. -/
theorem rlpDualSlaterVal_def {m n : ℕ} (x₀ : ℝ) (a : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rlpDualSlaterVal x₀ a A =
      ProbabilityTheory.gordonPrimalVal (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
        (Metric.closedBall 0 x₀) (rlpDualSlaterPsi a) (-Aᵀ) := by
  rfl

/-- Auxiliary separable Gordon functional associated with `rlpDualSlaterVal`. -/
def rlpDualSlaterAuxVal {m n : ℕ} (x₀ : ℝ) (a : Fin m → ℝ)
    (g : Fin n → ℝ) (h : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.gordonAuxVal (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
    (Metric.closedBall 0 x₀) (rlpDualSlaterPsi a) g h

/-- Definitional unfolding of `rlpDualSlaterAuxVal`. -/
theorem rlpDualSlaterAuxVal_def {m n : ℕ} (x₀ : ℝ) (a : Fin m → ℝ)
    (g : Fin n → ℝ) (h : Fin m → ℝ) :
    rlpDualSlaterAuxVal x₀ a g h =
      ProbabilityTheory.gordonAuxVal (nonnegSphere m (Real.sqrt (n : ℝ))⁻¹)
        (Metric.closedBall 0 x₀) (rlpDualSlaterPsi a) g h := by
  rfl

private lemma isCompact_nonnegSphere (m : ℕ) (r : ℝ) : IsCompact (nonnegSphere m r) := by
  rw [show nonnegSphere m r =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r ∩ ⋂ i : Fin m, {y | 0 ≤ y i} by
    ext y; simp [mem_nonnegSphere_iff, and_comm]]
  exact (isCompact_sphere 0 r).inter_right (isClosed_iInter fun i ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))

private lemma nonempty_nonnegSphere {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    (nonnegSphere m r).Nonempty :=
  ⟨r • EuclideanSpace.single ⟨0, hm⟩ 1, mem_nonnegSphere_iff.mpr
    ⟨fun i ↦ mul_nonneg hr (by by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]),
      by simp [norm_smul, Real.norm_of_nonneg hr, PiLp.norm_single]⟩⟩

private lemma gordonPrimalKernel_rlpDualSlaterPsi_eq {m n : ℕ}
    (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v u =
      ⟪v, WithLp.toLp 2 (a - A *ᵥ u.ofLp)⟫_ℝ := by
  rw [ProbabilityTheory.gordonPrimalKernel_def, rlpDualSlaterPsi_apply]
  have h1 : ⟪u, WithLp.toLp 2 ((-Aᵀ) *ᵥ v.ofLp)⟫_ℝ = -⟪v, WithLp.toLp 2 (A *ᵥ u.ofLp)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.neg_mulVec, Pi.neg_apply]
    have hdot : u.ofLp ⬝ᵥ (Aᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hlhs : (∑ j : Fin n, -(Aᵀ *ᵥ v.ofLp) j * u j) = -(u.ofLp ⬝ᵥ (Aᵀ *ᵥ v.ofLp)) := by
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, mul_comm]
    have hrhs : (∑ i : Fin m, (A *ᵥ u.ofLp) i * v i) = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
      simp only [dotProduct, mul_comm]
    rw [hlhs, hrhs, hdot]
  have h2 : WithLp.toLp 2 (a - A *ᵥ u.ofLp) =
      WithLp.toLp 2 a - WithLp.toLp 2 (A *ᵥ u.ofLp) := by ext i; rfl
  rw [h1, h2, inner_sub_right]; ring

private lemma bddBelow_dualSlater_outer {m n : ℕ} (x₀ : ℝ) (a : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    BddBelow (Set.range fun v : nonnegSphere m (Real.sqrt (n : ℝ))⁻¹ ↦
      ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
        ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v.1 u.1) := by
  by_cases hx₀ : 0 ≤ x₀
  · have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀) :=
      (Metric.nonempty_closedBall.mpr hx₀).to_subtype
    refine ⟨-(Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 a‖, Set.forall_mem_range.mpr fun v ↦ ?_⟩
    have hbdd_in : BddAbove (Set.range fun u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀ ↦
          ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v.1 u.1) := by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
          ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v.1 u) := by
        simp_rw [gordonPrimalKernel_rlpDualSlaterPsi_eq]
        change Continuous fun u : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin m, (a i - ∑ j : Fin n, A i j * u j) * v.1 i
        fun_prop
      simpa [Set.image_eq_range] using ((isCompact_closedBall 0 x₀).image hcont).bddAbove
    refine le_trans ?_ (le_ciSup hbdd_in ⟨0, Metric.mem_closedBall_self hx₀⟩)
    rw [gordonPrimalKernel_rlpDualSlaterPsi_eq, WithLp.ofLp_zero, Matrix.mulVec_zero, sub_zero]
    have habs := (neg_le_abs _).trans (abs_real_inner_le_norm v.1 (WithLp.toLp 2 a))
    rw [v.2.2] at habs; linarith
  · have : IsEmpty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀) := by
      rw [isEmpty_coe_sort]
      exact Set.not_nonempty_iff_eq_empty.mp (by simpa [Metric.nonempty_closedBall] using hx₀)
    exact ⟨0, Set.forall_mem_range.mpr fun _ ↦ by simp [Real.sSup_empty]⟩

/-- Negated transposition `A ↦ -Aᵀ` preserves the standard Gaussian matrix law. -/
theorem measurePreserving_neg_transpose_stdGaussianMatrix (m n : ℕ) :
    MeasurePreserving (fun A : Matrix (Fin m) (Fin n) ℝ ↦ -Aᵀ)
      (TauCeti.Probability.stdGaussianMatrix m n)
      (TauCeti.Probability.stdGaussianMatrix n m) := by
  have htr : MeasurePreserving (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ →
      Matrix (Fin n) (Fin m) ℝ)
      (TauCeti.Probability.stdGaussianMatrix m n) (TauCeti.Probability.stdGaussianMatrix n m) :=
    ⟨continuous_id.matrix_transpose.measurable,
      TauCeti.Probability.map_transpose_stdGaussianMatrix m n⟩
  have hneg : MeasurePreserving (fun B : Matrix (Fin n) (Fin m) ℝ ↦ (-1 : ℝ) • B)
      (TauCeti.Probability.stdGaussianMatrix n m) (TauCeti.Probability.stdGaussianMatrix n m) := by
    refine ⟨(continuous_const_smul (-1 : ℝ)).measurable, ?_⟩
    rw [← TauCeti.Probability.scaledGaussianMatrix_def,
      TauCeti.Probability.scaledGaussianMatrix_neg, TauCeti.Probability.scaledGaussianMatrix_one]
  simpa [Function.comp_def] using hneg.comp htr

/-- Strict positivity of `rlpDualSlaterVal x₀ a A` implies `rlpPolyhedron A a` intersects
`Metric.closedBall 0 x₀` (via geometric Hahn–Banach separation). -/
theorem nonempty_rlpPolyhedron_of_rlpDualSlaterVal {m n : ℕ} (hn : 0 < n)
    {x₀ γ : ℝ} (hx₀ : 0 ≤ x₀) (hγ : 0 < γ)
    {a : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hslater : γ ≤ rlpDualSlaterVal x₀ a A) :
    (rlpPolyhedron A a ∩ Metric.closedBall 0 x₀).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ WithLp.toLp 2 (A *ᵥ u.ofLp - a)
  let K : Set (EuclideanSpace ℝ (Fin m)) := φ '' Metric.closedBall 0 x₀
  let C : Set (EuclideanSpace ℝ (Fin m)) := {w | ∀ i : Fin m, w i ≤ 0}
  have hφ_cont : Continuous φ := by
    change Continuous fun u : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun i : Fin m ↦ (∑ j : Fin n, A i j * u j) - a i)
    fun_prop
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ s t hs ht hst
    refine ⟨s • u₁ + t • u₂, convex_closedBall 0 x₀ hu₁ hu₂ hs ht hst, ?_⟩
    ext i
    simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply]
    linear_combination a i * hst
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 x₀).image hφ_cont
  have hC_conv : Convex ℝ C := fun _ hw₁ _ hw₂ _ _ ha hb _ i ↦
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hw₁ i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hw₂ i))
  have hC_closed : IsClosed C := by
    rw [show C = ⋂ i : Fin m, {w : EuclideanSpace ℝ (Fin m) | w i ≤ 0} by ext w; simp [C]]
    exact isClosed_iInter fun i ↦
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i) continuous_const
  have hdisj : Disjoint K C := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu_ball, rfl⟩ huC
    exact Set.eq_empty_iff_forall_notMem.mp hemp u
      ⟨mem_rlpPolyhedron_iff.mpr fun i ↦ sub_nonpos.mp (huC i), hu_ball⟩
  obtain ⟨f, s', t', hfK, hst', hfC⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_cpt hC_conv hC_closed hdisj
  let y : EuclideanSpace ℝ (Fin m) :=
    -((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm f)
  have hy_apply (w : EuclideanSpace ℝ (Fin m)) : ⟪y, w⟫_ℝ = -f w := by
    simp [y, InnerProductSpace.toDual_symm_apply]
  have hs'_neg : s' < 0 := hst'.trans (by simpa using hfC 0 fun _ ↦ le_rfl)
  have hy_nonneg : ∀ i : Fin m, 0 ≤ y i := fun i ↦ by
    by_contra hyi_neg; push Not at hyi_neg
    set k : ℝ := max 0 ((|t'| + 1) / (-y i))
    have hk_nn : 0 ≤ k := le_max_left _ _
    let w : EuclideanSpace ℝ (Fin m) := (-k) • EuclideanSpace.single i (1 : ℝ)
    have hwC : w ∈ C := fun j ↦ by
      simp only [w, PiLp.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; simp [hk_nn]
      · simp [hj]
    have hyw : ⟪y, w⟫_ℝ = -k * y i := by
      simp [w, real_inner_smul_right, EuclideanSpace.inner_single_right]
    have hmul : |t'| + 1 ≤ k * (-y i) := by
      have h1 := mul_le_mul_of_nonneg_right
        (show (|t'| + 1) / (-y i) ≤ k from le_max_right _ _) (neg_pos.mpr hyi_neg).le
      rwa [div_mul_cancel₀ _ (neg_pos.mpr hyi_neg).ne'] at h1
    have heq : k * (-y i) = -k * y i := by ring
    linarith [hfC w hwC, hy_apply w, neg_le_abs t']
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hf0 := hfK (φ 0) ⟨0, Metric.mem_closedBall_self hx₀, rfl⟩
    have hy0_val : ⟪y, φ 0⟫_ℝ = 0 := by simp [hy0]
    linarith [hy_apply (φ 0)]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let r_n : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hr_n_pos : 0 < r_n := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let v : EuclideanSpace ℝ (Fin m) := (r_n / ‖y‖) • y
  have hv_mem : v ∈ nonnegSphere m r_n := mem_nonnegSphere_iff.mpr
    ⟨fun i ↦ mul_nonneg (div_nonneg hr_n_pos.le hy_pos.le) (hy_nonneg i),
      by rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_n_pos.le hy_pos.le),
           div_mul_cancel₀ _ hy_pos.ne']⟩
  have : Nonempty (nonnegSphere m r_n) := ⟨v, hv_mem⟩
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀) :=
    (Metric.nonempty_closedBall.mpr hx₀).to_subtype
  have hsup_le : (⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
      ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v u.1) ≤ 0 := by
    refine ciSup_le fun u ↦ ?_
    rw [gordonPrimalKernel_rlpDualSlaterPsi_eq]
    have hneg_φ : WithLp.toLp 2 (a - A *ᵥ u.1.ofLp) = -φ u.1 := by ext i; simp [φ]
    rw [hneg_φ, inner_neg_right]; dsimp only [v]; rw [real_inner_smul_left]
    have hyφ_pos : 0 < ⟪y, φ u.1⟫_ℝ := by linarith [hfK (φ u.1) ⟨u.1, u.2, rfl⟩, hy_apply (φ u.1)]
    linarith [mul_pos (div_pos hr_n_pos hy_pos) hyφ_pos]
  have hval_le : rlpDualSlaterVal x₀ a A ≤ 0 := by
    rw [rlpDualSlaterVal_def, ProbabilityTheory.gordonPrimalVal_def,
      ProbabilityTheory.gordonMinMax_def]
    exact (ciInf_le (bddBelow_dualSlater_outer x₀ a A) ⟨v, hv_mem⟩).trans hsup_le
  linarith

/-- Under `rlpPolyhedron A a ⊆ closedBall 0 R_x`, `‖c‖ = √n`, and `γ ≤ rlpDualSlaterVal x₀ a A`
(`0 < γ`), there exists an unrestricted LP dual optimal multiplier `y` for `(-A, -a, c.ofLp)` with
`‖WithLp.toLp 2 y‖ ≤ (x₀ + R_x) / γ`. -/
theorem exists_dualOptimal_norm_le_of_rlpDualSlaterVal {m n : ℕ} (hn : 0 < n)
    {x₀ γ R_x : ℝ} (hx₀ : 0 ≤ x₀) (hγ : 0 < γ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = Real.sqrt (n : ℝ))
    {a : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hsub : rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x)
    (hslater : γ ≤ rlpDualSlaterVal x₀ a A) :
    ∃ y : Fin m → ℝ, LinearProgramming.IsUnrestrictedIneqDualOptimal (-A) (-a) c.ofLp y ∧
      ‖WithLp.toLp 2 y‖ ≤ (x₀ + R_x) / γ := by
  obtain ⟨x_feas, hx_feas_poly, _⟩ := nonempty_rlpPolyhedron_of_rlpDualSlaterVal hn hx₀ hγ hslater
  have hRx_nn : 0 ≤ R_x := (norm_nonneg x_feas).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx_feas_poly)
  have hfeas_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ rlpPolyhedron A a ↔
        LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x.ofLp := fun x ↦ by
    rw [mem_rlpPolyhedron_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]
  have hP_ne : ∃ x : Fin n → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x :=
    ⟨x_feas.ofLp, (hfeas_eq x_feas).mp hx_feas_poly⟩
  have hP_bdd : BddBelow ((c.ofLp ⬝ᵥ ·) ''
      {x : Fin n → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x}) := by
    refine ⟨-(‖c‖ * R_x), ?_⟩
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    have hnx : ‖WithLp.toLp 2 x‖ ≤ R_x := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hsub ((hfeas_eq (WithLp.toLp 2 x)).mpr hx)
    have hdot : c.ofLp ⬝ᵥ x = ⟪c, WithLp.toLp 2 x⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot]
    have habs := (neg_le_abs _).trans (abs_real_inner_le_norm c (WithLp.toLp 2 x))
    linarith [mul_le_mul_of_nonneg_left hnx (norm_nonneg c)]
  obtain ⟨x_opt, y_opt, hx_opt, hy_opt, hstrong⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      hP_ne hP_bdd
  refine ⟨y_opt, hy_opt, ?_⟩
  set yE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y_opt
  rcases eq_or_ne yE 0 with hy0 | hy_ne
  · rw [hy0, norm_zero]; positivity
  · have hy_pos : 0 < ‖yE‖ := norm_pos_iff.mpr hy_ne
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let r_n : ℝ := (Real.sqrt (n : ℝ))⁻¹
    let v : EuclideanSpace ℝ (Fin m) := (r_n / ‖yE‖) • yE
    have hv_mem : v ∈ nonnegSphere m r_n := mem_nonnegSphere_iff.mpr
      ⟨fun i ↦ mul_nonneg (div_nonneg (inv_nonneg.mpr hsqrt_pos.le) hy_pos.le)
        (hy_opt.isUnrestrictedIneqDualFeasible.nonneg i),
        by rw [norm_smul, Real.norm_of_nonneg (div_nonneg (inv_nonneg.mpr hsqrt_pos.le) hy_pos.le),
            div_mul_cancel₀ _ hy_pos.ne']⟩
    have : Nonempty (nonnegSphere m r_n) := ⟨v, hv_mem⟩
    have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀) :=
      (Metric.nonempty_closedBall.mpr hx₀).to_subtype
    let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x_opt
    have hxE_norm : ‖xE‖ ≤ R_x := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hsub ((hfeas_eq xE).mpr hx_opt.isUnrestrictedIneqPrimalFeasible)
    have hγ_le_sup : γ ≤ ⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
        ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v u.1 := by
      rw [rlpDualSlaterVal_def, ProbabilityTheory.gordonPrimalVal_def,
        ProbabilityTheory.gordonMinMax_def] at hslater
      exact hslater.trans (ciInf_le (bddBelow_dualSlater_outer x₀ a A) ⟨v, hv_mem⟩)
    have hsup_le : (⨆ u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) x₀,
        ProbabilityTheory.gordonPrimalKernel (rlpDualSlaterPsi a) (-Aᵀ) v u.1) ≤
        (x₀ + R_x) / ‖yE‖ := by
      refine ciSup_le fun u ↦ ?_
      rw [gordonPrimalKernel_rlpDualSlaterPsi_eq]; dsimp only [v]; rw [real_inner_smul_left]
      have hy_a : y_opt ⬝ᵥ a = -(c.ofLp ⬝ᵥ x_opt) := by
        have : (-a) ⬝ᵥ y_opt = -(y_opt ⬝ᵥ a) := by rw [neg_dotProduct, dotProduct_comm]
        linarith [hstrong]
      have hy_Au : y_opt ⬝ᵥ (A *ᵥ u.1.ofLp) = -(c.ofLp ⬝ᵥ u.1.ofLp) := by
        have hdual := hy_opt.isUnrestrictedIneqDualFeasible.1
        rw [Matrix.transpose_neg, Matrix.neg_mulVec] at hdual
        have hAt : Aᵀ *ᵥ y_opt = -c.ofLp := neg_eq_iff_eq_neg.mp hdual
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, neg_dotProduct]
      have hinner_eq : ⟪yE, WithLp.toLp 2 (a - A *ᵥ u.1.ofLp)⟫_ℝ = ⟪c, u.1 - xE⟫_ℝ := by
        have hl : ⟪yE, WithLp.toLp 2 (a - A *ᵥ u.1.ofLp)⟫_ℝ =
            y_opt ⬝ᵥ a - y_opt ⬝ᵥ (A *ᵥ u.1.ofLp) := by
          simp only [yE, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
            Pi.sub_apply, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm]
        have hr : ⟪c, u.1 - xE⟫_ℝ = c.ofLp ⬝ᵥ u.1.ofLp - c.ofLp ⬝ᵥ x_opt := by
          simp only [xE, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
            PiLp.sub_apply, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm]
        rw [hl, hr, hy_a, hy_Au]; ring
      have hu_norm : ‖u.1‖ ≤ x₀ := by simpa [dist_zero_right] using Metric.mem_closedBall.mp u.2
      have hcs : ⟪c, u.1 - xE⟫_ℝ ≤ Real.sqrt (n : ℝ) * (x₀ + R_x) := by
        calc ⟪c, u.1 - xE⟫_ℝ ≤ ‖c‖ * ‖u.1 - xE‖ := real_inner_le_norm c (u.1 - xE)
          _ = Real.sqrt (n : ℝ) * ‖u.1 - xE‖ := by rw [hc]
          _ ≤ Real.sqrt (n : ℝ) * (‖u.1‖ + ‖xE‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) hsqrt_pos.le
          _ ≤ Real.sqrt (n : ℝ) * (x₀ + R_x) :=
              mul_le_mul_of_nonneg_left (add_le_add hu_norm hxE_norm) hsqrt_pos.le
      rw [hinner_eq]
      calc (r_n / ‖yE‖) * ⟪c, u.1 - xE⟫_ℝ
          ≤ (r_n / ‖yE‖) * (Real.sqrt (n : ℝ) * (x₀ + R_x)) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg (inv_nonneg.mpr hsqrt_pos.le) hy_pos.le)
        _ = (x₀ + R_x) / ‖yE‖ := by dsimp only [r_n]; field_simp [hsqrt_pos.ne', hy_pos.ne']
    exact (le_div_iff₀' hγ).mpr ((le_div_iff₀ hy_pos).mp (hγ_le_sup.trans hsup_le))

/-- Exact real primal-to-truncated equality under `rlpPolyhedron A a ⊆ closedBall 0 R_x`,
`γ ≤ rlpDualSlaterVal x₀ a A`, `‖c‖ = √n`, and `(x₀ + R_x) / γ ≤ R_y`. -/
theorem sInf_rlpPolyhedron_eq_rlpTruncPrimalVal_of_slater {m n : ℕ} (hn : 0 < n)
    {x₀ γ R_x R_y : ℝ} (hx₀ : 0 ≤ x₀) (hγ : 0 < γ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = Real.sqrt (n : ℝ))
    {a : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hsub : rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x)
    (hslater : γ ≤ rlpDualSlaterVal x₀ a A) (hRy : (x₀ + R_x) / γ ≤ R_y) :
    sInf ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) =
      rlpTruncPrimalVal R_x R_y c a A := by
  have hne : (rlpPolyhedron A a).Nonempty :=
    (nonempty_rlpPolyhedron_of_rlpDualSlaterVal hn hx₀ hγ hslater).mono inter_subset_left
  obtain ⟨y, hy_opt, hy_norm⟩ :=
    exists_dualOptimal_norm_le_of_rlpDualSlaterVal hn hx₀ hγ hc hsub hslater
  exact (rlpTruncPrimalVal_eq_sInf_of_feas hn hne hsub ⟨y, hy_opt, hy_norm.trans hRy⟩).symm

/-- Exact extended-real primal-to-truncated equality under `rlpPolyhedron A a ⊆ closedBall 0 R_x`,
`γ ≤ rlpDualSlaterVal x₀ a A`, `‖c‖ = √n`, and `(x₀ + R_x) / γ ≤ R_y`. -/
theorem rlpPrimalEReal_eq_rlpTruncPrimalVal_of_slater {m n : ℕ} (hn : 0 < n)
    {x₀ γ R_x R_y : ℝ} (hx₀ : 0 ≤ x₀) (hγ : 0 < γ)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = Real.sqrt (n : ℝ))
    {a : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hsub : rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x)
    (hslater : γ ≤ rlpDualSlaterVal x₀ a A) (hRy : (x₀ + R_x) / γ ≤ R_y) :
    rlpPrimalEReal A c a = ((rlpTruncPrimalVal R_x R_y c a A : ℝ) : EReal) := by
  have hne : (rlpPolyhedron A a).Nonempty :=
    (nonempty_rlpPolyhedron_of_rlpDualSlaterVal hn hx₀ hγ hslater).mono inter_subset_left
  have hbdd : BddBelow ((fun x ↦ rlpScaledLinearObj c x) '' rlpPolyhedron A a) :=
    ((isCompact_rlpPolyhedron_of_isBounded A a (Metric.isBounded_closedBall.subset hsub)).image (by
      change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ
      fun_prop)).bddBelow
  rw [rlpPrimalEReal_eq_coe_sInf_of_bddBelow hne hbdd,
    sInf_rlpPolyhedron_eq_rlpTruncPrimalVal_of_slater hn hx₀ hγ hc hsub hslater hRy]

/-- Deterministic lower bound on `rlpDualSlaterAuxVal x₀ a g h` when `0 < m`, `0 < n`, and
`0 ≤ x₀`. -/
theorem rlpDualSlaterAuxVal_ge {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (a : Fin m → ℝ) (g : Fin n → ℝ) (h : Fin m → ℝ) :
    x₀ * ((Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 g‖) - (Real.sqrt (n : ℝ))⁻¹ *
        ‖WithLp.toLp 2 (fun i : Fin m ↦ max (x₀ * (-h i) - a i) 0)‖ ≤
      rlpDualSlaterAuxVal x₀ a g h := by
  let r_n : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hr_n : 0 ≤ r_n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let S_x : Set (EuclideanSpace ℝ (Fin m)) := nonnegSphere m r_n
  let S_y : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 x₀
  let gE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 g
  let hE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 h
  have : Nonempty S_x := (nonempty_nonnegSphere hm hr_n).to_subtype
  have : Nonempty S_y := (Metric.nonempty_closedBall.mpr hx₀).to_subtype
  let u₀ : EuclideanSpace ℝ (Fin n) :=
    if gE = 0 then x₀ • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) else (x₀ / ‖gE‖) • gE
  have hu₀_norm : ‖u₀‖ = x₀ := by
    dsimp only [u₀]; split_ifs with hg0
    · simp [norm_smul, Real.norm_of_nonneg hx₀, PiLp.norm_single]
    · have hpos : 0 < ‖gE‖ := norm_pos_iff.mpr hg0
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx₀ hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hu₀_mem : u₀ ∈ S_y := by
    change u₀ ∈ Metric.closedBall 0 x₀; rw [Metric.mem_closedBall, dist_zero_right, hu₀_norm]
  have hu₀_g : ⟪u₀, gE⟫_ℝ = x₀ * ‖gE‖ := by
    dsimp only [u₀]; split_ifs with hg0
    · simp [hg0]
    · have hpos : 0 < ‖gE‖ := norm_pos_iff.mpr hg0
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]; field_simp [hpos.ne']
  rw [rlpDualSlaterAuxVal_def, ProbabilityTheory.gordonAuxVal_def,
    ProbabilityTheory.gordonMinMax_def]
  refine le_ciInf fun v ↦ ?_
  have hv_norm : ‖v.1‖ = r_n := v.2.2
  have hbdd : BddAbove (Set.range fun u : S_y ↦
      ProbabilityTheory.gordonAuxKernel (rlpDualSlaterPsi a) g h v.1 u.1) := by
    refine ⟨r_n * (x₀ * ‖gE‖) + x₀ * (r_n * ‖hE‖) + ⟪v.1, WithLp.toLp 2 a⟫_ℝ,
      Set.forall_mem_range.mpr fun u ↦ ?_⟩
    rw [ProbabilityTheory.gordonAuxKernel_def, hv_norm, rlpDualSlaterPsi_apply]
    have hu_le : ‖u.1‖ ≤ x₀ := by simpa [dist_zero_right] using Metric.mem_closedBall.mp u.2
    have h1 : r_n * ⟪u.1, gE⟫_ℝ ≤ r_n * (x₀ * ‖gE‖) := mul_le_mul_of_nonneg_left
      ((real_inner_le_norm u.1 gE).trans (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _))) hr_n
    have h2 : ‖u.1‖ * ⟪v.1, hE⟫_ℝ ≤ x₀ * (r_n * ‖hE‖) := by
      rcases le_total 0 ⟪v.1, hE⟫_ℝ with hnn | hnp
      · exact (mul_le_mul_of_nonneg_right hu_le hnn).trans (mul_le_mul_of_nonneg_left
          ((real_inner_le_norm v.1 hE).trans_eq (by rw [hv_norm])) hx₀)
      · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hnp).trans (by positivity)
    linarith
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ x₀ * (-h i) - a i)
  have hvw_le : ⟪v.1, w⟫_ℝ ≤ r_n * ‖posPartVec w‖ := by
    have h1 : ⟪v.1, w⟫_ℝ ≤ ⟪v.1, posPartVec w⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        posPartVec_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (w i), mul_comm (max (w i) 0)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (v.2.1 i)
    exact h1.trans ((real_inner_le_norm v.1 (posPartVec w)).trans_eq (by rw [hv_norm]))
  have hkern_eq : ProbabilityTheory.gordonAuxKernel (rlpDualSlaterPsi a) g h v.1 u₀ =
      x₀ * (r_n * ‖gE‖) - ⟪v.1, w⟫_ℝ := by
    rw [ProbabilityTheory.gordonAuxKernel_def, hv_norm, hu₀_g, hu₀_norm, rlpDualSlaterPsi_apply]
    have hw_eq : x₀ * ⟪v.1, hE⟫_ℝ + ⟪v.1, WithLp.toLp 2 a⟫_ℝ = -⟪v.1, w⟫_ℝ := by
      rw [← real_inner_smul_right, ← inner_add_right, ← inner_neg_right]
      congr 1; ext i; simp [w, hE]; ring
    linarith
  have hp_eq : posPartVec w = WithLp.toLp 2 (fun i : Fin m ↦ max (x₀ * (-h i) - a i) 0) := rfl
  refine le_trans ?_ (le_ciSup hbdd ⟨u₀, hu₀_mem⟩)
  rw [hkern_eq, ← hp_eq]; linarith

/-- High-probability positivity `rlpDualSlaterVal x₀ (a n) A ≥ γ` when `(m n : ℝ) / n → α`
(`0 < α`), `0 < x₀`, `0 < γ`, and eventually `rlpEmpiricalProfile n (a n) x₀ ≤ x₀ - 3 * γ`. -/
theorem tendsto_measureReal_rlpDualSlaterVal_lt {m : ℕ → ℕ} {α x₀ γ : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (nhds α)) (hα : 0 < α)
    (hx₀ : 0 < x₀) (hγ : 0 < γ) {a : ∀ n : ℕ, Fin (m n) → ℝ}
    (hprof : ∀ᶠ n : ℕ in atTop, rlpEmpiricalProfile n (a n) x₀ ≤ x₀ - 3 * γ) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | rlpDualSlaterVal x₀ (a n) A < γ}) atTop (nhds 0) := by
  let B₁ : ℕ → ℝ := fun n ↦ 2 * Real.exp (-((γ / x₀) - 1 / Real.sqrt (n : ℝ)) ^ 2 /
    ((1 / Real.sqrt (n : ℝ)) ^ 2 + (1 / Real.sqrt (n : ℝ)) * (γ / x₀)))
  let B₂ : ℕ → ℝ := fun n ↦ 2 * Real.exp (-(γ - x₀ / Real.sqrt (n : ℝ)) ^ 2 /
    ((x₀ / Real.sqrt (n : ℝ)) ^ 2 + (x₀ / Real.sqrt (n : ℝ)) * γ))
  have hB : Tendsto (fun n : ℕ ↦ 2 * (B₁ n + B₂ n)) atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using ((tendsto_subgamma_poincare_bound zero_lt_one
      (div_pos hγ hx₀)).add (tendsto_subgamma_poincare_bound hx₀ hγ)).const_mul 2
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev_mn : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [hm.eventually (lt_mem_nhds hα), eventually_gt_atTop 0] with n hdiv hn
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hdiv)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hB
  filter_upwards [eventually_gt_atTop 0, hev_mn, hprof,
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_top).eventually
      (ge_mem_nhds (div_pos hγ hx₀)),
    ((tendsto_const_nhds (x := x₀)).div_atTop hsqrt_top).eventually
      (ge_mem_nhds hγ)] with n hn hmn hprof_n hinv₁ hinv₂
  let r_n : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hr_n : 0 ≤ r_n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let S_x : Set (EuclideanSpace ℝ (Fin (m n))) := nonnegSphere (m n) r_n
  let S_y : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 x₀
  have hSx_cpt : IsCompact S_x := isCompact_nonnegSphere (m n) r_n
  have hSx_ne : S_x.Nonempty := nonempty_nonnegSphere hmn hr_n
  have hSy_cpt : IsCompact S_y := isCompact_closedBall 0 x₀
  have hSy_ne : S_y.Nonempty := Metric.nonempty_closedBall.mpr hx₀.le
  have hmp_nt := measurePreserving_neg_transpose_stdGaussianMatrix (m n) n
  have hprimal_meas : Measurable
      (ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi (a n))) :=
    (ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact hSx_cpt hSx_ne hSy_cpt hSy_ne
      (continuous_rlpDualSlaterPsi (a n)).continuousOn).measurable
  have htrans_eq : (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | rlpDualSlaterVal x₀ (a n) A < γ} = (TauCeti.Probability.stdGaussianMatrix n (m n)).real
        {G | ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi (a n)) G < γ} := by
    have hpre : {A : Matrix (Fin (m n)) (Fin n) ℝ | rlpDualSlaterVal x₀ (a n) A < γ} =
        (fun A ↦ -Aᵀ) ⁻¹'
          {G | ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi (a n)) G < γ} := by
      ext A; simp [rlpDualSlaterVal_def, S_x, S_y, r_n]
    rw [hpre]; exact hmp_nt.measureReal_preimage (hprimal_meas measurableSet_Iio).nullMeasurableSet
  set μg : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  set μh : Measure (Fin (m n) → ℝ) := Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1
  have hgordon : (TauCeti.Probability.stdGaussianMatrix n (m n)).real
      {G | ProbabilityTheory.gordonPrimalVal S_x S_y (rlpDualSlaterPsi (a n)) G < γ} ≤
      2 * (μg.prod μh).real {p | rlpDualSlaterAuxVal x₀ (a n) p.1 p.2 < γ} := by
    simpa only [rlpDualSlaterAuxVal_def] using
      ProbabilityTheory.gordon_compact_measureReal_lt_le hSx_cpt hSx_ne hSy_cpt hSy_ne
        (continuous_rlpDualSlaterPsi (a n)).continuousOn γ
  let E₁ : Set (Fin n → ℝ) := {g | γ / x₀ ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 g‖ - 1|}
  let E₂ : Set (Fin (m n) → ℝ) := {h | γ ≤ |(Real.sqrt (n : ℝ))⁻¹ *
    ‖WithLp.toLp 2 (fun i : Fin (m n) ↦ max (x₀ * (-h i) - a n i) 0)‖ -
    rlpEmpiricalProfile n (a n) x₀|}
  have hsub : {p : (Fin n → ℝ) × (Fin (m n) → ℝ) | rlpDualSlaterAuxVal x₀ (a n) p.1 p.2 < γ} ⊆
      Prod.fst ⁻¹' E₁ ∪ Prod.snd ⁻¹' E₂ := by
    intro p hp; simp only [mem_ofPred_eq, mem_union, mem_preimage, E₁, E₂] at hp ⊢
    have hlow := (rlpDualSlaterAuxVal_ge hmn hn hx₀.le (a n) p.1 p.2).trans_lt hp
    by_contra hnot; push Not at hnot
    have h1 : -γ < x₀ * ((Real.sqrt (n : ℝ))⁻¹ * ‖WithLp.toLp 2 p.1‖ - 1) := by
      have hmul := mul_lt_mul_of_pos_left (abs_lt.mp hnot.1).1 hx₀
      rwa [mul_neg, mul_div_cancel₀ _ hx₀.ne'] at hmul
    linarith [(abs_lt.mp hnot.2).2]
  have hE₁_meas : MeasurableSet E₁ := measurableSet_le measurable_const (by fun_prop)
  have hE₂_meas : MeasurableSet E₂ := measurableSet_le measurable_const (by fun_prop)
  have hprob₁ : (μg.prod μh).real (Prod.fst ⁻¹' E₁) ≤ B₁ n := by
    rw [MeasureTheory.measurePreserving_fst.measureReal_preimage hE₁_meas.nullMeasurableSet]
    have hmp_g : MeasurePreserving (WithLp.toLp 2) μg
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    let S₁ : Set (EuclideanSpace ℝ (Fin n)) := {g | γ / x₀ ≤ |(Real.sqrt (n : ℝ))⁻¹ * ‖g‖ - 1|}
    have hS₁_meas : MeasurableSet S₁ := measurableSet_le measurable_const (by fun_prop)
    rw [show E₁ = WithLp.toLp 2 ⁻¹' S₁ from rfl,
      hmp_g.measureReal_preimage hS₁_meas.nullMeasurableSet]
    have hinv_eq : (Real.sqrt (n : ℝ))⁻¹ ≤ γ / x₀ := by simpa only [one_div] using hinv₁
    refine (measureReal_abs_div_sqrt_norm_sub_one_ge_le hn hinv_eq).trans_eq ?_
    simp only [B₁, one_div]
  have hprob₂ : (μg.prod μh).real (Prod.snd ⁻¹' E₂) ≤ B₂ n := by
    rw [MeasureTheory.measurePreserving_snd.measureReal_preimage hE₂_meas.nullMeasurableSet]
    have hneg_mp : MeasurePreserving (fun h : Fin (m n) → ℝ ↦ -h) μh μh := by
      refine ⟨measurable_neg, ?_⟩
      change (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1).map
          (fun h : Fin (m n) → ℝ ↦ fun i ↦ -(h i)) = μh
      rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
      simp only [ProbabilityTheory.gaussianReal_map_neg, neg_zero]; rfl
    have hmp_h : MeasurePreserving (fun h : Fin (m n) → ℝ ↦ WithLp.toLp 2 (-h)) μh
        (stdGaussian (EuclideanSpace ℝ (Fin (m n)))) :=
      MeasurePreserving.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩ hneg_mp
    have hprof_eq : rlpEmpiricalProfile n (a n) x₀ =
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin (m n), x₀ ^ 2 * gaussianPosPartSqMean (a n i / x₀)) := by
      rw [rlpEmpiricalProfile_eq_of_pos n (a n) hx₀, ← Finset.mul_sum,
        show (n : ℝ)⁻¹ * (x₀ ^ 2 * ∑ i : Fin (m n), gaussianPosPartSqMean (a n i / x₀)) =
          x₀ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin (m n), gaussianPosPartSqMean (a n i / x₀)) by ring,
        Real.sqrt_mul (sq_nonneg x₀), Real.sqrt_sq hx₀.le]
    let S₂ : Set (EuclideanSpace ℝ (Fin (m n))) := {g | γ ≤ |(Real.sqrt (n : ℝ))⁻¹ *
      ‖WithLp.toLp 2 (fun i : Fin (m n) ↦ max (x₀ * g i - a n i) 0)‖ -
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin (m n), x₀ ^ 2 * gaussianPosPartSqMean (a n i / x₀))|}
    have hS₂_meas : MeasurableSet S₂ := measurableSet_le measurable_const (by fun_prop)
    have hE₂_eq : E₂ = (fun h : Fin (m n) → ℝ ↦ WithLp.toLp 2 (-h)) ⁻¹' S₂ := by
      ext h; simp only [E₂, S₂, mem_preimage, mem_ofPred_eq, hprof_eq]; rfl
    rw [hE₂_eq, hmp_h.measureReal_preimage hS₂_meas.nullMeasurableSet]
    exact measureReal_abs_div_sqrt_norm_posPart_sub_ge_le hx₀ (a n) hinv₂
  have haux_union : (μg.prod μh).real {p | rlpDualSlaterAuxVal x₀ (a n) p.1 p.2 < γ} ≤
      (μg.prod μh).real (Prod.fst ⁻¹' E₁) + (μg.prod μh).real (Prod.snd ⁻¹' E₂) :=
    (measureReal_mono (μ := μg.prod μh) hsub).trans (measureReal_union_le _ _)
  linarith [htrans_eq, hgordon]

end TransposedDualSlater

/-! ### 3. Polyhedron mean-width concentration transfer -/

section MeanWidthTransfer

/-- On the direction-independent event where `rlpPolyhedron A a ⊆ closedBall 0 R_x`,
`γ ≤ rlpDualSlaterVal x₀ a A`, and `(x₀ + R_x) / γ ≤ R_y`, the polyhedron mean width equals `-2`
times the uniform spherical integral of `rlpTruncPrimalVal R_x R_y (-(√n • θ)) a A`. -/
theorem polyhedronMeanWidth_eq_on_good_event {m n : ℕ} (hn : 0 < n)
    {x₀ γ R_x R_y : ℝ} (hx₀ : 0 ≤ x₀) (hγ : 0 < γ)
    {A : Matrix (Fin m) (Fin n) ℝ} {a : Fin m → ℝ}
    (hsub : rlpPolyhedron A a ⊆ Metric.closedBall 0 R_x)
    (hslater : γ ≤ rlpDualSlaterVal x₀ a A) (hRy : (x₀ + R_x) / γ ≤ R_y)
    (hne : (rlpPolyhedron A a).Nonempty)
    (hbdd : Bornology.IsBounded (rlpPolyhedron A a)) :
    polyhedronMeanWidth hne hbdd = -2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) := rlpConvexBody hne hbdd
  have hpt : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      K.innerSupportFun θ.1 = -rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A := by
    intro θ
    have hθ_norm : ‖-(Real.sqrt (n : ℝ) • θ.1)‖ = Real.sqrt (n : ℝ) := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
        mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    have hscale : ((fun x ↦ rlpScaledLinearObj (-(Real.sqrt (n : ℝ) • θ.1)) x) ''
        rlpPolyhedron A a) = (fun r ↦ Real.sqrt (n : ℝ) * r) ''
          ((fun x ↦ rlpScaledLinearObj (-θ.1) x) '' rlpPolyhedron A a) := by
      ext t; simp only [mem_image, exists_exists_and_eq_and]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      rw [rlpScaledLinearObj_def, rlpScaledLinearObj_def, inner_neg_left, inner_neg_left,
        real_inner_smul_left]
      field_simp [hsqrt_pos.ne']
    have hS_ne : ((fun x ↦ rlpScaledLinearObj (-θ.1) x) '' rlpPolyhedron A a).Nonempty :=
      hne.image _
    have hS_bdd : BddBelow ((fun x ↦ rlpScaledLinearObj (-θ.1) x) '' rlpPolyhedron A a) :=
      (K.isCompact.image (by
        change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪-θ.1, x⟫_ℝ
        fun_prop)).bddBelow
    have hsInf_mul : sInf ((fun r ↦ Real.sqrt (n : ℝ) * r) ''
        ((fun x ↦ rlpScaledLinearObj (-θ.1) x) '' rlpPolyhedron A a)) =
        Real.sqrt (n : ℝ) *
          sInf ((fun x ↦ rlpScaledLinearObj (-θ.1) x) '' rlpPolyhedron A a) := by
      refine le_antisymm ?_ (le_csInf (hS_ne.image _) fun _ ⟨r, hr, hr'⟩ ↦
        hr' ▸ mul_le_mul_of_nonneg_left (csInf_le hS_bdd hr) hsqrt_pos.le)
      obtain ⟨b, hb⟩ := hS_bdd
      have hbdd_k : BddBelow ((fun r ↦ Real.sqrt (n : ℝ) * r) ''
          ((fun x ↦ rlpScaledLinearObj (-θ.1) x) '' rlpPolyhedron A a)) :=
        ⟨Real.sqrt (n : ℝ) * b, fun _ ⟨r, hr, hr'⟩ ↦
          hr' ▸ mul_le_mul_of_nonneg_left (hb hr) hsqrt_pos.le⟩
      exact (div_le_iff₀' hsqrt_pos).mp (le_csInf hS_ne fun r hr ↦
        (div_le_iff₀' hsqrt_pos).mpr (csInf_le hbdd_k ⟨r, hr, rfl⟩))
    rw [← sInf_rlpPolyhedron_eq_rlpTruncPrimalVal_of_slater hn hx₀ hγ hθ_norm hsub hslater hRy,
      hscale, hsInf_mul]
    dsimp only [K]; rw [innerSupportFun_rlpConvexBody_eq_neg_rlpPrimal hne hbdd θ.1]; ring
  rw [polyhedronMeanWidth_def, ConvexBody.meanRadius_def]
  have hint_eq : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      -∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
    rw [← integral_neg]; exact integral_congr_ae (.of_forall hpt)
  change 2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K.innerSupportFun θ.1
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) = _
  rw [hint_eq]; ring

private lemma abs_rlpTruncPrimalVal_sub_le_of_obj {m n : ℕ} {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    |rlpTruncPrimalVal R_x R_y c₁ a A - rlpTruncPrimalVal R_x R_y c₂ a A| ≤
      (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖c₁ - c₂‖ := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_x
  let pen : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ((Real.sqrt (n : ℝ))⁻¹ * R_y) * ‖posPartVec (WithLp.toLp 2 (A *ᵥ x.ofLp - a))‖
  have hne : S.Nonempty := Metric.nonempty_closedBall.mpr hRx
  have hlin_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun i : Fin m ↦ (∑ j : Fin n, A i j * x j) - a i)) := by fun_prop
  have hpen_cont : Continuous pen :=
    continuous_const.mul ((lipschitzWith_one_posPartVec.continuous.comp hlin_cont).norm)
  have hbdd (c : EuclideanSpace ℝ (Fin n)) :
      BddBelow ((fun x ↦ rlpScaledLinearObj c x + pen x) '' S) := by
    have hc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ rlpScaledLinearObj c x) := by
      change Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, x⟫_ℝ
      fun_prop
    exact ((isCompact_closedBall 0 R_x).image (hc_cont.add hpen_cont)).bddBelow
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin n),
      sInf ((fun x ↦ rlpScaledLinearObj u x + pen x) '' S) -
        sInf ((fun x ↦ rlpScaledLinearObj v x + pen x) '' S) ≤
        (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖u - v‖ := by
    intro u v
    have hle : sInf ((fun x ↦ rlpScaledLinearObj u x + pen x) '' S) -
        (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖u - v‖ ≤
        sInf ((fun x ↦ rlpScaledLinearObj v x + pen x) '' S) := by
      refine le_csInf (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
      have hx_norm : ‖x‖ ≤ R_x := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hdiff : rlpScaledLinearObj u x - rlpScaledLinearObj v x ≤
          (Real.sqrt (n : ℝ))⁻¹ * R_x * ‖u - v‖ := by
        rw [rlpScaledLinearObj_def, rlpScaledLinearObj_def, ← mul_sub, ← inner_sub_left]
        have hcs : ⟪u - v, x⟫_ℝ ≤ R_x * ‖u - v‖ := by
          calc ⟪u - v, x⟫_ℝ ≤ ‖u - v‖ * ‖x‖ := real_inner_le_norm _ _
            _ ≤ ‖u - v‖ * R_x := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
            _ = R_x * ‖u - v‖ := mul_comm _ _
        exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
          (by ring)
      linarith [csInf_le (hbdd u) ⟨x, hx, rfl⟩]
    linarith
  have h1 := hstep c₁ c₂
  have h2 := hstep c₂ c₁
  rw [norm_sub_rev c₂ c₁] at h2
  rw [rlpTruncPrimalVal_eq_sInf_penalized hRy c₁ a A,
    rlpTruncPrimalVal_eq_sInf_penalized hRy c₂ a A]
  change |sInf ((fun x ↦ rlpScaledLinearObj c₁ x + pen x) '' S) -
    sInf ((fun x ↦ rlpScaledLinearObj c₂ x + pen x) '' S)| ≤ _
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma continuous_rlpTruncPrimalVal_prod {m n : ℕ} {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) (a : Fin m → ℝ) :
    Continuous (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix (Fin m) (Fin n) ℝ ↦
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • q.1.1)) a q.2) := by
  let r_y : ℝ := (Real.sqrt (n : ℝ))⁻¹ * R_y
  have hr_y : 0 ≤ r_y := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy
  rw [continuous_iff_continuousAt]; rintro ⟨θ₀, A₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont_A : Continuous (rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a) :=
    ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact (isCompact_closedBall 0 R_x)
      (Metric.nonempty_closedBall.mpr hRx) (isCompact_nonnegClosedBall m r_y)
      (nonempty_nonnegClosedBall_iff.mpr hr_y) (continuous_rlpPsi _ a).continuousOn
  have hnhds_A : {A : Matrix (Fin m) (Fin n) ℝ |
      dist (rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A)
        (rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A₀) < ε / 2} ∈ nhds A₀ :=
    Metric.tendsto_nhds.mp hcont_A.continuousAt.tendsto (ε / 2) (half_pos hε)
  let δ_θ : ℝ := (ε / 2) / (R_x + 1)
  have hnhds_θ : Metric.ball θ₀ δ_θ ∈ nhds θ₀ :=
    Metric.ball_mem_nhds θ₀ (div_pos (half_pos hε) (by positivity))
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hnhds_θ hnhds_A] with ⟨θ, A⟩ ⟨hθ, hA⟩
  have hdθ : ‖θ.1 - θ₀.1‖ < δ_θ := by
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hθ
  have h1 : |rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A -
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A| < ε / 2 := by
    have hlip := abs_rlpTruncPrimalVal_sub_le_of_obj hRx hRy
      (-(Real.sqrt (n : ℝ) • θ.1)) (-(Real.sqrt (n : ℝ) • θ₀.1)) a A
    have hnorm : ‖-(Real.sqrt (n : ℝ) • θ.1) - -(Real.sqrt (n : ℝ) • θ₀.1)‖ =
        Real.sqrt (n : ℝ) * ‖θ.1 - θ₀.1‖ := by
      rw [show -(Real.sqrt (n : ℝ) • θ.1) - -(Real.sqrt (n : ℝ) • θ₀.1) =
          -(Real.sqrt (n : ℝ) • (θ.1 - θ₀.1)) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hprod : (Real.sqrt (n : ℝ))⁻¹ * R_x * (Real.sqrt (n : ℝ) * ‖θ.1 - θ₀.1‖) ≤
        R_x * ‖θ.1 - θ₀.1‖ := by
      by_cases hn0 : (n : ℝ) = 0
      · rw [hn0, Real.sqrt_zero, inv_zero, zero_mul, zero_mul]; positivity
      · have hne0 : Real.sqrt (n : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn0))).ne'
        exact le_of_eq (by field_simp [hne0])
    calc |rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A -
            rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A|
        ≤ R_x * ‖θ.1 - θ₀.1‖ := hlip.trans (hnorm ▸ hprod)
      _ ≤ (R_x + 1) * ‖θ.1 - θ₀.1‖ := by nlinarith [norm_nonneg (θ.1 - θ₀.1)]
      _ < (R_x + 1) * δ_θ := mul_lt_mul_of_pos_left hdθ (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity : (R_x + 1) ≠ 0)
  have h2 : |rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A -
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ₀.1)) a A₀| < ε / 2 := by
    simpa [Real.dist_eq] using hA
  rw [Real.dist_eq]; exact (abs_sub_le _ _ _).trans_lt (by linarith)

private lemma integrable_rlpTruncPrimalVal_prod {m n : ℕ} (hn : 0 < n)
    {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) (a : Fin m → ℝ) :
    Integrable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix (Fin m) (Fin n) ℝ ↦
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • q.1.1)) a q.2)
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
        (TauCeti.Probability.stdGaussianMatrix m n)) := by
  let c₀ : EuclideanSpace ℝ (Fin n) := Real.sqrt (n : ℝ) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hc₀ : ‖c₀‖ = Real.sqrt (n : ℝ) := by
    simp [c₀, norm_smul, Real.norm_of_nonneg hsqrt_pos.le, PiLp.norm_single]
  have hc_int : Integrable (fun A ↦ rlpTruncPrimalVal R_x R_y c₀ a A)
      (TauCeti.Probability.stdGaussianMatrix m n) :=
    ProbabilityTheory.integrable_gordonPrimalVal (isCompact_closedBall 0 R_x)
      (Metric.nonempty_closedBall.mpr hRx)
      (isCompact_nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y))
      (nonempty_nonnegClosedBall_iff.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy))
      (continuous_rlpPsi c₀ a).continuousOn
  have hdom : Integrable
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix (Fin m) (Fin n) ℝ ↦
        (1 : ℝ) * (|rlpTruncPrimalVal R_x R_y c₀ a q.2| + 2 * R_x))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
        (TauCeti.Probability.stdGaussianMatrix m n)) :=
    (integrable_const (1 : ℝ)).mul_prod (hc_int.abs.add (integrable_const (2 * R_x)))
  refine hdom.mono' (continuous_rlpTruncPrimalVal_prod hRx hRy a).aestronglyMeasurable
    (.of_forall fun ⟨θ, A⟩ ↦ ?_)
  rw [Real.norm_eq_abs, one_mul]
  have hlip := abs_rlpTruncPrimalVal_sub_le_of_obj hRx hRy (-(Real.sqrt (n : ℝ) • θ.1)) c₀ a A
  have hnorm_sum : ‖-(Real.sqrt (n : ℝ) • θ.1) - c₀‖ ≤ 2 * Real.sqrt (n : ℝ) := by
    calc ‖-(Real.sqrt (n : ℝ) • θ.1) - c₀‖ ≤ ‖-(Real.sqrt (n : ℝ) • θ.1)‖ + ‖c₀‖ := norm_sub_le _ _
      _ = 2 * Real.sqrt (n : ℝ) := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
            mem_sphere_zero_iff_norm.mp θ.2, mul_one, hc₀]; ring
  have hdiff_le : |rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A -
      rlpTruncPrimalVal R_x R_y c₀ a A| ≤ 2 * R_x :=
    (hlip.trans (mul_le_mul_of_nonneg_left hnorm_sum (by positivity))).trans_eq
      (by field_simp [hsqrt_pos.ne'])
  linarith [abs_sub_abs_le_abs_sub
    (rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A) (rlpTruncPrimalVal R_x R_y c₀ a A)]

private lemma integral_abs_sub_integral_le_of_poincare {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    ∫ W, |f W - ∫ W', f W' ∂(stdGaussian E)| ∂(stdGaussian E) ≤ K := by
  let μ : Measure E := stdGaussian E
  have hP : μ.PoincareInequality (1 : ℝ≥0) := TauCeti.Probability.poincareInequality_stdGaussian E
  have hL2 : MemLp f 2 μ := hP.memLp_of_lipschitzWith hf 2
  have hvar : ProbabilityTheory.variance f μ ≤ (K : ℝ) ^ 2 := by
    simpa using hP.variance_le_of_lipschitzWith zero_le_one hf hL2
  set m₀ : ℝ := ∫ W, f W ∂μ
  let g : E → ℝ := fun W ↦ |f W - m₀|
  have hg_L2 : MemLp g 2 μ := (hL2.sub (memLp_const m₀)).norm
  have hg_int : Integrable g μ := hg_L2.integrable one_le_two
  have hg_sq : Integrable (fun W ↦ g W ^ 2) μ := hg_L2.integrable_sq
  set mg : ℝ := ∫ W, g W ∂μ
  have hmg_nn : 0 ≤ mg := integral_nonneg fun _ ↦ abs_nonneg _
  have hcs : mg ^ 2 ≤ ProbabilityTheory.variance f μ := by
    have hg2 : ∫ W, g W ^ 2 ∂μ = ProbabilityTheory.variance f μ := by
      rw [ProbabilityTheory.variance_eq_integral hL2.aestronglyMeasurable.aemeasurable]
      exact integral_congr_ae (.of_forall fun W ↦ by simp [g, m₀, sq_abs])
    have hnonneg : 0 ≤ ∫ W, (g W - mg) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ W, (g W - mg) ^ 2 ∂μ = (∫ W, g W ^ 2 ∂μ) - mg ^ 2 := by
      have hfun : (fun W ↦ (g W - mg) ^ 2) = fun W ↦ (g W ^ 2 - 2 * mg * g W) + mg ^ 2 := by
        ext W; ring
      rw [hfun]
      have h1 : Integrable (fun W ↦ g W ^ 2 - 2 * mg * g W) μ :=
        hg_sq.sub (hg_int.const_mul (2 * mg))
      rw [integral_add h1 (integrable_const (mg ^ 2)),
        integral_sub hg_sq (hg_int.const_mul (2 * mg)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change (∫ W, g W ^ 2 ∂μ) - 2 * mg * mg + mg ^ 2 = _; ring
    linarith
  exact (sq_le_sq₀ hmg_nn K.2).mp (hcs.trans hvar)

/-- Centered `L¹` Gaussian Poincaré deviation bound for `rlpTruncPrimalVal R_x R_y c a` under
`stdGaussianMatrix m n`. -/
theorem integral_abs_rlpTruncPrimalVal_sub_integral_le {m n : ℕ} {R_x R_y : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (c : EuclideanSpace ℝ (Fin n)) (a : Fin m → ℝ) :
    ∫ A, |rlpTruncPrimalVal R_x R_y c a A -
        ∫ A', rlpTruncPrimalVal R_x R_y c a A' ∂(TauCeti.Probability.stdGaussianMatrix m n)|
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤ R_x * ((Real.sqrt (n : ℝ))⁻¹ * R_y) := by
  let rx : ℝ≥0 := ⟨R_x, hRx⟩
  let ry : ℝ≥0 := ⟨(Real.sqrt (n : ℝ))⁻¹ * R_y,
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy⟩
  let f : EuclideanSpace ℝ (Fin m × Fin n) → ℝ :=
    fun W ↦ rlpTruncPrimalVal R_x R_y c a (Matrix.of fun i j ↦ W (i, j))
  have hlip : LipschitzWith (rx * ry) f :=
    ProbabilityTheory.lipschitzWith_gordonPrimalVal (isCompact_closedBall 0 (rx : ℝ))
      (Metric.nonempty_closedBall.mpr hRx) (isCompact_nonnegClosedBall m (ry : ℝ))
      (nonempty_nonnegClosedBall_iff.mpr ry.2) (continuous_rlpPsi c a).continuousOn Subset.rfl
      (fun _ hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2)
  have hpoinc := integral_abs_sub_integral_le_of_poincare hlip
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix m n
  let φ : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ G p.1 p.2
  have hf_comp (G : Matrix (Fin m) (Fin n) ℝ) : f (φ G) = rlpTruncPrimalVal R_x R_y c a G := rfl
  have hf_asm : AEStronglyMeasurable f ((TauCeti.Probability.stdGaussianMatrix m n).map φ) :=
    hlip.continuous.aestronglyMeasurable
  have hmean : ∫ W, f W ∂(stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))) =
      ∫ A, rlpTruncPrimalVal R_x R_y c a A ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_asm]
    exact integral_congr_ae (.of_forall hf_comp)
  set m_A : ℝ := ∫ A', rlpTruncPrimalVal R_x R_y c a A'
    ∂(TauCeti.Probability.stdGaussianMatrix m n)
  have hg_asm : AEStronglyMeasurable (fun W ↦ |f W - m_A|)
      ((TauCeti.Probability.stdGaussianMatrix m n).map φ) :=
    (hlip.continuous.sub continuous_const).abs.aestronglyMeasurable
  have hmain : ∫ W, |f W - ∫ W', f W' ∂(stdGaussian _)| ∂(stdGaussian _) =
      ∫ A, |rlpTruncPrimalVal R_x R_y c a A - m_A|
        ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
    rw [hmean, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_asm]
    exact integral_congr_ae (.of_forall fun A ↦ congrArg (fun x ↦ |x - m_A|) (hf_comp A))
  rw [← hmain]; exact hpoinc.trans_eq (by push_cast; rfl)

/-- Finite-`n` Fubini and right-orthogonal-invariance `L¹` bound comparing the spherical average
of `rlpTruncPrimalVal R_x R_y (-(√n • θ)) a A` against a single direction `c₀` with `‖c₀‖ = √n`. -/
theorem integral_abs_spherical_rlpTruncPrimalVal_sub_le {m n : ℕ} (hn : 0 < n)
    {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    {c₀ : EuclideanSpace ℝ (Fin n)} (hc₀ : ‖c₀‖ = Real.sqrt (n : ℝ))
    (a : Fin m → ℝ) (ξ : ℝ) :
    ∫ A, |(-2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) - (-2 * ξ)|
        ∂(TauCeti.Probability.stdGaussianMatrix m n) ≤
      2 * ∫ A, |rlpTruncPrimalVal R_x R_y c₀ a A - ξ|
        ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h; simp at this⟩
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let μ := TauCeti.Probability.stdGaussianMatrix m n
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun q ↦ rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • q.1.1)) a q.2 - ξ
  have hF_int : Integrable F (σ.prod μ) :=
    (integrable_rlpTruncPrimalVal_prod hn hRx hRy a).sub (integrable_const ξ)
  have hF_abs_int : Integrable (fun q ↦ |F q|) (σ.prod μ) := hF_int.abs
  have hθ_int (A : Matrix (Fin m) (Fin n) ℝ) :
      Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A) σ :=
    ((continuous_rlpTruncPrimalVal_prod hRx hRy a).comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlhs_eq : ∫ A, |(-2 * ∫ θ, rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A ∂σ) -
      (-2 * ξ)| ∂μ = 2 * ∫ A, |∫ θ, F (θ, A) ∂σ| ∂μ := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun A ↦ ?_)
    have hsub : (∫ θ, rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A ∂σ) - ξ =
        ∫ θ, F (θ, A) ∂σ := by
      dsimp only [F]
      rw [integral_sub (hθ_int A) (integrable_const ξ), integral_const, probReal_univ, one_smul]
    calc |(-2 * ∫ θ, rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A ∂σ) - (-2 * ξ)|
        = |(-2 : ℝ) *
            ((∫ θ, rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A ∂σ) - ξ)| := by
          ring_nf
      _ = 2 * |∫ θ, F (θ, A) ∂σ| := by rw [hsub, abs_mul]; norm_num
  change ∫ A, |(-2 * ∫ θ, rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a A ∂σ) -
      (-2 * ξ)| ∂μ ≤ _
  rw [hlhs_eq]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hle_fub : ∫ A, |∫ θ, F (θ, A) ∂σ| ∂μ ≤ ∫ θ, (∫ A, |F (θ, A)| ∂μ) ∂σ := by
    calc ∫ A, |∫ θ, F (θ, A) ∂σ| ∂μ
        ≤ ∫ A, (∫ θ, |F (θ, A)| ∂σ) ∂μ :=
          integral_mono hF_int.integral_prod_right.abs hF_abs_int.integral_prod_right
            fun _ ↦ abs_integral_le_integral_abs
      _ = ∫ θ, (∫ A, |F (θ, A)| ∂μ) ∂σ := (MeasureTheory.integral_integral_swap hF_abs_int).symm
  refine hle_fub.trans_eq ?_
  have hinner_eq : ∫ θ, (∫ A, |F (θ, A)| ∂μ) ∂σ =
      ∫ _θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ A, |rlpTruncPrimalVal R_x R_y c₀ a A - ξ| ∂μ) ∂σ := by
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hnorm_eq : ‖-(Real.sqrt (n : ℝ) • θ.1)‖ = ‖c₀‖ := by
      rw [hc₀, norm_neg, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
        mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    let f₁ : Matrix (Fin m) (Fin n) ℝ → ℝ :=
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) a
    let f₀ : Matrix (Fin m) (Fin n) ℝ → ℝ := rlpTruncPrimalVal R_x R_y c₀ a
    have hf₁_meas : Measurable f₁ := ((continuous_rlpTruncPrimalVal_prod hRx hRy a).comp
      (continuous_const.prodMk continuous_id)).measurable
    have hf₀_meas : Measurable f₀ := (ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact
      (isCompact_closedBall 0 R_x) (Metric.nonempty_closedBall.mpr hRx)
      (isCompact_nonnegClosedBall m ((Real.sqrt (n : ℝ))⁻¹ * R_y))
      (nonempty_nonnegClosedBall_iff.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hRy))
      (continuous_rlpPsi c₀ a).continuousOn).measurable
    have hmap_eq : μ.map f₁ = μ.map f₀ := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply hf₁_meas hS, Measure.map_apply hf₀_meas hS,
        ← ENNReal.ofReal_toReal (measure_ne_top μ (f₁ ⁻¹' S)),
        ← ENNReal.ofReal_toReal (measure_ne_top μ (f₀ ⁻¹' S))]
      congr 1; exact rlpTruncPrimalVal_measureReal_eq_of_norm_eq R_x R_y hnorm_eq a hS
    let g : ℝ → ℝ := fun r ↦ |r - ξ|
    have hg_cont : Continuous g := by fun_prop
    calc ∫ A, |F (θ, A)| ∂μ
        = ∫ r, g r ∂(μ.map f₁) :=
          (integral_map hf₁_meas.aemeasurable hg_cont.aestronglyMeasurable).symm
      _ = ∫ r, g r ∂(μ.map f₀) := by rw [hmap_eq]
      _ = ∫ A, g (f₀ A) ∂μ := integral_map hf₀_meas.aemeasurable hg_cont.aestronglyMeasurable
  rw [hinner_eq, integral_const, probReal_univ, one_smul]

/-- If `rlpTruncPrimalVal R_x R_y (c₀ n) (a n)` converges in `L¹(stdGaussianMatrix (m n) n)` to
`ξ` along any sequence of directions with `‖c₀ n‖ = √n`, then the spherical integral
`-2 * ∫ θ, rlpTruncPrimalVal R_x R_y (-(√n • θ)) (a n) A ∂σ` converges in probability to
`-2 * ξ`. -/
theorem tendsto_measureReal_abs_spherical_rlpTruncPrimalVal_sub_ge {m : ℕ → ℕ} {R_x R_y ξ : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) {c₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin n)}
    (hc₀ : ∀ᶠ n : ℕ in atTop, ‖c₀ n‖ = Real.sqrt (n : ℝ)) {a : ∀ n : ℕ, Fin (m n) → ℝ}
    (hL1 : Tendsto (fun n : ℕ ↦ ∫ A, |rlpTruncPrimalVal R_x R_y (c₀ n) (a n) A - ξ|
      ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ε ≤ |(-2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) (a n) A
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) - (-2 * ξ)|})
      atTop (nhds 0) := by
  have hdom : Tendsto (fun n : ℕ ↦ (2 / ε) * ∫ A, |rlpTruncPrimalVal R_x R_y (c₀ n) (a n) A - ξ|
      ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) atTop (nhds 0) := by
    simpa only [mul_zero] using hL1.const_mul (2 / ε)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
  filter_upwards [eventually_gt_atTop 0, hc₀] with n hn hc₀_n
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let μ := TauCeti.Probability.stdGaussianMatrix (m n) n
  let Y : Matrix (Fin (m n)) (Fin n) ℝ → ℝ := fun A ↦
    |(-2 * ∫ θ, rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) (a n) A ∂σ) - (-2 * ξ)|
  have hY_int : Integrable Y μ :=
    (((integrable_rlpTruncPrimalVal_prod hn hRx hRy (a n)).integral_prod_right.const_mul (-2)).sub
      (integrable_const (-2 * ξ))).abs
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) hY_int ε
  have hL1_le := integral_abs_spherical_rlpTruncPrimalVal_sub_le hn hRx hRy hc₀_n (a n) ξ
  rw [show (2 / ε) * ∫ A, |rlpTruncPrimalVal R_x R_y (c₀ n) (a n) A - ξ| ∂μ =
      (2 * ∫ A, |rlpTruncPrimalVal R_x R_y (c₀ n) (a n) A - ξ| ∂μ) / ε by ring, le_div_iff₀' hε]
  exact hmark.trans hL1_le

/-- Combined good-event transfer to `polyhedronMeanWidth`: if `rlpPolyhedron A (a n)` is contained
in `closedBall 0 R_x` w.h.p., `rlpDualSlaterVal x₀ (a n) A ≥ γ` w.h.p., `(x₀ + R_x) / γ ≤ R_y`,
and `rlpTruncPrimalVal R_x R_y (c₀ n) (a n)` converges in `L¹` to `ξ` (`‖c₀ n‖ = √n`), then with
probability tending to `1` the polyhedron is a nonempty bounded convex body whose mean width lies
within `ε` of `-2 * ξ`. -/
theorem tendsto_measureReal_not_exists_polyhedronMeanWidth_sub_lt {m : ℕ → ℕ}
    {x₀ γ R_x R_y ξ : ℝ} (hx₀ : 0 ≤ x₀) (hγ : 0 < γ)
    (hRx : 0 ≤ R_x) (hRy : (x₀ + R_x) / γ ≤ R_y)
    {c₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin n)}
    (hc₀ : ∀ᶠ n : ℕ in atTop, ‖c₀ n‖ = Real.sqrt (n : ℝ))
    {a : ∀ n : ℕ, Fin (m n) → ℝ}
    (hsub : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ¬ (rlpPolyhedron A (a n) ⊆ Metric.closedBall 0 R_x)}) atTop (nhds 0))
    (hslater : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | rlpDualSlaterVal x₀ (a n) A < γ}) atTop (nhds 0))
    (hL1 : Tendsto (fun n : ℕ ↦ ∫ A, |rlpTruncPrimalVal R_x R_y (c₀ n) (a n) A - ξ|
      ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m n) n).real
      {A | ¬ ∃ (hne : (rlpPolyhedron A (a n)).Nonempty)
        (hbdd : Bornology.IsBounded (rlpPolyhedron A (a n))),
        |polyhedronMeanWidth hne hbdd - (-2 * ξ)| < ε}) atTop (nhds 0) := by
  have hRy_nn : 0 ≤ R_y := (div_nonneg (add_nonneg hx₀ hRx) hγ.le).trans hRy
  have hsph := tendsto_measureReal_abs_spherical_rlpTruncPrimalVal_sub_ge hRx hRy_nn hc₀ hL1 hε
  have hsum : Tendsto (fun n : ℕ ↦
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | ¬ (rlpPolyhedron A (a n) ⊆ Metric.closedBall 0 R_x)} +
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | rlpDualSlaterVal x₀ (a n) A < γ} +
      (TauCeti.Probability.stdGaussianMatrix (m n) n).real
        {A | ε ≤ |(-2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) (a n) A
            ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) - (-2 * ξ)|})
      atTop (nhds 0) := by
    simpa only [add_zero] using (hsub.add hslater).add hsph
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_gt_atTop 0] with n hn
  let μ := TauCeti.Probability.stdGaussianMatrix (m n) n
  let B₁ : Set (Matrix (Fin (m n)) (Fin n) ℝ) :=
    {A | ¬ (rlpPolyhedron A (a n) ⊆ Metric.closedBall 0 R_x)}
  let B₂ : Set (Matrix (Fin (m n)) (Fin n) ℝ) := {A | rlpDualSlaterVal x₀ (a n) A < γ}
  let B₃ : Set (Matrix (Fin (m n)) (Fin n) ℝ) :=
    {A | ε ≤ |(-2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      rlpTruncPrimalVal R_x R_y (-(Real.sqrt (n : ℝ) • θ.1)) (a n) A
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) - (-2 * ξ)|}
  have hcov : {A : Matrix (Fin (m n)) (Fin n) ℝ |
      ¬ ∃ (hne : (rlpPolyhedron A (a n)).Nonempty)
        (hbdd : Bornology.IsBounded (rlpPolyhedron A (a n))),
        |polyhedronMeanWidth hne hbdd - (-2 * ξ)| < ε} ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro A hbad; simp only [mem_union, mem_ofPred_eq, B₁, B₂, B₃] at hbad ⊢
    by_contra hgood; push Not at hgood
    obtain ⟨⟨hsub_A, hslater_A⟩, hsph_A⟩ := hgood
    have hne_A : (rlpPolyhedron A (a n)).Nonempty :=
      (nonempty_rlpPolyhedron_of_rlpDualSlaterVal hn hx₀ hγ hslater_A).mono inter_subset_left
    have hbdd_A : Bornology.IsBounded (rlpPolyhedron A (a n)) :=
      Metric.isBounded_closedBall.subset hsub_A
    refine hbad ⟨hne_A, hbdd_A, ?_⟩
    rwa [polyhedronMeanWidth_eq_on_good_event hn hx₀ hγ hsub_A hslater_A hRy hne_A hbdd_A]
  linarith [measureReal_mono (μ := μ) hcov, measureReal_union_le (μ := μ) (B₁ ∪ B₂) B₃,
    measureReal_union_le (μ := μ) B₁ B₂]

end MeanWidthTransfer

end Papers.arxiv_2403_03637

end
