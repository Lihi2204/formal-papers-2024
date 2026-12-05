module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.CompoundPoissonKinetic
public import Papers.arxiv_2410_18614.LargeJumpCube

import Papers.arxiv_2410_18614.ProfileIntegrals

/-!
# Large-Jump Cube Entry Bounds: Step 2 Upper Bound of Lemma 2.3

Formalization of the remaining Step 2 upper-bound estimates in Lemma 2.3 of Haojie Hou and
Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`),
proved in Lean with standard Lean axioms:
* the large-$|z|$ intermediate claim bounding $I_n(z)$ via the
  shifted event `e0CubeEvent`;
* the recursive single-coordinate bound on the `e0CubeEvent` integral;
* summation over $n \ge 0$ to establish the Lemma 2.3 upper bound both in integral form and in
  asymptotic-profile form $\mathcal{N}_{d+\alpha}$.

## Main declarations

* `largeJumpCubeSeriesTerm_claim_large`: Step 2 intermediate claim for $\|z\| \ge 14$, $n \ge 2$.
* `integral_e0CubeEvent_le`: Step 2 inner integral bound.
* `largeJumpCubeSeriesTerm_ge_two_le`: Termwise $n \ge 2$ bound on $I_n(z)$.
* `prob_largeJump_mem_phaseCube_le_sharp`: Sharper $\kappa_1^{2 + 2d + 2\alpha}$ upper bound on
  $\mathbb{P}(Z_1^{(1)} \in Q_1(z))$.
* `prob_largeJump_mem_phaseCube_le`: Lemma 2.3 upper bound with
  $\kappa_1^{3 + 2d + 2\alpha}$.
* `prob_largeJump_mem_phaseCube_le_profile`: Profile form of the Lemma 2.3 upper bound in terms of
  `kineticKernelN ((d : ℝ) + α) z`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2, Lemma 2.3 Step 2.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

section Step2Upper

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

private lemma integrable_indicator_pi {n : ℕ} (μ : Measure Ed) [IsProbabilityMeasure μ]
    {A : Set (Fin n → Ed)} (hA : MeasurableSet A) :
    Integrable (A.indicator (fun _ ↦ (1 : ℝ))) (Measure.pi fun _ ↦ μ) :=
  integrable_pi_of_bdd μ (measurable_const.indicator hA) ⟨1, fun y ↦ by
    rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
    exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩

private lemma rpow_one_add_mul {a x : ℝ} (ha : 0 < a) :
    a * a ^ x = a ^ (1 + x) := by
  calc a * a ^ x = a ^ (1 : ℝ) * a ^ x := by rw [Real.rpow_one]
    _ = a ^ (1 + x) := (Real.rpow_add ha 1 x).symm

private lemma norm_le_norm_add_or_two_vel_sub (z : PhaseSpace d) :
    ‖z‖ / 2 ≤ ‖phasePos z + phaseVel z‖ ∨ ‖z‖ / 2 ≤ ‖(2 : ℝ) • phaseVel z - phasePos z‖ := by
  by_contra! h
  have hv_eq : (3 : ℝ) • phaseVel z =
      (phasePos z + phaseVel z) + ((2 : ℝ) • phaseVel z - phasePos z) := by
    ext i; simp; ring
  have hx_eq : (3 : ℝ) • phasePos z =
      (2 : ℝ) • (phasePos z + phaseVel z) - ((2 : ℝ) • phaseVel z - phasePos z) := by
    ext i; simp; ring
  have hv_le : 3 * ‖phaseVel z‖ ≤
      ‖phasePos z + phaseVel z‖ + ‖(2 : ℝ) • phaseVel z - phasePos z‖ := by
    calc 3 * ‖phaseVel z‖
        = ‖(3 : ℝ) • phaseVel z‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ = ‖(phasePos z + phaseVel z) + ((2 : ℝ) • phaseVel z - phasePos z)‖ := by rw [hv_eq]
      _ ≤ ‖phasePos z + phaseVel z‖ + ‖(2 : ℝ) • phaseVel z - phasePos z‖ := norm_add_le _ _
  have hx_le : 3 * ‖phasePos z‖ ≤
      2 * ‖phasePos z + phaseVel z‖ + ‖(2 : ℝ) • phaseVel z - phasePos z‖ := by
    calc 3 * ‖phasePos z‖
        = ‖(3 : ℝ) • phasePos z‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ = ‖(2 : ℝ) • (phasePos z + phaseVel z) - ((2 : ℝ) • phaseVel z - phasePos z)‖ := by
            rw [hx_eq]
      _ ≤ ‖(2 : ℝ) • (phasePos z + phaseVel z)‖ + ‖(2 : ℝ) • phaseVel z - phasePos z‖ :=
            norm_sub_le _ _
      _ = 2 * ‖phasePos z + phaseVel z‖ + ‖(2 : ℝ) • phaseVel z - phasePos z‖ := by
            rw [norm_smul, Real.norm_eq_abs]; norm_num
  have htri := norm_le_norm_phasePos_add_norm_phaseVel z
  linarith [h.1, h.2, norm_nonneg ((2 : ℝ) • phaseVel z - phasePos z)]

private lemma exists_linear_combo_closedBall_three (z : PhaseSpace d) :
    ∃ (w : Ed) (g : ℝ → ℝ),
      Continuous g ∧
      ‖z‖ / 2 ≤ ‖w‖ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ g t ∧ g t ≤ 2) ∧
      ∀ {n : ℕ} {s : Fin n → ℝ} {y : Fin n → Ed},
        s ∈ Set.Icc (0 : Fin n → ℝ) 1 →
        ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 →
        ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1 →
        ∑ j, (g (s j)) • y j ∈ Metric.closedBall w 3 := by
  rcases norm_le_norm_add_or_two_vel_sub z with h1 | h2
  · refine ⟨phasePos z + phaseVel z, fun t ↦ 1 + t, continuous_const.add continuous_id, h1,
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun {n s y} _ hx hv ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_eq_norm] at hx hv ⊢
    have hvec : (∑ j, (1 + s j) • y j) - (phasePos z + phaseVel z) =
        (∑ j, y j - phaseVel z) + (∑ j, s j • y j - phasePos z) := by
      simp only [add_smul, one_smul, Finset.sum_add_distrib]
      abel
    calc ‖(∑ j, (1 + s j) • y j) - (phasePos z + phaseVel z)‖
        = ‖(∑ j, y j - phaseVel z) + (∑ j, s j • y j - phasePos z)‖ := by rw [hvec]
      _ ≤ ‖∑ j, y j - phaseVel z‖ + ‖∑ j, s j • y j - phasePos z‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hv hx
      _ ≤ 3 := by norm_num
  · refine ⟨(2 : ℝ) • phaseVel z - phasePos z, fun t ↦ 2 - t, continuous_const.sub continuous_id,
      h2, fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun {n s y} _ hx hv ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_eq_norm] at hx hv ⊢
    have hvec : (∑ j, (2 - s j) • y j) - ((2 : ℝ) • phaseVel z - phasePos z) =
        (2 : ℝ) • (∑ j, y j - phaseVel z) - (∑ j, s j • y j - phasePos z) := by
      simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]
      abel
    calc ‖(∑ j, (2 - s j) • y j) - ((2 : ℝ) • phaseVel z - phasePos z)‖
        = ‖(2 : ℝ) • (∑ j, y j - phaseVel z) - (∑ j, s j • y j - phasePos z)‖ := by rw [hvec]
      _ ≤ ‖(2 : ℝ) • (∑ j, y j - phaseVel z)‖ + ‖∑ j, s j • y j - phasePos z‖ := norm_sub_le _ _
      _ = 2 * ‖∑ j, y j - phaseVel z‖ + ‖∑ j, s j • y j - phasePos z‖ := by
            rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ ≤ 2 * 1 + 1 := by gcongr
      _ = 3 := by norm_num

private lemma exists_coord_norm_ge_of_closedBall_three {n : ℕ} (hn_pos : 0 < n)
    {z : PhaseSpace d} (hz14 : 14 ≤ ‖z‖) {w : Ed} (hw : ‖z‖ / 2 ≤ ‖w‖)
    {g : ℝ → ℝ} {s : Fin n → ℝ} (hg : ∀ j, 1 ≤ g (s j) ∧ g (s j) ≤ 2)
    {y : Fin n → Ed} (hball : ∑ j, (g (s j)) • y j ∈ Metric.closedBall w 3) :
    ∃ i : Fin n, 2 * (‖z‖ + 1) / (15 * (n : ℝ)) ≤ ‖y i‖ := by
  by_contra! hlt
  simp only [Metric.mem_closedBall, dist_eq_norm] at hball
  have hw_sub : 4 * (‖z‖ + 1) / 15 ≤ ‖w‖ - 3 := by linarith
  have hsum_norm : ‖w‖ - 3 ≤ ∑ j : Fin n, 2 * ‖y j‖ := by
    calc ‖w‖ - 3
        ≤ ‖∑ j : Fin n, (g (s j)) • y j‖ := by
            have htri : ‖w‖ ≤ ‖∑ j : Fin n, (g (s j)) • y j‖ +
                ‖(∑ j : Fin n, (g (s j)) • y j) - w‖ := by
              calc ‖w‖ = ‖(∑ j : Fin n, (g (s j)) • y j) -
                    ((∑ j : Fin n, (g (s j)) • y j) - w)‖ := by congr 1; abel
                _ ≤ _ := norm_sub_le _ _
            linarith
      _ ≤ ∑ j : Fin n, ‖(g (s j)) • y j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, |g (s j)| * ‖y j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, 2 * ‖y j‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_of_nonneg (by linarith [(hg j).1])]
            exact mul_le_mul_of_nonneg_right (hg j).2 (norm_nonneg _)
  have hstrict : ∑ j : Fin n, 2 * ‖y j‖ < 4 * (‖z‖ + 1) / 15 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    calc ∑ j ∈ Finset.univ, 2 * ‖y j‖
        < ∑ _j ∈ (Finset.univ : Finset (Fin n)), 2 * (2 * (‖z‖ + 1) / (15 * (n : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ by linarith [hlt j]
      _ = (n : ℝ) * (2 * (2 * (‖z‖ + 1) / (15 * (n : ℝ)))) := by simp
      _ = 4 * (‖z‖ + 1) / 15 := by
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
            field_simp [hn_ne]
            ring
  linarith

private lemma e0CubeEvent_indep_coord_zero (z : PhaseSpace d) (m : ℕ) (s : Fin (m + 1) → ℝ)
    (y₀ : Ed) (y' : Fin m → Ed) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) 0).symm (y₀, y') ∈
      e0CubeEvent z (m + 1) s) ↔
      (∑ k : Fin m, (s k.succ - s 0) • y' k) ∈
        Metric.closedBall (transportShear (s 0) z) 2 := by
  let u := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) 0).symm (y₀, y')
  have hsum : ∑ j : Fin (m + 1), (s j - s 0) • u j =
      ∑ k : Fin m, (s k.succ - s 0) • y' k := by
    rw [Fin.sum_univ_succ]
    have hu0 : (s 0 - s 0) • u 0 = 0 := by rw [sub_self, zero_smul]
    rw [hu0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [u]
  simp only [e0CubeEvent_def, mem_ofPred_eq, Nat.succ_pos, forall_true_left]
  change (∑ j : Fin (m + 1), (s j - s 0) • u j) ∈
    Metric.closedBall (transportShear (s 0) z) 2 ↔ _
  rw [hsum]

private lemma integral_coord_zero_largeJump_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    {m : ℕ} {z : PhaseSpace d} {w : Ed} {g : ℝ → ℝ}
    {s : Fin (m + 1) → ℝ} (hgs0 : 1 ≤ g (s 0) ∧ g (s 0) ≤ 2) :
    let lam := (largeJumpMeasure1 α κ).real univ
    let μ := normalizedLargeJumpMeasure α κ
    let R := 2 * (‖z‖ + 1) / (15 * ((m + 1 : ℕ) : ℝ))
    (∫ y : Fin (m + 1) → Ed,
      (e0CubeEvent z (m + 1) s ∩
        ({y | ∑ j, (g (s j)) • y j ∈ Metric.closedBall w 3} ∩ {y | R ≤ ‖y 0‖})).indicator
        (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) ≤
      ((3 : ℝ) ^ d * (15 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) *
        ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
        ∫ y : Fin (m + 1) → Ed,
          (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let R := 2 * (‖z‖ + 1) / (15 * ((m + 1 : ℕ) : ℝ))
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) 0
  let SF : Set (Fin (m + 1) → Ed) :=
    e0CubeEvent z (m + 1) s ∩
      ({y | ∑ j, (g (s j)) • y j ∈ Metric.closedBall w 3} ∩ {y | R ≤ ‖y 0‖})
  have hSF_meas : MeasurableSet SF :=
    (measurableSet_e0CubeEvent z (m + 1) s).inter
      (((Finset.measurable_fun_sum _ fun j _ ↦
        (measurable_pi_apply j).const_smul (g (s j))) isClosed_closedBall.measurableSet).inter
        (measurableSet_le measurable_const
          (continuous_norm.measurable.comp (measurable_pi_apply 0))))
  let F : (Fin (m + 1) → Ed) → ℝ := SF.indicator (fun _ ↦ (1 : ℝ))
  have hF_meas : Measurable F := measurable_const.indicator hSF_meas
  have hF_bdd : ∃ C : ℝ, ∀ y, |F y| ≤ C := ⟨1, fun y ↦ by
    dsimp [F]
    rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
    exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩
  let G : (Fin (m + 1) → Ed) → ℝ := (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ))
  have hG_meas : Measurable G :=
    measurable_const.indicator (measurableSet_e0CubeEvent z (m + 1) s)
  have hG_bdd : ∃ C : ℝ, ∀ y, |G y| ≤ C := ⟨1, fun y ↦ by
    dsimp [G]
    rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
    exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩
  let E' : Set (Fin m → Ed) :=
    {y' | (∑ k : Fin m, (s k.succ - s 0) • y' k) ∈ Metric.closedBall (transportShear (s 0) z) 2}
  have hE'_meas : MeasurableSet E' :=
    (Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_pi_apply k).const_smul (s k.succ - s 0)) isClosed_closedBall.measurableSet
  have hG_split : ∫ y : Fin (m + 1) → Ed, G y ∂(Measure.pi fun _ ↦ μ) =
      ∫ y' : Fin m → Ed, E'.indicator (fun _ ↦ (1 : ℝ)) y' ∂(Measure.pi fun _ ↦ μ) := by
    rw [integral_pi_split_coord μ 0 hG_meas hG_bdd]
    refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
    have hcongr : ∀ y₀ : Ed, G (e.symm (y₀, y')) = E'.indicator (fun _ ↦ (1 : ℝ)) y' := by
      intro y₀
      dsimp [G, E', e]
      by_cases hy' : y' ∈ E'
      · have hy0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) 0).symm (y₀, y') ∈
            e0CubeEvent z (m + 1) s := (e0CubeEvent_indep_coord_zero z m s y₀ y').2 hy'
        rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hy']
      · have hy0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) 0).symm (y₀, y') ∉
            e0CubeEvent z (m + 1) s := fun h ↦ hy' ((e0CubeEvent_indep_coord_zero z m s y₀ y').1 h)
        rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy']
    dsimp only
    rw [integral_congr_ae (ae_of_all _ hcongr), integral_const, probReal_univ, one_smul]
  let K : ℝ := ((3 : ℝ) ^ d * (15 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) *
    ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α))
  rw [show (∫ y, _ ∂(Measure.pi fun _ ↦ μ)) = ∫ y, F y ∂(Measure.pi fun _ ↦ μ) from rfl,
    show (∫ y, (e0CubeEvent z (m + 1) s).indicator _ y ∂(Measure.pi fun _ ↦ μ)) =
      ∫ y, G y ∂(Measure.pi fun _ ↦ μ) from rfl,
    integral_pi_split_coord μ 0 hF_meas hF_bdd, hG_split, ← integral_const_mul]
  have hint_lhs : Integrable (fun y' : Fin m → Ed ↦ ∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ)
      (Measure.pi fun _ ↦ μ) := by
    have hunc : Measurable fun p : Ed × (Fin m → Ed) ↦ F (e.symm p) :=
      hF_meas.comp e.symm.measurable
    refine integrable_pi_of_bdd μ hunc.stronglyMeasurable.integral_prod_left.measurable
      ⟨1, fun y' ↦ ?_⟩
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    calc ∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ
        ≤ ∫ _ : Ed, (1 : ℝ) ∂μ :=
          integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (integrable_const 1)
            (ae_of_all _ fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
      _ = 1 := by simp
  have hint_rhs : Integrable (fun y' : Fin m → Ed ↦ K * E'.indicator (fun _ ↦ (1 : ℝ)) y')
      (Measure.pi fun _ ↦ μ) := (integrable_indicator_pi μ hE'_meas).const_mul K
  refine integral_mono hint_lhs hint_rhs fun y' ↦ ?_
  by_cases hy' : y' ∈ E'
  · change (∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ) ≤ K * E'.indicator (fun _ ↦ (1 : ℝ)) y'
    rw [Set.indicator_of_mem hy', mul_one,
      integral_normalizedLargeJumpMeasure_eq hd hα0 hα2 hκ]
    let a : Ed := ∑ k : Fin m, (g (s k.succ)) • y' k
    let B : Set Ed := {y₀ : Ed | (g (s 0)) • y₀ + a ∈ Metric.closedBall w 3}
    have hc0 : g (s 0) ≠ 0 := by linarith [hgs0.1]
    have hB_eq : B = Metric.closedBall ((g (s 0))⁻¹ • (w - a)) (3 / |g (s 0)|) :=
      preimage_smul_add_closedBall hc0 a w 3
    let C₀ : ℝ := (hκ.κ₁ / lam) * R ^ (-((d : ℝ) + α))
    have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hdom : ∀ y₀ : Ed,
        jumpProbDensity α κ lam y₀ * F (e.symm (y₀, y')) ≤
          C₀ * B.indicator (fun _ ↦ (1 : ℝ)) y₀ := by
      intro y₀
      by_cases hFy : e.symm (y₀, y') ∈ SF
      · have hsum_split : ∑ j : Fin (m + 1), (g (s j)) • (e.symm (y₀, y')) j =
            (g (s 0)) • y₀ + a := by
          rw [Fin.sum_univ_succ]; simp [e, a]
        have hyB : y₀ ∈ B := by dsimp [B]; rw [← hsum_split]; exact hFy.2.1
        have hyR : R ≤ ‖y₀‖ := by simpa [e] using hFy.2.2
        have hF1 : F (e.symm (y₀, y')) = 1 := Set.indicator_of_mem hFy _
        rw [hF1, mul_one, Set.indicator_of_mem hyB, mul_one]
        have hrpow : ‖y₀‖ ^ (-((d : ℝ) + α)) ≤ R ^ (-((d : ℝ) + α)) :=
          Real.rpow_le_rpow_of_nonpos hR_pos hyR (by linarith)
        calc jumpProbDensity α κ lam y₀
            ≤ (hκ.κ₁ / lam) * ‖y₀‖ ^ (-((d : ℝ) + α)) := jumpProbDensity_le hκ hlam_pos y₀
          _ ≤ (hκ.κ₁ / lam) * R ^ (-((d : ℝ) + α)) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
      · have hF0 : F (e.symm (y₀, y')) = 0 := Set.indicator_of_notMem hFy _
        rw [hF0, mul_zero]
        exact mul_nonneg hC₀_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₀)
    have hint_B : Integrable (fun y₀ : Ed ↦ C₀ * B.indicator (fun _ ↦ (1 : ℝ)) y₀) volume := by
      rw [hB_eq]
      exact ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall).const_mul C₀
    have hint_F : Integrable (fun y₀ : Ed ↦
        jumpProbDensity α κ lam y₀ * F (e.symm (y₀, y'))) volume := by
      have hmeas_Fy0 : Measurable fun y₀ : Ed ↦ F (e.symm (y₀, y')) :=
        hF_meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
      refine hint_B.mono'
        ((measurable_jumpProbDensity α hκ lam).mul hmeas_Fy0).aestronglyMeasurable
        (ae_of_all _ fun y₀ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jumpProbDensity_nonneg hκ hlam_pos y₀)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      exact hdom y₀
    have hvol_le : (3 / |g (s 0)|) ^ d ≤ (3 : ℝ) ^ d := by
      have hg_abs : 1 ≤ |g (s 0)| := by rw [abs_of_nonneg (by linarith [hgs0.1])]; exact hgs0.1
      exact pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) hg_abs) d
    have hR_eq : R ^ (-((d : ℝ) + α)) =
        (15 / 2 : ℝ) ^ ((d : ℝ) + α) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) /
          (‖z‖ + 1) ^ ((d : ℝ) + α) := by
      have hinv : R⁻¹ = (15 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) / (‖z‖ + 1) := by
        dsimp [R]; field_simp [show (‖z‖ + 1 : ℝ) ≠ 0 by linarith [norm_nonneg z]]
      rw [Real.rpow_neg hR_pos.le, ← Real.inv_rpow hR_pos.le, hinv,
        Real.div_rpow (by positivity) (by linarith [norm_nonneg z]),
        Real.mul_rpow (by norm_num) (by positivity)]
    calc ∫ y₀ : Ed, jumpProbDensity α κ lam y₀ * F (e.symm (y₀, y'))
        ≤ ∫ y₀ : Ed, C₀ * B.indicator (fun _ ↦ (1 : ℝ)) y₀ := integral_mono hint_F hint_B hdom
      _ = C₀ * ((3 / |g (s 0)|) ^ d * unitBallVol d) := by
          rw [integral_const_mul, integral_indicator_smul_add_closedBall hc0 a w (by norm_num)]
      _ ≤ C₀ * ((3 : ℝ) ^ d * unitBallVol d) := by
          have := unitBallVol_pos hd; gcongr
      _ = K := by dsimp [C₀, K]; rw [hR_eq]; ring
  · change (∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ) ≤ K * E'.indicator (fun _ ↦ (1 : ℝ)) y'
    rw [Set.indicator_of_notMem hy', mul_zero]
    have hzero : ∀ y₀ : Ed, F (e.symm (y₀, y')) = 0 := fun y₀ ↦
      Set.indicator_of_notMem
        (fun (h : e.symm (y₀, y') ∈ SF) ↦
          hy' ((e0CubeEvent_indep_coord_zero z m s y₀ y').1 h.1)) _
    rw [integral_congr_ae (ae_of_all _ hzero), integral_zero]

/-- **Step 2 intermediate claim (`‖z‖ ≥ 14`)** bounding $I_n(z)$
by the `e0CubeEvent` integral for $n \ge 2$. -/
theorem largeJumpCubeSeriesTerm_claim_large (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    {z : PhaseSpace d} (hz14 : 14 ≤ ‖z‖) {n : ℕ} (hn2 : 2 ≤ n) :
    let lam := (largeJumpMeasure1 α κ).real univ
    let μ := normalizedLargeJumpMeasure α κ
    largeJumpCubeSeriesTerm α κ z n ≤
      ((3 : ℝ) ^ d * (15 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) *
        (hκ.κ₁ * lam ^ (n - 1) * Real.exp (-lam) *
          (n : ℝ) ^ (1 + (d : ℝ) + α) / ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
        ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  obtain ⟨w, g, _, hw, hg_bdd, hg_ball⟩ := exists_linear_combo_closedBall_three z
  let R := 2 * (‖z‖ + 1) / (15 * ((m + 1 : ℕ) : ℝ))
  let S12 : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → Ed)) :=
    {q | ∑ j, q.1 j • q.2 j ∈ Metric.closedBall (phasePos z) 1 ∧
      ∑ j, q.2 j ∈ Metric.closedBall (phaseVel z) 1}
  have hS12_meas : MeasurableSet S12 :=
    ((Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).smul
        ((measurable_pi_apply j).comp measurable_snd)) isClosed_closedBall.measurableSet).inter
      ((Finset.measurable_fun_sum _ fun j _ ↦
        (measurable_pi_apply j).comp measurable_snd) isClosed_closedBall.measurableSet)
  let Si : Fin (m + 1) → Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → Ed)) := fun i ↦
    S12 ∩ {q | R ≤ ‖q.2 i‖}
  have hSi_meas : ∀ i : Fin (m + 1), MeasurableSet (Si i) := fun i ↦
    hS12_meas.inter (measurableSet_le measurable_const
      (continuous_norm.measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hswap_eq : ∀ i : Fin (m + 1),
      (∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
        ({y : Fin (m + 1) → Ed | (s, y) ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)) =
      ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
        ({y : Fin (m + 1) → Ed | (s, y) ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ) := by
    intro i
    classical
    let π := Equiv.swap (0 : Fin (m + 1)) i
    let eR := (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) π).symm
    let eE := (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Ed) π).symm
    have heR_apply : ∀ (s : Fin (m + 1) → ℝ) (j : Fin (m + 1)), eR s j = s (π j) := by
      intro s j; simp [eR, MeasurableEquiv.piCongrLeft]
    have heE_apply : ∀ (y : Fin (m + 1) → Ed) (j : Fin (m + 1)), eE y j = y (π j) := by
      intro y j; simp [eE, MeasurableEquiv.piCongrLeft]
    have heR_mp : MeasurePreserving eR
        (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
        (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) :=
      (measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) π).symm
    have heE_mp : MeasurePreserving eE
        (Measure.pi fun _ : Fin (m + 1) ↦ μ) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
      (measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ μ) π).symm
    have hpre_Icc : eR ⁻¹' Set.Icc (0 : Fin (m + 1) → ℝ) 1 = Set.Icc (0 : Fin (m + 1) → ℝ) 1 := by
      ext s
      simp only [mem_preimage, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, heR_apply]
      exact ⟨fun h ↦ ⟨fun j ↦ by simpa [π] using h.1 (π j), fun j ↦ by simpa [π] using h.2 (π j)⟩,
        fun h ↦ ⟨fun j ↦ h.1 _, fun j ↦ h.2 _⟩⟩
    have hmem_iff : ∀ (s : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Ed),
        (eR s, eE y) ∈ Si i ↔ (s, y) ∈ Si 0 := by
      intro s y
      have hsum1 : ∑ j : Fin (m + 1), (eR s) j • (eE y) j = ∑ j : Fin (m + 1), s j • y j := by
        simp_rw [heR_apply, heE_apply]
        exact Equiv.sum_comp π fun j ↦ s j • y j
      have hsum2 : ∑ j : Fin (m + 1), (eE y) j = ∑ j : Fin (m + 1), y j := by
        simp_rw [heE_apply]
        exact Equiv.sum_comp π fun j ↦ y j
      have hyi : (eE y) i = y 0 := by simp [heE_apply, π]
      simp only [Si, S12, mem_inter_iff, mem_ofPred_eq, hsum1, hsum2, hyi]
    have hinner : ∀ s : Fin (m + 1) → ℝ,
        (∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (eR s, y) ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ)) =
        ∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ) := by
      intro s
      rw [← heE_mp.integral_comp eE.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      by_cases h : (s, y) ∈ Si 0
      · have h0 : y ∈ {y' : Fin (m + 1) → Ed | (s, y') ∈ Si 0} := h
        have h' : eE y ∈ {y' : Fin (m + 1) → Ed | (eR s, y') ∈ Si i} := (hmem_iff s y).2 h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h0]
      · have h0 : y ∉ {y' : Fin (m + 1) → Ed | (s, y') ∈ Si 0} := h
        have h' : eE y ∉ {y' : Fin (m + 1) → Ed | (eR s, y') ∈ Si i} :=
          fun h' ↦ h ((hmem_iff s y).1 h')
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h0]
    rw [MeasureTheory.volume_pi, ← heR_mp.setIntegral_preimage_emb eR.measurableEmbedding,
      hpre_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ hinner s
  have hsum_le : (∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
      ({y : Fin (m + 1) → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
      ∂(Measure.pi fun _ ↦ μ)) ≤
      ((m + 1 : ℕ) : ℝ) *
        ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ) := by
    have hpt_s : ∀ s ∈ Set.Icc (0 : Fin (m + 1) → ℝ) 1,
        (∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ)) ≤
        ∑ i : Fin (m + 1), ∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ) := by
      intro s hs
      have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          Integrable (fun y : Fin (m + 1) → Ed ↦
            ({y' : Fin (m + 1) → Ed | (s, y') ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y)
            (Measure.pi fun _ ↦ μ) := fun i _ ↦
        integrable_indicator_pi μ ((hSi_meas i).preimage (measurable_const.prodMk measurable_id))
      rw [← integral_finsetSum Finset.univ hint_i]
      refine integral_mono
        (integrable_indicator_pi μ (hS12_meas.preimage (measurable_const.prodMk measurable_id)))
        (integrable_finsetSum Finset.univ hint_i) fun y ↦ ?_
      by_cases hy : (s, y) ∈ S12
      · have hball := hg_ball hs hy.1 hy.2
        have hg_s : ∀ j : Fin (m + 1), 1 ≤ g (s j) ∧ g (s j) ≤ 2 :=
          fun j ↦ hg_bdd (s j) ⟨hs.1 j, hs.2 j⟩
        obtain ⟨i₀, hi₀⟩ :=
          exists_coord_norm_ge_of_closedBall_three (Nat.succ_pos m) hz14 hw hg_s hball
        have hy_mem : y ∈ {y' : Fin (m + 1) → Ed | (s, y') ∈ S12} := hy
        have hy_i0 : y ∈ {y' : Fin (m + 1) → Ed | (s, y') ∈ Si i₀} := ⟨hy, hi₀⟩
        rw [Set.indicator_of_mem hy_mem]
        calc (1 : ℝ)
            = ({y' : Fin (m + 1) → Ed | (s, y') ∈ Si i₀}).indicator (fun _ ↦ (1 : ℝ)) y := by
                rw [Set.indicator_of_mem hy_i0]
          _ ≤ ∑ i : Fin (m + 1),
                ({y' : Fin (m + 1) → Ed | (s, y') ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y :=
              Finset.single_le_sum
                (f := fun i ↦
                  ({y' : Fin (m + 1) → Ed | (s, y') ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y)
                (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
                (Finset.mem_univ i₀)
      · have hy_not : y ∉ {y' : Fin (m + 1) → Ed | (s, y') ∈ S12} := hy
        rw [Set.indicator_of_notMem hy_not]
        exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    have hint_s_i : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        IntegrableOn (fun s : Fin (m + 1) → ℝ ↦ ∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ)) (Set.Icc (0 : Fin (m + 1) → ℝ) 1) :=
      fun i _ ↦ integrableOn_integral_indicator_pi μ (hSi_meas i)
    calc (∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ))
        ≤ ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∑ i : Fin (m + 1), ∫ y : Fin (m + 1) → Ed,
            ({y : Fin (m + 1) → Ed | (s, y) ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) :=
          setIntegral_mono_on (integrableOn_integral_indicator_pi μ hS12_meas)
            (integrable_finsetSum Finset.univ hint_s_i) measurableSet_Icc hpt_s
      _ = ∑ i : Fin (m + 1), ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
            ({y : Fin (m + 1) → Ed | (s, y) ∈ Si i}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) :=
          integral_finsetSum Finset.univ hint_s_i
      _ = ∑ _i : Fin (m + 1), ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
            ({y : Fin (m + 1) → Ed | (s, y) ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) :=
          Finset.sum_congr rfl fun i _ ↦ hswap_eq i
      _ = ((m + 1 : ℕ) : ℝ) * ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
            ({y : Fin (m + 1) → Ed | (s, y) ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) := by simp
  let S0 : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → Ed)) :=
    {q | (∑ j : Fin (m + 1), (q.1 j - q.1 0) • q.2 j) ∈
      Metric.closedBall (transportShear (q.1 0) z) 2}
  have hS0_meas : MeasurableSet S0 := measurableSet_e0Prod z (Nat.succ_pos m)
  have hS0_eq : ∀ s : Fin (m + 1) → ℝ,
      {y : Fin (m + 1) → Ed | (s, y) ∈ S0} = e0CubeEvent z (m + 1) s := fun s ↦ by
    ext y; simp [S0, e0CubeEvent_def, Nat.succ_pos m]
  let K : ℝ := ((3 : ℝ) ^ d * (15 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) *
    ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α))
  have hSi0_le : (∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
      ({y : Fin (m + 1) → Ed | (s, y) ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y
      ∂(Measure.pi fun _ ↦ μ)) ≤
      K * ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
        (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
    have hr_eq : (fun s : Fin (m + 1) → ℝ ↦ K * ∫ y : Fin (m + 1) → Ed,
        (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) =
        fun s : Fin (m + 1) → ℝ ↦ K * ∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ) := funext fun s ↦ by rw [hS0_eq s]
    rw [← integral_const_mul, hr_eq]
    refine setIntegral_mono_on (integrableOn_integral_indicator_pi μ (hSi_meas 0))
      ((integrableOn_integral_indicator_pi μ hS0_meas).const_mul K) measurableSet_Icc fun s hs ↦ ?_
    change (∫ y : Fin (m + 1) → Ed,
        ({y : Fin (m + 1) → Ed | (s, y) ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)) ≤
      K * ∫ y : Fin (m + 1) → Ed,
        ({y : Fin (m + 1) → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)
    rw [hS0_eq s]
    let SF : Set (Fin (m + 1) → Ed) :=
      e0CubeEvent z (m + 1) s ∩
        ({y | ∑ j, (g (s j)) • y j ∈ Metric.closedBall w 3} ∩ {y | R ≤ ‖y 0‖})
    have hSF_meas : MeasurableSet SF :=
      (measurableSet_e0CubeEvent z (m + 1) s).inter
        (((Finset.measurable_fun_sum _ fun j _ ↦
          (measurable_pi_apply j).const_smul (g (s j))) isClosed_closedBall.measurableSet).inter
          (measurableSet_le measurable_const
            (continuous_norm.measurable.comp (measurable_pi_apply 0))))
    have hsub : ∀ y : Fin (m + 1) → Ed,
        ({y' : Fin (m + 1) → Ed | (s, y') ∈ Si 0}).indicator (fun _ ↦ (1 : ℝ)) y ≤
        SF.indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y
      by_cases hy : (s, y) ∈ Si 0
      · have hy' : y ∈ {y' : Fin (m + 1) → Ed | (s, y') ∈ Si 0} := hy
        have hmem : y ∈ SF :=
          ⟨mem_e0CubeEvent_of_mem_events hs hy.1.1 hy.1.2,
            hg_ball hs hy.1.1 hy.1.2, hy.2⟩
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hmem]
      · have hy' : y ∉ {y' : Fin (m + 1) → Ed | (s, y') ∈ Si 0} := hy
        rw [Set.indicator_of_notMem hy']
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    have h1 := integral_mono
      (integrable_indicator_pi μ ((hSi_meas 0).preimage (measurable_const.prodMk measurable_id)))
      (integrable_indicator_pi μ hSF_meas) hsub
    exact h1.trans (integral_coord_zero_largeJump_le hd hα0 hα2 hκ hκ₀
      (hg_bdd (s 0) ⟨hs.1 0, hs.2 0⟩))
  rw [largeJumpCubeSeriesTerm_def]
  dsimp only
  have hnrpow : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) =
      ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α) := by
    rw [rpow_one_add_mul (by positivity)]
    congr 1; ring
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hz_ne : (‖z‖ + 1 : ℝ) ^ ((d : ℝ) + α) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _).ne'
  have hfac_ne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  calc (lam ^ (m + 1) * Real.exp (-lam) / (((m + 1).factorial : ℕ) : ℝ)) *
        ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
          ({y : Fin (m + 1) → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ)
      ≤ (lam ^ (m + 1) * Real.exp (-lam) / (((m + 1).factorial : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * (K *
            ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
              (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y
              ∂(Measure.pi fun _ ↦ μ))) :=
        mul_le_mul_of_nonneg_left
          (hsum_le.trans (mul_le_mul_of_nonneg_left hSi0_le (by positivity)))
          (by positivity)
    _ = ((3 : ℝ) ^ d * (15 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) *
          (hκ.κ₁ * lam ^ m * Real.exp (-lam) *
            ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α) /
            ((((m + 1).factorial : ℕ) : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
          ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
            (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) := by
        dsimp [K]
        rw [pow_succ', ← hnrpow]
        field_simp [hlam_ne, hz_ne, hfac_ne]

private lemma largeJumpCubeSeriesTerm_claim_all (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ (z : PhaseSpace d) {n : ℕ}, 2 ≤ n →
        let lam := (largeJumpMeasure1 α κ).real univ
        let μ := normalizedLargeJumpMeasure α κ
        largeJumpCubeSeriesTerm α κ z n ≤
          C₁ * (hκ.κ₁ * lam ^ (n - 1) * Real.exp (-lam) *
            (n : ℝ) ^ (1 + (d : ℝ) + α) / ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
            ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
              (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
  let C_small : ℝ := cZero d α * (15 : ℝ) ^ ((d : ℝ) + α)
  let C_large : ℝ := (3 : ℝ) ^ d * (15 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d
  let C₁ : ℝ := max C_small C_large
  have hc₀_pos := cZero_pos hd hα0
  have hvol_pos := unitBallVol_pos hd
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by dsimp [C_small]; positivity) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun {κ} hκ hκ₀ z {n} hn2 ↦ ?_⟩
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, hlam_le, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  have hint_nonneg : 0 ≤ ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
      (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦
      integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  by_cases hz14 : 14 ≤ ‖z‖
  · refine (largeJumpCubeSeriesTerm_claim_large hd hα0 hα2 hκ hκ₀ hz14 hn2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) (by positivity)) hint_nonneg
  · push Not at hz14
    have hn_pos : 0 < n := by omega
    have hn_fac : (1 : ℝ) ≤ (n : ℝ) ^ (1 + (d : ℝ) + α) :=
      Real.one_le_rpow (Nat.one_le_cast.2 hn_pos) (by positivity)
    have hz_fac : 1 ≤ (15 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α) := by
      rw [one_le_div (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _)]
      exact Real.rpow_le_rpow (by linarith [norm_nonneg z]) (by linarith) hda_pos.le
    have hlam_pow : lam ^ n = lam * lam ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    let S12 : Set ((Fin n → ℝ) × (Fin n → Ed)) :=
      {q | ∑ j, q.1 j • q.2 j ∈ Metric.closedBall (phasePos z) 1 ∧
        ∑ j, q.2 j ∈ Metric.closedBall (phaseVel z) 1}
    have hS12 : MeasurableSet S12 :=
      ((Finset.measurable_fun_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp measurable_fst).smul
          ((measurable_pi_apply j).comp measurable_snd)) isClosed_closedBall.measurableSet).inter
        ((Finset.measurable_fun_sum _ fun j _ ↦
          (measurable_pi_apply j).comp measurable_snd) isClosed_closedBall.measurableSet)
    let S0 : Set ((Fin n → ℝ) × (Fin n → Ed)) :=
      {q | (∑ j : Fin n, (q.1 j - q.1 ⟨0, hn_pos⟩) • q.2 j) ∈
        Metric.closedBall (transportShear (q.1 ⟨0, hn_pos⟩) z) 2}
    have hS0 : MeasurableSet S0 := measurableSet_e0Prod z hn_pos
    have hS0_eq : ∀ s : Fin n → ℝ, {y : Fin n → Ed | (s, y) ∈ S0} = e0CubeEvent z n s := fun s ↦ by
      ext y; simp [S0, e0CubeEvent_def, hn_pos]
    have hint_le : (∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
        ({y : Fin n → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)) ≤
        ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
      have hr_eq : (fun s : Fin n → ℝ ↦ ∫ y : Fin n → Ed,
          (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) =
          fun s : Fin n → ℝ ↦ ∫ y : Fin n → Ed,
            ({y : Fin n → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) := funext fun s ↦ by rw [hS0_eq s]
      rw [hr_eq]
      refine setIntegral_mono_on (integrableOn_integral_indicator_pi μ hS12)
        (integrableOn_integral_indicator_pi μ hS0) measurableSet_Icc fun s hs ↦ ?_
      refine integral_mono
        (integrable_indicator_pi μ (hS12.preimage (measurable_const.prodMk measurable_id)))
        (integrable_indicator_pi μ (hS0.preimage (measurable_const.prodMk measurable_id)))
        fun y ↦ ?_
      by_cases hy : (s, y) ∈ S12
      · have hy' : y ∈ {y' : Fin n → Ed | (s, y') ∈ S12} := hy
        have hy0 : y ∈ {y' : Fin n → Ed | (s, y') ∈ S0} := by
          rw [hS0_eq s]; exact mem_e0CubeEvent_of_mem_events hs hy.1 hy.2
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy0]
      · have hy' : y ∉ {y' : Fin n → Ed | (s, y') ∈ S12} := hy
        rw [Set.indicator_of_notMem hy']
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    rw [largeJumpCubeSeriesTerm_def]
    dsimp only
    calc (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
          ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
            ({y : Fin n → Ed | (s, y) ∈ S12}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ)
        ≤ (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
            ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
              (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ (C_small * (hκ.κ₁ * lam ^ (n - 1) * Real.exp (-lam) *
            (n : ℝ) ^ (1 + (d : ℝ) + α) / ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α)))) *
            ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
              (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) := by
          refine mul_le_mul_of_nonneg_right ?_ hint_nonneg
          rw [hlam_pow]
          have h1 : lam * lam ^ (n - 1) * Real.exp (-lam) * 1 * 1 ≤
              (cZero d α * hκ.κ₁) * lam ^ (n - 1) * Real.exp (-lam) *
                (n : ℝ) ^ (1 + (d : ℝ) + α) *
                ((15 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) := by gcongr
          have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n.factorial)
          refine (le_of_eq (by ring)).trans (h2.trans (le_of_eq ?_))
          dsimp [C_small]; ring
      _ ≤ C₁ * (hκ.κ₁ * lam ^ (n - 1) * Real.exp (-lam) *
            (n : ℝ) ^ (1 + (d : ℝ) + α) / ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
            ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
              (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C_small C_large) (by positivity)) hint_nonneg

private lemma exists_nonzero_coord_e0CubeEvent {m : ℕ} (hm : 1 ≤ m) {z : PhaseSpace d}
    {s : Fin (m + 1) → ℝ} (hu4 : 4 < ‖transportShear (s 0) z‖)
    {y : Fin (m + 1) → Ed} (hy : y ∈ e0CubeEvent z (m + 1) s) :
    ∃ i : Fin (m + 1), i ≠ 0 ∧
      2 * (‖transportShear (s 0) z‖ + 1) / (5 * ((m + 1 : ℕ) : ℝ)) ≤
        |s i - s 0| * ‖y i‖ := by
  by_contra! hlt
  have hmem : (∑ j : Fin (m + 1), (s j - s 0) • y j) ∈
      Metric.closedBall (transportShear (s 0) z) 2 := hy (Nat.succ_pos m)
  simp only [Metric.mem_closedBall, dist_eq_norm] at hmem
  let u := transportShear (s 0) z
  have hu_sub : 2 * (‖u‖ + 1) / 5 ≤ ‖u‖ - 2 := by dsimp [u] at *; linarith
  have hsum_erase : ∑ j : Fin (m + 1), (s j - s 0) • y j =
      ∑ j ∈ Finset.univ.erase 0, (s j - s 0) • y j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    simp
  have hnorm_le : ‖u‖ - 2 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), |s j - s 0| * ‖y j‖ := by
    calc ‖u‖ - 2
        ≤ ‖∑ j : Fin (m + 1), (s j - s 0) • y j‖ := by
            have htri : ‖u‖ ≤ ‖∑ j : Fin (m + 1), (s j - s 0) • y j‖ +
                ‖(∑ j : Fin (m + 1), (s j - s 0) • y j) - u‖ := by
              calc ‖u‖ = ‖(∑ j : Fin (m + 1), (s j - s 0) • y j) -
                    ((∑ j : Fin (m + 1), (s j - s 0) • y j) - u)‖ := by congr 1; abel
                _ ≤ _ := norm_sub_le _ _
            linarith
      _ = ‖∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (s j - s 0) • y j‖ := by rw [hsum_erase]
      _ ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖(s j - s 0) • y j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), |s j - s 0| * ‖y j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
  have hne : (Finset.univ.erase (0 : Fin (m + 1))).Nonempty := by
    refine ⟨⟨1, by omega⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
    simp [Fin.ext_iff]
  have hcard : ((Finset.univ.erase (0 : Fin (m + 1))).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    exact Nat.cast_le.2 (by omega)
  have hstrict : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), |s j - s 0| * ‖y j‖ <
      2 * (‖u‖ + 1) / 5 := by
    calc ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), |s j - s 0| * ‖y j‖
        < ∑ _j ∈ Finset.univ.erase (0 : Fin (m + 1)),
            2 * (‖u‖ + 1) / (5 * ((m + 1 : ℕ) : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ hlt j (Finset.mem_erase.1 hj).1
      _ = ((Finset.univ.erase (0 : Fin (m + 1))).card : ℝ) *
            (2 * (‖u‖ + 1) / (5 * ((m + 1 : ℕ) : ℝ))) := by simp
      _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * (‖u‖ + 1) / (5 * ((m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by dsimp [u]; positivity)
      _ = 2 * (‖u‖ + 1) / 5 := by
          have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm_ne]
  linarith

private lemma integral_e0CubeEvent_slice_coord_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    {m : ℕ} {z : PhaseSpace d} {s : Fin (m + 1) → ℝ}
    (hs : s ∈ Set.Icc (0 : Fin (m + 1) → ℝ) 1) (i : Fin (m + 1)) :
    let lam := (largeJumpMeasure1 α κ).real univ
    let μ := normalizedLargeJumpMeasure α κ
    let u := transportShear (s 0) z
    let D := 2 * (‖u‖ + 1) / (5 * ((m + 1 : ℕ) : ℝ))
    (∫ y : Fin (m + 1) → Ed,
      (e0CubeEvent z (m + 1) s ∩ {y | D ≤ |s i - s 0| * ‖y i‖}).indicator
        (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) ≤
      ((2 : ℝ) ^ d * (5 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) *
        ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) *
          (‖u‖ + 1) ^ (-((d : ℝ) + α))) := by
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let u := transportShear (s 0) z
  let D := 2 * (‖u‖ + 1) / (5 * ((m + 1 : ℕ) : ℝ))
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  have hvol_pos := unitBallVol_pos hd
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  have hu1_pos : 0 < ‖u‖ + 1 := by linarith [norm_nonneg u]
  have hD_pos : 0 < D := by dsimp [D]; positivity
  by_cases hsi : s i - s 0 = 0
  · have hemp : e0CubeEvent z (m + 1) s ∩ {y : Fin (m + 1) → Ed | D ≤ |s i - s 0| * ‖y i‖} = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ hle
      rw [hsi, abs_zero, zero_mul] at hle
      linarith
    rw [hemp, Set.indicator_empty, integral_zero]
    positivity
  · let c := s i - s 0
    have hc_abs_pos : 0 < |c| := abs_pos.2 hsi
    have hsi0 : 0 ≤ s i := hs.1 i
    have hsi1 : s i ≤ 1 := hs.2 i
    have hs00 : 0 ≤ s 0 := hs.1 0
    have hs01 : s 0 ≤ 1 := hs.2 0
    have hc_abs_le1 : |c| ≤ 1 := by
      dsimp [c]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) i
    let SF : Set (Fin (m + 1) → Ed) :=
      e0CubeEvent z (m + 1) s ∩ {y | D ≤ |c| * ‖y i‖}
    have hSF_meas : MeasurableSet SF :=
      (measurableSet_e0CubeEvent z (m + 1) s).inter
        (measurableSet_le measurable_const
          (measurable_const.mul (continuous_norm.measurable.comp (measurable_pi_apply i))))
    let F : (Fin (m + 1) → Ed) → ℝ := SF.indicator (fun _ ↦ (1 : ℝ))
    have hF_meas : Measurable F := measurable_const.indicator hSF_meas
    have hF_bdd : ∃ C : ℝ, ∀ y, |F y| ≤ C := ⟨1, fun y ↦ by
      dsimp [F]
      rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩
    let K : ℝ := ((2 : ℝ) ^ d * (5 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d) *
      ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) * (‖u‖ + 1) ^ (-((d : ℝ) + α)))
    change ∫ y : Fin (m + 1) → Ed, F y ∂(Measure.pi fun _ ↦ μ) ≤ K
    rw [integral_pi_split_coord μ i hF_meas hF_bdd]
    have hpt : ∀ y' : Fin m → Ed,
        (∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ) ≤ K := by
      intro y'
      rw [integral_normalizedLargeJumpMeasure_eq hd hα0 hα2 hκ]
      let a : Ed := ∑ k : Fin m, (s (i.succAbove k) - s 0) • y' k
      let B : Set Ed := {y₀ : Ed | c • y₀ + a ∈ Metric.closedBall u 2}
      have hB_eq : B = Metric.closedBall (c⁻¹ • (u - a)) (2 / |c|) :=
        preimage_smul_add_closedBall hsi a u 2
      let R := D / |c|
      have hR_pos : 0 < R := div_pos hD_pos hc_abs_pos
      let C₀ : ℝ := (hκ.κ₁ / lam) * R ^ (-((d : ℝ) + α))
      have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
      have hdom : ∀ y₀ : Ed,
          jumpProbDensity α κ lam y₀ * F (e.symm (y₀, y')) ≤
            C₀ * B.indicator (fun _ ↦ (1 : ℝ)) y₀ := by
        intro y₀
        by_cases hFy : e.symm (y₀, y') ∈ SF
        · have hsum_split : ∑ j : Fin (m + 1), (s j - s 0) • (e.symm (y₀, y')) j =
              c • y₀ + a := by
            rw [Fin.sum_univ_succAbove _ i]; simp [e, c, a]
          have hyB : y₀ ∈ B := by dsimp [B]; rw [← hsum_split]; exact hFy.1 (Nat.succ_pos m)
          have hyi : (e.symm (y₀, y')) i = y₀ := by simp [e]
          have hyR : R ≤ ‖y₀‖ := by
            dsimp [R]; rw [div_le_iff₀' hc_abs_pos]; simpa [hyi] using hFy.2
          have hF1 : F (e.symm (y₀, y')) = 1 := Set.indicator_of_mem hFy _
          rw [hF1, mul_one, Set.indicator_of_mem hyB, mul_one]
          have hrpow : ‖y₀‖ ^ (-((d : ℝ) + α)) ≤ R ^ (-((d : ℝ) + α)) :=
            Real.rpow_le_rpow_of_nonpos hR_pos hyR (by linarith)
          calc jumpProbDensity α κ lam y₀
              ≤ (hκ.κ₁ / lam) * ‖y₀‖ ^ (-((d : ℝ) + α)) := jumpProbDensity_le hκ hlam_pos y₀
            _ ≤ (hκ.κ₁ / lam) * R ^ (-((d : ℝ) + α)) :=
                mul_le_mul_of_nonneg_left hrpow (by positivity)
        · have hF0 : F (e.symm (y₀, y')) = 0 := Set.indicator_of_notMem hFy _
          rw [hF0, mul_zero]
          exact mul_nonneg hC₀_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y₀)
      have hint_B : Integrable (fun y₀ : Ed ↦ C₀ * B.indicator (fun _ ↦ (1 : ℝ)) y₀) volume := by
        rw [hB_eq]
        exact ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
          measurableSet_closedBall).const_mul C₀
      have hint_F : Integrable (fun y₀ : Ed ↦
          jumpProbDensity α κ lam y₀ * F (e.symm (y₀, y'))) volume := by
        have hmeas_Fy0 : Measurable fun y₀ : Ed ↦ F (e.symm (y₀, y')) :=
          hF_meas.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
        refine hint_B.mono'
          ((measurable_jumpProbDensity α hκ lam).mul hmeas_Fy0).aestronglyMeasurable
          (ae_of_all _ fun y₀ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jumpProbDensity_nonneg hκ hlam_pos y₀)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
        exact hdom y₀
      have hR_pow : R ^ (-((d : ℝ) + α)) * (2 / |c|) ^ d ≤
          (2 : ℝ) ^ d * (5 / 2 : ℝ) ^ ((d : ℝ) + α) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) *
            (‖u‖ + 1) ^ (-((d : ℝ) + α)) := by
        have hinv : R⁻¹ = (5 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * |c| * (‖u‖ + 1)⁻¹ := by
          dsimp [R, D]
          field_simp [hu1_pos.ne', hc_abs_pos.ne']
        have hrpow_R : R ^ (-((d : ℝ) + α)) =
            (5 / 2 : ℝ) ^ ((d : ℝ) + α) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) *
              |c| ^ ((d : ℝ) + α) * (‖u‖ + 1) ^ (-((d : ℝ) + α)) := by
          rw [Real.rpow_neg hR_pos.le, ← Real.inv_rpow hR_pos.le, hinv,
            Real.mul_rpow (by positivity) (inv_nonneg.2 hu1_pos.le),
            Real.mul_rpow (by positivity) hc_abs_pos.le,
            Real.mul_rpow (by norm_num) (by positivity),
            Real.inv_rpow hu1_pos.le, ← Real.rpow_neg hu1_pos.le]
        have hc_cancel : |c| ^ ((d : ℝ) + α) * (2 / |c|) ^ d = (2 : ℝ) ^ d * |c| ^ α := by
          rw [div_pow, Real.rpow_add hc_abs_pos, Real.rpow_natCast]
          have hcd_ne : |c| ^ d ≠ 0 := pow_ne_zero d hc_abs_pos.ne'
          field_simp [hcd_ne]
        have hc_alpha : |c| ^ α ≤ 1 := Real.rpow_le_one hc_abs_pos.le hc_abs_le1 hα0.le
        calc R ^ (-((d : ℝ) + α)) * (2 / |c|) ^ d
            = (5 / 2 : ℝ) ^ ((d : ℝ) + α) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) *
                (‖u‖ + 1) ^ (-((d : ℝ) + α)) * (|c| ^ ((d : ℝ) + α) * (2 / |c|) ^ d) := by
                  rw [hrpow_R]; ring
          _ = (2 : ℝ) ^ d * (5 / 2 : ℝ) ^ ((d : ℝ) + α) *
                ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) *
                (‖u‖ + 1) ^ (-((d : ℝ) + α)) * |c| ^ α := by rw [hc_cancel]; ring
          _ ≤ (2 : ℝ) ^ d * (5 / 2 : ℝ) ^ ((d : ℝ) + α) *
                ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) *
                (‖u‖ + 1) ^ (-((d : ℝ) + α)) * 1 :=
              mul_le_mul_of_nonneg_left hc_alpha (by positivity)
          _ = _ := mul_one _
      calc ∫ y₀ : Ed, jumpProbDensity α κ lam y₀ * F (e.symm (y₀, y'))
          ≤ ∫ y₀ : Ed, C₀ * B.indicator (fun _ ↦ (1 : ℝ)) y₀ := integral_mono hint_F hint_B hdom
        _ = (hκ.κ₁ / lam) * (R ^ (-((d : ℝ) + α)) * (2 / |c|) ^ d) * unitBallVol d := by
            rw [integral_const_mul, integral_indicator_smul_add_closedBall hsi a u (by norm_num)]
            dsimp [C₀]; ring
        _ ≤ (hκ.κ₁ / lam) * ((2 : ℝ) ^ d * (5 / 2 : ℝ) ^ ((d : ℝ) + α) *
              ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) * (‖u‖ + 1) ^ (-((d : ℝ) + α))) *
              unitBallVol d := by gcongr
        _ = K := by dsimp [K]; ring
    have hunc : Measurable fun p : Ed × (Fin m → Ed) ↦ F (e.symm p) :=
      hF_meas.comp e.symm.measurable
    have hint_lhs : Integrable (fun y' : Fin m → Ed ↦ ∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ)
        (Measure.pi fun _ ↦ μ) := by
      refine integrable_pi_of_bdd μ hunc.stronglyMeasurable.integral_prod_left.measurable
        ⟨1, fun y' ↦ ?_⟩
      rw [abs_of_nonneg (integral_nonneg fun _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      calc ∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ
          ≤ ∫ _ : Ed, (1 : ℝ) ∂μ :=
            integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (integrable_const 1)
              (ae_of_all _ fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
        _ = 1 := by simp
    calc ∫ y' : Fin m → Ed, (∫ y₀ : Ed, F (e.symm (y₀, y')) ∂μ) ∂(Measure.pi fun _ ↦ μ)
        ≤ ∫ _ : Fin m → Ed, K ∂(Measure.pi fun _ ↦ μ) :=
          integral_mono hint_lhs (integrable_const K) hpt
      _ = K := by simp

/-- **Step 2 inner `e0CubeEvent` integral bound** for $n \ge 2$. -/
theorem integral_e0CubeEvent_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ (z : PhaseSpace d) {n : ℕ}, 2 ≤ n →
        let lam := (largeJumpMeasure1 α κ).real univ
        let μ := normalizedLargeJumpMeasure α κ
        (∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          (e0CubeEvent z n s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) ≤
          C₂ * ((hκ.κ₁ / lam) * (n : ℝ) ^ (1 + (d : ℝ) + α)) *
            ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
  let C_small : ℝ := cZero d α * (5 : ℝ) ^ ((d : ℝ) + α)
  let C_large : ℝ := (2 : ℝ) ^ d * (5 / 2 : ℝ) ^ ((d : ℝ) + α) * unitBallVol d
  let C₂ : ℝ := max C_small C_large
  have hc₀_pos := cZero_pos hd hα0
  have hvol_pos := unitBallVol_pos hd
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by dsimp [C_small]; positivity) (le_max_left _ _)
  refine ⟨C₂, hC₂_pos, fun {κ} hκ hκ₀ z {n} hn2 ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  let μ := normalizedLargeJumpMeasure α κ
  let _ := isProbabilityMeasure_normalizedLargeJumpMeasure hd hα0 hα2 hκ
  obtain ⟨_, hlam_le, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  let S0 : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → Ed)) :=
    {q | (∑ j : Fin (m + 1), (q.1 j - q.1 0) • q.2 j) ∈
      Metric.closedBall (transportShear (q.1 0) z) 2}
  have hS0 : MeasurableSet S0 := measurableSet_e0Prod z (Nat.succ_pos m)
  have hS0_eq : ∀ s : Fin (m + 1) → ℝ,
      {y : Fin (m + 1) → Ed | (s, y) ∈ S0} = e0CubeEvent z (m + 1) s := fun s ↦ by
    ext y; simp [S0, e0CubeEvent_def, Nat.succ_pos m]
  have hpt : ∀ s ∈ Set.Icc (0 : Fin (m + 1) → ℝ) 1,
      (∫ y : Fin (m + 1) → Ed,
        (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) ≤
      C₂ * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
        (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)) := by
    intro s hs
    let u := transportShear (s 0) z
    by_cases hu4 : 4 < ‖u‖
    · let D := 2 * (‖u‖ + 1) / (5 * ((m + 1 : ℕ) : ℝ))
      let Ai : Fin (m + 1) → Set (Fin (m + 1) → Ed) := fun i ↦
        e0CubeEvent z (m + 1) s ∩ {y | D ≤ |s i - s 0| * ‖y i‖}
      have hAi_meas : ∀ i, MeasurableSet (Ai i) := fun i ↦
        (measurableSet_e0CubeEvent z (m + 1) s).inter
          (measurableSet_le measurable_const
            (measurable_const.mul (continuous_norm.measurable.comp (measurable_pi_apply i))))
      have hcover : ∀ y : Fin (m + 1) → Ed,
          (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ≤
          ∑ i : Fin (m + 1), (Ai i).indicator (fun _ ↦ (1 : ℝ)) y := by
        intro y
        by_cases hy : y ∈ e0CubeEvent z (m + 1) s
        · obtain ⟨i₀, _, hi₀⟩ := exists_nonzero_coord_e0CubeEvent hm hu4 hy
          have hyi : y ∈ Ai i₀ := ⟨hy, hi₀⟩
          rw [Set.indicator_of_mem hy]
          calc (1 : ℝ) = (Ai i₀).indicator (fun _ ↦ (1 : ℝ)) y := by rw [Set.indicator_of_mem hyi]
            _ ≤ ∑ i : Fin (m + 1), (Ai i).indicator (fun _ ↦ (1 : ℝ)) y :=
                Finset.single_le_sum
                  (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
                  (Finset.mem_univ i₀)
        · rw [Set.indicator_of_notMem hy]
          exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      have hnrpow : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) =
          ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α) := by
        rw [rpow_one_add_mul (by positivity)]
        congr 1; ring
      have hint_Ai : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          Integrable (fun y : Fin (m + 1) → Ed ↦ (Ai i).indicator (fun _ ↦ (1 : ℝ)) y)
            (Measure.pi fun _ ↦ μ) := fun i _ ↦ integrable_indicator_pi μ (hAi_meas i)
      calc (∫ y : Fin (m + 1) → Ed,
            (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ))
          ≤ ∫ y : Fin (m + 1) → Ed,
              ∑ i : Fin (m + 1), (Ai i).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
            integral_mono
              (integrable_indicator_pi μ (measurableSet_e0CubeEvent z (m + 1) s))
              (integrable_finsetSum Finset.univ hint_Ai) hcover
        _ = ∑ i : Fin (m + 1), ∫ y : Fin (m + 1) → Ed,
              (Ai i).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
            integral_finsetSum Finset.univ hint_Ai
        _ ≤ ∑ _i : Fin (m + 1),
              C_large * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α) *
                (‖u‖ + 1) ^ (-((d : ℝ) + α))) :=
            Finset.sum_le_sum fun i _ ↦
              integral_e0CubeEvent_slice_coord_le hd hα0 hα2 hκ hκ₀ hs i
        _ = C_large * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
              (‖u‖ + 1) ^ (-((d : ℝ) + α)) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [← hnrpow]; ring
        _ ≤ C₂ * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
              (‖u‖ + 1) ^ (-((d : ℝ) + α)) := by
            have hu_pos : 0 ≤ (‖u‖ + 1) ^ (-((d : ℝ) + α)) :=
              Real.rpow_nonneg (by linarith [norm_nonneg u]) _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) (by positivity)) hu_pos
    · push Not at hu4
      have hprob_le1 : (∫ y : Fin (m + 1) → Ed,
          (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) ≤ 1 := by
        calc (∫ y : Fin (m + 1) → Ed,
              (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ))
            ≤ ∫ _ : Fin (m + 1) → Ed, (1 : ℝ) ∂(Measure.pi fun _ ↦ μ) :=
              integral_mono_of_nonneg
                (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
                (integrable_const 1)
                (ae_of_all _ fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
          _ = 1 := by simp
      have h1_lam : 1 ≤ cZero d α * (hκ.κ₁ / lam) := by
        rw [← mul_div_assoc, one_le_div hlam_pos]; exact hlam_le
      have h1_n : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α) :=
        Real.one_le_rpow (Nat.one_le_cast.2 (Nat.succ_pos m)) (by positivity)
      have h1_u : 1 ≤ (5 : ℝ) ^ ((d : ℝ) + α) * (‖u‖ + 1) ^ (-((d : ℝ) + α)) := by
        rw [Real.rpow_neg (by linarith [norm_nonneg u]), ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos (by linarith [norm_nonneg u]) _)]
        exact Real.rpow_le_rpow (by linarith [norm_nonneg u]) (by dsimp [u] at hu4 ⊢; linarith)
          hda_pos.le
      calc (∫ y : Fin (m + 1) → Ed,
            (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ))
          ≤ 1 * 1 * 1 := by linarith
        _ ≤ (cZero d α * (hκ.κ₁ / lam)) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α) *
              ((5 : ℝ) ^ ((d : ℝ) + α) * (‖u‖ + 1) ^ (-((d : ℝ) + α))) := by gcongr
        _ = C_small * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
              (‖u‖ + 1) ^ (-((d : ℝ) + α)) := by dsimp [C_small]; ring
        _ ≤ C₂ * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
              (‖u‖ + 1) ^ (-((d : ℝ) + α)) := by
            have hu_pos : 0 ≤ (‖u‖ + 1) ^ (-((d : ℝ) + α)) :=
              Real.rpow_nonneg (by linarith [norm_nonneg u]) _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C_small C_large) (by positivity)) hu_pos
  have hg_cont : Continuous fun t : ℝ ↦ (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
    refine Continuous.rpow_const ?_ fun t ↦
      Or.inl (by linarith [norm_nonneg (transportShear t z)])
    exact ((continuous_const.sub (continuous_id.smul continuous_const)).norm).add continuous_const
  have hl_eq : (fun s : Fin (m + 1) → ℝ ↦ ∫ y : Fin (m + 1) → Ed,
      (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ)) =
      fun s : Fin (m + 1) → ℝ ↦ ∫ y : Fin (m + 1) → Ed,
        ({y : Fin (m + 1) → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ) := funext fun s ↦ by rw [hS0_eq s]
  have hint_rhs : IntegrableOn (fun s : Fin (m + 1) → ℝ ↦
      C₂ * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
        (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)))
      (Set.Icc (0 : Fin (m + 1) → ℝ) 1) :=
    ((hg_cont.comp (continuous_apply 0)).continuousOn.integrableOn_compact
      isCompact_Icc).const_mul _
  calc (∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ∫ y : Fin (m + 1) → Ed,
        (e0CubeEvent z (m + 1) s).indicator (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ))
      ≤ ∫ s in Set.Icc (0 : Fin (m + 1) → ℝ) 1,
          C₂ * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
            (‖transportShear (s 0) z‖ + 1) ^ (-((d : ℝ) + α)) := by
        rw [hl_eq]
        refine setIntegral_mono_on (integrableOn_integral_indicator_pi μ hS0) hint_rhs
          measurableSet_Icc fun s hs ↦ ?_
        change (∫ y : Fin (m + 1) → Ed,
            ({y : Fin (m + 1) → Ed | (s, y) ∈ S0}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ)) ≤ _
        rw [hS0_eq s]
        exact hpt s hs
    _ = C₂ * ((hκ.κ₁ / lam) * ((m + 1 : ℕ) : ℝ) ^ (1 + (d : ℝ) + α)) *
          ∫ t in (0 : ℝ)..1, (‖transportShear t z‖ + 1) ^ (-((d : ℝ) + α)) := by
        rw [integral_const_mul, setIntegral_Icc_coord_zero hg_cont]

/-- **Termwise Step 2 bound for $n \ge 2$**: $I_n(z)$ is bounded by
$C \frac{\kappa_1^2 \lambda^{n-2} e^{-\lambda} n^{2 + 2d + 2\alpha}}{n! (\|z\| + 1)^{d + \alpha}}
\int_0^1 (\|\Gamma_s z\| + 1)^{-(d + \alpha)} ds$. -/
theorem largeJumpCubeSeriesTerm_ge_two_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ (z : PhaseSpace d) {n : ℕ}, 2 ≤ n →
        let lam := (largeJumpMeasure1 α κ).real univ
        largeJumpCubeSeriesTerm α κ z n ≤
          C * (hκ.κ₁ ^ 2 * lam ^ (n - 2) * Real.exp (-lam) *
            (n : ℝ) ^ (2 + 2 * (d : ℝ) + 2 * α) /
            ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
            ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := largeJumpCubeSeriesTerm_claim_all hd hα0 hα2
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := integral_e0CubeEvent_le hd hα0 hα2
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun {κ} hκ hκ₀ z {n} hn2 ↦ ?_⟩
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  obtain ⟨_, _, hlam_pos, _⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlam_pow : lam ^ (n - 1) = lam * lam ^ (n - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    simp [pow_succ']
  have hn_rpow : (n : ℝ) ^ (1 + (d : ℝ) + α) * (n : ℝ) ^ (1 + (d : ℝ) + α) =
      (n : ℝ) ^ (2 + 2 * (d : ℝ) + 2 * α) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have h1 := hC₁ hκ hκ₀ z hn2
  have h2 := hC₂ hκ hκ₀ z hn2
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hz_ne : (‖z‖ + 1 : ℝ) ^ ((d : ℝ) + α) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _).ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos n).ne'
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  rw [hlam_pow]
  have hmain :
      C₁ * (hκ.κ₁ * (lam * lam ^ (n - 2)) * Real.exp (-lam) * (n : ℝ) ^ (1 + (d : ℝ) + α) /
        ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) *
        (C₂ * (hκ.κ₁ / lam * (n : ℝ) ^ (1 + (d : ℝ) + α))) =
      (C₁ * C₂) * (hκ.κ₁ ^ 2 * lam ^ (n - 2) * Real.exp (-lam) *
        ((n : ℝ) ^ (1 + (d : ℝ) + α) * (n : ℝ) ^ (1 + (d : ℝ) + α)) /
        ((n.factorial : ℝ) * (‖z‖ + 1) ^ ((d : ℝ) + α))) := by
    field_simp [hlam_ne, hz_ne, hfac_ne]
  rw [← mul_assoc, hmain, hn_rpow]

private lemma zero_term_le_profile_integral (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (hκ₀ : 1 ≤ hκ.κ₀)
    (z : PhaseSpace d) :
    let lam := (largeJumpMeasure1 α κ).real univ
    (phaseCube 1 z).indicator (fun _ ↦ Real.exp (-lam)) 0 ≤
      (9 : ℝ) ^ ((d : ℝ) + α) *
        (hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
        ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
  dsimp only
  let lam := (largeJumpMeasure1 α κ).real univ
  obtain ⟨_, _, hlam_pos, hκ₁_ge1⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  have hda_pos : 0 < (d : ℝ) + α := by positivity
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Real.rpow_nonneg (by linarith [norm_nonneg (transportShear s z)]) _
  by_cases h0 : (0 : PhaseSpace d) ∈ phaseCube 1 z
  · rw [Set.indicator_of_mem h0]
    have h0' : ‖phasePos z‖ ≤ 1 ∧ ‖phaseVel z‖ ≤ 1 := by
      simpa [mem_phaseCube] using h0
    have hz_le : ‖z‖ ≤ 2 := by
      have htri := norm_le_norm_phasePos_add_norm_phaseVel z
      linarith [h0'.1, h0'.2]
    have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hκ₁_pow : 1 ≤ hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) :=
      Real.one_le_rpow hκ₁_ge1 (by positivity)
    have hz_pow : 1 ≤ (3 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α) := by
      rw [one_le_div (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _)]
      exact Real.rpow_le_rpow (by linarith [norm_nonneg z]) (by linarith) hda_pos.le
    have hint_ge : (3 : ℝ) ^ (-((d : ℝ) + α)) ≤
        ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
      have hc : Continuous fun s : ℝ ↦ (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
        refine Continuous.rpow_const ?_ fun s ↦
          Or.inl (by linarith [norm_nonneg (transportShear s z)])
        exact ((continuous_const.sub (continuous_id.smul continuous_const)).norm).add
          continuous_const
      calc (3 : ℝ) ^ (-((d : ℝ) + α))
          = ∫ _s in (0 : ℝ)..1, (3 : ℝ) ^ (-((d : ℝ) + α)) := by simp
        _ ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
            refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
              (hc.intervalIntegrable 0 1) fun s hs ↦ ?_
            have hsh_le : ‖transportShear s z‖ + 1 ≤ 3 := by
              have htri : ‖transportShear s z‖ ≤ ‖phasePos z‖ + s * ‖phaseVel z‖ := by
                calc ‖phasePos z - s • phaseVel z‖
                    ≤ ‖phasePos z‖ + ‖s • phaseVel z‖ := norm_sub_le _ _
                  _ = ‖phasePos z‖ + s * ‖phaseVel z‖ := by
                        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
              have hmul : s * ‖phaseVel z‖ ≤ 1 * 1 :=
                mul_le_mul hs.2 h0'.2 (norm_nonneg _) zero_le_one
              linarith [h0'.1]
            exact Real.rpow_le_rpow_of_nonpos
              (by linarith [norm_nonneg (transportShear s z)]) hsh_le (by linarith)
    have h9 : (3 : ℝ) ^ ((d : ℝ) + α) * (3 : ℝ) ^ ((d : ℝ) + α) =
        (9 : ℝ) ^ ((d : ℝ) + α) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h3_inv : 1 ≤ (3 : ℝ) ^ ((d : ℝ) + α) *
        ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
      calc (1 : ℝ) = (3 : ℝ) ^ ((d : ℝ) + α) * (3 : ℝ) ^ (-((d : ℝ) + α)) := by
            rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        _ ≤ (3 : ℝ) ^ ((d : ℝ) + α) *
              ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) :=
            mul_le_mul_of_nonneg_left hint_ge (by positivity)
    calc Real.exp (-lam)
        ≤ 1 * 1 * 1 := by linarith
      _ ≤ hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) *
            ((3 : ℝ) ^ ((d : ℝ) + α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
            ((3 : ℝ) ^ ((d : ℝ) + α) *
              ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α))) := by
          gcongr
      _ = (9 : ℝ) ^ ((d : ℝ) + α) *
            (hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
            ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
          rw [← h9]; ring
  · rw [Set.indicator_of_notMem h0]
    exact mul_nonneg (by positivity) hint_nonneg

/-- **Sharper Step 2 upper bound on $\mathbb{P}(Z_1^{(1)} \in Q_1(z))$** with exponent
$\kappa_1^{2 + 2d + 2\alpha}$ (retaining both $\lambda$ cancellations in $I_n(z)$ for $n \ge 2$). -/
theorem prob_largeJump_mem_phaseCube_le_sharp (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
            {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} ≤
          C * (hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
            ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
  let γ : ℝ := 2 * (d : ℝ) + 2 * α
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hc₀_pos := cZero_pos hd hα0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := largeJumpCubeSeriesTerm_one_le hd hα0 hα2
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := largeJumpCubeSeriesTerm_ge_two_le hd hα0 hα2
  obtain ⟨C_sum, hC_sum_pos, hC_sum⟩ := tsum_nat_rpow_mul_pow_div_factorial_le hγ_pos.le hc₀_pos
  let C_ge2 : ℝ := C₂ * (2 * (3 : ℝ) ^ γ * (C_sum + (cZero d α) ^ (-γ)) * (cZero d α) ^ γ)
  let C_total : ℝ := (9 : ℝ) ^ ((d : ℝ) + α) + C₁ + C_ge2
  have hC_total_pos : 0 < C_total := by dsimp [C_total, C_ge2]; positivity
  refine ⟨C_total, hC_total_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  let _ := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  obtain ⟨hlam_ge, hlam_le, hlam_pos, hκ₁_ge1⟩ := largeJumpMass_bounds_of_one_le hd hα0 hα2 hκ hκ₀
  let lam := (largeJumpMeasure1 α κ).real univ
  rw [prob_kineticPath_compoundPoisson_mem_phaseCube (largeJumpMeasure1 α κ) hlam_pos 1 z]
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then (phaseCube 1 z).indicator (fun _ ↦ Real.exp (-lam)) 0
    else largeJumpCubeSeriesTerm α κ z n
  have hf_eq : (∑' n : ℕ,
      if n = 0 then (phaseCube 1 z).indicator (fun _ ↦ Real.exp (-lam)) 0
      else (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
        ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
          ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) 1 ∧
              ∑ j, y j ∈ Metric.closedBall (phaseVel z) 1}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ (ENNReal.ofReal lam⁻¹) • largeJumpMeasure1 α κ)) =
      ∑' n : ℕ, f n := by
    refine tsum_congr fun n ↦ ?_
    by_cases hn0 : n = 0
    · simp [f, hn0]
    · simp [f, hn0, largeJumpCubeSeriesTerm_def, normalizedLargeJumpMeasure_def, lam]
  rw [hf_eq]
  let I : ℝ := ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α))
  have hI_nonneg : 0 ≤ I :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Real.rpow_nonneg (by linarith [norm_nonneg (transportShear s z)]) _
  obtain ⟨hsum_γ, htsum_γ⟩ := hC_sum hlam_ge
  have hsum_exp : Summable fun m : ℕ ↦ lam ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial lam
  have hm2_le : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℝ) ^ (2 + γ) * lam ^ m / (((m + 2).factorial : ℕ) : ℝ) ≤
      (2 * (3 : ℝ) ^ γ) * ((m : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ) +
        lam ^ m / (m.factorial : ℝ)) := by
    intro m
    have hfac_eq : (((m + 2).factorial : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast; ring
    have hm2_rpow : ((m + 2 : ℕ) : ℝ) ^ (2 + γ) =
        ((m + 2 : ℕ) : ℝ) ^ (2 : ℕ) * ((m + 2 : ℕ) : ℝ) ^ γ := by
      rw [Real.rpow_add (by positivity), ← Real.rpow_natCast ((m + 2 : ℕ) : ℝ) 2]
      norm_num
    have hratio : ((m + 2 : ℕ) : ℝ) ^ (2 : ℕ) / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast; nlinarith
    have hpow_γ : ((m + 2 : ℕ) : ℝ) ^ γ ≤ (3 : ℝ) ^ γ * ((m : ℝ) ^ γ + 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [Nat.cast_ofNat, Nat.cast_zero, Real.zero_rpow hγ_pos.ne', zero_add, mul_one]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) hγ_pos.le
      · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
        have h3m : ((m + 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by push_cast; linarith
        calc ((m + 2 : ℕ) : ℝ) ^ γ
            ≤ (3 * (m : ℝ)) ^ γ := Real.rpow_le_rpow (by positivity) h3m hγ_pos.le
          _ = (3 : ℝ) ^ γ * (m : ℝ) ^ γ := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ (3 : ℝ) ^ γ * ((m : ℝ) ^ γ + 1) := by gcongr; linarith
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.2 (Nat.factorial_pos m)
    calc ((m + 2 : ℕ) : ℝ) ^ (2 + γ) * lam ^ m / (((m + 2).factorial : ℕ) : ℝ)
        = (((m + 2 : ℕ) : ℝ) ^ (2 : ℕ) / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) *
            (((m + 2 : ℕ) : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ)) := by
          rw [hm2_rpow, hfac_eq]
          field_simp [hfac_pos.ne', show ((m + 2 : ℕ) : ℝ) ≠ 0 by positivity,
            show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      _ ≤ 2 * (((3 : ℝ) ^ γ * ((m : ℝ) ^ γ + 1)) * lam ^ m / (m.factorial : ℝ)) := by gcongr
      _ = (2 * (3 : ℝ) ^ γ) * ((m : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ) +
            lam ^ m / (m.factorial : ℝ)) := by ring
  let pref : ℝ := C₂ * (hκ.κ₁ ^ 2 * Real.exp (-lam) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I
  have hpref_nn : 0 ≤ pref := by dsimp [pref]; positivity
  have hdom_m : ∀ m : ℕ, f (m + 2) ≤
      pref * ((2 * (3 : ℝ) ^ γ) * ((m : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ) +
        lam ^ m / (m.factorial : ℝ))) := by
    intro m
    have h2 := hC₂ hκ hκ₀ z (n := m + 2) (by omega)
    have heq_exp : 2 + 2 * (d : ℝ) + 2 * α = 2 + γ := by dsimp [γ]; ring
    dsimp [f]
    calc largeJumpCubeSeriesTerm α κ z (m + 2)
        ≤ pref * (((m + 2 : ℕ) : ℝ) ^ (2 + γ) * lam ^ m / (((m + 2).factorial : ℕ) : ℝ)) := by
          refine h2.trans (le_of_eq ?_)
          simp only [Nat.add_sub_cancel, heq_exp]
          dsimp [pref, I]; ring
      _ ≤ pref * ((2 * (3 : ℝ) ^ γ) * ((m : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ) +
            lam ^ m / (m.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (hm2_le m) hpref_nn
  have hsum_rhs : Summable fun m : ℕ ↦
      pref * ((2 * (3 : ℝ) ^ γ) * ((m : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ) +
        lam ^ m / (m.factorial : ℝ))) :=
    ((hsum_γ.add hsum_exp).mul_left (2 * (3 : ℝ) ^ γ)).mul_left pref
  have hsum_f_shift : Summable fun m : ℕ ↦ f (m + 2) :=
    Summable.of_nonneg_of_le (fun m ↦ largeJumpCubeSeriesTerm_nonneg α κ z (m + 2))
      hdom_m hsum_rhs
  have hsum_f : Summable f := (summable_nat_add_iff 2).1 hsum_f_shift
  rw [← hsum_f.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hf0 : f 0 ≤ (9 : ℝ) ^ ((d : ℝ) + α) *
      (hκ.κ₁ ^ (2 + γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I := by
    simpa [f, γ, I, add_assoc] using zero_term_le_profile_integral hd hα0 hα2 hκ hκ₀ z
  have hf1 : f 1 ≤ C₁ * (hκ.κ₁ ^ (2 + γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I := by
    dsimp [f]
    have h1 := hC₁ hκ hκ₀ z
    have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hκ₁_pow : hκ.κ₁ ^ 2 ≤ hκ.κ₁ ^ (2 + γ) := by
      rw [← Real.rpow_natCast hκ.κ₁ 2]
      exact Real.rpow_le_rpow_of_exponent_le hκ₁_ge1 (by push_cast; linarith)
    have hκ_exp : hκ.κ₁ ^ 2 * Real.exp (-lam) ≤ hκ.κ₁ ^ (2 + γ) := by
      calc hκ.κ₁ ^ 2 * Real.exp (-lam) ≤ hκ.κ₁ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = hκ.κ₁ ^ 2 := mul_one _
        _ ≤ hκ.κ₁ ^ (2 + γ) := hκ₁_pow
    refine h1.trans ?_
    dsimp [I]
    gcongr
  have hexp_eq : ∑' m : ℕ, lam ^ m / (m.factorial : ℝ) = Real.exp lam := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h1_le_lamγ : 1 ≤ (cZero d α) ^ (-γ) * lam ^ γ := by
    rw [Real.rpow_neg hc₀_pos.le, ← div_eq_inv_mul,
      one_le_div (Real.rpow_pos_of_pos hc₀_pos γ)]
    exact Real.rpow_le_rpow hc₀_pos.le hlam_ge hγ_pos.le
  have hlamγ_le : lam ^ γ ≤ (cZero d α) ^ γ * hκ.κ₁ ^ γ := by
    rw [← Real.mul_rpow hc₀_pos.le (by positivity)]
    exact Real.rpow_le_rpow hlam_pos.le hlam_le hγ_pos.le
  have hκ₁_prod : hκ.κ₁ ^ 2 * hκ.κ₁ ^ γ = hκ.κ₁ ^ (2 + γ) := by
    rw [← Real.rpow_natCast hκ.κ₁ 2, ← Real.rpow_add (by linarith)]; push_cast; rfl
  have htail : ∑' m : ℕ, f (m + 2) ≤
      C_ge2 * (hκ.κ₁ ^ (2 + γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I := by
    calc ∑' m : ℕ, f (m + 2)
        ≤ ∑' m : ℕ, pref * ((2 * (3 : ℝ) ^ γ) * ((m : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ) +
            lam ^ m / (m.factorial : ℝ))) := hsum_f_shift.tsum_le_tsum hdom_m hsum_rhs
      _ = pref * ((2 * (3 : ℝ) ^ γ) *
            ((∑' m : ℕ, (m : ℝ) ^ γ * lam ^ m / (m.factorial : ℝ)) + Real.exp lam)) := by
          rw [tsum_mul_left, tsum_mul_left, hsum_γ.tsum_add hsum_exp, hexp_eq]
      _ ≤ pref * ((2 * (3 : ℝ) ^ γ) *
            (C_sum * lam ^ γ * Real.exp lam +
              ((cZero d α) ^ (-γ) * lam ^ γ) * Real.exp lam)) := by
          have hexp_pos := Real.exp_pos lam
          have h2 : Real.exp lam ≤ ((cZero d α) ^ (-γ) * lam ^ γ) * Real.exp lam := by
            nlinarith [h1_le_lamγ]
          gcongr
      _ = C₂ * (2 * (3 : ℝ) ^ γ * (C_sum + (cZero d α) ^ (-γ))) *
            (hκ.κ₁ ^ 2 * lam ^ γ / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I *
            (Real.exp (-lam) * Real.exp lam) := by
          dsimp [pref]; ring
      _ = C₂ * (2 * (3 : ℝ) ^ γ * (C_sum + (cZero d α) ^ (-γ))) *
            (hκ.κ₁ ^ 2 * lam ^ γ / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ C₂ * (2 * (3 : ℝ) ^ γ * (C_sum + (cZero d α) ^ (-γ))) *
            (hκ.κ₁ ^ 2 * ((cZero d α) ^ γ * hκ.κ₁ ^ γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I := by
          gcongr
      _ = C_ge2 * (hκ.κ₁ ^ (2 + γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I := by
          dsimp [C_ge2]
          have hmul : hκ.κ₁ ^ 2 * ((cZero d α) ^ γ * hκ.κ₁ ^ γ) =
              (cZero d α) ^ γ * hκ.κ₁ ^ (2 + γ) := by rw [← hκ₁_prod]; ring
          rw [hmul]; ring
  have hexp_eq2 : 2 + γ = 2 + 2 * (d : ℝ) + 2 * α := by dsimp [γ]; ring
  calc f 0 + f 1 + ∑' m : ℕ, f (m + 2)
      ≤ (9 : ℝ) ^ ((d : ℝ) + α) * (hκ.κ₁ ^ (2 + γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I +
          C₁ * (hκ.κ₁ ^ (2 + γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I +
          C_ge2 * (hκ.κ₁ ^ (2 + γ) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I :=
        add_le_add (add_le_add hf0 hf1) htail
    _ = C_total * (hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) * I := by
        rw [← hexp_eq2]; dsimp [C_total]; ring

/-- **Lemma 2.3 Upper Bound** in integral form: under `(1.7)`
with $\kappa_0 \ge 1$, $\mathbb{P}(Z_1^{(1)} \in Q_1(z))$ is bounded by
$C_1 \frac{\kappa_1^{3 + 2d + 2\alpha}}{(\|z\| + 1)^{d + \alpha}}
\int_0^1 (\|\Gamma_s z\| + 1)^{-(d + \alpha)} ds$. -/
theorem prob_largeJump_mem_phaseCube_le (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
            {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} ≤
          C₁ * (hκ.κ₁ ^ (3 + 2 * (d : ℝ) + 2 * α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
            ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) := by
  obtain ⟨C, hC_pos, hC⟩ := prob_largeJump_mem_phaseCube_le_sharp hd hα0 hα2
  refine ⟨C, hC_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  have hκ₁_ge1 : 1 ≤ hκ.κ₁ := hκ₀.trans hκ.κ₀_le_κ₁
  have hpow : hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) ≤ hκ.κ₁ ^ (3 + 2 * (d : ℝ) + 2 * α) :=
    Real.rpow_le_rpow_of_exponent_le hκ₁_ge1 (by linarith)
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-((d : ℝ) + α)) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Real.rpow_nonneg (by linarith [norm_nonneg (transportShear s z)]) _
  exact (hC hκ hκ₀ z).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpow (by positivity)) hC_pos.le)
      hint_nn)

/-- **Profile form of the Lemma 2.3 upper bound** (combining `prob_largeJump_mem_phaseCube_le_sharp`
with Lemma 2.7 `integral_rpow_norm_transportShear_asymp`):
$\mathbb{P}(Z_1^{(1)} \in Q_1(z)) \le C \kappa_1^{2 + 2d + 2\alpha} \mathcal{N}_{d + \alpha}(z)$. -/
theorem prob_largeJump_mem_phaseCube_le_profile (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
            {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z} ≤
          C * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) * kineticKernelN ((d : ℝ) + α) z := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := prob_largeJump_mem_phaseCube_le_sharp hd hα0 hα2
  have hβ : 1 < (d : ℝ) + α := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    linarith
  obtain ⟨C₂, hC₂_ge1, hC₂⟩ := integral_rpow_norm_transportShear_asymp (d := d) hβ
  have hC₂_pos : 0 < C₂ := by linarith
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩
  have h1 := hC₁ hκ hκ₀ z
  have h2 := (hC₂ z).2
  have hz_pos : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
  have hN_eq : (1 / (‖z‖ + 1) ^ ((d : ℝ) + α)) * (shearFactor ((d : ℝ) + α) z / (‖z‖ + 1)) =
      kineticKernelN ((d : ℝ) + α) z := by
    rw [kineticKernelN_def, add_comm (1 : ℝ) ‖z‖, Real.rpow_neg hz_pos.le, inv_eq_one_div,
      ← rpow_one_add_mul hz_pos]
    have hne1 : (‖z‖ + 1) ^ ((d : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
    field_simp [hne1, hz_pos.ne']
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  calc (compoundPoissonLaw (largeJumpMeasure1 α κ)).real
          {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube 1 z}
      ≤ C₁ * (hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) / (‖z‖ + 1) ^ ((d : ℝ) + α)) *
          (C₂ * (shearFactor ((d : ℝ) + α) z / (‖z‖ + 1))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (C₁ * C₂) * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) *
          ((1 / (‖z‖ + 1) ^ ((d : ℝ) + α)) * (shearFactor ((d : ℝ) + α) z / (‖z‖ + 1))) := by
        ring
    _ = (C₁ * C₂) * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) * kineticKernelN ((d : ℝ) + α) z := by
        rw [hN_eq]

end Step2Upper

end Papers.arxiv_2410_18614
