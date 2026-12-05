module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Weighted cone-volume
   measures of pseudo-cones", arXiv:2407.05095v1, https://arxiv.org/abs/2407.05095v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05095.MainTheorem

/-!
# Concrete Non-Vacuity and Errata Witnesses on `EuclideanSpace ℝ (Fin 2)`

Concrete instantiations on `EuclideanSpace ℝ (Fin 2)` with the nonnegative quadrant
`nonnegQuadrantFinTwo` and the radial weight density `stdWeightDensityFinTwo` ($\Theta(y) =
\|y\|^{-3/2}$, $q = 3/2$):

- **Joint non-vacuity witness for Theorem 2 (`\label{T1.2}`)**:
  `exists_isCPseudoCone_weightedConeVolumeMeasure_eq_finTwo_witness` shows that the Dirac measure
  at `negDiagUnitFinTwo` is realized as the $\Theta$-weighted cone-volume measure of a genuine
  `nonnegQuadrantFinTwo`-pseudo-cone.
- **Sharpness / counterexample witness for Lemma 7 (`\label{L3.7}`)**:
  `not_tendsto_restrict_weightedConeVolumeMeasure_without_frontier_eq_zero_finTwo` exhibits a
  sequence $K_j \in ps(C)$ and a nonempty compact $\omega = \{u_0\} \subset \Omega_{C^\circ}$
  satisfying every literal hypothesis of Lemma 7 (`\label{L3.7}`) in
  `main.tex` (including
  $\nu_{K_0}^{-1}(\omega) \subset \mathrm{int}\, C^-(t)$ and
  $K_j \cap C^-(t) \to K_0 \cap C^-(t)$), for which weak convergence of
  $V_{K_j}^\Theta \llcorner \omega$ to $V_{K_0}^\Theta \llcorner \omega$ fails because
  $V_{K_0}^\Theta(\partial\omega) > 0$.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

attribute [local instance] Subtype.borelSpace

namespace Papers.arxiv_2407_05095

section EuclideanFinTwoWitnesses

/-- The standard radial weight density $\Theta(y) = \|y\|^{-3/2}$ on
`EuclideanSpace ℝ (Fin 2)` (for $n = 2$, $q = 3/2 \in (1, 2)$). -/
noncomputable def stdWeightDensityFinTwo (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖y‖ ^ (-(3 / 2 : ℝ))

/-- Definitional unfolding of `stdWeightDensityFinTwo`. -/
theorem stdWeightDensityFinTwo_def (y : EuclideanSpace ℝ (Fin 2)) :
    stdWeightDensityFinTwo y = ‖y‖ ^ (-(3 / 2 : ℝ)) := rfl

/-- `stdWeightDensityFinTwo` is a valid weight density of degree `-3/2` on
`nonnegQuadrantFinTwo`. -/
theorem isWeightDensity_stdWeightDensityFinTwo :
    IsWeightDensity nonnegQuadrantFinTwo (3 / 2) stdWeightDensityFinTwo := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    simp [finrank_euclideanSpace]
  refine ⟨⟨by linarith, by linarith⟩,
    fun y hy ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr hy.2) _,
    ?_, fun y hy c hc ↦ ?_⟩
  · refine ContinuousOn.rpow_const continuous_norm.continuousOn fun y hy ↦ Or.inl ?_
    exact norm_ne_zero_iff.mpr hy.2
  · dsimp [stdWeightDensityFinTwo]
    rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg y)]

/-- Joint non-vacuity witness for Theorem 2 (`\label{T1.2}`): on `EuclideanSpace ℝ (Fin 2)`
with $C = \mathbb{R}_{\ge 0}^2$ and $\Theta(y) = \|y\|^{-3/2}$, the Dirac measure at
`negDiagUnitFinTwo` is realized as the $\Theta$-weighted cone-volume measure of a genuine
`nonnegQuadrantFinTwo`-pseudo-cone. -/
theorem exists_isCPseudoCone_weightedConeVolumeMeasure_eq_finTwo_witness :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCPseudoCone nonnegQuadrantFinTwo K ∧
        weightedConeVolumeMeasure nonnegQuadrantFinTwo K stdWeightDensityFinTwo =
          Measure.dirac ⟨negDiagUnitFinTwo, mem_omegaDualCone_negDiagUnitFinTwo⟩ := by
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp [finrank_euclideanSpace]
  exact (exists_isCPseudoCone_weightedConeVolumeMeasure_eq_iff hfin
    salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
    isWeightDensity_stdWeightDensityFinTwo _).mpr inferInstance

/-- **Counterexample to Lemma 7 (`\label{L3.7}`) without $V_{K_0}^\Theta(\partial\omega) = 0$**:
on `EuclideanSpace ℝ (Fin 2)` with $C = \mathbb{R}_{\ge 0}^2$ and $\Theta(y) = \|y\|^{-3/2}$,
taking $\omega = \{u_0\}$ with $u_0 = (-1/\sqrt{2}, -1/\sqrt{2}) \in \Omega_{C^\circ}$,
$K_0 = \mathrm{diagWulffFinTwo}$, and $K_j = \mathrm{coneWulffShape}(C, \{u_j\}, 1)$
with $u_j \to u_0$ ($u_j \ne u_0$) satisfies every literal hypothesis of Lemma 7 (`\label{L3.7}`)
in `main.tex` (including
$\nu_{K_0}^{-1}(\omega) \subset \mathrm{int}\, C^-(t)$ and
$K_j \cap C^-(t) \to K_0 \cap C^-(t)$), yet $V_{K_j}^\Theta \llcorner \omega = 0$ for all $j$
while $V_{K_0}^\Theta \llcorner \omega \ne 0$, so weak convergence fails when
$V_{K_0}^\Theta(\partial\omega) > 0$. -/
theorem not_tendsto_restrict_weightedConeVolumeMeasure_without_frontier_eq_zero_finTwo :
    let u₀ : omegaDualCone nonnegQuadrantFinTwo :=
      ⟨negDiagUnitFinTwo, mem_omegaDualCone_negDiagUnitFinTwo⟩
    let ω : Set (omegaDualCone nonnegQuadrantFinTwo) := {u₀}
    let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := diagWulffFinTwo
    let v_ax : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    ∃ (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (t : ℝ)
      (_ht : 0 < t)
      (hKseq : ∀ j, IsCPseudoCone nonnegQuadrantFinTwo (Kseq j))
      (hK₀ : IsCPseudoCone nonnegQuadrantFinTwo K₀),
      nuPreimage nonnegQuadrantFinTwo K₀ (coeDualSet nonnegQuadrantFinTwo ω) ⊆
        interior (coneCap nonnegQuadrantFinTwo v_ax t) ∧
      (∀ j, (Kseq j ∩ coneCap nonnegQuadrantFinTwo v_ax t).Nonempty) ∧
      (K₀ ∩ coneCap nonnegQuadrantFinTwo v_ax t).Nonempty ∧
      Tendsto
        (fun j ↦ hausdorffDist
          (Kseq j ∩ coneCap nonnegQuadrantFinTwo v_ax t)
          (K₀ ∩ coneCap nonnegQuadrantFinTwo v_ax t))
        atTop (nhds 0) ∧
      ¬ Tendsto
        (fun j ↦ mkFiniteMeasure'
          ((weightedConeVolumeMeasure nonnegQuadrantFinTwo (Kseq j)
            stdWeightDensityFinTwo).restrict ω)
          (have := isFiniteMeasure_weightedConeVolumeMeasure
            salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
            (hKseq j) isWeightDensity_stdWeightDensityFinTwo
           isFiniteMeasureRestrict _ _))
        atTop
        (nhds (mkFiniteMeasure'
          ((weightedConeVolumeMeasure nonnegQuadrantFinTwo K₀
            stdWeightDensityFinTwo).restrict ω)
          (have := isFiniteMeasure_weightedConeVolumeMeasure
            salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
            hK₀ isWeightDensity_stdWeightDensityFinTwo
           isFiniteMeasureRestrict _ _))) := by
  intro u₀ ω K₀ v_ax
  have hC_ne : ∃ p ∈ nonnegQuadrantFinTwo, p ≠ 0 := by
    refine ⟨v_ax, ⟨by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩, fun h0 ↦ ?_⟩
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    change (1 : ℝ) = 0 at h; norm_num at h
  have hv_ax_dual : -v_ax ∈ interior (polarCone nonnegQuadrantFinTwo : Set _) := by
    rw [interior_polarCone_iff]
    intro y hy hy0
    rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    have h0 : (-v_ax) 0 = -1 := rfl
    have h1 : (-v_ax) 1 = -1 := rfl
    rw [h0, h1]
    rcases eq_or_lt_of_le hy.1 with hy0' | hy0'
    · rcases eq_or_lt_of_le hy.2 with hy1' | hy1'
      · exfalso; apply hy0; ext i; fin_cases i
        · exact hy0'.symm
        · exact hy1'.symm
      · linarith
    · linarith [hy.2]
  let w_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(1 + 1 / ((j : ℝ) + 2)), -1]
  have hw_ne : ∀ j, w_seq j ≠ 0 := fun j h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    change (-1 : ℝ) = 0 at h; norm_num at h
  let u_seq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun j ↦
    ⟨‖w_seq j‖⁻¹ • w_seq j, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne j))]⟩
  have hu_om : ∀ j, u_seq j ∈ omegaDualCone nonnegQuadrantFinTwo := by
    intro j
    rw [mem_omegaDualCone, interior_polarCone_iff]
    intro y hy hy0
    rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_two]
    have hw0_eq : w_seq j 0 = -(1 + 1 / ((j : ℝ) + 2)) := rfl
    have hw1_eq : w_seq j 1 = -1 := rfl
    have hpos_sum : 0 < (1 + 1 / ((j : ℝ) + 2)) * y 0 + 1 * y 1 := by
      have h1 : 0 < 1 + 1 / ((j : ℝ) + 2) := by positivity
      rcases eq_or_lt_of_le hy.1 with h0 | h0
      · rcases eq_or_lt_of_le hy.2 with h1' | h1'
        · exfalso; apply hy0; ext i; fin_cases i
          · exact h0.symm
          · exact h1'.symm
        · nlinarith [hy.1]
      · nlinarith [hy.2]
    have hnorm_pos : 0 < ‖w_seq j‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hw_ne j))
    change (‖w_seq j‖⁻¹ * w_seq j 0) * y 0 + (‖w_seq j‖⁻¹ * w_seq j 1) * y 1 < 0
    rw [hw0_eq, hw1_eq]
    nlinarith
  have hu_ne : ∀ j, u_seq j ≠ negDiagUnitFinTwo := by
    intro j heq
    have h0 := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1 0) heq
    have h1 := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1 1) heq
    have hd0 : negDiagUnitFinTwo.1 0 = -(Real.sqrt 2)⁻¹ := rfl
    have hd1 : negDiagUnitFinTwo.1 1 = -(Real.sqrt 2)⁻¹ := rfl
    rw [hd0] at h0; rw [hd1] at h1
    change ‖w_seq j‖⁻¹ * (-(1 + 1 / ((j : ℝ) + 2))) = -(Real.sqrt 2)⁻¹ at h0
    change ‖w_seq j‖⁻¹ * (-1) = -(Real.sqrt 2)⁻¹ at h1
    have hnorm_pos : 0 < ‖w_seq j‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hw_ne j))
    have hpos_j : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    have hlt : ‖w_seq j‖⁻¹ * (-(1 + 1 / ((j : ℝ) + 2))) < ‖w_seq j‖⁻¹ * (-1) :=
      mul_lt_mul_of_pos_left (by linarith) hnorm_pos
    linarith
  let w_lim : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, -1]
  have hw_tendsto : Tendsto w_seq atTop (nhds w_lim) := by
    let f_pi : ℕ → Fin 2 → ℝ := fun j ↦ ![-(1 + 1 / ((j : ℝ) + 2)), -1]
    let f_lim : Fin 2 → ℝ := ![-1, -1]
    have hpi : Tendsto f_pi atTop (nhds f_lim) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · have h1 : Tendsto (fun j : ℕ ↦ -(1 + 1 / ((j : ℝ) + 2))) atTop (nhds (-(1 + 0))) := by
          refine Tendsto.neg (tendsto_const_nhds.add ?_)
          have hcomp : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hcomp
        have h1' : Tendsto (fun j : ℕ ↦ -(1 + 1 / ((j : ℝ) + 2))) atTop (nhds (-1)) := by
          rw [add_zero] at h1
          exact h1
        exact h1'
      · simp [f_pi, f_lim]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto f_lim).comp hpi
  have hw_lim_norm : ‖w_lim‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change Real.sqrt ((-1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) = Real.sqrt 2
    norm_num
  have hu_tendsto : Tendsto u_seq atTop (nhds negDiagUnitFinTwo) := by
    rw [tendsto_subtype_rng]
    have hcont : Tendsto (fun j ↦ ‖w_seq j‖⁻¹ • w_seq j) atTop (nhds (‖w_lim‖⁻¹ • w_lim)) :=
      (hw_tendsto.norm.inv₀
        (by rw [hw_lim_norm]; exact (Real.sqrt_pos.mpr (by norm_num)).ne')).smul hw_tendsto
    have hlim_eq : ‖w_lim‖⁻¹ • w_lim = negDiagUnitFinTwo.1 := by
      ext i; fin_cases i
      · change (‖w_lim‖⁻¹ * (-1 : ℝ)) = -(Real.sqrt 2)⁻¹
        rw [hw_lim_norm]; ring
      · change (‖w_lim‖⁻¹ * (-1 : ℝ)) = -(Real.sqrt 2)⁻¹
        rw [hw_lim_norm]; ring
    rwa [hlim_eq] at hcont
  let Kseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    coneWulffShape nonnegQuadrantFinTwo {u_seq j} (fun _ ↦ 1)
  have hKseq_det : ∀ j, IsCDetermined nonnegQuadrantFinTwo {u_seq j} (Kseq j) := fun j ↦
    isCDetermined_coneWulffShape hC_ne (Set.singleton_nonempty _) isCompact_singleton
      (Set.singleton_subset_iff.mpr (hu_om j)) continuousOn_const (fun _ _ ↦ zero_lt_one)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2_le : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num)).trans_eq hsqrt4
  have hinv2 : (2 : ℝ)⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsq2_le
  have hKseq_tendsto : TendstoPseudoCone nonnegQuadrantFinTwo v_ax Kseq K₀ := by
    refine ⟨4, by norm_num, fun j ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · let z : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 0]
      refine ⟨z, ?_, ⟨by change (0 : ℝ) ≤ 3; norm_num, by change (0 : ℝ) ≤ 0; norm_num⟩, ?_⟩
      · rw [mem_coneWulffShape]
        refine ⟨⟨by change (0 : ℝ) ≤ 3; norm_num, by change (0 : ℝ) ≤ 0; norm_num⟩, ?_⟩
        intro u hu
        rw [Set.mem_singleton_iff.mp hu, PiLp.inner_apply, Fin.sum_univ_two]
        have hw0_eq : w_seq j 0 = -(1 + 1 / ((j : ℝ) + 2)) := rfl
        have hw1_eq : w_seq j 1 = -1 := rfl
        have hz0 : z 0 = 3 := rfl; have hz1 : z 1 = 0 := rfl
        have hnorm_le : ‖w_seq j‖ ≤ 3 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          rw [hw0_eq, hw1_eq]
          have h1 : (-(1 + 1 / ((j : ℝ) + 2))) ^ 2 + (-1 : ℝ) ^ 2 ≤ 9 := by
            set r : ℝ := 1 / ((j : ℝ) + 2)
            have hr0 : 0 ≤ r := by dsimp [r]; positivity
            have hr1 : r ≤ 1 := by
              dsimp [r]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
            nlinarith
          exact (Real.sqrt_le_sqrt h1).trans_eq hsqrt9
        have hinv_ge : (3 : ℝ)⁻¹ ≤ ‖w_seq j‖⁻¹ :=
          inv_anti₀ (norm_pos_iff.mpr (hw_ne j)) hnorm_le
        change (‖w_seq j‖⁻¹ * w_seq j 0) * z 0 + (‖w_seq j‖⁻¹ * w_seq j 1) * z 1 ≤ -1
        rw [hw0_eq, hw1_eq, hz0, hz1]
        have hpos_j : 0 < 1 / ((j : ℝ) + 2) := by positivity
        nlinarith
      · rw [PiLp.inner_apply, Fin.sum_univ_two]
        have hz0 : z 0 = 3 := rfl; have hz1 : z 1 = 0 := rfl
        have hv0 : v_ax 0 = 1 := rfl; have hv1 : v_ax 1 = 1 := rfl
        change v_ax 0 * z 0 + v_ax 1 * z 1 ≤ 4
        rw [hv0, hv1, hz0, hz1]; norm_num
    · let z : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
      refine ⟨z, ?_, ⟨by change (0 : ℝ) ≤ 2; norm_num, by change (0 : ℝ) ≤ 0; norm_num⟩, ?_⟩
      · dsimp only [K₀]
        rw [diagWulffFinTwo_def, mem_coneWulffShape]
        refine ⟨⟨by change (0 : ℝ) ≤ 2; norm_num, by change (0 : ℝ) ≤ 0; norm_num⟩, ?_⟩
        intro u hu
        rw [Set.mem_singleton_iff.mp hu, PiLp.inner_apply, Fin.sum_univ_two]
        have hd0 : negDiagUnitFinTwo.1 0 = -(Real.sqrt 2)⁻¹ := rfl
        have hd1 : negDiagUnitFinTwo.1 1 = -(Real.sqrt 2)⁻¹ := rfl
        have hz0 : z 0 = 2 := rfl; have hz1 : z 1 = 0 := rfl
        change negDiagUnitFinTwo.1 0 * z 0 + negDiagUnitFinTwo.1 1 * z 1 ≤ -1
        rw [hd0, hd1, hz0, hz1]
        linarith
      · rw [PiLp.inner_apply, Fin.sum_univ_two]
        have hz0 : z 0 = 2 := rfl; have hz1 : z 1 = 0 := rfl
        have hv0 : v_ax 0 = 1 := rfl; have hv1 : v_ax 1 = 1 := rfl
        change v_ax 0 * z 0 + v_ax 1 * z 1 ≤ 4
        rw [hv0, hv1, hz0, hz1]; norm_num
    · rw [Metric.tendsto_nhds]
      intro ε hε
      set δ : ℝ := min (min (ε / (4 * (t + 1) ^ 2)) (1 / (4 * (t + 1)))) (1 / 4)
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hu_tendsto) δ (by positivity))
      refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
      have hdu : ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ < δ := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hN j hj
      have hdu_lt1 : ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ < ε / (4 * (t + 1) ^ 2) :=
        lt_of_lt_of_le hdu ((min_le_left _ _).trans (min_le_left _ _))
      have hdu_lt2 : ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ < 1 / (4 * (t + 1)) :=
        lt_of_lt_of_le hdu ((min_le_left _ _).trans (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
      have hnorm_cap : ∀ z ∈ coneCap nonnegQuadrantFinTwo v_ax t, ‖z‖ ≤ t := by
        intro z hz
        have hsum : z 0 + z 1 ≤ t := by
          have hv := hz.2
          rw [PiLp.inner_apply, Fin.sum_univ_two] at hv
          change (1 : ℝ) * z 0 + 1 * z 1 ≤ t at hv; linarith
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hz.1.1, abs_of_nonneg hz.1.2]
        calc Real.sqrt (z 0 ^ 2 + z 1 ^ 2) ≤ Real.sqrt (t ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [hz.1.1, hz.1.2])
          _ = t := Real.sqrt_sq (by linarith)
      refine (hausdorffDist_le_of_mem_dist
        (half_pos hε).le (fun x hx ↦ ?_) (fun y hy ↦ ?_)).trans_lt (half_lt_self hε)
      · by_cases hxv : 3 ≤ ⟪x, v_ax⟫
        · refine ⟨x, ⟨?_, hx.2⟩, by simp [(half_pos hε).le]⟩
          dsimp only [K₀]
          rw [diagWulffFinTwo_def, mem_coneWulffShape]
          refine ⟨hx.2.1, ?_⟩
          intro u hu
          rw [Set.mem_singleton_iff.mp hu, PiLp.inner_apply, Fin.sum_univ_two]
          rw [PiLp.inner_apply, Fin.sum_univ_two] at hxv
          change (1 : ℝ) * x 0 + 1 * x 1 ≥ 3 at hxv
          change -(Real.sqrt 2)⁻¹ * x 0 + -(Real.sqrt 2)⁻¹ * x 1 ≤ -1
          nlinarith [hx.2.1.1, hx.2.1.2, hinv2]
        · push Not at hxv
          have hx_norm := hnorm_cap x hx.2
          have hxu_j : ⟪x, (u_seq j).1⟫ ≤ -1 :=
            (mem_coneWulffShape.mp hx.1).2 (u_seq j) (Set.mem_singleton _)
          have hdiff : |⟪x, negDiagUnitFinTwo.1⟫ - ⟪x, (u_seq j).1⟫| ≤
              ‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ := by
            rw [← inner_sub_right]
            exact (abs_real_inner_le_norm x _).trans_eq (by rw [norm_sub_rev])
          have herr_quarter : ‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ ≤ 1 / 4 := by
            calc ‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ ≤ t * (1 / (4 * (t + 1))) :=
                  mul_le_mul hx_norm hdu_lt2.le (norm_nonneg _) (by linarith)
              _ ≤ (t + 1) * (1 / (4 * (t + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 1 / 4 := by field_simp [(by linarith : 0 < t + 1).ne']
          have hneg_ge : 3 / 4 ≤ -⟪x, negDiagUnitFinTwo.1⟫ := by linarith [(abs_le.mp hdiff).2]
          let α : ℝ := max 1 ((-⟪x, negDiagUnitFinTwo.1⟫)⁻¹)
          have hα_ge1 : 1 ≤ α := le_max_left _ _
          have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
          have hα_le43 : α ≤ 4 / 3 := max_le (by norm_num) (by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
          have hα_le_eps : α ≤ 1 + ε / (2 * (t + 1)) := by
            refine max_le (by linarith [div_pos hε (by linarith : 0 < 2 * (t + 1))]) ?_
            have hinv_le : (-⟪x, negDiagUnitFinTwo.1⟫)⁻¹ ≤
                (1 - ‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖)⁻¹ :=
              inv_anti₀ (by linarith) (by linarith [(abs_le.mp hdiff).2])
            have h1 : (1 - ‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖)⁻¹ ≤
                1 + 2 * (‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖) := by
              rw [inv_le_iff_one_le_mul₀ (by linarith)]
              have he_nn : 0 ≤ ‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ := by positivity
              nlinarith [he_nn, herr_quarter]
            have h2 : 2 * (‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖) ≤ ε / (2 * (t + 1)) := by
              have ht1 : t + 1 ≠ 0 := by linarith
              calc 2 * (‖x‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖) ≤
                    2 * (t * (ε / (4 * (t + 1) ^ 2))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hx_norm hdu_lt1.le (norm_nonneg _) (by linarith)) zero_le_two
                _ ≤ 2 * ((t + 1) * (ε / (4 * (t + 1) ^ 2))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) zero_le_two
                _ = ε / (2 * (t + 1)) := by field_simp [ht1]; ring
            linarith
          refine ⟨α • x, ⟨?_, nonnegQuadrantFinTwo.smul_mem hx.2.1 hα_pos.le, ?_⟩, ?_⟩
          · dsimp only [K₀]
            rw [diagWulffFinTwo_def, mem_coneWulffShape]
            refine ⟨nonnegQuadrantFinTwo.smul_mem hx.2.1 hα_pos.le, ?_⟩
            intro u hu
            rw [Set.mem_singleton_iff.mp hu, real_inner_smul_left]
            have hle : (-⟪x, negDiagUnitFinTwo.1⟫)⁻¹ ≤ α := le_max_right _ _
            have hmul := mul_le_mul_of_nonneg_right hle
              (by linarith : 0 ≤ -⟪x, negDiagUnitFinTwo.1⟫)
            rw [inv_mul_cancel₀ (by linarith)] at hmul
            linarith
          · rw [real_inner_smul_left]
            have hxv0 : 0 ≤ ⟪x, v_ax⟫ := by
              rw [PiLp.inner_apply, Fin.sum_univ_two]
              have hv0 : v_ax 0 = 1 := rfl; have hv1 : v_ax 1 = 1 := rfl
              change v_ax 0 * x 0 + v_ax 1 * x 1 ≥ 0
              rw [hv0, hv1]; linarith [hx.2.1.1, hx.2.1.2]
            nlinarith
          · rw [dist_eq_norm]
            have hsub : x - α • x = (-(α - 1)) • x := by module
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
            calc (α - 1) * ‖x‖ ≤ (ε / (2 * (t + 1))) * t :=
                  mul_le_mul (by linarith) hx_norm (norm_nonneg _) (by positivity)
              _ ≤ (ε / (2 * (t + 1))) * (t + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = ε / 2 := by field_simp [(by linarith : 0 < t + 1).ne']
      · by_cases hyv : 3 ≤ ⟪y, v_ax⟫
        · have hy_norm := hnorm_cap y hy.2
          have hdiff : |⟪y, (u_seq j).1⟫ - ⟪y, negDiagUnitFinTwo.1⟫| ≤
              ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ := by
            rw [← inner_sub_right]
            exact abs_real_inner_le_norm y ((u_seq j).1 - negDiagUnitFinTwo.1)
          have herr_quarter : ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ ≤ 1 / 4 := by
            calc ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ ≤ t * (1 / (4 * (t + 1))) :=
                  mul_le_mul hy_norm hdu_lt2.le (norm_nonneg _) (by linarith)
              _ ≤ (t + 1) * (1 / (4 * (t + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 1 / 4 := by field_simp [(by linarith : 0 < t + 1).ne']
          refine ⟨y, ⟨?_, hy.2⟩, by simp [(half_pos hε).le]⟩
          rw [mem_coneWulffShape]
          refine ⟨hy.2.1, ?_⟩
          intro u hu
          rw [Set.mem_singleton_iff.mp hu]
          rw [PiLp.inner_apply, Fin.sum_univ_two] at hyv
          change (1 : ℝ) * y 0 + 1 * y 1 ≥ 3 at hyv
          have hyu0 : ⟪y, negDiagUnitFinTwo.1⟫ ≤ -3 * (2 : ℝ)⁻¹ := by
            rw [PiLp.inner_apply, Fin.sum_univ_two]
            change -(Real.sqrt 2)⁻¹ * y 0 + -(Real.sqrt 2)⁻¹ * y 1 ≤ -3 * (2 : ℝ)⁻¹
            nlinarith [hy.2.1.1, hy.2.1.2, hinv2]
          linarith [(abs_le.mp hdiff).2]
        · push Not at hyv
          have hy_norm := hnorm_cap y hy.2
          have hyK₀ : y ∈ diagWulffFinTwo := hy.1
          have hyu0 : ⟪y, negDiagUnitFinTwo.1⟫ ≤ -1 :=
            (mem_coneWulffShape.mp (diagWulffFinTwo_def ▸ hyK₀)).2
              negDiagUnitFinTwo (Set.mem_singleton _)
          have hdiff : |⟪y, (u_seq j).1⟫ - ⟪y, negDiagUnitFinTwo.1⟫| ≤
              ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ := by
            rw [← inner_sub_right]
            exact abs_real_inner_le_norm y ((u_seq j).1 - negDiagUnitFinTwo.1)
          have herr_quarter : ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ ≤ 1 / 4 := by
            calc ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ ≤ t * (1 / (4 * (t + 1))) :=
                  mul_le_mul hy_norm hdu_lt2.le (norm_nonneg _) (by linarith)
              _ ≤ (t + 1) * (1 / (4 * (t + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 1 / 4 := by field_simp [(by linarith : 0 < t + 1).ne']
          have hneg_ge : 3 / 4 ≤ -⟪y, (u_seq j).1⟫ := by linarith [(abs_le.mp hdiff).2]
          let β : ℝ := max 1 ((-⟪y, (u_seq j).1⟫)⁻¹)
          have hβ_ge1 : 1 ≤ β := le_max_left _ _
          have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
          have hβ_le43 : β ≤ 4 / 3 := max_le (by norm_num) (by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
          have hβ_le_eps : β ≤ 1 + ε / (2 * (t + 1)) := by
            refine max_le (by linarith [div_pos hε (by linarith : 0 < 2 * (t + 1))]) ?_
            have hinv_le : (-⟪y, (u_seq j).1⟫)⁻¹ ≤
                (1 - ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖)⁻¹ :=
              inv_anti₀ (by linarith) (by linarith [(abs_le.mp hdiff).2])
            have h1 : (1 - ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖)⁻¹ ≤
                1 + 2 * (‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖) := by
              rw [inv_le_iff_one_le_mul₀ (by linarith)]
              have he_nn : 0 ≤ ‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖ := by positivity
              nlinarith [he_nn, herr_quarter]
            have h2 : 2 * (‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖) ≤ ε / (2 * (t + 1)) := by
              have ht1 : t + 1 ≠ 0 := by linarith
              calc 2 * (‖y‖ * ‖(u_seq j).1 - negDiagUnitFinTwo.1‖) ≤
                    2 * (t * (ε / (4 * (t + 1) ^ 2))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hy_norm hdu_lt1.le (norm_nonneg _) (by linarith)) zero_le_two
                _ ≤ 2 * ((t + 1) * (ε / (4 * (t + 1) ^ 2))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) zero_le_two
                _ = ε / (2 * (t + 1)) := by field_simp [ht1]; ring
            linarith
          refine ⟨β • y, ⟨?_, nonnegQuadrantFinTwo.smul_mem hy.2.1 hβ_pos.le, ?_⟩, ?_⟩
          · rw [mem_coneWulffShape]
            refine ⟨nonnegQuadrantFinTwo.smul_mem hy.2.1 hβ_pos.le, ?_⟩
            intro u hu
            rw [Set.mem_singleton_iff.mp hu, real_inner_smul_left]
            have hle : (-⟪y, (u_seq j).1⟫)⁻¹ ≤ β := le_max_right _ _
            have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ -⟪y, (u_seq j).1⟫)
            rw [inv_mul_cancel₀ (by linarith)] at hmul
            linarith
          · rw [real_inner_smul_left]
            have hyv0 : 0 ≤ ⟪y, v_ax⟫ := by
              rw [PiLp.inner_apply, Fin.sum_univ_two]
              have hv0 : v_ax 0 = 1 := rfl; have hv1 : v_ax 1 = 1 := rfl
              change v_ax 0 * y 0 + v_ax 1 * y 1 ≥ 0
              rw [hv0, hv1]; linarith [hy.2.1.1, hy.2.1.2]
            nlinarith
          · rw [dist_eq_norm]
            have hsub : y - β • y = (-(β - 1)) • y := by module
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
            calc (β - 1) * ‖y‖ ≤ (ε / (2 * (t + 1))) * t :=
                  mul_le_mul (by linarith) hy_norm (norm_nonneg _) (by positivity)
              _ ≤ (ε / (2 * (t + 1))) * (t + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = ε / 2 := by field_simp [(by linarith : 0 < t + 1).ne']
  obtain ⟨t₀, ht₀_pos, hcap_seq₀, hcapK₀, hhd_lim⟩ := hKseq_tendsto
  set t : ℝ := max t₀ 4
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos (le_max_left _ _)
  have ht0_le : t₀ ≤ t := le_max_left _ _
  have ht4_le : (4 : ℝ) ≤ t := le_max_right _ _
  refine ⟨Kseq, t, ht_pos, fun j ↦ (hKseq_det j).isCPseudoCone,
    isCDetermined_diagWulffFinTwo.isCPseudoCone, ?_,
    fun j ↦ (hcap_seq₀ j).mono (Set.inter_subset_inter_right _ (coneCap_mono _ _ ht0_le)),
    hcapK₀.mono (Set.inter_subset_inter_right _ (coneCap_mono _ _ ht0_le)),
    hhd_lim t ht0_le, ?_⟩
  · intro x hx
    rw [mem_nuPreimage, mem_smoothInnerBoundary] at hx
    obtain ⟨⟨⟨hx_fr, hx_intC⟩, _⟩, u, hu_coe, hnor⟩ := hx
    have hu_eq : u = negDiagUnitFinTwo := by
      rcases hu_coe with ⟨v, hv_mem, rfl⟩
      rw [Set.mem_singleton_iff.mp hv_mem]
    subst hu_eq
    have hxK : x ∈ diagWulffFinTwo :=
      isCDetermined_diagWulffFinTwo.isCPseudoCone.isClosed.frontier_subset hx_fr.1
    have hle1 : ⟪x, negDiagUnitFinTwo.1⟫ ≤ -1 :=
      (mem_coneWulffShape.mp (diagWulffFinTwo_def ▸ hxK)).2
        negDiagUnitFinTwo (Set.mem_singleton _)
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    let z₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt 2, 0]
    have hz₀_mem : z₀ ∈ K₀ := by
      dsimp only [K₀]
      rw [diagWulffFinTwo_def, mem_coneWulffShape]
      refine ⟨⟨by change (0 : ℝ) ≤ Real.sqrt 2; positivity, by change (0 : ℝ) ≤ 0; norm_num⟩, ?_⟩
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, PiLp.inner_apply, Fin.sum_univ_two]
      have hd0 : negDiagUnitFinTwo.1 0 = -(Real.sqrt 2)⁻¹ := rfl
      have hd1 : negDiagUnitFinTwo.1 1 = -(Real.sqrt 2)⁻¹ := rfl
      have hz0 : z₀ 0 = Real.sqrt 2 := rfl; have hz1 : z₀ 1 = 0 := rfl
      change negDiagUnitFinTwo.1 0 * z₀ 0 + negDiagUnitFinTwo.1 1 * z₀ 1 ≤ -1
      rw [hd0, hd1, hz0, hz1, neg_mul, inv_mul_cancel₀ hsq2_pos.ne']
      linarith
    have hge1 : -1 ≤ ⟪x, negDiagUnitFinTwo.1⟫ := by
      have h1 := hnor.2.2 z₀ hz₀_mem
      rw [inner_sub_left, sub_nonpos] at h1
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
      have hd0 : negDiagUnitFinTwo.1 0 = -(Real.sqrt 2)⁻¹ := rfl
      have hd1 : negDiagUnitFinTwo.1 1 = -(Real.sqrt 2)⁻¹ := rfl
      have hz0 : z₀ 0 = Real.sqrt 2 := rfl; have hz1 : z₀ 1 = 0 := rfl
      change negDiagUnitFinTwo.1 0 * z₀ 0 + negDiagUnitFinTwo.1 1 * z₀ 1 ≤
        ⟪x, negDiagUnitFinTwo.1⟫ at h1
      rw [hd0, hd1, hz0, hz1, neg_mul, inv_mul_cancel₀ hsq2_pos.ne'] at h1
      linarith
    have hinner_d : ⟪x, negDiagUnitFinTwo.1⟫ = -1 := le_antisymm hle1 hge1
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hinner_d
    have hd0 : negDiagUnitFinTwo.1 0 = -(Real.sqrt 2)⁻¹ := rfl
    have hd1 : negDiagUnitFinTwo.1 1 = -(Real.sqrt 2)⁻¹ := rfl
    change negDiagUnitFinTwo.1 0 * x 0 + negDiagUnitFinTwo.1 1 * x 1 = -1 at hinner_d
    rw [hd0, hd1] at hinner_d
    have hsum_eq : x 0 + x 1 = Real.sqrt 2 := by
      have h1 : (Real.sqrt 2)⁻¹ * (x 0 + x 1) = 1 := by linarith
      calc x 0 + x 1 = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (x 0 + x 1)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hsq2_pos.ne', one_mul]
        _ = Real.sqrt 2 := by rw [h1, mul_one]
    have hsq2_lt : Real.sqrt 2 < 4 := lt_of_le_of_lt hsq2_le (by norm_num)
    have hopen : IsOpen (interior (nonnegQuadrantFinTwo : Set _) ∩ {y | ⟪y, v_ax⟫ < t}) :=
      isOpen_interior.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    have hsub : interior (nonnegQuadrantFinTwo : Set _) ∩ {y | ⟪y, v_ax⟫ < t} ⊆
        coneCap nonnegQuadrantFinTwo v_ax t :=
      fun _ hy ↦ ⟨interior_subset hy.1, hy.2.le⟩
    refine (hopen.interior_eq ▸ interior_mono hsub) ⟨hx_fr.2, ?_⟩
    change ⟪x, v_ax⟫ < t
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hv0 : v_ax 0 = 1 := rfl; have hv1 : v_ax 1 = 1 := rfl
    change v_ax 0 * x 0 + v_ax 1 * x 1 < t
    rw [hv0, hv1]; linarith
  · intro hlim
    have hint_lim := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
      (BoundedContinuousFunction.const (omegaDualCone nonnegQuadrantFinTwo) 1)
    have hseq_zero : ∀ j : ℕ,
        ∫ u, (BoundedContinuousFunction.const (omegaDualCone nonnegQuadrantFinTwo) (1 : ℝ)) u
          ∂((weightedConeVolumeMeasure nonnegQuadrantFinTwo (Kseq j)
            stdWeightDensityFinTwo).restrict ω) = 0 := by
      intro j
      simp only [BoundedContinuousFunction.const_apply, integral_const, Measure.real,
        Measure.restrict_apply_univ, smul_eq_mul, mul_one]
      have hS_zero := weightedSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined
        salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
        isCompact_singleton (Set.singleton_subset_iff.mpr (hu_om j))
        (hKseq_det j) isWeightDensity_stdWeightDensityFinTwo
      have hmeas_c :
          MeasurableSet {u : omegaDualCone nonnegQuadrantFinTwo | u.1 ∉ ({u_seq j} : Set _)} := by
        change MeasurableSet (Subtype.val ⁻¹' ({u_seq j} : Set _))ᶜ
        exact (isClosed_singleton.preimage continuous_subtype_val).measurableSet.compl
      have hV_zero : weightedConeVolumeMeasure nonnegQuadrantFinTwo (Kseq j)
          stdWeightDensityFinTwo
          {u : omegaDualCone nonnegQuadrantFinTwo | u.1 ∉ ({u_seq j} : Set _)} = 0 := by
        rw [weightedConeVolumeMeasure_eq_div_lintegral salient_nonnegQuadrantFinTwo
          interior_nonnegQuadrantFinTwo_nonempty (hKseq_det j).isCPseudoCone
          isWeightDensity_stdWeightDensityFinTwo hmeas_c,
          setLIntegral_measure_zero _ _ hS_zero, mul_zero]
      have hu₀_mem :
          u₀ ∈ {u : omegaDualCone nonnegQuadrantFinTwo | u.1 ∉ ({u_seq j} : Set _)} := by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, u₀]
        exact (hu_ne j).symm
      have hω_zero : weightedConeVolumeMeasure nonnegQuadrantFinTwo (Kseq j)
          stdWeightDensityFinTwo ω = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hu₀_mem) hV_zero
      simp [hω_zero]
    have hlim_pos :
        0 < ∫ u, (BoundedContinuousFunction.const (omegaDualCone nonnegQuadrantFinTwo) (1 : ℝ)) u
          ∂((weightedConeVolumeMeasure nonnegQuadrantFinTwo K₀
            stdWeightDensityFinTwo).restrict ω) := by
      simp only [BoundedContinuousFunction.const_apply, integral_const, Measure.real,
        Measure.restrict_apply_univ, smul_eq_mul, mul_one]
      have hS_zero := weightedSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined
        salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
        isCompact_singleton (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
        isCDetermined_diagWulffFinTwo isWeightDensity_stdWeightDensityFinTwo
      have hmeas_c : MeasurableSet
          {u : omegaDualCone nonnegQuadrantFinTwo | u.1 ∉ ({negDiagUnitFinTwo} : Set _)} := by
        change MeasurableSet (Subtype.val ⁻¹' ({negDiagUnitFinTwo} : Set _))ᶜ
        exact (isClosed_singleton.preimage continuous_subtype_val).measurableSet.compl
      have hV_zero : weightedConeVolumeMeasure nonnegQuadrantFinTwo K₀
          stdWeightDensityFinTwo
          {u : omegaDualCone nonnegQuadrantFinTwo | u.1 ∉ ({negDiagUnitFinTwo} : Set _)} = 0 := by
        rw [weightedConeVolumeMeasure_eq_div_lintegral salient_nonnegQuadrantFinTwo
          interior_nonnegQuadrantFinTwo_nonempty isCDetermined_diagWulffFinTwo.isCPseudoCone
          isWeightDensity_stdWeightDensityFinTwo hmeas_c,
          setLIntegral_measure_zero _ _ hS_zero, mul_zero]
      have huniv_eq : weightedConeVolumeMeasure nonnegQuadrantFinTwo K₀
          stdWeightDensityFinTwo Set.univ =
          weightedConeVolumeMeasure nonnegQuadrantFinTwo K₀ stdWeightDensityFinTwo ω := by
        have huniv : (Set.univ : Set (omegaDualCone nonnegQuadrantFinTwo)) =
            ω ∪ {u | u.1 ∉ ({negDiagUnitFinTwo} : Set _)} := by
          ext u
          simp only [Set.mem_univ, Set.mem_union, ω, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            Subtype.ext_iff, u₀, true_iff]
          exact em _
        have hdisj : Disjoint ω
            {u : omegaDualCone nonnegQuadrantFinTwo | u.1 ∉ ({negDiagUnitFinTwo} : Set _)} :=
          Set.disjoint_left.mpr fun u hu1 hu2 ↦ hu2 (congrArg Subtype.val hu1)
        rw [huniv, measure_union hdisj hmeas_c, hV_zero, add_zero]
      rw [← huniv_eq]
      exact weightedCovolume_pos salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
        isCompact_singleton (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
        isCDetermined_diagWulffFinTwo isWeightDensity_stdWeightDensityFinTwo
    have h0_lim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (nhds (∫ u, (BoundedContinuousFunction.const (omegaDualCone nonnegQuadrantFinTwo) (1 : ℝ)) u
          ∂((weightedConeVolumeMeasure nonnegQuadrantFinTwo K₀
            stdWeightDensityFinTwo).restrict ω))) :=
      hint_lim.congr hseq_zero
    linarith [tendsto_nhds_unique h0_lim tendsto_const_nhds]

end EuclideanFinTwoWitnesses

end Papers.arxiv_2407_05095
