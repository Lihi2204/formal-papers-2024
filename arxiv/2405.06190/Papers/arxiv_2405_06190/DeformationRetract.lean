module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Papers.arxiv_2405_06190.LojasiewiczFlow
public import TauCeti.Topology.Homotopy.DeformationRetract

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Papers.arxiv_2405_06190.SphereGradient

/-!
# Strong Deformation Retractions onto Unit-Norm Normal Matrices

This module formalizes the gradient-flow strong deformation retractions and homotopy equivalences
in §3.2 and §3.3 of Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph
Balancing* (`arXiv:2405.06190`, `main.tex:569-577` and `main.tex:644`), under standard Lean axioms.

## Main declarations

* Continuous dependence and compactified gradient flow:
  `continuousOn_energyFlow_uncurry`, `continuous_energyFlow_left`, `compactifiedEnergyFlow`,
  `compactifiedEnergyFlow_def`, `compactifiedEnergyFlow_of_lt_one`, `compactifiedEnergyFlow_zero`,
  `compactifiedEnergyFlow_one`, `compactifiedEnergyFlow_eq_self_of_mem_normalMatrices`,
  `compactifiedEnergyFlow_not_isNilpotent`, `continuous_compactifiedEnergyFlow`,
  `continuous_energyFlowLimit`.
* Complex strong deformation retractions and homotopy equivalence:
  `normalNonzero_subset_nonNilpotentMatrices`, `unitNormalMatrices_subset_normalNonzero`,
  `unitNormalMatrices_subset_nonNilpotentMatrices`, `normalMatrices_strongDeformationRetract`,
  `normalNonzero_strongDeformationRetract_nonNilpotent`,
  `unitNormalMatrices_strongDeformationRetract_normalNonzero`,
  `unitNormalMatrices_strongDeformationRetract`, `unitNormalHomotopyEquivNonNilpotent`.
* Real strong deformation retractions and homotopy equivalence:
  `realEnergyFlowLimit`, `realEnergyFlowLimit_def`, `realToComplexMatrix_realEnergyFlowLimit`,
  `continuous_realEnergyFlowLimit`, `realCompactifiedEnergyFlow`,
  `realCompactifiedEnergyFlow_def`, `continuous_realCompactifiedEnergyFlow`,
  `realNormalMatrices_strongDeformationRetract`,
  `realUnitNormalMatrices_subset_realNonNilpotentMatrices`,
  `realUnitNormalMatrices_strongDeformationRetract`,
  `realUnitNormalHomotopyEquivRealNonNilpotent`.

## Source correspondence

* §3.2 (`cor:unit_normal_deformation_retract`, `main.tex:569-577`): continuous compactified
  gradient-descent deformation $\mathcal{F} : \mathbb{C}^{d \times d} \times [0, \infty] \to
  \mathbb{C}^{d \times d}$ (`compactifiedEnergyFlow`, `continuous_compactifiedEnergyFlow`,
  `continuous_energyFlowLimit`), strong deformation retract of $\mathbb{C}^{d \times d}$ onto
  $\mathcal{N}_d$ (`normalMatrices_strongDeformationRetract`), restriction to a strong deformation
  retract of $\mathcal{M}_d$ onto $\mathcal{N}_d \setminus \{0\}$
  (`normalNonzero_strongDeformationRetract_nonNilpotent`), radial cone deformation retract onto
  $\mathcal{U}\mathcal{N}_d$ (`unitNormalMatrices_strongDeformationRetract_normalNonzero`), and
  concatenated strong deformation retract and homotopy equivalence $\mathcal{M}_d \simeq
  \mathcal{U}\mathcal{N}_d$ (`unitNormalMatrices_strongDeformationRetract`,
  `unitNormalHomotopyEquivNonNilpotent`).
* §3.3 (`main.tex:644`): real counterpart showing $\mathcal{M}_d^{\mathbb{R}}$ strong deformation
  retracts onto $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$
  (`realUnitNormalMatrices_strongDeformationRetract`,
  `realUnitNormalHomotopyEquivRealNonNilpotent`).

## Formalization Notes

None in the deformation retraction results of §3.2–3.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ComplexConjugate ContinuousMap InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology unitInterval

/-! ### Continuous Dependence and Compactified Gradient Flow -/

section CompactifiedFlow

private lemma exists_gronwall_lip_closedBall (d : ℕ) (R : ℝ) :
    ∃ K : NNReal, ∀ ⦃A₁ A₂ : Matrix (Fin d) (Fin d) ℂ⦄,
      ‖A₁‖ ≤ R → ‖A₂‖ ≤ R → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        dist (energyFlow d A₁ t) (energyFlow d A₂ t) ≤ dist A₁ A₂ * Real.exp ((K : ℝ) * t) := by
  let B : Set (Matrix (Fin d) (Fin d) ℂ) := Metric.closedBall 0 R
  have hcd : ContDiffOn ℝ 1 (fun A : Matrix (Fin d) (Fin d) ℂ ↦ -gradEnergy A) B :=
    ((contDiff_gradEnergy d).neg.of_le (by simp)).contDiffOn
  obtain ⟨K, hK⟩ :=
    hcd.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  refine ⟨K, fun A₁ A₂ hA₁ hA₂ t ht ↦ ?_⟩
  have hmem₁ : ∀ τ ∈ Set.Ico 0 t, energyFlow d A₁ τ ∈ B := fun τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_energyFlow_le d A₁ hτ.1).trans hA₁
  have hmem₂ : ∀ τ ∈ Set.Ico 0 t, energyFlow d A₂ τ ∈ B := fun τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_energyFlow_le d A₂ hτ.1).trans hA₂
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ A ↦ -gradEnergy A) (s := fun _ ↦ B) (K := K) (a := 0) (b := t)
    (δ := dist A₁ A₂)
    (fun _ _ ↦ hK)
    ((continuousOn_energyFlow A₁).mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivAt_energyFlow d A₁ hτ.1).hasDerivWithinAt)
    hmem₁
    ((continuousOn_energyFlow A₂).mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivAt_energyFlow d A₂ hτ.1).hasDerivWithinAt)
    hmem₂
    (by simp)
    t ⟨ht, le_rfl⟩
  simpa only [sub_zero] using hgron

private lemma continuousOn_energyFlow_uncurry_euclidean (d : ℕ) :
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℂ (Fin d × Fin d) ↦
        frobEuclideanCLE d (energyFlow d ((frobEuclideanCLE d).symm q.2) q.1))
      (Set.Ici 0 ×ˢ Set.univ) := by
  let e := frobEuclideanCLE d
  rintro ⟨t₀, v₀⟩ ⟨ht₀, -⟩
  have h0_le_t₀ : (0 : ℝ) ≤ t₀ := ht₀
  let A₀ : Matrix (Fin d) (Fin d) ℂ := e.symm v₀
  let R : ℝ := ‖A₀‖ + 1
  obtain ⟨K, hK⟩ := exists_gronwall_lip_closedBall d R
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont_t : ContinuousOn (fun t ↦ e (energyFlow d A₀ t)) (Set.Ici 0) :=
    e.continuous.comp_continuousOn (continuousOn_energyFlow A₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont_t t₀ h0_le_t₀) (ε / 2) (half_pos hε)
  let M : ℝ := Real.exp ((K : ℝ) * (t₀ + 1))
  have hM_pos : 0 < M := Real.exp_pos _
  refine ⟨min (min δ₁ 1) ((ε / 2) / M),
    lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos (half_pos hε) hM_pos), ?_⟩
  rintro ⟨t, v⟩ ⟨ht, -⟩ hdist
  let A : Matrix (Fin d) (Fin d) ℂ := e.symm v
  have hdA_eq : dist A A₀ = dist v v₀ := by
    rw [← dist_frobEuclideanCLE (d := d), e.apply_symm_apply, e.apply_symm_apply]
  have ht_nn : 0 ≤ t := ht
  have hdt_δ₁ : dist t t₀ < δ₁ :=
    (le_max_left _ _).trans_lt ((hdist.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
  have hdt_1 : dist t t₀ < 1 :=
    (le_max_left _ _).trans_lt ((hdist.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
  have hdA_1 : dist A A₀ < 1 := by
    rw [hdA_eq]
    exact (le_max_right _ _).trans_lt
      ((hdist.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
  have hdA_M : dist A A₀ < (ε / 2) / M := by
    rw [hdA_eq]
    exact (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have ht_le : t ≤ t₀ + 1 := by
    rw [Real.dist_eq] at hdt_1
    linarith [le_abs_self (t - t₀)]
  have hA_norm : ‖A‖ ≤ R := by
    have htri : ‖A‖ ≤ ‖A₀‖ + dist A A₀ := by
      rw [dist_eq_norm]
      simpa only [add_sub_cancel] using norm_add_le A₀ (A - A₀)
    dsimp [R]
    linarith
  have hA₀_norm : ‖A₀‖ ≤ R := by dsimp [R]; linarith
  have hexp_le : Real.exp ((K : ℝ) * t) ≤ M :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le K.2)
  have h1 : dist (e (energyFlow d A t)) (e (energyFlow d A₀ t)) < ε / 2 := by
    rw [dist_frobEuclideanCLE]
    calc dist (energyFlow d A t) (energyFlow d A₀ t)
        ≤ dist A A₀ * Real.exp ((K : ℝ) * t) := hK hA_norm hA₀_norm ht_nn
      _ ≤ dist A A₀ * M := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < ((ε / 2) / M) * M := mul_lt_mul_of_pos_right hdA_M hM_pos
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
  have h2 : dist (e (energyFlow d A₀ t)) (e (energyFlow d A₀ t₀)) < ε / 2 := hδ₁ ht hdt_δ₁
  calc dist (e (energyFlow d A t)) (e (energyFlow d A₀ t₀))
      ≤ dist (e (energyFlow d A t)) (e (energyFlow d A₀ t)) +
          dist (e (energyFlow d A₀ t)) (e (energyFlow d A₀ t₀)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Joint continuity of `(t, A) ↦ energyFlow d A t` on $[0, \infty) \times M_d(\mathbb{C})$. -/
theorem continuousOn_energyFlow_uncurry (d : ℕ) :
    ContinuousOn (fun p : ℝ × Matrix (Fin d) (Fin d) ℂ ↦ energyFlow d p.2 p.1)
      (Set.Ici 0 ×ˢ Set.univ) := by
  let e := frobEuclideanCLE d
  have hcomp : ContinuousOn
      (fun p : ℝ × Matrix (Fin d) (Fin d) ℂ ↦
        e.symm (e (energyFlow d (e.symm (e p.2)) p.1)))
      (Set.Ici 0 ×ˢ Set.univ) :=
    e.symm.continuous.comp_continuousOn
      ((continuousOn_energyFlow_uncurry_euclidean d).comp
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, trivial⟩)
  exact hcomp.congr fun p _ ↦ by simp [e]

/-- For every fixed $t \ge 0$, the time-$t$ flow map `A ↦ energyFlow d A t` is continuous. -/
theorem continuous_energyFlow_left (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ energyFlow d A t) :=
  (continuousOn_energyFlow_uncurry d).comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨ht, trivial⟩

/-- Compactified negative gradient flow on $[0, 1] \times M_d(\mathbb{C})$, reparametrizing
$[0, \infty]$ via $s \mapsto \frac{s}{1 - s}$ for $s < 1$ and evaluating at `energyFlowLimit` at
$s = 1$. -/
def compactifiedEnergyFlow (d : ℕ) (p : unitInterval × Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  if (p.1 : ℝ) < 1 then energyFlow d p.2 ((p.1 : ℝ) / (1 - (p.1 : ℝ)))
  else energyFlowLimit d p.2

/-- Definitional expansion of `compactifiedEnergyFlow`. -/
theorem compactifiedEnergyFlow_def (d : ℕ) (p : unitInterval × Matrix (Fin d) (Fin d) ℂ) :
    compactifiedEnergyFlow d p =
      if (p.1 : ℝ) < 1 then energyFlow d p.2 ((p.1 : ℝ) / (1 - (p.1 : ℝ)))
      else energyFlowLimit d p.2 := by
  rfl

/-- Formula for `compactifiedEnergyFlow` when $(s : \mathbb{R}) < 1$. -/
theorem compactifiedEnergyFlow_of_lt_one {d : ℕ} {s : unitInterval} (hs : (s : ℝ) < 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    compactifiedEnergyFlow d (s, A) = energyFlow d A ((s : ℝ) / (1 - (s : ℝ))) := by
  rw [compactifiedEnergyFlow_def]
  dsimp only
  split_ifs
  rfl

/-- At $s = 0$, `compactifiedEnergyFlow` is the identity map. -/
@[simp]
theorem compactifiedEnergyFlow_zero (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    compactifiedEnergyFlow d (0, A) = A := by
  simp [compactifiedEnergyFlow]

/-- At $s = 1$, `compactifiedEnergyFlow` evaluates to `energyFlowLimit`. -/
@[simp]
theorem compactifiedEnergyFlow_one (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    compactifiedEnergyFlow d (1, A) = energyFlowLimit d A := by
  simp [compactifiedEnergyFlow]

/-- `compactifiedEnergyFlow` fixes every normal matrix at all $s \in [0, 1]$. -/
theorem compactifiedEnergyFlow_eq_self_of_mem_normalMatrices {d : ℕ} (s : unitInterval)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ normalMatrices d) :
    compactifiedEnergyFlow d (s, A) = A := by
  rw [compactifiedEnergyFlow_def]
  split_ifs with hs
  · exact energyFlow_eq_self_of_mem_normalMatrices hA
      (div_nonneg s.2.1 (sub_pos.mpr hs).le)
  · exact energyFlowLimit_eq_self_of_mem_normalMatrices hA

/-- `compactifiedEnergyFlow` preserves non-nilpotency at all $s \in [0, 1]$. -/
theorem compactifiedEnergyFlow_not_isNilpotent {d : ℕ} (s : unitInterval)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : ¬IsNilpotent A) :
    ¬IsNilpotent (compactifiedEnergyFlow d (s, A)) := by
  rw [compactifiedEnergyFlow_def]
  split_ifs with hs
  · exact energyFlow_not_isNilpotent hA (div_nonneg s.2.1 (sub_pos.mpr hs).le)
  · exact energyFlowLimit_not_isNilpotent hA

private lemma continuous_compactifiedEnergyFlow_euclidean (d : ℕ) :
    Continuous (fun q : unitInterval × EuclideanSpace ℂ (Fin d × Fin d) ↦
      frobEuclideanCLE d (compactifiedEnergyFlow d (q.1, (frobEuclideanCLE d).symm q.2))) := by
  let e := frobEuclideanCLE d
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, v₀⟩
  let A₀ : Matrix (Fin d) (Fin d) ℂ := e.symm v₀
  rcases lt_or_eq_of_le s₀.2.2 with hs₀ | hs₀
  · let U : Set (unitInterval × EuclideanSpace ℂ (Fin d × Fin d)) := {q | (q.1 : ℝ) < 1}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    let g : unitInterval × EuclideanSpace ℂ (Fin d × Fin d) → ℝ × Matrix (Fin d) (Fin d) ℂ :=
      fun q ↦ ((q.1 : ℝ) / (1 - (q.1 : ℝ)), e.symm q.2)
    have hg_cont : ContinuousOn g U :=
      ((continuous_subtype_val.comp continuous_fst).continuousOn.div
        (continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn)
        fun _ hq ↦ sub_ne_zero.mpr (ne_of_gt hq)).prodMk
        (e.symm.continuous.comp continuous_snd).continuousOn
    have hg_maps : Set.MapsTo g U (Set.Ici 0 ×ˢ Set.univ) := fun q hq ↦
      ⟨div_nonneg q.1.2.1 (sub_pos.mpr hq).le, trivial⟩
    have hcont_U : ContinuousOn
        (fun q : unitInterval × EuclideanSpace ℂ (Fin d × Fin d) ↦
          e (compactifiedEnergyFlow d (q.1, e.symm q.2))) U :=
      (e.continuous.comp_continuousOn ((continuousOn_energyFlow_uncurry d).comp hg_cont hg_maps))
        |>.congr fun q hq ↦ congrArg e (compactifiedEnergyFlow_of_lt_one hq (e.symm q.2))
    exact hcont_U.continuousAt (hU_open.mem_nhds hs₀)
  · have hs₀_eq : s₀ = 1 := Subtype.ext hs₀
    subst hs₀_eq
    rw [Metric.continuousAt_iff]
    intro ε hε
    set C : ℝ := 4 / benergyLojasiewiczConst d
    have hC_pos : 0 < C := div_pos (by norm_num) (benergyLojasiewiczConst_pos d)
    let φ : Matrix (Fin d) (Fin d) ℂ → ℝ := fun M ↦ C * nonNormalEnergy M ^ (1 / 4 : ℝ)
    have hφ_cont : Continuous φ :=
      continuous_const.mul ((contDiff_nonNormalEnergy d).continuous.rpow_const fun _ ↦
        Or.inr (by norm_num))
    have hφ_lim0 : φ (energyFlowLimit d A₀) = 0 := by
      simp [φ, nonNormalEnergy_energyFlowLimit]
    have htend_lim : Filter.Tendsto (fun t ↦ e (energyFlow d A₀ t)) Filter.atTop
        (𝓝 (e (energyFlowLimit d A₀))) :=
      (e.continuous.tendsto _).comp (tendsto_energyFlowLimit d A₀)
    have hlim_dist : ∀ᶠ t in Filter.atTop,
        dist (energyFlow d A₀ t) (energyFlowLimit d A₀) < ε / 4 := by
      simpa only [e, dist_frobEuclideanCLE] using
        Metric.tendsto_nhds.mp htend_lim (ε / 4) (by positivity)
    have hlim_φ : ∀ᶠ t in Filter.atTop, φ (energyFlow d A₀ t) < ε / 4 := by
      have htend := (hφ_cont.tendsto (energyFlowLimit d A₀)).comp (tendsto_energyFlowLimit d A₀)
      rw [hφ_lim0] at htend
      exact htend.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨T, ⟨hT, hdist_T⟩, hφ_T⟩ :=
      ((Filter.eventually_ge_atTop (0 : ℝ)).and hlim_dist |>.and hlim_φ).exists
    let flowTE : EuclideanSpace ℂ (Fin d × Fin d) → EuclideanSpace ℂ (Fin d × Fin d) :=
      fun v ↦ e (energyFlow d (e.symm v) T)
    have hflowTE_cont : Continuous flowTE :=
      e.continuous.comp ((continuous_energyFlow_left d hT).comp e.symm.continuous)
    have hnhds_A1 : ∀ᶠ v in 𝓝 v₀, dist (flowTE v) (flowTE v₀) < ε / 4 :=
      Metric.tendsto_nhds.mp (hflowTE_cont.tendsto v₀) (ε / 4) (by positivity)
    have hnhds_A2 : ∀ᶠ v in 𝓝 v₀, φ (energyFlow d (e.symm v) T) < ε / 4 :=
      ((hφ_cont.comp ((continuous_energyFlow_left d hT).comp e.symm.continuous)).tendsto v₀)
        |>.eventually (Iio_mem_nhds hφ_T)
    obtain ⟨δA, hδA_pos, hδA⟩ := Metric.eventually_nhds_iff.mp (hnhds_A1.and hnhds_A2)
    have hT1_pos : 0 < T + 1 := by linarith
    refine ⟨min (1 / (T + 1)) δA, lt_min (one_div_pos.mpr hT1_pos) hδA_pos, ?_⟩
    rintro ⟨s, v⟩ hdist_p
    let A : Matrix (Fin d) (Fin d) ℂ := e.symm v
    change dist (e (compactifiedEnergyFlow d (s, A)))
      (e (compactifiedEnergyFlow d (1, A₀))) < ε
    rw [dist_frobEuclideanCLE, compactifiedEnergyFlow_one]
    have hds : dist s (1 : unitInterval) < 1 / (T + 1) :=
      (le_max_left _ _).trans_lt (hdist_p.trans_le (min_le_left _ _))
    have hdv : dist v v₀ < δA :=
      (le_max_right _ _).trans_lt (hdist_p.trans_le (min_le_right _ _))
    obtain ⟨hAT_A₀T_e, hφ_AT⟩ := hδA hdv
    have hAT_A₀T : dist (energyFlow d A T) (energyFlow d A₀ T) < ε / 4 := by
      simpa only [flowTE, e, dist_frobEuclideanCLE, e.apply_symm_apply] using hAT_A₀T_e
    have htail_T : dist (energyFlowLimit d A) (energyFlow d A T) < ε / 4 := by
      rw [dist_comm, dist_eq_norm]
      exact (norm_energyFlow_sub_limit_le A hT).trans_lt hφ_AT
    rw [compactifiedEnergyFlow_def]
    split_ifs with hs_lt
    · set t : ℝ := (s : ℝ) / (1 - (s : ℝ))
      have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs_lt
      have h1s_lt : 1 - (s : ℝ) < 1 / (T + 1) := by
        have hd_real : |(s : ℝ) - 1| < 1 / (T + 1) := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hds
        rwa [abs_sub_comm, abs_of_pos h1s_pos] at hd_real
      have hT_le_t : T ≤ t := by
        refine (le_div_iff₀ h1s_pos).mpr ?_
        have hmul : (1 - (s : ℝ)) * (T + 1) < 1 := by
          calc (1 - (s : ℝ)) * (T + 1)
              < (1 / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_right h1s_lt hT1_pos
            _ = 1 := one_div_mul_cancel hT1_pos.ne'
        linarith
      have ht_nn : 0 ≤ t := hT.trans hT_le_t
      have htail_t : dist (energyFlow d A t) (energyFlowLimit d A) < ε / 4 := by
        rw [dist_eq_norm]
        have hE_le := nonNormalEnergy_energyFlow_le A hT hT_le_t
        have hrpow_le : nonNormalEnergy (energyFlow d A t) ^ (1 / 4 : ℝ) ≤
            nonNormalEnergy (energyFlow d A T) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (nonNormalEnergy_nonneg _) hE_le (by norm_num)
        exact (norm_energyFlow_sub_limit_le A ht_nn).trans_lt
          ((mul_le_mul_of_nonneg_left hrpow_le hC_pos.le).trans_lt hφ_AT)
      have hd1 := dist_triangle (energyFlow d A t) (energyFlowLimit d A) (energyFlowLimit d A₀)
      have hd2 := dist_triangle (energyFlowLimit d A) (energyFlow d A T) (energyFlowLimit d A₀)
      have hd3 := dist_triangle (energyFlow d A T) (energyFlow d A₀ T) (energyFlowLimit d A₀)
      linarith
    · have hd1 := dist_triangle (energyFlowLimit d A) (energyFlow d A T) (energyFlowLimit d A₀)
      have hd2 := dist_triangle (energyFlow d A T) (energyFlow d A₀ T) (energyFlowLimit d A₀)
      linarith

/-- **Joint continuity of the compactified gradient flow** on $[0, 1] \times M_d(\mathbb{C})$,
proved via Grönwall continuous dependence on finite horizons together with the global
$\theta = 3/4$ Łojasiewicz tail bound near $s = 1$. -/
theorem continuous_compactifiedEnergyFlow (d : ℕ) :
    Continuous (compactifiedEnergyFlow d) := by
  let e := frobEuclideanCLE d
  have heq : compactifiedEnergyFlow d =
      fun p ↦ e.symm (e (compactifiedEnergyFlow d (p.1, e.symm (e p.2)))) := by
    ext ⟨s, A⟩ i j
    simp [e]
  rw [heq]
  exact e.symm.continuous.comp
    ((continuous_compactifiedEnergyFlow_euclidean d).comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))

/-- **Continuity of the gradient-flow limit map** $A_0 \mapsto A_\infty$. -/
theorem continuous_energyFlowLimit (d : ℕ) : Continuous (energyFlowLimit d) := by
  have heq : energyFlowLimit d = fun A ↦ compactifiedEnergyFlow d (1, A) :=
    funext fun A ↦ (compactifiedEnergyFlow_one d A).symm
  rw [heq]
  exact (continuous_compactifiedEnergyFlow d).comp (continuous_const.prodMk continuous_id)

end CompactifiedFlow

/-! ### Complex Strong Deformation Retractions and Homotopy Equivalence -/

section ComplexDeformationRetract

private lemma isStarNormal_smul_real {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (r : ℝ)
    {M : Matrix (Fin d) (Fin d) 𝕜} (hM : IsStarNormal M) :
    IsStarNormal (r • M) := by
  rw [isStarNormal_iff] at hM ⊢
  simpa only [star_smul, star_trivial] using (hM.smul_left r).smul_right r

/-- Every nonzero normal matrix is non-nilpotent:
$\mathcal{N}_d \setminus \{0\} \subseteq \mathcal{M}_d$. -/
theorem normalNonzero_subset_nonNilpotentMatrices {d : ℕ} :
    normalMatrices d \ {0} ⊆ nonNilpotentMatrices d := by
  rintro M ⟨hM_norm, hM_ne⟩
  rw [mem_nonNilpotentMatrices_iff, ← eigNormSqSum_pos_iff_not_isNilpotent,
    eigNormSqSum_eq_norm_sq_of_isStarNormal hM_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr hM_ne)

/-- Every unit-norm normal matrix is a nonzero normal matrix:
$\mathcal{U}\mathcal{N}_d \subseteq \mathcal{N}_d \setminus \{0\}$. -/
theorem unitNormalMatrices_subset_normalNonzero {d : ℕ} :
    unitNormalMatrices d ⊆ normalMatrices d \ {0} := by
  rintro M ⟨hM_unit, hM_norm⟩
  refine ⟨hM_norm, fun h0 ↦ ?_⟩
  rw [mem_unitSphereMatrices_iff, h0, norm_zero] at hM_unit
  exact zero_ne_one hM_unit

/-- Every unit-norm normal matrix is non-nilpotent:
$\mathcal{U}\mathcal{N}_d \subseteq \mathcal{M}_d$. -/
theorem unitNormalMatrices_subset_nonNilpotentMatrices {d : ℕ} :
    unitNormalMatrices d ⊆ nonNilpotentMatrices d :=
  unitNormalMatrices_subset_normalNonzero.trans normalNonzero_subset_nonNilpotentMatrices

/-- **Strong deformation retraction of $M_d(\mathbb{C})$ onto $\mathcal{N}_d$** induced by the
compactified negative gradient flow of `nonNormalEnergy`. -/
theorem normalMatrices_strongDeformationRetract (d : ℕ) :
    ∃ r : C(Matrix (Fin d) (Fin d) ℂ, ↥(normalMatrices d)),
      (∀ x : ↥(normalMatrices d), r x = x) ∧
      Nonempty ((ContinuousMap.id (Matrix (Fin d) (Fin d) ℂ)).HomotopyRel
        ((ContinuousMap.subtypeVal (normalMatrices d)).comp r) (normalMatrices d)) :=
  TauCeti.exists_strong_deformation_retraction_of_homotopy
    (continuous_compactifiedEnergyFlow d)
    (compactifiedEnergyFlow_zero d)
    (fun x ↦ by
      rw [compactifiedEnergyFlow_one]
      exact energyFlowLimit_mem_normalMatrices d x)
    (fun s _ hx ↦ compactifiedEnergyFlow_eq_self_of_mem_normalMatrices s hx)

/-- **Strong deformation retraction of $\mathcal{M}_d$ onto $\mathcal{N}_d \setminus \{0\}$**
obtained by restricting `compactifiedEnergyFlow` to non-nilpotent matrices. -/
theorem normalNonzero_strongDeformationRetract_nonNilpotent (d : ℕ) :
    ∃ r : C(↥(nonNilpotentMatrices d), ↥(normalMatrices d \ {0})),
      (∀ x, r (ContinuousMap.inclusion normalNonzero_subset_nonNilpotentMatrices x) = x) ∧
      Nonempty (((ContinuousMap.inclusion normalNonzero_subset_nonNilpotentMatrices).comp
        r).HomotopyRel (.id _) {x | x.1 ∈ normalMatrices d \ {0}}) := by
  let r : C(↥(nonNilpotentMatrices d), ↥(normalMatrices d \ {0})) :=
    ⟨fun x ↦ ⟨energyFlowLimit d x.1,
      ⟨energyFlowLimit_mem_normalMatrices d x.1,
       energyFlowLimit_ne_zero_of_not_isNilpotent x.2⟩⟩,
     ((continuous_energyFlowLimit d).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨r, fun x ↦ Subtype.ext (energyFlowLimit_eq_self_of_mem_normalMatrices x.2.1), ⟨?_⟩⟩
  refine ContinuousMap.HomotopyRel.symm
    { toFun := fun p ↦ ⟨compactifiedEnergyFlow d (p.1, p.2.1),
        compactifiedEnergyFlow_not_isNilpotent p.1 p.2.2⟩
      continuous_toFun :=
        ((continuous_compactifiedEnergyFlow d).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (compactifiedEnergyFlow_zero d x.1)
      map_one_left := fun x ↦ Subtype.ext (compactifiedEnergyFlow_one d x.1)
      prop' := fun s x hx ↦
        Subtype.ext (compactifiedEnergyFlow_eq_self_of_mem_normalMatrices s hx.1) }

private lemma radialScalar_pos {E : Type*} [NormedAddCommGroup E] (s : unitInterval) {v : E}
    (hv : v ≠ 0) :
    0 < (1 - (s : ℝ)) + (s : ℝ) * ‖v‖⁻¹ := by
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
  · rw [← hs0]
    norm_num
  · exact add_pos_of_nonneg_of_pos (unitInterval.one_sub_nonneg s)
      (mul_pos hs_pos (inv_pos.mpr (norm_pos_iff.mpr hv)))

/-- **Radial strong deformation retraction of $\mathcal{N}_d \setminus \{0\}$ onto
$\mathcal{U}\mathcal{N}_d$** via $(s, M) \mapsto ((1 - s) + s \|M\|_{\mathrm{F}}^{-1}) M$. -/
theorem unitNormalMatrices_strongDeformationRetract_normalNonzero (d : ℕ) :
    ∃ r : C(↥(normalMatrices d \ {0}), ↥(unitNormalMatrices d)),
      (∀ x, r (ContinuousMap.inclusion unitNormalMatrices_subset_normalNonzero x) = x) ∧
      Nonempty (((ContinuousMap.inclusion unitNormalMatrices_subset_normalNonzero).comp
        r).HomotopyRel (.id _) {x | x.1 ∈ unitNormalMatrices d}) := by
  have hmem (x : ↥(normalMatrices d \ {0})) : ‖x.1‖⁻¹ • x.1 ∈ unitNormalMatrices d := by
    have hne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2.2
    refine ⟨?_, isStarNormal_smul_real _ x.2.1⟩
    rw [mem_unitSphereMatrices_iff, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr x.2.2)), inv_mul_cancel₀ hne]
  let r : C(↥(normalMatrices d \ {0}), ↥(unitNormalMatrices d)) :=
    ⟨fun x ↦ ⟨‖x.1‖⁻¹ • x.1, hmem x⟩, by
      have hinv : Continuous fun x : ↥(normalMatrices d \ {0}) ↦ ‖x.1‖⁻¹ :=
        continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.2.2
      exact (hinv.smul continuous_subtype_val).subtype_mk hmem⟩
  refine ⟨r, fun x ↦ Subtype.ext (by
    change ‖x.1‖⁻¹ • x.1 = x.1
    rw [mem_unitSphereMatrices_iff.mp x.2.1, inv_one, one_smul]), ⟨?_⟩⟩
  refine ContinuousMap.HomotopyRel.symm
    { toFun := fun p ↦
        ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1,
         ⟨isStarNormal_smul_real _ p.2.2.1,
          smul_ne_zero (radialScalar_pos p.1 p.2.2.2).ne' p.2.2.2⟩⟩
      continuous_toFun := by
        have hsc : Continuous fun p : unitInterval × ↥(normalMatrices d \ {0}) ↦
            (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹ :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (((continuous_subtype_val.comp continuous_snd).norm).inv₀
                fun p ↦ norm_ne_zero_iff.mpr p.2.2.2))
        have hval : Continuous fun p : unitInterval × ↥(normalMatrices d \ {0}) ↦ p.2.1 :=
          continuous_subtype_val.comp continuous_snd
        exact (hsc.smul hval).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (by simp)
      map_one_left := fun x ↦ Subtype.ext (by
        change (1 - (1 : ℝ) + (1 : ℝ) * ‖x.1‖⁻¹) • x.1 = ‖x.1‖⁻¹ • x.1
        simp)
      prop' := fun s x hx ↦ Subtype.ext (by
        change ((1 - (s : ℝ)) + (s : ℝ) * ‖x.1‖⁻¹) • x.1 = x.1
        rw [mem_unitSphereMatrices_iff.mp hx.1, inv_one, mul_one, sub_add_cancel, one_smul]) }

/-- **Strong deformation retraction of non-nilpotent matrices $\mathcal{M}_d$ onto unit-norm normal
matrices $\mathcal{U}\mathcal{N}_d$**, concatenating the compactified gradient-flow deformation
retract onto $\mathcal{N}_d \setminus \{0\}$ with radial normalization onto
$\mathcal{U}\mathcal{N}_d$. -/
theorem unitNormalMatrices_strongDeformationRetract (d : ℕ) :
    ∃ r : C(↥(nonNilpotentMatrices d), ↥(unitNormalMatrices d)),
      (∀ x, r (ContinuousMap.inclusion unitNormalMatrices_subset_nonNilpotentMatrices x) = x) ∧
      Nonempty (((ContinuousMap.inclusion unitNormalMatrices_subset_nonNilpotentMatrices).comp
        r).HomotopyRel (.id _) {x | x.1 ∈ unitNormalMatrices d}) := by
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := normalNonzero_strongDeformationRetract_nonNilpotent d
  obtain ⟨r₂, hr₂, ⟨H₂⟩⟩ := unitNormalMatrices_strongDeformationRetract_normalNonzero d
  let i := ContinuousMap.inclusion (normalNonzero_subset_nonNilpotentMatrices (d := d))
  let j := ContinuousMap.inclusion (unitNormalMatrices_subset_normalNonzero (d := d))
  have hij : i.comp j =
      ContinuousMap.inclusion (unitNormalMatrices_subset_nonNilpotentMatrices (d := d)) :=
    ContinuousMap.ext fun _ ↦ rfl
  have hrange₁ : Set.range i = {x : ↥(nonNilpotentMatrices d) | x.1 ∈ normalMatrices d \ {0}} :=
    Set.range_inclusion (normalNonzero_subset_nonNilpotentMatrices (d := d))
  have hrange₂ : Set.range j = {x : ↥(normalMatrices d \ {0}) | x.1 ∈ unitNormalMatrices d} :=
    Set.range_inclusion (unitNormalMatrices_subset_normalNonzero (d := d))
  have hrange : Set.range (i.comp j) =
      {x : ↥(nonNilpotentMatrices d) | x.1 ∈ unitNormalMatrices d} := by
    rw [hij]
    exact Set.range_inclusion (unitNormalMatrices_subset_nonNilpotentMatrices (d := d))
  have hH₁ : (ContinuousMap.id _).HomotopicRel (i.comp r₁) (Set.range i) := by
    rw [hrange₁]
    exact ⟨H₁.symm⟩
  have hH₂ : (ContinuousMap.id _).HomotopicRel (j.comp r₂) (Set.range j) := by
    rw [hrange₂]
    exact ⟨H₂.symm⟩
  obtain ⟨H⟩ := ContinuousMap.HomotopicRel.comp_retractions hH₁ hH₂ hr₁
  rw [hrange, hij] at H
  refine ⟨r₂.comp r₁, fun x ↦ ?_, ⟨H.symm⟩⟩
  change r₂ (r₁ (i (j x))) = x
  rw [hr₁ (j x), hr₂ x]

/-- **Homotopy equivalence $\mathcal{U}\mathcal{N}_d \simeq_{\mathrm{h}} \mathcal{M}_d$** induced by
the strong deformation retraction `unitNormalMatrices_strongDeformationRetract`. -/
def unitNormalHomotopyEquivNonNilpotent (d : ℕ) :
    ↥(unitNormalMatrices d) ≃ₕ ↥(nonNilpotentMatrices d) :=
  let h := unitNormalMatrices_strongDeformationRetract d
  ContinuousMap.HomotopyEquiv.ofRetraction
    unitNormalMatrices_subset_nonNilpotentMatrices
    (Classical.choose h)
    (Classical.choose_spec h).1
    (Classical.choice (Classical.choose_spec h).2).toHomotopy

end ComplexDeformationRetract

/-! ### Real Strong Deformation Retractions and Homotopy Equivalence -/

section RealDeformationRetract

private def complexToRealMatrixCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.map Complex.re
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }

@[simp]
private lemma complexToRealMatrixCLM_realToComplex (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    complexToRealMatrixCLM d (realToComplexMatrix d R) = R := by
  ext i j
  simp [complexToRealMatrixCLM]

private lemma realToComplex_complexToRealMatrixCLM {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsRealMatrix M) :
    realToComplexMatrix d (complexToRealMatrixCLM d M) = M := by
  ext i j
  apply Complex.ext
  · simp [complexToRealMatrixCLM]
  · simpa [complexToRealMatrixCLM] using (hM i j).symm

/-- Asymptotic limit $A_\infty \in M_d(\mathbb{R})$ of the negative gradient flow initialized at a
real matrix $R \in M_d(\mathbb{R})$. -/
def realEnergyFlowLimit (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (energyFlowLimit d (realToComplexMatrix d R)).map Complex.re

/-- Definitional expansion of `realEnergyFlowLimit`. -/
theorem realEnergyFlowLimit_def (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    realEnergyFlowLimit d R = (energyFlowLimit d (realToComplexMatrix d R)).map Complex.re := by
  rfl

/-- `realToComplexMatrix` intertwines `realEnergyFlowLimit` with `energyFlowLimit`. -/
@[simp]
theorem realToComplexMatrix_realEnergyFlowLimit (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    realToComplexMatrix d (realEnergyFlowLimit d R) =
      energyFlowLimit d (realToComplexMatrix d R) :=
  realToComplex_complexToRealMatrixCLM
    (energyFlowLimit_isRealMatrix (isRealMatrix_realToComplexMatrix R))

/-- Continuity of `realEnergyFlowLimit`. -/
theorem continuous_realEnergyFlowLimit (d : ℕ) : Continuous (realEnergyFlowLimit d) :=
  (complexToRealMatrixCLM d).continuous.comp
    ((continuous_energyFlowLimit d).comp (realToComplexMatrix d).continuous)

/-- Compactified negative gradient flow on $[0, 1] \times M_d(\mathbb{R})$. -/
def realCompactifiedEnergyFlow (d : ℕ) (p : unitInterval × Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (compactifiedEnergyFlow d (p.1, realToComplexMatrix d p.2)).map Complex.re

/-- Definitional expansion of `realCompactifiedEnergyFlow`. -/
theorem realCompactifiedEnergyFlow_def (d : ℕ) (p : unitInterval × Matrix (Fin d) (Fin d) ℝ) :
    realCompactifiedEnergyFlow d p =
      (compactifiedEnergyFlow d (p.1, realToComplexMatrix d p.2)).map Complex.re := by
  rfl

private lemma isRealMatrix_compactifiedEnergyFlow_real (d : ℕ) (s : unitInterval)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    IsRealMatrix (compactifiedEnergyFlow d (s, realToComplexMatrix d R)) := by
  rw [compactifiedEnergyFlow_def]
  split_ifs with hs
  · exact energyFlow_isRealMatrix (isRealMatrix_realToComplexMatrix R)
      (div_nonneg s.2.1 (sub_pos.mpr hs).le)
  · exact energyFlowLimit_isRealMatrix (isRealMatrix_realToComplexMatrix R)

private lemma realToComplex_realCompactifiedEnergyFlow (d : ℕ) (s : unitInterval)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    realToComplexMatrix d (realCompactifiedEnergyFlow d (s, R)) =
      compactifiedEnergyFlow d (s, realToComplexMatrix d R) :=
  realToComplex_complexToRealMatrixCLM (isRealMatrix_compactifiedEnergyFlow_real d s R)

/-- Joint continuity of `realCompactifiedEnergyFlow` on $[0, 1] \times M_d(\mathbb{R})$. -/
theorem continuous_realCompactifiedEnergyFlow (d : ℕ) :
    Continuous (realCompactifiedEnergyFlow d) :=
  (complexToRealMatrixCLM d).continuous.comp
    ((continuous_compactifiedEnergyFlow d).comp
      (continuous_fst.prodMk ((realToComplexMatrix d).continuous.comp continuous_snd)))

private lemma realCompactifiedEnergyFlow_zero (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    realCompactifiedEnergyFlow d (0, R) = R :=
  (realToComplexMatrix d).injective (by
    rw [realToComplex_realCompactifiedEnergyFlow, compactifiedEnergyFlow_zero])

private lemma realCompactifiedEnergyFlow_one (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    realCompactifiedEnergyFlow d (1, R) = realEnergyFlowLimit d R := by
  simp [realCompactifiedEnergyFlow, realEnergyFlowLimit]

private lemma realEnergyFlowLimit_mem_realNormalMatrices (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) :
    realEnergyFlowLimit d R ∈ realNormalMatrices d := by
  rw [mem_realNormalMatrices_iff, ← isStarNormal_realToComplexMatrix_iff (d := d),
    realToComplexMatrix_realEnergyFlowLimit]
  exact energyFlowLimit_mem_normalMatrices d (realToComplexMatrix d R)

private lemma realCompactifiedEnergyFlow_eq_self_of_mem_realNormalMatrices {d : ℕ}
    (s : unitInterval) {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ realNormalMatrices d) :
    realCompactifiedEnergyFlow d (s, R) = R := by
  apply (realToComplexMatrix d).injective
  rw [realToComplex_realCompactifiedEnergyFlow]
  exact compactifiedEnergyFlow_eq_self_of_mem_normalMatrices s
    ((isStarNormal_realToComplexMatrix_iff R).mpr hR)

private lemma realEnergyFlowLimit_eq_self_of_mem_realNormalMatrices {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ realNormalMatrices d) :
    realEnergyFlowLimit d R = R := by
  rw [← realCompactifiedEnergyFlow_one]
  exact realCompactifiedEnergyFlow_eq_self_of_mem_realNormalMatrices 1 hR

private lemma realCompactifiedEnergyFlow_not_isNilpotent {d : ℕ} (s : unitInterval)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : ¬IsNilpotent R) :
    ¬IsNilpotent (realCompactifiedEnergyFlow d (s, R)) := by
  rw [← isNilpotent_realToComplexMatrix_iff (d := d), realToComplex_realCompactifiedEnergyFlow]
  exact compactifiedEnergyFlow_not_isNilpotent s fun hnil ↦
    hR ((isNilpotent_realToComplexMatrix_iff R).mp hnil)

private lemma realEnergyFlowLimit_ne_zero_of_not_isNilpotent {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : ¬IsNilpotent R) :
    realEnergyFlowLimit d R ≠ 0 := by
  intro h0
  have hnil := realCompactifiedEnergyFlow_not_isNilpotent 1 hR
  rw [realCompactifiedEnergyFlow_one, h0] at hnil
  exact hnil IsNilpotent.zero

private lemma realNormalNonzero_subset_realNonNilpotentMatrices {d : ℕ} :
    realNormalMatrices d \ {0} ⊆ realNonNilpotentMatrices d := by
  rintro R ⟨hR_norm, hR_ne⟩
  rw [mem_realNonNilpotentMatrices_iff, ← isNilpotent_realToComplexMatrix_iff (d := d)]
  refine normalNonzero_subset_nonNilpotentMatrices ⟨(isStarNormal_realToComplexMatrix_iff R).mpr
    hR_norm, fun h0 ↦ hR_ne ((realToComplexMatrix d).injective (by simpa using h0))⟩

private lemma realUnitNormalMatrices_subset_realNormalNonzero {d : ℕ} :
    realUnitNormalMatrices d ⊆ realNormalMatrices d \ {0} := by
  rintro R ⟨hR_unit, hR_norm⟩
  refine ⟨hR_norm, fun h0 ↦ ?_⟩
  rw [mem_realUnitSphereMatrices_iff, h0, norm_zero] at hR_unit
  exact zero_ne_one hR_unit

/-- Every real unit-norm normal matrix is non-nilpotent:
$\mathcal{U}\mathcal{N}_d^{\mathbb{R}} \subseteq \mathcal{M}_d^{\mathbb{R}}$. -/
theorem realUnitNormalMatrices_subset_realNonNilpotentMatrices {d : ℕ} :
    realUnitNormalMatrices d ⊆ realNonNilpotentMatrices d :=
  realUnitNormalMatrices_subset_realNormalNonzero.trans
    realNormalNonzero_subset_realNonNilpotentMatrices

/-- **Strong deformation retraction of $M_d(\mathbb{R})$ onto $\mathcal{N}_d^{\mathbb{R}}$**
induced by `realCompactifiedEnergyFlow`. -/
theorem realNormalMatrices_strongDeformationRetract (d : ℕ) :
    ∃ r : C(Matrix (Fin d) (Fin d) ℝ, ↥(realNormalMatrices d)),
      (∀ x : ↥(realNormalMatrices d), r x = x) ∧
      Nonempty ((ContinuousMap.id (Matrix (Fin d) (Fin d) ℝ)).HomotopyRel
        ((ContinuousMap.subtypeVal (realNormalMatrices d)).comp r) (realNormalMatrices d)) :=
  TauCeti.exists_strong_deformation_retraction_of_homotopy
    (continuous_realCompactifiedEnergyFlow d)
    (realCompactifiedEnergyFlow_zero d)
    (fun x ↦ by
      rw [realCompactifiedEnergyFlow_one]
      exact realEnergyFlowLimit_mem_realNormalMatrices d x)
    (fun s _ hx ↦ realCompactifiedEnergyFlow_eq_self_of_mem_realNormalMatrices s hx)

private lemma realNormalNonzero_strongDeformationRetract_realNonNilpotent (d : ℕ) :
    ∃ r : C(↥(realNonNilpotentMatrices d), ↥(realNormalMatrices d \ {0})),
      (∀ x, r (ContinuousMap.inclusion realNormalNonzero_subset_realNonNilpotentMatrices x) = x) ∧
      Nonempty (((ContinuousMap.inclusion realNormalNonzero_subset_realNonNilpotentMatrices).comp
        r).HomotopyRel (.id _) {x | x.1 ∈ realNormalMatrices d \ {0}}) := by
  let r : C(↥(realNonNilpotentMatrices d), ↥(realNormalMatrices d \ {0})) :=
    ⟨fun x ↦ ⟨realEnergyFlowLimit d x.1,
      ⟨realEnergyFlowLimit_mem_realNormalMatrices d x.1,
       realEnergyFlowLimit_ne_zero_of_not_isNilpotent x.2⟩⟩,
     ((continuous_realEnergyFlowLimit d).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨r, fun x ↦ Subtype.ext (realEnergyFlowLimit_eq_self_of_mem_realNormalMatrices x.2.1),
    ⟨?_⟩⟩
  refine ContinuousMap.HomotopyRel.symm
    { toFun := fun p ↦ ⟨realCompactifiedEnergyFlow d (p.1, p.2.1),
        realCompactifiedEnergyFlow_not_isNilpotent p.1 p.2.2⟩
      continuous_toFun :=
        ((continuous_realCompactifiedEnergyFlow d).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (realCompactifiedEnergyFlow_zero d x.1)
      map_one_left := fun x ↦ Subtype.ext (realCompactifiedEnergyFlow_one d x.1)
      prop' := fun s x hx ↦
        Subtype.ext (realCompactifiedEnergyFlow_eq_self_of_mem_realNormalMatrices s hx.1) }

private lemma realUnitNormal_strongDeformationRetract_realNormalNonzero (d : ℕ) :
    ∃ r : C(↥(realNormalMatrices d \ {0}), ↥(realUnitNormalMatrices d)),
      (∀ x, r (ContinuousMap.inclusion realUnitNormalMatrices_subset_realNormalNonzero x) = x) ∧
      Nonempty (((ContinuousMap.inclusion realUnitNormalMatrices_subset_realNormalNonzero).comp
        r).HomotopyRel (.id _) {x | x.1 ∈ realUnitNormalMatrices d}) := by
  have hmem (x : ↥(realNormalMatrices d \ {0})) : ‖x.1‖⁻¹ • x.1 ∈ realUnitNormalMatrices d := by
    have hne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2.2
    refine ⟨?_, isStarNormal_smul_real _ x.2.1⟩
    rw [mem_realUnitSphereMatrices_iff, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr x.2.2)), inv_mul_cancel₀ hne]
  let r : C(↥(realNormalMatrices d \ {0}), ↥(realUnitNormalMatrices d)) :=
    ⟨fun x ↦ ⟨‖x.1‖⁻¹ • x.1, hmem x⟩, by
      have hinv : Continuous fun x : ↥(realNormalMatrices d \ {0}) ↦ ‖x.1‖⁻¹ :=
        continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.2.2
      exact (hinv.smul continuous_subtype_val).subtype_mk hmem⟩
  refine ⟨r, fun x ↦ Subtype.ext (by
    change ‖x.1‖⁻¹ • x.1 = x.1
    rw [mem_realUnitSphereMatrices_iff.mp x.2.1, inv_one, one_smul]), ⟨?_⟩⟩
  refine ContinuousMap.HomotopyRel.symm
    { toFun := fun p ↦
        ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹) • p.2.1,
         ⟨isStarNormal_smul_real _ p.2.2.1,
          smul_ne_zero (radialScalar_pos p.1 p.2.2.2).ne' p.2.2.2⟩⟩
      continuous_toFun := by
        have hsc : Continuous fun p : unitInterval × ↥(realNormalMatrices d \ {0}) ↦
            (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖p.2.1‖⁻¹ :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (((continuous_subtype_val.comp continuous_snd).norm).inv₀
                fun p ↦ norm_ne_zero_iff.mpr p.2.2.2))
        have hval : Continuous fun p : unitInterval × ↥(realNormalMatrices d \ {0}) ↦ p.2.1 :=
          continuous_subtype_val.comp continuous_snd
        exact (hsc.smul hval).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (by simp)
      map_one_left := fun x ↦ Subtype.ext (by
        change (1 - (1 : ℝ) + (1 : ℝ) * ‖x.1‖⁻¹) • x.1 = ‖x.1‖⁻¹ • x.1
        simp)
      prop' := fun s x hx ↦ Subtype.ext (by
        change ((1 - (s : ℝ)) + (s : ℝ) * ‖x.1‖⁻¹) • x.1 = x.1
        rw [mem_realUnitSphereMatrices_iff.mp hx.1, inv_one, mul_one, sub_add_cancel, one_smul]) }

/-- **Strong deformation retraction of real non-nilpotent matrices $\mathcal{M}_d^{\mathbb{R}}$
onto real unit-norm normal matrices $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$**. -/
theorem realUnitNormalMatrices_strongDeformationRetract (d : ℕ) :
    ∃ r : C(↥(realNonNilpotentMatrices d), ↥(realUnitNormalMatrices d)),
      (∀ x,
        r (ContinuousMap.inclusion realUnitNormalMatrices_subset_realNonNilpotentMatrices x) =
          x) ∧
      Nonempty
        (((ContinuousMap.inclusion realUnitNormalMatrices_subset_realNonNilpotentMatrices).comp
          r).HomotopyRel (.id _) {x | x.1 ∈ realUnitNormalMatrices d}) := by
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := realNormalNonzero_strongDeformationRetract_realNonNilpotent d
  obtain ⟨r₂, hr₂, ⟨H₂⟩⟩ := realUnitNormal_strongDeformationRetract_realNormalNonzero d
  let i := ContinuousMap.inclusion (realNormalNonzero_subset_realNonNilpotentMatrices (d := d))
  let j := ContinuousMap.inclusion (realUnitNormalMatrices_subset_realNormalNonzero (d := d))
  have hij : i.comp j =
      ContinuousMap.inclusion (realUnitNormalMatrices_subset_realNonNilpotentMatrices (d := d)) :=
    ContinuousMap.ext fun _ ↦ rfl
  have hrange₁ :
      Set.range i = {x : ↥(realNonNilpotentMatrices d) | x.1 ∈ realNormalMatrices d \ {0}} :=
    Set.range_inclusion (realNormalNonzero_subset_realNonNilpotentMatrices (d := d))
  have hrange₂ :
      Set.range j = {x : ↥(realNormalMatrices d \ {0}) | x.1 ∈ realUnitNormalMatrices d} :=
    Set.range_inclusion (realUnitNormalMatrices_subset_realNormalNonzero (d := d))
  have hrange : Set.range (i.comp j) =
      {x : ↥(realNonNilpotentMatrices d) | x.1 ∈ realUnitNormalMatrices d} := by
    rw [hij]
    exact Set.range_inclusion (realUnitNormalMatrices_subset_realNonNilpotentMatrices (d := d))
  have hH₁ : (ContinuousMap.id _).HomotopicRel (i.comp r₁) (Set.range i) := by
    rw [hrange₁]
    exact ⟨H₁.symm⟩
  have hH₂ : (ContinuousMap.id _).HomotopicRel (j.comp r₂) (Set.range j) := by
    rw [hrange₂]
    exact ⟨H₂.symm⟩
  obtain ⟨H⟩ := ContinuousMap.HomotopicRel.comp_retractions hH₁ hH₂ hr₁
  rw [hrange, hij] at H
  refine ⟨r₂.comp r₁, fun x ↦ ?_, ⟨H.symm⟩⟩
  change r₂ (r₁ (i (j x))) = x
  rw [hr₁ (j x), hr₂ x]

/-- **Homotopy equivalence $\mathcal{U}\mathcal{N}_d^{\mathbb{R}} \simeq_{\mathrm{h}}
\mathcal{M}_d^{\mathbb{R}}$** induced by `realUnitNormalMatrices_strongDeformationRetract`. -/
def realUnitNormalHomotopyEquivRealNonNilpotent (d : ℕ) :
    ↥(realUnitNormalMatrices d) ≃ₕ ↥(realNonNilpotentMatrices d) :=
  let h := realUnitNormalMatrices_strongDeformationRetract d
  ContinuousMap.HomotopyEquiv.ofRetraction
    realUnitNormalMatrices_subset_realNonNilpotentMatrices
    (Classical.choose h)
    (Classical.choose_spec h).1
    (Classical.choice (Classical.choose_spec h).2).toHomotopy

end RealDeformationRetract

end Papers.arxiv_2405_06190

end
