module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Papers.arxiv_2402_08288.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.EmpiricalProcess.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Small-Ball Method, Ellipsoid Rademacher Bound, and Trimmed Distance Oracle

Core empirical-process and order-statistic primitives for the `L₂` isomorphic distance oracle in
Pedro Abdalla and Shahar Mendelson, *Covariance estimation with direction dependence accuracy*
(`arXiv:2402.08288`, Section 4).

## Main declarations

* `smallBallRamp`: piecewise-linear `1 / A`-Lipschitz ramp interpolating between `1(s ≥ 2A)` and
  `1(s ≥ A)`.
* `small_ball_method_compl`, `small_ball_method`: Theorem `thm:smallball`
  (Koltchinskii–Mendelson small-ball lower bound) under standard Lean axioms.
* `ellipsoid_rademacher_bound`: Rademacher complexity bound over `B_2^d ∩ √M D` in the covariance
  eigenbasis (`main.tex:692-706`).
* `paley_zygmund_l4_l2`: Paley–Zygmund small-ball lower bound under `L₄–L₂` equivalence.
* `trimKeepCount`, `trimmedOracle`: trimmed-mean distance oracle `ψ̂(u)` (`main.tex:649-653`) with
  homogeneity, continuity, measurability, and indicator-count bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2402_08288

/-! ### 1. Piecewise-Linear Small-Ball Ramp and Separable Supremum Helpers -/

/-- Piecewise-linear `1 / A`-Lipschitz ramp `ψ_A(s) = max 0 (min 1 ((s - A) / A))` satisfying
`1(s ≥ 2A) ≤ ψ_A(s) ≤ 1(s ≥ A)`. -/
noncomputable def smallBallRamp (A s : ℝ) : ℝ :=
  max 0 (min 1 ((s - A) / A))

lemma smallBallRamp_def (A s : ℝ) :
    smallBallRamp A s = max 0 (min 1 ((s - A) / A)) := rfl

lemma smallBallRamp_nonneg (A s : ℝ) : 0 ≤ smallBallRamp A s :=
  le_max_left _ _

lemma smallBallRamp_le_one (A s : ℝ) : smallBallRamp A s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma smallBallRamp_eq_zero_of_le {A s : ℝ} (hA : 0 < A) (hs : s ≤ A) :
    smallBallRamp A s = 0 := by
  rw [smallBallRamp_def]
  have hle : (s - A) / A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
  rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]

lemma smallBallRamp_eq_one_of_le {A s : ℝ} (hA : 0 < A) (hs : 2 * A ≤ s) :
    smallBallRamp A s = 1 := by
  rw [smallBallRamp_def]
  have hge : 1 ≤ (s - A) / A := by rw [le_div_iff₀ hA]; linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

lemma indicator_le_smallBallRamp {A s : ℝ} (hA : 0 < A) :
    (if 2 * A ≤ s then (1 : ℝ) else 0) ≤ smallBallRamp A s := by
  split_ifs with h
  · rw [smallBallRamp_eq_one_of_le hA h]
  · exact smallBallRamp_nonneg A s

lemma smallBallRamp_le_indicator {A s : ℝ} (hA : 0 < A) :
    smallBallRamp A s ≤ if A ≤ s then (1 : ℝ) else 0 := by
  split_ifs with h
  · exact smallBallRamp_le_one A s
  · rw [smallBallRamp_eq_zero_of_le hA (le_of_not_ge h)]

lemma abs_smallBallRamp_sub_le {A : ℝ} (hA : 0 < A) (a b : ℝ) :
    |smallBallRamp A a - smallBallRamp A b| ≤ A⁻¹ * |a - b| := by
  rw [smallBallRamp_def, smallBallRamp_def, max_comm 0, max_comm 0]
  have h1 := abs_max_sub_max_le_abs (min 1 ((a - A) / A)) (min 1 ((b - A) / A)) 0
  have h2 : |min (1 : ℝ) ((a - A) / A) - min 1 ((b - A) / A)| ≤
      |(a - A) / A - (b - A) / A| := by
    rcases le_total 1 ((a - A) / A) with ha | ha <;> rcases le_total 1 ((b - A) / A) with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]
      exact (by linarith : 1 - (b - A) / A ≤ (a - A) / A - (b - A) / A).trans (le_abs_self _)
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith)]
      exact (by linarith : -((a - A) / A - 1) ≤ -((a - A) / A - (b - A) / A)).trans (neg_le_abs _)
    · rw [min_eq_right ha, min_eq_right hb]
  have h3 : (a - A) / A - (b - A) / A = A⁻¹ * (a - b) := by
    field_simp [hA.ne']; ring
  calc |max (min 1 ((a - A) / A)) 0 - max (min 1 ((b - A) / A)) 0|
      ≤ |(a - A) / A - (b - A) / A| := h1.trans h2
    _ = A⁻¹ * |a - b| := by rw [h3, abs_mul, abs_of_pos (inv_pos.mpr hA)]

lemma continuous_smallBallRamp (A : ℝ) : Continuous (smallBallRamp A) := by
  unfold smallBallRamp; fun_prop

lemma exists_countable_dense_subset {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ T₀ : Set (EuclideanSpace ℝ (Fin d)), T₀ ⊆ T ∧ T₀.Countable ∧ T ⊆ closure T₀ := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense T
  refine ⟨Subtype.val '' S, ?_, hSc.image _, ?_⟩
  · rintro _ ⟨u, _, rfl⟩; exact u.2
  · intro u hu
    exact (continuous_subtype_val.closure_preimage_subset (Subtype.val '' S))
      ((closure_mono (Set.subset_preimage_image Subtype.val S)) (hSd ⟨u, hu⟩))

lemma sSup_image_eq_of_dense {d : ℕ} {T T₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : T₀ ⊆ T) (hdense : T ⊆ closure T₀) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hbdd : BddAbove (f '' T)) :
    sSup (f '' T) = sSup (f '' T₀) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [Set.subset_empty_iff.mp hsub]
  have hT0ne : T₀.Nonempty := by
    obtain ⟨u, hu⟩ := hTne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have := hdense hu; simp [hempty] at this
  refine le_antisymm ?_ (csSup_le_csSup hbdd (hT0ne.image f) (Set.image_mono hsub))
  refine csSup_le (hTne.image f) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hbdd₀ : BddAbove (f '' T₀) := hbdd.mono (Set.image_mono hsub)
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin d) | f v ≤ sSup (f '' T₀)} :=
    isClosed_le hf continuous_const
  exact (hclosed.closure_subset_iff.mpr fun v hv ↦ le_csSup hbdd₀ ⟨v, hv, rfl⟩) (hdense hu)

lemma measureReal_compl_le_imp {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {s : Set α} {δ : ℝ} (h : P.real sᶜ ≤ δ) :
    1 - δ ≤ P.real s := by
  have huniv : P.real Set.univ ≤ P.real s + P.real sᶜ := by
    rw [← Set.union_compl_self s]; exact measureReal_union_le s sᶜ
  rw [probReal_univ] at huniv
  linarith

private lemma univ_pi_units_congr {N : ℕ} (d₁ d₂ : DecidableEq (Fin N)) :
    @Finset.univ (Fin N → ℤˣ) (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (Fin N → ℤˣ) (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext; simp

private lemma absEmpRad_eq_expect {α : Type*} {N : ℕ} (ℱ : Set (α → ℝ)) (x : Fin N → α) :
    absEmpiricalRademacherComplexity ℱ x =
      𝔼 ε : Fin N → ℤˣ, sSup ((fun f : α → ℝ ↦
        |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ) := by
  rw [absEmpiricalRademacherComplexity_def,
    univ_pi_units_congr (Classical.decEq (Fin N)) (inferInstance : DecidableEq (Fin N))]

private lemma continuous_integral_smallBallRamp_abs_inner {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (A : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ∫ y, smallBallRamp A |⟪y, u⟫| ∂μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro u
    exact ((continuous_smallBallRamp A).comp
      (continuous_abs.comp (continuous_id.inner continuous_const))).aestronglyMeasurable
  · intro u
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (smallBallRamp_nonneg A _)]
    exact smallBallRamp_le_one A _
  · exact ae_of_all _ fun y ↦
      (continuous_smallBallRamp A).comp (continuous_abs.comp (continuous_const.inner continuous_id))

lemma integrable_absEmpiricalRademacher_linear {d N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ1 : MemLp id 1 μ) {T₀ : Set (EuclideanSpace ℝ (Fin d))} (hT₀_count : T₀.Countable)
    {R : ℝ} (hR : 0 ≤ R) (hT₀_bdd : ∀ u ∈ T₀, ‖u‖ ≤ R) :
    Integrable (absEmpiricalRademacherComplexity
      ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T₀))
      (Measure.pi (fun _ : Fin N ↦ μ)) := by
  set ℱ₀ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (fun u y ↦ ⟪y, u⟫) '' T₀
  have hmeas : Measurable (absEmpiricalRademacherComplexity (κ := Fin N) ℱ₀) :=
    measurable_absEmpiricalRademacherComplexity (hT₀_count.image _)
      (by rintro _ ⟨u, _, rfl⟩; exact (continuous_id.inner continuous_const).measurable)
  have hbound_int : Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, R * ‖x i‖) (Measure.pi (fun _ : Fin N ↦ μ)) := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    exact (integrable_comp_eval (μ := fun _ : Fin N ↦ μ)
      (memLp_one_iff_integrable.mp hμ1).norm).const_mul R
  refine hbound_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (absEmpiricalRademacherComplexity_nonneg ℱ₀ x)]
  rcases T₀.eq_empty_or_nonempty with rfl | hne
  · simp only [ℱ₀, Set.image_empty, absEmpiricalRademacherComplexity_empty]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg hR (norm_nonneg _))
  rw [absEmpRad_eq_expect]
  refine Finset.expect_le Finset.univ_nonempty fun ε _ ↦ csSup_le ((hne.image _).image _) ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  simp only [Fintype.card_fin]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  calc |∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, u⟫|
      ≤ ∑ i : Fin N, |((ε i : ℤ) : ℝ) * ⟪x i, u⟫| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, |⟪x i, u⟫| := Finset.sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    _ ≤ ∑ i : Fin N, R * ‖x i‖ := Finset.sum_le_sum fun i _ ↦ by
        calc |⟪x i, u⟫| ≤ ‖x i‖ * ‖u‖ := abs_real_inner_le_norm (x i) u
          _ ≤ ‖x i‖ * R := mul_le_mul_of_nonneg_left (hT₀_bdd u hu) (norm_nonneg _)
          _ = R * ‖x i‖ := mul_comm _ _

lemma absEmpiricalRademacher_linear_eq_of_dense {d N : ℕ}
    {T T₀ : Set (EuclideanSpace ℝ (Fin d))} (hsub : T₀ ⊆ T) (hdense : T ⊆ closure T₀)
    {R : ℝ} (hT_bdd : ∀ u ∈ T, ‖u‖ ≤ R) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    absEmpiricalRademacherComplexity ((fun u y ↦ ⟪y, u⟫) '' T) x =
      absEmpiricalRademacherComplexity ((fun u y ↦ ⟪y, u⟫) '' T₀) x := by
  rw [absEmpRad_eq_expect, absEmpRad_eq_expect]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      (fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
        |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * f (x i)|) ''
          ((fun u y ↦ ⟪y, u⟫) '' S) =
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, u⟫|) '' S := by
    intro S; rw [← Set.image_comp]; rfl
  rw [himg T, himg T₀]
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
      |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, u⟫|) := by fun_prop
  have hbdd : BddAbove ((fun u : EuclideanSpace ℝ (Fin d) ↦
      |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, u⟫|) '' T) := by
    refine ⟨(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, R * ‖x i‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc |∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, u⟫|
        ≤ ∑ i : Fin N, |((ε i : ℤ) : ℝ) * ⟪x i, u⟫| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, |⟪x i, u⟫| := Finset.sum_congr rfl fun i _ ↦ by
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      _ ≤ ∑ i : Fin N, R * ‖x i‖ := Finset.sum_le_sum fun i _ ↦ by
          calc |⟪x i, u⟫| ≤ ‖x i‖ * ‖u‖ := abs_real_inner_le_norm (x i) u
            _ ≤ ‖x i‖ * R := mul_le_mul_of_nonneg_left (hT_bdd u hu) (norm_nonneg _)
            _ = R * ‖x i‖ := mul_comm _ _
  exact sSup_image_eq_of_dense hsub hdense hcont hbdd

lemma populationRademacher_comp_lip_le {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ1 : MemLp id 1 μ)
    {T T₀ : Set (EuclideanSpace ℝ (Fin d))} (hsub : T₀ ⊆ T) (hcount : T₀.Countable)
    (hdense : T ⊆ closure T₀) (hT_ball : T ⊆ unitBall d) {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ s, |φ s| ≤ 1)
    (hφ_lip : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    populationRademacherComplexity (Fin N) μ
        ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ φ ⟪y, u⟫) '' T₀) ≤
      L * absPopulationRademacherComplexity (Fin N) μ
        ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set 𝒢₀ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (fun u y ↦ φ ⟪y, u⟫) '' T₀
  set ℱ₀ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (fun u y ↦ ⟪y, u⟫) '' T₀
  set ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (fun u y ↦ ⟪y, u⟫) '' T
  have hT_norm : ∀ u ∈ T, ‖u‖ ≤ 1 := fun u hu ↦ mem_unitBall_iff.mp (hT_ball hu)
  have hcontr : ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
      empiricalRademacherComplexity 𝒢₀ x ≤ L * absEmpiricalRademacherComplexity ℱ x := by
    intro x
    have hℱ₀_bdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : Fin N, |f (x i)| ≤ C := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖x i‖, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ i
      calc |⟪x i, u⟫| ≤ ‖x i‖ * ‖u‖ := abs_real_inner_le_norm (x i) u
        _ ≤ ‖x i‖ * 1 := mul_le_mul_of_nonneg_left (hT_norm u (hsub hu)) (norm_nonneg _)
        _ = ‖x i‖ := mul_one _
        _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦ ‖x j‖ :=
            Finset.le_sup' (fun j : Fin N ↦ ‖x j‖) (Finset.mem_univ i)
    have h𝒢₀_eq : 𝒢₀ = (fun f y ↦ φ (f y)) '' ℱ₀ := by
      ext h
      simp only [𝒢₀, ℱ₀, Set.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨fun y ↦ ⟪y, u⟫, ⟨u, hu, rfl⟩, heq⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, heq⟩ ↦ ⟨u, hu, heq⟩⟩
    rw [h𝒢₀_eq]
    calc empiricalRademacherComplexity ((fun f y ↦ φ (f y)) '' ℱ₀) x
        ≤ L * empiricalRademacherComplexity ℱ₀ x :=
          empiricalRademacherComplexity_comp_lipschitz_le hℱ₀_bdd hL φ hφ_lip
      _ ≤ L * absEmpiricalRademacherComplexity ℱ₀ x :=
          mul_le_mul_of_nonneg_left
            (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hℱ₀_bdd) hL
      _ = L * absEmpiricalRademacherComplexity ℱ x := by
          rw [absEmpiricalRademacher_linear_eq_of_dense hsub hdense hT_norm x]
  have hrad_int : Integrable (absEmpiricalRademacherComplexity ℱ)
      (Measure.pi (fun _ : Fin N ↦ μ)) :=
    (integrable_absEmpiricalRademacher_linear hμ1 hcount zero_le_one
      fun u hu ↦ hT_norm u (hsub hu)).congr (ae_of_all _ fun x ↦
        (absEmpiricalRademacher_linear_eq_of_dense hsub hdense hT_norm x).symm)
  rw [populationRademacherComplexity_def, absPopulationRademacherComplexity_def,
    ← integral_const_mul]
  exact integral_mono
    (integrable_empiricalRademacherComplexity_of_bdd (κ := Fin N) μ (hcount.image _)
      (by
        rintro _ ⟨u, _, rfl⟩
        exact hφ_meas.comp
          ((continuous_id (X := EuclideanSpace ℝ (Fin d))).inner continuous_const).measurable)
      zero_le_one (by rintro _ ⟨u, _, rfl⟩ y; exact hφ_bdd _))
    (hrad_int.const_mul L) hcontr

/-! ### 2. Small-Ball Method (`thm:smallball`, `main.tex:730-741`) -/

/-- Complement-form Koltchinskii–Mendelson small-ball lower bound with sharp McDiarmid exponent
`exp (-2 * t ^ 2)`. -/
theorem small_ball_method_compl {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ1 : MemLp id 1 μ)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_sub : T ⊆ unitBall d)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ¬ ∀ u ∈ T,
          A * (N : ℝ)⁻¹ *
              ((Finset.univ.filter fun i : Fin N ↦ A ≤ |⟪x i, u⟫|).card : ℝ) ≥
            A * sInf ((fun v ↦ μ.real {y | 2 * A ≤ |⟪y, v⟫|}) '' T) -
              2 * absPopulationRademacherComplexity (Fin N) μ
                ((fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) '' T) -
              A * (t / Real.sqrt (N : ℝ))} ≤
      Real.exp (-2 * t ^ 2) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set π := Measure.pi (fun _ : Fin N ↦ μ)
  rcases T.eq_empty_or_nonempty with rfl | _hTne
  · simp [Real.exp_nonneg]
  obtain ⟨T₀, hT₀_sub, hT₀_count, hT₀_dense⟩ := exists_countable_dense_subset T
  set φ : ℝ → ℝ := fun s ↦ -smallBallRamp A |s|
  set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun u y ↦ φ ⟪y, u⟫
  set 𝒢₀ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := g '' T₀
  have hφ_cont : Continuous φ := ((continuous_smallBallRamp A).comp continuous_abs).neg
  have h𝒢₀_count : 𝒢₀.Countable := hT₀_count.image g
  have h𝒢₀_meas : ∀ f ∈ 𝒢₀, Measurable f := by
    rintro _ ⟨u, _, rfl⟩
    exact hφ_cont.measurable.comp (continuous_id.inner continuous_const).measurable
  have hφ_bdd : ∀ s, |φ s| ≤ 1 := fun s ↦ by
    simp only [φ, abs_neg, abs_of_nonneg (smallBallRamp_nonneg A _)]
    exact smallBallRamp_le_one A _
  have h𝒢₀_bdd : ∀ f ∈ 𝒢₀, ∀ y, |f y| ≤ 1 := by rintro _ ⟨u, _, rfl⟩ y; exact hφ_bdd _
  have h𝒢₀_osc : ∀ f ∈ 𝒢₀, ∀ a b, |f a - f b| ≤ 1 := by
    rintro _ ⟨u, _, rfl⟩ a b
    simp only [g, φ, neg_sub_neg]
    exact abs_sub_le_iff.mpr
      ⟨by linarith [smallBallRamp_nonneg A |⟪a, u⟫|, smallBallRamp_le_one A |⟪b, u⟫|],
       by linarith [smallBallRamp_nonneg A |⟪b, u⟫|, smallBallRamp_le_one A |⟪a, u⟫|]⟩
  have h𝒢₀_int : ∀ f ∈ 𝒢₀, Integrable f μ := fun f hf ↦
    Integrable.of_bound (h𝒢₀_meas f hf).aestronglyMeasurable 1
      (ae_of_all μ fun y ↦ (Real.norm_eq_abs _).trans_le (h𝒢₀_bdd f hf y))
  have hMcD := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin N) μ
    h𝒢₀_count h𝒢₀_meas h𝒢₀_int zero_lt_one h𝒢₀_osc (t := t / Real.sqrt (N : ℝ))
    (div_nonneg ht (Real.sqrt_nonneg _))
  have hexp_eq : -2 * (Fintype.card (Fin N) : ℝ) * (t / Real.sqrt (N : ℝ)) ^ 2 / 1 ^ 2 =
      -2 * t ^ 2 := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [Fintype.card_fin, one_pow, div_one, div_pow, Real.sq_sqrt hNpos.le]
    field_simp [hNpos.ne']
  rw [hexp_eq] at hMcD
  have hφ_lip : ∀ a b : ℝ, |φ a - φ b| ≤ A⁻¹ * |a - b| := fun a b ↦ by
    simp only [φ, neg_sub_neg]
    calc abs (smallBallRamp A |b| - smallBallRamp A |a|)
        = abs (smallBallRamp A |a| - smallBallRamp A |b|) := abs_sub_comm _ _
      _ ≤ A⁻¹ * abs (|a| - |b|) := abs_smallBallRamp_sub_le hA |a| |b|
      _ ≤ A⁻¹ * |a - b| :=
          mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (inv_nonneg.mpr hA.le)
  have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin N) μ
    h𝒢₀_count h𝒢₀_meas zero_le_one h𝒢₀_bdd
  have hpop := populationRademacher_comp_lip_le hN hμ1 hT₀_sub hT₀_count hT₀_dense hT_sub
    (inv_nonneg.mpr hA.le) hφ_cont.measurable hφ_bdd hφ_lip
  have hE_le : ∫ y, empiricalSupExcess μ 𝒢₀ y ∂π ≤
      2 * A⁻¹ * absPopulationRademacherComplexity (Fin N) μ
        ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T) := by linarith
  refine (measureReal_mono ?_ (measure_ne_top π _)).trans hMcD
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hlt
  push Not at hlt
  apply hx
  intro u hu
  have hexcess_u :
      empiricalExpectation x (g u) - ∫ y, g u y ∂μ ≤ empiricalSupExcess μ 𝒢₀ x := by
    set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
      empiricalExpectation x (g v) - ∫ y, g v y ∂μ
    have hψ_cont : Continuous ψ := by
      refine Continuous.sub ?_ ?_
      · simp_rw [empiricalExpectation_def]
        exact continuous_const.mul (by fun_prop)
      · have hneg : (fun v : EuclideanSpace ℝ (Fin d) ↦ ∫ y, g v y ∂μ) =
            fun v ↦ -(∫ y, smallBallRamp A |⟪y, v⟫| ∂μ) := funext fun v ↦ integral_neg _
        rw [hneg]
        exact (continuous_integral_smallBallRamp_abs_inner A).neg
    have hψ_bdd : BddAbove (ψ '' T) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      have h1 : |empiricalExpectation x (g v)| ≤ 1 := by
        rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        calc (N : ℝ)⁻¹ * |∑ i : Fin N, g v (x i)|
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |g v (x i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφ_bdd _) (by positivity)
          _ = 1 := by simp [hNpos.ne']
      have h2 : |∫ y, g v y ∂μ| ≤ 1 := by
        simpa [Real.norm_eq_abs, probReal_univ] using
          norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ))
            (ae_of_all μ fun y ↦ (Real.norm_eq_abs _).trans_le (hφ_bdd _))
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    have hsup_eq : sSup (ψ '' T) = empiricalSupExcess μ 𝒢₀ x := by
      rw [sSup_image_eq_of_dense hT₀_sub hT₀_dense hψ_cont hψ_bdd, empiricalSupExcess_def]
      congr 1
      ext r
      simp only [𝒢₀, Set.mem_image]
      exact ⟨fun ⟨v, hv, hr⟩ ↦ ⟨g v, ⟨v, hv, rfl⟩, hr⟩,
        fun ⟨_, ⟨v, hv, hf⟩, hr⟩ ↦ ⟨v, hv, by rwa [← hf] at hr⟩⟩
    rw [← hsup_eq]
    exact le_csSup hψ_bdd ⟨u, hu, rfl⟩
  have hQ_le : sInf ((fun v ↦ μ.real {y | 2 * A ≤ |⟪y, v⟫|}) '' T) ≤
      ∫ y, smallBallRamp A |⟪y, u⟫| ∂μ := by
    have hinf_le : sInf ((fun v ↦ μ.real {y | 2 * A ≤ |⟪y, v⟫|}) '' T) ≤
        μ.real {y | 2 * A ≤ |⟪y, u⟫|} :=
      csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact measureReal_nonneg⟩ ⟨u, hu, rfl⟩
    have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | 2 * A ≤ |⟪y, u⟫|} :=
      isClosed_le continuous_const (continuous_abs.comp (continuous_id.inner continuous_const))
        |>.measurableSet
    have hind_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ if 2 * A ≤ |⟪y, u⟫| then (1 : ℝ) else 0) =
        {y | 2 * A ≤ |⟪y, u⟫|}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; simp [Set.indicator_apply]
    have hind_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        if 2 * A ≤ |⟪y, u⟫| then (1 : ℝ) else 0) μ :=
      hind_eq ▸ (integrable_const (1 : ℝ)).indicator hmeas_set
    have hramp_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        smallBallRamp A |⟪y, u⟫|) μ :=
      Integrable.of_bound
        ((continuous_smallBallRamp A).comp
          (continuous_abs.comp (continuous_id.inner continuous_const))).aestronglyMeasurable
        1 (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (smallBallRamp_nonneg A _)]
          exact smallBallRamp_le_one A _)
    have hmeas_eq : μ.real {y | 2 * A ≤ |⟪y, u⟫|} =
        ∫ y, (if 2 * A ≤ |⟪y, u⟫| then (1 : ℝ) else 0) ∂μ := by
      rw [hind_eq, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one]
    exact hinf_le.trans (hmeas_eq.trans_le
      (integral_mono hind_int hramp_int fun y ↦ indicator_le_smallBallRamp hA))
  have hemp_le :
      (N : ℝ)⁻¹ * ∑ i : Fin N, smallBallRamp A |⟪x i, u⟫| ≤
        (N : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin N ↦ A ≤ |⟪x i, u⟫|).card : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      smallBallRamp_le_indicator (s := |⟪x i, u⟫|) hA
  have hgu_exp : empiricalExpectation x (g u) =
      -((N : ℝ)⁻¹ * ∑ i : Fin N, smallBallRamp A |⟪x i, u⟫|) := by
    rw [empiricalExpectation_def, Fintype.card_fin]
    simp only [g, φ, Finset.sum_neg_distrib, mul_neg]
  have hgu_int : ∫ y, g u y ∂μ = -(∫ y, smallBallRamp A |⟪y, u⟫| ∂μ) := integral_neg _
  rw [hgu_exp, hgu_int] at hexcess_u
  have hstep :
      (N : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin N ↦ A ≤ |⟪x i, u⟫|).card : ℝ) ≥
        sInf ((fun v ↦ μ.real {y | 2 * A ≤ |⟪y, v⟫|}) '' T) -
          2 * A⁻¹ * absPopulationRademacherComplexity (Fin N) μ
            ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T) -
          t / Real.sqrt (N : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep hA.le
  have hA_cancel : A * (2 * A⁻¹ * absPopulationRademacherComplexity (Fin N) μ
      ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T)) =
      2 * absPopulationRademacherComplexity (Fin N) μ
        ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) '' T) := by
    field_simp [hA.ne']
  linarith

/-- Theorem `thm:smallball` (`main.tex:730-741`): Koltchinskii–Mendelson small-ball lower
bound on `T ⊆ B_2^d`. -/
theorem small_ball_method {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ1 : MemLp id 1 μ)
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_sub : T ⊆ unitBall d)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    1 - Real.exp (-t ^ 2 / 2) ≤
      (Measure.pi (fun _ : Fin N ↦ μ)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ T,
            A * (N : ℝ)⁻¹ *
                ((Finset.univ.filter fun i : Fin N ↦ A ≤ |⟪x i, u⟫|).card : ℝ) ≥
              A * sInf ((fun v ↦ μ.real {y | 2 * A ≤ |⟪y, v⟫|}) '' T) -
                2 * absPopulationRademacherComplexity (Fin N) μ
                  ((fun v (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, v⟫) '' T) -
                A * (t / Real.sqrt (N : ℝ))} :=
  measureReal_compl_le_imp ((small_ball_method_compl hN hμ1 hT_sub hA ht).trans
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])))

/-! ### 3. Ellipsoid Rademacher Complexity Bound (`main.tex:692-706`) -/

private lemma expect_sq_rademacher_sum {N : ℕ} (v : Fin N → ℝ) :
    (𝔼 ε : Fin N → ℤˣ, (∑ i : Fin N, ((ε i : ℤ) : ℝ) * v i) ^ 2) = ∑ i : Fin N, v i ^ 2 := by
  have hsq : ∀ ε : Fin N → ℤˣ, (∑ i : Fin N, ((ε i : ℤ) : ℝ) * v i) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * (v i * v j) := fun ε ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsq, Finset.expect_sum_comm, ← Finset.expect_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hone : ∀ ε : Fin N → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [hone, Finset.expect_const Finset.univ_nonempty]
    ring
  · intro j _ hji
    let swap_i : (Fin N → ℤˣ) ≃ (Fin N → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε i (-ε i)
        invFun := fun ε ↦ Function.update ε i (-ε i)
        left_inv := fun ε ↦ by
          ext k; by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk]
        right_inv := fun ε ↦ by
          ext k; by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk] }
    have hzero : (𝔼 ε : Fin N → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = 0 := by
      have hneg : (𝔼 ε : Fin N → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
          -(𝔼 ε : Fin N → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
        rw [← Finset.expect_neg_distrib]
        refine Fintype.expect_equiv swap_i _ _ fun ε ↦ ?_
        simp [swap_i, Function.update_of_ne hji]
      linarith
    rw [hzero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma expect_sqrt_le_sqrt_expect {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) :
    (𝔼 i : ι, Real.sqrt (g i)) ≤ Real.sqrt (𝔼 i : ι, g i) := by
  set m := 𝔼 i : ι, Real.sqrt (g i)
  have hm : 0 ≤ m := Finset.expect_nonneg fun i _ ↦ Real.sqrt_nonneg (g i)
  have hvar : 0 ≤ 𝔼 i : ι, (Real.sqrt (g i) - m) ^ 2 :=
    Finset.expect_nonneg fun i _ ↦ sq_nonneg _
  have hexp : (𝔼 i : ι, (Real.sqrt (g i) - m) ^ 2) = (𝔼 i : ι, g i) - m ^ 2 := by
    have hpt : ∀ i : ι, (Real.sqrt (g i) - m) ^ 2 = g i - 2 * m * Real.sqrt (g i) + m ^ 2 :=
      fun i ↦ by rw [sub_sq, Real.sq_sqrt (hg i)]; ring
    simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty]
    change (𝔼 i : ι, g i) - 2 * m * m + m ^ 2 = (𝔼 i : ι, g i) - m ^ 2
    ring
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ Real.sqrt (𝔼 i : ι, g i) := Real.sqrt_le_sqrt (by linarith)

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g P) :
    ∫ ω, Real.sqrt (g ω) ∂P ≤ Real.sqrt (∫ ω, g ω ∂P) := by
  have hsqrt_mem : MemLp (fun ω ↦ Real.sqrt (g ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)]
    exact hg_int.congr (ae_of_all _ fun ω ↦ (Real.sq_sqrt (hg_nn ω)).symm)
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (g ω)) P := hsqrt_mem.integrable one_le_two
  set m := ∫ ω, Real.sqrt (g ω) ∂P
  have hm : 0 ≤ m := integral_nonneg fun ω ↦ Real.sqrt_nonneg (g ω)
  have hvar : 0 ≤ ∫ ω, (Real.sqrt (g ω) - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (Real.sqrt (g ω) - m) ^ 2 ∂P = (∫ ω, g ω ∂P) - m ^ 2 := by
    have hpt : (fun ω ↦ (Real.sqrt (g ω) - m) ^ 2) =
        fun ω ↦ (g ω - 2 * m * Real.sqrt (g ω)) + m ^ 2 := funext fun ω ↦ by
      rw [sub_sq, Real.sq_sqrt (hg_nn ω)]; ring
    rw [hpt, integral_add (f := fun ω ↦ g ω - 2 * m * Real.sqrt (g ω))
      (hg_int.sub (hsqrt_int.const_mul _)) (integrable_const _),
      integral_sub hg_int (hsqrt_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, g ω ∂P) - 2 * m * m + m ^ 2 = (∫ ω, g ω ∂P) - m ^ 2
    ring
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ Real.sqrt (∫ ω, g ω ∂P) := Real.sqrt_le_sqrt (by linarith)

/-- Ellipsoid Rademacher complexity bound (`main.tex:692-706`): for any centred square-integrable
probability measure `μ` with covariance matrix `S = TauCeti.covMatrix μ` (not necessarily
invertible) and any threshold `M > 0`,
`E sup_{u ∈ B_2^d, σ²(u) ≤ M} (1 / N) |∑ ε_i ⟨X_i, u⟩| ≤ √((2 / N) * ∑ min(λ_i, M))`. -/
theorem ellipsoid_rademacher_bound {d N : ℕ} (hN : 0 < N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) {M : ℝ} (hM : 0 < M) :
    absPopulationRademacherComplexity (Fin N) μ
        ((fun u (y : EuclideanSpace ℝ (Fin d)) ↦ ⟪y, u⟫) ''
          (unitBall d ∩ {u | marginalVar μ u ≤ M})) ≤
      Real.sqrt (2 / (N : ℝ) *
        ∑ i : Fin d, min (orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1)) M) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set Smat := TauCeti.covMatrix μ
  have hS_psd : Smat.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ2
  have hS_herm : Smat.IsHermitian := hS_psd.isHermitian
  let e : Fin d ≃ Fin d :=
    (finCongr (Fintype.card_fin d).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  set b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    hS_herm.eigenvectorBasis.reindex e.symm
  set lam : Fin d → ℝ := fun j ↦ orderedEigenvalue Smat (j.1 + 1)
  have hlam_nn : ∀ j : Fin d, 0 ≤ lam j := fun j ↦ orderedEigenvalue_nonneg hS_psd (j.1 + 1)
  have hb_eig : ∀ j : Fin d, Smat.toEuclideanLin (b j) = lam j • b j := fun j ↦ by
    simp only [b, lam, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hS_herm.toEuclideanLin_eigenvectorBasis, orderedEigenvalue_of_mem hS_herm (by omega)
      (by omega)]
    have heig : hS_herm.eigenvalues (e j) =
        hS_herm.eigenvalues₀ ⟨j.1 + 1 - 1, by simp [Fintype.card_fin]⟩ := by
      simp only [e, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      exact congrArg hS_herm.eigenvalues₀ (Fin.ext (by simp))
    rw [heig]
    rfl
  have hvar_b : ∀ j : Fin d, ∫ y, ⟪y, b j⟫ ^ 2 ∂μ = lam j := fun j ↦ by
    rw [← marginalVar_def, marginalVar_eq_quadForm_covMatrix hμ2 hmean (b j), quadForm_def,
      hb_eig j, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
  have hae_null : ∀ j : Fin d, lam j = 0 → ∀ᵐ y ∂μ, ⟪y, b j⟫ = 0 := fun j hj ↦ by
    have hlin : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, b j⟫) 2 μ := by
      simpa [real_inner_comm] using (innerSL ℝ (b j)).comp_memLp' hμ2
    have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hlin.integrable_sq).mp ((hvar_b j).trans hj)
    exact hae_sq.mono fun y hy ↦ sq_eq_zero_iff.mp hy
  set π := Measure.pi (fun _ : Fin N ↦ μ)
  have hae_pi : ∀ᵐ x ∂π, ∀ (i : Fin N) (j : Fin d), lam j = 0 → ⟪x i, b j⟫ = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hj : lam j = 0
    · exact ((measurePreserving_eval (fun _ : Fin N ↦ μ) i).quasiMeasurePreserving.ae
        (hae_null j hj)).mono fun _ hx _ ↦ hx
    · exact ae_of_all _ fun _ h ↦ absurd h hj
  set T : Set (EuclideanSpace ℝ (Fin d)) := unitBall d ∩ {u | marginalVar μ u ≤ M}
  set ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (fun u y ↦ ⟪y, u⟫) '' T
  set a : Fin d → ℝ := fun j ↦ if 0 < lam j then Real.sqrt (min 1 (M / lam j)) else 0
  have ha_sq : ∀ j : Fin d, a j ^ 2 * lam j = min (lam j) M := fun j ↦ by
    by_cases hj : 0 < lam j
    · simp only [a, hj, ite_true]
      rw [Real.sq_sqrt (le_min zero_le_one (div_nonneg hM.le hj.le)), min_mul_of_nonneg _ _ hj.le,
        one_mul, div_mul_cancel₀ _ hj.ne']
    · have hj0 : lam j = 0 := le_antisymm (le_of_not_gt hj) (hlam_nn j)
      simp [a, hj0, min_eq_left hM.le]
  set Q : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ 2 * (N : ℝ)⁻¹ ^ 2 * ∑ j : Fin d, a j ^ 2 * ∑ i : Fin N, ⟪x i, b j⟫ ^ 2
  have hQ_nn : ∀ x, 0 ≤ Q x := fun x ↦
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hpt_ae : ∀ᵐ x ∂π, absEmpiricalRademacherComplexity ℱ x ≤ Real.sqrt (Q x) := by
    filter_upwards [hae_pi] with x hx_null
    rw [absEmpRad_eq_expect]
    have hε_bound : ∀ ε : Fin N → ℤˣ,
        sSup ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
          |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ) ≤
          Real.sqrt (2 * ∑ j : Fin d, a j ^ 2 *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, b j⟫) ^ 2) := by
      intro ε
      have h0 : 0 ∈ T := by
        refine ⟨by simp [mem_unitBall_iff], ?_⟩
        simp only [Set.mem_ofPred_eq, marginalVar_def, inner_zero_right,
          zero_pow (by norm_num : 2 ≠ 0), integral_zero]
        exact hM.le
      refine csSup_le (((Set.Nonempty.image _ ⟨0, h0⟩)).image _) ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      simp only [Fintype.card_fin]
      set Svec : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ i : Fin N, ((ε i : ℤ) : ℝ) • x i
      have hSu : (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, u⟫ = ⟪Svec, u⟫ := by
        simp only [Svec, inner_smul_left, conj_trivial, sum_inner]
      rw [hSu]
      have hSb_eq : ∀ j : Fin d,
          ⟪Svec, b j⟫ = (N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, b j⟫ := fun j ↦ by
        simp only [Svec, inner_smul_left, conj_trivial, sum_inner]
      have hS_null : ∀ j : Fin d, lam j = 0 → ⟪Svec, b j⟫ = 0 := fun j hj ↦ by
        rw [hSb_eq, Finset.sum_eq_zero fun i _ ↦ by rw [hx_null i j hj, mul_zero], mul_zero]
      have hexp_inner : ⟪Svec, u⟫ = ∑ j : Fin d, ⟪Svec, b j⟫ * ⟪b j, u⟫ := by
        conv_lhs => rw [← b.sum_repr u]
        simp only [inner_sum, inner_smul_right, OrthonormalBasis.repr_apply_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hnorm_u : ∑ j : Fin d, ⟪b j, u⟫ ^ 2 ≤ 1 := by
        have hn : ∑ j : Fin d, ⟪b j, u⟫ ^ 2 = ‖u‖ ^ 2 := by
          have h := (EuclideanSpace.norm_sq_eq (b.repr u)).symm
          rw [LinearIsometryEquiv.norm_map] at h
          simpa [Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply] using h
        rw [hn]
        have hu1 : ‖u‖ ≤ 1 := mem_unitBall_iff.mp hu.1
        nlinarith [norm_nonneg u]
      have hvar_u : ∑ j : Fin d, lam j * ⟪b j, u⟫ ^ 2 ≤ M := by
        have hq : marginalVar μ u = ∑ j : Fin d, lam j * ⟪b j, u⟫ ^ 2 := by
          rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean u, quadForm_def]
          change ⟪u, Smat.toEuclideanLin u⟫ = _
          conv_lhs => rw [← b.sum_repr u]
          simp only [map_sum, map_smul, hb_eig, inner_sum, sum_inner, inner_smul_left,
            inner_smul_right, conj_trivial, OrthonormalBasis.repr_apply_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]; ring
          · intro k _ hkj; rw [b.orthonormal.2 hkj, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact hq ▸ hu.2
      have hsplit : ⟪Svec, u⟫ = ∑ j : Fin d,
          (a j * ⟪Svec, b j⟫) * (if 0 < lam j then ⟪b j, u⟫ / a j else 0) := by
        rw [hexp_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 < lam j
        · have ha_pos : 0 < a j := by
            simp only [a, hj, ite_true]
            exact Real.sqrt_pos.mpr (lt_min zero_lt_one (div_pos hM hj))
          simp only [hj, ite_true]; field_simp [ha_pos.ne']
        · simp [hj, hS_null j (le_antisymm (le_of_not_gt hj) (hlam_nn j))]
      have hweight_le : ∑ j : Fin d, (if 0 < lam j then ⟪b j, u⟫ / a j else 0) ^ 2 ≤ 2 := by
        have hterm : ∀ j : Fin d,
            (if 0 < lam j then ⟪b j, u⟫ / a j else 0) ^ 2 ≤
              ⟪b j, u⟫ ^ 2 + M⁻¹ * (lam j * ⟪b j, u⟫ ^ 2) := fun j ↦ by
          by_cases hj : 0 < lam j
          · simp only [hj, ite_true, div_pow]
            have ha2 : a j ^ 2 = min 1 (M / lam j) := by
              simp only [a, hj, ite_true]
              exact Real.sq_sqrt (le_min zero_le_one (div_nonneg hM.le hj.le))
            rw [ha2]
            have hinv : (min (1 : ℝ) (M / lam j))⁻¹ ≤ 1 + M⁻¹ * lam j := by
              rcases le_total 1 (M / lam j) with hle | hle
              · rw [min_eq_left hle, inv_one]
                linarith [mul_nonneg (inv_nonneg.mpr hM.le) hj.le]
              · rw [min_eq_right hle, inv_div]
                have : lam j / M = M⁻¹ * lam j := by ring
                linarith
            calc ⟪b j, u⟫ ^ 2 / min 1 (M / lam j)
                = (min 1 (M / lam j))⁻¹ * ⟪b j, u⟫ ^ 2 := by ring
              _ ≤ (1 + M⁻¹ * lam j) * ⟪b j, u⟫ ^ 2 :=
                  mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
              _ = ⟪b j, u⟫ ^ 2 + M⁻¹ * (lam j * ⟪b j, u⟫ ^ 2) := by ring
          · simp only [hj, ite_false, zero_pow (by norm_num : 2 ≠ 0)]
            linarith [sq_nonneg ⟪b j, u⟫,
              mul_nonneg (inv_nonneg.mpr hM.le) (mul_nonneg (hlam_nn j) (sq_nonneg ⟪b j, u⟫))]
        calc ∑ j : Fin d, (if 0 < lam j then ⟪b j, u⟫ / a j else 0) ^ 2
            ≤ ∑ j : Fin d, (⟪b j, u⟫ ^ 2 + M⁻¹ * (lam j * ⟪b j, u⟫ ^ 2)) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (∑ j : Fin d, ⟪b j, u⟫ ^ 2) + M⁻¹ * (∑ j : Fin d, lam j * ⟪b j, u⟫ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ 1 + M⁻¹ * M := add_le_add hnorm_u (mul_le_mul_of_nonneg_left hvar_u (by positivity))
          _ = 2 := by rw [inv_mul_cancel₀ hM.ne']; norm_num
      have hsq_le : ⟪Svec, u⟫ ^ 2 ≤
          2 * ∑ j : Fin d, a j ^ 2 *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, b j⟫) ^ 2 := by
        rw [hsplit]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin d ↦ a j * ⟪Svec, b j⟫)
          (fun j : Fin d ↦ if 0 < lam j then ⟪b j, u⟫ / a j else 0)
        have h1 : (∑ j : Fin d, (a j * ⟪Svec, b j⟫) ^ 2) =
            ∑ j : Fin d, a j ^ 2 *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, b j⟫) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, hSb_eq j]
        calc (∑ j : Fin d, (a j * ⟪Svec, b j⟫) * (if 0 < lam j then ⟪b j, u⟫ / a j else 0)) ^ 2
            ≤ (∑ j : Fin d, (a j * ⟪Svec, b j⟫) ^ 2) *
                (∑ j : Fin d, (if 0 < lam j then ⟪b j, u⟫ / a j else 0) ^ 2) := hcs
          _ ≤ (∑ j : Fin d, (a j * ⟪Svec, b j⟫) ^ 2) * 2 :=
              mul_le_mul_of_nonneg_left hweight_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = 2 * ∑ j : Fin d, a j ^ 2 *
                ((N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, b j⟫) ^ 2 := by rw [mul_comm, h1]
      calc |⟪Svec, u⟫| = Real.sqrt (⟪Svec, u⟫ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt hsq_le
    calc (𝔼 ε : Fin N → ℤˣ, sSup ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
            |(Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ))
        ≤ 𝔼 ε : Fin N → ℤˣ, Real.sqrt (2 * ∑ j : Fin d, a j ^ 2 *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, b j⟫) ^ 2) :=
          Finset.expect_le_expect fun ε _ ↦ hε_bound ε
      _ ≤ Real.sqrt (𝔼 ε : Fin N → ℤˣ, 2 * ∑ j : Fin d, a j ^ 2 *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, ((ε i : ℤ) : ℝ) * ⟪x i, b j⟫) ^ 2) :=
          expect_sqrt_le_sqrt_expect fun _ ↦
            mul_nonneg zero_le_two
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = Real.sqrt (Q x) := by
          congr 1
          simp_rw [mul_pow, ← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.mul_expect,
            expect_sq_rademacher_sum]
          simp only [Q, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin_sq_int :
      ∀ (j : Fin d), Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, b j⟫ ^ 2) μ :=
    fun j ↦ by
      have hlin : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, b j⟫) 2 μ := by
        simpa [real_inner_comm] using (innerSL ℝ (b j)).comp_memLp' hμ2
      exact hlin.integrable_sq
  have hcoord_int : ∀ (i : Fin N) (j : Fin d),
      Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ⟪x i, b j⟫ ^ 2) π := fun i j ↦
    integrable_comp_eval (μ := fun _ : Fin N ↦ μ) (hlin_sq_int j)
  have hcoord_eval : ∀ (i : Fin N) (j : Fin d),
      ∫ x, ⟪x i, b j⟫ ^ 2 ∂π = lam j := fun i j ↦ by
    have hmap : π.map (Function.eval i) = μ :=
      (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq
    have hmeas_y : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, b j⟫ ^ 2)
        (π.map (Function.eval i)) := by
      rw [hmap]
      exact (hlin_sq_int j).aestronglyMeasurable
    have h1 : ∫ x, ⟪x i, b j⟫ ^ 2 ∂π = ∫ y, ⟪y, b j⟫ ^ 2 ∂μ := by
      have hm := integral_map (μ := π) (measurable_pi_apply i).aemeasurable hmeas_y
      rw [hmap] at hm
      exact hm.symm
    exact h1.trans (hvar_b j)
  have hQ_int : Integrable Q π :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i j).const_mul _).const_mul _
  have hQ_eval : ∫ x, Q x ∂π = 2 / (N : ℝ) * ∑ j : Fin d, min (lam j) M := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simp only [Q]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i j).const_mul _]
    have hterm : ∀ j : Fin d,
        ∫ x, a j ^ 2 * ∑ i : Fin N, ⟪x i, b j⟫ ^ 2 ∂π = a j ^ 2 * ((N : ℝ) * lam j) := fun j ↦ by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i j]
      simp_rw [hcoord_eval _ j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp_rw [hterm]
    calc 2 * (N : ℝ)⁻¹ ^ 2 * ∑ j : Fin d, a j ^ 2 * ((N : ℝ) * lam j)
        = 2 / (N : ℝ) * ∑ j : Fin d, a j ^ 2 * lam j := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hNpos.ne']
      _ = 2 / (N : ℝ) * ∑ j : Fin d, min (lam j) M :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦ ha_sq j)
  obtain ⟨T₀, hT₀_sub, hT₀_count, hT₀_dense⟩ := exists_countable_dense_subset T
  have hT_norm : ∀ u ∈ T, ‖u‖ ≤ 1 := fun u hu ↦ mem_unitBall_iff.mp hu.1
  have hrad_int : Integrable (absEmpiricalRademacherComplexity ℱ) π :=
    (integrable_absEmpiricalRademacher_linear (hμ2.mono_exponent (by norm_num)) hT₀_count
      zero_le_one fun u hu ↦ hT_norm u (hT₀_sub hu)).congr (ae_of_all _ fun x ↦
        (absEmpiricalRademacher_linear_eq_of_dense hT₀_sub hT₀_dense hT_norm x).symm)
  have hsqrtQ_int : Integrable (fun x ↦ Real.sqrt (Q x)) π := by
    have hmem : MemLp (fun x ↦ Real.sqrt (Q x)) 2 π := by
      rw [memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hQ_int.aestronglyMeasurable)]
      exact hQ_int.congr (ae_of_all _ fun x ↦ (Real.sq_sqrt (hQ_nn x)).symm)
    exact hmem.integrable one_le_two
  rw [absPopulationRademacherComplexity_def]
  calc ∫ x, absEmpiricalRademacherComplexity ℱ x ∂π
      ≤ ∫ x, Real.sqrt (Q x) ∂π := integral_mono_ae hrad_int hsqrtQ_int hpt_ae
    _ ≤ Real.sqrt (∫ x, Q x ∂π) := integral_sqrt_le_sqrt_integral hQ_nn hQ_int
    _ = Real.sqrt (2 / (N : ℝ) * ∑ j : Fin d, min (lam j) M) := by rw [hQ_eval]

/-! ### 4. Paley–Zygmund Lower Bound under `L₄–L₂` Equivalence -/

/-- Paley–Zygmund small-ball lower bound under `L₄–L₂` norm equivalence (`main.tex:748-756`):
for any `γ ∈ [0, 1]` and direction `u` with `0 < marginalVar μ u`,
`(1 - γ) ^ 2 / κ ^ 4 ≤ μ.real {y | γ * marginalVar μ u ≤ ⟪y, u⟫ ^ 2}`. -/
theorem paley_zygmund_l4_l2 {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) {u : EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < marginalVar μ u) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 - γ) ^ 2 / κ ^ 4 ≤ μ.real {y | γ * marginalVar μ u ≤ ⟪y, u⟫ ^ 2} := by
  have : IsProbabilityMeasure μ := hL4.1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_of_satisfiesL4L2Equiv hL4 hpos)
  set σ2 : ℝ := marginalVar μ u
  set S : Set (EuclideanSpace ℝ (Fin d)) := {y | γ * σ2 ≤ ⟪y, u⟫ ^ 2}
  have hS_meas : MeasurableSet S :=
    isClosed_le continuous_const ((continuous_id.inner continuous_const).pow 2) |>.measurableSet
  have hlin4 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫) 4 μ := by
    simpa [real_inner_comm] using (innerSL ℝ u).comp_memLp' hL4.2.1
  have hsq_mem2 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫ ^ 2) 2 μ := by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h1 : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
        rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]
        norm_num
      exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp h1⟩
    simpa [sq] using hlin4.fun_mul hlin4
  have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫ ^ 2) μ :=
    hsq_mem2.integrable one_le_two
  have hsplit : σ2 = (∫ y in Sᶜ, ⟪y, u⟫ ^ 2 ∂μ) + (∫ y in S, ⟪y, u⟫ ^ 2 ∂μ) := by
    rw [← setIntegral_union disjoint_compl_left hS_meas hsq_int.integrableOn hsq_int.integrableOn,
      Set.compl_union_self, setIntegral_univ]
    exact marginalVar_def μ u
  have hsmall : ∫ y in Sᶜ, ⟪y, u⟫ ^ 2 ∂μ ≤ γ * σ2 := by
    calc ∫ y in Sᶜ, ⟪y, u⟫ ^ 2 ∂μ
        ≤ ∫ _y in Sᶜ, (γ * σ2) ∂μ :=
          setIntegral_mono_on hsq_int.integrableOn (integrableOn_const (by simp))
            hS_meas.compl fun y hy ↦ le_of_not_ge hy
      _ = μ.real Sᶜ * (γ * σ2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (γ * σ2) := mul_le_mul_of_nonneg_right measureReal_le_one (mul_nonneg hγ0 hpos.le)
      _ = γ * σ2 := one_mul _
  have hlarge : ∫ y in S, ⟪y, u⟫ ^ 2 ∂μ ≤
      Real.sqrt (∫ y, ⟪y, u⟫ ^ 4 ∂μ) * Real.sqrt (μ.real S) := by
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    have hind_mem : MemLp (S.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
        (ENNReal.ofReal 2) μ := by
      rw [htwo]
      exact (memLp_const (1 : ℝ)).indicator hS_meas.nullMeasurableSet
    have hsq_mem2' : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫ ^ 2)
        (ENNReal.ofReal 2) μ := by
      rwa [htwo]
    have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      hsq_mem2' hind_mem
    have hL : ∫ y in S, ⟪y, u⟫ ^ 2 ∂μ =
        ∫ y, ‖⟪y, u⟫ ^ 2‖ * ‖S.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y‖ ∂μ := by
      rw [← integral_indicator hS_meas]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ S
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    have hR1 : (∫ y, ‖⟪y, u⟫ ^ 2‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ y, ⟪y, u⟫ ^ 4 ∂μ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    have hR2 : (∫ y, ‖S.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y‖ ^ (2 : ℝ) ∂μ) ^
        (1 / (2 : ℝ)) = Real.sqrt (μ.real S) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖S.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y‖ ^ (2 : ℝ)) =
          S.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : y ∈ S <;> simp [hy]
      rw [heq, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
    rw [hL, ← hR1, ← hR2]
    exact hcs
  have hsqrt4 : Real.sqrt (∫ y, ⟪y, u⟫ ^ 4 ∂μ) ≤ κ ^ 2 * σ2 := by
    calc Real.sqrt (∫ y, ⟪y, u⟫ ^ 4 ∂μ)
        ≤ Real.sqrt (κ ^ 4 * σ2 ^ 2) := Real.sqrt_le_sqrt (hL4.fourth_moment_le u)
      _ = Real.sqrt ((κ ^ 2 * σ2) ^ 2) := by congr 1; ring
      _ = κ ^ 2 * σ2 := Real.sqrt_sq (mul_nonneg (sq_nonneg κ) hpos.le)
  have hkey : (1 - γ) * σ2 ≤ κ ^ 2 * σ2 * Real.sqrt (μ.real S) :=
    (by linarith : (1 - γ) * σ2 ≤ ∫ y in S, ⟪y, u⟫ ^ 2 ∂μ).trans
      (hlarge.trans (mul_le_mul_of_nonneg_right hsqrt4 (Real.sqrt_nonneg _)))
  have hdiv : (1 - γ) / κ ^ 2 ≤ Real.sqrt (μ.real S) := by
    rw [div_le_iff₀ (sq_pos_of_pos hκ_pos)]
    exact le_of_mul_le_mul_right (by linarith : (1 - γ) * σ2 ≤ Real.sqrt (μ.real S) * κ ^ 2 * σ2)
      hpos
  have hsq_le := pow_le_pow_left₀ (div_nonneg (by linarith) (sq_nonneg κ)) hdiv 2
  rw [Real.sq_sqrt measureReal_nonneg, div_pow, ← pow_mul] at hsq_le
  exact hsq_le

/-! ### 5. Trimmed-Mean Distance Oracle (`main.tex:649-653`) -/

/-- Number of smallest order statistics retained by the `θ`-trimmed distance oracle on `N`
samples: `N - ⌊θ N⌋`. -/
noncomputable def trimKeepCount (θ : ℝ) (N : ℕ) : ℕ :=
  N - Nat.floor (θ * (N : ℝ))

lemma trimKeepCount_def (θ : ℝ) (N : ℕ) :
    trimKeepCount θ N = N - Nat.floor (θ * (N : ℝ)) := rfl

lemma trimKeepCount_pos {θ : ℝ} (hθ1 : θ < 1) {N : ℕ} (hN : 0 < N) :
    0 < trimKeepCount θ N := by
  rw [trimKeepCount_def]
  have hlt : θ * (N : ℝ) < (N : ℝ) := by
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    nlinarith
  have hfl : Nat.floor (θ * (N : ℝ)) < N := by
    by_cases h0 : 0 ≤ θ * (N : ℝ)
    · exact (Nat.floor_lt h0).mpr hlt
    · rw [Nat.floor_of_nonpos (le_of_not_ge h0)]; exact hN
  omega

/-- Trimmed-mean distance oracle `ψ̂(u)` (`main.tex:649-653`): averages the `N - ⌊θ N⌋` smallest
values among `(⟪x i, u⟫ ^ 2)_{i : Fin N}`. -/
noncomputable def trimmedOracle {d N : ℕ} (θ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (trimKeepCount θ N : ℝ)⁻¹ *
    ∑ i : Fin N, if (i : ℕ) < trimKeepCount θ N then
      TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0

lemma trimmedOracle_def {d N : ℕ} (θ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    trimmedOracle θ x u =
      (trimKeepCount θ N : ℝ)⁻¹ *
        ∑ i : Fin N, if (i : ℕ) < trimKeepCount θ N then
          TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0 := rfl

lemma trimmedOracle_nonneg {d N : ℕ} (θ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ trimmedOracle θ x u := by
  rw [trimmedOracle_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · rw [TauCeti.orderStatistic_def]; exact sq_nonneg _
  · exact le_rfl

lemma trimmedOracle_smul {d N : ℕ} (θ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    trimmedOracle θ x (c • u) = c ^ 2 * trimmedOracle θ x u := by
  rw [trimmedOracle_def, trimmedOracle_def]
  have hmono : Monotone (fun t : ℝ ↦ c ^ 2 * t) := fun _ _ hab ↦
    mul_le_mul_of_nonneg_left hab (sq_nonneg c)
  have hfun : (fun j : Fin N ↦ ⟪x j, c • u⟫ ^ 2) =
      (fun t : ℝ ↦ c ^ 2 * t) ∘ (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) := by
    ext j; simp only [Function.comp_apply, inner_smul_right, mul_pow]
  simp_rw [hfun, TauCeti.orderStatistic_comp_of_monotone _ hmono]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma continuous_orderStatistic_real {N : ℕ} (k : Fin N) :
    Continuous (TauCeti.orderStatistic k : (Fin N → ℝ) → ℝ) := by
  let p := (Finset.univ : Finset (Fin N)).powersetCard ((k : ℕ) + 1)
  have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr (by simp)
  have hpa : p.attach.Nonempty := by simpa using hp
  have hs : ∀ s : p, s.1.Nonempty := fun s ↦ Finset.card_pos.mp (by
    rw [(Finset.mem_powersetCard.mp s.2).2]; omega)
  have hrepr : (TauCeti.orderStatistic k : (Fin N → ℝ) → ℝ) =
      p.attach.inf' hpa fun s ↦ s.1.sup' (hs s) fun i (x : Fin N → ℝ) ↦ x i := by
    funext x
    simp only [Finset.inf'_apply, Finset.sup'_apply]
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le]
    simp only [Finset.inf'_le_iff, Finset.sup'_le_iff]
    constructor
    · intro h
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq h
      refine ⟨⟨s, Finset.mem_powersetCard.mpr ⟨by simp, hcard⟩⟩, by simp, fun i hi ↦ ?_⟩
      exact (Finset.mem_filter.mp (hsub hi)).2
    · rintro ⟨s, -, hsle⟩
      rw [← (Finset.mem_powersetCard.mp s.2).2]
      exact Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsle i hi⟩
  rw [hrepr]
  exact Finset.inf'_induction hpa _ (p := Continuous) (fun _ hf _ hg ↦ hf.inf hg) fun s _ ↦
    Finset.sup'_induction (hs s) _ (p := Continuous) (fun _ hf _ hg ↦ hf.sup hg) fun i _ ↦
      continuous_apply i

lemma continuous_trimmedOracle {d N : ℕ} (θ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Continuous (trimmedOracle θ x) := by
  have heq : trimmedOracle θ x = fun u ↦ (trimKeepCount θ N : ℝ)⁻¹ *
      ∑ i : Fin N, if (i : ℕ) < trimKeepCount θ N then
        TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0 :=
    funext fun u ↦ trimmedOracle_def θ x u
  rw [heq]
  have hterm : ∀ i : Fin N, Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
      if (i : ℕ) < trimKeepCount θ N then
        TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0) := fun i ↦ by
    split_ifs
    · exact (continuous_orderStatistic_real i).comp
        (continuous_pi fun j ↦ (continuous_const.inner continuous_id).pow 2)
    · exact continuous_const
  exact continuous_const.mul (by fun_prop)

@[fun_prop]
lemma measurable_trimmedOracle {d N : ℕ} (θ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ trimmedOracle θ x u) := by
  have heq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ trimmedOracle θ x u) =
      fun x ↦ (trimKeepCount θ N : ℝ)⁻¹ *
        ∑ i : Fin N, if (i : ℕ) < trimKeepCount θ N then
          TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0 :=
    funext fun x ↦ trimmedOracle_def θ x u
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  split_ifs
  · exact (TauCeti.measurable_orderStatistic i).comp
      (measurable_pi_iff.mpr fun j ↦
        ((continuous_id.inner continuous_const).pow 2).measurable.comp (measurable_pi_apply j))
  · exact measurable_const

/-- Upper bound on `trimmedOracle` from an indicator count: if at most `θ N` entries satisfy
`B ≤ ⟪x j, u⟫ ^ 2`, then `trimmedOracle θ x u ≤ B`. -/
lemma trimmedOracle_le_of_card_le {d N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ1 : θ < 1)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (hcard : ((Finset.univ.filter fun j : Fin N ↦ B ≤ ⟪x j, u⟫ ^ 2).card : ℝ) ≤ θ * (N : ℝ)) :
    trimmedOracle θ x u ≤ B := by
  set m := trimKeepCount θ N
  have hm_pos : 0 < m := trimKeepCount_pos hθ1 hN
  have hgt_le : (Finset.univ.filter fun j : Fin N ↦ B < ⟪x j, u⟫ ^ 2).card ≤
      Nat.floor (θ * (N : ℝ)) :=
    (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.le).trans (Nat.le_floor hcard)
  have hle_count : m ≤ (Finset.univ.filter fun j : Fin N ↦ ⟪x j, u⟫ ^ 2 ≤ B).card := by
    have hcompl :
        (Finset.univ.filter fun j : Fin N ↦ ⟪x j, u⟫ ^ 2 ≤ B).card +
          (Finset.univ.filter fun j : Fin N ↦ B < ⟪x j, u⟫ ^ 2).card = N := by
      have hnot : (Finset.univ.filter fun j : Fin N ↦ B < ⟪x j, u⟫ ^ 2) =
          Finset.univ.filter fun j : Fin N ↦ ¬ ⟪x j, u⟫ ^ 2 ≤ B := by
        ext j; simp [not_le]
      rw [hnot]
      simpa [Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun j : Fin N ↦ ⟪x j, u⟫ ^ 2 ≤ B)
    rw [show m = N - Nat.floor (θ * (N : ℝ)) from rfl]
    omega
  have hcard_m : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m).card = m := by
    have hbij : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro k hk
        rw [Finset.mem_range] at hk
        have hm_le : m ≤ N := Nat.sub_le _ _
        exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  rw [trimmedOracle_def]
  have hsum_le :
      (∑ i : Fin N, if (i : ℕ) < m then
        TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0) ≤ (m : ℝ) * B := by
    calc ∑ i : Fin N, (if (i : ℕ) < m then
            TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0)
        ≤ ∑ i : Fin N, (if (i : ℕ) < m then B else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · exact (TauCeti.orderStatistic_le_iff i _ B).mpr (lt_of_lt_of_le hi hle_count)
          · exact le_rfl
      _ = (m : ℝ) * B := by
          rw [← Finset.sum_filter, Finset.sum_const, hcard_m, nsmul_eq_mul]
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  calc (m : ℝ)⁻¹ * ∑ i : Fin N, (if (i : ℕ) < m then
          TauCeti.orderStatistic i (fun j : Fin N ↦ ⟪x j, u⟫ ^ 2) else 0)
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_rpos.le)
    _ = B := inv_mul_cancel_left₀ hm_rpos.ne' B

/-- Lower bound on `trimmedOracle` from an indicator count: for `B ≥ 0` and `θ ∈ [0, 1)`,
`B * ((N : ℝ)⁻¹ * #{j | B ≤ ⟪x j, u⟫^2} - θ) ≤ trimmedOracle θ x u`. -/
lemma trimmedOracle_ge_of_card_ge {d N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB : 0 ≤ B) :
    B * ((N : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin N ↦ B ≤ ⟪x j, u⟫ ^ 2).card : ℝ) - θ) ≤
      trimmedOracle θ x u := by
  set y : Fin N → ℝ := fun j ↦ ⟪x j, u⟫ ^ 2
  set m := trimKeepCount θ N
  have hm_pos : 0 < m := trimKeepCount_pos hθ1 hN
  have hm_le_N : m ≤ N := Nat.sub_le _ _
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set S_all := Finset.univ.filter fun i : Fin N ↦ B ≤ TauCeti.orderStatistic i y
  set S_keep := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m ∧ B ≤ TauCeti.orderStatistic i y
  set S_drop := Finset.univ.filter fun i : Fin N ↦ m ≤ (i : ℕ)
  have hcard_all : S_all.card = (Finset.univ.filter fun j : Fin N ↦ B ≤ y j).card :=
    Finset.card_equiv (Tuple.sort y) fun i ↦ by simp [S_all, TauCeti.orderStatistic_def]
  have hcard_drop : S_drop.card = Nat.floor (θ * (N : ℝ)) := by
    have hcomp : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m).card + S_drop.card = N := by
      have hnot : S_drop = Finset.univ.filter fun i : Fin N ↦ ¬ (i : ℕ) < m := by
        ext i; simp [S_drop, not_lt]
      rw [hnot]
      simpa [Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun i : Fin N ↦ (i : ℕ) < m)
    have hcard_m : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m).card = m := by
      have hbij : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < m).card =
          (Finset.range m).card := by
        refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
      rw [hbij, Finset.card_range]
    have hfl_le : Nat.floor (θ * (N : ℝ)) ≤ N :=
      le_of_lt ((Nat.floor_lt (mul_nonneg hθ0 hN_rpos.le)).mpr (by nlinarith))
    rw [hcard_m, show m = N - Nat.floor (θ * (N : ℝ)) from rfl] at hcomp
    omega
  have hsub : S_all ⊆ S_keep ∪ S_drop := fun i hi ↦ by
    simp only [S_all, S_keep, S_drop, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    by_cases hlt : (i : ℕ) < m
    · exact Or.inl ⟨hlt, hi⟩
    · exact Or.inr (le_of_not_gt hlt)
  have hkeep_ge : (S_all.card : ℝ) - θ * (N : ℝ) ≤ (S_keep.card : ℝ) := by
    have hnat : S_all.card ≤ S_keep.card + S_drop.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : (S_all.card : ℝ) ≤ (S_keep.card : ℝ) + (S_drop.card : ℝ) := by exact_mod_cast hnat
    have hdrop_le : (S_drop.card : ℝ) ≤ θ * (N : ℝ) := by
      rw [hcard_drop]; exact Nat.floor_le (mul_nonneg hθ0 hN_rpos.le)
    linarith
  have hsum_ge : B * (S_keep.card : ℝ) ≤
      ∑ i : Fin N, if (i : ℕ) < m then TauCeti.orderStatistic i y else 0 := by
    calc B * (S_keep.card : ℝ)
        = ∑ _i ∈ S_keep, B := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S_keep, (if (i : ℕ) < m then TauCeti.orderStatistic i y else 0) :=
          Finset.sum_le_sum fun i hi ↦ by
            simp only [S_keep, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [hi.1, hi.2]
      _ ≤ ∑ i : Fin N, (if (i : ℕ) < m then TauCeti.orderStatistic i y else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
            split_ifs
            · rw [TauCeti.orderStatistic_def]; exact sq_nonneg _
            · exact le_rfl
  rw [trimmedOracle_def]
  have hinv_ge : (N : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_rpos (by exact_mod_cast hm_le_N)
  have hmain : (N : ℝ)⁻¹ * (B * (S_keep.card : ℝ)) ≤
      (m : ℝ)⁻¹ * ∑ i : Fin N, if (i : ℕ) < m then TauCeti.orderStatistic i y else 0 :=
    (mul_le_mul_of_nonneg_right hinv_ge (mul_nonneg hB (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hm_rpos.le))
  have hleft : B * ((N : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin N ↦ B ≤ y j).card : ℝ) - θ) ≤
      (N : ℝ)⁻¹ * (B * (S_keep.card : ℝ)) := by
    rw [← hcard_all, show B * ((N : ℝ)⁻¹ * (S_all.card : ℝ) - θ) =
        (N : ℝ)⁻¹ * (B * ((S_all.card : ℝ) - θ * (N : ℝ))) by field_simp [hN_rpos.ne']]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkeep_ge hB) (by positivity)
  exact hleft.trans hmain

end Papers.arxiv_2402_08288
