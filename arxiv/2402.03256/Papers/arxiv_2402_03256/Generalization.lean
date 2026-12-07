module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v4),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.MultivariateRademacher
public import Papers.arxiv_2402_03256.ApproximationError

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Generalization Bounds for General Feasible Sets

Uniform error bounds relating empirical Backward Perturbation Gradient (PGB) risk to expected
true decision risk over general compact feasible sets via Maurer vector contraction for
Michael Huang and Vishal Gupta, *Decision-Focused Learning with Directional Gradients*
(`arXiv:2402.03256v4`).

## Main declarations

* `Papers.«arxiv-2402.03256».pgbClip`: bounded clipping of `pgbLoss` outside the unit response
  ball, agreeing `μ`-a.e. with `pgbLoss` under `HasUnitBoundedResponse`.
* `Papers.«arxiv-2402.03256».integrable_multivariateEmpiricalRademacherComplexity_of_envelope`:
  helper showing an integrable norm envelope implies `Measure.pi`-integrability of
  `multivariateEmpiricalRademacherComplexity ℱ`.
* `Papers.«arxiv-2402.03256».populationRademacherComplexity_pgbClip_le` and
  `Papers.«arxiv-2402.03256».integral_empiricalSupDiscrepancy_le_two_mul_popRad_add`:
  vector-contraction bound on clipped PGB Rademacher complexity and integrable one-sided
  expectation bound for `empiricalSupDiscrepancy`.
* `Papers.«arxiv-2402.03256».uniform_pgbLoss_sub_trueDecisionLoss_general`,
  `Papers.«arxiv-2402.03256».uniform_pgbLoss_sub_trueDecisionLoss_general_of_one_le`, and
  `Papers.«arxiv-2402.03256».uniform_pgbLoss_sub_trueDecisionLoss_general_of_envelope`: uniform
  PGB generalization error bound for general compact feasible sets (sharp `B / h` form, `1 ≤ B`
  corollary, and envelope specialization).

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v4`):

* `\label{thm:gen-bound-all}` (`1_Main.tex:571-589, 1349-1456`):
  `uniform_pgbLoss_sub_trueDecisionLoss_general`,
  `uniform_pgbLoss_sub_trueDecisionLoss_general_of_one_le`.

## Formalization notes

In `\label{thm:gen-bound-all}` (`1_Main.tex:586`), the factor `(B^2 / h) * ℜ^n(ℱ)` should be
`(B / h) * ℜ^n(ℱ)` (the extra factor of `B` came from omitting the `1 / (2 B)` normalization when
rescaling the `[-B, B]`-valued surrogate loss to `[0, 1]`). We formalize the sharp `(B / h)`
bound unconditionally for all `B > 0`, together with the `(B^2 / h)` corollary under `1 ≤ B`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### Clipped surrogate losses, vector contraction, and general `Z` generalization -/

section GeneralFeasibleSet

/-- Bounded clipping of `pgbLoss Z h (f (X ω)) (Y ω)` to `0` off `{ω | ‖Y ω‖ ≤ 1}`. -/
def pgbClip {Ω α : Type*} {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (f : α → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  if ‖Y ω‖ ≤ 1 then pgbLoss Z h (f (X ω)) (Y ω) else 0

/-- Definitional unfolding for `pgbClip`. -/
theorem pgbClip_def {Ω α : Type*} {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (f : α → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    pgbClip Z h X Y f ω = if ‖Y ω‖ ≤ 1 then pgbLoss Z h (f (X ω)) (Y ω) else 0 := rfl

@[simp]
theorem pgbClip_apply {Ω α : Type*} {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (f : α → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    pgbClip Z h X Y f ω = if ‖Y ω‖ ≤ 1 then pgbLoss Z h (f (X ω)) (Y ω) else 0 := rfl

/-- Everywhere uniform bound `|pgbClip Z h X Y f ω| ≤ B`. -/
theorem abs_pgbClip_le {Ω α : Type*} {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h) (X : Ω → α)
    (Y : Ω → EuclideanSpace ℝ (Fin d)) (f : α → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    |pgbClip Z h X Y f ω| ≤ B := by
  rw [pgbClip_apply]
  split_ifs with hω
  · exact abs_pgbLoss_le_of_norm_le_one hZ hh (f (X ω)) hω
  · simpa using hZ.2.2.1.le

/-- Borel measurability of `pgbClip Z h X Y f`. -/
theorem measurable_pgbClip {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZne : Z.Nonempty) (hZc : IsCompact Z)
    (h : ℝ) {X : Ω → α} (hX : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measurable Y) {f : α → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    Measurable (pgbClip Z h X Y f) := by
  have hVcont := continuous_valueObj hZne hZc
  have hT : Measurable (fun ω ↦ f (X ω)) := hf.comp hX
  have hpgb : Measurable (fun ω ↦ pgbLoss Z h (f (X ω)) (Y ω)) :=
    ((hVcont.measurable.comp hT).sub
      (hVcont.measurable.comp (hT.sub (hY.const_smul h)))).div_const h
  exact Measurable.ite (measurableSet_le hY.norm measurable_const) hpgb measurable_const

/-- Under `HasUnitBoundedResponse μ Y`, `pgbClip` agrees `μ`-a.e. with `pgbLoss`. -/
theorem pgbClip_ae_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) (X : Ω → α)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_bnd : HasUnitBoundedResponse μ Y)
    (f : α → EuclideanSpace ℝ (Fin d)) :
    pgbClip Z h X Y f =ᵐ[μ] fun ω ↦ pgbLoss Z h (f (X ω)) (Y ω) := by
  filter_upwards [hY_bnd] with ω hω
  simp [pgbClip_apply, hω]

/-- Pointwise separability transfers from `ℱ` to the clipped PGB loss class on `Ω`. -/
theorem hasCountablePointwiseDense_pgbClip {Ω α : Type*} {d : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {h : ℝ} (hh : 0 < h) (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (hsep : HasCountablePointwiseDenseVec ℱ) :
    HasCountablePointwiseDense (pgbClip Z h X Y '' ℱ) := by
  have hsepX : HasCountablePointwiseDenseVec ((fun f ω ↦ f (X ω)) '' ℱ) := by
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    refine ⟨(fun f ω ↦ f (X ω)) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, hlim_f⟩ := hlim f hf
    exact ⟨fun k ω ↦ u k (X ω), fun k ↦ mem_image_of_mem _ (hu k), fun ω ↦ hlim_f (X ω)⟩
  let φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ω u ↦ if ‖Y ω‖ ≤ 1 then pgbLoss Z h u (Y ω) else 0
  have hφ_cont : ∀ ω, Continuous (φ ω) := fun ω ↦ by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
    refine ⟨ε / (2 * B / h + 1), div_pos hε (by have := hZ.2.2.1; positivity), fun v hv ↦ ?_⟩
    have hlip : |φ ω v - φ ω u| ≤ (2 * B / h) * ‖v - u‖ := by
      dsimp only [φ]
      split_ifs with hω
      · exact lipschitz_pgbLoss hZ hh (Y ω) v u
      · rw [sub_self, abs_zero]
        have := hZ.2.2.1
        positivity
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hv
    have hpos : 0 < 2 * B / h + 1 := by have := hZ.2.2.1; positivity
    calc |φ ω v - φ ω u| ≤ (2 * B / h) * ‖v - u‖ := hlip
      _ ≤ (2 * B / h + 1) * ‖v - u‖ := by gcongr; linarith
      _ < (2 * B / h + 1) * (ε / (2 * B / h + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  have himg : (fun g ω ↦ φ ω (g ω)) '' ((fun f ω ↦ f (X ω)) '' ℱ) = pgbClip Z h X Y '' ℱ := by
    ext g
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  rw [← himg]
  exact hsepX.hasCountablePointwiseDense_comp hφ_cont

private lemma multivariateEmpiricalRademacherComplexity_eq_of_sample_bdd {α κ : Type*}
    [Fintype κ] {d : ℕ} {ℱ ℱ₀ : Set (α → EuclideanSpace ℝ (Fin d))} (hsub : ℱ₀ ⊆ ℱ)
    {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, ‖f (x i)‖ ≤ C)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → EuclideanSpace ℝ (Fin d), (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    multivariateEmpiricalRademacherComplexity ℱ x =
      multivariateEmpiricalRademacherComplexity ℱ₀ x := by
  let _ := Classical.decEq κ
  let _ := Classical.decEq (Fin d)
  rcases isEmpty_or_nonempty κ with hκ | _
  · simp
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp [subset_empty_iff.mp hsub]
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := hdense f hf; ⟨u 0, hu 0⟩
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC hne.some hne.some_mem (Classical.arbitrary κ))
  rw [multivariateEmpiricalRademacherComplexity_def, multivariateEmpiricalRademacherComplexity_def]
  refine Finset.expect_congr rfl fun σ _ ↦ ?_
  let q (f : α → EuclideanSpace ℝ (Fin d)) : ℝ :=
    (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * f (x i) j
  have hq_bdd : BddAbove (q '' ℱ) := by
    refine ⟨√(d : ℝ) * C, fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans ?_⟩
    have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [show q g = (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j, ((σ i j : ℤ) : ℝ) * g (x i) j from rfl,
      abs_mul, abs_of_pos (inv_pos.mpr hp)]
    have hcoord : ∀ i : κ, |∑ j : Fin d, ((σ i j : ℤ) : ℝ) * g (x i) j| ≤ √(d : ℝ) * C :=
      fun i ↦ by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin d ↦ ((σ i j : ℤ) : ℝ)) (fun j ↦ g (x i) j)
        have h1 : (∑ j : Fin d, ((σ i j : ℤ) : ℝ) ^ 2) = (d : ℝ) := by
          simp [show ∀ s : ℤˣ, ((s : ℤ) : ℝ) ^ 2 = 1 from fun s ↦ by
            rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num]
        rw [h1, (EuclideanSpace.real_norm_sq_eq (g (x i))).symm] at hcs
        have hs := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (norm_nonneg _)] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left (hC g hg i) (Real.sqrt_nonneg _))
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hcoord i)) (inv_nonneg.mpr hp.le)).trans_eq ?_
    simp [hp.ne']
  have hq_bdd₀ : BddAbove (q '' ℱ₀) := hq_bdd.mono (image_mono hsub)
  refine le_antisymm (csSup_le (hne.image q) fun _ ⟨f, hf, hEq⟩ ↦ ?_)
    (csSup_le_csSup hq_bdd (hne₀.image q) (image_mono hsub))
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  have htend : Tendsto (fun k ↦ q (u k)) atTop (𝓝 (q f)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_const_nhds.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).continuousAt.tendsto.comp (hlim (x i))))
  exact hEq ▸ le_of_tendsto htend (Eventually.of_forall fun k ↦
    le_csSup hq_bdd₀ (mem_image_of_mem q (hu k)))

/-- An integrable norm envelope `E` on `μ.map X` guarantees `Measure.pi`-integrability of
`multivariateEmpiricalRademacherComplexity ℱ`. -/
theorem integrable_multivariateEmpiricalRademacherComplexity_of_envelope
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} {X : Ω → α} (hX_meas : Measurable X)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (hsep : HasCountablePointwiseDenseVec ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) {E : α → ℝ}
    (hE_int : Integrable (fun ω ↦ E (X ω)) μ) (hℱ_env : ∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a) :
    Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · have hzero : (multivariateEmpiricalRademacherComplexity (∅ : Set (α →
    EuclideanSpace ℝ (Fin d))) :
        (Fin n → α) → ℝ) = 0 := funext fun x ↦ multivariateEmpiricalRademacherComplexity_empty x
    exact hzero ▸ integrable_zero _ _ _
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hm_rad₀ : Measurable (multivariateEmpiricalRademacherComplexity ℱ₀ : (Fin n → α) → ℝ) :=
    measurable_multivariateEmpiricalRademacherComplexity hcnt fun f hf ↦ hℱ_meas f (hsub hf)
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  have hmap_pi : Pn.map (fun ωs : Fin n → Ω ↦ fun i ↦ X (ωs i)) =
      Measure.pi fun _ : Fin n ↦ μ.map X := by
    simpa [Pn] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ) (f := fun _ ↦ X)
      (fun _ ↦ hX_meas.aemeasurable)
  have hmap_meas : Measurable (fun ωs : Fin n → Ω ↦ fun i : Fin n ↦ X (ωs i)) :=
    Measurable.of_eval fun i ↦ hX_meas.comp (measurable_pi_apply i)
  have hint_sum_env : Integrable (fun ωs : Fin n → Ω ↦
      √(d : ℝ) * ∑ i : Fin n, |E (X (ωs i))|) Pn :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_comp_eval (μ := fun _ : Fin n ↦ μ) hE_int).abs).const_mul √(d : ℝ)
  have hint_on_Pn : Integrable (fun ωs : Fin n → Ω ↦
      multivariateEmpiricalRademacherComplexity ℱ₀ (fun i ↦ X (ωs i))) Pn := by
    refine hint_sum_env.mono' (hm_rad₀.comp hmap_meas).aestronglyMeasurable
      (ae_of_all Pn fun ωs ↦ ?_)
    let Mω : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ E (X (ωs j))
    have hbdd_ωs : ∀ f ∈ ℱ₀, ∀ i : Fin n, ‖f (X (ωs i))‖ ≤ Mω := fun f hf i ↦
      (hℱ_env f (hsub hf) (X (ωs i))).trans
        (Finset.le_sup' (fun j ↦ E (X (ωs j))) (Finset.mem_univ i))
    have hM0 : 0 ≤ Mω := (norm_nonneg _).trans
      ((hℱ_env hℱne.some hℱne.some_mem (X (ωs ⟨0, hn⟩))).trans
        (Finset.le_sup' (fun j ↦ E (X (ωs j))) (Finset.mem_univ ⟨0, hn⟩)))
    have hnn := multivariateEmpiricalRademacherComplexity_nonneg
      (ℱ := ℱ₀) (x := fun i ↦ X (ωs i)) ⟨_, hbdd_ωs⟩
    have hle := multivariateEmpiricalRademacherComplexity_le_of_bdd
      (ℱ := ℱ₀) (x := fun i ↦ X (ωs i)) hM0 hbdd_ωs
    rw [Fintype.card_fin] at hle
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ E (X (ωs i)))
    have hM_le_sum : Mω ≤ ∑ i : Fin n, |E (X (ωs i))| := by
      dsimp only [Mω]; rw [hi₀]
      exact (le_abs_self _).trans (Finset.single_le_sum
        (f := fun j : Fin n ↦ |E (X (ωs j))|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i₀))
    rw [Real.norm_of_nonneg hnn]
    exact hle.trans (mul_le_mul_of_nonneg_left hM_le_sum (Real.sqrt_nonneg _))
  have hint₀ : Integrable (multivariateEmpiricalRademacherComplexity ℱ₀)
      (Measure.pi fun _ : Fin n ↦ μ.map X) :=
    hmap_pi ▸ (integrable_map_measure hm_rad₀.aestronglyMeasurable hmap_meas.aemeasurable).mpr
      hint_on_Pn
  have heq_rad : (multivariateEmpiricalRademacherComplexity ℱ : (Fin n → α) → ℝ) =
      multivariateEmpiricalRademacherComplexity ℱ₀ := funext fun x ↦
    multivariateEmpiricalRademacherComplexity_eq_of_sample_bdd hsub
      ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ E (x i)), fun f hf i ↦
        (hℱ_env f hf (x i)).trans (Finset.le_sup' (fun j ↦ E (x j)) (Finset.mem_univ i))⟩ hlim
  exact heq_rad ▸ hint₀

/-- Vector-contraction bound on the population Rademacher complexity of clipped PGB losses under
pointwise boundedness of `ℱ` and integrability of `multivariateEmpiricalRademacherComplexity ℱ`. -/
theorem populationRademacherComplexity_pgbClip_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) {ℱ : Set (α → EuclideanSpace ℝ (Fin d))}
    (hsep : HasCountablePointwiseDenseVec ℱ) (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C)
    (hRad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map X))
    {h : ℝ} (hh : 0 < h) :
    populationRademacherComplexity (Fin n) μ (pgbClip Z h X Y '' ℱ) ≤
      2 * √2 * (B / h) *
        multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ := by
  have hB : 0 < B := hZ.2.2.1
  rcases ℱ.eq_empty_or_nonempty with rfl | _
  · simp [populationRademacherComplexity_def, multivariatePopulationRademacherComplexity_def]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let 𝒢 : Set (Ω → ℝ) := pgbClip Z h X Y '' ℱ
  let 𝒢₀ : Set (Ω → ℝ) := pgbClip Z h X Y '' ℱ₀
  have h𝒢_bdd : ∀ g ∈ 𝒢, ∀ ω, |g ω| ≤ B := by
    rintro _ ⟨f, _, rfl⟩ ω
    exact abs_pgbClip_le hZ hh X Y f ω
  have h𝒢_dense : ∀ g ∈ 𝒢, ∃ u : ℕ → Ω → ℝ, (∀ k, u k ∈ 𝒢₀) ∧
      ∀ ω, Tendsto (fun k ↦ u k ω) atTop (𝓝 (g ω)) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf
    refine ⟨fun k ↦ pgbClip Z h X Y (u k), fun k ↦ mem_image_of_mem _ (hu k), fun ω ↦ ?_⟩
    dsimp only [pgbClip_apply]
    split_ifs with hω
    · have hcont : Continuous (fun v ↦ pgbLoss Z h v (Y ω)) := by
        refine Metric.continuous_iff.mpr fun u ε hε ↦
          ⟨ε / (2 * B / h + 1), div_pos hε (by positivity), fun v hv ↦ ?_⟩
        rw [Real.dist_eq]; rw [dist_eq_norm] at hv
        have hpos : 0 < 2 * B / h + 1 := by positivity
        calc |pgbLoss Z h v (Y ω) - pgbLoss Z h u (Y ω)|
            ≤ (2 * B / h) * ‖v - u‖ := lipschitz_pgbLoss hZ hh (Y ω) v u
          _ ≤ (2 * B / h + 1) * ‖v - u‖ := by gcongr; linarith
          _ < (2 * B / h + 1) * (ε / (2 * B / h + 1)) := by gcongr
          _ = ε := mul_div_cancel₀ ε hpos.ne'
      exact hcont.continuousAt.tendsto.comp (hu_lim (X ω))
    · exact tendsto_const_nhds
  rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) (image_mono hsub) h𝒢_bdd
    h𝒢_dense]
  have hsample_bdd : ∀ x : Fin n → α, ∃ C, ∀ f ∈ ℱ, ∀ i : Fin n, ‖f (x i)‖ ≤ C := fun x ↦ by
    choose C_fn hC_fn using fun i : Fin n ↦ hℱ_bdd (x i)
    exact ⟨Finset.univ.sup' Finset.univ_nonempty C_fn, fun f hf i ↦
      (hC_fn i f hf).trans (Finset.le_sup' C_fn (Finset.mem_univ i))⟩
  have heq_rad : (multivariateEmpiricalRademacherComplexity ℱ : (Fin n → α) → ℝ) =
      multivariateEmpiricalRademacherComplexity ℱ₀ := funext fun x ↦
    multivariateEmpiricalRademacherComplexity_eq_of_sample_bdd hsub (hsample_bdd x) hlim
  have hpop_eq :
      multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ =
        multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ₀ := by
    simp only [multivariatePopulationRademacherComplexity_def, heq_rad]
  rw [hpop_eq]
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  have hm_rad₀ : Measurable (multivariateEmpiricalRademacherComplexity ℱ₀ : (Fin n → α) → ℝ) :=
    measurable_multivariateEmpiricalRademacherComplexity hcnt fun f hf ↦ hℱ_meas f (hsub hf)
  have hmap_pi : Pn.map (fun ωs : Fin n → Ω ↦ fun i ↦ X (ωs i)) =
      Measure.pi fun _ : Fin n ↦ μ.map X := by
    simpa [Pn] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ μ) (f := fun _ ↦ X)
      (fun _ ↦ hX_meas.aemeasurable)
  have hmap_meas : Measurable (fun ωs : Fin n → Ω ↦ fun i : Fin n ↦ X (ωs i)) :=
    Measurable.of_eval fun i ↦ hX_meas.comp (measurable_pi_apply i)
  have hpop_map :
      multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ₀ =
        ∫ ωs : Fin n → Ω,
          multivariateEmpiricalRademacherComplexity ℱ₀ (fun i ↦ X (ωs i)) ∂Pn := by
    rw [multivariatePopulationRademacherComplexity_def, ← hmap_pi,
      integral_map hmap_meas.aemeasurable hm_rad₀.aestronglyMeasurable]
  rw [hpop_map, populationRademacherComplexity_def, ← integral_const_mul]
  have hpt : ∀ ωs : Fin n → Ω,
      empiricalRademacherComplexity 𝒢₀ ωs ≤
        2 * √2 * (B / h) *
          multivariateEmpiricalRademacherComplexity ℱ₀ (fun i ↦ X (ωs i)) := fun ωs ↦ by
    let φ : Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ω u ↦ if ‖Y ω‖ ≤ 1 then pgbLoss Z h u (Y ω) else 0
    have hφ_lip : ∀ ω u v, |φ ω u - φ ω v| ≤ (2 * B / h) * ‖u - v‖ := fun ω u v ↦ by
      dsimp only [φ]
      split_ifs with hω
      · exact lipschitz_pgbLoss hZ hh (Y ω) u v
      · rw [sub_self, abs_zero]; positivity
    let ℱ₀_X : Set (Ω → EuclideanSpace ℝ (Fin d)) := (fun f ω ↦ f (X ω)) '' ℱ₀
    have h𝒢₀_eq : 𝒢₀ = (fun g ω ↦ φ ω (g ω)) '' ℱ₀_X := by
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨f, hf, rfl⟩
    have hbdd_X : ∃ C, ∀ g ∈ ℱ₀_X, ∀ i : Fin n, ‖g (ωs i)‖ ≤ C := by
      obtain ⟨C, hC⟩ := hsample_bdd fun i ↦ X (ωs i)
      refine ⟨C, ?_⟩
      rintro _ ⟨f, hf, rfl⟩ i
      exact hC f (hsub hf) i
    have hvc := empiricalRademacherComplexity_comp_vector_lipschitz_le (ℱ := ℱ₀_X) (x := ωs)
      hbdd_X (by positivity : 0 ≤ 2 * B / h) φ hφ_lip
    rw [← h𝒢₀_eq] at hvc
    have hm_eq : multivariateEmpiricalRademacherComplexity ℱ₀_X ωs =
        multivariateEmpiricalRademacherComplexity ℱ₀ (fun i ↦ X (ωs i)) := by
      simp only [multivariateEmpiricalRademacherComplexity_def, ℱ₀_X, Set.image_image]
    rw [hm_eq] at hvc
    refine hvc.trans_eq (by ring)
  have hint_lhs : Integrable (empiricalRademacherComplexity 𝒢₀ : (Fin n → Ω) → ℝ) Pn :=
    integrable_empiricalRademacherComplexity_of_bdd (κ := Fin n) μ (hcnt.image _)
      (fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ measurable_pgbClip hZ.1 hZ.2.1 h hX_meas hY_meas
        (hℱ_meas f (hsub hf))) hB.le fun g hg ω ↦ h𝒢_bdd g (image_mono hsub hg) ω
  have hint_rad₀ : Integrable (multivariateEmpiricalRademacherComplexity ℱ₀)
      (Measure.pi fun _ : Fin n ↦ μ.map X) :=
    heq_rad ▸ hRad_int
  have hint_rad_Pn : Integrable (fun ωs : Fin n → Ω ↦
      multivariateEmpiricalRademacherComplexity ℱ₀ (fun i ↦ X (ωs i))) Pn :=
    (integrable_map_measure hm_rad₀.aestronglyMeasurable hmap_meas.aemeasurable).mp
      (hmap_pi ▸ hint_rad₀)
  have hint_rhs : Integrable (fun ωs : Fin n → Ω ↦
      2 * √2 * (B / h) *
        multivariateEmpiricalRademacherComplexity ℱ₀ (fun i ↦ X (ωs i))) Pn :=
    hint_rad_Pn.const_mul (2 * √2 * (B / h))
  exact integral_mono hint_lhs hint_rhs hpt

private lemma measureReal_empiricalSupDiscrepancy_le_two_mul_popRad_add_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {𝒢 : Set (Ω → ℝ)} (hsep : HasCountablePointwiseDense 𝒢)
    (hmeas : ∀ g ∈ 𝒢, Measurable g) {M : ℝ} (hM : 0 < M) (hbdd : ∀ g ∈ 𝒢, ∀ ω, |g ω| ≤ M)
    {R_rad : ℝ} (hR : populationRademacherComplexity (Fin n) P 𝒢 ≤ R_rad)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {ωs : Fin n → Ω | empiricalSupDiscrepancy P 𝒢 ωs ≤
        2 * R_rad + M * √(2 * Real.log (2 / δ) / (n : ℝ))} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let thresh : ℝ := 2 * R_rad + M * √(2 * Real.log (2 / δ) / (n : ℝ))
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have htail : ∀ (ℋ : Set (Ω → ℝ)), HasCountablePointwiseDense ℋ →
      (∀ f ∈ ℋ, Measurable f) → (∀ f ∈ ℋ, ∀ ω, |f ω| ≤ M) →
      populationRademacherComplexity (Fin n) P ℋ ≤ R_rad →
      Pn.real {ωs : Fin n → Ω | thresh < empiricalSupExcess P ℋ ωs} ≤ δ / 2 :=
    fun ℋ hℋ_sep hℋ_meas hℋ_bdd hℋ_rad ↦ by
      obtain ⟨ℋ₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_def (ℱ := ℋ) |>.mp hℋ_sep
      have hm₀ : ∀ f ∈ ℋ₀, Measurable f := fun f hf ↦ hℋ_meas f (hsub hf)
      have hbd₀ : ∀ f ∈ ℋ₀, ∀ ω, |f ω| ≤ M := fun f hf ↦ hℋ_bdd f (hsub hf)
      have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hM.le hbd₀
      rw [← populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hℋ_bdd hlim] at hsym
      let t : ℝ := M * √(2 * Real.log (2 / δ) / (n : ℝ))
      have hmc := (hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin n) P hcnt hm₀ hM.le
        hbd₀).measure_ge_le (by positivity : 0 ≤ t)
      have hsub_set : {ωs : Fin n → Ω | thresh < empiricalSupExcess P ℋ ωs} ⊆
          {ωs : Fin n → Ω | t ≤ empiricalSupExcess P ℋ₀ ωs -
            ∫ y, empiricalSupExcess P ℋ₀ y ∂Pn} := fun ωs hωs ↦ by
        simp only [Set.mem_ofPred_eq] at hωs ⊢
        rw [empiricalSupExcess_eq_of_pointwiseDense P hsub hℋ_meas hℋ_bdd hlim ωs] at hωs
        linarith
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      have hM_ne : M ≠ 0 := hM.ne'
      refine ((measureReal_mono hsub_set).trans hmc).trans_eq ?_
      rw [show -t ^ 2 / (2 * ((M.toNNReal ^ 2 / (Fintype.card (Fin n) : ℝ≥0) : ℝ≥0) : ℝ)) =
        -Real.log (2 / δ) by
        push_cast; rw [Real.coe_toNNReal M hM.le, Fintype.card_fin]
        dsimp [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp,
        Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]
      field_simp
  have hpop_neg : populationRademacherComplexity (Fin n) P ((-·) '' 𝒢) ≤ R_rad := by
    simpa only [populationRademacherComplexity_def, empiricalRademacherComplexity_neg] using hR
  have htail1 := htail 𝒢 hsep hmeas hbdd hR
  have htail2 := htail ((-·) '' 𝒢) hsep.neg (by rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).neg)
    (by rintro _ ⟨f, hf, rfl⟩ ω; simpa using hbdd f hf ω) hpop_neg
  have hbad : {ωs : Fin n → Ω | thresh < empiricalSupDiscrepancy P 𝒢 ωs} ⊆
      {ωs | thresh < empiricalSupExcess P 𝒢 ωs} ∪
        {ωs | thresh < empiricalSupExcess P ((-·) '' 𝒢) ωs} := by
    intro ωs hωs
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hωs ⊢
    by_contra hnot
    push Not at hnot
    have hle : empiricalSupDiscrepancy P 𝒢 ωs ≤ thresh := by
      rcases 𝒢.eq_empty_or_nonempty with rfl | hne
      · simp only [empiricalSupDiscrepancy_empty]; dsimp [thresh]
        have hRnn : 0 ≤ R_rad := by
          have := hR
          have hzero : populationRademacherComplexity (Fin n) P ∅ = 0 := by simp
          linarith
        positivity
      rw [empiricalSupDiscrepancy_def]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      have hint_f : Integrable f P := Integrable.of_bound (hmeas f hf).aestronglyMeasurable M
        (ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf ω))
      have hbd : ∀ ℋ : Set (Ω → ℝ), (∀ g ∈ ℋ, Measurable g ∧ ∀ ω, |g ω| ≤ M) →
          BddAbove ((fun g ↦ empiricalExpectation ωs g - ∫ ω, g ω ∂P) '' ℋ) := fun ℋ hℋ ↦
        ⟨2 * M, fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
          (abs_empiricalExpectation_sub_integral_le_of_osc P
            (Integrable.of_bound (hℋ g hg).1.aestronglyMeasurable M
              (ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le ((hℋ g hg).2 ω)))
            (fun a b ↦ by linarith [abs_sub (g a) (g b), (hℋ g hg).2 a, (hℋ g hg).2 b]) ωs)⟩
      refine abs_le'.mpr ⟨(le_csSup (hbd 𝒢 fun g hg ↦ ⟨hmeas g hg, hbdd g hg⟩)
        ⟨f, hf, rfl⟩).trans hnot.1, ?_⟩
      have heq : -(empiricalExpectation ωs f - ∫ ω, f ω ∂P) =
          empiricalExpectation ωs (-f) - ∫ ω, (-f) ω ∂P := by
        rw [show (-f : Ω → ℝ) = fun ω ↦ -f ω from rfl, empiricalExpectation_neg, integral_neg]
        ring
      exact heq ▸ (le_csSup (hbd ((-·) '' 𝒢) fun _ ⟨g, hg, he⟩ ↦ he ▸
        ⟨(hmeas g hg).neg, fun ω ↦ by simpa using hbdd g hg ω⟩)
        ⟨-f, mem_image_of_mem _ hf, rfl⟩).trans hnot.2
    linarith
  have hbad_meas : Pn.real {ωs : Fin n → Ω | thresh < empiricalSupDiscrepancy P 𝒢 ωs} ≤ δ :=
    (measureReal_mono hbad).trans
      ((measureReal_union_le _ _).trans ((add_le_add htail1 htail2).trans_eq (add_halves δ)))
  have hun : 1 ≤ Pn.real {ωs | empiricalSupDiscrepancy P 𝒢 ωs ≤ thresh} +
      Pn.real {ωs | thresh < empiricalSupDiscrepancy P 𝒢 ωs} :=
    (probReal_univ (μ := Pn)).symm.le.trans ((measureReal_mono fun ωs _ ↦
      (le_or_gt (empiricalSupDiscrepancy P 𝒢 ωs) thresh).elim Or.inl Or.inr).trans
      (measureReal_union_le _ _))
  linarith

private lemma two_mul_log_two_div_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
  have h2_lt : 2 < 1 / δ := (lt_div_iff₀ hδ).2 (by linarith)
  rw [Real.log_div two_ne_zero hδ.ne', show Real.log (1 / δ) = -Real.log δ by
    rw [one_div, Real.log_inv]]
  linarith [Real.log_lt_log zero_lt_two h2_lt,
    show Real.log (1 / δ) = -Real.log δ by rw [one_div, Real.log_inv]]

/-- Uniform generalization error bound for general compact feasible sets `Z`, proved with the sharp
`(B / h) * ℜ^n(ℱ)` scaling valid for all `B > 0` without an integrable envelope assumption: for
`0 < δ < 1 / 2` and `0 < h < 1 / L`, with probability at least `1 - δ`,
`sup_{f ∈ ℱ} |(n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i)) -`
`E[trueDecisionLoss π (f (X ω)) (Y ω)]| ≤ 6 * (B * L * h + (B / h) * ℜ^n(ℱ) +`
`B * √(log (1 / δ) / n))`. -/
theorem uniform_pgbLoss_sub_trueDecisionLoss_general {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) (hsep : HasCountablePointwiseDenseVec ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C)
    (hRad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map X))
    {h δ : ℝ} (hh : 0 < h) (hhL : h < 1 / L) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {ωs : Fin n → Ω |
        sSup ((fun f ↦
          |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
            ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
          6 * (B * L * h +
            (B / h) * multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ +
            B * √(Real.log (1 / δ) / (n : ℝ)))} := by
  have hB : 0 < B := hZ.2.2.1
  have hL : 0 < L := hcond.1
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  let r : ℝ := multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ
  let rhs : ℝ := 6 * (B * L * h + (B / h) * r + B * √(Real.log (1 / δ) / (n : ℝ)))
  let R_rad : ℝ := 2 * √2 * (B / h) * r
  let 𝒢 : Set (Ω → ℝ) := pgbClip Z h X Y '' ℱ
  have hpop := populationRademacherComplexity_pgbClip_le hn hZ hX_meas hY_meas hsep hℱ_meas
    hℱ_bdd hRad_int hh
  have hconc := measureReal_empiricalSupDiscrepancy_le_two_mul_popRad_add_ge μ hn
    (hasCountablePointwiseDense_pgbClip hZ hh X Y hsep)
    (fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ measurable_pgbClip hZ.1 hZ.2.1 h hX_meas hY_meas (hℱ_meas f hf)) hB
    (fun _ ⟨f, _, hEq⟩ ω ↦ hEq ▸ abs_pgbClip_le hZ hh X Y f ω) hpop hδ (by linarith : δ ≤ 1)
  have hAe_pi : ∀ᵐ ωs ∂Pn, ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1 := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq.symm ▸ hY_bnd)
  have hsqrt2 : 4 * √2 ≤ 6 := by
    have hsq : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hexp1 : Real.exp 1 - 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
  have hlog2 := two_mul_log_two_div_le hδ hδ1
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hlog_bd : B * √(2 * Real.log (2 / δ) / (n : ℝ)) ≤
      6 * (B * √(Real.log (1 / δ) / (n : ℝ))) := by
    have hsq : √(2 * Real.log (2 / δ) / (n : ℝ)) ≤ 2 * √(Real.log (1 / δ) / (n : ℝ)) := by
      have h2sq : 2 * √(Real.log (1 / δ) / (n : ℝ)) =
          √((4 * Real.log (1 / δ)) / (n : ℝ)) := by
        rw [show (4 * Real.log (1 / δ)) / (n : ℝ) = 2 ^ 2 * (Real.log (1 / δ) / (n : ℝ)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      rw [h2sq]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hsq hB.le,
      mul_nonneg hB.le (Real.sqrt_nonneg (Real.log (1 / δ) / (n : ℝ)))]
  have hr_nn : 0 ≤ r := by
    rcases ℱ.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · simp [r]
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      have hp : 0 ≤ populationRademacherComplexity (Fin n) μ 𝒢 := by
        rw [populationRademacherComplexity_def]
        refine integral_nonneg fun ωs ↦ empiricalRademacherComplexity_nonneg
          ⟨B, fun g hg i ↦ ?_⟩
        obtain ⟨f, _, rfl⟩ := hg
        exact abs_pgbClip_le hZ hh X Y f (ωs i)
      exact nonneg_of_mul_nonneg_right (hp.trans hpop) (by positivity)
  have hrhs_nn : 0 ≤ rhs := by dsimp only [rhs]; positivity
  have hsub : {ωs : Fin n → Ω | empiricalSupDiscrepancy μ 𝒢 ωs ≤
        2 * R_rad + B * √(2 * Real.log (2 / δ) / (n : ℝ))} ∩
      {ωs : Fin n → Ω | ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1} ⊆
      {ωs : Fin n → Ω | sSup ((fun f ↦
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
          ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤ rhs} := by
    rintro ωs ⟨hdisc, hY_all⟩
    simp only [Set.mem_ofPred_eq] at hdisc hY_all ⊢
    rcases ℱ.eq_empty_or_nonempty with rfl | hne
    · simpa using hrhs_nn
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hemp_eq : ((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) =
        empiricalExpectation ωs (pgbClip Z h X Y f) := by
      rw [empiricalExpectation_def, Fintype.card_fin]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [pgbClip_apply, hY_all i]
    have hint_eq : ∫ ω, pgbLoss Z h (f (X ω)) (Y ω) ∂μ =
        ∫ ω, pgbClip Z h X Y f ω ∂μ :=
      (integral_congr_ae (pgbClip_ae_eq Z h X hY_bnd f)).symm
    have hosc_g : ∀ ⦃g⦄, g ∈ 𝒢 → Integrable g μ := by
      rintro _ ⟨g', hg', rfl⟩
      exact Integrable.of_bound (measurable_pgbClip hZ.1 hZ.2.1 h hX_meas hY_meas
        (hℱ_meas g' hg')).aestronglyMeasurable B (ae_of_all μ fun ω ↦
        (Real.norm_eq_abs _).trans_le (abs_pgbClip_le hZ hh X Y g' ω))
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hbd_above : BddAbove ((fun g ↦ |empiricalExpectation ωs g - ∫ ω, g ω ∂μ|) '' 𝒢) :=
      bddAbove_empiricalSupDiscrepancy_of_osc μ hosc_g (B := 2 * B) (fun g hg a b ↦ by
        obtain ⟨g', _, rfl⟩ := hg
        linarith [abs_sub (pgbClip Z h X Y g' a) (pgbClip Z h X Y g' b),
          abs_pgbClip_le hZ hh X Y g' a, abs_pgbClip_le hZ hh X Y g' b]) ωs
    have h1 := (abs_sub_le_empiricalSupDiscrepancy hbd_above
      (mem_image_of_mem _ hf)).trans hdisc
    have h2 := abs_integral_pgbLoss_sub_trueDecisionLoss_le hZ hX_meas hY_meas hY_bnd hcond hπ
      hπ_meas hf (hℱ_meas f hf) hh hhL
    have htri := abs_add_le
      (empiricalExpectation ωs (pgbClip Z h X Y f) - ∫ ω, pgbClip Z h X Y f ω ∂μ)
      (∫ ω, pgbLoss Z h (f (X ω)) (Y ω) ∂μ - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ)
    have hsum_eq :
        (empiricalExpectation ωs (pgbClip Z h X Y f) - ∫ ω, pgbClip Z h X Y f ω ∂μ) +
          (∫ ω, pgbLoss Z h (f (X ω)) (Y ω) ∂μ - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ) =
        ((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
          ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ := by
      rw [hemp_eq, hint_eq]; ring
    rw [hsum_eq] at htri
    have hrad_bd : 2 * R_rad ≤ 6 * ((B / h) * r) := by
      calc 2 * R_rad = (4 * √2) * ((B / h) * r) := by dsimp [R_rad]; ring
        _ ≤ 6 * ((B / h) * r) := mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
    have hbias_bd : (Real.exp 1 - 1) * B * L * h ≤ 6 * (B * L * h) := by
      calc (Real.exp 1 - 1) * B * L * h = (Real.exp 1 - 1) * (B * L * h) := by ring
        _ ≤ 6 * (B * L * h) := mul_le_mul_of_nonneg_right hexp1 (by positivity)
    dsimp only [rhs]
    linarith [htri, h1, h2, hrad_bd, hbias_bd, hlog_bd]
  have hnull : Pn {ωs : Fin n → Ω | ¬ ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1} = 0 :=
    ae_iff.mp hAe_pi
  have hmeas_inter : Pn.real
      {ωs : Fin n → Ω | empiricalSupDiscrepancy μ 𝒢 ωs ≤
        2 * R_rad + B * √(2 * Real.log (2 / δ) / (n : ℝ))} ≤
      Pn.real ({ωs : Fin n → Ω | empiricalSupDiscrepancy μ 𝒢 ωs ≤
          2 * R_rad + B * √(2 * Real.log (2 / δ) / (n : ℝ))} ∩
        {ωs : Fin n → Ω | ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1}) := by
    let A := {ωs : Fin n → Ω | empiricalSupDiscrepancy μ 𝒢 ωs ≤
      2 * R_rad + B * √(2 * Real.log (2 / δ) / (n : ℝ))}
    let C := {ωs : Fin n → Ω | ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1}
    have hsplit : A ⊆ (A ∩ C) ∪ Cᶜ := fun ωs hωs ↦
      (em (ωs ∈ C)).elim (fun hc ↦ Or.inl ⟨hωs, hc⟩) Or.inr
    have hnull_real : Pn.real Cᶜ = 0 := by
      rw [measureReal_def, show Cᶜ = {ωs : Fin n → Ω | ¬ ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1} from rfl,
        hnull, ENNReal.toReal_zero]
    linarith [(measureReal_mono hsplit (measure_ne_top Pn _)).trans
      (measureReal_union_le (μ := Pn) (A ∩ C) Cᶜ)]
  exact hconc.trans (hmeas_inter.trans (measureReal_mono hsub))

/-- Corollary of `uniform_pgbLoss_sub_trueDecisionLoss_general` under `1 ≤ B`, yielding the
`(B ^ 2 / h) * ℜ^n(ℱ)` scaling. -/
theorem uniform_pgbLoss_sub_trueDecisionLoss_general_of_one_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    (hB1 : 1 ≤ B) {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) (hsep : HasCountablePointwiseDenseVec ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C)
    (hRad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map X))
    {h δ : ℝ} (hh : 0 < h) (hhL : h < 1 / L) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {ωs : Fin n → Ω |
        sSup ((fun f ↦
          |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
            ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
          6 * (B * L * h +
            (B ^ 2 / h) * multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ +
            B * √(Real.log (1 / δ) / (n : ℝ)))} := by
  have hgen := uniform_pgbLoss_sub_trueDecisionLoss_general hn hZ hX_meas hY_meas hY_bnd hcond hπ
    hπ_meas hsep hℱ_meas hℱ_bdd hRad_int hh hhL hδ hδ1
  refine hgen.trans (measureReal_mono fun ωs hωs ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hωs ⊢
  have hB : 0 < B := hZ.2.2.1
  have hr_nn : 0 ≤ multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rcases ℱ.eq_empty_or_nonempty with rfl | _
    · simp
    · have hpop := populationRademacherComplexity_pgbClip_le hn hZ hX_meas hY_meas hsep hℱ_meas
        hℱ_bdd hRad_int hh
      have hp : 0 ≤ populationRademacherComplexity (Fin n) μ (pgbClip Z h X Y '' ℱ) := by
        rw [populationRademacherComplexity_def]
        refine integral_nonneg fun ωs ↦ empiricalRademacherComplexity_nonneg ⟨B, ?_⟩
        rintro _ ⟨f, _, rfl⟩ i
        exact abs_pgbClip_le hZ hh X Y f (ωs i)
      exact nonneg_of_mul_nonneg_right (hp.trans hpop) (by positivity)
  have hB_le : B / h ≤ B ^ 2 / h :=
    div_le_div_of_nonneg_right (by nlinarith [hB]) hh.le
  exact hωs.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB_le hr_nn)) le_rfl)
    (by norm_num))

/-- Envelope specialization of `uniform_pgbLoss_sub_trueDecisionLoss_general`. -/
theorem uniform_pgbLoss_sub_trueDecisionLoss_general_of_envelope {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) (hsep : HasCountablePointwiseDenseVec ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) {E : α → ℝ}
    (hE_int : Integrable (fun ω ↦ E (X ω)) μ) (hℱ_env : ∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a)
    {h δ : ℝ} (hh : 0 < h) (hhL : h < 1 / L) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {ωs : Fin n → Ω |
        sSup ((fun f ↦
          |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
            ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
          6 * (B * L * h +
            (B / h) * multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ +
            B * √(Real.log (1 / δ) / (n : ℝ)))} :=
  uniform_pgbLoss_sub_trueDecisionLoss_general hn hZ hX_meas hY_meas hY_bnd hcond hπ hπ_meas
    hsep hℱ_meas (fun a ↦ ⟨E a, fun f hf ↦ hℱ_env f hf a⟩)
    (integrable_multivariateEmpiricalRademacherComplexity_of_envelope hX_meas hsep hℱ_meas hE_int
      hℱ_env) hh hhL hδ hδ1

/-- Integrability and one-sided-Rademacher expectation bound for `empiricalSupDiscrepancy`:
for any pointwise-separable, uniformly `M`-bounded measurable class `𝒢`,
`E[empiricalSupDiscrepancy P 𝒢] ≤ 2 * populationRademacherComplexity (Fin n) P 𝒢 +`
`M * √(2 * log 2 / n)`. -/
theorem integral_empiricalSupDiscrepancy_le_two_mul_popRad_add {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {𝒢 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g) {M : ℝ} (hM : 0 < M)
    (hbdd : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ M) :
    Integrable (empiricalSupDiscrepancy P 𝒢) (Measure.pi fun _ : Fin n ↦ P) ∧
      ∫ x : Fin n → α, empiricalSupDiscrepancy P 𝒢 x ∂(Measure.pi fun _ : Fin n ↦ P) ≤
        2 * populationRademacherComplexity (Fin n) P 𝒢 + M * √(2 * Real.log 2 / (n : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_def (ℱ := 𝒢) |>.mp hsep
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hmeas g (hsub hg)
  have hbd₀ : ∀ g ∈ 𝒢₀, ∀ a, |g a| ≤ M := fun g hg ↦ hbdd g (hsub hg)
  have hint₀ : ∀ g ∈ 𝒢₀, Integrable g P := fun g hg ↦ Integrable.of_bound
    (hm₀ g hg).aestronglyMeasurable M
    (ae_of_all P fun a ↦ (Real.norm_eq_abs _).trans_le (hbd₀ g hg a))
  have hosc₀ : ∀ g ∈ 𝒢₀, ∀ a b : α, |g a - g b| ≤ 2 * M := fun g hg a b ↦ by
    linarith [abs_sub (g a) (g b), hbd₀ g hg a, hbd₀ g hg b]
  have heq_disc : (empiricalSupDiscrepancy P 𝒢 : (Fin n → α) → ℝ) =
      empiricalSupDiscrepancy P 𝒢₀ := funext fun x ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense P hsub hmeas hbdd hlim x
  have hint_disc₀ : Integrable (empiricalSupDiscrepancy P 𝒢₀) Pn :=
    integrable_empiricalSupDiscrepancy_of_osc P hcnt hm₀ hint₀ (by positivity) hosc₀
  have hint_disc : Integrable (empiricalSupDiscrepancy P 𝒢) Pn := heq_disc ▸ hint_disc₀
  refine ⟨hint_disc, ?_⟩
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · simp only [empiricalSupDiscrepancy_empty, integral_zero, populationRademacherComplexity_empty,
      mul_zero, zero_add]
    exact mul_nonneg hM.le (Real.sqrt_nonneg _)
  have hne₀ : 𝒢₀.Nonempty := let ⟨g, hg⟩ := hne; let ⟨u, hu, _⟩ := hlim g hg; ⟨u 0, hu 0⟩
  have hcnt_neg : ((-·) '' 𝒢₀).Countable := hcnt.image _
  have hm_neg : ∀ g ∈ (-·) '' 𝒢₀, Measurable g := by rintro _ ⟨g, hg, rfl⟩; exact (hm₀ g hg).neg
  have hbd_neg : ∀ g ∈ (-·) '' 𝒢₀, ∀ a, |g a| ≤ M := by
    rintro _ ⟨g, hg, rfl⟩ a; simpa using hbd₀ g hg a
  have hint_neg : ∀ g ∈ (-·) '' 𝒢₀, Integrable g P := by
    rintro _ ⟨g, hg, rfl⟩; exact (hint₀ g hg).neg
  have hosc_neg : ∀ g ∈ (-·) '' 𝒢₀, ∀ a b : α, |g a - g b| ≤ 2 * M := fun g hg a b ↦ by
    linarith [abs_sub (g a) (g b), hbd_neg g hg a, hbd_neg g hg b]
  let U₁ : (Fin n → α) → ℝ := empiricalSupExcess P 𝒢₀
  let U₂ : (Fin n → α) → ℝ := empiricalSupExcess P ((-·) '' 𝒢₀)
  have hint_U₁ : Integrable U₁ Pn :=
    integrable_empiricalSupExcess_of_osc P hcnt hm₀ hint₀ (by positivity) hosc₀
  have hint_U₂ : Integrable U₂ Pn :=
    integrable_empiricalSupExcess_of_osc P hcnt_neg hm_neg hint_neg (by positivity) hosc_neg
  have hmax_eq : ∀ x, empiricalSupDiscrepancy P 𝒢₀ x = max (U₁ x) (U₂ x) := fun x ↦ by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · rw [empiricalSupDiscrepancy_def]
      refine csSup_le (hne₀.image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hbd₁ := bddAbove_empiricalSupExcess_of_osc P hint₀ hosc₀ x
      have hbd₂ := bddAbove_empiricalSupExcess_of_osc P hint_neg hosc_neg x
      have h1 : empiricalExpectation x g - ∫ a, g a ∂P ≤ U₁ x := le_empiricalSupExcess hbd₁ hg
      have h2 : -(empiricalExpectation x g - ∫ a, g a ∂P) ≤ U₂ x := by
        have heq : -(empiricalExpectation x g - ∫ a, g a ∂P) =
            empiricalExpectation x (-g) - ∫ a, (-g) a ∂P := by
          rw [show (-g : α → ℝ) = fun a ↦ -g a from rfl, empiricalExpectation_neg, integral_neg]
          ring
        exact heq ▸ le_empiricalSupExcess hbd₂ (mem_image_of_mem _ hg)
      exact abs_le'.mpr ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
    · exact empiricalSupExcess_le_empiricalSupDiscrepancy hne₀
        (bddAbove_empiricalSupDiscrepancy_of_osc P hint₀ hosc₀ x)
    · dsimp only [U₂]
      rw [empiricalSupExcess_def]
      refine csSup_le ((hne₀.image _).image _) ?_
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have heq : empiricalExpectation x (-g) - ∫ a, (-g) a ∂P =
          -(empiricalExpectation x g - ∫ a, g a ∂P) := by
        rw [show (-g : α → ℝ) = fun a ↦ -g a from rfl, empiricalExpectation_neg, integral_neg]
        ring
      dsimp only
      rw [heq]
      exact (neg_le_abs _).trans (abs_sub_le_empiricalSupDiscrepancy
        (bddAbove_empiricalSupDiscrepancy_of_osc P hint₀ hosc₀ x) hg)
  have heq_rad : populationRademacherComplexity (Fin n) P 𝒢₀ =
      populationRademacherComplexity (Fin n) P 𝒢 :=
    (populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim).symm
  have hsym₁ : ∫ y, U₁ y ∂Pn ≤ 2 * populationRademacherComplexity (Fin n) P 𝒢 := by
    rw [← heq_rad]
    exact integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt hm₀ hM.le hbd₀
  have hsym₂ : ∫ y, U₂ y ∂Pn ≤ 2 * populationRademacherComplexity (Fin n) P 𝒢 := by
    have hpop_neg : populationRademacherComplexity (Fin n) P ((-·) '' 𝒢₀) =
        populationRademacherComplexity (Fin n) P 𝒢 := by
      rw [← heq_rad, populationRademacherComplexity_def, populationRademacherComplexity_def]
      simp only [empiricalRademacherComplexity_neg]
    rw [← hpop_neg]
    exact integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcnt_neg hm_neg hM.le
      hbd_neg
  let m₁ : ℝ := ∫ y, U₁ y ∂Pn
  let m₂ : ℝ := ∫ y, U₂ y ∂Pn
  let W₁ : (Fin n → α) → ℝ := fun x ↦ U₁ x - m₁
  let W₂ : (Fin n → α) → ℝ := fun x ↦ U₂ x - m₂
  have hint_W₁ : Integrable W₁ Pn := hint_U₁.sub (integrable_const _)
  have hint_W₂ : Integrable W₂ Pn := hint_U₂.sub (integrable_const _)
  have hint_max : Integrable (fun x ↦ max (W₁ x) (W₂ x)) Pn := hint_W₁.sup hint_W₂
  have hpt : ∀ x, empiricalSupDiscrepancy P 𝒢 x ≤
      2 * populationRademacherComplexity (Fin n) P 𝒢 + max (W₁ x) (W₂ x) := fun x ↦ by
    rw [heq_disc, hmax_eq x]
    exact max_le (by dsimp [W₁, m₁]; linarith [hsym₁, le_max_left (W₁ x) (W₂ x)])
      (by dsimp [W₂, m₂]; linarith [hsym₂, le_max_right (W₁ x) (W₂ x)])
  have hmono_int : ∫ x, empiricalSupDiscrepancy P 𝒢 x ∂Pn ≤
      2 * populationRademacherComplexity (Fin n) P 𝒢 + ∫ x, max (W₁ x) (W₂ x) ∂Pn := by
    have h1 := integral_mono hint_disc ((integrable_const _).add hint_max) hpt
    simp only [Pi.add_apply] at h1
    rw [integral_add (integrable_const _) hint_max, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at h1
    exact h1
  let v : ℝ≥0 := M.toNNReal ^ 2 / (Fintype.card (Fin n) : ℝ≥0)
  have hsub₁ : HasSubgaussianMGF W₁ v Pn :=
    hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin n) P hcnt hm₀ hM.le hbd₀
  have hsub₂ : HasSubgaussianMGF W₂ v Pn :=
    hasSubgaussianMGF_empiricalSupExcess_of_bdd (κ := Fin n) P hcnt_neg hm_neg hM.le hbd_neg
  have hv_eq : (v : ℝ) = M ^ 2 / (n : ℝ) := by
    simp [v, Real.coe_toNNReal M hM.le, Fintype.card_fin]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < (v : ℝ) := by rw [hv_eq]; positivity
  let t : ℝ := M * √(2 * Real.log 2 / (n : ℝ))
  let s : ℝ := √(2 * Real.log 2 / (v : ℝ))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hexp_pt : ∀ x, s * (max (W₁ x) (W₂ x) - t) + 1 ≤
      Real.exp (-s * t) * (Real.exp (s * W₁ x) + Real.exp (s * W₂ x)) := fun x ↦ by
    have h1 := Real.add_one_le_exp (s * (max (W₁ x) (W₂ x) - t))
    refine h1.trans ?_
    have h2 : Real.exp (s * (max (W₁ x) (W₂ x) - t)) =
        Real.exp (-s * t) * Real.exp (s * max (W₁ x) (W₂ x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_total (W₁ x) (W₂ x) with hle | hle
    · rw [max_eq_right hle]; linarith [(Real.exp_pos (s * W₁ x)).le]
    · rw [max_eq_left hle]; linarith [(Real.exp_pos (s * W₂ x)).le]
  have hint_sub : Integrable (fun x ↦ max (W₁ x) (W₂ x) - t) Pn := hint_max.sub (integrable_const t)
  have hint_mul : Integrable (fun x ↦ s * (max (W₁ x) (W₂ x) - t)) Pn := hint_sub.const_mul s
  have hint_lhs : Integrable (fun x ↦ s * (max (W₁ x) (W₂ x) - t) + 1) Pn :=
    hint_mul.add (integrable_const 1)
  have hint_sum_rhs : Integrable (fun x ↦ Real.exp (s * W₁ x) + Real.exp (s * W₂ x)) Pn :=
    (hsub₁.integrable_exp_mul s).add (hsub₂.integrable_exp_mul s)
  have hint_rhs : Integrable (fun x ↦ Real.exp (-s * t) *
      (Real.exp (s * W₁ x) + Real.exp (s * W₂ x))) Pn :=
    hint_sum_rhs.const_mul _
  have hint_exp := integral_mono hint_lhs hint_rhs hexp_pt
  rw [integral_add hint_mul (integrable_const 1), integral_const_mul,
    integral_sub hint_max (integrable_const t), integral_const, integral_const,
    probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul,
    integral_const_mul, integral_add (hsub₁.integrable_exp_mul s) (hsub₂.integrable_exp_mul s)]
    at hint_exp
  have hmgf₁ : ∫ x, Real.exp (s * W₁ x) ∂Pn ≤ Real.exp ((v : ℝ) * s ^ 2 / 2) := hsub₁.mgf_le s
  have hmgf₂ : ∫ x, Real.exp (s * W₂ x) ∂Pn ≤ Real.exp ((v : ℝ) * s ^ 2 / 2) := hsub₂.mgf_le s
  have hst_eq : s * t = 2 * Real.log 2 := by
    calc s * t = (√(2 * Real.log 2 * (n : ℝ)) / M) * (M * (√(2 * Real.log 2) / √(n : ℝ))) := by
          dsimp [s, t]
          rw [hv_eq, show 2 * Real.log 2 / (M ^ 2 / (n : ℝ)) = 2 * Real.log 2 * (n : ℝ) / M ^ 2
            by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hM.le,
            Real.sqrt_div (by positivity)]
      _ = (√(2 * Real.log 2) * √(n : ℝ)) * (√(2 * Real.log 2) / √(n : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]; field_simp [hM.ne']
      _ = √(2 * Real.log 2) * √(2 * Real.log 2) := by
          rw [mul_assoc, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hn_pos)]
      _ = 2 * Real.log 2 := Real.mul_self_sqrt (by positivity)
  have hvs_eq : (v : ℝ) * s ^ 2 / 2 = Real.log 2 := by
    dsimp [s]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hv_pos.ne']
  have hrhs_eval : Real.exp (-s * t) *
      (∫ x, Real.exp (s * W₁ x) ∂Pn + ∫ x, Real.exp (s * W₂ x) ∂Pn) ≤ 1 := by
    calc Real.exp (-s * t) * (∫ x, Real.exp (s * W₁ x) ∂Pn + ∫ x, Real.exp (s * W₂ x) ∂Pn)
        ≤ Real.exp (-s * t) * (2 * Real.exp ((v : ℝ) * s ^ 2 / 2)) := by
          gcongr; linarith [hmgf₁, hmgf₂]
      _ = 2 * Real.exp (-s * t + (v : ℝ) * s ^ 2 / 2) := by rw [Real.exp_add]; ring
      _ = 2 * Real.exp (-Real.log 2) := by
          rw [show -s * t + (v : ℝ) * s ^ 2 / 2 = -(s * t) + (v : ℝ) * s ^ 2 / 2 by ring,
            hst_eq, hvs_eq, show -(2 * Real.log 2) + Real.log 2 = -Real.log 2 by ring]
      _ = 1 := by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  have hmax_le : ∫ x, max (W₁ x) (W₂ x) ∂Pn ≤ t := by
    have hprod_le : s * (∫ x, max (W₁ x) (W₂ x) ∂Pn - t) ≤ 0 := by linarith [hint_exp, hrhs_eval]
    linarith [nonpos_of_mul_nonpos_right hprod_le hs_pos]
  exact hmono_int.trans (add_le_add le_rfl hmax_le)

end GeneralFeasibleSet
end Papers.arxiv_2402_03256

end
