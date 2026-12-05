module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Battulga Gankhuu, "Derivative Preserving
   Conditions in Conditional Expectation Operator", arXiv:2406.18180,
   https://arxiv.org/abs/2406.18180. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2406_18180.ExpectedShortfall
public import TauCeti.Probability.Distributions.Gaussian.PDF
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Higher-Order Derivatives of Expected Shortfall Under Comonotonic Quantile Coupling

This module completes the formalization of Section 3 (Proposition 3, Corollary 3) of Battulga
Gankhuu, *Derivative Preserving Conditions in Conditional Expectation Operator*
(`arXiv:2406.18180v1`) for arbitrary derivative orders $n \ge 1$ under comonotonic uniform
quantile coupling, together with multidimensional portfolio loss witnesses:

* **Arbitrary-order ($n \ge 1$) Expected Shortfall derivatives under comonotonic coupling**:
  `Papers.arxiv_2406_18180.IsComonotonicQuantileCoupling`,
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic` (Proposition 3, (3.4)),
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_measure_singleton_eq_zero`, and
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_hasPDF` (Corollary 3, (3.19)).
* **Concrete multidimensional portfolio witnesses**:
  `Papers.arxiv_2406_18180.linearGaussianLoss` and
  `deriv_rvExpectedShortfall_linearGaussianLoss_single` ($d = 2$, $n = 1$ bivariate Gaussian), and
  `expComonotonicLoss`, `hasPDF_expComonotonicLoss`,
  `isComonotonicQuantileCoupling_expComonotonicLoss`, and
  `iteratedDeriv_two_rvExpectedShortfall_expComonotonicLoss` ($d = 2$, $n = 2$ nonlinear
  comonotonic exponential-uniform loss).

## Main declarations

* `Papers.arxiv_2406_18180.IsComonotonicQuantileCoupling`,
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic`,
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_measure_singleton_eq_zero`,
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_hasPDF`
* `Papers.arxiv_2406_18180.linearGaussianLoss`,
  `deriv_rvExpectedShortfall_linearGaussianLoss_single`
* `Papers.arxiv_2406_18180.expComonotonicLoss`, `hasPDF_expComonotonicLoss`,
  `isComonotonicQuantileCoupling_expComonotonicLoss`,
  `iteratedDeriv_two_rvExpectedShortfall_expComonotonicLoss`

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.18180v1`); see `README.md` (`## Formalization Notes`) for
details on the higher-order quantile coupling condition in (3.8):
* Proposition 3, (3.4) ($n \ge 1$ under comonotonic quantile coupling):
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic`
* Corollary 3, (3.19) ($n \ge 1$ under comonotonic quantile coupling):
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_measure_singleton_eq_zero`,
  `iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_hasPDF`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_18180

/-! ### Higher-order derivatives ($n \ge 1$) under comonotonic uniform coupling -/

section ComonotonicHigherOrder

/-- A family of real random variables `L : α' → Ω → ℝ` is **comonotonically coupled** to a uniform
random variable `U : Ω → ℝ` on `I ⊆ α'` under `P` if `U` has law `volume.restrict (Set.Ioo 0 1)`
with values in `Set.Ioo 0 1` and `L y ω = (P.map (L y)).quantile (U ω)` for all `y ∈ I` and `ω`. -/
def IsComonotonicQuantileCoupling {Ω α' : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → ℝ) (I : Set α') (L : α' → Ω → ℝ) : Prop :=
  HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P ∧ (∀ ω, U ω ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ y ∈ I, ∀ ω, L y ω = (P.map (L y)).quantile (U ω)

/-- Definitional equality for `IsComonotonicQuantileCoupling`. -/
lemma isComonotonicQuantileCoupling_def {Ω α' : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → ℝ) (I : Set α') (L : α' → Ω → ℝ) : IsComonotonicQuantileCoupling P U I L =
      (HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P ∧ (∀ ω, U ω ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ y ∈ I, ∀ ω, L y ω = (P.map (L y)).quantile (U ω)) := by rfl

/-- Equivalence characterization of `IsComonotonicQuantileCoupling`. -/
@[simp, grind =] lemma isComonotonicQuantileCoupling_iff {Ω α' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {I : Set α'} {L : α' → Ω → ℝ} :
    IsComonotonicQuantileCoupling P U I L ↔ HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P ∧
      (∀ ω, U ω ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ y ∈ I, ∀ ω, L y ω = (P.map (L y)).quantile (U ω) := by rfl

private lemma iteratedDeriv_shift_ray {Ω : Type*} {d : ℕ} (n : ℕ)
    (L : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (ω : Ω)
    (s : ℝ) : iteratedDeriv n
      (fun u : ℝ ↦ L ((x + s • EuclideanSpace.single i 1) + u • EuclideanSpace.single i 1) ω) 0 =
      iteratedDeriv n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) s := by
  have hshift : (fun u : ℝ ↦
      L ((x + s • EuclideanSpace.single i 1) + u • EuclideanSpace.single i 1) ω) =
      fun u : ℝ ↦ L (x + (s + u) • EuclideanSpace.single i 1) ω := by
    ext u; rw [add_assoc, ← add_smul]
  rw [hshift]; simpa only [add_zero] using congrFun
    (iteratedDeriv_comp_const_add n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) s) 0

private lemma aestronglyMeasurable_ray_deriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℝ → Ω → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hF_meas : ∀ t ∈ Metric.ball (0 : ℝ) δ, AEStronglyMeasurable (F t) P)
    (hF_diff : ∀ ω, DifferentiableAt ℝ (F · ω) 0) :
    AEStronglyMeasurable (fun ω ↦ deriv (F · ω) 0) P := by
  obtain ⟨v, hv⟩ := (𝓝[≠] (0 : ℝ)).exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.eventually
    (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ_pos) {0}))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k ω ↦ (v (k + N))⁻¹ * (F (v (k + N)) ω - F 0 ω))
    (fun k ↦ ((hF_meas _ (hN _ (Nat.le_add_left N k)).1).sub
      (hF_meas 0 (Metric.mem_ball_self hδ_pos))).const_mul _) (ae_of_all _ fun ω ↦ ?_)
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (F t ω - F 0 ω)) (𝓝[≠] 0) (𝓝 (deriv (F · ω) 0)) := by
    simpa [slope_def_field, div_eq_inv_mul, zero_add] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hF_diff ω).hasDerivAt
  simpa only [Function.comp_def] using hsl.comp (hv.comp (tendsto_add_atTop_nat N))

private lemma iteratedDeriv_integral_of_dominated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) {s : Set ℝ} (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s)
    {F : ℝ → Ω → ℝ} (hF_int : ∀ t ∈ s, Integrable (F t) μ)
    (hF_diff : ∀ ω, ContDiffOn ℝ n (F · ω) s) {Z : Ω → ℝ} (hZ_int : Integrable Z μ)
    (hZ_bound : ∀ k, 1 ≤ k → k ≤ n → ∀ t ∈ s, ∀ ω, |iteratedDeriv k (F · ω) t| ≤ Z ω) :
    Integrable (fun ω ↦ iteratedDeriv n (F · ω) 0) μ ∧
      iteratedDeriv n (fun t ↦ ∫ ω, F t ω ∂μ) 0 = ∫ ω, iteratedDeriv n (F · ω) 0 ∂μ := by
  have key : ∀ k ≤ n, ∀ t ∈ s, Integrable (fun ω ↦ iteratedDeriv k (F · ω) t) μ ∧
      iteratedDeriv k (fun u ↦ ∫ ω, F u ω ∂μ) t = ∫ ω, iteratedDeriv k (F · ω) t ∂μ := by
    intro k; induction k with
    | zero => intro _ t ht; exact ⟨by simpa only [iteratedDeriv_zero] using hF_int t ht, by simp⟩
    | succ k ih =>
      intro hk t₀ ht₀
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hs_nhds : s ∈ 𝓝 t₀ := hs.mem_nhds ht₀
      let G : ℝ → Ω → ℝ := fun t ω ↦ iteratedDeriv k (F · ω) t
      let G' : ℝ → Ω → ℝ := fun t ω ↦ iteratedDeriv (k + 1) (F · ω) t
      have hG_diff : ∀ ω, ∀ t ∈ s, HasDerivAt (G · ω) (G' t ω) t := fun ω t ht ↦ by
        have hd := (((hF_diff ω).differentiableOn_iteratedDerivWithin (by norm_cast)
          hs.uniqueDiffOn t ht).differentiableAt (hs.mem_nhds ht)).congr_of_eventuallyEq
          ((Filter.eventually_mem_set.mpr (hs.mem_nhds ht)).mono fun v hv ↦
            (iteratedDerivWithin_of_isOpen hs hv).symm)
        simpa only [G, G', iteratedDeriv_succ] using hd.hasDerivAt
      have hG'_meas : AEStronglyMeasurable (G' t₀) μ := by
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hs t₀ ht₀
        have hm := aestronglyMeasurable_ray_deriv (P := μ) (F := fun u ω ↦ G (t₀ + u) ω) hδ_pos
          (fun u hu ↦ (ih hk_le _ (hδ_sub (by
            simpa [Metric.mem_ball, dist_self_add_left] using Metric.mem_ball.mp hu))).1
            |>.aestronglyMeasurable)
          (fun ω ↦ by
            have hd0 := (hG_diff ω t₀ ht₀).differentiableAt
            rw [← add_zero t₀] at hd0; exact hd0.comp (0 : ℝ) (by fun_prop))
        refine hm.congr (ae_of_all _ fun ω ↦ ?_)
        dsimp only [G']; rw [deriv_comp_const_add (G · ω) t₀, add_zero, iteratedDeriv_succ]
      obtain ⟨hint', hderiv'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
        ((Filter.eventually_mem_set.mpr hs_nhds).mono fun t ht ↦
          (ih hk_le t ht).1.aestronglyMeasurable) (ih hk_le t₀ ht₀).1 hG'_meas
        (ae_of_all _ fun ω t ht ↦ by
          rw [Real.norm_eq_abs]; exact hZ_bound (k + 1) (Nat.succ_pos k) hk t ht ω)
        hZ_int (ae_of_all _ hG_diff)
      have hcongr_int : (fun t ↦ ∫ ω, G t ω ∂μ) =ᶠ[𝓝 t₀]
          iteratedDeriv k (fun u ↦ ∫ ω, F u ω ∂μ) :=
        (Filter.eventually_mem_set.mpr hs_nhds).mono fun t ht ↦ (ih hk_le t ht).2.symm
      exact ⟨hint', by
        rw [iteratedDeriv_succ, ← (hderiv'.congr_of_eventuallyEq hcongr_int.symm).deriv]⟩
  exact key n le_rfl 0 hs0

private lemma iteratedDeriv_zero_eq_of_eqOn_Ici (n : ℕ) {T : Set ℝ} (hT : IsOpen T)
    (h0 : (0 : ℝ) ∈ T) {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiffOn ℝ n f₁ T) (hf₂ : ContDiffOn ℝ n f₂ T)
    (heq : Set.EqOn f₁ f₂ (T ∩ Set.Ici 0)) : iteratedDeriv n f₁ 0 = iteratedDeriv n f₂ 0 := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hT 0 h0
  have hIoo_sub : Set.Ioo (0 : ℝ) δ ⊆ T ∩ Set.Ici 0 := fun t ht ↦ ⟨hδ_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2), ht.1.le⟩
  have heq_Ioo := (heq.mono hIoo_sub).iteratedDeriv_of_isOpen isOpen_Ioo n
  have hcont₁ : ContinuousAt (iteratedDeriv n f₁) 0 :=
    ((hf₁.continuousOn_iteratedDerivWithin le_rfl hT.uniqueDiffOn).congr
      (fun _ ht ↦ (iteratedDerivWithin_of_isOpen hT ht).symm)).continuousAt (hT.mem_nhds h0)
  have hcont₂ : ContinuousAt (iteratedDeriv n f₂) 0 :=
    ((hf₂.continuousOn_iteratedDerivWithin le_rfl hT.uniqueDiffOn).congr
      (fun _ ht ↦ (iteratedDerivWithin_of_isOpen hT ht).symm)).continuousAt (hT.mem_nhds h0)
  exact tendsto_nhds_unique (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont₂.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun _ ht ↦ (heq_Ioo ht).symm))

section ComonotonicTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {I : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
  {α : ℝ} {U : Ω → ℝ} {L : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {Z : Ω → ℝ}

private lemma iteratedDeriv_rvExpectedShortfall_eq_tail_sub_plateau
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ) (hα : α ∈ Set.Ioo 0 1)
    (hcoup : IsComonotonicQuantileCoupling P U I L) (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hL_diff : ∀ ω, ContDiffOn ℝ n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ k, 1 ≤ k → k ≤ n → ∀ y ∈ I, ∀ ω,
      |iteratedDeriv k (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    let C := {ω | U ω ≤ α ∧ 0 ≤ L x ω - rvValueAtRisk P α (L x)}
    NullMeasurableSet C P ∧ P.real C = P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α) ∧
      iteratedDeriv n
        (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1))) 0 =
        (1 - α)⁻¹ * ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
            iteratedDeriv n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) -
          ∫ ω in C,
            iteratedDeriv n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) := by
  set e_i := EuclideanSpace.single i (1 : ℝ)
  set T : Set ℝ := {t | x + t • e_i ∈ I}
  have hT_open : IsOpen T := hI.preimage (by fun_prop)
  have h0T : (0 : ℝ) ∈ T := by simp [T, hx]
  set f : ℝ → Ω → ℝ := fun t ω ↦ L (x + t • e_i) ω
  set D : Ω → ℝ := fun ω ↦ iteratedDeriv n (f · ω) 0
  let A : Set Ω := {ω | α < U ω}
  let C : Set Ω := {ω | U ω ≤ α ∧ 0 ≤ L x ω - rvValueAtRisk P α (L x)}
  have hC_null : NullMeasurableSet C P :=
    (hcoup.1.aemeasurable.nullMeasurable measurableSet_Iic).inter
      (((hL_int x hx).aemeasurable.sub_const _).nullMeasurable measurableSet_Ici)
  obtain ⟨hD_intP, _⟩ := iteratedDeriv_integral_of_dominated (μ := P) n hT_open h0T
    (fun t ht ↦ hL_int _ ht) hL_diff hZ_int
    (fun k hk1 hkn t ht ω ↦ by rw [← iteratedDeriv_shift_ray]; exact hZ_bound k hk1 hkn _ ht ω)
  obtain ⟨_, hA_deriv⟩ := iteratedDeriv_integral_of_dominated (μ := P.restrict A) n hT_open h0T
    (fun t ht ↦ (hL_int _ ht).integrableOn) hL_diff hZ_int.integrableOn
    (fun k hk1 hkn t ht ω ↦ by rw [← iteratedDeriv_shift_ray]; exact hZ_bound k hk1 hkn _ ht ω)
  have hES_eq : ∀ t ∈ T, rvExpectedShortfall P α (f t) = (1 - α)⁻¹ * ∫ ω in A, f t ω ∂P :=
    fun t ht ↦ by
      have hIoo : Set.Ioi α ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo α 1 := Set.ext fun _ ↦
        ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hα.1.trans h1, h2⟩⟩
      rw [rvExpectedShortfall_eq_integral_quantile, ← hIoo,
        ← Measure.restrict_restrict measurableSet_Ioi, ← hcoup.1.map_eq,
        setIntegral_map measurableSet_Ioi (Measure.measurable_quantile _).aestronglyMeasurable
          hcoup.1.aemeasurable]
      exact congrArg ((1 - α)⁻¹ * ·) (setIntegral_congr_ae₀
        (hcoup.1.aemeasurable.nullMeasurable measurableSet_Ioi)
        (ae_of_all _ fun ω _ ↦ (hcoup.2.2 _ ht ω).symm))
  have hES_congr : (fun t : ℝ ↦ rvExpectedShortfall P α (f t)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ (1 - α)⁻¹ * ∫ ω in A, f t ω ∂P :=
    (Filter.eventually_mem_set.mpr (hT_open.mem_nhds h0T)).mono hES_eq
  have hdisj : Disjoint A C := Set.disjoint_left.mpr fun _ hA hC ↦ hC.1.not_gt hA
  have hunion : A ∪ C = {ω | rvValueAtRisk P α (L x) ≤ L x ω} := Set.ext fun ω ↦ by
    simp only [A, C, mem_union, mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim (fun hgt ↦ ?_) (fun hC ↦ sub_nonneg.mp hC.2),
      fun hge ↦ (lt_or_ge α (U ω)).elim Or.inl (fun hle ↦ Or.inr ⟨hle, sub_nonneg.mpr hge⟩)⟩
    rw [hcoup.2.2 x hx ω, rvValueAtRisk_apply, valueAtRisk_apply]
    exact Measure.monotoneOn_quantile (P.map (L x)) hα (hcoup.2.1 ω) hgt.le
  have hsplit : ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω}, D ω ∂P =
      (∫ ω in A, D ω ∂P) + ∫ ω in C, D ω ∂P := by
    rw [← hunion, setIntegral_union₀ hdisj.aedisjoint hC_null
      hD_intP.integrableOn hD_intP.integrableOn]
  have hC_mass : P.real C = P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α) := by
    let S : Set ℝ := {u | u ≤ α ∧ 0 ≤ (P.map (L x)).quantile u - rvValueAtRisk P α (L x)}
    have hS_meas : MeasurableSet S := measurableSet_Iic.inter
      (measurableSet_Ici.preimage ((Measure.measurable_quantile _).sub_const _))
    have hpre : U ⁻¹' S = C := Set.ext fun ω ↦ by
      simp only [S, C, mem_preimage, mem_ofPred_eq, ← hcoup.2.2 x hx ω]
    have hmap_S : (volume.restrict (Set.Ioo (0 : ℝ) 1)).real S = P.real C := by
      rw [← hcoup.1.map_eq, Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hcoup.1.aemeasurable hS_meas, hpre]
    rw [← hmap_S]; exact measureReal_quantile_plateau_eq hα (hL_int x hx).aemeasurable
  refine ⟨hC_null, hC_mass, ?_⟩
  rw [hES_congr.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, hA_deriv, hsplit]; ring

/-- **Higher-order partial derivatives of Expected Shortfall under comonotonic uniform coupling**:
under `IsComonotonicQuantileCoupling P U I L` and ray monotonicity on the lower quantile plateau
`{ω | U ω ≤ α ∧ 0 ≤ L x ω - q_α(x)}`, the `n`-th partial derivative of `rvExpectedShortfall`
equals the tail expectation of `∂_{x_i}^n L(x)` minus the VaR plateau correction. -/
theorem iteratedDeriv_rvExpectedShortfall_of_comonotonic
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ) (hα : α ∈ Set.Ioo 0 1)
    (hcoup : IsComonotonicQuantileCoupling P U I L) (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hq_diff : ContDiffOn ℝ n
      (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1)))
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hL_diff : ∀ ω, ContDiffOn ℝ n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ k, 1 ≤ k → k ≤ n → ∀ y ∈ I, ∀ ω,
      |iteratedDeriv k (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω)
    (hmono : ∀ ω, U ω ≤ α → 0 ≤ L x ω - rvValueAtRisk P α (L x) →
      MonotoneOn (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω -
        rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1)))
        {t | x + t • EuclideanSpace.single i 1 ∈ I}) :
    iteratedDeriv n
        (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ((∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
          iteratedDeriv n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P) -
        iteratedDeriv n (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • EuclideanSpace.single i 1))) 0 *
          (P.real {ω | rvValueAtRisk P α (L x) ≤ L x ω} - (1 - α))) := by
  obtain ⟨hC_null, hC_mass, hmain⟩ := iteratedDeriv_rvExpectedShortfall_eq_tail_sub_plateau hI hx
    i n hα hcoup hL_int hL_diff hZ_int hZ_bound
  set e_i := EuclideanSpace.single i (1 : ℝ)
  set T : Set ℝ := {t | x + t • e_i ∈ I}
  have hT_open : IsOpen T := hI.preimage (by fun_prop)
  have h0T : (0 : ℝ) ∈ T := by simp [T, hx]
  let C : Set Ω := {ω | U ω ≤ α ∧ 0 ≤ L x ω - rvValueAtRisk P α (L x)}
  have hC_const : ∀ ω ∈ C, iteratedDeriv n (fun t : ℝ ↦ L (x + t • e_i) ω) 0 =
      iteratedDeriv n (fun t : ℝ ↦ rvValueAtRisk P α (L (x + t • e_i))) 0 := by
    rintro ω ⟨hU_le, hLx_ge⟩
    refine iteratedDeriv_zero_eq_of_eqOn_Ici n hT_open h0T (hL_diff ω) hq_diff fun t ⟨htT, ht0⟩ ↦ ?_
    have hle_qt : L (x + t • e_i) ω - rvValueAtRisk P α (L (x + t • e_i)) ≤ 0 := by
      rw [sub_nonpos, hcoup.2.2 _ htT ω, rvValueAtRisk_apply, valueAtRisk_apply]
      exact Measure.monotoneOn_quantile _ (hcoup.2.1 ω) hα hU_le
    have hge_qt : 0 ≤ L (x + t • e_i) ω - rvValueAtRisk P α (L (x + t • e_i)) := by
      have hm := hmono ω hU_le hLx_ge h0T htT ht0
      have h0_eq : L (x + (0 : ℝ) • e_i) ω - rvValueAtRisk P α (L (x + (0 : ℝ) • e_i)) =
          L x ω - rvValueAtRisk P α (L x) := by simp
      exact hLx_ge.trans (h0_eq ▸ hm)
    linarith
  rw [hmain, setIntegral_congr_ae₀ hC_null (ae_of_all _ hC_const), setIntegral_const, smul_eq_mul,
    hC_mass]; ring

/-- **Higher-order partial derivatives of Expected Shortfall under comonotonic coupling (no-atom
form)**: when `(P.map (L x)) {rvValueAtRisk P α (L x)} = 0`, the plateau term vanishes. -/
theorem iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_measure_singleton_eq_zero
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ) (hα : α ∈ Set.Ioo 0 1)
    (hcoup : IsComonotonicQuantileCoupling P U I L) (hL_int : ∀ y ∈ I, Integrable (L y) P)
    (hno_atom : (P.map (L x)) {rvValueAtRisk P α (L x)} = 0)
    (hL_diff : ∀ ω, ContDiffOn ℝ n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ k, 1 ≤ k → k ≤ n → ∀ y ∈ I, ∀ ω,
      |iteratedDeriv k (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    iteratedDeriv n
        (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
        iteratedDeriv n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P := by
  obtain ⟨_, hC_mass, hmain⟩ := iteratedDeriv_rvExpectedShortfall_eq_tail_sub_plateau hI hx
    i n hα hcoup hL_int hL_diff hZ_int hZ_bound
  rw [measureReal_rvValueAtRisk_le_eq_one_sub hα (hL_int x hx).aemeasurable hno_atom,
    sub_self] at hC_mass
  rw [hmain, setIntegral_measure_zero _
    ((measureReal_eq_zero_iff (h := measure_ne_top P _)).mp hC_mass), sub_zero]

/-- **Higher-order partial derivatives of Expected Shortfall under comonotonic coupling (`HasPDF`
form)**. -/
theorem iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_hasPDF
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ) (hα : α ∈ Set.Ioo 0 1)
    (hcoup : IsComonotonicQuantileCoupling P U I L)
    (hL_int : ∀ y ∈ I, Integrable (L y) P) [HasPDF (L x) P]
    (hL_diff : ∀ ω, ContDiffOn ℝ n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hZ_int : Integrable Z P) (hZ_bound : ∀ k, 1 ≤ k → k ≤ n → ∀ y ∈ I, ∀ ω,
      |iteratedDeriv k (fun s : ℝ ↦ L (y + s • EuclideanSpace.single i 1) ω) 0| ≤ Z ω) :
    iteratedDeriv n
        (fun t : ℝ ↦ rvExpectedShortfall P α (L (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (L x) ≤ L x ω},
        iteratedDeriv n (fun t : ℝ ↦ L (x + t • EuclideanSpace.single i 1) ω) 0 ∂P :=
  iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_measure_singleton_eq_zero hI hx i n hα hcoup
    hL_int ((HasPDF.absolutelyContinuous (μ := volume) : P.map (L x) ≪ volume)
      (measure_singleton _)) hL_diff hZ_int hZ_bound

end ComonotonicTheorems

end ComonotonicHigherOrder

/-! ### Concrete multidimensional portfolio witnesses -/

section ConcreteWitnesses

/-- Linear portfolio loss `L(x)(ω) = ⟪x, ω⟫` on `EuclideanSpace ℝ (Fin d)`. -/
def linearGaussianLoss {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪x, ω⟫

/-- Definitional equality for `linearGaussianLoss`. -/
lemma linearGaussianLoss_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linearGaussianLoss x = fun ω : EuclideanSpace ℝ (Fin d) ↦ ⟪x, ω⟫ := by rfl

/-- Pointwise evaluation of `linearGaussianLoss`. -/
@[simp, grind =] lemma linearGaussianLoss_apply {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) :
    linearGaussianLoss x ω = ⟪x, ω⟫ := by rfl

/-- **Concrete `d = 2`, `n = 1` bivariate Gaussian portfolio witness**: at
`x = EuclideanSpace.single 1 1`, `linearGaussianLoss` satisfies all hypotheses of
`deriv_rvExpectedShortfall_of_hasPDF`. -/
theorem deriv_rvExpectedShortfall_linearGaussianLoss_single (i : Fin 2) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    deriv (fun t : ℝ ↦
        rvExpectedShortfall P α (linearGaussianLoss (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ∫ ω in {ω | rvValueAtRisk P α (linearGaussianLoss x) ≤ linearGaussianLoss x ω},
        ω i ∂P := by
  intro P x
  have hx_map : P.map (linearGaussianLoss x) = gaussianReal 0 1 := by
    have hsq : ⟪x, x⟫ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [x, EuclideanSpace.single]
    rw [linearGaussianLoss_def,
      TauCeti.Probability.map_inner_multivariateGaussian 0 x Matrix.PosSemidef.one,
      inner_zero_right, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x by ext j; simp,
      hsq, Real.toNNReal_one]
  let _ : HasPDF (linearGaussianLoss x) P := TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal
    one_ne_zero ⟨by rw [linearGaussianLoss_def]; fun_prop, hx_map⟩
  have hray : ∀ y ω : EuclideanSpace ℝ (Fin 2),
      (fun s : ℝ ↦ linearGaussianLoss (y + s • EuclideanSpace.single i 1) ω) =
        fun s : ℝ ↦ ⟪y, ω⟫ + s * ω i := fun y ω ↦ by
    have hsingle : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), ω⟫ = ω i := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro j _ hj; simp [EuclideanSpace.single, hj.symm]
      · simp
    ext s; simp only [linearGaussianLoss_apply, inner_add_left, real_inner_smul_left, hsingle]
  have hderiv_pt : ∀ y ω : EuclideanSpace ℝ (Fin 2),
      deriv (fun s : ℝ ↦ linearGaussianLoss (y + s • EuclideanSpace.single i 1) ω) 0 = ω i :=
    fun y ω ↦ by
      rw [hray y ω]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const (ω i)).const_add ⟪y, ω⟫ |>.congr_deriv
        (by ring)).deriv
  have hq_cont : ContinuousAt
      (fun t : ℝ ↦ rvValueAtRisk P α (linearGaussianLoss (x + t • EuclideanSpace.single i 1)))
      0 := by
    rw [show (fun t : ℝ ↦
        rvValueAtRisk P α (linearGaussianLoss (x + t • EuclideanSpace.single i 1))) =
        fun t : ℝ ↦ √⟪x + t • EuclideanSpace.single i 1,
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (x + t • EuclideanSpace.single i 1)⟫ *
          (gaussianReal 0 1).quantile α by
      ext t; rw [rvValueAtRisk_apply, valueAtRisk_apply, linearGaussianLoss_def,
        EuclideanSpace.quantile_map_inner_multivariateGaussian 0 _ Matrix.PosSemidef.one hα,
        inner_zero_right, zero_add]]
    exact Continuous.continuousAt (by fun_prop)
  have hmain := deriv_rvExpectedShortfall_of_hasPDF (P := P) (L := linearGaussianLoss)
    isOpen_univ (Set.mem_univ x) i hα
    (fun y _ ↦ HasLaw.integrable ⟨by rw [linearGaussianLoss_def]; fun_prop,
      TauCeti.Probability.map_inner_multivariateGaussian 0 y Matrix.PosSemidef.one⟩
      IsGaussian.integrable_id) hq_cont
    (fun ω ↦ by rw [hray x ω]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffOn)
    integrable_norm_multivariateGaussian_zero_one
    (fun y _ ω ↦ by rw [hderiv_pt y ω]; simpa using PiLp.norm_apply_le ω i)
  simpa only [hderiv_pt x] using hmain

/-- Nonlinear comonotonic portfolio loss `L(x)(u) = exp(x_0 + x_1) * u` on `Set.Ioo (0 : ℝ) 1`. -/
def expComonotonicLoss (x : EuclideanSpace ℝ (Fin 2)) (u : Set.Ioo (0 : ℝ) 1) : ℝ :=
  Real.exp (x 0 + x 1) * (u : ℝ)

/-- Definitional equality for `expComonotonicLoss`. -/
lemma expComonotonicLoss_def (x : EuclideanSpace ℝ (Fin 2)) :
    expComonotonicLoss x = fun u : Set.Ioo (0 : ℝ) 1 ↦ Real.exp (x 0 + x 1) * (u : ℝ) := by rfl

/-- Pointwise evaluation of `expComonotonicLoss`. -/
@[simp, grind =] lemma expComonotonicLoss_apply (x : EuclideanSpace ℝ (Fin 2))
    (u : Set.Ioo (0 : ℝ) 1) : expComonotonicLoss x u = Real.exp (x 0 + x 1) * (u : ℝ) := by rfl

private lemma hasLaw_expComonotonicLoss (x : EuclideanSpace ℝ (Fin 2)) :
    HasLaw (expComonotonicLoss x) (TauCeti.Probability.uniformMeasure 0 (Real.exp (x 0 + x 1)))
      (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) volume) := by
  set c := Real.exp (x 0 + x 1)
  refine ⟨by rw [expComonotonicLoss_def]; fun_prop, ?_⟩
  have hU_map : (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) volume).map Subtype.val =
      TauCeti.Probability.uniformMeasure 0 1 := by
    rw [map_comap_subtype_coe measurableSet_Ioo volume,
      TauCeti.Probability.uniformMeasure_eq_smul, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    norm_num
  rw [show expComonotonicLoss x = (fun t : ℝ ↦ 0 + (c - 0) * t) ∘ Subtype.val by
      ext u; simp [expComonotonicLoss_apply, c],
    ← Measure.map_map (by fun_prop) measurable_subtype_coe, hU_map,
    TauCeti.Probability.map_uniformMeasure_affine (Real.exp_pos _)]

/-- `expComonotonicLoss` has a Lebesgue probability density under
`Measure.comap Subtype.val volume`. -/
theorem hasPDF_expComonotonicLoss (x : EuclideanSpace ℝ (Fin 2)) :
    HasPDF (expComonotonicLoss x) (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) volume) :=
  TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure (hasLaw_expComonotonicLoss x)

/-- `expComonotonicLoss` is comonotonically coupled to `Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ` on
`Set.univ`. -/
theorem isComonotonicQuantileCoupling_expComonotonicLoss :
    IsComonotonicQuantileCoupling (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) volume)
      Subtype.val Set.univ expComonotonicLoss :=
  ⟨⟨measurable_subtype_coe.aemeasurable, map_comap_subtype_coe measurableSet_Ioo volume⟩,
    fun u ↦ u.2, fun y _ u ↦ by
      rw [(hasLaw_expComonotonicLoss y).map_eq,
        TauCeti.Probability.quantile_uniformMeasure (Real.exp_pos _) u.2, sub_zero, zero_add,
        expComonotonicLoss_apply]⟩

/-- **Concrete `d = 2`, `n = 2` nonlinear comonotonic portfolio witness**: on
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, `expComonotonicLoss` satisfies all hypotheses of
both `iteratedDeriv_rvExpectedShortfall_of_comonotonic` and
`iteratedDeriv_rvExpectedShortfall_of_comonotonic_of_hasPDF` at order `n = 2`. -/
theorem iteratedDeriv_two_rvExpectedShortfall_expComonotonicLoss
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 1) (i : Fin 2)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let P := Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) volume
    iteratedDeriv 2 (fun t : ℝ ↦
        rvExpectedShortfall P α (expComonotonicLoss (x + t • EuclideanSpace.single i 1))) 0 =
      (1 - α)⁻¹ * ∫ u in {u | rvValueAtRisk P α (expComonotonicLoss x) ≤ expComonotonicLoss x u},
        expComonotonicLoss x u ∂P := by
  intro P
  let _ : IsProbabilityMeasure P := ⟨by
    rw [comap_subtype_coe_apply measurableSet_Ioo, Set.image_univ, Subtype.range_coe,
      Real.volume_Ioo]; norm_num⟩
  let _ : HasPDF (expComonotonicLoss x) P := hasPDF_expComonotonicLoss x
  set I := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hsum_single : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 +
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
    fin_cases i <;> simp [EuclideanSpace.single]
  have hray_eq : ∀ (y : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (u : Set.Ioo (0 : ℝ) 1),
      expComonotonicLoss (y + s • EuclideanSpace.single i 1) u =
        expComonotonicLoss y u * Real.exp s := fun y s u ↦ by
    have hcoord : (y + s • EuclideanSpace.single i (1 : ℝ)) 0 +
        (y + s • EuclideanSpace.single i (1 : ℝ)) 1 = (y 0 + y 1) + s := by
      have h0 : (y + s • EuclideanSpace.single i (1 : ℝ)) 0 =
          y 0 + s * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 := by simp
      have h1 : (y + s • EuclideanSpace.single i (1 : ℝ)) 1 =
          y 1 + s * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 := by simp
      rw [h0, h1]; linarith [congrArg (s * ·) hsum_single]
    rw [expComonotonicLoss_apply, hcoord, Real.exp_add, expComonotonicLoss_apply]; ring
  have hdk_pt : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin 2)) (u : Set.Ioo (0 : ℝ) 1),
      iteratedDeriv k (fun s : ℝ ↦ expComonotonicLoss (y + s • EuclideanSpace.single i 1) u) 0 =
        expComonotonicLoss y u := fun k y u ↦ by
    simp_rw [hray_eq y]
    have hexp_k : ∀ m : ℕ, iteratedDeriv m Real.exp = Real.exp := fun m ↦ by
      induction m with
      | zero => exact iteratedDeriv_zero
      | succ m ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
    rw [iteratedDeriv_const_mul_field, hexp_k k, Real.exp_zero, mul_one]
  have hq_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      rvValueAtRisk P α (expComonotonicLoss y) = Real.exp (y 0 + y 1) * α := fun y ↦ by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, (hasLaw_expComonotonicLoss y).map_eq,
      TauCeti.Probability.quantile_uniformMeasure (Real.exp_pos _) hα, sub_zero, zero_add]
  have hL_int : ∀ y ∈ I, Integrable (expComonotonicLoss y) P := fun y _ ↦
    (hasLaw_expComonotonicLoss y).integrable
      (TauCeti.Probability.integrable_uniformMeasure (Continuous.integrableOn_Ioc (by fun_prop)))
  have hZ_bound : ∀ k, 1 ≤ k → k ≤ 2 → ∀ y ∈ I, ∀ u : Set.Ioo (0 : ℝ) 1,
      |iteratedDeriv k (fun s : ℝ ↦ expComonotonicLoss (y + s • EuclideanSpace.single i 1) u) 0| ≤
        Real.exp 2 := fun k _ _ y hy u ↦ by
    rw [hdk_pt k, expComonotonicLoss_apply, abs_of_pos (mul_pos (Real.exp_pos _) u.2.1)]
    have hy_norm : ‖y‖ < 1 := by simpa [I] using hy
    have hy0 : y 0 ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le y 0).trans hy_norm.le)
    have hy1 : y 1 ≤ 1 := (le_abs_self _).trans ((PiLp.norm_apply_le y 1).trans hy_norm.le)
    exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) u.2.2.le u.2.1.le
      (Real.exp_pos _).le).trans_eq (mul_one _)
  have hcoup_I : IsComonotonicQuantileCoupling P
      Subtype.val I expComonotonicLoss :=
    ⟨isComonotonicQuantileCoupling_expComonotonicLoss.1,
      isComonotonicQuantileCoupling_expComonotonicLoss.2.1,
      fun y _ u ↦ isComonotonicQuantileCoupling_expComonotonicLoss.2.2 y (Set.mem_univ y) u⟩
  have hprop3 := iteratedDeriv_rvExpectedShortfall_of_comonotonic (P := P) Metric.isOpen_ball hx
    i 2 hα hcoup_I hL_int
    (by
      rw [show (fun t : ℝ ↦
          rvValueAtRisk P α (expComonotonicLoss (x + t • EuclideanSpace.single i 1))) =
          fun t : ℝ ↦ (Real.exp (x 0 + x 1) * α) * Real.exp t by
        ext t; rw [hq_eq]; simpa only [expComonotonicLoss_apply] using hray_eq x t ⟨α, hα⟩]
      exact (by fun_prop : ContDiff ℝ 2 _).contDiffOn)
    (fun u ↦ by simp_rw [hray_eq x]; exact (by fun_prop : ContDiff ℝ 2 _).contDiffOn)
    (integrable_const (Real.exp 2)) hZ_bound
    (fun u hu_le hu_ge ↦ by
      rw [expComonotonicLoss_apply, hq_eq, ← mul_sub] at hu_ge
      have hu_eq : (u : ℝ) = α := le_antisymm hu_le
        (sub_nonneg.mp (nonneg_of_mul_nonneg_right hu_ge (Real.exp_pos _)))
      rw [show (fun t : ℝ ↦ expComonotonicLoss (x + t • EuclideanSpace.single i 1) u -
          rvValueAtRisk P α (expComonotonicLoss (x + t • EuclideanSpace.single i 1))) =
          fun _ ↦ 0 by ext t; rw [hq_eq, expComonotonicLoss_apply, hu_eq, sub_self]]
      exact monotoneOn_const)
  rw [measureReal_rvValueAtRisk_le_eq_one_sub_of_hasPDF hα, sub_self, mul_zero, sub_zero] at hprop3
  simpa only [hdk_pt 2 x] using hprop3

end ConcreteWitnesses

end Papers.arxiv_2406_18180
