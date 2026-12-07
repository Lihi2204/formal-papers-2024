module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.EmpiricalProcess.Basic
import PaperLib.Probability.EmpiricalProcess.Symmetrization
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Probability.McDiarmid.Basic

/-!
# Empirical Process and Sub-Gaussian Concentration Tools

This module formalizes the one-sided functional Hoeffding inequality, product Rademacher measure
expectations and almost-everywhere support properties, Rademacher symmetrization,
Ledoux-Talagrand Lipschitz contraction, and expected `ℓ_∞` bounds for sub-Gaussian vectors,
using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

section EmpiricalProcessTools

private lemma abs_csSup_image_sub_le_aux {ι : Type*} {S : Set ι} (hne : S.Nonempty)
    {u v : ι → ℝ} {c : ℝ} (hu : BddAbove (u '' S)) (hv : BddAbove (v '' S))
    (hdiff : ∀ f ∈ S, |u f - v f| ≤ c) :
    |sSup (u '' S) - sSup (v '' S)| ≤ c := by
  refine abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (csSup_le (Set.Nonempty.image _ hne) ?_),
     sub_le_iff_le_add.mpr (csSup_le (Set.Nonempty.image _ hne) ?_)⟩
  · rintro _ ⟨f, hf, rfl⟩
    have h1 : u f ≤ c + v f := by linarith [(abs_sub_le_iff.mp (hdiff f hf)).1]
    exact h1.trans (add_le_add_right (le_csSup hv ⟨f, hf, rfl⟩) c)
  · rintro _ ⟨f, hf, rfl⟩
    have h2 : v f ≤ c + u f := by linarith [(abs_sub_le_iff.mp (hdiff f hf)).2]
    exact h2.trans (add_le_add_right (le_csSup hu ⟨f, hf, rfl⟩) c)

/-- One-sided functional Hoeffding concentration inequality for the negative empirical supremum
over a uniformly bounded countable measurable function family. -/
theorem functional_hoeffding_inf_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → E} (hX : ∀ k, AEMeasurable (X k) μ) (hindep : iIndepFun X μ)
    {ℱ : Set (E → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_count : ℱ.Countable)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    {a b : ℝ} (hab : a ≤ b) (hbdd : ∀ f ∈ ℱ, ∀ x : E, f x ∈ Set.Icc a b)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let Z : Ω → ℝ :=
      fun ω ↦ -sSup ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (X k ω)) '' ℱ)
    μ.real {ω | Z ω ≤ (∫ ω', Z ω' ∂μ) - δ} ≤
      Real.exp (-(n : ℝ) * δ ^ 2 / (4 * (b - a) ^ 2)) := by
  intro Z
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨f₀, hf₀⟩ := hℱ_ne
    have hZ_const : ∀ ω, Z ω = -a := fun ω ↦ by
      have himg : ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (X k ω)) '' ℱ) = {a} := by
        ext r; rw [Set.mem_singleton_iff]; constructor
        · rintro ⟨f, hf, rfl⟩
          have hfa : ∀ k : Fin n, f (X k ω) = a := fun k ↦
            le_antisymm (hbdd f hf (X k ω)).2 (hbdd f hf (X k ω)).1
          simp [hfa, hn_pos.ne']
        · intro hr; rw [hr]
          refine ⟨f₀, hf₀, ?_⟩
          have hfa : ∀ k : Fin n, f₀ (X k ω) = a := fun k ↦
            le_antisymm (hbdd f₀ hf₀ (X k ω)).2 (hbdd f₀ hf₀ (X k ω)).1
          simp [hfa, hn_pos.ne']
      dsimp only [Z]
      rw [himg, csSup_singleton]
    have hintZ : ∫ ω', Z ω' ∂μ = -a := by simp [hZ_const]
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
    · have hempty : {ω | Z ω ≤ (∫ ω', Z ω' ∂μ) - δ} = ∅ := by
        ext ω; simp [hZ_const ω, hintZ]; linarith
      rw [hempty, measureReal_empty]
      exact Real.exp_nonneg _
  · let g : (Fin n → E) → ℝ := fun x ↦
      -sSup ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (x k)) '' ℱ)
    have hg_meas : Measurable g :=
      (Measurable.sSup hℱ_count fun f hf ↦
        measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
          (hℱ_meas f hf).comp (measurable_pi_apply k))).neg
    have hbdd_sup : ∀ x : Fin n → E,
        BddAbove ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, f (x k)) '' ℱ) := fun x ↦
      ⟨b, by
        rintro _ ⟨f, hf, rfl⟩
        have hsum : ∑ k : Fin n, f (x k) ≤ (n : ℝ) * b := by
          calc ∑ k : Fin n, f (x k) ≤ ∑ _ : Fin n, b :=
                Finset.sum_le_sum fun k _ ↦ (hbdd f hf (x k)).2
            _ = (n : ℝ) * b := by simp
        calc (1 / (n : ℝ)) * ∑ k : Fin n, f (x k)
            ≤ (1 / (n : ℝ)) * ((n : ℝ) * b) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = b := by field_simp⟩
    have hg_bd : ∀ (i : Fin n) (x x' : Fin n → E),
        (∀ l, l ≠ i → x l = x' l) → |g x - g x'| ≤ (b - a) / (n : ℝ) := by
      intro i x x' hxx'
      dsimp only [g]
      rw [neg_sub_neg, abs_sub_comm]
      refine abs_csSup_image_sub_le_aux hℱ_ne (hbdd_sup x) (hbdd_sup x') fun f hf ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i (fun l _ hli ↦ by rw [hxx' l hli, sub_self]) (by simp),
        abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have hx1 := hbdd f hf (x i)
      have hx2 := hbdd f hf (x' i)
      exact abs_sub_le_iff.mpr ⟨by linarith [hx1.2, hx2.1], by linarith [hx2.2, hx1.1]⟩
    have hsubG := (hindep.hasSubgaussianMGF_of_bounded_differences hX hg_meas
      (fun _ : Fin n ↦ (b - a) / (n : ℝ)) hg_bd).neg
    have hset : {ω | Z ω ≤ (∫ ω', Z ω' ∂μ) - δ} =
        {ω | δ ≤ (-(fun ω ↦ g (fun k ↦ X k ω) - ∫ ω', g (fun k ↦ X k ω') ∂μ)) ω} := by
      ext ω; simp only [Set.mem_ofPred, Pi.neg_apply, neg_sub, Z, g]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine (hsubG.measure_ge_le hδ).trans ?_
    apply Real.exp_le_exp.mpr
    have hc_val : ((∑ _ : Fin n, ((b - a) / (n : ℝ)).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ) =
        (b - a) ^ 2 / (4 * (n : ℝ)) := by
      have hba : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hab_lt.le) hn_pos.le
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      rw [Real.coe_toNNReal _ hba]
      field_simp
    rw [hc_val]
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hlhs : -δ ^ 2 / (2 * ((b - a) ^ 2 / (4 * (n : ℝ)))) =
        -2 * (n : ℝ) * δ ^ 2 / (b - a) ^ 2 := by field_simp; ring
    rw [hlhs]
    have hdiff : -(n : ℝ) * δ ^ 2 / (4 * (b - a) ^ 2) - (-2 * (n : ℝ) * δ ^ 2 / (b - a) ^ 2) =
        (7 * (n : ℝ) * δ ^ 2) / (4 * (b - a) ^ 2) := by field_simp; ring
    linarith [show 0 ≤ (7 * (n : ℝ) * δ ^ 2) / (4 * (b - a) ^ 2) by positivity]

/-- Almost every vector under the product Rademacher measure has coordinates in `{1, -1}`. -/
theorem ae_abs_eq_one_rademacherPi (n : ℕ) :
    ∀ᵐ z : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure),
      ∀ k : Fin n, z k = 1 ∨ z k = -1 := by
  rw [Filter.eventually_all]
  intro k
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) k
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmp.map_eq

private lemma integral_rademacher_pi_eq_expect :
    ∀ (n : ℕ) {g : (Fin n → ℝ) → ℝ} (_hg : Measurable g) {C : ℝ} (_hC : 0 ≤ C)
      (_hbdd : ∀ z : Fin n → ℝ, (∀ k : Fin n, z k = 1 ∨ z k = -1) → |g z| ≤ C),
    ∫ z : Fin n → ℝ, g z ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      𝔼 s : Fin n → ℤˣ, g (fun k ↦ ((s k : ℤ) : ℝ))
  | 0, g, _, _, _, _ => by
    have hconst : ∀ z : Fin 0 → ℝ, z = Fin.elim0 := fun z ↦ funext fun k ↦ k.elim0
    have hsconst : ∀ s : Fin 0 → ℤˣ, (fun k : Fin 0 ↦ ((s k : ℤ) : ℝ)) = Fin.elim0 :=
      fun s ↦ funext fun k ↦ k.elim0
    rw [show (fun z : Fin 0 → ℝ ↦ g z) = fun _ ↦ g Fin.elim0 from
          funext fun z ↦ congr_arg g (hconst z),
      show (fun s : Fin 0 → ℤˣ ↦ g (fun k ↦ ((s k : ℤ) : ℝ))) = fun _ ↦ g Fin.elim0 from
        funext fun s ↦ congr_arg g (hsconst s),
      integral_const, probReal_univ, one_smul,
      Finset.expect_const (s := (Finset.univ : Finset (Fin 0 → ℤˣ))) Finset.univ_nonempty]
  | n + 1, g, hg, C, hC, hbdd => by
    let π : ∀ m : ℕ, Measure (Fin m → ℝ) :=
      fun m ↦ Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let eU := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤˣ)
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure) 0).symm
    have hg_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (eR.symm p))
        (TauCeti.Probability.rademacherMeasure.prod (π n)) := by
      have hae1 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure))
      have hae2 := ae_abs_eq_one_rademacherPi n
      refine Integrable.of_bound (hg.comp eR.symm.measurable).aestronglyMeasurable C ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae1,
        Measure.quasiMeasurePreserving_snd.ae hae2] with p hp1 hp2
      rw [Real.norm_eq_abs]
      refine hbdd (eR.symm p) fun k ↦ ?_
      refine Fin.cases ?_ ?_ k
      · simpa [eR, MeasurableEquiv.piFinSuccAbove_symm_apply] using hp1
      · intro i
        simpa [eR, MeasurableEquiv.piFinSuccAbove_symm_apply] using hp2 i
    have hlhs : ∫ z : Fin (n + 1) → ℝ, g z ∂(π (n + 1)) =
        ∫ p : ℝ × (Fin n → ℝ), g (eR.symm p)
          ∂(TauCeti.Probability.rademacherMeasure.prod (π n)) := by
      rw [← hmp.integral_comp eR.symm.measurableEmbedding g]
    change ∫ z : Fin (n + 1) → ℝ, g z ∂(π (n + 1)) = _
    rw [hlhs, integral_prod _ hg_int, TauCeti.Probability.integral_rademacherMeasure]
    have h_ih (r : ℝ) (hr : r = 1 ∨ r = -1) :
        ∫ w : Fin n → ℝ, g (eR.symm (r, w)) ∂(π n) =
          𝔼 s : Fin n → ℤˣ, g (eR.symm (r, fun k ↦ ((s k : ℤ) : ℝ))) := by
      refine integral_rademacher_pi_eq_expect n
        (hg.comp (eR.symm.measurable.comp (measurable_const.prodMk measurable_id))) hC
        fun w hw ↦ hbdd _ fun k ↦ ?_
      refine Fin.cases ?_ ?_ k
      · simpa [eR, MeasurableEquiv.piFinSuccAbove_symm_apply] using hr
      · intro i; simpa [eR, MeasurableEquiv.piFinSuccAbove_symm_apply] using hw i
    rw [h_ih (-1) (Or.inr rfl), h_ih 1 (Or.inl rfl)]
    rw [← Fintype.expect_equiv eU
      (fun p : ℤˣ × (Fin n → ℤˣ) ↦ g (eR.symm (((p.1 : ℤ) : ℝ), fun k ↦ ((p.2 k : ℤ) : ℝ))))
      (fun s' : Fin (n + 1) → ℤˣ ↦ g (fun k ↦ ((s' k : ℤ) : ℝ))) fun p ↦ ?_]
    · have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
        ext u; simp [Int.units_eq_one_or u]
      have hcard : Fintype.card ℤˣ = 2 := by rw [← Finset.card_univ, huniv]; decide
      simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod]
      rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1), hcard]
      simp only [Nat.cast_mul, Nat.cast_ofNat, Units.val_one, Int.cast_one, Units.val_neg,
        Int.cast_neg, smul_eq_mul]
      ring
    · congr 1; funext k
      refine Fin.cases ?_ ?_ k
      · simp [eR, eU, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · intro i; simp [eR, eU, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma integral_rademacher_hasLaw_eq_expect
    {Ωε : Type*} [MeasurableSpace Ωε] {με : Measure Ωε}
    {n : ℕ} {ε : Fin n → Ωε → ℝ} (hindep_ε : iIndepFun ε με)
    (hlaw_ε : ∀ k, HasLaw (ε k) TauCeti.Probability.rademacherMeasure με)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ z : Fin n → ℝ, (∀ k : Fin n, z k = 1 ∨ z k = -1) → |g z| ≤ C) :
    ∫ ωε, g (fun k ↦ ε k ωε) ∂με = 𝔼 s : Fin n → ℤˣ, g (fun k ↦ ((s k : ℤ) : ℝ)) := by
  have htup := hindep_ε.hasLaw_pi hlaw_ε
  rw [← integral_rademacher_pi_eq_expect n hg hC hbdd, ← htup.map_eq,
    integral_map htup.aemeasurable hg.aestronglyMeasurable]

/-- One-sided Rademacher symmetrization inequality for the expected supremum of empirical
excesses over a countable uniformly bounded family of measurable functions. -/
theorem rademacher_symmetrization_sup_le
    {Ω Ωε E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωε] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {με : Measure Ωε} [IsProbabilityMeasure με]
    {ν : Measure E} {n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → E} (hindep : iIndepFun X μ) (hlaw : ∀ k, HasLaw (X k) ν μ)
    {ε : Fin n → Ωε → ℝ} (hindep_ε : iIndepFun ε με)
    (hlaw_ε : ∀ k, HasLaw (ε k) TauCeti.Probability.rademacherMeasure με)
    {ℱ : Set (E → ℝ)} (hℱ_count : ℱ.Countable) (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ x : E, |f x| ≤ M) :
    ∫ ω, sSup ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * (∑ k : Fin n, f (X k ω)) - ∫ x, f x ∂ν) '' ℱ) ∂μ ≤
      2 * ∫ p : Ω × Ωε,
        sSup ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, ε k p.2 * f (X k p.1)) '' ℱ)
          ∂(μ.prod με) := by
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← (hlaw ⟨0, hn⟩).map_eq,
          Measure.map_apply_of_aemeasurable (hlaw ⟨0, hn⟩).aemeasurable MeasurableSet.univ]
        simp⟩
  have htup := hindep.hasLaw_pi hlaw
  have hlhs_eq :
      ∫ ω, sSup ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * (∑ k : Fin n, f (X k ω)) - ∫ x, f x ∂ν) '' ℱ)
          ∂μ =
        ∫ x : Fin n → E, empiricalSupExcess ν ℱ x ∂Measure.pi (fun _ : Fin n ↦ ν) := by
    have hfun : (fun ω ↦ sSup ((fun f : E → ℝ ↦
        (1 / (n : ℝ)) * (∑ k : Fin n, f (X k ω)) - ∫ x, f x ∂ν) '' ℱ)) =
        fun ω ↦ empiricalSupExcess ν ℱ (fun k ↦ X k ω) := by
      funext ω; simp [empiricalSupExcess_def, empiricalExpectation_def]
    rw [hfun, ← htup.map_eq, integral_map htup.aemeasurable
      (measurable_empiricalSupExcess (κ := Fin n) ν hℱ_count hℱ_meas).aestronglyMeasurable]
  have hsym := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) ν hℱ_count hℱ_meas hM
    hbdd
  rw [hlhs_eq]
  refine hsym.trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [populationRademacherComplexity_def]
  have hrhs_eq :
      ∫ p : Ω × Ωε,
        sSup ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, ε k p.2 * f (X k p.1)) '' ℱ)
          ∂(μ.prod με) =
        ∫ x : Fin n → E, empiricalRademacherComplexity ℱ x ∂Measure.pi (fun _ : Fin n ↦ ν) := by
    let H : (Fin n → E) × (Fin n → ℝ) → ℝ := fun q ↦
      sSup ((fun f : E → ℝ ↦ (1 / (n : ℝ)) * ∑ k : Fin n, q.2 k * f (q.1 k)) '' ℱ)
    have hH_meas : Measurable H :=
      Measurable.sSup hℱ_count fun f hf ↦ measurable_const.mul
        (Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply k).comp measurable_snd).mul
            ((hℱ_meas f hf).comp ((measurable_pi_apply k).comp measurable_fst)))
    have hε_ae : ∀ᵐ ωε ∂με, ∀ k : Fin n, ε k ωε = 1 ∨ ε k ωε = -1 := by
      rw [Filter.eventually_all]
      exact fun k ↦ TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hlaw_ε k).map_eq
    have hprod_aem : AEMeasurable (fun p : Ω × Ωε ↦ (fun k ↦ X k p.1, fun k ↦ ε k p.2))
        (μ.prod με) :=
      (htup.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((hindep_ε.hasLaw_pi hlaw_ε).aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    have hH_bdd : ∀ (x : Fin n → E) (z : Fin n → ℝ),
        (∀ k : Fin n, z k = 1 ∨ z k = -1) → |H (x, z)| ≤ M := by
      intro x z hz
      rcases ℱ.eq_empty_or_nonempty with rfl | hne
      · simp [H, hM]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpt : ∀ f ∈ ℱ, |(1 / (n : ℝ)) * ∑ k : Fin n, z k * f (x k)| ≤ M := fun f hf ↦ by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
          have hsum : |∑ k : Fin n, z k * f (x k)| ≤ (n : ℝ) * M :=
            (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum (g := fun _ : Fin n ↦ M) fun k _ ↦ by
                rcases hz k with hk | hk <;> simp [hk, hbdd f hf (x k)]).trans_eq (by simp)
          exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
        have hbdd_up : BddAbove ((fun f : E → ℝ ↦
            (1 / (n : ℝ)) * ∑ k : Fin n, z k * f (x k)) '' ℱ) :=
          ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (hpt f hf)⟩
        obtain ⟨f₀, hf₀⟩ := id hne
        refine abs_le.mpr ⟨?_, csSup_le (hne.image _) ?_⟩
        · have hlow := (neg_le_abs _).trans (hpt f₀ hf₀)
          exact (by linarith : -M ≤ (1 / (n : ℝ)) * ∑ k, z k * f₀ (x k)).trans
            (le_csSup hbdd_up ⟨f₀, hf₀, rfl⟩)
        · rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (hpt f hf)
    have hprod_int : Integrable (fun p : Ω × Ωε ↦ H (fun k ↦ X k p.1, fun k ↦ ε k p.2))
        (μ.prod με) := by
      refine Integrable.of_bound (hH_meas.comp_aemeasurable hprod_aem).aestronglyMeasurable M ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hε_ae] with p hp
      simpa only [Real.norm_eq_abs] using hH_bdd (fun k ↦ X k p.1) (fun k ↦ ε k p.2) hp
    change ∫ p : Ω × Ωε, H (fun k ↦ X k p.1, fun k ↦ ε k p.2) ∂(μ.prod με) = _
    rw [integral_prod _ hprod_int]
    have hinner : ∀ x : Fin n → E,
        ∫ ωε, H (x, fun k ↦ ε k ωε) ∂με = empiricalRademacherComplexity ℱ x := by
      intro x
      have hx_meas : Measurable (fun z : Fin n → ℝ ↦ H (x, z)) :=
        hH_meas.comp (measurable_const.prodMk measurable_id)
      rw [show (fun ωε ↦ H (x, fun k ↦ ε k ωε)) =
          (fun z : Fin n → ℝ ↦ H (x, z)) ∘ (fun ωε k ↦ ε k ωε) from rfl,
        Function.comp_def, integral_rademacher_hasLaw_eq_expect hindep_ε hlaw_ε hx_meas hM
          (hH_bdd x), empiricalRademacherComplexity_def]
      dsimp only [H]
      simp only [Fintype.card_fin, one_div]
      congr 1; ext s; simp
    dsimp only
    simp_rw [hinner]
    rw [← htup.map_eq, integral_map htup.aemeasurable
      (measurable_empiricalRademacherComplexity hℱ_count hℱ_meas).aestronglyMeasurable]
  rw [hrhs_eq]

/-- One-sided Ledoux-Talagrand Lipschitz contraction inequality for Rademacher sums over a
countable measurable function family dominated by an integrable envelope, without requiring
`φ_k 0 = 0`. -/
theorem ledoux_talagrand_contraction_le
    {Ω Ωε E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωε] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {με : Measure Ωε} [IsProbabilityMeasure με]
    {n : ℕ} {X : Fin n → Ω → E} (hX : ∀ k, AEMeasurable (X k) μ)
    {ε : Fin n → Ωε → ℝ} (hindep_ε : iIndepFun ε με)
    (hlaw_ε : ∀ k, HasLaw (ε k) TauCeti.Probability.rademacherMeasure με)
    {ℱ : Set (E → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_count : ℱ.Countable)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    {G : E → ℝ} (hG_int : ∀ k, Integrable (fun ω ↦ G (X k ω)) μ)
    (hbdd : ∀ f ∈ ℱ, ∀ x : E, |f x| ≤ G x)
    {L : ℝ} (hL : 0 ≤ L) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ k u v, |φ k u - φ k v| ≤ L * |u - v|) :
    ∫ p : Ω × Ωε,
      sSup ((fun f : E → ℝ ↦ ∑ k : Fin n, ε k p.2 * φ k (f (X k p.1))) '' ℱ) ∂(μ.prod με) ≤
    L * ∫ p : Ω × Ωε,
      sSup ((fun f : E → ℝ ↦ ∑ k : Fin n, ε k p.2 * f (X k p.1)) '' ℱ) ∂(μ.prod με) := by
  have hφ_meas : ∀ k : Fin n, Measurable (φ k) := fun k ↦ by
    have hlip : LipschitzWith L.toNNReal (φ k) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro u v; simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hφ k u v
    exact hlip.continuous.measurable
  have hG_nn : ∀ x : E, 0 ≤ G x := fun x ↦ by
    obtain ⟨f₀, hf₀⟩ := id hℱ_ne
    exact (abs_nonneg _).trans (hbdd f₀ hf₀ x)
  let Bφ : (Fin n → E) → ℝ := fun x ↦ ∑ k : Fin n, (|φ k 0| + L * G (x k))
  let Bid : (Fin n → E) → ℝ := fun x ↦ ∑ k : Fin n, G (x k)
  have hφ_pt : ∀ f ∈ ℱ, ∀ (x : Fin n → E) (z : Fin n → ℝ),
      (∀ k, z k = 1 ∨ z k = -1) → |∑ k : Fin n, z k * φ k (f (x k))| ≤ Bφ x := by
    intro f hf x z hz
    calc |∑ k : Fin n, z k * φ k (f (x k))|
        ≤ ∑ k : Fin n, |z k * φ k (f (x k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, (|φ k 0| + L * G (x k)) := Finset.sum_le_sum fun k _ ↦ by
          have hzk : |z k| = 1 := by rcases hz k with hk | hk <;> simp [hk]
          rw [abs_mul, hzk, one_mul]
          have h1 := hφ k (f (x k)) 0
          rw [sub_zero] at h1
          have h2 : |φ k (f (x k))| - |φ k 0| ≤ |φ k (f (x k)) - φ k 0| :=
            abs_sub_abs_le_abs_sub _ _
          have h3 : L * |f (x k)| ≤ L * G (x k) := mul_le_mul_of_nonneg_left (hbdd f hf (x k)) hL
          linarith
  have hid_pt : ∀ f ∈ ℱ, ∀ (x : Fin n → E) (z : Fin n → ℝ),
      (∀ k, z k = 1 ∨ z k = -1) → |∑ k : Fin n, z k * f (x k)| ≤ Bid x := by
    intro f hf x z hz
    calc |∑ k : Fin n, z k * f (x k)|
        ≤ ∑ k : Fin n, |z k * f (x k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, G (x k) := Finset.sum_le_sum fun k _ ↦ by
          rcases hz k with hk | hk <;> simp [hk, hbdd f hf (x k)]
  have hε_ae : ∀ᵐ ωε ∂με, ∀ k : Fin n, ε k ωε = 1 ∨ ε k ωε = -1 := by
    rw [Filter.eventually_all]
    exact fun k ↦ TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hlaw_ε k).map_eq
  have hprod_aem : AEMeasurable (fun p : Ω × Ωε ↦ (fun k ↦ X k p.1, fun k ↦ ε k p.2))
      (μ.prod με) :=
    ((aemeasurable_pi_iff.mpr hX).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).prodMk
      ((hindep_ε.hasLaw_pi hlaw_ε).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  let Hφ : (Fin n → E) × (Fin n → ℝ) → ℝ := fun q ↦
    sSup ((fun f : E → ℝ ↦ ∑ k : Fin n, q.2 k * φ k (f (q.1 k))) '' ℱ)
  let Hid : (Fin n → E) × (Fin n → ℝ) → ℝ := fun q ↦
    sSup ((fun f : E → ℝ ↦ ∑ k : Fin n, q.2 k * f (q.1 k)) '' ℱ)
  have hHφ_meas : Measurable Hφ :=
    Measurable.sSup hℱ_count fun f hf ↦ Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_snd).mul
        ((hφ_meas k).comp ((hℱ_meas f hf).comp ((measurable_pi_apply k).comp measurable_fst)))
  have hHid_meas : Measurable Hid :=
    Measurable.sSup hℱ_count fun f hf ↦ Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_snd).mul
        ((hℱ_meas f hf).comp ((measurable_pi_apply k).comp measurable_fst))
  have hsSup_abs : ∀ (ψ : Fin n → ℝ → ℝ) (B : (Fin n → E) → ℝ),
      (∀ f ∈ ℱ, ∀ (x : Fin n → E) (z : Fin n → ℝ),
        (∀ k, z k = 1 ∨ z k = -1) → |∑ k : Fin n, z k * ψ k (f (x k))| ≤ B x) →
      ∀ (x : Fin n → E) (z : Fin n → ℝ), (∀ k, z k = 1 ∨ z k = -1) →
        |sSup ((fun f : E → ℝ ↦ ∑ k : Fin n, z k * ψ k (f (x k))) '' ℱ)| ≤ B x := by
    intro ψ B hpt x z hz
    obtain ⟨f₀, hf₀⟩ := id hℱ_ne
    have hup : BddAbove ((fun f : E → ℝ ↦ ∑ k : Fin n, z k * ψ k (f (x k))) '' ℱ) :=
      ⟨B x, by rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (hpt f hf x z hz)⟩
    refine abs_le.mpr ⟨?_, csSup_le (hℱ_ne.image _) ?_⟩
    · have hlow := (neg_le_abs _).trans (hpt f₀ hf₀ x z hz)
      exact (by linarith : -B x ≤ ∑ k, z k * ψ k (f₀ (x k))).trans (le_csSup hup ⟨f₀, hf₀, rfl⟩)
    · rintro _ ⟨f, hf, rfl⟩; exact (le_abs_self _).trans (hpt f hf x z hz)
  have hBφ_int : Integrable (fun p : Ω × Ωε ↦ Bφ (fun k ↦ X k p.1)) (μ.prod με) := by
    have h1 : Integrable (fun ω ↦ Bφ (fun k ↦ X k ω)) μ :=
      integrable_finsetSum _ fun k _ ↦ (integrable_const _).add ((hG_int k).const_mul L)
    simpa [mul_one] using h1.mul_prod (integrable_const (1 : ℝ))
  have hBid_int : Integrable (fun p : Ω × Ωε ↦ Bid (fun k ↦ X k p.1)) (μ.prod με) := by
    have h1 : Integrable (fun ω ↦ Bid (fun k ↦ X k ω)) μ :=
      integrable_finsetSum _ fun k _ ↦ hG_int k
    simpa [mul_one] using h1.mul_prod (integrable_const (1 : ℝ))
  have hintφ :
      Integrable (fun p : Ω × Ωε ↦ Hφ (fun k ↦ X k p.1, fun k ↦ ε k p.2)) (μ.prod με) := by
    refine hBφ_int.mono' (hHφ_meas.comp_aemeasurable hprod_aem).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hε_ae] with p hp
    rw [Real.norm_eq_abs]
    exact hsSup_abs φ Bφ hφ_pt _ _ hp
  have hintid : Integrable (fun p : Ω × Ωε ↦ Hid (fun k ↦ X k p.1, fun k ↦ ε k p.2))
      (μ.prod με) := by
    refine hBid_int.mono' (hHid_meas.comp_aemeasurable hprod_aem).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hε_ae] with p hp
    rw [Real.norm_eq_abs]
    exact hsSup_abs (fun _ u ↦ u) Bid hid_pt _ _ hp
  change ∫ p : Ω × Ωε, Hφ (fun k ↦ X k p.1, fun k ↦ ε k p.2) ∂(μ.prod με) ≤
    L * ∫ p : Ω × Ωε, Hid (fun k ↦ X k p.1, fun k ↦ ε k p.2) ∂(μ.prod με)
  rw [integral_prod _ hintφ, integral_prod _ hintid, ← integral_const_mul]
  refine integral_mono hintφ.integral_prod_left (hintid.integral_prod_left.const_mul L) fun ω ↦ ?_
  dsimp only
  let x : Fin n → E := fun k ↦ X k ω
  have hBφ_nn : 0 ≤ Bφ x := Finset.sum_nonneg fun k _ ↦ by have := hG_nn (x k); positivity
  have hBid_nn : 0 ≤ Bid x := Finset.sum_nonneg fun k _ ↦ hG_nn (x k)
  have h1 := integral_rademacher_hasLaw_eq_expect hindep_ε hlaw_ε
    (g := fun z ↦ Hφ (x, z)) (hHφ_meas.comp (measurable_const.prodMk measurable_id)) hBφ_nn
    (fun z hz ↦ hsSup_abs φ Bφ hφ_pt x z hz)
  have h2 := integral_rademacher_hasLaw_eq_expect hindep_ε hlaw_ε
    (g := fun z ↦ Hid (x, z)) (hHid_meas.comp (measurable_const.prodMk measurable_id)) hBid_nn
    (fun z hz ↦ hsSup_abs (fun _ u ↦ u) Bid hid_pt x z hz)
  dsimp only [x] at h1 h2
  rw [h1, h2]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  classical
  have hex : ∀ s : Fin n → ℤˣ, ∃ f ∈ ℱ,
      Hφ (x, fun k ↦ ((s k : ℤ) : ℝ)) - η < ∑ k : Fin n, ((s k : ℤ) : ℝ) * φ k (f (x k)) := by
    intro s
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (hℱ_ne.image _) (sub_lt_self _ hη)
    exact ⟨f, hf, hlt⟩
  choose fs hfs_mem hfs_lt using hex
  let T₀ : Finset (Fin n → ℝ) := Finset.univ.image fun s k ↦ fs s (x k)
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hstep1 : (𝔼 s : Fin n → ℤˣ, Hφ (x, fun k ↦ ((s k : ℤ) : ℝ))) - η ≤
      𝔼 s : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ k : Fin n, ((s k : ℤ) : ℝ) * φ k (t k) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin n → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun s _ ↦ (hfs_lt s).le.trans ?_
    exact (Finset.le_sup' (f := fun t : Fin n → ℝ ↦ ∑ k : Fin n, ((s k : ℤ) : ℝ) * φ k (t k))
      (Finset.mem_image_of_mem (fun s' k ↦ fs s' (x k)) (Finset.mem_univ s)))
  have hstep2 := expect_sup'_sum_rademacher_lipschitz_le hT₀ hL φ hφ
  have hstep3 : (𝔼 s : Fin n → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ k : Fin n, ((s k : ℤ) : ℝ) * t k) ≤
      𝔼 s : Fin n → ℤˣ, Hid (x, fun k ↦ ((s k : ℤ) : ℝ)) := by
    refine Finset.expect_le_expect fun s _ ↦ (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp ht
    have hup : BddAbove ((fun f : E → ℝ ↦ ∑ k : Fin n, ((s k : ℤ) : ℝ) * f (x k)) '' ℱ) :=
      ⟨Bid x, by
        rintro _ ⟨f, hf, rfl⟩
        exact (le_abs_self _).trans (hid_pt f hf x _ fun k ↦ by
          rcases Int.units_eq_one_or (s k) with hk | hk <;> simp [hk])⟩
    exact le_csSup hup ⟨fs s', hfs_mem s', rfl⟩
  linarith [hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 hL))]

/-- Expected `ℓ_∞` norm upper bound for a finite vector of sub-Gaussian random variables. -/
theorem expect_max_abs_le_sqrt_two_log_two_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {W : Fin p → Ω → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hsubG : ∀ j : Fin p, HasSubgaussianMGF (W j) (ν ^ 2).toNNReal μ) :
    ∫ ω, (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j ↦ |W j ω|) ∂μ ≤
      ν * Real.sqrt (2 * Real.log (2 * (p : ℝ))) := by
  have h := integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF (μ := μ)
    (s := (Finset.univ : Finset (Fin p))) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    (fun j _ ↦ hsubG j)
  refine h.trans_eq ?_
  rw [Finset.card_fin, Real.coe_toNNReal _ (sq_nonneg ν)]
  calc Real.sqrt (2 * ν ^ 2 * Real.log (2 * (p : ℝ)))
      = Real.sqrt (ν ^ 2 * (2 * Real.log (2 * (p : ℝ)))) := by ring_nf
    _ = Real.sqrt (ν ^ 2) * Real.sqrt (2 * Real.log (2 * (p : ℝ))) :=
        Real.sqrt_mul (sq_nonneg ν) _
    _ = ν * Real.sqrt (2 * Real.log (2 * (p : ℝ))) := by rw [Real.sqrt_sq hν]

end EmpiricalProcessTools

end Papers.arxiv_2412_11554
