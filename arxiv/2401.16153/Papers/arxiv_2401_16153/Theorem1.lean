module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Karagulyan, "On the best constants
   in Khintchine type inequalities for martingales", arXiv:2401.16153,
   https://arxiv.org/abs/2401.16153, DOI: https://doi.org/10.1090/proc/17420. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16153.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Dyadic Reduction for Discrete Martingale-Difference Systems (Section 2)

This file formalizes Section 2 of Karagulyan's paper (the proof of Theorem 1): the intermediate
property `(IP)`, Relations `R1` and `R2` transforming any `k`-dyadic discrete MD-system into one
satisfying `(IP)` and then into a `(k + 1)`-dyadic MD-system without decreasing the Khintchine
ratio `U(d)`, and the resulting equality `A_{p,n} = A_{p,n}(\text{dyadic})` for all `p ≥ 1`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2401_16153

universe u

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

public section

/-! ### Intermediate Property `(IP)` and General Helpers -/

/-- Intermediate property `(IP)` at step `k : Fin n` (Section 2): `d.filt` is `k`-dyadic and
`|d_k(x)| = D_k(x)` everywhere on `X`. -/
def SatisfiesIP {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (k : Fin n) (d : DiscreteMDSystem μ n) : Prop :=
  d.filt.IsKDyadic k.1 ∧ ∀ x : X, ENNReal.ofReal |d.diff k x| = d.eStepMax k x

/-- Characterization of `SatisfiesIP`. -/
lemma satisfiesIP_iff {X : Type u} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (k : Fin n) (d : DiscreteMDSystem μ n) :
    SatisfiesIP k d ↔
      d.filt.IsKDyadic k.1 ∧ ∀ x : X, ENNReal.ofReal |d.diff k x| = d.eStepMax k x := Iff.rfl

private lemma eLpNorm_top_indicator_const_abs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {V : Set X} (hV : MeasurableSet V) (hμV : 0 < μ V) {f : X → ℝ}
    (hf : StronglyMeasurable f) {c : ℝ} (hc : 0 ≤ c) (habs : ∀ x ∈ V, |f x| = c) :
    eLpNorm (V.indicator f) ∞ μ = ENNReal.ofReal c := by
  rw [eLpNorm_exponent_top (hf.indicator hV).aestronglyMeasurable]
  apply le_antisymm
  · refine eLpNormEssSup_le_of_ae_bound (C := c) (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ V <;> simp [hy, habs, hc]
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    by_contra hlt; push Not at hlt
    refine hμV.not_ge ((ae_le_eLpNormEssSup (f := V.indicator f) (μ := μ)) ▸
      measure_mono fun y hy ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.indicator_of_mem hy,
      Real.eNorm_eq_ofReal_abs, habs y hy, not_le]
    exact lt_trans hlt ha

/-- Every `(k + 1)`-dyadic MD-system on a probability space satisfies `SatisfiesIP k`. -/
lemma satisfiesIP_of_isKDyadic_succ {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (k : Fin n)
    (h : d.filt.IsKDyadic (k.1 + 1)) : SatisfiesIP k d := by
  rw [satisfiesIP_iff]; refine ⟨h.mono (Nat.le_succ k.1), fun x ↦ ?_⟩
  set V := d.filt.atomAt k.castSucc x
  have hV := d.filt.atomAt_mem k.castSucc x; have hxV := d.filt.mem_atomAt k.castSucc x
  rcases (d.filt.isKDyadic_iff (k.1 + 1)).mp h k (Nat.lt_succ_self k.1) V hV with
    ⟨V₁, V₂, hV₁, hV₂, hdisj, hunion, hμ₁, hμ₂⟩
  rcases d.const_on_atom k V₁ hV₁ with ⟨c₁, hc₁⟩; rcases d.const_on_atom k V₂ hV₂ with ⟨c₂, hc₂⟩
  have hsum_zero : c₁ + c₂ = 0 := by
    have h0 := d.integral_zero k V hV
    rw [← hunion, setIntegral_union hdisj (d.filt.measurable k.succ V₂ hV₂)
      (d.integrable k).integrableOn (d.integrable k).integrableOn,
      setIntegral_congr_fun (d.filt.measurable k.succ V₁ hV₁) hc₁,
      setIntegral_congr_fun (d.filt.measurable k.succ V₂ hV₂) hc₂,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real_def, Measure.real_def, hμ₁, hμ₂] at h0
    have hpos : 0 < (μ V / 2).toReal := ENNReal.toReal_pos
      (hμ₁ ▸ (h.measure_atom_pos k.succ (by simp) hV₁).ne')
      (ENNReal.div_ne_top (measure_ne_top μ V) (by norm_num))
    exact (mul_eq_zero.mp (show (μ V / 2).toReal * (c₁ + c₂) = 0 by linarith)).resolve_left hpos.ne'
  have hconst_abs : ∀ y ∈ V, |d.diff k y| = |c₁| := fun y hy ↦ by
    rcases hunion ▸ hy with hy₁ | hy₂
    · exact congrArg abs (hc₁ y hy₁)
    · rw [hc₂ y hy₂, show c₂ = -c₁ by linarith, abs_neg]
  rw [d.eStepMax_eq_of_mem k hV hxV, hconst_abs x hxV]
  exact (eLpNorm_top_indicator_const_abs (d.filt.measurable k.castSucc V hV)
    (h.measure_atom_pos k.castSucc (Nat.le_succ k.1) hV) (d.stronglyMeasurable_diff k)
    (abs_nonneg _) hconst_abs).symm

private lemma eStepMax_le_eSquareFnSup_of_isKDyadic {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (k : Fin n)
    (hdyad : d.filt.IsKDyadic k.1) (x : X) : d.eStepMax k x ≤ d.eSquareFnSup := by
  set V := d.filt.atomAt k.castSucc x; have hV := d.filt.atomAt_mem k.castSucc x
  have hex : ∃ y ∈ V, d.eCwwSquareFn y ≤ d.eSquareFnSup := by
    by_contra hne; push Not at hne
    have h0 : μ {y | ¬ d.eCwwSquareFn y ≤ d.eSquareFnSup} = 0 := by
      rw [d.eSquareFnSup_def]; exact ae_le_essSup (f := d.eCwwSquareFn) (μ := μ)
    exact (hdyad.measure_atom_pos k.castSucc le_rfl hV).not_ge
      (h0 ▸ measure_mono fun y hy ↦ not_le.mpr (hne y hy))
  rcases hex with ⟨y, hyV, hy⟩
  calc d.eStepMax k x = d.eStepMax k y := by
        rw [d.eStepMax_eq_of_mem k hV (d.filt.mem_atomAt k.castSucc x),
          d.eStepMax_eq_of_mem k hV hyV]
    _ ≤ d.eCwwSquareFn y := d.eStepMax_le_eCwwSquareFn k y
    _ ≤ d.eSquareFnSup := hy

private lemma abs_rpow_convex_two {p : ℝ} (hp : 1 ≤ p) {a b t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |t * a + (1 - t) * b| ^ p ≤ t * |a| ^ p + (1 - t) * |b| ^ p := by
  have h1 : |t * a + (1 - t) * b| ≤ t * |a| + (1 - t) * |b| :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)])
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg a))
    (Set.mem_Ici.mpr (abs_nonneg b)) ht0 (sub_nonneg.mpr ht1) (by ring)
  simpa [smul_eq_mul] using
    (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith : 0 ≤ p)).trans hconv

private lemma eLpNorm_top_comp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : Y → X}
    (hnull : ∀ s : Set X, μ s = 0 → ν (φ ⁻¹' s) = 0)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    {g : Y → ℝ} (hg_meas : AEStronglyMeasurable g ν) (hg : ∀ y, ‖g y‖ₑ ≤ ‖f (φ y)‖ₑ) :
    eLpNorm g ∞ ν ≤ eLpNorm f ∞ μ := by
  rw [eLpNorm_exponent_top hg_meas, eLpNorm_exponent_top hf]
  refine essSup_le_of_ae_le _
    (measure_mono_null (fun y hy ↦ ?_) (hnull _ (ae_le_eLpNormEssSup (f := f) (μ := μ))))
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
  exact lt_of_le_of_lt' (hg y) hy

private lemma eLpNorm_ofReal_eq_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    eLpNorm', ENNReal.toReal_ofReal hp.le]
  congr 1; refine lintegral_congr (fun x ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma eLpNorm_top_prod_indicator {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {A : Set X} (hA : MeasurableSet A) {S : Set Y} (hS : MeasurableSet S) (hνS : 0 < ν S)
    {f : X → ℝ} (hf : Measurable f) :
    eLpNorm ((A ×ˢ S).indicator (fun z : X × Y ↦ f z.1)) ∞ (μ.prod ν) =
      eLpNorm (A.indicator f) ∞ μ := by
  have hfA : AEStronglyMeasurable (A.indicator f) μ :=
    (hf.stronglyMeasurable.indicator hA).aestronglyMeasurable
  have hfAS : AEStronglyMeasurable ((A ×ˢ S).indicator (fun z : X × Y ↦ f z.1)) (μ.prod ν) :=
    ((hf.comp measurable_fst).stronglyMeasurable.indicator (hA.prod hS)).aestronglyMeasurable
  apply le_antisymm
  · refine eLpNorm_top_comp_le (φ := Prod.fst) ?_ hfA hfAS (fun z ↦ ?_)
    · intro s hs
      rcases exists_measurable_superset_of_null hs with ⟨t, hst, _, hμt⟩
      refine measure_mono_null (t := t ×ˢ (Set.univ : Set Y)) (fun z hz ↦ ⟨hst hz, trivial⟩) ?_
      rw [Measure.prod_prod, hμt, zero_mul]
    · by_cases hz : z ∈ A ×ˢ S
      · simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz.1]
      · simp [Set.indicator_of_notMem hz]
  · rw [eLpNorm_exponent_top hfA, eLpNorm_exponent_top hfAS]
    set C := eLpNormEssSup ((A ×ˢ S).indicator (fun z : X × Y ↦ f z.1)) (μ.prod ν)
    refine essSup_le_of_ae_le C ?_
    have hm : MeasurableSet {z : X × Y | ‖(A ×ˢ S).indicator (fun w : X × Y ↦ f w.1) z‖ₑ ≤ C} :=
      measurableSet_Iic.preimage (((hf.comp measurable_fst).indicator (hA.prod hS)).eNorm)
    have hae : ∀ᵐ z ∂(μ.prod ν),
        z ∈ {w : X × Y | ‖(A ×ˢ S).indicator (fun u : X × Y ↦ f u.1) w‖ₑ ≤ C} :=
      ae_le_eLpNormEssSup
    filter_upwards [(Measure.ae_prod_iff_ae_ae hm).mp hae] with x hx
    by_cases hxA : x ∈ A
    · have hex : ∃ y ∈ S, ‖(A ×ˢ S).indicator (fun u : X × Y ↦ f u.1) (x, y)‖ₑ ≤ C := by
        by_contra hne; push Not at hne
        have h0 : ν {y | ¬ ‖(A ×ˢ S).indicator (fun u : X × Y ↦ f u.1) (x, y)‖ₑ ≤ C} = 0 := hx
        exact hνS.not_ge (h0 ▸ measure_mono (fun y hy ↦ not_le.mpr (hne y hy)))
      rcases hex with ⟨y, hyS, hle⟩
      simpa [Set.indicator_of_mem hxA, Set.indicator_of_mem (show (x, y) ∈ A ×ˢ S from ⟨hxA, hyS⟩)]
        using hle
    · simp [Set.indicator_of_notMem hxA]

private lemma exists_atom_avg_ge {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS_pos : 0 < μ S) (hS_fin : μ S ≠ ∞)
    (𝒞 : Set (Set X)) (h𝒞_cnt : 𝒞.Countable)
    (h𝒞_meas : ∀ J ∈ 𝒞, MeasurableSet J) (h𝒞_disj : 𝒞.PairwiseDisjoint id)
    (h𝒞_union : ⋃₀ 𝒞 = S) {g : X → ℝ≥0∞} (hg_fin : ∫⁻ x in S, g x ∂μ ≠ ∞) :
    ∃ J ∈ 𝒞, 0 < μ J ∧ ∫⁻ x in S, g x ∂μ ≤ (μ S / μ J) * ∫⁻ x in J, g x ∂μ := by
  have : Countable 𝒞 := h𝒞_cnt.to_subtype
  have hS_iU : S = ⋃ J : 𝒞, (J : Set X) := by rw [← h𝒞_union, Set.sUnion_eq_iUnion]
  have hdisj : Pairwise (fun A B : 𝒞 ↦ Disjoint A.1 B.1) :=
    fun A B h ↦ h𝒞_disj A.2 B.2 (Subtype.coe_ne_coe.mpr h)
  have hμS_eq : μ S = ∑' J : 𝒞, μ J.1 := by
    rw [hS_iU, measure_iUnion hdisj (fun A : 𝒞 ↦ h𝒞_meas A.1 A.2)]
  have hgS_eq : ∫⁻ x in S, g x ∂μ = ∑' J : 𝒞, ∫⁻ x in J.1, g x ∂μ := by
    rw [hS_iU, lintegral_iUnion (f := g) (s := fun A : 𝒞 ↦ A.1) (fun A ↦ h𝒞_meas A.1 A.2) hdisj]
  by_contra h; push Not at h
  set c : ℝ≥0∞ := (∫⁻ x in S, g x ∂μ) / μ S
  have hcan : ∀ J : 𝒞, 0 < μ J.1 →
      (μ J.1 / μ S) * (μ S / μ J.1 * ∫⁻ x in J.1, g x ∂μ) = ∫⁻ x in J.1, g x ∂μ := fun J hJpos ↦ by
    have hJfin : μ J.1 ≠ ∞ :=
      ne_top_of_le_ne_top hS_fin (measure_mono (h𝒞_union ▸ Set.subset_sUnion_of_mem J.2))
    rw [← mul_assoc, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc ((μ S)⁻¹ * μ J.1 * ((μ J.1)⁻¹ * μ S)) * ∫⁻ x in J.1, g x ∂μ
        = ((μ S)⁻¹ * μ S * (μ J.1 * (μ J.1)⁻¹)) * ∫⁻ x in J.1, g x ∂μ := by ring
      _ = ∫⁻ x in J.1, g x ∂μ := by
          rw [ENNReal.inv_mul_cancel hS_pos.ne' hS_fin, ENNReal.mul_inv_cancel hJpos.ne' hJfin,
            mul_one, one_mul]
  have hrhs : ∀ a : ℝ≥0∞, a / μ S * ∫⁻ x in S, g x ∂μ = a * c := fun a ↦ by
    simp only [c, ENNReal.div_eq_inv_mul]; ring
  have hle : ∀ J : 𝒞, ∫⁻ x in J.1, g x ∂μ ≤ μ J.1 * c := fun J ↦ by
    by_cases hJ0 : μ J.1 = 0
    · rw [setLIntegral_measure_zero J.1 g hJ0]; simp
    · have hJpos : 0 < μ J.1 := pos_iff_ne_zero.mpr hJ0
      have hmul := mul_le_mul_right (h J.1 J.2 hJpos).le (μ J.1 / μ S)
      rwa [hcan J hJpos, hrhs] at hmul
  have hex_pos : ∃ J₀ : 𝒞, 0 < μ J₀.1 := by
    by_contra hall; push Not at hall
    exact hS_pos.ne' (by rw [hμS_eq]; simp [nonpos_iff_eq_zero.mp (hall _)])
  rcases hex_pos with ⟨J₀, hJ₀pos⟩
  have hJ₀fin : μ J₀.1 ≠ ∞ :=
    ne_top_of_le_ne_top hS_fin (measure_mono (h𝒞_union ▸ Set.subset_sUnion_of_mem J₀.2))
  have hlt₀ : ∫⁻ x in J₀.1, g x ∂μ < μ J₀.1 * c := by
    have hmul := ENNReal.mul_lt_mul_left (ENNReal.div_ne_zero.mpr ⟨hJ₀pos.ne', hS_fin⟩)
      (ENNReal.div_ne_top hJ₀fin hS_pos.ne') (h J₀.1 J₀.2 hJ₀pos)
    rw [mul_comm _ (μ J₀.1 / μ S), mul_comm _ (μ J₀.1 / μ S), hcan J₀ hJ₀pos, hrhs] at hmul
    exact hmul
  have htsum_lt := ENNReal.tsum_lt_tsum (hgS_eq ▸ hg_fin) hle hlt₀
  rw [ENNReal.tsum_mul_right, ← hμS_eq, ENNReal.mul_div_cancel hS_pos.ne' hS_fin,
    ← hgS_eq] at htsum_lt
  exact lt_irrefl _ htsum_lt

private lemma measurableSet_sigma_iff {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {s : Set (Σ i, α i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

private lemma measurableSet_sigma_fst {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (p : ι → Prop) : MeasurableSet {z : Σ i, α i | p z.1} :=
  measurableSet_sigma_iff.mpr fun i ↦ by
    by_cases h : p i
    · rw [show Sigma.mk i ⁻¹' {z : Σ j, α j | p z.1} = Set.univ by ext; simp [h]]; exact .univ
    · rw [show Sigma.mk i ⁻¹' {z : Σ j, α j | p z.1} = ∅ by ext; simp [h]]; exact .empty

private lemma measurableSet_sigma_slice {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (i₀ : ι) {t : Set (α i₀)} (ht : MeasurableSet t) :
    MeasurableSet {z : Σ i, α i | ∃ h : z.1 = i₀, h ▸ z.2 ∈ t} :=
  measurableSet_sigma_iff.mpr fun i ↦ by
    by_cases h : i = i₀
    · subst h
      rw [show Sigma.mk i ⁻¹' {z : Σ j, α j | ∃ h : z.1 = i, h ▸ z.2 ∈ t} = t by ext; simp]
      exact ht
    · rw [show Sigma.mk i ⁻¹' {z : Σ j, α j | ∃ h : z.1 = i₀, h ▸ z.2 ∈ t} = ∅ by ext; simp [h]]
      exact .empty

private lemma tsum_ulift_bool (f : ULift.{u} Bool → ℝ≥0∞) :
    ∑' b : ULift.{u} Bool, f b = f (ULift.up true) + f (ULift.up false) := by
  rw [← Equiv.ulift.symm.tsum_eq, tsum_bool, add_comm]; rfl

/-! ### Universe-Lifted Unit Interval and Positivity of Martingale `L^p` Norm -/

private structure LiftUnit : Type u where
  down : ULift.{u} UnitIco

private def liftUnitEquiv : LiftUnit.{u} ≃ UnitIco :=
  ⟨fun y ↦ y.down.down, fun x ↦ ⟨ULift.up x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def LiftUnit.toReal (y : LiftUnit.{u}) : ℝ := y.down.down.1

private lemma LiftUnit.toReal_nonneg (y : LiftUnit.{u}) : 0 ≤ y.toReal := y.down.down.2.1

private lemma LiftUnit.toReal_lt_one (y : LiftUnit.{u}) : y.toReal < 1 := y.down.down.2.2

private local instance instMeasurableSpaceLiftUnit : MeasurableSpace LiftUnit.{u} :=
  MeasurableSpace.comap liftUnitEquiv inferInstance

private def liftUnitMeasEquiv : LiftUnit.{u} ≃ᵐ UnitIco where
  toEquiv := liftUnitEquiv
  measurable_toFun := comap_measurable liftUnitEquiv
  measurable_invFun := fun _ ⟨_, ht, h⟩ ↦
    h ▸ by simpa [liftUnitEquiv, Set.preimage_preimage] using ht

private noncomputable def liftUnitMeasure : Measure LiftUnit.{u} :=
  Measure.comap liftUnitEquiv unitIcoMeasure

private lemma liftUnitMeasure_preimage {s : Set UnitIco} (hs : MeasurableSet s) :
    liftUnitMeasure (liftUnitEquiv ⁻¹' s) = unitIcoMeasure s := by
  have hm : MeasurableSet (liftUnitEquiv ⁻¹' s) := hs.preimage liftUnitMeasEquiv.measurable
  rw [liftUnitMeasure, Measure.comap_apply liftUnitEquiv liftUnitEquiv.injective
    (fun _ ht ↦ liftUnitMeasEquiv.measurableEmbedding.measurableSet_image.mpr ht) _ hm,
    Set.image_preimage_eq _ liftUnitEquiv.surjective]

private local instance instIsProbabilityMeasureLiftUnit :
    IsProbabilityMeasure (liftUnitMeasure.{u}) :=
  ⟨by rw [show (Set.univ : Set LiftUnit.{u}) = liftUnitEquiv ⁻¹' Set.univ from rfl,
    liftUnitMeasure_preimage MeasurableSet.univ, measure_univ]⟩

private lemma measurable_liftUnit_toReal : Measurable (LiftUnit.toReal.{u}) :=
  measurable_subtype_coe.comp liftUnitMeasEquiv.measurable

private lemma liftUnitMeasure_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    liftUnitMeasure.{u} {y | y.toReal ∈ Set.Ico a b} = ENNReal.ofReal (b - a) := by
  change liftUnitMeasure.{u} (liftUnitEquiv ⁻¹' (Subtype.val ⁻¹' Set.Ico a b)) = _
  rw [liftUnitMeasure_preimage (measurableSet_Ico.preimage measurable_subtype_coe),
    unitIcoMeasure_preimage_Ico ha hb]

private lemma liftUnitMeasure_lt {t : ℝ} (ht1 : t ≤ 1) :
    liftUnitMeasure.{u} {y | y.toReal < t} = ENNReal.ofReal t := by
  rw [show {y : LiftUnit.{u} | y.toReal < t} = {y | y.toReal ∈ Set.Ico 0 t} by
    ext y; simp [LiftUnit.toReal_nonneg y], liftUnitMeasure_Ico le_rfl ht1, sub_zero]

private lemma liftUnitMeasure_ge {t : ℝ} (ht0 : 0 ≤ t) :
    liftUnitMeasure.{u} {y | t ≤ y.toReal} = ENNReal.ofReal (1 - t) := by
  rw [show {y : LiftUnit.{u} | t ≤ y.toReal} = {y | y.toReal ∈ Set.Ico t 1} by
    ext y; simp [LiftUnit.toReal_lt_one y], liftUnitMeasure_Ico ht0 le_rfl]

private lemma liftUnit_nonempty : Nonempty LiftUnit.{u} := ⟨⟨ULift.up ⟨0, le_rfl, zero_lt_one⟩⟩⟩

private lemma liftUnit_split (t : ℝ) :
    MeasurableSet {y : LiftUnit.{u} | y.toReal < t} ∧
    MeasurableSet {y : LiftUnit.{u} | t ≤ y.toReal} ∧
    Disjoint {y : LiftUnit.{u} | y.toReal < t} {y | t ≤ y.toReal} ∧
    {y : LiftUnit.{u} | y.toReal < t} ∪ {y | t ≤ y.toReal} = Set.univ :=
  ⟨measurableSet_Iio.preimage measurable_liftUnit_toReal,
   measurableSet_Ici.preimage measurable_liftUnit_toReal,
   Set.disjoint_left.mpr fun _ (h1 : _ < t) (h2 : t ≤ _) ↦ not_lt.mpr h2 h1,
   by ext y; simp [lt_or_ge]⟩

private lemma integral_ite_liftUnit {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ y : LiftUnit.{u}, (if y.toReal < t then a else b) ∂liftUnitMeasure.{u} =
      t * a + (1 - t) * b := by
  rcases liftUnit_split.{u} t with ⟨hP, hQ, hdisj, hunion⟩
  have hint : Integrable (fun y : LiftUnit.{u} ↦ if y.toReal < t then a else b)
      liftUnitMeasure.{u} :=
    Integrable.of_bound (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable
      (max |a| |b|) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; split_ifs <;> simp)
  rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj hQ hint.integrableOn hint.integrableOn,
    setIntegral_congr_fun hP (g := fun _ ↦ a)
      (fun _ (hy : _ < t) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h),
    setIntegral_congr_fun hQ (g := fun _ ↦ b)
      (fun _ (hy : t ≤ _) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
    Measure.real_def, liftUnitMeasure_lt ht1, liftUnitMeasure_ge ht0, ENNReal.toReal_ofReal ht0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

private lemma lintegral_ite_liftUnit {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ y : LiftUnit.{u}, ENNReal.ofReal (if y.toReal < t then a else b) ∂liftUnitMeasure.{u} =
      ENNReal.ofReal (t * a + (1 - t) * b) := by
  rcases liftUnit_split.{u} t with ⟨hP, hQ, hdisj, hunion⟩
  rw [← setLIntegral_univ, ← hunion, lintegral_union hQ hdisj,
    setLIntegral_congr_fun hP (g := fun _ ↦ ENNReal.ofReal a)
      (fun _ (hy : _ < t) ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]),
    setLIntegral_congr_fun hQ (g := fun _ ↦ ENNReal.ofReal b)
      (fun _ (hy : t ≤ _) ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)]),
    setLIntegral_const, setLIntegral_const, liftUnitMeasure_lt ht1, liftUnitMeasure_ge ht0,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, mul_comm a t, mul_comm b (1 - t),
    ← ENNReal.ofReal_add (mul_nonneg ht0 ha) (mul_nonneg (sub_nonneg.mpr ht1) hb)]

private lemma lpNorm_pos_of_nontrivial {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hd_nt : d.Nontrivial)
    {p : ℝ} (hp : 0 < p) : 0 < d.lpNorm p := by
  rcases (d.nontrivial_iff).mp hd_nt with ⟨hpos, hfin⟩
  by_contra hle
  have hlp0 : d.lpNorm p = 0 := le_antisymm (not_lt.mp hle) (d.lpNorm_nonneg p)
  have htop : eLpNorm d.sumDiff (ENNReal.ofReal p) μ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (d.eLpNorm_sumDiff_le_mul_eSquareFnSup hfin hp)
  have he0 : eLpNorm d.sumDiff (ENNReal.ofReal p) μ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (d.lpNorm_def p ▸ hlp0)).resolve_right htop
  rw [eLpNorm_ofReal_eq_lintegral d.measurable_sumDiff.aestronglyMeasurable hp,
    ENNReal.rpow_eq_zero_iff] at he0
  have hlint0 : ∫⁻ x, ENNReal.ofReal (|d.sumDiff x| ^ p) ∂μ = 0 :=
    he0.elim And.left fun ⟨_, hneg⟩ ↦ absurd hneg (not_lt.mpr (by positivity))
  have hsum0 : ∀ᵐ x ∂μ, d.sumDiff x = 0 := by
    have hm : Measurable (fun x ↦ ENNReal.ofReal (|d.sumDiff x| ^ p)) :=
      ((continuous_abs.measurable.comp d.measurable_sumDiff).pow_const p).ennreal_ofReal
    filter_upwards [(lintegral_eq_zero_iff hm).mp hlint0] with x hx
    have hpow0 : |d.sumDiff x| ^ p = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (Real.rpow_nonneg (abs_nonneg _) _)
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hpow0)
  let psum (m : ℕ) (x : X) : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), d.diff j x
  have hsplit : ∀ (j₀ : Fin n) (x : X), psum (j₀.1 + 1) x = psum j₀.1 x + d.diff j₀ x := by
    intro j₀ x
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1 + 1) =
        insert j₀ (Finset.univ.filter (fun j : Fin n ↦ j.1 < j₀.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    dsimp only [psum]; rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hpsum0 : ∀ m ≤ n, ∀ᵐ x ∂μ, psum m x = 0 := by
    intro m hm; obtain ⟨r, hr⟩ : ∃ r, m + r = n := ⟨n - m, Nat.add_sub_of_le hm⟩
    induction r generalizing m with
    | zero =>
      have hmn : m = n := by omega
      subst hmn; filter_upwards [hsum0] with x hx
      simpa only [psum, Fin.is_lt, Finset.filter_true, ← d.sumDiff_apply] using hx
    | succ r ih =>
      let j₀ : Fin n := ⟨m, by omega⟩
      have hsucc : ∀ᵐ x ∂μ, psum (m + 1) x = 0 := ih (m + 1) (by omega) (by omega)
      have hvan : ∀ V ∈ d.filt.atoms j₀.castSucc, μ V ≠ 0 → ∀ x ∈ V, psum m x = 0 := by
        intro V hV hμV; rcases d.filt.nonempty j₀.castSucc V hV with ⟨x₀, hx₀⟩
        have hc : ∀ x ∈ V, psum m x = psum m x₀ := fun x hx ↦
          Finset.sum_congr rfl fun j hj ↦ by
            have hsub : V ⊆ d.filt.atomAt j.succ x₀ := by
              have h1 := d.filt.atomAt_mono
                (show j.succ ≤ j₀.castSucc from (Finset.mem_filter.mp hj).2) x₀
              rwa [d.filt.atomAt_eq_of_mem j₀.castSucc hV hx₀] at h1
            rcases d.const_on_atom j _ (d.filt.atomAt_mem j.succ x₀) with ⟨c, hc⟩
            rw [hc x (hsub hx), hc x₀ (hsub hx₀)]
        have hint_p : Integrable (psum m) μ :=
          Finset.induction_on (motive := fun s ↦ Integrable (fun x ↦ ∑ j ∈ s, d.diff j x) μ)
            (Finset.univ.filter fun j : Fin n ↦ j.1 < m) (by simp)
            fun a t ha ht ↦ by simpa only [Finset.sum_insert ha, Pi.add_def] using
              (d.integrable a).add ht
        have h0 : ∫ x in V, psum (m + 1) x ∂μ = 0 := by
          rw [setIntegral_congr_ae (d.filt.measurable j₀.castSucc V hV)
            (hsucc.mono fun x hx _ ↦ hx), integral_zero]
        rw [show psum (m + 1) = fun x ↦ psum m x + d.diff j₀ x from funext (hsplit j₀),
          integral_add hint_p.integrableOn (d.integrable j₀).integrableOn,
          d.integral_zero j₀ V hV, add_zero,
          setIntegral_congr_fun (d.filt.measurable j₀.castSucc V hV) (g := fun _ ↦ psum m x₀) hc,
          setIntegral_const, smul_eq_mul, Measure.real_def] at h0
        have hc0 : psum m x₀ = 0 := (mul_eq_zero.mp h0).resolve_left
          (ENNReal.toReal_pos hμV (measure_ne_top μ V)).ne'
        exact fun x hx ↦ (hc x hx).trans hc0
      have hcnt : {V ∈ d.filt.atoms j₀.castSucc | μ V = 0}.Countable :=
        (d.filt.countable j₀.castSucc).mono fun _ h ↦ h.1
      refine measure_mono_null (fun x hx ↦ ?_) ((measure_biUnion_null_iff hcnt).mpr fun _ h ↦ h.2)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx
      refine Set.mem_biUnion ⟨d.filt.atomAt_mem j₀.castSucc x, ?_⟩ (d.filt.mem_atomAt j₀.castSucc x)
      by_contra hne
      exact hx (hvan _ (d.filt.atomAt_mem j₀.castSucc x) hne x (d.filt.mem_atomAt j₀.castSucc x))
  have hdiff0 : ∀ j : Fin n, ∀ᵐ x ∂μ, d.diff j x = 0 := fun j ↦ by
    filter_upwards [hpsum0 j.1 (Nat.le_of_lt j.2), hpsum0 (j.1 + 1) j.2] with x hx1 hx2
    have hsp := hsplit j x; linarith
  have hS0 : d.eCwwSquareFn = fun _ ↦ (0 : ℝ≥0∞) := funext fun x ↦ by
    rw [d.eCwwSquareFn_def]
    have hm0 : ∀ j : Fin n, d.eStepMax j x = 0 := fun j ↦ by
      rw [d.eStepMax_def]
      have hind : (d.filt.atomAt j.castSucc x).indicator (d.diff j) =ᵐ[μ] (0 : X → ℝ) := by
        filter_upwards [hdiff0 j] with y hy
        by_cases h : y ∈ d.filt.atomAt j.castSucc x <;> simp [h, hy]
      rw [eLpNorm_congr_ae hind, eLpNorm_zero]
    simp [hm0]
  rw [d.eSquareFnSup_def, hS0, essSup_const _ (IsProbabilityMeasure.ne_zero _)] at hpos
  exact lt_irrefl _ hpos

/-! ### Relation R1: Achieving the Intermediate Property `(IP)` -/

/-- Relation R1 (Section 2): given a non-trivial `k`-dyadic discrete MD-system `d`, there exists
a discrete MD-system `d₁` on a probability space in the same universe satisfying `SatisfiesIP k d₁`,
with `d₁.eSquareFnSup = d.eSquareFnSup` and `d.lpNorm p ≤ d₁.lpNorm p` for `p ≥ 1`. -/
theorem exists_IP_of_isKDyadic {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (k : Fin n)
    (hd_dyad : d.filt.IsKDyadic k.1) (hd_nt : d.Nontrivial) {p : ℝ} (hp : 1 ≤ p) :
    ∃ (X₁ : Type u) (_ : MeasurableSpace X₁) (μ₁ : Measure X₁) (_ : IsProbabilityMeasure μ₁)
      (d₁ : DiscreteMDSystem μ₁ n),
      SatisfiesIP k d₁ ∧ d₁.eSquareFnSup = d.eSquareFnSup ∧ d.lpNorm p ≤ d₁.lpNorm p := by
  let X₁ : Type u := X × LiftUnit.{u}
  let μ₁ : Measure X₁ := μ.prod liftUnitMeasure.{u}
  have hμ₁_prob : IsProbabilityMeasure μ₁ := inferInstance
  have hd_fin : d.eSquareFnSup ≠ ∞ := (d.nontrivial_iff.mp hd_nt).2
  let M : X → ℝ := fun x ↦ (d.eStepMax k x).toReal
  have hM_fin : ∀ x : X, d.eStepMax k x ≠ ∞ := fun x ↦
    ne_top_of_le_ne_top hd_fin (eStepMax_le_eSquareFnSup_of_isKDyadic d k hd_dyad x)
  have hM_nonneg : ∀ x : X, 0 ≤ M x := fun _ ↦ ENNReal.toReal_nonneg
  have hM_ofReal : ∀ x : X, ENNReal.ofReal (M x) = d.eStepMax k x := fun x ↦
    ENNReal.ofReal_toReal (hM_fin x)
  have hM_le_sup : ∀ x : X, M x ≤ d.squareFnSup := fun x ↦ by
    rw [d.squareFnSup_def]
    exact ENNReal.toReal_mono hd_fin (eStepMax_le_eSquareFnSup_of_isKDyadic d k hd_dyad x)
  have hM_const : ∀ V ∈ d.filt.atoms k.castSucc, ∃ c : ℝ, ∀ x ∈ V, M x = c := fun V hV ↦
    ⟨(eLpNorm (V.indicator (d.diff k)) ∞ μ).toReal,
      fun x hx ↦ congrArg ENNReal.toReal (d.eStepMax_eq_of_mem k hV hx)⟩
  let lam : X → ℝ := fun x ↦
    if M x = 0 then (1 / 2 : ℝ) else max 0 (min 1 ((1 + d.diff k x / M x) / 2))
  have hlam_01 : ∀ x : X, 0 ≤ lam x ∧ lam x ≤ 1 := fun x ↦ by
    simp only [lam]; split_ifs
    · constructor <;> norm_num
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlam_const : ∀ J ∈ d.filt.atoms k.succ, ∃ l : ℝ, ∀ x ∈ J, lam x = l := by
    intro J hJ
    rcases d.filt.refines k J hJ with ⟨V, hV, hJV⟩
    rcases d.const_on_atom k J hJ with ⟨ξ, hξ⟩; rcases hM_const V hV with ⟨m, hm⟩
    exact ⟨if m = 0 then (1 / 2 : ℝ) else max 0 (min 1 ((1 + ξ / m) / 2)),
      fun x hx ↦ by simp only [lam, hξ x hx, hm x (hJV hx)]⟩
  have hlam_meas : Measurable lam :=
    (d.filt.measurable_toFiltration_of_const_on_atom k.succ hlam_const).mono
      (d.filt.toFiltration.le k.succ) le_rfl
  have hM_meas : Measurable M :=
    (d.filt.measurable_toFiltration_of_const_on_atom k.castSucc hM_const).mono
      (d.filt.toFiltration.le k.castSucc) le_rfl
  have hlam_mean_ae : ∀ᵐ x ∂μ, M x * (2 * lam x - 1) = d.diff k x := by
    filter_upwards [d.abs_diff_le_eStepMax_ae k] with x hx
    have habs : |d.diff k x| ≤ M x :=
      (ENNReal.ofReal_le_ofReal_iff (hM_nonneg x)).mp (hM_ofReal x ▸ hx)
    by_cases h0 : M x = 0
    · simp [h0, abs_nonpos_iff.mp (h0 ▸ habs)]
    · have hpos : 0 < M x := lt_of_le_of_ne (hM_nonneg x) (Ne.symm h0)
      have hdiv_ge : -1 ≤ d.diff k x / M x :=
        (le_div_iff₀ hpos).mpr (by linarith [(abs_le.mp habs).1])
      have hdiv_le : d.diff k x / M x ≤ 1 :=
        (div_le_iff₀ hpos).mpr (by linarith [(abs_le.mp habs).2])
      have hlam_eq : lam x = (1 + d.diff k x / M x) / 2 := by
        simp only [lam, h0, ↓reduceIte,
          min_eq_right (show (1 + d.diff k x / M x) / 2 ≤ 1 by linarith),
          max_eq_right (show 0 ≤ (1 + d.diff k x / M x) / 2 by linarith)]
      rw [hlam_eq]; field_simp; ring
  let R1Pos : Set X₁ := {z : X₁ | z.2.toReal < lam z.1}
  let R1Neg : Set X₁ := {z : X₁ | lam z.1 ≤ z.2.toReal}
  have hR1Pos_meas : MeasurableSet R1Pos :=
    measurableSet_lt (measurable_liftUnit_toReal.comp measurable_snd)
      (hlam_meas.comp measurable_fst)
  have hR1Neg_meas : MeasurableSet R1Neg :=
    measurableSet_le (hlam_meas.comp measurable_fst)
      (measurable_liftUnit_toReal.comp measurable_snd)
  have hR1_disj : Disjoint R1Pos R1Neg :=
    Set.disjoint_left.mpr (fun z (h1 : z.2.toReal < lam z.1) (h2 : lam z.1 ≤ z.2.toReal) ↦
      not_lt.mpr h2 h1)
  let atoms₁ : Fin (n + 1) → Set (Set X₁) := fun j ↦
    if j.1 ≤ k.1 then {S | ∃ A ∈ d.filt.atoms j, S = A ×ˢ Set.univ}
    else {S | S.Nonempty ∧ ∃ A ∈ d.filt.atoms j,
      S = (A ×ˢ Set.univ) ∩ R1Pos ∨ S = (A ×ˢ Set.univ) ∩ R1Neg}
  let F₁ : DiscretePartitionFiltration μ₁ n :=
    { atoms := atoms₁
      atoms_zero := by
        ext S; simp only [atoms₁, Fin.val_zero, Nat.zero_le, ↓reduceIte, Set.mem_ofPred_eq,
          d.filt.atoms_zero, Set.mem_singleton_iff, exists_eq_left, Set.univ_prod_univ]
      countable := fun j ↦ by
        simp only [atoms₁]; split_ifs
        · rw [show {S : Set X₁ | ∃ A ∈ d.filt.atoms j, S = A ×ˢ Set.univ} =
            (fun A ↦ A ×ˢ (Set.univ : Set LiftUnit.{u})) '' d.filt.atoms j by ext; simp [eq_comm]]
          exact (d.filt.countable j).image _
        · refine (((d.filt.countable j).image (fun A ↦ (A ×ˢ Set.univ) ∩ R1Pos)).union
            ((d.filt.countable j).image (fun A ↦ (A ×ˢ Set.univ) ∩ R1Neg))).mono ?_
          rintro S ⟨_, A, hA, rfl | rfl⟩
          · exact Or.inl ⟨A, hA, rfl⟩
          · exact Or.inr ⟨A, hA, rfl⟩
      nonempty := fun j S hS ↦ by
        simp only [atoms₁] at hS; split_ifs at hS
        · rcases hS with ⟨A, hA, rfl⟩; rcases d.filt.nonempty j A hA with ⟨x, hx⟩
          rcases liftUnit_nonempty.{u} with ⟨y⟩; exact ⟨(x, y), hx, trivial⟩
        · exact hS.1
      measurable := fun j S hS ↦ by
        simp only [atoms₁] at hS; split_ifs at hS
        · rcases hS with ⟨A, hA, rfl⟩; exact (d.filt.measurable j A hA).prod MeasurableSet.univ
        · rcases hS with ⟨_, A, hA, rfl | rfl⟩
          · exact ((d.filt.measurable j A hA).prod MeasurableSet.univ).inter hR1Pos_meas
          · exact ((d.filt.measurable j A hA).prod MeasurableSet.univ).inter hR1Neg_meas
      pairwiseDisjoint := fun j S₁ h₁ S₂ h₂ hne ↦ by
        simp only [atoms₁] at h₁ h₂; split_ifs at h₁ h₂
        · rcases h₁ with ⟨A₁, hA₁, rfl⟩; rcases h₂ with ⟨A₂, hA₂, rfl⟩
          exact Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦
            Set.disjoint_left.mp (d.filt.pairwiseDisjoint j hA₁ hA₂ (fun h ↦ hne (by rw [h])))
              hz₁.1 hz₂.1)
        · rcases h₁ with ⟨_, A₁, hA₁, rfl | rfl⟩ <;> rcases h₂ with ⟨_, A₂, hA₂, rfl | rfl⟩
          · exact Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦
              Set.disjoint_left.mp (d.filt.pairwiseDisjoint j hA₁ hA₂ (fun h ↦ hne (by rw [h])))
                hz₁.1.1 hz₂.1.1)
          · exact Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦ Set.disjoint_left.mp hR1_disj hz₁.2 hz₂.2)
          · exact Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦ Set.disjoint_left.mp hR1_disj hz₂.2 hz₁.2)
          · exact Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦
              Set.disjoint_left.mp (d.filt.pairwiseDisjoint j hA₁ hA₂ (fun h ↦ hne (by rw [h])))
                hz₁.1.1 hz₂.1.1)
      sUnion_eq_univ := fun j ↦ by
        ext z; simp only [Set.mem_sUnion, Set.mem_univ, iff_true, atoms₁]
        set A := d.filt.atomAt j z.1
        have hA := d.filt.atomAt_mem j z.1; have hzA := d.filt.mem_atomAt j z.1
        split_ifs
        · exact ⟨A ×ˢ Set.univ, ⟨A, hA, rfl⟩, hzA, trivial⟩
        · rcases lt_or_ge z.2.toReal (lam z.1) with hlt | hge
          · exact ⟨(A ×ˢ Set.univ) ∩ R1Pos,
              ⟨⟨z, ⟨hzA, trivial⟩, hlt⟩, A, hA, Or.inl rfl⟩, ⟨hzA, trivial⟩, hlt⟩
          · exact ⟨(A ×ˢ Set.univ) ∩ R1Neg,
              ⟨⟨z, ⟨hzA, trivial⟩, hge⟩, A, hA, Or.inr rfl⟩, ⟨hzA, trivial⟩, hge⟩
      refines := fun m B hB ↦ by
        simp only [atoms₁] at hB ⊢
        by_cases hm1 : m.1 + 1 ≤ k.1
        · simp only [Fin.val_succ, Fin.val_castSucc, hm1, show m.1 ≤ k.1 by omega, ↓reduceIte]
            at hB ⊢
          rcases hB with ⟨A, hA, rfl⟩; rcases d.filt.refines m A hA with ⟨V, hV, hAV⟩
          exact ⟨V ×ˢ Set.univ, ⟨V, hV, rfl⟩, Set.prod_mono hAV Subset.rfl⟩
        · by_cases hm0 : m.1 ≤ k.1
          · simp only [Fin.val_succ, Fin.val_castSucc, hm1, hm0, ↓reduceIte] at hB ⊢
            rcases hB with ⟨_, A, hA, rfl | rfl⟩ <;>
              (rcases d.filt.refines m A hA with ⟨V, hV, hAV⟩
               exact ⟨V ×ˢ Set.univ, ⟨V, hV, rfl⟩,
                 Set.inter_subset_left.trans (Set.prod_mono hAV Subset.rfl)⟩)
          · simp only [Fin.val_succ, Fin.val_castSucc, hm1, hm0, ↓reduceIte] at hB ⊢
            rcases hB with ⟨hBne, A, hA, hB⟩; rcases d.filt.refines m A hA with ⟨V, hV, hAV⟩
            rcases hB with rfl | rfl
            · have hsub : (A ×ˢ Set.univ) ∩ R1Pos ⊆ (V ×ˢ Set.univ) ∩ R1Pos :=
                Set.inter_subset_inter_left R1Pos (Set.prod_mono hAV Subset.rfl)
              exact ⟨_, ⟨hBne.mono hsub, V, hV, Or.inl rfl⟩, hsub⟩
            · have hsub : (A ×ˢ Set.univ) ∩ R1Neg ⊆ (V ×ˢ Set.univ) ∩ R1Neg :=
                Set.inter_subset_inter_left R1Neg (Set.prod_mono hAV Subset.rfl)
              exact ⟨_, ⟨hBne.mono hsub, V, hV, Or.inr rfl⟩, hsub⟩ }
  have hF₁_dyad : F₁.IsKDyadic k.1 := by
    rw [F₁.isKDyadic_iff]; intro j hjk W hW
    simp only [F₁, atoms₁, Fin.val_castSucc, Nat.le_of_lt hjk, ↓reduceIte, Set.mem_ofPred_eq] at hW
    rcases hW with ⟨V, hV, rfl⟩
    rcases (d.filt.isKDyadic_iff k.1).mp hd_dyad j hjk V hV with
      ⟨V₁, V₂, hV₁, hV₂, hdisj, hunion, hμV₁, hμV₂⟩
    have hmp : ∀ A, μ₁ (A ×ˢ Set.univ) = μ A := fun A ↦ by
      change (μ.prod liftUnitMeasure.{u}) (A ×ˢ Set.univ) = μ A
      rw [Measure.prod_prod, measure_univ, mul_one]
    have hmem : ∀ A ∈ d.filt.atoms j.succ, A ×ˢ Set.univ ∈ F₁.atoms j.succ := fun A hA ↦ by
      simp only [F₁, atoms₁, Fin.val_succ, Nat.succ_le_of_lt hjk, ↓reduceIte]; exact ⟨A, hA, rfl⟩
    exact ⟨V₁ ×ˢ Set.univ, V₂ ×ˢ Set.univ, hmem V₁ hV₁, hmem V₂ hV₂,
      Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦ Set.disjoint_left.mp hdisj hz₁.1 hz₂.1),
      by rw [← Set.union_prod, hunion], by rw [hmp, hmp, hμV₁], by rw [hmp, hmp, hμV₂]⟩
  let diff₁ : Fin n → X₁ → ℝ := fun j z ↦
    if j = k then (if z ∈ R1Pos then M z.1 else -M z.1) else d.diff j z.1
  have hdiff₁_meas : ∀ j : Fin n, Measurable (diff₁ j) := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; have h1 : Measurable (fun z : X₁ ↦ M z.1) := hM_meas.comp measurable_fst
      have hite : Measurable (fun z : X₁ ↦ if z ∈ R1Pos then M z.1 else -M z.1) :=
        Measurable.ite hR1Pos_meas h1 h1.neg
      simpa only [diff₁, ↓reduceIte] using hite
    · simpa only [diff₁, hjk, ↓reduceIte] using
        (show Measurable (fun z : X₁ ↦ d.diff j z.1) from (d.measurable_diff j).comp measurable_fst)
  have hdiff₁_int : ∀ j : Fin n, Integrable (diff₁ j) μ₁ := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk
      refine Integrable.of_bound (hdiff₁_meas j).aestronglyMeasurable d.squareFnSup
        (ae_of_all _ fun z ↦ ?_)
      simp only [diff₁, ↓reduceIte, Real.norm_eq_abs]
      split_ifs <;> simp [abs_of_nonneg (hM_nonneg z.1), hM_le_sup z.1]
    · simpa only [diff₁, hjk, ↓reduceIte] using (d.integrable j).comp_fst liftUnitMeasure.{u}
  have hrect_of_gt : ∀ {j : Fin (n + 1)} (_ : k.1 < j.1) {A : Set X} (_ : A ∈ d.filt.atoms j),
      ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
        (A ×ˢ Set.univ) ∩ R1Pos = A ×ˢ {y : LiftUnit.{u} | y.toReal < l} ∧
        (A ×ˢ Set.univ) ∩ R1Neg = A ×ˢ {y : LiftUnit.{u} | l ≤ y.toReal} := by
    intro j hjk A hA; rcases d.filt.nonempty j A hA with ⟨x₀, hx₀⟩
    have hAJ : A ⊆ d.filt.atomAt k.succ x₀ := by
      have h1 := d.filt.atomAt_mono (show k.succ ≤ j from Nat.succ_le_of_lt hjk) x₀
      rwa [d.filt.atomAt_eq_of_mem j hA hx₀] at h1
    rcases hlam_const _ (d.filt.atomAt_mem k.succ x₀) with ⟨l, hl⟩
    have hl01 : 0 ≤ l ∧ l ≤ 1 := by rw [← hl x₀ (hAJ hx₀)]; exact hlam_01 x₀
    refine ⟨l, hl01.1, hl01.2,
      by ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, R1Pos]
         exact and_congr_right fun hx ↦ by change y.toReal < lam x ↔ _; rw [hl x (hAJ hx)]; rfl,
      by ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, R1Neg]
         exact and_congr_right fun hx ↦ by change lam x ≤ y.toReal ↔ _; rw [hl x (hAJ hx)]; rfl⟩
  have hint_prod_zero : ∀ (j : Fin n) (_ : j ≠ k) (V : Set X) (_ : V ∈ d.filt.atoms j.castSucc)
      (S : Set LiftUnit.{u}), ∫ z in V ×ˢ S, diff₁ j z ∂μ₁ = 0 := fun j hne V hV S ↦ by
    rw [show diff₁ j = fun z : X₁ ↦ d.diff j z.1 * (1 : ℝ) by ext z; simp [diff₁, hne]]
    change ∫ z in V ×ˢ S, d.diff j z.1 * (1 : ℝ) ∂(μ.prod liftUnitMeasure.{u}) = 0
    rw [setIntegral_prod_mul (f := d.diff j) (g := fun _ : LiftUnit.{u} ↦ (1 : ℝ)),
      d.integral_zero j V hV, zero_mul]
  let d₁ : DiscreteMDSystem μ₁ n :=
    { filt := F₁, diff := diff₁, integrable := hdiff₁_int
      const_on_atom := fun j B hB ↦ by
        by_cases hjk : j = k
        · subst hjk
          simp only [F₁, atoms₁, Fin.val_succ, show ¬ (j.1 + 1 ≤ j.1) by omega, ↓reduceIte,
            Set.mem_ofPred_eq] at hB
          rcases hB with ⟨_, A, hA, hB⟩; rcases d.filt.refines j A hA with ⟨V, hV, hAV⟩
          rcases hM_const V hV with ⟨c, hc⟩
          rcases hB with rfl | rfl
          · exact ⟨c, fun z hz ↦ by simp only [diff₁, ↓reduceIte, hz.2, hc z.1 (hAV hz.1.1)]⟩
          · exact ⟨-c, fun z hz ↦ by
              have hnot : z ∉ R1Pos := Set.disjoint_right.mp hR1_disj hz.2
              simp only [diff₁, ↓reduceIte, hnot, hc z.1 (hAV hz.1.1)]⟩
        · have hA_ex : ∃ A ∈ d.filt.atoms j.succ, B ⊆ A ×ˢ Set.univ := by
            simp only [F₁, atoms₁] at hB; split_ifs at hB
            · rcases hB with ⟨A, hA, rfl⟩; exact ⟨A, hA, Subset.rfl⟩
            · rcases hB with ⟨_, A, hA, rfl | rfl⟩ <;> exact ⟨A, hA, Set.inter_subset_left⟩
          rcases hA_ex with ⟨A, hA, hBA⟩; rcases d.const_on_atom j A hA with ⟨c, hc⟩
          exact ⟨c, fun z hz ↦ by simp only [diff₁, hjk, ↓reduceIte, hc z.1 (hBA hz).1]⟩
      integral_zero := fun j W hW ↦ by
        rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
        · simp only [F₁, atoms₁, Fin.val_castSucc, Nat.le_of_lt hlt, ↓reduceIte,
            Set.mem_ofPred_eq] at hW
          rcases hW with ⟨V, hV, rfl⟩
          exact hint_prod_zero j (fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt) V hV Set.univ
        · have hjk : j = k := Fin.ext heq; subst hjk
          simp only [F₁, atoms₁, Fin.val_castSucc, le_rfl, ↓reduceIte, Set.mem_ofPred_eq] at hW
          rcases hW with ⟨V, hV, rfl⟩
          have hrest : μ₁.restrict (V ×ˢ Set.univ) = (μ.restrict V).prod liftUnitMeasure.{u} := by
            change (μ.prod liftUnitMeasure.{u}).restrict (V ×ˢ Set.univ) = _
            rw [← Measure.prod_restrict, Measure.restrict_univ]
          rw [hrest, integral_prod _ (hrest ▸ (hdiff₁_int j).integrableOn)]
          have hinner : ∀ x : X, ∫ y : LiftUnit.{u}, diff₁ j (x, y) ∂liftUnitMeasure.{u} =
              M x * (2 * lam x - 1) := fun x ↦ by
            rw [show (fun y : LiftUnit.{u} ↦ diff₁ j (x, y)) =
                fun y ↦ if y.toReal < lam x then M x else -M x by
              ext y; simp only [diff₁, ↓reduceIte]; rfl,
              integral_ite_liftUnit (hlam_01 x).1 (hlam_01 x).2]; ring
          simp_rw [hinner]
          rw [setIntegral_congr_ae (d.filt.measurable j.castSucc V hV)
            (hlam_mean_ae.mono fun x hx _ ↦ hx), d.integral_zero j V hV]
        · have hne : j ≠ k := fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt
          simp only [F₁, atoms₁, Fin.val_castSucc, not_le.mpr hgt, ↓reduceIte,
            Set.mem_ofPred_eq] at hW
          rcases hW with ⟨_, V, hV, hW⟩; rcases hrect_of_gt hgt hV with ⟨_, _, _, hP, hQ⟩
          rcases hW with rfl | rfl <;> [rw [hP]; rw [hQ]] <;> exact hint_prod_zero j hne V hV _ }
  have heStepMax_eq : ∀ (j : Fin n) (z : X₁), d₁.eStepMax j z = d.eStepMax j z.1 := by
    intro j z; set V := d.filt.atomAt j.castSucc z.1
    have hV := d.filt.atomAt_mem j.castSucc z.1; have hzV := d.filt.mem_atomAt j.castSucc z.1
    rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
    · have hne : j ≠ k := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hW : V ×ˢ Set.univ ∈ F₁.atoms j.castSucc := by
        simp only [F₁, atoms₁, Fin.val_castSucc, Nat.le_of_lt hlt, ↓reduceIte]; exact ⟨V, hV, rfl⟩
      rw [d₁.eStepMax_eq_of_mem j hW ⟨hzV, trivial⟩, d.eStepMax_eq_of_mem j hV hzV,
        show d₁.diff j = fun w : X₁ ↦ d.diff j w.1 by ext w; simp [d₁, diff₁, hne]]
      exact eLpNorm_top_prod_indicator (d.filt.measurable j.castSucc V hV) MeasurableSet.univ
        (by rw [measure_univ]; exact zero_lt_one) (d.measurable_diff j)
    · have hjk : j = k := Fin.ext heq; subst hjk
      have hW : V ×ˢ Set.univ ∈ F₁.atoms j.castSucc := by
        simp only [F₁, atoms₁, Fin.val_castSucc, le_rfl, ↓reduceIte]; exact ⟨V, hV, rfl⟩
      rw [d₁.eStepMax_eq_of_mem j hW ⟨hzV, trivial⟩, ← hM_ofReal z.1]
      rcases hM_const V hV with ⟨c, hc⟩; have hcz : M z.1 = c := hc z.1 hzV; rw [hcz]
      refine eLpNorm_top_indicator_const_abs
        ((d.filt.measurable j.castSucc V hV).prod MeasurableSet.univ)
        (by change 0 < (μ.prod liftUnitMeasure.{u}) (V ×ˢ Set.univ)
            rw [Measure.prod_prod, measure_univ, mul_one]
            exact hd_dyad.measure_atom_pos j.castSucc le_rfl hV)
        (d₁.stronglyMeasurable_diff j) (hcz ▸ hM_nonneg z.1) (fun w hw ↦ ?_)
      simp only [d₁, diff₁, ↓reduceIte]
      split_ifs <;> simp [hc w.1 hw.1, abs_of_nonneg (hcz ▸ hM_nonneg z.1)]
    · have hne : j ≠ k := fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt
      rcases hrect_of_gt hgt hV with ⟨l, hl0, hl1, hP, hQ⟩
      have hfun : d₁.diff j = fun w : X₁ ↦ d.diff j w.1 := by ext w; simp [d₁, diff₁, hne]
      rw [d.eStepMax_eq_of_mem j hV hzV]
      rcases lt_or_ge z.2.toReal l with hlt_l | hge_l
      · have hzW : z ∈ V ×ˢ {y : LiftUnit.{u} | y.toReal < l} := ⟨hzV, hlt_l⟩
        have hW : V ×ˢ {y : LiftUnit.{u} | y.toReal < l} ∈ F₁.atoms j.castSucc := by
          simp only [F₁, atoms₁, Fin.val_castSucc, not_le.mpr hgt, ↓reduceIte]
          exact ⟨⟨z, hzW⟩, V, hV, Or.inl hP.symm⟩
        rw [d₁.eStepMax_eq_of_mem j hW hzW, hfun]
        refine eLpNorm_top_prod_indicator (d.filt.measurable j.castSucc V hV)
          (measurableSet_Iio.preimage measurable_liftUnit_toReal) ?_ (d.measurable_diff j)
        change 0 < liftUnitMeasure.{u} {y | y.toReal < l}; rw [liftUnitMeasure_lt hl1]
        exact ENNReal.ofReal_pos.mpr (lt_of_le_of_lt (LiftUnit.toReal_nonneg z.2) hlt_l)
      · have hzW : z ∈ V ×ˢ {y : LiftUnit.{u} | l ≤ y.toReal} := ⟨hzV, hge_l⟩
        have hW : V ×ˢ {y : LiftUnit.{u} | l ≤ y.toReal} ∈ F₁.atoms j.castSucc := by
          simp only [F₁, atoms₁, Fin.val_castSucc, not_le.mpr hgt, ↓reduceIte]
          exact ⟨⟨z, hzW⟩, V, hV, Or.inr hQ.symm⟩
        rw [d₁.eStepMax_eq_of_mem j hW hzW, hfun]
        refine eLpNorm_top_prod_indicator (d.filt.measurable j.castSucc V hV)
          (measurableSet_Ici.preimage measurable_liftUnit_toReal) ?_ (d.measurable_diff j)
        change 0 < liftUnitMeasure.{u} {y | l ≤ y.toReal}; rw [liftUnitMeasure_ge hl0]
        exact ENNReal.ofReal_pos.mpr
          (sub_pos.mpr (lt_of_le_of_lt hge_l (LiftUnit.toReal_lt_one z.2)))
  have hd₁_ip : SatisfiesIP k d₁ := by
    rw [satisfiesIP_iff]; refine ⟨hF₁_dyad, fun z ↦ ?_⟩
    rw [heStepMax_eq k z, ← hM_ofReal z.1]; simp only [d₁, diff₁, ↓reduceIte]
    split_ifs <;> simp [abs_of_nonneg (hM_nonneg z.1)]
  have hd₁_sup : d₁.eSquareFnSup = d.eSquareFnSup := by
    have hfun : d₁.eCwwSquareFn = fun z : X₁ ↦ d.eCwwSquareFn z.1 :=
      funext fun z ↦ by simp only [DiscreteMDSystem.eCwwSquareFn_def, heStepMax_eq]
    rw [d₁.eSquareFnSup_def, d.eSquareFnSup_def, hfun]
    have hm_S : Measurable d.eCwwSquareFn := by
      rw [show d.eCwwSquareFn = fun x ↦ (∑ j : Fin n, (d.eStepMax j x) ^ 2) ^ (1 / 2 : ℝ) from
        funext d.eCwwSquareFn_def]
      exact (Finset.measurable_sum _ (fun j _ ↦ (d.measurable_eStepMax j).pow_const 2)).pow_const _
    apply le_antisymm
    · refine essSup_le_of_ae_le _ ?_
      rcases exists_measurable_superset_of_null
        (ae_le_essSup (f := d.eCwwSquareFn) (μ := μ)) with ⟨t, hsub, _, hμt⟩
      exact measure_mono_null (t := t ×ˢ (Set.univ : Set LiftUnit.{u}))
        (fun _ hz ↦ ⟨hsub hz, trivial⟩) (by rw [Measure.prod_prod, hμt, zero_mul])
    · refine essSup_le_of_ae_le _ ?_
      set C := essSup (fun z : X₁ ↦ d.eCwwSquareFn z.1) μ₁
      have hm : MeasurableSet {z : X₁ | d.eCwwSquareFn z.1 ≤ C} :=
        measurableSet_Iic.preimage (hm_S.comp measurable_fst)
      filter_upwards [(Measure.ae_prod_iff_ae_ae hm).mp
        (ae_le_essSup (f := fun z : X₁ ↦ d.eCwwSquareFn z.1) (μ := μ₁))] with x hx
      exact hx.exists.choose_spec
  have hd₁_lp : d.lpNorm p ≤ d₁.lpNorm p := by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    rw [d.lpNorm_def, d₁.lpNorm_def]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (d₁.eLpNorm_sumDiff_le_mul_eSquareFnSup (hd₁_sup ▸ hd_fin) hp0)) ?_
    rw [eLpNorm_ofReal_eq_lintegral d.measurable_sumDiff.aestronglyMeasurable hp0,
      eLpNorm_ofReal_eq_lintegral d₁.measurable_sumDiff.aestronglyMeasurable hp0]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hm_int : Measurable (fun z : X₁ ↦ ENNReal.ofReal (|d₁.sumDiff z| ^ p)) :=
      ((continuous_abs.measurable.comp d₁.measurable_sumDiff).pow_const p).ennreal_ofReal
    rw [lintegral_prod _ hm_int.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hlam_mean_ae] with x hx
    set a : ℝ := ∑ j ∈ Finset.univ.erase k, d.diff j x
    have hsum_d : d.sumDiff x = a + d.diff k x := by
      rw [d.sumDiff_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_comm]
    have hcon : (fun y : LiftUnit.{u} ↦ ENNReal.ofReal (|d₁.sumDiff (x, y)| ^ p)) =
        fun y ↦ ENNReal.ofReal (if y.toReal < lam x then |a + M x| ^ p else |a - M x| ^ p) := by
      ext y
      have hsum_d₁ : d₁.sumDiff (x, y) = if y.toReal < lam x then a + M x else a - M x := by
        rw [d₁.sumDiff_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_comm,
          Finset.sum_congr rfl (g := fun j ↦ d.diff j x) fun j hj ↦ by
            simp [d₁, diff₁, (Finset.mem_erase.mp hj).1]]
        simp only [d₁, diff₁, ↓reduceIte]
        change a + (if y.toReal < lam x then M x else -M x) = _; split_ifs <;> ring
      rw [hsum_d₁]; split_ifs <;> rfl
    rw [hcon, lintegral_ite_liftUnit (hlam_01 x).1 (hlam_01 x).2
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show d.sumDiff x = lam x * (a + M x) + (1 - lam x) * (a - M x) by rw [hsum_d, ← hx]; ring]
    exact abs_rpow_convex_two hp (hlam_01 x).1 (hlam_01 x).2
  exact ⟨X₁, inferInstance, μ₁, hμ₁_prob, d₁, hd₁_ip, hd₁_sup, hd₁_lp⟩

/-! ### Relation R2: Stepping from `(IP)` to `(k + 1)`-Dyadic -/

/-- Relation R2 (Section 2): given a non-trivial MD-system `d` satisfying `SatisfiesIP k d`,
there exists a `(k + 1)`-dyadic MD-system `d₂` on a probability space in the same universe with
`d₂.eSquareFnSup ≤ d.eSquareFnSup` and `d.lpNorm p ≤ d₂.lpNorm p` for `p ≥ 1`. -/
theorem exists_succ_kDyadic_of_IP {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (k : Fin n)
    (hd_ip : SatisfiesIP k d) (hd_nt : d.Nontrivial) {p : ℝ} (hp : 1 ≤ p) :
    ∃ (X₂ : Type u) (_ : MeasurableSpace X₂) (μ₂ : Measure X₂) (_ : IsProbabilityMeasure μ₂)
      (d₂ : DiscreteMDSystem μ₂ n),
      d₂.filt.IsKDyadic (k.1 + 1) ∧ d₂.eSquareFnSup ≤ d.eSquareFnSup ∧
        d.lpNorm p ≤ d₂.lpNorm p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hd_fin : d.eSquareFnSup ≠ ∞ := (d.nontrivial_iff.mp hd_nt).2
  rcases (satisfiesIP_iff k d).mp hd_ip with ⟨hd_dyad, hd_abs⟩
  let D := ↥(d.filt.atoms k.castSucc)
  have hD_cnt : Countable D := (d.filt.countable k.castSucc).to_subtype
  let g : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|d.sumDiff x| ^ p)
  have hg_fin : ∫⁻ x, g x ∂μ ≠ ∞ := by
    have hlp_fin : eLpNorm d.sumDiff (ENNReal.ofReal p) μ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (d.eLpNorm_sumDiff_le_mul_eSquareFnSup hd_fin hp0)
    rw [eLpNorm_ofReal_eq_lintegral d.measurable_sumDiff.aestronglyMeasurable hp0] at hlp_fin
    exact fun htop ↦ hlp_fin (by rw [htop, ENNReal.top_rpow_of_pos (by positivity)])
  let cV : D → ℝ := fun V ↦ (eLpNorm (V.1.indicator (d.diff k)) ∞ μ).toReal
  have hcV_abs : ∀ (V : D), ∀ x ∈ V.1, |d.diff k x| = cV V := fun V x hx ↦ by
    have hfin : eLpNorm (V.1.indicator (d.diff k)) ∞ μ ≠ ∞ := by
      rw [← d.eStepMax_eq_of_mem k V.2 hx]
      exact ne_top_of_le_ne_top hd_fin (eStepMax_le_eSquareFnSup_of_isKDyadic d k hd_dyad x)
    have h1 := hd_abs x
    rw [d.eStepMax_eq_of_mem k V.2 hx, ← ENNReal.ofReal_toReal hfin] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) ENNReal.toReal_nonneg).mp h1
  have hchoice : ∀ V : D, ∃ Jp Jn : Set X,
      Jp ∈ d.filt.atoms k.succ ∧ Jn ∈ d.filt.atoms k.succ ∧
      Jp ⊆ V.1 ∧ Jn ⊆ V.1 ∧ 0 < μ Jp ∧ 0 < μ Jn ∧
      (∀ x ∈ Jp, d.diff k x = cV V) ∧ (∀ x ∈ Jn, d.diff k x = -cV V) ∧
      ∫⁻ x in V.1, g x ∂μ ≤
        ((μ V.1 / 2) / μ Jp) * ∫⁻ x in Jp, g x ∂μ +
        ((μ V.1 / 2) / μ Jn) * ∫⁻ x in Jn, g x ∂μ := by
    intro V
    have hV_pos : 0 < μ V.1 := hd_dyad.measure_atom_pos k.castSucc le_rfl V.2
    have hV_fin : μ V.1 ≠ ∞ := measure_ne_top μ V.1
    by_cases hc0 : cV V = 0
    · have h0 : ∀ x ∈ V.1, d.diff k x = 0 := fun x hx ↦
        abs_eq_zero.mp (by rw [hcV_abs V x hx, hc0])
      rcases exists_atom_avg_ge hV_pos hV_fin {J ∈ d.filt.atoms k.succ | J ⊆ V.1}
        ((d.filt.countable k.succ).mono fun _ h ↦ h.1)
        (fun J hJ ↦ d.filt.measurable k.succ J hJ.1)
        ((d.filt.pairwiseDisjoint k.succ).subset fun _ h ↦ h.1)
        (d.filt.atom_eq_sUnion_children k V.2).symm
        (ne_top_of_le_ne_top hg_fin (setLIntegral_le_lintegral V.1 g)) with
        ⟨J, ⟨hJ, hJV⟩, hJpos, havg⟩
      refine ⟨J, J, hJ, hJ, hJV, hJV, hJpos, hJpos,
        fun x hx ↦ by rw [h0 x (hJV hx), hc0],
        fun x hx ↦ by rw [h0 x (hJV hx), hc0, neg_zero],
        havg.trans (by rw [← add_mul, ← ENNReal.add_div, ENNReal.add_halves])⟩
    · have hcpos : 0 < cV V := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
      set Vp : Set X := {x ∈ V.1 | d.diff k x = cV V}
      set Vn : Set X := {x ∈ V.1 | d.diff k x = -cV V}
      have hVp_meas : MeasurableSet Vp :=
        (d.filt.measurable k.castSucc V.1 V.2).inter
          ((d.measurable_diff k) (measurableSet_singleton _))
      have hVn_meas : MeasurableSet Vn :=
        (d.filt.measurable k.castSucc V.1 V.2).inter
          ((d.measurable_diff k) (measurableSet_singleton _))
      have hV_disj : Disjoint Vp Vn :=
        Set.disjoint_left.mpr (fun _ h1 h2 ↦ by linarith [h1.2, h2.2])
      have hV_union : Vp ∪ Vn = V.1 := by
        ext x; simp only [Set.mem_union, Vp, Vn, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
          (eq_or_eq_neg_of_abs_eq (hcV_abs V x hx)).imp (And.intro hx) (And.intro hx)⟩
      have hμ_eq : μ Vp = μ Vn := by
        have h0 := d.integral_zero k V.1 V.2
        rw [← hV_union, setIntegral_union hV_disj hVn_meas (d.integrable k).integrableOn
            (d.integrable k).integrableOn,
          setIntegral_congr_fun hVp_meas (g := fun _ ↦ cV V) (fun x hx ↦ hx.2),
          setIntegral_congr_fun hVn_meas (g := fun _ ↦ -cV V) (fun x hx ↦ hx.2),
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
          Measure.real_def, Measure.real_def] at h0
        have hmul : ((μ Vp).toReal - (μ Vn).toReal) * cV V = 0 := by linarith
        have htr : (μ Vp).toReal = (μ Vn).toReal := by
          linarith [(mul_eq_zero.mp hmul).resolve_right hcpos.ne']
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ Vp) (measure_ne_top μ Vn)).mp htr
      have hμVp : μ Vp = μ V.1 / 2 := by
        have hadd : μ Vp + μ Vp = μ V.1 := by
          calc μ Vp + μ Vp = μ Vp + μ Vn := by rw [hμ_eq]
            _ = μ V.1 := by rw [← measure_union hV_disj hVn_meas, hV_union]
        rw [← hadd, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
      have hμVn : μ Vn = μ V.1 / 2 := hμ_eq.symm.trans hμVp
      have hcov : ∀ c : ℝ,
          ⋃₀ {J ∈ d.filt.atoms k.succ | J ⊆ {x ∈ V.1 | d.diff k x = c}} =
            {x ∈ V.1 | d.diff k x = c} := fun c ↦ by
        ext x; constructor
        · rintro ⟨J, ⟨_, hJ⟩, hxJ⟩; exact hJ hxJ
        · intro hx
          refine Set.mem_sUnion.mpr ⟨d.filt.atomAt k.succ x, ⟨d.filt.atomAt_mem k.succ x, ?_⟩,
            d.filt.mem_atomAt k.succ x⟩
          have hsubV : d.filt.atomAt k.succ x ⊆ V.1 := by
            have := d.filt.atomAt_succ_subset k x
            rwa [d.filt.atomAt_eq_of_mem k.castSucc V.2 hx.1] at this
          rcases d.const_on_atom k _ (d.filt.atomAt_mem k.succ x) with ⟨a, ha⟩
          exact fun y hy ↦ ⟨hsubV hy, by rw [ha y hy, ← ha x (d.filt.mem_atomAt k.succ x), hx.2]⟩
      have hpick : ∀ c : ℝ, 0 < μ {x ∈ V.1 | d.diff k x = c} →
          ∃ J ∈ d.filt.atoms k.succ, J ⊆ {x ∈ V.1 | d.diff k x = c} ∧ 0 < μ J ∧
            ∫⁻ x in {x ∈ V.1 | d.diff k x = c}, g x ∂μ ≤
              (μ {x ∈ V.1 | d.diff k x = c} / μ J) * ∫⁻ x in J, g x ∂μ := fun c hcpos' ↦ by
        rcases exists_atom_avg_ge hcpos' (measure_ne_top μ _)
          {J ∈ d.filt.atoms k.succ | J ⊆ {x ∈ V.1 | d.diff k x = c}}
          ((d.filt.countable k.succ).mono fun _ h ↦ h.1)
          (fun J hJ ↦ d.filt.measurable k.succ J hJ.1)
          ((d.filt.pairwiseDisjoint k.succ).subset fun _ h ↦ h.1) (hcov c)
          (ne_top_of_le_ne_top hg_fin (setLIntegral_le_lintegral _ g)) with
          ⟨J, ⟨hJ, hJSub⟩, hJPos, havg⟩
        exact ⟨J, hJ, hJSub, hJPos, havg⟩
      rcases hpick (cV V) (hμVp ▸ ENNReal.div_pos hV_pos.ne' (by norm_num)) with
        ⟨Jp, hJp, hJpSub, hJpPos, havgP⟩
      rcases hpick (-cV V) (hμVn ▸ ENNReal.div_pos hV_pos.ne' (by norm_num)) with
        ⟨Jn, hJn, hJnSub, hJnPos, havgN⟩
      refine ⟨Jp, Jn, hJp, hJn, hJpSub.trans (fun _ h ↦ h.1), hJnSub.trans (fun _ h ↦ h.1),
        hJpPos, hJnPos, fun x hx ↦ (hJpSub hx).2, fun x hx ↦ (hJnSub hx).2, ?_⟩
      calc ∫⁻ x in V.1, g x ∂μ
          = ∫⁻ x in Vp, g x ∂μ + ∫⁻ x in Vn, g x ∂μ := by
            rw [← hV_union, lintegral_union hVn_meas hV_disj]
        _ ≤ ((μ V.1 / 2) / μ Jp) * ∫⁻ x in Jp, g x ∂μ +
            ((μ V.1 / 2) / μ Jn) * ∫⁻ x in Jn, g x ∂μ :=
            add_le_add (by rwa [hμVp] at havgP) (by rwa [hμVn] at havgN)
  let J_choice : D → Bool → Set X := fun V b ↦
    if b then (hchoice V).choose else (hchoice V).choose_spec.choose
  have hJ_mem : ∀ V b, J_choice V b ∈ d.filt.atoms k.succ := fun V ↦
    Bool.rec (hchoice V).choose_spec.choose_spec.2.1 (hchoice V).choose_spec.choose_spec.1
  have hJ_sub : ∀ V b, J_choice V b ⊆ V.1 := fun V ↦
    Bool.rec (hchoice V).choose_spec.choose_spec.2.2.2.1 (hchoice V).choose_spec.choose_spec.2.2.1
  have hJ_pos : ∀ V b, 0 < μ (J_choice V b) := fun V ↦
    Bool.rec (hchoice V).choose_spec.choose_spec.2.2.2.2.2.1
      (hchoice V).choose_spec.choose_spec.2.2.2.2.1
  have hJ_meas : ∀ V b, MeasurableSet (J_choice V b) := fun V b ↦
    d.filt.measurable k.succ _ (hJ_mem V b)
  have hJ_val_true : ∀ V, ∀ x ∈ J_choice V true, d.diff k x = cV V := fun V ↦
    (hchoice V).choose_spec.choose_spec.2.2.2.2.2.2.1
  have hJ_val_false : ∀ V, ∀ x ∈ J_choice V false, d.diff k x = -cV V := fun V ↦
    (hchoice V).choose_spec.choose_spec.2.2.2.2.2.2.2.1
  have hJ_avg : ∀ V : D, ∫⁻ x in V.1, g x ∂μ ≤
      ((μ V.1 / 2) / μ (J_choice V true)) * ∫⁻ x in J_choice V true, g x ∂μ +
      ((μ V.1 / 2) / μ (J_choice V false)) * ∫⁻ x in J_choice V false, g x ∂μ := fun V ↦
    (hchoice V).choose_spec.choose_spec.2.2.2.2.2.2.2.2
  let Idx : Type u := D × ULift.{u} Bool
  have hIdx_cnt : Countable Idx := inferInstance
  let Fiber : Idx → Type u := fun q ↦ {x : X // x ∈ J_choice q.1 q.2.down}
  let X₂ : Type u := Σ q : Idx, Fiber q
  let w : Idx → ℝ≥0∞ := fun q ↦ (μ q.1.1 / 2) / μ (J_choice q.1 q.2.down)
  let ν : ∀ q : Idx, Measure (Fiber q) := fun q ↦ μ.comap Subtype.val
  let μ₂ : Measure X₂ := Measure.sum (fun q : Idx ↦ w q • ((ν q).map (Sigma.mk q)))
  have hsig_emb : ∀ q : Idx, MeasurableEmbedding (Sigma.mk q : Fiber q → X₂) := fun q ↦
    ⟨sigma_mk_injective, fun _ hs ↦ measurableSet_sigma_iff.mp hs q, fun s hs ↦
      measurableSet_sigma_iff.mpr fun q' ↦ by
        by_cases h : q' = q
        · subst h; simpa [Set.preimage_image_eq _ sigma_mk_injective] using hs
        · rw [show Sigma.mk q' ⁻¹' (Sigma.mk q '' s) = ∅ by
            ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, _, heq⟩; exact h (congrArg Sigma.fst heq).symm]
          exact MeasurableSet.empty⟩
  have hsub_emb : ∀ q : Idx, MeasurableEmbedding (Subtype.val : Fiber q → X) := fun q ↦
    MeasurableEmbedding.subtype_coe (hJ_meas q.1 q.2.down)
  have hν_apply : ∀ (q : Idx) {s : Set (Fiber q)}, MeasurableSet s →
      ν q s = μ (Subtype.val '' s) := fun q _ hs ↦
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ (hsub_emb q).measurableSet_image.mpr ht) μ hs
  have hν_preimage : ∀ (q : Idx) {I : Set X}, MeasurableSet I → I ⊆ J_choice q.1 q.2.down →
      ν q (Subtype.val ⁻¹' I) = μ I := fun q I hI hIJ ↦ by
    rw [hν_apply q (hI.preimage measurable_subtype_coe), Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr hIJ]
  have hν_map_val : ∀ q : Idx, (ν q).map (Subtype.val : Fiber q → X) =
      μ.restrict (J_choice q.1 q.2.down) := fun q ↦ by
    ext s hs; rw [Measure.map_apply measurable_subtype_coe hs, Measure.restrict_apply hs,
      hν_apply q (hs.preimage measurable_subtype_coe), Subtype.image_preimage_coe, Set.inter_comm]
  have hslice_meas : ∀ (q : Idx) {I : Set X}, MeasurableSet I →
      MeasurableSet {z : X₂ | z.1 = q ∧ z.2.1 ∈ I} := fun q I hI ↦ by
    rw [show {z : X₂ | z.1 = q ∧ z.2.1 ∈ I} =
        {z : X₂ | ∃ h : z.1 = q, h ▸ z.2 ∈ (Subtype.val ⁻¹' I : Set (Fiber q))} by
      ext ⟨q', y⟩; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨h, hy⟩ ↦ by subst h; exact ⟨rfl, hy⟩, fun ⟨h, hy⟩ ↦ by subst h; exact ⟨rfl, hy⟩⟩]
    exact measurableSet_sigma_slice q (hI.preimage measurable_subtype_coe)
  have hμ₂_block : ∀ q : Idx, μ₂ {z : X₂ | z.1 = q} = μ q.1.1 / 2 := fun q ↦ by
    have hm : MeasurableSet {z : X₂ | z.1 = q} := measurableSet_sigma_fst (fun q' : Idx ↦ q' = q)
    rw [Measure.sum_apply _ hm, tsum_eq_single q]
    · simp only [smul_apply, smul_eq_mul, Measure.map_apply (hsig_emb q).measurable hm]
      rw [show Sigma.mk q ⁻¹' {z : X₂ | z.1 = q} = Subtype.val ⁻¹' J_choice q.1 q.2.down by
          ext y; exact ⟨fun _ ↦ y.2, fun _ ↦ rfl⟩,
        hν_preimage q (hJ_meas q.1 q.2.down) Subset.rfl,
        ENNReal.div_mul_cancel (hJ_pos q.1 q.2.down).ne' (measure_ne_top μ _)]
    · intro q' hne
      simp only [smul_apply, smul_eq_mul, Measure.map_apply (hsig_emb q').measurable hm]
      rw [show Sigma.mk q' ⁻¹' {z : X₂ | z.1 = q} = ∅ by ext y; exact ⟨fun h ↦ hne h, False.elim⟩,
        measure_empty, mul_zero]
  have hμ₂_above : ∀ {j : Fin (n + 1)} (_ : j.1 ≤ k.1) {A : Set X} (_ : A ∈ d.filt.atoms j),
      μ₂ {z : X₂ | z.1.1.1 ⊆ A} = μ A := by
    classical
    intro j hjk A hA
    have hm : MeasurableSet {z : X₂ | z.1.1.1 ⊆ A} :=
      measurableSet_sigma_fst (fun q : Idx ↦ q.1.1 ⊆ A)
    rw [Measure.sum_apply _ hm]
    have hterm : ∀ q : Idx, (w q • ((ν q).map (Sigma.mk q))) {z : X₂ | z.1.1.1 ⊆ A} =
        if q.1.1 ⊆ A then μ q.1.1 / 2 else 0 := fun q ↦ by
      simp only [smul_apply, smul_eq_mul, Measure.map_apply (hsig_emb q).measurable hm]
      by_cases h : q.1.1 ⊆ A
      · rw [show Sigma.mk q ⁻¹' {z : X₂ | z.1.1.1 ⊆ A} = Subtype.val ⁻¹' J_choice q.1 q.2.down by
            ext y; exact ⟨fun _ ↦ y.2, fun _ ↦ h⟩,
          hν_preimage q (hJ_meas q.1 q.2.down) Subset.rfl,
          ENNReal.div_mul_cancel (hJ_pos q.1 q.2.down).ne' (measure_ne_top μ _),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      · rw [show Sigma.mk q ⁻¹' {z : X₂ | z.1.1.1 ⊆ A} = ∅ by
            ext y; exact ⟨fun hc ↦ h hc, False.elim⟩,
          measure_empty, mul_zero, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
    simp_rw [hterm]
    rw [tsum_prod']
    simp_rw [tsum_ulift_bool]
    have hinner : ∀ V : D, (if V.1 ⊆ A then μ V.1 / 2 else 0) +
        (if V.1 ⊆ A then μ V.1 / 2 else 0) = if V.1 ⊆ A then μ V.1 else 0 := fun V ↦ by
      split_ifs <;> simp [ENNReal.add_halves]
    simp_rw [hinner]
    have hD_iU : A = ⋃ V : D, if V.1 ⊆ A then V.1 else ∅ := calc
      A = ⋃₀ {B ∈ d.filt.atoms k.castSucc | B ⊆ A} :=
        d.filt.atom_eq_sUnion_subatoms (show j ≤ k.castSucc from hjk) hA
      _ = ⋃ V : D, if V.1 ⊆ A then V.1 else ∅ := by
        ext x; simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun ⟨V, ⟨hV, hVA⟩, hx⟩ ↦ ⟨⟨V, hV⟩, by simpa [hVA] using hx⟩, fun ⟨V, hx⟩ ↦ by
          split_ifs at hx with hVA <;> first | exact ⟨V.1, ⟨V.2, hVA⟩, hx⟩ | exact False.elim hx⟩
    have hD_term : ∀ V : D, (if V.1 ⊆ A then μ V.1 else 0) = μ (if V.1 ⊆ A then V.1 else ∅) :=
      fun V ↦ by split_ifs <;> simp
    rw [tsum_congr hD_term, ← measure_iUnion (fun V₁ V₂ hne ↦ by
        dsimp only [Function.onFun]; split_ifs
        · exact d.filt.pairwiseDisjoint _ V₁.2 V₂.2 (Subtype.coe_ne_coe.mpr hne)
        all_goals simp)
      (fun V ↦ by split_ifs <;> first | exact d.filt.measurable _ V.1 V.2 | exact .empty), ← hD_iU]
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    rw [show (Set.univ : Set X₂) = {z : X₂ | z.1.1.1 ⊆ Set.univ} by ext; simp,
      hμ₂_above (Nat.zero_le k.1) (by rw [d.filt.atoms_zero]; exact Set.mem_singleton _),
      measure_univ]⟩
  have hμ₂_null : ∀ s : Set X, μ s = 0 → μ₂ ((fun z : X₂ ↦ z.2.1) ⁻¹' s) = 0 := by
    intro s hs; rcases exists_measurable_superset_of_null hs with ⟨t, hst, ht_meas, hμt⟩
    have hm : MeasurableSet ((fun z : X₂ ↦ z.2.1) ⁻¹' t) :=
      measurableSet_sigma_iff.mpr (fun _ ↦ ht_meas.preimage measurable_subtype_coe)
    refine measure_mono_null (Set.preimage_mono hst) ?_
    rw [Measure.sum_apply _ hm, tsum_eq_zero_iff]; intro q
    simp only [smul_apply, smul_eq_mul, Measure.map_apply (hsig_emb q).measurable hm]
    rw [show Sigma.mk q ⁻¹' ((fun z : X₂ ↦ z.2.1) ⁻¹' t) = Subtype.val ⁻¹' t from rfl,
      hν_apply q (ht_meas.preimage measurable_subtype_coe), Subtype.image_preimage_coe,
      measure_mono_null Set.inter_subset_right hμt, mul_zero]
  have hμ₂_setInt_slice : ∀ (q : Idx) {I : Set X}, MeasurableSet I → I ⊆ J_choice q.1 q.2.down →
      ∀ f : X → ℝ, ∫ z in {z : X₂ | z.1 = q ∧ z.2.1 ∈ I}, f z.2.1 ∂μ₂ =
        (w q).toReal * ∫ x in I, f x ∂μ := by
    intro q I hI hIJ f
    set T : Set X₂ := {z : X₂ | z.1 = q ∧ z.2.1 ∈ I}
    have hT_meas : MeasurableSet T := hslice_meas q hI
    have hrest : μ₂.restrict T = (w q • ((ν q).map (Sigma.mk q))).restrict T := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
        Measure.sum_apply _ (hs.inter hT_meas), tsum_eq_single q]
      intro q' hne
      simp only [smul_apply, smul_eq_mul,
        Measure.map_apply (hsig_emb q').measurable (hs.inter hT_meas)]
      rw [show Sigma.mk q' ⁻¹' (s ∩ T) = ∅ by ext y; exact ⟨fun h ↦ hne h.2.1, False.elim⟩,
        measure_empty, mul_zero]
    rw [hrest, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
    congr 1
    rw [← integral_indicator hT_meas, (hsig_emb q).integral_map,
      show (fun y : Fiber q ↦ T.indicator (fun z : X₂ ↦ f z.2.1) ⟨q, y⟩) =
        fun y : Fiber q ↦ I.indicator f y.1 by ext y; by_cases hy : y.1 ∈ I <;> simp [T, hy],
      ← (hsub_emb q).integral_map, hν_map_val q, integral_indicator hI,
      Measure.restrict_restrict hI, Set.inter_eq_left.mpr hIJ]
  have hblock_split : ∀ V : D,
      {z : X₂ | z.1.1.1 ⊆ V.1} =
        {z : X₂ | z.1 = (V, ULift.up true)} ∪ {z : X₂ | z.1 = (V, ULift.up false)} ∧
      Disjoint {z : X₂ | z.1 = (V, ULift.up true)}
        {z : X₂ | z.1 = (V, ULift.up false)} := fun V ↦ by
    refine ⟨?_, Set.disjoint_left.mpr (fun z (h1 : z.1 = _) (h2 : z.1 = _) ↦
      Bool.noConfusion (congrArg (fun p : Idx ↦ p.2.down) (h1.symm.trans h2)))⟩
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
    · intro hsub
      have hVeq : z.1.1 = V := by
        apply Subtype.ext; by_contra hne
        rcases d.filt.nonempty k.castSucc z.1.1.1 z.1.1.2 with ⟨x, hx⟩
        exact Set.disjoint_left.mp (d.filt.pairwiseDisjoint k.castSucc z.1.1.2 V.2 hne) hx (hsub hx)
      cases hb : z.1.2.down
      · exact Or.inr (Prod.ext hVeq (ULift.ext hb))
      · exact Or.inl (Prod.ext hVeq (ULift.ext hb))
    · rintro (h | h) <;> rw [h]
  let atoms₂ : Fin (n + 1) → Set (Set X₂) := fun j ↦
    if j.1 ≤ k.1 then {S | ∃ A ∈ d.filt.atoms j, S = {z : X₂ | z.1.1.1 ⊆ A}}
    else {S | ∃ (q : Idx) (I : Set X), I ∈ d.filt.atoms j ∧ I ⊆ J_choice q.1 q.2.down ∧
      S = {z : X₂ | z.1 = q ∧ z.2.1 ∈ I}}
  have hatom_sub_of_le : ∀ {j : Fin (n + 1)}, j.1 ≤ k.1 → ∀ z : X₂,
      z.1.1.1 ⊆ d.filt.atomAt j z.2.1 := fun {j} hjk z ↦ by
    have h1 := d.filt.atomAt_mono (show j ≤ k.castSucc from hjk) z.2.1
    rwa [d.filt.atomAt_eq_of_mem k.castSucc z.1.1.2 (hJ_sub z.1.1 z.1.2.down z.2.2)] at h1
  let F₂ : DiscretePartitionFiltration μ₂ n :=
    { atoms := atoms₂
      atoms_zero := by
        ext S; simp only [atoms₂, Fin.val_zero, Nat.zero_le, ↓reduceIte, Set.mem_ofPred_eq,
          d.filt.atoms_zero, Set.mem_singleton_iff, exists_eq_left]; simp [Set.subset_univ]
      countable := fun j ↦ by
        simp only [atoms₂]; split_ifs
        · rw [show {S : Set X₂ | ∃ A ∈ d.filt.atoms j, S = {z : X₂ | z.1.1.1 ⊆ A}} =
            (fun A ↦ {z : X₂ | z.1.1.1 ⊆ A}) '' d.filt.atoms j by ext; simp [eq_comm]]
          exact (d.filt.countable j).image _
        · have : Countable (Idx × ↥(d.filt.atoms j)) :=
            @instCountableProd _ _ hIdx_cnt (d.filt.countable j).to_subtype
          refine (Set.countable_range (fun p : Idx × ↥(d.filt.atoms j) ↦
            {z : X₂ | z.1 = p.1 ∧ z.2.1 ∈ p.2.1})).mono ?_
          rintro S ⟨q, I, hI, _, rfl⟩; exact ⟨(q, ⟨I, hI⟩), rfl⟩
      nonempty := fun j S hS ↦ by
        simp only [atoms₂] at hS; split_ifs at hS with hjk
        · rcases hS with ⟨A, hA, rfl⟩; rcases d.filt.nonempty j A hA with ⟨x, hx⟩
          set V : D := ⟨d.filt.atomAt k.castSucc x, d.filt.atomAt_mem k.castSucc x⟩
          have hVA : V.1 ⊆ A := by
            have h1 := d.filt.atomAt_mono (show j ≤ k.castSucc from hjk) x
            rwa [d.filt.atomAt_eq_of_mem j hA hx] at h1
          rcases d.filt.nonempty k.succ _ (hJ_mem V true) with ⟨y, hy⟩
          exact ⟨⟨(V, ULift.up true), ⟨y, hy⟩⟩, hVA⟩
        · rcases hS with ⟨q, I, hI, hIJ, rfl⟩; rcases d.filt.nonempty j I hI with ⟨y, hy⟩
          exact ⟨⟨q, ⟨y, hIJ hy⟩⟩, rfl, hy⟩
      measurable := fun j S hS ↦ by
        simp only [atoms₂] at hS; split_ifs at hS
        · rcases hS with ⟨A, _, rfl⟩; exact measurableSet_sigma_fst (fun q : Idx ↦ q.1.1 ⊆ A)
        · rcases hS with ⟨q, I, hI, _, rfl⟩; exact hslice_meas q (d.filt.measurable j I hI)
      pairwiseDisjoint := fun j S₁ h₁ S₂ h₂ hne ↦ by
        simp only [atoms₂] at h₁ h₂; split_ifs at h₁ h₂
        · rcases h₁ with ⟨A₁, hA₁, rfl⟩; rcases h₂ with ⟨A₂, hA₂, rfl⟩
          exact Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦
            Set.disjoint_left.mp (d.filt.pairwiseDisjoint j hA₁ hA₂ (fun h ↦ hne (by rw [h])))
              (hz₁ (hJ_sub z.1.1 z.1.2.down z.2.2)) (hz₂ (hJ_sub z.1.1 z.1.2.down z.2.2)))
        · rcases h₁ with ⟨q₁, I₁, hI₁, _, rfl⟩; rcases h₂ with ⟨q₂, I₂, hI₂, _, rfl⟩
          refine Set.disjoint_left.mpr (fun z ⟨hq₁, hx₁⟩ ⟨hq₂, hx₂⟩ ↦ ?_)
          have hq : q₁ = q₂ := hq₁.symm.trans hq₂; subst hq
          exact Set.disjoint_left.mp (d.filt.pairwiseDisjoint j hI₁ hI₂ (fun h ↦ hne (by rw [h])))
            hx₁ hx₂
      sUnion_eq_univ := fun j ↦ by
        ext z; simp only [Set.mem_sUnion, Set.mem_univ, iff_true, atoms₂]
        split_ifs with hjk
        · exact ⟨{w : X₂ | w.1.1.1 ⊆ d.filt.atomAt j z.2.1},
            ⟨d.filt.atomAt j z.2.1, d.filt.atomAt_mem j z.2.1, rfl⟩, hatom_sub_of_le hjk z⟩
        · have hsub : d.filt.atomAt j z.2.1 ⊆ J_choice z.1.1 z.1.2.down := by
            have h1 := d.filt.atomAt_mono (show k.succ ≤ j from by change k.1 + 1 ≤ j.1; omega)
              z.2.1
            rwa [d.filt.atomAt_eq_of_mem k.succ (hJ_mem z.1.1 z.1.2.down) z.2.2] at h1
          exact ⟨{w : X₂ | w.1 = z.1 ∧ w.2.1 ∈ d.filt.atomAt j z.2.1},
            ⟨z.1, d.filt.atomAt j z.2.1, d.filt.atomAt_mem j z.2.1, hsub, rfl⟩,
            rfl, d.filt.mem_atomAt j z.2.1⟩
      refines := fun m B hB ↦ by
        simp only [atoms₂] at hB ⊢
        by_cases hm1 : m.1 + 1 ≤ k.1
        · simp only [Fin.val_succ, Fin.val_castSucc, hm1, show m.1 ≤ k.1 by omega, ↓reduceIte]
            at hB ⊢
          rcases hB with ⟨A, hA, rfl⟩; rcases d.filt.refines m A hA with ⟨V, hV, hAV⟩
          exact ⟨{z : X₂ | z.1.1.1 ⊆ V}, ⟨V, hV, rfl⟩, fun z hz ↦ hz.trans hAV⟩
        · by_cases hm0 : m.1 ≤ k.1
          · simp only [Fin.val_succ, Fin.val_castSucc, hm1, hm0, ↓reduceIte] at hB ⊢
            have hmk : m = k := Fin.ext (by omega); subst hmk
            rcases hB with ⟨q, I, _, _, rfl⟩
            exact ⟨{z : X₂ | z.1.1.1 ⊆ q.1.1}, ⟨q.1.1, q.1.2, rfl⟩,
              fun z ⟨hq, _⟩ ↦ by change z.1.1.1 ⊆ q.1.1; rw [hq]⟩
          · simp only [Fin.val_succ, Fin.val_castSucc, hm1, hm0, ↓reduceIte] at hB ⊢
            rcases hB with ⟨q, I, hI, hIJ, rfl⟩
            rcases d.filt.refines m I hI with ⟨I', hI', hII'⟩
            rcases d.filt.nonempty m.succ I hI with ⟨x, hxI⟩
            have hI'J : I' ⊆ J_choice q.1 q.2.down := by
              have h1 := d.filt.atomAt_mono (show k.succ ≤ m.castSucc from by
                change k.1 + 1 ≤ m.1; omega) x
              rwa [d.filt.atomAt_eq_of_mem m.castSucc hI' (hII' hxI),
                d.filt.atomAt_eq_of_mem k.succ (hJ_mem q.1 q.2.down) (hIJ hxI)] at h1
            exact ⟨{z : X₂ | z.1 = q ∧ z.2.1 ∈ I'}, ⟨q, I', hI', hI'J, rfl⟩,
              fun z ⟨hq, hx⟩ ↦ ⟨hq, hII' hx⟩⟩ }
  have hF₂_dyad : F₂.IsKDyadic (k.1 + 1) := by
    rw [F₂.isKDyadic_iff]; intro j hjk W hW
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | heq
    · simp only [F₂, atoms₂, Fin.val_castSucc, Nat.le_of_lt hlt, ↓reduceIte,
        Set.mem_ofPred_eq] at hW
      rcases hW with ⟨A, hA, rfl⟩
      rcases (d.filt.isKDyadic_iff k.1).mp hd_dyad j hlt A hA with
        ⟨A₁, A₂, hA₁, hA₂, hdisj, hunion, hμA₁, hμA₂⟩
      have hmem : ∀ B ∈ d.filt.atoms j.succ, {z : X₂ | z.1.1.1 ⊆ B} ∈ F₂.atoms j.succ :=
        fun B hB ↦ by
          simp only [F₂, atoms₂, Fin.val_succ, Nat.succ_le_of_lt hlt, ↓reduceIte]
          exact ⟨B, hB, rfl⟩
      refine ⟨{z : X₂ | z.1.1.1 ⊆ A₁}, {z : X₂ | z.1.1.1 ⊆ A₂}, hmem A₁ hA₁, hmem A₂ hA₂,
        Set.disjoint_left.mpr (fun z hz₁ hz₂ ↦ Set.disjoint_left.mp hdisj
          (hz₁ (hJ_sub z.1.1 z.1.2.down z.2.2)) (hz₂ (hJ_sub z.1.1 z.1.2.down z.2.2))), ?_,
        by rw [hμ₂_above (Nat.succ_le_of_lt hlt) hA₁, hμ₂_above (Nat.le_of_lt hlt) hA, hμA₁],
        by rw [hμ₂_above (Nat.succ_le_of_lt hlt) hA₂, hμ₂_above (Nat.le_of_lt hlt) hA, hμA₂]⟩
      ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
      · rintro (h1 | h2)
        · exact h1.trans (hunion ▸ Set.subset_union_left)
        · exact h2.trans (hunion ▸ Set.subset_union_right)
      · intro hzA
        have hsub := hatom_sub_of_le (j := j.succ) (Nat.succ_le_of_lt hlt) z
        rcases (show z.2.1 ∈ A₁ ∪ A₂ from hunion.symm ▸ hzA (hJ_sub z.1.1 z.1.2.down z.2.2)) with
          hx₁ | hx₂
        · exact Or.inl (by rwa [d.filt.atomAt_eq_of_mem j.succ hA₁ hx₁] at hsub)
        · exact Or.inr (by rwa [d.filt.atomAt_eq_of_mem j.succ hA₂ hx₂] at hsub)
    · have hjk_eq : j = k := Fin.ext heq; subst hjk_eq
      simp only [F₂, atoms₂, Fin.val_castSucc, le_rfl, ↓reduceIte, Set.mem_ofPred_eq] at hW
      rcases hW with ⟨V, hV, rfl⟩; set Vt : D := ⟨V, hV⟩
      have hmem : ∀ b : Bool, {z : X₂ | z.1 = (Vt, ULift.up b)} ∈ F₂.atoms j.succ := fun b ↦ by
        simp only [F₂, atoms₂, Fin.val_succ, show ¬ (j.1 + 1 ≤ j.1) by omega, ↓reduceIte]
        exact ⟨(Vt, ULift.up b), J_choice Vt b, hJ_mem Vt b, Subset.rfl, by
          ext ⟨q, ⟨x, hx⟩⟩; exact ⟨fun h ↦ ⟨h, by dsimp at h; subst h; exact hx⟩, And.left⟩⟩
      exact ⟨_, _, hmem true, hmem false, (hblock_split Vt).2, (hblock_split Vt).1.symm,
        by rw [hμ₂_block (Vt, ULift.up true), hμ₂_above le_rfl hV],
        by rw [hμ₂_block (Vt, ULift.up false), hμ₂_above le_rfl hV]⟩
  have hdiff₂_meas : ∀ j : Fin n, Measurable (fun z : X₂ ↦ d.diff j z.2.1) := fun j _ hs ↦
    measurableSet_sigma_iff.mpr (fun _ ↦ (d.measurable_diff j hs).preimage measurable_subtype_coe)
  have hdiff₂_int : ∀ j : Fin n, Integrable (fun z : X₂ ↦ d.diff j z.2.1) μ₂ := fun j ↦
    Integrable.of_bound (hdiff₂_meas j).aestronglyMeasurable d.squareFnSup
      (hμ₂_null _ (d.abs_diff_le_squareFnSup_ae hd_fin j))
  let d₂ : DiscreteMDSystem μ₂ n :=
    { filt := F₂, diff := fun j z ↦ d.diff j z.2.1, integrable := hdiff₂_int
      const_on_atom := fun j B hB ↦ by
        simp only [F₂, atoms₂] at hB; split_ifs at hB
        · rcases hB with ⟨A, hA, rfl⟩; rcases d.const_on_atom j A hA with ⟨c, hc⟩
          exact ⟨c, fun z hz ↦ hc z.2.1 (hz (hJ_sub z.1.1 z.1.2.down z.2.2))⟩
        · rcases hB with ⟨_, I, hI, _, rfl⟩; rcases d.const_on_atom j I hI with ⟨c, hc⟩
          exact ⟨c, fun z hz ↦ hc z.2.1 hz.2⟩
      integral_zero := fun j W hW ↦ by
        rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
        · simp only [F₂, atoms₂, Fin.val_castSucc, Nat.le_of_lt hlt, ↓reduceIte,
            Set.mem_ofPred_eq] at hW
          rcases hW with ⟨A, hA, rfl⟩; set Sub := {V : D // V.1 ⊆ A}
          have : Countable Sub := inferInstance
          have hW_iU : {z : X₂ | z.1.1.1 ⊆ A} = ⋃ V : Sub, {z : X₂ | z.1.1 = V.1} := by
            ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
            exact ⟨fun h ↦ ⟨⟨z.1.1, h⟩, rfl⟩, fun ⟨V, hV⟩ ↦ hV ▸ V.2⟩
          rw [hW_iU, integral_iUnion
            (fun V : Sub ↦ measurableSet_sigma_fst (fun q : Idx ↦ q.1 = V.1))
            (fun V₁ V₂ hne ↦ Set.disjoint_left.mpr (fun z (h1 : z.1.1 = V₁.1) (h2 : z.1.1 = V₂.1) ↦
              hne (Subtype.ext (h1.symm.trans h2)))) (hdiff₂_int j).integrableOn]
          have hV_term : ∀ V : Sub, ∫ z in {z : X₂ | z.1.1 = V.1}, d.diff j z.2.1 ∂μ₂ =
              ∫ x in V.1.1, d.diff j x ∂μ := fun V ↦ by
            rcases d.filt.nonempty k.castSucc V.1.1 V.1.2 with ⟨x₀, hx₀⟩
            have hsub : V.1.1 ⊆ d.filt.atomAt j.succ x₀ := by
              have h1 := d.filt.atomAt_mono (show j.succ ≤ k.castSucc from Nat.succ_le_of_lt hlt) x₀
              rwa [d.filt.atomAt_eq_of_mem k.castSucc V.1.2 hx₀] at h1
            rcases d.const_on_atom j _ (d.filt.atomAt_mem j.succ x₀) with ⟨c, hc⟩
            have hconstV : ∀ x ∈ V.1.1, d.diff j x = c := fun x hx ↦ hc x (hsub hx)
            have hVeq : {z : X₂ | z.1.1 = V.1} = {z : X₂ | z.1.1.1 ⊆ V.1.1} := by
              ext z; simp only [Set.mem_ofPred_eq]
              exact ⟨fun h ↦ by rw [h], fun hs ↦ Subtype.ext (by
                by_contra hne; rcases d.filt.nonempty k.castSucc z.1.1.1 z.1.1.2 with ⟨x, hx⟩
                exact Set.disjoint_left.mp (d.filt.pairwiseDisjoint k.castSucc z.1.1.2 V.1.2 hne)
                  hx (hs hx))⟩
            rw [setIntegral_congr_fun (measurableSet_sigma_fst (fun q : Idx ↦ q.1 = V.1))
                (g := fun _ ↦ c) (fun z hz ↦ hconstV z.2.1 (hz ▸ hJ_sub z.1.1 z.1.2.down z.2.2)),
              setIntegral_congr_fun (d.filt.measurable k.castSucc V.1.1 V.1.2)
                (g := fun _ ↦ c) hconstV,
              setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
              Measure.real_def, Measure.real_def, hVeq, hμ₂_above le_rfl V.1.2]
          rw [tsum_congr hV_term]
          have hA_iU : A = ⋃ V : Sub, V.1.1 := calc
            A = ⋃₀ {B ∈ d.filt.atoms k.castSucc | B ⊆ A} :=
              d.filt.atom_eq_sUnion_subatoms (show j.castSucc ≤ k.castSucc from hlt.le) hA
            _ = ⋃ V : Sub, V.1.1 := by
              ext x; simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq]
              exact ⟨fun ⟨V, ⟨hV, hVA⟩, hx⟩ ↦ ⟨⟨⟨V, hV⟩, hVA⟩, hx⟩,
                fun ⟨V, hx⟩ ↦ ⟨V.1.1, ⟨V.1.2, V.2⟩, hx⟩⟩
          rw [← integral_iUnion (s := fun V : Sub ↦ V.1.1)
            (fun V ↦ d.filt.measurable _ V.1.1 V.1.2) (fun V₁ V₂ hne ↦ d.filt.pairwiseDisjoint _
              V₁.1.2 V₂.1.2 (fun h ↦ hne (Subtype.ext (Subtype.ext h))))
            (d.integrable j).integrableOn, ← hA_iU, d.integral_zero j A hA]
        · have hjk : j = k := Fin.ext heq; subst hjk
          simp only [F₂, atoms₂, Fin.val_castSucc, le_rfl, ↓reduceIte, Set.mem_ofPred_eq] at hW
          rcases hW with ⟨V, hV, rfl⟩; set Vt : D := ⟨V, hV⟩
          rw [(hblock_split Vt).1, setIntegral_union (hblock_split Vt).2
              (measurableSet_sigma_fst (fun q : Idx ↦ q = (Vt, ULift.up false)))
              (hdiff₂_int j).integrableOn (hdiff₂_int j).integrableOn,
            setIntegral_congr_fun (measurableSet_sigma_fst (fun q : Idx ↦ q = (Vt, ULift.up true)))
              (g := fun _ ↦ cV Vt) (fun z hz ↦ by
                rcases z with ⟨q, ⟨x, hx⟩⟩; change q = _ at hz; subst hz
                exact hJ_val_true Vt x hx),
            setIntegral_congr_fun
              (measurableSet_sigma_fst (fun q : Idx ↦ q = (Vt, ULift.up false)))
              (g := fun _ ↦ -cV Vt) (fun z hz ↦ by
                rcases z with ⟨q, ⟨x, hx⟩⟩; change q = _ at hz; subst hz
                exact hJ_val_false Vt x hx),
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
            Measure.real_def, Measure.real_def, hμ₂_block, hμ₂_block]; ring
        · simp only [F₂, atoms₂, Fin.val_castSucc, not_le.mpr hgt, ↓reduceIte,
            Set.mem_ofPred_eq] at hW
          rcases hW with ⟨q, I, hI, hIJ, rfl⟩
          rw [hμ₂_setInt_slice q (d.filt.measurable j.castSucc I hI) hIJ (d.diff j),
            d.integral_zero j I hI, mul_zero] }
  have heStepMax_le : ∀ (j : Fin n) (z : X₂), d₂.eStepMax j z ≤ d.eStepMax j z.2.1 := by
    intro j z
    set W := d₂.filt.atomAt j.castSucc z; set A := d.filt.atomAt j.castSucc z.2.1
    have hW := d₂.filt.atomAt_mem j.castSucc z; have hA := d.filt.atomAt_mem j.castSucc z.2.1
    have hsub : ∀ z' ∈ W, z'.2.1 ∈ A := fun z' hz' ↦ by
      by_cases hjk : j.1 ≤ k.1
      · have hAm : {w : X₂ | w.1.1.1 ⊆ A} ∈ F₂.atoms j.castSucc := by
          simp only [F₂, atoms₂, Fin.val_castSucc, hjk, ↓reduceIte]; exact ⟨A, hA, rfl⟩
        have hW_eq : W = {w : X₂ | w.1.1.1 ⊆ A} :=
          F₂.atomAt_eq_of_mem j.castSucc hAm (hatom_sub_of_le hjk z)
        rw [hW_eq] at hz'; exact hz' (hJ_sub z'.1.1 z'.1.2.down z'.2.2)
      · have hAJ : A ⊆ J_choice z.1.1 z.1.2.down := by
          have h1 := d.filt.atomAt_mono (show k.succ ≤ j.castSucc from by
            change k.1 + 1 ≤ j.1; omega) z.2.1
          rwa [d.filt.atomAt_eq_of_mem k.succ (hJ_mem z.1.1 z.1.2.down) z.2.2] at h1
        have hAm : {w : X₂ | w.1 = z.1 ∧ w.2.1 ∈ A} ∈ F₂.atoms j.castSucc := by
          simp only [F₂, atoms₂, Fin.val_castSucc, hjk, ↓reduceIte]; exact ⟨z.1, A, hA, hAJ, rfl⟩
        have hW_eq : W = {w : X₂ | w.1 = z.1 ∧ w.2.1 ∈ A} :=
          F₂.atomAt_eq_of_mem j.castSucc hAm ⟨rfl, d.filt.mem_atomAt j.castSucc z.2.1⟩
        rw [hW_eq] at hz'; exact hz'.2
    rw [d₂.eStepMax_eq_of_mem j hW (d₂.filt.mem_atomAt j.castSucc z),
      d.eStepMax_eq_of_mem j hA (d.filt.mem_atomAt j.castSucc z.2.1)]
    refine eLpNorm_top_comp_le (φ := fun w : X₂ ↦ w.2.1) hμ₂_null
      ((d.stronglyMeasurable_diff j).indicator
        (d.filt.measurable j.castSucc A hA)).aestronglyMeasurable
      ((d₂.stronglyMeasurable_diff j).indicator
        (F₂.measurable j.castSucc W hW)).aestronglyMeasurable
      fun w ↦ by
        change ‖W.indicator (d₂.diff j) w‖ₑ ≤ ‖A.indicator (d.diff j) w.2.1‖ₑ
        by_cases hw : w ∈ W
        · simp [Set.indicator_of_mem hw, Set.indicator_of_mem (hsub w hw), d₂]
        · simp [Set.indicator_of_notMem hw]
  have hd₂_sup : d₂.eSquareFnSup ≤ d.eSquareFnSup := by
    rw [d₂.eSquareFnSup_def]; refine essSup_le_of_ae_le _ ?_
    refine measure_mono_null (fun z hz ↦ ?_) (hμ₂_null _
      (show μ {x | ¬ d.eCwwSquareFn x ≤ d.eSquareFnSup} = 0 by
        rw [d.eSquareFnSup_def]; exact ae_le_essSup (f := d.eCwwSquareFn) (μ := μ)))
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
    refine lt_of_le_of_lt' ?_ hz
    rw [d₂.eCwwSquareFn_def, d.eCwwSquareFn_def]
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left' (heStepMax_le j z) 2)
      (by norm_num)
  have hd₂_lp : d.lpNorm p ≤ d₂.lpNorm p := by
    rw [d.lpNorm_def, d₂.lpNorm_def]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (d₂.eLpNorm_sumDiff_le_mul_eSquareFnSup (ne_top_of_le_ne_top hd_fin hd₂_sup) hp0)) ?_
    rw [eLpNorm_ofReal_eq_lintegral d.measurable_sumDiff.aestronglyMeasurable hp0,
      eLpNorm_ofReal_eq_lintegral d₂.measurable_sumDiff.aestronglyMeasurable hp0]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hsum₂ : ∀ z : X₂, d₂.sumDiff z = d.sumDiff z.2.1 := fun z ↦ by
      simp only [DiscreteMDSystem.sumDiff_apply, d₂]
    simp_rw [hsum₂]; change ∫⁻ x, g x ∂μ ≤ ∫⁻ z, g z.2.1 ∂μ₂; rw [lintegral_sum_measure]
    have hq_term : ∀ q : Idx, ∫⁻ z, g z.2.1 ∂(w q • ((ν q).map (Sigma.mk q))) =
        w q * ∫⁻ x in J_choice q.1 q.2.down, g x ∂μ := fun q ↦ by
      rw [lintegral_smul_measure, smul_eq_mul, (hsig_emb q).lintegral_map,
        ← (hsub_emb q).lintegral_map, hν_map_val q]
    rw [tsum_congr hq_term, tsum_prod', ← setLIntegral_univ,
      show Set.univ = ⋃ V : D, V.1 by
        rw [← d.filt.sUnion_eq_univ k.castSucc, Set.sUnion_eq_iUnion],
      lintegral_iUnion (f := g) (s := fun V : D ↦ V.1) (fun V ↦ d.filt.measurable _ V.1 V.2)
        (fun V₁ V₂ hne ↦ d.filt.pairwiseDisjoint _ V₁.2 V₂.2 (Subtype.coe_ne_coe.mpr hne))]
    refine tsum_le_tsum fun V ↦ by rw [tsum_ulift_bool]; exact hJ_avg V
  exact ⟨X₂, inferInstance, μ₂, hμ₂_prob, d₂, hF₂_dyad, hd₂_sup, hd₂_lp⟩

/-! ### Main Theorems of Section 2 (Dyadic Reduction) -/

private lemma A_const_prop_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    {P₁ P₂ : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X}, DiscreteMDSystem μ n → Prop}
    (hstep : ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
      (d : DiscreteMDSystem μ n), P₁ d → d.Nontrivial →
      ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
        (d' : DiscreteMDSystem ν n), P₂ d' ∧ d'.Nontrivial ∧ d.ratio p ≤ d'.ratio p) :
    A_const_prop.{u} n P₁ p ≤ A_const_prop.{u} n P₂ p := by
  rw [A_const_prop_def, A_const_prop_def]
  have hbdd₂ := bddAbove_ratios_prop.{u} n P₂ hp
  by_cases hne₁ : {r | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
      P₁ d ∧ d.Nontrivial ∧ r = d.ratio p}.Nonempty
  · refine csSup_le hne₁ ?_; rintro r ⟨X, _, μ, _, d, hP₁, hd, rfl⟩
    rcases hstep d hP₁ hd with ⟨Y, mY, ν, hν, d', hP₂, hd', hle⟩
    exact hle.trans (le_csSup hbdd₂ ⟨Y, mY, ν, hν, d', hP₂, hd', rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Real.sSup_empty]
    by_cases hne₂ : {r | ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (d : DiscreteMDSystem μ n),
        P₂ d ∧ d.Nontrivial ∧ r = d.ratio p}.Nonempty
    · rcases hne₂ with ⟨r, hr⟩
      exact (by rcases hr with ⟨_, _, _, _, d, _, _, rfl⟩; exact d.ratio_nonneg p : 0 ≤ r).trans
        (le_csSup hbdd₂ hr)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne₂, Real.sSup_empty]

private lemma exists_succ_kDyadic_ratio_ge {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (k : Fin n)
    (hd_dyad : d.filt.IsKDyadic k.1) (hd_nt : d.Nontrivial) {p : ℝ} (hp : 1 ≤ p) :
    ∃ (X' : Type u) (_ : MeasurableSpace X') (μ' : Measure X') (_ : IsProbabilityMeasure μ')
      (d' : DiscreteMDSystem μ' n),
      d'.filt.IsKDyadic (k.1 + 1) ∧ d'.Nontrivial ∧ d.ratio p ≤ d'.ratio p := by
  have hlp_pos : 0 < d.lpNorm p := lpNorm_pos_of_nontrivial d hd_nt (lt_of_lt_of_le zero_lt_one hp)
  rcases exists_IP_of_isKDyadic d k hd_dyad hd_nt hp with
    ⟨X₁, mX₁, μ₁, hμ₁, d₁, hd₁_ip, hd₁_sup, hd₁_lp⟩
  have hd₁_nt : d₁.Nontrivial := by
    rw [d₁.nontrivial_iff, hd₁_sup]; exact d.nontrivial_iff.mp hd_nt
  rcases exists_succ_kDyadic_of_IP d₁ k hd₁_ip hd₁_nt hp with
    ⟨X₂, mX₂, μ₂, hμ₂, d₂, hd₂_dyad, hd₂_sup, hd₂_lp⟩
  have hd₂_pos : 0 < d₂.eSquareFnSup := by
    by_contra h0
    have hlp₂0 : d₂.lpNorm p = 0 := by
      rw [d₂.lpNorm_def, eLpNorm_congr_ae
        (d₂.sumDiff_ae_eq_zero_of_eSquareFnSup_eq_zero (nonpos_iff_eq_zero.mp (not_lt.mp h0))),
        eLpNorm_zero]; simp
    linarith
  have hd₂_nt : d₂.Nontrivial := d₂.nontrivial_iff.mpr
    ⟨hd₂_pos, ne_top_of_le_ne_top (d₁.nontrivial_iff.mp hd₁_nt).2 hd₂_sup⟩
  refine ⟨X₂, mX₂, μ₂, hμ₂, d₂, hd₂_dyad, hd₂_nt, ?_⟩
  rw [d.ratio_def, d₂.ratio_def]
  have hsup_le : d₂.squareFnSup ≤ d.squareFnSup := by
    rw [d₂.squareFnSup_def, d.squareFnSup_def]
    exact ENNReal.toReal_mono (d.nontrivial_iff.mp hd_nt).2 (hd₁_sup ▸ hd₂_sup)
  exact (div_le_div_of_nonneg_right (hd₁_lp.trans hd₂_lp) hd_nt.squareFnSup_pos.le).trans
    (div_le_div_of_nonneg_left (d₂.lpNorm_nonneg p) hd₂_nt.squareFnSup_pos hsup_le)

/-- Every non-trivial discrete MD-system of length `n` has Khintchine ratio dominated (for `p ≥ 1`)
by some non-trivial dyadic discrete MD-system of length `n` in the same universe. -/
theorem exists_dyadic_ratio_ge {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} (d : DiscreteMDSystem μ n) (hd_nt : d.Nontrivial)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ (X' : Type u) (_ : MeasurableSpace X') (μ' : Measure X') (_ : IsProbabilityMeasure μ')
      (d' : DiscreteMDSystem μ' n),
      d'.filt.IsDyadic ∧ d'.Nontrivial ∧ d.ratio p ≤ d'.ratio p := by
  have hind : ∀ m ≤ n, ∃ (X' : Type u) (_ : MeasurableSpace X') (μ' : Measure X')
      (_ : IsProbabilityMeasure μ') (d' : DiscreteMDSystem μ' n),
      d'.filt.IsKDyadic m ∧ d'.Nontrivial ∧ d.ratio p ≤ d'.ratio p := fun m hm ↦ by
    induction m with
    | zero => exact ⟨X, inferInstance, μ, inferInstance, d, d.filt.isKDyadic_zero, hd_nt, le_rfl⟩
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨X₁, mX₁, μ₁, hμ₁, d₁, hd₁_dyad, hd₁_nt, hle₁⟩
      rcases exists_succ_kDyadic_ratio_ge d₁ ⟨m, hm⟩ hd₁_dyad hd₁_nt hp with
        ⟨X₂, mX₂, μ₂, hμ₂, d₂, hd₂_dyad, hd₂_nt, hle₂⟩
      exact ⟨X₂, mX₂, μ₂, hμ₂, d₂, hd₂_dyad, hd₂_nt, hle₁.trans hle₂⟩
  rcases hind n le_rfl with ⟨X', mX', μ', hμ', d', hdyad, hnt, hle⟩
  exact ⟨X', mX', μ', hμ', d', (d'.filt.isDyadic_iff).mpr hdyad, hnt, hle⟩

/-- Relation R1 in supremum form (Section 2): `A_{p,n}(k-dyadic) = A_{p,n}(IP_k)` for `p ≥ 1`. -/
theorem A_const_kDyadic_eq_IP {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (k : Fin n) :
    A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic k.1) p =
      A_const_prop.{u} n (fun d ↦ SatisfiesIP k d) p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine le_antisymm (A_const_prop_le hp0 fun d hdyad hd_nt ↦ ?_)
    (A_const_prop_le hp0 fun d hip hd_nt ↦
      ⟨_, inferInstance, _, inferInstance, d, ((satisfiesIP_iff k d).mp hip).1, hd_nt, le_rfl⟩)
  rcases exists_IP_of_isKDyadic d k hdyad hd_nt hp with
    ⟨X₁, mX₁, μ₁, hμ₁, d₁, hd₁_ip, hd₁_sup, hd₁_lp⟩
  refine ⟨X₁, mX₁, μ₁, hμ₁, d₁, hd₁_ip,
    by rw [d₁.nontrivial_iff, hd₁_sup]; exact d.nontrivial_iff.mp hd_nt, ?_⟩
  rw [d.ratio_def, d₁.ratio_def, d₁.squareFnSup_def, d.squareFnSup_def, hd₁_sup]
  exact div_le_div_of_nonneg_right hd₁_lp ENNReal.toReal_nonneg

/-- Relation R2 in supremum form (Section 2): `A_{p,n}(IP_k) = A_{p,n}((k + 1)-dyadic)` for
`p ≥ 1`. -/
theorem A_const_IP_eq_succ_kDyadic {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (k : Fin n) :
    A_const_prop.{u} n (fun d ↦ SatisfiesIP k d) p =
      A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic (k.1 + 1)) p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  exact le_antisymm
    (A_const_prop_le hp0 fun d hip hd_nt ↦
      exists_succ_kDyadic_ratio_ge d k ((satisfiesIP_iff k d).mp hip).1 hd_nt hp)
    (A_const_prop_le hp0 fun d hdyad hd_nt ↦
      ⟨_, inferInstance, _, inferInstance, d,
        satisfiesIP_of_isKDyadic_succ d k hdyad, hd_nt, le_rfl⟩)

/-- Combined dyadic step (equation `(2.4)`): `A_{p,n}(k-dyadic) = A_{p,n}((k + 1)-dyadic)` for
`p ≥ 1`. -/
theorem A_const_kDyadic_eq_succ {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (k : Fin n) :
    A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic k.1) p =
      A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic (k.1 + 1)) p :=
  (A_const_kDyadic_eq_IP hp k).trans (A_const_IP_eq_succ_kDyadic hp k)

/-- Dyadic reduction of the best Khintchine constant (Section 2, Theorem 1 reduction):
`A_{p,n} = A_{p,n}(\text{dyadic})` for all `p ≥ 1` and `n : ℕ`. -/
theorem A_const_eq_A_dyadic {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    A_const.{u} p n = A_const_prop.{u} n (fun d ↦ d.filt.IsDyadic) p := by
  have h0 : A_const.{u} p n = A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic 0) p := by
    rw [A_const_def, A_const_prop_def]; congr 1; ext r
    simp [DiscretePartitionFiltration.isKDyadic_zero]
  have hind : ∀ m ≤ n, A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic 0) p =
      A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic m) p := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (A_const_kDyadic_eq_succ hp ⟨m, hm⟩)
  have hn : A_const_prop.{u} n (fun d ↦ d.filt.IsKDyadic n) p =
      A_const_prop.{u} n (fun d ↦ d.filt.IsDyadic) p := by
    rw [A_const_prop_def, A_const_prop_def]; congr 1; ext r
    simp [DiscretePartitionFiltration.isDyadic_iff]
  exact h0.trans ((hind n le_rfl).trans hn)

end

end Papers.arxiv_2401_16153
