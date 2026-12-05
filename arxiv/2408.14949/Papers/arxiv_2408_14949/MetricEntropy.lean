module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.KLDivergence

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Yang–Barron Minimax Upper and Lower Bounds

Formalizes the Yang–Barron (1999) metric-entropy minimax upper bound via Cesàro-averaged Bayes
predictive mixtures (Proposition 2) and the Fano minimax lower bound via Hellinger packings and
KL covers (Proposition 3) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14949.proposition_2_finite_cover`,
  `Papers.arxiv_2408_14949.proposition_2`: Yang–Barron minimax upper bound.
* `Papers.arxiv_2408_14949.proposition_3_finite_packing`,
  `Papers.arxiv_2408_14949.proposition_3_packing_entropy`,
  `Papers.arxiv_2408_14949.proposition_3`: Yang–Barron Fano minimax lower bound.

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 4.2, Proposition 2 (`\label{up}`, lines 503–512, Appendix A.3 lines 960–1013):
  `proposition_2_finite_cover`, `proposition_2`.
* Section 4.3, Proposition 3 (`\label{down}`, lines 541–553, Appendix A.4 lines 1016–1159):
  `proposition_3_finite_packing`, `proposition_3_packing_entropy`, `proposition_3`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### 1. Yang–Barron Minimax Upper Bound (Proposition 2) -/

section Proposition2

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def partialLik {a b M : ℝ} {t : ℕ} (k : ℕ) (hk : k ≤ t)
    (q : BoundedDensity a b M) (xs : Fin t → Set.Icc a b) : ℝ :=
  ∏ i : Fin k, q (xs ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)

private lemma partialLik_pos {a b M : ℝ} {t : ℕ} (hab : a < b) (k : ℕ) (hk : k ≤ t)
    (q : BoundedDensity a b M) (xs : Fin t → Set.Icc a b) :
    0 < partialLik k hk q xs :=
  Finset.prod_pos fun i _ ↦ q.pos hab (xs ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)

private lemma partialLik_ge_pow {a b M : ℝ} {t : ℕ} (hab : a < b) (k : ℕ) (hk : k ≤ t)
    (q : BoundedDensity a b M) (xs : Fin t → Set.Icc a b) :
    (M⁻¹) ^ k ≤ partialLik k hk q xs := by
  have hM : 0 < M := q.pos_M hab
  calc (M⁻¹) ^ k = ∏ _i : Fin k, M⁻¹ := by simp
    _ ≤ partialLik k hk q xs :=
        Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hM.le)
          (fun i _ ↦ q.lower_bound_coe (xs ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))

private lemma partialLik_le_pow {a b M : ℝ} {t : ℕ} (hab : a < b) (k : ℕ) (hk : k ≤ t)
    (q : BoundedDensity a b M) (xs : Fin t → Set.Icc a b) :
    partialLik k hk q xs ≤ M ^ k := by
  have hM : 0 < M := q.pos_M hab
  calc partialLik k hk q xs
      ≤ ∏ _i : Fin k, M :=
        Finset.prod_le_prod₀ (fun i _ ↦ q.nonneg hab (xs ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))
          (fun i _ ↦ q.upper_bound_coe (xs ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))
    _ = M ^ k := by simp

private lemma partialLik_zero {a b M : ℝ} {t : ℕ} (q : BoundedDensity a b M)
    (xs : Fin t → Set.Icc a b) : partialLik 0 (Nat.zero_le t) q xs = 1 := by simp [partialLik]

private lemma partialLik_succ {a b M : ℝ} {t : ℕ} (m : ℕ) (hm : m < t)
    (q : BoundedDensity a b M) (xs : Fin t → Set.Icc a b) :
    partialLik (m + 1) hm q xs = partialLik m hm.le q xs * q (xs ⟨m, hm⟩) := by
  simp only [partialLik, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private lemma partialLik_eq_prodDensity {a b M : ℝ} {t : ℕ}
    (q : BoundedDensity a b M) (xs : Fin t → Set.Icc a b) :
    partialLik t le_rfl q xs = q.prodDensity t xs := by
  rw [partialLik, BoundedDensity.prodDensity_def]

private noncomputable def mixPartialLik {a b M : ℝ} {t : ℕ} (G : Finset (BoundedDensity a b M))
    (k : ℕ) (hk : k ≤ t) (xs : Fin t → Set.Icc a b) : ℝ :=
  ∑ q ∈ G, partialLik k hk q xs

private lemma mixPartialLik_pos {a b M : ℝ} {t : ℕ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (k : ℕ) (hk : k ≤ t)
    (xs : Fin t → Set.Icc a b) : 0 < mixPartialLik G k hk xs :=
  Finset.sum_pos (fun q _ ↦ partialLik_pos hab k hk q xs) hG

private lemma mixPartialLik_zero {a b M : ℝ} {t : ℕ} (G : Finset (BoundedDensity a b M))
    (xs : Fin t → Set.Icc a b) : mixPartialLik G 0 (Nat.zero_le t) xs = (G.card : ℝ) := by
  simp [mixPartialLik, partialLik_zero]

private noncomputable def mixtureProdDensity {a b M : ℝ} (G : Finset (BoundedDensity a b M))
    (t : ℕ) (xs : Fin t → Set.Icc a b) : ℝ :=
  (G.card : ℝ)⁻¹ * ∑ q ∈ G, q.prodDensity t xs

private lemma mixtureProdDensity_pos {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (t : ℕ)
    (xs : Fin t → Set.Icc a b) : 0 < mixtureProdDensity G t xs := by
  have hcard : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
  have hsum : 0 < ∑ q ∈ G, q.prodDensity t xs := by
    refine Finset.sum_pos (fun q _ ↦ ?_) hG
    rw [BoundedDensity.prodDensity_def]; exact Finset.prod_pos fun k _ ↦ q.pos hab (xs k)
  exact mul_pos (inv_pos.mpr hcard) hsum

private lemma withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    μ.withDensity (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.withDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [hsum_eq, withDensity_add_left (hf a (Finset.mem_insert_self a s)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma uniformMixture_iidMeasure_eq_withDensity {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (t : ℕ) :
    InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t) =
      (Measure.pi (fun _ : Fin t ↦ intervalLebesgue a b)).withDensity
        (fun xs ↦ ENNReal.ofReal (mixtureProdDensity G t xs)) := by
  classical
  let ν_pi := Measure.pi (fun _ : Fin t ↦ intervalLebesgue a b)
  have hmeas_q : ∀ q ∈ G, Measurable (fun xs : Fin t → Set.Icc a b ↦
      ENNReal.ofReal (q.prodDensity t xs)) := fun q _ ↦ by
    refine Measurable.ennreal_ofReal ?_
    have hpeq : q.prodDensity t = fun xs ↦ ∏ k : Fin t, q (xs k) := funext (q.prodDensity_def t)
    rw [hpeq]
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      q.measurable_toFun.comp (measurable_pi_apply k)
  have hsum_eq : (fun xs : Fin t → Set.Icc a b ↦ ENNReal.ofReal (mixtureProdDensity G t xs)) =
      (G.card : ℝ≥0∞)⁻¹ • fun xs ↦ ∑ q ∈ G, ENNReal.ofReal (q.prodDensity t xs) := by
    ext xs; simp only [mixtureProdDensity, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hG.card_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun q _ ↦ by
        rw [BoundedDensity.prodDensity_def]
        exact Finset.prod_nonneg fun k _ ↦ q.nonneg hab (xs k)]
  rw [hsum_eq, withDensity_smul _ (Finset.measurable_sum G hmeas_q),
    withDensity_finset_sum ν_pi G hmeas_q, InformationTheory.uniformMixture_def]
  congr 2; funext q
  exact BoundedDensity.iidMeasure_eq_withDensity hab q t

private lemma toReal_klDiv_iidMeasure_uniformMixture {a b M : ℝ} (hab : a < b)
    (p : BoundedDensity a b M) {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (t : ℕ) :
    (InformationTheory.klDiv (p.iidMeasure t)
        (InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t))).toReal =
      ∫ xs : Fin t → Set.Icc a b,
        Real.log (p.prodDensity t xs / mixtureProdDensity G t xs) ∂(p.iidMeasure t) := by
  have : Fact (a < b) := ⟨hab⟩
  let ν_pi := Measure.pi (fun _ : Fin t ↦ intervalLebesgue a b)
  let Q_mix := InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t)
  have hQ_prob : IsProbabilityMeasure Q_mix :=
    InformationTheory.isProbabilityMeasure_uniformMixture hG fun _ _ ↦ inferInstance
  have hQ_wd : Q_mix = ν_pi.withDensity (fun xs ↦ ENNReal.ofReal (mixtureProdDensity G t xs)) :=
    uniformMixture_iidMeasure_eq_withDensity hab hG t
  have hp_wd : p.iidMeasure t = ν_pi.withDensity (fun xs ↦ ENNReal.ofReal (p.prodDensity t xs)) :=
    p.iidMeasure_eq_withDensity hab t
  have hp_meas : Measurable (p.prodDensity t) := by
    have hpeq : p.prodDensity t = fun xs ↦ ∏ k : Fin t, p (xs k) := funext (p.prodDensity_def t)
    rw [hpeq]
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      p.measurable_toFun.comp (measurable_pi_apply k)
  have hmix_meas : Measurable (mixtureProdDensity G t) := by
    refine measurable_const.mul (Finset.measurable_sum G fun q _ ↦ ?_)
    have hpeq : q.prodDensity t = fun xs ↦ ∏ k : Fin t, q (xs k) := funext (q.prodDensity_def t)
    rw [hpeq]
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      q.measurable_toFun.comp (measurable_pi_apply k)
  have hp_pos : ∀ xs, 0 < p.prodDensity t xs := fun xs ↦ by
    rw [BoundedDensity.prodDensity_def]; exact Finset.prod_pos fun k _ ↦ p.pos hab (xs k)
  have hmix_pos : ∀ xs, 0 < mixtureProdDensity G t xs := mixtureProdDensity_pos hab hG t
  have hac : p.iidMeasure t ≪ Q_mix := by
    rw [hp_wd, hQ_wd]
    exact (withDensity_absolutelyContinuous _ _).trans
      (withDensity_absolutelyContinuous' hmix_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun xs ↦ (ENNReal.ofReal_pos.mpr (hmix_pos xs)).ne'))
  have hrn_pq := Measure.rnDeriv_withDensity_right (p.iidMeasure t) ν_pi
    hmix_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun xs ↦ (ENNReal.ofReal_pos.mpr (hmix_pos xs)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn_p := Measure.rnDeriv_withDensity₀ ν_pi hp_meas.ennreal_ofReal.aemeasurable
  have hllr_ae : MeasureTheory.llr (p.iidMeasure t) Q_mix =ᵐ[p.iidMeasure t]
      fun xs ↦ Real.log (p.prodDensity t xs / mixtureProdDensity G t xs) := by
    have hac_ν : p.iidMeasure t ≪ ν_pi := by rw [hp_wd]; exact withDensity_absolutelyContinuous _ _
    refine hac_ν.ae_le ?_; filter_upwards [hrn_pq, hrn_p] with xs h1 h2
    simp only [MeasureTheory.llr_def]; congr 1
    have h1' : (p.iidMeasure t).rnDeriv Q_mix xs =
        (ENNReal.ofReal (mixtureProdDensity G t xs))⁻¹ * (p.iidMeasure t).rnDeriv ν_pi xs := by
      rw [hQ_wd]; exact h1
    have h2' : (p.iidMeasure t).rnDeriv ν_pi xs = ENNReal.ofReal (p.prodDensity t xs) := by
      rw [hp_wd]; exact h2
    rw [h1', h2', ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hmix_pos xs).le, ENNReal.toReal_ofReal (hp_pos xs).le,
      inv_mul_eq_div]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]; exact integral_congr_ae hllr_ae

private noncomputable def convexCombDensity {a b M : ℝ} (_hab : a < b)
    {ι : Type*} (s : Finset ι) (f : ι → BoundedDensity a b M)
    (w : ι → ℝ) (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    BoundedDensity a b M where
  toFun := fun x ↦ ∑ i ∈ s, w i * f i x
  measurable_toFun := Finset.measurable_sum s fun i _ ↦
    measurable_const.mul (f i).measurable_toFun
  lower_bound := fun x ↦ by
    calc M⁻¹ = (∑ i ∈ s, w i) * M⁻¹ := by rw [hw_sum, one_mul]
      _ = ∑ i ∈ s, w i * M⁻¹ := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ s, w i * f i x :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left ((f i).lower_bound_coe x) (hw_nn i hi)
  upper_bound := fun x ↦ by
    calc ∑ i ∈ s, w i * f i x
        ≤ ∑ i ∈ s, w i * M :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left ((f i).upper_bound_coe x) (hw_nn i hi)
      _ = (∑ i ∈ s, w i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hw_sum, one_mul]
  integral_eq_one := by
    rw [integral_finset_sum' _ s fun i _ ↦ (f i).integrable.const_mul (w i)]
    simp_rw [integral_const_mul, BoundedDensity.integral_eq_one_coe, mul_one]
    exact hw_sum

private noncomputable def predDensity {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ)
    (m : Fin (n + 1)) (xs : Fin (n + 1) → Set.Icc a b) : BoundedDensity a b M :=
  convexCombDensity hab G (fun q ↦ q)
    (fun q ↦ partialLik m.1 m.2.le q xs / mixPartialLik G m.1 m.2.le xs)
    (fun q _ ↦ div_nonneg (partialLik_pos hab m.1 m.2.le q xs).le
      (mixPartialLik_pos hab hG m.1 m.2.le xs).le)
    (by
      rw [← Finset.sum_div]
      exact div_self (mixPartialLik_pos hab hG m.1 m.2.le xs).ne')

private lemma predDensity_apply {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ)
    (m : Fin (n + 1)) (xs : Fin (n + 1) → Set.Icc a b) (x : Set.Icc a b) :
    predDensity hab hG n m xs x =
      ∑ q ∈ G, (partialLik m.1 m.2.le q xs / mixPartialLik G m.1 m.2.le xs) * q x := rfl

private lemma predDensity_at_coord {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ)
    (m : Fin (n + 1)) (xs : Fin (n + 1) → Set.Icc a b) :
    predDensity hab hG n m xs (xs m) =
      mixPartialLik G (m.1 + 1) m.2 xs / mixPartialLik G m.1 m.2.le xs := by
  rw [predDensity_apply]
  have hsum : (∑ q ∈ G, (partialLik m.1 m.2.le q xs / mixPartialLik G m.1 m.2.le xs) * q (xs m)) =
      (∑ q ∈ G, partialLik (m.1 + 1) m.2 q xs) / mixPartialLik G m.1 m.2.le xs := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [div_mul_eq_mul_div, ← partialLik_succ m.1 m.2 q xs]
  exact hsum

private noncomputable def bayesCombDensity {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ)
    (u : (Fin (n + 1) × G) → ℝ) : BoundedDensity a b M := by
  let q₀ : G := ⟨hG.choose, hG.choose_spec⟩
  let hM : 0 < M := q₀.1.pos_M hab
  let lik : ∀ (k : ℕ), k ≤ n + 1 → G → ℝ := fun k hk q ↦
    ∏ i : Fin k, u (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, q)
  let Z : ∀ (k : ℕ), k ≤ n + 1 → ℝ := fun k hk ↦
    max (∑ q : G, lik k hk q) ((M⁻¹) ^ k)
  let wRaw : Fin (n + 1) → G → ℝ := fun m q ↦
    max (lik m.1 m.2.le q / Z m.1 m.2.le) 0
  let S : Fin (n + 1) → ℝ := fun m ↦ ∑ q : G, wRaw m q
  let D : Fin (n + 1) → ℝ := fun m ↦ max (S m) 1
  let w : Fin (n + 1) → G → ℝ := fun m q ↦
    wRaw m q / D m + (1 - S m / D m) / (Fintype.card G : ℝ)
  let α : G → ℝ := fun q ↦ ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), w m q
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    rw [Fintype.card_coe]; exact Nat.cast_pos.mpr hG.card_pos
  have hw_nn : ∀ m q, 0 ≤ w m q := fun m q ↦ by
    have hD1 : 1 ≤ D m := le_max_right _ _
    have hD0 : 0 < D m := zero_lt_one.trans_le hD1
    have hSD : S m / D m ≤ 1 := (div_le_one hD0).mpr (le_max_left _ _)
    have h1 : 0 ≤ wRaw m q / D m := div_nonneg (le_max_right _ _) hD0.le
    have h2 : 0 ≤ (1 - S m / D m) / (Fintype.card G : ℝ) :=
      div_nonneg (sub_nonneg.mpr hSD) hG_pos.le
    exact add_nonneg h1 h2
  have hw_sum : ∀ m, ∑ q : G, w m q = 1 := fun m ↦ by
    dsimp only [w, S]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hG_pos.ne', ← Finset.sum_div]
    ring
  have hα_nn : ∀ q : G, 0 ≤ α q := fun q ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ hw_nn m q)
  have hα_sum : ∑ q : G, α q = 1 := by
    dsimp only [α]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [hw_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    exact inv_mul_cancel₀ hpos.ne'
  exact convexCombDensity hab Finset.univ (fun q : G ↦ q.1) α (fun q _ ↦ hα_nn q) hα_sum

private lemma bayesCombDensity_apply {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ)
    (u : (Fin (n + 1) × G) → ℝ) (x : Set.Icc a b) :
    bayesCombDensity hab hG n u x =
      let lik : ∀ (k : ℕ), k ≤ n + 1 → G → ℝ := fun k hk q ↦
        ∏ i : Fin k, u (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, q)
      let Z : ∀ (k : ℕ), k ≤ n + 1 → ℝ := fun k hk ↦
        max (∑ q : G, lik k hk q) ((M⁻¹) ^ k)
      let wRaw : Fin (n + 1) → G → ℝ := fun m q ↦
        max (lik m.1 m.2.le q / Z m.1 m.2.le) 0
      let S : Fin (n + 1) → ℝ := fun m ↦ ∑ q : G, wRaw m q
      let D : Fin (n + 1) → ℝ := fun m ↦ max (S m) 1
      let w : Fin (n + 1) → G → ℝ := fun m q ↦
        wRaw m q / D m + (1 - S m / D m) / (Fintype.card G : ℝ)
      ∑ q : G, (((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), w m q) * q.1 x := rfl

private lemma bayesCombDensity_feat_apply {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ)
    (xs : Fin (n + 1) → Set.Icc a b) (x : Set.Icc a b) :
    bayesCombDensity hab hG n (fun p : Fin (n + 1) × G ↦ p.2.1 (xs p.1)) x =
      ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), predDensity hab hG n m xs x := by
  let q₀ : G := ⟨hG.choose, hG.choose_spec⟩
  let u : (Fin (n + 1) × G) → ℝ := fun p ↦ p.2.1 (xs p.1)
  have hlik_eq : ∀ (k : ℕ) (hk : k ≤ n + 1) (q : G),
      (∏ i : Fin k, u (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, q)) = partialLik k hk q.1 xs :=
    fun _ _ _ ↦ rfl
  have hsum_lik : ∀ (k : ℕ) (hk : k ≤ n + 1),
      (∑ q : G, ∏ i : Fin k, u (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, q)) =
        mixPartialLik G k hk xs := fun k hk ↦
    Finset.sum_coe_sort G (fun q ↦ partialLik k hk q xs)
  have hZ_eq : ∀ (k : ℕ) (hk : k ≤ n + 1),
      max (∑ q : G, ∏ i : Fin k, u (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, q)) ((M⁻¹) ^ k) =
        mixPartialLik G k hk xs := fun k hk ↦ by
    rw [hsum_lik, max_eq_left]
    exact (partialLik_ge_pow hab k hk q₀.1 xs).trans
      (Finset.single_le_sum (fun q _ ↦ (partialLik_pos hab k hk q xs).le) q₀.2)
  have hwRaw_eq : ∀ (m : Fin (n + 1)) (q : G),
      max ((∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q)) /
        max (∑ q' : G, ∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q'))
          ((M⁻¹) ^ m.1)) 0 =
        partialLik m.1 m.2.le q.1 xs / mixPartialLik G m.1 m.2.le xs := fun m q ↦ by
    rw [hlik_eq, hZ_eq, max_eq_left]
    exact div_nonneg (partialLik_pos hab m.1 m.2.le q.1 xs).le
      (mixPartialLik_pos hab hG m.1 m.2.le xs).le
  have hS_eq : ∀ m : Fin (n + 1),
      (∑ q : G, max ((∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q)) /
        max (∑ q' : G, ∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q'))
          ((M⁻¹) ^ m.1)) 0) =
        1 := fun m ↦ by
    simp_rw [hwRaw_eq]
    rw [Finset.sum_coe_sort G (fun q ↦ partialLik m.1 m.2.le q xs / mixPartialLik G m.1 m.2.le xs),
      ← Finset.sum_div]
    exact div_self (mixPartialLik_pos hab hG m.1 m.2.le xs).ne'
  rw [bayesCombDensity_apply]
  dsimp only
  change (∑ q : G, (((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1),
      (max ((∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q)) /
        max (∑ q' : G, ∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q'))
          ((M⁻¹) ^ m.1)) 0 /
        max (∑ q' : G, max ((∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q')) /
          max (∑ q'' : G, ∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q''))
            ((M⁻¹) ^ m.1)) 0) 1 +
      (1 - (∑ q' : G, max ((∏ i : Fin m.1,
          u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q')) /
        max (∑ q'' : G, ∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q''))
          ((M⁻¹) ^ m.1)) 0) /
        max (∑ q' : G, max ((∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q')) /
          max (∑ q'' : G, ∏ i : Fin m.1, u (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩, q''))
            ((M⁻¹) ^ m.1)) 0) 1) / (Fintype.card G : ℝ))) * q.1 x) = _
  simp_rw [hS_eq, max_self, div_one, sub_self, zero_div, add_zero, hwRaw_eq]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, predDensity_apply,
    Finset.sum_coe_sort G (fun q ↦
      (partialLik m.1 m.2.le q xs / mixPartialLik G m.1 m.2.le xs) * q x)]

private lemma continuous_bayesCombDensity {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ) :
    Continuous (bayesCombDensity hab hG n) := by
  let q₀ : G := ⟨hG.choose, hG.choose_spec⟩
  have hM : 0 < M := q₀.1.pos_M hab
  let lik : ∀ (k : ℕ), k ≤ n + 1 → G → (Fin (n + 1) × G → ℝ) → ℝ := fun k hk q u ↦
    ∏ i : Fin k, u (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, q)
  let Z : ∀ (k : ℕ), k ≤ n + 1 → (Fin (n + 1) × G → ℝ) → ℝ := fun k hk u ↦
    max (∑ q : G, lik k hk q u) ((M⁻¹) ^ k)
  let wRaw : Fin (n + 1) → G → (Fin (n + 1) × G → ℝ) → ℝ := fun m q u ↦
    max (lik m.1 m.2.le q u / Z m.1 m.2.le u) 0
  let S : Fin (n + 1) → (Fin (n + 1) × G → ℝ) → ℝ := fun m u ↦ ∑ q : G, wRaw m q u
  let D : Fin (n + 1) → (Fin (n + 1) × G → ℝ) → ℝ := fun m u ↦ max (S m u) 1
  let w : Fin (n + 1) → G → (Fin (n + 1) × G → ℝ) → ℝ := fun m q u ↦
    wRaw m q u / D m u + (1 - S m u / D m u) / (Fintype.card G : ℝ)
  let α : G → (Fin (n + 1) × G → ℝ) → ℝ := fun q u ↦
    ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), w m q u
  have hZ_pos : ∀ k hk u, 0 < Z k hk u := fun k hk _ ↦
    lt_of_lt_of_le (pow_pos (inv_pos.mpr hM) k) (le_max_right _ _)
  have hD_pos : ∀ m u, 0 < D m u := fun m _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlik_cont : ∀ k hk q, Continuous (lik k hk q) := fun k hk q ↦
    continuous_finset_prod' Finset.univ fun i _ ↦
      continuous_apply ((⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, q) : Fin (n + 1) × G)
  have hZ_cont : ∀ k hk, Continuous (Z k hk) := fun k hk ↦
    (continuous_finset_sum' Finset.univ fun q _ ↦ hlik_cont k hk q).max continuous_const
  have hwRaw_cont : ∀ m q, Continuous (wRaw m q) := fun m q ↦
    ((hlik_cont m.1 m.2.le q).div (hZ_cont m.1 m.2.le) fun u ↦ (hZ_pos m.1 m.2.le u).ne').max
      continuous_const
  have hS_cont : ∀ m, Continuous (S m) := fun m ↦
    continuous_finset_sum' Finset.univ fun q _ ↦ hwRaw_cont m q
  have hD_cont : ∀ m, Continuous (D m) := fun m ↦ (hS_cont m).max continuous_const
  have hw_cont : ∀ m q, Continuous (w m q) := fun m q ↦ by
    dsimp only [w]
    refine ((hwRaw_cont m q).div (hD_cont m) fun u ↦ (hD_pos m u).ne').add ?_
    exact (continuous_const.sub ((hS_cont m).div (hD_cont m) fun u ↦ (hD_pos m u).ne')).div_const _
  have hα_cont : ∀ q, Continuous (α q) := fun q ↦
    continuous_const.mul (continuous_finset_sum' Finset.univ fun m _ ↦ hw_cont m q)
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  let C : ℝ := (Fintype.card G : ℝ) * M * (b - a) + 1
  have hC : 0 < C := by have := sub_pos.mpr hab; positivity
  let δ : ℝ := ε ^ 2 / (2 * C)
  have hδ : 0 < δ := by positivity
  have hball : ∀ q : G, ∃ r > 0, ∀ u, dist u u₀ < r → |α q u - α q u₀| < δ := fun q ↦
    Metric.continuousAt_iff.mp (hα_cont q).continuousAt δ hδ
  choose r hr_pos hr_bound using hball
  let r_min : ℝ := if hne : (Finset.univ : Finset G).Nonempty then
    (Finset.univ.image r).min' (hne.image r) else 1
  have hr_min_pos : 0 < r_min := by
    dsimp only [r_min]
    split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩; exact hr_pos q
    · exact zero_lt_one
  refine ⟨r_min, hr_min_pos, fun u hu ↦ ?_⟩
  have hα_diff : ∀ q : G, |α q u - α q u₀| < δ := fun q ↦ by
    apply hr_bound q
    refine hu.trans_le ?_
    have hne : (Finset.univ : Finset G).Nonempty := ⟨q, Finset.mem_univ q⟩
    simp only [r_min, hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem r (Finset.mem_univ q))
  have hpt : ∀ x : Set.Icc a b,
      (Real.sqrt (bayesCombDensity hab hG n u x) -
        Real.sqrt (bayesCombDensity hab hG n u₀ x)) ^ 2 ≤ (Fintype.card G : ℝ) * δ * M := by
    intro x
    have h1 := (bayesCombDensity hab hG n u).nonneg hab x
    have h2 := (bayesCombDensity hab hG n u₀).nonneg hab x
    have hsq_le : (Real.sqrt (bayesCombDensity hab hG n u x) -
        Real.sqrt (bayesCombDensity hab hG n u₀ x)) ^ 2 ≤
        |bayesCombDensity hab hG n u x - bayesCombDensity hab hG n u₀ x| := by
      have habs : |Real.sqrt (bayesCombDensity hab hG n u x) -
          Real.sqrt (bayesCombDensity hab hG n u₀ x)| ≤
          Real.sqrt (bayesCombDensity hab hG n u x) +
            Real.sqrt (bayesCombDensity hab hG n u₀ x) := by
        rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg (bayesCombDensity hab hG n u x),
          Real.sqrt_nonneg (bayesCombDensity hab hG n u₀ x)]
      calc (Real.sqrt (bayesCombDensity hab hG n u x) -
            Real.sqrt (bayesCombDensity hab hG n u₀ x)) ^ 2
          = |Real.sqrt (bayesCombDensity hab hG n u x) -
              Real.sqrt (bayesCombDensity hab hG n u₀ x)| *
            |Real.sqrt (bayesCombDensity hab hG n u x) -
              Real.sqrt (bayesCombDensity hab hG n u₀ x)| := by rw [← sq, sq_abs]
        _ ≤ |Real.sqrt (bayesCombDensity hab hG n u x) -
              Real.sqrt (bayesCombDensity hab hG n u₀ x)| *
            (Real.sqrt (bayesCombDensity hab hG n u x) +
              Real.sqrt (bayesCombDensity hab hG n u₀ x)) :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |Real.sqrt (bayesCombDensity hab hG n u x) ^ 2 -
              Real.sqrt (bayesCombDensity hab hG n u₀ x) ^ 2| := by
            rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
            congr 1; ring
        _ = |bayesCombDensity hab hG n u x - bayesCombDensity hab hG n u₀ x| := by
            rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
    refine hsq_le.trans ?_
    change |∑ q : G, α q u * q.1 x - ∑ q : G, α q u₀ * q.1 x| ≤ _
    rw [← Finset.sum_sub_distrib]
    calc |∑ q : G, (α q u * q.1 x - α q u₀ * q.1 x)|
        ≤ ∑ q : G, |α q u * q.1 x - α q u₀ * q.1 x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : G, δ * M := Finset.sum_le_sum fun q _ ↦ by
          rw [← sub_mul, abs_mul, abs_of_nonneg (q.1.nonneg hab x)]
          exact mul_le_mul (hα_diff q).le (q.1.upper_bound_coe x) (q.1.nonneg hab x) hδ.le
      _ = (Fintype.card G : ℝ) * δ * M := by simp [mul_assoc]
  have hint_sq : Integrable (fun x : Set.Icc a b ↦
      (Real.sqrt (bayesCombDensity hab hG n u x) -
        Real.sqrt (bayesCombDensity hab hG n u₀ x)) ^ 2) (intervalLebesgue a b) := by
    refine (integrable_const ((Fintype.card G : ℝ) * δ * M)).mono'
      (((bayesCombDensity hab hG n u).measurable_toFun.sqrt.sub
        (bayesCombDensity hab hG n u₀).measurable_toFun.sqrt).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  have hint_le : hellingerSqDensity (bayesCombDensity hab hG n u) (bayesCombDensity hab hG n u₀) ≤
      (Fintype.card G : ℝ) * δ * M * (b - a) := by
    rw [hellingerSqDensity_def]
    calc ∫ x : Set.Icc a b,
          (Real.sqrt (bayesCombDensity hab hG n u x) -
            Real.sqrt (bayesCombDensity hab hG n u₀ x)) ^ 2 ∂(intervalLebesgue a b)
        ≤ ∫ _x : Set.Icc a b, ((Fintype.card G : ℝ) * δ * M) ∂(intervalLebesgue a b) :=
          integral_mono hint_sq (integrable_const _) hpt
      _ = (Fintype.card G : ℝ) * δ * M * (b - a) := by
          rw [integral_const, smul_eq_mul, intervalLebesgue_real_univ_of_le hab.le, mul_comm]
  change hellingerDistDensity (bayesCombDensity hab hG n u) (bayesCombDensity hab hG n u₀) < ε
  rw [hellingerDistDensity_def, Real.sqrt_lt' hε]
  calc hellingerSqDensity (bayesCombDensity hab hG n u) (bayesCombDensity hab hG n u₀)
      ≤ (Fintype.card G : ℝ) * δ * M * (b - a) := hint_le
    _ < C * δ := by
        dsimp only [C]; nlinarith
    _ = ε ^ 2 / 2 := by dsimp only [δ]; field_simp [hC.ne']
    _ < ε ^ 2 := by nlinarith

private lemma log_average_ge_average_log {n : ℕ} (f : Fin (n + 1) → ℝ)
    (hf : ∀ m : Fin (n + 1), 0 < f m) :
    ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), Real.log (f m) ≤
      Real.log (((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), f m) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_pos : 0 < ∑ m : Fin (n + 1), f m :=
    Finset.sum_pos (fun m _ ↦ hf m) Finset.univ_nonempty
  set bar : ℝ := ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), f m
  have hbar_pos : 0 < bar := mul_pos (inv_pos.mpr hn_pos) hsum_pos
  have hle : ∑ m : Fin (n + 1), Real.log (f m / bar) ≤ 0 := by
    calc ∑ m : Fin (n + 1), Real.log (f m / bar)
        ≤ ∑ m : Fin (n + 1), (f m / bar - 1) :=
          Finset.sum_le_sum fun m _ ↦ Real.log_le_sub_one_of_pos (div_pos (hf m) hbar_pos)
      _ = (∑ m : Fin (n + 1), f m) / bar - ((n + 1 : ℝ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
          simp
      _ = 0 := by
          dsimp only [bar]
          field_simp [hn_pos.ne', hsum_pos.ne']
          ring
  have hlog_div : ∑ m : Fin (n + 1), Real.log (f m / bar) =
      (∑ m : Fin (n + 1), Real.log (f m)) - ((n + 1 : ℝ)) * Real.log bar := by
    simp_rw [Real.log_div (hf _).ne' hbar_pos.ne', Finset.sum_sub_distrib]
    simp
  rw [inv_mul_le_iff₀ hn_pos]
  linarith

private lemma prod_div_succ {n : ℕ} (Z : ℕ → ℝ) (hZ : ∀ k ≤ n + 1, Z k ≠ 0) :
    (∏ m : Fin (n + 1), (Z (m.1 + 1) / Z m.1)) = Z (n + 1) / Z 0 := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one]
    simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun j hj ↦ hZ j (by omega))]
    have hk1 : Z (k + 1) ≠ 0 := hZ (k + 1) (by omega)
    have h0 : Z 0 ≠ 0 := hZ 0 (Nat.zero_le _)
    field_simp [hk1, h0]

private lemma log_prod_fin_of_pos {n : ℕ} (f : Fin (n + 1) → ℝ)
    (hf : ∀ m : Fin (n + 1), 0 < f m) :
    Real.log (∏ m : Fin (n + 1), f m) = ∑ m : Fin (n + 1), Real.log (f m) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hprod_ne : (∏ m : Fin (k + 1), f m.castSucc) ≠ 0 :=
      (Finset.prod_pos fun m _ ↦ hf m.castSucc).ne'
    have hlast_ne : f (Fin.last (k + 1)) ≠ 0 := (hf (Fin.last (k + 1))).ne'
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Real.log_mul hprod_ne hlast_ne,
      ih (fun m ↦ f m.castSucc) (fun m ↦ hf m.castSucc)]

private lemma predDensity_insertNth_indep {a b M : ℝ} (hab : a < b)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty) (n : ℕ)
    (m : Fin (n + 1)) (y₁ y₂ : Set.Icc a b) (ys' : Fin n → Set.Icc a b) :
    predDensity hab hG n m (Fin.insertNth m y₁ ys') =
      predDensity hab hG n m (Fin.insertNth m y₂ ys') := by
  have hlik_eq : ∀ q : BoundedDensity a b M,
      partialLik m.1 m.2.le q (Fin.insertNth m y₁ ys') =
        partialLik m.1 m.2.le q (Fin.insertNth m y₂ ys') := fun q ↦ by
    dsimp only [partialLik]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi_lt : (⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩ : Fin (n + 1)) < m := i.2
    let k : Fin n := ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ m.2)⟩
    have hk_cast : k.castSucc = ⟨i.1, Nat.lt_of_lt_of_le i.2 m.2.le⟩ := rfl
    have hsucc : m.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt m k hi_lt
    rw [← hk_cast, ← hsucc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  ext x
  simp only [BoundedDensity.toFun_eq_coe, predDensity_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [mixPartialLik]
  simp_rw [hlik_eq]

private lemma integrable_log_div_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (lo hi : ℝ) (hlo : 0 < lo) (hf_lo : ∀ ω, lo ≤ f ω) (hf_hi : ∀ ω, f ω ≤ hi)
    (hg_lo : ∀ ω, lo ≤ g ω) (hg_hi : ∀ ω, g ω ≤ hi) :
    Integrable (fun ω ↦ Real.log (f ω / g ω)) μ := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    have hhi : 0 < hi := lt_of_lt_of_le hlo ((hf_lo ω₀).trans (hf_hi ω₀))
    let B : ℝ := |Real.log (lo / hi)| + |Real.log (hi / lo)|
    refine (integrable_const B).mono' (hf_meas.div hg_meas).log.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 : lo / hi ≤ f ω / g ω :=
      div_le_div₀ (hlo.le.trans (hf_lo ω)) (hf_lo ω) (lt_of_lt_of_le hlo (hg_lo ω)) (hg_hi ω)
    have h2 : f ω / g ω ≤ hi / lo := div_le_div₀ hhi.le (hf_hi ω) hlo (hg_lo ω)
    have hpos1 : 0 < lo / hi := div_pos hlo hhi
    have hpos2 : 0 < f ω / g ω :=
      div_pos (lt_of_lt_of_le hlo (hf_lo ω)) (lt_of_lt_of_le hlo (hg_lo ω))
    have hlog1 := Real.log_le_log hpos1 h1
    have hlog2 := Real.log_le_log hpos2 h2
    constructor
    · linarith [neg_abs_le (Real.log (lo / hi)), abs_nonneg (Real.log (hi / lo))]
    · linarith [le_abs_self (Real.log (hi / lo)), abs_nonneg (Real.log (lo / hi))]
  · exact (integrable_zero _ _ μ).congr (ae_of_all _ fun ω ↦ False.elim (hΩ ⟨ω⟩))

/-- **Proposition 2 (`\label{up}`, finite-cover predictive estimator bound)**: given a convex
subset `P` of bounded densities and a nonempty finite subset `G ⊆ P`, the averaged Bayes
predictive density estimator `tildeQ` is measurable, takes values in `P`, and satisfies
`expectedHellingerRisk p t tildeQ ≤ t⁻¹ * K(p(X^t) ‖ q_G(X^t))` for every `p : BoundedDensity a b M`
and `1 ≤ t`. -/
theorem proposition_2_finite_cover {a b M : ℝ} (hab : a < b)
    {P : Set (BoundedDensity a b M)}
    (hconv : Convex ℝ ((fun p : BoundedDensity a b M ↦ (p : Set.Icc a b → ℝ)) '' P))
    {G : Finset (BoundedDensity a b M)} (hGP : (↑G : Set (BoundedDensity a b M)) ⊆ P)
    (hG : G.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    ∃ tildeQ : (Fin t → Set.Icc a b) → BoundedDensity a b M,
      Measurable tildeQ ∧
      (∀ xs, tildeQ xs ∈ P) ∧
      ∀ p : BoundedDensity a b M,
        expectedHellingerRisk p t tildeQ ≤
          (t : ℝ)⁻¹ * (InformationTheory.klDiv (p.iidMeasure t)
            (InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t))).toReal := by
  cases t with
  | zero => omega
  | succ n =>
    have : Fact (a < b) := ⟨hab⟩
    let ν₀ := intervalLebesgue a b
    let feat : (Fin (n + 1) → Set.Icc a b) → (Fin (n + 1) × G → ℝ) :=
      fun xs p ↦ p.2.1 (xs p.1)
    have hfeat_meas : Measurable feat :=
      measurable_pi_iff.mpr fun ⟨i, q⟩ ↦ q.1.measurable_toFun.comp (measurable_pi_apply i)
    let tildeQ : (Fin (n + 1) → Set.Icc a b) → BoundedDensity a b M :=
      fun xs ↦ bayesCombDensity hab hG n (feat xs)
    have htilde_meas : Measurable tildeQ :=
      (continuous_bayesCombDensity hab hG n).measurable.comp hfeat_meas
    have htilde_mem : ∀ xs, tildeQ xs ∈ P := fun xs ↦ by
      have hpred_mem : ∀ m : Fin (n + 1),
          (predDensity hab hG n m xs : Set.Icc a b → ℝ) ∈
            (fun p : BoundedDensity a b M ↦ (p : Set.Icc a b → ℝ)) '' P := fun m ↦ by
        have heq : (predDensity hab hG n m xs : Set.Icc a b → ℝ) =
            ∑ q ∈ G, (partialLik m.1 m.2.le q xs / mixPartialLik G m.1 m.2.le xs) •
              (q : Set.Icc a b → ℝ) := by
          ext x; simp [predDensity_apply]
        rw [heq]
        refine hconv.sum_mem
          (fun q _ ↦ div_nonneg (partialLik_pos hab m.1 m.2.le q xs).le
            (mixPartialLik_pos hab hG m.1 m.2.le xs).le)
          (by rw [← Finset.sum_div]; exact div_self (mixPartialLik_pos hab hG m.1 m.2.le xs).ne')
          (fun q hq ↦ ⟨q, hGP hq, rfl⟩)
      have hcomb_eq : (tildeQ xs : Set.Icc a b → ℝ) =
          ∑ m : Fin (n + 1), ((n + 1 : ℝ))⁻¹ • (predDensity hab hG n m xs : Set.Icc a b → ℝ) := by
        ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact bayesCombDensity_feat_apply hab hG n xs x
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmem_img : (tildeQ xs : Set.Icc a b → ℝ) ∈
          (fun p : BoundedDensity a b M ↦ (p : Set.Icc a b → ℝ)) '' P := by
        rw [hcomb_eq]
        refine hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hpos.le) ?_ (fun m _ ↦ hpred_mem m)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; exact mul_inv_cancel₀ hpos.ne'
      obtain ⟨p', hp'P, hp'_eq⟩ := hmem_img
      exact DFunLike.ext _ _ (fun x ↦ congrFun hp'_eq x) ▸ hp'P
    refine ⟨tildeQ, htilde_meas, htilde_mem, fun p ↦ ?_⟩
    have hM : 0 < M := p.pos_M hab; have hM_inv : 0 < M⁻¹ := inv_pos.mpr hM
    have hkl_int_r : ∀ r : BoundedDensity a b M,
        Integrable (fun x : Set.Icc a b ↦ p x * Real.log (p x / r x)) ν₀ := fun r ↦ by
      have hm_r : StronglyMeasurable (fun x : Set.Icc a b ↦ p x * Real.log (p x / r x)) :=
        (p.measurable_toFun.mul (p.measurable_toFun.div r.measurable_toFun).log).stronglyMeasurable
      refine (integrable_const (M * (|Real.log (M⁻¹ / M)| + |Real.log (M / M⁻¹)|))).mono'
        hm_r.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg hab x)]
      refine mul_le_mul (p.upper_bound_coe x) ?_ (abs_nonneg _) hM.le
      rw [abs_le]
      have h1 : M⁻¹ / M ≤ p x / r x :=
        div_le_div₀ (p.nonneg hab x) (p.lower_bound_coe x) (r.pos hab x) (r.upper_bound_coe x)
      have h2 : p x / r x ≤ M / M⁻¹ :=
        div_le_div₀ hM.le (p.upper_bound_coe x) hM_inv (r.lower_bound_coe x)
      have hlog1 := Real.log_le_log (div_pos hM_inv hM) h1
      have hlog2 := Real.log_le_log (div_pos (p.pos hab x) (r.pos hab x)) h2
      constructor
      · linarith [neg_abs_le (Real.log (M⁻¹ / M)), abs_nonneg (Real.log (M / M⁻¹))]
      · linarith [le_abs_self (Real.log (M / M⁻¹)), abs_nonneg (Real.log (M⁻¹ / M))]
    have hpred_meas : ∀ m : Fin (n + 1),
        Measurable (fun z : (Fin (n + 1) → Set.Icc a b) × Set.Icc a b ↦
          predDensity hab hG n m z.1 z.2) := fun m ↦ by
      simp_rw [predDensity_apply]
      refine Finset.measurable_sum G fun q _ ↦ Measurable.mul ?_
        (q.measurable_toFun.comp measurable_snd)
      refine Measurable.div ?_ ?_
      · exact Finset.measurable_prod Finset.univ fun i _ ↦
          q.measurable_toFun.comp ((measurable_pi_apply _).comp measurable_fst)
      · exact Finset.measurable_sum G fun q' _ ↦
          Finset.measurable_prod Finset.univ fun i _ ↦
            q'.measurable_toFun.comp ((measurable_pi_apply _).comp measurable_fst)
    have hpred_diag_meas : ∀ m : Fin (n + 1),
        Measurable (fun xs : Fin (n + 1) → Set.Icc a b ↦
          predDensity hab hG n m xs (xs m)) := fun m ↦ by
      simp_rw [predDensity_apply]
      refine Finset.measurable_sum G fun q _ ↦ Measurable.mul ?_
        (q.measurable_toFun.comp (measurable_pi_apply m))
      refine Measurable.div ?_ ?_
      · exact Finset.measurable_prod Finset.univ fun i _ ↦
          q.measurable_toFun.comp (measurable_pi_apply _)
      · exact Finset.measurable_sum G fun q' _ ↦
          Finset.measurable_prod Finset.univ fun i _ ↦
            q'.measurable_toFun.comp (measurable_pi_apply _)
    have hkl_pred_int : ∀ m : Fin (n + 1),
        Integrable (fun xs : Fin (n + 1) → Set.Icc a b ↦
          klDivDensity p (predDensity hab hG n m xs)) (p.iidMeasure (n + 1)) := fun m ↦ by
      let B : ℝ := M * (|Real.log (M⁻¹ / M)| + |Real.log (M / M⁻¹)|) * (b - a)
      have hmeas_int : Measurable (fun xs : Fin (n + 1) → Set.Icc a b ↦
          ∫ x : Set.Icc a b,
            p x * Real.log (p x / predDensity hab hG n m xs x) ∂(intervalLebesgue a b)) := by
        refine StronglyMeasurable.measurable ?_
        refine MeasureTheory.StronglyMeasurable.integral_prod_right'
          (f := fun z : (Fin (n + 1) → Set.Icc a b) × Set.Icc a b ↦
            p z.2 * Real.log (p z.2 / predDensity hab hG n m z.1 z.2)) ?_
        exact (Measurable.mul (p.measurable_toFun.comp measurable_snd)
          ((p.measurable_toFun.comp measurable_snd).div (hpred_meas m)).log).stronglyMeasurable
      have hcongr : (fun xs ↦ klDivDensity p (predDensity hab hG n m xs)) =
          fun xs ↦ ∫ x : Set.Icc a b,
            p x * Real.log (p x / predDensity hab hG n m xs x) ∂(intervalLebesgue a b) :=
        funext fun xs ↦ klDivDensity_eq_integral_log hab p (predDensity hab hG n m xs)
      rw [hcongr]
      refine (integrable_const B).mono' hmeas_int.aestronglyMeasurable (ae_of_all _ fun xs ↦ ?_)
      rw [Real.norm_of_nonneg (klDivDensity_eq_integral_log hab p _ ▸ klDivDensity_nonneg p _)]
      calc ∫ x : Set.Icc a b,
            p x * Real.log (p x / predDensity hab hG n m xs x) ∂(intervalLebesgue a b)
          ≤ ∫ _x : Set.Icc a b,
              (M * (|Real.log (M⁻¹ / M)| + |Real.log (M / M⁻¹)|)) ∂(intervalLebesgue a b) := by
            refine integral_mono (hkl_int_r _) (integrable_const _) fun x ↦ ?_
            have hle := le_abs_self (p x * Real.log (p x / predDensity hab hG n m xs x))
            rw [abs_mul, abs_of_nonneg (p.nonneg hab x)] at hle
            refine hle.trans (mul_le_mul (p.upper_bound_coe x) ?_ (abs_nonneg _) hM.le)
            rw [abs_le]
            have h1 : M⁻¹ / M ≤ p x / predDensity hab hG n m xs x :=
              div_le_div₀ (p.nonneg hab x) (p.lower_bound_coe x)
                ((predDensity hab hG n m xs).pos hab x)
                ((predDensity hab hG n m xs).upper_bound_coe x)
            have h2 : p x / predDensity hab hG n m xs x ≤ M / M⁻¹ :=
              div_le_div₀ hM.le (p.upper_bound_coe x) hM_inv
                ((predDensity hab hG n m xs).lower_bound_coe x)
            have hlog1 := Real.log_le_log (div_pos hM_inv hM) h1
            have hlog2 := Real.log_le_log
              (div_pos (p.pos hab x) ((predDensity hab hG n m xs).pos hab x)) h2
            constructor
            · linarith [neg_abs_le (Real.log (M⁻¹ / M)), abs_nonneg (Real.log (M / M⁻¹))]
            · linarith [le_abs_self (Real.log (M / M⁻¹)), abs_nonneg (Real.log (M⁻¹ / M))]
        _ = B := by
            rw [integral_const, smul_eq_mul, intervalLebesgue_real_univ_of_le hab.le]
            dsimp only [B]; ring
    have hpt_jensen : ∀ xs : Fin (n + 1) → Set.Icc a b,
        hellingerSqDensity p (tildeQ xs) ≤
          ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), klDivDensity p (predDensity hab hG n m xs) := by
      intro xs
      have hhell_le : hellingerSqDensity p (tildeQ xs) ≤ klDivDensity p (tildeQ xs) := by
        rw [← hellingerDistDensity_sq, ← klDistDensity_sq]
        exact pow_le_pow_left₀ (hellingerDistDensity_nonneg p _)
          (hellingerDistDensity_le_klDistDensity hab p _) 2
      refine hhell_le.trans ?_
      rw [klDivDensity_eq_integral_log hab p (tildeQ xs)]
      simp_rw [klDivDensity_eq_integral_log hab p (predDensity hab hG n _ xs)]
      rw [← integral_finset_sum' _ Finset.univ (fun m _ ↦ hkl_int_r (predDensity hab hG n m xs)),
        ← integral_const_mul]
      refine integral_mono (hkl_int_r (tildeQ xs))
        ((integrable_finset_sum' _ Finset.univ fun m _ ↦ hkl_int_r _).const_mul _) fun x ↦ ?_
      have hlog_avg := log_average_ge_average_log
        (fun m : Fin (n + 1) ↦ predDensity hab hG n m xs x)
        (fun m ↦ (predDensity hab hG n m xs).pos hab x)
      have htilde_x : tildeQ xs x =
          ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1), predDensity hab hG n m xs x :=
        bayesCombDensity_feat_apply hab hG n xs x
      have hpx_nn : 0 ≤ p x := p.nonneg hab x; have hpx_pos : 0 < p x := p.pos hab x
      have htilde_pos : 0 < tildeQ xs x := (tildeQ xs).pos hab x
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc p x * Real.log (p x / tildeQ xs x)
          = p x * (Real.log (p x) - Real.log (tildeQ xs x)) := by
            rw [Real.log_div hpx_pos.ne' htilde_pos.ne']
        _ ≤ p x * (Real.log (p x) - ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1),
              Real.log (predDensity hab hG n m xs x)) := by
            refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hpx_nn
            rwa [htilde_x]
        _ = ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1),
              p x * Real.log (p x / predDensity hab hG n m xs x) := by
            have h1 : Real.log (p x) =
                ((n + 1 : ℝ))⁻¹ * ∑ _m : Fin (n + 1), Real.log (p x) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
            rw [h1, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (p x),
              mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Real.log_div hpx_pos.ne' ((predDensity hab hG n m xs).pos hab x).ne']
    have hfubini : ∀ m : Fin (n + 1),
        (∫ xs : Fin (n + 1) → Set.Icc a b,
          klDivDensity p (predDensity hab hG n m xs) ∂(p.iidMeasure (n + 1))) =
        ∫ xs : Fin (n + 1) → Set.Icc a b,
          Real.log (p (xs m) / predDensity hab hG n m xs (xs m)) ∂(p.iidMeasure (n + 1)) := by
      intro m
      let e_m := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Set.Icc a b) m
      let μ_prod : Measure (Set.Icc a b × (Fin n → Set.Icc a b)) :=
        p.toMeasure.prod (p.iidMeasure n)
      have hmp : MeasurePreserving e_m.symm μ_prod (p.iidMeasure (n + 1)) := by
        dsimp only [μ_prod]
        rw [BoundedDensity.iidMeasure_def, BoundedDensity.iidMeasure_def]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ p.toMeasure) m).symm
      let x₀ : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
      let ins₀ : (Fin n → Set.Icc a b) → (Fin (n + 1) → Set.Icc a b) :=
        fun ys' ↦ Fin.insertNth m x₀ ys'
      have hins_eq : ∀ z : Set.Icc a b × (Fin n → Set.Icc a b),
          predDensity hab hG n m (e_m.symm z) = predDensity hab hG n m (ins₀ z.2) := fun z ↦ by
        change predDensity hab hG n m (Fin.insertNth m z.1 z.2) =
          predDensity hab hG n m (Fin.insertNth m x₀ z.2)
        exact predDensity_insertNth_indep hab hG n m z.1 x₀ z.2
      have hcoord_eq : ∀ z : Set.Icc a b × (Fin n → Set.Icc a b), (e_m.symm z) m = z.1 := fun z ↦
        Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ Set.Icc a b) m z.1 z.2
      have hkl_meas : Measurable (fun xs : Fin (n + 1) → Set.Icc a b ↦
          klDivDensity p (predDensity hab hG n m xs)) := by
        have hcongr : (fun xs ↦ klDivDensity p (predDensity hab hG n m xs)) =
            fun xs ↦ ∫ x : Set.Icc a b, p x * Real.log (p x / predDensity hab hG n m xs x) ∂ν₀ :=
          funext fun xs ↦ klDivDensity_eq_integral_log hab p (predDensity hab hG n m xs)
        rw [hcongr]
        have hm_integrand : StronglyMeasurable
            (fun z : (Fin (n + 1) → Set.Icc a b) × Set.Icc a b ↦
              p z.2 * Real.log (p z.2 / predDensity hab hG n m z.1 z.2)) :=
          (Measurable.mul (p.measurable_toFun.comp measurable_snd)
            ((p.measurable_toFun.comp measurable_snd).div (hpred_meas m)).log).stronglyMeasurable
        exact (MeasureTheory.StronglyMeasurable.integral_prod_right' hm_integrand).measurable
      have hlog_meas : Measurable (fun xs : Fin (n + 1) → Set.Icc a b ↦
          Real.log (p (xs m) / predDensity hab hG n m xs (xs m))) :=
        ((p.measurable_toFun.comp (measurable_pi_apply m)).div (hpred_diag_meas m)).log
      have hlog_int_prod : Integrable (fun z : Set.Icc a b × (Fin n → Set.Icc a b) ↦
          Real.log (p z.1 / predDensity hab hG n m (ins₀ z.2) z.1)) μ_prod := by
        have hins_meas : Measurable ins₀ := by
          refine measurable_pi_iff.mpr fun j ↦ ?_
          by_cases hjm : j = m
          · subst hjm
            have heq : (fun ys' : Fin n → Set.Icc a b ↦ ins₀ ys' j) = fun _ ↦ x₀ :=
              funext fun ys' ↦
                Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ Set.Icc a b) j x₀ ys'
            rw [heq]; exact measurable_const
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjm
            have heq : (fun ys' : Fin n → Set.Icc a b ↦ ins₀ ys' (m.succAbove k)) =
                fun ys' ↦ ys' k :=
              funext fun ys' ↦
                Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ Set.Icc a b) m x₀ ys' k
            rw [heq]; exact measurable_pi_apply k
        have h2 : Measurable (fun z : Set.Icc a b × (Fin n → Set.Icc a b) ↦
            predDensity hab hG n m (ins₀ z.2) z.1) := by
          simp_rw [predDensity_apply]
          refine Finset.measurable_sum G fun q _ ↦ Measurable.mul ?_
            (q.measurable_toFun.comp measurable_fst)
          refine Measurable.div ?_ ?_
          · exact Finset.measurable_prod Finset.univ fun i _ ↦
              q.measurable_toFun.comp ((measurable_pi_apply _).comp (hins_meas.comp measurable_snd))
          · refine Finset.measurable_sum G fun q' _ ↦
              Finset.measurable_prod Finset.univ fun i _ ↦ ?_
            exact q'.measurable_toFun.comp
              ((measurable_pi_apply _).comp (hins_meas.comp measurable_snd))
        exact integrable_log_div_bounded μ_prod (p.measurable_toFun.comp measurable_fst) h2
          (M⁻¹) M hM_inv (fun z ↦ p.lower_bound_coe z.1) (fun z ↦ p.upper_bound_coe z.1)
          (fun z ↦ (predDensity hab hG n m (ins₀ z.2)).lower_bound_coe z.1)
          (fun z ↦ (predDensity hab hG n m (ins₀ z.2)).upper_bound_coe z.1)
      have hlhs : (∫ xs : Fin (n + 1) → Set.Icc a b,
          klDivDensity p (predDensity hab hG n m xs) ∂(p.iidMeasure (n + 1))) =
          ∫ ys' : Fin n → Set.Icc a b,
            (∫ y : Set.Icc a b, Real.log (p y / predDensity hab hG n m (ins₀ ys') y) ∂p.toMeasure)
              ∂(p.iidMeasure n) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hkl_meas.aestronglyMeasurable]
        have hcongr_kl : (fun z : Set.Icc a b × (Fin n → Set.Icc a b) ↦
            klDivDensity p (predDensity hab hG n m (e_m.symm z))) =
            fun z ↦ klDivDensity p (predDensity hab hG n m (ins₀ z.2)) :=
          funext fun z ↦ congrArg (klDivDensity p) (hins_eq z)
        rw [hcongr_kl, integral_prod (fun z : Set.Icc a b × (Fin n → Set.Icc a b) ↦
          klDivDensity p (predDensity hab hG n m (ins₀ z.2)))
          (hmp.integrable_comp_emb e_m.symm.measurableEmbedding |>.mpr (hkl_pred_int m) |>.congr
            (ae_of_all _ fun z ↦ congrArg (klDivDensity p) (hins_eq z)))]
        simp only [integral_const, probReal_univ, one_smul]
        refine integral_congr_ae (ae_of_all _ fun ys' ↦ ?_)
        dsimp only
        rw [klDivDensity_eq_integral_log hab p (predDensity hab hG n m (ins₀ ys')),
          BoundedDensity.toMeasure_def]
        simp_rw [← BoundedDensity.toFun_eq_coe]
        rw [integral_withDensity_eq_integral_toReal_smul p.measurable_toFun.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [BoundedDensity.toFun_eq_coe, ENNReal.toReal_ofReal (p.nonneg hab y), smul_eq_mul]
      have hrhs : (∫ xs : Fin (n + 1) → Set.Icc a b,
          Real.log (p (xs m) / predDensity hab hG n m xs (xs m)) ∂(p.iidMeasure (n + 1))) =
          ∫ ys' : Fin n → Set.Icc a b,
            (∫ y : Set.Icc a b, Real.log (p y / predDensity hab hG n m (ins₀ ys') y) ∂p.toMeasure)
              ∂(p.iidMeasure n) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hlog_meas.aestronglyMeasurable]
        have hcongr_z : (fun z : Set.Icc a b × (Fin n → Set.Icc a b) ↦
            Real.log (p ((e_m.symm z) m) / predDensity hab hG n m (e_m.symm z) ((e_m.symm z) m))) =
            fun z ↦ Real.log (p z.1 / predDensity hab hG n m (ins₀ z.2) z.1) := by
          ext z; rw [hcoord_eq, hins_eq]
        rw [hcongr_z, integral_prod_symm _ hlog_int_prod]
      exact hlhs.trans hrhs.symm
    have htele : ∀ xs : Fin (n + 1) → Set.Icc a b,
        (∑ m : Fin (n + 1), Real.log (p (xs m) / predDensity hab hG n m xs (xs m))) =
          Real.log (p.prodDensity (n + 1) xs / mixtureProdDensity G (n + 1) xs) := by
      intro xs
      rw [← log_prod_fin_of_pos _ (fun m ↦ div_pos (p.pos hab (xs m))
        ((predDensity hab hG n m xs).pos hab (xs m)))]
      congr 1
      rw [Finset.prod_div_distrib, ← BoundedDensity.prodDensity_def]
      congr 1
      let Z : ℕ → ℝ := fun k ↦ if hk : k ≤ n + 1 then mixPartialLik G k hk xs else 1
      have hZ_pos : ∀ k ≤ n + 1, 0 < Z k := fun k hk ↦ by
        simp only [Z, hk, ↓reduceDIte]; exact mixPartialLik_pos hab hG k hk xs
      have hstep_eq : ∀ m : Fin (n + 1),
          predDensity hab hG n m xs (xs m) = Z (m.1 + 1) / Z m.1 := fun m ↦ by
        rw [predDensity_at_coord hab hG n m xs]
        have hm1 : m.1 + 1 ≤ n + 1 := m.2
        simp only [Z, hm1, m.2.le, ↓reduceDIte]
      simp_rw [hstep_eq]
      rw [prod_div_succ Z (fun k hk ↦ (hZ_pos k hk).ne')]
      simp only [Z, le_rfl, Nat.zero_le, ↓reduceDIte, mixPartialLik_zero,
        mixtureProdDensity, div_eq_inv_mul]
      congr 1
    have hlog_int_m : ∀ m : Fin (n + 1),
        Integrable (fun xs : Fin (n + 1) → Set.Icc a b ↦
          Real.log (p (xs m) / predDensity hab hG n m xs (xs m))) (p.iidMeasure (n + 1)) :=
      fun m ↦ integrable_log_div_bounded (p.iidMeasure (n + 1))
        (p.measurable_toFun.comp (measurable_pi_apply m)) (hpred_diag_meas m) (M⁻¹) M hM_inv
        (fun xs ↦ p.lower_bound_coe (xs m)) (fun xs ↦ p.upper_bound_coe (xs m))
        (fun xs ↦ (predDensity hab hG n m xs).lower_bound_coe (xs m))
        (fun xs ↦ (predDensity hab hG n m xs).upper_bound_coe (xs m))
    calc expectedHellingerRisk p (n + 1) tildeQ
        = ∫ xs : Fin (n + 1) → Set.Icc a b,
            hellingerSqDensity p (tildeQ xs) ∂(p.iidMeasure (n + 1)) :=
          expectedHellingerRisk_def p (n + 1) tildeQ
      _ ≤ ∫ xs : Fin (n + 1) → Set.Icc a b,
            (((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1),
              klDivDensity p (predDensity hab hG n m xs)) ∂(p.iidMeasure (n + 1)) :=
          integral_mono (integrable_hellingerSq_comp hab p (p.iidMeasure (n + 1)) htilde_meas)
            ((integrable_finset_sum' _ Finset.univ fun m _ ↦ hkl_pred_int m).const_mul _)
            hpt_jensen
      _ = ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1),
            ∫ xs : Fin (n + 1) → Set.Icc a b,
              klDivDensity p (predDensity hab hG n m xs) ∂(p.iidMeasure (n + 1)) := by
          rw [integral_const_mul,
            integral_finset_sum' _ Finset.univ (fun m _ ↦ hkl_pred_int m)]
      _ = ((n + 1 : ℝ))⁻¹ * ∑ m : Fin (n + 1),
            ∫ xs : Fin (n + 1) → Set.Icc a b,
              Real.log (p (xs m) / predDensity hab hG n m xs (xs m)) ∂(p.iidMeasure (n + 1)) := by
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ hfubini m
      _ = ((n + 1 : ℝ))⁻¹ * ∫ xs : Fin (n + 1) → Set.Icc a b,
            (∑ m : Fin (n + 1), Real.log (p (xs m) / predDensity hab hG n m xs (xs m)))
              ∂(p.iidMeasure (n + 1)) := by
          rw [integral_finset_sum' _ Finset.univ (fun m _ ↦ hlog_int_m m)]
      _ = ((n + 1 : ℝ))⁻¹ * ∫ xs : Fin (n + 1) → Set.Icc a b,
            Real.log (p.prodDensity (n + 1) xs / mixtureProdDensity G (n + 1) xs)
              ∂(p.iidMeasure (n + 1)) := by
          congr 1; exact integral_congr_ae (ae_of_all _ htele)
      _ = (((n + 1 : ℕ) : ℝ))⁻¹ * (InformationTheory.klDiv (p.iidMeasure (n + 1))
            (InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure (n + 1)))).toReal := by
          rw [toReal_klDiv_iidMeasure_uniformMixture hab p hG (n + 1), Nat.cast_succ]

/-- **Proposition 2 (`\label{up}`, Yang–Barron minimax upper bound)**: if `P` is convex,
`1 ≤ t`, and `klCoveringNumber ε P ≠ ⊤`, then
`minimaxRiskSet P t ≤ ε^2 + t⁻¹ * Real.log ((klCoveringNumber ε P).toNat : ℝ)`.
(Holds for all `ε : ℝ`, generalizing the source's `ε > 0` hypothesis to `ε = 0` on finite
classes.) -/
theorem proposition_2 {a b M ε : ℝ} (hab : a < b)
    {P : Set (BoundedDensity a b M)}
    (hconv : Convex ℝ ((fun p : BoundedDensity a b M ↦ (p : Set.Icc a b → ℝ)) '' P))
    (hcov : klCoveringNumber ε P ≠ ⊤) {t : ℕ} (ht : 1 ≤ t) :
    minimaxRiskSet P t ≤
      ε ^ 2 + (t : ℝ)⁻¹ * Real.log ((klCoveringNumber ε P).toNat : ℝ) := by
  rcases P.eq_empty_or_nonempty with rfl | hP_ne
  · have h0 : minimaxRiskSet (∅ : Set (BoundedDensity a b M)) t = 0 := by
      rw [minimaxRiskSet_def]
      have hemp : {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
          Measurable est ∧ (∀ xs, est xs ∈ (∅ : Set (BoundedDensity a b M))) ∧
            r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' ∅)} = ∅ := by
        ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro est _ hmem _
        exact hmem (fun _ ↦ ⟨a, left_mem_Icc.mpr hab.le⟩)
      rw [hemp, Real.sInf_empty]
    have hcov0 : klCoveringNumber ε (∅ : Set (BoundedDensity a b M)) = 0 := by
      rw [klCoveringNumber_def]
      refine le_antisymm ?_ zero_le
      exact (iInf_le_of_le (∅ : Set (BoundedDensity a b M)) (iInf_le_of_le (Set.empty_subset _)
        (iInf_le_of_le (fun p hp ↦ False.elim hp) le_rfl))).trans_eq (by simp)
    rw [h0, hcov0]
    simp only [ENat.toNat_zero, Nat.cast_zero, Real.log_zero, mul_zero, add_zero]
    exact sq_nonneg ε
  · obtain ⟨G, hGP, hG_card, hG_cov⟩ := exists_finset_klCover hcov
    have hG_ne : G.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hP_ne
      obtain ⟨q₀, hq₀, _⟩ := hG_cov p₀ hp₀
      exact ⟨q₀, hq₀⟩
    obtain ⟨tildeQ, htilde_meas, htilde_mem, htilde_risk⟩ :=
      proposition_2_finite_cover hab hconv hGP hG_ne ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsup_le : sSup ((fun p ↦ expectedHellingerRisk p t tildeQ) '' P) ≤
        ε ^ 2 + (t : ℝ)⁻¹ * Real.log ((klCoveringNumber ε P).toNat : ℝ) := by
      refine csSup_le (hP_ne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q₀, hq₀, hdist⟩ := hG_cov p hp
      have hsq : klDistDensity p q₀ ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (klDistDensity_nonneg p q₀) hdist 2
      calc expectedHellingerRisk p t tildeQ
          ≤ (t : ℝ)⁻¹ * (InformationTheory.klDiv (p.iidMeasure t)
              (InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t))).toReal :=
            htilde_risk p
        _ ≤ (t : ℝ)⁻¹ * (Real.log (G.card : ℝ) + (t : ℝ) * klDistDensity p q₀ ^ 2) :=
            mul_le_mul_of_nonneg_left (lemma_1_mixture_kl_bound hab p G hq₀ t)
              (inv_nonneg.mpr ht_pos.le)
        _ ≤ (t : ℝ)⁻¹ * (Real.log ((klCoveringNumber ε P).toNat : ℝ) + (t : ℝ) * ε ^ 2) := by
            rw [hG_card]
            exact mul_le_mul_of_nonneg_left
              (by linarith [mul_le_mul_of_nonneg_left hsq ht_pos.le])
              (inv_nonneg.mpr ht_pos.le)
        _ = ε ^ 2 + (t : ℝ)⁻¹ * Real.log ((klCoveringNumber ε P).toNat : ℝ) := by
            field_simp [ht_pos.ne']
            ring
    have hbdd_below : BddBelow {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
        Measurable est ∧ (∀ xs, est xs ∈ P) ∧
          r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} := by
      refine ⟨0, ?_⟩
      rintro r ⟨est, _, _, rfl⟩
      exact Real.sSup_nonneg fun y ⟨q, _, hq⟩ ↦ hq ▸ expectedHellingerRisk_nonneg q t est
    rw [minimaxRiskSet_def]
    exact (csInf_le hbdd_below ⟨tildeQ, htilde_meas, htilde_mem, rfl⟩).trans hsup_le

end Proposition2

/-! ### 2. Yang–Barron Fano Minimax Lower Bound (Proposition 3) -/

section Proposition3

/-- **Proposition 3 (`\label{down}`, finite packing/covering form)**: given a finite
$\xi$-packing `D ⊆ P` in `hellingerDistDensity` with `2 ≤ D.card` and `0 < ξ`, and a nonempty
finite $\varepsilon$-cover `G` of `P` in `klDistDensity`, the minimax squared Hellinger risk is
bounded below by `(ξ^2 / 4) * (1 - (log |G| + t * ε^2 + log 2) / log |D|)`. -/
theorem proposition_3_finite_packing {a b M ε ξ : ℝ} (hab : a < b) (hξ : 0 < ξ)
    {P : Set (BoundedDensity a b M)}
    {D : Finset (BoundedDensity a b M)} (hDP : (↑D : Set (BoundedDensity a b M)) ⊆ P)
    (hD_card : 2 ≤ D.card)
    (hD_sep : ∀ c₁ ∈ D, ∀ c₂ ∈ D, c₁ ≠ c₂ → ξ ≤ hellingerDistDensity c₁ c₂)
    {G : Finset (BoundedDensity a b M)} (hG : G.Nonempty)
    (hcov : ∀ p ∈ P, ∃ q ∈ G, klDistDensity p q ≤ ε) (t : ℕ) :
    (ξ ^ 2 / 4) *
        (1 - (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 + Real.log 2) / Real.log (D.card : ℝ)) ≤
      minimaxRiskSet P t := by
  classical
  have : Fact (a < b) := ⟨hab⟩
  set nD : ℕ := D.card
  have hnD : 2 ≤ nD := hD_card
  have hnD_pos : 0 < nD := by omega
  have : Nonempty (Fin nD) := Fin.pos_iff_nonempty.mp hnD_pos
  let e : Fin nD ≃ D := D.equivFin.symm
  have he_mem : ∀ i : Fin nD, (e i).1 ∈ P := fun i ↦ hDP (e i).2
  have hP_ne : P.Nonempty := ⟨(e ⟨0, hnD_pos⟩).1, he_mem ⟨0, hnD_pos⟩⟩
  let P_min : BoundedDensity a b M → ℕ → Prop := fun q k ↦
    ∃ hk : k < nD, ∀ j : Fin nD, dist (e ⟨k, hk⟩).1 q ≤ dist (e j).1 q
  have h_ex : ∀ q : BoundedDensity a b M, ∃ k : ℕ, P_min q k := fun q ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin nD ↦ dist (e i).1 q) ⟨⟨0, hnD_pos⟩, Finset.mem_univ _⟩
    exact ⟨i.1, i.2, fun j ↦ hi j (Finset.mem_univ j)⟩
  let idx : BoundedDensity a b M → Fin nD := fun q ↦
    ⟨Nat.find (h_ex q), (Nat.find_spec (h_ex q)).1⟩
  have hidx_min : ∀ (q : BoundedDensity a b M) (j : Fin nD),
      dist (e (idx q)).1 q ≤ dist (e j).1 q := fun q j ↦
    (Nat.find_spec (h_ex q)).2 j
  have hidx_meas : Measurable idx := by
    refine measurable_to_countable' fun i₀ ↦ ?_
    let S : Fin nD → Fin nD → Set (BoundedDensity a b M) := fun i j ↦
      {q | dist (e i).1 q ≤ dist (e j).1 q}
    have hS_meas : ∀ i j : Fin nD, MeasurableSet (S i j) := fun i j ↦
      measurableSet_le (continuous_const.dist continuous_id).measurable
        (continuous_const.dist continuous_id).measurable
    have hpre : idx ⁻¹' {i₀} =
        (⋂ j : Fin nD, S i₀ j) ∩
          ⋂ m : Fin i₀.1, (⋂ j : Fin nD, S ⟨m.1, Nat.lt_trans m.2 i₀.2⟩ j)ᶜ := by
      ext q
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff, S,
        mem_ofPred_eq]
      constructor
      · intro hq
        have hfind : Nat.find (h_ex q) = i₀.1 := congrArg Fin.val hq
        rw [Nat.find_eq_iff] at hfind
        refine ⟨fun j ↦ ?_, fun m hm ↦ ?_⟩
        · obtain ⟨hk, hmin⟩ := hfind.1
          exact hmin j
        · exact hfind.2 m.1 m.2 ⟨Nat.lt_trans m.2 i₀.2, hm⟩
      · rintro ⟨h1, h2⟩
        apply Fin.ext
        rw [Nat.find_eq_iff]
        refine ⟨⟨i₀.2, h1⟩, fun m hm hpm ↦ ?_⟩
        obtain ⟨_, hmin⟩ := hpm
        exact h2 ⟨m, hm⟩ hmin
    rw [hpre]
    exact (MeasurableSet.iInter fun j ↦ hS_meas i₀ j).inter
      (MeasurableSet.iInter fun m ↦ (MeasurableSet.iInter fun j ↦ hS_meas _ j).compl)
  have hbdd_below : BddBelow {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
      Measurable est ∧ (∀ xs, est xs ∈ P) ∧
        r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨est, _, _, rfl⟩
    exact Real.sSup_nonneg fun y ⟨q, _, hq⟩ ↦ hq ▸ expectedHellingerRisk_nonneg q t est
  have hne_set : {r : ℝ | ∃ est : (Fin t → Set.Icc a b) → BoundedDensity a b M,
      Measurable est ∧ (∀ xs, est xs ∈ P) ∧
        r = sSup ((fun p ↦ expectedHellingerRisk p t est) '' P)}.Nonempty :=
    ⟨sSup ((fun p ↦ expectedHellingerRisk p t (fun _ ↦ (e ⟨0, hnD_pos⟩).1)) '' P),
      fun _ ↦ (e ⟨0, hnD_pos⟩).1, measurable_const, fun _ ↦ he_mem ⟨0, hnD_pos⟩, rfl⟩
  rw [minimaxRiskSet_def]
  refine le_csInf hne_set ?_
  rintro r ⟨est, hest, _, rfl⟩
  let gHat : (Fin t → Set.Icc a b) → Fin nD := idx ∘ est
  have hgHat : Measurable gHat := hidx_meas.comp hest
  let Ω := Fin nD × (Fin t → Set.Icc a b)
  let μ_i : Fin nD → Measure Ω := fun i ↦ (Measure.dirac i).prod ((e i).1.iidMeasure t)
  have hμ_prob : ∀ i ∈ (Finset.univ : Finset (Fin nD)), IsProbabilityMeasure (μ_i i) :=
    fun _ _ ↦ inferInstance
  let P_joint : Measure Ω := InformationTheory.uniformMixture Finset.univ μ_i
  have hP_prob : IsProbabilityMeasure P_joint :=
    InformationTheory.isProbabilityMeasure_uniformMixture Finset.univ_nonempty hμ_prob
  have hfst_eq : P_joint.fst =
      (nD : ℝ≥0∞)⁻¹ • ∑ i : Fin nD, Measure.dirac i := by
    ext A _
    rw [Measure.fst_apply .of_discrete, InformationTheory.uniformMixture_apply,
      Finset.card_univ, Fintype.card_fin, smul_apply, smul_eq_mul, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Measure.fst_apply .of_discrete]
    simp [μ_i, Measure.fst]
  have hunif : ∀ x : Fin nD,
      (P_joint.map Prod.fst) {x} = (Fintype.card (Fin nD) : ℝ≥0∞)⁻¹ := fun x ↦ by
    change P_joint.fst {x} = _
    rw [hfst_eq, Fintype.card_fin, smul_apply, smul_eq_mul, sum_apply,
      Finset.sum_eq_single x]
    · simp
    · intro i _ hix
      simp [Measure.dirac_apply' _ (measurableSet_singleton x), Ne.symm hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  let ν₂ : Measure (Fin t → Set.Icc a b) :=
    InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t)
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    InformationTheory.isProbabilityMeasure_uniformMixture hG fun _ _ ↦ inferInstance
  have hprod_sum : (∑ i : Fin nD, Measure.dirac i).prod ν₂ =
      ∑ i : Fin nD, (Measure.dirac i).prod ν₂ := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    simp [Measure.prod_prod, Finset.sum_mul]
  have hprod_fst : P_joint.fst.prod ν₂ =
      (nD : ℝ≥0∞)⁻¹ • ∑ i : Fin nD, (Measure.dirac i).prod ν₂ := by
    rw [hfst_eq, Measure.prod_smul_left, hprod_sum]
  have hkl_coord : ∀ i : Fin nD,
      InformationTheory.klDiv ((e i).1.iidMeasure t) ν₂ ≤
        ENNReal.ofReal (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2) := fun i ↦ by
    obtain ⟨q₀, hq₀, hdist⟩ := hcov (e i).1 (he_mem i)
    have hsq : klDistDensity (e i).1 q₀ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (klDistDensity_nonneg (e i).1 q₀) hdist 2
    have hfin : InformationTheory.klDiv ((e i).1.iidMeasure t) ν₂ ≠ ∞ := by
      have hfin0 : InformationTheory.klDiv ((e i).1.iidMeasure t) (q₀.iidMeasure t) ≠ ∞ := by
        rw [BoundedDensity.iidMeasure_def, BoundedDensity.iidMeasure_def]
        exact InformationTheory.klDiv_pi_const_ne_top (klDiv_toMeasure_ne_top hab q₀ (e i).1)
      exact InformationTheory.klDiv_uniformMixture_ne_top (fun _ _ ↦ inferInstance)
        ⟨q₀, hq₀, hfin0⟩
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (InformationTheory.klDiv ((e i).1.iidMeasure t) ν₂).toReal
        ≤ Real.log (G.card : ℝ) + (t : ℝ) * klDistDensity (e i).1 q₀ ^ 2 :=
          lemma_1_mixture_kl_bound hab (e i).1 G hq₀ t
      _ ≤ Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg t)]
  have hmi_le : InformationTheory.mutualInfo P_joint ≤
      ENNReal.ofReal (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2) := by
    refine (InformationTheory.mutualInfo_le_klDiv_fst_prod P_joint ν₂).trans ?_
    let w : Fin nD → ℝ≥0 := fun _ ↦ (nD : ℝ≥0)⁻¹
    have hw_ne : (nD : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hnD_pos.ne'
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin nD)), w i = 1 := by
      simp [w, mul_inv_cancel₀ hw_ne]
    have hP_eq : P_joint = ∑ i ∈ (Finset.univ : Finset (Fin nD)), w i • μ_i i := by
      dsimp only [P_joint]
      rw [InformationTheory.uniformMixture_def, Finset.card_univ, Fintype.card_fin,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, ← Measure.coe_nnreal_smul, ENNReal.coe_inv hw_ne]
    have hQ_eq : P_joint.fst.prod ν₂ =
        ∑ i ∈ (Finset.univ : Finset (Fin nD)), w i • ((Measure.dirac i).prod ν₂) := by
      rw [hprod_fst, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, ← Measure.coe_nnreal_smul, ENNReal.coe_inv hw_ne]
    rw [hQ_eq, hP_eq]
    refine (InformationTheory.klDiv_finset_sum_le hw_sum).trans ?_
    have hterm : ∀ i : Fin nD,
        (w i : ℝ≥0∞) * InformationTheory.klDiv (μ_i i) ((Measure.dirac i).prod ν₂) ≤
          (w i : ℝ≥0∞) * ENNReal.ofReal (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2) := fun i ↦ by
      dsimp only [μ_i]
      rw [Measure.klDiv_prod_right (Measure.dirac i), measure_univ, one_mul]
      exact mul_le_mul_right (hkl_coord i) _
    calc ∑ i : Fin nD, (w i : ℝ≥0∞) * InformationTheory.klDiv (μ_i i) ((Measure.dirac i).prod ν₂)
        ≤ ∑ i : Fin nD, (w i : ℝ≥0∞) *
            ENNReal.ofReal (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin nD, (w i : ℝ≥0∞)) *
            ENNReal.ofReal (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2) := by
          have hw_coe : (∑ i : Fin nD, (w i : ℝ≥0∞)) = 1 := by
            exact_mod_cast hw_sum
          rw [hw_coe, one_mul]
  have hmi_ne_top : InformationTheory.mutualInfo P_joint ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmi_le
  have hmi_toReal : (InformationTheory.mutualInfo P_joint).toReal ≤
      Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 :=
      add_nonneg (Real.log_natCast_nonneg G.card) (mul_nonneg (Nat.cast_nonneg t) (sq_nonneg ε))
    simpa [ENNReal.toReal_ofReal hlog_nn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_le
  have hdpi : InformationTheory.mutualInfoRV Prod.fst (gHat ∘ Prod.snd) P_joint ≤
      InformationTheory.mutualInfo P_joint := by
    have h1 := InformationTheory.mutualInfoRV_comp_le (X := Prod.fst) (Y := Prod.snd) (P := P_joint)
      measurable_fst.aemeasurable measurable_snd.aemeasurable measurable_id hgHat
    have h2 : InformationTheory.mutualInfoRV Prod.fst Prod.snd P_joint =
        InformationTheory.mutualInfo P_joint := by
      rw [InformationTheory.mutualInfoRV_def]
      congr 1
      exact Measure.map_id
    simpa [h2] using h1
  let errSet : Set Ω := {ω : Ω | gHat ω.2 ≠ ω.1}
  have herrSet_meas : MeasurableSet errSet :=
    (measurableSet_eq_fun (hgHat.comp measurable_snd) measurable_fst).compl
  let p_e : ℝ := P_joint.real errSet
  have hp_e_nn : 0 ≤ p_e := measureReal_nonneg
  have hfano_ent : InformationTheory.condEntropyRVReal Prod.fst (gHat ∘ Prod.snd) P_joint ≤
      p_e * Real.log (nD : ℝ) + Real.log 2 := by
    have hcard_fin : 2 ≤ Fintype.card (Fin nD) := by simpa using hnD
    rcases eq_or_lt_of_le hcard_fin with h2 | h3
    · have hbin := InformationTheory.condEntropyRVReal_le_binEntropy_of_card_two h2.symm
        (P := P_joint) measurable_fst.aemeasurable (hgHat.comp measurable_snd).aemeasurable
        measurable_id
      have hbin_le := Real.binEntropy_le_log_two
        (p := P_joint.real {ω : Ω | id ((gHat ∘ Prod.snd) ω) ≠ Prod.fst ω})
      have hmul_nn : 0 ≤ p_e * Real.log (nD : ℝ) :=
        mul_nonneg hp_e_nn (Real.log_natCast_nonneg nD)
      linarith
    · have hsub := InformationTheory.condEntropyRVReal_sub_log_two_le_mul_error (by omega)
        (P := P_joint) measurable_fst.aemeasurable (hgHat.comp measurable_snd).aemeasurable
        measurable_id
      have herr_eq : P_joint.real {ω : Ω | id ((gHat ∘ Prod.snd) ω) ≠ Prod.fst ω} = p_e := rfl
      rw [herr_eq, Fintype.card_fin] at hsub
      have h3_nD : 3 ≤ nD := by simp only [Fintype.card_fin] at h3; omega
      have hlog_le : Real.log ((nD : ℝ) - 1) ≤ Real.log (nD : ℝ) := by
        refine Real.log_le_log ?_ (by linarith)
        have : (3 : ℝ) ≤ (nD : ℝ) := by exact_mod_cast h3_nD
        linarith
      linarith [mul_le_mul_of_nonneg_left hlog_le hp_e_nn]
  have hfano_mi : Real.log (nD : ℝ) - (InformationTheory.mutualInfo P_joint).toReal ≤
      p_e * Real.log (nD : ℝ) + Real.log 2 := by
    have hmi_id := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := P_joint) measurable_fst.aemeasurable (hgHat.comp measurable_snd).aemeasurable
    rw [InformationTheory.shannonEntropyRVReal_def,
      (InformationTheory.shannonEntropyReal_eq_log_card_iff (P_joint.map Prod.fst)).2 hunif,
      Fintype.card_fin] at hmi_id
    have hdpi_toReal :
        (InformationTheory.mutualInfoRV Prod.fst (gHat ∘ Prod.snd) P_joint).toReal ≤
          (InformationTheory.mutualInfo P_joint).toReal :=
      ENNReal.toReal_mono hmi_ne_top hdpi
    linarith
  have hnD_log_pos : 0 < Real.log (nD : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast hnD
  have hp_e_ge : 1 - (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 + Real.log 2) / Real.log (nD : ℝ) ≤
      p_e := by
    have hmul : (1 - p_e) * Real.log (nD : ℝ) ≤
        Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 + Real.log 2 := by
      have h_eq : (1 - p_e) * Real.log (nD : ℝ) = Real.log (nD : ℝ) - p_e * Real.log (nD : ℝ) := by
        ring
      rw [h_eq]
      linarith
    have hdiv : 1 - p_e ≤
        (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 + Real.log 2) / Real.log (nD : ℝ) :=
      (le_div_iff₀ hnD_log_pos).mpr hmul
    linarith
  have hpe_eq : p_e =
      (nD : ℝ)⁻¹ * ∑ i : Fin nD, ((e i).1.iidMeasure t).real {xs | gHat xs ≠ i} := by
    dsimp only [p_e, P_joint]
    rw [measureReal_def, InformationTheory.uniformMixture_apply, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (μ_i i) errSet)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← measureReal_def]
    dsimp only [μ_i, errSet]
    rw [measureReal_def, Measure.prod_apply herrSet_meas, lintegral_dirac' _
      (measurable_measure_prodMk_left herrSet_meas), ← measureReal_def]
    rfl
  have hmarkov_i : ∀ i : Fin nD,
      (ξ ^ 2 / 4) * ((e i).1.iidMeasure t).real {xs | gHat xs ≠ i} ≤
        expectedHellingerRisk (e i).1 t est := fun i ↦ by
    have hsub : {xs : Fin t → Set.Icc a b | gHat xs ≠ i} ⊆
        {xs : Fin t → Set.Icc a b | ξ / 2 ≤ dist (est xs) (e i).1} := by
      intro xs hxs
      simp only [mem_ofPred_eq] at hxs ⊢
      have hne_i : idx (est xs) ≠ i := hxs
      have hne_dens : (e (idx (est xs))).1 ≠ (e i).1 := fun heq ↦
        hne_i (e.injective (Subtype.ext heq))
      have hsep := hD_sep (e (idx (est xs))).1 (e (idx (est xs))).2 (e i).1 (e i).2 hne_dens
      change ξ ≤ dist (e (idx (est xs))).1 (e i).1 at hsep
      have htri : dist (e (idx (est xs))).1 (e i).1 ≤
          dist (e (idx (est xs))).1 (est xs) + dist (est xs) (e i).1 :=
        dist_triangle _ _ _
      have hmin := hidx_min (est xs) i
      rw [dist_comm (e i).1 (est xs)] at hmin
      linarith
    have hm := markov_hellingerSq_event hab (e i).1 t est hest (by positivity : 0 ≤ ξ / 2)
    have hmono : ((e i).1.iidMeasure t).real {xs | gHat xs ≠ i} ≤
        ((e i).1.iidMeasure t).real {xs | ξ / 2 ≤ dist (est xs) (e i).1} :=
      measureReal_mono hsub
    have hsq_eq : (ξ / 2) ^ 2 = ξ ^ 2 / 4 := by ring
    calc (ξ ^ 2 / 4) * ((e i).1.iidMeasure t).real {xs | gHat xs ≠ i}
        ≤ (ξ / 2) ^ 2 * ((e i).1.iidMeasure t).real {xs | ξ / 2 ≤ dist (est xs) (e i).1} := by
          rw [hsq_eq]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ expectedHellingerRisk (e i).1 t est := hm
  have hbdd : BddAbove ((fun q ↦ expectedHellingerRisk q t est) '' P) :=
    ⟨2, by rintro _ ⟨q, _, rfl⟩; exact expectedHellingerRisk_le_two hab q t est⟩
  have havg_le : (nD : ℝ)⁻¹ * ∑ i : Fin nD, expectedHellingerRisk (e i).1 t est ≤
      sSup ((fun q ↦ expectedHellingerRisk q t est) '' P) := by
    have hnD_cast : (0 : ℝ) < (nD : ℝ) := Nat.cast_pos.mpr hnD_pos
    rw [inv_mul_le_iff₀ hnD_cast]
    calc ∑ i : Fin nD, expectedHellingerRisk (e i).1 t est
        ≤ ∑ _i : Fin nD, sSup ((fun q ↦ expectedHellingerRisk q t est) '' P) :=
          Finset.sum_le_sum fun i _ ↦ le_csSup hbdd ⟨(e i).1, he_mem i, rfl⟩
      _ = (nD : ℝ) * sSup ((fun q ↦ expectedHellingerRisk q t est) '' P) := by simp
  calc (ξ ^ 2 / 4) *
        (1 - (Real.log (G.card : ℝ) + (t : ℝ) * ε ^ 2 + Real.log 2) / Real.log (D.card : ℝ))
      ≤ (ξ ^ 2 / 4) * p_e :=
        mul_le_mul_of_nonneg_left hp_e_ge (by positivity)
    _ = (nD : ℝ)⁻¹ *
          ∑ i : Fin nD, (ξ ^ 2 / 4) * ((e i).1.iidMeasure t).real {xs | gHat xs ≠ i} := by
        rw [hpe_eq, Finset.mul_sum]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (nD : ℝ)⁻¹ * ∑ i : Fin nD, expectedHellingerRisk (e i).1 t est :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hmarkov_i i) (by positivity)
    _ ≤ sSup ((fun q ↦ expectedHellingerRisk q t est) '' P) := havg_le

/-- **Proposition 3 (`\label{down}`, packing-entropy form, `PreciseInformation.tex:1143`)**: if
`a < b`, `ξ > 0`, `klCoveringNumber ε P ≠ ⊤`, `hellingerPackingNumber ξ P ≠ ⊤`, and
`2 ≤ hellingerPackingNumber ξ P`, then
`(ξ^2 / 4) * (1 - (klCoveringEntropy ε P + t * ε^2 + log 2) / hellingerPackingEntropy ξ P) ≤
  minimaxRiskSet P t`. -/
theorem proposition_3_packing_entropy {a b M ε ξ : ℝ} (hab : a < b) (hξ : 0 < ξ)
    {P : Set (BoundedDensity a b M)} (hcov : klCoveringNumber ε P ≠ ⊤)
    (hpack_fin : hellingerPackingNumber ξ P ≠ ⊤)
    (hpack_ge2 : 2 ≤ hellingerPackingNumber ξ P) (t : ℕ) :
    (ξ ^ 2 / 4) *
        (1 - (klCoveringEntropy ε P + (t : ℝ) * ε ^ 2 + Real.log 2) /
          hellingerPackingEntropy ξ P) ≤
      minimaxRiskSet P t := by
  obtain ⟨G, _hGP, hG_card, hG_cov⟩ := exists_finset_klCover hcov
  obtain ⟨D, hDP, hD_card, hD_sep⟩ := exists_finset_hellingerPacking hpack_fin
  have hD_ge2 : 2 ≤ D.card := by
    have hcoe : (2 : ℕ∞) ≤ (D.card : ℕ∞) := by
      rwa [hD_card, ENat.natCast_toNat hpack_fin]
    exact Nat.cast_le.mp hcoe
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀D⟩ := hD_ne
  obtain ⟨q₀, hq₀G, _⟩ := hG_cov p₀ (hDP hp₀D)
  have h3 := proposition_3_finite_packing hab hξ hDP hD_ge2 hD_sep ⟨q₀, hq₀G⟩ hG_cov t
  simpa only [klCoveringEntropy_def, hellingerPackingEntropy_def, hG_card, hD_card] using h3

/-- **Proposition 3 (`\label{down}`, Yang–Barron Fano minimax lower bound)**: if `a < b`,
`ξ > 0`, `klCoveringNumber ε P ≠ ⊤`, `klCoveringNumber (Real.sqrt 2 * M * ξ) P ≠ ⊤`, and
`2 ≤ klCoveringNumber (Real.sqrt 2 * M * ξ) P`, then
`(ξ^2 / 4) * (1 - (log N_K(ε) + t * ε^2 + log 2) / log N_K(√2 * M * ξ)) ≤ minimaxRiskSet P t`. -/
theorem proposition_3 {a b M ε ξ : ℝ} (hab : a < b) (hξ : 0 < ξ)
    {P : Set (BoundedDensity a b M)} (hcov : klCoveringNumber ε P ≠ ⊤)
    (hcov_ξ : klCoveringNumber (Real.sqrt 2 * M * ξ) P ≠ ⊤)
    (hsep : 2 ≤ klCoveringNumber (Real.sqrt 2 * M * ξ) P) (t : ℕ) :
    (ξ ^ 2 / 4) *
        (1 - (Real.log ((klCoveringNumber ε P).toNat : ℝ) + (t : ℝ) * ε ^ 2 + Real.log 2) /
          Real.log ((klCoveringNumber (Real.sqrt 2 * M * ξ) P).toNat : ℝ)) ≤
      minimaxRiskSet P t := by
  obtain ⟨G, _hGP, hG_card, hG_cov⟩ := exists_finset_klCover hcov
  have hcomp := klCoveringNumber_sqrt_two_mul_le_hellingerCoveringNumber hab ξ P
  have hhell_ge2 : (2 : ℕ∞) ≤ hellingerCoveringNumber ξ P := hsep.trans hcomp
  set N : ℕ := (klCoveringNumber (Real.sqrt 2 * M * ξ) P).toNat
  have hN_ge2 : 2 ≤ N := by
    have hcoe : (2 : ℕ∞) ≤ (N : ℕ∞) := by rwa [ENat.natCast_toNat hcov_ξ]
    exact Nat.cast_le.mp hcoe
  have hlt : ((N - 1 : ℕ) : ℕ∞) < hellingerCoveringNumber ξ P := by
    refine lt_of_lt_of_le ?_ hcomp
    rw [← ENat.natCast_toNat hcov_ξ]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨D, hDP, hD_card, hD_sep⟩ := exists_hellingerPacking_of_lt_coveringNumber hξ hlt
  have hD_eq : D.card = N := by omega
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀D⟩ := hD_ne
  obtain ⟨q₀, hq₀G, _⟩ := hG_cov p₀ (hDP hp₀D)
  have h3 := proposition_3_finite_packing hab hξ hDP (by omega) hD_sep ⟨q₀, hq₀G⟩ hG_cov t
  simpa only [hD_eq, hG_card] using h3

end Proposition3

end Papers.arxiv_2408_14949
