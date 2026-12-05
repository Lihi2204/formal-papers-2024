module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.Setup
public import Papers.arxiv_2403_04033.MainUpperBound
public import Papers.arxiv_2403_04033.RelaxationMappings

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Upper-Bound Counterexamples (E1–E4)

Concrete counterexamples on canonical carriers satisfying all standing and local assumptions of
Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), proved under standard Lean axioms (`README.md#formalization-notes`):
**E1** (`regOR = 0 < 1/2`), **E2** (pathwise conditional-expectation width), **E3**
(`literalPessimisticKappa` over `Δ(P_t)`), and **E4** (`lem:mr:longterm` without Azuma).

## Source correspondence

- `sec_appendix.tex` (`\label{lem:ap:sumofwidths}` l.152); `sec_main_results.tex`.
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory ProbabilityTheory

/-! ### Private Helpers -/

private lemma eluderDim_le_card_of_finite {U : Type*} [Finite U] (F : Set (U → ℝ)) {ε : ℝ}
    (hε : 0 < ε) : eluderDim F ε ≤ (Nat.card U : ℕ∞) := by
  let _ : Fintype U := Fintype.ofFinite U
  refine eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_
  have hε'_pos := hε.trans_le hε'
  choose f _ f' _ hsum hgap using (isEpsIndependentSeq_iff_sq F hε'_pos.le seq).mp hseq
  have hinj : Function.Injective seq := fun i j hij ↦ by
    have haux : ∀ a b : Fin m, a < b → seq a ≠ seq b := fun a b hab heq ↦ by
      have ht := Finset.single_le_sum (f := fun k : Fin b.1 ↦
        (f b (seq ⟨k.1, lt_trans k.2 b.2⟩) - f' b (seq ⟨k.1, lt_trans k.2 b.2⟩)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨a.1, hab⟩ : Fin b.1))
      have hlt : |ε'| < |f b (seq b) - f' b (seq b)| := by rw [abs_of_pos hε'_pos]; exact hgap b
      linarith [sq_lt_sq.mpr hlt,
        show (f b (seq b) - f' b (seq b)) ^ 2 ≤ ε' ^ 2 by simpa [heq] using ht.trans (hsum b)]
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
      [exact haux i j h hij; exact haux j i h hij.symm]
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr <| (Fintype.card_fin m).symm.trans_le (Fintype.card_le_of_injective _ hinj)

private lemma eluderComplexityBound_zero_regOR_eq_zero {U : Type*} [Finite U] (F : Set (U → ℝ))
    (T : ℕ) : eluderComplexityBound F 0 T = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (eluderComplexityBound_nonneg F le_rfl T)
  have hpos : 0 < ε / ((T : ℝ) + 1) := div_pos hε (by positivity)
  have hle := eluderComplexityBound_le_term (F₀ := F) (T := T) le_rfl hpos
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (eluderDim_le_card_of_finite F hpos))
  rw [eluderComplexityTerm_def, mul_zero, zero_mul, zero_div, add_zero] at hle
  have hmul : ε / ((T : ℝ) + 1) * (T : ℝ) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)]; nlinarith
  linarith

private lemma initialSafeClass_eq_self_of_forall {A X : Type*} {F : Set (A × X → ℝ)}
    {A₀ : Set A} (h : ∀ f ∈ F, ∀ a ∈ A₀, ∀ x : X, f (a, x) ≤ 0) : initialSafeClass F A₀ = F :=
  Set.Subset.antisymm (fun _ hf ↦ (mem_initialSafeClass_iff.mp hf).1)
    fun f hf ↦ mem_initialSafeClass_iff.mpr ⟨hf, h f hf⟩

private lemma classWidth_two_eq {U : Type*} {f g : U → ℝ} {u : U} :
    classWidth ({f, g} : Set (U → ℝ)) u = |f u - g u| := by
  have hba := bddAbove_diff_of_abs_le (G := ({f, g} : Set (U → ℝ))) (u := u)
    (B := max |f u| |g u|) fun _ hh ↦ by
      rcases hh with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  refine le_antisymm (classWidth_le (abs_nonneg _) fun _ hh _ hh' ↦ ?_) ?_
  · rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
      [simp; exact le_abs_self _; (rw [abs_sub_comm]; exact le_abs_self _); simp]
  · rcases le_total (f u) (g u) with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;>
      exact sub_le_classWidth hba (by simp) (by simp)

private noncomputable def unifFin2PMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))
    (by rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

private lemma integral_unifFin2PMF (g : Fin 2 → ℝ) :
    ∫ a, g a ∂unifFin2PMF.toMeasure = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_two]; simp [unifFin2PMF]

private noncomputable def unifFin2ProdMeasure (N : ℕ) : Measure (Fin N → Fin 2) :=
  Measure.pi (fun _ : Fin N ↦ unifFin2PMF.toMeasure)

private lemma unifFin2ProdMeasure_singleton_real (N : ℕ) (ω : Fin N → Fin 2) :
    (unifFin2ProdMeasure N).real {ω} = (1 / 2 : ℝ) ^ N := by
  rw [measureReal_def, unifFin2ProdMeasure, Measure.pi_singleton, Finset.prod_congr rfl
      (g := fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) fun _ _ ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp [unifFin2PMF],
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num)]

private noncomputable def unifFin2ProdFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Fin 2)) where
  seq n := ⨆ (s : Fin N) (_ : s.1 < n),
    MeasurableSpace.comap (fun ω : Fin N → Fin 2 ↦ ω s) inferInstance
  mono' _ _ hij := iSup₂_le fun s hs ↦ le_iSup₂_of_le s (lt_of_lt_of_le hs hij) le_rfl
  le' _ := iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le

private lemma unifFin2Prod_condExp_coord_mul {N t : ℕ} (ht : t < N)
    (g : Fin 2 → (Fin N → Fin 2) → ℝ)
    (hg_meas : ∀ b : Fin 2, StronglyMeasurable[unifFin2ProdFiltration N t] (g b)) :
    (unifFin2ProdMeasure N)[fun ω ↦ g (ω ⟨t, ht⟩) ω | unifFin2ProdFiltration N t] =ᵐ[
      unifFin2ProdMeasure N] fun ω ↦ (1 / 2 : ℝ) * g 0 ω + (1 / 2 : ℝ) * g 1 ω := by
  classical
  let idx : Fin N := ⟨t, ht⟩; let S : Fin 2 → Set (Fin N → Fin 2) := fun c ↦ (· idx) ⁻¹' {c}
  let ind : Fin 2 → (Fin N → Fin 2) → ℝ := fun c ↦ Set.indicator (S c) (fun _ ↦ 1)
  have : IsProbabilityMeasure (unifFin2ProdMeasure N) := by
    dsimp [unifFin2ProdMeasure]; infer_instance
  have hmF := (unifFin2ProdFiltration N).le t
  have hS_m : ∀ c : Fin 2, MeasurableSet (S c) :=
    fun c ↦ (measurable_pi_apply idx) (measurableSet_singleton c)
  have hind_int : ∀ c, Integrable (ind c) (unifFin2ProdMeasure N) :=
    fun c ↦ (integrable_const (1 : ℝ)).indicator (hS_m c)
  have hindep : Indep (MeasurableSpace.comap (· idx) inferInstance)
      (unifFin2ProdFiltration N t) (unifFin2ProdMeasure N) :=
    (show (⨆ i ∈ ({idx} : Set (Fin N)),
      MeasurableSpace.comap (fun ω : Fin N → Fin 2 ↦ ω i) inferInstance) =
      MeasurableSpace.comap (· idx) inferInstance by simp) ▸
      indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
        (iIndepFun_pi (μ := fun _ : Fin N ↦ unifFin2PMF.toMeasure)
          fun _ ↦ measurable_id.aemeasurable)
        (Set.disjoint_singleton_left.mpr (lt_irrefl t) : Disjoint {idx} {s : Fin N | s.1 < t})
  have hind_ce : ∀ c : Fin 2, (unifFin2ProdMeasure N)[ind c | unifFin2ProdFiltration N t] =ᵐ[
      unifFin2ProdMeasure N] fun _ ↦ (1 / 2 : ℝ) := fun c ↦ by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmF (hind_int c)
      (fun _ _ _ ↦ (integrable_const (1 / 2 : ℝ)).integrableOn) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    have hpre : (unifFin2ProdMeasure N) (S c) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [show S c = Set.univ.pi (fun i ↦ if i = idx then ({c} : Set (Fin 2)) else Set.univ) by
          ext ω; simp [S, Set.mem_pi], unifFin2ProdMeasure, Measure.pi_pi,
        Finset.prod_eq_single idx (fun i _ hi ↦ by simp [hi]) (by simp)]; simp [unifFin2PMF]
    have hs' : (unifFin2ProdMeasure N).real s = (unifFin2ProdMeasure N).real (S c ∩ s) * 2 := by
      have := (Indep_iff _ _ _).mp hindep (S c) s ⟨{c}, measurableSet_singleton c, rfl⟩ hs
      rw [measureReal_def, measureReal_def, this, hpre, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num)]; ring
    rw [setIntegral_const, smul_eq_mul, setIntegral_indicator (hS_m c), setIntegral_const,
      smul_eq_mul, mul_one, Set.inter_comm s _, hs']; ring
  have hmul_int : ∀ c, Integrable (ind c * g c) (unifFin2ProdMeasure N) := fun c ↦
    Integrable.of_bound (((measurable_const.indicator (hS_m c)).stronglyMeasurable.mul
      ((hg_meas c).mono hmF)).aestronglyMeasurable) (∑ ω' : Fin N → Fin 2, |g c ω'|)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]; dsimp [ind]; rw [Set.indicator_apply]
        split_ifs <;> [simpa using Finset.single_le_sum (fun ω' _ ↦ abs_nonneg (g c ω'))
          (Finset.mem_univ ω); simpa using Finset.sum_nonneg fun _ _ ↦ abs_nonneg _])
  rw [show (fun ω : Fin N → Fin 2 ↦ g (ω idx) ω) = ind 0 * g 0 + ind 1 * g 1 from
    funext fun ω ↦ by rcases (by omega : ω idx = 0 ∨ ω idx = 1) with h | h <;> simp [ind, S, h]]
  filter_upwards [condExp_add (hmul_int 0) (hmul_int 1) (unifFin2ProdFiltration N t),
    condExp_mul_of_stronglyMeasurable_right (hg_meas 0) (hmul_int 0) (hind_int 0),
    condExp_mul_of_stronglyMeasurable_right (hg_meas 1) (hmul_int 1) (hind_int 1),
    hind_ce 0, hind_ce 1] with ω ha h0 h1 hc0 hc1
  simp only [Pi.add_apply, Pi.mul_apply] at ha h0 h1; rw [ha, h0, h1, hc0, hc1]

private lemma dirac_OL_and_bestSafe_zero {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {A_set : Set A} {F₀ : Set (A × Unit → ℝ)}
    {ℓ : A → Unit → Unit → ℝ} {T : ℕ} {aOpt : A} (δ : ℝ) {L_f : ℝ} {a : ℕ → A} {zHat : ℕ → ℝ}
    {regOR : ℝ} {P : Measure Unit} [IsProbabilityMeasure P] (hT : 0 < T) (hδ : 0 ≤ δ)
    (haOpt_mem : aOpt ∈ A_set) (hℓ_nn : ∀ b ∈ A_set, 0 ≤ ℓ b () ()) (hℓ_aOpt : ℓ aOpt () () = 0)
    (hF_aOpt : ∀ g ∈ F₀, L_f ≤ g (aOpt, ()))
    (hf_mem : ∀ t < T, ∃ f ∈ F₀, (∑ s ∈ Finset.range t, (f (a s, ()) - zHat s) ^ 2 ≤ regOR) ∧
      f (aOpt, ()) ≤ 0) :
    SatisfiesOnlineLearningOracle P ℓ T δ
        (fun t _ ↦ optimisticSet A_set (versionSpace F₀ a (fun _ ↦ ()) zHat regOR t) ())
        (fun _ _ ↦ ()) (fun _ _ ↦ ()) (fun _ _ ↦ Measure.dirac aOpt) 0 ∧
      (∀ fStar ∈ F₀, (∀ _ : ℕ, fStar (aOpt, ()) ≤ 0) →
        bestSafeLoss A_set ℓ fStar T (fun _ ↦ ()) (fun _ ↦ ()) = 0) := by
  have haOpt_in : ∀ t < T, aOpt ∈
      optimisticSet A_set (versionSpace F₀ a (fun _ ↦ ()) zHat regOR t) () := fun t ht ↦ by
    obtain ⟨f, hf, hsum, hf0⟩ := hf_mem t ht
    exact mem_optimisticSet_of_exists_le_zero (L := L_f) haOpt_mem
      (fun g hg ↦ hF_aOpt g (versionSpace_subset _ _ _ _ _ _ hg))
      ⟨f, mem_versionSpace_iff.mpr ⟨hf, hsum⟩, hf0⟩
  have hsInf_zero : ∀ S : Set A, S ⊆ A_set → aOpt ∈ S →
      sInf ((fun b ↦ ∑ _t ∈ Finset.range T, ℓ b () ()) '' S) = 0 := fun S hS haS ↦ by
    have hnn : ∀ b ∈ S, 0 ≤ ∑ _t ∈ Finset.range T, ℓ b () () :=
      fun b hb ↦ Finset.sum_nonneg fun _ _ ↦ hℓ_nn b (hS hb)
    have ha0 : ∑ _t ∈ Finset.range T, ℓ aOpt () () = 0 := Finset.sum_eq_zero fun _ _ ↦ hℓ_aOpt
    exact le_antisymm (csInf_le ⟨0, by rintro _ ⟨b, hb, rfl⟩; exact hnn b hb⟩ ⟨aOpt, haS, ha0⟩)
      (le_csInf ⟨0, aOpt, haS, ha0⟩ (by rintro _ ⟨b, hb, rfl⟩; exact hnn b hb))
  refine ⟨satisfiesOnlineLearningOracle_iff.mpr
      ⟨fun t ht _ ↦ isSupportedProbMeasure_dirac (haOpt_in t ht), ?_⟩, fun fStar _ hfStar ↦ ?_⟩
  · rw [show {ω : Unit | (∑ _t ∈ Finset.range T, ∫ b, ℓ b () () ∂Measure.dirac aOpt) -
        sInf ((fun b ↦ ∑ _t ∈ Finset.range T, ℓ b () ()) '' (⋂ t ∈ Finset.range T,
          optimisticSet A_set (versionSpace F₀ a (fun _ ↦ ()) zHat regOR t) ())) ≤ 0} =
        Set.univ from Set.eq_univ_of_forall fun _ ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_eq_zero fun _ _ ↦ by rw [integral_dirac, hℓ_aOpt],
        hsInf_zero _ (Set.iInter₂_subset_of_subset 0 (Finset.mem_range.mpr hT)
          (optimisticSet_subset _ _ _))
          (Set.mem_iInter₂.mpr fun t ht ↦ haOpt_in t (Finset.mem_range.mp ht)), sub_zero],
      probReal_univ]; linarith
  · rw [bestSafeLoss_def, show ((fun b ↦ fixedActionLoss ℓ T b (fun _ ↦ ()) (fun _ ↦ ())) ''
        hindsightSafeSet A_set fStar T (fun _ ↦ ())) = ((fun b ↦ ∑ _t ∈ Finset.range T, ℓ b () ())
        '' hindsightSafeSet A_set fStar T (fun _ ↦ ())) by ext; simp [fixedActionLoss_def]]
    exact hsInf_zero _ (hindsightSafeSet_subset _ _ _ _)
      (mem_hindsightSafeSet_iff.mpr ⟨haOpt_mem, fun t _ ↦ hfStar t⟩)

private lemma dirac_OR_zero {A : Type*} (P : Measure Unit) [IsProbabilityMeasure P] (T : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (a : ℕ → Unit → A) (x : ℕ → Unit → Unit) (zHat : ℕ → Unit → ℝ)
    {f : A × Unit → ℝ} {regOR : ℝ} (hreg : 0 ≤ regOR)
    (h0 : ∀ t < T, ∀ ω, f (a t ω, x t ω) = zHat t ω) :
    SatisfiesOnlineRegressionOracle P f T δ a x zHat regOR := by
  rw [satisfiesOnlineRegressionOracle_def, show {ω | ∑ t ∈ Finset.range T,
      (zHat t ω - f (a t ω, x t ω)) ^ 2 ≤ regOR} = Set.univ by
    ext ω; simpa [Set.mem_ofPred_eq] using hreg.trans_eq' (Finset.sum_eq_zero fun t ht ↦ by
      rw [h0 t (Finset.mem_range.mp ht) ω]; simp).symm, probReal_univ]; linarith

private lemma sInf_kappa_le_of_nonpos {g : ℝ → ℝ} (hg : g 1 ≤ 0) :
    sInf {v : ℝ | ∃ κ > 0, v = g κ} ≤ 0 :=
  (em (BddBelow {v : ℝ | ∃ κ > 0, v = g κ})).elim
    (fun h ↦ (csInf_le h ⟨1, zero_lt_one, rfl⟩).trans hg) (by rw [Real.sInf_of_not_bddBelow ·])

private lemma abs_inner_le_mul {d : ℕ} {w v : EuclideanSpace ℝ (Fin d)} {C D : ℝ}
    (hw : ‖w‖ ≤ C) (hv : ‖v‖ ≤ D) : |@inner ℝ _ _ w v| ≤ C * D :=
  (abs_real_inner_le_norm w v).trans (mul_le_mul hw hv (norm_nonneg v) (norm_nonneg w |>.trans hw))

private lemma mem_closedBall_zero_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    v ∈ Metric.closedBall 0 r ↔ ‖v‖ ≤ r := by rw [Metric.mem_closedBall, dist_zero_right]

private lemma norm_smul_unit {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {c : ℝ}
    (hc : 0 ≤ c) : ‖c • e‖ = c := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he, mul_one]

private lemma inner_smul_unit_self {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) (c : ℝ) :
    @inner ℝ _ _ e (c • e) = c := by rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; simp

private lemma optimalKappa_le_of_bound {A X Y : Type*} [MeasurableSpace A]
    {A_set : Set A} {ℓ : A → X → Y → ℝ} {T : ℕ} {F_seq : ℕ → Set (A × X → ℝ)}
    {M : ℕ → Measure A → Set A → Set (A × X → ℝ) → X → Measure A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t < T, ∀ x : X, ∀ q : Measure A,
      IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x) → ∀ y : Y,
        (∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) - (∫ a, ℓ a x y ∂q) ≤
          C * ∫ a, classWidth (F_seq t) (a, x)
            ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) :
    optimalKappa A_set ℓ T F_seq M ≤ C ∧
      BddAbove {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x : X, ∃ q : Measure A,
        IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x) ∧ ∃ y : Y, r =
          ((∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) -
            (∫ a, ℓ a x y ∂q)) /
            ∫ a, classWidth (F_seq t) (a, x)
              ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x} := by
  have hmem : ∀ r ∈ {r : ℝ | r = 0 ∨ ∃ t < T, ∃ x : X, ∃ q : Measure A,
      IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x) ∧ ∃ y : Y, r =
        ((∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) -
          (∫ a, ℓ a x y ∂q)) /
          ∫ a, classWidth (F_seq t) (a, x)
            ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x}, r ≤ C := by
    rintro r (rfl | ⟨t, ht, x, q, hq, y, rfl⟩); · exact hC
    rcases eq_or_lt_of_le (integral_nonneg fun _ ↦ classWidth_nonneg _ _ : 0 ≤
        ∫ a, classWidth (F_seq t) (a, x)
          ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) with h0 | hpos
    · rw [← h0, div_zero]; exact hC
    · exact (div_le_iff₀ hpos).mpr (h t ht x q hq y)
  exact ⟨by rw [optimalKappa_def, optimalKappaOn_def]; exact Real.sSup_le hmem hC, ⟨C, hmem⟩⟩

private lemma le_optimalKappa_of_witness {A X Y : Type*} [MeasurableSpace A]
    {A_set : Set A} {ℓ : A → X → Y → ℝ} {T : ℕ} {F_seq : ℕ → Set (A × X → ℝ)}
    {M : ℕ → Measure A → Set A → Set (A × X → ℝ) → X → Measure A} {t : ℕ} (ht : t < T) (x : X)
    {q : Measure A} (hq : IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x)) (y : Y)
    {r : ℝ} (hb : BddAbove {v : ℝ | v = 0 ∨ ∃ s < T, ∃ x' : X, ∃ q' : Measure A,
      IsSupportedProbMeasure q' (optimisticSet A_set (F_seq s) x') ∧ ∃ y' : Y, v =
        ((∫ a, ℓ a x' y' ∂M s q' (pessimisticSet A_set (F_seq s) x') (F_seq s) x') -
          (∫ a, ℓ a x' y' ∂q')) /
          ∫ a, classWidth (F_seq s) (a, x')
            ∂M s q' (pessimisticSet A_set (F_seq s) x') (F_seq s) x'})
    (hr : r ≤ ((∫ a, ℓ a x y ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) -
        (∫ a, ℓ a x y ∂q)) /
        ∫ a, classWidth (F_seq t) (a, x)
          ∂M t q (pessimisticSet A_set (F_seq t) x) (F_seq t) x) :
    r ≤ optimalKappa A_set ℓ T F_seq M := by
  rw [optimalKappa_def, optimalKappaOn_def]
  exact hr.trans (le_csSup hb (Or.inr ⟨t, ht, x, q, hq, y, rfl⟩))

/-! ### E1: Zero-`regOR` Failure of Threshold Width, Regret, and Long-Term Violation Bounds -/

/-- **Counterexample E1**: when `0 ≤ regOR < 1 / 2` (here `regOR = 0`), every standing hypothesis
and oracle guarantee holds on `Fin 2` at `T = 1` and `δ = exp (-1 / 4)`, yet:
1. the threshold width bound `eluderComplexityBound F₀ 0 1 = 0 < 1` fails;
2. `constrainedRegret = 1` strictly exceeds both the `κ`-infimum bound and the `κ = 1` bound in
   `main_constrained_regret_bound` with probability `1`; and
3. the long-term constraint violation `1` exceeds `eluderComplexityBound F₀' 0 1 = 0`. -/
theorem counterexample_sumOfWidths_and_mainTheorem_zero_regOR :
    let A_set : Set (Fin 2) := Set.univ
    let A₀ : Set (Fin 2) := {0}
    let f₀ : Fin 2 × Unit → ℝ := fun _ ↦ 0
    let f₁ : Fin 2 × Unit → ℝ := fun p ↦ if p.1 = 0 then -1 else 1
    let F : Set (Fin 2 × Unit → ℝ) := {f₀, f₁}
    let fStar : Fin 2 × Unit → ℝ := f₀
    let ℓ : Fin 2 → Unit → Unit → ℝ := fun a _ _ ↦ if a = 0 then 1 else 0
    let P : Measure Unit := Measure.dirac ()
    let a : ℕ → Unit → Fin 2 := fun _ _ ↦ 0
    let x : ℕ → Unit → Unit := fun _ _ ↦ ()
    let y : ℕ → Unit → Unit := fun _ _ ↦ ()
    let zHat : ℕ → Unit → ℝ := fun _ _ ↦ 0
    let pTilde : ℕ → Unit → Measure (Fin 2) := fun _ _ ↦ Measure.dirac 1
    let p : ℕ → Unit → Measure (Fin 2) := fun _ _ ↦ Measure.dirac 0
    let δ : ℝ := Real.exp (-1 / 4)
    let f₁' : Fin 2 × Unit → ℝ := fun p ↦ if p.1 = 0 then 0 else 1
    let F' : Set (Fin 2 × Unit → ℝ) := {f₀, f₁'}
    let a' : ℕ → Unit → Fin 2 := fun _ _ ↦ 1
    let zHat' : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let p' : ℕ → Unit → Measure (Fin 2) := fun _ _ ↦ Measure.dirac 1
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      A₀.Nonempty ∧ A₀ ⊆ A_set ∧ fStar ∈ initialSafeClass F A₀ ∧
      (∀ f ∈ initialSafeClass F A₀, ∀ u : Fin 2 × Unit, f u ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ a' ∈ A_set, ∀ x' y' : Unit, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1) ∧
      SatisfiesOnlineRegressionOracle P fStar 1 δ a x zHat 0 ∧
      SatisfiesOnlineLearningOracle P ℓ 1 δ
        (fun t ω ↦ optimisticSet A_set
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω))
        x y pTilde 0 ∧
      (∀ t < 1, ∀ ω, a t ω ∈ pessimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω)) ∧
      (∀ κ ≥ (1 : ℝ), ∀ t < 1, ∀ ω, stepTradeoff ℓ κ (pTilde t ω) (p t ω)
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω) ≤ 0) ∧
      eluderComplexityBound (initialSafeClass F A₀) 0 1 <
        ∑ t ∈ Finset.range 1, ∫ a_act, ProbabilityTheory.classWidth
          (versionSpace (initialSafeClass F A₀) (a · ()) (x · ()) (zHat · ()) 0 t)
          (a_act, x t ()) ∂(p t ()) ∧
      optimalKappa A_set ℓ 1
        (fun t ↦ versionSpace (initialSafeClass F A₀) (a · ()) (x · ()) (zHat · ()) 0 t)
        (fun _ _ _P_t _ _ ↦ Measure.dirac 0) = 1 ∧
      (∀ ω,
        sInf {v : ℝ | ∃ κ > 0,
          v = (∑ t ∈ Finset.range 1, stepTradeoff ℓ κ (pTilde t ω) (p t ω)
            (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω)) +
            κ * eluderComplexityBound (initialSafeClass F A₀) 0 1} + 0 +
            Real.sqrt (2 * (1 : ℝ) * Real.log (1 / δ)) <
          constrainedRegret A_set ℓ fStar 1 (a · ω) (x · ω) (y · ω) ∧
        1 * eluderComplexityBound (initialSafeClass F A₀) 0 1 + 0 +
            Real.sqrt (2 * (1 : ℝ) * Real.log (1 / δ)) <
          constrainedRegret A_set ℓ fStar 1 (a · ω) (x · ω) (y · ω)) ∧
      (f₁' ∈ initialSafeClass F' A₀ ∧
        (∀ f ∈ initialSafeClass F' A₀, ∀ u : Fin 2 × Unit, f u ∈ Set.Icc (-1 : ℝ) 1) ∧
        SatisfiesOnlineRegressionOracle P f₁' 1 δ a' x zHat' 0 ∧
        SatisfiesOnlineLearningOracle P ℓ 1 δ
          (fun t ω ↦ optimisticSet A_set
            (versionSpace (initialSafeClass F' A₀) (a' · ω) (x · ω) (zHat' · ω) 0 t) (x t ω))
          x y p' 0 ∧
        (∀ t < 1, ∀ ω, a' t ω ∈ optimisticSet A_set
          (versionSpace (initialSafeClass F' A₀) (a' · ω) (x · ω) (zHat' · ω) 0 t) (x t ω)) ∧
        eluderComplexityBound (initialSafeClass F' A₀) 0 1 <
          ∑ t ∈ Finset.range 1, f₁' (a' t (), x t ())) := by
  intro A_set A₀ f₀ f₁ F fStar ℓ P a x y zHat pTilde p δ f₁' F' a' zHat' p'
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hF₀_eq : initialSafeClass F A₀ = F := initialSafeClass_eq_self_of_forall fun _ hg _ hb _ ↦ by
    rw [Set.mem_singleton_iff.mp hb]; rcases hg with rfl | rfl <;> norm_num [f₀, f₁]
  have hF₀'_eq : initialSafeClass F' A₀ = F' :=
    initialSafeClass_eq_self_of_forall fun _ hg _ hb _ ↦ by
      rw [Set.mem_singleton_iff.mp hb]; rcases hg with rfl | rfl <;> norm_num [f₀, f₁']
  have hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : Fin 2 × Unit, f u ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ hf _ ↦ by rcases hF₀_eq ▸ hf with rfl | rfl <;>
      [simp [f₀]; (dsimp [f₁]; split_ifs <;> constructor <;> norm_num)]
  have hF'_bdd : ∀ f ∈ initialSafeClass F' A₀, ∀ u : Fin 2 × Unit, f u ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ hf _ ↦ by rcases hF₀'_eq ▸ hf with rfl | rfl <;>
      [simp [f₀]; (dsimp [f₁']; split_ifs <;> constructor <;> norm_num)]
  have hℓ_bdd : ∀ b ∈ A_set, ∀ x' y' : Unit, ℓ b x' y' ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ _ _ ↦ by dsimp [ℓ]; split_ifs <;> constructor <;> norm_num
  have hw0 : classWidth F (0, ()) = 1 := by
    rw [show F = {f₀, f₁} from rfl, classWidth_two_eq]; norm_num [f₀, f₁]
  obtain ⟨hOL, hbest_fn⟩ := dirac_OL_and_bestSafe_zero (P := P) (aOpt := (1 : Fin 2)) δ
    (F₀ := initialSafeClass F A₀) (ℓ := ℓ) (T := 1) (L_f := -1) (a := (a · ()))
    (zHat := (zHat · ())) (regOR := 0) zero_lt_one hδ_pos.le (Set.mem_univ 1)
    (fun b hb ↦ (hℓ_bdd b hb () ()).1) (by simp [ℓ]) (fun g hg ↦ (hF_bdd g hg (1, ())).1)
    fun _ ht ↦ Nat.lt_one_iff.mp ht ▸
      ⟨fStar, hF₀_eq.symm ▸ Or.inl rfl, by simp, by simp [fStar, f₀]⟩
  obtain ⟨hOL', _⟩ := dirac_OL_and_bestSafe_zero (P := P) (aOpt := (1 : Fin 2)) δ
    (F₀ := initialSafeClass F' A₀) (ℓ := ℓ) (T := 1) (L_f := -1) (a := (a' · ()))
    (zHat := (zHat' · ())) (regOR := 0) zero_lt_one hδ_pos.le (Set.mem_univ 1)
    (fun b hb ↦ (hℓ_bdd b hb () ()).1) (by simp [ℓ]) (fun g hg ↦ (hF'_bdd g hg (1, ())).1)
    fun _ ht ↦ Nat.lt_one_iff.mp ht ▸ ⟨f₀, hF₀'_eq.symm ▸ Or.inl rfl, by simp, by simp [f₀]⟩
  have hreg_val : ∀ ω, constrainedRegret A_set ℓ fStar 1 (a · ω) (x · ω) (y · ω) = 1 := by
    rintro ⟨⟩; rw [constrainedRegret_def, cumLoss_def,
      hbest_fn fStar (hF₀_eq.symm ▸ Or.inl rfl) (fun _ ↦ by simp [fStar, f₀])]; simp [a, ℓ]
  have hsqrt_lt : Real.sqrt (2 * (1 : ℝ) * Real.log (1 / δ)) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by
      rw [show 2 * (1 : ℝ) * Real.log (1 / δ) = 1 / 2 by
        dsimp [δ]; rw [one_div, Real.log_inv, Real.log_exp]; ring]; norm_num)
  have hstep : ∀ κ ≥ (1 : ℝ), ∀ t < 1, ∀ ω, stepTradeoff ℓ κ (pTilde t ω) (p t ω)
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω) ≤ 0 :=
    fun κ hκ t ht ω ↦ by
      rw [Nat.lt_one_iff.mp ht, stepTradeoff_def, versionSpace_zero _ _ _ _ le_rfl, hF₀_eq,
        show (Set.range fun y' : Unit ↦ (∫ b, ℓ b (x 0 ω) y' ∂(p 0 ω)) -
          (∫ b, ℓ b (x 0 ω) y' ∂(pTilde 0 ω))) = {1} by ext; simp [p, pTilde, ℓ],
        csSup_singleton, show ∫ b, classWidth F (b, x 0 ω) ∂(p 0 ω) = 1 by
          dsimp [p]; rw [integral_dirac]; exact hw0]; linarith
  obtain ⟨hle1, hbdd1⟩ := optimalKappa_le_of_bound (A_set := A_set) (ℓ := ℓ) (T := 1)
    (F_seq := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ()) (x · ()) (zHat · ()) 0 t)
    (M := fun _ _ _ _ _ ↦ Measure.dirac 0) zero_le_one fun t ht ⟨⟩ q hq ⟨⟩ ↦ by
      rw [Nat.lt_one_iff.mp ht, versionSpace_zero _ _ _ _ le_rfl, hF₀_eq]
      have := (isSupportedProbMeasure_iff.mp hq).1
      have hq_nn : 0 ≤ ∫ b, ℓ b () () ∂q := integral_nonneg fun b ↦ (hℓ_bdd b ⟨⟩ () ()).1
      simp only [integral_dirac, hw0, one_mul, ℓ, ↓reduceIte]; linarith
  have hkappa : optimalKappa A_set ℓ 1
      (fun t ↦ versionSpace (initialSafeClass F A₀) (a · ()) (x · ()) (zHat · ()) 0 t)
      (fun _ _ _P_t _ _ ↦ Measure.dirac 0) = 1 := le_antisymm hle1 (le_optimalKappa_of_witness
    zero_lt_one () (by
      rw [versionSpace_zero _ _ _ _ le_rfl, hF₀_eq]
      exact isSupportedProbMeasure_dirac (mem_optimisticSet_of_exists_le_zero (L := -1)
        (Set.mem_univ 1) (fun g hg ↦ (hF_bdd g (hF₀_eq.symm ▸ hg) (1, ())).1)
        ⟨fStar, Or.inl rfl, by simp [fStar, f₀]⟩)) () hbdd1 (by
      rw [versionSpace_zero _ _ _ _ le_rfl, hF₀_eq, integral_dirac, integral_dirac,
        integral_dirac, hw0]; simp [ℓ]))
  have helu0 := eluderComplexityBound_zero_regOR_eq_zero (initialSafeClass F A₀) 1
  have helu0' := eluderComplexityBound_zero_regOR_eq_zero (initialSafeClass F' A₀) 1
  refine ⟨⟨hδ_pos, Real.exp_lt_one_iff.mpr (by norm_num)⟩, ⟨0, rfl⟩, Set.subset_univ _,
    hF₀_eq.symm ▸ Or.inl rfl, hF_bdd, hℓ_bdd,
    dirac_OR_zero P 1 δ hδ_pos.le a x zHat le_rfl (fun _ _ _ ↦ by simp [fStar, f₀, zHat]),
    hOL, fun t ht ω ↦ by
      rw [Nat.lt_one_iff.mp ht, versionSpace_zero _ _ _ _ le_rfl, hF₀_eq, mem_pessimisticSet_iff]
      exact ⟨⟨⟩, fun _ hg ↦ by rcases hg with rfl | rfl <;> norm_num [a, f₀, f₁]⟩,
    hstep, by rw [helu0, Finset.range_one, Finset.sum_singleton]; dsimp [p, x]
              rw [integral_dirac, versionSpace_zero _ _ _ _ le_rfl, hF₀_eq, hw0]; norm_num,
    hkappa, fun ω ↦ ⟨by
      rw [hreg_val ω, helu0, add_zero]
      linarith [sInf_kappa_le_of_nonpos (g := fun κ ↦ (∑ t ∈ Finset.range 1, stepTradeoff ℓ κ
        (pTilde t ω) (p t ω) (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t)
        (x t ω)) + κ * 0) (by simpa using hstep 1 le_rfl 0 zero_lt_one ω)],
      by rw [hreg_val ω, helu0]; linarith⟩,
    ⟨hF₀'_eq.symm ▸ Or.inr rfl, hF'_bdd,
      dirac_OR_zero P 1 δ hδ_pos.le a' x zHat' le_rfl (fun _ _ _ ↦ by simp [a', f₁', zHat']),
      hOL', fun t ht ω ↦ by
        rw [Nat.lt_one_iff.mp ht, versionSpace_zero _ _ _ _ le_rfl, hF₀'_eq]
        exact mem_optimisticSet_of_exists_le_zero (L := -1) (Set.mem_univ 1)
          (fun g hg ↦ (hF'_bdd g (hF₀'_eq.symm ▸ hg) (1, ())).1) ⟨f₀, Or.inl rfl, by simp [f₀]⟩,
      by rw [helu0', Finset.range_one, Finset.sum_singleton]; simp [a', f₁']⟩⟩

/-- **Counterexample E1 (positive-confidence-budget companion)**: at `T = 20`, `δ = 1 / 4` (so
`0 < 1 - 3 * δ = 1 / 4`), `regOR = 0`, `regOL = 0`, all oracle, support, and `κ = 1` tradeoff
hypotheses hold on `Fin 21`, yet `constrainedRegret = 20` strictly exceeds both the `κ`-infimum
bound and the `κ = 1` bound on every sample point (`P.real = 0 < 1 - 3 * δ`). -/
theorem counterexample_mainTheorem_zero_regOR_posProb :
    let A_set : Set (Fin 21) := Set.univ
    let A₀ : Set (Fin 21) := {0}
    let fFn : Fin 21 → Fin 21 × Unit → ℝ := fun k p ↦
      if p.1.1 < k.1 then 0 else if p.1.1 = k.1 then -1 else 1
    let F : Set (Fin 21 × Unit → ℝ) := Set.range fFn
    let fStar : Fin 21 × Unit → ℝ := fFn 20
    let ℓ : Fin 21 → Unit → Unit → ℝ := fun a _ _ ↦ if a.1 < 20 then 1 else 0
    let P : Measure Unit := Measure.dirac ()
    let a : ℕ → Unit → Fin 21 := fun t _ ↦ if h : t < 21 then ⟨t, h⟩ else 0
    let x : ℕ → Unit → Unit := fun _ _ ↦ ()
    let y : ℕ → Unit → Unit := fun _ _ ↦ ()
    let zHat : ℕ → Unit → ℝ := fun _ _ ↦ 0
    let pTilde : ℕ → Unit → Measure (Fin 21) := fun _ _ ↦ Measure.dirac 20
    let p : ℕ → Unit → Measure (Fin 21) := fun t _ ↦ Measure.dirac (a t ())
    let δ : ℝ := 1 / 4
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 1 - 3 * δ ∧
      A₀.Nonempty ∧ A₀ ⊆ A_set ∧ fStar ∈ initialSafeClass F A₀ ∧
      (∀ f ∈ initialSafeClass F A₀, ∀ u : Fin 21 × Unit, f u ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ a' ∈ A_set, ∀ x' y' : Unit, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1) ∧
      SatisfiesOnlineRegressionOracle P fStar 20 δ a x zHat 0 ∧
      SatisfiesOnlineLearningOracle P ℓ 20 δ
        (fun t ω ↦ optimisticSet A_set
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω))
        x y pTilde 0 ∧
      (∀ t < 20, ∀ ω, a t ω ∈ pessimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω)) ∧
      (∀ κ ≥ (1 : ℝ), ∀ t < 20, ∀ ω, stepTradeoff ℓ κ (pTilde t ω) (p t ω)
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (x t ω) ≤ 0) ∧
      P.real {ω |
        let F_seq := fun t ↦
          versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t
        constrainedRegret A_set ℓ fStar 20 (a · ω) (x · ω) (y · ω) ≤
          sInf {v : ℝ | ∃ κ > 0,
            v = (∑ t ∈ Finset.range 20,
              stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
              κ * eluderComplexityBound (initialSafeClass F A₀) 0 20} + 0 +
            Real.sqrt (2 * (20 : ℝ) * Real.log (1 / δ)) ∧
        constrainedRegret A_set ℓ fStar 20 (a · ω) (x · ω) (y · ω) ≤
          1 * eluderComplexityBound (initialSafeClass F A₀) 0 20 + 0 +
            Real.sqrt (2 * (20 : ℝ) * Real.log (1 / δ))} < 1 - 3 * δ := by
  intro A_set A₀ fFn F fStar ℓ P a x y zHat pTilde p δ
  have hF₀_eq : initialSafeClass F A₀ = F := initialSafeClass_eq_self_of_forall fun _ hg _ hb _ ↦ by
    obtain ⟨k, rfl⟩ := hg; rw [Set.mem_singleton_iff.mp hb]; dsimp [fFn]
    rcases (Nat.zero_le k.1).lt_or_eq with hlt | heq <;> [simp [hlt]; simp [← heq]]
  have hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : Fin 21 × Unit, f u ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ hf _ ↦ by
      obtain ⟨k, rfl⟩ := hF₀_eq ▸ hf; dsimp [fFn]; split_ifs <;> constructor <;> norm_num
  have hℓ_bdd : ∀ b ∈ A_set, ∀ x' y' : Unit, ℓ b x' y' ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ _ _ _ ↦ by dsimp [ℓ]; split_ifs <;> constructor <;> norm_num
  have ha_val : ∀ {s : ℕ}, s < 20 → ∀ ω, (a s ω).1 = s :=
    fun {s} hs _ ↦ by simp [a, show s < 21 by omega]
  have hvs_mem : ∀ {t : ℕ}, t < 20 → ∀ (k : Fin 21) (ω : Unit),
      t ≤ k.1 ↔ fFn k ∈ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t := by
    intro t ht k ω; rw [mem_versionSpace_iff, hF₀_eq]
    refine ⟨fun htk ↦ ⟨⟨k, rfl⟩, (Finset.sum_eq_zero fun s hs ↦ by
        have hsk : (a s ω).1 < k.1 := (ha_val (lt_trans (Finset.mem_range.mp hs) ht) ω).symm ▸
          lt_of_lt_of_le (Finset.mem_range.mp hs) htk
        dsimp [fFn, zHat]; simp [hsk]).le⟩, fun ⟨_, hsum⟩ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hterm := Finset.single_le_sum (f := fun s ↦ (fFn k (a s ω, x s ω) - zHat s ω) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hlt)
    have hfk : fFn k (a k.1 ω, x k.1 ω) = -1 := by dsimp [fFn]; simp [ha_val (lt_trans hlt ht) ω]
    linarith [show (1 : ℝ) ≤ (fFn k (a k.1 ω, x k.1 ω) - zHat k.1 ω) ^ 2 by rw [hfk]; simp [zHat]]
  have hw_at : ∀ {t : ℕ} (ht : t < 20) (ω : Unit), classWidth
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (a t ω, x t ω) = 1 :=
    fun {t} ht ω ↦ by
      have hba := bddAbove_diff_of_abs_le
        (G := versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t) (B := 1)
        fun g hg ↦ abs_le.mpr (hF_bdd g (versionSpace_subset _ _ _ _ _ _ hg) (a t ω, x t ω))
      refine le_antisymm (classWidth_le zero_le_one fun g hg g' hg' ↦ ?_) ?_
      · obtain ⟨k, rfl⟩ := (hF₀_eq ▸ versionSpace_subset _ _ _ _ _ _ hg : g ∈ F)
        obtain ⟨k', rfl⟩ := (hF₀_eq ▸ versionSpace_subset _ _ _ _ _ _ hg' : g' ∈ F)
        have := (hvs_mem ht k ω).mpr hg; have := (hvs_mem ht k' ω).mpr hg'
        dsimp [fFn]; rw [ha_val ht ω]; split_ifs <;> first | omega | norm_num
      · have hsub := sub_le_classWidth hba ((hvs_mem ht ⟨t + 1, by omega⟩ ω).mp (Nat.le_succ t))
          ((hvs_mem ht ⟨t, by omega⟩ ω).mp le_rfl)
        dsimp [fFn] at hsub
        simp only [ha_val ht ω, Nat.lt_succ_self, ↓reduceIte, lt_irrefl] at hsub; linarith
  obtain ⟨hOL, hbest_fn⟩ := dirac_OL_and_bestSafe_zero (P := P) (aOpt := (20 : Fin 21)) δ
    (F₀ := initialSafeClass F A₀) (ℓ := ℓ) (T := 20) (L_f := -1) (a := (a · ()))
    (zHat := (zHat · ())) (regOR := 0) (by norm_num) (by norm_num [δ]) (Set.mem_univ 20)
    (fun b hb ↦ (hℓ_bdd b hb () ()).1) (by simp [ℓ]) (fun g hg ↦ (hF_bdd g hg (20, ())).1)
    fun t ht ↦ ⟨fStar, hF₀_eq.symm ▸ ⟨20, rfl⟩, (mem_versionSpace_iff.mp
      ((hvs_mem ht 20 ()).mp (Nat.le_of_lt ht))).2, by dsimp [fStar, fFn]; simp⟩
  have hreg_val : ∀ ω, constrainedRegret A_set ℓ fStar 20 (a · ω) (x · ω) (y · ω) = 20 := by
    rintro ⟨⟩; rw [constrainedRegret_def, cumLoss_def,
      hbest_fn fStar (hF₀_eq.symm ▸ ⟨20, rfl⟩) (fun _ ↦ by dsimp [fStar, fFn]; simp), sub_zero,
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
        simp [ℓ, (ha_val (Finset.mem_range.mp ht) ()).symm ▸ Finset.mem_range.mp ht]]; norm_num
  have helu0 := eluderComplexityBound_zero_regOR_eq_zero (initialSafeClass F A₀) 20
  have hsqrt_lt : Real.sqrt (2 * (20 : ℝ) * Real.log (1 / δ)) < 20 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by
      have := Real.log_le_sub_one_of_pos (by norm_num [δ] : (0 : ℝ) < 1 / δ)
      norm_num [δ] at this; nlinarith)
  refine ⟨⟨by norm_num [δ], by norm_num [δ]⟩, by norm_num [δ], ⟨0, rfl⟩, Set.subset_univ _,
    hF₀_eq.symm ▸ ⟨20, rfl⟩, hF_bdd, hℓ_bdd,
    dirac_OR_zero P 20 δ (by norm_num [δ]) a x zHat le_rfl (fun t ht ω ↦ by
      have : (a t ω).1 < 20 := (ha_val ht ω).symm ▸ ht; dsimp [fStar, fFn, zHat]; simp [this]),
    hOL, fun t ht ω ↦ by
      rw [mem_pessimisticSet_iff]; refine ⟨⟨⟩, fun g hg ↦ ?_⟩
      obtain ⟨k, rfl⟩ := (hF₀_eq ▸ versionSpace_subset _ _ _ _ _ _ hg : g ∈ F)
      have := (hvs_mem ht k ω).mpr hg; dsimp [fFn]; rw [ha_val ht ω]
      split_ifs <;> first | omega | norm_num,
    fun κ hκ t ht ω ↦ by
      have hat : (a t ω).1 < 20 := (ha_val ht ω).symm ▸ ht
      rw [stepTradeoff_def, show (Set.range fun y' : Unit ↦ (∫ b, ℓ b (x t ω) y' ∂(p t ω)) -
          (∫ b, ℓ b (x t ω) y' ∂(pTilde t ω))) = {1} by ext; simp [p, pTilde, ℓ, hat],
        csSup_singleton, show ∫ b, classWidth (versionSpace (initialSafeClass F A₀)
          (a · ω) (x · ω) (zHat · ω) 0 t) (b, x t ω) ∂(p t ω) = 1 by
          dsimp [p]; rw [integral_dirac]; exact hw_at ht ω]; linarith,
    ?_⟩
  rw [show {ω | let F_seq := fun t ↦
        versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 0 t
      constrainedRegret A_set ℓ fStar 20 (a · ω) (x · ω) (y · ω) ≤
        sInf {v : ℝ | ∃ κ > 0, v = (∑ t ∈ Finset.range 20,
          stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
          κ * eluderComplexityBound (initialSafeClass F A₀) 0 20} + 0 +
          Real.sqrt (2 * (20 : ℝ) * Real.log (1 / δ)) ∧
        constrainedRegret A_set ℓ fStar 20 (a · ω) (x · ω) (y · ω) ≤
          1 * eluderComplexityBound (initialSafeClass F A₀) 0 20 + 0 +
          Real.sqrt (2 * (20 : ℝ) * Real.log (1 / δ))} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h2⟩; rw [hreg_val ω, helu0, mul_zero, zero_add] at h2; linarith,
      measureReal_empty]; norm_num [δ]

/-! ### E2: Pathwise Conditional-Expectation Width Failure -/

/-- **Counterexample E2**: under `T = 400`, `regOR = 1` (with `B ^ 2 / 2 = 1 / 2 ≤ 1`), `A = Fin 2`,
`A₀ = Set.univ`, and uniform i.i.d. sampling on `Fin 400 → Fin 2`, every measurability,
conditional-expectation, boundedness, and regression-oracle hypothesis of `lem:ap:sumofwidths`
holds, yet the pathwise cumulative conditional-expectation width exceeds
`eluderComplexityBound F₀ 1 400` with strictly positive probability at least `(1 / 2) ^ 400`. -/
theorem counterexample_sumOfWidths_pathwise_condExp :
    let A_set : Set (Fin 2) := Set.univ
    let f₀ : Fin 2 × Unit → ℝ := fun _ ↦ 0
    let f₁ : Fin 2 × Unit → ℝ := fun p ↦ if p.1 = 1 then -1 else 0
    let F₀ : Set (Fin 2 × Unit → ℝ) := {f₀, f₁}
    let a : ℕ → (Fin 400 → Fin 2) → Fin 2 := fun t ω ↦ if h : t < 400 then ω ⟨t, h⟩ else 0
    let x : ℕ → (Fin 400 → Fin 2) → Unit := fun _ _ ↦ ()
    let zHat : ℕ → (Fin 400 → Fin 2) → ℝ := fun _ _ ↦ 0
    ∃ (P : Measure (Fin 400 → Fin 2)) (ℱ : Filtration ℕ inferInstance)
      (p : ℕ → (Fin 400 → Fin 2) → Measure (Fin 2)),
      IsProbabilityMeasure P ∧
      initialSafeClass F₀ A_set = F₀ ∧
      (∀ f ∈ F₀, ∀ u : Fin 2 × Unit, |f u| ≤ (1 : ℝ)) ∧
      ((1 : ℝ) ^ 2 / 2 ≤ 1) ∧
      SatisfiesOnlineRegressionOracle P f₀ 400 0 a x zHat 1 ∧
      (∀ t < 400, ∀ ω, IsSupportedProbMeasure (p t ω)
        (pessimisticSet A_set (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω))) ∧
      (∀ t < 400, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
        ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t)
          (a t ω, x t ω))) ∧
      (∀ t < 400, P[fun ω ↦
        ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t)
          (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t)
          (a', x t ω) ∂(p t ω)) ∧
      eluderComplexityBound F₀ 1 400 ≤ 580 / 3 ∧
      (1 / 2 : ℝ) ^ 400 ≤ P.real {ω | eluderComplexityBound F₀ 1 400 < ∑ t ∈ Finset.range 400,
        ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t)
          (a', x t ω) ∂(p t ω)} ∧
      0 < P.real {ω | eluderComplexityBound F₀ 1 400 < ∑ t ∈ Finset.range 400,
        ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t)
          (a', x t ω) ∂(p t ω)} := by
  intro A_set f₀ f₁ F₀ a x zHat
  let P := unifFin2ProdMeasure 400; let ℱ := unifFin2ProdFiltration 400
  have hP_prob : IsProbabilityMeasure P := by dsimp [P, unifFin2ProdMeasure]; infer_instance
  let p : ℕ → (Fin 400 → Fin 2) → Measure (Fin 2) := fun _ _ ↦ unifFin2PMF.toMeasure
  let E_set : ℕ → Set (Fin 400 → Fin 2) := fun t ↦
    {ω | (∑ s ∈ Finset.range t, if h : s < 400 then (if ω ⟨s, h⟩ = 1 then (1 : ℝ) else 0)
      else 0) ≤ 1}
  have hE_meas : ∀ t : ℕ, Measurable[ℱ t] (fun ω ↦ if ω ∈ E_set t then (1 : ℝ) else 0) := fun t ↦
    Measurable.ite ((Finset.measurable_sum (Finset.range t) fun s hs ↦ by
      by_cases hs4 : s < 400
      · simp only [hs4, ↓reduceDIte]
        have hc : Measurable[ℱ t] (fun ω : Fin 400 → Fin 2 ↦ ω ⟨s, hs4⟩) := Measurable.of_comap_le
          (le_iSup₂_of_le (⟨s, hs4⟩ : Fin 400) (Finset.mem_range.mp hs) le_rfl)
        exact Measurable.ite (hc (measurableSet_singleton 1)) measurable_const measurable_const
      · simp only [hs4, ↓reduceDIte]; exact measurable_const) measurableSet_Iic)
      measurable_const measurable_const
  have hf1_vs : ∀ {t : ℕ}, t < 400 → ∀ ω : Fin 400 → Fin 2,
      f₁ ∈ versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t ↔ ω ∈ E_set t := fun {t} ht ω ↦ by
    rw [mem_versionSpace_iff, show ∑ s ∈ Finset.range t, (f₁ (a s ω, x s ω) - zHat s ω) ^ 2 =
        ∑ s ∈ Finset.range t, (if h : s < 400 then (if ω ⟨s, h⟩ = 1 then (1 : ℝ) else 0) else 0)
      from Finset.sum_congr rfl fun s hs ↦ by
        dsimp [a, f₁, zHat]; simp only [lt_trans (Finset.mem_range.mp hs) ht, ↓reduceDIte]
        split_ifs <;> norm_num]
    simp only [show f₁ ∈ F₀ from Or.inr rfl, true_and, E_set, Set.mem_ofPred_eq]
  have hw_eq : ∀ {t : ℕ}, t < 400 → ∀ (ω : Fin 400 → Fin 2) (b : Fin 2),
      classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t) (b, x t ω) =
        if b = 1 ∧ ω ∈ E_set t then (1 : ℝ) else 0 := fun {t} ht ω b ↦ by
    have hf0_vs : f₀ ∈ versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t :=
      mem_versionSpace_iff.mpr ⟨Or.inl rfl, by simp [f₀, zHat]⟩
    by_cases hω : ω ∈ E_set t
    · rw [show versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t = {f₀, f₁} from
        Set.Subset.antisymm (versionSpace_subset _ _ _ _ _ _) fun _ hg ↦ by
          rcases hg with rfl | rfl <;> [exact hf0_vs; exact (hf1_vs ht ω).mpr hω],
        classWidth_two_eq]
      by_cases hb1 : b = 1 <;> simp [hω, hb1, f₀, f₁]
    · rw [show versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t = {f₀} from Set.Subset.antisymm
          (fun _ hg ↦ (versionSpace_subset _ _ _ _ _ _ hg).elim id fun h ↦
            False.elim (hω ((hf1_vs ht ω).mp (h ▸ hg))))
          (Set.singleton_subset_iff.mpr hf0_vs), classWidth_singleton]; simp [hω]
  have helu_le : eluderComplexityBound F₀ 1 400 ≤ 580 / 3 := by
    have hdim : eluderDim F₀ (1 / 3) ≤ 1 :=
      (eluderDim_le_choose_two (F := F₀) ((Set.finite_singleton f₁).insert f₀)
        (ε := (1 / 3 : ℝ)) (by norm_num)).trans (Nat.cast_le.mpr <| (Nat.choose_le_choose 2 (by
          rw [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
          exact Finset.card_insert_le _ _)).trans (by decide : Nat.choose 2 2 ≤ 1))
    have hterm := eluderComplexityBound_le_term (F₀ := F₀) (regOR := 1) (T := 400) (α := 1 / 3)
      zero_le_one (by norm_num) (ne_top_of_le_ne_top ENat.one_ne_top hdim)
    have hnat : ((eluderDim F₀ (1 / 3)).toNat : ℝ) ≤ 1 := by
      exact_mod_cast ENat.toNat_le_of_le_natCast (by simpa using hdim)
    rw [eluderComplexityTerm_def] at hterm; nlinarith
  have hprob_ge : (1 / 2 : ℝ) ^ 400 ≤ P.real {ω | eluderComplexityBound F₀ 1 400 <
      ∑ t ∈ Finset.range 400, ∫ a', classWidth
        (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t) (a', x t ω) ∂(p t ω)} := by
    let ω₀ : Fin 400 → Fin 2 := fun _ ↦ 0
    refine (unifFin2ProdMeasure_singleton_real 400 ω₀).symm.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr ?_) (measure_ne_top P _))
    have hsum : (∑ t ∈ Finset.range 400, ∫ a', classWidth
        (versionSpace F₀ (a · ω₀) (x · ω₀) (zHat · ω₀) 1 t) (a', x t ω₀) ∂(p t ω₀)) = 200 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun t ht ↦ by
        rw [show p t ω₀ = unifFin2PMF.toMeasure from rfl, integral_unifFin2PMF,
          hw_eq (Finset.mem_range.mp ht) ω₀ 0, hw_eq (Finset.mem_range.mp ht) ω₀ 1]
        simp [E_set, ω₀]]; norm_num
    change eluderComplexityBound F₀ 1 400 < _; linarith
  refine ⟨P, ℱ, p, hP_prob,
    initialSafeClass_eq_self_of_forall fun _ hf _ _ _ ↦ by
      rcases hf with rfl | rfl <;> [simp [f₀]; (dsimp [f₁]; split_ifs <;> norm_num)],
    fun _ hf _ ↦ by
      rcases hf with rfl | rfl <;> [norm_num [f₀]; (dsimp [f₁]; split_ifs <;> norm_num)],
    by norm_num, by
      rw [satisfiesOnlineRegressionOracle_def, show {ω | ∑ t ∈ Finset.range 400,
          (zHat t ω - f₀ (a t ω, x t ω)) ^ 2 ≤ 1} = Set.univ by ext; simp [zHat, f₀], probReal_univ]
      norm_num,
    fun t _ ω ↦ by
      rw [show pessimisticSet A_set (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω) =
          Set.univ by
        ext b; rw [mem_pessimisticSet_iff]; refine ⟨(·.1), fun hb ↦ ⟨hb, fun _ hg ↦ ?_⟩⟩
        rcases versionSpace_subset _ _ _ _ _ _ hg with rfl | rfl <;>
          [simp [f₀]; (dsimp only [f₁]; split_ifs <;> norm_num)]]
      exact isSupportedProbMeasure_toMeasure _ (Set.subset_univ _),
    fun t ht ↦ by
      rw [show (fun ω : Fin 400 → Fin 2 ↦ classWidth (versionSpace F₀ (a · ω) (x · ω)
          (zHat · ω) 1 t) (a t ω, x t ω)) = fun ω ↦
            (if ω ⟨t, ht⟩ = 1 then (1 : ℝ) else 0) * (if ω ∈ E_set t then 1 else 0) by
        ext ω; rw [hw_eq ht ω (a t ω), show a t ω = ω ⟨t, ht⟩ by simp [a, ht]]
        by_cases h1 : ω ⟨t, ht⟩ = 1 <;> by_cases hE : ω ∈ E_set t <;> simp [h1, hE]]
      have hcoord : Measurable[ℱ (t + 1)] (fun ω : Fin 400 → Fin 2 ↦ ω ⟨t, ht⟩) :=
        Measurable.of_comap_le (le_iSup₂_of_le (⟨t, ht⟩ : Fin 400) (Nat.lt_succ_self t) le_rfl)
      exact ((Measurable.ite (hcoord (measurableSet_singleton 1)) measurable_const
        measurable_const).mul ((hE_meas t).mono (ℱ.mono (Nat.le_succ t))
          le_rfl)).stronglyMeasurable,
    fun t ht ↦ by
      let g : Fin 2 → (Fin 400 → Fin 2) → ℝ := fun b ω ↦ if b = 1 ∧ ω ∈ E_set t then 1 else 0
      have hce := unifFin2Prod_condExp_coord_mul ht g fun b ↦ by
        by_cases hb : b = 1 <;> simp [g, hb, (hE_meas t).stronglyMeasurable,
          stronglyMeasurable_const]
      rw [← (by ext ω; rw [hw_eq ht ω (a t ω)]; simp [g, a, ht] :
        (fun ω : Fin 400 → Fin 2 ↦ classWidth (versionSpace F₀ (a · ω) (x · ω)
          (zHat · ω) 1 t) (a t ω, x t ω)) = fun ω ↦ g (ω ⟨t, ht⟩) ω)] at hce
      filter_upwards [hce] with ω hω
      rw [hω, show p t ω = unifFin2PMF.toMeasure from rfl,
        integral_unifFin2PMF fun a' ↦ classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) 1 t)
          (a', x t ω), hw_eq ht ω 0, hw_eq ht ω 1],
    helu_le, hprob_ge, lt_of_lt_of_le (by positivity) hprob_ge⟩

/-! ### E3: Failure of `literalPessimisticKappa` over `Δ(P_t)` -/

private lemma closedBall_pessimistic_unitLinear_fin1 {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    pessimisticSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (unitLinearConstraintClass 1 b) () = Metric.closedBall 0 b := by
  ext v; simp only [mem_pessimisticSet_iff, mem_closedBall_zero_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ (eq_or_ne v 0).elim (fun h ↦ by simpa [h] using hb) fun hv0 ↦ ?_,
    fun hv ↦ ⟨by linarith, fun g hg ↦ ?_⟩⟩
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hle := hv (fun q ↦ @inner ℝ _ _ ((‖v‖⁻¹) • v) q.1 - b)
      (mem_unitLinearConstraintClass_iff.mpr ⟨(‖v‖⁻¹) • v, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'],
        fun _ ↦ rfl⟩)
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp [hpos.ne']] at hle; linarith
  · obtain ⟨w, hw, hgw⟩ := mem_unitLinearConstraintClass_iff.mp hg; rw [hgw (v, ())]
    linarith [real_inner_le_norm w v, mul_le_mul hw hv (norm_nonneg v) zero_le_one]

private lemma scalingFactor_closedBall_unitVec {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1) :
    scalingFactor (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) b) e = b :=
  le_antisymm
    (by
      rw [scalingFactor_def]
      exact Real.sSup_le
        (fun _ ⟨hγ, hm⟩ ↦ by rwa [mem_closedBall_zero_iff, norm_smul_unit he hγ.1] at hm) hb)
    (le_scalingFactor_of_mem ⟨hb, hb1⟩ (by rw [mem_closedBall_zero_iff, norm_smul_unit he hb]))

private lemma linearScalingMapping_eq_self_of_supp {d : ℕ}
    {q : Measure (EuclideanSpace ℝ (Fin d))} {A₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hq : IsSupportedProbMeasure q A₀) : linearScalingMapping q A₀ = q := by
  rw [linearScalingMapping_def, Measure.map_congr ((ae_mem_of_isSupportedProbMeasure hq).mono
    fun v hv ↦ by dsimp; rw [scalingFactor_eq_one_of_mem hv, one_smul] :
      (fun v : EuclideanSpace ℝ (Fin d) ↦ scalingFactor A₀ v • v) =ᵐ[q] id), Measure.map_id]

private lemma fin1_linear_litKappa_core {b zVal : ℝ} {T : ℕ} {δ : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hT : 0 < T) (hδ : 0 ≤ δ) (hz : zVal = -(2 * b)) (hreg : (T : ℝ) * (2 * b) ^ 2 ≤ 1) :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let A₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 b
    let F := linearConstraintClass 1 b
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let fStar : EuclideanSpace ℝ (Fin 1) × Unit → ℝ := fun p ↦ @inner ℝ _ _ (-e₀) p.1 - b
    let ℓ : EuclideanSpace ℝ (Fin 1) → Unit → Unit → ℝ := fun a _ _ ↦ (1 - @inner ℝ _ _ e₀ a) / 2
    let a : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ b • e₀
    let u : ℕ → Unit → Unit := fun _ _ ↦ ()
    let zHat : ℕ → Unit → ℝ := fun _ _ ↦ zVal
    let pTilde : ℕ → Unit → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ _ ↦ Measure.dirac e₀
    let M : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) → Set (EuclideanSpace ℝ (Fin 1)) →
      Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) → Unit → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun _ q P _ _ ↦ linearScalingMapping q P
    let Fs := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ()) (u · ()) (zHat · ()) 1 t
    (∀ a' ∈ X, ‖a'‖ ≤ (1 : ℝ)) ∧ fStar ∈ initialSafeClass F A₀ ∧
      initialSafeClass F A₀ = unitLinearConstraintClass 1 b ∧
      (∀ f ∈ initialSafeClass F A₀, ∀ a' ∈ X, |f (a', ())| ≤ (1 : ℝ) + b) ∧
      (∀ a' ∈ X, ∀ x' y' : Unit, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a' ∈ X, ∀ a'' ∈ X, ∀ y' : Unit, |ℓ a' () y' - ℓ a'' () y'| ≤ (1 / 2) * ‖a' - a''‖) ∧
      SatisfiesOnlineRegressionOracle (Measure.dirac ()) fStar T δ a u zHat 1 ∧
      SatisfiesOnlineLearningOracle (Measure.dirac ()) ℓ T δ
        (fun t ω ↦ optimisticSet X (versionSpace (initialSafeClass F A₀)
          (a · ω) (u · ω) (zHat · ω) 1 t) (u t ω)) u u pTilde 0 ∧
      (∀ t < T, ∀ ω, linearScalingMapping (pTilde t ω) (pessimisticSet X (versionSpace
          (initialSafeClass F A₀) (a · ω) (u · ω) (zHat · ω) 1 t) (u t ω)) = Measure.dirac (a t ω) ∧
        a t ω ∈ pessimisticSet X (versionSpace (initialSafeClass F A₀)
          (a · ω) (u · ω) (zHat · ω) 1 t) (u t ω)) ∧
      literalPessimisticKappa X ℓ T Fs M = 0 ∧
      (∀ ω, constrainedRegret X ℓ fStar T (a · ω) (u · ω) (u · ω) = (T : ℝ) * ((1 - b) / 2)) := by
  subst hz; intro X A₀ F e₀ fStar ℓ a u zHat pTilde M Fs
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_X : e₀ ∈ X := mem_closedBall_zero_iff.mpr he₀.le
  have hX_bdd : ∀ a' ∈ X, ‖a'‖ ≤ (1 : ℝ) := fun _ ha' ↦ mem_closedBall_zero_iff.mp ha'
  have hF₀_eq : initialSafeClass F A₀ = unitLinearConstraintClass 1 b :=
    initialSafeClass_linearConstraintClass_eq hb (by ext v; simp [A₀])
  have hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ a' ∈ X, |f (a', ())| ≤ (1 : ℝ) + b :=
    fun _ hf a' ha' ↦ by
      obtain ⟨w, hw, hgw⟩ := mem_unitLinearConstraintClass_iff.mp (hF₀_eq ▸ hf); rw [hgw _]
      linarith [abs_inner_le_mul hw (hX_bdd a' ha'), abs_sub (@inner ℝ _ _ w a') b,
        abs_of_nonneg hb.le]
  have hℓ_bdd : ∀ a' ∈ X, ∀ x' y' : Unit, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1 := fun a' ha' _ _ ↦ by
    obtain ⟨_, _⟩ := abs_le.mp (abs_inner_le_mul he₀.le (hX_bdd a' ha'))
    dsimp [ℓ]; constructor <;> linarith
  have hℓ_lip : ∀ a' ∈ X, ∀ a'' ∈ X, ∀ y' : Unit,
      |ℓ a' () y' - ℓ a'' () y'| ≤ (1 / 2) * ‖a' - a''‖ := fun a' _ a'' _ _ ↦ by
    dsimp [ℓ]; rw [show (1 - @inner ℝ _ _ e₀ a') / 2 - (1 - @inner ℝ _ _ e₀ a'') / 2 =
        -(@inner ℝ _ _ e₀ (a' - a'')) / 2 by rw [inner_sub_right]; ring,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_inner_le_mul he₀.le (le_refl ‖a' - a''‖)]
  have hvs_eq : ∀ {t : ℕ}, t < T → ∀ ω : Unit,
      versionSpace (initialSafeClass F A₀) (a · ω) (u · ω) (zHat · ω) 1 t =
        unitLinearConstraintClass 1 b := fun {t} ht ω ↦
    Set.Subset.antisymm ((versionSpace_subset _ _ _ _ _ _).trans hF₀_eq.le) fun _ hg ↦ by
      rw [mem_versionSpace_iff, hF₀_eq]; refine ⟨hg, ?_⟩
      obtain ⟨w, hw, hgw⟩ := mem_unitLinearConstraintClass_iff.mp hg
      refine (Finset.sum_le_sum (g := fun _ ↦ (2 * b) ^ 2) fun s _ ↦ ?_).trans ?_
      · rw [hgw _]; dsimp [a, zHat]
        have ⟨hL, hR⟩ := abs_le.mp (abs_inner_le_mul hw (norm_smul_unit he₀ hb.le).le)
        rw [one_mul] at hL hR; rw [sq_le_sq, abs_of_pos (by positivity : (0 : ℝ) < 2 * b)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le) (sq_nonneg _)).trans hreg
  have hP_eq := closedBall_pessimistic_unitLinear_fin1 hb.le hb1
  have hfStar_mem : fStar ∈ initialSafeClass F A₀ :=
    hF₀_eq.symm ▸ mem_unitLinearConstraintClass_iff.mpr ⟨-e₀, by simp [he₀], fun _ ↦ rfl⟩
  have hfStar_e0 : fStar (e₀, ()) ≤ 0 := by
    dsimp [fStar]; rw [inner_neg_left, real_inner_self_eq_norm_sq, he₀]; linarith
  obtain ⟨hOL, hbest_fn⟩ := dirac_OL_and_bestSafe_zero (P := Measure.dirac ()) (aOpt := e₀) δ
    (F₀ := initialSafeClass F A₀) (ℓ := ℓ) (T := T) (L_f := -((1 : ℝ) + b)) (a := (a · ()))
    (zHat := (zHat · ())) (regOR := 1) hT hδ he₀_X (fun c hc ↦ (hℓ_bdd c hc () ()).1)
    (by simp [ℓ, he₀]) (fun g hg ↦ (abs_le.mp (hF_bdd g hg e₀ he₀_X)).1) fun t ht ↦
    ⟨fStar, hfStar_mem, (mem_versionSpace_iff.mp ((hvs_eq ht ()).symm ▸ hF₀_eq ▸ hfStar_mem)).2,
      hfStar_e0⟩
  refine ⟨hX_bdd, hfStar_mem, hF₀_eq, hF_bdd, hℓ_bdd, hℓ_lip,
    dirac_OR_zero (Measure.dirac ()) T δ hδ a u zHat zero_le_one (fun _ _ _ ↦ by
      dsimp [zHat, fStar, a]; rw [inner_neg_left, inner_smul_unit_self he₀]; ring),
    hOL, fun t ht ω ↦ ⟨by
      dsimp [pTilde]; rw [hvs_eq ht ω, hP_eq, linearScalingMapping_def, Measure.map_dirac,
        scalingFactor_closedBall_unitVec hb.le hb1 he₀],
      by rw [hvs_eq ht ω, hP_eq, mem_closedBall_zero_iff, norm_smul_unit he₀ hb.le]⟩,
    le_antisymm (by
      rw [literalPessimisticKappa_def]; refine optimalKappaOn_le le_rfl fun t ht _ q hq _ ↦ ?_
      dsimp [Fs, M] at hq ⊢; rw [hvs_eq ht (), hP_eq] at hq ⊢
      rw [linearScalingMapping_eq_self_of_supp hq, sub_self, zero_div])
      (literalPessimisticKappa_nonneg _ _ _ _ _),
    fun ⟨⟩ ↦ by
      rw [constrainedRegret_def, cumLoss_def, hbest_fn fStar hfStar_mem (fun _ ↦ hfStar_e0),
        sub_zero, Finset.sum_congr rfl (g := fun _ ↦ (1 - b) / 2) fun _ _ ↦ by
          dsimp [ℓ, a]; rw [inner_smul_unit_self he₀]]; simp⟩

/-- **Counterexample E3**: defining `κ*` over `Δ(P_t)` (`literalPessimisticKappa`) instead of
`Δ(O_t)` fails `thm:main:maintheorem` on `EuclideanSpace ℝ (Fin 1)` with `X_act = closedBall 0 1`,
`b = 1 / 2`, `A₀ = closedBall 0 (1 / 2)`, `F₀ = unitLinearConstraintClass 1 (1 / 2)`, and
`linearScalingMapping` (`T = 1`, `regOR = 1`, `regOL = 0`, `δ = exp (-1 / 40)`): every oracle and
support hypothesis holds, `literalPessimisticKappa = 0 < 1 / 4 ≤ optimalKappa`, yet
`constrainedRegret = 1 / 4` strictly exceeds `literalPessimisticKappa * ... + regOL +
√(2 T log (1 / δ))` with probability `1`. -/
theorem counterexample_literalPessimisticKappa_fails :
    let X_act : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let A₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let F := linearConstraintClass 1 (1 / 2)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let fStar : EuclideanSpace ℝ (Fin 1) × Unit → ℝ := fun p ↦ @inner ℝ _ _ (-e₀) p.1 - 1 / 2
    let ℓ : EuclideanSpace ℝ (Fin 1) → Unit → Unit → ℝ :=
      fun a _ _ ↦ (1 - @inner ℝ _ _ e₀ a) / 2
    let P : Measure Unit := Measure.dirac ()
    let a : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ (1 / 2 : ℝ) • e₀
    let x : ℕ → Unit → Unit := fun _ _ ↦ ()
    let y : ℕ → Unit → Unit := fun _ _ ↦ ()
    let zHat : ℕ → Unit → ℝ := fun _ _ ↦ -1
    let pTilde : ℕ → Unit → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ _ ↦ Measure.dirac e₀
    let p : ℕ → Unit → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ω ↦ linearScalingMapping (pTilde t ω)
        (pessimisticSet X_act
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω))
    let δ : ℝ := Real.exp (-1 / 40)
    let M_map : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) → Set (EuclideanSpace ℝ (Fin 1)) →
        Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) → Unit → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun _ q P_t _ _ ↦ linearScalingMapping q P_t
    let F_seq : ℕ → Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) :=
      fun t ↦ versionSpace (initialSafeClass F A₀) (a · ()) (x · ()) (zHat · ()) 1 t
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsClosed X_act ∧ Convex ℝ X_act ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ X_act ∧
      (∀ a' ∈ X_act, ‖a'‖ ≤ (1 : ℝ)) ∧
      A₀.Nonempty ∧ A₀ ⊆ X_act ∧ fStar ∈ initialSafeClass F A₀ ∧
      initialSafeClass F A₀ = unitLinearConstraintClass 1 (1 / 2) ∧
      (∀ f ∈ initialSafeClass F A₀, ∀ a' ∈ X_act, |f (a', ())| ≤ (3 / 2 : ℝ)) ∧
      (∀ a' ∈ X_act, ∀ x' y' : Unit, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a' ∈ X_act, ∀ a'' ∈ X_act, ∀ y' : Unit,
        |ℓ a' () y' - ℓ a'' () y'| ≤ (1 / 2) * ‖a' - a''‖) ∧
      SatisfiesOnlineRegressionOracle P fStar 1 δ a x zHat 1 ∧
      SatisfiesOnlineLearningOracle P ℓ 1 δ
        (fun t ω ↦ optimisticSet X_act
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω))
        x y pTilde 0 ∧
      (∀ t < 1, ∀ ω, p t ω = Measure.dirac (a t ω) ∧ a t ω ∈ pessimisticSet X_act
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω)) ∧
      literalPessimisticKappa X_act ℓ 1 F_seq M_map = 0 ∧
      (1 / 4 : ℝ) ≤ optimalKappa X_act ℓ 1 F_seq M_map ∧
      ∀ ω,
        literalPessimisticKappa X_act ℓ 1 F_seq M_map *
            eluderComplexityBound (initialSafeClass F A₀) 1 1 + 0 +
            Real.sqrt (2 * (1 : ℝ) * Real.log (1 / δ)) <
          constrainedRegret X_act ℓ fStar 1 (a · ω) (x · ω) (y · ω) := by
  intro X_act A₀ F e₀ fStar ℓ P a x y zHat pTilde p δ M_map F_seq
  have hδ_pos : 0 < δ := Real.exp_pos _
  obtain ⟨hX_bdd, hfStar_mem, hF₀_eq, hF_bdd_raw, hℓ_bdd, hℓ_lip, hOR, hOL, hp_dirac, hlit0,
      hreg_val⟩ := fin1_linear_litKappa_core (b := 1 / 2) (zVal := -1) (T := 1) (δ := δ)
        (by norm_num) (by norm_num) zero_lt_one hδ_pos.le (by norm_num) (by norm_num)
  have hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ a' ∈ X_act, |f (a', ())| ≤ (3 / 2 : ℝ) :=
    fun f hf a' ha' ↦ (hF_bdd_raw f hf a' ha').trans (by norm_num)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_X : e₀ ∈ X_act := mem_closedBall_zero_iff.mpr he₀.le
  have hF0 : F_seq 0 = unitLinearConstraintClass 1 (1 / 2) := by
    dsimp [F_seq]; rw [versionSpace_zero _ _ _ _ zero_le_one, hF₀_eq]
  have hw_a0 : classWidth (unitLinearConstraintClass 1 (1 / 2)) ((1 / 2 : ℝ) • e₀, ()) = 1 := by
    have hn : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := norm_smul_unit he₀ (by norm_num)
    refine le_antisymm (classWidth_le zero_le_one fun _ hg _ hg' ↦ ?_) ?_
    · obtain ⟨w, hw, hgw⟩ := mem_unitLinearConstraintClass_iff.mp hg
      obtain ⟨w', hw', hg'w⟩ := mem_unitLinearConstraintClass_iff.mp hg'; rw [hgw _, hg'w _]
      linarith [(abs_le.mp (abs_inner_le_mul hw hn.le)).2,
        (abs_le.mp (abs_inner_le_mul hw' hn.le)).1]
    · have hsub := sub_le_classWidth (bddAbove_diff_of_abs_le
          (G := unitLinearConstraintClass 1 (1 / 2)) (B := 3 / 2) fun g hg ↦
            hF_bdd g (hF₀_eq.symm ▸ hg) ((1 / 2 : ℝ) • e₀)
              (mem_closedBall_zero_iff.mpr (by rw [hn]; norm_num)))
        (mem_unitLinearConstraintClass_iff.mpr ⟨e₀, he₀.le, fun _ ↦ rfl⟩)
        (mem_unitLinearConstraintClass_iff.mpr ⟨-e₀, by simp [he₀], fun _ ↦ rfl⟩)
      rw [inner_neg_left, inner_smul_unit_self he₀] at hsub; linarith
  have hopt_ge : (1 / 4 : ℝ) ≤ optimalKappa X_act ℓ 1 F_seq M_map := by
    have hbdd := (optimalKappa_le_of_bound (A_set := X_act) (ℓ := ℓ) (T := 1) (F_seq := F_seq)
      (M := M_map) zero_le_one fun t ht x' q hq y' ↦ by
        obtain rfl : t = 0 := Nat.lt_one_iff.mp ht; obtain rfl : x' = () := rfl
        obtain rfl : y' = () := rfl; rw [hF0] at hq ⊢; dsimp [M_map]
        exact (linear_loss_diff_le_mul_width (d := 1) (b := 1 / 2) (D_ℓ := 1 / 2)
          (D_a := 1) (X_act := X_act) () (by norm_num) (by norm_num) zero_le_one
          Metric.isClosed_closedBall (convex_closedBall 0 1)
          (Metric.mem_closedBall_self zero_le_one) hX_bdd
          (fun a' ha' a'' ha'' ↦ hℓ_lip a' ha' a'' ha'' ()) Set.Subset.rfl hq).trans_eq
          (by norm_num)).2
    refine le_optimalKappa_of_witness zero_lt_one () (by
      rw [hF0]; exact isSupportedProbMeasure_dirac (mem_optimisticSet_of_exists_le_zero
        (L := -(3 / 2 : ℝ)) he₀_X (fun g hg ↦ (abs_le.mp (hF_bdd g (hF₀_eq.symm ▸ hg) e₀
          he₀_X)).1) ⟨fStar, hF₀_eq ▸ hfStar_mem, by
            dsimp [fStar]; rw [inner_neg_left, real_inner_self_eq_norm_sq, he₀]; norm_num⟩))
      () hbdd ?_
    dsimp [M_map]; rw [hF0, closedBall_pessimistic_unitLinear_fin1 (by norm_num) (by norm_num),
      linearScalingMapping_def, Measure.map_dirac, scalingFactor_closedBall_unitVec
        (by norm_num) (by norm_num) he₀, integral_dirac, integral_dirac, integral_dirac,
      hw_a0, div_one]
    simp only [ℓ, inner_smul_unit_self he₀, real_inner_self_eq_norm_sq, he₀]; norm_num
  have hsqrt_lt : Real.sqrt (2 * (1 : ℝ) * Real.log (1 / δ)) < 1 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by
      rw [show 2 * (1 : ℝ) * Real.log (1 / δ) = 1 / 20 by
        dsimp [δ]; rw [one_div, Real.log_inv, Real.log_exp]; ring]; norm_num)
  refine ⟨⟨hδ_pos, Real.exp_lt_one_iff.mpr (by norm_num)⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 1, Metric.mem_closedBall_self zero_le_one, hX_bdd,
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
    fun v hv ↦ mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans (by norm_num)),
    hfStar_mem, hF₀_eq, hF_bdd, hℓ_bdd, hℓ_lip, hOR, hOL, hp_dirac, hlit0, hopt_ge, fun ω ↦ by
      rw [hreg_val ω, hlit0, zero_mul, zero_add, zero_add]; norm_num at hsqrt_lt ⊢; exact hsqrt_lt⟩

/-- **Counterexample E3 (positive-confidence-budget companion)**: with `b = 1 / 100`, `T = 625`,
`δ = 1 / 4` (`0 < 1 - 3 * δ = 1 / 4`), and `regOR = 1`, `versionSpace` stays equal to `F₀` for
all `t < 625`, so `literalPessimisticKappa = 0`, all oracle and support assumptions hold, yet
`constrainedRegret = 625 * (99 / 200)` strictly exceeds the `literalPessimisticKappa` bound
everywhere (`P.real = 0 < 1 - 3 * δ`). -/
theorem counterexample_literalPessimisticKappa_fails_posProb :
    let X_act : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let A₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 100)
    let F := linearConstraintClass 1 (1 / 100)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let fStar : EuclideanSpace ℝ (Fin 1) × Unit → ℝ := fun p ↦ @inner ℝ _ _ (-e₀) p.1 - 1 / 100
    let ℓ : EuclideanSpace ℝ (Fin 1) → Unit → Unit → ℝ :=
      fun a _ _ ↦ (1 - @inner ℝ _ _ e₀ a) / 2
    let P : Measure Unit := Measure.dirac ()
    let a : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ (1 / 100 : ℝ) • e₀
    let x : ℕ → Unit → Unit := fun _ _ ↦ ()
    let y : ℕ → Unit → Unit := fun _ _ ↦ ()
    let zHat : ℕ → Unit → ℝ := fun _ _ ↦ -1 / 50
    let pTilde : ℕ → Unit → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ _ ↦ Measure.dirac e₀
    let p : ℕ → Unit → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ω ↦ linearScalingMapping (pTilde t ω)
        (pessimisticSet X_act
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω))
    let δ : ℝ := 1 / 4
    let M_map : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) → Set (EuclideanSpace ℝ (Fin 1)) →
        Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) → Unit → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun _ q P_t _ _ ↦ linearScalingMapping q P_t
    let F_seq : ℕ → Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) :=
      fun t ↦ versionSpace (initialSafeClass F A₀) (a · ()) (x · ()) (zHat · ()) 1 t
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 1 - 3 * δ ∧
      fStar ∈ initialSafeClass F A₀ ∧
      SatisfiesOnlineRegressionOracle P fStar 625 δ a x zHat 1 ∧
      SatisfiesOnlineLearningOracle P ℓ 625 δ
        (fun t ω ↦ optimisticSet X_act
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω))
        x y pTilde 0 ∧
      (∀ t < 625, ∀ ω, p t ω = Measure.dirac (a t ω) ∧ a t ω ∈ pessimisticSet X_act
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω)) ∧
      literalPessimisticKappa X_act ℓ 625 F_seq M_map = 0 ∧
      P.real {ω |
        constrainedRegret X_act ℓ fStar 625 (a · ω) (x · ω) (y · ω) ≤
          literalPessimisticKappa X_act ℓ 625 F_seq M_map *
            eluderComplexityBound (initialSafeClass F A₀) 1 625 + 0 +
            Real.sqrt (2 * (625 : ℝ) * Real.log (1 / δ))} < 1 - 3 * δ := by
  intro X_act A₀ F e₀ fStar ℓ P a x y zHat pTilde p δ M_map F_seq
  obtain ⟨_, hfStar_mem, _, _, _, _, hOR, hOL, hp_dirac, hlit0, hreg_val⟩ :=
    fin1_linear_litKappa_core (b := 1 / 100) (zVal := -1 / 50) (T := 625) (δ := δ) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [δ]) (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt (2 * (625 : ℝ) * Real.log (1 / δ)) < (625 : ℝ) * (99 / 200) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by
      have := Real.log_le_sub_one_of_pos (by norm_num [δ] : (0 : ℝ) < 1 / δ)
      norm_num [δ] at this; nlinarith)
  refine ⟨⟨by norm_num [δ], by norm_num [δ]⟩, by norm_num [δ], hfStar_mem, hOR, hOL, hp_dirac,
    hlit0, ?_⟩
  rw [show {ω | constrainedRegret X_act ℓ fStar 625 (a · ω) (x · ω) (y · ω) ≤
      literalPessimisticKappa X_act ℓ 625 F_seq M_map *
        eluderComplexityBound (initialSafeClass F A₀) 1 625 + 0 +
        Real.sqrt (2 * (625 : ℝ) * Real.log (1 / δ))} = ∅ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hle; rw [hreg_val ω, hlit0, zero_mul, zero_add, zero_add] at hle
    norm_num at hle hsqrt_lt; linarith, measureReal_empty]; norm_num [δ]

/-! ### E4: Failure of Realized Long-Term Regret Bound Without Azuma Concentration -/

/-- **Counterexample E4 (`lem:mr:longterm`)**: omitting the Azuma–Hoeffding concentration term in
Lemma 4.4 fails realized `constrainedRegret ≤ regOL` with probability `1 - 2 * δ` at `T = 2`,
`A = A₀ = Fin 2`, `δ = 1 / 10`, alternating losses `ℓ_0 = ![0, 1]`, `ℓ_1 = ![1, 0]`, and uniform
randomization `unifFin2PMF` on `Fin 2 → Fin 2`: expected regret is `0` with probability `1`,
regression error is `0` with probability `1`, and conditional-expectation identities hold, yet
`P.real {ω | constrainedRegret ... ≤ 0} = 3 / 4 < 4 / 5 = 1 - 2 * δ`. -/
theorem counterexample_longTerm_realized_regret_without_azuma :
    let A_set : Set (Fin 2) := Set.univ
    let A₀ : Set (Fin 2) := Set.univ
    let fStar : Fin 2 × Unit → ℝ := fun _ ↦ 0
    let F : Set (Fin 2 × Unit → ℝ) := {fStar}
    let ℓ : Fin 2 → Unit → Fin 2 → ℝ := fun a _ out ↦ if a = out then 0 else 1
    let unif2 : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))
      (by rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
    let P : Measure (Fin 2 → Fin 2) := Measure.pi (fun _ : Fin 2 ↦ unif2.toMeasure)
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Fin 2)) :=
      { seq := fun n ↦ ⨆ (s : Fin 2) (_ : s.1 < n),
          MeasurableSpace.comap (fun ω : Fin 2 → Fin 2 ↦ ω s) inferInstance
        mono' := fun _ _ hij ↦ iSup₂_le fun s hs ↦ le_iSup₂_of_le s (lt_of_lt_of_le hs hij) le_rfl
        le' := fun _ ↦ iSup₂_le fun s _ ↦ (measurable_pi_apply s).comap_le }
    let a : ℕ → (Fin 2 → Fin 2) → Fin 2 := fun t ω ↦ if h : t < 2 then ω ⟨t, h⟩ else 0
    let x : ℕ → (Fin 2 → Fin 2) → Unit := fun _ _ ↦ ()
    let y : ℕ → (Fin 2 → Fin 2) → Fin 2 := fun t _ ↦ if t = 0 then 0 else 1
    let zHat : ℕ → (Fin 2 → Fin 2) → ℝ := fun _ _ ↦ 0
    let p : ℕ → (Fin 2 → Fin 2) → Measure (Fin 2) := fun _ _ ↦ unif2.toMeasure
    let δ : ℝ := 1 / 10
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsProbabilityMeasure P ∧
      A₀.Nonempty ∧ A₀ ⊆ A_set ∧ fStar ∈ initialSafeClass F A₀ ∧
      (∀ f ∈ initialSafeClass F A₀, ∀ u : Fin 2 × Unit, |f u| ≤ (1 : ℝ)) ∧
      (∀ b ∈ A_set, ∀ x' : Unit, ∀ out : Fin 2, ℓ b x' out ∈ Set.Icc (0 : ℝ) 1) ∧
      SatisfiesOnlineRegressionOracle P fStar 2 δ a x zHat 1 ∧
      SatisfiesOnlineLearningOracle P ℓ 2 δ
        (fun t ω ↦ optimisticSet A_set
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω))
        x y p 0 ∧
      (∀ t < 2, ∀ ω, a t ω ∈ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω)) ∧
      (∀ t < 2, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ (a t ω) (x t ω) (y t ω))) ∧
      (∀ t < 2, P[fun ω ↦ ℓ (a t ω) (x t ω) (y t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ b, ℓ b (x t ω) (y t ω) ∂(p t ω)) ∧
      P.real {ω | constrainedRegret A_set ℓ fStar 2 (a · ω) (x · ω) (y · ω) ≤ 0} = 3 / 4 ∧
      P.real {ω | constrainedRegret A_set ℓ fStar 2 (a · ω) (x · ω) (y · ω) ≤ 0} < 1 - 2 * δ := by
  intro A_set A₀ fStar F ℓ unif2 P ℱ a x y zHat p δ
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hF_init : initialSafeClass F A₀ = {fStar} :=
    initialSafeClass_eq_self_of_forall fun _ hf _ _ _ ↦ by rw [Set.mem_singleton_iff.mp hf]
  have hO_univ : ∀ t ω, optimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω) =
      Set.univ := fun t ω ↦ by
    have hvs : versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t = {fStar} := by
      ext f; rw [mem_versionSpace_iff, hF_init]
      exact ⟨(·.1), fun hf ↦ ⟨hf, by rw [Set.mem_singleton_iff.mp hf]; simp [fStar, zHat]⟩⟩
    ext b; rw [hvs, mem_optimisticSet_iff]; exact ⟨(·.1), fun hb ↦ ⟨hb, fun _ ↦ by simp [fStar]⟩⟩
  have hsInf1 : ∀ b : Fin 2, ∑ t ∈ Finset.range 2, ℓ b () (y t (fun _ ↦ 0)) = 1 :=
    fun b ↦ by fin_cases b <;> simp [Finset.sum_range_succ, ℓ, y]
  have himg1 : ∀ ω, ((fun b : Fin 2 ↦ ∑ t ∈ Finset.range 2, ℓ b (x t ω) (y t ω)) ''
      Set.univ) = {1} := fun ω ↦ by
    ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ by simpa [x, y] using hsInf1 b,
      fun hr ↦ ⟨0, by simpa [x, y, hr] using hsInf1 0⟩⟩
  have hbest_eq : ∀ ω, bestSafeLoss A_set ℓ fStar 2 (x · ω) (y · ω) = 1 := fun ω ↦ by
    rw [bestSafeLoss_def, show hindsightSafeSet A_set fStar 2 (x · ω) = Set.univ by
        ext; simp [A_set, fStar],
      show (fun b : Fin 2 ↦ fixedActionLoss ℓ 2 b (x · ω) (y · ω)) = fun b ↦ ∑ t ∈ Finset.range 2,
        ℓ b (x t ω) (y t ω) from funext fun _ ↦ fixedActionLoss_def .., himg1 ω, csInf_singleton]
  let ωBad : Fin 2 → Fin 2 := ![1, 0]
  have hcompl : {ω : Fin 2 → Fin 2 |
      constrainedRegret A_set ℓ fStar 2 (a · ω) (x · ω) (y · ω) ≤ 0}ᶜ = {ωBad} := by
    ext ω; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_singleton_iff,
      constrainedRegret_def, cumLoss_def, hbest_eq ω, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [a, x, y, ℓ, Fin.isValue, Nat.lt_add_one, ↓reduceDIte, Nat.zero_lt_succ, one_ne_zero,
      ↓reduceIte, sub_pos]
    refine ⟨fun hgt ↦ ?_, by rintro rfl; simp [ωBad]⟩
    have h0d : (⟨0, by decide⟩ : Fin 2) = 0 := rfl; have h1d : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [h0d, h1d] at hgt
    have h0 : ω 0 = 1 := by
      by_contra h
      have h00 : ω 0 = 0 := Fin.ext (by
        have := (ω 0).2; have : (ω 0).1 ≠ 1 := (h <| Fin.ext ·); omega)
      simp [h00] at hgt; split_ifs at hgt <;> linarith
    have h1 : ω 1 = 0 := by
      by_contra h
      have h11 : ω 1 = 1 := Fin.ext (by
        have := (ω 1).2; have : (ω 1).1 ≠ 0 := (h <| Fin.ext ·); omega)
      simp [h0, h11] at hgt
    ext i; fin_cases i <;> [exact congr_arg Fin.val h0; exact congr_arg Fin.val h1]
  have hprob_eq : P.real {ω | constrainedRegret A_set ℓ fStar 2 (a · ω) (x · ω) (y · ω) ≤ 0} =
      3 / 4 := by
    have hmeas : MeasurableSet
        {ω | constrainedRegret A_set ℓ fStar 2 (a · ω) (x · ω) (y · ω) ≤ 0} := by
      rw [← compl_compl {ω | constrainedRegret A_set ℓ fStar 2 (a · ω) (x · ω) (y · ω) ≤ 0},
        hcompl]; exact (measurableSet_singleton ωBad).compl
    have hbad : P.real {ω | constrainedRegret A_set ℓ fStar 2 (a · ω) (x · ω) (y · ω) ≤ 0}ᶜ =
        1 / 4 := by
      rw [hcompl]; change (unifFin2ProdMeasure 2).real {ωBad} = 1 / 4
      rw [unifFin2ProdMeasure_singleton_real]; norm_num
    linarith [probReal_compl_eq_one_sub (μ := P) hmeas]
  refine ⟨⟨by norm_num, by norm_num⟩, hP_prob, ⟨0, ⟨⟩⟩, Set.subset_univ _, hF_init.symm ▸ rfl,
    fun f hf _ ↦ by
      have hf' : f = fStar := Set.mem_singleton_iff.mp (hF_init ▸ hf)
      rw [hf']; simp [fStar],
    fun _ _ _ _ ↦ by dsimp [ℓ]; split_ifs <;> constructor <;> norm_num,
    by rw [satisfiesOnlineRegressionOracle_def, show {ω | ∑ t ∈ Finset.range 2,
        (zHat t ω - fStar (a t ω, x t ω)) ^ 2 ≤ 1} = Set.univ by ext; simp [zHat, fStar],
        probReal_univ]; norm_num [δ],
    satisfiesOnlineLearningOracle_iff.mpr ⟨fun t _ ω ↦ by
        rw [hO_univ t ω]; exact isSupportedProbMeasure_toMeasure _ (Set.subset_univ _), by
      rw [show {ω : Fin 2 → Fin 2 |
          (∑ t ∈ Finset.range 2, ∫ b, ℓ b (x t ω) (y t ω) ∂(p t ω)) -
          sInf ((fun b ↦ ∑ t ∈ Finset.range 2, ℓ b (x t ω) (y t ω)) ''
            (⋂ t ∈ Finset.range 2, optimisticSet A_set
              (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω))) ≤
            0} = Set.univ from Set.eq_univ_of_forall fun ω ↦ by
        change (∑ t ∈ Finset.range 2, ∫ b, ℓ b (x t ω) (y t ω) ∂(p t ω)) - sInf _ ≤ 0
        rw [show (⋂ t ∈ Finset.range 2, optimisticSet A_set (versionSpace (initialSafeClass F A₀)
            (a · ω) (x · ω) (zHat · ω) 1 t) (x t ω)) = Set.univ by ext; simp [hO_univ],
          himg1 ω, csInf_singleton, Finset.sum_range_succ, Finset.sum_range_one]
        dsimp only [p]; rw [show unif2 = unifFin2PMF from rfl, integral_unifFin2PMF,
          integral_unifFin2PMF]; simp [ℓ, y]; norm_num, probReal_univ]; norm_num [δ]⟩,
    fun t _ ω ↦ by rw [hO_univ t ω]; exact ⟨⟩,
    fun t ht ↦ by
      have hcoord : Measurable[unifFin2ProdFiltration 2 (t + 1)]
          (fun ω : Fin 2 → Fin 2 ↦ ω ⟨t, ht⟩) :=
        Measurable.of_comap_le (le_iSup₂_of_le (⟨t, ht⟩ : Fin 2) (Nat.lt_succ_self t) le_rfl)
      rw [show (fun ω : Fin 2 → Fin 2 ↦ ℓ (a t ω) (x t ω) (y t ω)) =
          fun ω ↦ ℓ (ω ⟨t, ht⟩) () (y t (fun _ ↦ 0)) by
        ext ω; dsimp [a, x, y]; simp only [ht, ↓reduceDIte]]
      exact (@Measurable.comp (Fin 2 → Fin 2) (Fin 2) ℝ (unifFin2ProdFiltration 2 (t + 1))
        inferInstance inferInstance (fun b ↦ ℓ b () (y t (fun _ ↦ 0))) (fun ω ↦ ω ⟨t, ht⟩)
        (measurable_of_countable _) hcoord).stronglyMeasurable,
    fun t ht ↦ by
      let g : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun b _ ↦ ℓ b () (y t (fun _ ↦ 0))
      change (unifFin2ProdMeasure 2)[fun ω' ↦ ℓ (a t ω') (x t ω') (y t ω') |
        unifFin2ProdFiltration 2 t] =ᵐ[unifFin2ProdMeasure 2] _
      filter_upwards [unifFin2Prod_condExp_coord_mul ht g (fun _ ↦ stronglyMeasurable_const)]
        with ω hω
      rw [show (fun ω' : Fin 2 → Fin 2 ↦ ℓ (a t ω') (x t ω') (y t ω')) =
          fun ω' ↦ g (ω' ⟨t, ht⟩) ω' by ext ω'; dsimp [a, g, x, y]; simp only [ht, ↓reduceDIte]]
      simpa [g, show p t ω = unifFin2PMF.toMeasure from rfl, integral_unifFin2PMF, x, y] using hω,
    hprob_eq, by norm_num [hprob_eq, δ]⟩

end Papers.arxiv_2403_04033
