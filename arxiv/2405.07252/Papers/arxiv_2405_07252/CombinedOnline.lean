module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v2),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.CombinedDefs
public import Papers.arxiv_2405_07252.MinimaxRegret

import PaperLib.Data.EReal.Lattice
import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Combined Batch and Online Learning Under Misspecification

Formalization of Section V-A-1 (`Min-Max Regret Derivation`, `main.tex:671-703`) of
`arXiv:2405.07252v2`:
* Theorem 4 (`\label{thmCombinedSetting}`, `main.tex:689-702`): min-max combined batch-online
  regret $R^*_{N,L}(\Theta, \Phi)$ and universal mixture predictor $Q_\pi(y^L \mid y^N)$;
* Exact $L = 1$ reduction (`main.tex:703`) to Theorem 1 (`minimaxBatchRegret`).

## Source correspondence

* Section V-A-1 (`main.tex:671-703`): `combPriorCondMutualInfo_eq_priorExpectation_combCondKLDiv`,
  `thmCombinedSetting_universal_predictor`, `thmCombinedSetting_minmax_regret`,
  `minimaxCombRegret_one_eq_minimaxBatchRegret`.

## Formalization Notes

None in Section V-A-1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2405_07252


section CombMinimaxBridge

variable {Y : Type*}

private lemma coe_inv_mul_coe_mul {c : ℝ} (hc : 0 < c) (x : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
  induction x using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
  | top => simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
  | coe r => rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]

private def mulLeftCoeOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun x := ((c⁻¹ : ℝ) : EReal) * x
  left_inv := coe_inv_mul_coe_mul hc
  right_inv x := by simpa [inv_inv] using coe_inv_mul_coe_mul (inv_pos.mpr hc) x
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)⟩
    have h1 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
    change ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) ≤
      ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * y) at h1
    rwa [coe_inv_mul_coe_mul hc, coe_inv_mul_coe_mul hc] at h1

private lemma coe_mul_iSup {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    (c : EReal) * ⨆ i, f i = ⨆ i, (c : EReal) * f i := (mulLeftCoeOrderIso c hc).map_iSup f

private lemma coe_mul_iInf {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    (c : EReal) * ⨅ i, f i = ⨅ i, (c : EReal) * f i := (mulLeftCoeOrderIso c hc).map_iInf f

private lemma inv_natCast_pos {L : ℕ} (hL : 1 ≤ L) : (0 : ℝ) < (L : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr hL)

private lemma klDiv_map_eq_of_injective {α β : Type*} [Nonempty α]
    {f : α → β} (hf : Function.Injective f) (P R : PMF α) :
    @klDiv β ⊤ (@PMF.toMeasure β ⊤ (P.map f)) (@PMF.toMeasure β ⊤ (R.map f)) =
      @klDiv α ⊤ (@PMF.toMeasure α ⊤ P) (@PMF.toMeasure α ⊤ R) := by
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  rw [← PMF.toMeasure_map f P measurable_from_top, ← PMF.toMeasure_map f R measurable_from_top]
  refine le_antisymm (klDiv_map_le P.toMeasure R.toMeasure measurable_from_top) ?_
  have h1 := klDiv_map_le (P.toMeasure.map f) (R.toMeasure.map f)
    (measurable_from_top (f := Function.invFun f))
  simp_rw [Measure.map_map measurable_from_top measurable_from_top,
    show Function.invFun f ∘ f = id from funext (Function.leftInverse_invFun hf),
    Measure.map_id] at h1
  exact h1

private lemma pmf_map_apply_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (p : PMF α) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a fun x hx ↦ ite_eq_right fun h ↦ False.elim (hx (hf h.symm)),
    ite_eq_left rfl]

private lemma pmf_map_apply_eq_zero {α β : Type*} {f : α → β} (p : PMF α) {b : β}
    (hb : ∀ a, f a ≠ b) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun a ↦ ite_eq_right fun h ↦ False.elim (hb a h.symm)

private lemma pmf_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (PMF.map f) := fun P₁ P₂ h ↦ by
  ext x; simpa [pmf_map_apply_of_inj hf] using congrArg (fun Q : PMF β ↦ Q (f x)) h

private lemma exists_prefix_inj [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ ι : (Fin N → Y) → (Fin (Fintype.card (Fin N → Y) + 1 - 1) → (Fin L → Y)),
      Function.Injective ι := by
  classical
  by_cases h : ∃ z₀ z₁ : Fin L → Y, z₀ ≠ z₁
  · rcases h with ⟨z₀, z₁, hz⟩; let e := Fintype.equivFin (Fin N → Y)
    refine ⟨fun u i ↦ if i.1 = (e u).1 then z₁ else z₀, fun u₁ u₂ hu ↦ ?_⟩
    have hi := congrFun hu ⟨(e u₁).1, by omega⟩; simp only [↓reduceIte] at hi
    by_contra hne; exact hz (by simpa [Fin.ext_iff.not.mp (e.injective.ne hne)] using hi.symm)
  · push Not at h; refine ⟨fun _ _ ↦ Classical.arbitrary _, fun u₁ u₂ _ ↦ ?_⟩
    ext j; exact congrFun (h (fun _ ↦ u₁ j) (fun _ ↦ u₂ j)) ⟨0, hL⟩

private def combEmbed (N : ℕ) {L M : ℕ} (hM : 1 ≤ M)
    (ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))) (y : Fin (N + L) → Y) :
    Fin M → (Fin L → Y) :=
  snocSeq hM (ι (combPrefix N L y)) (combSuffix N L y)

private lemma combEmbed_injective (N : ℕ) {L M : ℕ} (hM : 1 ≤ M)
    {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι) :
    Function.Injective (combEmbed N hM ι) := fun y₁ y₂ h ↦ by
  have h1 := hι (by simpa [combEmbed] using congrArg (batchPrefix hM) h)
  have h2 := by simpa [combEmbed] using congrArg (testOutcome hM) h
  rw [← combJoin_combPrefix_combSuffix N L y₁, ← combJoin_combPrefix_combSuffix N L y₂, h1, h2]

private def extendQ [Fintype Y] [Nonempty Y] {N L M : ℕ}
    (ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))) (Q : (Fin N → Y) → PMF (Fin L → Y)) :
    (Fin (M - 1) → (Fin L → Y)) → PMF (Fin L → Y) := by
  classical
  exact fun w ↦ if hw : ∃ u, ι u = w then Q hw.choose else PMF.uniformFintype (Fin L → Y)

private lemma extendQ_apply [Fintype Y] [Nonempty Y] {N L M : ℕ}
    {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (Q : (Fin N → Y) → PMF (Fin L → Y)) (u : Fin N → Y) : extendQ ι Q (ι u) = Q u := by
  classical
  dsimp only [extendQ]; rw [dite_eq_left ⟨u, rfl⟩]
  exact congrArg Q (hι (Exists.choose_spec (⟨u, rfl⟩ : ∃ x, ι x = ι u)))

private lemma prefixPMF_map_combEmbed [Finite Y] (N : ℕ) {L M : ℕ} (hM : 1 ≤ M)
    {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (P : PMF (Fin (N + L) → Y)) :
    (∀ u, prefixPMF hM (P.map (combEmbed N hM ι)) (ι u) = combPrefixPMF N L P u) ∧
    (∀ w, (∀ u, ι u ≠ w) → prefixPMF hM (P.map (combEmbed N hM ι)) w = 0) := by
  have _ : Fintype Y := Fintype.ofFinite Y
  refine ⟨fun u ↦ ?_, fun w hw ↦ ?_⟩
  · rw [prefixPMF_apply_eq_sum, combPrefixPMF_apply_eq_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simpa [combEmbed] using
        pmf_map_apply_of_inj (combEmbed_injective N hM hι) P (combJoin N L u v)
  · rw [prefixPMF_apply_eq_sum]; exact Finset.sum_eq_zero fun v _ ↦
      pmf_map_apply_eq_zero P fun y hy ↦ hw (combPrefix N L y) (by
        simpa [combEmbed] using congrArg (batchPrefix hM) hy)

private lemma modelCondKernel_map_combEmbed [Fintype Y] [Nonempty Y] (N : ℕ) {L M : ℕ}
    (hM : 1 ≤ M) {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (P : PMF (Fin (N + L) → Y)) (u : Fin N → Y) :
    modelCondKernel hM (P.map (combEmbed N hM ι)) (ι u) = combModelCondKernel N L P u := by
  have hpre := (prefixPMF_map_combEmbed N hM hι P).1 u
  rw [modelCondKernel_def, combModelCondKernel_def]
  by_cases hu : combPrefixPMF N L P u = 0
  · rw [dite_eq_left (hpre.trans hu), dite_eq_left hu]
  · rw [dite_eq_right (fun h ↦ hu (hpre ▸ h)), dite_eq_right (fun h ↦ hu h)]
    ext v; simp only [PMF.ofFintype_apply, condProb_def, combCondProb_def, batchPrefix_snocSeq,
      combPrefix_combJoin, hpre]
    have hmap : (P.map (combEmbed N hM ι)) (snocSeq hM (ι u) v) = P (combJoin N L u v) := by
      simpa [combEmbed] using
        pmf_map_apply_of_inj (combEmbed_injective N hM hι) P (combJoin N L u v)
    rw [hmap]

private lemma prefixBindKernel_map_combEmbed [Finite Y] (N : ℕ) {L M : ℕ} (hM : 1 ≤ M)
    {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (P : PMF (Fin (N + L) → Y)) (Q' : (Fin (M - 1) → (Fin L → Y)) → PMF (Fin L → Y)) :
    prefixBindKernel hM (P.map (combEmbed N hM ι)) Q' =
      (combPrefixBindKernel N L P (fun u ↦ Q' (ι u))).map (combEmbed N hM ι) := by
  have hpre := prefixPMF_map_combEmbed N hM hι P
  ext w; rw [prefixBindKernel_apply]
  by_cases hw : ∃ y, combEmbed N hM ι y = w
  · rcases hw with ⟨y, rfl⟩; rw [pmf_map_apply_of_inj (combEmbed_injective N hM hι)]
    simp [combEmbed, hpre.1, combPrefixBindKernel_apply]
  · push Not at hw; rw [pmf_map_apply_eq_zero _ hw]
    by_cases hbu : ∃ u, ι u = batchPrefix hM w
    · rcases hbu with ⟨u, hu⟩; exfalso
      exact hw (combJoin N L u (testOutcome hM w)) (by simp [combEmbed, hu])
    · push Not at hbu; rw [hpre.2 _ hbu, zero_mul]

private lemma condKLDiv_map_combEmbed [Finite Y] [Nonempty Y] (N : ℕ) {L M : ℕ} (hM : 1 ≤ M)
    {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (P : PMF (Fin (N + L) → Y)) (Q' : (Fin (M - 1) → (Fin L → Y)) → PMF (Fin L → Y)) :
    condKLDiv hM (P.map (combEmbed N hM ι)) Q' = combCondKLDiv N L P (fun u ↦ Q' (ι u)) := by
  rw [condKLDiv_def, combCondKLDiv_def, prefixBindKernel_map_combEmbed N hM hι]
  exact klDiv_map_eq_of_injective (combEmbed_injective N hM hι) P _

/-- Exact finite-sum expression for `combCondKLDiv` under absolute continuity (`P ≪ Q`). -/
lemma combCondKLDiv_eq_ofReal_sum [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {P : PMF (Fin (N + L) → Y)} {Q : (Fin N → Y) → PMF (Fin L → Y)}
    (hsupp : ∀ y : Fin (N + L) → Y, P y ≠ 0 → Q (combPrefix N L y) (combSuffix N L y) ≠ 0) :
    combCondKLDiv N L P Q = ENNReal.ofReal (∑ y : Fin (N + L) → Y,
      (P y).toReal * Real.log (combCondProb N L P y /
        (Q (combPrefix N L y) (combSuffix N L y)).toReal)) := by
  classical
  obtain ⟨ι, hι⟩ := exists_prefix_inj (Y := Y) N hL
  have hM : 1 ≤ Fintype.card (Fin N → Y) + 1 := by omega
  let Q' := extendQ ι Q
  have hQ'supp : ∀ w, (P.map (combEmbed N hM ι)) w ≠ 0 →
      Q' (batchPrefix hM w) (testOutcome hM w) ≠ 0 := fun w hw ↦ by
    obtain ⟨y, rfl⟩ : ∃ y, combEmbed N hM ι y = w := by
      by_contra hnone; push Not at hnone; exact hw (pmf_map_apply_eq_zero P hnone)
    rw [pmf_map_apply_of_inj (combEmbed_injective N hM hι)] at hw
    simpa [combEmbed, Q', extendQ_apply hι] using hsupp y hw
  rw [show Q = (fun u ↦ Q' (ι u)) from (funext (extendQ_apply hι Q)).symm,
    ← condKLDiv_map_combEmbed N hM hι P Q', condKLDiv_eq_ofReal_sum hM hQ'supp]
  have hsum : ∑ w : Fin (Fintype.card (Fin N → Y) + 1) → (Fin L → Y),
      ((P.map (combEmbed N hM ι)) w).toReal * Real.log
        (condProb hM (P.map (combEmbed N hM ι)) w /
          (Q' (batchPrefix hM w) (testOutcome hM w)).toReal) =
      ∑ y : Fin (N + L) → Y, (P y).toReal * Real.log (combCondProb N L P y /
        (Q' (ι (combPrefix N L y)) (combSuffix N L y)).toReal) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (combEmbed N hM ι)))
      (fun w _ hw ↦ by
        rw [pmf_map_apply_eq_zero P fun y hy ↦ hw (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩),
          ENNReal.toReal_zero, zero_mul]),
      Finset.sum_image (fun a _ b _ h ↦ combEmbed_injective N hM hι h)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [condProb_def, combCondProb_def]; dsimp only [combEmbed]
    rw [batchPrefix_snocSeq, testOutcome_snocSeq, (prefixPMF_map_combEmbed N hM hι P).1]
    simp_rw [show snocSeq hM (ι (combPrefix N L y)) (combSuffix N L y) = combEmbed N hM ι y
        from rfl,
      pmf_map_apply_of_inj (combEmbed_injective N hM hι)]
  rw [hsum]

private lemma condKLDivModel_map_combEmbed [Fintype Y] [Nonempty Y] (N : ℕ) {L M : ℕ}
    (hM : 1 ≤ M) {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (P_φ P_θ : PMF (Fin (N + L) → Y)) :
    condKLDivModel hM (P_φ.map (combEmbed N hM ι)) (P_θ.map (combEmbed N hM ι)) =
      combCondKLDivModel N L P_φ P_θ := by
  rw [condKLDivModel_def, condKLDiv_map_combEmbed N hM hι, combCondKLDivModel_def]
  congr 1; ext u v; rw [modelCondKernel_map_combEmbed N hM hι]

private lemma condSetDiv_map_combEmbed [Fintype Y] [Nonempty Y] (N : ℕ) {L M : ℕ} (hM : 1 ≤ M)
    {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (P_φ : PMF (Fin (N + L) → Y)) (Θ : Set (PMF (Fin (N + L) → Y))) :
    condSetDiv hM (P_φ.map (combEmbed N hM ι)) ((PMF.map (combEmbed N hM ι)) '' Θ) =
      combCondSetDiv N L P_φ Θ := by
  rw [condSetDiv_def, combCondSetDiv_def, iInf_image]
  exact iInf_congr fun P_θ ↦ iInf_congr fun _ ↦ condKLDivModel_map_combEmbed N hM hι P_φ P_θ

private lemma priorExpectation_map_pmfMap {α β : Type*} (f : α → β)
    (p : PMF α) (g : β → ℝ≥0∞) :
    priorExpectation (p.map f) g = priorExpectation p (fun a ↦ g (f a)) := by
  classical
  simp_rw [priorExpectation_def, PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]; exact tsum_congr fun a ↦
    (tsum_eq_single (f a) fun b hb ↦ by simp [hb]).trans (by simp)

private lemma mixtureJointPMF_map_combEmbed (N L M : ℕ) (hM : 1 ≤ M)
    (ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))) (p : PMF (PMF (Fin (N + L) → Y))) :
    mixtureJointPMF (p.map (PMF.map (combEmbed N hM ι))) =
      (combMixtureJointPMF N L p).map (combEmbed N hM ι) := by
  have hL : mixtureJointPMF (p.map (PMF.map (combEmbed N hM ι))) =
      (p.map (PMF.map (combEmbed N hM ι))).bind id := by
    rw [mixtureJointPMF_def, priorJointPMF_def, PMF.map_bind]
    congr 1; ext P; rw [PMF.map_comp]; simp [Function.comp_def]
  have hR : combMixtureJointPMF N L p = p.bind id := by
    rw [combMixtureJointPMF_def, mixtureJointPMF_def, priorJointPMF_def, PMF.map_bind]
    congr 1; ext P; rw [PMF.map_comp]; simp [Function.comp_def]
  rw [hL, hR, PMF.bind_map, PMF.map_bind]; rfl

private lemma mixturePredictor_map_combEmbed [Fintype Y] [Nonempty Y] (N : ℕ) {L M : ℕ}
    (hM : 1 ≤ M) {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (p : PMF (PMF (Fin (N + L) → Y))) (u : Fin N → Y) :
    mixturePredictor hM (p.map (PMF.map (combEmbed N hM ι))) (ι u) =
      combMixturePredictor N L p u := by
  rw [mixturePredictor_def, mixtureJointPMF_map_combEmbed,
    modelCondKernel_map_combEmbed N hM hι, combMixturePredictor_def]

private lemma isFinPriorOn_map_image {α β : Type*} {f : α → β} {S : Set α} {p : PMF α}
    (hp : IsFinPriorOn S p) : IsFinPriorOn (f '' S) (p.map f) := by
  have hsub : (p.map f).support ⊆ f '' p.support := fun b hb ↦ by
    rw [PMF.mem_support_iff] at hb; by_contra hnone; apply hb; rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases h : b = f a
    · have ha : p a = 0 := by
        by_contra ha0; exact hnone ⟨a, (PMF.mem_support_iff _ _).mpr ha0, h.symm⟩
      simp [h, ha]
    · simp [h]
  exact ⟨(hp.1.image f).subset hsub, hsub.trans (Set.image_mono hp.2)⟩

private lemma exists_unmap_isFinPriorOn {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {S : Set α} {p' : PMF β} (hp' : IsFinPriorOn (f '' S) p') :
    ∃ p : PMF α, IsFinPriorOn S p ∧ p.map f = p' := by
  classical
  obtain ⟨b₀, hb₀⟩ := p'.support_nonempty; obtain ⟨a₀, _, _⟩ := hp'.2 hb₀
  have _ : Nonempty α := ⟨a₀⟩
  let g : β → α := Function.invFun f
  refine ⟨p'.map g, ⟨(hp'.1.image g).subset fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
  · rw [PMF.mem_support_iff] at ha; by_contra hnone; apply ha; rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    by_cases h : a = g b
    · have hb : p' b = 0 := by
        by_contra hb0; exact hnone ⟨b, (PMF.mem_support_iff _ _).mpr hb0, h.symm⟩
      simp [h, hb]
    · simp [h]
  · rw [PMF.mem_support_iff, PMF.map_apply] at ha
    by_contra haS; apply ha; refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    by_cases hb : a = g b
    · have hb0 : p' b = 0 := by
        by_contra hbne; obtain ⟨a', ha'S, rfl⟩ := hp'.2 ((PMF.mem_support_iff _ _).mpr hbne)
        dsimp only [g] at hb; rw [Function.leftInverse_invFun hf] at hb
        exact haS (hb ▸ ha'S)
      simp [hb, hb0]
    · simp [hb]
  · ext b; rw [PMF.map_comp, PMF.map_apply]
    refine (tsum_congr fun x ↦ ?_).trans (by rw [← PMF.map_apply, PMF.map_id])
    by_cases hx : x ∈ p'.support
    · obtain ⟨a, _, rfl⟩ := hp'.2 hx
      have hfg : g (f a) = a := Function.leftInverse_invFun hf a
      simp only [Function.comp_def, id_eq, hfg]
    · have h0 : p' x = 0 := by by_contra hne; exact hx ((PMF.mem_support_iff _ _).mpr hne)
      simp [h0]

private lemma priorCondMutualInfo_map_combEmbed [Fintype Y] [Nonempty Y] (N : ℕ) {L M : ℕ}
    (hM : 1 ≤ M) {ι : (Fin N → Y) → (Fin (M - 1) → (Fin L → Y))} (hι : Function.Injective ι)
    (p : PMF (PMF (Fin (N + L) → Y))) (hp : p.support.Finite) :
    priorCondMutualInfo hM (p.map (PMF.map (combEmbed N hM ι))) =
      combPriorCondMutualInfo N L p := by
  classical
  let Z := Fin L → Y
  let f : PMF (Fin (N + L) → Y) → PMF (Fin M → Z) := PMF.map (combEmbed N hM ι)
  have hf : Function.Injective f := pmf_map_injective (combEmbed_injective N hM hι)
  let p' := p.map f
  have hp' : p'.support.Finite := (isFinPriorOn_map_image ⟨hp, Set.subset_univ _⟩).1
  have _ : Nonempty hp.toFinset :=
    ⟨⟨p.support_nonempty.choose, hp.mem_toFinset.mpr p.support_nonempty.choose_spec⟩⟩
  have _ : Nonempty hp'.toFinset :=
    ⟨⟨p'.support_nonempty.choose, hp'.mem_toFinset.mpr p'.support_nonempty.choose_spec⟩⟩
  let _ : MeasurableSpace hp.toFinset := ⊤; let _ : MeasurableSpace hp'.toFinset := ⊤
  let _ : MeasurableSpace (Fin (N + L) → Y) := ⊤; let _ : MeasurableSpace (Fin M → Z) := ⊤
  let _ : MeasurableSpace (Fin N → Y) := ⊤; let _ : MeasurableSpace (Fin (M - 1) → Z) := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : DiscreteMeasurableSpace hp.toFinset := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace hp'.toFinset := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin (N + L) → Y) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin M → Z) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin N → Y) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace (Fin (M - 1) → Z) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace Z := ⟨fun _ ↦ trivial⟩
  have hmem : ∀ s : hp.toFinset, f s.1 ∈ hp'.toFinset := fun s ↦ hp'.mem_toFinset.mpr (by
    rw [PMF.mem_support_iff, pmf_map_apply_of_inj hf]
    exact (PMF.mem_support_iff _ _).mp (hp.mem_toFinset.mp s.2))
  have hsurj : ∀ s' : hp'.toFinset, ∃ s : hp.toFinset, f s.1 = s'.1 := fun s' ↦ by
    have hs' : p' s'.1 ≠ 0 := (PMF.mem_support_iff _ _).mp (hp'.mem_toFinset.mp s'.2)
    by_contra hnone; apply hs'; rw [PMF.map_apply]; refine tsum_eq_zero_iff.mpr fun P ↦ ?_
    by_cases h : s'.1 = f P
    · have hP : p P = 0 := by
        by_contra h0
        exact hnone ⟨⟨P, hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr h0)⟩, h.symm⟩
      simp [h, hP]
    · simp [h]
  let eS : hp.toFinset ≃ hp'.toFinset :=
    ⟨fun s ↦ ⟨f s.1, hmem s⟩, fun s' ↦ (hsurj s').choose,
      fun s ↦ Subtype.ext (hf (hsurj ⟨f s.1, hmem s⟩).choose_spec),
      fun s' ↦ Subtype.ext (hsurj s').choose_spec⟩
  let g : hp.toFinset × (Fin (N + L) → Y) → hp'.toFinset × (Fin M → Z) :=
    fun ω ↦ (eS ω.1, combEmbed N hM ι ω.2)
  have hg : Function.Injective g := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (eS.injective h.1) (combEmbed_injective N hM hι h.2)
  have hPMF : priorSupportJointPMF p' hp' = (priorSupportJointPMF p hp).map g := by
    ext ⟨s', y'⟩; obtain ⟨s, rfl⟩ := eS.surjective s'
    by_cases hy : ∃ y, combEmbed N hM ι y = y'
    · rcases hy with ⟨y, rfl⟩
      change _ = ((priorSupportJointPMF p hp).map g) (g (s, y))
      rw [pmf_map_apply_of_inj hg, priorSupportJointPMF_apply, priorSupportJointPMF_apply]
      have hf_eq : (eS s).1 = f s.1 := rfl
      rw [hf_eq]; simp [p', pmf_map_apply_of_inj hf, f,
        pmf_map_apply_of_inj (combEmbed_injective N hM hι)]
    · push Not at hy
      rw [pmf_map_apply_eq_zero _ fun ⟨a, b⟩ hab ↦ hy b (congrArg Prod.snd hab),
        priorSupportJointPMF_apply]
      have h0 : (eS s).1 y' = 0 := by change f s.1 y' = 0; exact pmf_map_apply_eq_zero _ hy
      rw [h0, mul_zero]
  rw [priorCondMutualInfo_of_finite (Y := Z) hM p' hp',
    combPriorCondMutualInfo_of_finite N L p hp, condMutualInfoRV_def, condMutualInfoRV_def]
  let ρ : Measure ((Fin N → Y) × (Z × hp.toFinset)) := (priorSupportJointPMF p hp).toMeasure.map
    fun ω ↦ (combPrefix N L ω.2, (combSuffix N L ω.2, ω.1))
  let ρ' : Measure ((Fin (M - 1) → Z) × (Z × hp'.toFinset)) :=
    (priorSupportJointPMF p' hp').toMeasure.map
      fun ω ↦ (batchPrefix hM ω.2, (testOutcome hM ω.2, ω.1))
  let ψ : Z × hp.toFinset → Z × hp'.toFinset := Prod.map id eS
  let φ : (Fin N → Y) × (Z × hp.toFinset) → (Fin (M - 1) → Z) × (Z × hp'.toFinset) :=
    Prod.map ι ψ
  have hρ' : ρ' = ρ.map φ := by
    dsimp only [ρ, ρ']
    rw [hPMF, ← PMF.toMeasure_map g (priorSupportJointPMF p hp) (measurable_of_countable g),
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1; funext ⟨s, y⟩; simp [φ, ψ, g, combEmbed]
  have hfst : ρ'.fst = ρ.fst.map ι := by
    ext s hs
    rw [Measure.map_apply (measurable_of_countable ι) hs, Measure.fst_apply hs,
      Measure.fst_apply (measurableSet_preimage (measurable_of_countable ι) hs), hρ',
      Measure.map_apply (measurable_of_countable φ) (hs.preimage measurable_fst)]
    rfl
  have _ : IsProbabilityMeasure ρ := ⟨by
    dsimp only [ρ]; rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ]; simp⟩
  have _ : IsProbabilityMeasure ρ' := ⟨by
    dsimp only [ρ']; rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ]; simp⟩
  have hmi : ∀ {u}, ρ.fst {u} ≠ 0 →
      mutualInfo (ρ'.condKernel (ι u)) = mutualInfo (ρ.condKernel u) := fun {u} hu ↦ by
    have hu' : ρ'.fst {ι u} ≠ 0 := by
      rwa [hfst, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        show ι ⁻¹' {ι u} = {u} from by ext x; simp [hι.eq_iff]]
    have hck : ρ'.condKernel (ι u) = (ρ.condKernel u).map ψ := by
      ext E _
      rw [← Set.Finite.coe_toFinset (Set.toFinite E), ← sum_measure_singleton,
        ← sum_measure_singleton]
      refine Finset.sum_congr rfl fun ⟨z, s'⟩ _ ↦ ?_
      obtain ⟨s, rfl⟩ := eS.surjective s'
      have hψ_inj : Function.Injective ψ :=
        Function.Injective.prodMap Function.injective_id eS.injective
      have hφ_inj : Function.Injective φ := Function.Injective.prodMap hι hψ_inj
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        show ψ ⁻¹' {(z, eS s)} = {(z, s)} from by
          ext ⟨z₁, s₁⟩; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
          exact hψ_inj.eq_iff (a := (z₁, s₁)) (b := (z, s)),
        Measure.condKernel_apply_of_ne_zero hu', Measure.condKernel_apply_of_ne_zero hu,
        Set.singleton_prod_singleton, Set.singleton_prod_singleton, hfst,
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        show ι ⁻¹' {ι u} = {u} from by ext x; simp [hι.eq_iff],
        hρ', Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        show φ ⁻¹' {(ι u, (z, eS s))} = {(u, (z, s))} from by
          ext ⟨a, b⟩; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
          exact hφ_inj.eq_iff (a := (a, b)) (b := (u, (z, s)))]
    rw [hck]
    refine le_antisymm (mutualInfo_map_prodMap_le _ measurable_id (measurable_of_countable _)) ?_
    have hk : Prod.map id (⇑eS.symm) ∘ ψ = id :=
      funext fun ⟨z, s⟩ ↦ Prod.ext rfl (eS.symm_apply_apply s)
    have hid : ρ.condKernel u = ((ρ.condKernel u).map ψ).map (Prod.map id eS.symm) := by
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hk,
        Measure.map_id]
    conv_lhs => rw [hid]
    exact mutualInfo_map_prodMap_le _ measurable_id (measurable_of_countable _)
  change (∫⁻ w, mutualInfo (ρ'.condKernel w) ∂ρ'.fst) = ∫⁻ u, mutualInfo (ρ.condKernel u) ∂ρ.fst
  rw [hfst, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_fintype, lintegral_fintype]
  exact Finset.sum_congr rfl fun u _ ↦ by
    by_cases hu : ρ.fst {u} = 0
    · simp [hu]
    · simp [hmi hu]

theorem combPriorCondMutualInfo_eq_priorExpectation_combCondKLDiv [Fintype Y] [Nonempty Y]
    (N L : ℕ) (p : PMF (PMF (Fin (N + L) → Y))) (hp : p.support.Finite) :
    combPriorCondMutualInfo N L p =
      priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ (combMixturePredictor N L p)) := by
  by_cases hL : 1 ≤ L
  · obtain ⟨ι, hι⟩ := exists_prefix_inj (Y := Y) N hL
    have hM : 1 ≤ Fintype.card (Fin N → Y) + 1 := by omega
    rw [← priorCondMutualInfo_map_combEmbed N hM hι p hp,
      priorCondMutualInfo_eq_priorExpectation_condKLDiv hM
        (p.map (PMF.map (combEmbed N hM ι)))
        (isFinPriorOn_map_image ⟨hp, Set.subset_univ _⟩).1,
      priorExpectation_map_pmfMap]
    refine tsum_congr fun P_φ ↦ ?_; dsimp only
    rw [condKLDiv_map_combEmbed N hM hι]
    congr 2; ext u v; exact mixturePredictor_map_combEmbed N hM hι p u ▸ rfl
  · have hL0 : L = 0 := by omega
    subst hL0
    have hbind0 : ∀ (P : PMF (Fin (N + 0) → Y)) Q, combPrefixBindKernel N 0 P Q = P :=
      fun P Q ↦ by
      ext y; rw [combPrefixBindKernel_apply]
      have hQ1 : Q (combPrefix N 0 y) (combSuffix N 0 y) = 1 := by
        rw [← (Q (combPrefix N 0 y)).tsum_coe,
          tsum_eq_single (combSuffix N 0 y) (fun v hv ↦ absurd (Subsingleton.elim _ _) hv)]
      have hP1 : combPrefixPMF N 0 P (combPrefix N 0 y) = P y := by
        rw [combPrefixPMF_apply_eq_sum,
          Finset.sum_eq_single (combSuffix N 0 y) (fun v _ hv ↦ absurd (Subsingleton.elim _ _) hv)
            (fun h ↦ absurd (Finset.mem_univ _) h), combJoin_combPrefix_combSuffix]
      rw [hQ1, hP1, mul_one]
    have hR0 : priorExpectation p
        (fun P_φ ↦ combCondKLDiv N 0 P_φ (combMixturePredictor N 0 p)) = 0 := by
      simp [priorExpectation_def, combCondKLDiv_def, hbind0, klDiv_self]
    rw [hR0]; classical
    have _ : Nonempty hp.toFinset :=
      ⟨⟨p.support_nonempty.choose, hp.mem_toFinset.mpr p.support_nonempty.choose_spec⟩⟩
    let _ : MeasurableSpace hp.toFinset := ⊤; let _ : MeasurableSpace (Fin (N + 0) → Y) := ⊤
    let _ : MeasurableSpace (Fin N → Y) := ⊤; let _ : MeasurableSpace (Fin 0 → Y) := ⊤
    have _ : DiscreteMeasurableSpace hp.toFinset := ⟨fun _ ↦ trivial⟩
    have _ : DiscreteMeasurableSpace (Fin 0 → Y) := ⟨fun _ ↦ trivial⟩
    rw [combPriorCondMutualInfo_of_finite N 0 p hp, condMutualInfoRV_def]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u ↦ ?_); dsimp only
    let ρ := (priorSupportJointPMF p hp).toMeasure.map
      fun ω : hp.toFinset × (Fin (N + 0) → Y) ↦ (combPrefix N 0 ω.2, (combSuffix N 0 ω.2, ω.1))
    have _ : IsProbabilityMeasure (ρ.condKernel u) := IsMarkovKernel.isProbabilityMeasure u
    dsimp only [Pi.zero_apply]
    rw [mutualInfo_eq_zero_iff]; ext E _
    rw [← Set.Finite.coe_toFinset (Set.toFinite E), ← sum_measure_singleton,
      ← sum_measure_singleton]
    refine Finset.sum_congr rfl fun ⟨v, s⟩ _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.fst_apply (measurableSet_singleton v),
      show Prod.fst ⁻¹' ({v} : Set (Fin 0 → Y)) = Set.univ from by
        ext ⟨v', _⟩; simp [Subsingleton.elim v' v],
      measure_univ, one_mul, Measure.snd_apply (measurableSet_singleton s)]
    congr 1; ext ⟨v', s'⟩; simp [Subsingleton.elim v' v]

end CombMinimaxBridge

section Theorem4AndReduction

variable {Y : Type*}

private lemma combPriorExpectation_sub_le_iSup {α : Type*} {Φ : Set α}
    {p : PMF α} (hp : IsFinPriorOn Φ p) (f g : α → ℝ≥0∞) :
    (priorExpectation p f : EReal) - (priorExpectation p g : EReal) ≤
      ⨆ x ∈ Φ, ((f x : EReal) - (g x : EReal)) := by
  by_cases htopg : priorExpectation p g = ∞
  · rw [htopg, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  have hfin_of : ∀ (h : α → ℝ≥0∞), priorExpectation p h ≠ ∞ →
      ∀ x ∈ hp.1.toFinset, p x ≠ 0 → h x ≠ ∞ := fun h htop x hx hpx hinf ↦ by
    apply htop; rw [priorExpectation_eq_sum p hp.1, ← top_le_iff]
    exact (ENNReal.mul_eq_top.mpr (Or.inl ⟨hpx, hinf⟩)).symm.le.trans
      (Finset.single_le_sum (f := fun x' ↦ p x' * h x') (fun _ _ ↦ zero_le) hx)
  have hg_fin := hfin_of g htopg
  by_cases htopf : priorExpectation p f = ∞
  · rw [priorExpectation_eq_sum p hp.1] at htopf
    obtain ⟨x₀, hx₀, hx₀_top⟩ : ∃ x₀ ∈ hp.1.toFinset, p x₀ * f x₀ = ∞ := by
      by_contra hnone; push Not at hnone
      exact (ENNReal.sum_lt_top.mpr fun x hx ↦ lt_top_iff_ne_top.mpr (hnone x hx)).ne htopf
    have hpx₀ : p x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_top
    have hf₀ : f x₀ = ∞ := by
      by_contra hfin; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) hfin hx₀_top
    refine le_iSup₂_of_le x₀ (hp.2 (hp.1.mem_toFinset.mp hx₀)) ?_
    rw [hf₀, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hg_fin x₀ hx₀ hpx₀)]
    exact le_top
  have hf_fin := hfin_of f htopf
  set M : EReal := ⨆ x ∈ Φ, ((f x : EReal) - (g x : EReal))
  by_cases hM_top : M = ⊤; · rw [hM_top]; exact le_top
  obtain ⟨x₁, hx₁⟩ := p.support_nonempty
  have hpx₁ : p x₁ ≠ 0 := (PMF.mem_support_iff _ _).mp hx₁
  have hM_bot : M ≠ ⊥ := by
    have hle : ((f x₁ : EReal) - (g x₁ : EReal)) ≤ M := le_iSup₂_of_le x₁ (hp.2 hx₁) le_rfl
    rw [← EReal.coe_ennreal_toReal (hf_fin x₁ (hp.1.mem_toFinset.mpr hx₁) hpx₁),
      ← EReal.coe_ennreal_toReal (hg_fin x₁ (hp.1.mem_toFinset.mpr hx₁) hpx₁),
      ← EReal.coe_sub] at hle
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
  have hne : ∀ x ∈ hp.1.toFinset, p x ≠ 0 :=
    fun x hx ↦ (PMF.mem_support_iff _ _).mp (hp.1.mem_toFinset.mp hx)
  rw [← EReal.coe_ennreal_toReal htopf, ← EReal.coe_ennreal_toReal htopg, ← EReal.coe_sub,
    ← EReal.coe_toReal hM_top hM_bot, EReal.coe_le_coe_iff,
    priorExpectation_eq_sum p hp.1, priorExpectation_eq_sum p hp.1,
    ENNReal.toReal_sum
      (fun x hx ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hf_fin x hx (hne x hx))),
    ENNReal.toReal_sum
      (fun x hx ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hg_fin x hx (hne x hx))),
    ← Finset.sum_sub_distrib]
  simp_rw [ENNReal.toReal_mul, ← mul_sub]
  have hp1 : ∑ x ∈ hp.1.toFinset, (p x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    have hts : ∑ x ∈ hp.1.toFinset, p x = 1 := (tsum_eq_sum (s := hp.1.toFinset) fun x hx ↦ by
      by_contra h0
      exact hx (hp.1.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr h0))).symm.trans p.tsum_coe
    rw [hts, ENNReal.toReal_one]
  calc ∑ x ∈ hp.1.toFinset, (p x).toReal * ((f x).toReal - (g x).toReal)
      ≤ ∑ x ∈ hp.1.toFinset, (p x).toReal * M.toReal := Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_left (by
          have h1 : ((f x : EReal) - (g x : EReal)) ≤ (M.toReal : EReal) :=
            (le_iSup₂_of_le x (hp.2 (hp.1.mem_toFinset.mp hx)) le_rfl).trans_eq
              (EReal.coe_toReal hM_top hM_bot).symm
          rwa [← EReal.coe_ennreal_toReal (hf_fin x hx (hne x hx)),
            ← EReal.coe_ennreal_toReal (hg_fin x hx (hne x hx)),
            ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1) ENNReal.toReal_nonneg
    _ = M.toReal := by rw [← Finset.sum_mul, hp1, one_mul]

private lemma combCondKLDiv_sub_combCondSetDiv_le_iSup [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P_φ : PMF (Fin (N + L) → Y)) (Θ : Set (PMF (Fin (N + L) → Y)))
    (Q : (Fin N → Y) → PMF (Fin L → Y)) :
    (combCondKLDiv N L P_φ Q : EReal) - (combCondSetDiv N L P_φ Θ : EReal) ≤
      ⨆ P_θ ∈ Θ,
        ((combCondKLDiv N L P_φ Q : EReal) - (combCondKLDivModel N L P_φ P_θ : EReal)) := by
  by_cases htopS : combCondSetDiv N L P_φ Θ = ∞
  · rw [htopS, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  by_cases htopQ : combCondKLDiv N L P_φ Q = ∞
  · obtain ⟨P_θ, hθ, hfin⟩ : ∃ P_θ ∈ Θ, combCondKLDivModel N L P_φ P_θ ≠ ∞ := by
      by_contra hnone; push Not at hnone
      exact htopS (top_le_iff.mp (le_iInf₂ fun P_θ hθ ↦ (hnone P_θ hθ).ge))
    have hrhs : (⊤ : EReal) =
        (combCondKLDiv N L P_φ Q : EReal) - (combCondKLDivModel N L P_φ P_θ : EReal) := by
      rw [htopQ, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hfin)]
    exact le_top.trans (hrhs ▸ le_iSup₂_of_le P_θ hθ le_rfl)
  have hsub_eq : (combCondKLDiv N L P_φ Q : EReal) - (combCondSetDiv N L P_φ Θ : EReal) =
      (((combCondKLDiv N L P_φ Q).toReal - (combCondSetDiv N L P_φ Θ).toReal : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal htopS, ← EReal.coe_sub]
  rw [hsub_eq]; refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hc (not_lt_of_ge le_top)
  | coe r =>
    set ε : ℝ := (combCondKLDiv N L P_φ Q).toReal - (combCondSetDiv N L P_φ Θ).toReal - r
    have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
    have hlt := ENNReal.lt_add_right htopS (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨P_θ, hθ, hPθ⟩ : ∃ P_θ ∈ Θ,
        combCondKLDivModel N L P_φ P_θ < combCondSetDiv N L P_φ Θ + ENNReal.ofReal ε := by
      by_contra hnone; push Not at hnone
      exact hlt.not_ge (le_iInf₂ fun P_θ hθ ↦ hnone P_θ hθ)
    have hle : (r : EReal) ≤
        (combCondKLDiv N L P_φ Q : EReal) - (combCondKLDivModel N L P_φ P_θ : EReal) := by
      rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal hPθ.ne_top, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have h1 := ENNReal.toReal_strict_mono
        (ENNReal.add_ne_top.mpr ⟨htopS, ENNReal.ofReal_ne_top⟩) hPθ
      rw [ENNReal.toReal_add htopS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
      linarith
    exact hle.trans (le_iSup₂_of_le P_θ hθ le_rfl)

/-- **Theorem 4 (Universal mixture predictor optimality for combined batch-online learning)**
(`main.tex:689-702`). -/
theorem thmCombinedSetting_universal_predictor [Fintype Y] [Nonempty Y]
    (N : ℕ) {L : ℕ} (hL : 1 ≤ L) {Θ : Set (PMF (Fin (N + L) → Y))}
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : p.support.Finite) :
    ((((L : ℝ)⁻¹ : ℝ) : EReal) *
        ((priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ (combMixturePredictor N L p)) :
            EReal) -
          (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal)) =
      combRegretObjective N hL Θ p) ∧
    ∀ Q : (Fin N → Y) → PMF (Fin L → Y),
      combRegretObjective N hL Θ p ≤ (((L : ℝ)⁻¹ : ℝ) : EReal) *
        ((priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ Q) : EReal) -
          (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal)) := by
  refine ⟨?_, fun Q ↦ ?_⟩
  · rw [combRegretObjective_def,
      combPriorCondMutualInfo_eq_priorExpectation_combCondKLDiv N L p hp]
  obtain ⟨ι, hι⟩ := exists_prefix_inj (Y := Y) N hL
  have hM : 1 ≤ Fintype.card (Fin N → Y) + 1 := by omega
  have hge := priorExpectation_condKLDiv_ge hM (p.map (PMF.map (combEmbed N hM ι)))
    (isFinPriorOn_map_image ⟨hp, Set.subset_univ _⟩).1 (extendQ ι Q)
  rw [priorCondMutualInfo_map_combEmbed N hM hι p hp, priorExpectation_map_pmfMap] at hge
  have hge' : combPriorCondMutualInfo N L p ≤
      priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ Q) := by
    refine hge.trans_eq (tsum_congr fun P_φ ↦ ?_); dsimp only
    rw [condKLDiv_map_combEmbed N hM hι]; congr 2; exact funext (extendQ_apply hι Q)
  rw [combRegretObjective_def]
  exact mul_le_mul_of_nonneg_left
    (EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hge') le_rfl)
    (EReal.coe_nonneg.mpr (inv_natCast_pos hL).le)

/-- Any finitely supported prior on $\Phi$ yields a lower bound on `minimaxCombRegret`. -/
lemma combRegretObjective_le_minimaxCombRegret [Fintype Y] [Nonempty Y]
    (N : ℕ) {L : ℕ} (hL : 1 ≤ L) {Θ Φ : Set (PMF (Fin (N + L) → Y))}
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : IsFinPriorOn Φ p) :
    combRegretObjective N hL Θ p ≤ minimaxCombRegret N hL Θ Φ := by
  rw [minimaxCombRegret_def]; refine le_iInf fun Q ↦ ?_
  have h1 : (priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ Q) : EReal) -
      (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal) ≤
      ⨆ P_φ ∈ Φ, ⨆ P_θ ∈ Θ,
        ((combCondKLDiv N L P_φ Q : EReal) - (combCondKLDivModel N L P_φ P_θ : EReal)) :=
    (combPriorExpectation_sub_le_iSup hp _ _).trans (iSup₂_le fun P_φ hφ ↦
      le_iSup₂_of_le P_φ hφ (combCondKLDiv_sub_combCondSetDiv_le_iSup N L P_φ Θ Q))
  have h2 := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (inv_natCast_pos hL).le)
  simp_rw [coe_mul_iSup (inv_natCast_pos hL), ← combRegret_def N hL] at h2
  exact ((thmCombinedSetting_universal_predictor N hL hp.1).2 Q).trans h2

/-- **Theorem 4 (Min-Max Regret Representation for Combined Batch and Online Learning)**
(`\label{thmCombinedSetting}`, `main.tex:689-702`). -/
theorem thmCombinedSetting_minmax_regret [Fintype Y] [Nonempty Y]
    (N : ℕ) {L : ℕ} (hL : 1 ≤ L) {Θ Φ : Set (PMF (Fin (N + L) → Y))}
    (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    minimaxCombRegret N hL Θ Φ =
      ⨆ (p : PMF (PMF (Fin (N + L) → Y))) (_ : IsFinPriorOn Φ p),
        combRegretObjective N hL Θ p := by
  refine le_antisymm ?_ (iSup₂_le fun p hp ↦ combRegretObjective_le_minimaxCombRegret N hL hp)
  obtain ⟨ι, hι⟩ := exists_prefix_inj (Y := Y) N hL
  let M := Fintype.card (Fin N → Y) + 1
  have hM : 1 ≤ M := by omega
  let f := PMF.map (combEmbed N hM ι)
  have hf : Function.Injective f := pmf_map_injective (combEmbed_injective N hM hι)
  have hmin : (⨅ Q : (Fin N → Y) → PMF (Fin L → Y), ⨆ P_φ ∈ Φ, ⨆ P_θ ∈ Θ,
      ((combCondKLDiv N L P_φ Q : EReal) - (combCondKLDivModel N L P_φ P_θ : EReal))) ≤
      minimaxBatchRegret hM (f '' Θ) (f '' Φ) := by
    rw [minimaxBatchRegret_def]
    refine le_iInf fun Q' ↦ le_trans (iInf_le _ (fun u ↦ Q' (ι u))) ?_
    refine iSup₂_le fun P_φ hφ ↦ iSup₂_le fun P_θ hθ ↦
      le_iSup₂_of_le (f P_φ) (mem_image_of_mem f hφ)
        (le_iSup₂_of_le (f P_θ) (mem_image_of_mem f hθ) ?_)
    rw [batchRegret_def, condKLDiv_map_combEmbed N hM hι, condKLDivModel_map_combEmbed N hM hι]
  have hthm1 := thmFirst_minmax_regret hM (hΘ.image f) (Set.image_mono hsub)
  have hsup : (⨆ (p' : PMF (PMF (Fin M → (Fin L → Y)))) (_ : IsFinPriorOn (f '' Φ) p'),
      regretObjective hM (f '' Θ) p') ≤
      ⨆ (p : PMF (PMF (Fin (N + L) → Y))) (_ : IsFinPriorOn Φ p),
        ((combPriorCondMutualInfo N L p : EReal) -
          (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal)) := by
    refine iSup₂_le fun p' hp' ↦ ?_
    obtain ⟨p, hp, rfl⟩ := exists_unmap_isFinPriorOn hf hp'
    refine le_iSup₂_of_le p hp ?_
    rw [regretObjective_def, priorCondMutualInfo_map_combEmbed N hM hι p hp.1,
      priorExpectation_map_pmfMap]
    have hdiv_eq : (priorExpectation p fun P_φ ↦ condSetDiv hM (f P_φ) (f '' Θ)) =
        priorExpectation p fun P_φ ↦ combCondSetDiv N L P_φ Θ := by
      simp_rw [f, condSetDiv_map_combEmbed N hM hι]
    rw [hdiv_eq]
  rw [minimaxCombRegret_def]
  simp_rw [combRegret_def, ← coe_mul_iSup (inv_natCast_pos hL),
    ← coe_mul_iInf (inv_natCast_pos hL)]
  have hmul := mul_le_mul_of_nonneg_left ((hmin.trans_eq hthm1).trans hsup)
    (EReal.coe_nonneg.mpr (inv_natCast_pos hL).le)
  have hrhs : ((((L : ℝ)⁻¹ : ℝ) : EReal) *
      ⨆ (p : PMF (PMF (Fin (N + L) → Y))) (_ : IsFinPriorOn Φ p),
        ((combPriorCondMutualInfo N L p : EReal) -
          (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal))) =
      ⨆ (p : PMF (PMF (Fin (N + L) → Y))) (_ : IsFinPriorOn Φ p),
        combRegretObjective N hL Θ p := by
    simp_rw [coe_mul_iSup (inv_natCast_pos hL), ← combRegretObjective_def N hL]
  exact hmul.trans_eq hrhs

/-- Exact equivalence at $L = 1$ between `minimaxCombRegret` and `minimaxBatchRegret` on
`Fin (N + 1) → Y` (`main.tex:703`). -/
theorem minimaxCombRegret_one_eq_minimaxBatchRegret [Fintype Y] [Nonempty Y] (N : ℕ)
    (Θ Φ : Set (PMF (Fin (N + 1) → Y))) :
    minimaxCombRegret N (le_refl 1) Θ Φ = minimaxBatchRegret (by omega : 1 ≤ N + 1) Θ Φ := by
  have hN1 : 1 ≤ N + 1 := by omega
  let e1 : (Fin N → Y) ≃ (Fin (N + 1 - 1) → Y) :=
    ⟨fun u i ↦ u ⟨i.1, by omega⟩, fun w i ↦ w ⟨i.1, by omega⟩,
      fun _ ↦ by ext i; rfl, fun _ ↦ by ext i; rfl⟩
  let eY : (Fin 1 → Y) ≃ Y :=
    ⟨fun v ↦ v 0, fun z _ ↦ z, fun v ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
  have hbp : ∀ y : Fin (N + 1) → Y, batchPrefix hN1 y = e1 (combPrefix N 1 y) :=
    fun _ ↦ by ext i; rfl
  have hto : ∀ y : Fin (N + 1) → Y, testOutcome hN1 y = eY (combSuffix N 1 y) := fun _ ↦ rfl
  have hsnoc : ∀ u v, snocSeq hN1 (e1 u) (eY v) = combJoin N 1 u v := fun u v ↦ by
    ext k; by_cases hk : k.1 < N
    · rw [snocSeq_def]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true (by omega : k.1 < N + 1 - 1)), combJoin_def]
      conv_rhs => rw [show k = Fin.castAdd 1 ⟨k.1, hk⟩ from Fin.ext rfl]
      change e1 u ⟨k.1, hk⟩ = Fin.addCases (motive := fun _ ↦ Y) u v (Fin.castAdd 1 ⟨k.1, hk⟩)
      rw [Fin.addCases_left]; rfl
    · rw [snocSeq_def]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬k.1 < N + 1 - 1)), combJoin_def]
      conv_rhs => rw [show k = Fin.natAdd N ⟨0, by omega⟩ from Fin.ext (by simp; omega)]
      change eY v = Fin.addCases (motive := fun _ ↦ Y) u v (Fin.natAdd N ⟨0, by omega⟩)
      rw [Fin.addCases_right]; rfl
  have hpre : ∀ P u, prefixPMF hN1 P (e1 u) = combPrefixPMF N 1 P u := fun P u ↦ by
    rw [prefixPMF_apply_eq_sum, combPrefixPMF_apply_eq_sum, ← Equiv.sum_comp eY]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hsnoc]
  have hKL : ∀ P (Q : (Fin N → Y) → PMF (Fin 1 → Y)),
      condKLDiv hN1 P (fun w ↦ (Q (e1.symm w)).map eY) = combCondKLDiv N 1 P Q := fun P Q ↦ by
    rw [condKLDiv_def, combCondKLDiv_def]; congr 2; ext y
    rw [prefixBindKernel_apply, combPrefixBindKernel_apply, hbp, hto, hpre, e1.symm_apply_apply,
      pmf_map_apply_of_inj eY.injective]
  have hmod : ∀ (P_φ P_θ : PMF (Fin (N + 1) → Y)),
      condKLDivModel hN1 P_φ P_θ = combCondKLDivModel N 1 P_φ P_θ := by
    intro P_φ P_θ; rw [condKLDivModel_def, combCondKLDivModel_def, ← hKL]
    congr 1; ext w z; obtain ⟨u, rfl⟩ := e1.surjective w
    rw [modelCondKernel_def, combModelCondKernel_def, e1.symm_apply_apply]
    by_cases hu : combPrefixPMF N 1 P_θ u = 0
    · rw [dite_eq_left (by rwa [hpre]), dite_eq_left hu]
      conv_rhs => rw [← eY.apply_symm_apply z]
      rw [pmf_map_apply_of_inj eY.injective, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
        Fintype.card_congr eY]
    · obtain ⟨v, rfl⟩ := eY.surjective z
      rw [dite_eq_right (by rwa [hpre]), dite_eq_right hu, pmf_map_apply_of_inj eY.injective,
        PMF.ofFintype_apply, PMF.ofFintype_apply]
      simp [condProb_def, combCondProb_def, hbp, hpre, hsnoc]
  have hreg : ∀ (P_φ P_θ : PMF (Fin (N + 1) → Y)) (Q : (Fin N → Y) → PMF (Fin 1 → Y)),
      batchRegret hN1 P_φ P_θ (fun w ↦ (Q (e1.symm w)).map eY) =
        combRegret N (le_refl 1) P_φ P_θ Q := fun P_φ P_θ Q ↦ by
    rw [batchRegret_def, combRegret_def, hKL, hmod]; norm_num
  rw [minimaxCombRegret_def, minimaxBatchRegret_def]
  refine le_antisymm (le_iInf fun Q' ↦ ?_) (le_iInf fun Q ↦ ?_)
  · let Q : (Fin N → Y) → PMF (Fin 1 → Y) := fun u ↦ (Q' (e1 u)).map eY.symm
    have hQ' : (fun w ↦ (Q (e1.symm w)).map eY) = Q' := by
      ext w; dsimp [Q]; rw [PMF.map_comp, Equiv.self_comp_symm, PMF.map_id, e1.apply_symm_apply]
    exact (iInf_le _ Q).trans_eq (by simp_rw [← hreg _ _ Q, hQ'])
  · exact (iInf_le _ (fun w ↦ (Q (e1.symm w)).map eY)).trans_eq (by simp_rw [hreg])

end Theorem4AndReduction

section NonVacuity

private def combBernPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (p : ℝ≥0∞) else 1 - p) (by
    have hp1 : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp
    simp [add_tsub_cancel_of_le hp1])

private def combIidBernoulliSeq (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin (1 + 2) → Bool) :=
  PMF.ofFintype (fun y : Fin (1 + 2) → Bool ↦
      combBernPMF p hp (y 0) * combBernPMF p hp (y 1) * combBernPMF p hp (y 2)) (by
    let e : (Fin (1 + 2) → Bool) ≃ Bool × (Bool × Bool) :=
      ⟨fun y ↦ (y 0, (y 1, y 2)), fun q i ↦ if i = 0 then q.1 else if i = 1 then q.2.1 else q.2.2,
       fun y ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsum : (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        combBernPMF p hp (e.symm (b₀, (b₁, b₂)) 0) *
          combBernPMF p hp (e.symm (b₀, (b₁, b₂)) 1) *
          combBernPMF p hp (e.symm (b₀, (b₁, b₂)) 2)) =
        (∑ b₀ : Bool, combBernPMF p hp b₀) * (∑ b₁ : Bool, combBernPMF p hp b₁) *
          (∑ b₂ : Bool, combBernPMF p hp b₂) := by
      simp [e]; ring
    rw [hsum, (tsum_fintype _).symm.trans (combBernPMF p hp).tsum_coe, one_mul, one_mul])

/-- **Non-vacuity witness for Theorem 4 under strict misspecification**: on `N = 1`, `L = 2`,
`Y = Bool`, with $\Theta = \{\mathrm{Ber}(1/2)^3\} \subset \Phi = \{\mathrm{Ber}(1/2)^3,
\mathrm{Ber}(1/4)^3\}$, `combCondSetDiv` is finite and strictly positive off $\Theta$ and
`thmCombinedSetting_minmax_regret` holds. -/
theorem exists_nondegenerate_combined_batch_online :
    ∃ (Θ Φ : Set (PMF (Fin (1 + 2) → Bool))),
      Θ.Nonempty ∧ Θ ⊂ Φ ∧
        ∃ P ∈ Φ, 0 < combCondSetDiv 1 2 P Θ ∧ combCondSetDiv 1 2 P Θ ≠ ∞ ∧
          minimaxCombRegret 1 (by decide : 1 ≤ 2) Θ Φ =
            ⨆ (p : PMF (PMF (Fin (1 + 2) → Bool))) (_ : IsFinPriorOn Φ p),
              combRegretObjective 1 (by decide : 1 ≤ 2) Θ p := by
  have h12 : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  let P₁ := combIidBernoulliSeq (1 / 2) h12
  let P₂ := combIidBernoulliSeq (1 / 4) h14
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have hv := congrArg (fun P : PMF (Fin (1 + 2) → Bool) ↦ (P (fun _ ↦ true)).toReal) h
    simp only [P₁, P₂, combIidBernoulliSeq, combBernPMF, PMF.ofFintype_apply, ↓reduceIte] at hv
    norm_num at hv
  let Θ : Set (PMF (Fin (1 + 2) → Bool)) := {P₁}
  let Φ : Set (PMF (Fin (1 + 2) → Bool)) := {P₁, P₂}
  have hsub : Θ ⊆ Φ := by intro P hP; simp only [Θ, Set.mem_singleton_iff] at hP; simp [Φ, hP]
  have hssub : Θ ⊂ Φ := ⟨hsub, fun h ↦ hne (Set.mem_singleton_iff.mp (h (by simp [Φ]))).symm⟩
  have hdiv_eq : combCondSetDiv 1 2 P₂ Θ = combCondKLDivModel 1 2 P₂ P₁ := by
    simp [combCondSetDiv_def, Θ]
  have hP₁_ne : ∀ y : Fin (1 + 2) → Bool, P₁ y ≠ 0 := fun y ↦ by
    have hb : ∀ b : Bool, combBernPMF (1 / 2 : ℝ≥0) h12 b ≠ 0 := fun b ↦ by
      cases b <;> simp only [combBernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte] <;>
        intro h0 <;> have hr := congrArg ENNReal.toReal h0
      · rw [ENNReal.toReal_sub_of_le (by exact_mod_cast h12) ENNReal.one_ne_top] at hr
        norm_num at hr
      · norm_num at hr
    simp only [P₁, combIidBernoulliSeq, PMF.ofFintype_apply]
    exact mul_ne_zero (mul_ne_zero (hb (y 0)) (hb (y 1))) (hb (y 2))
  have hP₁_full : ∀ y : Fin (1 + 2) → Bool,
      combModelCondKernel 1 2 P₁ (combPrefix 1 2 y) (combSuffix 1 2 y) ≠ 0 := fun y ↦ by
    have hpre := combPrefixPMF_ne_zero_of_ne_zero 1 2 (hP₁_ne y)
    rw [combModelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)), PMF.ofFintype_apply,
      combJoin_combPrefix_combSuffix]
    exact (ENNReal.ofReal_pos.mpr (combCondProb_pos_of_ne_zero 1 2 (hP₁_ne y))).ne'
  have hdiv_ne_top : combCondSetDiv 1 2 P₂ Θ ≠ ∞ := by
    rw [hdiv_eq, combCondKLDivModel_def,
      combCondKLDiv_eq_ofReal_sum 1 (by decide : 1 ≤ 2) fun y _ ↦ hP₁_full y]
    exact ENNReal.ofReal_ne_top
  have hdiv_pos : 0 < combCondSetDiv 1 2 P₂ Θ := by
    rw [hdiv_eq, combCondKLDivModel_def, combCondKLDiv_def, pos_iff_ne_zero]; intro h0
    have heq := (@klDiv_eq_zero_iff (Fin (1 + 2) → Bool) ⊤ _ _ _ _).mp h0
    have hsing := congrArg (fun μ : @Measure (Fin (1 + 2) → Bool) ⊤ ↦ (μ {(fun _ ↦ true)}).toReal)
      heq
    rw [@PMF.toMeasure_apply_singleton _ ⊤ _ _ trivial,
      @PMF.toMeasure_apply_singleton _ ⊤ _ _ trivial, combPrefixBindKernel_apply,
      ENNReal.toReal_mul] at hsing
    have hP₁_t : (P₁ (fun _ ↦ true)).toReal = 1 / 8 := by
      simp [P₁, combIidBernoulliSeq, combBernPMF, PMF.ofFintype_apply]
      norm_num
    have hP₂_t : (P₂ (fun _ ↦ true)).toReal = 1 / 64 := by
      simp [P₂, combIidBernoulliSeq, combBernPMF, PMF.ofFintype_apply]
      norm_num
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun v ↦ (v 0, v 1), fun b i ↦ if i = 0 then b.1 else b.2,
       fun v ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    have hjoin0 : ∀ v : Fin 2 → Bool,
        combJoin 1 2 (combPrefix 1 2 (fun _ ↦ true)) v 0 = true := fun _ ↦ rfl
    have hjoin1 : ∀ v : Fin 2 → Bool,
        combJoin 1 2 (combPrefix 1 2 (fun _ ↦ true)) v 1 = v 0 := fun v ↦ by
      change Fin.addCases (combPrefix 1 2 fun _ ↦ true) v (Fin.natAdd 1 0) = v 0
      rw [Fin.addCases_right]
    have hjoin2 : ∀ v : Fin 2 → Bool,
        combJoin 1 2 (combPrefix 1 2 (fun _ ↦ true)) v 2 = v 1 := fun v ↦ by
      change Fin.addCases (combPrefix 1 2 fun _ ↦ true) v (Fin.natAdd 1 1) = v 1
      rw [Fin.addCases_right]
    have hpre₂ : (combPrefixPMF 1 2 P₂ (combPrefix 1 2 (fun _ ↦ true))).toReal = 1 / 4 := by
      rw [combPrefixPMF_apply_eq_sum, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
        ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, P₂, combIidBernoulliSeq, PMF.ofFintype_apply,
        hjoin0, hjoin1, hjoin2, combBernPMF, e2]
      norm_num
    have hpre₁ : (combPrefixPMF 1 2 P₁ (combPrefix 1 2 (fun _ ↦ true))).toReal = 1 / 2 := by
      rw [combPrefixPMF_apply_eq_sum, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
        ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, P₁, combIidBernoulliSeq, PMF.ofFintype_apply,
        hjoin0, hjoin1, hjoin2, combBernPMF, e2]
      norm_num
    have hm : (combModelCondKernel 1 2 P₁ (combPrefix 1 2 (fun _ ↦ true))
        (combSuffix 1 2 (fun _ ↦ true))).toReal = 1 / 4 := by
      have hpre1_ne : combPrefixPMF 1 2 P₁ (combPrefix 1 2 (fun _ ↦ true)) ≠ 0 := by
        intro h0'; rw [h0', ENNReal.toReal_zero] at hpre₁; norm_num at hpre₁
      rw [toReal_combModelCondKernel_of_prefix_ne_zero 1 2 hpre1_ne, combCondProb_def,
        combJoin_combPrefix_combSuffix, hP₁_t, hpre₁]
      norm_num
    change (P₂ (fun _ ↦ true)).toReal = _ at hsing
    rw [hP₂_t, hpre₂, hm] at hsing
    norm_num at hsing
  exact ⟨Θ, Φ, ⟨P₁, rfl⟩, hssub, P₂, by simp [Φ], hdiv_pos, hdiv_ne_top,
    thmCombinedSetting_minmax_regret 1 (by decide : 1 ≤ 2) ⟨P₁, rfl⟩ hsub⟩

end NonVacuity

end Papers.arxiv_2405_07252
