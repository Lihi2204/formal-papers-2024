module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Dor Tsur, Haim Permuter,
   "TREET: TRansfer Entropy Estimation via Transformers", arXiv:2402.06919 (v1),
   https://arxiv.org/abs/2402.06919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import PaperLib.Dynamics.Ergodic.ProductErgodicity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Papers.arxiv_2402_06919.UniversalApprox
public import Papers.arxiv_2402_06919.VariationalDuality
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.MeasureTheory.Function.Egorov
import TauCeti.Probability.Independence.InfinitePi

/-!
# Generalized Birkhoff Ergodic Theorem and TREET Strong Consistency

Formalizes Breiman's generalized Birkhoff ergodic theorem, product ergodicity with i.i.d.
reference draws, window sequence encodings, uniform ergodic Glivenko–Cantelli convergence on
compact weight boxes, strong consistency of the TREET transfer entropy estimator, and a
compactly supported Lebesgue-absolutely-continuous positive-TE ergodic witness for Omer
Luxembourg, Dor Tsur, and Haim Permuter, *TREET: TRansfer Entropy Estimation via Transformers*
(`arXiv:2402.06919v1`), proved under standard Lean axioms.

## Main declarations

* **Generalized Birkhoff & Product Ergodicity**: `ae_tendsto_generalized_birkhoff`,
  `ergodic_prod_iid_shift`, `encodeWindowY`, `decodeWindowY`, `encodeWindowYX`, `decodeWindowYX`,
  `treetPotentialsY`, `treetPotentialsYX`, `treetPosSampleY`, `treetRefSampleY`,
  `treetPosSampleYX`, `treetRefSampleYX`, `ae_tendsto_empiricalDV_of_ergodic`.
* **Uniform Ergodic Glivenko–Cantelli & TREET Consistency**:
  `ae_tendsto_sSup_empiricalDV_of_eps_net`, `ae_tendsto_treetClassDvy_compact`,
  `ae_tendsto_treetClassDvyx_compact`, `treet_consistency_compact_arch`,
  `treet_strong_consistency_sieve`, `exists_ergodic_continuous_positive_te_consistent`.

## Source correspondence

* Section III-B & Appendix B:
  `ae_tendsto_generalized_birkhoff`, `treet_consistency_compact_arch`,
  `treet_strong_consistency_sieve`, `exists_ergodic_continuous_positive_te_consistent`.

## Formalization Notes

* Section III-B & Appendix B.3:
  empirical Donsker–Varadhan optimization requires compact weight-bounded causal scalar
  transformer classes (or growing weight/width sieves as $n \to \infty$); see
  `README.md#formalization-notes` §4 and
  `Errata.lean`.
-/

public section
namespace Papers.arxiv_2402_06919
open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

/-- **Breiman's generalized Birkhoff ergodic theorem**: for an ergodic probability-preserving map
`T` and measurable functions `g k` dominated almost everywhere by an integrable `G` and converging
almost everywhere to `gLim`, the ergodic averages `(∑ i < n, g i (T^[i] ω)) / n` converge almost
everywhere to `∫ x, gLim x ∂P`. -/
theorem ae_tendsto_generalized_birkhoff {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Ergodic T P) {g : ℕ → Ω → ℝ} {gLim G : Ω → ℝ}
    (hg : ∀ k, Measurable (g k)) (hgLim : Measurable gLim) (hG : Integrable G P)
    (hdom : ∀ k, ∀ᵐ ω ∂P, |g k ω| ≤ G ω)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ g k ω) atTop (𝓝 (gLim ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, g i (T^[i] ω)) / (n : ℝ)) atTop
      (𝓝 (∫ x, gLim x ∂P)) := by
  let tE : ℕ → Ω → ℝ := fun M ω ↦ (⨆ k : ℕ, ENNReal.ofReal |g (k + M) ω - gLim ω|).toReal
  have hmeas : ∀ M, Measurable (tE M) := fun M ↦ (Measurable.iSup fun k ↦
    (continuous_abs.measurable.comp ((hg (k + M)).sub hgLim)).ennreal_ofReal).ennreal_toReal
  have hlim_le : ∀ᵐ ω ∂P, |gLim ω| ≤ G ω := (ae_all_iff.2 hdom).and hconv |>.mono fun _ ⟨hω, hc⟩ ↦
    le_of_tendsto (continuous_abs.tendsto _ |>.comp hc) (.of_forall hω)
  have hiSup_le : ∀ {f : ℕ → ℝ} {c : ℝ}, 0 ≤ c → (∀ k, f k ≤ c) →
      (⨆ k, ENNReal.ofReal (f k)).toReal ≤ c := fun hc hf ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hf k))).trans_eq (ENNReal.toReal_ofReal hc)
  have hTailBd : ∀ᵐ ω ∂P, (∀ M k, |g (k + M) ω - gLim ω| ≤ tE M ω) ∧ ∀ M, tE M ω ≤ 2 * G ω := by
    filter_upwards [ae_all_iff.2 hdom, hlim_le] with ω hω hlim
    have h2G : ∀ m, |g m ω - gLim ω| ≤ 2 * G ω := fun m ↦ (abs_sub _ _).trans (by linarith [hω m])
    refine ⟨fun M k ↦ ?_, fun M ↦ hiSup_le (by linarith [abs_nonneg (gLim ω)]) fun k ↦ h2G _⟩
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * G ω))
      ENNReal.ofReal_ne_top (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (h2G _)))
      (le_iSup (fun j : ℕ ↦ ENNReal.ofReal |g (j + M) ω - gLim ω|) k)
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hnorm : ∀ M, ∀ᵐ ω ∂P, ‖tE M ω‖ ≤ 2 * G ω := fun M ↦ hTailBd.mono fun _ hω ↦
    (Real.norm_eq_abs _).trans_le ((abs_of_nonneg ENNReal.toReal_nonneg).trans_le (hω.2 M))
  have htail0 : ∀ᵐ ω ∂P, Tendsto (fun M ↦ tE M ω) atTop (𝓝 0) := by
    filter_upwards [hconv] with ω hc; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 hc (ε / 2) (half_pos hε); refine ⟨M₀, fun M hM ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact lt_of_le_of_lt (hiSup_le (half_pos hε).le fun k ↦ by
      simpa only [Real.dist_eq] using (hM₀ (k + M) (by omega)).le) (half_lt_self hε)
  have hTailLim := tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * G ω)
    (fun M ↦ (hmeas M).aestronglyMeasurable) (hG.const_mul 2) hnorm htail0
  rw [integral_zero] at hTailLim
  filter_upwards [hT.ae_tendsto_bochner_birkhoffAverage_integral (hG.mono'
      hgLim.aestronglyMeasurable (hlim_le.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h)),
    ae_all_iff.2 fun M ↦ hT.ae_tendsto_bochner_birkhoffAverage_integral
      ((hG.const_mul 2).mono' (hmeas M).aestronglyMeasurable (hnorm M)),
    ae_all_iff.2 fun i ↦ (hT.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae hTailBd] with
    ω hLim hTail hBd
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := (hTailLim.eventually (gt_mem_nhds hε)).exists
  let C : ℝ := ∑ i ∈ Finset.range M, |g i (T^[i] ω) - gLim (T^[i] ω)|
  have herr : Tendsto (fun n : ℕ ↦ C / (n : ℝ) + birkhoffAverage ℝ T (tE M) n ω +
      |birkhoffAverage ℝ T gLim n ω - ∫ x, gLim x ∂P|) atTop (𝓝 (∫ x, tE M x ∂P)) := by
    simpa [sub_self] using ((tendsto_const_nhds (x := C).div_atTop tendsto_natCast_atTop_atTop).add
      (hTail M)).add ((hLim.sub_const (∫ x, gLim x ∂P)).abs)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (herr.eventually (gt_mem_nhds hM))
  refine ⟨max N (max M 1), fun n hn ↦ ?_⟩
  have hba : ∀ f : Ω → ℝ, birkhoffAverage ℝ T f n ω = (∑ i ∈ Finset.range n, f (T^[i] ω)) / n :=
    fun _ ↦ by rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega); have hMn : M ≤ n := by omega
  have hdiff : |(∑ i ∈ Finset.range n, g i (T^[i] ω)) / (n : ℝ) - birkhoffAverage ℝ T gLim n ω| ≤
      C / (n : ℝ) + birkhoffAverage ℝ T (tE M) n ω := by
    rw [hba gLim, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn_pos, hba (tE M),
      ← add_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hn_pos.le
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ |g i (T^[i] ω) - gLim (T^[i] ω)|) hMn]; gcongr
    exact (Finset.sum_le_sum fun i hi ↦ by
      have h := (hBd i).1 M (i - M); rwa [Nat.sub_add_cancel (Finset.mem_Ico.1 hi).1] at h).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hi).2)
        fun _ _ _ ↦ ENNReal.toReal_nonneg)
  rw [Real.dist_eq]; linarith [hN n (le_of_max_le_left hn), abs_sub_le
    ((∑ i ∈ Finset.range n, g i (T^[i] ω)) / (n : ℝ)) (birkhoffAverage ℝ T gLim n ω)
    (∫ x, gLim x ∂P)]

/-- Pairing an ergodic system `(Ω, T, P)` with an i.i.d. reference stream is ergodic. -/
theorem ergodic_prod_iid_shift {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {T : Ω → Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hT : Ergodic T P) (refY : Measure β)
    [IsProbabilityMeasure refY] : Ergodic (Prod.map T (TauCeti.Probability.shift β))
      (P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)) :=
  hT.ergodic_prod_of_isWeaklyMixing (Measure.isWeaklyMixing_shift_infinitePi_const refY)

section Encodings
variable {Ω α β : Type*} {d_x d_y l : ℕ}
/-- Matrix encoding mapping `(Y^{l-1}, y)` to `ℝ^{d_y × (l + 1)}`. -/
def encodeWindowY (u : (Fin l → Fin d_y → ℝ) × (Fin d_y → ℝ)) : Fin d_y → Fin (l + 1) → ℝ :=
  fun r t ↦ Fin.lastCases (u.2 r) (fun j ↦ u.1 j r) t
/-- Inverse decoding from `ℝ^{d_y × (l + 1)}` back to `(Y^{l-1}, y)`. -/
def decodeWindowY (M : Fin d_y → Fin (l + 1) → ℝ) : (Fin l → Fin d_y → ℝ) × (Fin d_y → ℝ) :=
  (fun j r ↦ M r j.castSucc, fun r ↦ M r (Fin.last l))
@[simp, grind =] theorem decodeWindowY_encodeWindowY (u : (Fin l → Fin d_y → ℝ) × (Fin d_y → ℝ)) :
    decodeWindowY (encodeWindowY u) = u := by ext <;> simp [decodeWindowY, encodeWindowY]
@[simp, grind =] theorem encodeWindowY_decodeWindowY (M : Fin d_y → Fin (l + 1) → ℝ) :
    encodeWindowY (decodeWindowY M) = M := by
  funext r t; refine Fin.lastCases ?_ ?_ t <;> simp [decodeWindowY, encodeWindowY]
@[fun_prop] theorem continuous_encodeWindowY : Continuous (encodeWindowY (d_y := d_y) (l := l)) :=
  by refine continuous_pi fun r ↦ continuous_pi fun t ↦ Fin.lastCases ?_ (fun _ ↦ ?_) t <;>
      simp only [encodeWindowY, Fin.lastCases_last, Fin.lastCases_castSucc] <;> fun_prop
@[fun_prop] theorem continuous_decodeWindowY : Continuous (decodeWindowY (d_y := d_y) (l := l)) :=
  by unfold decodeWindowY; fun_prop
/-- Matrix encoding mapping `((Y^{l-1}, X^l), y)` to `ℝ^{(d_x + d_y) × (l + 1)}`. -/
def encodeWindowYX (u : ((Fin l → Fin d_y → ℝ) × (Fin (l + 1) → Fin d_x → ℝ)) × (Fin d_y → ℝ)) :
    Fin (d_x + d_y) → Fin (l + 1) → ℝ :=
  fun c t ↦ Fin.addCases (fun i ↦ u.1.2 t i) (fun j ↦ Fin.lastCases (u.2 j) (fun s ↦ u.1.1 s j) t) c
/-- Inverse decoding from `ℝ^{(d_x + d_y) × (l + 1)}` back to `((Y^{l-1}, X^l), y)`. -/
def decodeWindowYX (M : Fin (d_x + d_y) → Fin (l + 1) → ℝ) :
    ((Fin l → Fin d_y → ℝ) × (Fin (l + 1) → Fin d_x → ℝ)) × (Fin d_y → ℝ) :=
  ((fun s j ↦ M (Fin.natAdd d_x j) s.castSucc, fun t i ↦ M (Fin.castAdd d_y i) t),
    fun j ↦ M (Fin.natAdd d_x j) (Fin.last l))
@[simp, grind =] theorem decodeWindowYX_encodeWindowYX
    (u : ((Fin l → Fin d_y → ℝ) × (Fin (l + 1) → Fin d_x → ℝ)) × (Fin d_y → ℝ)) :
    decodeWindowYX (encodeWindowYX u) = u := by ext <;> simp [decodeWindowYX, encodeWindowYX]
@[simp, grind =] theorem encodeWindowYX_decodeWindowYX (M : Fin (d_x + d_y) → Fin (l + 1) → ℝ) :
    encodeWindowYX (decodeWindowYX M) = M := by
  funext c t; refine Fin.addCases (fun _ ↦ by simp [decodeWindowYX, encodeWindowYX]) (fun _ ↦ ?_) c
  refine Fin.lastCases ?_ ?_ t <;> simp [decodeWindowYX, encodeWindowYX]
@[fun_prop] theorem continuous_encodeWindowYX :
    Continuous (encodeWindowYX (d_x := d_x) (d_y := d_y) (l := l)) := by
  refine continuous_pi fun c ↦ continuous_pi fun t ↦ Fin.addCases (fun _ ↦ ?_)
    (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) t) c <;>
    simp only [encodeWindowYX, Fin.addCases_left, Fin.addCases_right, Fin.lastCases_last,
      Fin.lastCases_castSucc] <;> fun_prop
@[fun_prop] theorem continuous_decodeWindowYX :
    Continuous (decodeWindowYX (d_x := d_x) (d_y := d_y) (l := l)) := by
  unfold decodeWindowYX; fun_prop
/-- Pullback of `boundedCausalScalarTransformerClass d_y l v B` along `encodeWindowY`. -/
@[expose] def treetPotentialsY (d_y l v : ℕ) (B : ℝ) :
    Set (((Fin l → Fin d_y → ℝ) × (Fin d_y → ℝ)) → ℝ) :=
  (· ∘ encodeWindowY) '' boundedCausalScalarTransformerClass d_y l v B
theorem treetPotentialsY_def (d_y l v : ℕ) (B : ℝ) : treetPotentialsY d_y l v B =
    (· ∘ encodeWindowY) '' boundedCausalScalarTransformerClass d_y l v B := rfl
/-- Pullback of `boundedCausalScalarTransformerClass (d_x + d_y) l v B` along `encodeWindowYX`. -/
@[expose] def treetPotentialsYX (d_x d_y l v : ℕ) (B : ℝ) :
    Set ((((Fin l → Fin d_y → ℝ) × (Fin (l + 1) → Fin d_x → ℝ)) × (Fin d_y → ℝ)) → ℝ) :=
  (· ∘ encodeWindowYX) '' boundedCausalScalarTransformerClass (d_x + d_y) l v B
theorem treetPotentialsYX_def (d_x d_y l v : ℕ) (B : ℝ) : treetPotentialsYX d_x d_y l v B =
    (· ∘ encodeWindowYX) '' boundedCausalScalarTransformerClass (d_x + d_y) l v B := rfl
/-- Positive sliding-window trajectory `i ↦ (Y_i^{i+l-1}, Y_{i+l})`. -/
def treetPosSampleY (Y : ℤ → Ω → β) (l : ℕ) (ω : Ω) (i : ℕ) : (Fin l → β) × β :=
  (processPastWindow Y ((l : ℤ) + (i : ℤ)) l ω, Y ((l : ℤ) + (i : ℤ)) ω)
/-- Reference sliding-window trajectory `i ↦ (Y_i^{i+l-1}, η_i)`. -/
def treetRefSampleY (Y : ℤ → Ω → β) (l : ℕ) (ω : Ω) (η : ℕ → β) (i : ℕ) : (Fin l → β) × β :=
  (processPastWindow Y ((l : ℤ) + (i : ℤ)) l ω, η i)
/-- Positive sliding-window trajectory `i ↦ ((Y_i^{i+l-1}, X_i^{i+l}), Y_{i+l})`. -/
def treetPosSampleYX (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (l : ℕ) (ω : Ω) (i : ℕ) :
    ((Fin l → β) × (Fin (l + 1) → α)) × β :=
  ((processPastWindow Y ((l : ℤ) + (i : ℤ)) l ω, processBlock X ((l : ℤ) + (i : ℤ)) l ω),
    Y ((l : ℤ) + (i : ℤ)) ω)
/-- Reference sliding-window trajectory `i ↦ ((Y_i^{i+l-1}, X_i^{i+l}), η_i)`. -/
def treetRefSampleYX (X : ℤ → Ω → α) (Y : ℤ → Ω → β) (l : ℕ) (ω : Ω) (η : ℕ → β) (i : ℕ) :
    ((Fin l → β) × (Fin (l + 1) → α)) × β :=
  ((processPastWindow Y ((l : ℤ) + (i : ℤ)) l ω, processBlock X ((l : ℤ) + (i : ℤ)) l ω), η i)
end Encodings

/-- **Pointwise empirical Donsker–Varadhan convergence along an ergodic orbit**. -/
theorem ae_tendsto_empiricalDV_of_ergodic {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    {R : Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ] (hR : Ergodic R ρ) {φPos φRef : Z → E}
    (hPos : Measurable φPos) (hRef : Measurable φRef) {g : E → ℝ} (hg : Measurable g)
    (hgPos : Integrable g (ρ.map φPos)) (hgRef : Integrable (fun x ↦ Real.exp (g x)) (ρ.map φRef)) :
    ∀ᵐ z ∂ρ, Tendsto (fun n ↦ empiricalDV n (fun i ↦ φPos (R^[i] z)) (fun i ↦ φRef (R^[i] z)) g)
      atTop (𝓝 (dvFunctional (ρ.map φPos) (ρ.map φRef) g)) := by
  have _ : IsProbabilityMeasure (ρ.map φRef) :=
    (Measure.isProbabilityMeasure_map_iff hRef.aemeasurable).2 inferInstance
  have hba : ∀ (f : E → ℝ) (φ : Z → E) (n : ℕ) (z : Z),
      (∑ i ∈ Finset.range n, f (φ (R^[i] z))) / (n : ℝ) = birkhoffAverage ℝ R (f ∘ φ) n z :=
    fun _ _ _ _ ↦ by rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]; rfl
  filter_upwards [hR.ae_tendsto_bochner_birkhoffAverage_integral (hgPos.comp_measurable hPos),
    hR.ae_tendsto_bochner_birkhoffAverage_integral (hgRef.comp_measurable hRef)] with z hz1 hz2
  dsimp only [Function.comp_apply] at hz1 hz2
  rw [← integral_map hPos.aemeasurable hg.aestronglyMeasurable] at hz1
  rw [← integral_map hRef.aemeasurable hg.exp.aestronglyMeasurable] at hz2
  simpa only [empiricalDV_def, dvFunctional_def, Function.comp_apply, hba g φPos,
    hba (fun x ↦ Real.exp (g x)) φRef] using
      hz1.sub ((Real.continuousAt_log (integral_exp_pos hgRef).ne').tendsto.comp hz2)

private lemma integrable_of_continuous_ae_mem_compact {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {K : Set E} (hK : IsCompact K) (hμK : ∀ᵐ x ∂μ, x ∈ K)
    (hνK : ∀ᵐ x ∂ν, x ∈ K) {f : E → ℝ} (hf : Continuous f) :
    Integrable f μ ∧ Integrable (fun x ↦ Real.exp (f x)) ν := by
  obtain ⟨C, hC⟩ := (hK.image (continuous_abs.comp hf)).bddAbove
  exact ⟨.of_bound hf.measurable.aestronglyMeasurable C
      (hμK.mono fun x hx ↦ (Real.norm_eq_abs _).trans_le (hC ⟨x, hx, rfl⟩)),
    .of_bound hf.measurable.exp.aestronglyMeasurable (Real.exp C) (hνK.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC ⟨x, hx, rfl⟩)))⟩
private lemma ae_eventually_notMem_of_le_pow {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {E : ℕ → Set Z} (hEr : ∀ k, ρ (E k) ≤ (2⁻¹ : ℝ≥0∞) ^ k) : ∀ᵐ z ∂ρ, ∀ᶠ k in atTop, z ∉ E k :=
  MeasureTheory.ae_eventually_notMem <| ne_top_of_le_ne_top
    (by rw [ENNReal.tsum_geometric_two]; norm_num) (tsum_le_tsum hEr)
private lemma ae_tendsto_of_exists_tail {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {f : ℕ → Z → ℝ} {L : ℝ} (htail : ∀ η > 0, ∀ r : ℝ≥0∞, 0 < r → ∃ N Eset, ρ Eset ≤ r ∧
      ∀ z ∉ Eset, ∀ n ≥ N, |f n z - L| ≤ η) : ∀ᵐ z ∂ρ, Tendsto (fun n ↦ f n z) atTop (𝓝 L) := by
  choose N Eset hEr hEb using fun m : ℕ ↦ htail (1 / ((m : ℝ) + 1)) (by positivity)
    ((2⁻¹ : ℝ≥0∞) ^ m) (ENNReal.pow_pos (by norm_num) m)
  filter_upwards [ae_eventually_notMem_of_le_pow hEr] with z hz
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hz; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hε; refine ⟨N (max M₀ M₁), fun n hn ↦ ?_⟩
  have hle : (M₁ : ℝ) + 1 ≤ ((max M₀ M₁ : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (le_max_right M₀ M₁) 1
  rw [Real.dist_eq]; exact lt_of_le_of_lt (hEb _ z (hM₀ _ (le_max_left _ _)) n hn)
    (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hM₁)
private lemma sSup_image_le_add_of_finset {α : Type*} {G : Set α} (hG : G.Nonempty) {S : Finset α}
    (hSne : S.Nonempty) (hSG : ∀ g ∈ S, g ∈ G) {F₁ F₂ : α → ℝ} (c d : ℝ)
    (h₁ : ∀ f ∈ G, ∃ g ∈ S, F₁ f ≤ F₁ g + c) (h₂ : ∀ f ∈ G, ∃ g ∈ S, F₂ f ≤ F₂ g + c)
    (hS : ∀ g ∈ S, F₁ g ≤ F₂ g + d) : sSup (F₁ '' G) ≤ sSup (F₂ '' G) + (c + d) :=
  have hB₂ : BddAbove (F₂ '' G) := ⟨S.sup' hSne F₂ + c, by
    rintro _ ⟨f, hf, rfl⟩; obtain ⟨g, hg, hle⟩ := h₂ f hf; linarith [Finset.le_sup' F₂ hg]⟩
  csSup_le (hG.image _) (by rintro _ ⟨f, hf, rfl⟩; obtain ⟨g, hg, hle⟩ := h₁ f hf
                            linarith [hS g hg, le_csSup hB₂ ⟨g, hSG g hg, rfl⟩])
section GlivenkoCantelli
variable {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] [TopologicalSpace E] [T2Space E]
  [BorelSpace E] {R : Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ] (hR : Ergodic R ρ)
  {φPos φRef : Z → E} (hPos : Measurable φPos) (hRef : Measurable φRef) {K : Set E}
  (hK : IsCompact K) (hPosK : ∀ᵐ z ∂ρ, φPos z ∈ K) (hRefK : ∀ᵐ z ∂ρ, φRef z ∈ K)
  {G : Set (E → ℝ)} (hGne : G.Nonempty) (hGcont : ∀ f ∈ G, Continuous f)
  (hnet : ∀ ε > 0, ∃ S : Finset (E → ℝ), (∀ g ∈ S, g ∈ G) ∧
    ∀ f ∈ G, ∃ g ∈ S, ∀ x ∈ K, |f x - g x| < ε)
include hR hPos hRef hK hPosK hRefK hGne hGcont hnet
private lemma exists_tail_sSup_empiricalDV_of_eps_net {η : ℝ} (hη : 0 < η) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ N Eset, ρ Eset ≤ r ∧ ∀ z ∉ Eset, ∀ n ≥ N,
      |sSup (empiricalDV n (fun i ↦ φPos (R^[i] z)) (fun i ↦ φRef (R^[i] z)) '' G) -
        sSup (dvFunctional (ρ.map φPos) (ρ.map φRef) '' G)| ≤ η := by
  classical
  let μ := ρ.map φPos; let ν := ρ.map φRef; let δ : ℝ := η / 3; have hδ : 0 < δ := by positivity
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hPos.aemeasurable).2 ‹_›
  have _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hRef.aemeasurable).2 ‹_›
  have hμK : ∀ᵐ x ∂μ, x ∈ K := (ae_map_iff hPos.aemeasurable hK.isClosed.measurableSet).2 hPosK
  have hνK : ∀ᵐ x ∂ν, x ∈ K := (ae_map_iff hRef.aemeasurable hK.isClosed.measurableSet).2 hRefK
  have hintG : ∀ f ∈ G, Integrable f μ ∧ Integrable (fun x ↦ Real.exp (f x)) ν := fun f hf ↦
    integrable_of_continuous_ae_mem_compact hK hμK hνK (hGcont f hf)
  obtain ⟨S, hSG, hScov⟩ := hnet δ hδ
  have ⟨f₀, hf₀⟩ := hGne; obtain ⟨g₀, hg₀, _⟩ := hScov f₀ hf₀; have hSne : S.Nonempty := ⟨g₀, hg₀⟩
  have hPopStep : ∀ f ∈ G, ∃ g ∈ S, dvFunctional μ ν f ≤ dvFunctional μ ν g + 2 * δ := fun f hf ↦ by
    obtain ⟨g, hg, hfg⟩ := hScov f hf
    exact ⟨g, hg, by linarith [(le_abs_self _).trans (abs_dvFunctional_sub_le_of_abs_sub_le μ ν hμK
      hνK (hintG f hf).1 (hintG g (hSG g hg)).1 (hintG f hf).2 (hintG g (hSG g hg)).2
      (fun x hx ↦ (hfg x hx).le))]⟩
  let emp : ℕ → (E → ℝ) → Z → ℝ := fun n g z ↦
    empiricalDV n (fun i ↦ φPos (R^[i] z)) (fun i ↦ φRef (R^[i] z)) g
  let err : ℕ → Z → ℝ := fun n z ↦ ∑ g ∈ S, |emp n g z - dvFunctional μ ν g|
  have hRmeas : ∀ i, Measurable (R^[i]) := fun i ↦ hR.toMeasurePreserving.measurable.iterate i
  have herr_m : ∀ n, AEStronglyMeasurable (err n) ρ := fun n ↦ (Finset.measurable_sum S fun g hg ↦
    by have := (hGcont g (hSG g hg)).measurable; simp only [emp, empiricalDV_def]; fun_prop
    ).aestronglyMeasurable
  have herr_ae : ∀ᵐ z ∂ρ, Tendsto (fun n ↦ err n z) atTop (𝓝 0) :=
    (ae_all_iff.2 fun g : S ↦ ae_tendsto_empiricalDV_of_ergodic hR hPos hRef
      (hGcont g.1 (hSG g.1 g.2)).measurable (hintG g.1 (hSG g.1 g.2)).1
      (hintG g.1 (hSG g.1 g.2)).2).mono fun z hz ↦ by
        have h0 : ∀ g ∈ S, Tendsto (fun n ↦ |emp n g z - dvFunctional μ ν g|) atTop (𝓝 0) :=
          fun g hg ↦ by simpa [emp, μ, ν] using ((hz ⟨g, hg⟩).sub_const (dvFunctional μ ν g)).abs
        dsimp only [err]; revert h0; refine S.induction_on (fun _ ↦ by simp) fun g T hnot ih h0 ↦ ?_
        simp only [Finset.sum_insert hnot]; simpa using (h0 g (Finset.mem_insert_self g T)).add
          (ih fun f hf ↦ h0 f (Finset.mem_insert_of_mem hf))
  obtain ⟨t, _, htμ, htu⟩ := tendstoUniformlyOn_of_ae_tendsto' herr_m herr_ae hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 htu δ hδ)
  have hOrb0 : ρ {z | ¬ ∀ i, φPos (R^[i] z) ∈ K ∧ φRef (R^[i] z) ∈ K} = 0 := ae_iff.1 (ae_all_iff.2
    fun i : ℕ ↦ (hR.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae (hPosK.and hRefK))
  refine ⟨N, t ∪ {z | ¬ ∀ i, φPos (R^[i] z) ∈ K ∧ φRef (R^[i] z) ∈ K},
    (measure_union_le _ _).trans (by rw [hOrb0, add_zero]; exact htμ), fun z hz n hn ↦ ?_⟩
  have hOrb : ∀ i, φPos (R^[i] z) ∈ K ∧ φRef (R^[i] z) ∈ K := by_contra fun h ↦ hz (Or.inr h)
  have hSbd : ∀ g ∈ S, |emp n g z - dvFunctional μ ν g| ≤ δ := fun g hg ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hg).trans <| by
      have h := (hN n hn z (fun ht ↦ hz (Or.inl ht))).le
      rwa [Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h
  have hEmpStep : ∀ f ∈ G, ∃ g ∈ S, emp n f z ≤ emp n g z + 2 * δ := fun f hf ↦ by
    obtain ⟨g, hg, hfg⟩ := hScov f hf
    exact ⟨g, hg, by linarith [(le_abs_self _).trans (abs_empiricalDV_sub_le_of_abs_sub_le n
      (fun i _ ↦ (hOrb i).1) (fun i _ ↦ (hOrb i).2) hδ.le (fun x hx ↦ (hfg x hx).le))]⟩
  have h21 := sSup_image_le_add_of_finset hGne hSne hSG (2 * δ) δ hPopStep hEmpStep
    (fun g hg ↦ by linarith [(neg_le_abs _).trans (hSbd g hg)])
  have h12 := sSup_image_le_add_of_finset hGne hSne hSG (2 * δ) δ hEmpStep hPopStep
    (fun g hg ↦ by linarith [(le_abs_self _).trans (hSbd g hg)])
  rw [abs_le]; dsimp only [δ] at h12 h21; constructor <;> linarith

/-- **Uniform ergodic Glivenko–Cantelli theorem for DV suprema** over finite `ε`-net classes. -/
theorem ae_tendsto_sSup_empiricalDV_of_eps_net :
    ∀ᵐ z ∂ρ, Tendsto (fun n ↦ sSup (empiricalDV n (fun i ↦ φPos (R^[i] z))
      (fun i ↦ φRef (R^[i] z)) '' G)) atTop
      (𝓝 (sSup (dvFunctional (ρ.map φPos) (ρ.map φRef) '' G))) :=
  ae_tendsto_of_exists_tail fun _ hη _ hr ↦
    exists_tail_sSup_empiricalDV_of_eps_net hR hPos hRef hK hPosK hRefK hGne hGcont hnet hη hr
end GlivenkoCantelli

section ShiftLemmas
variable {Ω α β : Type*} {T : Ω → Ω} {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {l : ℕ}
private lemma shift_iterate_apply_process {E : Type*} {Z : ℤ → Ω → E}
    (hZ : ∀ t ω, Z (t + 1) ω = Z t (T ω)) (t : ℤ) (i : ℕ) (ω : Ω) :
    Z (t + (i : ℤ)) ω = Z t (T^[i] ω) := by
  induction i generalizing ω with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ, ← add_assoc, hZ, ih, Function.iterate_succ_apply]
private lemma processPastWindow_shift_eq (hY : ∀ t ω, Y (t + 1) ω = Y t (T ω)) (l i : ℕ) (ω : Ω) :
    processPastWindow Y (l : ℤ) l (T^[i] ω) = processPastWindow Y ((l : ℤ) + (i : ℤ)) l ω :=
  funext fun _ ↦ by simp only [processPastWindow_apply, ← shift_iterate_apply_process hY]; ring_nf
private lemma processBlock_shift_eq (hX : ∀ t ω, X (t + 1) ω = X t (T ω)) (l i : ℕ) (ω : Ω) :
    processBlock X (l : ℤ) l (T^[i] ω) = processBlock X ((l : ℤ) + (i : ℤ)) l ω :=
  funext fun _ ↦ by simp only [processBlock_apply, ← shift_iterate_apply_process hX]; ring_nf
private lemma posSampleY_eq (hY : ∀ t ω, Y (t + 1) ω = Y t (T ω)) (ω : Ω) (i : ℕ) :
    (processPastWindow Y (l : ℤ) l (T^[i] ω), Y (l : ℤ) (T^[i] ω)) = treetPosSampleY Y l ω i :=
  Prod.ext (processPastWindow_shift_eq hY l i ω) (shift_iterate_apply_process hY _ _ _).symm
private lemma refSampleY_eq (hY : ∀ t ω, Y (t + 1) ω = Y t (T ω)) (ω : Ω) (η : ℕ → β) (i : ℕ) :
    (processPastWindow Y (l : ℤ) l (T^[i] ω), η i) = treetRefSampleY Y l ω η i :=
  Prod.ext (processPastWindow_shift_eq hY l i ω) rfl
private lemma posSampleYX_eq (hX : ∀ t ω, X (t + 1) ω = X t (T ω))
    (hY : ∀ t ω, Y (t + 1) ω = Y t (T ω)) (ω : Ω) (i : ℕ) :
    ((processPastWindow Y (l : ℤ) l (T^[i] ω), processBlock X (l : ℤ) l (T^[i] ω)),
      Y (l : ℤ) (T^[i] ω)) = treetPosSampleYX X Y l ω i :=
  Prod.ext (Prod.ext (processPastWindow_shift_eq hY l i ω) (processBlock_shift_eq hX l i ω))
    (shift_iterate_apply_process hY _ _ _).symm
private lemma refSampleYX_eq (hX : ∀ t ω, X (t + 1) ω = X t (T ω))
    (hY : ∀ t ω, Y (t + 1) ω = Y t (T ω)) (ω : Ω) (η : ℕ → β) (i : ℕ) :
    ((processPastWindow Y (l : ℤ) l (T^[i] ω), processBlock X (l : ℤ) l (T^[i] ω)), η i) =
      treetRefSampleYX X Y l ω η i :=
  Prod.ext (Prod.ext (processPastWindow_shift_eq hY l i ω) (processBlock_shift_eq hX l i ω)) rfl
private lemma ae_past_mem [MeasurableSpace Ω] {P : Measure Ω} {KY : Set β}
    (hYsup : ∀ t, ∀ᵐ ω ∂P, Y t ω ∈ KY) :
    ∀ᵐ ω ∂P, processPastWindow Y (l : ℤ) l ω ∈ Set.univ.pi fun _ : Fin l ↦ KY :=
  (ae_all_iff.2 fun _ : Fin l ↦ hYsup _).mono fun _ h j _ ↦ h j
private lemma ae_blk_mem [MeasurableSpace Ω] {P : Measure Ω} {KX : Set α}
    (hXsup : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ KX) :
    ∀ᵐ ω ∂P, processBlock X (l : ℤ) l ω ∈ Set.univ.pi fun _ : Fin (l + 1) ↦ KX :=
  (ae_all_iff.2 fun _ : Fin (l + 1) ↦ hXsup _).mono fun _ h j _ ↦ h j
end ShiftLemmas

private lemma pull_cont {A : Type*} [TopologicalSpace A] {d_i l v : ℕ} {B : ℝ}
    {enc : A → Fin d_i → Fin (l + 1) → ℝ} (henc : Continuous enc) :
    ∀ h ∈ (· ∘ enc) '' boundedCausalScalarTransformerClass d_i l v B, Continuous h := by
  rintro _ ⟨q, hq, rfl⟩; exact (continuous_of_mem_causalScalarTransformerClass
    (boundedCausalScalarTransformerClass_subset hq)).comp henc

section ErgodicProcess
variable {Ω : Type*} [MeasurableSpace Ω] {d_x d_y l v : ℕ} {B : ℝ} {T : Ω → Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℤ → Ω → Fin d_x → ℝ} {Y : ℤ → Ω → Fin d_y → ℝ}
  {KX : Set (Fin d_x → ℝ)} {KY : Set (Fin d_y → ℝ)}
  (refY : Measure (Fin d_y → ℝ)) [IsProbabilityMeasure refY] (hT : Ergodic T P)

section WindowPullback
variable {C : Type*} [MeasurableSpace C] [TopologicalSpace C] [T2Space C] [BorelSpace C] {d_i : ℕ}
  {ctx : Ω → C} {KC : Set C} {enc : C × (Fin d_y → ℝ) → Fin d_i → Fin (l + 1) → ℝ}
  (hctxm : Measurable ctx) (hY0m : Measurable (Y (l : ℤ))) (hKC : IsCompact KC)
  (hKY : IsCompact KY) (hctxK : ∀ᵐ ω ∂P, ctx ω ∈ KC) (hYK : ∀ᵐ ω ∂P, Y (l : ℤ) ω ∈ KY)
  (hrefK : ∀ᵐ y ∂refY, y ∈ KY) (henc : Continuous enc) (posS : Ω → ℕ → C × (Fin d_y → ℝ))
  (refS : Ω → (ℕ → Fin d_y → ℝ) → ℕ → C × (Fin d_y → ℝ))
  (hpos : ∀ ω i, (ctx (T^[i] ω), Y (l : ℤ) (T^[i] ω)) = posS ω i)
  (href : ∀ ω η i, (ctx (T^[i] ω), η i) = refS ω η i)
include hT hctxm hY0m hKC hKY hctxK hYK hrefK henc hpos href

private lemma exists_tail_window_pullback (hB : 0 ≤ B) {η : ℝ} (hη : 0 < η) {r : ℝ≥0∞}
    (hr : 0 < r) : ∃ N Eset, (P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)) Eset ≤ r ∧
      ∀ z ∉ Eset, ∀ n ≥ N, |sSup (empiricalDV n (posS z.1) (refS z.1 z.2) ''
        ((· ∘ enc) '' boundedCausalScalarTransformerClass d_i l v B)) -
        sSup (dvFunctional (P.map fun ω ↦ (ctx ω, Y (l : ℤ) ω)) ((P.map ctx).prod refY) ''
          ((· ∘ enc) '' boundedCausalScalarTransformerClass d_i l v B))| ≤ η := by
  classical
  let P_ref := Measure.infinitePi fun _ : ℕ ↦ refY; let ρ := P.prod P_ref
  let φPos : Ω × (ℕ → Fin d_y → ℝ) → C × (Fin d_y → ℝ) := fun z ↦ (ctx z.1, Y (l : ℤ) z.1)
  let φRef : Ω × (ℕ → Fin d_y → ℝ) → C × (Fin d_y → ℝ) := fun z ↦ (ctx z.1, z.2 0)
  have h0 : ∀ᵐ η ∂P_ref, η 0 ∈ KY := (ae_map_iff (measurable_pi_apply 0).aemeasurable
    hKY.isClosed.measurableSet).1 ((Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ refY) 0) ▸ hrefK)
  have hmapPos : ρ.map φPos = P.map fun ω ↦ (ctx ω, Y (l : ℤ) ω) := by
    rw [show φPos = (fun ω ↦ (ctx ω, Y (l : ℤ) ω)) ∘ Prod.fst from rfl, ← Measure.map_map
      (hctxm.prodMk hY0m) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hmapRef : ρ.map φRef = (P.map ctx).prod refY := by
    rw [show φRef = Prod.map ctx (fun η : ℕ → Fin d_y → ℝ ↦ η 0) from rfl, ← Measure.map_prod_map P
      P_ref hctxm (measurable_pi_apply 0), Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ refY) 0]
  obtain ⟨N, Eset, hEr, hEb⟩ := exists_tail_sSup_empiricalDV_of_eps_net (φPos := φPos)
    (φRef := φRef) (G := (· ∘ enc) '' boundedCausalScalarTransformerClass d_i l v B)
    (ergodic_prod_iid_shift hT refY) ((hctxm.prodMk hY0m).comp measurable_fst)
    ((hctxm.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd))
    (hKC.prod hKY) (Measure.quasiMeasurePreserving_fst.ae (hctxK.and hYK))
    ((Measure.quasiMeasurePreserving_fst.ae hctxK).and (Measure.quasiMeasurePreserving_snd.ae h0))
    ⟨_, 0, zero_mem_boundedCausalScalarTransformerClass hB, rfl⟩ (pull_cont henc) (fun ε hε ↦ by
      rcases exists_finite_eps_net_boundedCausalScalarTransformerClass (d_i := d_i) (l := l)
        (v := v) B ((hKC.prod hKY).image henc) hε with ⟨S₀, hS₀m, hS₀c⟩
      refine ⟨S₀.image (· ∘ enc), fun g hg ↦ ?_, fun f hf ↦ ?_⟩
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg; exact ⟨g₀, hS₀m g₀ hg₀, rfl⟩
      · obtain ⟨f₀, hf₀, rfl⟩ := hf; obtain ⟨g₀, hg₀, hfg⟩ := hS₀c f₀ hf₀
        exact ⟨g₀ ∘ enc, Finset.mem_image_of_mem _ hg₀, fun x hx ↦ hfg _ ⟨x, hx, rfl⟩⟩) hη hr
  rw [hmapPos, hmapRef] at hEb; refine ⟨N, Eset, hEr, fun z hz n hn ↦ ?_⟩
  have hp : (fun i ↦ φPos ((Prod.map T (TauCeti.Probability.shift _))^[i] z)) = posS z.1 :=
    funext fun i ↦ by rw [Prod.map_iterate, Prod.map_apply']; exact hpos z.1 i
  have hr' : (fun i ↦ φRef ((Prod.map T (TauCeti.Probability.shift _))^[i] z)) = refS z.1 z.2 :=
    funext fun i ↦ by
      rw [Prod.map_iterate, Prod.map_apply']
      simp only [φRef, TauCeti.Probability.shift_iterate_apply, Nat.zero_add]; exact href z.1 z.2 i
  simpa only [hp, hr'] using hEb z hz n hn

private lemma exists_window_arch_tail [TopologicalSpace.PseudoMetrizableSpace C] [NormalSpace C]
    {dec : (Fin d_i → Fin (l + 1) → ℝ) → C × (Fin d_y → ℝ)} (hdec : Continuous dec)
    (hdec_enc : ∀ x, dec (enc x) = x)
    (hfin : klDiv (P.map fun ω ↦ (ctx ω, Y (l : ℤ) ω)) ((P.map ctx).prod refY) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) : ∃ v B, 0 ≤ B ∧ ∀ k : ℕ, ∃ N Eset,
      (P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)) Eset ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) ∧
      ∀ z ∉ Eset, ∀ n ≥ N, |sSup (empiricalDV n (posS z.1) (refS z.1 z.2) ''
        ((· ∘ enc) '' boundedCausalScalarTransformerClass d_i l v B)) -
        (klDiv (P.map fun ω ↦ (ctx ω, Y (l : ℤ) ω)) ((P.map ctx).prod refY)).toReal| ≤ ε := by
  let μ := P.map fun ω ↦ (ctx ω, Y (l : ℤ) ω); let ν := (P.map ctx).prod refY; let K := KC ×ˢ KY
  have hK : IsCompact K := hKC.prod hKY
  have _ : IsProbabilityMeasure (P.map ctx) :=
    (Measure.isProbabilityMeasure_map_iff hctxm.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hctxm.prodMk hY0m).aemeasurable).2 inferInstance
  have hμK : ∀ᵐ u ∂μ, u ∈ K :=
    (ae_map_iff (hctxm.prodMk hY0m).aemeasurable hK.isClosed.measurableSet).2 (hctxK.and hYK)
  have hνK : ∀ᵐ u ∂ν, u ∈ K := (Measure.quasiMeasurePreserving_fst.ae ((ae_map_iff
    hctxm.aemeasurable hKC.isClosed.measurableSet).2 hctxK)).and
    (Measure.quasiMeasurePreserving_snd.ae hrefK)
  have _ : Nonempty (C × (Fin d_y → ℝ) →ᵇ ℝ) := ⟨0⟩
  obtain ⟨f, hf⟩ := exists_lt_of_lt_ciSup (f := fun f : C × (Fin d_y → ℝ) →ᵇ ℝ ↦ dvFunctional μ ν f)
    (by rw [← klDiv_toReal_eq_iSup_boundedContinuousFunction_dvFunctional μ ν hfin]; linarith :
      (klDiv μ ν).toReal - ε / 4 < ⨆ f : C × (Fin d_y → ℝ) →ᵇ ℝ, dvFunctional μ ν f)
  obtain ⟨v, B, hB, g, hg, happrox⟩ := universal_approx_boundedCausalScalarTransformers
    (hK.image henc) (f.continuous.comp hdec).continuousOn (by positivity : (0 : ℝ) < ε / 8)
  let G := (· ∘ enc) '' boundedCausalScalarTransformerClass d_i l v B
  have hint : ∀ q : C × (Fin d_y → ℝ) → ℝ, Continuous q →
      Integrable q μ ∧ Integrable (fun x ↦ Real.exp (q x)) ν := fun _ ↦
    integrable_of_continuous_ae_mem_compact hK hμK hνK
  have hbdd : ∀ s ∈ dvFunctional μ ν '' G, s ≤ (klDiv μ ν).toReal := by
    rintro _ ⟨h, hh, rfl⟩; have hc := pull_cont henc h hh
    exact dvFunctional_le_klDiv_toReal μ ν (hint h hc).1 (hint h hc).2 hfin
  have hge_mem : g ∘ enc ∈ G := ⟨g, hg, rfl⟩; have hgc := pull_cont henc _ hge_mem
  have hlip := abs_dvFunctional_sub_le_of_abs_sub_le μ ν hμK hνK (hint f f.continuous).1
    (hint _ hgc).1 (hint f f.continuous).2 (hint _ hgc).2 (δ := ε / 8) (fun x hx ↦ by
      simpa only [Function.comp_apply, hdec_enc] using (happrox (enc x) ⟨x, hx, rfl⟩).le)
  have hs1 : sSup (dvFunctional μ ν '' G) ≤ (klDiv μ ν).toReal := csSup_le ⟨_, _, hge_mem, rfl⟩ hbdd
  have hs2 : dvFunctional μ ν (g ∘ enc) ≤ sSup (dvFunctional μ ν '' G) :=
    le_csSup ⟨(klDiv μ ν).toReal, hbdd⟩ ⟨g ∘ enc, hge_mem, rfl⟩
  refine ⟨v, B, hB, fun k ↦ ?_⟩
  obtain ⟨N, Eset, hEr, hEb⟩ := exists_tail_window_pullback refY hT hctxm hY0m hKC hKY hctxK hYK
    hrefK henc posS refS hpos href (v := v) (η := ε / 2) hB (by positivity)
    (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) (k + 1))
  refine ⟨N, Eset, hEr, fun z hz n hn ↦ ?_⟩
  have h := hEb z hz n hn; rw [abs_le] at h ⊢; constructor <;> linarith [(le_abs_self _).trans hlip]
end WindowPullback

variable (hYm : ∀ t, Measurable (Y t)) (hYshift : ∀ t ω, Y (t + 1) ω = Y t (T ω))
  (hKY : IsCompact KY) (hYsup : ∀ t, ∀ᵐ ω ∂P, Y t ω ∈ KY) (hrefSup : ∀ᵐ y ∂refY, y ∈ KY)
include hT hYm hYshift hKY hYsup hrefSup
/-- **Uniform ergodic Glivenko–Cantelli for `treetClassDvy`** over `treetPotentialsY d_y l v B`. -/
theorem ae_tendsto_treetClassDvy_compact (hB : 0 ≤ B) :
    ∀ᵐ z ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)),
      Tendsto (fun n ↦ treetClassDvy n (treetPosSampleY Y l z.1) (treetRefSampleY Y l z.1 z.2)
        (treetPotentialsY d_y l v B)) atTop
        (𝓝 (sSup (dvFunctional (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω))
          ((P.map (processPastWindow Y (l : ℤ) l)).prod refY) '' treetPotentialsY d_y l v B))) := by
  simp only [treetClassDvy_def, treetPotentialsY_def]
  exact ae_tendsto_of_exists_tail fun _ hη _ hr ↦ exists_tail_window_pullback refY hT
    (measurable_processPastWindow hYm (l : ℤ) l) (hYm (l : ℤ)) (isCompact_univ_pi fun _ ↦ hKY) hKY
    (ae_past_mem hYsup) (hYsup (l : ℤ)) hrefSup continuous_encodeWindowY (treetPosSampleY Y l)
    (treetRefSampleY Y l) (posSampleY_eq hYshift) (refSampleY_eq hYshift) hB hη hr

variable (hXm : ∀ t, Measurable (X t)) (hXshift : ∀ t ω, X (t + 1) ω = X t (T ω))
  (hKX : IsCompact KX) (hXsup : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ KX)
include hXm hXshift hKX hXsup
/-- **Uniform ergodic Glivenko–Cantelli for `treetClassDvyx`** over `treetPotentialsYX`. -/
theorem ae_tendsto_treetClassDvyx_compact (hB : 0 ≤ B) :
    ∀ᵐ z ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)),
      Tendsto (fun n ↦ treetClassDvyx n (treetPosSampleYX X Y l z.1)
        (treetRefSampleYX X Y l z.1 z.2) (treetPotentialsYX d_x d_y l v B)) atTop
        (𝓝 (sSup (dvFunctional (jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ))
          (processPastWindow Y (l : ℤ) l) P) ((P.map fun ω ↦
            (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)).prod refY) ''
              treetPotentialsYX d_x d_y l v B))) := by
  simp only [treetClassDvyx_def, treetPotentialsYX_def, jointLawZXY_def]
  exact ae_tendsto_of_exists_tail fun _ hη _ hr ↦ exists_tail_window_pullback refY hT
    ((measurable_processPastWindow hYm (l : ℤ) l).prodMk (measurable_processBlock hXm (l : ℤ) l))
    (hYm (l : ℤ)) ((isCompact_univ_pi fun _ ↦ hKY).prod (isCompact_univ_pi fun _ ↦ hKX)) hKY
    ((ae_past_mem hYsup).and (ae_blk_mem hXsup)) (hYsup (l : ℤ)) hrefSup continuous_encodeWindowYX
    (treetPosSampleYX X Y l) (treetRefSampleYX X Y l) (posSampleYX_eq hXshift hYshift)
    (refSampleYX_eq hXshift hYshift) hB hη hr

private lemma exists_treet_estimator_tail (hfin : treetKLTermYX X Y P refY l ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) : ∃ vY vYX BY BYX, 0 ≤ BY ∧ 0 ≤ BYX ∧ ∀ k : ℕ, ∃ N Eset,
      (P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)) Eset ≤ (2⁻¹ : ℝ≥0∞) ^ k ∧ ∀ z ∉ Eset, ∀ n ≥ N,
        |treetEstimator n (treetPosSampleY Y l z.1) (treetRefSampleY Y l z.1 z.2)
            (treetPosSampleYX X Y l z.1) (treetRefSampleYX X Y l z.1 z.2)
            (treetPotentialsY d_y l vY BY) (treetPotentialsYX d_x d_y l vYX BYX) -
          transferEntropyOrderReal X Y P l| ≤ ε := by
  have hdecomp := transferEntropyOrderReal_eq_treetKLTermYXReal_sub_treetKLTermYReal
    (P := P) hXm hYm refY l hfin
  have hfinY' := ne_top_of_le_ne_top hfin (treetKLTermY_le_treetKLTermYX (P := P) hXm hYm refY l)
  rw [treetKLTermY_def] at hfinY'; have hfinYX' := hfin
  rw [treetKLTermYX_def, jointLawZXY_def] at hfinYX'
  obtain ⟨vY, BY, hBY, htY⟩ := exists_window_arch_tail refY hT
    (measurable_processPastWindow hYm (l : ℤ) l) (hYm (l : ℤ)) (isCompact_univ_pi fun _ ↦ hKY) hKY
    (ae_past_mem hYsup) (hYsup (l : ℤ)) hrefSup continuous_encodeWindowY (treetPosSampleY Y l)
    (treetRefSampleY Y l) (posSampleY_eq hYshift) (refSampleY_eq hYshift) continuous_decodeWindowY
    decodeWindowY_encodeWindowY hfinY' (half_pos hε)
  obtain ⟨vYX, BYX, hBYX, htYX⟩ := exists_window_arch_tail refY hT
    ((measurable_processPastWindow hYm (l : ℤ) l).prodMk (measurable_processBlock hXm (l : ℤ) l))
    (hYm (l : ℤ)) ((isCompact_univ_pi fun _ ↦ hKY).prod (isCompact_univ_pi fun _ ↦ hKX)) hKY
    ((ae_past_mem hYsup).and (ae_blk_mem hXsup)) (hYsup (l : ℤ)) hrefSup continuous_encodeWindowYX
    (treetPosSampleYX X Y l) (treetRefSampleYX X Y l) (posSampleYX_eq hXshift hYshift)
    (refSampleYX_eq hXshift hYshift) continuous_decodeWindowYX decodeWindowYX_encodeWindowYX
    hfinYX' (half_pos hε)
  refine ⟨vY, vYX, BY, BYX, hBY, hBYX, fun k ↦ ?_⟩
  obtain ⟨NY, EY, hEYr, hEYb⟩ := htY k; obtain ⟨NYX, EYX, hEYXr, hEYXb⟩ := htYX k
  refine ⟨max NY NYX, EY ∪ EYX, (measure_union_le _ _).trans <| (add_le_add hEYr hEYXr).trans_eq
    (by rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]), fun z hz n hn ↦ ?_⟩
  have hY := hEYb z (fun h ↦ hz (Or.inl h)) n ((le_max_left _ _).trans hn)
  have hYX := hEYXb z (fun h ↦ hz (Or.inr h)) n ((le_max_right _ _).trans hn)
  rw [← treetClassDvy_def, ← treetPotentialsY_def, ← treetKLTermY_def, ← treetKLTermYReal_def] at hY
  rw [← treetClassDvyx_def, ← treetPotentialsYX_def, ← jointLawZXY_def, ← treetKLTermYX_def,
    ← treetKLTermYXReal_def] at hYX
  rw [treetEstimator_def, hdecomp, abs_le]; constructor <;> linarith [abs_le.1 hY, abs_le.1 hYX]
/-- **TREET strong consistency on tolerance-matched compact architectures**: for every `ε > 0`,
there exist widths `vY, vYX` and weight bounds `BY, BYX ≥ 0` such that `treetEstimator` eventually
lies within `ε` of `transferEntropyOrderReal X Y P l` almost surely. -/
theorem treet_consistency_compact_arch (hfin : treetKLTermYX X Y P refY l ≠ ⊤) {ε : ℝ}
    (hε : 0 < ε) : ∃ vY vYX BY BYX, 0 ≤ BY ∧ 0 ≤ BYX ∧
      ∀ᵐ z ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)), ∀ᶠ n in atTop,
        |treetEstimator n (treetPosSampleY Y l z.1) (treetRefSampleY Y l z.1 z.2)
            (treetPosSampleYX X Y l z.1) (treetRefSampleYX X Y l z.1 z.2)
            (treetPotentialsY d_y l vY BY) (treetPotentialsYX d_x d_y l vYX BYX) -
          transferEntropyOrderReal X Y P l| ≤ ε := by
  obtain ⟨vY, vYX, BY, BYX, hBY, hBYX, htail⟩ := exists_treet_estimator_tail refY hT hYm hYshift hKY
    hYsup hrefSup hXm hXshift hKX hXsup hfin hε
  choose N Eset hEr hEb using htail
  refine ⟨vY, vYX, BY, BYX, hBY, hBYX, (ae_eventually_notMem_of_le_pow hEr).mono fun z hz ↦ ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 hz; exact eventually_atTop.2 ⟨N k, hEb k z (hk k le_rfl)⟩
/-- **TREET strong sieve consistency**: there exist growing width and weight-bound sieve schedules
`vY, vYX : ℕ → ℕ` and `BY, BYX : ℕ → ℝ` along which `treetEstimator` converges almost surely to
`transferEntropyOrderReal X Y P l` as `n → ∞`. -/
theorem treet_strong_consistency_sieve (hfin : treetKLTermYX X Y P refY l ≠ ⊤) :
    ∃ (vY vYX : ℕ → ℕ) (BY BYX : ℕ → ℝ), (∀ n, 0 ≤ BY n) ∧ (∀ n, 0 ≤ BYX n) ∧
      ∀ᵐ z ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)),
        Tendsto (fun n ↦ treetEstimator n (treetPosSampleY Y l z.1) (treetRefSampleY Y l z.1 z.2)
          (treetPosSampleYX X Y l z.1) (treetRefSampleYX X Y l z.1 z.2)
          (treetPotentialsY d_y l (vY n) (BY n)) (treetPotentialsYX d_x d_y l (vYX n) (BYX n)))
          atTop (𝓝 (transferEntropyOrderReal X Y P l)) := by
  classical
  choose vYk vYXk BYk BYXk hBYk hBYXk htail using fun k : ℕ ↦ exists_treet_estimator_tail refY hT
    hYm hYshift hKY hYsup hrefSup hXm hXshift hKX hXsup hfin
    (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  choose Nk Ek hEr hEb using fun k : ℕ ↦ htail k k
  let M : ℕ → ℕ := fun k ↦ k + (Finset.range (k + 1)).sup Nk
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter fun k ↦ M k ≤ n
  let stage : ℕ → ℕ := fun n ↦ if h : (S n).Nonempty then (S n).max' h else 0
  refine ⟨fun n ↦ vYk (stage n), fun n ↦ vYXk (stage n), fun n ↦ BYk (stage n),
    fun n ↦ BYXk (stage n), fun _ ↦ hBYk _, fun _ ↦ hBYXk _, ?_⟩
  filter_upwards [ae_eventually_notMem_of_le_pow hEr] with z hz
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hz; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hδ; let K := max K₀ K₁; refine ⟨M K, fun n hn ↦ ?_⟩
  have hKn : K ∈ S n := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by dsimp [M] at hn; omega), hn⟩
  have hSne : (S n).Nonempty := ⟨K, hKn⟩
  have hk_ge : K ≤ stage n := by simp only [stage, hSne, ↓reduceDIte]; exact Finset.le_max' _ K hKn
  have hmem : stage n ∈ S n := by simp only [stage, hSne, ↓reduceDIte]; exact Finset.max'_mem _ hSne
  have hn_ge : Nk (stage n) ≤ n := ((Finset.le_sup (f := Nk)
    (Finset.mem_range.2 (Nat.lt_succ_self _))).trans (Nat.le_add_left _ _)).trans
    (Finset.mem_filter.1 hmem).2
  have hk1 : (K₁ : ℝ) + 1 ≤ (Nat.cast (stage n) : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right ((le_max_right K₀ K₁).trans hk_ge) 1
  rw [Real.dist_eq]; exact lt_of_le_of_lt (hEb (stage n) z (hK₀ _ ((le_max_left _ _).trans hk_ge))
    n hn_ge) (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hk1) hK₁)
end ErgodicProcess

private lemma klDiv_ne_top_of_le_two_smul {E : Type*} [MeasurableSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hle : μ ≤ (2 : ℝ≥0∞) • ν) :
    klDiv μ ν ≠ ⊤ := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hrn : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ (2 : ℝ≥0∞) := ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv μ ν) fun s hs _ ↦ by
      rw [Measure.setLIntegral_rnDeriv' hac hs, setLIntegral_const]
      exact (hle s).trans (by rw [smul_apply, smul_eq_mul])
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hbd : ∀ᵐ x ∂ν, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ≤
      ENNReal.ofReal (2 * Real.log 2 + 1) := hrn.mono fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
    have hr0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    have hr2 : (μ.rnDeriv ν x).toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hx
    rw [klFun_apply]; by_cases h0 : (μ.rnDeriv ν x).toReal = 0
    · rw [h0]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · have := Real.log_le_log (lt_of_le_of_ne hr0 (Ne.symm h0)) hr2
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact ne_top_of_le_ne_top
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
    (lintegral_mono_ae hbd)

/-- **Compactly supported Lebesgue-absolutely-continuous positive-TE ergodic witness**: there
exists a jointly stationary ergodic process `(X, Y)` on `[0, 1]` with `P.map (X 0) ≪ volume`,
`P.map (Y 0) ≪ volume`, `refY ≪ volume`, `treetKLTermYX X Y P refY l ≠ ⊤`, strictly positive
`transferEntropyOrderReal X Y P l`, and almost-sure sieve consistency for every `l : ℕ`. -/
theorem exists_ergodic_continuous_positive_te_consistent :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (T : Ω → Ω) (P : Measure Ω)
      (refY : Measure (Fin 1 → ℝ)) (X Y : ℤ → Ω → Fin 1 → ℝ) (KX KY : Set (Fin 1 → ℝ)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure refY ∧ Ergodic T P ∧ (∀ t, Measurable (X t)) ∧
      (∀ t, Measurable (Y t)) ∧ (∀ t ω, X (t + 1) ω = X t (T ω)) ∧
      (∀ t ω, Y (t + 1) ω = Y t (T ω)) ∧ IsCompact KX ∧ IsCompact KY ∧
      (∀ t, ∀ᵐ ω ∂P, X t ω ∈ KX) ∧ (∀ t, ∀ᵐ ω ∂P, Y t ω ∈ KY) ∧ (∀ᵐ y ∂refY, y ∈ KY) ∧
      P.map (X 0) ≪ volume ∧ P.map (Y 0) ≪ volume ∧ refY ≪ volume ∧
      (∀ l, treetKLTermYX X Y P refY l ≠ ⊤) ∧ (∀ l, 0 < transferEntropyOrderReal X Y P l) ∧
      ∀ l, ∃ (vY vYX : ℕ → ℕ) (BY BYX : ℕ → ℝ), (∀ n, 0 ≤ BY n) ∧ (∀ n, 0 ≤ BYX n) ∧
        ∀ᵐ z ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ refY)),
          Tendsto (fun n ↦ treetEstimator n (treetPosSampleY Y l z.1) (treetRefSampleY Y l z.1 z.2)
            (treetPosSampleYX X Y l z.1) (treetRefSampleYX X Y l z.1 z.2)
            (treetPotentialsY 1 l (vY n) (BY n)) (treetPotentialsYX 1 1 l (vYX n) (BYX n)))
            atTop (𝓝 (transferEntropyOrderReal X Y P l)) := by
  classical
  let box : ℝ → ℝ → Set (Fin 1 → ℝ) := fun a b ↦ Set.univ.pi fun _ : Fin 1 ↦ Icc a b
  have hmb : ∀ a b, MeasurableSet (box a b) := fun _ _ ↦ .univ_pi fun _ ↦ measurableSet_Icc
  have hv_box : ∀ a b : ℝ, volume (box a b) = ENNReal.ofReal (b - a) := fun _ _ ↦ by
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc]
  have hbox_add : ∀ {a₁ b₁ a₂ b₂ c d : ℝ} {u w : Fin 1 → ℝ}, c ≤ a₁ + a₂ → b₁ + b₂ ≤ d →
      u ∈ box a₁ b₁ → w ∈ box a₂ b₂ → u + w ∈ box c d := fun hc hd hu hw i hi ↦ by
    simp only [Pi.add_apply]
    exact ⟨by linarith [(hu i hi).1, (hw i hi).1], by linarith [(hu i hi).2, (hw i hi).2]⟩
  let uH : Measure (Fin 1 → ℝ) := (2 : ℝ≥0∞) • volume.restrict (box 0 (1 / 2))
  have _ : IsProbabilityMeasure uH := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hv_box, sub_zero,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)⟩
  let refY : Measure (Fin 1 → ℝ) := volume.restrict (box 0 1)
  have _ : IsProbabilityMeasure refY :=
    ⟨by rw [Measure.restrict_apply_univ, hv_box, sub_zero, ENNReal.ofReal_one]⟩
  let P : Measure (ℤ → Fin 1 → ℝ) := Measure.infinitePi fun _ : ℤ ↦ uH
  let T : (ℤ → Fin 1 → ℝ) → (ℤ → Fin 1 → ℝ) := coordShift (· + (2 : ℤ))
  have hT_erg : Ergodic T P := MeasureTheory.ergodic_coordShift_add_infinitePi uH (a := (2 : ℤ))
    fun n hn ↦ by simp only [nsmul_eq_mul]; omega
  let ev : ℤ → (ℤ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k ω ↦ ω k
  let X : ℤ → (ℤ → Fin 1 → ℝ) → Fin 1 → ℝ := fun t ↦ ev (2 * t)
  let Y : ℤ → (ℤ → Fin 1 → ℝ) → Fin 1 → ℝ := fun t ω ↦ ω (2 * t) + ω (2 * t + 1)
  have hXm : ∀ t, Measurable (X t) := fun _ ↦ measurable_pi_apply _
  have hYm : ∀ t, Measurable (Y t) := fun t ↦
    (measurable_pi_apply (2 * t)).add (measurable_pi_apply (2 * t + 1))
  have hXshift : ∀ t ω, X (t + 1) ω = X t (T ω) := fun _ ω ↦ by
    simp only [X, ev, T, coordShift_apply]; exact congrArg ω (by ring)
  have hYshift : ∀ t ω, Y (t + 1) ω = Y t (T ω) := fun _ ω ↦ by
    simp only [Y, T, coordShift_apply]; exact congrArg₂ (fun a b ↦ ω a + ω b) (by ring) (by ring)
  have hK : IsCompact (box 0 1) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huH_ae : ∀ᵐ u ∂uH, u ∈ box 0 (1 / 2) := by
    rw [ae_iff, show {u | ¬ u ∈ box 0 (1 / 2)} = (box 0 (1 / 2))ᶜ from rfl]
    simp [uH, Measure.restrict_apply (hmb _ _).compl]
  have hP_eval : ∀ k, P.map (ev k) = uH := Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ uH)
  have hP_ae : ∀ k, ∀ᵐ ω ∂P, ω k ∈ box 0 (1 / 2) := fun k ↦
    (ae_map_iff (measurable_pi_apply k).aemeasurable (hmb _ _)).1 (hP_eval k ▸ huH_ae)
  have hXsup : ∀ t, ∀ᵐ ω ∂P, X t ω ∈ box 0 1 := fun t ↦ (hP_ae (2 * t)).mono fun _ hω i hi ↦
    ⟨(hω i hi).1, (hω i hi).2.trans (by norm_num)⟩
  have hYsup : ∀ t, ∀ᵐ ω ∂P, Y t ω ∈ box 0 1 := fun t ↦ ((hP_ae (2 * t)).and
    (hP_ae (2 * t + 1))).mono fun _ ⟨h1, h2⟩ ↦ hbox_add (by norm_num) (by norm_num) h1 h2
  have hrefSup : ∀ᵐ y ∂refY, y ∈ box 0 1 := (ae_restrict_iff' (hmb _ _)).2 (.of_forall fun _ h ↦ h)
  have href_ac : refY ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hX_ac : P.map (X 0) ≪ volume := (show P.map (X 0) = uH from hP_eval 0) ▸
    Measure.absolutelyContinuous_of_le_smul (Measure.le_iff.2 fun s _ ↦
      mul_le_mul_right (Measure.restrict_le_self s) 2)
  have hshift_le : ∀ u ∈ box 0 (1 / 2), uH.map (u + ·) ≤ (2 : ℝ≥0∞) • refY :=
    fun u hu ↦ Measure.le_iff.2 fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_add u) hs, smul_apply, smul_eq_mul, smul_apply,
        smul_eq_mul, Measure.restrict_apply ((measurable_const_add u) hs),
        Measure.restrict_apply hs]
      have hsub : ((u + ·) ⁻¹' s) ∩ box 0 (1 / 2) ⊆ (u + ·) ⁻¹' (s ∩ box 0 1) :=
        fun _ ⟨h1, h2⟩ ↦ ⟨h1, hbox_add (by norm_num) (by norm_num) hu h2⟩
      exact mul_le_mul_right ((measure_mono hsub).trans (measure_preimage_add volume u _).le) 2
  have hcut : ∀ (m : ℤ) {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (f : ({k : ℤ | k < m} → Fin 1 → ℝ) → α) (g : ({k : ℤ | m ≤ k} → Fin 1 → ℝ) → β),
      Measurable f → Measurable g →
        (f ∘ {k : ℤ | k < m}.domRestrict) ⟂ᵢ[P] (g ∘ {k : ℤ | m ≤ k}.domRestrict) :=
    fun m _ _ _ _ _ _ hf hg ↦ (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ uH)
      (Set.disjoint_left.2 fun _ (h1 : _ < m) (h2 : m ≤ _) ↦ not_lt_of_ge h2 h1)).comp hf hg
  let idx : ℕ → ℕ → ℤ := fun l j ↦ (l : ℤ) - (l : ℤ) + (j : ℤ)
  let ctx : ∀ l : ℕ, (ℤ → Fin 1 → ℝ) → (Fin l → Fin 1 → ℝ) × (Fin (l + 1) → Fin 1 → ℝ) :=
    fun l ω ↦ (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)
  let ρl : ∀ l : ℕ, Measure (((Fin l → Fin 1 → ℝ) × (Fin (l + 1) → Fin 1 → ℝ)) × (Fin 1 → ℝ)) :=
    fun l ↦ jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) l) P
  have hZm : ∀ l : ℕ, Measurable (processPastWindow Y (l : ℤ) l) :=
    fun l ↦ measurable_processPastWindow hYm (l : ℤ) l
  have hBm : ∀ l : ℕ, Measurable (processBlock X (l : ℤ) l) :=
    fun l ↦ measurable_processBlock hXm (l : ℤ) l
  have hctxm : ∀ l : ℕ, Measurable (ctx l) := fun l ↦ (hZm l).prodMk (hBm l)
  have hctx_pr : ∀ l : ℕ, IsProbabilityMeasure (P.map (ctx l)) :=
    fun l ↦ (Measure.isProbabilityMeasure_map_iff (hctxm l).aemeasurable).2 inferInstance
  have hj_pr : ∀ l : ℕ, IsProbabilityMeasure (ρl l) := fun l ↦ isProbabilityMeasure_jointLawZXY
    (P := P) (hBm l).aemeasurable (hYm (l : ℤ)).aemeasurable (hZm l).aemeasurable
  let projX : ∀ {l : ℕ}, (Fin l → Fin 1 → ℝ) × (Fin (l + 1) → Fin 1 → ℝ) → Fin 1 → ℝ :=
    fun c ↦ c.2 (Fin.last _)
  have hm_projX : ∀ l, Measurable (projX (l := l)) := fun _ ↦ by unfold projX; fun_prop
  have hprojX_ctx : ∀ l, projX ∘ ctx l = X (l : ℤ) :=
    fun l ↦ funext fun ω ↦ processBlock_last X (l : ℤ) l ω
  have hind_ctx : ∀ l : ℕ, ctx l ⟂ᵢ[P] ev (2 * (l : ℤ) + 1) := fun l ↦ hcut (2 * (l : ℤ) + 1)
    (fun r ↦ (fun j : Fin l ↦ r ⟨2 * idx l j.1, by dsimp [idx]; omega⟩ +
        r ⟨2 * idx l j.1 + 1, by dsimp [idx]; omega⟩,
      fun j : Fin (l + 1) ↦ r ⟨2 * idx l j.1, by dsimp [idx]; omega⟩))
    (fun r ↦ r ⟨2 * (l : ℤ) + 1, mem_ofPred.2 le_rfl⟩) (by fun_prop) (by fun_prop)
  have hle_law : ∀ l : ℕ, ρl l ≤ (2 : ℝ≥0∞) • ((P.map (ctx l)).prod refY) :=
    fun l ↦ Measure.le_iff.2 fun s hs ↦ by
      have _ := hctx_pr l; let m : ℤ := 2 * (l : ℤ) + 1
      have hcw : P.map (fun ω ↦ (ctx l ω, ev m ω)) = (P.map (ctx l)).prod uH := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hctxm l).aemeasurable
          (measurable_pi_apply m).aemeasurable).1 (hind_ctx l), hP_eval]
      have hcu : ∀ᵐ c ∂P.map (ctx l), projX c ∈ box 0 (1 / 2) :=
        (ae_map_iff (hctxm l).aemeasurable ((hmb _ _).preimage (hm_projX l))).2
          (by simpa only [Function.comp_apply, projX, ctx, processBlock_last] using hP_ae (2 * ↑l))
      let addX : ((Fin l → Fin 1 → ℝ) × (Fin (l + 1) → Fin 1 → ℝ)) × (Fin 1 → ℝ) → _ :=
        fun q ↦ (q.1, projX q.1 + q.2)
      have hm_pair : Measurable addX := by unfold addX projX; fun_prop
      have hpair : (fun ω ↦ (ctx l ω, Y (l : ℤ) ω)) = addX ∘ fun ω ↦ (ctx l ω, ev m ω) :=
        funext fun ω ↦ Prod.ext rfl (congrArg (· + ev m ω) (processBlock_last X (l : ℤ) l ω).symm)
      rw [show ρl l = P.map fun ω ↦ (ctx l ω, Y (l : ℤ) ω) from rfl, hpair,
        ← Measure.map_map hm_pair ((hctxm l).prodMk (measurable_pi_apply m)), hcw, smul_apply,
        smul_eq_mul, Measure.map_apply hm_pair hs, Measure.prod_apply (hm_pair hs),
        Measure.prod_apply hs, ← lintegral_const_mul' 2 _ (by norm_num)]
      exact lintegral_mono_ae (hcu.mono fun c hc ↦ by
        have hsec := hshift_le (projX c) hc (Prod.mk c ⁻¹' s)
        rwa [Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs), smul_apply,
          smul_eq_mul] at hsec)
  have hY_ac : P.map (Y 0) ≪ volume := (Measure.absolutelyContinuous_of_le_smul <|
    Measure.le_iff.2 fun s hs ↦ by
      have _ := hctx_pr 0; have h := hle_law 0 (Prod.snd ⁻¹' s)
      rw [show ρl 0 = P.map fun ω ↦ (ctx 0 ω, Y ((0 : ℕ) : ℤ) ω) from rfl,
        Measure.map_apply ((hctxm 0).prodMk (hYm _)) (hs.preimage measurable_snd), smul_apply,
        Measure.prod_apply (hs.preimage measurable_snd),
        show (fun x ↦ refY (Prod.mk x ⁻¹' (Prod.snd ⁻¹' s))) = fun _ ↦ refY s from rfl,
        lintegral_const, measure_univ, mul_one] at h
      rw [Measure.map_apply (hYm 0) hs, smul_apply]; exact h).trans href_ac
  have hfin : ∀ l, treetKLTermYX X Y P refY l ≠ ⊤ := fun l ↦ by
    have _ := hctx_pr l; have _ := hj_pr l
    rw [treetKLTermYX_def]; exact klDiv_ne_top_of_le_two_smul (hle_law l)
  have hup : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 / 2 → 0 < uH (box a b) := fun {a b} ha hab hb ↦ by
    have hsub : box a b ⊆ box 0 (1 / 2) := fun _ h i hi ↦ Icc_subset_Icc ha hb (h i hi)
    rw [show uH (box a b) = (2 : ℝ≥0∞) * volume (box a b ∩ box 0 (1 / 2)) by
        simp only [uH, smul_apply, smul_eq_mul, Measure.restrict_apply (hmb _ _)],
      inter_eq_self_of_subset_left hsub, hv_box]
    exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  have hTE_pos : ∀ l, 0 < transferEntropyOrderReal X Y P l := fun l ↦ by
    have _ := hj_pr l; rw [transferEntropyOrderReal_def]
    refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top (hfin l)
      ((treetKLTermYX_eq_treetKLTermY_add_transferEntropyOrder (P := P) hXm hYm refY l) ▸
        le_add_self)); intro h0
    have hmi_eq : mutualInfo (ρl l) = 0 := by
      have hd := mutualInfo_eq_mutualInfo_map_projZY_add_condMutualInfoMeasure (ρl l)
      have hproj : (ρl l).map projZY =
          P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω) := by
        rw [show ρl l = P.map _ from rfl,
          Measure.map_map measurable_projZY ((hctxm l).prodMk (hYm _))]; rfl
      have hind_past : processPastWindow Y (l : ℤ) l ⟂ᵢ[P] Y (l : ℤ) := hcut (2 * (l : ℤ))
        (fun r (j : Fin l) ↦ r ⟨2 * idx l j.1, by dsimp [idx]; omega⟩ +
          r ⟨2 * idx l j.1 + 1, by dsimp [idx]; omega⟩)
        (fun r ↦ r ⟨2 * (l : ℤ), mem_ofPred.2 le_rfl⟩ +
          r ⟨2 * (l : ℤ) + 1, mem_ofPred.2 (by omega)⟩) (by fun_prop) (by fun_prop)
      rw [hproj, (mutualInfoRV_def _ _ _).symm.trans ((mutualInfoRV_eq_zero_iff_indepFun
        (hZm l).aemeasurable (hYm (l : ℤ)).aemeasurable).2 hind_past), zero_add,
        ← condMutualInfoRV_def] at hd; exact hd.trans h0
    have hind_XY : X (l : ℤ) ⟂ᵢ[P] Y (l : ℤ) := (hprojX_ctx l) ▸
      (((mutualInfoRV_eq_zero_iff_indepFun (hctxm l).aemeasurable (hYm (l : ℤ)).aemeasurable).1
        (by rwa [mutualInfoRV_def, ← jointLawZXY_def])).comp (hm_projX l) measurable_id)
    have hprob := indepFun_iff_measure_inter_preimage_eq_mul.1 hind_XY (box 0 (1 / 5))
      (box (4 / 5) 1) (hmb _ _) (hmb _ _)
    have hinter_zero : P (X (l : ℤ) ⁻¹' box 0 (1 / 5) ∩ Y (l : ℤ) ⁻¹' box (4 / 5) 1) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 (hP_ae (2 * (l : ℤ) + 1))); intro h2
      have hx := hω.1 0 (mem_univ 0); have hy := hω.2 0 (mem_univ 0)
      simp only [X, ev, Y, Pi.add_apply] at hx hy; linarith [hx.2, hy.1, (h2 0 (mem_univ 0)).2]
    have hPA_pos : 0 < P (X (l : ℤ) ⁻¹' box 0 (1 / 5)) := by
      rw [← Measure.map_apply (hXm _) (hmb _ _), hP_eval]
      exact hup le_rfl (by norm_num) (by norm_num)
    have hind_uw : X (l : ℤ) ⟂ᵢ[P] ev (2 * (l : ℤ) + 1) :=
      (hprojX_ctx l) ▸ ((hind_ctx l).comp (hm_projX l) measurable_id)
    have h5 : ∀ k, 0 < P (ev k ⁻¹' box (2 / 5) (1 / 2)) := fun k ↦ by
      rw [← Measure.map_apply (measurable_pi_apply k) (hmb _ _), hP_eval]
      exact hup (by norm_num) (by norm_num) le_rfl
    have hsub5 : X (l : ℤ) ⁻¹' box (2 / 5) (1 / 2) ∩
        ev (2 * (l : ℤ) + 1) ⁻¹' box (2 / 5) (1 / 2) ⊆ Y (l : ℤ) ⁻¹' box (4 / 5) 1 :=
      fun _ ⟨h1, h2⟩ ↦ hbox_add (by norm_num) (by norm_num) h1 h2
    have hPB_pos : 0 < P (Y (l : ℤ) ⁻¹' box (4 / 5) 1) := lt_of_lt_of_le
      (by rw [indepFun_iff_measure_inter_preimage_eq_mul.1 hind_uw _ _ (hmb _ _) (hmb _ _)]
          exact ENNReal.mul_pos (h5 _).ne' (h5 _).ne') (measure_mono hsub5)
    rw [hinter_zero] at hprob; exact (ENNReal.mul_pos hPA_pos.ne' hPB_pos.ne').ne hprob
  exact ⟨ℤ → Fin 1 → ℝ, inferInstance, T, P, refY, X, Y, box 0 1, box 0 1, inferInstance,
    inferInstance, hT_erg, hXm, hYm, hXshift, hYshift, hK, hK, hXsup, hYsup, hrefSup, hX_ac, hY_ac,
    href_ac, hfin, hTE_pos, fun l ↦ treet_strong_consistency_sieve refY hT_erg hYm hYshift hK hYsup
      hrefSup hXm hXshift hK hXsup (hfin l)⟩
end Papers.arxiv_2402_06919
