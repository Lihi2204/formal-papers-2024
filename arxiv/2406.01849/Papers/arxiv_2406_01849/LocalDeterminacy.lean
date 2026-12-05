module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TruncatedFirstMoment

import Papers.arxiv_2406_01849.Conditioning
import Papers.arxiv_2406_01849.DomainRigidity
import TauCeti.Probability.ConditionalProbability

/-!
# Local Truncated First-Moment Determinacy on Interval Supports

This module formalizes the Besicovitch constant-ratio Radon–Nikodym characterization on compact
real intervals (including boundary atoms), local scale-`ε` truncated first-moment determinacy on
order-connected topological supports in `ℝ` for both Borel probability measures and real random
variables, and the jump-atom non-isolated support witness (`arXiv:2406.01849`).

## Main declarations

* `rnDeriv_ae_eq_const_on_Icc_of_measureReal_div_eq`,
  `measureReal_eq_mul_of_measureReal_Icc_div_eq`.
* `measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_le_eq`,
  `eq_of_condSetMean_Icc_le_eq`,
  `eq_of_condSetMean_Icc_le_eq_of_ordConnected`.
* `measure_preimage_Icc_ne_zero_iff_and_map_eq_of_condExp_Icc_le_eq`,
  `map_eq_of_condExp_Icc_le_eq`,
  `map_eq_of_condExp_Icc_le_eq_of_ordConnected`,
  `accPt_half_support_mixedAtomUniformMeasure`,
  `exists_jumpMeasure_localDeterminacy_witness`.

## Source correspondence

* `arXiv:2406.01849`: Section 5 Part B (Lemma 6 and Remark 3).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### 1. Besicovitch Constant-Ratio Radon–Nikodym Lemma on Closed Intervals -/

private lemma measureReal_pos_of_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {A : Set ℝ}
    (hpos : μ A ≠ 0) : 0 < μ.real A := by
  rw [measureReal_def]; exact ENNReal.toReal_pos hpos (measure_ne_top μ A)

private lemma eq_of_measureReal_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set ℝ} (h : μ.real E = ν.real E) : μ E = ν E := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), ← ENNReal.ofReal_toReal (measure_ne_top ν E),
    ← measureReal_def, ← measureReal_def, h]

private lemma exists_div_nat_add_lt {L d : ℝ} (hd : 0 < d) (c : ℕ) (hc : 1 ≤ c) :
    ∃ n : ℕ, L / ((n : ℝ) + c) < d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (L / d)
  refine ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have h1 : L < (n : ℝ) * d := (div_lt_iff₀ hd).mp hn
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private lemma tendsto_measureReal_iInter {μ : Measure ℝ} [IsFiniteMeasure μ]
    (B : ℕ → Set ℝ) {S : Set ℝ} (hmeas : ∀ n, MeasurableSet (B n)) (hanti : Antitone B)
    (hinter : (⋂ n, B n) = S) :
    Tendsto (fun n ↦ μ.real (B n)) atTop (𝓝 (μ.real S)) := by
  simpa only [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top μ S)).comp
      (hinter ▸ tendsto_measure_iInter_atTop (fun n ↦ (hmeas n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ (B 0)⟩)

private lemma rnDeriv_ae_eq_const_on_Ioo {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s t r : ℝ} (hr : ∀ c d : ℝ, s ≤ c → c < d → d ≤ t → μ (Set.Icc c d) ≠ 0 →
      ν.real (Set.Icc c d) / μ.real (Set.Icc c d) = r) :
    ∀ᵐ x ∂(μ.restrict (Set.Ioo s t)), (ν.rnDeriv μ x).toReal = r := by
  have hbes := ae_tendsto_measureReal_Icc_div_rnDeriv ν μ
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hbes, Measure.support_mem_ae (μ := μ)] with x hx_lim hx_supp hx_mem
  have hδ₀ : 0 < min (x - s) (t - x) := lt_min (sub_pos.mpr hx_mem.1) (sub_pos.mpr hx_mem.2)
  have hev : (fun δ : ℝ ↦ ν.real (Set.Icc (x - δ) (x + δ)) / μ.real (Set.Icc (x - δ) (x + δ)))
      =ᶠ[𝓝[>] 0] fun _ ↦ r := by
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ ⟨hδ_pos, hδ_le⟩
    have hopen_pos : 0 < μ (Set.Ioo (x - δ) (x + δ)) :=
      (Measure.mem_support_iff_forall x).mp hx_supp _
        (isOpen_Ioo.mem_nhds ⟨sub_lt_self x hδ_pos, lt_add_of_pos_right x hδ_pos⟩)
    exact hr (x - δ) (x + δ) (by linarith [min_le_left (x - s) (t - x)]) (by linarith)
      (by linarith [min_le_right (x - s) (t - x)])
      (hopen_pos.trans_le (measure_mono Set.Ioo_subset_Icc_self)).ne'
  exact tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr' hev.symm)

private lemma rnDeriv_ae_eq_const_at_singleton_of_antitone {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) {z r : ℝ}
    (B : ℕ → Set ℝ) (hmeas : ∀ n, MeasurableSet (B n)) (hanti : Antitone B)
    (hinter : (⋂ n, B n) = {z}) (hrB : ∀ n, μ {z} ≠ 0 → ν.real (B n) = r * μ.real (B n)) :
    ∀ᵐ x ∂(μ.restrict {z}), (ν.rnDeriv μ x).toReal = r := by
  by_cases hμz : μ {z} = 0
  · simp [Measure.restrict_eq_zero.mpr hμz]
  · have hνz_lim : ν.real {z} = r * μ.real {z} :=
      tendsto_nhds_unique (tendsto_measureReal_iInter B hmeas hanti hinter)
        ((tendsto_const_nhds.mul (tendsto_measureReal_iInter B hmeas hanti hinter)).congr fun n ↦
          (hrB n hμz).symm)
    have hνz_int : ν.real {z} = (ν.rnDeriv μ z).toReal * μ.real {z} := by
      rw [← Measure.setIntegral_toReal_rnDeriv hνμ {z}, integral_singleton, smul_eq_mul, mul_comm]
    have hz_eq : (ν.rnDeriv μ z).toReal = r :=
      mul_right_cancel₀ (measureReal_pos_of_ne_zero hμz).ne' (hνz_int.symm.trans hνz_lim)
    exact ae_restrict_of_forall_mem (measurableSet_singleton z) fun x hx ↦ hx ▸ hz_eq

/-- If `μ` and `ν` are finite Borel measures on `ℝ` with `ν ≪ μ`, `s < t`, and
`ν.real [c, d] / μ.real [c, d] = r` on every non-degenerate subinterval `[c, d] ⊆ [s, t]` (`c < d`)
with `μ [c, d] ≠ 0`, then the real-valued Radon–Nikodym derivative `(ν.rnDeriv μ ·).toReal` equals
`r` `μ`-almost everywhere on `[s, t]`. -/
theorem rnDeriv_ae_eq_const_on_Icc_of_measureReal_div_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) {s t r : ℝ} (hst : s < t)
    (hr : ∀ c d : ℝ, s ≤ c → c < d → d ≤ t → μ (Set.Icc c d) ≠ 0 →
      ν.real (Set.Icc c d) / μ.real (Set.Icc c d) = r) :
    ∀ᵐ x ∂(μ.restrict (Set.Icc s t)), (ν.rnDeriv μ x).toReal = r := by
  have hlen : 0 < t - s := sub_pos.mpr hst
  have hpos_step : ∀ n : ℕ, 0 < (t - s) / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hstep_anti : ∀ {m n : ℕ}, m ≤ n → (t - s) / ((n : ℝ) + 1) ≤ (t - s) / ((m : ℝ) + 1) :=
    fun hmn ↦ div_le_div_of_nonneg_left hlen.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hstep_le : ∀ n : ℕ, (t - s) / ((n : ℝ) + 1) ≤ t - s := fun n ↦
    div_le_self hlen.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs_ae : ∀ᵐ x ∂(μ.restrict {s}), (ν.rnDeriv μ x).toReal = r := by
    let B (n : ℕ) : Set ℝ := Set.Icc s (s + (t - s) / ((n : ℝ) + 1))
    refine rnDeriv_ae_eq_const_at_singleton_of_antitone hνμ B (fun _ ↦ measurableSet_Icc)
      (fun m n hmn ↦ Set.Icc_subset_Icc_right (by linarith [hstep_anti hmn])) ?_ fun n hμs ↦ ?_
    · ext x; simp only [B, Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ le_antisymm ?_ (hx 0).1, fun hxs n ↦ ⟨hxs.ge, by linarith [hpos_step n]⟩⟩
      by_contra hgt
      obtain ⟨n, hn⟩ := exists_div_nat_add_lt (L := t - s) (sub_pos.mpr (not_le.mp hgt)) 1 le_rfl
      linarith [(hx n).2]
    · have hμB : μ (B n) ≠ 0 := fun h0 ↦ hμs (measure_mono_null (Set.singleton_subset_iff.mpr
        (⟨le_rfl, (lt_add_of_pos_right s (hpos_step n)).le⟩ : s ∈ B n)) h0)
      exact (div_eq_iff (measureReal_pos_of_ne_zero hμB).ne').mp
        (hr s _ le_rfl (lt_add_of_pos_right s (hpos_step n)) (by linarith [hstep_le n]) hμB)
  have ht_ae : ∀ᵐ x ∂(μ.restrict {t}), (ν.rnDeriv μ x).toReal = r := by
    let C (n : ℕ) : Set ℝ := Set.Icc (t - (t - s) / ((n : ℝ) + 1)) t
    refine rnDeriv_ae_eq_const_at_singleton_of_antitone hνμ C (fun _ ↦ measurableSet_Icc)
      (fun m n hmn ↦ Set.Icc_subset_Icc_left (by linarith [hstep_anti hmn])) ?_ fun n hμt ↦ ?_
    · ext x; simp only [C, Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ le_antisymm (hx 0).2 ?_, fun hxt n ↦ ⟨by linarith [hpos_step n], hxt.le⟩⟩
      by_contra hlt
      obtain ⟨n, hn⟩ := exists_div_nat_add_lt (L := t - s) (sub_pos.mpr (not_le.mp hlt)) 1 le_rfl
      linarith [(hx n).1]
    · have hμC : μ (C n) ≠ 0 := fun h0 ↦ hμt (measure_mono_null (Set.singleton_subset_iff.mpr
        (⟨(sub_lt_self t (hpos_step n)).le, le_rfl⟩ : t ∈ C n)) h0)
      exact (div_eq_iff (measureReal_pos_of_ne_zero hμC).ne').mp
        (hr _ t (by linarith [hstep_le n]) (sub_lt_self t (hpos_step n)) le_rfl hμC)
  have hdecomp : Set.Icc s t = ({s} ∪ Set.Ioo s t) ∪ {t} := by
    ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
    exact ⟨fun ⟨hsx, hxt⟩ ↦ hxt.eq_or_lt.elim Or.inr fun hlt ↦
      Or.inl (hsx.eq_or_lt.elim (Or.inl ∘ Eq.symm) fun hgt ↦ Or.inr ⟨hgt, hlt⟩),
      by
        rintro ((rfl | ⟨h1, h2⟩) | rfl)
        exacts [⟨le_rfl, hst.le⟩, ⟨h1.le, h2.le⟩, ⟨hst.le, le_rfl⟩]⟩
  rw [hdecomp, ae_restrict_union_eq, ae_restrict_union_eq, eventually_sup, eventually_sup]
  exact ⟨⟨hs_ae, rnDeriv_ae_eq_const_on_Ioo hr⟩, ht_ae⟩

/-- Under the hypotheses of `rnDeriv_ae_eq_const_on_Icc_of_measureReal_div_eq`, every measurable
subset `E ⊆ Set.Icc s t` satisfies `ν.real E = r * μ.real E`. -/
theorem measureReal_eq_mul_of_measureReal_Icc_div_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) {s t r : ℝ} (hst : s < t)
    (hr : ∀ c d : ℝ, s ≤ c → c < d → d ≤ t → μ (Set.Icc c d) ≠ 0 →
      ν.real (Set.Icc c d) / μ.real (Set.Icc c d) = r)
    {E : Set ℝ} (hEm : MeasurableSet E) (hEsub : E ⊆ Set.Icc s t) :
    ν.real E = r * μ.real E := by
  have hae := ae_restrict_of_ae_restrict_of_subset hEsub
    (rnDeriv_ae_eq_const_on_Icc_of_measureReal_div_eq hνμ hst hr)
  rw [← Measure.setIntegral_toReal_rnDeriv' hνμ hEm, integral_congr_ae hae, setIntegral_const,
    smul_eq_mul, mul_comm]

/-! ### 2. Local Scale-`ε` Truncated First-Moment Determinacy on Interval Supports -/

private lemma isProbabilityMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map Neg.neg) :=
  ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma neg_preimage_Icc (a b : ℝ) :
    (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc a b = Set.Icc (-b) (-a) := by ext x; simp [and_comm]

private lemma map_neg_Icc (μ : Measure ℝ) (a b : ℝ) :
    (μ.map Neg.neg) (Set.Icc a b) = μ (Set.Icc (-b) (-a)) := by
  rw [Measure.map_apply measurable_neg measurableSet_Icc, neg_preimage_Icc]

private lemma map_neg_singleton (μ : Measure ℝ) (z : ℝ) :
    (μ.map Neg.neg) {z} = μ {-z} := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' {z} = {-z} := by ext x; simp
  rw [Measure.map_apply measurable_neg (measurableSet_singleton z), hpre]

private lemma support_map_neg (μ : Measure ℝ) :
    (μ.map Neg.neg).support = (Neg.neg : ℝ → ℝ) ⁻¹' μ.support := by
  ext x; simp only [Measure.support_eq_forall_isOpen, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun hx u hxu hu ↦ ?_, fun hx u hxu hu ↦ ?_⟩
  · have hu' : IsOpen ((Neg.neg : ℝ → ℝ) ⁻¹' u) := hu.preimage continuous_neg
    have hpos := hx _ hxu hu'
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' ((Neg.neg : ℝ → ℝ) ⁻¹' u) = u := by ext y; simp
    rwa [Measure.map_apply measurable_neg hu'.measurableSet, hpre] at hpos
  · rw [Measure.map_apply measurable_neg hu.measurableSet]
    exact hx ((Neg.neg : ℝ → ℝ) ⁻¹' u) (by simpa using hxu) (hu.preimage continuous_neg)

private lemma ordConnected_preimage_neg {s : Set ℝ} (hs : OrdConnected s) :
    OrdConnected ((Neg.neg : ℝ → ℝ) ⁻¹' s) :=
  ⟨fun _ hx _ hz _ hw ↦ hs.out hz hx ⟨neg_le_neg hw.2, neg_le_neg hw.1⟩⟩

private lemma nontrivial_preimage_neg {s : Set ℝ} (hs : s.Nontrivial) :
    ((Neg.neg : ℝ → ℝ) ⁻¹' s).Nontrivial := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs
  exact ⟨-x, by simpa using hx, -y, by simpa using hy, mt neg_inj.mp hxy⟩

private lemma map_neg_hdom {μ ν : Measure ℝ} {ε : ℝ}
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0) :
    ∀ a b : ℝ, a < b → b - a ≤ ε →
      (ν.map Neg.neg) (Set.Icc a b) ≠ 0 → (μ.map Neg.neg) (Set.Icc a b) ≠ 0 := by
  intro c d hcd hdclen hpos
  rw [map_neg_Icc] at hpos ⊢; exact hdom (-d) (-c) (neg_lt_neg hcd) (by linarith) hpos

private lemma map_neg_hmean {μ ν : Measure ℝ} {ε : ℝ}
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) :
    ∀ a b : ℝ, a < b → b - a ≤ ε → (ν.map Neg.neg) (Set.Icc a b) ≠ 0 →
      condSetMean (ν.map Neg.neg) (Set.Icc a b) = condSetMean (μ.map Neg.neg) (Set.Icc a b) := by
  intro c d hcd hdclen hpos
  rw [map_neg_Icc] at hpos
  rw [condSetMean_map_neg ν measurableSet_Icc, condSetMean_map_neg μ measurableSet_Icc,
    neg_preimage_Icc, hmean (-d) (-c) (neg_lt_neg hcd) (by linarith) hpos]

private lemma support_subset_of_measure_Icc_le {μ ν : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0) :
    ν.support ⊆ μ.support := by
  intro z hz; rw [Metric.nhds_basis_closedBall.mem_measureSupport] at hz ⊢
  intro δ hδ
  set δ' : ℝ := min δ (ε / 2)
  have hν_pos : ν (Set.Icc (z - δ') (z + δ')) ≠ 0 := by
    rw [← Real.closedBall_eq_Icc]; exact (hz δ' (lt_min hδ (half_pos hε))).ne'
  have hμ_pos : μ (Set.Icc (z - δ') (z + δ')) ≠ 0 :=
    hdom (z - δ') (z + δ') (by linarith [lt_min hδ (half_pos hε)])
      (by linarith [min_le_right δ (ε / 2)]) hν_pos
  rw [Real.closedBall_eq_Icc, pos_iff_ne_zero]
  exact fun h0 ↦ hμ_pos (measure_mono_null
    (Set.Icc_subset_Icc (by linarith [min_le_left δ (ε / 2)])
      (by linarith [min_le_left δ (ε / 2)])) h0)

private lemma measure_Ioo_ne_zero_of_subset_support {μ : Measure ℝ} {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ μ.support) : μ (Set.Ioo a b) ≠ 0 := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  exact ((Measure.mem_support_iff_forall _).mp (hsub hmid) (Set.Ioo a b)
    (isOpen_Ioo.mem_nhds hmid)).ne'

private lemma condSetMean_singleton {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ}
    (hpos : μ {a} ≠ 0) : condSetMean μ {a} = a := by
  rw [condSetMean_eq_div_measureReal, integral_singleton, smul_eq_mul,
    mul_div_cancel_left₀ _ (measureReal_pos_of_ne_zero hpos).ne']

private lemma lt_condSetMean_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) (hpos : μ (Set.Ioc a b) ≠ 0) : a < condSetMean μ (Set.Ioc a b) := by
  let κ : Measure ℝ := μ.restrict (Set.Ioc a b)
  have hκ_Ioc : κ (Set.Ioc a b) ≠ 0 := by rwa [Measure.restrict_apply_self]
  have hκ_Icc : κ (Set.Icc a b) ≠ 0 := fun h0 ↦
    hκ_Ioc (measure_mono_null Set.Ioc_subset_Icc_self h0)
  have hκ_a : κ {a} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton a)]
    have hdisj : ({a} : Set ℝ) ∩ Set.Ioc a b = ∅ := by ext x; simp
    rw [hdisj, measure_empty]
  have hmean_eq : condSetMean κ (Set.Icc a b) = condSetMean μ (Set.Ioc a b) := by
    have hrest : κ.restrict (Set.Ioc a b) = κ := by
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
    rw [condSetMean_congr_ae (Ioc_ae_eq_Icc' hκ_a).symm, condSetMean_def, condSetMean_def,
      ProbabilityTheory.cond, ProbabilityTheory.cond, hrest, Measure.restrict_apply_self]
  exact lt_of_le_of_ne (condSetMean_mem_Icc measurableSet_Ioc hpos Set.Ioc_subset_Icc_self).1
    (by rw [← hmean_eq]; exact Ne.symm (mt (condSetMean_Icc_eq_left_iff hab hκ_Icc).mp hκ_Ioc))

private lemma measure_singleton_eq_zero_iff_of_Ioo_subset_support {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε z η : ℝ}
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b))
    (hη_pos : 0 < η) (hη_le : η ≤ ε) (hsub : Set.Ioo z (z + η) ⊆ ν.support) :
    μ {z} = 0 ↔ ν {z} = 0 := by
  let B (n : ℕ) : Set ℝ := Set.Icc (z + η / ((n : ℝ) + 2)) (z + η)
  have hB_lt : ∀ n : ℕ, z + η / ((n : ℝ) + 2) < z + η := fun n ↦ by
    linarith [div_lt_self hη_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)]
  have hB_len : ∀ n : ℕ, (z + η) - (z + η / ((n : ℝ) + 2)) ≤ ε := fun n ↦ by
    linarith [show (0 : ℝ) ≤ η / ((n : ℝ) + 2) by positivity]
  have hB_ν : ∀ n : ℕ, ν (B n) ≠ 0 := fun n ↦ by
    have hIoo_sub : Set.Ioo (z + η / ((n : ℝ) + 2)) (z + η) ⊆ ν.support :=
      (Set.Ioo_subset_Ioo_left (le_add_of_nonneg_right (by positivity))).trans hsub
    exact fun h0 ↦ measure_Ioo_ne_zero_of_subset_support (hB_lt n) hIoo_sub
      (measure_mono_null Set.Ioo_subset_Icc_self h0)
  have hB_mono : Monotone B := fun m n hmn ↦ Set.Icc_subset_Icc_left (by gcongr)
  have hB_union : (⋃ n, B n) = Set.Ioc z (z + η) := by
    ext x; simp only [B, Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioc]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨by linarith [show (0 : ℝ) < η / ((n : ℝ) + 2) by positivity], hn.2⟩,
      fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_div_nat_add_lt (L := η) (sub_pos.mpr hx.1) 2 (by omega)
    exact ⟨n, by push_cast at hn; linarith, hx.2⟩
  have hν_Ioc : ν (Set.Ioc z (z + η)) ≠ 0 := fun h0 ↦
    hB_ν 0 (measure_mono_null (hB_union ▸ Set.subset_iUnion B 0) h0)
  have hμ_Ioc : μ (Set.Ioc z (z + η)) ≠ 0 := fun h0 ↦
    hdom _ _ (hB_lt 0) (hB_len 0) (hB_ν 0)
      (measure_mono_null (hB_union ▸ Set.subset_iUnion B 0) h0)
  have hm_Ioc : condSetMean ν (Set.Ioc z (z + η)) = condSetMean μ (Set.Ioc z (z + η)) :=
    tendsto_nhds_unique
      (tendsto_condSetMean_of_monotone (fun _ ↦ measurableSet_Icc) hB_mono hB_union
        (integrableOn_id_of_subset_Icc Set.Ioc_subset_Icc_self) hν_Ioc)
      ((tendsto_condSetMean_of_monotone (fun _ ↦ measurableSet_Icc) hB_mono hB_union
        (integrableOn_id_of_subset_Icc Set.Ioc_subset_Icc_self) hμ_Ioc).congr fun n ↦
          (hmean _ _ (hB_lt n) (hB_len n) (hB_ν n)).symm)
  have hm_Icc : condSetMean ν (Set.Icc z (z + η)) = condSetMean μ (Set.Icc z (z + η)) :=
    hmean z (z + η) (by linarith) (by linarith)
      (fun h0 ↦ hν_Ioc (measure_mono_null Set.Ioc_subset_Icc_self h0))
  have hchar : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], κ (Set.Ioc z (z + η)) ≠ 0 →
      (κ {z} = 0 ↔ condSetMean κ (Set.Icc z (z + η)) = condSetMean κ (Set.Ioc z (z + η))) := by
    intro κ _ hκ_Ioc
    have hunion : ({z} : Set ℝ) ∪ Set.Ioc z (z + η) = Set.Icc z (z + η) := by
      ext y; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨by rintro (rfl | ⟨h1, h2⟩); exacts [⟨le_rfl, by linarith⟩, ⟨h1.le, h2⟩],
        fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.elim (Or.inl ∘ Eq.symm) fun hlt ↦ Or.inr ⟨hlt, h2⟩⟩
    refine ⟨fun hκz ↦ condSetMean_congr_ae (Ioc_ae_eq_Icc' hκz).symm, fun heq ↦ ?_⟩
    by_contra hκz
    have hlt_z : condSetMean κ {z} < condSetMean κ (Set.Ioc z (z + η)) := by
      rw [condSetMean_singleton hκz]
      exact lt_condSetMean_Ioc (lt_add_of_pos_right z hη_pos) hκ_Ioc
    have hconv := (lt_condSetMean_union_and_condSetMean_union_lt (A := {z})
      measurableSet_Ioc (Set.disjoint_singleton_left.mpr fun h ↦ h.1.ne rfl)
      (integrableOn_id_of_subset_Icc (Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩))
      (integrableOn_id_of_subset_Icc Set.Ioc_subset_Icc_self) hκz hκ_Ioc hlt_z).2
    rw [hunion] at hconv; linarith
  rw [hchar μ hμ_Ioc, hchar ν hν_Ioc, hm_Icc, hm_Ioc]

private lemma false_of_measure_Icc_ne_zero_of_support_subset_Ici {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν_nt : (Measure.support ν).Nontrivial)
    (hμ_ord : OrdConnected (Measure.support μ)) (hν_ord : OrdConnected (Measure.support ν))
    {ε a b : ℝ} (hε : 0 < ε)
    (hdom : ∀ c d : ℝ, c < d → d - c ≤ ε → ν (Set.Icc c d) ≠ 0 → μ (Set.Icc c d) ≠ 0)
    (hmean : ∀ c d : ℝ, c < d → d - c ≤ ε → ν (Set.Icc c d) ≠ 0 →
      condSetMean ν (Set.Icc c d) = condSetMean μ (Set.Icc c d))
    (hab : a < b) (hμ_ab : μ (Set.Icc a b) ≠ 0) (hν_ab : ν (Set.Icc a b) = 0)
    (hν_sub : ν.support ⊆ Set.Ici b) : False := by
  have hsupp_sub : ν.support ⊆ μ.support := support_subset_of_measure_Icc_le hε hdom
  have hν_ne : ν.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hν_bdd : BddBelow ν.support := ⟨b, fun _ hx ↦ hν_sub hx⟩
  set x₀ : ℝ := sInf ν.support
  have hbx₀ : b ≤ x₀ := le_csInf hν_ne fun _ hx ↦ hν_sub hx
  have hx₀_mem : x₀ ∈ ν.support := Measure.isClosed_support.csInf_mem hν_ne hν_bdd
  have hν_Iio : ν (Set.Iio x₀) = 0 := by
    have hsub_compl : Set.Iio x₀ ⊆ ν.supportᶜ := fun y (hy : y < x₀) hz ↦
      hy.not_ge (csInf_le hν_bdd hz)
    exact measure_mono_null hsub_compl Measure.measure_compl_support
  obtain ⟨x₁, hx₁_ν, hx₁_ne⟩ := hν_nt.exists_ne x₀
  have hx₀_lt_x₁ : x₀ < x₁ := lt_of_le_of_ne (csInf_le hν_bdd hx₁_ν) hx₁_ne.symm
  set η : ℝ := min (ε / 2) (x₁ - x₀)
  have hη_pos : 0 < η := lt_min (half_pos hε) (sub_pos.mpr hx₀_lt_x₁)
  have hη_le_half : η ≤ ε / 2 := min_le_left _ _
  have hIoo_ν : Set.Ioo x₀ (x₀ + η) ⊆ ν.support :=
    (Set.Ioo_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (by linarith [min_le_right (ε / 2) (x₁ - x₀)]))).trans
      (hν_ord.out hx₀_mem hx₁_ν)
  have hν_Ioo : ν (Set.Ioo x₀ (x₀ + η)) ≠ 0 :=
    measure_Ioo_ne_zero_of_subset_support (lt_add_of_pos_right x₀ hη_pos) hIoo_ν
  have hμ_Ioo : μ (Set.Ioo x₀ (x₀ + η)) ≠ 0 :=
    measure_Ioo_ne_zero_of_subset_support (lt_add_of_pos_right x₀ hη_pos) (hIoo_ν.trans hsupp_sub)
  have hν_right : ν (Set.Icc x₀ (x₀ + η)) ≠ 0 := fun h0 ↦
    hν_Ioo (measure_mono_null Set.Ioo_subset_Icc_self h0)
  have hμ_right : μ (Set.Icc x₀ (x₀ + η)) ≠ 0 := fun h0 ↦
    hμ_Ioo (measure_mono_null Set.Ioo_subset_Icc_self h0)
  have hμ_Ioc : μ (Set.Ioc x₀ (x₀ + η)) ≠ 0 := fun h0 ↦
    hμ_Ioo (measure_mono_null Set.Ioo_subset_Ioc_self h0)
  by_cases hμ_left : μ (Set.Ico (x₀ - η) x₀) ≠ 0
  · have hunion : Set.Ico (x₀ - η) x₀ ∪ Set.Icc x₀ (x₀ + η) = Set.Icc (x₀ - η) (x₀ + η) :=
      Set.Ico_union_Icc_eq_Icc (by linarith) (by linarith)
    have hae_ν : Set.Icc (x₀ - η) (x₀ + η) =ᵐ[ν] Set.Icc x₀ (x₀ + η) :=
      hunion ▸ union_ae_eq_right_of_ae_eq_empty
        (ae_eq_empty.mpr (measure_mono_null (fun _ hx ↦ hx.2) hν_Iio))
    have hm_ν_eq := condSetMean_congr_ae hae_ν
    have hν_symm : ν (Set.Icc (x₀ - η) (x₀ + η)) ≠ 0 := by rwa [measure_congr hae_ν]
    have hm_left_le : condSetMean μ (Set.Ico (x₀ - η) x₀) ≤ x₀ :=
      (condSetMean_mem_Icc measurableSet_Ico hμ_left Set.Ico_subset_Icc_self).2
    have hm_right_gt : x₀ < condSetMean μ (Set.Icc x₀ (x₀ + η)) :=
      lt_of_le_of_ne (condSetMean_mem_Icc measurableSet_Icc hμ_right Subset.rfl).1
        (Ne.symm (mt (condSetMean_Icc_eq_left_iff (lt_add_of_pos_right x₀ hη_pos) hμ_right).mp
          hμ_Ioc))
    have hconv := (lt_condSetMean_union_and_condSetMean_union_lt (A := Set.Ico (x₀ - η) x₀)
      measurableSet_Icc (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.2.not_ge h2.1)
      (integrableOn_id_of_subset_Icc Set.Ico_subset_Icc_self)
      (integrableOn_id_of_subset_Icc Subset.rfl) hμ_left hμ_right
      (hm_left_le.trans_lt hm_right_gt)).2
    rw [hunion] at hconv
    linarith [hmean x₀ (x₀ + η) (by linarith) (by linarith) hν_right,
      hmean (x₀ - η) (x₀ + η) (by linarith) (by linarith) hν_symm]
  · push Not at hμ_left
    have hμ_supp_Ici : μ.support ⊆ Set.Ici x₀ := by
      intro z hz; by_contra hzx₀
      let w : ℝ := max z (x₀ - η / 2)
      have hw_Ioo : w ∈ Set.Ioo (x₀ - η) x₀ :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (not_le.mp hzx₀) (by linarith)⟩
      exact Measure.subset_compl_support_of_isOpen isOpen_Ioo
        (measure_mono_null Set.Ioo_subset_Ico_self hμ_left) hw_Ioo
        (hμ_ord.out hz (hsupp_sub hx₁_ν) ⟨le_max_left _ _, hw_Ioo.2.le.trans hx₀_lt_x₁.le⟩)
    have hμ_Iio : μ (Set.Iio x₀) = 0 := by
      have hsub_compl : Set.Iio x₀ ⊆ μ.supportᶜ := fun y (hy : y < x₀) hz ↦
        hy.not_ge (hμ_supp_Ici hz)
      exact measure_mono_null hsub_compl Measure.measure_compl_support
    have hbx₀_eq : b = x₀ := by
      by_contra hne
      exact hμ_ab (measure_mono_null (fun _ hx ↦ hx.2.trans_lt (lt_of_le_of_ne hbx₀ hne)) hμ_Iio)
    rw [hbx₀_eq] at hab hμ_ab hν_ab
    have hμ_x₀ : μ {x₀} ≠ 0 := fun h0 ↦ hμ_ab <| by
      rw [← Set.Ico_union_right hab.le]
      exact measure_union_null (measure_mono_null (fun _ hx ↦ hx.2) hμ_Iio) h0
    have hν_x₀ : ν {x₀} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (⟨hab.le, le_rfl⟩ : x₀ ∈ Set.Icc a x₀)) hν_ab
    exact hμ_x₀ ((measure_singleton_eq_zero_iff_of_Ioo_subset_support hdom hmean hη_pos
      (by linarith) hIoo_ν).mpr hν_x₀)

private lemma measure_Icc_ne_zero_iff_of_condSetMean_Icc_le_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν_nt : (Measure.support ν).Nontrivial)
    (hμ_ord : OrdConnected (Measure.support μ)) (hν_ord : OrdConnected (Measure.support ν))
    {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) :
    ∀ a b : ℝ, a < b → b - a ≤ ε → (μ (Set.Icc a b) ≠ 0 ↔ ν (Set.Icc a b) ≠ 0) := by
  intro a b hab hlen; refine ⟨fun hμ_ab ↦ ?_, hdom a b hab hlen⟩
  by_contra hν_ab
  have hdisj : Set.Ioo a b ⊆ ν.supportᶜ := Measure.subset_compl_support_of_isOpen isOpen_Ioo
    (measure_mono_null Set.Ioo_subset_Icc_self hν_ab)
  by_cases hall_ge : ∀ z ∈ ν.support, b ≤ z
  · exact false_of_measure_Icc_ne_zero_of_support_subset_Ici hν_nt hμ_ord hν_ord hε hdom hmean
      hab hμ_ab hν_ab hall_ge
  · push Not at hall_ge; obtain ⟨w, hw_supp, hwb⟩ := hall_ge
    have hwa : w ≤ a := by by_contra haw; exact hdisj ⟨not_le.mp haw, hwb⟩ hw_supp
    have hν_Iic : ν.support ⊆ Set.Iic a := fun z hz ↦ by
      by_contra hza
      have hbz : b ≤ z := by by_contra hzb; exact hdisj ⟨not_le.mp hza, not_le.mp hzb⟩ hz
      have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      exact hdisj hmid (hν_ord.out hw_supp hz ⟨hwa.trans hmid.1.le, hmid.2.le.trans hbz⟩)
    let _ : IsProbabilityMeasure (μ.map Neg.neg) := isProbabilityMeasure_map_neg μ
    let _ : IsProbabilityMeasure (ν.map Neg.neg) := isProbabilityMeasure_map_neg ν
    exact false_of_measure_Icc_ne_zero_of_support_subset_Ici (μ := μ.map Neg.neg)
      (ν := ν.map Neg.neg) (by rw [support_map_neg]; exact nontrivial_preimage_neg hν_nt)
      (by rw [support_map_neg]; exact ordConnected_preimage_neg hμ_ord)
      (by rw [support_map_neg]; exact ordConnected_preimage_neg hν_ord)
      hε (map_neg_hdom hdom) (map_neg_hmean hmean) (neg_lt_neg hab)
      (by rwa [map_neg_Icc, neg_neg, neg_neg]) (by rwa [map_neg_Icc, neg_neg, neg_neg])
      fun z hz ↦ by rw [support_map_neg, Set.mem_preimage] at hz; exact neg_le.mp (hν_Iic hz)

private lemma measure_singleton_ne_zero_of_lt_mem_support {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν_ord : OrdConnected (Measure.support ν))
    {ε z x₁ : ℝ} (hε : 0 < ε) (hz_ν : z ∈ ν.support) (hx₁_ν : x₁ ∈ ν.support) (hzx₁ : z < x₁)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b))
    (hνz : ν {z} ≠ 0) : μ {z} ≠ 0 := by
  have hIoo_ν : Set.Ioo z (z + min ε (x₁ - z)) ⊆ ν.support :=
    (Set.Ioo_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (by linarith [min_le_right ε (x₁ - z)]))).trans
      (hν_ord.out hz_ν hx₁_ν)
  exact mt (measure_singleton_eq_zero_iff_of_Ioo_subset_support hdom hmean
    (lt_min hε (sub_pos.mpr hzx₁)) (min_le_left _ _) hIoo_ν).mp hνz

private lemma measure_singleton_ne_zero_of_condSetMean_Icc_le_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nt : (Measure.support μ).Nontrivial) (hν_ord : OrdConnected (Measure.support ν))
    (hsupp_eq : μ.support = ν.support) {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) :
    ∀ z : ℝ, ν {z} ≠ 0 → μ {z} ≠ 0 := by
  intro z hνz
  have hz_ν : z ∈ ν.support := (Measure.mem_support_iff_forall z).mpr fun U hU ↦
    pos_iff_ne_zero.mpr fun h0 ↦
      hνz (measure_mono_null (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)) h0)
  obtain ⟨x₁, hx₁_μ, hx₁_ne⟩ := hμ_nt.exists_ne z
  have hx₁_ν : x₁ ∈ ν.support := hsupp_eq ▸ hx₁_μ
  rcases hx₁_ne.symm.lt_or_gt with hzx₁ | hx₁z
  · exact measure_singleton_ne_zero_of_lt_mem_support hν_ord hε hz_ν hx₁_ν hzx₁ hdom hmean hνz
  · let _ : IsProbabilityMeasure (μ.map Neg.neg) := isProbabilityMeasure_map_neg μ
    let _ : IsProbabilityMeasure (ν.map Neg.neg) := isProbabilityMeasure_map_neg ν
    have hneg := measure_singleton_ne_zero_of_lt_mem_support (μ := μ.map Neg.neg)
      (ν := ν.map Neg.neg) (by rw [support_map_neg]; exact ordConnected_preimage_neg hν_ord) hε
      (by rw [support_map_neg]; simpa using hz_ν) (by rw [support_map_neg]; simpa using hx₁_ν)
      (neg_lt_neg hx₁z) (map_neg_hdom hdom) (map_neg_hmean hmean)
      (by rwa [map_neg_singleton, neg_neg])
    rwa [map_neg_singleton, neg_neg] at hneg

private lemma cond_Icc_eq_of_condSetMean_Icc_le_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (hdom_iff : ∀ a b : ℝ, a < b → b - a ≤ ε → (μ (Set.Icc a b) ≠ 0 ↔ ν (Set.Icc a b) ≠ 0))
    (hatom : ∀ z : ℝ, ν {z} ≠ 0 → μ {z} ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b))
    {s t : ℝ} (hst : s < t) (hlen : t - s ≤ ε) (hμ_st : μ (Set.Icc s t) ≠ 0) :
    μ[|Set.Icc s t] = ν[|Set.Icc s t] := by
  let _ : IsProbabilityMeasure (μ[|Set.Icc s t]) := cond_isProbabilityMeasure hμ_st
  let _ : IsProbabilityMeasure (ν[|Set.Icc s t]) :=
    cond_isProbabilityMeasure ((hdom_iff s t hst hlen).mp hμ_st)
  have hinter_eq : ∀ c d : ℝ, Set.Icc s t ∩ Set.Icc c d = Set.Icc (max s c) (min t d) := by
    intro c d; ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]; tauto
  have hle_of_pos : ∀ c d : ℝ, ν (Set.Icc (max s c) (min t d)) ≠ 0 → max s c ≤ min t d := by
    intro c d hne; by_contra hgt; rw [Set.Icc_eq_empty hgt, measure_empty] at hne; exact hne rfl
  refine eq_of_condSetMean_Icc_eq (fun c d _ ht_pos ↦ ?_) (fun c d _ ht_pos ↦ ?_)
  · rw [cond_apply measurableSet_Icc, hinter_eq] at ht_pos ⊢
    have hν_inter : ν (Set.Icc (max s c) (min t d)) ≠ 0 := right_ne_zero_of_mul ht_pos
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)) ?_
    rcases (hle_of_pos c d hν_inter).eq_or_lt with heq | hlt
    · rw [heq, Set.Icc_self] at hν_inter ⊢; exact hatom _ hν_inter
    · exact (hdom_iff _ _ hlt (sub_le_sub (min_le_left t d) (le_max_left s c) |>.trans hlen)).mpr
        hν_inter
  · rw [cond_apply measurableSet_Icc, hinter_eq] at ht_pos
    have hν_inter : ν (Set.Icc (max s c) (min t d)) ≠ 0 := right_ne_zero_of_mul ht_pos
    rw [condSetMean_def, condSetMean_def,
      cond_cond_eq_cond_inter measurableSet_Icc measurableSet_Icc ν,
      cond_cond_eq_cond_inter measurableSet_Icc measurableSet_Icc μ,
      hinter_eq, ← condSetMean_def, ← condSetMean_def]
    rcases (hle_of_pos c d hν_inter).eq_or_lt with heq | hlt
    · rw [heq, Set.Icc_self] at hν_inter ⊢
      rw [condSetMean_singleton hν_inter, condSetMean_singleton (hatom _ hν_inter)]
    · exact hmean _ _ hlt (sub_le_sub (min_le_left t d) (le_max_left s c) |>.trans hlen) hν_inter

private lemma measure_Icc_ne_zero_of_ordConnected_support {μ : Measure ℝ}
    (hord : OrdConnected μ.support) {c d : ℝ} (hcd : c < d) {S T : Set ℝ}
    (hS : S ⊆ Set.Iic d) (hT : T ⊆ Set.Ici c) (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) :
    μ (Set.Icc c d) ≠ 0 := by
  intro h0
  have hS_diff : 0 < μ (S \ Set.Icc c d) := pos_iff_ne_zero.mpr fun hd0 ↦
    hμS (measure_mono_null (Set.subset_sdiff_union S (Set.Icc c d)) (measure_union_null hd0 h0))
  have hT_diff : 0 < μ (T \ Set.Icc c d) := pos_iff_ne_zero.mpr fun hd0 ↦
    hμT (measure_mono_null (Set.subset_sdiff_union T (Set.Icc c d)) (measure_union_null hd0 h0))
  obtain ⟨u, ⟨huS, hu_not⟩, hu_supp⟩ := Measure.nonempty_inter_support_of_pos hS_diff
  obtain ⟨v, ⟨hvT, hv_not⟩, hv_supp⟩ := Measure.nonempty_inter_support_of_pos hT_diff
  have huc : u < c := by by_contra hcu; exact hu_not ⟨not_lt.mp hcu, hS huS⟩
  have hdv : d < v := by by_contra hvd; exact hv_not ⟨hT hvT, not_lt.mp hvd⟩
  have hmid : (c + d) / 2 ∈ Set.Ioo c d := ⟨by linarith, by linarith⟩
  exact Measure.subset_compl_support_of_isOpen isOpen_Ioo
    (measure_mono_null Set.Ioo_subset_Icc_self h0) hmid
    (hord.out hu_supp hv_supp ⟨(huc.trans hmid.1).le, (hmid.2.trans hdv).le⟩)

/-- If `μ` and `ν` are Borel probability measures on `ℝ` with non-degenerate order-connected
topological supports, `0 < ε`, and for every compact interval `[a, b]` of length `0 < b - a ≤ ε`
with `ν [a, b] ≠ 0` one has `μ [a, b] ≠ 0` and `condSetMean ν [a, b] = condSetMean μ [a, b]`, then
the local positive-interval domains coincide (`μ [a, b] ≠ 0 ↔ ν [a, b] ≠ 0` whenever
`0 < b - a ≤ ε`) and `μ = ν`. -/
theorem measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_le_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nt : (Measure.support μ).Nontrivial) (hν_nt : (Measure.support ν).Nontrivial)
    (hμ_ord : OrdConnected (Measure.support μ)) (hν_ord : OrdConnected (Measure.support ν))
    {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) :
    (∀ a b : ℝ, a < b → b - a ≤ ε → (μ (Set.Icc a b) ≠ 0 ↔ ν (Set.Icc a b) ≠ 0)) ∧ μ = ν := by
  have hdom_iff : ∀ a b : ℝ, a < b → b - a ≤ ε → (μ (Set.Icc a b) ≠ 0 ↔ ν (Set.Icc a b) ≠ 0) :=
    measure_Icc_ne_zero_iff_of_condSetMean_Icc_le_eq hν_nt hμ_ord hν_ord hε hdom hmean
  refine ⟨hdom_iff, ?_⟩
  have hsupp_eq : μ.support = ν.support := Subset.antisymm
    (support_subset_of_measure_Icc_le hε fun a b hab hlen hμ_pos ↦
      (hdom_iff a b hab hlen).mp hμ_pos)
    (support_subset_of_measure_Icc_le hε hdom)
  have hatom : ∀ z : ℝ, ν {z} ≠ 0 → μ {z} ≠ 0 :=
    measure_singleton_ne_zero_of_condSetMean_Icc_le_eq hμ_nt hν_ord hsupp_eq hε hdom hmean
  let A (k : ℤ) : Set ℝ := Set.Icc (((k : ℝ) - 1) * (ε / 2)) (((k : ℝ) + 1) * (ε / 2))
  have hA_lt : ∀ k : ℤ, ((k : ℝ) - 1) * (ε / 2) < ((k : ℝ) + 1) * (ε / 2) := fun _ ↦ by linarith
  have hA_len : ∀ k : ℤ, ((k : ℝ) + 1) * (ε / 2) - ((k : ℝ) - 1) * (ε / 2) ≤ ε := fun _ ↦ by
    linarith
  have hA_cover : (⋃ k : ℤ, A k) = Set.univ := by
    ext x; simp only [A, Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    refine ⟨⌊x / (ε / 2)⌋, ?_, ((div_lt_iff₀ (half_pos hε)).mp (Int.lt_floor_add_one _)).le⟩
    linarith [(le_div_iff₀ (half_pos hε)).mp (Int.floor_le (x / (ε / 2)))]
  let I : Set ℤ := {k : ℤ | μ (A k) ≠ 0}
  let r (k : ℤ) : ℝ := ν.real (A k) / μ.real (A k)
  have hcond_A : ∀ k ∈ I, μ[|A k] = ν[|A k] := fun k hk ↦
    cond_Icc_eq_of_condSetMean_Icc_le_eq hdom_iff hatom hmean (hA_lt k) (hA_len k) hk
  have hscale : ∀ k ∈ I, ∀ E : Set ℝ, ν.real (A k ∩ E) = r k * μ.real (A k ∩ E) := by
    intro k hk E
    have hνk : ν (A k) ≠ 0 := (hdom_iff _ _ (hA_lt k) (hA_len k)).mp hk
    have hcr : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ],
        (κ[|A k]).real E = κ.real (A k ∩ E) / κ.real (A k) := fun κ _ ↦ by
      rw [measureReal_def, cond_apply measurableSet_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
    have heq : (ν[|A k]).real E = (μ[|A k]).real E := by rw [hcond_A k hk]
    rw [hcr ν, hcr μ, div_eq_div_iff (measureReal_pos_of_ne_zero hνk).ne'
      (measureReal_pos_of_ne_zero hk).ne'] at heq
    dsimp only [r]
    rw [div_mul_eq_mul_div, eq_div_iff (measureReal_pos_of_ne_zero hk).ne']
    linarith
  have hνμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun E _ hμE ↦ by
    have hEk : ∀ k : ℤ, ν (A k ∩ E) = 0 := fun k ↦ by
      by_cases hk : k ∈ I
      · have hce : (ν[|A k]) E = 0 := by
          rw [← hcond_A k hk, cond_apply measurableSet_Icc,
            measure_mono_null Set.inter_subset_right hμE, mul_zero]
        rw [cond_apply measurableSet_Icc, mul_eq_zero] at hce
        exact hce.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _))
      · have hνk : ν (A k) = 0 :=
          by_contra fun hνk ↦ hk ((hdom_iff _ _ (hA_lt k) (hA_len k)).mpr hνk)
        exact measure_mono_null Set.inter_subset_left hνk
    have hE_union : E = ⋃ k : ℤ, A k ∩ E := by rw [← Set.iUnion_inter, hA_cover, Set.univ_inter]
    exact hE_union ▸ measure_iUnion_null hEk
  have hr_ae : ∀ k ∈ I, ∀ᵐ x ∂(μ.restrict (A k)), (ν.rnDeriv μ x).toReal = r k := fun k hk ↦
    rnDeriv_ae_eq_const_on_Icc_of_measureReal_div_eq hνμ (hA_lt k) fun c d hsc _ hdt hμ_cd ↦ by
      have h := hscale k hk (Set.Icc c d)
      rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc hsc hdt)] at h
      exact (div_eq_iff (measureReal_pos_of_ne_zero hμ_cd).ne').mpr h
  have hI_ord : ∀ {k m l : ℤ}, k < m → m < l → k ∈ I → l ∈ I → m ∈ I := by
    intro k m l hkm hml hk hl
    have hk_le : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hkm
    have hm_le : (m : ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_iff.mpr hml
    refine measure_Icc_ne_zero_of_ordConnected_support hμ_ord (hA_lt m) ?_ ?_ hk hl
    · intro x hx; dsimp only [A] at hx; exact hx.2.trans (by nlinarith)
    · intro x hx; dsimp only [A] at hx
      exact (by nlinarith : ((m : ℝ) - 1) * (ε / 2) ≤ ((l : ℝ) - 1) * (ε / 2)).trans hx.1
  have hadj : ∀ {k : ℤ}, k ∈ I → k + 1 ∈ I → r k = r (k + 1) := by
    intro k hk hk1
    let B : Set ℝ := Set.Icc ((k : ℝ) * (ε / 2)) (((k : ℝ) + 1) * (ε / 2))
    have hμB : μ B ≠ 0 := by
      refine measure_Icc_ne_zero_of_ordConnected_support hμ_ord (by linarith) ?_ ?_ hk hk1
      · intro x hx; dsimp only [A] at hx; exact hx.2
      · intro x hx; dsimp only [A] at hx; push_cast at hx
        exact (by linarith : (k : ℝ) * (ε / 2) ≤ ((k : ℝ) + 1 - 1) * (ε / 2)).trans hx.1
    have h1 := hscale k hk B
    rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc_left (by linarith))] at h1
    have h2 := hscale (k + 1) hk1 B
    rw [Set.inter_eq_right.mpr
      (Set.Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith))] at h2
    exact mul_right_cancel₀ (measureReal_pos_of_ne_zero hμB).ne' (h1.symm.trans h2)
  have hr_step : ∀ (j : ℤ) (n : ℕ), j ∈ I → j + (n : ℤ) ∈ I → r (j + (n : ℤ)) = r j := by
    intro j n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hj hjn1
      have hjn : j + (n : ℤ) ∈ I := by
        rcases Nat.eq_zero_or_pos n with rfl | _
        · simpa using hj
        · exact hI_ord (by omega) (by omega) hj hjn1
      have hjn1' : (j + (n : ℤ)) + 1 ∈ I := by convert hjn1 using 1; omega
      have hrew : j + ((n + 1 : ℕ) : ℤ) = (j + (n : ℤ)) + 1 := by omega
      rw [hrew, (hadj hjn hjn1').symm, ih hj hjn]
  have hI_nonempty : I.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ k : ℤ, μ (A k) = 0 := fun k ↦
      by_contra fun hk ↦ Set.eq_empty_iff_forall_notMem.mp hemp k hk
    exact IsProbabilityMeasure.ne_zero μ
      (Measure.measure_univ_eq_zero.mp (hA_cover ▸ measure_iUnion_null hall0))
  obtain ⟨k₀, hk₀⟩ := hI_nonempty
  have hr_all : ∀ k ∈ I, r k = r k₀ := fun k hk ↦ by
    rcases le_total k₀ k with hle | hge
    · obtain ⟨n, rfl⟩ := Int.le.dest hle; exact hr_step k₀ n hk₀ hk
    · obtain ⟨n, rfl⟩ := Int.le.dest hge; exact (hr_step k n hk hk₀).symm
  have hae_univ : ∀ᵐ x ∂μ, (ν.rnDeriv μ x).toReal = r k₀ := by
    rw [ae_iff]
    let S : Set ℝ := {x : ℝ | ¬ (ν.rnDeriv μ x).toReal = r k₀}
    have hSk : ∀ k : ℤ, μ (S ∩ A k) = 0 := fun k ↦ by
      by_cases hk : k ∈ I
      · have hae_k : ∀ᵐ x ∂(μ.restrict (A k)), (ν.rnDeriv μ x).toReal = r k₀ :=
          hr_all k hk ▸ hr_ae k hk
        rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hae_k
      · exact measure_mono_null Set.inter_subset_right (not_not.mp hk)
    change μ S = 0
    have hS_union : S = ⋃ k : ℤ, S ∩ A k := by rw [← Set.inter_iUnion, hA_cover, Set.inter_univ]
    rw [hS_union]; exact measure_iUnion_null hSk
  have hrk₀_eq_one : r k₀ = 1 := by
    have hint := Measure.integral_toReal_rnDeriv hνμ
    rw [integral_congr_ae hae_univ, integral_const, smul_eq_mul, probReal_univ, probReal_univ,
      one_mul] at hint
    exact hint
  ext E _
  have hreal_eq : ν.real E = μ.real E := by
    rw [← Measure.setIntegral_toReal_rnDeriv hνμ E,
      integral_congr_ae (ae_restrict_of_ae (hrk₀_eq_one ▸ hae_univ)),
      setIntegral_const, smul_eq_mul, mul_one]
  exact (eq_of_measureReal_eq hreal_eq).symm

/-- Standalone measure-equality projection of local scale-`ε` truncated first-moment determinacy
on non-degenerate order-connected interval supports. -/
theorem eq_of_condSetMean_Icc_le_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nt : (Measure.support μ).Nontrivial) (hν_nt : (Measure.support ν).Nontrivial)
    (hμ_ord : OrdConnected (Measure.support μ)) (hν_ord : OrdConnected (Measure.support ν))
    {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) : μ = ν :=
  (measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_le_eq
    hμ_nt hν_nt hμ_ord hν_ord hε hdom hmean).2

private lemma eq_dirac_of_support_subset_singleton {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {c : ℝ} (hsub : κ.support ⊆ {c}) : κ = Measure.dirac c := by
  have hcompl0 : κ {c}ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support
  ext E hEm; rw [Measure.dirac_apply' c hEm]
  by_cases hc : c ∈ E
  · have hEc0 : κ Eᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hc)) hcompl0
    have hsum := prob_add_prob_compl (μ := κ) hEm
    rw [hEc0, add_zero] at hsum; rw [hsum, Set.indicator_of_mem hc, Pi.one_apply]
  · rw [Set.indicator_of_notMem hc]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hc) hcompl0

private lemma support_le_of_eq_dirac {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ord : OrdConnected (Measure.support μ)) {ε c : ℝ} (hε : 0 < ε)
    (hν_dirac : ν = Measure.dirac c) (hc_μ : c ∈ μ.support)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b))
    {z : ℝ} (hz : z ∈ μ.support) : z ≤ c := by
  by_contra hgt; have hcz : c < z := not_le.mp hgt
  have hν_pos : ν (Set.Icc c (c + ε)) ≠ 0 := by
    rw [hν_dirac, Measure.dirac_apply' c measurableSet_Icc,
      Set.indicator_of_mem (⟨le_rfl, (lt_add_of_pos_right c hε).le⟩ : c ∈ Set.Icc c (c + ε))]
    exact one_ne_zero
  have hν_Ioc0 : ν (Set.Ioc c (c + ε)) = 0 := by
    rw [hν_dirac, Measure.dirac_apply' c measurableSet_Ioc,
      Set.indicator_of_notMem (fun h ↦ h.1.ne rfl : c ∉ Set.Ioc c (c + ε))]
  have hm_μ : condSetMean μ (Set.Icc c (c + ε)) = c :=
    (hmean c (c + ε) (lt_add_of_pos_right c hε) (by linarith) hν_pos).symm.trans
      ((condSetMean_Icc_eq_left_iff (lt_add_of_pos_right c hε) hν_pos).mpr hν_Ioc0)
  have hμ_Ioc0 : μ (Set.Ioc c (c + ε)) = 0 :=
    (condSetMean_Icc_eq_left_iff (lt_add_of_pos_right c hε)
      (hdom c (c + ε) (lt_add_of_pos_right c hε) (by linarith) hν_pos)).mp hm_μ
  have hmin_gt : c < min z (c + ε) := lt_min hcz (lt_add_of_pos_right c hε)
  have hw_Ioo : (c + min z (c + ε)) / 2 ∈ Set.Ioo c (c + ε) :=
    ⟨by linarith, by linarith [min_le_right z (c + ε)]⟩
  exact Measure.subset_compl_support_of_isOpen isOpen_Ioo
    (measure_mono_null Set.Ioo_subset_Ioc_self hμ_Ioc0) hw_Ioo
    (hμ_ord.out hc_μ hz ⟨hw_Ioo.1.le, by linarith [min_le_left z (c + ε)]⟩)

/-- Local scale-`ε` truncated first-moment determinacy on arbitrary order-connected supports in `ℝ`
(including degenerate singleton supports as well as non-degenerate intervals). -/
theorem eq_of_condSetMean_Icc_le_eq_of_ordConnected {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_ord : OrdConnected (Measure.support μ)) (hν_ord : OrdConnected (Measure.support ν))
    {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 → μ (Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → ν (Set.Icc a b) ≠ 0 →
      condSetMean ν (Set.Icc a b) = condSetMean μ (Set.Icc a b)) : μ = ν := by
  have hsupp_sub : ν.support ⊆ μ.support := support_subset_of_measure_Icc_le hε hdom
  by_cases hν_nt : (Measure.support ν).Nontrivial
  · exact eq_of_condSetMean_Icc_le_eq (hν_nt.mono hsupp_sub) hν_nt hμ_ord hν_ord hε hdom hmean
  · obtain ⟨c, hc⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
    have hν_dirac : ν = Measure.dirac c := eq_dirac_of_support_subset_singleton fun x hx ↦
      Set.mem_singleton_iff.mpr ((Set.not_nontrivial_iff.mp hν_nt) hx hc)
    let _ : IsProbabilityMeasure (μ.map Neg.neg) := isProbabilityMeasure_map_neg μ
    let _ : IsProbabilityMeasure (ν.map Neg.neg) := isProbabilityMeasure_map_neg ν
    have hν_neg_dirac : ν.map Neg.neg = Measure.dirac (-c) := by
      rw [hν_dirac, Measure.map_dirac' measurable_neg]
    have hμ_sub : μ.support ⊆ {c} := fun z hz ↦ Set.mem_singleton_iff.mpr <| le_antisymm
      (support_le_of_eq_dirac hμ_ord hε hν_dirac (hsupp_sub hc) hdom hmean hz)
      (neg_le_neg_iff.mp (support_le_of_eq_dirac
        (by rw [support_map_neg]; exact ordConnected_preimage_neg hμ_ord) hε hν_neg_dirac
        (by rw [support_map_neg]; simpa using hsupp_sub hc)
        (map_neg_hdom hdom) (map_neg_hmean hmean)
        (by rw [support_map_neg]; simpa using hz)))
    rw [eq_dirac_of_support_subset_singleton hμ_sub, hν_dirac]

/-! ### 3. Local Scale-`ε` Truncated First-Moment Determinacy for Random Variables -/

section LocalRandomVariableDeterminacy

private lemma isProbabilityMeasure_map_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply hX .univ, Set.preimage_univ, measure_univ]⟩

/-- If real random variables `X₁` on `(Ω₁, P₁)` and `X₂` on `(Ω₂, P₂)` have non-degenerate
order-connected marginal supports, `0 < ε`, and every compact interval `[a, b]` of length
`0 < b - a ≤ ε` with `P₂ (X₂ ⁻¹' [a, b]) ≠ 0` satisfies `P₁ (X₁ ⁻¹' [a, b]) ≠ 0` and
`E[X₁ | X₁ ∈ [a, b]] = E[X₂ | X₂ ∈ [a, b]]`, then the local positive-probability interval domains
coincide and `P₁.map X₁ = P₂.map X₂`. -/
theorem measure_preimage_Icc_ne_zero_iff_and_map_eq_of_condExp_Icc_le_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hnt₁ : (Measure.support (P₁.map X₁)).Nontrivial)
    (hnt₂ : (Measure.support (P₂.map X₂)).Nontrivial)
    (hord₁ : OrdConnected (Measure.support (P₁.map X₁)))
    (hord₂ : OrdConnected (Measure.support (P₂.map X₂))) {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε →
      P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 → P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 →
      (P₁[|X₁ ⁻¹' Set.Icc a b])[X₁] = (P₂[|X₂ ⁻¹' Set.Icc a b])[X₂]) :
    (∀ a b : ℝ, a < b → b - a ≤ ε →
      (P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0 ↔ P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0)) ∧
      P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  obtain ⟨hiff, heq⟩ := measure_Icc_ne_zero_iff_and_eq_of_condSetMean_Icc_le_eq
    hnt₁ hnt₂ hord₁ hord₂ hε (fun a b hab hlen h₂ ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Icc] at h₂
      rw [Measure.map_apply hX₁ measurableSet_Icc]; exact hdom a b hab hlen h₂)
    (fun a b hab hlen h₂ ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Icc] at h₂
      rw [condSetMean_map P₂ hX₂ measurableSet_Icc, condSetMean_map P₁ hX₁ measurableSet_Icc]
      exact (hmean a b hab hlen h₂).symm)
  refine ⟨fun a b hab hlen ↦ ?_, heq⟩
  simpa only [Measure.map_apply hX₁ measurableSet_Icc,
    Measure.map_apply hX₂ measurableSet_Icc] using hiff a b hab hlen

/-- Distribution equality projection of local scale-`ε` truncated first-moment determinacy for real
random variables with non-degenerate order-connected supports. -/
theorem map_eq_of_condExp_Icc_le_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hnt₁ : (Measure.support (P₁.map X₁)).Nontrivial)
    (hnt₂ : (Measure.support (P₂.map X₂)).Nontrivial)
    (hord₁ : OrdConnected (Measure.support (P₁.map X₁)))
    (hord₂ : OrdConnected (Measure.support (P₂.map X₂))) {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε →
      P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 → P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 →
      (P₁[|X₁ ⁻¹' Set.Icc a b])[X₁] = (P₂[|X₂ ⁻¹' Set.Icc a b])[X₂]) : P₁.map X₁ = P₂.map X₂ :=
  (measure_preimage_Icc_ne_zero_iff_and_map_eq_of_condExp_Icc_le_eq
    hX₁ hX₂ hnt₁ hnt₂ hord₁ hord₂ hε hdom hmean).2

/-- Local scale-`ε` truncated first-moment determinacy for real random variables with arbitrary
(possibly degenerate singleton) order-connected supports. -/
theorem map_eq_of_condExp_Icc_le_eq_of_ordConnected
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hord₁ : OrdConnected (Measure.support (P₁.map X₁)))
    (hord₂ : OrdConnected (Measure.support (P₂.map X₂))) {ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ a b : ℝ, a < b → b - a ≤ ε →
      P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 → P₁ (X₁ ⁻¹' Set.Icc a b) ≠ 0)
    (hmean : ∀ a b : ℝ, a < b → b - a ≤ ε → P₂ (X₂ ⁻¹' Set.Icc a b) ≠ 0 →
      (P₁[|X₁ ⁻¹' Set.Icc a b])[X₁] = (P₂[|X₂ ⁻¹' Set.Icc a b])[X₂]) : P₁.map X₁ = P₂.map X₂ := by
  have : IsProbabilityMeasure (P₁.map X₁) := isProbabilityMeasure_map_of_measurable hX₁
  have : IsProbabilityMeasure (P₂.map X₂) := isProbabilityMeasure_map_of_measurable hX₂
  exact eq_of_condSetMean_Icc_le_eq_of_ordConnected hord₁ hord₂ hε
    (fun a b hab hlen h₂ ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Icc] at h₂
      rw [Measure.map_apply hX₁ measurableSet_Icc]; exact hdom a b hab hlen h₂)
    (fun a b hab hlen h₂ ↦ by
      rw [Measure.map_apply hX₂ measurableSet_Icc] at h₂
      rw [condSetMean_map P₂ hX₂ measurableSet_Icc, condSetMean_map P₁ hX₁ measurableSet_Icc]
      exact (hmean a b hab hlen h₂).symm)

/-- The atom `1 / 2` of `mixedAtomUniformMeasure` is an accumulation point (non-isolated point) of
its topological support `[0, 1]`. -/
theorem accPt_half_support_mixedAtomUniformMeasure :
    AccPt (1 / 2 : ℝ) (𝓟 (Measure.support mixedAtomUniformMeasure)) := by
  rw [support_mixedAtomUniformMeasure, accPt_iff_nhds]; intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let y : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
  have hstep : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
  have hy_ball : y ∈ Metric.ball (1 / 2 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, show y - 1 / 2 = min (δ / 2) (1 / 4) by dsimp [y]; ring,
      abs_of_pos hstep]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact ⟨y, ⟨hball hy_ball, ⟨by dsimp [y]; linarith,
    by dsimp [y]; linarith [min_le_right (δ / 2) (1 / 4)]⟩⟩, by dsimp [y]; linarith⟩

/-- A Borel probability measure on `ℝ` with a jump atom (`μ {x₀} ≠ 0`, `¬ NullSingletonClass μ`)
whose jump point is not an isolated point of `μ.support` (`AccPt x₀ (𝓟 μ.support)`) can still have
a non-degenerate order-connected topological support. -/
theorem exists_jumpMeasure_localDeterminacy_witness :
    ∃ (μ : Measure ℝ) (x₀ : ℝ), IsProbabilityMeasure μ ∧ μ {x₀} ≠ 0 ∧ ¬ NullSingletonClass μ ∧
      AccPt x₀ (𝓟 μ.support) ∧ μ.support.Nontrivial ∧ OrdConnected μ.support :=
  ⟨mixedAtomUniformMeasure, 1 / 2, inferInstance, mixedAtomUniformMeasure_singleton_half_ne_zero,
    not_nullSingletonClass_mixedAtomUniformMeasure, accPt_half_support_mixedAtomUniformMeasure,
    nontrivial_support_mixedAtomUniformMeasure, ordConnected_support_mixedAtomUniformMeasure⟩

end LocalRandomVariableDeterminacy

end Papers.arxiv_2406_01849
