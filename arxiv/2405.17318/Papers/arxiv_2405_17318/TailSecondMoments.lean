module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.EmpiricalTailProcess

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Basic

/-!
# Tail Second-Moment Integrability and Truncated Empirical Limits (Lemmas `l:alM` and `l:22`)

Formalizes Karamata tail second-moment integrability (`α > 2`), layer-cake representation, Lemma
`l:alM`, and Lemma `l:22` (equations `eq:2k` and `eq:2b`) of `arXiv:2405.17318` (under standard
Lean axioms).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2405_17318

private abbrev Ray : Type := Set.Ioi (0 : ℝ≥0∞)
private abbrev rayIci (t : ℝ) : Set Ray := {x : Ray | ENNReal.ofReal t ≤ x.1}
private abbrev rayIoi (t : ℝ) : Set Ray := {x : Ray | ENNReal.ofReal t < x.1}

/-! ### 6. Finite second moment and Lemma `l:alM` -/

private lemma sq_image_Ioi (a : ℝ) (ha : 0 ≤ a) :
    (fun u : ℝ ↦ u ^ 2) '' Set.Ioi a = Set.Ioi (a ^ 2) := by
  ext t; constructor
  · rintro ⟨u, hu, rfl⟩; exact pow_lt_pow_left₀ hu ha two_ne_zero
  · intro ht; exact ⟨√t, by rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) ht,
      Real.sq_sqrt ((sq_nonneg a).trans ht.le)⟩

private lemma karamata_tail_sq {μ : Measure ℝ} {α : ℝ} (hα : 2 < α)
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α)) :
    (∃ T > 0, IntegrableOn (fun u : ℝ ↦ 2 * u * survivalFun μ u) (Set.Ioi T) volume) ∧
      Tendsto (fun x : ℝ ↦ (∫ u in Set.Ioi x, u * survivalFun μ u) /
        (x ^ 2 * survivalFun μ x)) atTop (𝓝 ((α - 2)⁻¹)) := by
  let S : ℝ → ℝ := survivalFun μ; let L : ℝ → ℝ := fun u ↦ u ^ α * S u
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa [L, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hRV
  have hmeas : Measurable L := (measurable_id.pow_const α).mul (measurable_survivalFun μ)
  have hρ : 1 - α < -1 := by linarith
  have heq_fn : ∀ x : ℝ, 0 < x →
      Set.EqOn (fun u : ℝ ↦ u ^ (1 - α) * L u) (fun u : ℝ ↦ u * S u) (Set.Ioi x) :=
    fun x hx u hu ↦ by
      dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add (hx.trans hu),
        show 1 - α + α = (1 : ℝ) by ring, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hL.eventually_integrableOn_Ioi_rpow_mul hmeas hρ)
    refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    have hmul2 : IntegrableOn (fun u : ℝ ↦ 2 * (u ^ (1 - α) * L u)) (Set.Ioi (max T₀ 1)) volume :=
      (hT₀ (max T₀ 1) (le_max_left _ _)).const_mul 2
    exact hmul2.congr_fun (fun u hu ↦ by
      have h := heq_fn (max T₀ 1) (by positivity) hu
      dsimp only at h ⊢; rw [h]; ring) measurableSet_Ioi
  · have hmul := ((hL.isEquivalent_setIntegral_Ioi_rpow_mul hmeas
      hρ).isLittleO.tendsto_div_nhds_zero.add_const (1 : ℝ)).div_const (α - 2)
    rw [zero_add, one_div] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hSx : S x ≠ 0 := (survivalFun_pos_of_isRegularlyVarying hRV x).ne'
    have h_int : (∫ u in Set.Ioi x, u ^ (1 - α) * L u) = ∫ u in Set.Ioi x, u * S u :=
      setIntegral_congr_fun measurableSet_Ioi (heq_fn x hx)
    have h_den : x ^ (1 - α + 1) * L x / (-(1 - α) - 1) = x ^ 2 * S x / (α - 2) := by
      dsimp only [L]; rw [show 1 - α + 1 = 2 - α by ring, show -(1 - α) - 1 = α - 2 by ring,
        ← mul_assoc, ← Real.rpow_add hx, show 2 - α + α = (2 : ℝ) by ring, Real.rpow_two]
    dsimp only [Pi.sub_apply]; rw [h_int, h_den]
    have hne : x ^ 2 * S x / (α - 2) ≠ 0 := by positivity
    have hα2 : α - 2 ≠ 0 := by linarith
    have hsub : ((∫ u in Set.Ioi x, u * S u) - x ^ 2 * S x / (α - 2)) /
        (x ^ 2 * S x / (α - 2)) + 1 = (∫ u in Set.Ioi x, u * S u) / (x ^ 2 * S x / (α - 2)) := by
      field_simp [hne]; ring
    rw [hsub]; dsimp only [S]; field_simp [hα2, hSx]

section LemmaAlM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Finite second moment for regularly varying tail of index `-α` with `α > 2`**: `R₀ ^ 2`
is `P`-integrable. -/
theorem integrable_sq_of_regularlyVarying {R₀ : Ω → ℝ} (hR₀ : AEMeasurable R₀ P)
    (hR₀_nn : ∀ ω, 0 ≤ R₀ ω) {α : ℝ} (hα : 2 < α)
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α)) :
    Integrable (fun ω ↦ R₀ ω ^ 2) P := by
  have : IsProbabilityMeasure (P.map R₀) :=
    (Measure.isProbabilityMeasure_map_iff hR₀).mpr inferInstance
  obtain ⟨⟨T, hT, h_int_tail⟩, _⟩ := karamata_tail_sq hα hRV
  refine ⟨(hR₀.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)],
    lintegral_eq_lintegral_meas_lt P (ae_of_all P fun _ ↦ sq_nonneg _) (hR₀.pow_const 2)]
  have h1 : (∫⁻ t in Set.Ioc 0 (T ^ 2), P {ω | t < R₀ ω ^ 2}) < ⊤ :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_lt
      (by simp [Real.volume_Ioc])
  have h2 : (∫⁻ t in Set.Ioi (T ^ 2), P {ω | t < R₀ ω ^ 2}) < ⊤ := by
    rw [← sq_image_Ioi T hT.le, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy])]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_).trans_lt h_int_tail.2
    dsimp only; have hu_pos : 0 < u := hT.trans hu
    have hset : {ω | u ^ 2 < R₀ ω ^ 2} = {ω | u < R₀ ω} := by
      ext ω; dsimp only [mem_ofPred_eq]
      exact ⟨fun h ↦ by nlinarith [hR₀_nn ω], fun h ↦ pow_lt_pow_left₀ h hu_pos.le two_ne_zero⟩
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real,
      ← survivalFun_map_eq hR₀ u, abs_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (survivalFun_nonneg _ u))]
  exact ((lintegral_mono_set fun t ht ↦ if hle : t ≤ T ^ 2 then Or.inl ⟨ht, hle⟩ else
    Or.inr (not_le.mp hle)).trans (lintegral_union_le _ _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)

/-- **Layer-cake identity for truncated second moments**: for `a > 0`,
`E[R₀^2 1_{R₀ ≥ a}] = a^2 P(R₀ ≥ a) + 2 ∫_a^∞ u S_{R₀}(u) du`. -/
theorem integral_indicator_sq_Ici_eq_layercake {R₀ : Ω → ℝ} (hR₀ : AEMeasurable R₀ P)
    (hR₀_sq : Integrable (fun ω ↦ R₀ ω ^ 2) P) {a : ℝ} (ha : 0 < a) :
    ∫ ω, (Set.Ici a).indicator (fun r : ℝ ↦ r ^ 2) (R₀ ω) ∂P =
      a ^ 2 * P.real {ω | a ≤ R₀ ω} + 2 * ∫ u in Set.Ioi a, u * survivalFun (P.map R₀) u := by
  let Y : Ω → ℝ := fun ω ↦ (Set.Ici a).indicator (fun r : ℝ ↦ r ^ 2) (R₀ ω)
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ by
    dsimp only [Y]; by_cases h : a ≤ R₀ ω <;> simp [h, sq_nonneg]
  have hY_int : Integrable Y P := hR₀_sq.mono'
    (((measurable_id.pow_const 2).indicator measurableSet_Ici).comp_aemeasurable
      hR₀).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (hY_nn ω)]; dsimp only [Y]
        by_cases h : a ≤ R₀ ω <;> simp [h, sq_nonneg])
  have h_meas_int : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < Y ω}) (Set.Ioi 0) volume := by
    have hant : Antitone (fun t : ℝ ↦ P.real {ω | t < Y ω}) := fun s t hst ↦
      measureReal_mono (fun _ hx ↦ hst.trans_lt hx) (measure_ne_top P _)
    have hfin : (∫⁻ t in Set.Ioi (0 : ℝ), ‖P.real {ω | t < Y ω}‖ₑ) < ⊤ := by
      have heq : Set.EqOn (fun t : ℝ ↦ ‖P.real {ω | t < Y ω}‖ₑ)
          (fun t : ℝ ↦ P {ω | t < Y ω}) (Set.Ioi 0) := fun t _ ↦ by
        dsimp only; rw [← ofReal_norm, Real.norm_of_nonneg measureReal_nonneg,
          Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [setLIntegral_congr_fun measurableSet_Ioi heq, ← lintegral_eq_lintegral_meas_lt P
        (ae_of_all P hY_nn)
        (((measurable_id.pow_const 2).indicator measurableSet_Ici).comp_aemeasurable hR₀)]
      exact (lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (hY_nn ω)]).trans_lt hY_int.2
    exact ⟨hant.measurable.aestronglyMeasurable, hfin⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (a ^ 2)) (Set.Ioi (a ^ 2)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
  rw [show ∫ ω, (Set.Ici a).indicator (fun r : ℝ ↦ r ^ 2) (R₀ ω) ∂P = ∫ ω, Y ω ∂P from rfl,
    hY_int.integral_eq_integral_meas_lt (ae_of_all P hY_nn),
    (Set.Ioc_union_Ioi_eq_Ioi (sq_nonneg a)).symm, setIntegral_union hdisj measurableSet_Ioi
      (h_meas_int.mono_set Set.Ioc_subset_Ioi_self)
      (h_meas_int.mono_set (Set.Ioi_subset_Ioi (sq_nonneg a)))]
  congr 1
  · have hcongr : Set.EqOn (fun t : ℝ ↦ P.real {ω | t < Y ω})
        (fun _ ↦ P.real {ω | a ≤ R₀ ω}) (Set.Ioo 0 (a ^ 2)) := fun t ht ↦ by
      dsimp only; congr 1; ext ω; dsimp only [Y, mem_ofPred_eq]; constructor
      · intro hlt; by_contra hnot; rw [indicator_of_notMem hnot] at hlt; linarith [ht.1]
      · intro hge; rw [indicator_of_mem hge]; exact ht.2.trans_le (pow_le_pow_left₀ ha.le hge 2)
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (sq_nonneg a), smul_eq_mul]
  · rw [← sq_image_Ioi a ha.le, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_trans ha hu
    have hset : {ω | u ^ 2 < Y ω} = {ω | u < R₀ ω} := by
      ext ω; dsimp only [Y, mem_ofPred_eq]; constructor
      · intro hlt; by_cases hge : a ≤ R₀ ω
        · rw [indicator_of_mem hge] at hlt; nlinarith
        · rw [indicator_of_notMem hge] at hlt; linarith [sq_pos_of_pos hu_pos]
      · intro hlt; rw [indicator_of_mem (show a ≤ R₀ ω from ((Set.mem_Ioi.mp hu).trans hlt).le)]
        exact pow_lt_pow_left₀ hlt hu_pos.le two_ne_zero
    rw [hset, ← survivalFun_map_eq hR₀ u, abs_of_pos (by positivity), smul_eq_mul]; ring

/-- **Lemma `l:alM`, general normalizing sequence (`ecc.tex:1046-1051`)**: for `α > 2`, `M > 0`,
and `c m → +∞` with `(n m / k m) * S_R(c m) → 1`,
`(n m / k m) * E[(R₀ / c m)^2 1_{R₀ ≥ M c m}] → (α / (α - 2)) * M ^ (2 - α)`. -/
theorem tendsto_seq_mul_integral_sq_Ici_of_seq {R₀ : Ω → ℝ} (hR₀ : AEMeasurable R₀ P)
    (hR₀_nn : ∀ ω, 0 ≤ R₀ ω) {α : ℝ} (hα : 2 < α)
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m)
    {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m))
      atTop (𝓝 1))
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) *
        ∫ ω, (Set.Ici (M * c m)).indicator (fun r : ℝ ↦ (r / c m) ^ 2) (R₀ ω) ∂P)
      atTop (𝓝 ((α / (α - 2)) * M ^ (2 - α))) := by
  have : IsProbabilityMeasure (P.map R₀) :=
    (Measure.isProbabilityMeasure_map_iff hR₀).mpr inferInstance
  have hR₀_sq := integrable_sq_of_regularlyVarying hR₀ hR₀_nn hα hRV
  obtain ⟨_, hkar_ratio⟩ := karamata_tail_sq hα hRV
  have hlim_all :=
    ((tendsto_seq_mul_measureReal_Ici_mul hR₀ hRV
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hc_top hc_norm hM).const_mul (M ^ 2)).add
      (((tendsto_seq_mul_survivalFun_mul hRV hc_top hc_norm hM).mul
        (hkar_ratio.comp (hc_top.const_mul_atTop hM))).const_mul (2 * M ^ 2))
  have hlim_val : M ^ 2 * M ^ (-α) + 2 * M ^ 2 * (M ^ (-α) * (α - 2)⁻¹) =
      (α / (α - 2)) * M ^ (2 - α) := by
    have hpow : M ^ 2 * M ^ (-α) = M ^ (2 - α) := by
      rw [← Real.rpow_two M, ← Real.rpow_add hM]; ring_nf
    have hα2 : α - 2 ≠ 0 := by linarith
    calc M ^ 2 * M ^ (-α) + 2 * M ^ 2 * (M ^ (-α) * (α - 2)⁻¹)
        = (1 + 2 * (α - 2)⁻¹) * (M ^ 2 * M ^ (-α)) := by ring
      _ = (α / (α - 2)) * M ^ (2 - α) := by rw [hpow]; field_simp [hα2]; ring
  rw [hlim_val] at hlim_all; refine hlim_all.congr' ?_
  filter_upwards [hk1, hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m _ hcm
  have hind_eq : (fun ω ↦ (Set.Ici (M * c m)).indicator (fun r : ℝ ↦ (r / c m) ^ 2) (R₀ ω)) =
      fun ω ↦ (c m)⁻¹ ^ 2 * (Set.Ici (M * c m)).indicator (fun r : ℝ ↦ r ^ 2) (R₀ ω) := by
    ext ω; by_cases h : M * c m ≤ R₀ ω <;> simp [h, div_eq_inv_mul, mul_pow]
  rw [hind_eq, integral_const_mul,
    integral_indicator_sq_Ici_eq_layercake hR₀ hR₀_sq (mul_pos hM hcm)]
  have hS : survivalFun (P.map R₀) (M * c m) ≠ 0 :=
    (survivalFun_pos_of_isRegularlyVarying hRV (M * c m)).ne'
  dsimp only [Function.comp_apply]; have hcm_ne := hcm.ne'; have hM_ne := hM.ne'
  rw [mul_comm (c m) M]; field_simp [hcm_ne, hM_ne, hS]

/-- **Lemma `l:alM` (`ecc.tex:1046-1051`)**: for `α > 2` and `M > 0`, with
`b := tailQuantile (P.map R₀)`,
`(n_m / k_m) E[(R₀ / b(n_m / k_m))^2 1_{R₀ ≥ M b(n_m / k_m)}] → (α / (α - 2)) M^{2 - α}`. -/
theorem lemma_alM {R₀ : Ω → ℝ} (hR₀ : AEMeasurable R₀ P)
    (hR₀_nn : ∀ ω, 0 ≤ R₀ ω) {α : ℝ} (hα : 2 < α)
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0))
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) *
        ∫ ω, (Set.Ici (M * tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ)))).indicator
          (fun r : ℝ ↦ (r / tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ))) ^ 2) (R₀ ω) ∂P)
      atTop (𝓝 ((α / (α - 2)) * M ^ (2 - α))) :=
  let ⟨hc_top, hc_norm⟩ := tailQuantile_nk_spec hR₀ hRV hk1 hkn hkn_zero
  tendsto_seq_mul_integral_sq_Ici_of_seq hR₀ hR₀_nn hα hRV hk1 hc_top hc_norm hM

end LemmaAlM

/-! ### 7. Lemma `l:22`: truncated second-moment convergence in probability -/

section Lemma22

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : ℕ → Ω → ℝ} {R₀ : Ω → ℝ}

private lemma prob_sum_indicator_sq_ge_le (hR₀ : AEMeasurable R₀ P)
    (hR₀_sq : Integrable (fun ω ↦ R₀ ω ^ 2) P) (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_law : ∀ i, P.map (R i) = P.map R₀) {n k : ℕ} (hk : 1 ≤ k) {c thresh η : ℝ} (hc : 0 < c)
    (hη : 0 < η) :
    P.real {ω | η ≤ 4 * ((k : ℝ)⁻¹ * ∑ i : Fin n,
        (Set.Ici thresh).indicator (fun t : ℝ ↦ (t / c) ^ 2) (R i ω))} ≤
      (((n : ℝ) / (k : ℝ)) *
        ∫ ω, (Set.Ici thresh).indicator (fun t : ℝ ↦ (t / c) ^ 2) (R₀ ω) ∂P) / (η / 4) := by
  have : IsProbabilityMeasure (P.map R₀) :=
    (Measure.isProbabilityMeasure_map_iff hR₀).mpr inferInstance
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk)
  let φ : ℝ → ℝ := (Set.Ici thresh).indicator fun t : ℝ ↦ (t / c) ^ 2
  have hφ_meas : Measurable φ :=
    ((measurable_id.div_const c).pow_const 2).indicator measurableSet_Ici
  have hφ_R₀ : Integrable (fun ω ↦ φ (R₀ ω)) P := (hR₀_sq.const_mul (c⁻¹ ^ 2)).mono'
    (hφ_meas.comp_aemeasurable hR₀).aestronglyMeasurable (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (by
        dsimp only [φ]; by_cases h : thresh ≤ R₀ ω <;> simp [h, sq_nonneg])]
      dsimp only [φ]; by_cases h : thresh ≤ R₀ ω
      · simp [h, div_eq_inv_mul, mul_pow]
      · rw [indicator_of_notMem h]; positivity)
  have hφ_law : Integrable φ (P.map R₀) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hR₀).mpr hφ_R₀
  have h_term (i : ℕ) : Integrable (fun ω ↦ φ (R i ω)) P ∧
      ∫ ω, φ (R i ω) ∂P = ∫ ω, φ (R₀ ω) ∂P :=
    ⟨(integrable_map_measure hφ_meas.aestronglyMeasurable (hR_meas i)).mp (hR_law i ▸ hφ_law),
      by rw [← integral_map (hR_meas i) hφ_meas.aestronglyMeasurable, hR_law i,
        integral_map hR₀ hφ_meas.aestronglyMeasurable]⟩
  obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_real Finset.univ
    (fun i : Fin n ↦ fun ω ↦ φ (R i ω)) (fun i _ ↦ (h_term i).1)
  let T : Ω → ℝ := fun ω ↦ (k : ℝ)⁻¹ * ∑ i : Fin n, φ (R i ω)
  have hT_nn : ∀ ω, 0 ≤ T ω := fun ω ↦ mul_nonneg (inv_nonneg.mpr hk_pos.le)
    (Finset.sum_nonneg fun i _ ↦ by
      dsimp only [φ]; by_cases h : thresh ≤ R i ω <;> simp [h, sq_nonneg])
  have hT_exp : ∫ ω, T ω ∂P = ((n : ℝ) / (k : ℝ)) * ∫ ω, φ (R₀ ω) ∂P := by
    dsimp only [T]; rw [integral_const_mul, hsum_eq]; simp_rw [(h_term _).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hset : {ω | η ≤ 4 * T ω} = {ω | η / 4 ≤ T ω} := by
    ext ω; dsimp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  change P.real {ω | η ≤ 4 * T ω} ≤ _; rw [hset, ← hT_exp]
  exact (le_div_iff₀' (by positivity)).mpr
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all P hT_nn) (hsum_int.const_mul (k : ℝ)⁻¹) (η / 4))

/-- Unified truncation-and-Markov theorem for Lemma `l:22`: if `s m / c m →_P 1` and
`empiricalRayMeasure (k m) (s m) R →_P paretoRayLFMeasure α hα`, then
`k_m⁻¹ ∑_{i=1}^{n_m} (R_i / s_m)^2 1_{R_i ≥ s_m} →_P α / (α - 2)`. -/
theorem tendstoInMeasure_sq_tail_of_scale (hR₀ : AEMeasurable R₀ P) (hR₀_nn : ∀ ω, 0 ≤ R₀ ω)
    (hR_meas : ∀ i, AEMeasurable (R i) P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 2 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m)
    {c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) * survivalFun (P.map R₀) (c m))
      atTop (𝓝 1))
    {s : ℕ → Ω → ℝ} (hs_ratio : TendstoInMeasure P (fun m ω ↦ s m ω / c m) atTop (fun _ ↦ 1))
    (hs_vague : LocallyFiniteMeasure.TendstoInProbTo P
      (fun m ω ↦ empiricalRayMeasure (k m) (s m ω) (fun i : Fin (n m) ↦ R i ω))
      atTop (paretoRayLFMeasure α (by linarith))) :
    TendstoInMeasure P
      (fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
        (Set.Ici (s m ω)).indicator (fun t : ℝ ↦ (t / s m ω) ^ 2) (R i ω))
      atTop (fun _ ↦ α / (α - 2)) := by
  have : IsProbabilityMeasure (P.map R₀) :=
    (Measure.isProbabilityMeasure_map_iff hR₀).mpr inferInstance
  have hR₀_sq := integrable_sq_of_regularlyVarying hR₀ hR₀_nn hα hRV
  have hα_pos : 0 < α := by linarith
  have hα2_pos : 0 < α - 2 := by linarith
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hpow : Tendsto (fun M : ℝ ↦ M ^ (2 - α)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop hα2_pos
  have hlim_M1 : Tendsto (fun M : ℝ ↦ (α / (α - 2)) * M ^ (2 - α)) atTop (𝓝 0) := by
    simpa using hpow.const_mul (α / (α - 2))
  have hhalf : Tendsto (fun M : ℝ ↦ M / 2) atTop atTop :=
    tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hlim_M2 : Tendsto (fun M : ℝ ↦ ((α / (α - 2)) * (M / 2) ^ (2 - α)) / (ε / 12))
      atTop (𝓝 0) := by simpa using ((hpow.comp hhalf).const_mul (α / (α - 2))).div_const (ε / 12)
  obtain ⟨M, hM_gt1, hM_err1, hM_err2⟩ := (eventually_gt_atTop (1 : ℝ) |>.and
    ((hlim_M1.eventually (Iio_mem_nhds (div_pos hε three_pos))).and
      (hlim_M2.eventually (Iio_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 4)))))).exists
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1; have hM2 : 0 < M / 2 := half_pos hM_pos
  let S_val : ℕ → Ω → ℝ := fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
    (Set.Ici (s m ω)).indicator (fun t : ℝ ↦ (t / s m ω) ^ 2) (R i ω)
  let h_M : LocallyFiniteMeasure Ray → ℝ := fun ν ↦
    ∫ r in {x : Ray | ENNReal.ofReal 1 ≤ x.1 ∧ x.1 ≤ ENNReal.ofReal M},
      r.1.toReal ^ 2 ∂(ν : Measure Ray)
  have hV_lim : TendstoInMeasure P
      (fun m ω ↦ h_M (empiricalRayMeasure (k m) (s m ω) (fun i : Fin (n m) ↦ R i ω)))
      atTop (fun _ ↦ (α / (α - 2)) * (1 - M ^ (2 - α))) := by
    have : h_M (paretoRayLFMeasure α hα_pos) = (α / (α - 2)) * (1 - M ^ (2 - α)) := by
      dsimp only [h_M]; rw [paretoRayLFMeasure_toMeasure,
        setIntegral_sq_paretoRayMeasure_Icc hα zero_lt_one hM_gt1.le, Real.one_rpow]
    rw [← this]; exact hs_vague.continuousAt_comp (lemma_cont2 hα_pos hM_gt1.le)
  have h_markov_lim := (tendsto_seq_mul_integral_sq_Ici_of_seq hR₀ hR₀_nn hα hRV hk1 hc_top
    hc_norm hM2).div_const (ε / 12)
  filter_upwards [hk1, hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
    ((tendstoInMeasure_iff_measureReal_dist.mp hs_ratio) (1 / 2) (by norm_num)).eventually
      (Iio_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 4))),
    ((tendstoInMeasure_iff_measureReal_dist.mp hV_lim) (ε / 3) (div_pos hε three_pos)).eventually
      (Iio_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 4))),
    h_markov_lim.eventually (Iio_mem_nhds hM_err2)]
    with m hkm1 hcm h_pr_ratio h_pr_V h_exp_tail
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hk_pos : (0 : ℝ) < k m := by exact_mod_cast (zero_lt_one.trans_le hkm1)
  let T_M : Ω → ℝ := fun ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
    (Set.Ici ((M / 2) * c m)).indicator (fun t : ℝ ↦ (t / c m) ^ 2) (R i ω)
  have h_pr_TM : P.real {ω | ε / 3 ≤ 4 * T_M ω} < δ / 4 :=
    (prob_sum_indicator_sq_ge_le hR₀ hR₀_sq hR_meas hR_law hkm1 hcm
      (div_pos hε three_pos)).trans_lt (by convert h_exp_tail using 2; ring)
  have hsub : {x | ε ≤ dist (S_val m x) (α / (α - 2))} ⊆
      ({x | 1 / 2 ≤ dist (s m x / c m) 1} ∪
        {x | ε / 3 ≤ dist (h_M (empiricalRayMeasure (k m) (s m x) (fun i : Fin (n m) ↦ R i x)))
          ((α / (α - 2)) * (1 - M ^ (2 - α)))}) ∪ {x | ε / 3 ≤ 4 * T_M x} := by
    refine subset_union3_of_not fun ω hω hr hV hT ↦ ?_
    simp only [mem_ofPred_eq, not_le, Real.dist_eq, abs_lt] at hω hr hV hT
    have hr1 : 1 / 2 < s m ω / c m := by linarith [hr.1]
    have hs_gt : c m / 2 < s m ω := by linarith [(lt_div_iff₀ hcm).mp hr1]
    have hs_pos : 0 < s m ω := (half_pos hcm).trans hs_gt
    let Γ := empiricalRayMeasure (k m) (s m ω) (fun i : Fin (n m) ↦ R i ω)
    have hS_eq : S_val m ω = ∫ x in rayIci 1, x.1.toReal ^ 2 ∂(Γ : Measure Ray) := by
      dsimp only [S_val, rayIci]; rw [ENNReal.ofReal_one]
      exact (setIntegral_sq_empiricalRayMeasure_Ici_one_of_nonneg (k m) hs_pos.le _).symm
    have hsplit : rayIci 1 =
        {x : Ray | ENNReal.ofReal 1 ≤ x.1 ∧ x.1 ≤ ENNReal.ofReal M} ∪ rayIoi M := by
      ext x; exact ⟨fun h1 ↦ if hle : x.1 ≤ ENNReal.ofReal M then Or.inl ⟨h1, hle⟩ else
        Or.inr (not_le.mp hle), fun h ↦ h.elim And.left fun hgt ↦
        (ENNReal.ofReal_le_ofReal hM_gt1.le).trans hgt.le⟩
    have hdisj : Disjoint {x : Ray | ENNReal.ofReal 1 ≤ x.1 ∧ x.1 ≤ ENNReal.ofReal M}
        (rayIoi M) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    have hmeas_gt : MeasurableSet (rayIoi M) :=
      (isOpen_lt continuous_const continuous_subtype_val).measurableSet
    have hdiff_eq : S_val m ω - h_M Γ = ∫ x in rayIoi M, x.1.toReal ^ 2 ∂(Γ : Measure Ray) := by
      rw [hS_eq, hsplit, setIntegral_union hdisj hmeas_gt
        (integrable_sq_empiricalRayMeasure _ _ _).integrableOn
        (integrable_sq_empiricalRayMeasure _ _ _).integrableOn]; dsimp only [h_M]; ring
    have htail_le : |∫ x in rayIoi M, x.1.toReal ^ 2 ∂(Γ : Measure Ray)| ≤ 4 * T_M ω := by
      rw [abs_of_nonneg (setIntegral_nonneg hmeas_gt fun _ _ ↦ sq_nonneg _)]
      have hsub_M : rayIoi M ⊆ rayIci M :=
        fun _ (hx : ENNReal.ofReal M < _) ↦ le_of_lt hx
      refine (setIntegral_mono_set
        (integrable_sq_empiricalRayMeasure (k m) (s m ω) (fun i ↦ R i ω)).integrableOn
        (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_M)).trans ?_
      rw [setIntegral_sq_empiricalRayMeasure_Ici_of_pos (k m) hs_pos hM_pos]; dsimp only [T_M]
      rw [← mul_assoc, mul_comm 4 (k m : ℝ)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk_pos.le); rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : s m ω * M ≤ R i ω
      · have hi2 : (M / 2) * c m ≤ R i ω := by nlinarith
        have hRi : 0 < R i ω := (mul_pos hs_pos hM_pos).trans_le hi
        rw [indicator_of_mem hi, indicator_of_mem hi2]
        have hsq : (R i ω / s m ω) ^ 2 ≤ (R i ω / (c m / 2)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hRi.le hs_pos.le)
            (div_le_div_of_nonneg_left hRi.le (half_pos hcm) hs_gt.le) 2
        linarith [show (R i ω / (c m / 2)) ^ 2 = 4 * (R i ω / c m) ^ 2 by ring]
      · rw [indicator_of_notMem hi]; by_cases hi2 : (M / 2) * c m ≤ R i ω
        · rw [indicator_of_mem hi2]; positivity
        · rw [indicator_of_notMem hi2]; simp
    have hV_diff : |h_M Γ - α / (α - 2)| < (2 / 3) * ε := by
      have h1 : |(α / (α - 2)) * (1 - M ^ (2 - α)) - α / (α - 2)| =
          (α / (α - 2)) * M ^ (2 - α) := by
        rw [show (α / (α - 2)) * (1 - M ^ (2 - α)) - α / (α - 2) =
            -((α / (α - 2)) * M ^ (2 - α)) by ring, abs_neg,
          abs_of_pos (mul_pos (div_pos (by linarith) hα2_pos) (Real.rpow_pos_of_pos hM_pos _))]
      have := abs_sub_le (h_M Γ) ((α / (α - 2)) * (1 - M ^ (2 - α))) (α / (α - 2))
      linarith [abs_lt.mpr hV, hM_err1]
    have := abs_sub_le (S_val m ω) (h_M Γ) (α / (α - 2))
    have : |S_val m ω - h_M Γ| < ε / 3 := by rw [hdiff_eq]; exact htail_le.trans_lt hT
    linarith
  calc P.real {x | ε ≤ dist (S_val m x) (α / (α - 2))}
      ≤ P.real {x | 1 / 2 ≤ dist (s m x / c m) 1} +
          P.real {x | ε / 3 ≤ dist (h_M (empiricalRayMeasure (k m) (s m x)
            (fun i : Fin (n m) ↦ R i x))) ((α / (α - 2)) * (1 - M ^ (2 - α)))} +
          P.real {x | ε / 3 ≤ 4 * T_M x} := measureReal_le_of_subset_union3 hsub
    _ < δ / 4 + δ / 4 + δ / 4 := add_lt_add (add_lt_add h_pr_ratio h_pr_V) h_pr_TM
    _ < δ := by linarith

/-- **Lemma `l:22`, deterministic scale (`eq:2b`, `ecc.tex:1091`)**: with
`b := tailQuantile (P.map R₀)`,
`k_m⁻¹ ∑_{i=1}^{n_m} (R_i / b(n_m / k_m))^2 1_{R_i ≥ b(n_m / k_m)} →_P α / (α - 2)`. -/
theorem lemma_22_deterministic_scale (hR₀ : AEMeasurable R₀ P) (hR₀_nn : ∀ ω, 0 ≤ R₀ ω)
    (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 2 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
        (Set.Ici (tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ)))).indicator
          (fun t : ℝ ↦ (t / tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ))) ^ 2) (R i ω))
      atTop (fun _ ↦ α / (α - 2)) := by
  obtain ⟨hc_top, hc_norm⟩ := tailQuantile_nk_spec hR₀ hRV hk1 hkn hkn_zero
  have hs_ratio : TendstoInMeasure P
      (fun m (_ : Ω) ↦ tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ)) /
        tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ))) atTop (fun _ ↦ 1) := by
    have hconst : TendstoInMeasure P (fun (_ : ℕ) _ ↦ (1 : ℝ)) atTop (fun _ ↦ 1) := by
      rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; simp [hε.not_ge]
    refine hconst.congr' ?_ (ae_of_all P fun _ ↦ rfl)
    filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hcm
    exact ae_of_all P fun _ ↦ (div_self hcm.ne').symm
  exact tendstoInMeasure_sq_tail_of_scale hR₀ hR₀_nn hR_meas hR_law hα hRV hk1 hc_top
    hc_norm hs_ratio
    (lemma_R_part_ii hR₀ hR_meas hR_indep hR_law (by linarith) hRV hk1 hkn hk_top hkn_zero)

/-- **Lemma `l:22`, order-statistic scale (`eq:2k`, `ecc.tex:1090`)**:
`k_m⁻¹ ∑_{i=1}^{n_m} (R_i / R_{(k), m})^2 1_{R_i ≥ R_{(k), m}} →_P α / (α - 2)`. -/
theorem lemma_22_orderStat_scale (hR₀ : AEMeasurable R₀ P) (hR₀_nn : ∀ ω, 0 ≤ R₀ ω)
    (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 2 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
        (Set.Ici (topKthOrderStat (k m) (hk1 m) (hkn m) (fun j : Fin (n m) ↦ R j ω))).indicator
          (fun t : ℝ ↦
            (t / topKthOrderStat (k m) (hk1 m) (hkn m) (fun j : Fin (n m) ↦ R j ω)) ^ 2)
          (R i ω))
      atTop (fun _ ↦ α / (α - 2)) :=
  let ⟨hc_top, hc_norm⟩ :=
    tailQuantile_nk_spec hR₀ hRV (Eventually.of_forall hk1) (Eventually.of_forall hkn) hkn_zero
  tendstoInMeasure_sq_tail_of_scale hR₀ hR₀_nn hR_meas hR_law hα hRV
    (Eventually.of_forall hk1) hc_top hc_norm
    (lemma_R_part_iii hR₀ hR_meas hR_indep hR_law (by linarith) hRV hk1 hkn hk_top hkn_zero)
    (lemma_R_part_iv hR₀ hR_meas hR_indep hR_law (by linarith) hRV hk1 hkn hk_top hkn_zero)

/-- **Lemma `l:22` (`ecc.tex:1087-1094`, `eq:2k` and `eq:2b`)**: both self-normalized and
quantile-normalized truncated second-moment sums converge in probability to `α / (α - 2)`. -/
theorem lemma_22 (hR₀ : AEMeasurable R₀ P) (hR₀_nn : ∀ ω, 0 ≤ R₀ ω)
    (hR_meas : ∀ i, AEMeasurable (R i) P)
    (hR_indep : iIndepFun R P) (hR_law : ∀ i, P.map (R i) = P.map R₀)
    {α : ℝ} (hα : 2 < α) (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α))
    {n k : ℕ → ℕ} (hk1 : ∀ m, 1 ≤ k m) (hkn : ∀ m, k m ≤ n m)
    (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
        (Set.Ici (topKthOrderStat (k m) (hk1 m) (hkn m) (fun j : Fin (n m) ↦ R j ω))).indicator
          (fun t : ℝ ↦
            (t / topKthOrderStat (k m) (hk1 m) (hkn m) (fun j : Fin (n m) ↦ R j ω)) ^ 2)
          (R i ω))
      atTop (fun _ ↦ α / (α - 2)) ∧
    TendstoInMeasure P
      (fun m ω ↦ (k m : ℝ)⁻¹ * ∑ i : Fin (n m),
        (Set.Ici (tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ)))).indicator
          (fun t : ℝ ↦ (t / tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ))) ^ 2) (R i ω))
      atTop (fun _ ↦ α / (α - 2)) :=
  ⟨lemma_22_orderStat_scale hR₀ hR₀_nn hR_meas hR_indep hR_law hα hRV hk1 hkn hk_top hkn_zero,
    lemma_22_deterministic_scale hR₀ hR₀_nn hR_meas hR_indep hR_law hα hRV
      (Eventually.of_forall hk1) (Eventually.of_forall hkn) hk_top hkn_zero⟩

end Lemma22

end Papers.arxiv_2405_17318

end
end
