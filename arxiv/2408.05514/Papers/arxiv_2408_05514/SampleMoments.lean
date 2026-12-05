module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.SampleTraces

import Mathlib.Probability.Independence.Integration

/-!
# Diagonal Rosenthal Bounds and Sample Correlation Matrix Norms

Uniform Rosenthal `L^q` (`q ≤ 8`) bounds and polynomial tail decay for diagonal sample variances,
and entrywise `ℓ⁴` and `ℓ²` norm asymptotics for the sample correlation matrix (`lem:ZandhatZ`)
under standard Lean axioms.

## Main declarations

* `exists_eLpNorm_sampleCovFirst_diag_sub_one_le`, `exists_eLpNorm_sampleCovFull_diag_sub_one_le`:
  uniform Rosenthal `L^q` bounds on diagonal sample variance deviations under unit diagonal scatter.
* `tendsto_mul_sum_prob_sampleCovFirst_diag_gt`, `tendsto_mul_prob_exists_sampleCovFull_diag_gt`:
  polynomial tail decay for `n_k⁻¹/²⁰` diagonal deviation events (`eq:P(A_jc)` in `lem:A_j`).
* `tendstoInProbZero_matEntryL4Pow_corr_sampleCovFull`,
  `boundedInProb_matEntryL2Sq_corr_sampleCovFull`: sample correlation matrix `ℓ⁴` consistency and
  `ℓ²` tightness (`lem:ZandhatZ`, `eq:hatr4`, `eq:hatr2`).

## Source correspondence

Formalizes `eq:P(A_jc)` in `lem:A_j` and `lem:ZandhatZ` (`eq:hatr4`, `eq:hatr2`) in
`JASA_resubmit.tex` (`arXiv:2408.05514`).
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

private lemma memLp_of_integrable_abs_pow_sm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ k) μ) : MemLp f (k : ℝ≥0∞) μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hk.ne')
    (ENNReal.natCast_ne_top k) hf_meas, ENNReal.toReal_natCast]
  refine (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mpr ?_
  rw [show (fun ω ↦ ‖f ω‖ₑ ^ (k : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ k) from funext fun _ ↦ by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]]
  exact (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) k)).mp hf_int.hasFiniteIntegral

private lemma tendstoInProbZero_of_integral_abs_le_sm {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Z : ∀ k, Ω k → ℝ} (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, Integrable (Z k) (P k) ∧ ∫ ω, |Z k ω| ∂P k ≤ u k) :
    TendstoInProbZero P Z :=
  TendstoInProbZero.of_integral_abs_tendsto (hb.mono fun _ hk ↦ hk.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (hb.mono fun _ hk ↦ hk.2))

/-! ### 3. Diagonal Rosenthal Bounds and Sample Correlation Matrix Norms -/

section SampleCorrelationNorms

private lemma eLpNorm_pow_eq_integral_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℕ} (hr : 0 < r) (hf : MemLp f (r : ℝ≥0∞) μ) :
    (eLpNorm f (r : ℝ≥0∞) μ).toReal ^ r = ∫ ω, |f ω| ^ r ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr.ne') (ENNReal.natCast_ne_top r)
      hf.aestronglyMeasurable, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (Nat.cast_ne_zero.mpr hr.ne'),
    Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) r)
      ((continuous_abs.pow r).comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)])

private lemma eLpNorm_subtuple_mean_le_of_rosenthal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} (hs : 1 ≤ s.card)
    {r : ℕ} (hr : 2 ≤ r) {v : ι → Ω → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hind : iIndepFun v P) (hmeas : ∀ i ∈ s, AEStronglyMeasurable (v i) P)
    (hmean : ∀ i ∈ s, ∫ ω, v i ω ∂P = 0)
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ |v i ω| ^ r) P ∧ ∫ ω, |v i ω| ^ r ∂P ≤ B) :
    MemLp (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, v i ω) (r : ℝ≥0∞) P ∧
      (eLpNorm (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, v i ω) (r : ℝ≥0∞) P).toReal ≤
        (rosenthalExplicitConst * (r : ℝ) * (B + 1)) / √(s.card : ℝ) := by
  have hr_pos : 0 < r := by omega
  have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm_ge1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs
  have hm_pos : (0 : ℝ) < s.card := by positivity
  let B' : ℝ := B + 1
  have hv_mem : ∀ i ∈ s, MemLp (v i) (r : ℝ≥0∞) P := fun i hi ↦
    memLp_of_integrable_abs_pow_sm hr_pos (hmeas i hi) (hint i hi).1
  have hv_mem2 : ∀ i ∈ s, MemLp (v i) 2 P := fun i hi ↦
    (hv_mem i hi).mono_exponent (by exact_mod_cast hr)
  have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ s, v i ω) (r : ℝ≥0∞) P :=
    MeasureTheory.memLp_finsetSum s hv_mem
  have hsum_mem2 : MemLp (fun ω ↦ ∑ i ∈ s, v i ω) 2 P :=
    hsum_mem.mono_exponent (by exact_mod_cast hr)
  refine ⟨hsum_mem.const_mul _, ?_⟩
  have hros := eLpNorm_sum_le_rosenthal_linear (s := s) hr_real hind hmean
    (fun i hi ↦ by simpa only [ENNReal.ofReal_natCast] using hv_mem i hi)
  rw [ENNReal.ofReal_natCast] at hros
  have hL2_le :
      eLpNorm (fun ω ↦ ∑ i ∈ s, v i ω) 2 P ≤ ENNReal.ofReal (√(s.card : ℝ) * B') := by
    have hvar_i : ∀ i ∈ s, Var[v i; P] ≤ B' ^ 2 := fun i hi ↦ by
      rw [variance_of_integral_eq_zero
        (hv_mem2 i hi).aestronglyMeasurable.aemeasurable (hmean i hi)]
      have hi2 : Integrable (fun ω ↦ v i ω ^ 2) P := by
        simpa only [Real.norm_eq_abs, sq_abs] using (hv_mem2 i hi).integrable_norm_pow (by decide)
      refine (integral_mono hi2 ((hint i hi).1.add (integrable_const 1)) fun ω ↦ ?_).trans ?_
      · have hle_or : |v i ω| ^ 2 ≤ |v i ω| ^ r + 1 := by
          rcases le_or_gt |v i ω| 1 with hle | hgt
          · linarith [pow_le_one₀ (abs_nonneg _) hle (n := 2), pow_nonneg (abs_nonneg (v i ω)) r]
          · linarith [pow_le_pow_right₀ hgt.le hr]
        rwa [sq_abs] at hle_or
      dsimp only [Pi.add_apply, B']
      rw [integral_add (hint i hi).1 (integrable_const 1), integral_const, probReal_univ, one_smul]
      nlinarith [(hint i hi).2]
    have he2 := eLpNorm_pow_eq_integral_abs_pow (by decide : 0 < 2) hsum_mem2
    simp_rw [sq_abs] at he2
    have hv_sum := IndepFun.variance_sum hv_mem2 fun i _ j _ hij ↦ hind.indepFun hij
    rw [show (∑ i ∈ s, v i) = fun ω ↦ ∑ i ∈ s, v i ω from funext fun _ ↦ Finset.sum_apply _ _ _]
      at hv_sum
    rw [← ENNReal.ofReal_toReal hsum_mem2.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (by dsimp only [B']; linarith)) ?_)
    rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by norm_num, he2, ← variance_of_integral_eq_zero
      hsum_mem2.aestronglyMeasurable.aemeasurable ((MeasureTheory.integral_finsetSum s fun i hi ↦
        (hv_mem2 i hi).integrable one_le_two).trans (Finset.sum_eq_zero hmean)),
      hv_sum, mul_pow, Real.sq_sqrt hm_pos.le]
    exact (Finset.sum_le_sum hvar_i).trans_eq (by simp [nsmul_eq_mul])
  have hLr_le : (∑ i ∈ s, eLpNorm (v i) (r : ℝ≥0∞) P ^ (r : ℝ)) ^ (1 / (r : ℝ)) ≤
      ENNReal.ofReal (√(s.card : ℝ) * B') := by
    have hsum_le : ∑ i ∈ s, eLpNorm (v i) (r : ℝ≥0∞) P ^ (r : ℝ) ≤
        ENNReal.ofReal ((s.card : ℝ) * B') := by
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
      rw [← ENNReal.ofReal_toReal (hv_mem i hi).eLpNorm_ne_top,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), Real.rpow_natCast,
        eLpNorm_pow_eq_integral_abs_pow hr_pos (hv_mem i hi)]
      exact ENNReal.ofReal_le_ofReal ((hint i hi).2.trans (by dsimp only [B']; linarith))
    refine ((ENNReal.rpow_le_rpow hsum_le (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (by dsimp only [B']; positivity) (by positivity))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by dsimp only [B']; linarith), Real.sqrt_eq_rpow]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hm_ge1 (one_div_le_one_div_of_le zero_lt_two hr_real))
      ((Real.rpow_le_rpow_of_exponent_le (by dsimp only [B']; linarith : 1 ≤ B')
        (div_le_one_of_le₀ (by linarith) (by positivity))).trans_eq (Real.rpow_one B'))
      (by positivity) (by positivity)
  have hfinal_enn : eLpNorm (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, v i ω) (r : ℝ≥0∞) P ≤
      ENNReal.ofReal ((rosenthalExplicitConst * (r : ℝ) * B') / √(s.card : ℝ)) := by
    change eLpNorm ((s.card : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ s, v i ω) (r : ℝ≥0∞) P ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    refine (mul_le_mul_of_nonneg_left (hros.trans ((mul_le_mul_of_nonneg_left (max_le hL2_le hLr_le)
      bot_le).trans_eq (by rw [← ENNReal.ofReal_mul (mul_nonneg rosenthalExplicitConst_pos.le
        (Nat.cast_nonneg r)), mul_assoc]))) bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]; congr 1
    field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']; rw [Real.sq_sqrt hm_pos.le]; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal_enn).trans_eq (ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (mul_nonneg rosenthalExplicitConst_pos.le (Nat.cast_nonneg r))
      (by dsimp only [B']; linarith)) (Real.sqrt_nonneg _)))

private lemma abs_sub_one_pow_eight_le {a : ℝ} (ha : 0 ≤ a) : |a - 1| ^ 8 ≤ a ^ 8 + 1 := by
  rcases le_or_gt a 1 with hle | hgt
  · exact (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
      (by linarith [pow_nonneg ha 8])
  · exact (pow_le_pow_left₀ (abs_nonneg _)
      (show |a - 1| ≤ a by rw [abs_of_pos (by linarith)]; linarith) 8).trans (by linarith)

private lemma abs_add_half_add_one_pow_four_le {a b : ℝ} :
    ((a + b) / 2 + 1) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4 + 1) := by
  have h1 : ((a + b) / 2 + 1) ^ 2 ≤ a ^ 2 + b ^ 2 + 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg ((a + b) / 2 - 1)]
  have h2 : ((a + b) / 2 + 1) ^ 4 ≤ (a ^ 2 + b ^ 2 + 2) ^ 2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 + b ^ 2 - 2)]

private lemma abs_add_pow_four_sub_pow_four_le (b u : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    |(b + u) ^ 4 - b ^ 4| ≤ 7 * η * b ^ 4 + (η⁻¹ ^ 3 + 6 * η⁻¹ + 1) * u ^ 4 := by
  let B := |b|; let U := |u|; let invη := η⁻¹
  have hmul_inv : η * invη = 1 := mul_inv_cancel₀ hη0.ne'
  have hB4 : B ^ 4 = b ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hU4 : U ^ 4 = u ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have htri :
      |(b + u) ^ 4 - b ^ 4| ≤ 4 * B ^ 3 * U + 6 * B ^ 2 * U ^ 2 + 4 * B * U ^ 3 + U ^ 4 := by
    rw [show (b + u) ^ 4 - b ^ 4 = ((4 * b ^ 3 * u + 6 * b ^ 2 * u ^ 2) + 4 * b * u ^ 3) + u ^ 4
      by ring]
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans_eq
        (by simp only [abs_mul, abs_pow, Nat.abs_ofNat, B, U])))
  have hp1 : 0 ≤ invη ^ 3 * U ^ 4 - 4 * B ^ 3 * U + 3 * η * B ^ 4 := by
    have h0 : 0 ≤ invη ^ 3 * ((U - η * B) ^ 2 * (U ^ 2 + 2 * η * U * B + 3 * η ^ 2 * B ^ 2)) := by
      have : 0 ≤ invη := inv_nonneg.mpr hη0.le; positivity
    have hid : invη ^ 3 * ((U - η * B) ^ 2 * (U ^ 2 + 2 * η * U * B + 3 * η ^ 2 * B ^ 2)) =
        invη ^ 3 * U ^ 4 - 4 * (η * invη) ^ 3 * B ^ 3 * U + 3 * η * (η * invη) ^ 3 * B ^ 4 := by
      ring
    rw [hid, hmul_inv] at h0; linarith
  have hp2 : 0 ≤ 3 * η * B ^ 4 - 6 * B ^ 2 * U ^ 2 + 3 * invη * U ^ 4 := by
    have h0 : 0 ≤ 3 * invη * (η * B ^ 2 - U ^ 2) ^ 2 := by
      have : 0 ≤ invη := inv_nonneg.mpr hη0.le; positivity
    have hid : 3 * invη * (η * B ^ 2 - U ^ 2) ^ 2 =
        3 * η * (η * invη) * B ^ 4 - 6 * (η * invη) * B ^ 2 * U ^ 2 + 3 * invη * U ^ 4 := by
      ring
    rw [hid, hmul_inv] at h0; linarith
  have hp3 : 0 ≤ η ^ 3 * B ^ 4 - 4 * B * U ^ 3 + 3 * invη * U ^ 4 := by
    have h0 :
        0 ≤ η ^ 3 * ((B - invη * U) ^ 2 * (B ^ 2 + 2 * invη * B * U + 3 * invη ^ 2 * U ^ 2)) :=
      by positivity
    have hid : η ^ 3 * ((B - invη * U) ^ 2 * (B ^ 2 + 2 * invη * B * U + 3 * invη ^ 2 * U ^ 2)) =
        η ^ 3 * B ^ 4 - 4 * (η * invη) ^ 3 * B * U ^ 3 + 3 * invη * (η * invη) ^ 3 * U ^ 4 := by
      ring
    rw [hid, hmul_inv] at h0; linarith
  have hmid :
      |(b + u) ^ 4 - b ^ 4| ≤ 7 * η * B ^ 4 + (invη ^ 3 + 6 * invη + 1) * U ^ 4 := by
    nlinarith [htri, show η ^ 3 ≤ η by nlinarith [sq_nonneg η], show 0 ≤ B ^ 4 by positivity]
  simpa only [hB4, hU4, invη] using hmid

private lemma tendstoInProbZero_of_good_event {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {Z W : ∀ k, Ω k → ℝ}
    {G : ∀ k, Set (Ω k)} (hGc : Tendsto (fun k ↦ (P k).real (G k)ᶜ) atTop (𝓝 0))
    (hW : TendstoInProbZero P W) (hle : ∀ᶠ k in atTop, ∀ ω ∈ G k, |Z k ω| ≤ |W k ω|) :
    TendstoInProbZero P Z := fun ε hε ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hW ε hε).add hGc) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with k hk
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  exact by_cases (fun hG : ω ∈ G k ↦ Or.inl (hω.trans (hk ω hG))) Or.inr

private lemma boundedInProb_congr {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {X Y : ∀ k, Ω k → ℝ} (hX : BoundedInProb P X)
    (heq : ∀ᶠ k in atTop, ∀ ω, X k ω = Y k ω) : BoundedInProb P Y := fun δ hδ ↦ by
  obtain ⟨M, hM, hev⟩ := hX δ hδ
  exact ⟨M, hM, (hev.and heq).mono fun _ ⟨hk, hxy⟩ ↦ by simpa only [hxy] using hk⟩

private lemma boundedInProb_add_one {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {X Y : ∀ k, Ω k → ℝ}
    (hX : BoundedInProb P X) (heq : ∀ k ω, X k ω + 1 = Y k ω) : BoundedInProb P Y :=
  boundedInProb_congr (hX.add (boundedInProb_of_eventually_abs_le (c := fun _ ↦ (1 : ℝ)) one_pos
    (Eventually.of_forall fun _ ↦ by norm_num))) (Eventually.of_forall fun k ω ↦ heq k ω)

section NullCorrelationLemmas

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma exists_eLpNorm_subSampleCov_diag_sub_one_le
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1)
    {s : ∀ k, Finset (Fin (n k))}
    (hs : ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((s k).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j : Fin (p k),
      MemLp (fun ω ↦ subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1) 8 (P k) ∧
      ∀ (q : ℝ≥0∞), q ≤ 8 →
        (eLpNorm (fun ω ↦ subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1) q (P k)).toReal ≤
          C / √(n k : ℝ) := by
  obtain ⟨c, hc, hs_ev⟩ := hs
  obtain ⟨Cₘ, hCₘ, hmom_ev⟩ := exists_obsVec_coord_even_moment_bound h hdiag
  let C : ℝ := (rosenthalExplicitConst * 8 * (Cₘ + 2)) / √c
  have hm_inf := tendsto_subtuple_card_atTop h ⟨c, hc, hs_ev⟩
  refine ⟨C, by dsimp only [C]; have := rosenthalExplicitConst_pos; positivity, ?_⟩
  filter_upwards [hs_ev, hmom_ev, (hm_inf.eventually_ge_atTop 1).mono
    fun _ hk ↦ by exact_mod_cast hk] with k hk_card hk_mom hk_ge1 j
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let v : Fin (n k) → Ω k → ℝ := fun i ω ↦ obsVec S u ξ k i ω j ^ 2 - 1
  have hv_meas (i : Fin (n k)) : AEStronglyMeasurable (v i) (P k) :=
    ((((EuclideanSpace.proj j).continuous.pow 2).sub continuous_const).measurable.comp_aemeasurable
      (h.aemeasurable_obsVec k i)).aestronglyMeasurable
  have hv_int8 (i : Fin (n k)) :
      Integrable (fun ω ↦ |v i ω| ^ 8) (P k) ∧ ∫ ω, |v i ω| ^ 8 ∂P k ≤ Cₘ + 1 := by
    have hcoord16 := integrable_obsVec_coord_even_pow h k i j (m := 8) (by decide) le_rfl
    have hpt (ω : Ω k) : |v i ω| ^ 8 ≤ obsVec S u ξ k i ω j ^ (2 * 8) + 1 := by
      simpa only [v, ← pow_mul] using abs_sub_one_pow_eight_le (sq_nonneg _)
    have hint_v := (hcoord16.add (integrable_const 1)).mono'
      ((continuous_abs.pow 8).comp_aestronglyMeasurable (hv_meas i))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 8)]; exact hpt ω)
    refine ⟨hint_v, (integral_mono hint_v (hcoord16.add (integrable_const 1)) hpt).trans ?_⟩
    dsimp only [Pi.add_apply]
    rw [integral_add hcoord16 (integrable_const 1), integral_const, probReal_univ, one_smul]
    exact add_le_add (hk_mom 8 (by decide) le_rfl i j) le_rfl
  obtain ⟨hmem_ros, hle_ros⟩ := eLpNorm_subtuple_mean_le_of_rosenthal hk_ge1 (r := 8) (by decide)
    (by linarith : 1 ≤ Cₘ + 1) ((h.iIndepFun_obsVec k).comp
      (fun (_ : Fin (n k)) ↦ fun x : EuclideanSpace ℝ (Fin (p k)) ↦ x j ^ 2 - 1)
      fun _ ↦ (((EuclideanSpace.proj j).continuous.pow 2).sub continuous_const).measurable)
    (fun i _ ↦ hv_meas i) (fun i _ ↦ by
      change ∫ ω, (obsVec S u ξ k i ω j ^ 2 - 1) ∂P k = 0
      rw [integral_sub (integrable_obsVec_coord_even_pow h k i j le_rfl (by decide))
        (integrable_const _), integral_obsVec_coord_sq h k i j, hdiag k j,
        integral_const, probReal_univ, one_smul, sub_self]) (fun i _ ↦ hv_int8 i)
  rw [show (8 : ℝ≥0∞) = ((8 : ℕ) : ℝ≥0∞) by norm_num,
    show (fun ω ↦ subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1) =
      fun ω ↦ ((s k).card : ℝ)⁻¹ * ∑ i ∈ s k, v i ω from funext fun ω ↦ by
        have hm_ne : ((s k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [subSampleCov_apply, sampleArr_apply, v, ← sq, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]; field_simp [hm_ne]]
  refine ⟨hmem_ros, fun q hq ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  exact ((ENNReal.toReal_mono hmem_ros.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq)).trans
    hle_ros).trans ((div_le_div_of_nonneg_left (by have := rosenthalExplicitConst_pos; positivity)
      (by positivity) ((Real.sqrt_mul hc.le _).symm.trans_le (Real.sqrt_le_sqrt hk_card))).trans_eq
      (by dsimp only [C]; rw [Nat.cast_ofNat, div_mul_eq_div_div]; ring))

/-- Uniform Rosenthal `L^q` (`q ≤ 8`) bound on diagonal deviations of `sampleCovFirst` when `S_k`
has unit diagonal entries. -/
theorem exists_eLpNorm_sampleCovFirst_diag_sub_one_le
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ (q : ℝ≥0∞), q ≤ 8 → ∀ j : Fin (p k),
      (eLpNorm (fun ω ↦ sampleCovFirst (sampleArr S u ξ k ω) j j - 1) q (P k)).toReal ≤
        C / √(n k : ℝ) := by
  obtain ⟨C, hC, hev⟩ :=
    exists_eLpNorm_subSampleCov_diag_sub_one_le h hdiag (firstHalf_card_asymp h)
  exact ⟨C, hC, hev.mono fun _ hk q hq j ↦ by
    simpa only [sampleCovFirst_eq_subSampleCov] using (hk j).2 q hq⟩

/-- Uniform Rosenthal `L^q` (`q ≤ 8`) bound on diagonal deviations of `sampleCovFull` when `S_k`
has unit diagonal entries. -/
theorem exists_eLpNorm_sampleCovFull_diag_sub_one_le
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ (q : ℝ≥0∞), q ≤ 8 → ∀ j : Fin (p k),
      (eLpNorm (fun ω ↦ sampleCovFull (sampleArr S u ξ k ω) j j - 1) q (P k)).toReal ≤
        C / √(n k : ℝ) := by
  obtain ⟨C, hC, hev⟩ := exists_eLpNorm_subSampleCov_diag_sub_one_le h hdiag univ_card_asymp
  exact ⟨C, hC, hev.mono fun _ hk q hq j ↦ by
    simpa only [sampleCovFull_eq_subSampleCov] using (hk j).2 q hq⟩

private lemma tendsto_mul_sum_prob_subSampleCov_diag_gt
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1)
    {s : ∀ k, Finset (Fin (n k))}
    (hs : ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((s k).card : ℝ)) :
    Tendsto (fun k ↦ (n k : ℝ) * ∑ j : Fin (p k),
      (P k).real {ω | (n k : ℝ) ^ (-(1 / 20 : ℝ)) <
        |subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1|}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hev⟩ := exists_eLpNorm_subSampleCov_diag_sub_one_le h hdiag hs
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hlim : Tendsto (fun k ↦ (c₂ * C ^ 8) * ((n k : ℝ) ^ (8 / 5 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := c₂ * C ^ 8)).mul
      (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 5)).comp
        (tendsto_natCast_atTop_atTop.comp h.n_tendsto)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)) ?_
  filter_upwards [hev, hp_ev] with k hk_ros hk_p
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  let ε : ℝ := (n k : ℝ) ^ (-(1 / 20 : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hj_le (j : Fin (p k)) :
      (P k).real {ω | ε < |subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1|} ≤
        C ^ 8 * (n k : ℝ) ^ (2 / 5 : ℝ) / (n k : ℝ) ^ 4 := by
    have hZ_mem : MemLp (fun ω ↦ subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1)
        ((8 : ℕ) : ℝ≥0∞) (P k) := by
      simpa only [show ((8 : ℕ) : ℝ≥0∞) = 8 by norm_num] using (hk_ros j).1
    have hZ_int : Integrable (fun ω ↦ |subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1| ^ 8)
        (P k) := by simpa only [Real.norm_eq_abs] using hZ_mem.integrable_norm_pow (by decide)
    have hint_le : ∫ ω, |subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1| ^ 8 ∂P k ≤
        C ^ 8 / (n k : ℝ) ^ 4 := by
      rw [← eLpNorm_pow_eq_integral_abs_pow (by decide : 0 < 8) hZ_mem]
      refine (pow_le_pow_left₀ ENNReal.toReal_nonneg
        (by simpa only [show ((8 : ℕ) : ℝ≥0∞) = 8 by norm_num] using (hk_ros j).2 8 le_rfl)
        8).trans_eq ?_
      rw [div_pow]; congr 1; rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]
    have hε8 : (ε ^ 8)⁻¹ = (n k : ℝ) ^ (2 / 5 : ℝ) := by
      dsimp only [ε]; rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_neg hn_pos.le]; norm_num
    refine ((measureReal_mono fun _ hω ↦ pow_le_pow_left₀ hε_pos.le (le_of_lt hω) 8).trans
      ((le_inv_mul_iff₀ (pow_pos hε_pos 8)).mpr (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 8) hZ_int (ε ^ 8)))).trans ?_
    rw [hε8]; exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
  calc (n k : ℝ) * ∑ j : Fin (p k),
          (P k).real {ω | ε < |subSampleCov (s k) (sampleArr S u ξ k ω) j j - 1|}
      ≤ (n k : ℝ) * ((p k : ℝ) * (C ^ 8 * (n k : ℝ) ^ (2 / 5 : ℝ) / (n k : ℝ) ^ 4)) := by
        simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hj_le j) hn_pos.le
    _ ≤ (n k : ℝ) * ((c₂ * (n k : ℝ)) * (C ^ 8 * (n k : ℝ) ^ (2 / 5 : ℝ) / (n k : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_p.2 (by positivity)) hn_pos.le
    _ = (c₂ * C ^ 8) * ((n k : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
        have hrpow : (n k : ℝ) ^ (2 / 5 : ℝ) * (n k : ℝ) ^ (8 / 5 : ℝ) = (n k : ℝ) ^ 2 := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [mul_comm (c₂ * C ^ 8),
          eq_inv_mul_iff_mul_eq₀ (Real.rpow_pos_of_pos hn_pos (8 / 5 : ℝ)).ne']
        field_simp [hn_pos.ne']; rw [mul_comm, hrpow]

/-- Polynomial tail bound `n_k * ∑_j P(|Σ̃_{jj} - 1| > n_k^{-1/20}) → 0` under unit diagonal
scatter. -/
theorem tendsto_mul_sum_prob_sampleCovFirst_diag_gt
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ (n k : ℝ) * ∑ j : Fin (p k),
      (P k).real {ω | (n k : ℝ) ^ (-(1 / 20 : ℝ)) <
        |sampleCovFirst (sampleArr S u ξ k ω) j j - 1|}) atTop (𝓝 0) := by
  simpa only [sampleCovFirst_eq_subSampleCov] using
    tendsto_mul_sum_prob_subSampleCov_diag_gt h hdiag (firstHalf_card_asymp h)

/-- Union-bound tail decay `p_k * P(∃ j, |Σ̂_{jj} - 1| > n_k^{-1/20}) → 0` under unit diagonal
scatter. -/
theorem tendsto_mul_prob_exists_sampleCovFull_diag_gt
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ (p k : ℝ) * (P k).real
      {ω | ∃ j : Fin (p k), (n k : ℝ) ^ (-(1 / 20 : ℝ)) <
        |sampleCovFull (sampleArr S u ξ k ω) j j - 1|}) atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hsum := (tendsto_mul_sum_prob_subSampleCov_diag_gt h hdiag univ_card_asymp).const_mul c₂
  rw [mul_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) ?_
  filter_upwards [hp_ev] with k hk_p
  simp_rw [← sampleCovFull_eq_subSampleCov]
  rw [show {ω | ∃ j : Fin (p k), (n k : ℝ) ^ (-(1 / 20 : ℝ)) <
      |sampleCovFull (sampleArr S u ξ k ω) j j - 1|} =
    ⋃ j : Fin (p k), {ω | (n k : ℝ) ^ (-(1 / 20 : ℝ)) <
      |sampleCovFull (sampleArr S u ξ k ω) j j - 1|} by ext; simp]
  exact (mul_le_mul hk_p.2 (measureReal_iUnion_fintype_le _) measureReal_nonneg
    (by positivity)).trans_eq (by ring)

private lemma card_le_matEntryL2Sq_corrMatrix {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) :
    (q : ℝ) ≤ matEntryL2Sq (corrMatrix A) := by
  rw [matEntryL2Sq_def]
  exact (show (q : ℝ) = ∑ j : Fin q, corrMatrix A j j ^ 2 by
    simpa using Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦
      (corrMatrix_diag_sq A j).symm).trans_le
    (Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum (f := fun l ↦ corrMatrix A j l ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

private lemma corrMatrix_entry_diff_bounds_of_diag_close {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (hdiag : ∀ j : Fin q, |A j j - 1| ≤ ε) :
    |matEntryL2Sq (corrMatrix A) - matEntryL2Sq A| ≤ 12 * ε * matEntryL2Sq A ∧
      |matEntryL4Pow (corrMatrix A) - matEntryL4Pow A| ≤ 60 * ε * matEntryL4Pow A := by
  have hbound (j l : Fin q) :
      |corrMatrix A j l ^ 2 - A j l ^ 2| ≤ 12 * ε * A j l ^ 2 ∧
        |corrMatrix A j l ^ 4 - A j l ^ 4| ≤ 60 * ε * A j l ^ 4 := by
    have hj := abs_le.mp (hdiag j); have hl := abs_le.mp (hdiag l)
    have hprod_ge : 1 / 4 ≤ A j j * A l l := by
      nlinarith [show 1 / 2 ≤ A j j by linarith, show 1 / 2 ≤ A l l by linarith]
    let r : ℝ := 1 / (A j j * A l l)
    have hR2 : corrMatrix A j l ^ 2 = A j l ^ 2 * r := by
      rw [corrMatrix_apply, divOne_of_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith)), div_pow,
        Real.sq_sqrt (by linarith), div_eq_mul_one_div]
    have hr_le4 : r ≤ 4 := by dsimp only [r]; rw [div_le_iff₀ (by linarith)]; linarith
    have hr_diff : |r - 1| ≤ 12 * ε := by
      have h2 : |A j j * (1 - A l l)| ≤ (3 / 2) * ε := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < A j j), abs_sub_comm]
        exact mul_le_mul (by linarith) (hdiag l) (abs_nonneg _) (by norm_num)
      have hnum : |(1 - A j j) + A j j * (1 - A l l)| ≤ 3 * ε := by
        linarith [abs_add_le (1 - A j j) (A j j * (1 - A l l)),
          show |1 - A j j| ≤ ε by rw [abs_sub_comm]; exact hdiag j]
      rw [show r - 1 = ((1 - A j j) + A j j * (1 - A l l)) / (A j j * A l l) by
          dsimp only [r]; field_simp [(by linarith : A j j ≠ 0), (by linarith : A l l ≠ 0)]; ring,
        abs_div, abs_of_pos (by linarith : 0 < A j j * A l l),
        div_le_iff₀ (by linarith : 0 < A j j * A l l)]; nlinarith
    have hr2_diff : |r ^ 2 - 1| ≤ 60 * ε := by
      have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
      rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < r + 1)]
      nlinarith [abs_nonneg (r - 1)]
    refine ⟨?_, ?_⟩
    · rw [hR2, show A j l ^ 2 * r - A j l ^ 2 = A j l ^ 2 * (r - 1) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hr_diff (sq_nonneg _)
    · rw [show corrMatrix A j l ^ 4 = A j l ^ 4 * r ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hR2]; ring,
        show A j l ^ 4 * r ^ 2 - A j l ^ 4 = A j l ^ 4 * (r ^ 2 - 1) by ring,
        abs_mul, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right hr2_diff (by positivity)
  have hsum {K : ℝ} {f g : Fin q → Fin q → ℝ} (hf : ∀ j l, |f j l - g j l| ≤ K * g j l) :
      |(∑ j, ∑ l, f j l) - ∑ j, ∑ l, g j l| ≤ K * ∑ j, ∑ l, g j l := by
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ hf j l))
  exact ⟨by rw [matEntryL2Sq_def, matEntryL2Sq_def]; exact hsum fun j l ↦ (hbound j l).1,
    by rw [matEntryL4Pow_def, matEntryL4Pow_def]; exact hsum fun j l ↦ (hbound j l).2⟩

private lemma exists_integral_matEntryL4Pow_sampleCovFull_sub_le
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      Integrable (fun ω ↦ matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω) - S k)) (P k) ∧
      ∫ ω, matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω) - S k) ∂P k ≤ C := by
  obtain ⟨Cₘ, hCₘ, hmom_ev⟩ := exists_obsVec_coord_even_moment_bound h hdiag
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  let B : ℝ := 8 * (2 * Cₘ + 1); let C₀ : ℝ := rosenthalExplicitConst * 4 * (B + 1)
  refine ⟨c₂ ^ 2 * C₀ ^ 4, by dsimp only [C₀, B]; have := rosenthalExplicitConst_pos; positivity,
    ?_⟩
  filter_upwards [hmom_ev, hp_ev] with k hk_mom hk_p
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hS_le1 (j l : Fin (p k)) : |S k j l| ≤ 1 :=
    (corrMatrix_eq_self_of_diag_one (hdiag k)) ▸
      abs_corrMatrix_le_one (h.sigma_posSemidef k) (h.sigma_diag_pos k) j l
  have hentry (j l : Fin (p k)) :
      Integrable (fun ω ↦ (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 4) (P k) ∧
      ∫ ω, (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 4 ∂P k ≤
        C₀ ^ 4 / (n k : ℝ) ^ 2 := by
    let v : Fin (n k) → Ω k → ℝ := fun i ω ↦
      obsVec S u ξ k i ω j * obsVec S u ξ k i ω l - S k j l
    have hv_meas (i : Fin (n k)) : AEStronglyMeasurable (v i) (P k) :=
      ((((EuclideanSpace.proj j).continuous.mul (EuclideanSpace.proj l).continuous).sub
        continuous_const).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k i)).aestronglyMeasurable
    have hv_int4 (i : Fin (n k)) :
        Integrable (fun ω ↦ |v i ω| ^ 4) (P k) ∧ ∫ ω, |v i ω| ^ 4 ∂P k ≤ B := by
      have hcoord8 (a : Fin (p k)) :=
        integrable_obsVec_coord_even_pow h k i a (m := 4) (by decide) (by decide)
      have hpt (ω : Ω k) : |v i ω| ^ 4 ≤
          8 * (obsVec S u ξ k i ω j ^ (2 * 4) + obsVec S u ξ k i ω l ^ (2 * 4) + 1) := by
        have hv_le : |v i ω| ≤ (obsVec S u ξ k i ω j ^ 2 + obsVec S u ξ k i ω l ^ 2) / 2 + 1 := by
          dsimp only [v]
          have h2 : |obsVec S u ξ k i ω j * obsVec S u ξ k i ω l| ≤
              (obsVec S u ξ k i ω j ^ 2 + obsVec S u ξ k i ω l ^ 2) / 2 := by
            rw [abs_mul]; nlinarith [sq_nonneg (|obsVec S u ξ k i ω j| - |obsVec S u ξ k i ω l|),
              sq_abs (obsVec S u ξ k i ω j), sq_abs (obsVec S u ξ k i ω l)]
          linarith [abs_sub (obsVec S u ξ k i ω j * obsVec S u ξ k i ω l) (S k j l), hS_le1 j l]
        exact (pow_le_pow_left₀ (abs_nonneg _) hv_le 4).trans
          (abs_add_half_add_one_pow_four_le.trans_eq (by simp only [← pow_mul]))
      have hdom_int : Integrable (fun ω ↦ 8 * (obsVec S u ξ k i ω j ^ (2 * 4) +
          obsVec S u ξ k i ω l ^ (2 * 4) + 1)) (P k) :=
        (((hcoord8 j).add (hcoord8 l)).add (integrable_const 1)).const_mul 8
      have hint_v := hdom_int.mono' ((continuous_abs.pow 4).comp_aestronglyMeasurable (hv_meas i))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 4)]; exact hpt ω)
      refine ⟨hint_v, (integral_mono hint_v hdom_int hpt).trans ?_⟩
      rw [integral_const_mul]
      have h12 : ∫ ω, (obsVec S u ξ k i ω j ^ (2 * 4) + obsVec S u ξ k i ω l ^ (2 * 4)) ∂P k =
          (∫ ω, obsVec S u ξ k i ω j ^ (2 * 4) ∂P k) +
            (∫ ω, obsVec S u ξ k i ω l ^ (2 * 4) ∂P k) := integral_add (hcoord8 j) (hcoord8 l)
      have h123 : ∫ ω, ((obsVec S u ξ k i ω j ^ (2 * 4) +
          obsVec S u ξ k i ω l ^ (2 * 4)) + 1) ∂P k =
          (∫ ω, (obsVec S u ξ k i ω j ^ (2 * 4) + obsVec S u ξ k i ω l ^ (2 * 4)) ∂P k) +
            ∫ _ : Ω k, (1 : ℝ) ∂P k :=
        integral_add ((hcoord8 j).add (hcoord8 l)) (integrable_const 1)
      rw [h123, h12, integral_const, probReal_univ, one_smul]; dsimp only [B]
      linarith [hk_mom 4 (by decide) (by decide) i j, hk_mom 4 (by decide) (by decide) i l]
    obtain ⟨hmem_ros, hle_ros⟩ := eLpNorm_subtuple_mean_le_of_rosenthal
      (s := (Finset.univ : Finset (Fin (n k))))
      (by simp only [Finset.card_univ, Fintype.card_fin]; exact h.n_pos k) (r := 4) (by decide)
      (by dsimp only [B]; linarith : 1 ≤ B) ((h.iIndepFun_obsVec k).comp
        (fun (_ : Fin (n k)) ↦ fun x : EuclideanSpace ℝ (Fin (p k)) ↦ x j * x l - S k j l)
        fun _ ↦ (((EuclideanSpace.proj j).continuous.mul
          (EuclideanSpace.proj l).continuous).sub continuous_const).measurable)
      (fun i _ ↦ hv_meas i) (fun i _ ↦ by
        change ∫ ω, (obsVec S u ξ k i ω j * obsVec S u ξ k i ω l - S k j l) ∂P k = 0
        rw [integral_sub (integrable_obsVec_coord_mul h k i j l) (integrable_const _),
          integral_obsVec_coord_mul h k i j l, integral_const, probReal_univ,
          one_smul, sub_self]) (fun i _ ↦ hv_int4 i)
    simp only [Finset.card_univ, Fintype.card_fin] at hmem_ros hle_ros
    have hfun_eq (ω : Ω k) : sampleCovFull (sampleArr S u ξ k ω) j l - S k j l =
        (n k : ℝ)⁻¹ * ∑ i : Fin (n k), v i ω := by
      simp only [sampleCovFull_apply, sampleArr_apply, v, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
    have hmem' : MemLp (fun ω ↦ sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) 4 (P k) :=
      hmem_ros.ae_eq (Eventually.of_forall fun ω ↦ (hfun_eq ω).symm)
    have hle' : (eLpNorm (fun ω ↦ sampleCovFull (sampleArr S u ξ k ω) j l - S k j l)
        (4 : ℝ≥0∞) (P k)).toReal ≤ rosenthalExplicitConst * (4 : ℕ) * (B + 1) / √(n k : ℝ) :=
      (le_of_eq (congrArg ENNReal.toReal
        (eLpNorm_congr_ae (Eventually.of_forall hfun_eq)))).trans hle_ros
    have he4 := eLpNorm_pow_eq_integral_abs_pow (by decide : 0 < 4) hmem'
    simp_rw [show (fun ω ↦ |sampleCovFull (sampleArr S u ξ k ω) j l - S k j l| ^ 4) =
      fun ω ↦ (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 4 from funext fun _ ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at he4
    refine ⟨by simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
      hmem'.integrable_norm_pow (by decide), ?_⟩
    rw [← he4]; refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hle' 4).trans_eq ?_
    dsimp only [C₀]; rw [Nat.cast_ofNat, div_pow, show (4 : ℕ) = 2 * 2 by rfl,
      pow_mul (√(n k : ℝ)), Real.sq_sqrt hn_pos.le]
  have hmat_eq : (fun ω ↦ matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω) - S k)) =
      fun ω ↦ ∑ j : Fin (p k), ∑ l : Fin (p k),
        (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 4 :=
    funext fun _ ↦ by simp only [matEntryL4Pow_def, Matrix.sub_apply]
  refine ⟨hmat_eq ▸ MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ (hentry j l).1, ?_⟩
  rw [hmat_eq, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ (hentry j l).1]
  have hsum_row (j : Fin (p k)) :
      ∫ ω, ∑ l : Fin (p k), (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 4 ∂P k ≤
        (p k : ℝ) * (C₀ ^ 4 / (n k : ℝ) ^ 2) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ (hentry j l).1]
    exact (Finset.sum_le_sum fun l _ ↦ (hentry j l).2).trans_eq (by simp [nsmul_eq_mul])
  calc ∑ j : Fin (p k), ∫ ω, ∑ l : Fin (p k),
          (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 4 ∂P k
      ≤ (p k : ℝ) ^ 2 * (C₀ ^ 4 / (n k : ℝ) ^ 2) :=
        (Finset.sum_le_sum fun j _ ↦ hsum_row j).trans_eq (by simp [nsmul_eq_mul, sq]; ring)
    _ ≤ (c₂ * (n k : ℝ)) ^ 2 * (C₀ ^ 4 / (n k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_p.2 2) (by positivity)
    _ = c₂ ^ 2 * C₀ ^ 4 := by field_simp [hn_pos.ne']

private lemma tendstoInProbZero_corr_sub_self_div_unitDiag
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1)
    {F : ∀ {q}, Matrix (Fin q) (Fin q) ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF_nn : ∀ {q} (A : Matrix (Fin q) (Fin q) ℝ), 0 ≤ F A) (hF_pos : ∀ k, 0 < F (S k))
    (hF_close : ∀ {q} {A : Matrix (Fin q) (Fin q) ℝ} {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ j : Fin q, |A j j - 1| ≤ ε) → |F (corrMatrix A) - F A| ≤ K * ε * F A)
    (hbdd : BoundedInProb P (fun k ω ↦ F (sampleCovFull (sampleArr S u ξ k ω)) / F (S k))) :
    TendstoInProbZero P (fun k ω ↦
      (F (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) -
        F (sampleCovFull (sampleArr S u ξ k ω))) / F (S k)) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  let εn (k : ℕ) : ℝ := (n k : ℝ) ^ (-(1 / 20 : ℝ))
  let G (k : ℕ) : Set (Ω k) :=
    {ω | ∀ j : Fin (p k), |sampleCovFull (sampleArr S u ξ k ω) j j - 1| ≤ εn k}
  have hGc_lim : Tendsto (fun k ↦ (P k).real (G k)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_prob_exists_sampleCovFull_diag_gt h hdiag)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun k ↦ by
        rw [show (G k)ᶜ = {ω | ∃ j : Fin (p k),
          εn k < |sampleCovFull (sampleArr S u ξ k ω) j j - 1|} by ext; simp [G]]
        exact le_mul_of_one_le_left measureReal_nonneg (Nat.one_le_cast.mpr (h.p_pos k)))
  have hεn_lim : Tendsto εn atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      (tendsto_natCast_atTop_atTop.comp h.n_tendsto))).congr fun k ↦ by
        dsimp only [Function.comp_apply, εn]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
  refine tendstoInProbZero_of_good_event hGc_lim
    ((tendstoInProbZero_of_tendsto_zero (by simpa using hεn_lim.const_mul K)).mul_boundedInProb
      hbdd) ?_
  filter_upwards [hεn_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk_lt
    ω hω
  have hε0 : 0 ≤ εn k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [abs_div, abs_of_pos (hF_pos k), abs_mul, abs_of_nonneg (mul_nonneg hK hε0),
    abs_div, abs_of_nonneg (hF_nn _), abs_of_pos (hF_pos k), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hF_close hε0 hk_lt.le hω) (hF_pos k).le

private lemma tendstoInProbZero_matEntryL4Pow_corr_unitDiag
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    TendstoInProbZero P (fun k ω ↦
      (matEntryL4Pow (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) -
        matEntryL4Pow (S k)) / matEntryL4Pow (S k)) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨C₄, hC₄, hdiff_ev⟩ := exists_integral_matEntryL4Pow_sampleCovFull_sub_le h hdiag
  have hp_inf : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := by
    obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
    exact tendsto_atTop_mono' atTop (hp_ev.mono fun _ hk ↦ hk.1)
      ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop hc₁)
  have hS4_ge_p (k : ℕ) : (p k : ℝ) ≤ matEntryL4Pow (S k) := by
    simpa only [corrMatrix_eq_self_of_diag_one (hdiag k)] using
      card_le_matEntryL4Pow_corrMatrix (S k)
  have hS4_pos (k : ℕ) : 0 < matEntryL4Pow (S k) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (h.p_pos k)) (hS4_ge_p k)
  let Y (k : ℕ) (ω : Ω k) : ℝ :=
    matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω) - S k) / matEntryL4Pow (S k)
  have hY_prob : TendstoInProbZero P Y := by
    refine tendstoInProbZero_of_integral_abs_le_sm (Z := Y) (fun k ↦ C₄ / (p k : ℝ))
      (by simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := C₄)).mul (tendsto_inv_atTop_zero.comp hp_inf)) ?_
    filter_upwards [hdiff_ev] with k ⟨hint, hk_le⟩
    refine ⟨hint.div_const _, ?_⟩
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ abs_of_nonneg
      (div_nonneg (matEntryL4Pow_nonneg _) (hS4_pos k).le)), integral_div]
    exact (div_le_div_of_nonneg_right hk_le (hS4_pos k).le).trans
      (div_le_div_of_nonneg_left hC₄.le (Nat.cast_pos.mpr (h.p_pos k)) (hS4_ge_p k))
  let X (k : ℕ) (ω : Ω k) : ℝ :=
    (matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω)) - matEntryL4Pow (S k)) /
      matEntryL4Pow (S k)
  have hX_prob : TendstoInProbZero P X := fun ε hε ↦ by
    let η : ℝ := min 1 (ε / 14); let Kη : ℝ := η⁻¹ ^ 3 + 6 * η⁻¹ + 1
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hKη : 0 < Kη := by dsimp only [Kη]; positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hY_prob ((ε / 2) / Kη) (by positivity)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun k ↦ measureReal_mono fun ω (hω : ε ≤ |X k ω|) ↦ ?_)
    have hpt : |X k ω| ≤ 7 * η + Kη * Y k ω := by
      dsimp only [X, Y]
      rw [abs_div, abs_of_pos (hS4_pos k), show 7 * η +
          Kη * (matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω) - S k) / matEntryL4Pow (S k)) =
          (7 * η * matEntryL4Pow (S k) +
            Kη * matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω) - S k)) /
            matEntryL4Pow (S k) by
          rw [add_div, mul_div_cancel_right₀ _ (hS4_pos k).ne', mul_div_assoc]]
      refine div_le_div_of_nonneg_right ?_ (hS4_pos k).le
      rw [matEntryL4Pow_def, matEntryL4Pow_def, matEntryL4Pow_def]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
      simpa only [add_sub_cancel, Matrix.sub_apply, Kη] using
        abs_add_pow_four_sub_pow_four_le (S k j l)
          (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) hη0 (min_le_left _ _)
    have h7η : 7 * η ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
    change (ε / 2) / Kη ≤ |Y k ω|
    rw [abs_of_nonneg (div_nonneg (matEntryL4Pow_nonneg _) (hS4_pos k).le), div_le_iff₀ hKη,
      mul_comm]; linarith
  have hcov_bdd : BoundedInProb P
      (fun k ω ↦ matEntryL4Pow (sampleCovFull (sampleArr S u ξ k ω)) / matEntryL4Pow (S k)) :=
    boundedInProb_add_one (BoundedInProb.of_tendstoInProbZero hX_prob) fun k _ ↦ by
      dsimp only [X]; field_simp [(hS4_pos k).ne']; ring
  refine ((tendstoInProbZero_corr_sub_self_div_unitDiag h hdiag (by norm_num : (0 : ℝ) ≤ 60)
    (fun A ↦ matEntryL4Pow_nonneg A) hS4_pos
    (fun hε0 hε_half hA ↦ (corrMatrix_entry_diff_bounds_of_diag_close hε0 hε_half hA).2)
    hcov_bdd).add hX_prob).mono_const_mul_le one_pos (Eventually.of_forall fun _ _ ↦ ?_)
  rw [one_mul]; exact le_of_eq (congrArg abs (by dsimp only [X]; ring))

private lemma boundedInProb_matEntryL2Sq_corr_unitDiag
    (h : IsEllipticalNullArray n p P S u ξ τ) (hdiag : ∀ k j, S k j j = 1) :
    BoundedInProb P (fun k ω ↦
      (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) -
        matEntryL2Sq (S k)) / matEntryL2Sq (S k)) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hS2_ge_p (k : ℕ) : (p k : ℝ) ≤ matEntryL2Sq (S k) := by
    simpa only [corrMatrix_eq_self_of_diag_one (hdiag k)] using
      card_le_matEntryL2Sq_corrMatrix (S k)
  have hS2_pos (k : ℕ) : 0 < matEntryL2Sq (S k) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (h.p_pos k)) (hS2_ge_p k)
  have hterm1 : BoundedInProb P (fun k ω ↦
      (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) / nu (S k) 2 - 1) := by
    have hc := tendstoInProb_sampleCovFull_corr_nu_two_div h
    rw [tendstoInProb_def] at hc; exact BoundedInProb.of_tendstoInProbZero hc
  have hnu1_bdd : BoundedInProb P (fun k ω ↦
      nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 / nu (S k) 1 ^ 2) := by
    have hc := tendstoInProb_sampleCovFull_nu_one_sq_div h; rw [tendstoInProb_def] at hc
    exact boundedInProb_add_one (BoundedInProb.of_tendstoInProbZero hc) fun _ _ ↦ sub_add_cancel _ _
  have hdet_bdd : BoundedInProb P
      (fun k _ ↦ ((p k : ℝ) / (n k : ℝ)) * ((p k : ℝ) / matEntryL2Sq (S k))) := by
    refine boundedInProb_of_eventually_abs_le hc₂ ?_
    filter_upwards [hp_ev] with k hk_p
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
      (div_nonneg (Nat.cast_nonneg _) (hS2_pos k).le))]
    exact (mul_le_mul ((div_le_iff₀ hn_pos).mpr hk_p.2)
      ((div_le_one (hS2_pos k)).mpr (hS2_ge_p k)) (div_nonneg (Nat.cast_nonneg _) (hS2_pos k).le)
      hc₂.le).trans_eq (mul_one c₂)
  have hcov_diff_bdd : BoundedInProb P (fun k ω ↦
      (matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω)) - matEntryL2Sq (S k)) /
        matEntryL2Sq (S k)) := by
    refine boundedInProb_congr (hterm1.add (hnu1_bdd.mul hdet_bdd))
      (Eventually.of_forall fun k ω ↦ ?_)
    have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.n_pos k)).ne'
    have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
    have hnu1_eq : nu (S k) 1 = p k := by rw [nu_one, Matrix.trace]; simp [hdiag k]
    rw [← nu_two_eq_matEntryL2Sq (isSymm_sampleCovFull _),
      nu_two_eq_matEntryL2Sq (h.sigma_posSemidef k).isHermitian.isSymm, hnu1_eq,
      divOne_of_ne_zero hn_ne]
    field_simp [(hS2_pos k).ne', hn_ne, hp_ne]; ring
  have hcov_bdd : BoundedInProb P (fun k ω ↦
      matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω)) / matEntryL2Sq (S k)) :=
    boundedInProb_add_one hcov_diff_bdd fun k _ ↦ by field_simp [(hS2_pos k).ne']; ring
  exact boundedInProb_congr ((BoundedInProb.of_tendstoInProbZero
    (tendstoInProbZero_corr_sub_self_div_unitDiag h hdiag (by norm_num : (0 : ℝ) ≤ 12)
      (fun A ↦ matEntryL2Sq_nonneg A) hS2_pos
      (fun hε0 hε_half hA ↦ (corrMatrix_entry_diff_bounds_of_diag_close hε0 hε_half hA).1)
      hcov_bdd)).add hcov_diff_bdd) (Eventually.of_forall fun _ _ ↦ by ring)

private lemma corrMatrix_sampleCovFull_unitDiag_eq (h : IsEllipticalNullArray n p P S u ξ τ)
    {u' : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    (hobs : ∀ k i ω j, obsVec (fun k ↦ corrMatrix (S k)) u' ξ k i ω j =
      (√(S k j j))⁻¹ * obsVec S u ξ k i ω j) (k : ℕ) (ω : Ω k) :
    corrMatrix (sampleCovFull (sampleArr (fun k ↦ corrMatrix (S k)) u' ξ k ω)) =
      corrMatrix (sampleCovFull (sampleArr S u ξ k ω)) := by
  rw [show sampleArr (fun k ↦ corrMatrix (S k)) u' ξ k ω =
      fun i ↦ WithLp.toLp 2 fun j ↦ (√(S k j j))⁻¹ * sampleArr S u ξ k ω i j by
    ext i j; simpa only [sampleArr_apply] using hobs k i ω j,
    corrMatrix_sampleCovFull_diagonal_mul
      (fun j ↦ inv_pos.mpr (Real.sqrt_pos.mpr (h.sigma_diag_pos k j))) _]

/-- Entrywise `ℓ⁴` ratio consistency `(‖R̂‖₄⁴ - ‖R‖₄⁴) / ‖R‖₄⁴ →_P 0` for the full-sample
correlation matrix. -/
theorem tendstoInProbZero_matEntryL4Pow_corr_sampleCovFull
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProbZero P (fun k ω ↦
      (matEntryL4Pow (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) -
        matEntryL4Pow (corrMatrix (S k))) / matEntryL4Pow (corrMatrix (S k))) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨u', h', hR_diag, _, hobs⟩ := exists_unitDiag_isEllipticalNullArray h
  refine (tendstoInProbZero_matEntryL4Pow_corr_unitDiag h' hR_diag).mono_const_mul_le one_pos
    (Eventually.of_forall fun k ω ↦ ?_)
  rw [one_mul, corrMatrix_sampleCovFull_unitDiag_eq h hobs k ω]

/-- Entrywise `ℓ²` tightness `(‖R̂‖₂² - ‖R‖₂²) / ‖R‖₂² = O_P(1)` for the full-sample correlation
matrix. -/
theorem boundedInProb_matEntryL2Sq_corr_sampleCovFull
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    BoundedInProb P (fun k ω ↦
      (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) -
        matEntryL2Sq (corrMatrix (S k))) / matEntryL2Sq (corrMatrix (S k))) := by
  obtain ⟨u', h', hR_diag, _, hobs⟩ := exists_unitDiag_isEllipticalNullArray h
  exact boundedInProb_congr (boundedInProb_matEntryL2Sq_corr_unitDiag h' hR_diag)
    (Eventually.of_forall fun k ω ↦ by rw [corrMatrix_sampleCovFull_unitDiag_eq h hobs k ω])

end NullCorrelationLemmas

end SampleCorrelationNorms

end Papers.arxiv_2408_05514
