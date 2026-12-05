module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v1),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.ObjectiveConvexity

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Deterministic Spike-and-Slab Weight-Ratio Bounds and Disagreement Counting

Deterministic finite-sample bounds on `spikeSlabPatternWeight` ratios and Hamming-disagreement
sums over sparsity patterns (`arXiv:2412.05673v1`), preparing Theorem 3.

## Main declarations

* `Papers.arxiv_2412_05673.sum_pow_patternDisagreement_le`
* `Papers.arxiv_2412_05673.one_sub_spikeSlabProbOn_le_sum_div`
* `Papers.arxiv_2412_05673.spikeSlabPatternWeight_ge_of_quad_upper`
* `Papers.arxiv_2412_05673.spikeSlabPatternWeight_le_of_mode`
* `Papers.arxiv_2412_05673.restrictedRidgeObjective_taylor_lower_of_curv_score`
* `Papers.arxiv_2412_05673.spikeSlabPatternWeight_div_le_of_card_gt`
* `Papers.arxiv_2412_05673.spikeSlabPatternWeight_div_le_of_card_le`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v1`): Section 3.2
  `\label{post:ratio}` (L516–523) and Supplement S.3 `\label{taylor1:ss}`–`\label{smallbound}`
  (L1882–2339).

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Subvector embedding identities and disagreement counting -/

/-- Re-embedding `b : EuclideanSpace ℝ s` into a superset `s'` preserves
`restrictedRidgeObjective`. -/
theorem restrictedRidgeObjective_sub_eq_superset {n p : ℕ} (α τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) {s s' : Finset (Fin p)}
    (hss' : s ⊆ s') (b : EuclideanSpace ℝ s) :
    restrictedRidgeObjective α τ_sq X Y s b =
      restrictedRidgeObjective α τ_sq X Y s' (subVec s' (fillVec s b)) := by
  simp only [restrictedRidgeObjective_def, fillVec_subVec_fillVec_of_subset hss']

/-- If `trueSupport β₀` is contained in both `s₀` and `s'`, `restrictedRidgeObjective` at the
true parameter restricts identically on `s₀` and `s'`. -/
theorem restrictedRidgeObjective_subVec_eq_of_subset {n p : ℕ} (α τ_sq : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    {s₀ s' : Finset (Fin p)} (hs₀ : trueSupport β₀ ⊆ s₀) (hs' : trueSupport β₀ ⊆ s') :
    restrictedRidgeObjective α τ_sq X Y s₀ (subVec s₀ β₀) =
      restrictedRidgeObjective α τ_sq X Y s' (subVec s' β₀) := by
  simp only [restrictedRidgeObjective_def, fillVec_subVec_of_subset hs₀,
    fillVec_subVec_of_subset hs']

/-- Embedding `b` into a superset `s'` does not shrink its distance to `subVec · β₀`. -/
theorem norm_subVec_le_norm_subVec_fillVec {p : ℕ} {s s' : Finset (Fin p)} (hss' : s ⊆ s')
    (b : EuclideanSpace ℝ s) (β₀ : EuclideanSpace ℝ (Fin p)) :
    ‖b - subVec s β₀‖ ≤ ‖subVec s' (fillVec s b) - subVec s' β₀‖ := by
  rw [show b - subVec s β₀ = subVec s (fillVec s' (subVec s' (fillVec s b) - subVec s' β₀)) by
    ext ⟨j, hj⟩; simp [hj, hss' hj]]
  exact (norm_subVec_le s _).trans_eq (norm_fillVec s' _)

/-- Missing an active coordinate `j₀ ∈ s' \ s` forces `|β₀ j₀| ≤ ‖b_fill - subVec s' β₀‖`. -/
theorem norm_subVec_fillVec_ge_of_notMem {p : ℕ} {s s' : Finset (Fin p)}
    (b : EuclideanSpace ℝ s) (β₀ : EuclideanSpace ℝ (Fin p)) {j₀ : Fin p}
    (hj₀' : j₀ ∈ s') (hj₀s : j₀ ∉ s) :
    |β₀ j₀| ≤ ‖subVec s' (fillVec s b) - subVec s' β₀‖ := by
  simpa [hj₀s] using PiLp.norm_apply_le (subVec s' (fillVec s b) - subVec s' β₀) ⟨j₀, hj₀'⟩

/-- `patternDisagreement s s₀` equals `(symmDiff s s₀).card`. -/
theorem patternDisagreement_eq_card_symmDiff {p : ℕ} (s s₀ : Finset (Fin p)) :
    patternDisagreement s s₀ = (symmDiff s s₀).card := by
  have hdisj : Disjoint (s \ s₀) (s₀ \ s) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [patternDisagreement_def, Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]

/-- `0 < patternDisagreement s s₀ ↔ s ≠ s₀`. -/
theorem patternDisagreement_pos_iff {p : ℕ} (s s₀ : Finset (Fin p)) :
    0 < patternDisagreement s s₀ ↔ s ≠ s₀ := by
  rw [patternDisagreement_eq_card_symmDiff, Finset.card_pos, Finset.nonempty_iff_ne_empty, ne_eq]
  simp only [not_iff_not, Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false,
    not_or, not_and, not_not]
  exact ⟨fun h x ↦ ⟨fun hx ↦ (h x).1 hx, fun hx ↦ (h x).2 hx⟩,
    fun h x ↦ ⟨fun hx ↦ (h x).mp hx, fun hx ↦ (h x).mpr hx⟩⟩

/-- For `s₀.card < s.card`, `patternDisagreement s s₀ ≤ (1 + 2 * s₀.card) * (s.card - s₀.card)`. -/
theorem patternDisagreement_le_mul_card_sub {p : ℕ} {s s₀ : Finset (Fin p)}
    (hcard : s₀.card < s.card) :
    patternDisagreement s s₀ ≤ (1 + 2 * s₀.card) * (s.card - s₀.card) := by
  have hs := Finset.card_sdiff_add_card_inter s s₀
  have hs₀ := Finset.card_sdiff_add_card_inter s₀ s; rw [Finset.inter_comm] at hs₀
  have h_sdiff_le : (s₀ \ s).card ≤ s₀.card := Finset.card_le_card Finset.sdiff_subset
  rw [show patternDisagreement s s₀ = (s.card - s₀.card) + 2 * (s₀ \ s).card by
    rw [patternDisagreement_def]; omega]
  have h1 : 1 ≤ s.card - s₀.card := by omega
  nlinarith

/-- For `s₀.card < s.card`, `(s ∪ s₀).card ≤ (1 + 2 * s₀.card) * (s.card - s₀.card)`. -/
theorem card_union_le_mul_card_sub {p : ℕ} {s s₀ : Finset (Fin p)} (hcard : s₀.card < s.card) :
    (s ∪ s₀).card ≤ (1 + 2 * s₀.card) * (s.card - s₀.card) := by
  have hunion := Finset.card_union_le s s₀
  have h1 : 1 ≤ s.card - s₀.card := by omega
  have hsub : s.card = (s.card - s₀.card) + s₀.card := (Nat.sub_add_cancel hcard.le).symm
  nlinarith

/-- For `s.card ≤ s₀.card`, `patternDisagreement s s₀ ≤ 2 * s₀.card`. -/
theorem patternDisagreement_le_two_mul_card {p : ℕ} {s s₀ : Finset (Fin p)}
    (hcard : s.card ≤ s₀.card) : patternDisagreement s s₀ ≤ 2 * s₀.card := by
  rw [patternDisagreement_def]
  have h1 : (s \ s₀).card ≤ s.card := Finset.card_le_card Finset.sdiff_subset
  have h2 : (s₀ \ s).card ≤ s₀.card := Finset.card_le_card Finset.sdiff_subset
  omega

/-- Geometric-sum bound on `∑ s ∈ 𝒜.erase s₀, f ^ patternDisagreement s s₀` when
`(p : ℝ) * f ≤ 1 / 2`. -/
theorem sum_pow_patternDisagreement_le {p : ℕ} (𝒜 : Finset (Finset (Fin p)))
    (s₀ : Finset (Fin p)) {f : ℝ} (hf0 : 0 ≤ f) (hpf : (p : ℝ) * f ≤ 1 / 2) :
    ∑ s ∈ 𝒜.erase s₀, f ^ patternDisagreement s s₀ ≤ 2 * ((p : ℝ) * f) := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase s₀ (Finset.subset_univ 𝒜))
      fun _ _ _ ↦ pow_nonneg hf0 _).trans ?_
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin p))).erase s₀,
      patternDisagreement s s₀ ∈ Finset.Icc 1 p := fun s hs ↦ Finset.mem_Icc.mpr
    ⟨(patternDisagreement_pos_iff s s₀).mpr (Finset.mem_erase.mp hs).1,
      by rw [patternDisagreement_eq_card_symmDiff]
         exact (symmDiff s s₀).card_le_univ.trans_eq (Fintype.card_fin p)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hd_bd : ∀ d ∈ Finset.Icc 1 p,
      (∑ s ∈ ((Finset.univ : Finset (Finset (Fin p))).erase s₀).filter
          (fun s ↦ patternDisagreement s s₀ = d), f ^ patternDisagreement s s₀) ≤
        ((p : ℝ) * f) ^ d := fun d _ ↦ by
    set F := ((Finset.univ : Finset (Finset (Fin p))).erase s₀).filter
      (fun s ↦ patternDisagreement s s₀ = d)
    have hconst : ∑ s ∈ F, f ^ patternDisagreement s s₀ = (F.card : ℝ) * f ^ d := by
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2],
        Finset.sum_const, nsmul_eq_mul]
    have hcard : F.card ≤ p.choose d := by
      rw [show p.choose d = ((Finset.univ : Finset (Fin p)).powersetCard d).card by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
      exact Finset.card_le_card_of_injOn (fun s ↦ symmDiff s s₀)
        (fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_powersetCard_univ.mpr (by
          rw [← patternDisagreement_eq_card_symmDiff]
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2)))
        (fun _ _ _ _ h ↦ symmDiff_left_injective s₀ h)
    rw [hconst, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.trans (Nat.choose_le_pow p d))
      (pow_nonneg hf0 d)
  refine (Finset.sum_le_sum hd_bd).trans ?_
  set r : ℝ := (p : ℝ) * f
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg p) hf0
  rw [show ∑ d ∈ Finset.Icc 1 p, r ^ d = ∑ j ∈ Finset.range p, r * r ^ j from
      Finset.sum_bij (fun d _ ↦ d - 1)
        (fun d hd ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hd; omega))
        (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [Finset.mem_Icc] at hd₁ hd₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by simp⟩)
        (fun d hd ↦ by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hd).1]),
    ← Finset.mul_sum]
  have hgeom := geom_sum_mul_neg r p
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range p, r ^ j := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _
  nlinarith [pow_nonneg hr0 p, mul_nonneg hr0 hsum_nn]

/-- Complement of `spikeSlabProbOn 𝒜 · s₀` bounded by the sum of weight ratios over `𝒜.erase s₀`
whenever `s₀ ∈ 𝒜`. -/
theorem one_sub_spikeSlabProbOn_le_sum_div {n p : ℕ} {𝒜 : Finset (Finset (Fin p))} {α τ q : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    {s₀ : Finset (Fin p)} (hs₀ : s₀ ∈ 𝒜) :
    1 - spikeSlabProbOn 𝒜 α τ q X Y s₀ ≤
      ∑ s ∈ 𝒜.erase s₀,
        spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ := by
  classical
  have hsum1 := sum_spikeSlabProbOn ⟨s₀, hs₀⟩ hn hα hτ hq0 hq1 X Y
  rw [← Finset.add_sum_erase _ _ hs₀] at hsum1
  rw [show 1 - spikeSlabProbOn 𝒜 α τ q X Y s₀ = ∑ s ∈ 𝒜.erase s₀, spikeSlabProbOn 𝒜 α τ q X Y s
    by linarith]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hle1 := spikeSlabProbOn_le_one 𝒜 hn hα hτ hq0 hq1 X Y s₀
  have hdiv := spikeSlabProbOn_div_eq_weight_div (𝒜 := 𝒜) hn hα hτ hq0 hq1 X Y
    (Finset.mem_of_mem_erase hs) hs₀
  have hp_pos : 0 < spikeSlabProbOn 𝒜 α τ q X Y s₀ := by
    rw [spikeSlabProbOn_def, ite_eq_left_iff.mpr fun h ↦ absurd hs₀ h]
    exact div_pos (spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s₀)
      (Finset.sum_pos (fun s' _ ↦ spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s') ⟨s₀, hs₀⟩)
  rw [show spikeSlabProbOn 𝒜 α τ q X Y s = spikeSlabProbOn 𝒜 α τ q X Y s₀ *
      (spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀) by
    rw [← hdiv, mul_div_cancel₀ _ hp_pos.ne']]
  exact (mul_le_mul_of_nonneg_right hle1 (div_nonneg
    (spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s).le
    (spikeSlabPatternWeight_pos hn hα hτ hq0 hq1 X Y s₀).le)).trans_eq (one_mul _)

/-! ### 2. Denominator Gaussian lower bound and mode-centered upper bound -/

private lemma rpow_half_coe_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ ((k : ℝ) / 2) = (Real.sqrt x) ^ k := by
  rw [show (k : ℝ) / 2 = (1 / 2 : ℝ) * (k : ℝ) by ring, Real.rpow_mul hx, ← Real.sqrt_eq_rpow,
    Real.rpow_natCast]

private lemma weight_prefactor_mul_gaussian {τ q a : ℝ} (hq1 : q < 1) (ha : 0 < a) (k : ℕ) :
    (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ k * (Real.pi / a) ^ ((k : ℝ) / 2) =
      (q / ((1 - q) * Real.sqrt 2)) ^ k * (τ / Real.sqrt a) ^ k := by
  rw [rpow_half_coe_nat (div_nonneg Real.pi_pos.le ha.le), ← mul_pow, ← mul_pow,
    Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two]
  congr 1
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr ha).ne', (sub_pos.mpr hq1).ne']

private lemma integrable_exp_neg_restricted_sub {n p : ℕ} {α τ : ℝ} (hn : 1 ≤ n) (hα : 0 < α)
    (hτ : 0 < τ) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (s : Finset (Fin p)) (b_ref : EuclideanSpace ℝ s) :
    Integrable (fun v : EuclideanSpace ℝ s ↦ Real.exp (-(n : ℝ) * α *
      (restrictedRidgeObjective α (τ ^ 2) X Y s (b_ref + v) -
        restrictedRidgeObjective α (τ ^ 2) X Y s b_ref))) MeasureTheory.volume := by
  have hint := (integrable_exp_neg_restrictedRidgeObjective hn hα (sq_pos_of_pos hτ) X Y
    s).comp_add_left b_ref
  refine (hint.const_mul (Real.exp ((n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s
    b_ref))).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

/-- Gaussian lower bound on `spikeSlabPatternWeight` at the true support `s₀` when the restricted
sample covariance quadratic form is bounded by `M_cov` (`1 ≤ α`). -/
theorem spikeSlabPatternWeight_ge_of_quad_upper {n p : ℕ} {α τ q M_cov : ℝ}
    (hn : 1 ≤ n) (hα : 1 ≤ α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1) (hM_cov : 0 ≤ M_cov)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s₀ : Finset (Fin p))
    (hquad : ∀ v : EuclideanSpace ℝ s₀,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪subVec s₀ (X i), v⟫ ^ 2 ≤ M_cov * ‖v‖ ^ 2) :
    (q / ((1 - q) * Real.sqrt 2)) ^ s₀.card *
        (τ / Real.sqrt ((n : ℝ) * M_cov + τ ^ 2)) ^ s₀.card *
        Real.exp (-(n : ℝ) * α *
          restrictedRidgeObjective α (τ ^ 2) X Y s₀ (restrictedPosteriorMode α (τ ^ 2) X Y s₀)) ≤
      spikeSlabPatternWeight α τ q X Y s₀ := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set b_hat₀ := restrictedPosteriorMode α (τ ^ 2) X Y s₀
  set a := (n : ℝ) * M_cov + τ ^ 2
  have ha_pos : 0 < a := add_pos_of_nonneg_of_pos (mul_nonneg hn_pos.le hM_cov) (sq_pos_of_pos hτ)
  have hsqrt_le : Real.sqrt (1 + α⁻¹ ^ 2) / 2 ≤ 1 := by
    have hsq : Real.sqrt (1 + α⁻¹ ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [inv_le_one_of_one_le₀ hα, inv_nonneg.mpr hα_pos.le]⟩
    linarith
  have hmono : (Real.pi / a) ^ ((s₀.card : ℝ) / 2) ≤
      ∫ v : EuclideanSpace ℝ s₀, Real.exp (-(n : ℝ) * α *
        (restrictedRidgeObjective α (τ ^ 2) X Y s₀ (b_hat₀ + v) -
          restrictedRidgeObjective α (τ ^ 2) X Y s₀ b_hat₀)) := by
    rw [← Fintype.card_coe s₀, ← integral_exp_neg_mul_norm_sq (ι := s₀) ha_pos]
    refine integral_mono (integrable_exp_neg_mul_norm_sq (ι := s₀) ha_pos)
      (integrable_exp_neg_restricted_sub hn hα_pos hτ X Y s₀ b_hat₀) fun v ↦ Real.exp_le_exp.mpr ?_
    have hup := restrictedRidgeObjective_mode_quadratic_upper hn hα_pos (sq_pos_of_pos hτ) X Y s₀ v
    have hsum_le : ∑ i : Fin n, ⟪subVec s₀ (X i), v⟫ ^ 2 ≤ (n : ℝ) * M_cov * ‖v‖ ^ 2 := by
      have hqv := (inv_mul_le_iff₀ hn_pos).mp (hquad v); linarith
    have h1 := (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsqrt_le).trans
      hsum_le
    dsimp only [a]; linarith
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  rw [spikeSlabPatternWeight_eq_exp_mul_shifted_integral α τ q X Y s₀ b_hat₀]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  rw [← weight_prefactor_mul_gaussian hq1 ha_pos s₀.card]; ring

/-- Mode-centered Gaussian upper bound on `spikeSlabPatternWeight` for any sparsity pattern `s`. -/
theorem spikeSlabPatternWeight_le_of_mode {n p : ℕ} {α τ q : ℝ}
    (hn : 1 ≤ n) (hα : 0 < α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q < 1)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (s : Finset (Fin p)) :
    spikeSlabPatternWeight α τ q X Y s ≤
      (q / ((1 - q) * Real.sqrt 2)) ^ s.card *
        Real.exp (-(n : ℝ) * α *
          restrictedRidgeObjective α (τ ^ 2) X Y s (restrictedPosteriorMode α (τ ^ 2) X Y s)) := by
  set b_hat := restrictedPosteriorMode α (τ ^ 2) X Y s; have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hint_le : (∫ v : EuclideanSpace ℝ s, Real.exp (-(n : ℝ) * α *
      (restrictedRidgeObjective α (τ ^ 2) X Y s (b_hat + v) -
        restrictedRidgeObjective α (τ ^ 2) X Y s b_hat))) ≤
      (Real.pi / τ ^ 2) ^ ((s.card : ℝ) / 2) := by
    rw [← Fintype.card_coe s, ← integral_exp_neg_mul_norm_sq (ι := s) hτ2]
    refine integral_mono (integrable_exp_neg_restricted_sub hn hα hτ X Y s b_hat)
      (integrable_exp_neg_mul_norm_sq (ι := s) hτ2) fun v ↦ Real.exp_le_exp.mpr ?_
    linarith [restrictedRidgeObjective_mode_quadratic_lower hn hα hτ2 X Y s v]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  rw [spikeSlabPatternWeight_eq_exp_mul_shifted_integral α τ q X Y s b_hat]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  have hw := weight_prefactor_mul_gaussian (τ := τ) hq1 hτ2 s.card
  rw [Real.sqrt_sq hτ.le, div_self hτ.ne', one_pow, mul_one] at hw; rw [← hw]; ring

/-! ### 3. Deterministic Taylor / sphere-barrier lower bound on supersets -/

/-- Quadratic-minus-linear Taylor lower bound around `subVec s_tilde β₀` on the ball
`‖w‖ ≤ α / √2` whenever `trueSupport β₀ ⊆ s_tilde` and `1 ≤ α`. -/
theorem restrictedRidgeObjective_taylor_lower_of_curv_score {n p : ℕ} {α τ_sq c_curv η_score : ℝ}
    (hn : 1 ≤ n) (hα : 1 ≤ α) (hτ : 0 ≤ τ_sq)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (s_tilde : Finset (Fin p)) (hsupp : trueSupport β₀ ⊆ s_tilde)
    (hY : ∀ i : Fin n, Y i = ⟪X i, β₀⟫ + ε i)
    (hcurv : ∀ u : EuclideanSpace ℝ s_tilde, ‖u‖ = 1 →
      c_curv ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + 2 * (ε i) ^ 2 + 2 * ⟪subVec s_tilde (X i), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ⟪subVec s_tilde (X i), u⟫ ^ 2)
    (hscore : ∀ u : EuclideanSpace ℝ s_tilde, ‖u‖ = 1 →
      |(1 / ((n : ℝ) * α)) *
        ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s_tilde (X i), u⟫| ≤ η_score)
    {w : EuclideanSpace ℝ s_tilde} (hw : ‖w‖ ≤ α / Real.sqrt 2) :
    (c_curv / 2) * (n : ℝ) * ‖w‖ ^ 2 -
        (n : ℝ) * α * (η_score + 2 * τ_sq / ((n : ℝ) * α) * ‖β₀‖) * ‖w‖ ≤
      (n : ℝ) * α *
        (restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀ + w) -
          restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀)) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hw0 : w = 0
  · simp [hw0]
  set r : ℝ := ‖w‖; have hr_pos : 0 < r := norm_pos_iff.mpr hw0
  let u : EuclideanSpace ℝ s_tilde := r⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  have hwu : w = r • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hsub := restrictedRidgeObjective_sub_lower_bound hn hα_pos hτ X Y β₀ ε hsupp hY w
  have hscore_w : -(1 / ((n : ℝ) * α)) *
      ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s_tilde (X i), w⟫ ≥ -r * η_score := by
    have hsum_w : ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s_tilde (X i), w⟫ =
        r * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s_tilde (X i), u⟫ := by
      rw [hwu, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]; ring
    have hsc := (abs_le.mp (hscore u hu)).2
    rw [hsum_w]; nlinarith [mul_le_mul_of_nonneg_left hsc hr_pos.le]
  have hαinv_sq : 2 * α⁻¹ ^ 2 ≤ 2 := by
    nlinarith [inv_le_one_of_one_le₀ hα, inv_nonneg.mpr hα_pos.le]
  have hw_sq : 2 * α⁻¹ ^ 2 * r ^ 2 ≤ 1 := by
    have hr2 : r ^ 2 ≤ α ^ 2 / 2 := (pow_le_pow_left₀ hr_pos.le hw 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt zero_le_two])
    exact (mul_le_mul_of_nonneg_left hr2 (by positivity)).trans_eq (by field_simp [hα_pos.ne'])
  have hcurv_sum : c_curv * (n : ℝ) * r ^ 2 ≤
      ∑ i : Fin n, (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪subVec s_tilde (X i), w⟫ ^ 2) ^
        (-(3 / 2 : ℝ)) * ⟪subVec s_tilde (X i), w⟫ ^ 2 := by
    have hterm : (n : ℝ) * c_curv ≤ ∑ i : Fin n,
        (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪subVec s_tilde (X i), w⟫ ^ 2) ^
          (-(3 / 2 : ℝ)) * ⟪subVec s_tilde (X i), u⟫ ^ 2 := by
      refine ((le_inv_mul_iff₀ hn_pos).mp (hcurv u hu)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hinner_w : ⟪subVec s_tilde (X i), w⟫ ^ 2 = r ^ 2 * ⟪subVec s_tilde (X i), u⟫ ^ 2 := by
        rw [hwu, inner_smul_right, mul_pow]
      have hbase : 1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪subVec s_tilde (X i), w⟫ ^ 2 ≤
          1 + 2 * (ε i) ^ 2 + 2 * ⟪subVec s_tilde (X i), u⟫ ^ 2 := by
        rw [hinner_w]; nlinarith [sq_nonneg (ε i), sq_nonneg ⟪subVec s_tilde (X i), u⟫]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)) (sq_nonneg _)
    calc c_curv * (n : ℝ) * r ^ 2 = r ^ 2 * ((n : ℝ) * c_curv) := by ring
      _ ≤ r ^ 2 * _ := mul_le_mul_of_nonneg_left hterm (sq_nonneg r)
      _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hwu, inner_smul_right, mul_pow]; ring
  have hsqrt1 : 1 ≤ Real.sqrt (1 + α⁻¹ ^ 2) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [sq_nonneg α⁻¹])
  have hcurv_term : (c_curv / (2 * α)) * r ^ 2 ≤
      (Real.sqrt (1 + α⁻¹ ^ 2) / (2 * (n : ℝ) * α)) * ∑ i : Fin n,
        (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪subVec s_tilde (X i), w⟫ ^ 2) ^
          (-(3 / 2 : ℝ)) * ⟪subVec s_tilde (X i), w⟫ ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i : Fin n,
        (1 + 2 * α⁻¹ ^ 2 * (ε i) ^ 2 + 2 * α⁻¹ ^ 2 * ⟪subVec s_tilde (X i), w⟫ ^ 2) ^
          (-(3 / 2 : ℝ)) * ⟪subVec s_tilde (X i), w⟫ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    have hhm := mul_le_mul_of_nonneg_left (hcurv_sum.trans (le_mul_of_one_le_left hsum_nn hsqrt1))
      (by positivity : 0 ≤ (2 * (n : ℝ) * α)⁻¹)
    refine (le_of_eq ?_).trans (hhm.trans_eq ?_) <;> field_simp [hn_pos.ne', hα_pos.ne']
  have hτ_nn : 0 ≤ (τ_sq / ((n : ℝ) * α)) * r ^ 2 := by positivity
  have hcomb : -r * η_score - (2 * τ_sq / ((n : ℝ) * α)) * r * ‖β₀‖ + (c_curv / (2 * α)) * r ^ 2 ≤
      restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀ + w) -
        restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀) := by
    dsimp only [r] at hscore_w hcurv_term hτ_nn ⊢; linarith [hsub, hscore_w, hcurv_term, hτ_nn]
  refine (le_of_eq (by dsimp only [r]; field_simp [hn_pos.ne', hα_pos.ne']; ring)).trans
    (mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (n : ℝ) * α))

private lemma taylor_complete_square {c n α L r : ℝ} (hc : 0 < c) (hn : 0 < n) :
    (c / 4) * n * r ^ 2 - n * α ^ 2 * L ^ 2 / c ≤ (c / 2) * n * r ^ 2 - n * α * L * r := by
  have hdiv : 0 ≤ (c * n * r - 2 * n * α * L) ^ 2 / (4 * c * n) := by positivity
  linarith [show (c * n * r - 2 * n * α * L) ^ 2 / (4 * c * n) = ((c / 2) * n * r ^ 2 -
    n * α * L * r) - ((c / 4) * n * r ^ 2 - n * α ^ 2 * L ^ 2 / c) by
      field_simp [hc.ne', hn.ne']; ring]

private lemma taylor_sphere_and_mode_bounds {n p : ℕ} {α τ_sq c_curv η_score : ℝ}
    (hn : 1 ≤ n) (hα : 1 ≤ α) (hτ : 0 < τ_sq) (hc_pos : 0 < c_curv) (hη_nn : 0 ≤ η_score)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (s_tilde : Finset (Fin p)) (hsupp : trueSupport β₀ ⊆ s_tilde)
    (hY : ∀ i : Fin n, Y i = ⟪X i, β₀⟫ + ε i)
    (hcurv : ∀ u : EuclideanSpace ℝ s_tilde, ‖u‖ = 1 →
      c_curv ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + 2 * (ε i) ^ 2 + 2 * ⟪subVec s_tilde (X i), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ⟪subVec s_tilde (X i), u⟫ ^ 2)
    (hscore : ∀ u : EuclideanSpace ℝ s_tilde, ‖u‖ = 1 →
      |(1 / ((n : ℝ) * α)) *
        ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s_tilde (X i), u⟫| ≤ η_score)
    (hlin_small : η_score + 2 * τ_sq / ((n : ℝ) * α) * ‖β₀‖ ≤ c_curv / 8) :
    (∀ w : EuclideanSpace ℝ s_tilde, α / Real.sqrt 2 ≤ ‖w‖ →
      (c_curv / 8) * (n : ℝ) * α ^ 2 ≤ (n : ℝ) * α *
        (restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀ + w) -
          restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀))) ∧
    (-(n : ℝ) * α ^ 2 * (η_score + 2 * τ_sq / ((n : ℝ) * α) * ‖β₀‖) ^ 2 / c_curv ≤
      (n : ℝ) * α *
        (restrictedRidgeObjective α τ_sq X Y s_tilde (restrictedPosteriorMode α τ_sq X Y s_tilde) -
          restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀))) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set L := η_score + 2 * τ_sq / ((n : ℝ) * α) * ‖β₀‖
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  set r0 := α / Real.sqrt 2
  have hr0_pos : 0 < r0 := div_pos hα_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsphere : ∀ u : EuclideanSpace ℝ s_tilde, ‖u‖ = 1 →
      (c_curv / 8) * α ≤ restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀ + r0 • u) -
        restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀) := fun u hu ↦ by
    have hnorm : ‖r0 • u‖ = r0 := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr0_pos.le]
    have htay := restrictedRidgeObjective_taylor_lower_of_curv_score hn hα hτ.le X Y β₀ ε
      s_tilde hsupp hY hcurv hscore (w := r0 • u) (by rw [hnorm])
    rw [hnorm] at htay
    have hquad_r0 : (c_curv / 2) * (n : ℝ) * r0 ^ 2 = (c_curv / 4) * (n : ℝ) * α ^ 2 := by
      dsimp [r0]; rw [div_pow, Real.sq_sqrt zero_le_two]; ring
    have hlin_r0 : (n : ℝ) * α * L * r0 ≤ (c_curv / 8) * (n : ℝ) * α ^ 2 := by
      have hL1 := (div_le_self hL_nn hs2).trans hlin_small
      calc (n : ℝ) * α * L * (α / Real.sqrt 2) = (n : ℝ) * α ^ 2 * (L / Real.sqrt 2) := by ring
        _ ≤ (n : ℝ) * α ^ 2 * (c_curv / 8) := mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = (c_curv / 8) * (n : ℝ) * α ^ 2 := by ring
    have hna : (c_curv / 8) * (n : ℝ) * α ^ 2 ≤ (n : ℝ) * α *
        (restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀ + r0 • u) -
          restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀)) := by
      dsimp only [L] at hlin_r0; linarith
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hna (by positivity :
      0 ≤ ((n : ℝ) * α)⁻¹)).trans_eq ?_) <;> field_simp [hn_pos.ne', hα_pos.ne']
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · have hw' : r0 ≤ ‖(subVec s_tilde β₀ + w) - subVec s_tilde β₀‖ := by simpa [r0] using hw
    have hray := restrictedRidgeObjective_sub_ge_of_sphere hα_pos hτ.le X Y s_tilde
      (b₀ := subVec s_tilde β₀) hr0_pos (by positivity : 0 ≤ (c_curv / 8) * α) hsphere hw'
    have hmul := mul_le_mul_of_nonneg_left hray (by positivity : 0 ≤ (n : ℝ) * α)
    linarith [show (n : ℝ) * α * ((c_curv / 8) * α) = (c_curv / 8) * (n : ℝ) * α ^ 2 by ring]
  · have hstrict : ∀ u : EuclideanSpace ℝ s_tilde, ‖u‖ = 1 →
        restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀) <
          restrictedRidgeObjective α τ_sq X Y s_tilde (subVec s_tilde β₀ + r0 • u) :=
      fun u hu ↦ by linarith [hsphere u hu, show (0 : ℝ) < (c_curv / 8) * α by positivity]
    set b_hat := restrictedPosteriorMode α τ_sq X Y s_tilde
    have htay := restrictedRidgeObjective_taylor_lower_of_curv_score hn hα hτ.le X Y β₀ ε
      s_tilde hsupp hY hcurv hscore (w := b_hat - subVec s_tilde β₀)
      (norm_restrictedPosteriorMode_sub_le_of_sphere hn hα_pos hτ X Y s_tilde hr0_pos hstrict)
    have hcs := taylor_complete_square hc_pos hn_pos (α := α) (L := L)
      (r := ‖b_hat - subVec s_tilde β₀‖)
    have hquad_nn : 0 ≤ (c_curv / 4) * (n : ℝ) * ‖b_hat - subVec s_tilde β₀‖ ^ 2 := by positivity
    have hneg_eq : -(n : ℝ) * α ^ 2 * L ^ 2 / c_curv =
        -((n : ℝ) * α ^ 2 * L ^ 2 / c_curv) := by ring
    rw [add_sub_cancel] at htay; dsimp only [L] at hcs hneg_eq ⊢; linarith

/-! ### 4. Unified weight-ratio bounds for Cases I/III and Cases II/IV -/

private lemma continuous_subVec_fillVec_sub {p : ℕ} (s s_tilde : Finset (Fin p))
    (b₀_tilde : EuclideanSpace ℝ s_tilde) :
    Continuous (fun b : EuclideanSpace ℝ s ↦ subVec s_tilde (fillVec s b) - b₀_tilde) := by
  have hf1 : Continuous (fillVec s) := by
    rw [show fillVec s = fun b ↦
        WithLp.toLp 2 (fun j : Fin p ↦ if hj : j ∈ s then b ⟨j, hj⟩ else 0) from
      funext (fillVec_def s)]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      by_cases hj : j ∈ s
      · simp only [hj, ↓reduceDIte]
        exact (continuous_apply (⟨j, hj⟩ : s)).comp (PiLp.continuous_ofLp 2 _)
      · simp only [hj, ↓reduceDIte]; exact continuous_const)
  have hf2 : Continuous (subVec s_tilde) := by
    rw [show subVec s_tilde = fun a ↦ WithLp.toLp 2 (fun j : s_tilde ↦ a j.1) from
      funext (subVec_def s_tilde)]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_apply j.1).comp (PiLp.continuous_ofLp 2 _))
  exact (hf2.comp hf1).sub continuous_const

private lemma q_div_one_sub_mul_sqrt2_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (k : ℕ) :
    (q / ((1 - q) * Real.sqrt 2)) ^ k * (Real.sqrt 2) ^ k ≤ (2 * q) ^ k := by
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq1 (by norm_num)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [show q / ((1 - q) * Real.sqrt 2) * Real.sqrt 2 = q / (1 - q) by field_simp [hsq2],
    div_le_iff₀ (sub_pos.mpr hq_lt1)]
  nlinarith

private lemma card_gt_algebra {n k₀ k : ℕ} {τ q M_cov c_curv R_B R_e E₀ W_s W_s₀ S_val : ℝ}
    (hn : 1 ≤ n) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hM_cov : 0 ≤ M_cov) (hc_pos : 0 < c_curv) (hRB : 0 ≤ R_B) (hRe : 0 ≤ R_e)
    (hE₀ : 0 < E₀) (hWs_nn : 0 ≤ W_s) (hk : k₀ < k)
    (hτ_n : τ / Real.sqrt ((c_curv / 4) * (n : ℝ)) ≤ Real.sqrt 2)
    (hexp_n : (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) ^ k₀ * R_e ≤ 1)
    (hden : (q / ((1 - q) * Real.sqrt 2)) ^ k₀ *
      (τ / Real.sqrt ((n : ℝ) * M_cov + τ ^ 2)) ^ k₀ * E₀ ≤ W_s₀)
    (hnum : W_s ≤ (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ k * S_val *
      (R_B * ((Real.pi / ((c_curv / 4) * (n : ℝ))) ^ ((k : ℝ) / 2) +
        R_e * (Real.pi / (τ ^ 2 / 2)) ^ ((k : ℝ) / 2))))
    (hS_le : S_val ≤ E₀) :
    W_s / W_s₀ ≤
      ((Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4))) ^ k₀ + 1) * (2 * q) ^ (k - k₀) * R_B := by
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq1 (by norm_num)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_den : 0 < (n : ℝ) * M_cov + τ ^ 2 := by positivity
  set a_q := q / ((1 - q) * Real.sqrt 2)
  set b_τ := τ / Real.sqrt ((n : ℝ) * M_cov + τ ^ 2)
  set c_n := τ / Real.sqrt ((c_curv / 4) * (n : ℝ))
  set S_cov := Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4))
  have hWden_pos : 0 < a_q ^ k₀ * b_τ ^ k₀ * E₀ := by positivity
  have hw1 := weight_prefactor_mul_gaussian (τ := τ) (q := q) hq_lt1
    (by positivity : 0 < (c_curv / 4) * (n : ℝ)) k
  have hw2 := weight_prefactor_mul_gaussian (τ := τ) (q := q) hq_lt1
    (by positivity : 0 < τ ^ 2 / 2) k
  rw [show τ / Real.sqrt (τ ^ 2 / 2) = Real.sqrt 2 by
    rw [Real.sqrt_div (sq_nonneg τ), Real.sqrt_sq hτ.le]; field_simp [hτ.ne']] at hw2
  have hnum_tot : W_s ≤ E₀ * R_B * (a_q ^ k * c_n ^ k + R_e * a_q ^ k * (Real.sqrt 2) ^ k) := by
    have h1 := hnum.trans_eq (by
      rw [show (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ k * S_val *
            (R_B * ((Real.pi / ((c_curv / 4) * (n : ℝ))) ^ ((k : ℝ) / 2) +
              R_e * (Real.pi / (τ ^ 2 / 2)) ^ ((k : ℝ) / 2))) =
          S_val * R_B * ((q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ k *
              (Real.pi / ((c_curv / 4) * (n : ℝ))) ^ ((k : ℝ) / 2) +
            R_e * ((q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ k *
              (Real.pi / (τ ^ 2 / 2)) ^ ((k : ℝ) / 2))) by ring, hw1, hw2])
    refine h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS_le hRB)
      (by positivity)).trans_eq ?_)
    dsimp only [a_q, c_n]; ring
  have hdiv1 := div_le_div_of_nonneg_left hWs_nn hWden_pos hden
  have hdiv2 : W_s / (a_q ^ k₀ * b_τ ^ k₀ * E₀) ≤
      R_B * (a_q ^ (k - k₀) * (c_n / b_τ) ^ k₀ * c_n ^ (k - k₀) +
        a_q ^ (k - k₀) * (Real.sqrt 2 / b_τ) ^ k₀ * R_e * (Real.sqrt 2) ^ (k - k₀)) := by
    refine (div_le_div_of_nonneg_right hnum_tot hWden_pos.le).trans_eq ?_
    have hsp (x : ℝ) : x ^ k = x ^ k₀ * x ^ (k - k₀) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
    have hb0 : b_τ ≠ 0 := by positivity
    have hbc : (c_n / b_τ) ^ k₀ * b_τ ^ k₀ = c_n ^ k₀ := by rw [← mul_pow, div_mul_cancel₀ _ hb0]
    have hbs : (Real.sqrt 2 / b_τ) ^ k₀ * b_τ ^ k₀ = (Real.sqrt 2) ^ k₀ := by
      rw [← mul_pow, div_mul_cancel₀ _ hb0]
    rw [hsp a_q, hsp c_n, hsp (Real.sqrt 2), div_eq_iff hWden_pos.ne']
    calc E₀ * R_B * (a_q ^ k₀ * a_q ^ (k - k₀) * (c_n ^ k₀ * c_n ^ (k - k₀)) +
            R_e * (a_q ^ k₀ * a_q ^ (k - k₀)) * ((Real.sqrt 2) ^ k₀ * (Real.sqrt 2) ^ (k - k₀)))
        = R_B * (a_q ^ (k - k₀) * ((c_n / b_τ) ^ k₀ * b_τ ^ k₀) * c_n ^ (k - k₀) * a_q ^ k₀ * E₀ +
            a_q ^ (k - k₀) * ((Real.sqrt 2 / b_τ) ^ k₀ * b_τ ^ k₀) * R_e *
              (Real.sqrt 2) ^ (k - k₀) * a_q ^ k₀ * E₀) := by rw [hbc, hbs]; ring
      _ = _ := by ring
  have hsqrt_cov : c_n / b_τ ≤ S_cov := by
    have hcb : c_n / b_τ =
        Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / Real.sqrt ((c_curv / 4) * (n : ℝ)) := by
      dsimp only [c_n, b_τ]
      field_simp [hτ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < (c_curv / 4) * (n : ℝ))).ne',
        (Real.sqrt_pos.mpr hM_den).ne']
    rw [hcb, ← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have h1 : (n : ℝ) * M_cov + τ ^ 2 ≤ (n : ℝ) * (M_cov + τ ^ 2) := by
      nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ c_curv / 4 by positivity)]
  have hqpow := q_div_one_sub_mul_sqrt2_le hq0 hq1 (k - k₀)
  have hterm1 : a_q ^ (k - k₀) * (c_n / b_τ) ^ k₀ * c_n ^ (k - k₀) ≤
      S_cov ^ k₀ * (2 * q) ^ (k - k₀) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hsqrt_cov k₀) (show 0 ≤ a_q ^ (k - k₀) by positivity))
      (pow_le_pow_left₀ (by positivity) hτ_n (k - k₀)) (by positivity) (by positivity)
    calc _ ≤ a_q ^ (k - k₀) * S_cov ^ k₀ * (Real.sqrt 2) ^ (k - k₀) := h1
      _ = S_cov ^ k₀ * (a_q ^ (k - k₀) * (Real.sqrt 2) ^ (k - k₀)) := by ring
      _ ≤ S_cov ^ k₀ * (2 * q) ^ (k - k₀) := mul_le_mul_of_nonneg_left hqpow (by positivity)
  have hterm2 : a_q ^ (k - k₀) * (Real.sqrt 2 / b_τ) ^ k₀ * R_e * (Real.sqrt 2) ^ (k - k₀) ≤
      (2 * q) ^ (k - k₀) := by
    rw [show Real.sqrt 2 / b_τ = Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ by
      dsimp only [b_τ]; field_simp [hτ.ne']]
    calc _ = ((Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) ^ k₀ * R_e) *
          (a_q ^ (k - k₀) * (Real.sqrt 2) ^ (k - k₀)) := by ring
      _ ≤ 1 * (2 * q) ^ (k - k₀) := mul_le_mul hexp_n hqpow (by positivity) zero_le_one
      _ = _ := one_mul _
  calc W_s / W_s₀ ≤ W_s / (a_q ^ k₀ * b_τ ^ k₀ * E₀) := hdiv1
    _ ≤ R_B * (a_q ^ (k - k₀) * (c_n / b_τ) ^ k₀ * c_n ^ (k - k₀) +
        a_q ^ (k - k₀) * (Real.sqrt 2 / b_τ) ^ k₀ * R_e * (Real.sqrt 2) ^ (k - k₀)) := hdiv2
    _ ≤ R_B * (S_cov ^ k₀ * (2 * q) ^ (k - k₀) + (2 * q) ^ (k - k₀)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hRB
    _ = (S_cov ^ k₀ + 1) * (2 * q) ^ (k - k₀) * R_B := by ring

/-- Unified Case I & Case III deterministic weight-ratio bound for `s₀.card < s.card`. -/
theorem spikeSlabPatternWeight_div_le_of_card_gt {n p : ℕ}
    {α τ q M_cov c_curv η_score : ℝ}
    (hn : 1 ≤ n) (hα : 1 ≤ α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hM_cov : 0 ≤ M_cov) (hc_pos : 0 < c_curv) (hη_nn : 0 ≤ η_score)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    {s s₀ : Finset (Fin p)} (hsupp : trueSupport β₀ ⊆ s₀) (hcard : s₀.card < s.card)
    (hY : ∀ i : Fin n, Y i = ⟪X i, β₀⟫ + ε i)
    (hquad : ∀ v : EuclideanSpace ℝ s₀,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪subVec s₀ (X i), v⟫ ^ 2 ≤ M_cov * ‖v‖ ^ 2)
    (hcurv : ∀ u : EuclideanSpace ℝ ↥(s ∪ s₀), ‖u‖ = 1 →
      c_curv ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + 2 * (ε i) ^ 2 + 2 * ⟪subVec (s ∪ s₀) (X i), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ⟪subVec (s ∪ s₀) (X i), u⟫ ^ 2)
    (hscore : ∀ u : EuclideanSpace ℝ ↥(s ∪ s₀), ‖u‖ = 1 →
      |(1 / ((n : ℝ) * α)) *
        ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec (s ∪ s₀) (X i), u⟫| ≤ η_score)
    (hlin_small : η_score + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖ ≤ c_curv / 8)
    (hτ_n : τ / Real.sqrt ((c_curv / 4) * (n : ℝ)) ≤ Real.sqrt 2)
    (hexp_n : (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) ^ s₀.card *
      Real.exp (-(c_curv / 16) * (n : ℝ) * α ^ 2) ≤ 1) :
    spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ ≤
      ((Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4))) ^ s₀.card + 1) *
        (2 * q) ^ (s.card - s₀.card) *
        Real.exp ((n : ℝ) * α ^ 2 * (η_score + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 /
          c_curv) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ; have hq_lt1 : q < 1 := lt_of_le_of_lt hq1 (by norm_num)
  set s_tilde := s ∪ s₀; have hss_tilde : s ⊆ s_tilde := Finset.subset_union_left
  have hsupp_tilde : trueSupport β₀ ⊆ s_tilde := hsupp.trans Finset.subset_union_right
  set b₀_s := subVec s β₀; set b₀_s₀ := subVec s₀ β₀; set b₀_tilde := subVec s_tilde β₀
  set b_hat_s := restrictedPosteriorMode α (τ ^ 2) X Y s
  set b_hat_s₀ := restrictedPosteriorMode α (τ ^ 2) X Y s₀
  set L := η_score + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖
  set B_lin := (n : ℝ) * α ^ 2 * L ^ 2 / c_curv
  obtain ⟨hray_out, hmode_tilde⟩ := taylor_sphere_and_mode_bounds hn hα hτ2 hc_pos hη_nn X Y β₀ ε
    s_tilde hsupp_tilde hY hcurv hscore hlin_small
  set A : Set (EuclideanSpace ℝ s) :=
    {b | ‖subVec s_tilde (fillVec s b) - b₀_tilde‖ ≤ α / Real.sqrt 2}
  have hA_meas : MeasurableSet A := (isClosed_le
    (continuous_subVec_fillVec_sub s s_tilde b₀_tilde).norm continuous_const).measurableSet
  set F : EuclideanSpace ℝ s → ℝ := fun b ↦ Real.exp (-(n : ℝ) * α *
    (restrictedRidgeObjective α (τ ^ 2) X Y s b -
      restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀))
  have hF_int : Integrable F MeasureTheory.volume := by
    refine ((integrable_exp_neg_restrictedRidgeObjective hn hα_pos hτ2 X Y s).const_mul
      (Real.exp ((n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀))).congr
      (Filter.Eventually.of_forall fun b ↦ ?_)
    dsimp only [F]; rw [← Real.exp_add]; congr 1; ring
  have hQ₀_eq :=
    restrictedRidgeObjective_subVec_eq_of_subset α (τ ^ 2) X Y β₀ hsupp hsupp_tilde
  have hIntA : ∫ b in A, F b ≤
      Real.exp B_lin * (Real.pi / ((c_curv / 4) * (n : ℝ))) ^ ((s.card : ℝ) / 2) := by
    set gA : EuclideanSpace ℝ s → ℝ := fun b ↦
      Real.exp B_lin * Real.exp (-((c_curv / 4) * (n : ℝ)) * ‖b - b₀_s‖ ^ 2)
    have hgA_int : Integrable gA MeasureTheory.volume :=
      ((integrable_exp_neg_mul_norm_sq (ι := s)
        (by positivity : 0 < (c_curv / 4) * (n : ℝ))).comp_sub_right b₀_s).const_mul _
    refine (setIntegral_mono_on hF_int.integrableOn hgA_int.integrableOn hA_meas
        fun b hb ↦ ?_).trans
      ((setIntegral_le_integral hgA_int (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq ?_)
    · have hQ_eq := restrictedRidgeObjective_sub_eq_superset α (τ ^ 2) X Y hss_tilde b
      have htay := restrictedRidgeObjective_taylor_lower_of_curv_score hn hα hτ2.le X Y β₀ ε
        s_tilde hsupp_tilde hY hcurv hscore hb
      rw [add_sub_cancel] at htay
      have hcs := taylor_complete_square hc_pos hn_pos (α := α) (L := L)
        (r := ‖subVec s_tilde (fillVec s b) - b₀_tilde‖)
      have hsq_le : ‖b - b₀_s‖ ^ 2 ≤ ‖subVec s_tilde (fillVec s b) - b₀_tilde‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_subVec_le_norm_subVec_fillVec hss_tilde b β₀) 2
      have hq_quad : (c_curv / 4) * (n : ℝ) * ‖b - b₀_s‖ ^ 2 - B_lin ≤ (n : ℝ) * α *
          (restrictedRidgeObjective α (τ ^ 2) X Y s b -
            restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀) := by
        rw [hQ_eq, hQ₀_eq]; dsimp only [B_lin, L, b₀_tilde] at hcs ⊢
        nlinarith [show 0 ≤ (c_curv / 4) * (n : ℝ) by positivity]
      dsimp only [F, gA]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    · dsimp only [gA]
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun b ↦ Real.exp (-((c_curv / 4) * (n : ℝ)) * ‖b‖ ^ 2)) b₀_s,
        integral_exp_neg_mul_norm_sq (by positivity : 0 < (c_curv / 4) * (n : ℝ)),
        Fintype.card_coe]
  have hIntAc : ∫ b in Aᶜ, F b ≤ Real.exp (-(c_curv / 16) * (n : ℝ) * α ^ 2 + B_lin) *
      (Real.pi / (τ ^ 2 / 2)) ^ ((s.card : ℝ) / 2) := by
    set C_out := -(c_curv / 16) * (n : ℝ) * α ^ 2 + B_lin
    set gAc : EuclideanSpace ℝ s → ℝ := fun b ↦
      Real.exp C_out * Real.exp (-(τ ^ 2 / 2) * ‖b - b_hat_s‖ ^ 2)
    have hgAc_int : Integrable gAc MeasureTheory.volume :=
      ((integrable_exp_neg_mul_norm_sq (ι := s)
        (by positivity : 0 < τ ^ 2 / 2)).comp_sub_right b_hat_s).const_mul _
    refine (setIntegral_mono_on hF_int.integrableOn hgAc_int.integrableOn hA_meas.compl
      fun b hb ↦ ?_).trans ((setIntegral_le_integral hgAc_int (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq ?_)
    · have hw_gt : α / Real.sqrt 2 < ‖subVec s_tilde (fillVec s b) - b₀_tilde‖ := by
        simpa [A, not_le] using hb
      have h1 := hray_out (subVec s_tilde (fillVec s b) - b₀_tilde) hw_gt.le
      rw [add_sub_cancel, ← restrictedRidgeObjective_sub_eq_superset α (τ ^ 2) X Y hss_tilde b,
        ← hQ₀_eq] at h1
      have hq_low :=
        restrictedRidgeObjective_mode_quadratic_lower hn hα_pos hτ2 X Y s (b - b_hat_s)
      rw [add_sub_cancel] at hq_low
      have hmono_mode := restrictedRidgeObjective_mode_mono_of_subset hn hα_pos hτ2 X Y hss_tilde
      have hdiff_mode : -B_lin ≤ (n : ℝ) * α * (restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s -
          restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀) := by
        have hdiff := mul_le_mul_of_nonneg_left (show restrictedRidgeObjective α (τ ^ 2) X Y s_tilde
              (restrictedPosteriorMode α (τ ^ 2) X Y s_tilde) - restrictedRidgeObjective α (τ ^ 2)
              X Y s_tilde (subVec s_tilde β₀) ≤ restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s -
              restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀ by
            rw [hQ₀_eq]; exact sub_le_sub_right hmono_mode _) (by positivity : 0 ≤ (n : ℝ) * α)
        have hneg_eq : -B_lin =
            -(n : ℝ) * α ^ 2 * (η_score + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 / c_curv := by
          dsimp only [B_lin, L]; ring
        linarith [hmode_tilde, hdiff, hneg_eq]
      have hB_nn : 0 ≤ B_lin := by dsimp only [B_lin, L]; positivity
      have hadd : (n : ℝ) * α * (restrictedRidgeObjective α (τ ^ 2) X Y s b -
            restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀) =
          (n : ℝ) * α * (restrictedRidgeObjective α (τ ^ 2) X Y s b -
            restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s) +
          (n : ℝ) * α * (restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s -
            restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀) := by ring
      dsimp only [F, gAc, C_out]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    · dsimp only [gAc]
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun b ↦ Real.exp (-(τ ^ 2 / 2) * ‖b‖ ^ 2)) b_hat_s,
        integral_exp_neg_mul_norm_sq (by positivity : 0 < τ ^ 2 / 2), Fintype.card_coe]
  have hnum_bd : spikeSlabPatternWeight α τ q X Y s ≤
      (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ s.card *
        Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀) *
        (Real.exp B_lin * ((Real.pi / ((c_curv / 4) * (n : ℝ))) ^ ((s.card : ℝ) / 2) +
          Real.exp (-(c_curv / 16) * (n : ℝ) * α ^ 2) *
            (Real.pi / (τ ^ 2 / 2)) ^ ((s.card : ℝ) / 2))) := by
    have hsum_int : ∫ b : EuclideanSpace ℝ s, F b ≤
        Real.exp B_lin * ((Real.pi / ((c_curv / 4) * (n : ℝ))) ^ ((s.card : ℝ) / 2) +
          Real.exp (-(c_curv / 16) * (n : ℝ) * α ^ 2) *
            (Real.pi / (τ ^ 2 / 2)) ^ ((s.card : ℝ) / 2)) := by
      rw [(integral_add_compl hA_meas hF_int).symm, mul_add, ← mul_assoc,
        mul_comm (Real.exp B_lin) (Real.exp _), ← Real.exp_add]
      exact add_le_add hIntA hIntAc
    have hnum_eq : spikeSlabPatternWeight α τ q X Y s =
        (q * τ / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ s.card *
          Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀) *
          ∫ b : EuclideanSpace ℝ s, F b := by
      rw [spikeSlabPatternWeight_def, mul_assoc]; congr 1
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
      dsimp only [F]; rw [← Real.exp_add]; congr 1; ring
    exact hnum_eq ▸ mul_le_mul_of_nonneg_left hsum_int (by positivity)
  have hmin_s₀ := isMinOn_restrictedPosteriorMode hn hα_pos hτ2 X Y s₀ (a := b₀_s₀) trivial
  exact card_gt_algebra hn hτ hq0 hq1 hM_cov hc_pos (Real.exp_nonneg _) (Real.exp_nonneg _)
    (Real.exp_pos _) (spikeSlabPatternWeight_pos hn hα_pos hτ hq0 hq_lt1 X Y s).le hcard hτ_n
    hexp_n (spikeSlabPatternWeight_ge_of_quad_upper hn hα hτ hq0 hq_lt1 hM_cov X Y s₀ hquad)
    hnum_bd (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmin_s₀ (by nlinarith)))

/-- Unified Case II & Case IV deterministic weight-ratio bound for `s ≠ s₀`, `s.card ≤ s₀.card`. -/
theorem spikeSlabPatternWeight_div_le_of_card_le {n p : ℕ}
    {α τ q M_cov c_curv η_score S_min : ℝ}
    (hn : 1 ≤ n) (hα : Real.sqrt 2 ≤ α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hM_cov : 0 ≤ M_cov) (hc_pos : 0 < c_curv) (hS_pos : 0 < S_min) (hS_le : S_min ≤ 1)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    {s s₀ : Finset (Fin p)} (hsupp : trueSupport β₀ ⊆ s₀) (hne : s ≠ s₀)
    (hcard : s.card ≤ s₀.card) (hβ₀_min : ∀ j ∈ s₀, S_min ≤ |β₀ j|)
    (hY : ∀ i : Fin n, Y i = ⟪X i, β₀⟫ + ε i)
    (hquad : ∀ v : EuclideanSpace ℝ s₀,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪subVec s₀ (X i), v⟫ ^ 2 ≤ M_cov * ‖v‖ ^ 2)
    (hcurv : ∀ u : EuclideanSpace ℝ ↥(s ∪ s₀), ‖u‖ = 1 →
      c_curv ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (1 + 2 * (ε i) ^ 2 + 2 * ⟪subVec (s ∪ s₀) (X i), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ⟪subVec (s ∪ s₀) (X i), u⟫ ^ 2)
    (hscore : ∀ u : EuclideanSpace ℝ ↥(s ∪ s₀), ‖u‖ = 1 →
      |(1 / ((n : ℝ) * α)) *
        ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec (s ∪ s₀) (X i), u⟫| ≤ η_score)
    (hlin_small : α * (η_score + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ≤ (c_curv / 4) * S_min) :
    spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ ≤
      (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / (q * τ)) ^ s₀.card *
        Real.exp (-(c_curv / 4) * S_min ^ 2 * (n : ℝ)) := by
  have hα1 : 1 ≤ α := (Real.one_le_sqrt.mpr (by norm_num)).trans hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ; have hq_lt1 : q < 1 := lt_of_le_of_lt hq1 (by norm_num)
  obtain ⟨j₀, hj₀_s₀, hj₀_ns⟩ :=
    Finset.not_subset.mp fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hcard).symm
  set s_star := s ∪ s₀; have hss_star : s ⊆ s_star := Finset.subset_union_left
  have hsupp_star : trueSupport β₀ ⊆ s_star := hsupp.trans Finset.subset_union_right
  set b₀_s₀ := subVec s₀ β₀; set b₀_star := subVec s_star β₀
  set b_hat_s := restrictedPosteriorMode α (τ ^ 2) X Y s
  set b_hat_s₀ := restrictedPosteriorMode α (τ ^ 2) X Y s₀
  have hS_le_r0 : S_min ≤ α / Real.sqrt 2 := (le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr
    (by nlinarith [hS_le, hα, Real.sq_sqrt zero_le_two])
  have hsphere : ∀ u : EuclideanSpace ℝ s_star, ‖u‖ = 1 →
      ((c_curv / 4) * S_min ^ 2 / α) ≤
        restrictedRidgeObjective α (τ ^ 2) X Y s_star (b₀_star + S_min • u) -
          restrictedRidgeObjective α (τ ^ 2) X Y s_star b₀_star := fun u hu ↦ by
    have hnorm : ‖S_min • u‖ = S_min := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hS_pos.le]
    have htay := restrictedRidgeObjective_taylor_lower_of_curv_score hn hα1 hτ2.le X Y β₀ ε
      s_star hsupp_star hY hcurv hscore (w := S_min • u) (by rw [hnorm]; exact hS_le_r0)
    rw [hnorm] at htay
    have hlin_bd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin_small hn_pos.le)
      hS_pos.le
    have hna : (c_curv / 4) * (n : ℝ) * S_min ^ 2 ≤ (n : ℝ) * α *
        (restrictedRidgeObjective α (τ ^ 2) X Y s_star (b₀_star + S_min • u) -
          restrictedRidgeObjective α (τ ^ 2) X Y s_star b₀_star) := by
      dsimp only [b₀_star]; linarith
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hna (by positivity :
      0 ≤ ((n : ℝ) * α)⁻¹)).trans_eq ?_) <;> field_simp [hn_pos.ne', hα_pos.ne']
  have hdist_ge : S_min ≤ ‖subVec s_star (fillVec s b_hat_s) - b₀_star‖ :=
    (hβ₀_min j₀ hj₀_s₀).trans
      (norm_subVec_fillVec_ge_of_notMem b_hat_s β₀ (Finset.subset_union_right hj₀_s₀) hj₀_ns)
  have hray := restrictedRidgeObjective_sub_ge_of_sphere hα_pos hτ2.le X Y s_star hS_pos
    (by positivity) hsphere hdist_ge
  rw [← restrictedRidgeObjective_sub_eq_superset α (τ ^ 2) X Y hss_star b_hat_s,
    ← restrictedRidgeObjective_subVec_eq_of_subset α (τ ^ 2) X Y β₀ hsupp hsupp_star] at hray
  have hmin_s₀ := isMinOn_restrictedPosteriorMode hn hα_pos hτ2 X Y s₀ (a := b₀_s₀) trivial
  have hdiff_mode : (c_curv / 4) * S_min ^ 2 * (n : ℝ) ≤
      (n : ℝ) * α * (restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s -
        restrictedRidgeObjective α (τ ^ 2) X Y s₀ b_hat_s₀) := by
    have hmul := mul_le_mul_of_nonneg_left hray (by positivity : 0 ≤ (n : ℝ) * α)
    have hna : (c_curv / 4) * S_min ^ 2 * (n : ℝ) ≤ (n : ℝ) * α *
        (restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s -
          restrictedRidgeObjective α (τ ^ 2) X Y s₀ b₀_s₀) :=
      (le_of_eq (by field_simp [hα_pos.ne'])).trans hmul
    nlinarith [mul_le_mul_of_nonneg_left hmin_s₀ (by positivity : 0 ≤ (n : ℝ) * α)]
  have hnum := spikeSlabPatternWeight_le_of_mode hn hα_pos hτ hq0 hq_lt1 X Y s
  have hden := spikeSlabPatternWeight_ge_of_quad_upper hn hα1 hτ hq0 hq_lt1 hM_cov X Y s₀ hquad
  set a_q := q / ((1 - q) * Real.sqrt 2); set b_τ := τ / Real.sqrt ((n : ℝ) * M_cov + τ ^ 2)
  set E₀ := Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s₀ b_hat_s₀)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hM_den : 0 < (n : ℝ) * M_cov + τ ^ 2 := by positivity
  have hWden_pos : 0 < a_q ^ s₀.card * b_τ ^ s₀.card * E₀ := by positivity
  have hdiv1 := div_le_div_of_nonneg_left
    (spikeSlabPatternWeight_pos hn hα_pos hτ hq0 hq_lt1 X Y s).le hWden_pos hden
  have hdiv2 : spikeSlabPatternWeight α τ q X Y s / (a_q ^ s₀.card * b_τ ^ s₀.card * E₀) ≤
      a_q⁻¹ ^ (s₀.card - s.card) * b_τ⁻¹ ^ s₀.card *
        Real.exp (-(c_curv / 4) * S_min ^ 2 * (n : ℝ)) := by
    refine (div_le_div_of_nonneg_right hnum hWden_pos.le).trans ?_
    have hexp : Real.exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s) / E₀ ≤
        Real.exp (-(c_curv / 4) * S_min ^ 2 * (n : ℝ)) := by
      dsimp only [E₀]; rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith)
    have hpre_eq : a_q ^ s.card / (a_q ^ s₀.card * b_τ ^ s₀.card) =
        a_q⁻¹ ^ (s₀.card - s.card) * b_τ⁻¹ ^ s₀.card := by
      rw [show a_q ^ s₀.card = a_q ^ s.card * a_q ^ (s₀.card - s.card) by
        rw [← pow_add, Nat.add_sub_of_le hcard], inv_pow, inv_pow]
      field_simp [show a_q ^ s.card ≠ 0 by positivity,
        show a_q ^ (s₀.card - s.card) ≠ 0 by positivity, show b_τ ^ s₀.card ≠ 0 by positivity]
    calc _ = (a_q ^ s.card / (a_q ^ s₀.card * b_τ ^ s₀.card)) * (Real.exp
          (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) X Y s b_hat_s) / E₀) := by ring
      _ ≤ _ := by rw [hpre_eq]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpow_q : a_q⁻¹ ^ (s₀.card - s.card) ≤ (Real.sqrt 2 / q) ^ s₀.card := by
    have h1q_le : ((1 - q) * Real.sqrt 2) / q ≤ Real.sqrt 2 / q :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)) hq0.le
    have hge1 : 1 ≤ Real.sqrt 2 / q :=
      (one_le_div hq0).mpr (hq_lt1.le.trans (Real.one_le_sqrt.mpr (by norm_num)))
    rw [show a_q⁻¹ = ((1 - q) * Real.sqrt 2) / q by dsimp only [a_q]; rw [inv_div]]
    exact (pow_le_pow_left₀ (by positivity) h1q_le _).trans
      (pow_le_pow_right₀ hge1 (Nat.sub_le _ _))
  refine hdiv1.trans (hdiv2.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow_q (by positivity : 0 ≤ b_τ⁻¹ ^ s₀.card))
    (Real.exp_nonneg _)).trans_eq ?_))
  rw [show b_τ⁻¹ = Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ by dsimp only [b_τ]; rw [inv_div],
    ← mul_pow]; congr 1; congr 1; ring

end Papers.arxiv_2412_05673
