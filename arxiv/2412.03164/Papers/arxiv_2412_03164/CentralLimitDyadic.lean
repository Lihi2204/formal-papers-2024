module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Uniform Dyadic Central Limit Theorem for Nearest-Integer Sums

Proves the uniform central limit theorem for the partial nearest-integer distance sums
`dyadicDistSum m n = ∑ r ∈ Finset.range m, Real.distInt (n / 2 ^ (r + 1))` over `n < 2 ^ m`.

## Main declarations

- `Papers.«arxiv-2412.03164».dyadicDistSum`,
  `Papers.«arxiv-2412.03164».fairBitProb`,
  `Papers.«arxiv-2412.03164».dyadicBitMeasure`,
  `Papers.«arxiv-2412.03164».bitsToNat`.
- `Papers.«arxiv-2412.03164».sum_distInt_dyadic_eq`,
  `Papers.«arxiv-2412.03164».sum_distInt_sub_cov_eq_zero`,
  `Papers.«arxiv-2412.03164».sum_distInt_sub_sq_eq`.
- `Papers.«arxiv-2412.03164».tendsto_sSup_dyadicDistSum_cdf_gaussianReal`:
  uniform CDF convergence of `(dyadicDistSum m n - m / 4) / √(m / 48)` to `gaussianReal 0 1`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), paragraphs
  "Applications" (L152-164), dyadic-uniform CLT core for `d_n` and `L_n`.
-/

public section

namespace Papers.arxiv_2412_03164

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Fair-Coin Probability Model on `Fin m → ℕ` -/

/-- Partial nearest-integer distance sum `∑_{r=0}^{m-1} ‖n / 2^(r+1)‖`. -/
noncomputable def dyadicDistSum (m n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1))

/-- Definitional equality for `dyadicDistSum`. -/
theorem dyadicDistSum_def (m n : ℕ) :
    dyadicDistSum m n = ∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) := by
  rfl

/-- Fair coin probability `1 / 2` in `unitInterval`. -/
noncomputable def fairBitProb : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

/-- Product of `m` fair `Ber(1, 0, 1/2)` measures on `Fin m → ℕ`. -/
noncomputable def dyadicBitMeasure (m : ℕ) : Measure (Fin m → ℕ) :=
  Measure.pi (fun _ : Fin m ↦ Ber((1 : ℕ), 0, fairBitProb))

/-- Definitional equality for `dyadicBitMeasure`. -/
theorem dyadicBitMeasure_def (m : ℕ) :
    dyadicBitMeasure m = Measure.pi (fun _ : Fin m ↦ Ber((1 : ℕ), 0, fairBitProb)) := by
  rfl

instance instIsProbabilityMeasureDyadicBitMeasure (m : ℕ) :
    IsProbabilityMeasure (dyadicBitMeasure m) := by
  rw [dyadicBitMeasure_def]
  infer_instance

/-- Binary integer `∑ j < m, (ω j % 2) * 2 ^ j` encoded by `ω : Fin m → ℕ`. -/
def bitsToNat (m : ℕ) (ω : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, (ω j % 2) * 2 ^ (j : ℕ)

/-- Definitional equality for `bitsToNat`. -/
theorem bitsToNat_def (m : ℕ) (ω : Fin m → ℕ) :
    bitsToNat m ω = ∑ j : Fin m, (ω j % 2) * 2 ^ (j : ℕ) := by
  rfl

/-- Inverse binary bit-extraction map `n ↦ (j ↦ (n / 2^j) % 2)`. -/
def natToBits (m n : ℕ) : Fin m → ℕ :=
  fun j ↦ (n / 2 ^ (j : ℕ)) % 2

/-- Definitional equality for `natToBits`. -/
theorem natToBits_def (m n : ℕ) (j : Fin m) :
    natToBits m n j = (n / 2 ^ (j : ℕ)) % 2 := by
  rfl

/-- `bitsToNat m ω` is strictly less than `2 ^ m`. -/
theorem bitsToNat_lt (m : ℕ) (ω : Fin m → ℕ) : bitsToNat m ω < 2 ^ m := by
  induction m with
  | zero => simp [bitsToNat_def]
  | succ m ih =>
    rw [bitsToNat_def, Fin.sum_univ_succ, pow_succ']
    have h0 : ω 0 % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)
    have htail : ∑ j : Fin m, (ω j.succ % 2) * 2 ^ ((j.succ : ℕ)) =
        2 * bitsToNat m (fun j ↦ ω j.succ) := by
      rw [bitsToNat_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']; ring
    have hlt := ih (fun j ↦ ω j.succ)
    rw [htail]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one]; omega

/-- Left inverse property: `bitsToNat m (natToBits m n) = n` for `n < 2 ^ m`. -/
theorem bitsToNat_natToBits (m n : ℕ) (hn : n < 2 ^ m) : bitsToNat m (natToBits m n) = n := by
  induction m generalizing n with
  | zero => rw [pow_zero] at hn; simp [bitsToNat_def]; omega
  | succ m ih =>
    rw [bitsToNat_def, Fin.sum_univ_succ]
    have h0 : natToBits (m + 1) n 0 = n % 2 := by simp [natToBits_def]
    have htail : ∑ j : Fin m, (natToBits (m + 1) n j.succ % 2) * 2 ^ ((j.succ : ℕ)) =
        2 * bitsToNat m (natToBits m (n / 2)) := by
      rw [bitsToNat_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiv : natToBits (m + 1) n j.succ = natToBits m (n / 2) j := by
        simp only [natToBits_def, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv]; simp only [Fin.val_succ, pow_succ']; ring
    have hlt : n / 2 < 2 ^ m := by rw [pow_succ'] at hn; omega
    rw [h0, htail, ih (n / 2) hlt]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one]
    have hm2 : n % 2 % 2 = n % 2 := Nat.mod_mod_of_dvd _ dvd_rfl
    omega

/-- Every bit extracted by `natToBits` takes value `0` or `1`. -/
theorem natToBits_mem_zero_one (m n : ℕ) (j : Fin m) :
    natToBits m n j = 0 ∨ natToBits m n j = 1 := by
  have h : natToBits m n j < 2 := Nat.mod_lt _ two_pos; omega

private lemma measurable_bitsToNat (m : ℕ) : Measurable (bitsToNat m) := by
  rw [show bitsToNat m = fun ω ↦ ∑ j : Fin m, (ω j % 2) * 2 ^ (j : ℕ) from
    funext (bitsToNat_def m)]
  refine Finset.measurable_sum _ fun j _ ↦
    (Measurable.of_discrete (f := fun x : ℕ ↦ (x % 2) * 2 ^ (j : ℕ))).comp
      (measurable_pi_apply j)

private lemma bernoulliMeasure_half_singleton {x : ℕ} (hx : x = 0 ∨ x = 1) :
    Ber((1 : ℕ), 0, fairBitProb) {x} = (2 : ℝ≥0∞)⁻¹ := by
  have h2 : (2 : ℝ≥0∞)⁻¹ = (((2⁻¹ : ℝ≥0)) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  rcases hx with rfl | rfl
  · rw [bernoulliMeasure_apply_of_notMem_of_mem fairBitProb (measurableSet_singleton 0)
      (by simp) rfl, h2, ENNReal.coe_inj]; ext; norm_num [fairBitProb]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem fairBitProb (measurableSet_singleton 1)
      rfl (by simp), h2, ENNReal.coe_inj]; ext; norm_num [fairBitProb]

private lemma dyadicBitMeasure_singleton_of_bits (m : ℕ) {ω : Fin m → ℕ}
    (hω : ∀ j, ω j = 0 ∨ ω j = 1) : dyadicBitMeasure m {ω} = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  have hpi : ({ω} : Set (Fin m → ℕ)) = Set.univ.pi fun j : Fin m ↦ {ω j} := by
    ext ω'; simp [funext_iff]
  rw [dyadicBitMeasure_def, hpi,
    Measure.pi_pi (μ := fun _ : Fin m ↦ Ber((1 : ℕ), 0, fairBitProb))]
  have hprod : ∏ j : Fin m, Ber((1 : ℕ), 0, fairBitProb) {ω j} = ∏ _j : Fin m, (2 : ℝ≥0∞)⁻¹ :=
    Finset.prod_congr rfl fun j _ ↦ bernoulliMeasure_half_singleton (hω j)
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

private noncomputable def bitCubeFinset (m : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.range (2 ^ m)).image (natToBits m)

private lemma natToBits_injOn (m : ℕ) :
    Set.InjOn (natToBits m) (Finset.range (2 ^ m) : Set ℕ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  rw [← bitsToNat_natToBits m a ha, ← bitsToNat_natToBits m b hb, hab]

private lemma bitCubeFinset_card (m : ℕ) : (bitCubeFinset m).card = 2 ^ m := by
  rw [bitCubeFinset, Finset.card_image_of_injOn (natToBits_injOn m), Finset.card_range]

private lemma measurableSet_singleton_pi {m : ℕ} (ω : Fin m → ℕ) :
    MeasurableSet ({ω} : Set (Fin m → ℕ)) := by
  rw [show ({ω} : Set (Fin m → ℕ)) = Set.univ.pi fun j : Fin m ↦ {ω j} by
    ext ω'; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun j ↦ measurableSet_singleton (ω j)

private lemma measurableSet_bitCubeFinset (m : ℕ) :
    MeasurableSet (bitCubeFinset m : Set (Fin m → ℕ)) := by
  rw [show (bitCubeFinset m : Set (Fin m → ℕ)) = ⋃ ω ∈ bitCubeFinset m, {ω} by ext ω; simp]
  exact Finset.measurableSet_biUnion _ fun ω _ ↦ measurableSet_singleton_pi ω

private lemma dyadicBitMeasure_bitCubeFinset (m : ℕ) :
    dyadicBitMeasure m (bitCubeFinset m : Set (Fin m → ℕ)) = 1 := by
  rw [show (bitCubeFinset m : Set (Fin m → ℕ)) = ⋃ ω ∈ bitCubeFinset m, {ω} by ext ω; simp,
    measure_biUnion_finset]
  · have hterm : ∀ ω ∈ bitCubeFinset m, dyadicBitMeasure m {ω} = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
      intro ω hω; rcases Finset.mem_image.mp hω with ⟨n, _, rfl⟩
      exact dyadicBitMeasure_singleton_of_bits m (natToBits_mem_zero_one m n)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, bitCubeFinset_card, nsmul_eq_mul]; push_cast
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  · exact fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  · exact fun ω _ ↦ measurableSet_singleton_pi ω

private lemma ae_mem_bitCubeFinset (m : ℕ) :
    ∀ᵐ ω ∂(dyadicBitMeasure m), ω ∈ bitCubeFinset m := by
  rw [ae_iff]; change dyadicBitMeasure m (bitCubeFinset m : Set (Fin m → ℕ))ᶜ = 0
  rw [measure_compl (measurableSet_bitCubeFinset m) (measure_ne_top _ _),
    dyadicBitMeasure_bitCubeFinset, measure_univ, tsub_self]

/-- Exact formula for the expectation of `f (bitsToNat m ω)` under `dyadicBitMeasure m`. -/
theorem integral_comp_bitsToNat (m : ℕ) (f : ℕ → ℝ) :
    ∫ ω, f (bitsToNat m ω) ∂(dyadicBitMeasure m) =
      (∑ n ∈ Finset.range (2 ^ m), f n) / (2 : ℝ) ^ m := by
  have hset : ∫ ω, f (bitsToNat m ω) ∂(dyadicBitMeasure m) =
      ∫ ω in (bitCubeFinset m : Set (Fin m → ℕ)), f (bitsToNat m ω) ∂(dyadicBitMeasure m) :=
    integral_eq_setIntegral (ae_mem_bitCubeFinset m) _
  have hdisj : (bitCubeFinset m : Set (Fin m → ℕ)) = ⋃ ω ∈ bitCubeFinset m, {ω} := by
    ext ω; simp
  have hf_sm : StronglyMeasurable (fun ω ↦ f (bitsToNat m ω)) :=
    (Measurable.of_discrete.comp (measurable_bitsToNat m)).stronglyMeasurable
  have hf_intOn : ∀ ω ∈ bitCubeFinset m,
      IntegrableOn (fun ω' ↦ f (bitsToNat m ω')) {ω} (dyadicBitMeasure m) := fun ω _ ↦ by
    rw [IntegrableOn, Measure.restrict_singleton]
    exact (integrable_dirac' hf_sm (by simp)).smul_measure (measure_ne_top _ _)
  rw [hset, hdisj, integral_biUnion_finset (bitCubeFinset m)
    (fun ω _ ↦ measurableSet_singleton_pi ω)
    (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) hf_intOn]
  have hterm : (∑ ω ∈ bitCubeFinset m,
        ∫ ω' in {ω}, f (bitsToNat m ω') ∂(dyadicBitMeasure m)) =
      ∑ ω ∈ bitCubeFinset m, ((2 : ℝ) ^ m)⁻¹ * f (bitsToNat m ω) := by
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rcases Finset.mem_image.mp hω with ⟨n, _, rfl⟩
    rw [integral_singleton' hf_sm, smul_eq_mul, Measure.real,
      dyadicBitMeasure_singleton_of_bits m (natToBits_mem_zero_one m n), ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [hterm, ← Finset.mul_sum, bitCubeFinset, Finset.sum_image (natToBits_injOn m)]
  have hsum : (∑ n ∈ Finset.range (2 ^ m), f (bitsToNat m (natToBits m n))) =
      ∑ n ∈ Finset.range (2 ^ m), f n :=
    Finset.sum_congr rfl fun n hn ↦ by rw [bitsToNat_natToBits m n (Finset.mem_range.mp hn)]
  rw [hsum, inv_mul_eq_div]

/-- Exact counting formula for `dyadicBitMeasure m` of any predicate on `bitsToNat m ω`. -/
theorem measureReal_comp_bitsToNat (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (dyadicBitMeasure m).real {ω | P (bitsToNat m ω)} =
      (((Finset.range (2 ^ m)).filter P).card : ℝ) / (2 : ℝ) ^ m := by
  have hset : MeasurableSet {ω : Fin m → ℕ | P (bitsToNat m ω)} :=
    (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | P n}).preimage (measurable_bitsToNat m)
  have hind : (fun ω : Fin m → ℕ ↦
      ({ω' | P (bitsToNat m ω')}.indicator (fun _ ↦ (1 : ℝ)) ω)) =
      fun ω ↦ (if P (bitsToNat m ω) then (1 : ℝ) else 0) := by
    ext ω; simp [Set.indicator_apply]
  have h1 : (dyadicBitMeasure m).real {ω | P (bitsToNat m ω)} =
      ∫ ω, (if P (bitsToNat m ω) then (1 : ℝ) else 0) ∂(dyadicBitMeasure m) := by
    rw [← hind, integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, integral_comp_bitsToNat m (fun n ↦ if P n then (1 : ℝ) else 0)]
  simp [Finset.sum_boole]

/-! ### 2. Fundamental Period Identity, Mean, Zero Covariance, and Exact Variance -/

private lemma distInt_eq_self_of_nonneg_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.distInt x = x := by
  refine le_antisymm ?_ ?_
  · simpa [abs_of_nonneg hx0] using Real.distInt_le_abs_sub_int x 0
  · obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x; rw [hm]
    rcases le_or_gt m 0 with hm0 | hm1
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      exact le_trans (by linarith) (le_abs_self (x - (m : ℝ)))
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      exact le_trans (by linarith) (neg_le_abs (x - (m : ℝ)))

private lemma distInt_eq_one_sub_of_half_le_of_le_one {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Real.distInt x = 1 - x := by
  rw [show Real.distInt x = Real.distInt (1 - x) by
    rw [show (1 - x : ℝ) = -x + (1 : ℤ) by push_cast; ring, Real.distInt_add_intCast,
      Real.distInt_neg]]
  exact distInt_eq_self_of_nonneg_of_le_half (by linarith) (by linarith)

/-- Fundamental period identity for `Real.distInt`: for all `d ≥ 1` and `θ ∈ [0, 1]`,
`∑ q < 2^d, Real.distInt ((q + θ) / 2^d) = 2^d / 4`. -/
theorem sum_range_two_pow_distInt {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ q ∈ Finset.range (2 ^ d), Real.distInt (((q : ℝ) + θ) / (2 : ℝ) ^ d) =
      (2 : ℝ) ^ d / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [pow_succ, mul_two, Finset.sum_range_add]
  have hpair :
      (∑ q ∈ Finset.range (2 ^ k), Real.distInt (((q : ℝ) + θ) / (2 : ℝ) ^ (k + 1))) +
        (∑ q ∈ Finset.range (2 ^ k),
          Real.distInt ((((2 ^ k + q : ℕ) : ℝ) + θ) / (2 : ℝ) ^ (k + 1))) =
        ∑ _q ∈ Finset.range (2 ^ k), (1 / 2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqR_le : (q : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Finset.mem_range.mp hq
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hden_eq : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
    have hlo : Real.distInt (((q : ℝ) + θ) / (2 : ℝ) ^ (k + 1)) =
        ((q : ℝ) + θ) / (2 : ℝ) ^ (k + 1) :=
      distInt_eq_self_of_nonneg_of_le_half (by positivity)
        (by rw [div_le_iff₀ hden_pos, hden_eq]; linarith)
    have hhi : Real.distInt ((((2 ^ k + q : ℕ) : ℝ) + θ) / (2 : ℝ) ^ (k + 1)) =
        1 - (((2 ^ k + q : ℕ) : ℝ) + θ) / (2 : ℝ) ^ (k + 1) :=
      distInt_eq_one_sub_of_half_le_of_le_one
        (by rw [le_div_iff₀ hden_pos, hden_eq]; push_cast; linarith)
        (by rw [div_le_one hden_pos, hden_eq]; push_cast; linarith)
    rw [hlo, hhi, hden_eq]; push_cast; field_simp [hpow_pos.ne']; ring
  rw [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']; push_cast; ring

private lemma sum_range_two_pow_decomp {d m : ℕ} (hd : d ≤ m) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range (2 ^ m), f n =
      ∑ q ∈ Finset.range (2 ^ (m - d)), ∑ a ∈ Finset.range (2 ^ d), f (q * 2 ^ d + a) := by
  have hmul : 2 ^ (m - d) * 2 ^ d = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hd]
  have h2d_pos : 0 < 2 ^ d := pow_pos two_pos d
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * 2 ^ d + p.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨q, a⟩ hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range, ← hmul]; nlinarith [hp.1, hp.2]
  · rintro ⟨q₁, a₁⟩ hp₁ ⟨q₂, a₂⟩ hp₂ heq; dsimp only at heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have h1 : q₁ = q₂ := by
      have hdiv := congr_arg (· / 2 ^ d) heq
      rw [mul_comm q₁, mul_comm q₂, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hp₁.2,
        Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hp₂.2, add_zero, add_zero] at hdiv
      exact hdiv
    subst h1; exact Prod.ext rfl (by omega)
  · intro n hn; rw [Finset.mem_range] at hn
    refine ⟨(n / 2 ^ d, n % 2 ^ d), ?_, Nat.div_add_mod' n (2 ^ d)⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul h2d_pos).mpr (by rw [hmul]; exact hn), Nat.mod_lt n h2d_pos⟩

private lemma distInt_mul_two_pow_add {q a d : ℕ} :
    Real.distInt (((q * 2 ^ d + a : ℕ) : ℝ) / (2 : ℝ) ^ d) =
      Real.distInt ((a : ℝ) / (2 : ℝ) ^ d) := by
  have hpow : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [show ((q * 2 ^ d + a : ℕ) : ℝ) / (2 : ℝ) ^ d = (a : ℝ) / (2 : ℝ) ^ d + (q : ℤ) by
    push_cast; field_simp [hpow]; ring, Real.distInt_add_intCast]

/-- For every `r < m`, the sum of `Real.distInt (n / 2 ^ (r + 1))` over `n < 2 ^ m` is
`(2 : ℝ) ^ m / 4`. -/
theorem sum_distInt_dyadic_eq {r m : ℕ} (hrm : r < m) :
    ∑ n ∈ Finset.range (2 ^ m), Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) =
      (2 : ℝ) ^ m / 4 := by
  have hdr : r + 1 ≤ m := hrm
  rw [sum_range_two_pow_decomp hdr]
  have hinner : ∀ q ∈ Finset.range (2 ^ (m - (r + 1))),
      ∑ a ∈ Finset.range (2 ^ (r + 1)),
        Real.distInt (((q * 2 ^ (r + 1) + a : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) =
      (2 : ℝ) ^ (r + 1) / 4 := fun q _ ↦ by
    have h0 := sum_range_two_pow_distInt (d := r + 1) (Nat.succ_pos r) (θ := 0) le_rfl zero_le_one
    have hrew : ∀ a : ℕ, Real.distInt (((q * 2 ^ (r + 1) + a : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) =
        Real.distInt (((a : ℝ) + 0) / (2 : ℝ) ^ (r + 1)) := fun a ↦ by
      rw [add_zero]; exact distInt_mul_two_pow_add
    simpa only [hrew] using h0
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
  have hpow : (2 : ℝ) ^ (m - (r + 1)) * (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hdr]
  linarith [show (2 : ℝ) ^ (m - (r + 1)) * ((2 : ℝ) ^ (r + 1) / 4) =
    ((2 : ℝ) ^ (m - (r + 1)) * (2 : ℝ) ^ (r + 1)) / 4 by ring]

/-- Zero covariance for distinct dyadic coordinates `r₁ < r₂ < m`. -/
theorem sum_distInt_sub_cov_eq_zero {r₁ r₂ m : ℕ} (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < m) :
    ∑ n ∈ Finset.range (2 ^ m),
      (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₁ + 1)) - 1 / 4) *
        (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₂ + 1)) - 1 / 4) = 0 := by
  set d₁ : ℕ := r₁ + 1; set d₂ : ℕ := r₂ - r₁
  have hd₁_le : d₁ ≤ m := by omega
  have hd₂_pos : 1 ≤ d₂ := by omega
  have hd₂_le : d₂ ≤ m - d₁ := by omega
  have hd₁₂ : d₁ + d₂ = r₂ + 1 := by omega
  rw [sum_range_two_pow_decomp hd₁_le, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have ha_lt : a < 2 ^ d₁ := Finset.mem_range.mp ha
  rw [sum_range_two_pow_decomp hd₂_le]
  refine Finset.sum_eq_zero fun q_hi _ ↦ ?_
  have hfactor : ∀ q_lo ∈ Finset.range (2 ^ d₂),
      (Real.distInt ((((q_hi * 2 ^ d₂ + q_lo) * 2 ^ d₁ + a : ℕ) : ℝ) / (2 : ℝ) ^ (r₁ + 1)) -
          1 / 4) *
        (Real.distInt ((((q_hi * 2 ^ d₂ + q_lo) * 2 ^ d₁ + a : ℕ) : ℝ) / (2 : ℝ) ^ (r₂ + 1)) -
          1 / 4) =
      (Real.distInt ((a : ℝ) / (2 : ℝ) ^ d₁) - 1 / 4) *
        (Real.distInt (((q_lo : ℝ) + (a : ℝ) / (2 : ℝ) ^ d₁) / (2 : ℝ) ^ d₂) - 1 / 4) := by
    intro q_lo _
    have hpow1 : (2 : ℝ) ^ d₁ ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ d₂ ≠ 0 := by positivity
    have h1 : Real.distInt
        ((((q_hi * 2 ^ d₂ + q_lo) * 2 ^ d₁ + a : ℕ) : ℝ) / (2 : ℝ) ^ (r₁ + 1)) =
        Real.distInt ((a : ℝ) / (2 : ℝ) ^ d₁) := distInt_mul_two_pow_add
    have h2eq : ((((q_hi * 2 ^ d₂ + q_lo) * 2 ^ d₁ + a : ℕ) : ℝ) / (2 : ℝ) ^ (r₂ + 1)) =
        ((q_lo : ℝ) + (a : ℝ) / (2 : ℝ) ^ d₁) / (2 : ℝ) ^ d₂ + (q_hi : ℤ) := by
      rw [← hd₁₂, pow_add]; push_cast; field_simp [hpow1, hpow2]; ring
    rw [h1, h2eq, Real.distInt_add_intCast]
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hθ1 : (a : ℝ) / (2 : ℝ) ^ d₁ ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast ha_lt.le
  rw [sum_range_two_pow_distInt hd₂_pos (by positivity) hθ1]; push_cast; ring

private lemma six_mul_sum_range_sq (N : ℕ) :
    6 * ∑ a ∈ Finset.range N, (a : ℝ) ^ 2 = (N : ℝ) * (N - 1) * (2 * N - 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_two_pow_distInt_sq (r : ℕ) :
    ∑ a ∈ Finset.range (2 ^ (r + 1)), Real.distInt ((a : ℝ) / (2 : ℝ) ^ (r + 1)) ^ 2 =
      (2 : ℝ) ^ (r + 1) * (1 / 12 + 1 / (24 * (4 : ℝ) ^ r)) := by
  set N : ℕ := 2 ^ r
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [pow_succ, mul_two, Finset.sum_range_add]
  have h1 : ∑ a ∈ Finset.range N, Real.distInt ((a : ℝ) / (2 : ℝ) ^ (r + 1)) ^ 2 =
      (∑ a ∈ Finset.range N, (a : ℝ) ^ 2) / (4 * (N : ℝ) ^ 2) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_dist : Real.distInt ((a : ℝ) / (2 : ℝ) ^ (r + 1)) = (a : ℝ) / (2 : ℝ) ^ (r + 1) := by
      refine distInt_eq_self_of_nonneg_of_le_half (by positivity) ?_
      rw [div_le_iff₀ (by positivity), pow_succ']
      have haR : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp ha).le
      have hN_eq : ((2 : ℝ) ^ r) = (N : ℝ) := by norm_cast
      linarith
    rw [ha_dist, div_pow, show ((2 : ℝ) ^ (r + 1)) ^ 2 = 4 * (N : ℝ) ^ 2 by
      rw [pow_succ']; push_cast [N]; ring]
  have h2 : ∑ j ∈ Finset.range N, Real.distInt (((N + j : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) ^ 2 =
      (∑ j ∈ Finset.range N, ((N : ℝ) - j) ^ 2) / (4 * (N : ℝ) ^ 2) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hden_eq : (2 : ℝ) ^ (r + 1) = 2 * (N : ℝ) := by rw [pow_succ']; push_cast [N]; ring
    have hj_dist : Real.distInt (((N + j : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) =
        ((N : ℝ) - j) / (2 * (N : ℝ)) := by
      rw [distInt_eq_one_sub_of_half_le_of_le_one]
      · rw [hden_eq]; push_cast; field_simp [hN_pos.ne']; ring
      · rw [le_div_iff₀ (by positivity), hden_eq]; push_cast; linarith
      · rw [div_le_one (by positivity), hden_eq]; push_cast
        linarith [show (j : ℝ) ≤ (N : ℝ) by exact_mod_cast (Finset.mem_range.mp hj).le]
    rw [hj_dist, div_pow, show (2 * (N : ℝ)) ^ 2 = 4 * (N : ℝ) ^ 2 by ring]
  have hreflect : ∑ j ∈ Finset.range N, ((N : ℝ) - j) ^ 2 =
      (∑ a ∈ Finset.range N, (a : ℝ) ^ 2) + (N : ℝ) ^ 2 := by
    have hr := Finset.sum_range_reflect (fun a ↦ ((a : ℝ) + 1) ^ 2) N
    have hl : ∑ j ∈ Finset.range N, ((N - 1 - j : ℕ) + 1 : ℝ) ^ 2 =
        ∑ j ∈ Finset.range N, ((N : ℝ) - j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hcast : ((N - 1 - j : ℕ) : ℝ) + 1 = ((N - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N - 1 - j + 1 = N - j)
      rw [hcast, Nat.cast_sub hj_lt.le]
    rw [hl] at hr; rw [hr]
    have hsucc := Finset.sum_range_succ (fun a : ℕ ↦ (a : ℝ) ^ 2) N
    have hsucc' := Finset.sum_range_succ' (fun a : ℕ ↦ (a : ℝ) ^ 2) N
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hsucc'
    simp_rw [← Nat.cast_succ]; rw [← hsucc', hsucc]
  rw [h1, h2, ← add_div, hreflect]
  have hS : ∑ a ∈ Finset.range N, (a : ℝ) ^ 2 = ((N : ℝ) * (N - 1) * (2 * N - 1)) / 6 := by
    linarith [six_mul_sum_range_sq N]
  have hN4 : (4 : ℝ) ^ r = (N : ℝ) ^ 2 := by
    push_cast [N]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 r, pow_mul]
  rw [hS, pow_succ']; push_cast [N] at *; rw [hN4]; field_simp [hN_pos.ne']; ring

/-- Exact variance of `Real.distInt (n / 2 ^ (r + 1))` over `n < 2 ^ m` for `r < m`. -/
theorem sum_distInt_sub_sq_eq {r m : ℕ} (hrm : r < m) :
    ∑ n ∈ Finset.range (2 ^ m),
      (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) ^ 2 =
        (2 : ℝ) ^ m * (1 / 48 + 1 / (24 * (4 : ℝ) ^ r)) := by
  have hdr : r + 1 ≤ m := hrm
  have hsq : ∑ n ∈ Finset.range (2 ^ m), Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) ^ 2 =
      (2 : ℝ) ^ m * (1 / 12 + 1 / (24 * (4 : ℝ) ^ r)) := by
    rw [sum_range_two_pow_decomp hdr]
    have hinner : ∀ q ∈ Finset.range (2 ^ (m - (r + 1))),
        ∑ a ∈ Finset.range (2 ^ (r + 1)),
          Real.distInt (((q * 2 ^ (r + 1) + a : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) ^ 2 =
        (2 : ℝ) ^ (r + 1) * (1 / 12 + 1 / (24 * (4 : ℝ) ^ r)) := fun q _ ↦ by
      have hrew : ∀ a : ℕ, Real.distInt (((q * 2 ^ (r + 1) + a : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) =
          Real.distInt ((a : ℝ) / (2 : ℝ) ^ (r + 1)) := fun _ ↦ distInt_mul_two_pow_add
      simpa only [hrew] using sum_range_two_pow_distInt_sq r
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
    have hpow : (2 : ℝ) ^ (m - (r + 1)) * (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hdr]
    rw [← mul_assoc, hpow]
  have hexp : ∑ n ∈ Finset.range (2 ^ m),
      (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) ^ 2 =
      (∑ n ∈ Finset.range (2 ^ m), Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) ^ 2) -
        (1 / 2) * ∑ n ∈ Finset.range (2 ^ m), Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) +
        ∑ _n ∈ Finset.range (2 ^ m), (1 / 16 : ℝ) := by
    have hid : ∀ n : ℕ, (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) ^ 2 =
        Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) ^ 2 -
          (1 / 2) * Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) + 1 / 16 := fun _ ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hexp, hsq, sum_distInt_dyadic_eq hrm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-! ### 3. Block Decomposition, `blockSigma` Independence, and Lindeberg–Feller CLT -/

private def bufLen (m : ℕ) : ℕ := 2 * Nat.log 2 (m + 2) + 6

private def blkLen (m : ℕ) : ℕ := (Nat.sqrt (Nat.sqrt (m + 1)) + 1) * bufLen m

private def stepLen (m : ℕ) : ℕ := blkLen m + bufLen m

private def numBlk (m : ℕ) : ℕ := m / stepLen m

private def blkIndices (m j : ℕ) : Finset ℕ :=
  Finset.Ico (j * stepLen m + bufLen m) (j * stepLen m + stepLen m)

private lemma six_le_bufLen (m : ℕ) : 6 ≤ bufLen m := by simp only [bufLen]; omega

private lemma bufLen_le_blkLen (m : ℕ) : bufLen m ≤ blkLen m := by
  simpa only [blkLen, one_mul] using
    Nat.mul_le_mul_right (bufLen m) (Nat.le_add_left 1 (Nat.sqrt (Nat.sqrt (m + 1))))

private lemma twelve_le_stepLen (m : ℕ) : 12 ≤ stepLen m := by
  have := six_le_bufLen m; have := bufLen_le_blkLen m; simp only [stepLen] at *; omega

private lemma blkIndices_card (m j : ℕ) : (blkIndices m j).card = blkLen m := by
  simp only [blkIndices, stepLen, Nat.card_Ico]; omega

private lemma blkIndices_subset_range {m j : ℕ} (hj : j < numBlk m) :
    blkIndices m j ⊆ Finset.range m := fun r hr ↦ by
  rw [blkIndices, Finset.mem_Ico] at hr; rw [Finset.mem_range]
  have hmul : (j + 1) * stepLen m ≤ m :=
    (Nat.mul_le_mul_right _ hj).trans (Nat.div_mul_le_self m _)
  linarith [hr.2, show j * stepLen m + stepLen m = (j + 1) * stepLen m by ring]

private lemma blkIndices_pairwiseDisjoint (m : ℕ) :
    Set.Pairwise (Finset.range (numBlk m) : Set ℕ) fun j₁ j₂ ↦
      Disjoint (blkIndices m j₁) (blkIndices m j₂) := by
  intro j₁ _ j₂ _ hne; rw [Finset.disjoint_left]; intro r hr₁ hr₂
  rw [blkIndices, Finset.mem_Ico] at hr₁ hr₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := Nat.mul_le_mul_right (stepLen m) hlt
    linarith [hr₁.2, hr₂.1, show j₁ * stepLen m + stepLen m = (j₁ + 1) * stepLen m by ring]
  · have := Nat.mul_le_mul_right (stepLen m) hlt
    linarith [hr₂.2, hr₁.1, show j₂ * stepLen m + stepLen m = (j₂ + 1) * stepLen m by ring]

private noncomputable def bitAt (m : ℕ) (ω : Fin m → ℕ) (i : ℕ) : ℝ :=
  if h : i < m then ((ω ⟨i, h⟩ % 2 : ℕ) : ℝ) else 0

private noncomputable def truncBitDist (m r : ℕ) (ω : Fin m → ℕ) : ℝ :=
  Real.distInt (∑ i ∈ Finset.Ico (r + 1 - bufLen m) (r + 1),
    bitAt m ω i / (2 : ℝ) ^ (r + 1 - i))

private noncomputable def blkU (m j : ℕ) (ω : Fin m → ℕ) : ℝ :=
  if j < numBlk m then
    ∑ r ∈ blkIndices m j,
      (truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m))
  else 0

private def coord (m : ℕ) (i : Fin m) (ω : Fin m → ℕ) : ℕ := ω i

private def blkBitSet (m j : ℕ) : Set (Fin m) :=
  {i : Fin m | j * stepLen m ≤ i.1 ∧ i.1 < (j + 1) * stepLen m}

private lemma blkBitSet_pairwiseDisjoint (m : ℕ) :
    Pairwise fun j₁ j₂ ↦ Disjoint (blkBitSet m j₁) (blkBitSet m j₂) := by
  intro j₁ j₂ hne; rw [Set.disjoint_left]; intro i hi₁ hi₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd hi₂.1 (not_le_of_gt
      (lt_of_lt_of_le hi₁.2 (Nat.mul_le_mul_right (stepLen m) hlt)))
  · exact absurd hi₁.1 (not_le_of_gt
      (lt_of_lt_of_le hi₂.2 (Nat.mul_le_mul_right (stepLen m) hlt)))

private lemma measurable_finsetSum_ms {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact measurable_const
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    let _ := mΩ
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_blkU_blockSigma (m j : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (coord m) (blkBitSet m j)] (blkU m j) := by
  set mB := TauCeti.Probability.blockSigma (coord m) (blkBitSet m j)
  by_cases hj : j < numBlk m
  · rw [show blkU m j = fun ω ↦ ∑ r ∈ blkIndices m j,
        (truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m)) from
      funext fun _ ↦ by simp [blkU, hj]]
    refine measurable_finsetSum_ms mB _ _ fun r hr ↦ ?_
    have hm1 : Measurable[mB] (fun ω ↦ ∑ i ∈ Finset.Ico (r + 1 - bufLen m) (r + 1),
        bitAt m ω i / (2 : ℝ) ^ (r + 1 - i)) := by
      refine measurable_finsetSum_ms mB _ _ fun i hi ↦ ?_
      rw [blkIndices, Finset.mem_Ico] at hr; rw [Finset.mem_Ico] at hi
      have hmul : (j + 1) * stepLen m ≤ m :=
        (Nat.mul_le_mul_right _ hj).trans (Nat.div_mul_le_self m _)
      have hstep_eq : j * stepLen m + stepLen m = (j + 1) * stepLen m := by ring
      have hi_lt : i < m := by linarith [hi.2, hr.2, hmul, hstep_eq]
      have hlo : j * stepLen m ≤ i := by omega
      have hi_mem : (⟨i, hi_lt⟩ : Fin m) ∈ blkBitSet m j :=
        ⟨hlo, by linarith [hi.2, hr.2, hstep_eq]⟩
      rw [show (fun ω : Fin m → ℕ ↦ bitAt m ω i / (2 : ℝ) ^ (r + 1 - i)) =
          fun ω ↦ ((coord m ⟨i, hi_lt⟩ ω % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1 - i) from
        funext fun _ ↦ by simp [bitAt, hi_lt, coord]]
      let _ := mB
      exact ((Measurable.of_discrete (f := fun x : ℕ ↦ ((x % 2 : ℕ) : ℝ))).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem hi_mem)).div_const _
    let _ := mB; exact (Real.continuous_distInt.measurable.comp hm1).sub_const _
  · rw [show blkU m j = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [blkU, hj]]
    exact measurable_const

private lemma measurable_blkU (m j : ℕ) : Measurable (blkU m j) :=
  (measurable_blkU_blockSigma m j).mono
    (TauCeti.Probability.blockSigma_le (blkBitSet m j) fun i _ ↦ measurable_pi_apply i)
    le_rfl

private lemma iIndepFun_of_measurable_blockSigma {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Z : ∀ i, Ω → β i} (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {S : ℕ → Set ι} (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂))
    {U : ℕ → Ω → ℝ} (hU : ∀ j, Measurable[TauCeti.Probability.blockSigma Z (S j)] (U j)) :
    iIndepFun U μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hTsets : ∀ i ∈ T, MeasurableSet (sets i) := fun i hi ↦
      hsets i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih hTsets]
    have hdisj_aT : Disjoint (S a) (⋃ i ∈ T, S i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (ne_of_mem_of_not_mem hi ha).symm
    have hm_T : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ T, S i)]
        (⋂ i ∈ T, U i ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet T) fun i hi ↦
        TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
          ((hU i) (hTsets i hi))
    exact (Indep_iff _ _ μ).mp
      (TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisj_aT)
      (U a ⁻¹' sets a) (⋂ i ∈ T, U i ⁻¹' sets i)
      ((hU a) (hsets a (Finset.mem_insert_self a T))) hm_T

private lemma iIndepFun_blkU (m : ℕ) : iIndepFun (blkU m) (dyadicBitMeasure m) := by
  have hcoord : iIndepFun (coord m) (dyadicBitMeasure m) := by
    rw [dyadicBitMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin m) (x : ℕ) ↦ x)
      (fun _ ↦ aemeasurable_id)
  exact iIndepFun_of_measurable_blockSigma hcoord (fun i ↦ measurable_pi_apply i)
    (blkBitSet_pairwiseDisjoint m) (measurable_blkU_blockSigma m)

private lemma abs_distInt_sub_distInt_le (x y : ℝ) :
    |Real.distInt x - Real.distInt y| ≤ |x - y| := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [show Real.distInt x ≤ Real.distInt (x - y) + Real.distInt y by
      simpa using Real.distInt_add_le (x - y) y,
      show Real.distInt (x - y) ≤ |x - y| by simpa using Real.distInt_le_abs_sub_int (x - y) 0]
  · linarith [show Real.distInt y ≤ Real.distInt (y - x) + Real.distInt x by
      simpa using Real.distInt_add_le (y - x) x,
      show Real.distInt (y - x) ≤ |x - y| by
        rw [abs_sub_comm]; simpa using Real.distInt_le_abs_sub_int (y - x) 0]

private lemma bitsToNat_eq_sum_range (m : ℕ) (ω : Fin m → ℕ) :
    (bitsToNat m ω : ℝ) = ∑ i ∈ Finset.range m, bitAt m ω i * (2 : ℝ) ^ i := by
  rw [bitsToNat_def]; push_cast; symm
  refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp hi⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congr_arg Fin.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, by ext; rfl⟩) fun i hi ↦ ?_
  simp [bitAt, Finset.mem_range.mp hi]

private lemma abs_distInt_bitsToNat_sub_truncBitDist_le {m r : ℕ} (hrm : r < m)
    (hKr : bufLen m ≤ r + 1) (ω : Fin m → ℕ) :
    |Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - truncBitDist m r ω| ≤
      1 / (2 : ℝ) ^ (bufLen m) := by
  set K : ℕ := bufLen m
  set a : ℕ := r + 1 - K
  have ha_le : a ≤ r + 1 := Nat.sub_le (r + 1) K
  have hsplit : (bitsToNat m ω : ℝ) =
      (∑ i ∈ Finset.range a, bitAt m ω i * (2 : ℝ) ^ i) +
      (∑ i ∈ Finset.Ico a (r + 1), bitAt m ω i * (2 : ℝ) ^ i) +
      (∑ i ∈ Finset.Ico (r + 1) m, bitAt m ω i * (2 : ℝ) ^ i) := by
    rw [bitsToNat_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ hrm,
      ← Finset.sum_range_add_sum_Ico _ ha_le]
  have hpow_ne : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
  have hint : ∃ z : ℕ,
      (∑ i ∈ Finset.Ico (r + 1) m, bitAt m ω i * (2 : ℝ) ^ i) / (2 : ℝ) ^ (r + 1) = z := by
    refine ⟨∑ i ∈ Finset.Ico (r + 1) m,
      (if h : i < m then ω ⟨i, h⟩ % 2 else 0) * 2 ^ (i - (r + 1)), ?_⟩
    rw [Finset.sum_div]; push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ge : r + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_add : i = (r + 1) + (i - (r + 1)) := by omega
    rw [hi_add, pow_add]
    have hbit : bitAt m ω ((r + 1) + (i - (r + 1))) =
        ((if h : (r + 1) + (i - (r + 1)) < m then ω ⟨_, h⟩ % 2 else 0 : ℕ) : ℝ) := by
      dsimp only [bitAt]; split_ifs <;> simp
    rw [hbit, Nat.add_sub_cancel_left]; field_simp [hpow_ne]
  obtain ⟨z, hz⟩ := hint
  have hmid : (∑ i ∈ Finset.Ico a (r + 1), bitAt m ω i * (2 : ℝ) ^ i) / (2 : ℝ) ^ (r + 1) =
      ∑ i ∈ Finset.Ico a (r + 1), bitAt m ω i / (2 : ℝ) ^ (r + 1 - i) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpow_eq : (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ i * (2 : ℝ) ^ (r + 1 - i) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hi).2.le]
    rw [hpow_eq]; have : (2 : ℝ) ^ i ≠ 0 := by positivity
    field_simp [this]
  have hdiv : (bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1) =
      (∑ i ∈ Finset.range a, bitAt m ω i * (2 : ℝ) ^ i) / (2 : ℝ) ^ (r + 1) +
      (∑ i ∈ Finset.Ico a (r + 1), bitAt m ω i / (2 : ℝ) ^ (r + 1 - i)) + ((z : ℤ) : ℝ) := by
    rw [hsplit, add_div, add_div, hmid, hz, Int.cast_natCast]
  rw [hdiv, Real.distInt_add_intCast]
  refine (abs_distInt_sub_distInt_le _ _).trans ?_
  rw [add_sub_cancel_right]
  have hbit_nn : ∀ i, 0 ≤ bitAt m ω i := fun i ↦ by dsimp only [bitAt]; split_ifs <;> positivity
  have hbit_le1 : ∀ i, bitAt m ω i ≤ 1 := fun i ↦ by
    dsimp only [bitAt]; split_ifs
    · exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)
    · norm_num
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hbit_nn i) (by positivity)) (by positivity))]
  have hsum_le : ∑ i ∈ Finset.range a, bitAt m ω i * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ a := by
    have hle1 : ∑ i ∈ Finset.range a, bitAt m ω i * (2 : ℝ) ^ i ≤
        ∑ i ∈ Finset.range a, (2 : ℝ) ^ i :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa using mul_le_mul_of_nonneg_right (hbit_le1 i) (pow_nonneg zero_le_two i)
    have hgeom : ∑ i ∈ Finset.range a, (2 : ℝ) ^ i + 1 = (2 : ℝ) ^ a := by
      induction a with
      | zero => simp
      | succ a ih => rw [Finset.sum_range_succ, pow_succ']; linarith
    linarith
  have hpow_ar : (2 : ℝ) ^ a / (2 : ℝ) ^ (r + 1) = 1 / (2 : ℝ) ^ K := by
    have hr_eq : r + 1 = a + K := by omega
    rw [hr_eq, pow_add]; have : (2 : ℝ) ^ a ≠ 0 := by positivity
    field_simp [this]
  exact (div_le_div_of_nonneg_right hsum_le (by positivity)).trans_eq hpow_ar

private lemma truncBitDist_memLp (m r : ℕ) :
    MemLp (truncBitDist m r) 2 (dyadicBitMeasure m) := by
  have hbit_meas : ∀ i : ℕ, Measurable (fun ω : Fin m → ℕ ↦ bitAt m ω i) := fun i ↦ by
    by_cases hi : i < m
    · rw [show (fun ω : Fin m → ℕ ↦ bitAt m ω i) = fun ω ↦ ((ω ⟨i, hi⟩ % 2 : ℕ) : ℝ) from
        funext fun ω ↦ by simp [bitAt, hi]]
      exact (Measurable.of_discrete (f := fun x : ℕ ↦ ((x % 2 : ℕ) : ℝ))).comp
        (measurable_pi_apply (⟨i, hi⟩ : Fin m))
    · rw [show (fun ω : Fin m → ℕ ↦ bitAt m ω i) = fun _ ↦ (0 : ℝ) from
        funext fun ω ↦ by simp [bitAt, hi]]
      exact measurable_const
  have hm : Measurable (truncBitDist m r) :=
    Real.continuous_distInt.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ (hbit_meas i).div_const _)
  refine MemLp.of_bound hm.aestronglyMeasurable (1 / 2) (.of_forall fun ω ↦ ?_)
  dsimp only [truncBitDist]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.distInt_nonneg _)]
  exact Real.distInt_le_half _

private lemma abs_blkU_le (m j : ℕ) (ω : Fin m → ℕ) :
    |blkU m j ω| ≤ (blkLen m : ℝ) / 2 := by
  dsimp only [blkU]; split_ifs with hj
  · have hterm : ∀ r,
        |truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m)| ≤ 1 / 2 := by
      intro r
      have h0 : 0 ≤ truncBitDist m r ω := Real.distInt_nonneg _
      have h1 : truncBitDist m r ω ≤ 1 / 2 := Real.distInt_le_half _
      have hi0 : 0 ≤ ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m) :=
        integral_nonneg fun _ ↦ Real.distInt_nonneg _
      have hi1 : ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m) ≤ 1 / 2 :=
        (integral_mono ((truncBitDist_memLp m r).integrable one_le_two) (integrable_const _)
          fun _ ↦ Real.distInt_le_half _).trans_eq (by simp)
      rw [abs_le]; constructor <;> linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun r _ ↦ hterm r).trans_eq ?_)
    rw [Finset.sum_const, blkIndices_card, nsmul_eq_mul]; ring
  · rw [abs_zero]; positivity

private lemma blkU_memLp (m j : ℕ) : MemLp (blkU m j) 2 (dyadicBitMeasure m) :=
  MemLp.of_bound (measurable_blkU m j).aestronglyMeasurable ((blkLen m : ℝ) / 2)
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_blkU_le m j ω)

private lemma integral_blkU_eq_zero (m j : ℕ) :
    ∫ ω, blkU m j ω ∂(dyadicBitMeasure m) = 0 := by
  dsimp only [blkU]; split_ifs with hj
  · rw [MeasureTheory.integral_finsetSum (blkIndices m j) (f := fun r ω ↦
        truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m))
      fun r _ ↦ ((truncBitDist_memLp m r).integrable one_le_two).sub (integrable_const _)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_sub ((truncBitDist_memLp m r).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  · simp

private lemma add_pow_eight_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 8 ≤ 256 * (a ^ 8 + b ^ 8) := by
  have hpow : (a + b) ^ 8 ≤ (2 * max a b) ^ 8 :=
    pow_le_pow_left₀ (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) 8
  have hpow_max : (max a b) ^ 8 ≤ a ^ 8 + b ^ 8 := by
    rcases le_total a b with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith [pow_nonneg ha 8, pow_nonneg hb 8]
  linarith [show (2 * max a b) ^ 8 = 256 * (max a b) ^ 8 by ring]

private lemma tendsto_blkLen_div_sqrt :
    Tendsto (fun m : ℕ ↦ (blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) atTop (𝓝 0) := by
  let C : ℝ := 512 * (256 * ((16 : ℝ) ^ 8 + (20 : ℝ) ^ 8)) * (48 : ℝ) ^ 4
  have hpow_bd : ∀ m ≥ 1,
      ((blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) ^ 8 ≤ C * ((m : ℝ) + 2) ^ 3 / (m : ℝ) ^ 4 := by
    intro m hm
    set s : ℕ := Nat.sqrt (Nat.sqrt (m + 1))
    set l : ℕ := Nat.log 2 (m + 2)
    set q : ℕ := l / 8
    have hs4 : s ^ 4 ≤ m + 1 := by
      have h1 : s ^ 2 ≤ Nat.sqrt (m + 1) := by simpa [sq] using Nat.sqrt_le' (Nat.sqrt (m + 1))
      have h2 : (Nat.sqrt (m + 1)) ^ 2 ≤ m + 1 := by simpa [sq] using Nat.sqrt_le' (m + 1)
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring]; exact (Nat.pow_le_pow_left h1 2).trans h2
    have hq8 : q ^ 8 ≤ m + 2 := calc
      q ^ 8 ≤ (2 ^ q) ^ 8 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8
      _ = 2 ^ (8 * q) := by rw [← pow_mul, mul_comm q 8]
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos (Nat.mul_div_le l 8)
      _ ≤ m + 2 := Nat.pow_log_le_self 2 (by omega)
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsR8 : ((s : ℝ) + 1) ^ 8 ≤ 512 * ((m : ℝ) + 2) ^ 2 := by
      have hs8 : (s : ℝ) ^ 8 ≤ ((m : ℝ) + 1) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs4 : (s : ℝ) ^ 4 ≤ m + 1) 2
        linarith [show ((s : ℝ) ^ 4) ^ 2 = (s : ℝ) ^ 8 by ring]
      have h1 := add_pow_eight_le (Nat.cast_nonneg s) zero_le_one
      have h2 : (s : ℝ) ^ 8 + (1 : ℝ) ^ 8 ≤ 2 * ((m : ℝ) + 2) ^ 2 := by
        nlinarith [sq_nonneg ((m : ℝ) + 2)]
      linarith
    have hkR8 : (bufLen m : ℝ) ^ 8 ≤ (256 * ((16 : ℝ) ^ 8 + (20 : ℝ) ^ 8)) * ((m : ℝ) + 2) := by
      have hK8 : (bufLen m : ℝ) ^ 8 ≤ (16 * (q : ℝ) + 20) ^ 8 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (show bufLen m ≤ 16 * q + 20 by dsimp [bufLen]; omega)) 8
      have hqR8 : (q : ℝ) ^ 8 ≤ (m : ℝ) + 2 := by exact_mod_cast hq8
      have h1 := add_pow_eight_le (a := 16 * (q : ℝ)) (b := (20 : ℝ))
        (by positivity) (by norm_num)
      have h2 : (16 * (q : ℝ)) ^ 8 + (20 : ℝ) ^ 8 ≤
          ((16 : ℝ) ^ 8 + (20 : ℝ) ^ 8) * ((m : ℝ) + 2) := by
        rw [mul_pow]; nlinarith [show (1 : ℝ) ≤ (m : ℝ) + 2 by linarith]
      nlinarith
    have hL8 : (blkLen m : ℝ) ^ 8 ≤
        512 * (256 * ((16 : ℝ) ^ 8 + (20 : ℝ) ^ 8)) * ((m : ℝ) + 2) ^ 3 := by
      rw [show (blkLen m : ℝ) = ((s : ℝ) + 1) * (bufLen m : ℝ) by
          dsimp [blkLen]; push_cast [s]; ring, mul_pow]
      exact (mul_le_mul hsR8 hkR8 (by positivity) (by positivity)).trans_eq (by ring)
    have hden : (Real.sqrt ((m : ℝ) / 48)) ^ 8 = ((m : ℝ) / 48) ^ 4 := by
      rw [show Real.sqrt ((m : ℝ) / 48) ^ 8 = (Real.sqrt ((m : ℝ) / 48) ^ 2) ^ 4 by ring,
        Real.sq_sqrt (by positivity)]
    rw [div_pow, hden]
    exact (div_le_div_of_nonneg_right hL8 (by positivity)).trans_eq (by dsimp [C]; ring)
  have hlim_pow : Tendsto (fun m : ℕ ↦ C * ((m : ℝ) + 2) ^ 3 / (m : ℝ) ^ 4) atTop (𝓝 0) := by
    have hrew : ∀ᶠ m : ℕ in atTop,
        C * ((m : ℝ) + 2) ^ 3 / (m : ℝ) ^ 4 = C * (1 + 2 / (m : ℝ)) ^ 3 * (m : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm_ne]
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun m : ℕ ↦ 1 + 2 / (m : ℝ)) atTop (𝓝 (1 + 2 * 0)) := by
      simpa only [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    simpa using ((tendsto_const_nhds.mul (h1.pow 3)).mul hinv)
  have h8 : Tendsto (fun m : ℕ ↦ ((blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) ^ 8) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_pow
      (Eventually.of_forall fun _ ↦ pow_nonneg (by positivity) 8)
      (eventually_ge_atTop 1 |>.mono hpow_bd)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h8) (ε ^ 8) (pow_pos hε 8)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm ⊢
  by_contra! hle; exact not_lt_of_ge (pow_le_pow_left₀ hε.le hle 8) hm

private lemma tendsto_sqrt_sqrt_atTop :
    Tendsto (fun m : ℕ ↦ (Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_ge b
  refine ⟨N ^ 4, fun m hm ↦ ?_⟩
  have h1 : N ^ 2 ≤ Nat.sqrt (m + 1) :=
    Nat.le_sqrt.mpr (by rw [show N ^ 2 * N ^ 2 = N ^ 4 by ring]; omega)
  have h2R : (N : ℝ) ≤ (Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) := by
    exact_mod_cast Nat.le_sqrt.mpr (by rw [← sq]; exact h1)
  linarith

private lemma tendsto_trunc_err_div_sqrt :
    Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)) / Real.sqrt ((m : ℝ) / 48))
      atTop (𝓝 0) := by
  have hbd : ∀ᶠ m : ℕ in atTop,
      (2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)) / Real.sqrt ((m : ℝ) / 48) ≤
        2 * Real.sqrt 48 / ((m : ℝ) + 2) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2K : ((m : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ (bufLen m) := by
      have hlog := Nat.lt_pow_succ_log_self one_lt_two (m + 2)
      exact_mod_cast calc (m + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (m + 2) + 1)) ^ 2 :=
          Nat.pow_le_pow_left hlog.le 2
        _ = 2 ^ (2 * Nat.log 2 (m + 2) + 2) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (bufLen m) := Nat.pow_le_pow_right two_pos (by dsimp [bufLen]; omega)
    have hsq : 1 / Real.sqrt ((m : ℝ) / 48) ≤ Real.sqrt 48 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := le_trans (by norm_num) (Real.sqrt_le_sqrt hm1)
      exact h1.trans_eq (by rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring)
    have h1 : 2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m) ≤ 2 / ((m : ℝ) + 2) := by
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      calc 2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)
          ≤ 2 * ((m : ℝ) + 2) / ((m : ℝ) + 2) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hm2_pos) h2K
        _ = 2 / ((m : ℝ) + 2) := by field_simp [hm2_pos.ne']
    calc (2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)) / Real.sqrt ((m : ℝ) / 48)
        = (2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)) * (1 / Real.sqrt ((m : ℝ) / 48)) := by ring
      _ ≤ (2 / ((m : ℝ) + 2)) * Real.sqrt 48 := mul_le_mul h1 hsq (by positivity) (by positivity)
      _ = 2 * Real.sqrt 48 / ((m : ℝ) + 2) := by ring
  have hlim : Tendsto (fun m : ℕ ↦ 2 * Real.sqrt 48 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * Real.sqrt 48)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) hbd

private def bigIndices (m : ℕ) : Finset ℕ := (Finset.range (numBlk m)).biUnion (blkIndices m)

private def bufIndices (m : ℕ) : Finset ℕ := Finset.range m \ bigIndices m

private lemma bigIndices_subset_range (m : ℕ) : bigIndices m ⊆ Finset.range m :=
  Finset.biUnion_subset.mpr fun _ hj ↦ blkIndices_subset_range (Finset.mem_range.mp hj)

private lemma tendsto_bufIndices_card_div :
    Tendsto (fun m : ℕ ↦ ((bufIndices m).card : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hcard : ∀ m : ℕ, (bufIndices m).card ≤ numBlk m * bufLen m + stepLen m := fun m ↦ by
    have hbig : (bigIndices m).card = numBlk m * blkLen m := by
      rw [bigIndices, Finset.card_biUnion (blkIndices_pairwiseDisjoint m)]
      simp only [blkIndices_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [bufIndices, Finset.card_sdiff_of_subset (bigIndices_subset_range m), Finset.card_range,
      hbig]
    have hdiv : numBlk m * stepLen m + m % stepLen m = m := Nat.div_add_mod' m (stepLen m)
    have hmod : m % stepLen m < stepLen m := Nat.mod_lt m (by have := twelve_le_stepLen m; omega)
    have hstep : stepLen m = blkLen m + bufLen m := rfl
    rw [hstep] at hdiv hmod; rw [mul_add] at hdiv; omega
  have hbd : ∀ᶠ m : ℕ in atTop, ((bufIndices m).card : ℝ) / (m : ℝ) ≤
      1 / ((Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) + 1) +
        2 * ((blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) *
          (Real.sqrt ((m : ℝ) / 48) / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hs_pos : (0 : ℝ) < (Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) + 1 := by positivity
    have hstep_pos : (0 : ℝ) < (stepLen m : ℝ) := by
      exact_mod_cast (by have := twelve_le_stepLen m; omega)
    have hnum : (numBlk m : ℝ) ≤ (m : ℝ) / (stepLen m : ℝ) := by
      rw [le_div_iff₀ hstep_pos]; exact_mod_cast Nat.div_mul_le_self m (stepLen m)
    have hblk : ((Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) + 1) * (bufLen m : ℝ) ≤ (stepLen m : ℝ) := by
      exact_mod_cast (show blkLen m ≤ stepLen m from Nat.le_add_right _ _)
    have hterm1 : (numBlk m : ℝ) * (bufLen m : ℝ) / (m : ℝ) ≤
        1 / ((Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) + 1) := by
      calc (numBlk m : ℝ) * (bufLen m : ℝ) / (m : ℝ)
          ≤ ((m : ℝ) / (stepLen m : ℝ)) * (bufLen m : ℝ) / (m : ℝ) := by gcongr
        _ = (bufLen m : ℝ) / (stepLen m : ℝ) := by field_simp [hm_pos.ne']
        _ ≤ 1 / ((Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) + 1) := by
            rw [div_le_div_iff₀ hstep_pos hs_pos, one_mul, mul_comm]; exact hblk
    have hterm2 : (stepLen m : ℝ) / (m : ℝ) ≤ 2 * ((blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) *
        (Real.sqrt ((m : ℝ) / 48) / (m : ℝ)) := by
      have hsq_pos : 0 < Real.sqrt ((m : ℝ) / 48) := Real.sqrt_pos.mpr (by positivity)
      have hstep_le : (stepLen m : ℝ) ≤ 2 * (blkLen m : ℝ) := by
        exact_mod_cast (by have := bufLen_le_blkLen m; dsimp [stepLen]; omega)
      calc (stepLen m : ℝ) / (m : ℝ) ≤ 2 * (blkLen m : ℝ) / (m : ℝ) := by gcongr
        _ = 2 * ((blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) *
              (Real.sqrt ((m : ℝ) / 48) / (m : ℝ)) := by field_simp [hsq_pos.ne', hm_pos.ne']
    have h1 : ((bufIndices m).card : ℝ) ≤ (numBlk m : ℝ) * (bufLen m : ℝ) + (stepLen m : ℝ) := by
      exact_mod_cast hcard m
    calc ((bufIndices m).card : ℝ) / (m : ℝ)
        ≤ ((numBlk m : ℝ) * (bufLen m : ℝ) + (stepLen m : ℝ)) / (m : ℝ) := by gcongr
      _ = (numBlk m : ℝ) * (bufLen m : ℝ) / (m : ℝ) + (stepLen m : ℝ) / (m : ℝ) := add_div _ _ _
      _ ≤ _ := add_le_add hterm1 hterm2
  have hsqrt_div_m : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) / 48) / (m : ℝ)) atTop (𝓝 0) := by
    have hrew : ∀ᶠ m : ℕ in atTop,
        Real.sqrt ((m : ℝ) / 48) / (m : ℝ) = (Real.sqrt (48 * (m : ℝ)))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [← one_div, div_eq_div_iff hm_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne', one_mul,
        ← Real.sqrt_mul (by positivity),
        show (m : ℝ) / 48 * (48 * (m : ℝ)) = (m : ℝ) ^ 2 by ring, Real.sqrt_sq hm_pos.le]
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    exact tendsto_inv_atTop_zero.comp <| (Real.tendsto_sqrt_atTop).comp <|
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun m : ℕ ↦ 1 / ((Nat.sqrt (Nat.sqrt (m + 1)) : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_sqrt_sqrt_atTop
  have hlim2 : Tendsto (fun m : ℕ ↦ 2 * ((blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) *
      (Real.sqrt ((m : ℝ) / 48) / (m : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_blkLen_div_sqrt).mul hsqrt_div_m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim1.add hlim2) (Eventually.of_forall fun _ ↦ by positivity) hbd

private lemma integral_sum_sq_eq_sum_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, f i ω * f j ω ∂μ = 0) :
    ∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ := by
  have hint_prod : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ f i ω * f j ω) μ :=
    fun i hi j hj ↦ (hf i hi).integrable_mul (hf j hj)
  rw [show (fun ω ↦ (∑ i ∈ s, f i ω) ^ 2) = fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, f i ω * f j ω from
    funext fun ω ↦ by rw [sq, Finset.sum_mul_sum],
    MeasureTheory.integral_finsetSum s fun i hi ↦
      integrable_finsetSum s fun j hj ↦ hint_prod i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [MeasureTheory.integral_finsetSum s fun j hj ↦ hint_prod i hi j hj,
    Finset.sum_eq_single i (fun j hj hne ↦ horth i hi j hj hne.symm) fun hni ↦ absurd hi hni]
  simp_rw [← sq]

private lemma cauchy_schwarz_integral_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  set A : ℝ := ∫ ω, f ω ^ 2 ∂μ; set B : ℝ := ∫ ω, g ω ^ 2 ∂μ; set C : ℝ := ∫ ω, f ω * g ω ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ A + 2 * c * C + c ^ 2 * B := fun c ↦ by
    have heq : (fun ω ↦ (f ω + c * g ω) ^ 2) =
        fun ω ↦ f ω ^ 2 + 2 * c * (f ω * g ω) + c ^ 2 * g ω ^ 2 := by ext ω; ring
    have h2c : Integrable (fun ω ↦ 2 * c * (f ω * g ω)) μ :=
      (hf.integrable_mul hg).const_mul (2 * c)
    have hc2 : Integrable (fun ω ↦ c ^ 2 * g ω ^ 2) μ := hg.integrable_sq.const_mul (c ^ 2)
    have h1 : Integrable (fun ω ↦ f ω ^ 2 + 2 * c * (f ω * g ω)) μ := hf.integrable_sq.add h2c
    have hnn : 0 ≤ ∫ ω, (f ω + c * g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [heq, integral_add h1 hc2, integral_add hf.integrable_sq h2c,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · rw [← hB0, mul_zero]; by_contra! hpos
      have hCne : C ≠ 0 := fun h ↦ by simp [h] at hpos
      have hc := hquad (-(A + 1) / (2 * C)); rw [← hB0, mul_zero, add_zero] at hc
      have hmul : 2 * (-(A + 1) / (2 * C)) * C = -(A + 1) := by field_simp [hCne]
      linarith
    · have hc := hquad (-C / B)
      rw [show A + 2 * (-C / B) * C + (-C / B) ^ 2 * B = A - C ^ 2 / B by
        field_simp [hBpos.ne']; ring, sub_nonneg, div_le_iff₀ hBpos] at hc
      linarith
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have heq : (fun ω ↦ (f ω + g ω) ^ 2) = fun ω ↦ f ω ^ 2 + 2 * (f ω * g ω) + g ω ^ 2 := by
    ext ω; ring
  have h2 : Integrable (fun ω ↦ 2 * (f ω * g ω)) μ := (hf.integrable_mul hg).const_mul 2
  have h1 : Integrable (fun ω ↦ f ω ^ 2 + 2 * (f ω * g ω)) μ := hf.integrable_sq.add h2
  have hint : ∫ ω, (f ω + g ω) ^ 2 ∂μ ≤
      (Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ)) ^ 2 := by
    rw [heq, integral_add h1 hg.integrable_sq, integral_add hf.integrable_sq h2,
      integral_const_mul]
    have hcs := cauchy_schwarz_integral_mul hf hg
    have ha2 := Real.sq_sqrt (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (f ω))
    have hb2 := Real.sq_sqrt (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (g ω))
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hint⟩

private lemma memLp_fun_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from funext fun ω ↦ by simp]
  exact memLp_finsetSum' s hf

private noncomputable def sumCenteredOn (m : ℕ) (S : Finset ℕ) (ω : Fin m → ℕ) : ℝ :=
  ∑ r ∈ S, (Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4)

private lemma memLp_distInt_sub (m r : ℕ) :
    MemLp (fun ω : Fin m → ℕ ↦
      Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) 2 (dyadicBitMeasure m) := by
  have hm : Measurable (fun ω : Fin m → ℕ ↦
      Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) :=
    (Real.continuous_distInt.measurable.comp
      (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_bitsToNat m)).div_const _)).sub_const _
  refine MemLp.of_bound hm.aestronglyMeasurable (1 / 4) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.distInt_nonneg ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)),
    Real.distInt_le_half ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1))]

private lemma memLp_sumCenteredOn (m : ℕ) (S : Finset ℕ) :
    MemLp (sumCenteredOn m S) 2 (dyadicBitMeasure m) :=
  memLp_fun_finsetSum S fun r _ ↦ memLp_distInt_sub m r

private lemma integral_sumCenteredOn_sq {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range m) :
    ∫ ω, (sumCenteredOn m S ω) ^ 2 ∂(dyadicBitMeasure m) =
      ∑ r ∈ S, (1 / 48 + 1 / (24 * (4 : ℝ) ^ r)) := by
  change ∫ ω, (∑ r ∈ S,
      (Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4)) ^ 2
        ∂(dyadicBitMeasure m) = _
  rw [integral_sum_sq_eq_sum_integral_sq S (fun r _ ↦ memLp_distInt_sub m r)]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r < m := Finset.mem_range.mp (hS hr)
    rw [integral_comp_bitsToNat m fun n : ℕ ↦
        (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) ^ 2,
      sum_distInt_sub_sq_eq hrm]
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpow]
  · intro r₁ hr₁ r₂ hr₂ hne
    have h1m : r₁ < m := Finset.mem_range.mp (hS hr₁)
    have h2m : r₂ < m := Finset.mem_range.mp (hS hr₂)
    rw [integral_comp_bitsToNat m fun n : ℕ ↦
      (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₁ + 1)) - 1 / 4) *
      (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₂ + 1)) - 1 / 4)]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [sum_distInt_sub_cov_eq_zero hlt h2m, zero_div]
    · have hswap : (∑ n ∈ Finset.range (2 ^ m),
          (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₁ + 1)) - 1 / 4) *
          (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₂ + 1)) - 1 / 4)) =
          ∑ n ∈ Finset.range (2 ^ m),
            (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₂ + 1)) - 1 / 4) *
            (Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r₁ + 1)) - 1 / 4) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hswap, sum_distInt_sub_cov_eq_zero hlt h1m, zero_div]

private lemma integral_sumCenteredOn_range_bounds (m : ℕ) :
    (m : ℝ) / 48 ≤ ∫ ω, (sumCenteredOn m (Finset.range m) ω) ^ 2 ∂(dyadicBitMeasure m) ∧
      ∫ ω, (sumCenteredOn m (Finset.range m) ω) ^ 2 ∂(dyadicBitMeasure m) ≤
        (m : ℝ) / 48 + 1 / 18 := by
  rw [integral_sumCenteredOn_sq (Finset.Subset.refl _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hgeom : ∑ r ∈ Finset.range m, 1 / (24 * (4 : ℝ) ^ r) ≤ 1 / 18 := by
    have h4 : ∑ r ∈ Finset.range m, ((1 / 4 : ℝ) ^ r) ≤ 4 / 3 := by
      have hsum : (3 / 4 : ℝ) * ∑ r ∈ Finset.range m, (1 / 4 : ℝ) ^ r = 1 - (1 / 4 : ℝ) ^ m := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
      linarith [show 0 ≤ (1 / 4 : ℝ) ^ m by positivity]
    rw [show ∑ r ∈ Finset.range m, 1 / (24 * (4 : ℝ) ^ r) =
        (1 / 24) * ∑ r ∈ Finset.range m, (1 / 4 : ℝ) ^ r by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [one_div_pow]; ring]
    linarith
  have hnn : 0 ≤ ∑ r ∈ Finset.range m, 1 / (24 * (4 : ℝ) ^ r) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  constructor <;> linarith

private lemma abs_sumCenteredOn_big_sub_blkU_le (m : ℕ) (ω : Fin m → ℕ) :
    |sumCenteredOn m (bigIndices m) ω - ∑ j ∈ Finset.range (numBlk m), blkU m j ω| ≤
      2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m) := by
  have hbig : sumCenteredOn m (bigIndices m) ω =
      ∑ j ∈ Finset.range (numBlk m), sumCenteredOn m (blkIndices m j) ω :=
    Finset.sum_biUnion (blkIndices_pairwiseDisjoint m)
  have hblk : ∑ j ∈ Finset.range (numBlk m), blkU m j ω =
      ∑ j ∈ Finset.range (numBlk m), ∑ r ∈ blkIndices m j,
        (truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m)) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [blkU, Finset.mem_range.mp hj]
  rw [hbig, hblk, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (numBlk m),
      |sumCenteredOn m (blkIndices m j) ω - ∑ r ∈ blkIndices m j,
          (truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m))| ≤
        (blkLen m : ℝ) * (2 / (2 : ℝ) ^ (bufLen m)) := by
    intro j hj
    have hj_lt : j < numBlk m := Finset.mem_range.mp hj
    dsimp only [sumCenteredOn]; rw [← Finset.sum_sub_distrib]
    have hinner : ∀ r ∈ blkIndices m j,
        |(Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) -
            (truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m))| ≤
          2 / (2 : ℝ) ^ (bufLen m) := by
      intro r hr
      have hrm : r < m := Finset.mem_range.mp (blkIndices_subset_range hj_lt hr)
      have hKr : bufLen m ≤ r + 1 := by rw [blkIndices, Finset.mem_Ico] at hr; omega
      have hpt := abs_distInt_bitsToNat_sub_truncBitDist_le hrm hKr ω
      have hmean_eq : ∫ ω', Real.distInt ((bitsToNat m ω' : ℝ) / (2 : ℝ) ^ (r + 1))
          ∂(dyadicBitMeasure m) = 1 / 4 := by
        rw [integral_comp_bitsToNat m fun n : ℕ ↦ Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)),
          sum_distInt_dyadic_eq hrm]
        have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpow]
      have hint_dist : Integrable
          (fun ω' ↦ Real.distInt ((bitsToNat m ω' : ℝ) / (2 : ℝ) ^ (r + 1)))
          (dyadicBitMeasure m) := by
        have hm : Measurable (fun ω' : Fin m → ℕ ↦
            Real.distInt ((bitsToNat m ω' : ℝ) / (2 : ℝ) ^ (r + 1))) :=
          Real.continuous_distInt.measurable.comp (((Measurable.of_discrete
            (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_bitsToNat m)).div_const _)
        exact (MemLp.of_bound hm.aestronglyMeasurable (1 / 2) (.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.distInt_nonneg _)]
          exact Real.distInt_le_half _)).integrable one_le_two
      have hint_err :
          |1 / 4 - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m)| ≤
            1 / (2 : ℝ) ^ (bufLen m) := by
        rw [← hmean_eq, ← integral_sub hint_dist ((truncBitDist_memLp m r).integrable one_le_two)]
        refine abs_integral_le_integral_abs.trans
          ((integral_mono (hint_dist.sub ((truncBitDist_memLp m r).integrable one_le_two)).abs
            (integrable_const _)
            fun ω' ↦ abs_distInt_bitsToNat_sub_truncBitDist_le hrm hKr ω').trans_eq (by simp))
      rw [show (Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - 1 / 4) -
            (truncBitDist m r ω - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m)) =
          (Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - truncBitDist m r ω) -
            (1 / 4 - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m)) by ring]
      have hadd2 : (1 : ℝ) / (2 : ℝ) ^ (bufLen m) + 1 / (2 : ℝ) ^ (bufLen m) =
          2 / (2 : ℝ) ^ (bufLen m) := by ring
      linarith [abs_sub
        (Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1)) - truncBitDist m r ω)
        (1 / 4 - ∫ ω', truncBitDist m r ω' ∂(dyadicBitMeasure m))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hinner).trans_eq ?_)
    rw [Finset.sum_const, blkIndices_card, nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (numBlk m : ℝ) * ((blkLen m : ℝ) * (2 / (2 : ℝ) ^ (bufLen m)))
      = ((numBlk m * blkLen m : ℕ) : ℝ) * (2 / (2 : ℝ) ^ (bufLen m)) := by push_cast; ring
    _ ≤ (m : ℝ) * (2 / (2 : ℝ) ^ (bufLen m)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans
          (Nat.div_mul_le_self m (stepLen m))
    _ = 2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m) := by ring

private noncomputable def scaledBlkU (m j : ℕ) (ω : Fin m → ℕ) : ℝ :=
  (Real.sqrt ((m : ℝ) / 48))⁻¹ * blkU m j ω

private noncomputable def scaledFullSum (m : ℕ) (ω : Fin m → ℕ) : ℝ :=
  (dyadicDistSum m (bitsToNat m ω) - (m : ℝ) / 4) / Real.sqrt ((m : ℝ) / 48)

private lemma scaledFullSum_eq (m : ℕ) (ω : Fin m → ℕ) :
    scaledFullSum m ω = (Real.sqrt ((m : ℝ) / 48))⁻¹ * sumCenteredOn m (Finset.range m) ω := by
  dsimp only [scaledFullSum, dyadicDistSum, sumCenteredOn]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_inv_mul]
  ring

private lemma tendsto_sqrt_integral_diff_sq :
    Tendsto (fun m : ℕ ↦ Real.sqrt (∫ ω, (scaledFullSum m ω -
        ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω) ^ 2 ∂(dyadicBitMeasure m)))
      atTop (𝓝 0) := by
  have hbd : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (∫ ω, (scaledFullSum m ω -
          ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω) ^ 2 ∂(dyadicBitMeasure m)) ≤
        Real.sqrt (3 * ((bufIndices m).card : ℝ) / (m : ℝ)) +
          (2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)) / Real.sqrt ((m : ℝ) / 48) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsc_pos : 0 < Real.sqrt ((m : ℝ) / 48) := Real.sqrt_pos.mpr (by positivity)
    set c : ℝ := (Real.sqrt ((m : ℝ) / 48))⁻¹
    let f1 : (Fin m → ℕ) → ℝ := fun ω ↦ c * sumCenteredOn m (bufIndices m) ω
    let f2 : (Fin m → ℕ) → ℝ := fun ω ↦
      c * (sumCenteredOn m (bigIndices m) ω - ∑ j ∈ Finset.range (numBlk m), blkU m j ω)
    have hf1_lp : MemLp f1 2 (dyadicBitMeasure m) :=
      (memLp_sumCenteredOn m (bufIndices m)).const_mul c
    have hf2_lp : MemLp f2 2 (dyadicBitMeasure m) :=
      ((memLp_sumCenteredOn m (bigIndices m)).sub
        (memLp_fun_finsetSum _ fun j _ ↦ blkU_memLp m j)).const_mul c
    have hsplit : ∀ ω, scaledFullSum m ω - ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω =
        f1 ω + f2 ω := fun ω ↦ by
      rw [scaledFullSum_eq]
      have hsdiff : sumCenteredOn m (Finset.range m) ω =
          sumCenteredOn m (bigIndices m) ω + sumCenteredOn m (bufIndices m) ω := by
        dsimp only [sumCenteredOn, bufIndices]
        rw [add_comm, Finset.sum_sdiff (bigIndices_subset_range m)]
      have hU : ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω =
          c * ∑ j ∈ Finset.range (numBlk m), blkU m j ω := by
        dsimp only [scaledBlkU, c]; rw [Finset.mul_sum]
      rw [hsdiff, hU]; dsimp only [f1, f2, c]; ring
    simp_rw [hsplit]
    have hf1_bd : Real.sqrt (∫ ω, f1 ω ^ 2 ∂(dyadicBitMeasure m)) ≤
        Real.sqrt (3 * ((bufIndices m).card : ℝ) / (m : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∫ ω, f1 ω ^ 2 ∂(dyadicBitMeasure m) =
          c ^ 2 * ∫ ω, (sumCenteredOn m (bufIndices m) ω) ^ 2 ∂(dyadicBitMeasure m) := by
        dsimp only [f1]; simp_rw [mul_pow, integral_const_mul]
      have h2 : ∫ ω, (sumCenteredOn m (bufIndices m) ω) ^ 2 ∂(dyadicBitMeasure m) ≤
          ((bufIndices m).card : ℝ) / 16 := by
        have hbuf_sub : bufIndices m ⊆ Finset.range m := Finset.sdiff_subset
        rw [integral_sumCenteredOn_sq hbuf_sub]
        calc ∑ r ∈ bufIndices m, (1 / 48 + 1 / (24 * (4 : ℝ) ^ r))
            ≤ ∑ _r ∈ bufIndices m, (1 / 16 : ℝ) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r := by
                exact_mod_cast Nat.one_le_pow r 4 (by norm_num)
              linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
                (by positivity : (0 : ℝ) < 24) (by linarith : 24 ≤ 24 * (4 : ℝ) ^ r)]
          _ = ((bufIndices m).card : ℝ) / 16 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hc2 : c ^ 2 = 48 / (m : ℝ) := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']
      rw [h1, hc2]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    have hf2_bd : Real.sqrt (∫ ω, f2 ω ^ 2 ∂(dyadicBitMeasure m)) ≤
        (2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)) / Real.sqrt ((m : ℝ) / 48) := by
      let B : ℝ := (2 * (m : ℝ) / (2 : ℝ) ^ (bufLen m)) / Real.sqrt ((m : ℝ) / 48)
      have hB_nn : 0 ≤ B := by positivity
      have hpt : ∀ ω, f2 ω ^ 2 ≤ B ^ 2 := fun ω ↦ by
        rw [← sq_abs (f2 ω), ← sq_abs B, abs_of_nonneg hB_nn]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        dsimp only [f2, c, B]
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (abs_sumCenteredOn_big_sub_blkU_le m ω) hsc_pos.le
      refine Real.sqrt_le_iff.mpr ⟨hB_nn, ?_⟩
      calc ∫ ω, f2 ω ^ 2 ∂(dyadicBitMeasure m)
          ≤ ∫ _ω, B ^ 2 ∂(dyadicBitMeasure m) :=
            integral_mono hf2_lp.integrable_sq (integrable_const _) hpt
        _ = B ^ 2 := by simp
    exact (sqrt_integral_add_sq_le hf1_lp hf2_lp).trans (add_le_add hf1_bd hf2_bd)
  have hlim1 : Tendsto (fun m : ℕ ↦ Real.sqrt (3 * ((bufIndices m).card : ℝ) / (m : ℝ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ 3 * (((bufIndices m).card : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_bufIndices_card_div.const_mul 3
    simpa only [Function.comp_def, mul_div_assoc, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim1.add tendsto_trunc_err_div_sqrt)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hbd

private lemma measurable_scaledFullSum (m : ℕ) : Measurable (scaledFullSum m) := by
  rw [show scaledFullSum m = fun ω ↦
      ((∑ r ∈ Finset.range m, Real.distInt ((bitsToNat m ω : ℝ) / (2 : ℝ) ^ (r + 1))) -
        (m : ℝ) / 4) / Real.sqrt ((m : ℝ) / 48) from
    funext fun ω ↦ by simp [scaledFullSum, dyadicDistSum_def]]
  refine ((Finset.measurable_sum _ fun r _ ↦ Real.continuous_distInt.measurable.comp
    (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_bitsToNat m)).div_const _)).sub_const _).div_const _

/-- **Uniform dyadic Central Limit Theorem**: the empirical CDF of
`(∑ r < m, Real.distInt (n / 2^(r+1)) - m/4) / √(m/48)` over `n < 2^m` converges uniformly on `ℝ`
to the standard Gaussian CDF `cdf (gaussianReal 0 1)`. -/
theorem tendsto_sSup_dyadicDistSum_cdf_gaussianReal :
    Filter.Tendsto (fun m : ℕ ↦ sSup (Set.range fun y : ℝ ↦
      |((@Finset.filter ℕ (fun n : ℕ ↦
        (∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - (m : ℝ) / 4) /
          Real.sqrt ((m : ℝ) / 48) ≤ y) (Classical.decPred _)
        (Finset.range (2 ^ m))).card : ℝ) / (2 : ℝ) ^ m -
        cdf (gaussianReal 0 1) y|))
      Filter.atTop (nhds 0) := by
  classical
  have hscaled_mem : ∀ m j, MemLp (scaledBlkU m j) 2 (dyadicBitMeasure m) :=
    fun m j ↦ (blkU_memLp m j).const_mul _
  have hscaled_indep_all : ∀ m, iIndepFun (scaledBlkU m) (dyadicBitMeasure m) := fun m ↦
    (iIndepFun_blkU m).comp (fun _ x ↦ (Real.sqrt ((m : ℝ) / 48))⁻¹ * x)
      (fun _ ↦ measurable_const_mul _)
  have hscaled_indep : ∀ m, iIndepFun ((Finset.range (numBlk m)).restrict (scaledBlkU m))
      (dyadicBitMeasure m) := fun m ↦ (hscaled_indep_all m).restrict (Finset.range (numBlk m))
  have hscaled_mean : ∀ m j, ∫ ω, scaledBlkU m j ω ∂(dyadicBitMeasure m) = 0 := fun m j ↦ by
    dsimp only [scaledBlkU]; rw [integral_const_mul, integral_blkU_eq_zero, mul_zero]
  have hlind : IsLindebergArray scaledBlkU numBlk dyadicBitMeasure := by
    rw [isLindebergArray_iff]
    refine ⟨fun m j _ ↦ hscaled_mem m j, fun ε hε ↦ tendsto_const_nhds.congr' ?_⟩
    have hbd_lim : Tendsto (fun m : ℕ ↦ (Real.sqrt ((m : ℝ) / 48))⁻¹ * ((blkLen m : ℝ) / 2))
        atTop (𝓝 0) := by
      rw [show (fun m : ℕ ↦ (Real.sqrt ((m : ℝ) / 48))⁻¹ * ((blkLen m : ℝ) / 2)) =
          fun m ↦ ((blkLen m : ℝ) / Real.sqrt ((m : ℝ) / 48)) / 2 from funext fun m ↦ by ring]
      simpa using tendsto_blkLen_div_sqrt.div_const 2
    filter_upwards [(tendsto_order.mp hbd_lim).2 ε hε] with m hm
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hempty : {ω : Fin m → ℕ | ε < |scaledBlkU m j ω|} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro ω hω; rw [Set.mem_ofPred_eq] at hω
      have hle : |scaledBlkU m j ω| ≤ (Real.sqrt ((m : ℝ) / 48))⁻¹ * ((blkLen m : ℝ) / 2) := by
        dsimp only [scaledBlkU]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_left (abs_blkU_le m j ω) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      linarith
    rw [hempty, setIntegral_empty]
  have hsum_var_eq : ∀ m : ℕ,
      ∑ j ∈ Finset.range (numBlk m), ∫ ω, scaledBlkU m j ω ^ 2 ∂(dyadicBitMeasure m) =
        ∫ ω, (∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω) ^ 2 ∂(dyadicBitMeasure m) := by
    intro m; symm
    refine integral_sum_sq_eq_sum_integral_sq (Finset.range (numBlk m))
      (fun j _ ↦ hscaled_mem m j) fun j₁ _ j₂ _ hne ↦ ?_
    have hmul := ((hscaled_indep_all m).indepFun hne).integral_mul_eq_mul_integral
      (hscaled_mem m j₁).aestronglyMeasurable (hscaled_mem m j₂).aestronglyMeasurable
    simpa [hscaled_mean m j₁, hscaled_mean m j₂] using hmul
  have hfull_lp : ∀ m : ℕ, MemLp (scaledFullSum m) 2 (dyadicBitMeasure m) := fun m ↦ by
    rw [show scaledFullSum m = fun ω ↦
        (Real.sqrt ((m : ℝ) / 48))⁻¹ * sumCenteredOn m (Finset.range m) ω from
      funext (scaledFullSum_eq m)]
    exact (memLp_sumCenteredOn m (Finset.range m)).const_mul _
  have hfull_var_lim :
      Tendsto (fun m : ℕ ↦ Real.sqrt (∫ ω, scaledFullSum m ω ^ 2 ∂(dyadicBitMeasure m)))
        atTop (𝓝 1) := by
    have hsq_lim :
        Tendsto (fun m : ℕ ↦ ∫ ω, scaledFullSum m ω ^ 2 ∂(dyadicBitMeasure m)) atTop (𝓝 1) := by
      have hbd : ∀ᶠ m : ℕ in atTop,
          1 ≤ ∫ ω, scaledFullSum m ω ^ 2 ∂(dyadicBitMeasure m) ∧
            ∫ ω, scaledFullSum m ω ^ 2 ∂(dyadicBitMeasure m) ≤ 1 + (48 / 18) / (m : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have heq : ∫ ω, scaledFullSum m ω ^ 2 ∂(dyadicBitMeasure m) = (48 / (m : ℝ)) *
            ∫ ω, (sumCenteredOn m (Finset.range m) ω) ^ 2 ∂(dyadicBitMeasure m) := by
          rw [show (fun ω ↦ scaledFullSum m ω ^ 2) = fun ω ↦
              (48 / (m : ℝ)) * (sumCenteredOn m (Finset.range m) ω) ^ 2 from funext fun ω ↦ by
            rw [scaledFullSum_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
            field_simp [hm_pos.ne'], integral_const_mul]
        obtain ⟨hlo, hhi⟩ := integral_sumCenteredOn_range_bounds m
        rw [heq]
        exact ⟨(by field_simp [hm_pos.ne'] : (1 : ℝ) = (48 / (m : ℝ)) * ((m : ℝ) / 48)).trans_le
            (mul_le_mul_of_nonneg_left hlo (by positivity)),
          (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq
            (by field_simp [hm_pos.ne'])⟩
      have htop : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (48 / 18) / (m : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hsq_lim
  have hU_sqrt_lim :
      Tendsto (fun m : ℕ ↦ Real.sqrt (∫ ω, (∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω) ^ 2
        ∂(dyadicBitMeasure m))) atTop (𝓝 1) := by
    have hdiff_zero : Tendsto (fun m : ℕ ↦
        Real.sqrt (∫ ω, (∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω) ^ 2
          ∂(dyadicBitMeasure m)) -
        Real.sqrt (∫ ω, scaledFullSum m ω ^ 2 ∂(dyadicBitMeasure m))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_sqrt_integral_diff_sq (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      let g : (Fin m → ℕ) → ℝ := fun ω ↦ ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω
      have hg_lp : MemLp g 2 (dyadicBitMeasure m) :=
        memLp_fun_finsetSum _ fun j _ ↦ hscaled_mem m j
      have hgf_lp : MemLp (fun ω ↦ g ω - scaledFullSum m ω) 2 (dyadicBitMeasure m) :=
        hg_lp.sub (hfull_lp m)
      have hfg_lp : MemLp (fun ω ↦ scaledFullSum m ω - g ω) 2 (dyadicBitMeasure m) :=
        (hfull_lp m).sub hg_lp
      have h1 := sqrt_integral_add_sq_le (hfull_lp m) hgf_lp
      have hneg : ∀ ω, (g ω - scaledFullSum m ω) ^ 2 = (scaledFullSum m ω - g ω) ^ 2 :=
        fun ω ↦ by ring
      simp_rw [add_sub_cancel, hneg] at h1
      have h2 := sqrt_integral_add_sq_le hg_lp hfg_lp
      simp_rw [add_sub_cancel] at h2
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    simpa using hdiff_zero.add hfull_var_lim
  have hscaled_var :
      Tendsto (fun m : ℕ ↦
        ∑ j ∈ Finset.range (numBlk m), ∫ ω, scaledBlkU m j ω ^ 2 ∂(dyadicBitMeasure m))
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    simp_rw [hsum_var_eq]
    simpa only [NNReal.coe_one, one_pow] using
      (hU_sqrt_lim.pow 2).congr fun m ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hclt_U :
      TendstoInDistribution (fun m ω ↦ ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω)
        atTop (id : ℝ → ℝ) dyadicBitMeasure (gaussianReal 0 1) :=
    hlind.tendstoInDistribution_sum hscaled_indep (fun m j _ ↦ hscaled_mean m j)
      hscaled_var HasLaw.id
  have hdist_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m : ℕ ↦ (dyadicBitMeasure m).real
        {ω | ε ≤ dist (scaledFullSum m ω) (∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω)})
        atTop (𝓝 0) := by
    intro ε hε
    have hsq_lim : Tendsto (fun m : ℕ ↦ (ε ^ 2)⁻¹ *
        ∫ ω, (scaledFullSum m ω - ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω) ^ 2
          ∂(dyadicBitMeasure m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (Real.sqrt (∫ ω, (scaledFullSum m ω -
            ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω) ^ 2 ∂(dyadicBitMeasure m))) ^ 2)
          atTop (𝓝 0) := by simpa using tendsto_sqrt_integral_diff_sq.pow 2
      simpa using (h1.congr fun m ↦
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).const_mul (ε ^ 2)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
      (fun _ ↦ measureReal_nonneg) fun m ↦ ?_
    let diff : (Fin m → ℕ) → ℝ :=
      fun ω ↦ scaledFullSum m ω - ∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω
    have hdiff_lp : MemLp diff 2 (dyadicBitMeasure m) :=
      (hfull_lp m).sub (memLp_fun_finsetSum _ fun j _ ↦ hscaled_mem m j)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := dyadicBitMeasure m)
      (f := fun ω ↦ diff ω ^ 2) (.of_forall fun _ ↦ sq_nonneg _) hdiff_lp.integrable_sq (ε ^ 2)
    have hsub : {ω : Fin m → ℕ | ε ≤ dist (scaledFullSum m ω)
          (∑ j ∈ Finset.range (numBlk m), scaledBlkU m j ω)} ⊆
        {ω : Fin m → ℕ | ε ^ 2 ≤ diff ω ^ 2} := by
      intro ω hω; rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
      rw [Set.mem_ofPred_eq, ← sq_abs (diff ω)]; exact pow_le_pow_left₀ hε.le hω 2
    refine (measureReal_mono hsub).trans ?_
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hε)]
    exact hmarkov.trans_eq (by dsimp only [diff]; field_simp [hε.ne'])
  have hclt_full : TendstoInDistribution scaledFullSum atTop (id : ℝ → ℝ)
      dyadicBitMeasure (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hclt_U
      (fun m ↦ (measurable_scaledFullSum m).aemeasurable) hdist_prob
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := (1 : ℝ≥0)) one_ne_zero (fun m ↦ (measurable_scaledFullSum m).aemeasurable)
    (HasLaw.id (μ := gaussianReal 0 1))).mp hclt_full
  refine hpolya.congr fun m ↦ ?_
  have hmeas : ∀ y : ℝ, (dyadicBitMeasure m).real {ω | scaledFullSum m ω ≤ y} =
      ((@Finset.filter ℕ (fun n : ℕ ↦
        (∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) - (m : ℝ) / 4) /
          Real.sqrt ((m : ℝ) / 48) ≤ y) (Classical.decPred _)
        (Finset.range (2 ^ m))).card : ℝ) / (2 : ℝ) ^ m := fun y ↦ by
    simpa only [scaledFullSum, dyadicDistSum_def] using
      @measureReal_comp_bitsToNat m (fun n : ℕ ↦
        (dyadicDistSum m n - (m : ℝ) / 4) / Real.sqrt ((m : ℝ) / 48) ≤ y) (Classical.decPred _)
  congr 1; ext x; constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, congr_arg (fun t ↦ |t - cdf (gaussianReal 0 1) y|) (hmeas y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, congr_arg (fun t ↦ |t - cdf (gaussianReal 0 1) y|) (hmeas y)⟩

end Papers.arxiv_2412_03164
