module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Hüseyin Temel, Boris Skoric,
   Idelfonso Tafur Monroy, "Implementation of Entropically Secure Encryption: Securing Personal
   Health Data", arXiv:2404.16857, https://arxiv.org/abs/2404.16857, DOI:
   https://doi.org/10.1049/ell2.70065. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.InformationTheory.Coding.UniquelyDecodable

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collision Entropy, Shannon Entropy, and Lossless Compression Bounds

This module formalizes the information-theoretic definitions and inequalities used in
*Implementation of Entropically Secure Encryption: Securing Personal Health Data*
(`arXiv:2404.16857`, `main.tex` Sections 1.1 and 4):

* Collision entropy `H₂(X) = -log₂ (∑ x, p(x)²)` (`main.tex` lines 294–295), defined on top of
  `Cslib.Probability.PMF.collisionProbability`.
* The inequality `H₂(X) ≤ H(X)` between collision entropy and Shannon entropy
  (`Cslib.Probability.PMF.entropy`), together with the exact equality characterization:
  `H₂(X) = H(X)` if and only if `X` is uniform on its support, and for full-support distributions
  if and only if `X` is uniform on the entire alphabet (`main.tex` line 466).
* The lossless compression lower bound (`main.tex` lines 463–468): for any uniquely decodable or
  prefix-free binary code, the expected codeword length is at least the Shannon entropy `H(X)` and
  hence at least the collision entropy `H₂(X)`.

## Main definitions

* `Papers.arxiv_2404_16857.collisionEntropy`: Rényi collision entropy in bits.
* `Papers.arxiv_2404_16857.expectedCodeLength`: expected binary codeword length of a finite
  source under a code `α → List Bool`.

## Main results

* `Papers.arxiv_2404_16857.collisionEntropy_le_entropy`: collision entropy never exceeds Shannon
  entropy.
* `Papers.arxiv_2404_16857.collisionEntropy_eq_entropy_iff_uniformOnSupport`: equality holds iff
  the distribution is uniform on its support.
* `Papers.arxiv_2404_16857.collisionEntropy_eq_entropy_iff_uniform_of_fullSupport`: for
  full-support distributions, equality holds iff the distribution is uniform on the alphabet.
* `Papers.arxiv_2404_16857.entropy_le_expectedCodeLength_of_isUniquelyDecodable`: expected length
  of a uniquely decodable binary code is at least the Shannon entropy.
* `Papers.arxiv_2404_16857.collisionEntropy_le_expectedCodeLength_of_isUniquelyDecodable`:
  lossless compression length upper-bounds collision entropy.
-/

public section

namespace Papers.arxiv_2404_16857

open Cslib.Probability.PMF
open InformationTheory
open scoped ENNReal

variable {α β : Type*}

/-! ### Collision entropy (`main.tex` §1.1, lines 294–295) -/

/-- Collision entropy (Rényi entropy of order `2`) of a discrete distribution, in bits:
`H₂(p) = -log₂ (∑ x, p(x)²)` (`main.tex` §1.1, lines 294–295). -/
noncomputable def collisionEntropy (p : PMF α) : ℝ :=
  -Real.logb 2 (collisionProbability p)

/-- On a finite alphabet, collision entropy is `-log₂ (∑ a, p(a)²)` (`main.tex` §1.1,
lines 294–295). -/
theorem collisionEntropy_eq_neg_logb_sum [Fintype α] (p : PMF α) :
    collisionEntropy p = -Real.logb 2 (∑ a, (p a).toReal ^ 2) := by
  rw [collisionEntropy, collisionProbability_eq_sum]

/-- `2 ^ (-H₂(p))` equals the collision probability `∑ a, p(a)²`. -/
theorem rpow_neg_collisionEntropy (p : PMF α) :
    (2 : ℝ) ^ (-collisionEntropy p) = collisionProbability p := by
  rw [collisionEntropy, neg_neg]
  exact Real.rpow_logb (by norm_num) (by norm_num) (collisionProbability_pos p)

/-- Lower bounds on collision entropy correspond to upper bounds on collision probability:
`t ≤ H₂(p) ↔ collisionProbability p ≤ 2⁻ᵗ`. -/
theorem le_collisionEntropy_iff (p : PMF α) {t : ℝ} :
    t ≤ collisionEntropy p ↔ collisionProbability p ≤ (2 : ℝ) ^ (-t) := by
  rw [collisionEntropy, le_neg,
    Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (collisionProbability_pos p)]

/-- Collision entropy is nonnegative. -/
theorem collisionEntropy_nonneg (p : PMF α) : 0 ≤ collisionEntropy p := by
  rw [collisionEntropy, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (collisionProbability_nonneg p)
    (collisionProbability_le_one p)

/-- A deterministic distribution has zero collision entropy. -/
@[simp] theorem collisionEntropy_pure (a : α) : collisionEntropy (PMF.pure a) = 0 := by
  have hcp : collisionProbability (PMF.pure a) = 1 := by
    classical
    rw [collisionProbability_eq_probability]
    simp
  simp [collisionEntropy, hcp]

/-- The uniform distribution on a nonempty finite set `s` has collision entropy `log₂ |s|`. -/
theorem collisionEntropy_uniformOfFinset (s : Finset α) (hs : s.Nonempty) :
    collisionEntropy (uniformOfFinset s hs) = Real.logb 2 s.card := by
  classical
  have hcard_pos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hcp : collisionProbability (uniformOfFinset s hs) = (s.card : ℝ)⁻¹ := by
    have hsum :
        (∑ a ∈ s, ((uniformOfFinset s hs) a).toReal ^ 2) = (s.card : ℝ)⁻¹ := by
      have hterm : ∀ a ∈ s, ((uniformOfFinset s hs) a).toReal ^ 2 = ((s.card : ℝ)⁻¹) ^ 2 := by
        intro a ha
        simp [uniformOfFinset_apply, ha]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    rw [collisionProbability, tsum_eq_sum (s := s)]
    · exact hsum
    · intro a ha
      simp [uniformOfFinset_apply, ha]
  rw [collisionEntropy, hcp, Real.logb_inv, neg_neg]

/-- The uniform distribution on a nonempty finite type has collision entropy `log₂ |α|`. -/
@[simp] theorem collisionEntropy_uniform [Fintype α] [Nonempty α] :
    collisionEntropy (uniformOfFintype α) = Real.logb 2 (Fintype.card α) := by
  rw [collisionEntropy, collisionProbability_uniform, Real.logb_inv, neg_neg]

/-- Independent sources add their collision entropies. -/
theorem collisionEntropy_prod [Finite α] [Finite β] (p : PMF α) (q : PMF β) :
    collisionEntropy (p.bind fun a ↦ q.map (a, ·)) = collisionEntropy p + collisionEntropy q := by
  rw [collisionEntropy, collisionEntropy, collisionEntropy, collisionProbability_prod,
    Real.logb_mul (collisionProbability_pos p).ne' (collisionProbability_pos q).ne']
  ring

/-- Min-entropy never exceeds collision entropy: `H∞(p) ≤ H₂(p)`. -/
theorem minEntropy_le_collisionEntropy (p : PMF α) :
    minEntropy p ≤ collisionEntropy p :=
  (le_collisionEntropy_iff p).mpr (collisionProbability_le_rpow_neg_minEntropy p)

/-! ### Collision entropy vs. Shannon entropy (`main.tex` §4, line 466) -/

/-- Exact nonnegative decomposition of `(log 2) * (H(p) - H₂(p))` into pointwise terms
`p(a) * (p(a) / C - 1 - log (p(a) / C)) ≥ 0`, where `C = collisionProbability p`. -/
private theorem log_two_mul_entropy_sub_collisionEntropy [Fintype α] (p : PMF α) :
    Real.log 2 * (entropy p - collisionEntropy p) =
      ∑ a, (p a).toReal *
        ((p a).toReal / collisionProbability p - 1 -
          Real.log ((p a).toReal / collisionProbability p)) := by
  set C := collisionProbability p
  have hC_pos : 0 < C := collisionProbability_pos p
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm (a : α) :
      (p a).toReal * ((p a).toReal / C - 1 - Real.log ((p a).toReal / C)) =
        (p a).toReal ^ 2 / C - (p a).toReal +
          Real.negMulLog (p a).toReal + (p a).toReal * Real.log C := by
    by_cases hp : (p a).toReal = 0
    · simp [hp, Real.negMulLog]
    · have hp_pos : 0 < (p a).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      rw [Real.log_div hp_pos.ne' hC_pos.ne', Real.negMulLog]
      ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← collisionProbability_eq_sum p, div_self hC_pos.ne',
    sum_toReal p, sub_self, zero_add, ← Finset.sum_mul, sum_toReal p, one_mul,
    entropy_eq_sum, collisionEntropy, Real.logb]
  dsimp only [C]
  field_simp [hlog2_pos.ne']
  ring

/-- Collision entropy is at most Shannon entropy (`main.tex` §4, line 466):
`H₂(p) ≤ H(p)` for every finite distribution `p`. -/
theorem collisionEntropy_le_entropy [Finite α] (p : PMF α) :
    collisionEntropy p ≤ entropy p := by
  let _ := Fintype.ofFinite α
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < collisionProbability p := collisionProbability_pos p
  have hnonneg : 0 ≤ Real.log 2 * (entropy p - collisionEntropy p) := by
    rw [log_two_mul_entropy_sub_collisionEntropy p]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    by_cases hp : (p a).toReal = 0
    · simp [hp]
    · have hp_pos : 0 < (p a).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hC_pos)
      exact mul_nonneg hp_pos.le (by linarith)
  nlinarith

/-- Collision entropy equals Shannon entropy if and only if the distribution is uniform on its
support (`main.tex` §4, line 466). -/
theorem collisionEntropy_eq_entropy_iff_uniformOnSupport [Finite α] (p : PMF α) :
    collisionEntropy p = entropy p ↔
      ∃ (s : Finset α) (hs : s.Nonempty), p = uniformOfFinset s hs := by
  classical
  let _ := Fintype.ofFinite α
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < collisionProbability p := collisionProbability_pos p
  constructor
  · intro heq
    have hsum0 :
        ∑ a : α, (p a).toReal *
          ((p a).toReal / collisionProbability p - 1 -
            Real.log ((p a).toReal / collisionProbability p)) = 0 := by
      rw [← log_two_mul_entropy_sub_collisionEntropy p, heq, sub_self, mul_zero]
    have hterm_nonneg : ∀ a ∈ (Finset.univ : Finset α),
        0 ≤ (p a).toReal *
          ((p a).toReal / collisionProbability p - 1 -
            Real.log ((p a).toReal / collisionProbability p)) := by
      intro a _
      by_cases hp : (p a).toReal = 0
      · simp [hp]
      · have hp_pos : 0 < (p a).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
        exact mul_nonneg hp_pos.le
          (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hp_pos hC_pos)))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0
    set s : Finset α := Finset.univ.filter fun a ↦ p a ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨a, ha⟩ := p.support_nonempty
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (PMF.mem_support_iff p a).mp ha⟩⟩
    have hconst : ∀ a ∈ s, (p a).toReal = collisionProbability p := by
      intro a ha
      have hpa : p a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
      have hza := hzero a (Finset.mem_univ a)
      rcases mul_eq_zero.mp hza with h0 | hdiff
      · exact absurd h0 hp_pos.ne'
      · by_contra hne
        have hdiv_ne : (p a).toReal / collisionProbability p ≠ 1 := by
          intro h1
          exact hne ((div_eq_one_iff_eq hC_pos.ne').mp h1)
        have hlt := Real.log_lt_sub_one_of_pos (div_pos hp_pos hC_pos) hdiv_ne
        linarith
    have hcardC : (s.card : ℝ) * collisionProbability p = 1 := by
      have h1 : ∑ a ∈ s, (p a).toReal = 1 := by
        rw [← sum_toReal p]
        refine Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ ?_
        have hpa : p a = 0 := by
          by_contra hne
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        simp [hpa]
      calc
        (s.card : ℝ) * collisionProbability p
            = ∑ a ∈ s, collisionProbability p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ a ∈ s, (p a).toReal := Finset.sum_congr rfl fun a ha ↦ (hconst a ha).symm
        _ = 1 := h1
    have hC_eq : collisionProbability p = (s.card : ℝ)⁻¹ := by
      have hcard_ne : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
      field_simp [hcard_ne] at hcardC ⊢
      linarith
    refine ⟨s, hs, PMF.ext fun a ↦ ?_⟩
    rw [uniformOfFinset_apply]
    by_cases ha : a ∈ s
    · simp only [ha, ↓reduceIte]
      have htoReal : (p a).toReal = ((s.card : ℝ≥0∞)⁻¹).toReal := by
        rw [hconst a ha, hC_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hne_top : (s.card : ℝ≥0∞)⁻¹ ≠ ⊤ := by
        simp [hs.card_pos.ne']
      exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) hne_top).mp htoReal
    · simp only [ha, ↓reduceIte]
      simpa [s] using ha
  · rintro ⟨s, hs, rfl⟩
    rw [collisionEntropy_uniformOfFinset s hs, entropy_uniformOfFinset s hs]

/-- If a finite distribution is not uniform on its support, then its collision entropy is strictly
smaller than its Shannon entropy (`main.tex` §4, line 466). -/
theorem collisionEntropy_lt_entropy_of_not_uniformOnSupport [Finite α] (p : PMF α)
    (h : ¬∃ (s : Finset α) (hs : s.Nonempty), p = uniformOfFinset s hs) :
    collisionEntropy p < entropy p :=
  lt_of_le_of_ne (collisionEntropy_le_entropy p)
    fun heq ↦ h ((collisionEntropy_eq_entropy_iff_uniformOnSupport p).mp heq)

/-- For a full-support distribution (`∀ a, p a ≠ 0`), collision entropy equals Shannon entropy if
and only if the distribution is uniform on the entire alphabet (`main.tex` §4, line 466). -/
theorem collisionEntropy_eq_entropy_iff_uniform_of_fullSupport [Fintype α] [Nonempty α]
    (p : PMF α) (hfull : ∀ a, p a ≠ 0) :
    collisionEntropy p = entropy p ↔ p = uniformOfFintype α := by
  rw [collisionEntropy_eq_entropy_iff_uniformOnSupport p]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs_univ : s = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true]
      by_contra ha
      exact hfull a (by simp [uniformOfFinset_apply, ha])
    subst hs_univ
    rfl
  · rintro rfl
    exact ⟨Finset.univ, Finset.univ_nonempty, rfl⟩

/-! ### Lossless compression lower bound (`main.tex` §4, lines 463–468) -/

/-- Expected binary codeword length `∑ a, p(a) * |code(a)|` of a finite source `p`. -/
noncomputable def expectedCodeLength [Fintype α] (p : PMF α) (code : α → List Bool) : ℝ :=
  ∑ a, (p a).toReal * (code a).length

/-- Explicit finite-sum formula for `expectedCodeLength`. -/
theorem expectedCodeLength_eq_sum [Fintype α] (p : PMF α) (code : α → List Bool) :
    expectedCodeLength p code = ∑ a, (p a).toReal * (code a).length := by
  rfl

/-- **Shannon source coding lower bound** (`main.tex` §4, line 463, citing Cover–Thomas 1999):
for any uniquely decodable binary code that is injective on the support of `p`, the expected
codeword length is at least the Shannon entropy `H(p)`. -/
theorem entropy_le_expectedCodeLength_of_isUniquelyDecodable [Fintype α] (p : PMF α)
    (code : α → List Bool) (hInj : Set.InjOn code p.support)
    (hUD : IsUniquelyDecodable (code '' p.support)) :
    entropy p ≤ expectedCodeLength p code := by
  classical
  set supp : Finset α := Finset.univ.filter fun a ↦ p a ≠ 0
  set S : Finset (List Bool) := supp.image code
  have hsupp_coe : (supp : Set α) = p.support := by
    ext a
    simp [supp, PMF.mem_support_iff]
  have hS_coe : (S : Set (List Bool)) = code '' p.support := by
    rw [← hsupp_coe]
    simp [S]
  have hUD_S : IsUniquelyDecodable (S : Set (List Bool)) := by
    rwa [hS_coe]
  have hkraft_S : ∑ w ∈ S, (1 / (Fintype.card Bool : ℝ)) ^ w.length ≤ 1 :=
    hUD_S.finsetSum_one_div_card_pow_length_le_one
  have hkraft : ∑ a ∈ supp, (2 : ℝ)⁻¹ ^ (code a).length ≤ 1 := by
    have hinj_supp : Set.InjOn code (supp : Set α) := by
      rwa [hsupp_coe]
    have hsum_eq :
        ∑ a ∈ supp, (2 : ℝ)⁻¹ ^ (code a).length =
          ∑ w ∈ S, (1 / (Fintype.card Bool : ℝ)) ^ w.length := by
      rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj_supp hx hy hxy)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp
    linarith
  set K : ℝ := ∑ a ∈ supp, (2 : ℝ)⁻¹ ^ (code a).length
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨a, ha⟩ := p.support_nonempty
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (PMF.mem_support_iff p a).mp ha⟩⟩
  have hK_pos : 0 < K := by
    obtain ⟨a₀, ha₀⟩ := hsupp_ne
    have hterm_pos : 0 < (2 : ℝ)⁻¹ ^ (code a₀).length := by positivity
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun a ↦ (2 : ℝ)⁻¹ ^ (code a).length)
        (fun _ _ ↦ by positivity) ha₀)
  let qFun : α → ℝ≥0∞ := fun a ↦
    if a ∈ supp then ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (code a).length / K) else 0
  have hq_sum : HasSum qFun 1 := by
    have hfin : ∑ a : α, qFun a = 1 := by
      have hsub : ∑ a : α, qFun a =
          ∑ a ∈ supp, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (code a).length / K) := by
        simp [qFun]
      rw [hsub, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ← Finset.sum_div, div_self hK_pos.ne', ENNReal.ofReal_one]
    exact hfin ▸ hasSum_fintype qFun
  let q : PMF α := ⟨qFun, hq_sum⟩
  have hsupp_sub : p.support ⊆ q.support := by
    intro a ha
    have ha_supp : a ∈ supp := by
      rw [← hsupp_coe] at ha
      exact ha
    rw [PMF.mem_support_iff]
    change qFun a ≠ 0
    simp [qFun, ha_supp, hK_pos]
  have hgibbs := entropy_le_sum_mul_surprisal hsupp_sub
  have hlogK_nonpos : Real.logb 2 K ≤ 0 :=
    Real.logb_nonpos (by norm_num) hK_pos.le hkraft
  have hcross :
      ∑ a, (p a).toReal * surprisal q a = expectedCodeLength p code + Real.logb 2 K := by
    have hterm (a : α) :
        (p a).toReal * surprisal q a =
          (p a).toReal * (code a).length + (p a).toReal * Real.logb 2 K := by
      by_cases ha : a ∈ supp
      · have hqa : (q a).toReal = (2 : ℝ)⁻¹ ^ (code a).length / K := by
          change (qFun a).toReal = _
          simp only [qFun, ha, ↓reduceIte]
          exact ENNReal.toReal_ofReal (div_nonneg (by positivity) hK_pos.le)
        have hsurp : surprisal q a = (code a).length + Real.logb 2 K := by
          rw [surprisal, hqa, Real.logb_div (by positivity) hK_pos.ne', Real.logb_pow,
            Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
          ring
        rw [hsurp]
        ring
      · have hpa : p a = 0 := by
          simpa [supp] using ha
        simp [hpa]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal p, one_mul, expectedCodeLength]
  linarith

/-- For any prefix-free binary code avoiding the empty codeword (which holds automatically whenever
the source has at least two supported symbols) and injective on the support of `p`, the expected
codeword length is at least the Shannon entropy `H(p)` (`main.tex` §4, line 463). -/
theorem entropy_le_expectedCodeLength_of_isPrefixFree [Fintype α] (p : PMF α)
    (code : α → List Bool) (hInj : Set.InjOn code p.support)
    (hPF : IsPrefixFree (code '' p.support)) (hNil : [] ∉ code '' p.support) :
    entropy p ≤ expectedCodeLength p code :=
  entropy_le_expectedCodeLength_of_isUniquelyDecodable p code hInj (hPF.isUniquelyDecodable hNil)

/-- Combined compression-overestimation bound (`main.tex` §4, lines 463–468): the expected
lossless compressed length of a uniquely decodable binary code upper-bounds both Shannon entropy
and collision entropy (`H₂(p) ≤ H(p) ≤ E[|code(X)|]`). -/
theorem collisionEntropy_le_expectedCodeLength_of_isUniquelyDecodable [Fintype α] (p : PMF α)
    (code : α → List Bool) (hInj : Set.InjOn code p.support)
    (hUD : IsUniquelyDecodable (code '' p.support)) :
    collisionEntropy p ≤ expectedCodeLength p code :=
  (collisionEntropy_le_entropy p).trans
    (entropy_le_expectedCodeLength_of_isUniquelyDecodable p code hInj hUD)

/-- Combined compression-overestimation bound for prefix-free binary codes (`main.tex` §4,
lines 463–468): `H₂(p) ≤ H(p) ≤ E[|code(X)|]`. -/
theorem collisionEntropy_le_expectedCodeLength_of_isPrefixFree [Fintype α] (p : PMF α)
    (code : α → List Bool) (hInj : Set.InjOn code p.support)
    (hPF : IsPrefixFree (code '' p.support)) (hNil : [] ∉ code '' p.support) :
    collisionEntropy p ≤ expectedCodeLength p code :=
  (collisionEntropy_le_entropy p).trans
    (entropy_le_expectedCodeLength_of_isPrefixFree p code hInj hPF hNil)

end Papers.arxiv_2404_16857
