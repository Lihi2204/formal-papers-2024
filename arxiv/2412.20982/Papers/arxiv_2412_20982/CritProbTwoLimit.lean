module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs
public import Papers.arxiv_2412_20982.CritProbTwo
public import Papers.arxiv_2412_20982.ProbTools
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import PaperLib.Probability.Distributions.CountConvergence

import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Moments.Central
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Moments.Variance

/-!
# Critical-Window Limit and Poisson Convergence for 2-Neighbor Percolation on `Q_{n,k}`

This module proves the full threshold characterization for 2-neighbor
bootstrap percolation on the generalized Hamming cube $Q_{n,k}$ ($k \ge 2$), together with the
critical-window percolation limit and Poisson convergence of the number of close infected vertex
pairs, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20982.tendsto_card_goodPairs_div`: asymptotic count of unordered vertex
  pairs at Hamming distance at most $2k$.
* `Papers.arxiv_2412_20982.nonvacuity_crit_seq_two`: non-vacuity witness for sequences in
  `unitInterval` at the critical scaling $c 2^{-n/2} n^{-k}$.
* `Papers.arxiv_2412_20982.lemma_percolationProb_two_crit`: critical-window limit
  $1 - \exp(-c^2 / (2(2k)!))$ via FKG and Janson's inequality.
* `Papers.arxiv_2412_20982.lemma_goodPairCount_poisson`: Poisson convergence of `goodPairCount`
  at the critical scaling via factorial moments.
* `Papers.arxiv_2412_20982.percolationProb_two_tendsto_one_of_supercrit` and
  `Papers.arxiv_2412_20982.percolationProb_two_tendsto_zero_of_subcrit`: supercritical and
  subcritical 0-1 limit laws.
* `Papers.arxiv_2412_20982.thm_r_eq_2`: unified statement of `\label{thm:r=2}`.

## Source correspondence

Corresponds to Theorem `\label{thm:r=2}` (`main.tex`, L204–216)
and Section 3 (`L504–590`) of `arXiv:2412.20982v4` ("Bootstrap percolation on a generalized Hamming
cube", Fengxing Zhu).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20982

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped BigOperators ENNReal NNReal Nat Topology

/-! ### Asymptotic pair count and critical scaling helpers -/

private lemma two_mul_card_goodPairs (n k : ℕ) :
    2 * (goodPairs n k).card = 2 ^ n * ∑ i ∈ Finset.Icc 1 (2 * k), n.choose i := by
  classical
  let S : Finset ((_ : Fin n → Bool) × (Fin n → Bool)) :=
    (Finset.univ : Finset (Fin n → Bool)).sigma fun x ↦
      (Finset.Icc 1 (2 * k)).biUnion (TauCeti.hammingSphere x)
  have hS_card : S.card = 2 ^ n * ∑ i ∈ Finset.Icc 1 (2 * k), n.choose i := by
    rw [Finset.card_sigma]
    have hfib : ∀ x : Fin n → Bool,
        ((Finset.Icc 1 (2 * k)).biUnion (TauCeti.hammingSphere x)).card =
          ∑ i ∈ Finset.Icc 1 (2 * k), n.choose i := fun x ↦ by
      have hdisj : (Finset.Icc 1 (2 * k) : Set ℕ).PairwiseDisjoint (TauCeti.hammingSphere x) :=
        fun i _ j _ hij ↦
          TauCeti.pairwiseDisjoint_hammingSphere x Set.univ (Set.mem_univ i) (Set.mem_univ j) hij
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Fintype.card_bool,
        Fintype.card_fin]
      simp
    rw [Finset.sum_congr rfl fun x _ ↦ hfib x, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, smul_eq_mul]
    simp
  have hmaps : ∀ p ∈ S, ({p.1, p.2} : Finset (Fin n → Bool)) ∈ goodPairs n k := by
    intro p hp
    simp only [S, Finset.mem_sigma, mem_univ, true_and, mem_biUnion, mem_Icc,
      TauCeti.mem_hammingSphere] at hp
    obtain ⟨i, ⟨hi1, hi2k⟩, hdist⟩ := hp
    have hne : p.1 ≠ p.2 := fun h ↦ by rw [h, hammingDist_self] at hdist; omega
    exact pair_mem_goodPairs hne (hdist ▸ hi2k)
  have hfib : ∀ T ∈ goodPairs n k,
      #{p ∈ S | ({p.1, p.2} : Finset (Fin n → Bool)) = T} = 2 := by
    intro T hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (card_eq_two_of_mem_goodPairs hT)
    obtain ⟨y, hy, heq_pair⟩ := exists_mem_hammingBall_of_mem_goodPairs hT (mem_insert_self a {b})
    have hy_eq : y = b := by
      have hb_mem : b ∈ ({a, y} : Finset (Fin n → Bool)) := by
        rw [← heq_pair]; exact mem_insert_of_mem (mem_singleton_self b)
      simp only [mem_insert, mem_singleton] at hb_mem
      rcases hb_mem with rfl | rfl <;> first | exact False.elim (hab rfl) | rfl
    have hd_ab : hammingDist a b ≤ 2 * k := TauCeti.mem_hammingBall.mp (hy_eq ▸ hy)
    have hd_pos : 1 ≤ hammingDist a b := Nat.pos_of_ne_zero (hammingDist_eq_zero.not.mpr hab)
    have hset : S.filter (fun p ↦ ({p.1, p.2} : Finset (Fin n → Bool)) = {a, b}) =
        ({⟨a, b⟩, ⟨b, a⟩} : Finset ((_ : Fin n → Bool) × (Fin n → Bool))) := by
      ext p
      simp only [mem_filter, S, Finset.mem_sigma, mem_univ, true_and, mem_biUnion, mem_Icc,
        TauCeti.mem_hammingSphere, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨i, ⟨hi1, _⟩, hdist⟩, hpair⟩
        have hne : p.1 ≠ p.2 := fun h ↦ by rw [h, hammingDist_self] at hdist; omega
        have hp1 : p.1 ∈ ({a, b} : Finset (Fin n → Bool)) := by
          rw [← hpair]; exact mem_insert_self _ _
        have hp2 : p.2 ∈ ({a, b} : Finset (Fin n → Bool)) := by
          rw [← hpair]; exact mem_insert_of_mem (mem_singleton_self _)
        rcases p with ⟨x, y'⟩
        simp only [mem_insert, mem_singleton, Sigma.mk.inj_iff, heq_eq_eq] at hp1 hp2 ⊢
        rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;>
          first | exact False.elim (hne rfl) | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨hammingDist a b, ⟨hd_pos, hd_ab⟩, rfl⟩, rfl⟩
        · exact ⟨⟨hammingDist b a, ⟨by rwa [hammingDist_comm], by rwa [hammingDist_comm]⟩, rfl⟩,
            Finset.pair_comm b a⟩
    rw [hset]
    exact Finset.card_pair fun h ↦ hab (congrArg Sigma.fst h)
  have hS_eq : S.card = 2 * (goodPairs n k).card := by
    calc S.card = ∑ T ∈ goodPairs n k, #{p ∈ S | ({p.1, p.2} : Finset (Fin n → Bool)) = T} :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = 2 * (goodPairs n k).card := by
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hS_eq.symm.trans hS_card

/-- Asymptotic count of close unordered pairs:
`(goodPairs n k).card / (2 ^ n * n ^ (2 * k)) → (2 * (2 * k)!)⁻¹` as `n → ∞`. -/
theorem tendsto_card_goodPairs_div {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((goodPairs n k).card : ℝ) / ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)))
      atTop (𝓝 ((2 * ((2 * k).factorial : ℝ))⁻¹)) := by
  have hterm : ∀ i ∈ Finset.Icc 1 (2 * k),
      Tendsto (fun n : ℕ ↦ (n.choose i : ℝ) / (n : ℝ) ^ (2 * k)) atTop
        (𝓝 (if i = 2 * k then ((2 * k).factorial : ℝ)⁻¹ else 0)) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.2 with rfl | hlt
    · simpa using tendsto_choose_sub_div_pow 0 (2 * k)
    · simp only [hlt.ne, ↓reduceIte]
      have hpow_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 * k - i)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : 2 * k - i ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend
        (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hch : (n.choose i : ℝ) ≤ (n : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow n i
      have hsplit : (n : ℝ) ^ (2 * k) = (n : ℝ) ^ i * (n : ℝ) ^ (2 * k - i) := by
        rw [← pow_add]; congr 1; omega
      calc (n.choose i : ℝ) / (n : ℝ) ^ (2 * k)
          ≤ (n : ℝ) ^ i / ((n : ℝ) ^ i * (n : ℝ) ^ (2 * k - i)) := by
            rw [hsplit]; exact div_le_div_of_nonneg_right hch (by positivity)
        _ = 1 / (n : ℝ) ^ (2 * k - i) := by field_simp [(pow_pos hn_pos i).ne']
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 (2 * k),
      (n.choose i : ℝ) / (n : ℝ) ^ (2 * k)) atTop (𝓝 (((2 * k).factorial : ℝ)⁻¹)) := by
    have h1 := tendsto_finsetSum (Finset.Icc 1 (2 * k)) hterm
    have hmem : 2 * k ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    simpa [Finset.sum_ite_eq', hmem] using h1
  have hhalf := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsum
  rw [show (1 / 2 : ℝ) * ((2 * k).factorial : ℝ)⁻¹ =
    (2 * ((2 * k).factorial : ℝ))⁻¹ by ring] at hhalf
  refine hhalf.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hnk : (n : ℝ) ^ (2 * k) ≠ 0 := (pow_pos hn_pos _).ne'
  have hcard_eq : 2 * ((goodPairs n k).card : ℝ) =
      (2 ^ n : ℝ) * ∑ i ∈ Finset.Icc 1 (2 * k), (n.choose i : ℝ) := by
    exact_mod_cast two_mul_card_goodPairs n k
  rw [← Finset.sum_div]
  calc (1 / 2 : ℝ) * ((∑ i ∈ Finset.Icc 1 (2 * k), (n.choose i : ℝ)) / (n : ℝ) ^ (2 * k))
      = (2 * ((goodPairs n k).card : ℝ)) / (2 * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k))) := by
        rw [hcard_eq]; field_simp [h2n, hnk]
    _ = ((goodPairs n k).card : ℝ) / ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) := by field_simp

private lemma tendsto_crit_seq_two_zero (k : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ 0)
      atTop (𝓝 0) :=
    (tendsto_two_pow_neg_mul_pow_zero (by norm_num : (0 : ℝ) < 1 / 2) 0).comp
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ |c| * ((2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ 0))
      atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := |c|)).mul hbase
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h2_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hn_pos : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hn_le : (n : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h2_pos, abs_of_pos hn_pos, pow_zero, mul_one,
    show (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) by congr 1; ring]
  exact mul_le_of_le_one_right (by positivity) hn_le

/-- Non-vacuity witness for sequences in `unitInterval` satisfying the critical scaling
`p n = c * 2^(-n/2) * n^(-k)` eventually. -/
theorem nonvacuity_crit_seq_two {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∃ p : ℕ → unitInterval, ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
  let _ := hk
  let f : ℕ → ℝ := fun n ↦ c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))
  refine ⟨fun n ↦ ⟨max 0 (min 1 (f n)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  have hlt1 : ∀ᶠ n in atTop, f n < 1 :=
    (tendsto_crit_seq_two_zero k c).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 1, hlt1] with n hn hfn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hk_pos : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hfn0 : 0 ≤ f n := by dsimp only [f]; positivity
  change max 0 (min 1 (f n)) = f n
  rw [min_eq_right hfn1.le, max_eq_right hfn0]

private lemma tendsto_crit_seq_two_mem_zero {k : ℕ} {c : ℝ} {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) :=
  (tendsto_crit_seq_two_zero k c).congr' (hp.mono fun _ h ↦ h.symm)

private lemma tendsto_card_goodPairs_mul_sq {k : ℕ} (hk : 2 ≤ k) {c : ℝ} {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n ↦ ((goodPairs n k).card : ℝ) * (p n : ℝ) ^ 2) atTop
      (𝓝 (c ^ 2 / (2 * ((2 * k).factorial : ℝ)))) := by
  have hlim := (tendsto_card_goodPairs_div (k := k) (by omega : 1 ≤ k)).mul_const (c ^ 2)
  rw [show (2 * ((2 * k).factorial : ℝ))⁻¹ * c ^ 2 =
    c ^ 2 / (2 * ((2 * k).factorial : ℝ)) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hcalc : ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) * (p n : ℝ) ^ 2 = c ^ 2 := by
    rw [hpn]
    calc
      ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) *
          (c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) ^ 2
          = c ^ 2 * ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2) *
              ((n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2) := by ring
      _ = c ^ 2 := by rw [rpow_neg_half_mul_two_pow, rpow_neg_k_sq_mul_pow hn, mul_one, mul_one]
  rw [← hcalc]
  field_simp [hden]

/-! ### Critical-window percolation limit -/

private lemma isLowerSet_compl_subsetInfectedEvent {n : ℕ} (T : Finset (Fin n → Bool)) :
    IsLowerSet (subsetInfectedEvent T)ᶜ := by
  refine IsUpperSet.compl fun ω₁ ω₂ hle hω₁ ↦ ?_
  rw [mem_subsetInfectedEvent] at hω₁ ⊢
  exact fun v hv ↦ Bool.le_iff_imp.mp (hle v) (hω₁ v hv)

private lemma percolationEvent_two_compl_eq_biInter {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (percolationEvent n k 2)ᶜ = ⋂ T ∈ goodPairs n k, (subsetInfectedEvent T)ᶜ := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_iInter]
  rw [← goodPairCount_eq_zero_iff hn hk ω, goodPairCount_def, Finset.sum_eq_zero_iff]
  refine forall₂_congr fun T _ ↦ ?_
  simp

private lemma tendsto_jansonDelta_goodPairs_zero {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n ↦ jansonDelta Set.univ (p n) (goodPairs n k) id) atTop (𝓝 0) := by
  let _ := hk
  let C : ℝ := 2 * (2 * k + 1 : ℝ) ^ 2 * |c| ^ 3
  have hbase : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ k)
      atTop (𝓝 0) :=
    (tendsto_two_pow_neg_mul_pow_zero (by norm_num : (0 : ℝ) < 1 / 2) k).comp
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      C * ((2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hbase
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ jansonDelta_nonneg Set.univ (p n) (goodPairs n k) id) ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1
  rw [jansonDelta_eq_sum_pow (p n) (fun T _ ↦ Set.subset_univ _)]
  simp only [id_eq]
  have hrow : ∀ T₁ ∈ goodPairs n k,
      (∑ T₂ ∈ goodPairs n k, if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then
          (p n : ℝ) ^ (T₁ ∪ T₂).card else 0) ≤
        2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p n : ℝ) ^ 3 := by
    intro T₁ hT₁
    have hterm : ∀ T₂ ∈ goodPairs n k,
        (if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p n : ℝ) ^ (T₁ ∪ T₂).card else 0) ≤
          if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p n : ℝ) ^ 3 else 0 := by
      intro T₂ hT₂
      split_ifs with hcond
      · have h1 : T₁.card = 2 := card_eq_two_of_mem_goodPairs hT₁
        have h2 : T₂.card = 2 := card_eq_two_of_mem_goodPairs hT₂
        have hinter_pos : 1 ≤ (T₁ ∩ T₂).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hcond.2)
        have hinter_le : (T₁ ∩ T₂).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq h1
        have hinter_ne : (T₁ ∩ T₂).card ≠ 2 := fun heq2 ↦ hcond.1
          ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)))
        have hunion : (T₁ ∪ T₂).card = 3 := by
          have := Finset.card_union_add_card_inter T₁ T₂; omega
        rw [hunion]
      · exact le_rfl
    calc
      ∑ T₂ ∈ goodPairs n k, (if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then
            (p n : ℝ) ^ (T₁ ∪ T₂).card else 0)
          ≤ ∑ T₂ ∈ goodPairs n k,
              (if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p n : ℝ) ^ 3 else 0) :=
        Finset.sum_le_sum hterm
      _ = (((goodPairs n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂).card : ℝ) *
            (p n : ℝ) ^ 3 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p n : ℝ) ^ 3 := by
        have hcard : (((goodPairs n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂).card : ℝ) ≤
            2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) := by
          exact_mod_cast card_goodPairs_inter_le hn hT₁
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hp0 3)
  have hsum_le : (∑ T₁ ∈ goodPairs n k, ∑ T₂ ∈ goodPairs n k,
        if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p n : ℝ) ^ (T₁ ∪ T₂).card else 0) ≤
      ((goodPairs n k).card : ℝ) *
        (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p n : ℝ) ^ 3) :=
    (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : ((goodPairs n k).card : ℝ) ≤
      (2 ^ n : ℝ) * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) := by
    exact_mod_cast card_goodPairs_le (k := k) hn
  have hbound : ((goodPairs n k).card : ℝ) *
        (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p n : ℝ) ^ 3) ≤
      C * ((2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ k) := by
    refine (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq ?_
    rw [hpn]
    have h2pow : (2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 3 =
        (2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 3, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have hnpow : (n : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 3 =
        (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(k : ℝ))) 3, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) (2 * k), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        ← Real.rpow_natCast (n : ℝ) k]
      congr 1; push_cast; ring
    have hc_nn : 0 ≤ c := by
      have hpn0 : 0 ≤ (p n : ℝ) := hp0
      rw [hpn] at hpn0
      exact nonneg_of_mul_nonneg_left
        (nonneg_of_mul_nonneg_left hpn0 (Real.rpow_pos_of_pos hn_pos _))
        (Real.rpow_pos_of_pos zero_lt_two _)
    calc ((2 ^ n : ℝ) * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) *
          (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) *
            (c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) ^ 3)
        = 2 * (2 * k + 1 : ℝ) ^ 2 * c ^ 3 *
            (((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 3) *
              ((n : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 3)) := by ring
      _ = _ := by dsimp only [C]; rw [h2pow, hnpow, abs_of_nonneg hc_nn]
  calc (∑ T₁ ∈ goodPairs n k, ∑ T₂ ∈ goodPairs n k,
        if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p n : ℝ) ^ (T₁ ∪ T₂).card else 0)
      = ∑ T₁ ∈ goodPairs n k, ∑ T₂ ∈ goodPairs n k,
          if T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂ then (p n : ℝ) ^ (T₁ ∪ T₂).card else 0 := by
        refine Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_congr rfl fun T₂ _ ↦ ?_
        split_ifs <;> rfl
    _ ≤ _ := hsum_le.trans hbound

/-- Critical-window percolation probability limit: if `k ≥ 2`, `c > 0`, and
`p n = c * 2^(-n/2) * n^(-k)` eventually, then
`percolationProb n k 2 (p n) → 1 - exp (-c ^ 2 / (2 * (2 * k)!))`. -/
theorem lemma_percolationProb_two_crit {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n ↦ percolationProb n k 2 (p n)) atTop
      (𝓝 (1 - Real.exp (-(c ^ 2 / (2 * ((2 * k).factorial : ℝ)))))) := by
  let _ := hc
  let lam : ℝ := c ^ 2 / (2 * ((2 * k).factorial : ℝ))
  have hlow_lim : Tendsto (fun n ↦ (1 - (p n : ℝ) ^ 2) ^ (goodPairs n k).card) atTop
      (𝓝 (Real.exp (-lam))) :=
    tendsto_one_sub_pow_exp (Eventually.of_forall fun n ↦ sq_nonneg (p n : ℝ))
      (by simpa using (tendsto_crit_seq_two_mem_zero hp).pow 2)
      (tendsto_card_goodPairs_mul_sq hk hp)
  have hmean_lim : Tendsto (fun n ↦ jansonMean Set.univ (p n) (goodPairs n k) id) atTop
      (𝓝 lam) := by
    have hcongr : ∀ n, jansonMean Set.univ (p n) (goodPairs n k) id =
        ((goodPairs n k).card : ℝ) * (p n : ℝ) ^ 2 := fun n ↦ by
      rw [jansonMean_eq_sum_pow (p n) (fun T _ ↦ Set.subset_univ _)]
      simp only [id_eq]
      have hsum : ∑ T ∈ goodPairs n k, (p n : ℝ) ^ T.card =
          ∑ _T ∈ goodPairs n k, (p n : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun T hT ↦ by rw [card_eq_two_of_mem_goodPairs hT]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hcongr]
    exact tendsto_card_goodPairs_mul_sq hk hp
  have hup_lim : Tendsto (fun n ↦ Real.exp (-jansonMean Set.univ (p n) (goodPairs n k) id +
      jansonDelta Set.univ (p n) (goodPairs n k) id / 2)) atTop (𝓝 (Real.exp (-lam))) := by
    have hexp : Tendsto (fun n ↦ -jansonMean Set.univ (p n) (goodPairs n k) id +
        jansonDelta Set.univ (p n) (goodPairs n k) id / 2) atTop (𝓝 (-lam)) := by
      simpa using hmean_lim.neg.add ((tendsto_jansonDelta_goodPairs_zero hk hp).div_const 2)
    exact (Real.continuous_exp.tendsto (-lam)).comp hexp
  have hcompl_lim : Tendsto (fun n ↦ 1 - percolationProb n k 2 (p n)) atTop
      (𝓝 (Real.exp (-lam))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [percolationProb_def,
        ← probReal_compl_eq_one_sub (measurableSet_percolationEvent n k 2),
        percolationEvent_two_compl_eq_biInter hn hk]
      have hfkg := lemma_fkg_biInter_lower (p n) (goodPairs n k)
        (fun T _ ↦ isLowerSet_compl_subsetInfectedEvent T)
      refine le_trans ?_ hfkg
      have hterm : ∀ T ∈ goodPairs n k,
          (bernoulliHomMeasure (Fin n → Bool) (p n)).real (subsetInfectedEvent T)ᶜ =
            1 - (p n : ℝ) ^ 2 := fun T hT ↦ by
        rw [probReal_compl_eq_one_sub (measurableSet_configEvent _),
          bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_two_of_mem_goodPairs hT]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [percolationProb_def,
        ← probReal_compl_eq_one_sub (measurableSet_percolationEvent n k 2),
        percolationEvent_two_compl_eq_biInter hn hk]
      exact lemma_janson_bernoulliHomMeasure (p n) (goodPairs n k)
  exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_lim).congr fun n ↦ by ring

/-! ### Poisson convergence of `goodPairCount` at the critical scaling -/

private noncomputable def allPairTuples (n k ℓ : ℕ) :
    Finset (Fin ℓ → Finset (Fin n → Bool)) :=
  Fintype.piFinset fun _ : Fin ℓ ↦ goodPairs n k

private noncomputable def injPairTuples (n k ℓ : ℕ) :
    Finset (Fin ℓ → Finset (Fin n → Bool)) := by
  classical
  exact (allPairTuples n k ℓ).filter Function.Injective

private noncomputable def disjPairTuples (n k ℓ : ℕ) :
    Finset (Fin ℓ → Finset (Fin n → Bool)) := by
  classical
  exact (injPairTuples n k ℓ).filter fun f ↦ Pairwise fun a b ↦ Disjoint (f a) (f b)

private noncomputable def overPairTuples (n k ℓ : ℕ) :
    Finset (Fin ℓ → Finset (Fin n → Bool)) := by
  classical
  exact (injPairTuples n k ℓ).filter fun f ↦ ¬ Pairwise fun a b ↦ Disjoint (f a) (f b)

private lemma mem_injPairTuples {n k ℓ : ℕ} {f : Fin ℓ → Finset (Fin n → Bool)} :
    f ∈ injPairTuples n k ℓ ↔ f ∈ allPairTuples n k ℓ ∧ Function.Injective f := by
  classical
  unfold injPairTuples
  exact Finset.mem_filter

private lemma mem_disjPairTuples {n k ℓ : ℕ} {f : Fin ℓ → Finset (Fin n → Bool)} :
    f ∈ disjPairTuples n k ℓ ↔
      f ∈ injPairTuples n k ℓ ∧ Pairwise fun a b ↦ Disjoint (f a) (f b) := by
  classical
  unfold disjPairTuples
  exact Finset.mem_filter

private lemma mem_overPairTuples {n k ℓ : ℕ} {f : Fin ℓ → Finset (Fin n → Bool)} :
    f ∈ overPairTuples n k ℓ ↔
      f ∈ injPairTuples n k ℓ ∧ ¬ Pairwise fun a b ↦ Disjoint (f a) (f b) := by
  classical
  unfold overPairTuples
  exact Finset.mem_filter

private lemma disjPairTuples_subset_allPairTuples (n k ℓ : ℕ) :
    disjPairTuples n k ℓ ⊆ allPairTuples n k ℓ := fun _ hf ↦
  (mem_injPairTuples.mp (mem_disjPairTuples.mp hf).1).1

private lemma card_allPairTuples_sub_disjPairTuples_le {n k ℓ : ℕ} (hn : 1 ≤ n) :
    (allPairTuples n k ℓ).card - (disjPairTuples n k ℓ).card ≤
      ℓ ^ 2 * ((goodPairs n k).card ^ (ℓ - 1) * (1 + 2 * ((2 * k + 1) * n ^ (2 * k)))) := by
  classical
  rw [← Finset.card_sdiff_of_subset (disjPairTuples_subset_allPairTuples n k ℓ)]
  let idxPairs : Finset (Fin ℓ × Fin ℓ) :=
    (Finset.univ ×ˢ Finset.univ).filter fun q ↦ q.1 ≠ q.2
  let badSet (i j : Fin ℓ) : Finset (Fin ℓ → Finset (Fin n → Bool)) :=
    (allPairTuples n k ℓ).filter fun f ↦ f j = f i ∨ ¬ Disjoint (f i) (f j)
  have hcov : allPairTuples n k ℓ \ disjPairTuples n k ℓ ⊆
      idxPairs.biUnion fun q ↦ badSet q.1 q.2 := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    have hf_not : ¬ (Function.Injective f ∧ Pairwise fun a b ↦ Disjoint (f a) (f b)) :=
      fun ⟨hinj, hpw⟩ ↦ hf.2 (mem_disjPairTuples.mpr ⟨mem_injPairTuples.mpr ⟨hf.1, hinj⟩, hpw⟩)
    have hex : ∃ i j : Fin ℓ, i ≠ j ∧ (f j = f i ∨ ¬ Disjoint (f i) (f j)) := by
      by_cases hinj : Function.Injective f
      · have hnpw : ¬ Pairwise fun a b ↦ Disjoint (f a) (f b) := fun h ↦ hf_not ⟨hinj, h⟩
        simp only [Pairwise, not_forall] at hnpw
        obtain ⟨i, j, hij, hnd⟩ := hnpw
        exact ⟨i, j, hij, Or.inr hnd⟩
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨i, j, hfeq, hij⟩ := hinj
        exact ⟨i, j, hij, Or.inl hfeq.symm⟩
    obtain ⟨i, j, hij, hbad⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩,
      Finset.mem_filter.mpr ⟨hf.1, hbad⟩⟩
  have hbad_le : ∀ q ∈ idxPairs,
      (badSet q.1 q.2).card ≤
        (goodPairs n k).card ^ (ℓ - 1) * (1 + 2 * ((2 * k + 1) * n ^ (2 * k))) := by
    rintro ⟨i, j⟩ hq
    have hij : i ≠ j := (Finset.mem_filter.mp hq).2
    let rest : Finset ({m : Fin ℓ // m ≠ j} → Finset (Fin n → Bool)) :=
      Fintype.piFinset fun _ ↦ goodPairs n k
    let nbrs (T₁ : Finset (Fin n → Bool)) : Finset (Finset (Fin n → Bool)) :=
      insert T₁ ((goodPairs n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂)
    let extFun (z : Σ _ : {m : Fin ℓ // m ≠ j} → Finset (Fin n → Bool),
        Finset (Fin n → Bool)) (m : Fin ℓ) : Finset (Fin n → Bool) :=
      if hm : m = j then z.2 else z.1 ⟨m, hm⟩
    let dom := rest.sigma fun s ↦ nbrs (s ⟨i, hij⟩)
    have hsub_dom : badSet i j ⊆ dom.image extFun := by
      intro f hf
      rw [Finset.mem_filter] at hf
      have hf_all : ∀ m : Fin ℓ, f m ∈ goodPairs n k := Fintype.mem_piFinset.mp hf.1
      let s : {m : Fin ℓ // m ≠ j} → Finset (Fin n → Bool) := fun m ↦ f m.1
      have hfj_mem : f j ∈ nbrs (s ⟨i, hij⟩) := by
        dsimp only [nbrs, s]
        rcases hf.2 with hEq | hnd
        · rw [hEq]; exact Finset.mem_insert_self _ _
        · by_cases hEq : f j = f i
          · rw [hEq]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf_all j, hEq, hnd⟩)
      refine Finset.mem_image.mpr ⟨⟨s, f j⟩,
        Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun m ↦ hf_all m.1, hfj_mem⟩, ?_⟩
      ext m; by_cases hm : m = j <;> simp [extFun, hm, s]
    have hdom_card : dom.card ≤
        (goodPairs n k).card ^ (ℓ - 1) * (1 + 2 * ((2 * k + 1) * n ^ (2 * k))) := by
      rw [Finset.card_sigma]
      have hterm : ∀ s ∈ rest, (nbrs (s ⟨i, hij⟩)).card ≤
          1 + 2 * ((2 * k + 1) * n ^ (2 * k)) := fun s hs ↦ by
        have hsi : s ⟨i, hij⟩ ∈ goodPairs n k := Fintype.mem_piFinset.mp hs ⟨i, hij⟩
        have hle1 : (nbrs (s ⟨i, hij⟩)).card ≤ 1 + ((goodPairs n k).filter fun T₂ ↦
            T₂ ≠ s ⟨i, hij⟩ ∧ ¬ Disjoint (s ⟨i, hij⟩) T₂).card := by
          dsimp only [nbrs]; rw [Nat.add_comm]; exact Finset.card_insert_le _ _
        exact hle1.trans (Nat.add_le_add_left (card_goodPairs_inter_le hn hsi) 1)
      have hrest_card : rest.card = (goodPairs n k).card ^ (ℓ - 1) := by
        dsimp only [rest]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      exact (Finset.sum_le_sum hterm).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, hrest_card])
    exact (Finset.card_le_card hsub_dom).trans (Finset.card_image_le.trans hdom_card)
  have hidx_card : idxPairs.card ≤ ℓ ^ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, sq])
  calc (allPairTuples n k ℓ \ disjPairTuples n k ℓ).card
      ≤ (idxPairs.biUnion fun q ↦ badSet q.1 q.2).card := Finset.card_le_card hcov
    _ ≤ ∑ q ∈ idxPairs, (badSet q.1 q.2).card := Finset.card_biUnion_le
    _ ≤ idxPairs.card * ((goodPairs n k).card ^ (ℓ - 1) *
          (1 + 2 * ((2 * k + 1) * n ^ (2 * k)))) :=
        (Finset.sum_le_sum hbad_le).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    _ ≤ _ := Nat.mul_le_mul_right _ hidx_card

private lemma tendsto_disjPairTuples_sum {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) {c : ℝ}
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n ↦ ∑ f ∈ disjPairTuples n k ℓ, (p n : ℝ) ^ (Finset.univ.biUnion f).card)
      atTop (𝓝 ((c ^ 2 / (2 * ((2 * k).factorial : ℝ))) ^ ℓ)) := by
  let lam : ℝ := c ^ 2 / (2 * ((2 * k).factorial : ℝ))
  have hall_lim : Tendsto (fun n ↦ ((allPairTuples n k ℓ).card : ℝ) * (p n : ℝ) ^ (2 * ℓ))
      atTop (𝓝 (lam ^ ℓ)) := by
    refine ((tendsto_card_goodPairs_mul_sq hk hp).pow ℓ).congr fun n ↦ ?_
    have hcard : (allPairTuples n k ℓ).card = (goodPairs n k).card ^ ℓ := by
      dsimp only [allPairTuples]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm 2 ℓ]
  have herr_lim : Tendsto (fun n ↦
      (ℓ : ℝ) ^ 2 * (((goodPairs n k).card : ℝ) * (p n : ℝ) ^ 2) ^ (ℓ - 1) *
        ((1 + 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hA : Tendsto (fun n ↦
        (ℓ : ℝ) ^ 2 * (((goodPairs n k).card : ℝ) * (p n : ℝ) ^ 2) ^ (ℓ - 1))
        atTop (𝓝 ((ℓ : ℝ) ^ 2 * lam ^ (ℓ - 1))) :=
      (tendsto_const_nhds (x := (ℓ : ℝ) ^ 2)).mul
        ((tendsto_card_goodPairs_mul_sq hk hp).pow (ℓ - 1))
    have hB : Tendsto (fun n : ℕ ↦
        (1 + 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
      have h2_lim : Tendsto (fun n : ℕ ↦
          ((1 + 2 * (2 * k + 1 : ℝ)) * c ^ 2) *
            ((2 : ℝ) ^ (-(1 * (n : ℝ))) * (n : ℝ) ^ 0)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 + 2 * (2 * k + 1 : ℝ)) * c ^ 2)).mul
          ((tendsto_two_pow_neg_mul_pow_zero one_pos 0).comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_lim
        (Eventually.of_forall fun n ↦ by have hp0 : 0 ≤ (p n : ℝ) := (p n).2.1; positivity) ?_
      filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 * k) := by exact_mod_cast Nat.one_le_pow (2 * k) n hn
      have hsum_le : 1 + 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) ≤
          (1 + 2 * (2 * k + 1 : ℝ)) * (n : ℝ) ^ (2 * k) := by nlinarith
      refine (mul_le_mul_of_nonneg_right hsum_le (sq_nonneg (p n : ℝ))).trans_eq ?_
      rw [hpn]
      have h2pow : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(1 * (n : ℝ))) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      calc (1 + 2 * (2 * k + 1 : ℝ)) * (n : ℝ) ^ (2 * k) *
            (c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) ^ 2
          = (1 + 2 * (2 * k + 1 : ℝ)) * c ^ 2 * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 *
              ((n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2) := by ring
        _ = _ := by rw [h2pow, rpow_neg_k_sq_mul_pow hn, pow_zero, mul_one]; ring
    simpa using hA.mul hB
  have hlow_lim : Tendsto (fun n ↦
      ((allPairTuples n k ℓ).card : ℝ) * (p n : ℝ) ^ (2 * ℓ) -
        (ℓ : ℝ) ^ 2 * (((goodPairs n k).card : ℝ) * (p n : ℝ) ^ 2) ^ (ℓ - 1) *
          ((1 + 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p n : ℝ) ^ 2))
      atTop (𝓝 (lam ^ ℓ)) := by simpa using hall_lim.sub herr_lim
  have hsum_eq : ∀ n, ∑ f ∈ disjPairTuples n k ℓ, (p n : ℝ) ^ (Finset.univ.biUnion f).card =
      ((disjPairTuples n k ℓ).card : ℝ) * (p n : ℝ) ^ (2 * ℓ) := fun n ↦ by
    have hterm : ∀ f ∈ disjPairTuples n k ℓ,
        (p n : ℝ) ^ (Finset.univ.biUnion f).card = (p n : ℝ) ^ (2 * ℓ) := fun f hf ↦ by
      obtain ⟨hf_inj, hpw⟩ := mem_disjPairTuples.mp hf
      have hf_all := Fintype.mem_piFinset.mp (mem_injPairTuples.mp hf_inj).1
      rw [Finset.card_biUnion fun a _ b _ hab ↦ hpw hab,
        Finset.sum_congr rfl fun j _ ↦ card_eq_two_of_mem_goodPairs (hf_all j),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hsum_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hall_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hdiff_real : ((allPairTuples n k ℓ).card : ℝ) - ((disjPairTuples n k ℓ).card : ℝ) ≤
        (ℓ : ℝ) ^ 2 * ((goodPairs n k).card : ℝ) ^ (ℓ - 1) *
          (1 + 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) := by
      have hcast : (((allPairTuples n k ℓ).card - (disjPairTuples n k ℓ).card : ℕ) : ℝ) ≤
          ((ℓ ^ 2 * ((goodPairs n k).card ^ (ℓ - 1) *
            (1 + 2 * ((2 * k + 1) * n ^ (2 * k)))) : ℕ) : ℝ) := by
        exact_mod_cast card_allPairTuples_sub_disjPairTuples_le (k := k) (ℓ := ℓ) hn
      rw [Nat.cast_sub (Finset.card_le_card (disjPairTuples_subset_allPairTuples n k ℓ))] at hcast
      push_cast at hcast; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff_real (pow_nonneg (p n).2.1 (2 * ℓ))
    have hexp : (p n : ℝ) ^ (2 * ℓ) = ((p n : ℝ) ^ 2) ^ (ℓ - 1) * (p n : ℝ) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hrhs_eq : ((ℓ : ℝ) ^ 2 * ((goodPairs n k).card : ℝ) ^ (ℓ - 1) *
          (1 + 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)))) * (p n : ℝ) ^ (2 * ℓ) =
        (ℓ : ℝ) ^ 2 * (((goodPairs n k).card : ℝ) * (p n : ℝ) ^ 2) ^ (ℓ - 1) *
          ((1 + 2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p n : ℝ) ^ 2) := by
      rw [hexp, mul_pow]; ring
    linarith
  · exact Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (disjPairTuples_subset_allPairTuples n k ℓ))
      (pow_nonneg (p n).2.1 (2 * ℓ))

private def interGraph {ℓ n : ℕ} (f : Fin ℓ → Finset (Fin n → Bool)) : SimpleGraph (Fin ℓ) where
  Adj a b := a ≠ b ∧ ¬ Disjoint (f a) (f b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma interGraph_ne_bot_of_mem_over {n k ℓ : ℕ} {f : Fin ℓ → Finset (Fin n → Bool)}
    (hf : f ∈ overPairTuples n k ℓ) : interGraph f ≠ ⊥ := by
  have hnpw := (mem_overPairTuples.mp hf).2
  simp only [Pairwise, not_forall] at hnpw
  obtain ⟨a, b, hab, hnd⟩ := hnpw
  intro hbot
  have hadj : (interGraph f).Adj a b := ⟨hab, hnd⟩
  rw [hbot] at hadj
  exact hadj

private lemma card_biUnion_ge_of_interGraph {n k ℓ : ℕ} {f : Fin ℓ → Finset (Fin n → Bool)}
    (hf : f ∈ overPairTuples n k ℓ) {H : SimpleGraph (Fin ℓ)} (hH : interGraph f = H) :
    2 * Fintype.card H.ConnectedComponent + 1 ≤ (Finset.univ.biUnion f).card := by
  classical
  obtain ⟨hf_all_mem, hf_inj⟩ := mem_injPairTuples.mp (mem_overPairTuples.mp hf).1
  have hf_all : ∀ a : Fin ℓ, f a ∈ goodPairs n k := Fintype.mem_piFinset.mp hf_all_mem
  have hH_ne : H ≠ ⊥ := hH ▸ interGraph_ne_bot_of_mem_over hf
  let compUnion (C : H.ConnectedComponent) : Finset (Fin n → Bool) :=
    (Finset.univ.filter fun a : Fin ℓ ↦ H.connectedComponentMk a = C).biUnion f
  have hdisj : (↑(Finset.univ : Finset H.ConnectedComponent) :
      Set H.ConnectedComponent).PairwiseDisjoint compUnion := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [compUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx₁ hx₂
    obtain ⟨a₁, ha₁, hxa₁⟩ := hx₁
    obtain ⟨a₂, ha₂, hxa₂⟩ := hx₂
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (ha₁.symm.trans (h ▸ ha₂))
    have hadj : H.Adj a₁ a₂ := hH ▸ ⟨ha_ne, Finset.not_disjoint_iff.mpr ⟨x, hxa₁, hxa₂⟩⟩
    exact hne (ha₁.symm.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      hadj).trans ha₂))
  have hunion_eq : Finset.univ.biUnion f = Finset.univ.biUnion compUnion := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compUnion, Finset.mem_filter]
    exact ⟨fun ⟨a, h⟩ ↦ ⟨H.connectedComponentMk a, a, rfl, h⟩, fun ⟨_, a, _, h⟩ ↦ ⟨a, h⟩⟩
  have hcard_sum : (Finset.univ.biUnion f).card =
      ∑ C : H.ConnectedComponent, (compUnion C).card := by
    rw [hunion_eq, Finset.card_biUnion hdisj]
  have hge2 : ∀ C : H.ConnectedComponent, 2 ≤ (compUnion C).card := fun C ↦ by
    obtain ⟨a, ha⟩ := Quot.exists_rep C
    have hsub : f a ⊆ compUnion C := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hx⟩
    exact (card_eq_two_of_mem_goodPairs (hf_all a)) ▸ Finset.card_le_card hsub
  have hex_edge : ∃ a b : Fin ℓ, H.Adj a b := by
    by_contra hno
    push Not at hno
    apply hH_ne
    ext a b
    simp [hno a b]
  obtain ⟨a, b, hab⟩ := hex_edge
  let C₀ : H.ConnectedComponent := H.connectedComponentMk a
  have hb_C₀ : H.connectedComponentMk b = C₀ :=
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
  have hge3 : 3 ≤ (compUnion C₀).card := by
    have hsub_a : f a ⊆ compUnion C₀ := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩
    have hsub_b : f b ⊆ compUnion C₀ := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_C₀⟩, hx⟩
    by_contra hlt3
    have hle2 : (compUnion C₀).card ≤ 2 := by omega
    have heq_a : f a = compUnion C₀ := Finset.eq_of_subset_of_card_le hsub_a
      (by rw [card_eq_two_of_mem_goodPairs (hf_all a)]; exact hle2)
    have heq_b : f b = compUnion C₀ := Finset.eq_of_subset_of_card_le hsub_b
      (by rw [card_eq_two_of_mem_goodPairs (hf_all b)]; exact hle2)
    exact hab.ne (hf_inj (heq_a.trans heq_b.symm))
  have hsplit : ∑ C : H.ConnectedComponent, (compUnion C).card =
      (compUnion C₀).card + ∑ C ∈ Finset.univ.erase C₀, (compUnion C).card :=
    (Finset.add_sum_erase Finset.univ (fun C ↦ (compUnion C).card) (Finset.mem_univ C₀)).symm
  have hrest : 2 * (Fintype.card H.ConnectedComponent - 1) ≤
      ∑ C ∈ Finset.univ.erase C₀, (compUnion C).card := by
    have hle : ∑ _C ∈ Finset.univ.erase C₀, 2 ≤
        ∑ C ∈ Finset.univ.erase C₀, (compUnion C).card :=
      Finset.sum_le_sum fun C _ ↦ hge2 C
    simpa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ C₀),
      Finset.card_univ, smul_eq_mul, mul_comm] using hle
  have hC₀_pos : 1 ≤ Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨C₀⟩
  omega

private lemma walk_cross_cut {ℓ : ℕ} {H : SimpleGraph (Fin ℓ)} (seen : Finset (Fin ℓ))
    {u v : Fin ℓ} (hu : u ∈ seen) (hv : v ∉ seen) (p : H.Walk u v) :
    ∃ u' ∈ seen, ∃ v' ∉ seen, H.Adj u' v' := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons u w v hadj _ ih =>
    by_cases hw : w ∈ seen
    · exact ih hw hv
    · exact ⟨u, hu, w, hw, hadj⟩

private noncomputable def fiberInterGraph (n k ℓ : ℕ) (H : SimpleGraph (Fin ℓ))
    (seen : Finset (Fin ℓ)) (g : {u : Fin ℓ // u ∈ seen} → Finset (Fin n → Bool)) :
    Finset (Fin ℓ → Finset (Fin n → Bool)) := by
  classical
  exact (injPairTuples n k ℓ).filter fun f ↦
    interGraph f = H ∧ ∀ u (hu : u ∈ seen), f u = g ⟨u, hu⟩

private lemma mem_fiberInterGraph {n k ℓ : ℕ} {H : SimpleGraph (Fin ℓ)} {seen : Finset (Fin ℓ)}
    {g : {u : Fin ℓ // u ∈ seen} → Finset (Fin n → Bool)} {f : Fin ℓ → Finset (Fin n → Bool)} :
    f ∈ fiberInterGraph n k ℓ H seen g ↔
      f ∈ injPairTuples n k ℓ ∧ interGraph f = H ∧ ∀ u (hu : u ∈ seen), f u = g ⟨u, hu⟩ := by
  classical
  unfold fiberInterGraph
  exact Finset.mem_filter

private lemma card_comp_compl_le_sdiff {ℓ : ℕ} (H : SimpleGraph (Fin ℓ))
    [DecidableEq H.ConnectedComponent] (seen : Finset (Fin ℓ)) :
    Fintype.card H.ConnectedComponent - (seen.image H.connectedComponentMk).card ≤
      (Finset.univ \ seen).card := by
  have hsub : (Finset.univ : Finset H.ConnectedComponent) \ seen.image H.connectedComponentMk ⊆
      (Finset.univ \ seen).image H.connectedComponentMk := by
    intro C hC
    rw [Finset.mem_sdiff] at hC
    obtain ⟨v, hv⟩ := Quot.exists_rep C
    exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hv_seen ↦ hC.2 (Finset.mem_image.mpr ⟨v, hv_seen, hv⟩)⟩, hv⟩
  have hcard_sdiff : ((Finset.univ : Finset H.ConnectedComponent) \
      seen.image H.connectedComponentMk).card =
      Fintype.card H.ConnectedComponent - (seen.image H.connectedComponentMk).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  exact hcard_sdiff ▸ (Finset.card_le_card hsub).trans Finset.card_image_le

private def extendPartialPair {n ℓ : ℕ} (seen : Finset (Fin ℓ)) (v : Fin ℓ)
    (g : {u : Fin ℓ // u ∈ seen} → Finset (Fin n → Bool)) (T : Finset (Fin n → Bool))
    (w : {x : Fin ℓ // x ∈ insert v seen}) : Finset (Fin n → Bool) :=
  if hw : w.1 = v then T
  else g ⟨w.1, by
    have hw_mem := w.2
    simp only [Finset.mem_insert] at hw_mem
    rcases hw_mem with h | h
    · exact False.elim (hw h)
    · exact h⟩

private lemma fiberInterGraph_subset_biUnion {n k ℓ : ℕ} (H : SimpleGraph (Fin ℓ))
    (seen : Finset (Fin ℓ)) (g : {u : Fin ℓ // u ∈ seen} → Finset (Fin n → Bool))
    (v : Fin ℓ) (S : Finset (Finset (Fin n → Bool)))
    (hmem : ∀ f ∈ fiberInterGraph n k ℓ H seen g, f v ∈ S) :
    fiberInterGraph n k ℓ H seen g ⊆
      S.biUnion fun T ↦ fiberInterGraph n k ℓ H (insert v seen) (extendPartialPair seen v g T) := by
  intro f hf
  obtain ⟨hf_inj, hf_H, hf_g⟩ := mem_fiberInterGraph.mp hf
  refine Finset.mem_biUnion.mpr ⟨f v, hmem f hf, mem_fiberInterGraph.mpr ⟨hf_inj, hf_H, ?_⟩⟩
  intro w hw
  dsimp only [extendPartialPair]
  split_ifs with hwv
  · rw [hwv]
  · simp only [Finset.mem_insert] at hw
    rcases hw with h | h
    · exact False.elim (hwv h)
    · exact hf_g w h

private lemma card_fiberInterGraph_le (n k ℓ : ℕ) (hn : 1 ≤ n) (H : SimpleGraph (Fin ℓ))
    [DecidableEq H.ConnectedComponent] :
    ∀ (m : ℕ) (seen : Finset (Fin ℓ))
      (g : {u : Fin ℓ // u ∈ seen} → Finset (Fin n → Bool)),
      (Finset.univ \ seen).card = m →
      (fiberInterGraph n k ℓ H seen g).card ≤
        (goodPairs n k).card ^
            (Fintype.card H.ConnectedComponent - (seen.image H.connectedComponentMk).card) *
          (2 * ((2 * k + 1) * n ^ (2 * k))) ^
            (m - (Fintype.card H.ConnectedComponent -
              (seen.image H.connectedComponentMk).card)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro seen g hm
    have hseen_univ : seen = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hm
      exact Finset.Subset.antisymm (Finset.subset_univ _) hm
    have himg_univ : seen.image H.connectedComponentMk = Finset.univ := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨v, hv⟩ := Quot.exists_rep C
      exact ⟨v, hseen_univ ▸ Finset.mem_univ v, hv⟩
    have hr : Fintype.card H.ConnectedComponent -
        (seen.image H.connectedComponentMk).card = 0 := by
      rw [himg_univ, Finset.card_univ, Nat.sub_self]
    rw [hr, Nat.zero_sub, pow_zero, pow_zero, mul_one]
    refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
    have h1 := (mem_fiberInterGraph.mp hf₁).2.2
    have h2 := (mem_fiberInterGraph.mp hf₂).2.2
    funext u
    have hu : u ∈ seen := hseen_univ ▸ Finset.mem_univ u
    exact (h1 u hu).trans (h2 u hu).symm
  | succ m ih =>
    intro seen g hm
    let A : ℕ := (goodPairs n k).card
    let B : ℕ := 2 * ((2 * k + 1) * n ^ (2 * k))
    let r : ℕ := Fintype.card H.ConnectedComponent - (seen.image H.connectedComponentMk).card
    have hr_le : r ≤ m + 1 := hm ▸ card_comp_compl_le_sdiff H seen
    by_cases hcut : ∃ v ∉ seen, ∃ u ∈ seen, H.Adj u v
    · obtain ⟨v, hv_not, u, hu_seen, huv⟩ := hcut
      let seen' : Finset (Fin ℓ) := insert v seen
      have hm' : (Finset.univ \ seen').card = m := by
        have hEq : Finset.univ \ seen' = (Finset.univ \ seen).erase v := by
          ext w; simp [seen', Finset.mem_sdiff, Finset.mem_erase]
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not⟩), hm]
        omega
      have himg' : seen'.image H.connectedComponentMk = seen.image H.connectedComponentMk := by
        ext C
        simp only [seen', Finset.image_insert, Finset.mem_insert]
        constructor
        · rintro (rfl | h)
          · exact Finset.mem_image.mpr ⟨u, hu_seen,
              SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv⟩
          · exact h
        · exact Or.inr
      have hr' : Fintype.card H.ConnectedComponent -
          (seen'.image H.connectedComponentMk).card = r := by rw [himg']
      have hr_le_m : r ≤ m := by rw [← hr', ← hm']; exact card_comp_compl_le_sdiff H seen'
      by_cases hgu : g ⟨u, hu_seen⟩ ∈ goodPairs n k
      · let C_v : Finset (Finset (Fin n → Bool)) :=
          (goodPairs n k).filter fun T ↦ T ≠ g ⟨u, hu_seen⟩ ∧ ¬ Disjoint (g ⟨u, hu_seen⟩) T
        have hcov := fiberInterGraph_subset_biUnion H seen g v C_v fun f hf ↦ by
          obtain ⟨hf_inj_mem, hf_H, hf_g⟩ := mem_fiberInterGraph.mp hf
          obtain ⟨hf_all_mem, hf_inj⟩ := mem_injPairTuples.mp hf_inj_mem
          have hadj_f : (interGraph f).Adj u v := hf_H ▸ huv
          have hfu : f u = g ⟨u, hu_seen⟩ := hf_g u hu_seen
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hf_all_mem v,
            fun h ↦ hadj_f.1 (hf_inj (h.trans hfu.symm)).symm, hfu ▸ hadj_f.2⟩
        have hstep : ∀ T ∈ C_v,
            (fiberInterGraph n k ℓ H seen' (extendPartialPair seen v g T)).card ≤
              A ^ r * B ^ (m - r) := fun T _ ↦ by
          simpa only [hr'] using ih seen' (extendPartialPair seen v g T) hm'
        have hm_sub : m + 1 - r = (m - r) + 1 := by omega
        calc (fiberInterGraph n k ℓ H seen g).card
            ≤ (C_v.biUnion fun T ↦
                fiberInterGraph n k ℓ H seen' (extendPartialPair seen v g T)).card :=
              Finset.card_le_card hcov
          _ ≤ ∑ T ∈ C_v, (fiberInterGraph n k ℓ H seen' (extendPartialPair seen v g T)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _T ∈ C_v, (A ^ r * B ^ (m - r)) := Finset.sum_le_sum hstep
          _ = C_v.card * (A ^ r * B ^ (m - r)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ B * (A ^ r * B ^ (m - r)) := Nat.mul_le_mul_right _ (card_goodPairs_inter_le hn hgu)
          _ = A ^ r * B ^ (m + 1 - r) := by rw [hm_sub, pow_succ]; ring
      · have hempty : fiberInterGraph n k ℓ H seen g = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          obtain ⟨hf_inj_mem, _, hf_g⟩ := mem_fiberInterGraph.mp hf
          exact hgu (hf_g u hu_seen ▸
            Fintype.mem_piFinset.mp (mem_injPairTuples.mp hf_inj_mem).1 u)
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · push Not at hcut
      obtain ⟨v, hv_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ seen).card)
      have hv_not : v ∉ seen := (Finset.mem_sdiff.mp hv_sdiff).2
      let seen' : Finset (Fin ℓ) := insert v seen
      have hm' : (Finset.univ \ seen').card = m := by
        have hEq : Finset.univ \ seen' = (Finset.univ \ seen).erase v := by
          ext w; simp [seen', Finset.mem_sdiff, Finset.mem_erase]
        rw [hEq, Finset.card_erase_of_mem hv_sdiff, hm]; omega
      have hv_not_img : H.connectedComponentMk v ∉ seen.image H.connectedComponentMk := by
        intro hmem
        obtain ⟨u, hu_seen, hu_eq⟩ := Finset.mem_image.mp hmem
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hu_eq
        obtain ⟨u', hu', v', hv', hadj⟩ := walk_cross_cut seen hu_seen hv_not p
        exact hcut v' hv' u' hu' hadj
      have himg_card' : (seen'.image H.connectedComponentMk).card =
          (seen.image H.connectedComponentMk).card + 1 := by
        rw [Finset.image_insert, Finset.card_insert_of_notMem hv_not_img, Nat.add_comm]
      have himg_le : (seen'.image H.connectedComponentMk).card ≤
          Fintype.card H.ConnectedComponent := (Finset.card_le_univ _).trans_eq Finset.card_univ
      have hr_pos : 1 ≤ r := by dsimp only [r]; omega
      have hr' : Fintype.card H.ConnectedComponent -
          (seen'.image H.connectedComponentMk).card = r - 1 := by
        dsimp only [r]; rw [himg_card']; omega
      have hm_sub : m - (r - 1) = m + 1 - r := by omega
      have hcov := fiberInterGraph_subset_biUnion H seen g v (goodPairs n k) fun f hf ↦
        Fintype.mem_piFinset.mp (mem_injPairTuples.mp (mem_fiberInterGraph.mp hf).1).1 v
      have hstep : ∀ T ∈ goodPairs n k,
          (fiberInterGraph n k ℓ H seen' (extendPartialPair seen v g T)).card ≤
            A ^ (r - 1) * B ^ (m + 1 - r) := fun T _ ↦ by
        simpa only [hr', hm_sub] using ih seen' (extendPartialPair seen v g T) hm'
      calc (fiberInterGraph n k ℓ H seen g).card
          ≤ ((goodPairs n k).biUnion fun T ↦
              fiberInterGraph n k ℓ H seen' (extendPartialPair seen v g T)).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ T ∈ goodPairs n k,
              (fiberInterGraph n k ℓ H seen' (extendPartialPair seen v g T)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ goodPairs n k, (A ^ (r - 1) * B ^ (m + 1 - r)) := Finset.sum_le_sum hstep
        _ = (A * A ^ (r - 1)) * B ^ (m + 1 - r) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ = A ^ r * B ^ (m + 1 - r) := by rw [← pow_succ', Nat.sub_add_cancel hr_pos]

private lemma tendsto_overPairTuples_fiber_zero {k ℓ : ℕ} (hk : 2 ≤ k) {c : ℝ}
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))
    (H : SimpleGraph (Fin ℓ)) [DecidableEq (SimpleGraph (Fin ℓ))] :
    Tendsto (fun n ↦ ∑ f ∈ (overPairTuples n k ℓ).filter (fun f ↦ interGraph f = H),
      (p n : ℝ) ^ (Finset.univ.biUnion f).card) atTop (𝓝 0) := by
  classical
  let _ := hk
  let i : ℕ := Fintype.card H.ConnectedComponent
  let C : ℝ := |c| ^ (2 * i + 1) * (2 : ℝ) ^ ℓ * (2 * k + 1 : ℝ) ^ ℓ
  have hlim : Tendsto (fun n : ℕ ↦
      C * ((2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ (2 * k * ℓ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_two_pow_neg_mul_pow_zero (by norm_num : (0 : ℝ) < 1 / 2) (2 * k * ℓ)).comp
        tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun f _ ↦ pow_nonneg (p n).2.1 _) ?_
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let fib := (overPairTuples n k ℓ).filter (fun f ↦ interGraph f = H)
  have hterm : ∀ f ∈ fib,
      (p n : ℝ) ^ (Finset.univ.biUnion f).card ≤ (p n : ℝ) ^ (2 * i + 1) := fun f hf ↦
    pow_le_pow_of_le_one (p n).2.1 (p n).2.2
      (card_biUnion_ge_of_interGraph (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
  have hsum_le : ∑ f ∈ fib, (p n : ℝ) ^ (Finset.univ.biUnion f).card ≤
      (fib.card : ℝ) * (p n : ℝ) ^ (2 * i + 1) :=
    (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  let g₀ : {u : Fin ℓ // u ∈ (∅ : Finset (Fin ℓ))} → Finset (Fin n → Bool) :=
    fun u ↦ False.elim (Finset.notMem_empty u.1 u.2)
  have hfib_sub : fib ⊆ fiberInterGraph n k ℓ H ∅ g₀ := fun f hf ↦ by
    rw [Finset.mem_filter] at hf
    exact mem_fiberInterGraph.mpr
      ⟨(mem_overPairTuples.mp hf.1).1, hf.2, fun u hu ↦ False.elim (Finset.notMem_empty u hu)⟩
  have hfib_card : fib.card ≤
      (goodPairs n k).card ^ i * (2 * ((2 * k + 1) * n ^ (2 * k))) ^ (ℓ - i) := by
    have hle := card_fiberInterGraph_le n k ℓ hn H ℓ ∅ g₀
      (by simp [Finset.card_univ, Fintype.card_fin])
    simp only [Finset.image_empty, Finset.card_empty, Nat.sub_zero] at hle
    exact (Finset.card_le_card hfib_sub).trans hle
  have hi_le : i ≤ ℓ := by
    simpa [i, Fintype.card_fin] using
      Fintype.card_le_of_surjective H.connectedComponentMk Quot.exists_rep
  have hfib_bound : (fib.card : ℝ) ≤
      (2 ^ n : ℝ) ^ i * ((2 : ℝ) ^ ℓ * (2 * k + 1 : ℝ) ^ ℓ * (n : ℝ) ^ (2 * k * ℓ)) := by
    have hnat : fib.card ≤ (2 ^ n) ^ i * (2 ^ ℓ * (2 * k + 1) ^ ℓ * n ^ (2 * k * ℓ)) := by
      let B₀ := (2 * k + 1) * n ^ (2 * k)
      calc fib.card ≤ (2 ^ n * B₀) ^ i * (2 * B₀) ^ (ℓ - i) :=
            hfib_card.trans (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (card_goodPairs_le hn) i))
        _ = (2 ^ n) ^ i * (2 ^ (ℓ - i) * (B₀ ^ i * B₀ ^ (ℓ - i))) := by
            rw [Nat.mul_pow, Nat.mul_pow]; ring
        _ = (2 ^ n) ^ i * (2 ^ (ℓ - i) * B₀ ^ ℓ) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hi_le]
        _ ≤ (2 ^ n) ^ i * (2 ^ ℓ * B₀ ^ ℓ) := Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le ℓ i)))
        _ = _ := by dsimp only [B₀]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    exact_mod_cast hnat
  refine hsum_le.trans ((mul_le_mul_of_nonneg_right hfib_bound
    (pow_nonneg (p n).2.1 (2 * i + 1))).trans ?_)
  rw [hpn]
  have h2pow : (2 ^ n : ℝ) ^ i * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ (2 * i + 1) =
      (2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast ((2 : ℝ) ^ (n : ℝ)) i,
      ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) (2 * i + 1), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  have hnpow : ((n : ℝ) ^ (-(k : ℝ))) ^ (2 * i + 1) ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg hn_pos.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hc_nn : 0 ≤ c := by
    have hpn0 : 0 ≤ (p n : ℝ) := (p n).2.1
    rw [hpn] at hpn0
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left hpn0 (Real.rpow_pos_of_pos hn_pos _))
      (Real.rpow_pos_of_pos zero_lt_two _)
  have hrhs : (2 ^ n : ℝ) ^ i * ((2 : ℝ) ^ ℓ * (2 * k + 1 : ℝ) ^ ℓ * (n : ℝ) ^ (2 * k * ℓ)) *
        (c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) ^ (2 * i + 1) =
      C * ((2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ (2 * k * ℓ)) *
        ((n : ℝ) ^ (-(k : ℝ))) ^ (2 * i + 1) := by
    dsimp only [C]; rw [abs_of_nonneg hc_nn, mul_pow, mul_pow, ← h2pow]; ring
  rw [hrhs]
  exact mul_le_of_le_one_right (by positivity) hnpow

private lemma tendsto_overPairTuples_sum_zero {k ℓ : ℕ} (hk : 2 ≤ k) {c : ℝ}
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :
    Tendsto (fun n ↦ ∑ f ∈ overPairTuples n k ℓ, (p n : ℝ) ^ (Finset.univ.biUnion f).card)
      atTop (𝓝 0) := by
  classical
  have _instFin : Fintype (SimpleGraph (Fin ℓ)) := Fintype.ofFinite (SimpleGraph (Fin ℓ))
  have heq : ∀ n,
      ∑ f ∈ overPairTuples n k ℓ, (p n : ℝ) ^ (Finset.univ.biUnion f).card =
        ∑ H : SimpleGraph (Fin ℓ),
          ∑ f ∈ (overPairTuples n k ℓ).filter (fun f ↦ interGraph f = H),
            (p n : ℝ) ^ (Finset.univ.biUnion f).card := fun n ↦
    (Finset.sum_fiberwise (overPairTuples n k ℓ) interGraph
      (fun f ↦ (p n : ℝ) ^ (Finset.univ.biUnion f).card)).symm
  simp_rw [heq]
  have hsum := tendsto_finsetSum (Finset.univ : Finset (SimpleGraph (Fin ℓ)))
    fun H _ ↦ tendsto_overPairTuples_fiber_zero hk hp H
  simpa using hsum

/-- Poisson convergence for the number of close infected vertex pairs `goodPairCount n k` at the
critical scaling `p n = c * 2^(-n/2) * n^(-k)`. -/
theorem lemma_goodPairCount_poisson {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop,
      (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :
    let lam : ℝ≥0 := ⟨c ^ 2 / (2 * ((2 * k).factorial : ℝ)), by positivity⟩
    (∀ j : ℕ, Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Bool) (p n)).real
        {ω | goodPairCount n k ω = j}) atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
    TendstoInDistribution (fun n ω ↦ goodPairCount n k ω) atTop id
      (fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n)) (poissonMeasure lam) := by
  classical
  let lam : ℝ≥0 := ⟨c ^ 2 / (2 * ((2 * k).factorial : ℝ)), by positivity⟩
  let μ : ∀ n, Measure ((Fin n → Bool) → Bool) :=
    fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n)
  have hS : ∀ n, AEMeasurable (goodPairCount n k) (μ n) := fun n ↦
    (measurable_of_countable _).aemeasurable
  have hint : ∀ ℓ ≥ 1, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ((goodPairCount n k ω).descFactorial ℓ : ℝ)) (μ n) :=
    fun _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite
  have hfac : ∀ ℓ ≥ 1,
      Tendsto (fun n ↦ factorialMoment (fun ω ↦ (goodPairCount n k ω : ℝ)) ℓ (μ n))
        atTop (𝓝 ((lam : ℝ) ^ ℓ)) := by
    intro ℓ hℓ
    have hsplit : ∀ n, factorialMoment (fun ω ↦ (goodPairCount n k ω : ℝ)) ℓ (μ n) =
        (∑ f ∈ disjPairTuples n k ℓ, (p n : ℝ) ^ (Finset.univ.biUnion f).card) +
          (∑ f ∈ overPairTuples n k ℓ, (p n : ℝ) ^ (Finset.univ.biUnion f).card) := by
      intro n
      have hfn : (fun ω ↦ (goodPairCount n k ω : ℝ)) =
          fun ω ↦ ((∑ T ∈ goodPairs n k,
            (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℕ) ω : ℕ) : ℝ) := by
        funext ω; rw [goodPairCount_def]
      rw [hfn, factorialMoment_sum_indicator_eq_inj (μ n) (goodPairs n k) subsetInfectedEvent
        (fun _ _ ↦ measurableSet_configEvent _) ℓ]
      have hterm : ∀ f ∈ injPairTuples n k ℓ,
          (μ n).real (⋂ j : Fin ℓ, subsetInfectedEvent (f j)) =
            (p n : ℝ) ^ (Finset.univ.biUnion f).card := fun f _ ↦ by
        have hinter : (⋂ j : Fin ℓ, subsetInfectedEvent (f j)) =
            subsetInfectedEvent (Finset.univ.biUnion f) := by
          ext ω
          simp only [Set.mem_iInter, mem_subsetInfectedEvent, Finset.mem_biUnion,
            Finset.mem_univ, true_and]
          exact ⟨fun h v ⟨j, hj⟩ ↦ h j v hj, fun h j v hj ↦ h v ⟨j, hj⟩⟩
        rw [hinter, bernoulliHomMeasure_real_subsetInfectedEvent]
      change ∑ f ∈ injPairTuples n k ℓ,
          (μ n).real (⋂ j : Fin ℓ, subsetInfectedEvent (f j)) = _
      rw [Finset.sum_congr rfl hterm]
      unfold disjPairTuples overPairTuples
      exact (Finset.sum_filter_add_sum_filter_not (injPairTuples n k ℓ)
        (fun f ↦ Pairwise fun a b ↦ Disjoint (f a) (f b))
        (fun f ↦ (p n : ℝ) ^ (Finset.univ.biUnion f).card)).symm
    simp_rw [hsplit]
    have hdisj := tendsto_disjPairTuples_sum hk hℓ hp
    have hover := tendsto_overPairTuples_sum_zero (ℓ := ℓ) hk hp
    have hlam : (lam : ℝ) = c ^ 2 / (2 * ((2 * k).factorial : ℝ)) := rfl
    rw [hlam]
    simpa using hdisj.add hover
  exact rmk_random_graphs_factorial μ (fun n ↦ goodPairCount n k) hS hint lam hfac

/-! ### Supercritical and subcritical 0-1 laws and `Theorem \ref{thm:r=2}` -/

private lemma tendsto_two_pow_half_mul_rpow_neg (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) atTop atTop := by
  have hlim0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ k)
      atTop (𝓝 0) :=
    (tendsto_two_pow_neg_mul_pow_zero (by norm_num : (0 : ℝ) < 1 / 2) k).comp
      tendsto_natCast_atTop_atTop
  have hlim_pos : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))) * (n : ℝ) ^ k)
      atTop (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨hlim0, tendsto_principal.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (pow_pos (Nat.cast_pos.mpr hn) k)
  refine (tendsto_inv_nhdsGT_zero.comp hlim_pos).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ((2 : ℝ) ^ (-((1 / 2 : ℝ) * (n : ℝ))))⁻¹ = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have h2 : ((n : ℝ) ^ k)⁻¹ = (n : ℝ) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_neg hn_pos.le]
  dsimp only [Function.comp_apply]
  rw [mul_inv, h1, h2]

private lemma tendsto_min_atTop_crit {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  tendsto_atTop.mpr fun b ↦
    ((tendsto_atTop.mp hf b).and (tendsto_atTop.mp hg b)).mono fun _ h ↦ le_min h.1 h.2

/-- Supercritical 0-1 law for 2-neighbor bootstrap percolation on $Q_{n,k}$ ($k \ge 2$):
if `p n / (2^(-n/2) * n^(-k)) → ∞`, then `percolationProb n k 2 (p n) → 1`. -/
theorem percolationProb_two_tendsto_one_of_supercrit {k : ℕ} (hk : 2 ≤ k)
    {p : ℕ → unitInterval}
    (hp : Tendsto (fun n ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))))
      atTop atTop) :
    Tendsto (fun n ↦ percolationProb n k 2 (p n)) atTop (𝓝 1) := by
  let ω : ℕ → ℝ := fun n ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))
  let q : ℕ → unitInterval := fun n ↦
    ⟨min (1 / 2 : ℝ) (p n : ℝ), le_min (by norm_num) (p n).2.1,
      (min_le_left _ _).trans (by norm_num)⟩
  let μ : ∀ n, Measure ((Fin n → Bool) → Bool) :=
    fun n ↦ bernoulliHomMeasure (Fin n → Bool) (q n)
  let X : ∀ n, ((Fin n → Bool) → Bool) → ℕ := fun n ↦ goodPairCount n k
  have hLp : ∀ n, MemLp (fun x ↦ (X n x : ℝ)) 2 (μ n) := fun n ↦ memLp_goodPairCount n k (q n)
  have hω_pos : ∀ᶠ n in atTop, 0 < ω n := hp.eventually (eventually_gt_atTop 0)
  let c_k : ℝ := (4 * ((2 * k).factorial : ℝ))⁻¹
  have hc_k : 0 < c_k := by positivity
  have hpn_eq : ∀ᶠ n : ℕ in atTop,
      (p n : ℝ) = ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
    have hk_pos : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hscale_ne : (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) ≠ 0 := by positivity
    dsimp only [ω]; rw [mul_assoc, div_mul_cancel₀ _ hscale_ne]
  have hcard_ge : ∀ᶠ n : ℕ in atTop,
      c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) ≤ ((goodPairs n k).card : ℝ) := by
    have hlt_lim : c_k < (2 * ((2 * k).factorial : ℝ))⁻¹ := by
      dsimp only [c_k]; rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith [show (0 : ℝ) < ((2 * k).factorial : ℝ) by positivity]
    have hgt := (tendsto_card_goodPairs_div (k := k) (by omega : 1 ≤ k)).eventually
      (Ioi_mem_nhds hlt_lim)
    filter_upwards [eventually_ge_atTop 1, hgt] with n hn hdiv
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (le_div_iff₀ (by positivity : 0 < (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k))).mp hdiv.le
  have hquad_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (q n : ℝ) ^ 2)
      atTop atTop := by
    have hleft : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k))
        atTop atTop := by
      have h2n := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      have hnk : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * k)) atTop atTop :=
        (tendsto_pow_atTop (by omega : 2 * k ≠ 0)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_assoc] using (h2n.atTop_mul_atTop₀ hnk).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_min_atTop_crit hleft ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp))
    filter_upwards [eventually_ge_atTop 1, hpn_eq] with n hn hpn
    change min _ _ ≤ (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (min (1 / 2 : ℝ) (p n : ℝ)) ^ 2
    rcases le_total (1 / 2 : ℝ) (p n : ℝ) with hmin | hmin
    · rw [min_eq_left hmin]; exact (min_le_left _ _).trans_eq (by ring)
    · rw [min_eq_right hmin, hpn]
      refine (min_le_right _ _).trans_eq ?_
      calc
        (ω n) ^ 2 = (ω n) ^ 2 * ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2) *
            ((n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2) := by
          rw [rpow_neg_half_mul_two_pow, rpow_neg_k_sq_mul_pow hn, mul_one, mul_one]
        _ = _ := by ring
  have hmean : Tendsto (fun n ↦ ∫ x, (X n x : ℝ) ∂μ n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hquad_tend.const_mul_atTop hc_k)
    filter_upwards [hcard_ge] with n hcard
    rw [integral_goodPairCount]
    calc c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (q n : ℝ) ^ 2)
        = c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) * (q n : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hlin_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (q n : ℝ)) atTop atTop := by
    have hleft : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (2 ^ n : ℝ)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
    have hright : Tendsto (fun n : ℕ ↦ ω n * ((2 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))))
        atTop atTop := hp.atTop_mul_atTop₀ (tendsto_two_pow_half_mul_rpow_neg k)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop_crit hleft hright)
    filter_upwards [hpn_eq] with n hpn
    change min _ _ ≤ (2 ^ n : ℝ) * min (1 / 2 : ℝ) (p n : ℝ)
    rcases le_total (1 / 2 : ℝ) (p n : ℝ) with hmin | hmin
    · rw [min_eq_left hmin]; exact (min_le_left _ _).trans_eq (by ring)
    · rw [min_eq_right hmin, hpn]
      refine (min_le_right _ _).trans_eq ?_
      have h2pow : (2 ^ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]; congr 1; ring
      calc
        ω n * ((2 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))
            = ω n * (((2 ^ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * (n : ℝ) ^ (-(k : ℝ))) := by
          rw [h2pow]
        _ = _ := by ring
  have hvar : (fun n ↦ Var[fun x ↦ (X n x : ℝ); μ n]) =o[atTop]
      fun n ↦ (∫ x, (X n x : ℝ) ∂μ n) ^ 2 := by
    let C' : ℝ := 2 * (2 * k + 1 : ℝ) / c_k
    have hmean_pos : ∀ᶠ n in atTop, 0 < ∫ x, (X n x : ℝ) ∂μ n :=
      hmean.eventually (eventually_gt_atTop 0)
    have hbound_tend : Tendsto (fun n : ℕ ↦
        (∫ x, (X n x : ℝ) ∂μ n)⁻¹ + C' / ((2 ^ n : ℝ) * (q n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hmean).add (tendsto_const_nhds.div_atTop hlin_tend)
    have hratio_tend : Tendsto (fun n : ℕ ↦
        Var[fun x ↦ (X n x : ℝ); μ n] / (∫ x, (X n x : ℝ) ∂μ n) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
        (Eventually.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
      filter_upwards [eventually_ge_atTop 1, hω_pos, hmean_pos, hcard_ge, hpn_eq] with
          n hn hωn hm_pos hcard hpn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hq_pos : 0 < (q n : ℝ) := by
        have h2_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
        have hk_pos : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
        have hp_pos : 0 < (p n : ℝ) := by rw [hpn]; positivity
        exact lt_min (by norm_num) hp_pos
      have hvar_le : Var[fun x ↦ (X n x : ℝ); μ n] ≤ (∫ x, (X n x : ℝ) ∂μ n) +
          (∫ x, (X n x : ℝ) ∂μ n) * (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (q n : ℝ) := by
        have hv := variance_goodPairCount_le (k := k) hn (q n)
        rw [integral_goodPairCount]
        exact hv.trans_eq (by ring)
      have hm_ge : c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (q n : ℝ) ^ 2) ≤
          ∫ x, (X n x : ℝ) ∂μ n := by
        rw [integral_goodPairCount]
        exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq' (by ring)
      have hterm2 : (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (q n : ℝ) /
          (∫ x, (X n x : ℝ) ∂μ n) ≤ C' / ((2 ^ n : ℝ) * (q n : ℝ)) := by
        have hden_pos : 0 < c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (q n : ℝ) ^ 2) := by
          positivity
        refine (div_le_div_of_nonneg_left (by positivity) hden_pos hm_ge).trans_eq ?_
        dsimp only [C']; field_simp [hc_k.ne', hn_pos.ne', hq_pos.ne']
      have hstep1 : Var[fun x ↦ (X n x : ℝ); μ n] / (∫ x, (X n x : ℝ) ∂μ n) ^ 2 ≤
          (∫ x, (X n x : ℝ) ∂μ n)⁻¹ +
            (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (q n : ℝ) /
              (∫ x, (X n x : ℝ) ∂μ n) := by
        refine (div_le_div_of_nonneg_right hvar_le (sq_nonneg _)).trans_eq ?_
        field_simp [hm_pos.ne']
      exact hstep1.trans (add_le_add le_rfl hterm2)
    refine Asymptotics.isLittleO_of_tendsto' ?_ hratio_tend
    filter_upwards [hmean_pos] with n hm_pos hsq0
    exact False.elim ((pow_pos hm_pos 2).ne' hsq0)
  have hsec := (second_moment_asymptotic μ X hLp hmean hvar).1
  have hq_tend : Tendsto (fun n ↦ percolationProb n k 2 (q n)) atTop (𝓝 1) := by
    have hcongr : (fun n ↦ percolationProb n k 2 (q n)) =ᶠ[atTop]
        fun n ↦ 1 - (μ n).real {x | X n x = 0} := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hcompl : {x | X n x = 0} = (percolationEvent n k 2)ᶜ := by
        ext x; exact goodPairCount_eq_zero_iff hn hk x
      rw [percolationProb_def, hcompl,
        probReal_compl_eq_one_sub (measurableSet_percolationEvent n k 2)]; ring
    have hlim : Tendsto (fun n ↦ 1 - (μ n).real {x | X n x = 0}) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsec
    exact hlim.congr' hcongr.symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq_tend tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun n ↦
      percolationProb_mono n k 2 (Subtype.coe_le_coe.mp (min_le_right _ _))
  · exact Eventually.of_forall fun n ↦ percolationProb_le_one n k 2 (p n)

/-- Subcritical 0-1 law for 2-neighbor bootstrap percolation on $Q_{n,k}$ ($k \ge 2$):
if `p n / (2^(-n/2) * n^(-k)) → 0`, then `percolationProb n k 2 (p n) → 0`. -/
theorem percolationProb_two_tendsto_zero_of_subcrit {k : ℕ} (hk : 2 ≤ k)
    {p : ℕ → unitInterval}
    (hp : Tendsto (fun n ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ percolationProb n k 2 (p n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ (2 * k + 1 : ℝ) *
      ((p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 * k + 1 : ℝ))).mul (hp.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ percolationProb_nonneg n k 2 (p n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := percolationProb_two_le_card_mul_sq hn hk (p n)
  have hcard : ((goodPairs n k).card : ℝ) ≤
      (2 ^ n : ℝ) * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) := by
    exact_mod_cast card_goodPairs_le (k := k) hn
  refine h1.trans ((mul_le_mul_of_nonneg_right hcard (sq_nonneg (p n : ℝ))).trans_eq ?_)
  have h2_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hk_pos : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hscale_ne : (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) ≠ 0 := by positivity
  have hpn_eq : (p n : ℝ) =
      ((p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))) *
        ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) := (div_mul_cancel₀ _ hscale_ne).symm
  nth_rw 1 [hpn_eq]
  calc
    (2 ^ n : ℝ) * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) *
        (((p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))) *
          ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))) ^ 2
        = (2 * k + 1 : ℝ) *
            ((p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))) ^ 2 *
            ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2) *
            ((n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2) := by ring
    _ = _ := by rw [rpow_neg_half_mul_two_pow, rpow_neg_k_sq_mul_pow hn, mul_one, mul_one]

/-- Full threshold characterization for 2-neighbor bootstrap percolation on $Q_{n,k}$
(`\label{thm:r=2}`, `k ≥ 2`): supercritical limit `1`, subcritical limit `0`, critical-window
limit `1 - exp (-c ^ 2 / (2 * (2 * k)!))`, and Poisson convergence of the close-pair count
`goodPairCount n k` with mean `c ^ 2 / (2 * (2 * k)!)`. -/
theorem thm_r_eq_2 {k : ℕ} (hk : 2 ≤ k) :
    (∀ {p : ℕ → unitInterval},
      Tendsto (fun n ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))))
        atTop atTop →
      Tendsto (fun n ↦ percolationProb n k 2 (p n)) atTop (𝓝 1)) ∧
    (∀ {p : ℕ → unitInterval},
      Tendsto (fun n ↦ (p n : ℝ) / ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))))
        atTop (𝓝 0) →
      Tendsto (fun n ↦ percolationProb n k 2 (p n)) atTop (𝓝 0)) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {p : ℕ → unitInterval},
      (∀ᶠ n in atTop,
        (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) →
      Tendsto (fun n ↦ percolationProb n k 2 (p n)) atTop
        (𝓝 (1 - Real.exp (-(c ^ 2 / (2 * ((2 * k).factorial : ℝ))))))) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {p : ℕ → unitInterval},
      (∀ᶠ n in atTop,
        (p n : ℝ) = c * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) →
      let lam : ℝ≥0 := ⟨c ^ 2 / (2 * ((2 * k).factorial : ℝ)), by positivity⟩
      (∀ j : ℕ, Tendsto (fun n ↦ (bernoulliHomMeasure (Fin n → Bool) (p n)).real
          {ω | goodPairCount n k ω = j}) atTop
        (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)))) ∧
      TendstoInDistribution (fun n ω ↦ goodPairCount n k ω) atTop id
        (fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p n)) (poissonMeasure lam)) :=
  ⟨fun {_} hp ↦ percolationProb_two_tendsto_one_of_supercrit hk hp,
   fun {_} hp ↦ percolationProb_two_tendsto_zero_of_subcrit hk hp,
   fun {_} hc {_} hp ↦ lemma_percolationProb_two_crit hk hc hp,
   fun {_} hc {_} hp ↦ lemma_goodPairCount_poisson hk hc hp⟩

end Papers.arxiv_2412_20982
