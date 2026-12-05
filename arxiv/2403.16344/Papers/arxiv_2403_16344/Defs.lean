module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Ali Khan, Raviraj Adve, "Percentile
   Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate
   Maximization (and Everything in Between)", arXiv:2403.16344 (v1),
   https://arxiv.org/abs/2403.16344v1, DOI: https://doi.org/10.1109/TSP.2024.3372250. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Optimization.Convex.FairAggregation.Owa
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-Percentile Definitions and Wireless Rate Optimization Carriers

Formalizes Section II-A of `arXiv:2403.16344v1` (percentile number $K_q$,
sum-greatest-$q^{\mathrm{th}}$-percentile utility $F_{K_q}$,
sum-least-$q^{\mathrm{th}}$-percentile utility $f_{K_q}$, Hamming-weight binary weight
representations, and variational subset-sum identities) together with the canonical parallel
Gaussian and multiuser interference channel rate and constraint carriers of Sections III and IV.

## Main declarations

- **Percentile number and sum-percentile utilities**:
  `Papers.arxiv_2403_16344.percentileNum`, `Papers.arxiv_2403_16344.sgqp`,
  `Papers.arxiv_2403_16344.slqp`, `Papers.arxiv_2403_16344.binaryWeightSet`,
  `Papers.arxiv_2403_16344.binaryWeightFinset`,
  `Papers.arxiv_2403_16344.sgqp_eq_sup'_binaryWeightFinset`,
  `Papers.arxiv_2403_16344.slqp_eq_inf'_binaryWeightFinset`,
  `Papers.arxiv_2403_16344.slqp_eq_sum_sub_sgqp`.
- **Wireless channel and problem carriers**:
  `Papers.arxiv_2403_16344.parallelRate`, `Papers.arxiv_2403_16344.parallelFeasibleSet`,
  `Papers.arxiv_2403_16344.parallelSLqPObj`, `Papers.arxiv_2403_16344.parallelLqPObj`,
  `Papers.arxiv_2403_16344.signalPower`, `Papers.arxiv_2403_16344.interfNoisePower`,
  `Papers.arxiv_2403_16344.interfRate`, `Papers.arxiv_2403_16344.shortTermFeasibleSet`,
  `Papers.arxiv_2403_16344.shortTermSLqPObj`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2403.16344v1`, Section II-A, lines
  238–276, plus problem carriers in Sections III–IV): `\label{SGqP_definition}`, and
  `\label{B_value}`.

## Formalization Notes

None in Section II-A.
-/

public section

namespace Papers.arxiv_2403_16344

open PaperLib
open TauCeti

/-! ### 1. Percentile Number $K_q$ -/

/-- The percentile number $K_q = \min \{ k \in \mathbb{Z}_{++} \mid 100 k / K \ge q \}$ associated
with $K$ users and percentile level $q$. -/
noncomputable def percentileNum (K : ℕ) (q : ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ q ≤ 100 * (k : ℝ) / (K : ℝ)}

lemma percentileNum_def (K : ℕ) (q : ℝ) :
    percentileNum K q = sInf {k : ℕ | 1 ≤ k ∧ q ≤ 100 * (k : ℝ) / (K : ℝ)} := by rfl

private lemma mem_percentileSet_self {K : ℕ} {q : ℝ} (hK : 0 < K) (hq : q ≤ 100) :
    K ∈ {k : ℕ | 1 ≤ k ∧ q ≤ 100 * (k : ℝ) / (K : ℝ)} := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  refine ⟨hK, ?_⟩
  rw [mul_div_assoc, div_self hK_ne, mul_one]
  exact hq

/-- For $K \ge 1$ and $q \le 100$, `percentileNum K q` is a positive integer satisfying
$q \le 100 K_q / K$. -/
theorem percentileNum_spec {K : ℕ} {q : ℝ} (hK : 0 < K) (hq : q ≤ 100) :
    1 ≤ percentileNum K q ∧ q ≤ 100 * (percentileNum K q : ℝ) / (K : ℝ) :=
  Nat.sInf_mem ⟨K, mem_percentileSet_self hK hq⟩

theorem one_le_percentileNum {K : ℕ} {q : ℝ} (hK : 0 < K) (hq : q ≤ 100) :
    1 ≤ percentileNum K q :=
  (percentileNum_spec hK hq).1

theorem percentileNum_le {K : ℕ} {q : ℝ} (hK : 0 < K) (hq : q ≤ 100) :
    percentileNum K q ≤ K :=
  Nat.sInf_le (mem_percentileSet_self hK hq)

theorem percentileNum_le_of_le {K k : ℕ} {q : ℝ} (hk : 1 ≤ k)
    (hkq : q ≤ 100 * (k : ℝ) / (K : ℝ)) : percentileNum K q ≤ k :=
  Nat.sInf_le ⟨hk, hkq⟩

theorem lt_q_of_lt_percentileNum {K k : ℕ} {q : ℝ} (hk : 1 ≤ k) (hlt : k < percentileNum K q) :
    100 * (k : ℝ) / (K : ℝ) < q := by
  by_contra hge
  push Not at hge
  exact not_le_of_gt hlt (percentileNum_le_of_le hk hge)

theorem percentileNum_mono_right {K : ℕ} {q₁ q₂ : ℝ} (hK : 0 < K) (hq₂ : q₂ ≤ 100)
    (hq : q₁ ≤ q₂) : percentileNum K q₁ ≤ percentileNum K q₂ := by
  obtain ⟨h1, hge⟩ := percentileNum_spec hK hq₂
  exact percentileNum_le_of_le h1 (hq.trans hge)

@[simp]
theorem percentileNum_hundred {K : ℕ} (hK : 0 < K) : percentileNum K 100 = K := by
  refine le_antisymm (percentileNum_le hK le_rfl) ?_
  obtain ⟨_, hge⟩ := percentileNum_spec hK le_rfl
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ hK_pos] at hge
  have hcast : (K : ℝ) ≤ (percentileNum K 100 : ℝ) := by linarith
  exact_mod_cast hcast

@[simp]
theorem percentileNum_hundred_div {K : ℕ} (hK : 0 < K) :
    percentileNum K (100 / (K : ℝ)) = 1 := by
  refine le_antisymm ?_ (one_le_percentileNum hK ?_)
  · refine percentileNum_le_of_le le_rfl ?_
    simp
  · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact div_le_self (by norm_num) hK1

/-- Every target cardinality $n \ge 1$ is realized as `percentileNum K q` for
$K = \lfloor 100 n / q \rfloor_+$ whenever $q \in (0, 100]$. -/
theorem percentileNum_floor_witness {n : ℕ} {q : ℝ} (hn : 1 ≤ n) (hq0 : 0 < q) (hq100 : q ≤ 100) :
    n ≤ ⌊100 * (n : ℝ) / q⌋₊ ∧ percentileNum ⌊100 * (n : ℝ) / q⌋₊ q = n := by
  set K := ⌊100 * (n : ℝ) / q⌋₊
  have hn_le_div : (n : ℝ) ≤ 100 * (n : ℝ) / q := by
    rw [le_div_iff₀ hq0]
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hnK : n ≤ K := Nat.le_floor hn_le_div
  have hK_pos : 0 < K := lt_of_lt_of_le hn hnK
  have hK_pos_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hK_le : (K : ℝ) ≤ 100 * (n : ℝ) / q := Nat.floor_le (by positivity)
  have hq_le_n : q ≤ 100 * (n : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK_pos_real]
    have hmul := (le_div_iff₀ hq0).mp hK_le
    linarith
  refine ⟨hnK, le_antisymm (percentileNum_le_of_le hn hq_le_n) ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨_, hge⟩ := percentileNum_spec hK_pos hq100
  have hle_pred : percentileNum K q ≤ n - 1 := by omega
  have hK_gt : 100 * (n : ℝ) / q - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hpred_cast : (percentileNum K q : ℝ) ≤ (n : ℝ) - 1 := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
    rw [← hsub]
    exact_mod_cast hle_pred
  have hmul_ge : q * (K : ℝ) ≤ 100 * (percentileNum K q : ℝ) := (le_div_iff₀ hK_pos_real).mp hge
  have hmul_gt : 100 * (n : ℝ) - q < q * (K : ℝ) := by
    have h := mul_lt_mul_of_pos_left hK_gt hq0
    have hq_ne : q ≠ 0 := hq0.ne'
    have hsimp : q * (100 * (n : ℝ) / q - 1) = 100 * (n : ℝ) - q := by
      field_simp [hq_ne]
    linarith
  linarith

/-! ### 2. Sum-Percentile Utility Functions (`sgqp` and `slqp`) -/

/-- Sum-greatest-percentile (SGqP) utility $F_m(x) = \sum_{i=1}^m x_i^\downarrow$, summing the $m$
largest coordinates of $x \in \mathbb{R}^K$. -/
noncomputable def sgqp {K : ℕ} (m : ℕ) (x : Fin K → ℝ) : ℝ :=
  prefixSum m (decSort x)

/-- Sum-least-percentile (SLqP) utility $f_m(x) = \sum_{i=1}^m x_i^\uparrow$, summing the $m$
smallest coordinates of $x \in \mathbb{R}^K$. -/
noncomputable def slqp {K : ℕ} (m : ℕ) (x : Fin K → ℝ) : ℝ :=
  prefixSum m (incSort x)

lemma sgqp_def {K : ℕ} (m : ℕ) (x : Fin K → ℝ) : sgqp m x = prefixSum m (decSort x) := by rfl

lemma slqp_def {K : ℕ} (m : ℕ) (x : Fin K → ℝ) : slqp m x = prefixSum m (incSort x) := by rfl

@[simp]
theorem sgqp_zero {K : ℕ} (x : Fin K → ℝ) : sgqp 0 x = 0 := by
  simp [sgqp_def]

@[simp]
theorem slqp_zero {K : ℕ} (x : Fin K → ℝ) : slqp 0 x = 0 := by
  simp [slqp_def]

@[simp]
theorem sgqp_comp_perm {K : ℕ} (m : ℕ) (x : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    sgqp m (x ∘ σ) = sgqp m x := by
  simp [sgqp_def, decSort_comp_perm]

@[simp]
theorem slqp_comp_perm {K : ℕ} (m : ℕ) (x : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    slqp m (x ∘ σ) = slqp m x := by
  simp [slqp_def, incSort_comp_perm]

/-- Bridge between `slqp` and the canonical ordered weighted averaging operator
`Optimization.owaOp` with `Optimization.kAvgOwaWeights`. -/
theorem slqp_eq_mul_owaOp_kAvgOwaWeights {K m : ℕ} (hm : 1 ≤ m) (x : Fin K → ℝ) :
    slqp m x = (m : ℝ) * Optimization.owaOp (Optimization.kAvgOwaWeights K m) x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Optimization.owaOp_kAvgOwaWeights, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, slqp_def,
    prefixSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [incSort_def, Optimization.sortedVec_def]

/-- Binary indicator vector of a subset $S \subseteq \mathrm{Fin}\,K$. -/
def subsetIndicator {K : ℕ} (S : Finset (Fin K)) (i : Fin K) : ℝ :=
  if i ∈ S then 1 else 0

lemma subsetIndicator_def {K : ℕ} (S : Finset (Fin K)) :
    subsetIndicator S = fun i ↦ if i ∈ S then (1 : ℝ) else 0 := by rfl

@[simp]
theorem subsetIndicator_apply {K : ℕ} (S : Finset (Fin K)) (i : Fin K) :
    subsetIndicator S i = if i ∈ S then 1 else 0 := by rfl

theorem sum_subsetIndicator_mul {K : ℕ} (S : Finset (Fin K)) (x : Fin K → ℝ) :
    ∑ i, subsetIndicator S i * x i = ∑ i ∈ S, x i := by
  simp [subsetIndicator_apply]

/-- The set $\mathcal{A}_m = \{ a \in \{0, 1\}^K \mid \mathbf{1}^T a = m \}$ of binary vectors of
length $K$ and Hamming weight $m$. -/
def binaryWeightSet (K m : ℕ) : Set (Fin K → ℝ) :=
  {a : Fin K → ℝ | (∀ i, a i = 0 ∨ a i = 1) ∧ ∑ i, a i = (m : ℝ)}

lemma binaryWeightSet_def (K m : ℕ) :
    binaryWeightSet K m =
      {a : Fin K → ℝ | (∀ i, a i = 0 ∨ a i = 1) ∧ ∑ i, a i = (m : ℝ)} := by rfl

@[simp]
theorem mem_binaryWeightSet_iff {K m : ℕ} {a : Fin K → ℝ} :
    a ∈ binaryWeightSet K m ↔ (∀ i, a i = 0 ∨ a i = 1) ∧ ∑ i, a i = (m : ℝ) := by rfl

/-- Finite enumeration of $\mathcal{A}_m$ as the image of `powersetCard m univ` under
`subsetIndicator`. -/
noncomputable def binaryWeightFinset (K m : ℕ) : Finset (Fin K → ℝ) :=
  by classical exact (Finset.univ.powersetCard m).image subsetIndicator

lemma binaryWeightFinset_def (K m : ℕ) :
    binaryWeightFinset K m =
      (by classical exact (Finset.univ.powersetCard m).image subsetIndicator) := by rfl

/-- `binaryWeightFinset K m` has cardinality $\binom{K}{m}$ (`Nat.choose K m`). -/
theorem card_binaryWeightFinset (K m : ℕ) :
    (binaryWeightFinset K m).card = K.choose m := by
  classical
  rw [binaryWeightFinset_def, Finset.card_image_of_injective]
  · simp [Finset.card_powersetCard]
  · intro S₁ S₂ h
    ext i
    have hi := congrFun h i
    simp only [subsetIndicator_apply] at hi
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

/-- Coercion of `binaryWeightFinset K m` equals `binaryWeightSet K m`. -/
theorem coe_binaryWeightFinset (K m : ℕ) :
    (binaryWeightFinset K m : Set (Fin K → ℝ)) = binaryWeightSet K m := by
  classical
  ext a
  simp only [binaryWeightFinset_def, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, mem_binaryWeightSet_iff]
  constructor
  · rintro ⟨S, rfl, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ S <;> simp [subsetIndicator_apply, hi]
    · have hs := sum_subsetIndicator_mul S (fun _ ↦ (1 : ℝ))
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hs
      exact hs
  · rintro ⟨h01, hsum⟩
    let S : Finset (Fin K) := Finset.univ.filter fun i ↦ a i = 1
    have ha_eq : subsetIndicator S = a := by
      ext i
      rcases h01 i with h0 | h1
      · simp [S, subsetIndicator_apply, h0]
      · simp [S, subsetIndicator_apply, h1]
    refine ⟨S, ?_, ha_eq⟩
    have hsum' : (S.card : ℝ) = (m : ℝ) := by
      have hs := sum_subsetIndicator_mul S (fun _ ↦ (1 : ℝ))
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hs
      rw [← hs, ha_eq, hsum]
    exact_mod_cast hsum'

theorem binaryWeightFinset_nonempty {K m : ℕ} (hm : m ≤ K) :
    (binaryWeightFinset K m).Nonempty := by
  have hpos : 0 < K.choose m := Nat.choose_pos hm
  rw [← card_binaryWeightFinset K m] at hpos
  exact Finset.card_pos.mp hpos

/-! ### 3. Variational Characterizations and Complement Identity -/

theorem sum_subset_le_sgqp {K : ℕ} (x : Fin K → ℝ) (S : Finset (Fin K)) :
    ∑ i ∈ S, x i ≤ sgqp S.card x :=
  sum_le_prefixSum_decSort x S

theorem slqp_le_sum_subset {K : ℕ} (x : Fin K → ℝ) (S : Finset (Fin K)) :
    slqp S.card x ≤ ∑ i ∈ S, x i :=
  prefixSum_incSort_le_sum x S

private lemma card_filter_lt_eq {K m : ℕ} (hm : m ≤ K) :
    (Finset.univ.filter fun i : Fin K ↦ i.val < m).card = m := by
  have hbij : (Finset.univ.filter fun i : Fin K ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

theorem exists_subset_sum_eq_sgqp {K m : ℕ} (hm : m ≤ K) (x : Fin K → ℝ) :
    ∃ S : Finset (Fin K), S.card = m ∧ ∑ i ∈ S, x i = sgqp m x := by
  let A : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ i.val < m
  refine ⟨A.map (Tuple.sortDesc x).toEmbedding,
    by rw [Finset.card_map, card_filter_lt_eq hm], ?_⟩
  rw [sgqp_def, prefixSum_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [decSort_eq_comp_sortDesc]; rfl

theorem exists_subset_sum_eq_slqp {K m : ℕ} (hm : m ≤ K) (x : Fin K → ℝ) :
    ∃ S : Finset (Fin K), S.card = m ∧ ∑ i ∈ S, x i = slqp m x := by
  let A : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ i.val < m
  refine ⟨A.map (Tuple.sort x).toEmbedding,
    by rw [Finset.card_map, card_filter_lt_eq hm], ?_⟩
  rw [slqp_def, prefixSum_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [incSort_def]; rfl

/-- Pointwise-maximum representation of SGqP over binary vectors of Hamming weight $m$
(`bare_jrnl.tex`, Eq. `\label{SGqP_pointwise_maximum}`). -/
theorem sgqp_eq_sup'_binaryWeightFinset {K m : ℕ} (hm : m ≤ K) (x : Fin K → ℝ) :
    sgqp m x =
      (binaryWeightFinset K m).sup' (binaryWeightFinset_nonempty hm) (fun a ↦ ∑ i, a i * x i) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_sgqp hm x
    have hmem : subsetIndicator S ∈ binaryWeightFinset K m := by
      rw [← Finset.mem_coe, coe_binaryWeightFinset]
      have hs := sum_subsetIndicator_mul S (fun _ ↦ (1 : ℝ))
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul, hScard] at hs
      exact ⟨fun i ↦ by by_cases hi : i ∈ S <;> simp [subsetIndicator_apply, hi], hs⟩
    rw [← hSsum, ← sum_subsetIndicator_mul S x]
    exact Finset.le_sup' (fun a : Fin K → ℝ ↦ ∑ i, a i * x i) hmem
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    have ha' : a ∈ (Finset.univ.powersetCard m).image subsetIndicator := by
      simpa [binaryWeightFinset_def] using ha
    rcases Finset.mem_image.mp ha' with ⟨S, hS, rfl⟩
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    rw [sum_subsetIndicator_mul, ← hScard]
    exact sum_subset_le_sgqp x S

/-- Pointwise-minimum representation of SLqP over binary vectors of Hamming weight $m$. -/
theorem slqp_eq_inf'_binaryWeightFinset {K m : ℕ} (hm : m ≤ K) (x : Fin K → ℝ) :
    slqp m x =
      (binaryWeightFinset K m).inf' (binaryWeightFinset_nonempty hm) (fun a ↦ ∑ i, a i * x i) := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun a ha ↦ ?_
    have ha' : a ∈ (Finset.univ.powersetCard m).image subsetIndicator := by
      simpa [binaryWeightFinset_def] using ha
    rcases Finset.mem_image.mp ha' with ⟨S, hS, rfl⟩
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    rw [sum_subsetIndicator_mul, ← hScard]
    exact slqp_le_sum_subset x S
  · obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_slqp hm x
    have hmem : subsetIndicator S ∈ binaryWeightFinset K m := by
      rw [← Finset.mem_coe, coe_binaryWeightFinset]
      have hs := sum_subsetIndicator_mul S (fun _ ↦ (1 : ℝ))
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul, hScard] at hs
      exact ⟨fun i ↦ by by_cases hi : i ∈ S <;> simp [subsetIndicator_apply, hi], hs⟩
    rw [← hSsum, ← sum_subsetIndicator_mul S x]
    exact Finset.inf'_le (fun a : Fin K → ℝ ↦ ∑ i, a i * x i) hmem

/-- Complement decomposition $f_m(x) = \mathbf{1}^T x - F_{K - m}(x)$ (`bare_jrnl.tex`, Eq. (5)). -/
theorem slqp_eq_sum_sub_sgqp {K m : ℕ} (hm : m ≤ K) (x : Fin K → ℝ) :
    slqp m x = (∑ i, x i) - sgqp (K - m) x := by
  have hpart := prefixSum_decSort_add_prefixSum_incSort (k := K - m) (by omega) x
  have hsub : K - (K - m) = m := by omega
  rw [hsub] at hpart
  rw [slqp_def, sgqp_def]
  linarith

/-- Consecutive SLqP difference equals the $m^{\mathrm{th}}$ smallest coordinate
(`bare_jrnl.tex`, line 450). -/
theorem slqp_sub_slqp_pred_eq_incSort {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) (x : Fin K → ℝ) :
    slqp m x - slqp (m - 1) x = incSort x ⟨m - 1, by omega⟩ := by
  have hsucc : m - 1 + 1 = m := by omega
  have h := prefixSum_succ (k := m - 1) (by omega) (incSort x)
  rw [hsucc] at h
  rw [slqp_def, slqp_def, h]
  ring

/-! ### 4. Parallel Gaussian and Interference Channel Carriers (Sections III & IV) -/

/-- Achievable rate $r_k(p) = \log(1 + p_k / z_k)$ on a parallel Gaussian channel with unity gains
(`bare_jrnl.tex`, Eq. `\label{interference_free_rates}`). -/
noncomputable def parallelRate {K : ℕ} (z p : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.log (1 + p k / z k)

lemma parallelRate_def {K : ℕ} (z p : Fin K → ℝ) :
    parallelRate z p = fun k ↦ Real.log (1 + p k / z k) := by rfl

@[simp]
theorem parallelRate_apply {K : ℕ} (z p : Fin K → ℝ) (k : Fin K) :
    parallelRate z p k = Real.log (1 + p k / z k) := by rfl

theorem parallelRate_zero_power {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    parallelRate z 0 k = 0 := by
  simp [parallelRate_apply]

theorem parallelRate_nonneg {K : ℕ} {z p : Fin K → ℝ} {k : Fin K} (hz : 0 < z k) (hp : 0 ≤ p k) :
    0 ≤ parallelRate z p k :=
  Real.log_nonneg (by linarith [div_nonneg hp hz.le])

/-- Total-power feasible simplex
$\mathcal{P} = \{ p \in \mathbb{R}_+^K \mid \sum_k p_k \le P_{\max} \}$ for the parallel Gaussian
channel problem (`bare_jrnl.tex`). -/
def parallelFeasibleSet (K : ℕ) (Pmax : ℝ) : Set (Fin K → ℝ) :=
  {p : Fin K → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k ≤ Pmax}

lemma parallelFeasibleSet_def (K : ℕ) (Pmax : ℝ) :
    parallelFeasibleSet K Pmax = {p : Fin K → ℝ | (∀ k, 0 ≤ p k) ∧ ∑ k, p k ≤ Pmax} := by rfl

@[simp]
theorem mem_parallelFeasibleSet_iff {K : ℕ} {Pmax : ℝ} {p : Fin K → ℝ} :
    p ∈ parallelFeasibleSet K Pmax ↔ (∀ k, 0 ≤ p k) ∧ ∑ k, p k ≤ Pmax := by rfl

/-- Objective $f_m(r_1(p), \ldots, r_K(p))$ of the parallel Gaussian SLqP rate maximization problem
(`bare_jrnl.tex`). -/
noncomputable def parallelSLqPObj {K : ℕ} (m : ℕ) (z p : Fin K → ℝ) : ℝ :=
  slqp m (parallelRate z p)

lemma parallelSLqPObj_def {K : ℕ} (m : ℕ) (z p : Fin K → ℝ) :
    parallelSLqPObj m z p = slqp m (parallelRate z p) := by rfl

/-- Objective $f_m(r(p)) - f_{m-1}(r(p))$ of the least-$q^{\mathrm{th}}$-percentile (LqP) rate
maximization problem (`bare_jrnl.tex`). -/
noncomputable def parallelLqPObj {K : ℕ} (m : ℕ) (z p : Fin K → ℝ) : ℝ :=
  slqp m (parallelRate z p) - slqp (m - 1) (parallelRate z p)

lemma parallelLqPObj_def {K : ℕ} (m : ℕ) (z p : Fin K → ℝ) :
    parallelLqPObj m z p = slqp m (parallelRate z p) - slqp (m - 1) (parallelRate z p) := by rfl

/-- Desired signal power $A_k(p) = p_k |h_{k \to k}|^2$ at user $k$ in a multiuser interference
network (`bare_jrnl.tex`, Eq. `\label{A_value}`). -/
noncomputable def signalPower {K : ℕ} (h : Fin K → Fin K → ℂ) (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  p k * ‖h k k‖ ^ 2

lemma signalPower_def {K : ℕ} (h : Fin K → Fin K → ℂ) (p : Fin K → ℝ) :
    signalPower h p = fun k ↦ p k * ‖h k k‖ ^ 2 := by rfl

@[simp]
theorem signalPower_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (p : Fin K → ℝ) (k : Fin K) :
    signalPower h p k = p k * ‖h k k‖ ^ 2 := by rfl

theorem signalPower_nonneg {K : ℕ} (h : Fin K → Fin K → ℂ) {p : Fin K → ℝ} {k : Fin K}
    (hp : 0 ≤ p k) : 0 ≤ signalPower h p k :=
  mul_nonneg hp (sq_nonneg _)

/-- Interference-plus-noise power $B_k(p) = \sum_{j \ne k} p_j |h_{j \to k}|^2 + \sigma^2$ at user
$k$ (`bare_jrnl.tex`, Eq. `\label{B_value}`). -/
noncomputable def interfNoisePower {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, p j * ‖h j k‖ ^ 2) + σSq

lemma interfNoisePower_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) :
    interfNoisePower h σSq p =
      fun k ↦ (∑ j ∈ Finset.univ.erase k, p j * ‖h j k‖ ^ 2) + σSq := by rfl

@[simp]
theorem interfNoisePower_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ)
    (k : Fin K) :
    interfNoisePower h σSq p k = (∑ j ∈ Finset.univ.erase k, p j * ‖h j k‖ ^ 2) + σSq := by rfl

theorem le_interfNoisePower {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) {p : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) : σSq ≤ interfNoisePower h σSq p k := by
  rw [interfNoisePower_apply]
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, p j * ‖h j k‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sq_nonneg _)
  linarith

theorem interfNoisePower_pos {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    0 < interfNoisePower h σSq p k :=
  lt_of_lt_of_le hσ (le_interfNoisePower h σSq hp k)

/-- Achievable rate $r_k(p) = \log(1 + A_k(p) / B_k(p))$ in an interference-limited multiuser
network (`bare_jrnl.tex`, Eq. `\label{rates_expression}`). -/
noncomputable def interfRate {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ)
    (k : Fin K) : ℝ :=
  Real.log (1 + signalPower h p k / interfNoisePower h σSq p k)

lemma interfRate_def {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) :
    interfRate h σSq p =
      fun k ↦ Real.log (1 + signalPower h p k / interfNoisePower h σSq p k) := by rfl

@[simp]
theorem interfRate_apply {K : ℕ} (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) (k : Fin K) :
    interfRate h σSq p k = Real.log (1 + signalPower h p k / interfNoisePower h σSq p k) := by rfl

theorem interfRate_nonneg {K : ℕ} (h : Fin K → Fin K → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    0 ≤ interfRate h σSq p k := by
  have hA := signalPower_nonneg h (hp k)
  have hB := interfNoisePower_pos h hσ hp k
  exact Real.log_nonneg (by linarith [div_nonneg hA hB.le])

/-- Per-user transmit power box $\mathcal{P} = [0, P_{\max}]^K$ for short-term SLqP rate
maximization (`bare_jrnl.tex`, Eq. `\label{SPR_constraint_shortterm}`). -/
def shortTermFeasibleSet (K : ℕ) (Pmax : ℝ) : Set (Fin K → ℝ) :=
  {p : Fin K → ℝ | ∀ k, 0 ≤ p k ∧ p k ≤ Pmax}

lemma shortTermFeasibleSet_def (K : ℕ) (Pmax : ℝ) :
    shortTermFeasibleSet K Pmax = {p : Fin K → ℝ | ∀ k, 0 ≤ p k ∧ p k ≤ Pmax} := by rfl

@[simp]
theorem mem_shortTermFeasibleSet_iff {K : ℕ} {Pmax : ℝ} {p : Fin K → ℝ} :
    p ∈ shortTermFeasibleSet K Pmax ↔ ∀ k, 0 ≤ p k ∧ p k ≤ Pmax := by rfl

theorem shortTermFeasibleSet_eq_pi_Icc (K : ℕ) (Pmax : ℝ) :
    shortTermFeasibleSet K Pmax = Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) Pmax := by
  ext p
  simp [shortTermFeasibleSet_def, Set.mem_Icc, Pi.le_def, forall_and]

theorem convex_shortTermFeasibleSet (K : ℕ) (Pmax : ℝ) :
    Convex ℝ (shortTermFeasibleSet K Pmax) := by
  rw [shortTermFeasibleSet_eq_pi_Icc]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) Pmax

theorem isClosed_shortTermFeasibleSet (K : ℕ) (Pmax : ℝ) :
    IsClosed (shortTermFeasibleSet K Pmax) := by
  rw [shortTermFeasibleSet_eq_pi_Icc]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem isCompact_shortTermFeasibleSet (K : ℕ) (Pmax : ℝ) :
    IsCompact (shortTermFeasibleSet K Pmax) := by
  rw [shortTermFeasibleSet_eq_pi_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem nonempty_shortTermFeasibleSet (K : ℕ) {Pmax : ℝ} (hP : 0 ≤ Pmax) :
    (shortTermFeasibleSet K Pmax).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hP⟩⟩

/-- Short-term interference-limited SLqP rate objective $f_m(r_1(p), \ldots, r_K(p))$
(`bare_jrnl.tex`, Eq. `\label{SPR_obj_shortterm}`). -/
noncomputable def shortTermSLqPObj {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (p : Fin K → ℝ) : ℝ :=
  slqp m (interfRate h σSq p)

lemma shortTermSLqPObj_def {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ) (p : Fin K → ℝ) :
    shortTermSLqPObj m h σSq p = slqp m (interfRate h σSq p) := by rfl

@[simp]
theorem shortTermSLqPObj_apply {K : ℕ} (m : ℕ) (h : Fin K → Fin K → ℂ) (σSq : ℝ)
    (p : Fin K → ℝ) : shortTermSLqPObj m h σSq p = slqp m (interfRate h σSq p) := by rfl

end Papers.arxiv_2403_16344
