module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Uddalok Sarkar, Divesh Aggarwal,
   Sourav Chakraborty, Kuldeep S. Meel, Maciej Obremski, "Engineering an Efficient Approximate
   DNF-Counter", arXiv:2407.19946, https://arxiv.org/abs/2407.19946. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19946.LazySampling
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2407_19946.PoissonProcesses
import Papers.arxiv_2407_19946.PoissonTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.CountableSum
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Independence.InfinitePi

/-!
# The `pepin` Algorithm and Coupled Poisson-Grid Process

Formalization of Algorithm 5 (`pepin`, `algo:afinal`, `main.tex:332-373`), the coupled Poisson
multiset array `X_j^{(i)}` (`main.tex:483-495`), and Observation 1 (`main.tex:490-492`) from
`arXiv:2407.19946` ("Engineering an Efficient Approximate DNF-Counter").

We construct the canonical probability space `PepinSpace n m` carrying independent infinite
Poisson splitting chains `(D_k^{(r, s)})_{k ≥ 0}` with `D_k^{(r, s)} ~ Poisson(2^k₀ / 2^(k + 1))`.
Setting `M_j^{(r, s)} = ∑' k, D_{j + k}^{(r, s)}` realizes:
1. Marginal law `M_j^{(r, s)} ~ Poisson(2^k₀ / 2^j)` (via
   `TauCeti.Probability.Distributions.Poisson.CountableSum`);
2. Exact binomial-thinning transition `(M_j, M_{j + 1})` matching the Decrease-`p` move
   (`main.tex:485`);
3. Exact Next-set move (`main.tex:486`) by retaining each assignment `s ∈ S_i` from its last
   covering cube `r_i(s)`;
4. Almost-sure finite termination of the threshold loop (`main.tex:362-365`) and concrete
   operation-count accounting.

## Main definitions

* `Papers.arxiv_2407_19946.pepinThresh`: threshold `Thresh` from Line 1 of Algorithm 5
  (`main.tex:339`).
* `Papers.arxiv_2407_19946.PepinSpace`, `Papers.arxiv_2407_19946.pepinMeasure`: canonical
  coupled probability space for `pepin` with initial rate `2 ^ k₀`.
* `Papers.arxiv_2407_19946.gridMult`, `Papers.arxiv_2407_19946.gridMultiset`,
  `Papers.arxiv_2407_19946.gridCard`: the coupled random multiset array `X_j^{(i)}`
  (`main.tex:483-495`).
* `Papers.arxiv_2407_19946.pepinLevel`, `Papers.arxiv_2407_19946.pepinOutput`: executed
  halving level `J_i` and output estimator `|X| / p` of Algorithm 5 (`main.tex:332-373`).

## Main results

* `Papers.arxiv_2407_19946.ae_goodEvent`: almost-sure finite support of all splitting chains.
* `Papers.arxiv_2407_19946.gridMult_iIndepFun`, `Papers.arxiv_2407_19946.gridMult_hasLaw`,
  `Papers.arxiv_2407_19946.gridCard_hasLaw`: Observation 1 (`main.tex:490-492`) and Poisson size
  law (`main.tex:509`).
* `Papers.arxiv_2407_19946.gridMultiset_nextSet`: exact Next-set move (`main.tex:486`).
* `Papers.arxiv_2407_19946.pepinLevel_ge_subset_iUnion`: threshold-crossing reduction
  (`main.tex:519`).
-/

public section

namespace Papers.arxiv_2407_19946

open Cslib.Logic.PL MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology

/-! ### Threshold parameter (`main.tex:339`) -/

/-- Threshold parameter `Thresh` from Line 1 of Algorithm 5 (`main.tex:339`):
`max (12 * ln (24 / δ) / ε ^ 2) (6 * (ln (6 / δ) + ln m))`. -/
noncomputable def pepinThresh (ε δ : ℝ) (m : ℕ) : ℝ :=
  max (12 * Real.log (24 / δ) / ε ^ 2) (6 * (Real.log (6 / δ) + Real.log (m : ℝ)))

/-- Left branch lower bound on `pepinThresh`. -/
theorem pepinThresh_ge_left (ε δ : ℝ) (m : ℕ) :
    12 * Real.log (24 / δ) / ε ^ 2 ≤ pepinThresh ε δ m :=
  le_max_left _ _

/-- Right branch lower bound on `pepinThresh`. -/
theorem pepinThresh_ge_right (ε δ : ℝ) (m : ℕ) :
    6 * (Real.log (6 / δ) + Real.log (m : ℝ)) ≤ pepinThresh ε δ m :=
  le_max_right _ _

/-- Upper bound criterion for `pepinThresh`. -/
theorem pepinThresh_le {ε δ B : ℝ} {m : ℕ}
    (hL : 12 * Real.log (24 / δ) / ε ^ 2 ≤ B)
    (hR : 6 * (Real.log (6 / δ) + Real.log (m : ℝ)) ≤ B) :
    pepinThresh ε δ m ≤ B :=
  max_le hL hR

/-- Strict upper bound criterion for `pepinThresh`. -/
theorem pepinThresh_lt {ε δ B : ℝ} {m : ℕ}
    (hL : 12 * Real.log (24 / δ) / ε ^ 2 < B)
    (hR : 6 * (Real.log (6 / δ) + Real.log (m : ℝ)) < B) :
    pepinThresh ε δ m < B :=
  max_lt hL hR

/-- For `ε ∈ (0, 1]` and `δ ∈ (0, 1)`, `pepinThresh ε δ m > 36`. -/
theorem pepinThresh_gt_36 {ε δ : ℝ} {m : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 36 < pepinThresh ε δ m := by
  have h24 : Real.exp 3 < 24 / δ := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : Real.exp 3 < (2.72 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h24lt : (24 : ℝ) < 24 / δ := by
      rw [lt_div_iff₀ hδ0]
      nlinarith
    linarith [show ((2.72 : ℝ) ^ 3) < 24 by norm_num]
  have hlog : 3 < Real.log (24 / δ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact h24
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hfrac : 36 < 12 * Real.log (24 / δ) / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  exact lt_of_lt_of_le hfrac (pepinThresh_ge_left ε δ m)

/-- Positivity of `pepinThresh` for `ε ∈ (0, 1]` and `δ ∈ (0, 1)`. -/
theorem pepinThresh_pos {ε δ : ℝ} {m : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < pepinThresh ε δ m := by
  linarith [pepinThresh_gt_36 (m := m) hε0 hε1 hδ0 hδ1]

/-! ### Single-coordinate Poisson splitting chain `levelSeqMeasure` -/

/-- Rate of the `k`-th independent Poisson increment in the splitting chain starting at rate
`2 ^ k₀`: `pepinAtomRate k₀ k = 2 ^ k₀ / 2 ^ (k + 1)`. -/
noncomputable def pepinAtomRate (k₀ k : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ (k + 1)

/-- Law of an independent Poisson splitting chain `f : ℕ → ℕ` where
`f k ~ Poisson(2 ^ k₀ / 2 ^ (k + 1))`. -/
noncomputable def levelSeqMeasure (k₀ : ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun k : ℕ ↦ poissonMeasure (pepinAtomRate k₀ k)

/-- `levelSeqMeasure k₀` is a probability measure. -/
instance instIsProbabilityMeasureLevelSeq (k₀ : ℕ) :
    IsProbabilityMeasure (levelSeqMeasure k₀) := by
  unfold levelSeqMeasure
  infer_instance

/-- Finite-support event for a single splitting chain `f : ℕ → ℕ`. -/
def finiteSupportEvent : Set (ℕ → ℕ) :=
  {f | ∃ K : ℕ, ∀ k ≥ K, f k = 0}

/-- Membership characterization of `finiteSupportEvent`. -/
theorem mem_finiteSupportEvent {f : ℕ → ℕ} :
    f ∈ finiteSupportEvent ↔ ∃ K : ℕ, ∀ k ≥ K, f k = 0 :=
  Iff.rfl

/-- Tail sum `M_j(f) = ∑' k, f (j + k)` giving the surviving multiplicity at halving level `j`. -/
noncomputable def tailSum (j : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑' k : ℕ, f (j + k)

/-- Partial tail sum `∑ k ∈ range K, f (j + k)`. -/
def partialTailSum (j K : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, f (j + k)

/-- `partialTailSum j 0 f = 0`. -/
@[simp]
theorem partialTailSum_zero (j : ℕ) (f : ℕ → ℕ) : partialTailSum j 0 f = 0 := by
  simp [partialTailSum]

/-- `partialTailSum j (K + 1) f = partialTailSum j K f + f (j + K)`. -/
theorem partialTailSum_succ (j K : ℕ) (f : ℕ → ℕ) :
    partialTailSum j (K + 1) f = partialTailSum j K f + f (j + K) := by
  simp [partialTailSum, Finset.sum_range_succ]

/-- Congruence for `partialTailSum` on `[j, j + K)`. -/
theorem partialTailSum_congr {j K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ l < K, f (j + l) = g (j + l)) : partialTailSum j K f = partialTailSum j K g :=
  Finset.sum_congr rfl fun l hl ↦ h l (Finset.mem_range.mp hl)

/-- Congruence for `tailSum` on `[j, ∞)`. -/
theorem tailSum_congr {j : ℕ} {f g : ℕ → ℕ} (h : ∀ k, f (j + k) = g (j + k)) :
    tailSum j f = tailSum j g :=
  tsum_congr h

/-- If `f (j + k) = 0` for all `k ≠ 0`, then `tailSum j f = f j`. -/
theorem tailSum_eq_single_zero {j : ℕ} {f : ℕ → ℕ} (h : ∀ k ≠ 0, f (j + k) = 0) :
    tailSum j f = f j := by
  rw [tailSum, tsum_eq_single 0 h, add_zero]

/-- Partial tail sums are measurable. -/
theorem measurable_partialTailSum (j K : ℕ) : Measurable (partialTailSum j K) := by
  unfold partialTailSum
  refine Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply (j + k)

private lemma finite_support_of_summable_nat {g : ℕ → ℕ} (hg : Summable g) :
    (Function.support g).Finite := by
  obtain ⟨s, hs⟩ := hg
  have ht : Tendsto (fun F : Finset ℕ ↦ ∑ b ∈ F, g b) Filter.atTop (𝓝 s) := hs
  rw [nhds_discrete, tendsto_pure] at ht
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp ht
  refine F₀.finite_toSet.subset fun k hk ↦ ?_
  by_contra hkNot
  have h1 := hF₀ F₀ le_rfl
  have h2 := hF₀ (insert k F₀) (Finset.subset_insert k F₀)
  rw [Finset.sum_insert hkNot, h1] at h2
  exact hk (by omega)

private lemma measurableSet_tailSum_succ (j a : ℕ) :
    MeasurableSet (tailSum j ⁻¹' {a + 1}) := by
  have hpos : tailSum j ⁻¹' {a + 1} =
      ⋃ K : ℕ, (⋂ k : ℕ, {f : ℕ → ℕ | f (j + (K + k)) = 0}) ∩
        {f : ℕ → ℕ | partialTailSum j K f = a + 1} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hval
      have hsum : Summable (fun k : ℕ ↦ f (j + k)) := by
        by_contra hns
        have := tsum_eq_zero_of_not_summable hns
        rw [tailSum, this] at hval
        omega
      have hfin : (Function.support fun k : ℕ ↦ f (j + k)).Finite :=
        finite_support_of_summable_nat hsum
      obtain ⟨s, hs⟩ := hfin.exists_finset_coe
      let K := (s.sup id) + 1
      refine ⟨K, fun k ↦ ?_, ?_⟩
      · by_contra hne
        have hmem : K + k ∈ s := by
          rw [← Finset.mem_coe, hs]
          exact hne
        have hle : K + k ≤ s.sup id := Finset.le_sup (f := id) hmem
        omega
      · rw [partialTailSum, ← hval, tailSum]
        refine (tsum_eq_sum fun k hk ↦ ?_).symm
        by_contra hne
        have hmem : k ∈ s := by
          rw [← Finset.mem_coe, hs]
          exact hne
        have hle : k ≤ s.sup id := Finset.le_sup (f := id) hmem
        exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    · rintro ⟨K, hzero, hpart⟩
      rw [tailSum, tsum_eq_sum (s := Finset.range K)]
      · exact hpart
      · intro k hk
        have hge : K ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
        have heq : k = K + (k - K) := (Nat.add_sub_of_le hge).symm
        rw [heq]
        exact hzero (k - K)
  rw [hpos]
  refine MeasurableSet.iUnion fun K ↦ MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun k ↦
      (measurable_pi_apply (j + (K + k))) (MeasurableSet.singleton 0)
  · exact (measurable_partialTailSum j K) (MeasurableSet.singleton (a + 1))

/-- `tailSum j` is measurable on `ℕ → ℕ`. -/
theorem measurable_tailSum (j : ℕ) : Measurable (tailSum j) := by
  refine measurable_to_countable' fun m ↦ ?_
  cases m with
  | zero =>
    have hcompl : tailSum j ⁻¹' {0} = (⋃ a : ℕ, tailSum j ⁻¹' {a + 1})ᶜ := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · intro h0 ⟨a, ha⟩; omega
      · intro h
        by_contra hne
        exact h ⟨tailSum j f - 1, by omega⟩
    rw [hcompl]
    exact MeasurableSet.compl (MeasurableSet.iUnion (measurableSet_tailSum_succ j))
  | succ a =>
    exact measurableSet_tailSum_succ j a

private lemma hasSum_pepinAtomRate (k₀ j : ℕ) :
    HasSum (fun k : ℕ ↦ pepinAtomRate k₀ (j + k)) ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j) := by
  rw [← NNReal.hasSum_coe]
  have h1 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
    have := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)
    norm_num at this
    exact this
  have h2 := h1.mul_left (((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (j + 1)))
  have hval : ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (j + 1)) * 2 =
      (((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j : ℝ≥0) : ℝ) := by
    push_cast
    rw [pow_succ]
    have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  rw [hval] at h2
  refine h2.congr_fun fun k ↦ ?_
  simp only [pepinAtomRate, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [show j + k + 1 = (j + 1) + k by omega, pow_add, one_div, inv_pow]
  ring

/-- Almost surely under `levelSeqMeasure k₀`, `f k = 0` for all sufficiently large `k`. -/
theorem ae_finiteSupportEvent (k₀ : ℕ) :
    ∀ᵐ f ∂levelSeqMeasure k₀, f ∈ finiteSupportEvent := by
  have hlaw : ∀ k : ℕ, HasLaw (fun f : ℕ → ℕ ↦ f k) (poissonMeasure (pepinAtomRate k₀ k))
      (levelSeqMeasure k₀) :=
    fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hr : Summable (fun k : ℕ ↦ pepinAtomRate k₀ k) := by
    have h := (hasSum_pepinAtomRate k₀ 0).summable
    simpa only [zero_add] using h
  filter_upwards [TauCeti.Probability.ae_finite_support_of_hasLaw_poissonMeasure hlaw hr] with f hf
  obtain ⟨s, hs⟩ := hf.exists_finset_coe
  refine ⟨s.sup id + 1, fun k hk ↦ ?_⟩
  by_contra hne
  have hmem : k ∈ s := by
    rw [← Finset.mem_coe, hs]
    exact hne
  have hle : k ≤ s.sup id := Finset.le_sup (f := id) hmem
  omega

/-- On `finiteSupportEvent`, `tailSum j f` equals `partialTailSum j K f` for large `K`. -/
theorem tailSum_eq_partialTailSum {f : ℕ → ℕ} {j K : ℕ} (h : ∀ k ≥ K, f k = 0) :
    tailSum j f = partialTailSum j K f := by
  rw [tailSum, partialTailSum, tsum_eq_sum (s := Finset.range K)]
  intro k hk
  exact h (j + k) (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hk); omega)

/-- On `finiteSupportEvent`, `tailSum j f = f j + tailSum (j + 1) f`. -/
theorem tailSum_eq_add_succ {f : ℕ → ℕ} (hf : f ∈ finiteSupportEvent) (j : ℕ) :
    tailSum j f = f j + tailSum (j + 1) f := by
  obtain ⟨K, hK⟩ := hf
  have h1 := tailSum_eq_partialTailSum (j := j) (K := K + 1) (fun k hk ↦ hK k (by omega))
  have h2 := tailSum_eq_partialTailSum (j := j + 1) (K := K) (fun k hk ↦ hK k (by omega))
  rw [h1, h2, partialTailSum, partialTailSum, Finset.sum_range_succ']
  simp only [add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  omega

/-- On `finiteSupportEvent`, `tailSum j f` is antitone in `j`. -/
theorem tailSum_anti {f : ℕ → ℕ} (hf : f ∈ finiteSupportEvent) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    tailSum j₂ f ≤ tailSum j₁ f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := tailSum_eq_add_succ hf (j₁ + d)
    rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
    omega

/-- On `finiteSupportEvent`, `tailSum j f = 0` for all sufficiently large `j`. -/
theorem tailSum_eventually_zero {f : ℕ → ℕ} (hf : f ∈ finiteSupportEvent) :
    ∃ J : ℕ, ∀ j ≥ J, tailSum j f = 0 := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨K, fun j hj ↦ ?_⟩
  rw [tailSum]
  refine (tsum_congr fun k ↦ hK (j + k) (by omega)).trans tsum_zero

/-- Fundamental marginal law of the Poisson splitting chain: for every `j : ℕ`,
`tailSum j ~ Poisson(2 ^ k₀ / 2 ^ j)` under `levelSeqMeasure k₀`. -/
theorem hasLaw_tailSum (k₀ j : ℕ) :
    HasLaw (tailSum j) (poissonMeasure ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j))
      (levelSeqMeasure k₀) := by
  have hind : iIndepFun (fun k (f : ℕ → ℕ) ↦ f (j + k)) (levelSeqMeasure k₀) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp
      (fun k₁ k₂ h ↦ Nat.add_left_cancel h)
  have hlaw : ∀ k : ℕ, HasLaw (fun f : ℕ → ℕ ↦ f (j + k))
      (poissonMeasure (pepinAtomRate k₀ (j + k))) (levelSeqMeasure k₀) :=
    fun k ↦ ⟨(measurable_pi_apply (j + k)).aemeasurable, Measure.infinitePi_map_eval _ (j + k)⟩
  have hsum := hasSum_pepinAtomRate k₀ j
  have htsum := hind.hasLaw_tsum_poissonMeasure hlaw hsum.summable
  rwa [hsum.tsum_eq] at htsum

/-- On `finiteSupportEvent`, `tailSum j f = partialTailSum j d f + tailSum (j + d) f`. -/
theorem tailSum_eq_partialTailSum_add {f : ℕ → ℕ} (hf : f ∈ finiteSupportEvent) (j d : ℕ) :
    tailSum j f = partialTailSum j d f + tailSum (j + d) f := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, partialTailSum_succ, tailSum_eq_add_succ hf (j + d),
      show j + (d + 1) = (j + d) + 1 by omega]
    omega

/-- Geometric identity relating the partial rate sum and tail rate of `levelSeqMeasure k₀`. -/
theorem sum_pepinAtomRate_add (k₀ j₀ k : ℕ) :
    (∑ l ∈ Finset.range k, pepinAtomRate k₀ (j₀ + l)) +
      (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ (j₀ + k) =
      (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : pepinAtomRate k₀ (j₀ + k) + (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ (j₀ + (k + 1)) =
        (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ (j₀ + k) := by
      apply NNReal.coe_injective
      simp only [pepinAtomRate, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [show j₀ + (k + 1) = (j₀ + k) + 1 by omega, pow_succ]
      have hne : (2 : ℝ) ^ (j₀ + k) ≠ 0 := by positivity
      field_simp
      ring
    rw [hstep, ih]

/-- Marginal Poisson law of `partialTailSum j₀ k` under `levelSeqMeasure k₀`. -/
theorem hasLaw_partialTailSum (k₀ j₀ k : ℕ) :
    HasLaw (partialTailSum j₀ k)
      (poissonMeasure (∑ l ∈ Finset.range k, pepinAtomRate k₀ (j₀ + l)))
      (levelSeqMeasure k₀) := by
  have hind : iIndepFun (fun l (f : ℕ → ℕ) ↦ f (j₀ + l)) (levelSeqMeasure k₀) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp
      (fun a b h ↦ Nat.add_left_cancel h)
  have hlaw : ∀ l ∈ Finset.range k,
      HasLaw (fun f : ℕ → ℕ ↦ f (j₀ + l)) (poissonMeasure (pepinAtomRate k₀ (j₀ + l)))
        (levelSeqMeasure k₀) := fun l _ ↦
    ⟨(measurable_pi_apply (j₀ + l)).aemeasurable, Measure.infinitePi_map_eval _ (j₀ + l)⟩
  exact hind.hasLaw_sum_poissonMeasure hlaw

/-- Disjoint index-set restrictions of a single splitting chain are independent. -/
theorem indepFun_domRestrict_levelSeqMeasure (k₀ : ℕ) {S T : Set ℕ} (hST : Disjoint S T) :
    IndepFun (fun f : ℕ → ℕ ↦ S.domRestrict f) (fun f ↦ T.domRestrict f)
      (levelSeqMeasure k₀) :=
  TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun l : ℕ ↦ poissonMeasure (pepinAtomRate k₀ l)) hST

/-! ### Coupled multi-cube probability space and grid `X_j^{(i)}` (`main.tex:483-495`) -/

/-- Index type for independent cube-assignment splitting chains. -/
abbrev PepinCoord (n m : ℕ) : Type := Fin m × (Fin n → Bool)

/-- Canonical sample space for `pepin` on `n` variables and `m` cubes. -/
abbrev PepinSpace (n m : ℕ) : Type := PepinCoord n m → (ℕ → ℕ)

/-- Product probability measure on `PepinSpace n m` assigning an independent Poisson splitting
chain of initial rate `2 ^ k₀` to each `(cube, assignment)` pair. -/
noncomputable def pepinMeasure (n m k₀ : ℕ) : Measure (PepinSpace n m) :=
  Measure.infinitePi fun _ : PepinCoord n m ↦ levelSeqMeasure k₀

/-- `pepinMeasure n m k₀` is a probability measure. -/
instance instIsProbabilityMeasurePepin (n m k₀ : ℕ) :
    IsProbabilityMeasure (pepinMeasure n m k₀) := by
  unfold pepinMeasure
  infer_instance

/-- Global almost-sure event on which every `(cube, assignment)` chain has finite support. -/
def goodEvent (n m : ℕ) : Set (PepinSpace n m) :=
  {ω | ∀ c : PepinCoord n m, ω c ∈ finiteSupportEvent}

/-- Membership characterization of `goodEvent`. -/
theorem mem_goodEvent {n m : ℕ} {ω : PepinSpace n m} :
    ω ∈ goodEvent n m ↔ ∀ c : PepinCoord n m, ω c ∈ finiteSupportEvent :=
  Iff.rfl

/-- Evaluating a single coordinate of `PepinSpace` preserves measure onto `levelSeqMeasure k₀`. -/
theorem measurePreserving_eval_pepinMeasure (n m k₀ : ℕ) (c : PepinCoord n m) :
    MeasurePreserving (Function.eval c) (pepinMeasure n m k₀) (levelSeqMeasure k₀) :=
  measurePreserving_eval_infinitePi _ c

/-- Restrictions of `pepinMeasure` to disjoint coordinate sets are independent. -/
theorem indepFun_domRestrict_pepinMeasure (n m k₀ : ℕ)
    {S T : Set (PepinCoord n m)} (hST : Disjoint S T) :
    IndepFun (fun ω : PepinSpace n m ↦ S.domRestrict ω) (fun ω ↦ T.domRestrict ω)
      (pepinMeasure n m k₀) :=
  TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : PepinCoord n m ↦ levelSeqMeasure k₀) hST

/-- `goodEvent n m` holds almost surely under `pepinMeasure n m k₀`. -/
theorem ae_goodEvent (n m k₀ : ℕ) :
    ∀ᵐ ω ∂pepinMeasure n m k₀, ω ∈ goodEvent n m := by
  have hcoord : ∀ c : PepinCoord n m,
      ∀ᵐ ω ∂pepinMeasure n m k₀, ω c ∈ finiteSupportEvent := by
    intro c
    have hmp : MeasurePreserving (Function.eval c) (pepinMeasure n m k₀) (levelSeqMeasure k₀) :=
      measurePreserving_eval_infinitePi _ c
    exact hmp.quasiMeasurePreserving.ae (ae_finiteSupportEvent k₀)
  exact ae_all_iff.mpr hcoord

/-- Last cube index `< i` satisfied by assignment `s` (or `none` if `s ∉ Sol(F.take i)`). -/
def lastCubeIdx {n : ℕ} (F : DNF (Fin n)) (i : ℕ) (s : Fin n → Bool) : Option (Fin F.length) :=
  (List.finRange F.length).reverse.find? fun r ↦ decide ((r : ℕ) < i) && F[r].eval s

/-- `lastCubeIdx F i s` is `some r` iff `s ∈ Sol(F.take i)`. -/
theorem lastCubeIdx_isSome_iff {n : ℕ} (F : DNF (Fin n)) (i : ℕ) (s : Fin n → Bool) :
    (lastCubeIdx F i s).isSome ↔ s ∈ solDNF n (F.take i) := by
  rw [lastCubeIdx, List.find?_isSome, mem_solDNF, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨r, _, hpred⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    refine ⟨F[r], ?_, hpred.2⟩
    have hr : (r : ℕ) < (F.take i).length := by
      rw [List.length_take]
      exact lt_min hpred.1 r.2
    have hget : (F.take i)[(r : ℕ)]'hr = F[(r : ℕ)]'r.2 := List.getElem_take
    simp only [Fin.getElem_fin]
    rw [← hget]
    exact List.getElem_mem hr
  · rintro ⟨c, hc, heval⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    have hi : idx < i := lt_of_lt_of_le hidx (by simp [List.length_take])
    have hlen : idx < F.length := lt_of_lt_of_le hidx (by simp [List.length_take])
    refine ⟨⟨idx, hlen⟩, List.mem_reverse.mpr (List.mem_finRange _), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.getElem_fin]
    refine ⟨hi, ?_⟩
    have hget : (F.take i)[idx]'hidx = F[idx]'hlen := List.getElem_take
    rwa [← hget]

/-- At `i = 0`, `lastCubeIdx F 0 s = none`. -/
@[simp]
theorem lastCubeIdx_zero {n : ℕ} (F : DNF (Fin n)) (s : Fin n → Bool) :
    lastCubeIdx F 0 s = none := by
  rw [lastCubeIdx, List.find?_eq_none]
  intro r _
  simp

/-- Recursive transition of `lastCubeIdx` from `i` to `i + 1`. -/
theorem lastCubeIdx_succ {n : ℕ} (F : DNF (Fin n)) {i : ℕ} (hi : i < F.length)
    (s : Fin n → Bool) :
    lastCubeIdx F (i + 1) s =
      if F[i].eval s = true then some ⟨i, hi⟩ else lastCubeIdx F i s := by
  have hrev_sorted : ∀ a b : Fin F.length,
      (List.finRange F.length).reverse.idxOf a < (List.finRange F.length).reverse.idxOf b ↔
        (b : ℕ) < (a : ℕ) := by
    intro a b
    have hnd : (List.finRange F.length).reverse.Nodup :=
      List.nodup_reverse.mpr (List.nodup_finRange F.length)
    have hlen : (List.finRange F.length).reverse.length = F.length := by simp
    have hidx : ∀ x : Fin F.length,
        (List.finRange F.length).reverse.idxOf x = F.length - 1 - (x : ℕ) := by
      intro x
      have hlt : F.length - 1 - (x : ℕ) < (List.finRange F.length).reverse.length := by
        rw [hlen]; omega
      have hget : (List.finRange F.length).reverse[F.length - 1 - (x : ℕ)]'hlt = x := by
        rw [List.getElem_reverse]
        simp only [List.getElem_finRange]
        exact Fin.ext (by simp only [List.length_finRange, Fin.val_cast]; omega)
      calc (List.finRange F.length).reverse.idxOf x
          = (List.finRange F.length).reverse.idxOf
              ((List.finRange F.length).reverse[F.length - 1 - (x : ℕ)]'hlt) := by rw [hget]
        _ = F.length - 1 - (x : ℕ) := hnd.idxOf_getElem _ hlt
    rw [hidx a, hidx b]
    omega
  by_cases hsat : F[i].eval s = true
  · simp only [hsat, ↓reduceIte]
    rw [lastCubeIdx, List.find?_eq_some_iff_getElem]
    have hnd := List.nodup_reverse.mpr (List.nodup_finRange F.length)
    let pos := F.length - 1 - i
    have hpos : pos < (List.finRange F.length).reverse.length := by simp [pos]; omega
    have hget : (List.finRange F.length).reverse[pos]'hpos = ⟨i, hi⟩ := by
      rw [List.getElem_reverse]
      simp only [List.getElem_finRange]
      exact Fin.ext (by simp only [List.length_finRange, Fin.val_cast, pos]; omega)
    refine ⟨by simp [hsat], pos, hpos, hget, fun j hj ↦ ?_⟩
    have hj_lt : j < (List.finRange F.length).reverse.length := lt_trans hj hpos
    set r := (List.finRange F.length).reverse[j]'hj_lt
    have hidx_r : (List.finRange F.length).reverse.idxOf r = j := hnd.idxOf_getElem _ hj_lt
    have hidx_i : (List.finRange F.length).reverse.idxOf ⟨i, hi⟩ = pos := by
      rw [← hget]; exact hnd.idxOf_getElem _ hpos
    have hgt : i < (r : ℕ) := (hrev_sorted r ⟨i, hi⟩).mp (by rw [hidx_r, hidx_i]; exact hj)
    have hnotlt : ¬((r : ℕ) < i + 1) := by omega
    simp [hnotlt]
  · simp only [hsat, lastCubeIdx]
    refine List.find?_congr fun r _ ↦ ?_
    by_cases hri : (r : ℕ) = i
    · have heq : r = ⟨i, hi⟩ := Fin.ext hri
      subst heq
      have hfalse : F[i].eval s = false := Bool.eq_false_iff.mpr hsat
      simp [hfalse]
    · have hiff : ((r : ℕ) < i + 1) ↔ ((r : ℕ) < i) := by omega
      simp [hiff]

/-- Every cube index returned by `lastCubeIdx F i s` is strictly less than `i`. -/
theorem lastCubeIdx_lt {n : ℕ} (F : DNF (Fin n)) (i : ℕ) (s : Fin n → Bool)
    {r : Fin F.length} (hr : lastCubeIdx F i s = some r) : (r : ℕ) < i := by
  unfold lastCubeIdx at hr
  have hpred := List.find?_some hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  exact hpred.1

/-- Multiplicity of assignment `s` in the coupled multiset `X_j^{(i)}` (`main.tex:483-495`). -/
noncomputable def gridMult {n : ℕ} (F : DNF (Fin n)) (i j : ℕ) (s : Fin n → Bool)
    (ω : PepinSpace n F.length) : ℕ :=
  match lastCubeIdx F i s with
  | none => 0
  | some r => tailSum j (ω (r, s))

/-- When `lastCubeIdx F i s = some r`, `gridMult F i j s ω = tailSum j (ω (r, s))`. -/
theorem gridMult_eq_tailSum {n : ℕ} (F : DNF (Fin n)) (i j : ℕ) {s : Fin n → Bool}
    {r : Fin F.length} (hr : lastCubeIdx F i s = some r) (ω : PepinSpace n F.length) :
    gridMult F i j s ω = tailSum j (ω (r, s)) := by
  simp [gridMult, hr]

/-- The coupled random multiset `X_j^{(i)}` (`main.tex:483-495`). -/
noncomputable def gridMultiset {n : ℕ} (F : DNF (Fin n)) (i j : ℕ)
    (ω : PepinSpace n F.length) : Multiset (Fin n → Bool) :=
  ∑ s : Fin n → Bool, Multiset.replicate (gridMult F i j s ω) s

/-- Fresh Poisson multiset `U_j^{(r)}` drawn for cube `r` at level `j`. -/
noncomputable def cubeMultiset {n : ℕ} (F : DNF (Fin n)) (r : Fin F.length) (j : ℕ)
    (ω : PepinSpace n F.length) : Multiset (Fin n → Bool) :=
  ∑ s ∈ solCube n F[r], Multiset.replicate (tailSum j (ω (r, s))) s

/-- Total fresh Poisson count `|U_j^{(r)}|` drawn for cube `r` at halving level `j`. -/
noncomputable def cubeCard {n : ℕ} (F : DNF (Fin n)) (r : Fin F.length) (j : ℕ)
    (ω : PepinSpace n F.length) : ℕ :=
  ∑ s ∈ solCube n F[r], tailSum j (ω (r, s))

/-- Cardinality of `cubeMultiset` equals `cubeCard`. -/
theorem card_cubeMultiset {n : ℕ} (F : DNF (Fin n)) (r : Fin F.length) (j : ℕ)
    (ω : PepinSpace n F.length) :
    (cubeMultiset F r j ω).card = cubeCard F r j ω := by
  have hcard : ∀ (t : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Multiset (Fin n → Bool)),
      (∑ s ∈ t, f s).card = ∑ s ∈ t, (f s).card := by
    intro t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]
  rw [cubeMultiset, hcard, cubeCard]
  refine Finset.sum_congr rfl fun s _ ↦ Multiset.card_replicate _ _

/-- `cubeCard` equals the sum of `tailSum j (ω (r, s))` over `s ∈ solCube n F[r]`. -/
theorem cubeCard_eq_sum {n : ℕ} (F : DNF (Fin n)) (r : Fin F.length) (j : ℕ)
    (ω : PepinSpace n F.length) :
    cubeCard F r j ω = ∑ s ∈ solCube n F[r], tailSum j (ω (r, s)) := by
  unfold cubeCard; rfl

/-- Measurability of `cubeCard F r j`. -/
theorem measurable_cubeCard {n : ℕ} (F : DNF (Fin n)) (r : Fin F.length) (j : ℕ) :
    Measurable (cubeCard F r j) := by
  unfold cubeCard
  exact Finset.measurable_sum _ fun s _ ↦
    (measurable_tailSum j).comp (measurable_pi_apply (r, s))

/-- Cardinality `|X_j^{(i)}|` of the coupled multiset at step `i` and halving level `j`. -/
noncomputable def gridCard {n : ℕ} (F : DNF (Fin n)) (i j : ℕ)
    (ω : PepinSpace n F.length) : ℕ :=
  (gridMultiset F i j ω).card

/-- Pointwise multiplicity count of `gridMultiset F i j ω` equals `gridMult F i j s ω`. -/
@[simp]
theorem count_gridMultiset {n : ℕ} (F : DNF (Fin n)) (i j : ℕ) (s : Fin n → Bool)
    (ω : PepinSpace n F.length) :
    (gridMultiset F i j ω).count s = gridMult F i j s ω := by
  rw [gridMultiset, Multiset.count_sum']
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [Multiset.count_replicate]
    simp [hts]
  · intro h; exact (h (Finset.mem_univ s)).elim

/-- `gridMult F i j s ω = 0` whenever `s ∉ Sol(F.take i)`. -/
theorem gridMult_eq_zero_of_notMem {n : ℕ} (F : DNF (Fin n)) (i j : ℕ) {s : Fin n → Bool}
    (hs : s ∉ solDNF n (F.take i)) (ω : PepinSpace n F.length) :
    gridMult F i j s ω = 0 := by
  have hnone : lastCubeIdx F i s = none := by
    rw [← Option.not_isSome_iff_eq_none, lastCubeIdx_isSome_iff]
    exact hs
  simp [gridMult, hnone]

/-- Observation 1, support part (`main.tex:490-492`): every element in `X_j^{(i)}` is a
satisfying assignment of `F_i = F^1 ∨ ⋯ ∨ F^i`. -/
theorem mem_gridMultiset_subset {n : ℕ} (F : DNF (Fin n)) (i j : ℕ)
    (ω : PepinSpace n F.length) {s : Fin n → Bool} (hs : s ∈ gridMultiset F i j ω) :
    s ∈ solDNF n (F.take i) := by
  by_contra hnot
  have hc : (gridMultiset F i j ω).count s = 0 := by
    rw [count_gridMultiset, gridMult_eq_zero_of_notMem F i j hnot ω]
  have hpos : 0 < (gridMultiset F i j ω).count s := Multiset.count_pos.mpr hs
  omega

/-- `gridCard F i j ω` equals the sum of `gridMult F i j s ω` over `s ∈ Sol(F.take i)`. -/
theorem gridCard_eq_sum {n : ℕ} (F : DNF (Fin n)) (i j : ℕ) (ω : PepinSpace n F.length) :
    gridCard F i j ω = ∑ s ∈ solDNF n (F.take i), gridMult F i j s ω := by
  have hcard : ∀ (t : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Multiset (Fin n → Bool)),
      (∑ s ∈ t, f s).card = ∑ s ∈ t, (f s).card := by
    intro t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]
  rw [gridCard, gridMultiset, hcard]
  simp only [Multiset.card_replicate]
  refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
  exact gridMult_eq_zero_of_notMem F i j hs ω

/-- At `i = 0`, `gridCard F 0 j ω = 0`. -/
@[simp]
theorem gridCard_zero {n : ℕ} (F : DNF (Fin n)) (j : ℕ) (ω : PepinSpace n F.length) :
    gridCard F 0 j ω = 0 := by
  rw [gridCard_eq_sum]
  simp

/-- Measurability of `gridMult F i j s`. -/
theorem measurable_gridMult {n : ℕ} (F : DNF (Fin n)) (i j : ℕ) (s : Fin n → Bool) :
    Measurable (gridMult F i j s) := by
  unfold gridMult
  cases h : lastCubeIdx F i s with
  | none => exact measurable_const
  | some r => exact (measurable_tailSum j).comp (measurable_pi_apply (r, s))

/-- Measurability of `gridCard F i j`. -/
theorem measurable_gridCard {n : ℕ} (F : DNF (Fin n)) (i j : ℕ) :
    Measurable (gridCard F i j) := by
  have heq : gridCard F i j = fun ω ↦ ∑ s ∈ solDNF n (F.take i), gridMult F i j s ω :=
    funext (gridCard_eq_sum F i j)
  rw [heq]
  exact Finset.measurable_sum _ fun s _ ↦ measurable_gridMult F i j s

/-- Exact Next-set move (`main.tex:486`): `X_j^{(i+1)}` is obtained from `X_j^{(i)}` by removing
all elements satisfying `F^{i+1}` and adding `cubeMultiset F ⟨i, hi⟩ j`. -/
theorem gridMultiset_nextSet {n : ℕ} (F : DNF (Fin n)) {i : ℕ} (hi : i < F.length) (j : ℕ)
    (ω : PepinSpace n F.length) :
    gridMultiset F (i + 1) j ω =
      (gridMultiset F i j ω).filter (fun s ↦ !(F[i].eval s)) +
        cubeMultiset F ⟨i, hi⟩ j ω := by
  ext s
  rw [count_gridMultiset, Multiset.count_add, Multiset.count_filter, count_gridMultiset]
  have hcube : (cubeMultiset F ⟨i, hi⟩ j ω).count s =
      if s ∈ solCube n F[i] then tailSum j (ω (⟨i, hi⟩, s)) else 0 := by
    rw [cubeMultiset, Multiset.count_sum']
    by_cases hs : s ∈ solCube n F[i]
    · simp only [hs, ↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts
        rw [Multiset.count_replicate]
        simp [hts]
      · intro h; exact (h hs).elim
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
      rw [Multiset.count_replicate]
      simp [hts]
  rw [hcube, gridMult, lastCubeIdx_succ F hi s]
  by_cases hsat : F[i].eval s = true
  · have hmem : s ∈ solCube n F[i] := mem_solCube.mpr hsat
    simp [hsat, hmem]
  · have hmem : s ∉ solCube n F[i] := fun h ↦ hsat (mem_solCube.mp h)
    simp [hsat, hmem, gridMult]

/-- Subadditivity of `gridCard` under the Next-set move (`main.tex:486`):
`|X_j^{(i + 1)}| ≤ |X_j^{(i)}| + |U_j^{(i)}|`. -/
theorem gridCard_succ_le {n : ℕ} (F : DNF (Fin n)) (i : Fin F.length) (j : ℕ)
    (ω : PepinSpace n F.length) :
    gridCard F (i.1 + 1) j ω ≤ gridCard F i.1 j ω + cubeCard F i j ω := by
  rw [gridCard, gridMultiset_nextSet F i.2 j ω, Multiset.card_add, card_cubeMultiset]
  exact Nat.add_le_add_right (Multiset.card_le_card (Multiset.filter_le _ _)) _

/-- On `goodEvent`, `gridCard F i j ω` is antitone in `j`. -/
theorem gridCard_anti {n : ℕ} (F : DNF (Fin n)) (i : ℕ) {ω : PepinSpace n F.length}
    (hω : ω ∈ goodEvent n F.length) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    gridCard F i j₂ ω ≤ gridCard F i j₁ ω := by
  rw [gridCard_eq_sum, gridCard_eq_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  unfold gridMult
  cases h : lastCubeIdx F i s with
  | none => exact le_rfl
  | some r => exact tailSum_anti (hω (r, s)) hj

/-- On `goodEvent`, `gridCard F i j ω = 0` for all sufficiently large `j`. -/
theorem gridCard_eventually_zero {n : ℕ} (F : DNF (Fin n)) (i : ℕ) {ω : PepinSpace n F.length}
    (hω : ω ∈ goodEvent n F.length) :
    ∃ J : ℕ, ∀ j ≥ J, gridCard F i j ω = 0 := by
  have hex : ∀ c : PepinCoord n F.length, ∃ J : ℕ, ∀ j ≥ J, tailSum j (ω c) = 0 :=
    fun c ↦ tailSum_eventually_zero (hω c)
  choose Jf hJf using hex
  refine ⟨Finset.univ.sup Jf, fun j hj ↦ ?_⟩
  rw [gridCard_eq_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  unfold gridMult
  cases h : lastCubeIdx F i s with
  | none => rfl
  | some r => exact hJf (r, s) j (le_trans (Finset.le_sup (Finset.mem_univ (r, s))) hj)

/-- Observation 1, independence part (`main.tex:490-492`): for fixed `(i, j)`, the multiplicities
`gridMult F i j s` across all `s ∈ Sol(F.take i)` are mutually independent. -/
theorem gridMult_iIndepFun {n : ℕ} (F : DNF (Fin n)) (i j k₀ : ℕ) :
    iIndepFun (fun (s : solDNF n (F.take i)) ↦ gridMult F i j s.1)
      (pepinMeasure n F.length k₀) := by
  let g : solDNF n (F.take i) → PepinCoord n F.length := fun s ↦
    match h : lastCubeIdx F i s.1 with
    | some r => (r, s.1)
    | none =>
      absurd ((lastCubeIdx_isSome_iff F i s.1).mpr s.2)
        (by rw [h]; simp)
  have hg_inj : Function.Injective g := by
    intro s₁ s₂ heq
    have h2 := congrArg Prod.snd heq
    have hsnd : ∀ s : solDNF n (F.take i), (g s).2 = s.1 := by
      intro s
      dsimp only [g]
      split
      · rfl
      · exfalso
        rename_i hnone
        exact absurd ((lastCubeIdx_isSome_iff F i s.1).mpr s.2) (by rw [hnone]; simp)
    rw [hsnd s₁, hsnd s₂] at h2
    exact Subtype.ext h2
  have hind_all : iIndepFun (fun (c : PepinCoord n F.length) (ω : PepinSpace n F.length) ↦
      tailSum j (ω c)) (pepinMeasure n F.length k₀) :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_tailSum j
  have hpre := hind_all.precomp hg_inj
  have heq_fun : (fun (s : solDNF n (F.take i)) (ω : PepinSpace n F.length) ↦
      tailSum j (ω (g s))) =
      (fun (s : solDNF n (F.take i)) ↦ gridMult F i j s.1) := by
    funext s ω
    dsimp only [g, gridMult]
    split
    · rename_i r hr
      simp [hr]
    · exfalso
      rename_i hnone
      exact absurd ((lastCubeIdx_isSome_iff F i s.1).mpr s.2) (by rw [hnone]; simp)
  rwa [← heq_fun]

/-- Observation 1, marginal law part (`main.tex:490-492`): for every `s ∈ Sol(F.take i)`,
`gridMult F i j s ~ Poisson(2 ^ k₀ / 2 ^ j)`. -/
theorem gridMult_hasLaw {n : ℕ} (F : DNF (Fin n)) (i j k₀ : ℕ) {s : Fin n → Bool}
    (hs : s ∈ solDNF n (F.take i)) :
    HasLaw (gridMult F i j s) (poissonMeasure ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j))
      (pepinMeasure n F.length k₀) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((lastCubeIdx_isSome_iff F i s).mpr hs)
  have heq : gridMult F i j s = (tailSum j) ∘ (Function.eval (r, s)) := by
    funext ω
    simp [gridMult, hr]
  rw [heq]
  have hmp : MeasurePreserving (Function.eval (r, s)) (pepinMeasure n F.length k₀)
      (levelSeqMeasure k₀) := measurePreserving_eval_infinitePi _ (r, s)
  refine ⟨(measurable_tailSum j).aemeasurable.comp_measurable (measurable_pi_apply (r, s)), ?_⟩
  rw [← Measure.map_map (measurable_tailSum j) (measurable_pi_apply (r, s)),
    hmp.map_eq, (hasLaw_tailSum k₀ j).map_eq]

/-- Poisson cardinality law (`main.tex:509`): for every `(i, j)`,
`|X_j^{(i)}| ~ Poisson(|S_i| * 2 ^ k₀ / 2 ^ j)`. -/
theorem gridCard_hasLaw {n : ℕ} (F : DNF (Fin n)) (i j k₀ : ℕ) :
    HasLaw (gridCard F i j)
      (poissonMeasure (((solDNF n (F.take i)).card : ℝ≥0) * ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j)))
      (pepinMeasure n F.length k₀) := by
  have hind := gridMult_iIndepFun F i j k₀
  have hsum := hind.hasLaw_sum_poissonMeasure (s := Finset.univ)
    (r := fun _ : solDNF n (F.take i) ↦ (2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j)
    (fun s _ ↦ gridMult_hasLaw F i j k₀ s.2)
  have hfun : (fun ω ↦ ∑ s : solDNF n (F.take i), gridMult F i j s.1 ω) = gridCard F i j := by
    funext ω
    rw [gridCard_eq_sum]
    exact Finset.sum_coe_sort (solDNF n (F.take i)) (fun s ↦ gridMult F i j s ω)
  have hrate : (∑ _s : solDNF n (F.take i), ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j)) =
      ((solDNF n (F.take i)).card : ℝ≥0) * ((2 : ℝ≥0) ^ k₀ / (2 : ℝ≥0) ^ j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rwa [hfun, hrate] at hsum

/-! ### Algorithm 5 (`pepin`) execution on the coupled grid (`main.tex:332-373`) -/

private lemma exists_loop1_drop {T : ℝ} (hT : 0 < T) (k₀ t j : ℕ) :
    ∃ d : ℕ, (t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (j + d) < T := by
  have hlim : Tendsto (fun d : ℕ ↦ (t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ d)
      atTop (𝓝 (((t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ j) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨d, hd⟩ := (hlim.eventually (gt_mem_nhds hT)).exists
  refine ⟨d, ?_⟩
  convert hd using 1
  rw [pow_add, one_div, inv_pow]
  ring

/-- Deterministic Loop 1 (`while p ≥ Thresh / t: p := p / 2`, `main.tex:355-358`): returns the
smallest halving level `j' ≥ j` such that `t * (2^k₀ / 2^j') < T`. -/
noncomputable def loop1Level (T : ℝ) (k₀ t j : ℕ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, (t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (j + d) < T then
    j + Nat.find h
  else j

/-- `loop1Level` never decreases `j`. -/
theorem le_loop1Level (T : ℝ) (k₀ t j : ℕ) : j ≤ loop1Level T k₀ t j := by
  unfold loop1Level
  split_ifs
  · exact Nat.le_add_right _ _
  · exact le_rfl

/-- Upon exiting Loop 1, `t * (2 ^ k₀ / 2 ^ j₁) < T` whenever `T > 0`. -/
theorem loop1Level_spec {T : ℝ} (hT : 0 < T) (k₀ t j : ℕ) :
    (t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (loop1Level T k₀ t j) < T := by
  unfold loop1Level
  have h := exists_loop1_drop hT k₀ t j
  split_ifs with hex
  · exact Nat.find_spec hex
  · exact (hex h).elim

/-- If `j` already satisfies `t * (2 ^ k₀ / 2 ^ j) < T`, Loop 1 performs zero iterations. -/
theorem loop1Level_eq_self {T : ℝ} {k₀ t j : ℕ}
    (hj : (t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ j < T) :
    loop1Level T k₀ t j = j := by
  unfold loop1Level
  split_ifs with hex
  · have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex (by simpa using hj))
    rw [h0, add_zero]
  · rfl

/-- If `j ≤ jMax` and `t * (2 ^ k₀ / 2 ^ jMax) < T`, then `loop1Level T k₀ t j ≤ jMax`. -/
theorem loop1Level_le {T : ℝ} {k₀ t j jMax : ℕ} (hjj : j ≤ jMax)
    (hmax : (t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ jMax < T) :
    loop1Level T k₀ t j ≤ jMax := by
  unfold loop1Level
  split_ifs with hex
  · have hle : Nat.find hex ≤ jMax - j :=
      Nat.find_min' hex (by rwa [Nat.add_sub_of_le hjj])
    omega
  · exact hjj

/-- Loop 1 never raises `j` above `max j (n + k₀)` when `t ≤ 2 ^ n` and `1 < T`
(`main.tex:528`). -/
theorem loop1Level_le_max_add {T : ℝ} (hT1 : 1 < T) {k₀ n t j : ℕ} (ht : t ≤ 2 ^ n) :
    loop1Level T k₀ t j ≤ max j (n + k₀) := by
  refine loop1Level_le (le_max_left _ _) ?_
  have hpow : (2 : ℝ) ^ (n + k₀) ≤ (2 : ℝ) ^ (max j (n + k₀)) :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have hnum : (t : ℝ) * (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (n + k₀) := by
    rw [pow_add]
    gcongr
    exact_mod_cast ht
  have hdiv : (t : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (max j (n + k₀)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_trans hnum hpow
  linarith

/-- Probabilistic Loop 2 (`while N_i + |X| > Thresh`, `main.tex:362-365`) on the coupled grid:
returns the smallest level `j ≥ j₁` such that `|X_j^{(i+1)}| ≤ T`. -/
noncomputable def loop2Level {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (i j₁ : ℕ)
    (ω : PepinSpace n F.length) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, (gridCard F (i + 1) (j₁ + d) ω : ℝ) ≤ T then
    j₁ + Nat.find h
  else j₁

/-- `loop2Level` never decreases `j₁`. -/
theorem le_loop2Level {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (i j₁ : ℕ)
    (ω : PepinSpace n F.length) : j₁ ≤ loop2Level F T i j₁ ω := by
  unfold loop2Level
  split_ifs
  · exact Nat.le_add_right _ _
  · exact le_rfl

/-- On `goodEvent` with `0 ≤ T`, Loop 2 terminates and satisfies `|X_{j₂}^{(i+1)}| ≤ T`. -/
theorem loop2Level_spec {n : ℕ} (F : DNF (Fin n)) {T : ℝ} (hT : 0 ≤ T) (i j₁ : ℕ)
    {ω : PepinSpace n F.length} (hω : ω ∈ goodEvent n F.length) :
    (gridCard F (i + 1) (loop2Level F T i j₁ ω) ω : ℝ) ≤ T := by
  obtain ⟨J, hJ⟩ := gridCard_eventually_zero F (i + 1) hω
  have hex : ∃ d : ℕ, (gridCard F (i + 1) (j₁ + d) ω : ℝ) ≤ T :=
    ⟨J, by rw [hJ (j₁ + J) (Nat.le_add_left _ _), Nat.cast_zero]; exact hT⟩
  unfold loop2Level
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- If `j₁ ≤ j' < loop2Level F T i j₁ ω`, then `T < |X_{j'}^{(i+1)}|`. -/
theorem lt_gridCard_of_lt_loop2Level {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (i j₁ j' : ℕ)
    (ω : PepinSpace n F.length) (h1 : j₁ ≤ j') (h2 : j' < loop2Level F T i j₁ ω) :
    T < (gridCard F (i + 1) j' ω : ℝ) := by
  unfold loop2Level at h2
  split_ifs at h2 with hex
  · have hd : j' - j₁ < Nat.find hex := by omega
    have hnot := Nat.find_min hex hd
    rw [Nat.add_sub_of_le h1] at hnot
    exact lt_of_not_ge hnot
  · omega

/-- Executed halving level `J_i(ω)` of Algorithm 5 after processing the first `i` cubes
(`main.tex:347-368`, with initial rate `2 ^ k₀`). -/
noncomputable def pepinLevel {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ) :
    ℕ → PepinSpace n F.length → ℕ
  | 0, _ => 0
  | i + 1, ω =>
    if hi : i < F.length then
      let jPrev := pepinLevel F T k₀ i ω
      let j₁ := loop1Level T k₀ (2 ^ (n - F[i].width)) jPrev
      loop2Level F T i j₁ ω
    else
      pepinLevel F T k₀ i ω

/-- Halving level immediately after Loop 1 of cube `i` (`i < F.length`). -/
noncomputable def pepinAfterLoop1 {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ)
    (hi : i < F.length) (ω : PepinSpace n F.length) : ℕ :=
  loop1Level T k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω)

/-- Output `|X| / p` of Algorithm 5 (`main.tex:369`) after processing all `m` cubes. -/
noncomputable def pepinOutput {n : ℕ} (F : DNF (Fin n)) (ε δ : ℝ) (k₀ : ℕ)
    (ω : PepinSpace n F.length) : ℝ :=
  let j := pepinLevel F (pepinThresh ε δ F.length) k₀ F.length ω
  (gridCard F F.length j ω : ℝ) / ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ j)

/-- `pepinLevel` is non-decreasing in the cube index `i`. -/
theorem pepinLevel_step_le {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ)
    (ω : PepinSpace n F.length) :
    pepinLevel F T k₀ i ω ≤ pepinLevel F T k₀ (i + 1) ω := by
  rw [pepinLevel]
  split_ifs with hi
  · exact le_trans (le_loop1Level _ _ _ _) (le_loop2Level _ _ _ _ _)
  · exact le_rfl

/-- On `goodEvent` with `0 ≤ T`, the maintained sample multiset has size `≤ T` after every cube. -/
theorem gridCard_pepinLevel_le {n : ℕ} (F : DNF (Fin n)) {T : ℝ} (hT : 0 ≤ T) (k₀ i : ℕ)
    (hi : i ≤ F.length) {ω : PepinSpace n F.length} (hω : ω ∈ goodEvent n F.length) :
    (gridCard F i (pepinLevel F T k₀ i ω) ω : ℝ) ≤ T := by
  cases i with
  | zero =>
    rw [gridCard_zero, Nat.cast_zero]
    exact hT
  | succ i =>
    have hilt : i < F.length := Nat.lt_of_succ_le hi
    rw [pepinLevel]
    simp only [hilt, ↓reduceDIte]
    exact loop2Level_spec F hT i _ hω

/-- Key threshold-crossing reduction (`main.tex:519`): if `j* ≥ 1` satisfies
`2 ^ k₀ / 2 ^ (j* - 1) < T / (2 * |Sol(F)|)` and all cubes of `F` are consistent, then
reaching level `≥ j*` implies `|X_{j*-1}^{(i+1)}| > T` for some cube `i < m`. -/
theorem pepinLevel_ge_subset_iUnion {n : ℕ} (F : DNF (Fin n))
    (hcons : ∀ c ∈ F, c.consistent = true) {T : ℝ} (hT : 0 < T) (k₀ jStar : ℕ)
    (hjStar : 1 ≤ jStar)
    (hbound : (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1) < T / (2 * ((solDNF n F).card : ℝ)))
    {ω : PepinSpace n F.length}
    (hge : jStar ≤ pepinLevel F T k₀ F.length ω) :
    ∃ i : Fin F.length, T < (gridCard F (i.1 + 1) (jStar - 1) ω : ℝ) := by
  classical
  have hex : ∃ i : ℕ, jStar ≤ pepinLevel F T k₀ i ω := ⟨F.length, hge⟩
  let i0 := Nat.find hex
  have hi0_ge : jStar ≤ pepinLevel F T k₀ i0 ω := Nat.find_spec hex
  have hi0_pos : 0 < i0 := by
    by_contra h0
    have heq : i0 = 0 := by omega
    rw [heq, pepinLevel] at hi0_ge
    omega
  have hi0_le : i0 ≤ F.length := Nat.find_min' hex hge
  let i := i0 - 1
  have hi_lt : i < F.length := by omega
  have hi_succ : i + 1 = i0 := by omega
  have hprev_lt : pepinLevel F T k₀ i ω < jStar := by
    have hmin := Nat.find_min hex (show i < i0 by omega)
    exact lt_of_not_ge hmin
  have hprev_le : pepinLevel F T k₀ i ω ≤ jStar - 1 := by omega
  have hcube_nat : 2 ^ (n - F[i].width) ≤ (solDNF n F).card := by
    rw [← card_solCube_of_consistent (hcons F[i] (List.getElem_mem hi_lt))]
    exact Finset.card_le_card (solCube_subset_solDNF (List.getElem_mem hi_lt))
  have hcube_le : ((2 ^ (n - F[i].width) : ℕ) : ℝ) ≤ ((solDNF n F).card : ℝ) :=
    Nat.cast_le.mpr hcube_nat
  have hsol_pos : (0 : ℝ) < ((solDNF n F).card : ℝ) := by
    have hpos : (0 : ℝ) < ((2 ^ (n - F[i].width) : ℕ) : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.two_pow_pos _)
    linarith
  have hloop1_lt : ((2 ^ (n - F[i].width) : ℕ) : ℝ) * (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1) < T := by
    have h1 : ((2 ^ (n - F[i].width) : ℕ) : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1)) <
        ((solDNF n F).card : ℝ) * (T / (2 * ((solDNF n F).card : ℝ))) := by
      have hpos_pow : 0 < (2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1) := by positivity
      calc ((2 ^ (n - F[i].width) : ℕ) : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1))
          ≤ ((solDNF n F).card : ℝ) * ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (jStar - 1)) := by gcongr
        _ < ((solDNF n F).card : ℝ) * (T / (2 * ((solDNF n F).card : ℝ))) :=
            mul_lt_mul_of_pos_left hbound hsol_pos
    have h2 : ((solDNF n F).card : ℝ) * (T / (2 * ((solDNF n F).card : ℝ))) = T / 2 := by
      have hne : ((solDNF n F).card : ℝ) ≠ 0 := hsol_pos.ne'
      field_simp
    rw [mul_div_assoc]
    linarith
  have hj1_le : loop1Level T k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω) ≤ jStar - 1 :=
    loop1Level_le hprev_le hloop1_lt
  have hloop2_ge : jStar ≤ loop2Level F T i
      (loop1Level T k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω)) ω := by
    rw [← hi_succ, pepinLevel] at hi0_ge
    simpa only [hi_lt, ↓reduceDIte] using hi0_ge
  refine ⟨⟨i, hi_lt⟩, ?_⟩
  exact lt_gridCard_of_lt_loop2Level F T i _ (jStar - 1) ω hj1_le (by omega)

/-! ### Measurability and Operation Cost Model (`main.tex:528-533`) -/

/-- Measurability of `loop2Level F T i j₁`. -/
theorem measurable_loop2Level {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (i j₁ : ℕ) :
    Measurable (loop2Level F T i j₁) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hdec : ∀ d : ℕ, MeasurableSet {ω : PepinSpace n F.length |
      (gridCard F (i + 1) (j₁ + d) ω : ℝ) ≤ T} := by
    intro d
    exact (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_gridCard F (i + 1) (j₁ + d)) measurableSet_Iic
  by_cases hm : m < j₁
  · have hemp : loop2Level F T i j₁ ⁻¹' {m} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have := le_loop2Level F T i j₁ ω
      omega
    rw [hemp]; exact MeasurableSet.empty
  · by_cases heq : m = j₁
    · subst heq
      have hset : loop2Level F T i m ⁻¹' {m} =
          {ω | (gridCard F (i + 1) (m + 0) ω : ℝ) ≤ T} ∪
            (⋃ d : ℕ, {ω | (gridCard F (i + 1) (m + d) ω : ℝ) ≤ T})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_compl_iff, Set.mem_iUnion]
        unfold loop2Level
        split_ifs with hex
        · constructor
          · intro h
            have h0 : Nat.find hex = 0 := by omega
            exact Or.inl (h0 ▸ Nat.find_spec hex)
          · rintro (h0 | hnone)
            · have : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)
              omega
            · exfalso; obtain ⟨d, hd⟩ := hex; exact hnone ⟨d, hd⟩
        · constructor
          · intro _; exact Or.inr hex
          · intro _; rfl
      rw [hset]
      exact (hdec 0).union (MeasurableSet.compl (MeasurableSet.iUnion hdec))
    · let d0 := m - j₁
      have hd0 : j₁ + d0 = m := by omega
      have hset : loop2Level F T i j₁ ⁻¹' {m} =
          {ω | (gridCard F (i + 1) (j₁ + d0) ω : ℝ) ≤ T} ∩
            ⋂ d ∈ (↑(Finset.range d0) : Set ℕ),
              {ω | (gridCard F (i + 1) (j₁ + d) ω : ℝ) ≤ T}ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter, Finset.mem_coe, Finset.mem_range, Set.mem_compl_iff]
        unfold loop2Level
        split_ifs with hex
        · constructor
          · intro h
            have hfind : Nat.find hex = d0 := by omega
            refine ⟨hfind ▸ Nat.find_spec hex, fun d hd ↦ ?_⟩
            exact Nat.find_min hex (hfind ▸ hd)
          · rintro ⟨hd0_sat, hmin⟩
            have hfind : Nat.find hex = d0 :=
              le_antisymm (Nat.find_min' hex hd0_sat)
                (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec hex))
            omega
        · constructor
          · intro h; omega
          · rintro ⟨hd0_sat, _⟩; exact (hex ⟨d0, hd0_sat⟩).elim
      rw [hset]
      exact (hdec d0).inter
        (MeasurableSet.biInter (Finset.countable_toSet (Finset.range d0)) fun d _ ↦ (hdec d).compl)

/-- Measurability of `pepinLevel F T k₀ i`. -/
theorem measurable_pepinLevel {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ) :
    Measurable (pepinLevel F T k₀ i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    by_cases hi : i < F.length
    · have heq : pepinLevel F T k₀ (i + 1) =
          fun ω ↦ loop2Level F T i (loop1Level T k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω))
            ω := by
        funext ω; rw [pepinLevel]; simp only [hi, ↓reduceDIte]
      rw [heq]
      refine measurable_to_countable' fun m ↦ ?_
      have hunion : (fun ω ↦ loop2Level F T i
          (loop1Level T k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω)) ω) ⁻¹' {m} =
          ⋃ j : ℕ, (pepinLevel F T k₀ i ⁻¹' {j}) ∩
            (loop2Level F T i (loop1Level T k₀ (2 ^ (n - F[i].width)) j) ⁻¹' {m}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨pepinLevel F T k₀ i ω, rfl, h⟩, fun ⟨j, hj, hm⟩ ↦ hj ▸ hm⟩
      rw [hunion]
      exact MeasurableSet.iUnion fun j ↦
        (ih (MeasurableSet.singleton j)).inter
          ((measurable_loop2Level F T i _) (MeasurableSet.singleton m))
    · have heq : pepinLevel F T k₀ (i + 1) = pepinLevel F T k₀ i := by
        funext ω; rw [pepinLevel]; simp only [hi, ↓reduceDIte]
      rw [heq]
      exact ih

/-- Measurability of `pepinOutput F ε δ k₀`. -/
theorem measurable_pepinOutput {n : ℕ} (F : DNF (Fin n)) (ε δ : ℝ) (k₀ : ℕ) :
    Measurable (pepinOutput F ε δ k₀) := by
  let jFn := pepinLevel F (pepinThresh ε δ F.length) k₀ F.length
  let evalAt : ℕ → PepinSpace n F.length → ℝ := fun j ω ↦
    (gridCard F F.length j ω : ℝ) / ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ j)
  have heval : ∀ j, Measurable (evalAt j) := fun j ↦
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_gridCard F F.length j)).div_const _
  intro s hs
  have hpre : pepinOutput F ε δ k₀ ⁻¹' s =
      ⋃ j : ℕ, (jFn ⁻¹' {j}) ∩ (evalAt j ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨jFn ω, rfl, h⟩, fun ⟨j, hj, hmem⟩ ↦ by
      unfold pepinOutput
      dsimp only [evalAt, jFn] at hmem hj ⊢
      rw [hj]
      exact hmem⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun j ↦
    ((measurable_pepinLevel F _ k₀ F.length) (MeasurableSet.singleton j)).inter (heval j hs)

/-! ### Semantic recursion, locality, and measurability API -/

/-- At cube `0`, `pepinLevel F T k₀ 0 ω = 0`. -/
@[simp]
theorem pepinLevel_zero {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ)
    (ω : PepinSpace n F.length) : pepinLevel F T k₀ 0 ω = 0 := by
  unfold pepinLevel; rfl

/-- One-cube transition of `pepinLevel` for `i < F.length`. -/
theorem pepinLevel_succ_of_lt {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ) {i : ℕ}
    (hi : i < F.length) (ω : PepinSpace n F.length) :
    pepinLevel F T k₀ (i + 1) ω =
      loop2Level F T i (pepinAfterLoop1 F T k₀ i hi ω) ω := by
  rw [pepinLevel]
  simp only [hi, ↓reduceDIte, pepinAfterLoop1]

/-- Loop 1 transition identity for `pepinAfterLoop1`. -/
theorem pepinAfterLoop1_eq_loop1Level {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ)
    (hi : i < F.length) (ω : PepinSpace n F.length) :
    pepinAfterLoop1 F T k₀ i hi ω =
      loop1Level T k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω) := by
  unfold pepinAfterLoop1; rfl

/-- `pepinAfterLoop1` never decreases `pepinLevel`. -/
theorem le_pepinAfterLoop1 {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ)
    (hi : i < F.length) (ω : PepinSpace n F.length) :
    pepinLevel F T k₀ i ω ≤ pepinAfterLoop1 F T k₀ i hi ω :=
  le_loop1Level _ _ _ _

/-- Upon exiting Loop 1 of cube `i`, the fresh Poisson rate for cube `i` is strictly below `T`. -/
theorem pepinAfterLoop1_rate_lt {n : ℕ} (F : DNF (Fin n)) {T : ℝ} (hT : 0 < T) (k₀ i : ℕ)
    (hi : i < F.length) (ω : PepinSpace n F.length) :
    ((2 ^ (n - F[i].width) : ℕ) : ℝ) * (2 : ℝ) ^ k₀ /
        (2 : ℝ) ^ (pepinAfterLoop1 F T k₀ i hi ω) < T :=
  loop1Level_spec hT k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω)

/-- Explicit formula for `pepinOutput`. -/
theorem pepinOutput_eq {n : ℕ} (F : DNF (Fin n)) (ε δ : ℝ) (k₀ : ℕ)
    (ω : PepinSpace n F.length) :
    pepinOutput F ε δ k₀ ω =
      (gridCard F F.length (pepinLevel F (pepinThresh ε δ F.length) k₀ F.length ω) ω : ℝ) /
        ((2 : ℝ) ^ k₀ / (2 : ℝ) ^ (pepinLevel F (pepinThresh ε δ F.length) k₀ F.length ω)) := by
  unfold pepinOutput; rfl

/-- Locality of `pepinLevel`: `pepinLevel F T k₀ i ω` depends only on coordinates with cube index
strictly less than `i`. -/
theorem pepinLevel_eq_of_eq_on_lt {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ)
    {ω₁ ω₂ : PepinSpace n F.length}
    (h : ∀ c : PepinCoord n F.length, (c.1 : ℕ) < i → ω₁ c = ω₂ c) :
    pepinLevel F T k₀ i ω₁ = pepinLevel F T k₀ i ω₂ := by
  have hgc : ∀ m' ≤ i, ∀ j, gridCard F m' j ω₁ = gridCard F m' j ω₂ := by
    intro m' hm' j
    rw [gridCard_eq_sum, gridCard_eq_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold gridMult
    cases hr : lastCubeIdx F m' s with
    | none => rfl
    | some r =>
      dsimp only
      rw [h (r, s) (lt_of_lt_of_le (lastCubeIdx_lt F m' s hr) hm')]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pepinLevel, pepinLevel]
    split_ifs with hi
    · have hprev : pepinLevel F T k₀ i ω₁ = pepinLevel F T k₀ i ω₂ :=
        ih (fun c hc ↦ h c (Nat.lt_succ_of_lt hc))
          (fun m' hm' j ↦ hgc m' (Nat.le_succ_of_le hm') j)
      rw [hprev]
      unfold loop2Level
      dsimp only
      set j₁ := loop1Level T k₀ (2 ^ (n - F[i].width)) (pepinLevel F T k₀ i ω₂)
      have hcard : ∀ d : ℕ, gridCard F (i + 1) (j₁ + d) ω₁ = gridCard F (i + 1) (j₁ + d) ω₂ :=
        fun d ↦ hgc (i + 1) le_rfl _
      by_cases h1 : ∃ d : ℕ, (gridCard F (i + 1) (j₁ + d) ω₁ : ℝ) ≤ T
      · have h2 : ∃ d : ℕ, (gridCard F (i + 1) (j₁ + d) ω₂ : ℝ) ≤ T := by
          obtain ⟨d, hd⟩ := h1; exact ⟨d, by rwa [← hcard d]⟩
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        refine le_antisymm ?_ ?_
        · exact Nat.find_min' h1 (by rw [hcard]; exact Nat.find_spec h2)
        · exact Nat.find_min' h2 (by rw [← hcard]; exact Nat.find_spec h1)
      · have h2 : ¬∃ d : ℕ, (gridCard F (i + 1) (j₁ + d) ω₂ : ℝ) ≤ T := fun ⟨d, hd⟩ ↦
          h1 ⟨d, by rwa [hcard d]⟩
        simp only [h1, h2, ↓reduceDIte]
    · exact ih (fun c hc ↦ h c (Nat.lt_succ_of_lt hc))
        (fun m' hm' j ↦ hgc m' (Nat.le_succ_of_le hm') j)

/-- Locality of `pepinAfterLoop1`: depends only on coordinates with cube index `< i`. -/
theorem pepinAfterLoop1_eq_of_eq_on_lt {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ)
    (hi : i < F.length) {ω₁ ω₂ : PepinSpace n F.length}
    (h : ∀ c : PepinCoord n F.length, (c.1 : ℕ) < i → ω₁ c = ω₂ c) :
    pepinAfterLoop1 F T k₀ i hi ω₁ = pepinAfterLoop1 F T k₀ i hi ω₂ := by
  unfold pepinAfterLoop1
  rw [pepinLevel_eq_of_eq_on_lt F T k₀ i h]

/-- Stopping-time invariance of `pepinLevel`: on `goodEvent` with `0 ≤ T`, changing coordinate `c`
at indices `≥ j₀` while preserving `tailSum j₀ (ω c)` preserves every level `≤ j₀`. -/
theorem pepinLevel_eq_of_prefix_and_tailSum {n : ℕ} (F : DNF (Fin n)) {T : ℝ}
    (hT : 0 ≤ T) (k₀ : ℕ) (c : PepinCoord n F.length) (j₀ : ℕ)
    {ω₁ ω₂ : PepinSpace n F.length}
    (hω₁ : ω₁ ∈ goodEvent n F.length) (hω₂ : ω₂ ∈ goodEvent n F.length)
    (hother : ∀ c' : PepinCoord n F.length, c' ≠ c → ω₁ c' = ω₂ c')
    (hpref : ∀ l < j₀, ω₁ c l = ω₂ c l)
    (htail : tailSum j₀ (ω₁ c) = tailSum j₀ (ω₂ c)) :
    ∀ m' : ℕ, pepinLevel F T k₀ m' ω₁ ≤ j₀ →
      pepinLevel F T k₀ m' ω₂ = pepinLevel F T k₀ m' ω₁ := by
  have htail_le : ∀ j' ≤ j₀, tailSum j' (ω₁ c) = tailSum j' (ω₂ c) := by
    intro j' hj'
    rw [tailSum_eq_partialTailSum_add (hω₁ c) j' (j₀ - j'),
      tailSum_eq_partialTailSum_add (hω₂ c) j' (j₀ - j'),
      Nat.add_sub_of_le hj', htail]
    congr 1
    exact partialTailSum_congr fun l hl ↦ hpref (j' + l) (by omega)
  have hcard_le : ∀ m' j', j' ≤ j₀ → gridCard F m' j' ω₁ = gridCard F m' j' ω₂ := by
    intro m' j' hj'
    rw [gridCard_eq_sum, gridCard_eq_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold gridMult
    cases hr : lastCubeIdx F m' s with
    | none => rfl
    | some r =>
      dsimp only
      by_cases hrc : (r, s) = c
      · rw [hrc]; exact htail_le j' hj'
      · rw [hother (r, s) hrc]
  intro m'
  induction m' with
  | zero => intro _; rfl
  | succ m' ih =>
    intro hle
    have hprev_le : pepinLevel F T k₀ m' ω₁ ≤ j₀ :=
      le_trans (pepinLevel_step_le F T k₀ m' ω₁) hle
    have hprev_eq := ih hprev_le
    rw [pepinLevel, pepinLevel]
    rw [pepinLevel] at hle
    split_ifs with hm'
    · simp only [hm', ↓reduceDIte] at hle
      rw [hprev_eq]
      set j₁ := loop1Level T k₀ (2 ^ (n - F[m'].width)) (pepinLevel F T k₀ m' ω₁)
      set j₂ := loop2Level F T m' j₁ ω₁
      have hj₁_le : j₁ ≤ j₂ := le_loop2Level F T m' j₁ ω₁
      have hspec2 : (gridCard F (m' + 1) j₂ ω₂ : ℝ) ≤ T := by
        rw [← hcard_le (m' + 1) j₂ hle]
        exact loop2Level_spec F hT m' j₁ hω₁
      have hlt2 : ∀ j', j₁ ≤ j' → j' < j₂ → T < (gridCard F (m' + 1) j' ω₂ : ℝ) := by
        intro j' h1 h2
        rw [← hcard_le (m' + 1) j' (le_trans (le_of_lt h2) hle)]
        exact lt_gridCard_of_lt_loop2Level F T m' j₁ j' ω₁ h1 h2
      have hex2 : ∃ d : ℕ, (gridCard F (m' + 1) (j₁ + d) ω₂ : ℝ) ≤ T :=
        ⟨j₂ - j₁, by rwa [Nat.add_sub_of_le hj₁_le]⟩
      change loop2Level F T m' j₁ ω₂ = j₂
      unfold loop2Level
      simp only [hex2, ↓reduceDIte]
      have hfind_le : Nat.find hex2 ≤ j₂ - j₁ :=
        Nat.find_min' hex2 (by rwa [Nat.add_sub_of_le hj₁_le])
      have hfind_ge : j₂ - j₁ ≤ Nat.find hex2 := by
        by_contra hlt
        have hlt' : j₁ + Nat.find hex2 < j₂ := by omega
        linarith [hlt2 (j₁ + Nat.find hex2) (Nat.le_add_right _ _) hlt', Nat.find_spec hex2]
      omega
    · exact hprev_eq

/-- Measurability of `pepinAfterLoop1`. -/
theorem measurable_pepinAfterLoop1 {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ i : ℕ)
    (hi : i < F.length) : Measurable (pepinAfterLoop1 F T k₀ i hi) :=
  measurable_from_top.comp (measurable_pepinLevel F T k₀ i)

/-- Measurability of `ω ↦ gridCard F (i + 1) (pepinAfterLoop1 ... ω + k) ω`. -/
theorem measurable_gridCard_afterLoop1_add {n : ℕ} (F : DNF (Fin n)) (T : ℝ) (k₀ : ℕ)
    (i : Fin F.length) (k : ℕ) :
    Measurable (fun ω ↦ gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (fun ω ↦ gridCard F (i.1 + 1) (pepinAfterLoop1 F T k₀ i.1 i.2 ω + k) ω) ⁻¹' {m} =
      ⋃ j₀ : ℕ, (pepinAfterLoop1 F T k₀ i.1 i.2 ⁻¹' {j₀}) ∩
        (gridCard F (i.1 + 1) (j₀ + k) ⁻¹' {m}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨pepinAfterLoop1 F T k₀ i.1 i.2 ω, rfl, h⟩, fun ⟨j₀, hj₀, hm⟩ ↦ hj₀ ▸ hm⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun j₀ ↦
    ((measurable_pepinAfterLoop1 F T k₀ i.1 i.2) (MeasurableSet.singleton j₀)).inter
      ((measurable_gridCard F (i.1 + 1) (j₀ + k)) (MeasurableSet.singleton m))

end Papers.arxiv_2407_19946
