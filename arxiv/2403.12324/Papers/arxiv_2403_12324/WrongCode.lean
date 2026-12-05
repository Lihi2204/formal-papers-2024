module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Edward D. Weinberger,
"Towards a Theory of Pragmatic Information", arXiv:2403.12324 (v8),
https://arxiv.org/abs/2403.12324. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_12324/README.md.
-/

public import Papers.arxiv_2403_12324.SingleMessage
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Wrong Code Theorem for Pragmatic Information

Formalization of Section 2.3, Theorem 2.3.1 and Section 3.2,
Theorem 3.2.3 in Edward D. Weinberger, *Towards a Theory of Pragmatic Information*
(`arXiv:2403.12324v8`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Ideal binary code lengths, single-message equality, Shannon bounds, and dyadic equality.
2. Asymptotic $n$-block prefix-free Wrong Code rate sandwich and convergence (both full-support
   and support-restricted posteriors).
3. Optimal binary prefix-free / UD codes, dyadic optimality, and non-dyadic `Bool`
   counterexamples.
4. Ensemble Wrong Code Theorem (ideal, one-shot, asymptotic block-coding, and counterexample).

## Main declarations

- `idealBinaryCodeLength`, `expected_idealBinaryCodeLength_sub_eq_pragmaticInfo`,
  `pmfEntropyBase_two_add_pmfPragmaticInfo_le_expectedCodeLength_shannon`,
  `expectedCodeLength_shannon_lt_pmfEntropyBase_two_add_pragmatic_add_one`,
  `pmfPragmaticInfo_sub_one_lt_expectedCodeLength_sub_and_lt_add_one`,
  `exists_isPrefixFreeCode_support_wrongCode_bounds`,
  `expectedCodeLength_sub_eq_pmfPragmaticInfo_of_dyadic`.
- `exists_isPrefixFreeCode_block_wrongCode_bounds`, `tendsto_block_wrongCode_rate`,
  `exists_isPrefixFreeCode_support_block_wrongCode_bounds`,
  `tendsto_block_support_wrongCode_rate`.
- `IsOptimalBinaryPrefixFreeCode`, `IsOptimalBinaryUDCode`,
  `exists_isOptimalBinaryPrefixFreeCode_sub_eq_of_dyadic`,
  `exists_dyadic_bool_optimalPrefixFreeCode_eq_pmfPragmaticInfo`,
  `exists_pmf_bool_wrongCode_shannonCodeLength_ne_pmfPragmaticInfo`,
  `exists_pmf_bool_optimalPrefixFreeCode_ne_pmfPragmaticInfo`,
  `exists_pmf_bool_optimalUDCode_ne_pmfPragmaticInfo`.
- `sum_expected_idealBinaryCodeLength_sub_eq_ensemblePragmaticInfo`,
  `ensemble_shannonCodeLength_sub_bounds`,
  `exists_isPrefixFreeCode_ensemble_block_wrongCode_bounds`,
  `tendsto_ensemble_block_wrongCode_rate`,
  `exists_ensemble_bool_optimalPrefixFreeCode_ne`.

## Source correspondence

In `082526_first_prag_info_paper.tex`:
- Section 2.3, Theorem 2.3.1 (`\label{WrongCode}`, lines 144–163): ideal length equality,
  Cover–Thomas Shannon bounds, support-restricted bounds, dyadic optimality, $n$-block
  convergence, and non-dyadic `Bool` counterexamples.
- Section 3.2, Theorem 3.2.3 (*Wrong Code Theorem for Pragmatic Information*, lines 351–354):
  ensemble ideal equality, Shannon interval bounds, $n$-block convergence, and `Bool`
  counterexample.

## Formalization notes

Subtracting the unit-width Shannon bounds in Theorems 2.3.1 and 3.2.3 yields a strict `(-1, 1)`
interval around $D_\Delta(\mathbf{p}_m \Vert \mathbf{q})$ rather than exact equality for
one-shot integer binary codes on non-dyadic distributions (witnessed on `Bool`). Exact equality
holds for ideal fractional lengths, dyadic distributions, and asymptotically as $n \to \infty$.
The support-restricted bounds allow zero posterior probabilities $p_{i|m} = 0$ assuming only
$\mathbf{q} > 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Papers.arxiv_2403_12324

/-! ### Ideal fractional binary code lengths and single-message Wrong Code bounds -/

section SingleMessageWrongCode

variable {Ω : Type*}

/-- Idealized fractional binary self-information code length $-\log_2 p_i$ for `p : Ω → ℝ`. -/
def idealBinaryCodeLength (p : Ω → ℝ) (i : Ω) : ℝ :=
  -Real.logb 2 (p i)

/-- Definitional unfolding of `idealBinaryCodeLength`. -/
lemma idealBinaryCodeLength_def (p : Ω → ℝ) :
    idealBinaryCodeLength p = fun i ↦ -Real.logb 2 (p i) := by rfl

/-- Pointwise evaluation of `idealBinaryCodeLength`. -/
@[simp, grind =] lemma idealBinaryCodeLength_apply (p : Ω → ℝ) (i : Ω) :
    idealBinaryCodeLength p i = -Real.logb 2 (p i) := by rfl

section FiniteSingleMessage

variable [Fintype Ω]

/-- Expected idealized binary length difference equals `pragmaticInfo p q` for full-support `q`. -/
theorem expected_idealBinaryCodeLength_sub_eq_pragmaticInfo
    (p q : Ω → ℝ) (hq : ∀ i, q i ≠ 0) :
    (∑ i : Ω, p i * (idealBinaryCodeLength q i - idealBinaryCodeLength p i)) =
      pragmaticInfo p q := by
  rw [pragmaticInfo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [idealBinaryCodeLength_apply, idealBinaryCodeLength_apply]
  rcases eq_or_ne (p i) 0 with hpi | hpi
  · simp [hpi]
  · rw [Real.logb, Real.logb, Real.logb, Real.log_div hpi (hq i)]; ring

private lemma pmfEntropyBase_two_add_pmfPragmaticInfo_eq_sum_neg_logb
    (p : PMF Ω) {q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    pmfEntropyBase 2 p + pmfPragmaticInfo p q =
      ∑ i : Ω, (p i).toReal * (-Real.logb 2 (q i).toReal) := by
  rw [pmfEntropyBase_def, Finset.sum_div, pmfPragmaticInfo_def, pragmaticInfo_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne (p i) 0 with hpi | hpi
  · simp [hpi]
  · have hpi_pos : 0 < (p i).toReal := ENNReal.toReal_pos hpi (p.apply_ne_top i)
    have hqi_pos : 0 < (q i).toReal := ENNReal.toReal_pos (hq i) (q.apply_ne_top i)
    rw [Real.negMulLog_def, Real.logb, Real.logb, Nat.cast_ofNat,
      Real.log_div hpi_pos.ne' hqi_pos.ne']; ring

/-- Lower Cover–Thomas wrong-code inequality for binary Shannon ceiling lengths. -/
theorem pmfEntropyBase_two_add_pmfPragmaticInfo_le_expectedCodeLength_shannon
    (p : PMF Ω) {q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    pmfEntropyBase 2 p + pmfPragmaticInfo p q ≤
      expectedCodeLength p (shannonCodeLength 2 q) := by
  rw [pmfEntropyBase_two_add_pmfPragmaticInfo_eq_sum_neg_logb p hq, expectedCodeLength_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [shannonCodeLength_of_ne_zero 2 (hq i), Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Real.logb, neg_div]
  exact Nat.le_ceil _

/-- Upper Cover–Thomas wrong-code inequality for binary Shannon ceiling lengths. -/
theorem expectedCodeLength_shannon_lt_pmfEntropyBase_two_add_pragmatic_add_one
    (p : PMF Ω) {q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    expectedCodeLength p (shannonCodeLength 2 q) <
      pmfEntropyBase 2 p + pmfPragmaticInfo p q + 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨i₀, hi₀⟩ := p.support_nonempty
  have hi₀_pos : 0 < (p i₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff i₀).mp hi₀) (p.apply_ne_top i₀)
  have hceil : ∀ i : Ω,
      (shannonCodeLength 2 q i : ℝ) < -Real.logb 2 (q i).toReal + 1 := fun i ↦ by
    have hqi_pos : 0 < (q i).toReal := ENNReal.toReal_pos (hq i) (q.apply_ne_top i)
    have hqi_le : (q i).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one i)
    have hnn : 0 ≤ -Real.log (q i).toReal / Real.log 2 :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hqi_pos.le hqi_le)) hlog2.le
    rw [neg_div] at hnn
    rw [shannonCodeLength_of_ne_zero 2 (hq i), Nat.cast_ofNat, Real.logb, neg_div]
    exact Nat.ceil_lt_add_one hnn
  have hrhs : pmfEntropyBase 2 p + pmfPragmaticInfo p q + 1 =
      ∑ i : Ω, (p i).toReal * (-Real.logb 2 (q i).toReal + 1) := by
    rw [pmfEntropyBase_two_add_pmfPragmaticInfo_eq_sum_neg_logb p hq]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, p.sum_toReal_eq_one]
  rw [expectedCodeLength_def, hrhs]
  exact Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_left (hceil i).le ENNReal.toReal_nonneg)
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hceil i₀) hi₀_pos⟩

/-- Unit-interval Wrong Code sandwich for integer-length binary Shannon ceiling codes. -/
theorem pmfPragmaticInfo_sub_one_lt_expectedCodeLength_sub_and_lt_add_one
    {p q : PMF Ω} (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    pmfPragmaticInfo p q - 1 <
        expectedCodeLength p (shannonCodeLength 2 q) -
          expectedCodeLength p (shannonCodeLength 2 p) ∧
      expectedCodeLength p (shannonCodeLength 2 q) -
          expectedCodeLength p (shannonCodeLength 2 p) <
        pmfPragmaticInfo p q + 1 := by
  have hq_lo :=
    pmfEntropyBase_two_add_pmfPragmaticInfo_le_expectedCodeLength_shannon p hq
  have hq_hi :=
    expectedCodeLength_shannon_lt_pmfEntropyBase_two_add_pragmatic_add_one p hq
  have hp_lo : pmfEntropyBase 2 p ≤ expectedCodeLength p (shannonCodeLength 2 p) :=
    pmfEntropyBase_le_expectedCodeLength (by norm_num) p
      (sum_one_div_pow_shannonCodeLength_le_one (by norm_num) hp)
  have hp_hi : expectedCodeLength p (shannonCodeLength 2 p) < pmfEntropyBase 2 p + 1 :=
    expectedCodeLength_shannonCodeLength_lt (by norm_num) hp
  exact ⟨by linarith, by linarith⟩

/-- Unit-interval Wrong Code sandwich without full-support assumptions on the posterior `p`:
there exist a binary prefix-free code `cq : Ω → List Bool` matching `shannonCodeLength 2 q` and
a support-restricted binary prefix-free code `cp : p.support → List Bool` whose expected codeword
length difference under `p` lies strictly in `(pmfPragmaticInfo p q - 1, pmfPragmaticInfo p q + 1)`.
-/
theorem exists_isPrefixFreeCode_support_wrongCode_bounds
    {p q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    ∃ (cq : Ω → List Bool) (cp : p.support → List Bool),
      IsPrefixFreeCode cq ∧ IsPrefixFreeCode cp ∧
      (∀ i, (cq i).length = shannonCodeLength 2 q i) ∧
      pmfPragmaticInfo p q - 1 <
          expectedCodeLength p (fun i ↦ (cq i).length) -
            (∑ i : Ω,
              if hi : p i ≠ 0 then (p i).toReal * ((cp ⟨i, hi⟩).length : ℝ) else 0) ∧
        expectedCodeLength p (fun i ↦ (cq i).length) -
            (∑ i : Ω,
              if hi : p i ≠ 0 then (p i).toReal * ((cp ⟨i, hi⟩).length : ℝ) else 0) <
          pmfPragmaticInfo p q + 1 := by
  obtain ⟨cq, hcq_pf, hcq_len, _, _⟩ :=
    exists_isPrefixFreeCode_shannon_bounds (X := Ω) (A := Bool) (by simp) hq
  have hcq_eq : ∀ i, (cq i).length = shannonCodeLength 2 q i := fun i ↦ by
    rw [hcq_len i, Fintype.card_bool]
  have hq_lo :=
    pmfEntropyBase_two_add_pmfPragmaticInfo_le_expectedCodeLength_shannon p hq
  have hq_hi :=
    expectedCodeLength_shannon_lt_pmfEntropyBase_two_add_pragmatic_add_one p hq
  have hlen_fn : (fun i ↦ (cq i).length) = shannonCodeLength 2 q := funext hcq_eq
  rw [← hlen_fn] at hq_lo hq_hi
  obtain ⟨cp, hcp_pf, hcp_lo, hcp_hi⟩ :=
    exists_isPrefixFreeCode_support_sum_bounds (X := Ω) (A := Bool) (by simp) p
  rw [Fintype.card_bool] at hcp_lo hcp_hi
  exact ⟨cq, cp, hcq_pf, hcp_pf, hcq_eq, by linarith, by linarith⟩

/-- Exact Wrong Code equality for dyadic probability distributions `(1 / 2) ^ ℓ`. -/
theorem expectedCodeLength_sub_eq_pmfPragmaticInfo_of_dyadic
    {p q : PMF Ω} {ℓp ℓq : Ω → ℕ}
    (hp : ∀ i, (p i).toReal = (1 / 2 : ℝ) ^ ℓp i)
    (hq : ∀ i, (q i).toReal = (1 / 2 : ℝ) ^ ℓq i) :
    expectedCodeLength p ℓq - expectedCodeLength p ℓp = pmfPragmaticInfo p q := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogb_pow : ∀ k : ℕ, Real.logb 2 ((1 / 2 : ℝ) ^ k) = -(k : ℝ) := fun k ↦ by
    rw [Real.logb, Real.log_pow, one_div, Real.log_inv]; field_simp [hlog2]
  rw [expectedCodeLength_def, expectedCodeLength_def, ← Finset.sum_sub_distrib,
    pmfPragmaticInfo_def, pragmaticInfo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi_pos : 0 < (p i).toReal := by rw [hp i]; positivity
  have hqi_pos : 0 < (q i).toReal := by rw [hq i]; positivity
  rw [Real.logb, Real.log_div hpi_pos.ne' hqi_pos.ne', sub_div, ← Real.logb, ← Real.logb,
    hp i, hq i, hlogb_pow (ℓp i), hlogb_pow (ℓq i)]
  ring

end FiniteSingleMessage

end SingleMessageWrongCode

/-! ### Asymptotic block-coding Wrong Code Theorem -/

section BlockWrongCode

private lemma abs_sub_div_lt_one_div {n : ℕ} (hn_pos : 0 < (n : ℝ)) {a b : ℝ}
    (hlo : (n : ℝ) * b - 1 < a) (hhi : a < (n : ℝ) * b + 1) :
    |a / (n : ℝ) - b| < 1 / (n : ℝ) := by
  refine abs_lt.mpr ⟨?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn_pos, add_mul, neg_mul, one_div_mul_cancel hn_pos.ne']
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne']
    linarith

private lemma tendsto_of_abs_sub_lt_one_div {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → |f n - L| < 1 / (n : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hzero.neg) hzero
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_lt.mp (h n hn)).1.le⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_lt.mp (h n hn)).2.le⟩)

/-- Non-asymptotic $n$-block prefix-free Wrong Code rate sandwich within $1/n$ for Shannon codes
associated with `q` and `p`. -/
theorem exists_isPrefixFreeCode_block_wrongCode_bounds {Ω : Type*} [Fintype Ω]
    {n : ℕ} (hn : 1 ≤ n) {p q : PMF Ω} (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    ∃ cq cp : (Fin n → Ω) → List Bool,
      IsPrefixFreeCode cq ∧ IsPrefixFreeCode cp ∧
      (∀ u, (cq u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ q) u) ∧
      (∀ u, (cp u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ p) u) ∧
      |(expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (cq u).length) -
          expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (cp u).length)) / (n : ℝ) -
          pmfPragmaticInfo p q| < 1 / (n : ℝ) := by
  let pn : PMF (Fin n → Ω) := PMF.pi fun _ : Fin n ↦ p
  let qn : PMF (Fin n → Ω) := PMF.pi fun _ : Fin n ↦ q
  have hpn : ∀ u, pn u ≠ 0 := PMF.pi_apply_ne_zero fun _ i ↦ hp i
  have hqn : ∀ u, qn u ≠ 0 := PMF.pi_apply_ne_zero fun _ i ↦ hq i
  obtain ⟨cq, hcq_pf, hcq_len, _, _⟩ :=
    exists_isPrefixFreeCode_shannon_bounds (X := Fin n → Ω) (A := Bool) (by simp) hqn
  obtain ⟨cp, hcp_pf, hcp_len, _, _⟩ :=
    exists_isPrefixFreeCode_shannon_bounds (X := Fin n → Ω) (A := Bool) (by simp) hpn
  have hcq_eq : ∀ u, (cq u).length = shannonCodeLength 2 qn u := fun u ↦ by
    rw [hcq_len u, Fintype.card_bool]
  have hcp_eq : ∀ u, (cp u).length = shannonCodeLength 2 pn u := fun u ↦ by
    rw [hcp_len u, Fintype.card_bool]
  have hbounds := pmfPragmaticInfo_sub_one_lt_expectedCodeLength_sub_and_lt_add_one hpn hqn
  rw [pmfPragmaticInfo_pi_const n p hq] at hbounds
  refine ⟨cq, cp, hcq_pf, hcp_pf, hcq_eq, hcp_eq, ?_⟩
  rw [show (fun u ↦ (cq u).length) = shannonCodeLength 2 qn from funext hcq_eq,
    show (fun u ↦ (cp u).length) = shannonCodeLength 2 pn from funext hcp_eq]
  exact abs_sub_div_lt_one_div (Nat.cast_pos.mpr (by omega)) hbounds.1 hbounds.2

/-- Asymptotic $n$-block prefix-free Wrong Code rate convergence to `pmfPragmaticInfo p q` for
block Shannon codes associated with `q` and `p`. -/
theorem tendsto_block_wrongCode_rate {Ω : Type*} [Fintype Ω]
    {p q : PMF Ω} (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    ∃ cq cp : ∀ n : ℕ, (Fin n → Ω) → List Bool,
      (∀ n, 1 ≤ n →
        IsPrefixFreeCode (cq n) ∧ IsPrefixFreeCode (cp n) ∧
        (∀ u, (cq n u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ q) u) ∧
        (∀ u, (cp n u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ p) u)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (cq n u).length) -
            expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (cp n u).length)) /
            (n : ℝ))
        Filter.atTop (nhds (pmfPragmaticInfo p q)) := by
  classical
  let ex := fun (n : ℕ) (hn : 1 ≤ n) ↦
    exists_isPrefixFreeCode_block_wrongCode_bounds (n := n) hn hp hq
  let cq : ∀ n : ℕ, (Fin n → Ω) → List Bool :=
    fun n ↦ if hn : 1 ≤ n then (ex n hn).choose else fun _ ↦ []
  let cp : ∀ n : ℕ, (Fin n → Ω) → List Bool :=
    fun n ↦ if hn : 1 ≤ n then (ex n hn).choose_spec.choose else fun _ ↦ []
  refine ⟨cq, cp, fun n hn ↦ ?_, tendsto_of_abs_sub_lt_one_div fun n hn ↦ ?_⟩
  · simp only [cq, cp, hn, ↓reduceDIte]
    have hspec := (ex n hn).choose_spec.choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
  · simp only [cq, cp, hn, ↓reduceDIte]
    exact (ex n hn).choose_spec.choose_spec.2.2.2.2

/-- Non-asymptotic $n$-block prefix-free Wrong Code rate sandwich within $1/n$ without requiring
full support on the posterior `p`. -/
theorem exists_isPrefixFreeCode_support_block_wrongCode_bounds {Ω : Type*} [Fintype Ω]
    {n : ℕ} (hn : 1 ≤ n) {p q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    ∃ (cq : (Fin n → Ω) → List Bool)
      (cp : (PMF.pi fun _ : Fin n ↦ p).support → List Bool),
      IsPrefixFreeCode cq ∧ IsPrefixFreeCode cp ∧
      (∀ u, (cq u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ q) u) ∧
      |(expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (cq u).length) -
          (∑ u : Fin n → Ω,
            if hu : (PMF.pi fun _ : Fin n ↦ p) u ≠ 0 then
              ((PMF.pi fun _ : Fin n ↦ p) u).toReal * ((cp ⟨u, hu⟩).length : ℝ)
            else 0)) / (n : ℝ) -
          pmfPragmaticInfo p q| < 1 / (n : ℝ) := by
  let pn : PMF (Fin n → Ω) := PMF.pi fun _ : Fin n ↦ p
  let qn : PMF (Fin n → Ω) := PMF.pi fun _ : Fin n ↦ q
  have hqn : ∀ u, qn u ≠ 0 := PMF.pi_apply_ne_zero fun _ i ↦ hq i
  obtain ⟨cq, cp, hcq_pf, hcp_pf, hcq_eq, hlo, hhi⟩ :=
    exists_isPrefixFreeCode_support_wrongCode_bounds (p := pn) hqn
  rw [pmfPragmaticInfo_pi_const n p hq] at hlo hhi
  exact ⟨cq, cp, hcq_pf, hcp_pf, hcq_eq,
    abs_sub_div_lt_one_div (Nat.cast_pos.mpr (by omega)) hlo hhi⟩

/-- Asymptotic $n$-block prefix-free Wrong Code rate convergence to `pmfPragmaticInfo p q` without
requiring full support on the posterior `p`. -/
theorem tendsto_block_support_wrongCode_rate {Ω : Type*} [Fintype Ω]
    {p q : PMF Ω} (hq : ∀ i, q i ≠ 0) :
    ∃ (cq : ∀ n : ℕ, (Fin n → Ω) → List Bool)
      (cp : ∀ n : ℕ, (PMF.pi fun _ : Fin n ↦ p).support → List Bool),
      (∀ n, 1 ≤ n →
        IsPrefixFreeCode (cq n) ∧ IsPrefixFreeCode (cp n) ∧
        (∀ u, (cq n u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ q) u)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (expectedCodeLength (PMF.pi fun _ : Fin n ↦ p) (fun u ↦ (cq n u).length) -
            (∑ u : Fin n → Ω,
              if hu : (PMF.pi fun _ : Fin n ↦ p) u ≠ 0 then
                ((PMF.pi fun _ : Fin n ↦ p) u).toReal * ((cp n ⟨u, hu⟩).length : ℝ)
              else 0)) / (n : ℝ))
        Filter.atTop (nhds (pmfPragmaticInfo p q)) := by
  classical
  let ex := fun (n : ℕ) (hn : 1 ≤ n) ↦
    exists_isPrefixFreeCode_support_block_wrongCode_bounds (n := n) hn (p := p) hq
  let cq : ∀ n : ℕ, (Fin n → Ω) → List Bool :=
    fun n ↦ if hn : 1 ≤ n then (ex n hn).choose else fun _ ↦ []
  let cp : ∀ n : ℕ, (PMF.pi fun _ : Fin n ↦ p).support → List Bool :=
    fun n ↦ if hn : 1 ≤ n then (ex n hn).choose_spec.choose else fun _ ↦ []
  refine ⟨cq, cp, fun n hn ↦ ?_, tendsto_of_abs_sub_lt_one_div fun n hn ↦ ?_⟩
  · simp only [cq, cp, hn, ↓reduceDIte]
    have hspec := (ex n hn).choose_spec.choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  · simp only [cq, cp, hn, ↓reduceDIte]
    exact (ex n hn).choose_spec.choose_spec.2.2.2

end BlockWrongCode

/-! ### Optimal binary prefix-free and uniquely decodable codes and `Bool` counterexamples -/

section OptimalCodesAndCounterexamples

section OptimalDefinitions

variable {Ω : Type*} [Fintype Ω]

/-- Binary prefix-free code minimizing expected codeword length under `p`. -/
def IsOptimalBinaryPrefixFreeCode (p : PMF Ω) (c : Ω → List Bool) : Prop :=
  IsPrefixFreeCode c ∧ ∀ c' : Ω → List Bool, IsPrefixFreeCode c' →
    expectedCodeLength p (fun i ↦ (c i).length) ≤ expectedCodeLength p (fun i ↦ (c' i).length)

/-- Definitional unfolding of `IsOptimalBinaryPrefixFreeCode`. -/
lemma isOptimalBinaryPrefixFreeCode_def (p : PMF Ω) (c : Ω → List Bool) :
    IsOptimalBinaryPrefixFreeCode p c = (IsPrefixFreeCode c ∧ ∀ c' : Ω → List Bool,
      IsPrefixFreeCode c' → expectedCodeLength p (fun i ↦ (c i).length) ≤
        expectedCodeLength p (fun i ↦ (c' i).length)) := by rfl

/-- Equivalence characterization of `IsOptimalBinaryPrefixFreeCode`. -/
lemma isOptimalBinaryPrefixFreeCode_iff (p : PMF Ω) (c : Ω → List Bool) :
    IsOptimalBinaryPrefixFreeCode p c ↔ IsPrefixFreeCode c ∧ ∀ c' : Ω → List Bool,
      IsPrefixFreeCode c' → expectedCodeLength p (fun i ↦ (c i).length) ≤
        expectedCodeLength p (fun i ↦ (c' i).length) := by rfl

/-- Binary uniquely decodable code minimizing expected codeword length under `p`. -/
def IsOptimalBinaryUDCode (p : PMF Ω) (c : Ω → List Bool) : Prop :=
  IsUniquelyDecodableCode c ∧ ∀ c' : Ω → List Bool, IsUniquelyDecodableCode c' →
    expectedCodeLength p (fun i ↦ (c i).length) ≤ expectedCodeLength p (fun i ↦ (c' i).length)

/-- Definitional unfolding of `IsOptimalBinaryUDCode`. -/
lemma isOptimalBinaryUDCode_def (p : PMF Ω) (c : Ω → List Bool) :
    IsOptimalBinaryUDCode p c = (IsUniquelyDecodableCode c ∧ ∀ c' : Ω → List Bool,
      IsUniquelyDecodableCode c' → expectedCodeLength p (fun i ↦ (c i).length) ≤
        expectedCodeLength p (fun i ↦ (c' i).length)) := by rfl

/-- Equivalence characterization of `IsOptimalBinaryUDCode`. -/
lemma isOptimalBinaryUDCode_iff (p : PMF Ω) (c : Ω → List Bool) :
    IsOptimalBinaryUDCode p c ↔ IsUniquelyDecodableCode c ∧ ∀ c' : Ω → List Bool,
      IsUniquelyDecodableCode c' → expectedCodeLength p (fun i ↦ (c i).length) ≤
        expectedCodeLength p (fun i ↦ (c' i).length) := by rfl

private lemma one_le_expectedCodeLength_of_ne_nil (p : PMF Ω) {c : Ω → List Bool}
    (hne : ∀ i, c i ≠ []) : 1 ≤ expectedCodeLength p (fun i ↦ (c i).length) := by
  calc (1 : ℝ) = expectedCodeLength p (fun _ ↦ 1) := by simp
    _ ≤ expectedCodeLength p (fun i ↦ (c i).length) := by
        rw [expectedCodeLength_def, expectedCodeLength_def]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact_mod_cast List.length_pos_iff.mpr (hne i)

private lemma length_eq_one_of_expectedCodeLength_le_one {p : PMF Ω} (hp : ∀ i, p i ≠ 0)
    {c : Ω → List Bool} (hne : ∀ i, c i ≠ [])
    (hle : expectedCodeLength p (fun i ↦ (c i).length) ≤ 1) : ∀ i, (c i).length = 1 := by
  have hterm_nn : ∀ i : Ω, 0 ≤ (p i).toReal * ((c i).length : ℝ) - (p i).toReal := fun i ↦ by
    have h1 : (1 : ℝ) ≤ ((c i).length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr (hne i)
    nlinarith [ENNReal.toReal_nonneg (a := p i)]
  have hsum_le : ∑ i : Ω, ((p i).toReal * ((c i).length : ℝ) - (p i).toReal) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← expectedCodeLength_def, p.sum_toReal_eq_one]; linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp
    (le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ hterm_nn i))
  intro i
  have hi_pos : 0 < (p i).toReal := ENNReal.toReal_pos (hp i) (p.apply_ne_top i)
  have hi_zero := hall_zero i (Finset.mem_univ i)
  exact_mod_cast (by nlinarith : ((c i).length : ℝ) = 1)

end OptimalDefinitions

/-- For dyadic distributions `(1 / 2) ^ ℓp` and `(1 / 2) ^ ℓq`, there exist optimal binary
prefix-free codes achieving exact Wrong Code equality `pmfPragmaticInfo p q`. -/
theorem exists_isOptimalBinaryPrefixFreeCode_sub_eq_of_dyadic
    {Ω : Type*} [Fintype Ω] {p q : PMF Ω} {ℓp ℓq : Ω → ℕ}
    (hp : ∀ i, (p i).toReal = (1 / 2 : ℝ) ^ ℓp i)
    (hq : ∀ i, (q i).toReal = (1 / 2 : ℝ) ^ ℓq i) :
    ∃ cq cp : Ω → List Bool,
      IsOptimalBinaryPrefixFreeCode q cq ∧ IsOptimalBinaryPrefixFreeCode p cp ∧
        expectedCodeLength p (fun i ↦ (cq i).length) -
          expectedCodeLength p (fun i ↦ (cp i).length) = pmfPragmaticInfo p q := by
  have h_opt : ∀ {r : PMF Ω} {ℓ : Ω → ℕ},
      (∀ i, (r i).toReal = (1 / 2 : ℝ) ^ ℓ i) →
      ∃ c : Ω → List Bool, IsOptimalBinaryPrefixFreeCode r c ∧ ∀ i, (c i).length = ℓ i := by
    intro r ℓ hr
    have hKraft : ∑ i : Ω, (1 / (Fintype.card Bool : ℝ)) ^ ℓ i ≤ 1 := by
      rw [Fintype.card_bool, Nat.cast_ofNat]
      simp_rw [← hr]
      exact r.sum_toReal_eq_one.le
    obtain ⟨c, hc_pf, hc_len⟩ := exists_isPrefixFreeCode_of_sum_le_one ℓ hKraft
    refine ⟨c, (isOptimalBinaryPrefixFreeCode_iff r c).mpr ⟨hc_pf, fun c' hc' ↦ ?_⟩, hc_len⟩
    have hKraft' : ∑ i : Ω, (1 / (2 : ℝ)) ^ (c i).length ≤ 1 := by
      rw [Fintype.card_bool, Nat.cast_ofNat] at hKraft
      simpa only [hc_len] using hKraft
    have heq : expectedCodeLength r (fun i ↦ (c i).length) = pmfEntropyBase 2 r :=
      (expectedCodeLength_eq_pmfEntropyBase_iff (le_refl 2) r hKraft').mpr
        fun i ↦ by rw [hc_len i, hr i, Nat.cast_ofNat]
    have hle : pmfEntropyBase 2 r ≤ expectedCodeLength r (fun i ↦ (c' i).length) := by
      simpa only [Fintype.card_bool] using hc'.pmfEntropyBase_le_expectedCodeLength (by simp) r
    exact heq.trans_le hle
  obtain ⟨cq, hcq_opt, hcq_len⟩ := h_opt hq
  obtain ⟨cp, hcp_opt, hcp_len⟩ := h_opt hp
  refine ⟨cq, cp, hcq_opt, hcp_opt, ?_⟩
  rw [show (fun i ↦ (cq i).length) = ℓq from funext hcq_len,
    show (fun i ↦ (cp i).length) = ℓp from funext hcp_len]
  exact expectedCodeLength_sub_eq_pmfPragmaticInfo_of_dyadic hp hq

private lemma bool_id_isPrefixFreeCode : IsPrefixFreeCode (fun b : Bool ↦ [b]) :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun b₁ b₂ ⟨t, ht⟩ ↦ by
    cases b₁ <;> cases b₂ <;> simp at ht ⊢

/-- The 1-bit identity code is an optimal binary prefix-free code for every `p : PMF Bool`. -/
theorem isOptimalBinaryPrefixFreeCode_bool_id (p : PMF Bool) :
    IsOptimalBinaryPrefixFreeCode p (fun b : Bool ↦ [b]) := by
  rw [isOptimalBinaryPrefixFreeCode_iff]
  refine ⟨bool_id_isPrefixFreeCode, fun c' hc' ↦ ?_⟩
  rw [show expectedCodeLength p (fun b : Bool ↦ ([b] : List Bool).length) = 1 by simp]
  exact one_le_expectedCodeLength_of_ne_nil p hc'.ne_nil

/-- The 1-bit identity code is an optimal binary uniquely decodable code for every `PMF Bool`. -/
theorem isOptimalBinaryUDCode_bool_id (p : PMF Bool) :
    IsOptimalBinaryUDCode p (fun b : Bool ↦ [b]) := by
  rw [isOptimalBinaryUDCode_iff]
  refine ⟨bool_id_isPrefixFreeCode.isUniquelyDecodableCode, fun c' hc' ↦ ?_⟩
  rw [show expectedCodeLength p (fun b : Bool ↦ ([b] : List Bool).length) = 1 by simp]
  exact one_le_expectedCodeLength_of_ne_nil p hc'.ne_nil

/-- Every optimal binary prefix-free code for full-support `p : PMF Bool` has length `1`. -/
theorem length_eq_one_of_isOptimalBinaryPrefixFreeCode {p : PMF Bool} (hp : ∀ b, p b ≠ 0)
    {c : Bool → List Bool} (hc : IsOptimalBinaryPrefixFreeCode p c) (b : Bool) :
    (c b).length = 1 := by
  rw [isOptimalBinaryPrefixFreeCode_iff] at hc
  exact length_eq_one_of_expectedCodeLength_le_one hp hc.1.ne_nil
    ((hc.2 (fun x ↦ [x]) bool_id_isPrefixFreeCode).trans_eq (by simp)) b

/-- Every optimal binary UD code for full-support `p : PMF Bool` has length `1`. -/
theorem length_eq_one_of_isOptimalBinaryUDCode {p : PMF Bool} (hp : ∀ b, p b ≠ 0)
    {c : Bool → List Bool} (hc : IsOptimalBinaryUDCode p c) (b : Bool) :
    (c b).length = 1 := by
  rw [isOptimalBinaryUDCode_iff] at hc
  exact length_eq_one_of_expectedCodeLength_le_one hp hc.1.ne_nil
    ((hc.2 (fun x ↦ [x]) bool_id_isPrefixFreeCode.isUniquelyDecodableCode).trans_eq (by simp)) b

/-- Concrete dyadic non-vacuity witness on `Bool`: for the point-mass posterior `PMF.pure true`
(dyadic on its singleton support `{true}` with mass `(1 / 2) ^ 0 = 1`) and uniform prior
`(1 / 2, 1 / 2)`, optimal binary prefix-free codes `cq : Bool → List Bool` and
`cp : p.support → List Bool` exist and attain exact equality `pmfPragmaticInfo p q = 1 > 0`. -/
theorem exists_dyadic_bool_optimalPrefixFreeCode_eq_pmfPragmaticInfo :
    ∃ (p q : PMF Bool) (cq : Bool → List Bool) (cp : p.support → List Bool),
      (∀ b, q b ≠ 0) ∧
      (∃ ℓp : p.support → ℕ, ∀ b, (p b.1).toReal = (1 / 2 : ℝ) ^ ℓp b) ∧
      (∃ ℓq : Bool → ℕ, ∀ b, (q b).toReal = (1 / 2 : ℝ) ^ ℓq b) ∧
      0 < pmfPragmaticInfo p q ∧
      IsOptimalBinaryPrefixFreeCode q cq ∧
      (∀ [Fintype p.support], IsOptimalBinaryPrefixFreeCode p.restrictSupport cp) ∧
      expectedCodeLength p (fun b ↦ (cq b).length) -
        (∑ b : Bool, if hb : p b ≠ 0 then (p b).toReal * ((cp ⟨b, hb⟩).length : ℝ) else 0) =
          pmfPragmaticInfo p q := by
  let p : PMF Bool := PMF.pure true
  let q : PMF Bool := PMF.uniformFintype Bool
  let cq : Bool → List Bool := fun b ↦ [b]
  let cp : p.support → List Bool := fun _ ↦ []
  have hq_ne : ∀ b, q b ≠ 0 := fun b ↦ by simp [q, PMF.uniformFintype_apply]
  have hp_eq : ∀ b : p.support, b.1 = true := fun b ↦ by
    have hb : p b.1 ≠ 0 := b.2
    simpa [p] using hb
  have hp_dyadic : ∃ ℓp : p.support → ℕ, ∀ b, (p b.1).toReal = (1 / 2 : ℝ) ^ ℓp b :=
    ⟨fun _ ↦ 0, fun b ↦ by simp [p, hp_eq b]⟩
  have hq_dyadic : ∃ ℓq : Bool → ℕ, ∀ b, (q b).toReal = (1 / 2 : ℝ) ^ ℓq b :=
    ⟨fun _ ↦ 1, fun b ↦ by rw [PMF.uniformFintype_apply, Fintype.card_bool]; norm_num⟩
  have hpi : pmfPragmaticInfo p q = 1 := by
    rw [pmfPragmaticInfo_def, pragmaticInfo_def, Fintype.sum_bool]
    have hpt : (p true).toReal = 1 := by simp [p]
    have hpf_zero : (p false).toReal = 0 := by simp [p]
    have hqt : (q true).toReal = 1 / 2 := by
      rw [PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
    rw [hpt, hpf_zero, hqt, zero_mul, add_zero, one_mul]
    norm_num
  have hcp_pf : IsPrefixFreeCode cp :=
    isPrefixFreeCode_iff_forall_prefix.mpr fun x₁ x₂ _ ↦
      Subtype.ext ((hp_eq x₁).trans (hp_eq x₂).symm)
  have hcp_opt : ∀ [Fintype p.support], IsOptimalBinaryPrefixFreeCode p.restrictSupport cp := by
    intro _
    refine (isOptimalBinaryPrefixFreeCode_iff p.restrictSupport cp).mpr ⟨hcp_pf, fun c' _ ↦ ?_⟩
    simp only [cp, List.length_nil, expectedCodeLength_const, Nat.cast_zero]
    exact expectedCodeLength_nonneg p.restrictSupport (fun i ↦ (c' i).length)
  have heq_diff : expectedCodeLength p (fun b ↦ (cq b).length) -
      (∑ b : Bool, if hb : p b ≠ 0 then (p b).toReal * ((cp ⟨b, hb⟩).length : ℝ) else 0) =
      pmfPragmaticInfo p q := by
    have h1 : expectedCodeLength p (fun b ↦ (cq b).length) = 1 := by simp [cq]
    have h2 :
        (∑ b : Bool, if hb : p b ≠ 0 then (p b).toReal * ((cp ⟨b, hb⟩).length : ℝ) else 0) =
          0 := Finset.sum_eq_zero fun b _ ↦ by split_ifs <;> simp [cp]
    linarith
  exact ⟨p, q, cq, cp, hq_ne, hp_dyadic, hq_dyadic, hpi.symm ▸ zero_lt_one,
    isOptimalBinaryPrefixFreeCode_bool_id q, hcp_opt, heq_diff⟩

private def boolOneThirdPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (1 / 3 : ℝ≥0∞) else 2 / 3) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)])

private lemma boolOneThirdPMF_apply (b : Bool) :
    boolOneThirdPMF b = if b then (1 / 3 : ℝ≥0∞) else 2 / 3 := by rfl

private lemma boolOneThirdPMF_ne_zero (b : Bool) : boolOneThirdPMF b ≠ 0 := by
  cases b <;> rw [boolOneThirdPMF_apply] <;>
    exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by simp⟩

private lemma boolOneThirdPMF_true_toReal : (boolOneThirdPMF true).toReal = 1 / 3 := by
  rw [boolOneThirdPMF_apply]; norm_num

private lemma boolOneThirdPMF_false_toReal : (boolOneThirdPMF false).toReal = 2 / 3 := by
  rw [boolOneThirdPMF_apply]; norm_num

private lemma boolOneThirdPMF_pos_pragmaticInfo_uniform :
    0 < pmfPragmaticInfo boolOneThirdPMF (PMF.uniformFintype Bool) := by
  refine (pmfPragmaticInfo_pos_iff_ne
    (support_subset_of_ne_zero fun b ↦ by simp [PMF.uniformFintype_apply])).mpr fun heq ↦ ?_
  have h := congrArg (fun r : PMF Bool ↦ (r true).toReal) heq
  rw [boolOneThirdPMF_true_toReal, PMF.uniformFintype_apply, Fintype.card_bool] at h
  norm_num at h

/-- Non-dyadic Wrong Code counterexample for Shannon ceiling lengths on `Bool`. -/
theorem exists_pmf_bool_wrongCode_shannonCodeLength_ne_pmfPragmaticInfo :
    ∃ p q : PMF Bool, (∀ b, p b ≠ 0) ∧ (∀ b, q b ≠ 0) ∧
      0 < pmfPragmaticInfo p q ∧
      expectedCodeLength p (shannonCodeLength 2 q) -
        expectedCodeLength p (shannonCodeLength 2 p) ≠ pmfPragmaticInfo p q := by
  let p := boolOneThirdPMF; let q := PMF.uniformFintype Bool
  have hq_ne : ∀ b, q b ≠ 0 := fun b ↦ by simp [q, PMF.uniformFintype_apply]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog_half : -Real.log 2 = Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]
  have hq_len : ∀ b : Bool, shannonCodeLength 2 q b = 1 := fun b ↦ by
    rw [shannonCodeLength_of_ne_zero 2 (hq_ne b), Nat.cast_ofNat]
    have hqr : (q b).toReal = 1 / 2 := by rw [PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
    rw [hqr, one_div, Real.log_inv, neg_neg, div_self hlog2.ne', Nat.ceil_one]
  have hp_true_len : shannonCodeLength 2 p true = 2 := by
    rw [shannonCodeLength_of_ne_zero 2 (boolOneThirdPMF_ne_zero true),
      boolOneThirdPMF_true_toReal, Nat.cast_ofNat, Nat.ceil_eq_iff (by norm_num),
      show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, Nat.cast_ofNat]
    have hlog_quarter : -(2 * Real.log 2) = Real.log (1 / 4 : ℝ) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    constructor
    · rw [lt_div_iff₀ hlog2, one_mul, lt_neg, hlog_half]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    · rw [div_le_iff₀ hlog2, neg_le, hlog_quarter]
      exact Real.log_le_log (by norm_num) (by norm_num)
  have hp_false_len : shannonCodeLength 2 p false = 1 := by
    rw [shannonCodeLength_of_ne_zero 2 (boolOneThirdPMF_ne_zero false),
      boolOneThirdPMF_false_toReal, Nat.cast_ofNat, Nat.ceil_eq_iff (by norm_num),
      Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    constructor
    · rw [div_pos_iff_of_pos_right hlog2, neg_pos, ← Real.log_one]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    · rw [div_le_iff₀ hlog2, one_mul, neg_le, hlog_half]
      exact Real.log_le_log (by norm_num) (by norm_num)
  have hEq : expectedCodeLength p (shannonCodeLength 2 q) = 1 := by
    rw [show shannonCodeLength 2 q = fun _ ↦ 1 from funext hq_len]; simp
  have hEp : expectedCodeLength p (shannonCodeLength 2 p) = 4 / 3 := by
    rw [expectedCodeLength_def, Fintype.sum_bool, hp_true_len, hp_false_len,
      boolOneThirdPMF_true_toReal, boolOneThirdPMF_false_toReal]; norm_num
  have hpos : 0 < pmfPragmaticInfo p q := boolOneThirdPMF_pos_pragmaticInfo_uniform
  exact ⟨p, q, boolOneThirdPMF_ne_zero, hq_ne, hpos, by linarith⟩

/-- Non-dyadic Wrong Code counterexample for optimal binary prefix-free codes on `Bool`. -/
theorem exists_pmf_bool_optimalPrefixFreeCode_ne_pmfPragmaticInfo :
    ∃ p q : PMF Bool, (∀ b, p b ≠ 0) ∧ (∀ b, q b ≠ 0) ∧
      0 < pmfPragmaticInfo p q ∧
      (∃ cq cp : Bool → List Bool,
        IsOptimalBinaryPrefixFreeCode q cq ∧ IsOptimalBinaryPrefixFreeCode p cp) ∧
      ∀ cq cp : Bool → List Bool,
        IsOptimalBinaryPrefixFreeCode q cq → IsOptimalBinaryPrefixFreeCode p cp →
          expectedCodeLength p (fun b ↦ (cq b).length) -
            expectedCodeLength p (fun b ↦ (cp b).length) ≠ pmfPragmaticInfo p q := by
  let p := boolOneThirdPMF; let q := PMF.uniformFintype Bool
  have hq_ne : ∀ b, q b ≠ 0 := fun b ↦ by simp [q, PMF.uniformFintype_apply]
  refine ⟨p, q, boolOneThirdPMF_ne_zero, hq_ne, boolOneThirdPMF_pos_pragmaticInfo_uniform,
    ⟨fun b ↦ [b], fun b ↦ [b],
      isOptimalBinaryPrefixFreeCode_bool_id q, isOptimalBinaryPrefixFreeCode_bool_id p⟩, ?_⟩
  intro cq cp hcq hcp
  have hcq_len := length_eq_one_of_isOptimalBinaryPrefixFreeCode hq_ne hcq
  have hcp_len := length_eq_one_of_isOptimalBinaryPrefixFreeCode boolOneThirdPMF_ne_zero hcp
  simp_rw [hcq_len, hcp_len, expectedCodeLength_const, Nat.cast_one, sub_self]
  exact boolOneThirdPMF_pos_pragmaticInfo_uniform.ne

/-- Non-dyadic Wrong Code counterexample for optimal binary uniquely decodable codes on `Bool`. -/
theorem exists_pmf_bool_optimalUDCode_ne_pmfPragmaticInfo :
    ∃ p q : PMF Bool, (∀ b, p b ≠ 0) ∧ (∀ b, q b ≠ 0) ∧
      0 < pmfPragmaticInfo p q ∧
      (∃ cq cp : Bool → List Bool,
        IsOptimalBinaryUDCode q cq ∧ IsOptimalBinaryUDCode p cp) ∧
      ∀ cq cp : Bool → List Bool,
        IsOptimalBinaryUDCode q cq → IsOptimalBinaryUDCode p cp →
          expectedCodeLength p (fun b ↦ (cq b).length) -
            expectedCodeLength p (fun b ↦ (cp b).length) ≠ pmfPragmaticInfo p q := by
  let p := boolOneThirdPMF; let q := PMF.uniformFintype Bool
  have hq_ne : ∀ b, q b ≠ 0 := fun b ↦ by simp [q, PMF.uniformFintype_apply]
  refine ⟨p, q, boolOneThirdPMF_ne_zero, hq_ne, boolOneThirdPMF_pos_pragmaticInfo_uniform,
    ⟨fun b ↦ [b], fun b ↦ [b],
      isOptimalBinaryUDCode_bool_id q, isOptimalBinaryUDCode_bool_id p⟩, ?_⟩
  intro cq cp hcq hcp
  have hcq_len := length_eq_one_of_isOptimalBinaryUDCode hq_ne hcq
  have hcp_len := length_eq_one_of_isOptimalBinaryUDCode boolOneThirdPMF_ne_zero hcp
  simp_rw [hcq_len, hcp_len, expectedCodeLength_const, Nat.cast_one, sub_self]
  exact boolOneThirdPMF_pos_pragmaticInfo_uniform.ne

end OptimalCodesAndCounterexamples

/-! ### Ensemble Wrong Code Theorem (ideal, one-shot, block-coding, and counterexample) -/

section EnsembleWrongCode

section EnsembleParametric

variable {M Ω : Type*} [Fintype M] [Fintype Ω]

/-- Ensemble Wrong Code identity for idealized fractional binary code lengths. -/
theorem sum_expected_idealBinaryCodeLength_sub_eq_ensemblePragmaticInfo
    (φ : M → ℝ) (p : M → Ω → ℝ) {q : Ω → ℝ} (hq : ∀ i, q i ≠ 0) :
    (∑ m : M, φ m * ∑ i : Ω, p m i *
      (idealBinaryCodeLength q i - idealBinaryCodeLength (p m) i)) =
      ensemblePragmaticInfo φ p q := by
  rw [ensemblePragmaticInfo_def]
  simp_rw [expected_idealBinaryCodeLength_sub_eq_pragmaticInfo _ q hq]

/-- Ensemble Wrong Code unit-interval sandwich for binary Shannon ceiling codes. -/
theorem ensemble_shannonCodeLength_sub_bounds
    (φ : PMF M) (p : M → PMF Ω) (q : PMF Ω)
    (hp : ∀ m i, p m i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    (∑ m : M, (φ m).toReal * pmfPragmaticInfo (p m) q) - 1 <
        (∑ m : M, (φ m).toReal *
          (expectedCodeLength (p m) (shannonCodeLength 2 q) -
            expectedCodeLength (p m) (shannonCodeLength 2 (p m)))) ∧
      (∑ m : M, (φ m).toReal *
          (expectedCodeLength (p m) (shannonCodeLength 2 q) -
            expectedCodeLength (p m) (shannonCodeLength 2 (p m)))) <
        (∑ m : M, (φ m).toReal * pmfPragmaticInfo (p m) q) + 1 := by
  obtain ⟨m₀, hm₀⟩ := φ.support_nonempty
  have hφm₀ : 0 < (φ m₀).toReal :=
    ENNReal.toReal_pos ((φ.mem_support_iff m₀).mp hm₀) (φ.apply_ne_top m₀)
  let diff : M → ℝ := fun m ↦
    expectedCodeLength (p m) (shannonCodeLength 2 q) -
      expectedCodeLength (p m) (shannonCodeLength 2 (p m))
  have hbounds := fun m ↦
    pmfPragmaticInfo_sub_one_lt_expectedCodeLength_sub_and_lt_add_one (hp m) hq
  have hlo : (∑ m : M, (φ m).toReal * (pmfPragmaticInfo (p m) q - 1)) <
      ∑ m : M, (φ m).toReal * diff m :=
    Finset.sum_lt_sum
      (fun m _ ↦ mul_le_mul_of_nonneg_left (hbounds m).1.le ENNReal.toReal_nonneg)
      ⟨m₀, Finset.mem_univ m₀, mul_lt_mul_of_pos_left (hbounds m₀).1 hφm₀⟩
  have hhi : (∑ m : M, (φ m).toReal * diff m) <
      ∑ m : M, (φ m).toReal * (pmfPragmaticInfo (p m) q + 1) :=
    Finset.sum_lt_sum
      (fun m _ ↦ mul_le_mul_of_nonneg_left (hbounds m).2.le ENNReal.toReal_nonneg)
      ⟨m₀, Finset.mem_univ m₀, mul_lt_mul_of_pos_left (hbounds m₀).2 hφm₀⟩
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, φ.sum_toReal_eq_one] at hlo
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, φ.sum_toReal_eq_one] at hhi
  exact ⟨hlo, hhi⟩

/-- Non-asymptotic $n$-block prefix-free ensemble Wrong Code rate sandwich within $1/n$. -/
theorem exists_isPrefixFreeCode_ensemble_block_wrongCode_bounds
    {n : ℕ} (hn : 1 ≤ n) (φ : PMF M) (p : M → PMF Ω) (q : PMF Ω)
    (hp : ∀ m i, p m i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    ∃ (cq : (Fin n → Ω) → List Bool) (cp : M → (Fin n → Ω) → List Bool),
      IsPrefixFreeCode cq ∧ (∀ m, IsPrefixFreeCode (cp m)) ∧
      (∀ u, (cq u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ q) u) ∧
      (∀ m u, (cp m u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ p m) u) ∧
      |(∑ m : M, (φ m).toReal *
          (expectedCodeLength (PMF.pi fun _ : Fin n ↦ p m) (fun u ↦ (cq u).length) -
            expectedCodeLength (PMF.pi fun _ : Fin n ↦ p m) (fun u ↦ (cp m u).length))) /
          (n : ℝ) -
          ∑ m : M, (φ m).toReal * pmfPragmaticInfo (p m) q| < 1 / (n : ℝ) := by
  classical
  let pnm : M → PMF (Fin n → Ω) := fun m ↦ PMF.pi fun _ : Fin n ↦ p m
  let qn : PMF (Fin n → Ω) := PMF.pi fun _ : Fin n ↦ q
  have hqn : ∀ u, qn u ≠ 0 := PMF.pi_apply_ne_zero fun _ i ↦ hq i
  obtain ⟨cq, hcq_pf, hcq_len, _, _⟩ :=
    exists_isPrefixFreeCode_shannon_bounds (X := Fin n → Ω) (A := Bool) (by simp) hqn
  have hcp_ex : ∀ m : M, ∃ c : (Fin n → Ω) → List Bool, IsPrefixFreeCode c ∧
      ∀ u, (c u).length = shannonCodeLength 2 (pnm m) u := fun m ↦ by
    obtain ⟨c, hpf, hlen, _, _⟩ := exists_isPrefixFreeCode_shannon_bounds (X := Fin n → Ω)
      (A := Bool) (by simp) (PMF.pi_apply_ne_zero fun _ i ↦ hp m i)
    exact ⟨c, hpf, fun u ↦ by rw [hlen u, Fintype.card_bool]⟩
  let cp : M → (Fin n → Ω) → List Bool := fun m ↦ (hcp_ex m).choose
  have hpi_bounds := ensemble_shannonCodeLength_sub_bounds φ pnm qn
    (fun m ↦ PMF.pi_apply_ne_zero fun _ i ↦ hp m i) hqn
  have hpi_sum : (∑ m : M, (φ m).toReal * pmfPragmaticInfo (pnm m) qn) =
      (n : ℝ) * ∑ m : M, (φ m).toReal * pmfPragmaticInfo (p m) q := by
    dsimp only [pnm, qn]
    simp_rw [pmfPragmaticInfo_pi_const n _ hq, mul_left_comm, ← Finset.mul_sum]
  rw [hpi_sum] at hpi_bounds
  have hcq_eq : ∀ u, (cq u).length = shannonCodeLength 2 qn u :=
    fun u ↦ by rw [hcq_len u, Fintype.card_bool]
  have hcp_eq : ∀ m u, (cp m u).length = shannonCodeLength 2 (pnm m) u :=
    fun m u ↦ (hcp_ex m).choose_spec.2 u
  refine ⟨cq, cp, hcq_pf, fun m ↦ (hcp_ex m).choose_spec.1, hcq_eq, hcp_eq, ?_⟩
  dsimp only [pnm, qn] at hcq_eq hcp_eq hpi_bounds ⊢
  simp_rw [hcq_eq, hcp_eq]
  exact abs_sub_div_lt_one_div (Nat.cast_pos.mpr (by omega)) hpi_bounds.1 hpi_bounds.2

/-- Asymptotic $n$-block prefix-free ensemble Wrong Code rate convergence. -/
theorem tendsto_ensemble_block_wrongCode_rate
    (φ : PMF M) (p : M → PMF Ω) (q : PMF Ω)
    (hp : ∀ m i, p m i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    ∃ (cq : ∀ n : ℕ, (Fin n → Ω) → List Bool)
      (cp : ∀ n : ℕ, M → (Fin n → Ω) → List Bool),
      (∀ n, 1 ≤ n →
        IsPrefixFreeCode (cq n) ∧ (∀ m, IsPrefixFreeCode (cp n m)) ∧
        (∀ u, (cq n u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ q) u) ∧
        (∀ m u, (cp n m u).length = shannonCodeLength 2 (PMF.pi fun _ : Fin n ↦ p m) u)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (∑ m : M, (φ m).toReal *
            (expectedCodeLength (PMF.pi fun _ : Fin n ↦ p m) (fun u ↦ (cq n u).length) -
              expectedCodeLength (PMF.pi fun _ : Fin n ↦ p m)
                (fun u ↦ (cp n m u).length))) / (n : ℝ))
        Filter.atTop (nhds (∑ m : M, (φ m).toReal * pmfPragmaticInfo (p m) q)) := by
  classical
  let ex := fun (n : ℕ) (hn : 1 ≤ n) ↦
    exists_isPrefixFreeCode_ensemble_block_wrongCode_bounds (n := n) hn φ p q hp hq
  let cq : ∀ n : ℕ, (Fin n → Ω) → List Bool :=
    fun n ↦ if hn : 1 ≤ n then (ex n hn).choose else fun _ ↦ []
  let cp : ∀ n : ℕ, M → (Fin n → Ω) → List Bool :=
    fun n ↦ if hn : 1 ≤ n then (ex n hn).choose_spec.choose else fun _ _ ↦ []
  refine ⟨cq, cp, fun n hn ↦ ?_, tendsto_of_abs_sub_lt_one_div fun n hn ↦ ?_⟩
  · simp only [cq, cp, hn, ↓reduceDIte]
    have hspec := (ex n hn).choose_spec.choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
  · simp only [cq, cp, hn, ↓reduceDIte]
    exact (ex n hn).choose_spec.choose_spec.2.2.2.2

end EnsembleParametric

/-- Concrete `Bool` ensemble counterexample for optimal binary prefix-free codes. -/
theorem exists_ensemble_bool_optimalPrefixFreeCode_ne :
    ∃ (φ : PMF Bool) (p : Bool → PMF Bool) (q : PMF Bool),
      (∀ m, φ m ≠ 0) ∧ (∀ m b, p m b ≠ 0) ∧ (∀ b, q b ≠ 0) ∧
      0 < (∑ m : Bool, (φ m).toReal * pmfPragmaticInfo (p m) q) ∧
      (∃ (cq : Bool → List Bool) (cp : Bool → Bool → List Bool),
        IsOptimalBinaryPrefixFreeCode q cq ∧
          ∀ m, IsOptimalBinaryPrefixFreeCode (p m) (cp m)) ∧
      ∀ (cq : Bool → List Bool) (cp : Bool → Bool → List Bool),
        IsOptimalBinaryPrefixFreeCode q cq →
          (∀ m, IsOptimalBinaryPrefixFreeCode (p m) (cp m)) →
          (∑ m : Bool, (φ m).toReal *
            (expectedCodeLength (p m) (fun b ↦ (cq b).length) -
              expectedCodeLength (p m) (fun b ↦ (cp m b).length))) = 0 ∧
          (∑ m : Bool, (φ m).toReal *
            (expectedCodeLength (p m) (fun b ↦ (cq b).length) -
              expectedCodeLength (p m) (fun b ↦ (cp m b).length))) ≠
            ∑ m : Bool, (φ m).toReal * pmfPragmaticInfo (p m) q := by
  let φ : PMF Bool := PMF.uniformFintype Bool; let q : PMF Bool := PMF.uniformFintype Bool
  let p : Bool → PMF Bool := fun _ ↦ boolOneThirdPMF
  have hφ_ne : ∀ m, φ m ≠ 0 := fun m ↦ by simp [φ, PMF.uniformFintype_apply]
  have hq_ne : ∀ b, q b ≠ 0 := fun b ↦ by simp [q, PMF.uniformFintype_apply]
  have hpos_sum : 0 < ∑ m : Bool, (φ m).toReal * pmfPragmaticInfo (p m) q := by
    have hconst : ∀ m : Bool, pmfPragmaticInfo (p m) q =
        pmfPragmaticInfo boolOneThirdPMF (PMF.uniformFintype Bool) := fun _ ↦ rfl
    simp_rw [hconst, ← Finset.sum_mul, φ.sum_toReal_eq_one, one_mul]
    exact boolOneThirdPMF_pos_pragmaticInfo_uniform
  refine ⟨φ, p, q, hφ_ne, fun _ ↦ boolOneThirdPMF_ne_zero, hq_ne, hpos_sum,
    ⟨fun b ↦ [b], fun _ b ↦ [b],
      isOptimalBinaryPrefixFreeCode_bool_id q,
      fun m ↦ isOptimalBinaryPrefixFreeCode_bool_id (p m)⟩, ?_⟩
  intro cq cp hcq hcp
  have hcq_len := length_eq_one_of_isOptimalBinaryPrefixFreeCode hq_ne hcq
  have hcp_len := fun m ↦ length_eq_one_of_isOptimalBinaryPrefixFreeCode boolOneThirdPMF_ne_zero
    (hcp m)
  have hzero :
      (∑ m : Bool, (φ m).toReal *
        (expectedCodeLength (p m) (fun b ↦ (cq b).length) -
          expectedCodeLength (p m) (fun b ↦ (cp m b).length))) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp_rw [hcq_len, hcp_len m, expectedCodeLength_const, Nat.cast_one, sub_self, mul_zero]
  exact ⟨hzero, hzero ▸ hpos_sum.ne⟩

end EnsembleWrongCode

end Papers.arxiv_2403_12324

end
