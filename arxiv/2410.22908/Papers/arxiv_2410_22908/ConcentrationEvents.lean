module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22908.BernsteinMartingale
public import Papers.arxiv_2410_22908.ExecutionInvariants

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Events `E^{KL}`, `E^c`, and `E^⋆` (Lemma C.1, Part 1)

This module defines and establishes high-probability bounds (`≥ 1 - δ / 6` each) for the three
tape-coordinate concentration events of **Lemma C.1** (`lem:proba_master_event`, Appendix C of
`arXiv:2410.22908`):

* `eventKL` (`E^{KL}(δ)`): categorical KL deviation of the virtual common empirical kernel
  `P̂^c_{(r_t), h}` from `P_h^c`, proved from `kl_deviation_inequality_fin` (Lemma E.6).
* `eventCommon` (`E^c(δ)`, TV form): total variation distance between `P̂_{(r_t), h}` and
  `P̂^c_{(r_t), h}`, proved from `bernoulli_deviation_inequality` (Corollary E.2).
* `eventStar` (`E^⋆(δ)`, repaired with horizon factor `H` and `M T` union bound): two-sided
  Empirical Bernstein bound for `(P̂^c - P^c) V^{c,⋆}`, proved from
  `empirical_bernstein_two_sided_scaled` (Lemma E.7).

It also provides compiling counterexamples `eventCommon_literal_l1_counterexample` and
`eventStar_literal_counterexample` documenting the factor-of-2 `ℓ₁`-vs-TV discrepancy in
`E^c` and the missing horizon factor `H` in `E^⋆`.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section Helpers

/-- Reindexing a finite `PMF` by an equivalence `e` evaluates by `e.symm`. -/
theorem pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (e.symm_apply_eq.mpr h).symm
    simp [hne]

/-- KL divergence is invariant under bijection reindexing of the carrier. -/
theorem pmfKL_map_equiv {α β : Type*} [Finite α] [Finite β] {p q : PMF α}
    (hsupp : p.support ⊆ q.support) (e : α ≃ β) :
    pmfKL (p.map e) (q.map e) = pmfKL p q := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hsupp' : (p.map e).support ⊆ (q.map e).support := by
    intro b hb
    rw [PMF.mem_support_iff, pmf_map_equiv_apply] at hb ⊢
    exact (PMF.mem_support_iff q _).mp (hsupp ((PMF.mem_support_iff p _).mpr hb))
  rw [pmfKL_eq_sum hsupp', pmfKL_eq_sum hsupp]
  simp_rw [pmf_map_equiv_apply]
  exact Equiv.sum_comp e.symm (fun a ↦ (p a).toReal * Real.log ((p a).toReal / (q a).toReal))

/-- Expectation under `p.toMeasure` (with discrete `⊤` σ-algebra) equals `pmfExpect`. -/
theorem integral_pmf_map_toMeasure {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    ∫ y, y ∂(p.map f).toMeasure = pmfExpect p f := by
  let _ : MeasurableSpace α := ⊤
  have hmap : (p.map f).toMeasure = p.toMeasure.map f :=
    (PMF.toMeasure_map (p := p) (f := f) measurable_from_top).symm
  rw [hmap]
  change ∫ y, id y ∂(p.toMeasure.map f) = pmfExpect p f
  rw [integral_map measurable_from_top.aemeasurable measurable_id.aestronglyMeasurable]
  have hint : Integrable f p.toMeasure := by
    let a₀ : α := p.support_nonempty.some
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable
      (Finset.univ.sup' ⟨a₀, Finset.mem_univ _⟩ (fun a ↦ ‖f a‖))
      (Filter.Eventually.of_forall fun a ↦
        Finset.le_sup' (fun a ↦ ‖f a‖) (Finset.mem_univ a))
  change ∫ a, f a ∂p.toMeasure = pmfExpect p f
  rw [integral_fintype hint]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs : (p.toMeasure {a}).toReal = (p a).toReal := by
    rw [PMF.toMeasure_apply_singleton _ a trivial]
  rw [Measure.real, hs, smul_eq_mul]

/-- Union bound over a finite index type with uniform `ENNReal.ofReal` per-event budget. -/
theorem measure_iUnion_fintype_ofReal_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (A : ι → Set Ω) {c : ℝ}
    (hA : ∀ i : ι, μ (A i) ≤ ENNReal.ofReal c) :
    μ (⋃ i : ι, A i) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * c) := by
  calc
    μ (⋃ i : ι, A i) ≤ ∑ i : ι, μ (A i) := measure_iUnion_fintype_le μ A
    _ ≤ ∑ _i : ι, ENNReal.ofReal c := Finset.sum_le_sum fun i _ ↦ hA i
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * c) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Helpers

section ThreeTapeEvents

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
  [DecidableEq S] [DecidableEq A] {H M T : ℕ}

/-! ### Event `E^{KL}(δ)` -/

/-- Favorable event `E^{KL}(δ)` (Lemma C.1): for every episode `t` and `(h, s, a)` with positive
epoch count `N = N_{(r_t), h}(s, a)`, the virtual common empirical kernel `P̂^c_{(r_t), h}` is
supported inside `P_h^c` and satisfies `KL(P̂^c ‖ P^c) ≤ |S| β^{KL}(δ, N) / N`. -/
@[expose] def eventKL (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  {ω | ∀ (t : Fin T) (h : Fin H) (s : S) (a : A),
    let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
    0 < N →
    (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a).support ⊆
        (E.commonKernel h s a).support ∧
    pmfKL (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) (E.commonKernel h s a) ≤
      (Fintype.card S : ℝ) * betaKL (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ)}

private theorem epGlobalCnt_le_mul_episodes (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H)
    (ω : FedTape S A H M T) (t : Fin T) (h : Fin H) (s : S) (a : A) :
    TapeInvariant E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω ∧
    epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a ≤ M * T := by
  have ht_le : t.1 * (M * H) ≤ T * (M * H) := Nat.mul_le_mul_right _ (Nat.le_of_lt t.2)
  have hinv := execAt_tapeInvariant E hH hM hT hδ0 hδ1 s₀ initPolicy ω (t.1 * (M * H)) ht_le
  refine ⟨hinv, ?_⟩
  have h1 : epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a ≤
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).globalCnt h s a :=
    hinv.2.2.2.2.2.1 h s a
  have h2 : (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).globalCnt h s a =
      ∑ i' : Fin M, (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).localCnt i' h s a :=
    hinv.2.1 h s a
  have h3 : ∑ i' : Fin M,
      (execAt E hH hM hT δ s₀ initPolicy (t.1 * (M * H)) ω).localCnt i' h s a ≤
      ∑ _i' : Fin M, t.1 := Finset.sum_le_sum fun i' _ ↦
    (hinv.1 i' h s a).trans_eq (slotsBefore_mul_eq hH hM t.1 i' h)
  have h4 : ∑ _i' : Fin M, t.1 = M * t.1 := by simp [smul_eq_mul]
  have h5 : M * t.1 ≤ M * T := Nat.mul_le_mul_left M (Nat.le_of_lt t.2)
  omega

/-- **Lemma C.1 (`E^{KL}(δ)`)**: `P[(E^{KL}(δ))ᶜ] ≤ δ / 6`. -/
theorem eventKL_compl_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    tapeMeasure E T (eventKL E hH hM hT δ s₀ initPolicy)ᶜ ≤ ENNReal.ofReal (δ / 6) := by
  let nS := Fintype.card S
  let nA := Fintype.card A
  have hS : 0 < nS := Fintype.card_pos
  have hA : 0 < nA := Fintype.card_pos
  let δ' : ℝ := δ / (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ))
  have hden_pos : (0 : ℝ) < 6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) := by positivity
  have hδ'0 : 0 < δ' := div_pos hδ0 hden_pos
  have hδ'1 : δ' < 1 := by
    rw [div_lt_one hden_pos]
    have hS1 : (1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hS
    have hA1 : (1 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hA
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hSA : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) := by nlinarith
    have hSAH : (1 : ℝ) ≤ (nS : ℝ) * (nA : ℝ) * (H : ℝ) := by nlinarith
    linarith
  let e : S ≃ Fin nS := Fintype.equivFin S
  let badAt : Fin H × S × A → Set (FedTape S A H M T) := fun ⟨h, s, a⟩ ↦
    let X : Fin (M * T) → FedTape S A H M T → Fin nS := fun j ω ↦ e (ω.commonNext h s a j)
    let Xext : ℕ → FedTape S A H M T → Fin nS := fun k ω ↦
      if hk : k < M * T then X ⟨k, hk⟩ ω else ⟨0, hS⟩
    let p : PMF (Fin nS) := (E.commonKernel h s a).map e
    {ω | ∃ (n : ℕ) (hn : 0 < n) (_ : n ≤ M * T),
      (n : ℝ) * pmfKL (empiricalPMF Xext n hn ω) p >
        Real.log (1 / δ') + ((nS : ℝ) - 1) *
          Real.log (Real.exp 1 * (1 + (n : ℝ) / ((nS : ℝ) - 1)))} ∪
    {ω | ∃ j : Fin (M * T), E.commonKernel h s a (ω.commonNext h s a j) = 0}
  have hsub : (eventKL E hH hM hT δ s₀ initPolicy)ᶜ ⊆ ⋃ idx : Fin H × S × A, badAt idx := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    apply hω
    intro t h s a N hNpos
    have hgood := hnot ⟨h, s, a⟩
    rw [Set.mem_union] at hgood
    push Not at hgood
    rcases hgood with ⟨hkl_ok, hnull_ok⟩
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hkl_ok hnull_ok
    rcases epGlobalCnt_le_mul_episodes E hH hM hT hδ0 hδ1 s₀ initPolicy ω t h s a with
      ⟨hinv, hNle⟩
    have hcom_cnt := hinv.2.2.2.2.2.2.2.2.2.1 h s a
    have hsum_cnt : ∑ s'' : S, (execAt E hH hM hT δ s₀ initPolicy
        (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' = N := by
      have h2 : ∑ s'' : S,
          ((Finset.range N).filter fun j ↦
            (if hj : j < M * T then ω.commonNext h s a ⟨j, hj⟩ else s) = s'').card = N := by
        simpa using Finset.sum_card_fiberwise_eq_card_filter
          (s := Finset.range N) (t := (Finset.univ : Finset S))
          (g := fun j ↦ if hj : j < M * T then ω.commonNext h s a ⟨j, hj⟩ else s)
      calc
        ∑ s'' : S, (execAt E hH hM hT δ s₀ initPolicy
            (t.1 * (M * H)) ω).epochCommonTransCnt h s a s''
            = ∑ s'' : S, ((Finset.range N).filter fun j ↦
                (if hj : j < M * T then ω.commonNext h s a ⟨j, hj⟩ else s) = s'').card := by
              refine Finset.sum_congr rfl fun s'' _ ↦ ?_
              rw [hcom_cnt s'']
              change ((Finset.range N).filter _).card = _
              congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
              intro hjN
              have hjMT : j < M * T := lt_of_lt_of_le hjN hNle
              simp [hjMT]
        _ = N := h2
    have hsupp : (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a).support ⊆
        (E.commonKernel h s a).support := by
      intro s'' hs''
      rw [PMF.mem_support_iff] at hs'' ⊢
      have htr_pos : 0 < (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a s'').toReal :=
        ENNReal.toReal_pos hs'' (PMF.apply_ne_top _ _)
      rw [epCommonEmpKernel_eq, empPMFOfCounts_toReal_of_pos (hsum_cnt.symm ▸ hNpos),
        hsum_cnt] at htr_pos
      have hcnt_pos : 0 < (execAt E hH hM hT δ s₀ initPolicy
          (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' := by
        have hposR : (0 : ℝ) < ((execAt E hH hM hT δ s₀ initPolicy
            (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' : ℝ) := by
          have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
          exact (div_pos_iff_of_pos_right hNposR).mp htr_pos
        exact Nat.cast_pos.mp hposR
      rw [hcom_cnt s'', Finset.card_pos] at hcnt_pos
      rcases hcnt_pos with ⟨j, hj⟩
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hjN : j < N := hj.1
      have hjMT : j < M * T := lt_of_lt_of_le hjN hNle
      have hnext : ω.commonNext h s a ⟨j, hjMT⟩ = s'' := by simpa [hjMT] using hj.2
      rw [← hnext]
      exact hnull_ok ⟨j, hjMT⟩
    refine ⟨hsupp, ?_⟩
    let X : Fin (M * T) → FedTape S A H M T → Fin nS := fun j ω' ↦ e (ω'.commonNext h s a j)
    let Xext : ℕ → FedTape S A H M T → Fin nS := fun k ω' ↦
      if hk : k < M * T then X ⟨k, hk⟩ ω' else ⟨0, hS⟩
    let p : PMF (Fin nS) := (E.commonKernel h s a).map e
    have hmap_eq : (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a).map e =
        empiricalPMF Xext N hNpos ω := by
      ext k
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        pmf_map_equiv_apply, empiricalPMF_apply, epCommonEmpKernel_eq,
        empPMFOfCounts_toReal_of_pos (hsum_cnt.symm ▸ hNpos), hsum_cnt, ENNReal.toReal_div,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      congr 2
      rw [hcom_cnt (e.symm k)]
      change ((Finset.range N).filter _).card = empiricalCount Xext N ω k
      have hemp_eq : ∀ n : ℕ,
          empiricalCount Xext n ω k = ((Finset.range n).filter fun j ↦ Xext j ω = k).card := by
        intro n
        induction n with
        | zero =>
          have h0 := (Finset.sum_eq_zero_iff.mp (sum_empiricalCount Xext 0 ω)) k (Finset.mem_univ k)
          simpa using h0
        | succ r ih =>
          rw [empiricalCount_succ, ih, Finset.range_add_one, Finset.filter_insert]
          split_ifs
          · rw [Finset.card_insert_of_notMem (by simp)]
          · simp
      rw [hemp_eq N]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro hjN
      have hjMT : j < M * T := lt_of_lt_of_le hjN hNle
      simp only [hjMT, ↓reduceDIte, Xext, X]
      exact e.eq_symm_apply
    have hkl_eq : pmfKL (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
        (E.commonKernel h s a) = pmfKL (empiricalPMF Xext N hNpos ω) p := by
      rw [← hmap_eq, pmfKL_map_equiv hsupp e]
    rw [hkl_eq]
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [le_div_iff₀ hNposR, mul_comm]
    have hbound := hkl_ok N hNpos hNle
    refine hbound.trans ?_
    change Real.log (1 / δ') + ((nS : ℝ) - 1) *
        Real.log (Real.exp 1 * (1 + (N : ℝ) / ((nS : ℝ) - 1))) ≤
      (nS : ℝ) * betaKL nS nA H δ N
    by_cases hS1 : nS = 1
    · have hlog1 : Real.log (1 / δ') = Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) := by
        dsimp only [δ']; rw [one_div_div]
      rw [hS1, Nat.cast_one, sub_self, zero_mul, add_zero, one_mul, betaKL_eq]
      have hlog2 : 0 ≤ Real.log (Real.exp 1 * (1 + (N : ℝ))) := by
        refine Real.log_nonneg ?_
        have : (1 : ℝ) ≤ 1 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
        have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      rw [hS1] at hlog1
      linarith
    · have hS2 : 2 ≤ nS := by omega
      have hm1_ge : (1 : ℝ) ≤ (nS : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hS2
        linarith
      have hlog1_eq : Real.log (1 / δ') = Real.log (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) := by
        dsimp only [δ']; rw [one_div_div]
      have hlog1_nn : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ'0).mpr hδ'1.le)
      have hdiv_le : (N : ℝ) / ((nS : ℝ) - 1) ≤ (N : ℝ) :=
        div_le_self (Nat.cast_nonneg N) hm1_ge
      have hlog2_le : Real.log (Real.exp 1 * (1 + (N : ℝ) / ((nS : ℝ) - 1))) ≤
          Real.log (Real.exp 1 * (1 + (N : ℝ))) := by
        refine Real.log_le_log (by positivity) ?_
        nlinarith [Real.exp_pos 1]
      have hlog2_nn : 0 ≤ Real.log (Real.exp 1 * (1 + (N : ℝ))) := by
        refine Real.log_nonneg ?_
        have : (1 : ℝ) ≤ 1 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
        nlinarith [Real.one_le_exp zero_le_one]
      rw [betaKL_eq, ← hlog1_eq, mul_add (nS : ℝ)]
      have h1 : Real.log (1 / δ') ≤ (nS : ℝ) * Real.log (1 / δ') := by
        have : (1 : ℝ) ≤ (nS : ℝ) := by exact_mod_cast hS
        nlinarith
      have h2 : ((nS : ℝ) - 1) * Real.log (Real.exp 1 * (1 + (N : ℝ) / ((nS : ℝ) - 1))) ≤
          (nS : ℝ) * Real.log (Real.exp 1 * (1 + (N : ℝ))) := by
        have hstep1 : ((nS : ℝ) - 1) * Real.log (Real.exp 1 * (1 + (N : ℝ) / ((nS : ℝ) - 1))) ≤
            ((nS : ℝ) - 1) * Real.log (Real.exp 1 * (1 + (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog2_le (by linarith)
        nlinarith
      linarith
  have hbad_le : ∀ idx : Fin H × S × A, tapeMeasure E T (badAt idx) ≤ ENNReal.ofReal δ' := by
    rintro ⟨h, s, a⟩
    dsimp only [badAt]
    have hind := commonNext_iIndepFun E T h s a e
    have hkl := kl_deviation_inequality_fin hS (M * T) ((E.commonKernel h s a).map e)
      (fun j (ω : FedTape S A H M T) ↦ e (ω.commonNext h s a j)) (fun _ ↦ measurable_from_top)
      hind.1 hind.2 hδ'0 hδ'1
    have hnull : tapeMeasure E T
        {ω | ∃ j : Fin (M * T), E.commonKernel h s a (ω.commonNext h s a j) = 0} = 0 := by
      let _ : MeasurableSpace S := ⊤
      rw [Set.ofPred_exists]
      refine measure_iUnion_null fun j ↦ ?_
      have hlaw := (commonNext_iIndepFun E T h s a id).2 j
      have hpre : {ω : FedTape S A H M T | E.commonKernel h s a (ω.commonNext h s a j) = 0} =
          (fun ω ↦ id (ω.commonNext h s a j)) ⁻¹' {s' : S | E.commonKernel h s a s' = 0} := rfl
      rw [hpre, ← Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, hlaw]
      have hmap_id : (E.commonKernel h s a).map id = E.commonKernel h s a := PMF.map_id _
      rw [hmap_id, PMF.toMeasure_apply_fintype]
      simp only [Set.mem_ofPred_eq, Set.indicator_apply]
      exact Finset.sum_eq_zero fun s' _ ↦ by split_ifs with h0 <;> simp [h0]
    exact (measure_union_le _ _).trans (by rw [hnull, add_zero]; exact hkl)
  have hcard : (Fintype.card (Fin H × S × A) : ℝ) * δ' = δ / 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    dsimp only [δ', nS, nA]
    field_simp [hden_pos.ne']
  calc
    tapeMeasure E T (eventKL E hH hM hT δ s₀ initPolicy)ᶜ
        ≤ tapeMeasure E T (⋃ idx : Fin H × S × A, badAt idx) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((Fintype.card (Fin H × S × A) : ℝ) * δ') :=
      measure_iUnion_fintype_ofReal_le (tapeMeasure E T) badAt hbad_le
    _ = ENNReal.ofReal (δ / 6) := by rw [hcard]

/-! ### Event `E^c(δ)` (Repaired TV Form) -/

/-- Favorable event `E^c(δ)` (Lemma C.1, repaired TV form): for every episode `t` and `(h, s, a)`
with `0 < N = N_{(r_t), h}(s, a)`, the total variation distance between `P̂_{(r_t), h}` and
`P̂^c_{(r_t), h}` is at most `(9 / 8) ε_p + 11 β^c(δ, N) / N`. -/
@[expose] def eventCommon (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  {ω | ∀ (t : Fin T) (h : Fin H) (s : S) (a : A),
    let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
    0 < N →
    pmfTVDist (epEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
      (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) ≤
      (9 / 8 : ℝ) * E.epsP +
        11 * betaCommon (Fintype.card S) (Fintype.card A) H δ N / (N : ℝ)}

/-- **Lemma C.1 (`E^c(δ)`)**: `P[(E^c(δ))ᶜ] ≤ δ / 6`. -/
theorem eventCommon_compl_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    tapeMeasure E T (eventCommon E hH hM hT δ s₀ initPolicy)ᶜ ≤ ENNReal.ofReal (δ / 6) := by
  let nS := Fintype.card S
  let nA := Fintype.card A
  have hS : 0 < nS := Fintype.card_pos
  have hA : 0 < nA := Fintype.card_pos
  let δ' : ℝ := δ / (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ))
  have hden_pos : (0 : ℝ) < 6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) := by positivity
  have hδ'0 : 0 < δ' := div_pos hδ0 hden_pos
  let badAt : Fin H × S × A → Set (FedTape S A H M T) := fun ⟨h, s, a⟩ ↦
    {ω | ∃ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ M * T),
      (∑ j ∈ Finset.range n,
        if hj : j < M * T then (if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0) else 0) >
      (9 / 8 : ℝ) * (n : ℝ) * E.epsP + 11 * betaCommon nS nA H δ n}
  have hsub : (eventCommon E hH hM hT δ s₀ initPolicy)ᶜ ⊆ ⋃ idx : Fin H × S × A, badAt idx := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    apply hω
    intro t h s a N hNpos
    have hgood := hnot ⟨h, s, a⟩
    dsimp only [badAt] at hgood
    simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hgood
    rcases epGlobalCnt_le_mul_episodes E hH hM hT hδ0 hδ1 s₀ initPolicy ω t h s a with
      ⟨hinv, hNle⟩
    have hsum1 : ∑ s'' : S, (execAt E hH hM hT δ s₀ initPolicy
        (t.1 * (M * H)) ω).epochGlobalTransCnt h s a s'' = N := hinv.2.2.2.2.2.2.2.2.1 h s a
    have hcom_cnt := hinv.2.2.2.2.2.2.2.2.2.1 h s a
    have hsum2 : ∑ s'' : S, (execAt E hH hM hT δ s₀ initPolicy
        (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' = N := by
      have h2 : ∑ s'' : S,
          ((Finset.range N).filter fun j ↦
            (if hj : j < M * T then ω.commonNext h s a ⟨j, hj⟩ else s) = s'').card = N := by
        simpa using Finset.sum_card_fiberwise_eq_card_filter
          (s := Finset.range N) (t := (Finset.univ : Finset S))
          (g := fun j ↦ if hj : j < M * T then ω.commonNext h s a ⟨j, hj⟩ else s)
      calc
        ∑ s'' : S, (execAt E hH hM hT δ s₀ initPolicy
            (t.1 * (M * H)) ω).epochCommonTransCnt h s a s''
            = ∑ s'' : S, ((Finset.range N).filter fun j ↦
                (if hj : j < M * T then ω.commonNext h s a ⟨j, hj⟩ else s) = s'').card := by
              refine Finset.sum_congr rfl fun s'' _ ↦ ?_
              rw [hcom_cnt s'']
              change ((Finset.range N).filter _).card = _
              congr 1; ext j
              simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
              intro hjN
              have hjMT : j < M * T := lt_of_lt_of_le hjN hNle
              simp [hjMT]
        _ = N := h2
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hl1_eq : pmfL1Dist (epEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
        (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) =
        (∑ s'' : S, |((execAt E hH hM hT δ s₀ initPolicy
            (t.1 * (M * H)) ω).epochGlobalTransCnt h s a s'' : ℝ) -
          ((execAt E hH hM hT δ s₀ initPolicy
            (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' : ℝ)|) / (N : ℝ) := by
      rw [pmfL1Dist_eq_sum, epEmpKernel_eq, epCommonEmpKernel_eq]
      simp_rw [empPMFOfCounts_toReal_of_pos (hsum1.symm ▸ hNpos),
        empPMFOfCounts_toReal_of_pos (hsum2.symm ▸ hNpos), hsum1, hsum2, ← sub_div, abs_div,
        abs_of_pos hNposR, ← Finset.sum_div]
    have htv_coin : ∑ s'' : S, |((execAt E hH hM hT δ s₀ initPolicy
            (t.1 * (M * H)) ω).epochGlobalTransCnt h s a s'' : ℝ) -
          ((execAt E hH hM hT δ s₀ initPolicy
            (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' : ℝ)| ≤
        2 * ∑ j ∈ Finset.range N,
          if hj : j < M * T then (if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0) else 0 :=
      hinv.2.2.2.2.2.2.2.2.2.2.1 h s a
    have hcoin_le := hgood N hNpos hNle
    rw [pmfTVDist_eq_half_l1, hl1_eq]
    have h1 : (∑ s'' : S, |((execAt E hH hM hT δ s₀ initPolicy
          (t.1 * (M * H)) ω).epochGlobalTransCnt h s a s'' : ℝ) -
        ((execAt E hH hM hT δ s₀ initPolicy
          (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' : ℝ)|) / (N : ℝ) / 2 ≤
        (∑ j ∈ Finset.range N,
          if hj : j < M * T then (if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0) else 0) /
          (N : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hNposR]
      nlinarith
    have h2 : (∑ j ∈ Finset.range N,
        if hj : j < M * T then (if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0) else 0) /
          (N : ℝ) ≤
        (9 / 8 : ℝ) * E.epsP + 11 * betaCommon nS nA H δ N / (N : ℝ) := by
      rw [div_le_iff₀ hNposR]
      have hr : ((9 / 8 : ℝ) * E.epsP + 11 * betaCommon nS nA H δ N / (N : ℝ)) * (N : ℝ) =
          (9 / 8 : ℝ) * (N : ℝ) * E.epsP + 11 * betaCommon nS nA H δ N := by
        field_simp [hNposR.ne']
      linarith
    exact h1.trans h2
  have hbad_le : ∀ idx : Fin H × S × A, tapeMeasure E T (badAt idx) ≤ ENNReal.ofReal δ' := by
    rintro ⟨h, s, a⟩
    let μ := tapeMeasure E T
    let X : ℕ → FedTape S A H M T → ℝ := fun j ω ↦
      if hj : j < M * T then (if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0) else 0
    let 𝒢 : Filtration ℕ
        (instMeasurableSpaceFedTape (S := S) (A := A) (H := H) (M := M) (T := T)) :=
      { seq n := ⨆ (k : Fin (M * T)) (_ : k.1 < n),
          MeasurableSpace.comap (fun ω : FedTape S A H M T ↦
            if ω.mixCoin h s a k then (1 : ℝ) else 0) inferInstance
        mono' i j hij := iSup_le fun k ↦ iSup_le fun hk ↦
          le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
        le' _ := le_top }
    have hX_meas : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (X j) := by
      intro j
      by_cases hj : j < M * T
      · have heq : X j = fun ω ↦ if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0 := by
          funext ω; simp [X, hj]
        rw [heq]
        refine (Measurable.stronglyMeasurable ?_).mono
          (le_iSup₂_of_le ⟨j, hj⟩ (Nat.lt_succ_self j) le_rfl)
        exact comap_measurable _
      · have heq : X j = 0 := by funext ω; simp [X, hj]
        rw [heq]; exact stronglyMeasurable_const
    have hX_bern : ∀ j, ∀ᵐ ω ∂μ, X j ω = 0 ∨ X j ω = 1 := fun j ↦
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X]; split_ifs <;> simp
    have hmean : ∀ j < M * T, μ[X j | 𝒢 j] =ᵐ[μ] fun _ ↦ E.epsP := by
      intro j hj
      have hind := mixCoin_iIndepFun E T h s a
      have hXeq : X j = fun ω ↦ if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0 := by
        funext ω; simp [X, hj]
      have hind_j : Indep (MeasurableSpace.comap (X j) inferInstance) (𝒢 j) μ := by
        rw [hXeq]
        have hdisj : Disjoint ({⟨j, hj⟩} : Set (Fin (M * T))) {k : Fin (M * T) | k.1 < j} := by
          rw [Set.disjoint_singleton_left]; exact lt_irrefl j
        simpa [𝒢, iSup_singleton] using
          indep_iSup_of_disjoint (fun _ ↦ le_top) hind.1 hdisj
      have hce := condExp_indep_eq (le_top : MeasurableSpace.comap (X j) inferInstance ≤ ⊤)
        (𝒢.le j) (comap_measurable (X j)).stronglyMeasurable hind_j
      have hint : ∫ ω, X j ω ∂μ = E.epsP := by
        rw [hXeq]
        have hlaw := hind.2 ⟨j, hj⟩
        have h1 : ∫ ω, (if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0) ∂μ =
            ∫ y, y ∂(μ.map fun ω ↦ if ω.mixCoin h s a ⟨j, hj⟩ then (1 : ℝ) else 0) :=
          (integral_map measurable_from_top.aemeasurable
            measurable_id.aestronglyMeasurable).symm
        rw [h1, hlaw, integral_pmf_map_toMeasure]
        simp [pmfExpect_eq_sum, bernoulliPMF_toReal]
      filter_upwards [hce] with ω hω
      simpa [hint] using hω
    have hmean_all : ∀ᵐ ω ∂μ, ∀ j < M * T, μ[X j | 𝒢 j] ω = E.epsP := by
      have hfin : ∀ j ∈ Finset.range (M * T), ∀ᵐ ω ∂μ, μ[X j | 𝒢 j] ω = E.epsP :=
        fun j hj ↦ hmean j (Finset.mem_range.mp hj)
      filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (M * T)))).mpr hfin]
        with ω hω j hj
      exact hω j (Finset.mem_range.mpr hj)
    let NullM : Set (FedTape S A H M T) := {ω | ¬ ∀ j < M * T, μ[X j | 𝒢 j] ω = E.epsP}
    have hNullM : μ NullM = 0 := by simpa [NullM, ae_iff] using hmean_all
    have hsub_b : badAt ⟨h, s, a⟩ ⊆
        {ω | ∃ n ≥ 1,
          |∑ j ∈ Finset.range n, (X j ω - μ[X j | 𝒢 j] ω)| >
            (1 / 8) * (∑ j ∈ Finset.range n, μ[X j | 𝒢 j] ω) +
              11 * Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ')} ∪ NullM := by
      intro ω hω
      by_cases hnω : ω ∈ NullM
      · exact Or.inr hnω
      · left
        have hmω : ∀ j < M * T, μ[X j | 𝒢 j] ω = E.epsP := by simpa [NullM] using hnω
        rcases hω with ⟨n, hn1, hnle, hgt⟩
        refine ⟨n, hn1, ?_⟩
        have hPsum : ∑ j ∈ Finset.range n, μ[X j | 𝒢 j] ω = (n : ℝ) * E.epsP := by
          have : ∑ j ∈ Finset.range n, μ[X j | 𝒢 j] ω = ∑ _j ∈ Finset.range n, E.epsP :=
            Finset.sum_congr rfl fun j hj ↦ hmω j (lt_of_lt_of_le (Finset.mem_range.mp hj) hnle)
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hlog_le : Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ') ≤
            betaCommon nS nA H δ n := by
          rw [betaCommon_eq]
          have hmul : 4 * Real.exp 1 * (2 * (n : ℝ) + 1) / δ' =
              (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) / δ) *
                (4 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
            dsimp only [δ']; field_simp [hden_pos.ne', hδ0.ne']
          rw [hmul, Real.log_mul (by positivity) (by positivity)]
          have h46 : Real.log (4 * Real.exp 1 * (2 * (n : ℝ) + 1)) ≤
              Real.log (6 * Real.exp 1 * (2 * (n : ℝ) + 1)) := by
            refine Real.log_le_log (by positivity) ?_
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith [Real.exp_pos 1]
          linarith
        have hsum_sub : ∑ j ∈ Finset.range n, (X j ω - μ[X j | 𝒢 j] ω) =
            (∑ j ∈ Finset.range n, X j ω) - (n : ℝ) * E.epsP := by
          rw [Finset.sum_sub_distrib, hPsum]
        rw [hPsum, hsum_sub]
        have hle_abs : (∑ j ∈ Finset.range n, X j ω) - (n : ℝ) * E.epsP ≤
            |(∑ j ∈ Finset.range n, X j ω) - (n : ℝ) * E.epsP| := le_abs_self _
        dsimp only [X] at hle_abs
        linarith
    have hbern := bernoulli_deviation_inequality hX_meas hX_bern hδ'0
    calc
      μ (badAt ⟨h, s, a⟩) ≤ μ (_ ∪ NullM) := measure_mono hsub_b
      _ ≤ _ + μ NullM := measure_union_le _ _
      _ ≤ ENNReal.ofReal δ' := by rw [hNullM, add_zero]; exact hbern
  have hcard : (Fintype.card (Fin H × S × A) : ℝ) * δ' = δ / 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    dsimp only [δ', nS, nA]
    field_simp [hden_pos.ne']
  calc
    tapeMeasure E T (eventCommon E hH hM hT δ s₀ initPolicy)ᶜ
        ≤ tapeMeasure E T (⋃ idx : Fin H × S × A, badAt idx) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((Fintype.card (Fin H × S × A) : ℝ) * δ') :=
      measure_iUnion_fintype_ofReal_le (tapeMeasure E T) badAt hbad_le
    _ = ENNReal.ofReal (δ / 6) := by rw [hcard]

/-! ### Event `E^⋆(δ)` (Repaired with Horizon Factor `H` and `M * T` Union Bound) -/

/-- Favorable event `E^⋆(δ)` (Lemma C.1, repaired): for every episode `t` and `(h, s, a)` with
`2 ≤ N = N_{(r_t), h}(s, a)`, the virtual common empirical expectation of `V^{c,⋆}_{h+1}` lies
within the scaled two-sided Empirical Bernstein confidence interval. -/
@[expose] def eventStar (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    (δ : ℝ) (s₀ : Fin T → S) (initPolicy : Policy S A H) : Set (FedTape S A H M T) :=
  {ω | ∀ (t : Fin T) (h : Fin H) (s : S) (a : A),
    let N := epGlobalCnt E hH hM hT δ s₀ initPolicy ω t h s a
    2 ≤ N →
    |pmfExpect (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
        ((E.commonMDP hM).optValueFunc h.succ) -
      pmfExpect (E.commonKernel h s a) ((E.commonMDP hM).optValueFunc h.succ)| ≤
      Real.sqrt (2 * pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a)
        ((E.commonMDP hM).optValueFunc h.succ) *
        betaStar (Fintype.card S) (Fintype.card A) H M T δ / ((N : ℝ) - 1)) +
      7 * (H : ℝ) * betaStar (Fintype.card S) (Fintype.card A) H M T δ / (3 * ((N : ℝ) - 1))}

/-- **Lemma C.1 (`E^⋆(δ)`)**: `P[(E^⋆(δ))ᶜ] ≤ δ / 6`. -/
theorem eventStar_compl_le (E : FederatedMDP S A H M) (hH : 0 < H) (hM : 0 < M) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s₀ : Fin T → S) (initPolicy : Policy S A H) :
    tapeMeasure E T (eventStar E hH hM hT δ s₀ initPolicy)ᶜ ≤ ENNReal.ofReal (δ / 6) := by
  let nS := Fintype.card S
  let nA := Fintype.card A
  have hS : 0 < nS := Fintype.card_pos
  have hA : 0 < nA := Fintype.card_pos
  let δ' : ℝ := δ / (6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ))
  have hden_pos : (0 : ℝ) < 6 * (nS : ℝ) * (nA : ℝ) * (H : ℝ) * (M : ℝ) * (T : ℝ) := by positivity
  have hδ'0 : 0 < δ' := div_pos hδ0 hden_pos
  have hlog3 : Real.log (3 / δ') = betaStar nS nA H M T δ := by
    rw [betaStar_eq]
    congr 1
    dsimp only [δ']
    field_simp [hden_pos.ne', hδ0.ne']
    ring
  let badAt : (Fin H × S × A) × Fin (M * T) → Set (FedTape S A H M T) := fun ⟨⟨h, s, a⟩, nIdx⟩ ↦
    let N : ℕ := nIdx.1 + 1
    if hN2 : 2 ≤ N then
      let v : S → ℝ := (E.commonMDP hM).optValueFunc h.succ
      let Y : Fin N → FedTape S A H M T → ℝ := fun j ω ↦
        v (ω.commonNext h s a ⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩)
      {ω | |pmfExpect (E.commonKernel h s a) v - empMean (fun j ↦ Y j ω)| >
        Real.sqrt (2 * empVar (fun j ↦ Y j ω) * betaStar nS nA H M T δ / ((N : ℝ) - 1)) +
          7 * (H : ℝ) * betaStar nS nA H M T δ / (3 * ((N : ℝ) - 1))}
    else ∅
  have hsub : (eventStar E hH hM hT δ s₀ initPolicy)ᶜ ⊆
      ⋃ idx : (Fin H × S × A) × Fin (M * T), badAt idx := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    apply hω
    intro t h s a N hN2
    rcases epGlobalCnt_le_mul_episodes E hH hM hT hδ0 hδ1 s₀ initPolicy ω t h s a with
      ⟨hinv, hNle⟩
    have hNpos : 0 < N := by omega
    let nIdx : Fin (M * T) := ⟨N - 1, by omega⟩
    have hnIdx_eq : nIdx.1 + 1 = N := by dsimp [nIdx]; omega
    have hgood := hnot ⟨⟨h, s, a⟩, nIdx⟩
    dsimp only [badAt] at hgood
    have hN2' : 2 ≤ nIdx.1 + 1 := by omega
    simp only [hN2', ↓reduceDIte, Set.mem_ofPred_eq, not_lt] at hgood
    let X : Fin N → S := fun j ↦ ω.commonNext h s a ⟨j.1, lt_of_lt_of_le j.2 hNle⟩
    have hcom_cnt : ∀ s'' : S, (execAt E hH hM hT δ s₀ initPolicy
        (t.1 * (M * H)) ω).epochCommonTransCnt h s a s'' =
        (Finset.univ.filter fun j : Fin N ↦ X j = s'').card := by
      intro s''
      rw [hinv.2.2.2.2.2.2.2.2.2.1 h s a s'']
      have hbij : (Finset.range N).filter (fun j ↦
            if hj : j < M * T then ω.commonNext h s a ⟨j, hj⟩ = s'' else False) =
          (Finset.univ.filter fun j : Fin N ↦ X j = s'').image Fin.val := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hjN, hcond⟩
          have hjMT : j < M * T := lt_of_lt_of_le hjN hNle
          refine ⟨⟨j, hjN⟩, ?_, rfl⟩
          simpa [X, hjMT] using hcond
        · rintro ⟨⟨j', hj'N⟩, hcond, rfl⟩
          have hjMT : j' < M * T := lt_of_lt_of_le hj'N hNle
          exact ⟨hj'N, by simpa [X, hjMT] using hcond⟩
      change ((Finset.range N).filter _).card = _
      rw [hbij, Finset.card_image_of_injective _ Fin.val_injective]
    let v : S → ℝ := (E.commonMDP hM).optValueFunc h.succ
    have hexp_eq : pmfExpect (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) v =
        empMean (fun j : Fin N ↦ v (X j)) :=
      empPMFOfCounts_expect_eq_empMean hNpos X hcom_cnt v
    have hvar_eq : pmfVar (epCommonEmpKernel E hH hM hT δ s₀ initPolicy ω t h s a) v =
        empVar (fun j : Fin N ↦ v (X j)) :=
      empPMFOfCounts_var_eq_empVar hNpos X hcom_cnt v
    have hmean_rew : empMean (fun j : Fin (nIdx.1 + 1) ↦
        v (ω.commonNext h s a ⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩)) =
        empMean (fun j : Fin N ↦ v (X j)) := by
      rw [empMean_eq_div_sum, empMean_eq_div_sum]
      have hsum_eq : ∑ j : Fin (nIdx.1 + 1),
            v (ω.commonNext h s a ⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩) =
          ∑ j : Fin N, v (X j) :=
        Fintype.sum_equiv (finCongr hnIdx_eq) _ _ fun j ↦ by simp [X]
      rw [hsum_eq, hnIdx_eq]
    have hvar_rew : empVar (fun j : Fin (nIdx.1 + 1) ↦
        v (ω.commonNext h s a ⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩)) =
        empVar (fun j : Fin N ↦ v (X j)) := by
      rw [empVar_eq_div_sum, empVar_eq_div_sum, hmean_rew]
      have hsum_eq : ∑ j : Fin (nIdx.1 + 1),
            (v (ω.commonNext h s a ⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩) -
              empMean (fun k : Fin N ↦ v (X k))) ^ 2 =
          ∑ j : Fin N, (v (X j) - empMean (fun k : Fin N ↦ v (X k))) ^ 2 :=
        Fintype.sum_equiv (finCongr hnIdx_eq) _ _ fun j ↦ by simp [X]
      rw [hsum_eq, hnIdx_eq]
    rw [hmean_rew, hvar_rew, hnIdx_eq] at hgood
    rw [abs_sub_comm, hexp_eq, hvar_eq]
    exact hgood
  have hbad_le : ∀ idx : (Fin H × S × A) × Fin (M * T),
      tapeMeasure E T (badAt idx) ≤ ENNReal.ofReal δ' := by
    rintro ⟨⟨h, s, a⟩, nIdx⟩
    dsimp only [badAt]
    split_ifs with hN2
    · let N : ℕ := nIdx.1 + 1
      let v : S → ℝ := (E.commonMDP hM).optValueFunc h.succ
      let ν : Measure ℝ := ((E.commonKernel h s a).map v).toMeasure
      have hν_prob : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
      let Y : Fin N → FedTape S A H M T → ℝ := fun j ω ↦
        v (ω.commonNext h s a ⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩)
      have hind_full := commonNext_iIndepFun E T h s a v
      have hind_Y : iIndepFun Y (tapeMeasure E T) :=
        hind_full.1.precomp
          (g := fun j : Fin N ↦ (⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩ : Fin (M * T)))
          (fun j₁ j₂ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))
      have hlaw_Y : ∀ j : Fin N, (tapeMeasure E T).map (Y j) = ν :=
        fun j ↦ hind_full.2 ⟨j.1, lt_of_lt_of_le j.2 nIdx.2⟩
      have hbdd_Y : ∀ j : Fin N, ∀ᵐ ω ∂tapeMeasure E T, Y j ω ∈ Set.Icc (0 : ℝ) (H : ℝ) :=
        fun j ↦ Filter.Eventually.of_forall fun ω ↦
          ⟨(E.commonMDP hM).optValueFunc_nonneg h.succ _,
            (E.commonMDP hM).optValueFunc_le_horizon h.succ _⟩
      have hmean_ν : ∫ y, y ∂ν = pmfExpect (E.commonKernel h s a) v :=
        integral_pmf_map_toMeasure (E.commonKernel h s a) v
      have heb := empirical_bernstein_two_sided_scaled hN2 ν Y (fun _ ↦ measurable_from_top)
        hind_Y hlaw_Y (Nat.cast_pos.mpr hH) hbdd_Y hδ'0
      rwa [hmean_ν, hlog3] at heb
    · simp
  have hcard : (Fintype.card ((Fin H × S × A) × Fin (M * T)) : ℝ) * δ' = δ / 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    dsimp only [δ', nS, nA]
    field_simp [hden_pos.ne']
  calc
    tapeMeasure E T (eventStar E hH hM hT δ s₀ initPolicy)ᶜ
        ≤ tapeMeasure E T (⋃ idx : (Fin H × S × A) × Fin (M * T), badAt idx) := measure_mono hsub
    _ ≤ ENNReal.ofReal ((Fintype.card ((Fin H × S × A) × Fin (M * T)) : ℝ) * δ') :=
      measure_iUnion_fintype_ofReal_le (tapeMeasure E T) badAt hbad_le
    _ = ENNReal.ofReal (δ / 6) := by rw [hcard]

end ThreeTapeEvents

/-! ### Formalization Note Counterexamples for Literal `E^c(δ)` and `E^⋆(δ)` -/

/-- **Formalization Note Counterexample (`E^c(δ)` literal `ℓ₁` bound, `main.tex` L1352 & L1427)**:
Using `ℓ₁`-norm instead of total variation distance drops a factor of `2`. On a 2-state, 1-action,
`H = 1, M = 1` federated MDP with `P^c = δ_true`, `P^{ind} = δ_false`, `ε_p = 99 / 100`, `N = 1000`,
and `δ = 1 / 2`, the literal `E^c` `ℓ₁`-bound `‖P̂_N - P̂^c_N‖₁ ≤ (9/8) ε_p + 11 β^c(δ, N) / N`
fails with probability strictly exceeding `δ / 6` (in fact exceeding `9 / 10`). -/
theorem eventCommon_literal_l1_counterexample :
    ∃ (E : FederatedMDP Bool Unit 1 1),
      E.epsP = 99 / 100 ∧
      let N : ℕ := 1000
      let δ : ℝ := 1 / 2
      let pEmp : FedTape Bool Unit 1 1 N → PMF Bool := fun ω ↦
        empPMFOfCounts fun s' ↦
          (Finset.univ.filter fun j : Fin N ↦
            (if ω.mixCoin 0 true () ⟨j.1, by simp⟩ then
              ω.indivNext 0 0 true () j
            else ω.commonNext 0 true () ⟨j.1, by simp⟩) = s').card
      let pCom : FedTape Bool Unit 1 1 N → PMF Bool := fun ω ↦
        empPMFOfCounts fun s' ↦
          (Finset.univ.filter fun j : Fin N ↦
            ω.commonNext 0 true () ⟨j.1, by simp⟩ = s').card
      ENNReal.ofReal (δ / 6) <
        tapeMeasure E N {ω | pmfL1Dist (pEmp ω) (pCom ω) >
          (9 / 8 : ℝ) * E.epsP + 11 * betaCommon 2 1 1 δ N / (N : ℝ)} := by
  let E : FederatedMDP Bool Unit 1 1 :=
    { commonKernel := fun _ _ _ ↦ PMF.pure true
      indivKernel := fun _ _ _ _ ↦ PMF.pure false
      epsP := 99 / 100
      epsP_nonneg := by norm_num
      epsP_lt_one := by norm_num
      agentReward := fun _ _ _ _ ↦ 0
      agentReward_nonneg := fun _ _ _ _ ↦ le_rfl
      agentReward_le_one := fun _ _ _ _ ↦ by norm_num
      epsR := 0
      epsR_nonneg := le_rfl
      epsR_lt_one := by norm_num
      reward_heterogeneity := fun _ _ _ _ _ ↦ by norm_num }
  refine ⟨E, rfl, ?_⟩
  suffices hgen : ∀ (N : ℕ), N = 1000 →
      let δ : ℝ := 1 / 2
      let pEmp : FedTape Bool Unit 1 1 N → PMF Bool := fun ω ↦
        empPMFOfCounts fun s' ↦
          (Finset.univ.filter fun j : Fin N ↦
            (if ω.mixCoin 0 true () ⟨j.1, by simp⟩ then
              ω.indivNext 0 0 true () j
            else ω.commonNext 0 true () ⟨j.1, by simp⟩) = s').card
      let pCom : FedTape Bool Unit 1 1 N → PMF Bool := fun ω ↦
        empPMFOfCounts fun s' ↦
          (Finset.univ.filter fun j : Fin N ↦
            ω.commonNext 0 true () ⟨j.1, by simp⟩ = s').card
      ENNReal.ofReal (δ / 6) <
        tapeMeasure E N {ω | pmfL1Dist (pEmp ω) (pCom ω) >
          (9 / 8 : ℝ) * E.epsP + 11 * betaCommon 2 1 1 δ N / (N : ℝ)} from hgen 1000 rfl
  intro N hN δ pEmp pCom
  have hNpos : 0 < N := by omega
  let μ := tapeMeasure E N
  have hrhs_lt : (9 / 8 : ℝ) * E.epsP + 11 * betaCommon 2 1 1 δ N / (N : ℝ) < (3 / 2 : ℝ) := by
    have he_gt : (271 : ℝ) / 100 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog1 : Real.log (6 * (2 : ℝ) * 1 * 1 / (1 / 2)) < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have : ((271 : ℝ) / 100) ^ 4 < Real.exp 1 ^ 4 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at this
      norm_num at this ⊢; linarith
    have hlog2 : Real.log (6 * Real.exp 1 * (2 * (1000 : ℝ) + 1)) < 11 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have h1 : 6 * Real.exp 1 * (2 * (1000 : ℝ) + 1) < 36018 := by nlinarith
      have h2 : ((271 : ℝ) / 100) ^ 11 < Real.exp 1 ^ 11 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2 ⊢; linarith
    have hbc : betaCommon 2 1 1 δ N < 15 := by
      rw [betaCommon_eq]; dsimp [δ]; rw [hN]; norm_num at hlog1 hlog2 ⊢; linarith
    rw [hN] at hbc ⊢; dsimp [E, δ] at hbc ⊢; linarith
  -- Outside the null set where some `commonNext ≠ true`, `pCom = δ_true`, so
  -- `pmfL1Dist (pEmp ω) (pCom ω) = 2 * (∑_j 1_{mixDraw j = false}) / N`.
  let mixDraw : Fin N → FedTape Bool Unit 1 1 N → Bool := fun j ω ↦
    if ω.mixCoin 0 true () ⟨j.1, by simp⟩ then ω.indivNext 0 0 true () j
    else ω.commonNext 0 true () ⟨j.1, by simp⟩
  let Good : Set (FedTape Bool Unit 1 1 N) :=
    {ω | ∀ j : Fin (1 * N), ω.commonNext 0 true () j = true}
  have hGood_compl_null : μ Goodᶜ = 0 := by
    have hsub : Goodᶜ ⊆
        ⋃ j : Fin (1 * N), {ω : FedTape Bool Unit 1 1 N | ω.commonNext 0 true () j ≠ true} := by
      intro ω hω
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      rcases hω with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    have hlaw := (commonNext_iIndepFun E N 0 true () id).2 j
    have hpre : {ω : FedTape Bool Unit 1 1 N | ω.commonNext 0 true () j ≠ true} =
        (fun ω ↦ id (ω.commonNext 0 true () j)) ⁻¹' {s | s ≠ true} := rfl
    rw [hpre, ← Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, hlaw,
      PMF.map_id, PMF.toMeasure_apply_fintype]
    simp [E, PMF.pure_apply]
  let X : FedTape Bool Unit 1 1 N → ℝ := fun ω ↦
    2 * (∑ j : Fin N, if mixDraw j ω = false then (1 : ℝ) else 0) / (N : ℝ)
  have hX_eq : ∀ ω ∈ Good, pmfL1Dist (pEmp ω) (pCom ω) = X ω := by
    intro ω hcom
    have hcnt_com : ∀ s' : Bool, (Finset.univ.filter fun j : Fin N ↦
        ω.commonNext 0 true () ⟨j.1, by simp⟩ = s').card = if s' = true then N else 0 := by
      intro s'
      have hfilt : (Finset.univ.filter fun j : Fin N ↦
          ω.commonNext 0 true () ⟨j.1, by simp⟩ = s') =
          if s' = true then Finset.univ else ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcom ⟨j.1, by simp⟩]
        cases s' <;> simp
      rw [hfilt]; cases s' <;> simp
    set k : ℕ := (Finset.univ.filter fun j : Fin N ↦ mixDraw j ω = false).card
    have hk_le : k ≤ N := (Finset.card_filter_le _ _).trans (by simp)
    have hcnt_emp_t : (Finset.univ.filter fun j : Fin N ↦ mixDraw j ω = true).card = N - k := by
      have hfilt : (Finset.univ.filter fun j : Fin N ↦ mixDraw j ω = true) =
          (Finset.univ.filter fun j : Fin N ↦ ¬ mixDraw j ω = false) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases mixDraw j ω <;> simp
      rw [hfilt, Finset.filter_not, Finset.card_sdiff]
      simp [k]
    have hsum_e : ∑ s' : Bool, (Finset.univ.filter fun j : Fin N ↦ mixDraw j ω = s').card = N := by
      rw [Fintype.sum_bool, hcnt_emp_t]; change N - k + k = N; omega
    have hsum_c : ∑ s' : Bool, (Finset.univ.filter fun j : Fin N ↦
        ω.commonNext 0 true () ⟨j.1, by simp⟩ = s').card = N := by
      rw [Fintype.sum_bool, hcnt_com true, hcnt_com false]; simp
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [pmfL1Dist_eq_sum, Fintype.sum_bool]
    dsimp only [pEmp, pCom]
    change |(empPMFOfCounts (fun s' ↦ (Finset.univ.filter fun j : Fin N ↦
        mixDraw j ω = s').card) true).toReal -
      (empPMFOfCounts (fun s' ↦ (Finset.univ.filter fun j : Fin N ↦
        ω.commonNext 0 true () ⟨j.1, by simp⟩ = s').card) true).toReal| +
      |(empPMFOfCounts (fun s' ↦ (Finset.univ.filter fun j : Fin N ↦
        mixDraw j ω = s').card) false).toReal -
      (empPMFOfCounts (fun s' ↦ (Finset.univ.filter fun j : Fin N ↦
        ω.commonNext 0 true () ⟨j.1, by simp⟩ = s').card) false).toReal| = X ω
    rw [empPMFOfCounts_toReal_of_pos (hsum_e.symm ▸ hNpos),
      empPMFOfCounts_toReal_of_pos (hsum_c.symm ▸ hNpos),
      empPMFOfCounts_toReal_of_pos (hsum_e.symm ▸ hNpos),
      empPMFOfCounts_toReal_of_pos (hsum_c.symm ▸ hNpos), hsum_e, hsum_c, hcnt_emp_t,
      hcnt_com true, hcnt_com false]
    change |((N - k : ℕ) : ℝ) / (N : ℝ) - ((if true = true then N else 0 : ℕ) : ℝ) / (N : ℝ)| +
      |(k : ℝ) / (N : ℝ) - ((if false = true then N else 0 : ℕ) : ℝ) / (N : ℝ)| = X ω
    simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_zero, zero_div, sub_zero,
      Nat.cast_sub hk_le]
    have h1 : |(((N : ℝ) - (k : ℝ)) / (N : ℝ) - (N : ℝ) / (N : ℝ))| = (k : ℝ) / (N : ℝ) := by
      rw [← sub_div, show ((N : ℝ) - (k : ℝ)) - (N : ℝ) = -(k : ℝ) by ring, neg_div, abs_neg,
        abs_of_nonneg (by positivity)]
    have h2 : |(k : ℝ) / (N : ℝ)| = (k : ℝ) / (N : ℝ) := abs_of_nonneg (by positivity)
    rw [h1, h2]
    have hk_eq : (k : ℝ) = ∑ j : Fin N, if mixDraw j ω = false then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    dsimp only [X]; rw [← hk_eq]; ring
  -- Compute `E[X] = 198 / 100` via `tapePMF_fiber_sum_mixDraw` and apply reverse Markov.
  have hEX : ∫ ω, X ω ∂μ = 198 / 100 := by
    have hfin : ∀ φ : FedTape Bool Unit 1 1 N → ℝ, Integrable φ μ := fun φ ↦ by
      let ω₀ := (tapePMF E N).support_nonempty.some
      refine Integrable.of_bound measurable_from_top.aestronglyMeasurable
        (Finset.univ.sup' ⟨ω₀, Finset.mem_univ _⟩ (fun ω ↦ ‖φ ω‖))
        (Filter.Eventually.of_forall fun ω ↦ Finset.le_sup' (fun ω ↦ ‖φ ω‖) (Finset.mem_univ ω))
    have hrew : X = fun ω ↦ (2 / (N : ℝ)) *
        ∑ j : Fin N, if mixDraw j ω = false then (1 : ℝ) else 0 := by
      funext ω; dsimp only [X]; ring
    rw [hrew, integral_const_mul, integral_finsetSum _ fun _ _ ↦ hfin _]
    have hterm : ∀ j : Fin N,
        ∫ ω, (if mixDraw j ω = false then (1 : ℝ) else 0) ∂μ = 99 / 100 := by
      intro j
      rw [integral_fintype (hfin _)]
      have hmeas_sum : ∑ ω : FedTape Bool Unit 1 1 N,
          μ.real {ω} • (if mixDraw j ω = false then (1 : ℝ) else 0) =
          ∑ ω : FedTape Bool Unit 1 1 N,
            (if (() : Unit) = () then (tapePMF E N ω).toReal *
              (if mixDraw j ω = false then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have hs : μ.real {ω} = (tapePMF E N ω).toReal := by
          dsimp only [μ]; rw [Measure.real, tapeMeasure_eq_toMeasure,
            PMF.toMeasure_apply_singleton _ ω MeasurableSpace.measurableSet_top]
        rw [hs, smul_eq_mul]; simp
      rw [hmeas_sum]
      have hfib := tapePMF_fiber_sum_mixDraw E N (fun _ ↦ ()) () 0 0 true () ⟨j.1, by simp⟩ j
        (fun s : Bool ↦ if s = false then (1 : ℝ) else 0) (fun _ _ _ ↦ Iff.rfl)
      have hsum1 : ∑ ω : FedTape Bool Unit 1 1 N,
          (if (() : Unit) = () then (tapePMF E N ω).toReal else 0) = 1 := by
        simp only [↓reduceIte]
        have h1 := (tapePMF E N).tsum_coe
        rw [tsum_fintype] at h1
        rw [← ENNReal.toReal_sum (fun ω _ ↦ PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
      have hfib' : ∑ ω : FedTape Bool Unit 1 1 N,
            (if (() : Unit) = () then (tapePMF E N ω).toReal *
              (if mixDraw j ω = false then (1 : ℝ) else 0) else 0) =
          1 * pmfExpect (E.agentKernel 0 0 true ()) (fun s : Bool ↦ if s = false then 1 else 0) :=
        hsum1 ▸ hfib
      rw [hfib', one_mul, pmfExpect_eq_sum, Fintype.sum_bool, E.agentKernel_toReal,
        E.agentKernel_toReal]
      simp [E, PMF.pure_apply]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hN]; norm_num
  let Low : Set (FedTape Bool Unit 1 1 N) := {ω | X ω ≤ 3 / 2}
  have hX_le2 : ∀ ω, X ω ≤ 2 := fun ω ↦ by
    dsimp only [X]
    have hle : ∑ j : Fin N,
        (if mixDraw j ω = false then (1 : ℝ) else 0) ≤ (N : ℝ) := by
      calc _ ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (N : ℝ) := by simp
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_le_iff₀ hNposR]; linarith
  have hrev_markov : μ.real Low ≤ 1 / 25 := by
    have hfin : ∀ φ : FedTape Bool Unit 1 1 N → ℝ, Integrable φ μ := fun φ ↦ by
      let ω₀ := (tapePMF E N).support_nonempty.some
      refine Integrable.of_bound measurable_from_top.aestronglyMeasurable
        (Finset.univ.sup' ⟨ω₀, Finset.mem_univ _⟩ (fun ω ↦ ‖φ ω‖))
        (Filter.Eventually.of_forall fun ω ↦ Finset.le_sup' (fun ω ↦ ‖φ ω‖) (Finset.mem_univ ω))
    have hpt : ∀ ω, (1 / 2 : ℝ) * Low.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 2 - X ω := fun ω ↦ by
      by_cases hL : ω ∈ Low
      · simp only [Set.indicator_of_mem hL, mul_one]
        have : X ω ≤ 3 / 2 := hL
        linarith
      · simp only [Set.indicator_of_notMem hL, mul_zero]
        linarith [hX_le2 ω]
    have hint_le := integral_mono ((hfin _).const_mul (1 / 2))
      ((integrable_const (2 : ℝ)).sub (hfin X)) hpt
    dsimp only [Pi.sub_apply] at hint_le
    rw [integral_const_mul, integral_indicator MeasurableSpace.measurableSet_top, setIntegral_const,
      smul_eq_mul, mul_one, integral_sub (integrable_const 2) (hfin X), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hEX] at hint_le
    linarith
  have hGood_low_sub :
      {ω | pmfL1Dist (pEmp ω) (pCom ω) ≤
        (9 / 8 : ℝ) * E.epsP + 11 * betaCommon 2 1 1 δ N / (N : ℝ)} ⊆ Low ∪ Goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ Good
    · left
      change X ω ≤ 3 / 2
      rw [← hX_eq ω hg]
      exact hω.trans hrhs_lt.le
    · exact Or.inr hg
  let Fail : Set (FedTape Bool Unit 1 1 N) :=
    {ω | pmfL1Dist (pEmp ω) (pCom ω) >
      (9 / 8 : ℝ) * E.epsP + 11 * betaCommon 2 1 1 δ N / (N : ℝ)}
  have hFail_compl : Failᶜ = {ω | pmfL1Dist (pEmp ω) (pCom ω) ≤
      (9 / 8 : ℝ) * E.epsP + 11 * betaCommon 2 1 1 δ N / (N : ℝ)} := by
    ext ω; simp [Fail]
  have hcompl_le : μ Failᶜ ≤ ENNReal.ofReal (1 / 25) := by
    calc
      μ Failᶜ ≤ μ (Low ∪ Goodᶜ) := by rw [hFail_compl]; exact measure_mono hGood_low_sub
      _ ≤ μ Low + μ Goodᶜ := measure_union_le _ _
      _ = μ Low := by rw [hGood_compl_null, add_zero]
      _ = ENNReal.ofReal (μ.real Low) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ Low)]
      _ ≤ ENNReal.ofReal (1 / 25) := ENNReal.ofReal_le_ofReal hrev_markov
  have hadd : μ Fail + μ Failᶜ = 1 := by
    rw [← measure_union disjoint_compl_right MeasurableSpace.measurableSet_top,
      Set.union_compl_self, measure_univ]
  have hge : ENNReal.ofReal (24 / 25) ≤ μ Fail := by
    have h1 : ENNReal.ofReal (24 / 25) + ENNReal.ofReal (1 / 25) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h2 : μ Fail + ENNReal.ofReal (1 / 25) ≥ 1 := by
      rw [← hadd]; exact add_le_add_right hcompl_le _
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (by rw [h1]; exact h2)
  refine lt_of_lt_of_le ?_ hge
  refine ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr ?_
  dsimp [δ]; norm_num

/-- **Formalization Note Counterexample (`E^⋆(δ)` missing horizon factor `H`, `main.tex` L1354)**:
In the literal text of `E^⋆(δ)` (`main.tex` L1354 & L1444), the linear Empirical Bernstein term
reads `7 β^⋆(δ) / (N - 1)` without the range factor `H`. On a 2-state, 1-action, `H = 1000, M = 1`
federated MDP with `P^c_0(· | true, ()) = Uniform(Bool)` and absorbing states at `h ≥ 1` with
rewards `1` (at `true`) and `0` (at `false`), for `N = 2` and `δ = 1 / 4`, the empirical variance
vanishes with probability `1 / 2` while `|(P̂^c_0 - P^c_0) V^{c,⋆}_1| = 499.5 > 7 β^⋆_{lit}(δ)`,
violating the literal bound with probability `1 / 2 > δ / 6` (and even `> δ`). -/
theorem eventStar_literal_counterexample :
    ∃ (E : FederatedMDP Bool Unit 1000 1),
      let δ : ℝ := 1 / 4
      let v : Bool → ℝ := (E.commonMDP one_pos).optValueFunc (0 : Fin 1000).succ
      let betaLit : ℝ := Real.log (12 * (2 : ℝ) * 1 * 1000 / δ)
      let Y : Fin 2 → FedTape Bool Unit 1000 1 2 → ℝ := fun j ω ↦
        v (ω.commonNext 0 true () ⟨j.1, by omega⟩)
      ENNReal.ofReal (δ / 6) <
        tapeMeasure E 2 {ω | |empMean (fun j ↦ Y j ω) - pmfExpect (E.commonKernel 0 true ()) v| >
          Real.sqrt (2 * empVar (fun j ↦ Y j ω) * betaLit / ((2 : ℝ) - 1)) +
            7 * betaLit / ((2 : ℝ) - 1)} := by
  let unifBool : PMF Bool :=
    bernoulliPMF (1 / 2) (by norm_num) (by norm_num)
  let E : FederatedMDP Bool Unit 1000 1 :=
    { commonKernel := fun h s _ ↦ if h.1 = 0 then unifBool else PMF.pure s
      indivKernel := fun _ h s _ ↦ if h.1 = 0 then unifBool else PMF.pure s
      epsP := 0
      epsP_nonneg := le_rfl
      epsP_lt_one := by norm_num
      agentReward := fun _ _ s _ ↦ if s then 1 else 0
      agentReward_nonneg := fun _ _ s _ ↦ by split_ifs <;> norm_num
      agentReward_le_one := fun _ _ s _ ↦ by split_ifs <;> norm_num
      epsR := 0
      epsR_nonneg := le_rfl
      epsR_lt_one := by norm_num
      reward_heterogeneity := fun _ _ _ _ _ ↦ by norm_num }
  refine ⟨E, ?_⟩
  intro δ v betaLit Y
  -- Compute `v true = 999` and `v false = 0`.
  have hv_all : ∀ (h : Fin 1001) (s : Bool), 1 ≤ h.1 →
      (E.commonMDP one_pos).optValueFunc h s = if s then ((1000 - h.1 : ℕ) : ℝ) else 0 := by
    refine Fin.reverseInduction ?_ ?_
    · intro s _
      rw [(E.commonMDP one_pos).optValueFunc_last]; simp
    · intro j ih s hj
      rw [(E.commonMDP one_pos).optValueFunc_castSucc]
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun a : Unit ↦ (E.commonMDP one_pos).optQFunc j s a) =
          (E.commonMDP one_pos).optQFunc j s () := by
        refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by cases a; exact le_rfl)
          (Finset.le_sup' _ (Finset.mem_univ ()))
      rw [hsup, (E.commonMDP one_pos).optQFunc_eq_bellman, E.commonMDP_reward, E.commonMDP_kernel]
      have hj0 : j.1 ≠ 0 := by simp only [Fin.val_castSucc] at hj; omega
      have hrew : E.commonReward j s () = if s then 1 else 0 := by
        have habs := E.abs_agentReward_sub_commonReward_le one_pos 0 j s ()
        have h0 : |E.agentReward 0 j s () - E.commonReward j s ()| = 0 :=
          le_antisymm (habs.trans (by simp [E])) (abs_nonneg _)
        have heq := sub_eq_zero.mp (abs_eq_zero.mp h0)
        exact heq.symm
      have hker : E.commonKernel j s () = PMF.pure s := by simp [E, hj0]
      rw [hrew, hker, pmfExpect_pure, ih s (by simp)]
      have hsub : 1000 - j.castSucc.1 = (1000 - j.succ.1) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      cases s
      · simp
      · simp only [↓reduceIte, hsub, Nat.cast_add, Nat.cast_one]; ring
  have hvT : v true = 999 := by
    simpa [v] using hv_all (0 : Fin 1000).succ true (by simp)
  have hvF : v false = 0 := by
    simpa [v] using hv_all (0 : Fin 1000).succ false (by simp)
  have hmean : pmfExpect (E.commonKernel 0 true ()) v = 999 / 2 := by
    have hk : E.commonKernel 0 true () = unifBool := by simp [E]
    rw [hk, pmfExpect_eq_sum, Fintype.sum_bool, hvT, hvF]
    simp [unifBool, bernoulliPMF_toReal]; norm_num
  have hbeta_lt : 7 * betaLit < 84 := by
    have he_gt : (271 : ℝ) / 100 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlog : betaLit < 12 := by
      dsimp only [betaLit, δ]
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hpow : ((271 : ℝ) / 100) ^ 12 < Real.exp 1 ^ 12 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢; linarith
    linarith
  let Diag : Set (FedTape Bool Unit 1000 1 2) :=
    {ω | ω.commonNext 0 true () (0 : Fin (1 * 2)) = true ∧
      ω.commonNext 0 true () (1 : Fin (1 * 2)) = true} ∪
    {ω | ω.commonNext 0 true () (0 : Fin (1 * 2)) = false ∧
      ω.commonNext 0 true () (1 : Fin (1 * 2)) = false}
  have hsub : Diag ⊆
      {ω | |empMean (fun j ↦ Y j ω) - pmfExpect (E.commonKernel 0 true ()) v| >
        Real.sqrt (2 * empVar (fun j ↦ Y j ω) * betaLit / ((2 : ℝ) - 1)) +
          7 * betaLit / ((2 : ℝ) - 1)} := by
    intro ω hω
    change |empMean (fun j ↦ Y j ω) - pmfExpect (E.commonKernel 0 true ()) v| > _
    rcases hω with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hY0 : Y 0 ω = 999 := by
        dsimp only [Y]; change v (ω.commonNext 0 true () 0) = 999; rw [h0, hvT]
      have hY1 : Y 1 ω = 999 := by
        dsimp only [Y]; change v (ω.commonNext 0 true () 1) = 999; rw [h1, hvT]
      have hm : empMean (fun j ↦ Y j ω) = 999 := by
        simp [empMean_eq_div_sum, Fin.sum_univ_two, hY0, hY1]
      have hv0 : empVar (fun j ↦ Y j ω) = 0 := by
        simp [empVar_eq_div_sum, hm, Fin.sum_univ_two, hY0, hY1]
      rw [hm, hv0, hmean]
      norm_num; linarith
    · have hY0 : Y 0 ω = 0 := by
        dsimp only [Y]; change v (ω.commonNext 0 true () 0) = 0; rw [h0, hvF]
      have hY1 : Y 1 ω = 0 := by
        dsimp only [Y]; change v (ω.commonNext 0 true () 1) = 0; rw [h1, hvF]
      have hm : empMean (fun j ↦ Y j ω) = 0 := by
        simp [empMean_eq_div_sum, Fin.sum_univ_two, hY0, hY1]
      have hv0 : empVar (fun j ↦ Y j ω) = 0 := by
        simp [empVar_eq_div_sum, hm, Fin.sum_univ_two, hY0, hY1]
      rw [hm, hv0, hmean]
      norm_num; linarith
  have hDiag_prob : tapeMeasure E 2 Diag = ENNReal.ofReal (1 / 2) := by
    have hind := commonNext_iIndepFun E 2 0 true () id
    have hdisj : Disjoint
        {ω : FedTape Bool Unit 1000 1 2 |
          ω.commonNext 0 true () (0 : Fin (1 * 2)) = true ∧
          ω.commonNext 0 true () (1 : Fin (1 * 2)) = true}
        {ω : FedTape Bool Unit 1000 1 2 |
          ω.commonNext 0 true () (0 : Fin (1 * 2)) = false ∧
          ω.commonNext 0 true () (1 : Fin (1 * 2)) = false} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact absurd (h1.1.symm.trans h2.1) (by decide)
    have hpair : ∀ b : Bool,
        tapeMeasure E 2 {ω : FedTape Bool Unit 1000 1 2 |
          ω.commonNext 0 true () (0 : Fin (1 * 2)) = b ∧
          ω.commonNext 0 true () (1 : Fin (1 * 2)) = b} = ENNReal.ofReal (1 / 4) := by
      intro b
      let j0 : Fin (1 * 2) := 0
      let j1 : Fin (1 * 2) := 1
      have h01 : j0 ≠ j1 := by decide
      have hset : {ω : FedTape Bool Unit 1000 1 2 |
            ω.commonNext 0 true () j0 = b ∧ ω.commonNext 0 true () j1 = b} =
          ⋂ j ∈ ({j0, j1} : Finset (Fin (1 * 2))),
            (fun ω : FedTape Bool Unit 1000 1 2 ↦ id (ω.commonNext 0 true () j)) ⁻¹' {b} := by
        ext ω; simp [j0, j1]
      rw [hset]
      have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind.1) ({j0, j1} : Finset _)
        (sets := fun _ ↦ {b}) (fun _ _ ↦ MeasurableSpace.measurableSet_top)
      rw [hprod, Finset.prod_pair h01]
      have heach : ∀ j : Fin (1 * 2),
          tapeMeasure E 2 ((fun ω : FedTape Bool Unit 1000 1 2 ↦
            id (ω.commonNext 0 true () j)) ⁻¹' {b}) = ENNReal.ofReal (1 / 2) := by
        intro j
        rw [← Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, hind.2 j,
          PMF.map_id, PMF.toMeasure_apply_singleton _ b MeasurableSpace.measurableSet_top]
        have hk : E.commonKernel 0 true () = unifBool := by simp [E]
        rw [hk, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        dsimp only [unifBool]
        rw [bernoulliPMF_toReal]
        cases b <;> norm_num
      rw [heach j0, heach j1, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [measure_union hdisj MeasurableSpace.measurableSet_top, hpair true, hpair false,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [hDiag_prob]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by dsimp [δ]; norm_num)

end Papers.arxiv_2410_22908
