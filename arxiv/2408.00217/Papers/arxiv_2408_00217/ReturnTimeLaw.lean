module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Load
   Balancing in Federated Learning", arXiv:2408.00217 (v1), https://arxiv.org/abs/2408.00217v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2408_00217.MarkovChainModel
public import TauCeti.Probability.MarkovChain.Recurrence

/-!
# Path-Space Return-Time Law, Expectation, and Variance

This module connects the path-space trajectory measure
`markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)` of the decentralized age-based
Markov chain (Section III) to the closed-form return-time moments
`expectedReturnFrom m p 0`, `secondMomentFrom m p 0`, and `returnTimeVariance m p`:

1. **First return time (`ageReturnTime`, `ageReturnTimeReal`)**: defined via
   `MeasureTheory.hittingAfter` starting from time `1` for hitting `{0}`.
2. **Exact return-time PMF (`returnTimePMF`, `markovChainLaw_ageReturnTime_eq_succ`)**:
   proves that `ℙ_0(T_0^+ = r + 1) = ENNReal.ofReal (returnTimePMF m p (r + 1))` by evaluating the
   unique return trajectory prefix via `markovChainLaw_map_prefix_apply_singleton`.
3. **Almost-sure finiteness (`ae_ageReturnTime_ne_top`)**: proves `ℙ_0(T_0^+ ≠ ⊤) = 1` by summing
   the exact PMF over all `r : ℕ`.
4. **Expectation and variance bridge (`integral_returnTime_eq_expectedReturnFrom_zero`,
   `variance_returnTime_eq_returnTimeVariance`)**: proves that the Bochner expectation and
   `ProbabilityTheory.variance` of `ageReturnTimeReal m` under
   `markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)` equal `expectedReturnFrom m p 0`
   and `returnTimeVariance m p` respectively.

## Main declarations

* `Papers.arxiv_2408_00217.ageReturnTime`, `Papers.arxiv_2408_00217.ageReturnTimeReal`.
* `Papers.arxiv_2408_00217.returnTimePMF`,
  `Papers.arxiv_2408_00217.markovChainLaw_ageReturnTime_eq_succ`,
  `Papers.arxiv_2408_00217.ae_ageReturnTime_ne_top`.
* `Papers.arxiv_2408_00217.integral_returnTime_eq_expectedReturnFrom_zero`,
  `Papers.arxiv_2408_00217.variance_returnTime_eq_returnTimeVariance`.

## Source correspondence

* `globecom2024.tex` (`arXiv:2408.00217v1`), Section III, Eqs. (11)–(18): path-space return-time
  law and moment identities.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2408_00217

/-! ### 1. First Return Time on Path Space and Exact Return-Time PMF -/

section ReturnTimePMF

/-- First return time `T_0^+` to state `0` on path space `ℕ → Fin (m + 1)`. -/
noncomputable def ageReturnTime (m : ℕ) (ω : ℕ → Fin (m + 1)) : ℕ∞ :=
  hittingAfter (fun n ω ↦ ω n) {0} 1 ω

/-- Real-valued first return time `(T_0^+).toNat : ℝ` on path space `ℕ → Fin (m + 1)`. -/
noncomputable def ageReturnTimeReal (m : ℕ) (ω : ℕ → Fin (m + 1)) : ℝ :=
  ((ageReturnTime m ω).toNat : ℝ)

theorem measurable_ageReturnTime (m : ℕ) : Measurable (ageReturnTime m) := by
  have hle_meas : ∀ k : ℕ,
      MeasurableSet {ω : ℕ → Fin (m + 1) | ageReturnTime m ω ≤ (k : ℕ∞)} := fun k ↦
    Filtration.piLE.le k _
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (u := fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) (measurableSet_singleton 0) (n := 1) k)
  have heq_meas : ∀ n : ℕ,
      MeasurableSet {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = (n : ℕ∞)} := by
    intro n
    cases n with
    | zero =>
      have h0 :
          {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = ((0 : ℕ) : ℕ∞)} =
            {ω : ℕ → Fin (m + 1) | ageReturnTime m ω ≤ ((0 : ℕ) : ℕ∞)} := by
        ext ω
        simp [nonpos_iff_eq_zero]
      rw [h0]
      exact hle_meas 0
    | succ k =>
      have hs :
          {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = ((k + 1 : ℕ) : ℕ∞)} =
            {ω : ℕ → Fin (m + 1) | ageReturnTime m ω ≤ ((k + 1 : ℕ) : ℕ∞)} \
              {ω : ℕ → Fin (m + 1) | ageReturnTime m ω ≤ (k : ℕ∞)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        cases ageReturnTime m ω with
        | top => simp [-Nat.cast_add, ENat.natCast_ne_top]
        | coe a =>
          simp only [Nat.cast_inj, Nat.cast_le]
          omega
      rw [hs]
      exact (hle_meas (k + 1)).diff (hle_meas k)
  intro s _
  have hpre :
      ageReturnTime m ⁻¹' s =
        ⋃ a ∈ s, {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = a} := by
    ext ω; simp
  rw [hpre]
  refine MeasurableSet.biUnion s.to_countable fun a _ ↦ ?_
  cases a with
  | top =>
    have hcompl :
        {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = ⊤} =
          (⋃ n : ℕ, {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = (n : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases ageReturnTime m ω with
      | top => simp
      | coe a =>
        simp only [ENat.natCast_ne_top, Nat.cast_inj, false_iff, not_forall, not_not]
        exact ⟨a, rfl⟩
    rw [hcompl]
    exact (MeasurableSet.iUnion heq_meas).compl
  | coe n =>
    exact heq_meas n

theorem measurable_ageReturnTimeReal (m : ℕ) : Measurable (ageReturnTimeReal m) :=
  measurable_from_nat.comp (Measurable.of_discrete.comp (measurable_ageReturnTime m))

/-- Canonical finite return trajectory of length `r + 2` starting at `0`, visiting states
`min t m` for `1 ≤ t ≤ r`, and returning to `0` at step `r + 1`. -/
def canonicalReturnPrefix (m r : ℕ) : Fin (r + 2) → Fin (m + 1) :=
  fun i ↦ if i.val = r + 1 then 0 else ⟨min i.val m, by omega⟩

@[simp]
theorem canonicalReturnPrefix_zero (m r : ℕ) : canonicalReturnPrefix m r 0 = 0 := by
  ext
  simp [canonicalReturnPrefix]

@[simp]
theorem canonicalReturnPrefix_last (m r : ℕ) :
    canonicalReturnPrefix m r (Fin.last (r + 1)) = 0 := by
  simp [canonicalReturnPrefix]

theorem canonicalReturnPrefix_of_lt {m r : ℕ} (i : Fin (r + 2)) (hi : i.val < r + 1) :
    canonicalReturnPrefix m r i = ⟨min i.val m, by omega⟩ := by
  unfold canonicalReturnPrefix
  split_ifs with h
  · omega
  · rfl

/-- Exact return-time probability mass function `ℙ_0(T_0^+ = n)` for `n : ℕ`. -/
noncomputable def returnTimePMF (m : ℕ) (p : Fin (m + 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    if r < m then survivalProd m p r * probAt m p r
    else survivalProd m p m * (1 - p (Fin.last m)) ^ (r - m) * p (Fin.last m)

@[simp]
theorem returnTimePMF_zero (m : ℕ) (p : Fin (m + 1) → ℝ) : returnTimePMF m p 0 = 0 := rfl

theorem returnTimePMF_succ (m : ℕ) (p : Fin (m + 1) → ℝ) (r : ℕ) :
    returnTimePMF m p (r + 1) =
      if r < m then survivalProd m p r * probAt m p r
      else survivalProd m p m * (1 - p (Fin.last m)) ^ (r - m) * p (Fin.last m) := rfl

theorem returnTimePMF_nonneg {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (n : ℕ) :
    0 ≤ returnTimePMF m p n := by
  cases n with
  | zero => exact le_rfl
  | succ r =>
    rw [returnTimePMF_succ]
    split_ifs
    · exact mul_nonneg (survivalProd_nonneg hp1 r) (probAt_nonneg hp0 r)
    · exact mul_nonneg
        (mul_nonneg (survivalProd_nonneg hp1 m) (pow_nonneg (by linarith [hp1 (Fin.last m)]) _))
        (hp0 (Fin.last m))

/-- Transition weight along `canonicalReturnPrefix m r` equals `returnTimePMF m p (r + 1)`. -/
private lemma prod_canonicalReturnPrefix {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ) (r : ℕ) :
    (∏ i : Fin (r + 1),
      ageTransitionMatrix m p (canonicalReturnPrefix m r i.castSucc)
        (canonicalReturnPrefix m r i.succ)) =
      returnTimePMF m p (r + 1) := by
  rw [Fin.prod_univ_castSucc]
  have hinit :
      (∏ i : Fin r,
        ageTransitionMatrix m p (canonicalReturnPrefix m r (Fin.castLE (by omega) i))
          (canonicalReturnPrefix m r ⟨i.val + 1, by omega⟩)) =
      if r < m then survivalProd m p r
      else survivalProd m p m * (1 - p (Fin.last m)) ^ (r - m) := by
    induction r with
    | zero =>
      have hm0 : 0 < m := by omega
      simp [hm0]
    | succ r' ih =>
      rw [Fin.prod_univ_castSucc]
      have hcongr :
          (∏ i : Fin r',
            ageTransitionMatrix m p
              (canonicalReturnPrefix m (r' + 1)
                (Fin.castLE (by omega) (i.castSucc : Fin (r' + 1))))
              (canonicalReturnPrefix m (r' + 1)
                ⟨(i.castSucc : Fin (r' + 1)).val + 1, by omega⟩)) =
          ∏ i : Fin r',
            ageTransitionMatrix m p
              (canonicalReturnPrefix m r' (Fin.castLE (by omega) i))
              (canonicalReturnPrefix m r' ⟨i.val + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : canonicalReturnPrefix m (r' + 1)
            (Fin.castLE (by omega) (i.castSucc : Fin (r' + 1))) =
            canonicalReturnPrefix m r' (Fin.castLE (by omega) i) := by
          rw [canonicalReturnPrefix_of_lt (r := r' + 1) _ (by simp; omega),
            canonicalReturnPrefix_of_lt (r := r') _ (by simp)]
          ext
          simp
        have h2 : canonicalReturnPrefix m (r' + 1)
            ⟨(i.castSucc : Fin (r' + 1)).val + 1, by omega⟩ =
            canonicalReturnPrefix m r' ⟨i.val + 1, by omega⟩ := by
          rw [canonicalReturnPrefix_of_lt (r := r' + 1) _ (by simp),
            canonicalReturnPrefix_of_lt (r := r') _ (by simp)]
          ext
          simp
        rw [h1, h2]
      rw [hcongr, ih]
      have hstep :
          ageTransitionMatrix m p
            (canonicalReturnPrefix m (r' + 1) (Fin.castLE (by omega) (Fin.last r')))
            (canonicalReturnPrefix m (r' + 1) ⟨(Fin.last r').val + 1, by omega⟩) =
          1 - p ⟨min r' m, by omega⟩ := by
        have hc1 : canonicalReturnPrefix m (r' + 1) (Fin.castLE (by omega) (Fin.last r')) =
            ⟨min r' m, by omega⟩ := by
          rw [canonicalReturnPrefix_of_lt _ (by simp)]
          rfl
        have hc2 : canonicalReturnPrefix m (r' + 1) ⟨(Fin.last r').val + 1, by omega⟩ =
            ageNextState ⟨min r' m, by omega⟩ := by
          rw [canonicalReturnPrefix_of_lt _ (by simp)]
          ext
          simp only [Fin.val_last, ageNextState_val]
          omega
        rw [hc1, hc2, ageTransitionMatrix_apply_next_of_one_le hm]
      rw [hstep]
      split_ifs with h1 h2 h3
      · rw [survivalProd_succ, probAt_of_lt p (by omega)]
        have hmin : (⟨min r' m, by omega⟩ : Fin (m + 1)) = ⟨r', by omega⟩ := by
          ext; simp [min_eq_left (Nat.le_of_lt h1)]
        rw [hmin]
      · have hrm : r' + 1 = m := by omega
        have hmin : (⟨min r' m, by omega⟩ : Fin (m + 1)) = ⟨r', by omega⟩ := by
          ext; simp [min_eq_left (Nat.le_of_lt h1)]
        rw [hmin, ← probAt_of_lt p (by omega), ← survivalProd_succ, hrm, Nat.sub_self, pow_zero,
          mul_one]
      · omega
      · have hle : m ≤ r' := Nat.not_lt.mp h1
        have hmin : (⟨min r' m, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          ext; simp [min_eq_right hle]
        have hsub : r' + 1 - m = (r' - m) + 1 := by omega
        rw [hmin, hsub, pow_succ]
        ring
  have hlast :
      ageTransitionMatrix m p (canonicalReturnPrefix m r (Fin.last r).castSucc)
        (canonicalReturnPrefix m r (Fin.last r).succ) =
      if r < m then probAt m p r else p (Fin.last m) := by
    have hsucc : (Fin.last r).succ = Fin.last (r + 1) := Fin.succ_last r
    rw [hsucc, canonicalReturnPrefix_last, ageTransitionMatrix_apply_zero_of_one_le hm]
    rw [canonicalReturnPrefix_of_lt _ (by simp)]
    simp only [Fin.val_castSucc, Fin.val_last]
    split_ifs with hrm
    · rw [probAt_of_lt p (by omega)]
      congr 1
      ext
      simp [min_eq_left (Nat.le_of_lt hrm)]
    · congr 1
      ext
      simp [min_eq_right (Nat.not_lt.mp hrm)]
  have hinit' :
      (∏ i : Fin r,
        ageTransitionMatrix m p (canonicalReturnPrefix m r i.castSucc.castSucc)
          (canonicalReturnPrefix m r i.castSucc.succ)) =
      ∏ i : Fin r,
        ageTransitionMatrix m p (canonicalReturnPrefix m r (Fin.castLE (by omega) i))
          (canonicalReturnPrefix m r ⟨i.val + 1, by omega⟩) :=
    Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [hinit', hinit, hlast, returnTimePMF_succ]
  split_ifs with h1
  · ring
  · ring

/-- Any return prefix starting at `0` with positive-probability transitions must equal
`canonicalReturnPrefix m r`. -/
private lemma eq_canonicalReturnPrefix_of_valid {m : ℕ} {p : Fin (m + 1) → ℝ}
    {r : ℕ} {u : Fin (r + 2) → Fin (m + 1)} (hu0 : u 0 = 0)
    (hpos : ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ r) → u ⟨t, by omega⟩ ≠ 0)
    (hlast : u (Fin.last (r + 1)) = 0)
    (hstep : ∀ i : Fin (r + 1), ageTransitionMatrix m p (u i.castSucc) (u i.succ) ≠ 0) :
    u = canonicalReturnPrefix m r := by
  ext i
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hilast | hilt
  · have hi : i = Fin.last (r + 1) := Fin.ext hilast
    rw [hi, hlast, canonicalReturnPrefix_last]
  · rw [canonicalReturnPrefix_of_lt i hilt]
    suffices h : ∀ (k : ℕ) (hk : k ≤ r),
        (u ⟨k, by omega⟩).val = min k m by
      exact h i.val (Nat.lt_succ_iff.mp hilt)
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (r + 2)) = 0 := by ext; rfl
      rw [h0, hu0]
      simp
    | succ k ih =>
      intro hk1
      have hs := hstep ⟨k, by omega⟩
      have hcs : (⟨k, by omega⟩ : Fin (r + 1)).castSucc = ⟨k, by omega⟩ := by ext; rfl
      have hsc : (⟨k, by omega⟩ : Fin (r + 1)).succ = ⟨k + 1, by omega⟩ := by ext; rfl
      rw [hcs, hsc] at hs
      have hne0 : u ⟨k + 1, by omega⟩ ≠ 0 := hpos (k + 1) (by omega) hk1
      have hnext : u ⟨k + 1, by omega⟩ = ageNextState (u ⟨k, by omega⟩) := by
        by_contra hne
        exact hs (ageTransitionMatrix_apply_ne p hne0 hne)
      have hv := congrArg Fin.val hnext
      rw [ageNextState_val, ih (by omega)] at hv
      omega

/-- Characterization of `hittingAfter u {0} 1 ω = r + 1`. -/
private lemma hittingAfter_zero_eq_succ_iff {m : ℕ} (ω : ℕ → Fin (m + 1)) (r : ℕ) :
    hittingAfter (fun n ω ↦ ω n) {0} 1 ω = ((r + 1 : ℕ) : ℕ∞) ↔
      (∀ t : ℕ, 1 ≤ t → t ≤ r → ω t ≠ 0) ∧ ω (r + 1) = 0 := by
  constructor
  · intro h
    refine ⟨fun t ht1 htr h0 ↦ ?_, ?_⟩
    · have hle := hittingAfter_le_of_mem (u := fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) (s := {0})
        (n := 1) (i := t) (ω := ω) ht1 h0
      rw [h] at hle
      have hle' : r + 1 ≤ t := WithTop.coe_le_coe.mp hle
      omega
    · have hne : hittingAfter (fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) {0} 1 ω ≠ ⊤ := by
        rw [h]
        exact WithTop.coe_ne_top
      have hmem := hittingAfter_mem_set_of_ne_top (u := fun n (ω : ℕ → Fin (m + 1)) ↦ ω n)
        (s := {0}) (n := 1) (ω := ω) hne
      have huntop : (hittingAfter (fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) {0} 1 ω).untopA = r + 1 := by
        rw [h]
        rfl
      rw [huntop, Set.mem_singleton_iff] at hmem
      exact hmem
  · rintro ⟨hmiss, hhit⟩
    have hle :
        hittingAfter (fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) {0} 1 ω ≤ ((r + 1 : ℕ) : ℕ∞) :=
      hittingAfter_le_of_mem (u := fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) (s := {0})
        (n := 1) (i := r + 1) (ω := ω) (by omega) hhit
    have hnotlt :
        ¬ hittingAfter (fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) {0} 1 ω < ((r + 1 : ℕ) : ℕ∞) := by
      have hlt_iff :
          hittingAfter (fun n (ω : ℕ → Fin (m + 1)) ↦ ω n) {0} 1 ω <
              ((r + 1 : ℕ) : WithTop ℕ) ↔
            ∃ j ∈ Set.Ico 1 (r + 1), ω j ∈ ({0} : Set (Fin (m + 1))) :=
        hittingAfter_lt_iff
      intro hlt
      obtain ⟨j, hj, hj0⟩ := hlt_iff.mp hlt
      simp only [Set.mem_Ico, Set.mem_singleton_iff] at hj hj0
      exact hmiss j hj.1 (by omega) hj0
    exact le_antisymm hle (not_lt.mp hnotlt)

/-- Exact return-time mass: `ℙ_0(T_0^+ = r + 1) = ENNReal.ofReal (returnTimePMF m p (r + 1))`. -/
theorem markovChainLaw_ageReturnTime_eq_succ {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (r : ℕ) :
    markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)
        {ω | ageReturnTime m ω = ((r + 1 : ℕ) : ℕ∞)} =
      ENNReal.ofReal (returnTimePMF m p (r + 1)) := by
  classical
  set P := markovChainLaw (Measure.dirac (0 : Fin (m + 1))) (ageTransitionKernel hp0 hp1)
  let pref : (ℕ → Fin (m + 1)) → (Fin (r + 2) → Fin (m + 1)) :=
    fun ω i ↦ ω i.1
  have hpref_meas : Measurable pref := by fun_prop
  let good : Finset (Fin (r + 2) → Fin (m + 1)) :=
    Finset.univ.filter fun u ↦
      (∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ r) → u ⟨t, by omega⟩ ≠ 0) ∧
        u (Fin.last (r + 1)) = 0
  have hset :
      {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = ((r + 1 : ℕ) : ℕ∞)} =
        pref ⁻¹' (good : Set (Fin (r + 2) → Fin (m + 1))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, ageReturnTime, Set.mem_preimage, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, good, pref, Fin.val_last]
    exact hittingAfter_zero_eq_succ_iff ω r
  have hbi :
      (good : Set (Fin (r + 2) → Fin (m + 1))) = ⋃ u ∈ good, ({u} : Set _) := by
    ext u
    simp
  rw [hset, ← Measure.map_apply hpref_meas (Finset.measurableSet good), hbi,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)]
  have hterm :
      ∀ u ∈ good,
        (P.map pref) {u} =
          if u = canonicalReturnPrefix m r then ENNReal.ofReal (returnTimePMF m p (r + 1))
          else 0 := by
    intro u hu
    rw [markovChainLaw_map_prefix_apply_singleton (Measure.dirac (0 : Fin (m + 1)))
      (ageTransitionKernel hp0 hp1) (r + 1) u]
    by_cases hu0 : u 0 = 0
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr hu0.symm), Pi.one_apply, one_mul]
      simp_rw [ageTransitionKernel_apply_singleton hp0 hp1]
      have hstoch := isStochasticMatrix_ageTransitionMatrix hp0 hp1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hstoch.nonneg _ _)]
      by_cases hvalid :
          ∀ i : Fin (r + 1), ageTransitionMatrix m p (u i.castSucc) (u i.succ) ≠ 0
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at hu
        have hcan := eq_canonicalReturnPrefix_of_valid hu0 hu.1 hu.2 hvalid
        rw [hcan, prod_canonicalReturnPrefix hm p r]
        simp
      · push Not at hvalid
        obtain ⟨i₀, hi₀⟩ := hvalid
        have hprod0 :
            (∏ i : Fin (r + 1), ageTransitionMatrix m p (u i.castSucc) (u i.succ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
        rw [hprod0, ENNReal.ofReal_zero]
        split_ifs with hcan
        · subst hcan
          rw [prod_canonicalReturnPrefix hm p r] at hprod0
          rw [hprod0, ENNReal.ofReal_zero]
        · rfl
    · have hne0 : (0 : Fin (m + 1)) ≠ u 0 := Ne.symm hu0
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne0), zero_mul]
      have hne_can : u ≠ canonicalReturnPrefix m r := fun hcan ↦
        hu0 (hcan ▸ canonicalReturnPrefix_zero m r)
      simp [hne_can]
  rw [Finset.sum_congr rfl hterm]
  have hcan_mem : canonicalReturnPrefix m r ∈ good := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, canonicalReturnPrefix_last,
      and_true]
    intro t ht1 ht2 h0
    rw [canonicalReturnPrefix_of_lt _ (by simp; omega)] at h0
    have hv := congrArg Fin.val h0
    simp only [Fin.val_zero] at hv
    omega
  rw [Finset.sum_ite_eq' good (canonicalReturnPrefix m r)]
  simp [hcan_mem]

end ReturnTimePMF

/-! ### 2. Almost-Sure Finiteness, Expectation, and Variance of the Return Time -/

section ReturnTimeMomentsBridge

private lemma norm_one_sub_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : ‖1 - x‖ < 1 := by
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- Geometric second-moment series: `∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k = q * (1 + q) / (1 - q) ^ 3`
for `‖q‖ < 1`. -/
private lemma tsum_sq_mul_geometric {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k) = q * (1 + q) / (1 - q) ^ 3 := by
  have hs0 : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_norm_lt_one hq
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable
  have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hq
  have hshift := hs2.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hshift
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add] at hshift
  have heq_shift :
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ (k + 1)) =
        q * (∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k) +
          2 * q * (∑' k : ℕ, (k : ℝ) * q ^ k) + q * (∑' k : ℕ, q ^ k) := by
    have hpt :
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ (k + 1)) =
          fun k : ℕ ↦ q * ((k : ℝ) ^ 2 * q ^ k) +
            (2 * q * ((k : ℝ) * q ^ k) + q * q ^ k) := by
      ext k
      push_cast
      ring
    rw [hpt, Summable.tsum_add (hs2.mul_left q)
      ((hs1.mul_left (2 * q)).add (hs0.mul_left q)),
      Summable.tsum_add (hs1.mul_left (2 * q)) (hs0.mul_left q),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    ring
  have h1q : 1 - q ≠ 0 := by
    intro h
    have hq1 : q = 1 := by linarith
    rw [hq1, norm_one] at hq
    exact lt_irrefl 1 hq
  rw [tsum_geometric_of_norm_lt_one hq,
    (hasSum_coe_mul_geometric_of_norm_lt_one hq).tsum_eq] at heq_shift
  rw [hshift] at heq_shift
  calc
    (∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k) =
        (2 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) / (1 - q) :=
      eq_div_of_mul_eq h1q (by linarith)
    _ = q * (1 + q) / (1 - q) ^ 3 := by
      field_simp [h1q]
      ring

/-- The return-time PMF is summable and sums to `1`. -/
theorem summable_and_tsum_returnTimePMF {m : ℕ} {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    Summable (returnTimePMF m p) ∧ ∑' n : ℕ, returnTimePMF m p n = 1 := by
  have hq : ‖1 - p (Fin.last m)‖ < 1 := norm_one_sub_lt_one hpm (hp1 (Fin.last m))
  have htail_fn :
      (fun k : ℕ ↦ returnTimePMF m p (k + (m + 1))) =
        fun k : ℕ ↦ (survivalProd m p m * p (Fin.last m)) * (1 - p (Fin.last m)) ^ k := by
    ext k
    have hk_eq : k + (m + 1) = (k + m) + 1 := by omega
    rw [hk_eq, returnTimePMF_succ]
    split_ifs
    · omega
    · have hsub : k + m - m = k := by omega
      rw [hsub]
      ring
  have htail_sum : Summable (fun k : ℕ ↦ returnTimePMF m p (k + (m + 1))) := by
    rw [htail_fn]
    exact (summable_geometric_of_norm_lt_one hq).mul_left _
  have hsum : Summable (returnTimePMF m p) :=
    (summable_nat_add_iff (m + 1)).mp htail_sum
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add (m + 1), htail_fn, Finset.sum_range_succ']
  simp only [returnTimePMF_zero, returnTimePMF_succ, add_zero]
  have hpref :
      (∑ r ∈ Finset.range m, if r < m then survivalProd m p r * probAt m p r
        else survivalProd m p m * (1 - p (Fin.last m)) ^ (r - m) * p (Fin.last m)) =
      1 - survivalProd m p m := by
    have hcongr :
        (∑ r ∈ Finset.range m, if r < m then survivalProd m p r * probAt m p r
          else survivalProd m p m * (1 - p (Fin.last m)) ^ (r - m) * p (Fin.last m)) =
        ∑ r ∈ Finset.range m, (survivalProd m p r - survivalProd m p (r + 1)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm := Finset.mem_range.mp hr
      split_ifs
      rw [survivalProd_succ]
      ring
    rw [hcongr, Finset.sum_range_sub' (survivalProd m p) m, survivalProd_zero]
  rw [hpref, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have hsub1 : 1 - (1 - p (Fin.last m)) = p (Fin.last m) := by ring
  rw [hsub1]
  field_simp [hpm.ne']
  ring

/-- Started at `0`, the age-state Markov chain returns to `0` at a finite positive time almost
surely. -/
theorem ae_ageReturnTime_ne_top {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)),
      ageReturnTime m ω ≠ ⊤ := by
  set P := markovChainLaw (Measure.dirac (0 : Fin (m + 1))) (ageTransitionKernel hp0 hp1)
  have hmeas : MeasurableSet {ω : ℕ → Fin (m + 1) | ageReturnTime m ω ≠ ⊤} :=
    (measurable_ageReturnTime m (measurableSet_singleton ⊤)).compl
  have hunion :
      {ω : ℕ → Fin (m + 1) | ageReturnTime m ω ≠ ⊤} =
        ⋃ r : ℕ, {ω | ageReturnTime m ω = ((r + 1 : ℕ) : ℕ∞)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hne
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      have hge1 : 1 ≤ n := by
        have hle : ((1 : ℕ) : ℕ∞) ≤ ageReturnTime m ω :=
          le_hittingAfter (u := fun k (ω : ℕ → Fin (m + 1)) ↦ ω k) (s := {0}) (n := 1) ω
        rw [← hn] at hle
        exact WithTop.coe_le_coe.mp hle
      refine ⟨n - 1, ?_⟩
      rw [← hn]
      congr 1
      omega
    · rintro ⟨r, hr⟩
      rw [hr]
      exact WithTop.coe_ne_top
  have hdisj :
      Pairwise (Function.onFun Disjoint fun r : ℕ ↦
        {ω : ℕ → Fin (m + 1) | ageReturnTime m ω = ((r + 1 : ℕ) : ℕ∞)}) := by
    intro r₁ r₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    have hval := WithTop.coe_injective h2
    omega
  have hp_ne_top : P {ω | ageReturnTime m ω ≠ ⊤} = 1 := by
    rw [hunion, measure_iUnion hdisj fun r ↦
      measurable_ageReturnTime m (measurableSet_singleton _)]
    have hterms :
        (fun r : ℕ ↦ P {ω | ageReturnTime m ω = ((r + 1 : ℕ) : ℕ∞)}) =
          fun r : ℕ ↦ ENNReal.ofReal (returnTimePMF m p (r + 1)) :=
      funext fun r ↦ markovChainLaw_ageReturnTime_eq_succ hm hp0 hp1 r
    rw [hterms]
    obtain ⟨hsum, htsum⟩ := summable_and_tsum_returnTimePMF hp1 hpm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ returnTimePMF_nonneg hp0 hp1 (r + 1))
      ((summable_nat_add_iff 1).mpr hsum)]
    have hshift : (∑' r : ℕ, returnTimePMF m p (r + 1)) = 1 := by
      rw [← htsum, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      simp [returnTimePMF_zero]
    rw [hshift, ENNReal.ofReal_one]
  rw [ae_iff]
  have hcompl :
      {ω : ℕ → Fin (m + 1) | ¬ ageReturnTime m ω ≠ ⊤} =
        {ω : ℕ → Fin (m + 1) | ageReturnTime m ω ≠ ⊤}ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hmeas, hp_ne_top, tsub_self]

/-- The pushforward law of `(ageReturnTime m ω).toNat` has singleton masses `returnTimePMF m p n`.
-/
private lemma map_ageReturnTime_toNat_singleton {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) (n : ℕ) :
    ((markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)).map
      fun ω ↦ (ageReturnTime m ω).toNat) {n} =
      ENNReal.ofReal (returnTimePMF m p n) := by
  set P := markovChainLaw (Measure.dirac (0 : Fin (m + 1))) (ageTransitionKernel hp0 hp1)
  have hmeas : Measurable fun ω : ℕ → Fin (m + 1) ↦ (ageReturnTime m ω).toNat :=
    Measurable.of_discrete.comp (measurable_ageReturnTime m)
  rw [Measure.map_apply hmeas (measurableSet_singleton n)]
  cases n with
  | zero =>
    simp only [returnTimePMF_zero, ENNReal.ofReal_zero]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_ageReturnTime_ne_top hm hp0 hp1 hpm))
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ENat.toNat_eq_zero] at hω
    simp only [Set.mem_ofPred_eq, not_not]
    rcases hω with h0 | htop
    · exfalso
      have hle := le_hittingAfter (u := fun k (ω : ℕ → Fin (m + 1)) ↦ ω k) (s := {0}) (n := 1) ω
      change ((1 : ℕ) : ℕ∞) ≤ ageReturnTime m ω at hle
      rw [h0] at hle
      exact absurd (WithTop.coe_le_coe.mp hle) (by omega)
    · exact htop
  | succ r =>
    have hpre :
        (fun ω : ℕ → Fin (m + 1) ↦ (ageReturnTime m ω).toNat) ⁻¹' {r + 1} =
          {ω | ageReturnTime m ω = ((r + 1 : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have hne : ageReturnTime m ω ≠ ⊤ := by
          intro htop
          rw [htop] at h
          simp at h
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        have hnat : ((k : ℕ) : ℕ∞).toNat = k := ENat.toNat_natCast k
        have hk' : ageReturnTime m ω = (k : ℕ∞) := hk.symm
        rw [hk', hnat] at h
        rw [hk', h]
      · intro h
        rw [h, ENat.toNat_natCast]
    rw [hpre, markovChainLaw_ageReturnTime_eq_succ hm hp0 hp1 r]

/-- First moment of `returnTimePMF m p` equals `expectedReturnFrom m p 0`. -/
theorem summable_and_tsum_nat_mul_returnTimePMF {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    Summable (fun n : ℕ ↦ (n : ℝ) * returnTimePMF m p n) ∧
      (∑' n : ℕ, (n : ℝ) * returnTimePMF m p n) = expectedReturnFrom m p 0 := by
  have hq : ‖1 - p (Fin.last m)‖ < 1 := norm_one_sub_lt_one hpm (hp1 (Fin.last m))
  let c := survivalProd m p m * p (Fin.last m)
  have hs0 := summable_geometric_of_norm_lt_one hq
  have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable
  have htail_fn :
      (fun k : ℕ ↦ ((k + (m + 1) : ℕ) : ℝ) * returnTimePMF m p (k + (m + 1))) =
        fun k : ℕ ↦ c * ((m + 1 : ℝ) * (1 - p (Fin.last m)) ^ k +
          (k : ℝ) * (1 - p (Fin.last m)) ^ k) := by
    ext k
    have hk_eq : k + (m + 1) = (k + m) + 1 := by omega
    rw [hk_eq, returnTimePMF_succ, ite_eq_right fun h ↦ absurd h (by omega)]
    have hsub : k + m - m = k := by omega
    rw [hsub]
    dsimp [c]
    push_cast
    ring
  have htail_sum :
      Summable (fun k : ℕ ↦ ((k + (m + 1) : ℕ) : ℝ) * returnTimePMF m p (k + (m + 1))) := by
    rw [htail_fn]
    exact ((hs0.mul_left (m + 1 : ℝ)).add hs1).mul_left c
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) * returnTimePMF m p n) :=
    (summable_nat_add_iff (m + 1)).mp htail_sum
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add (m + 1), htail_fn, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hpref :
      (∑ r ∈ Finset.range m, ((r + 1 : ℕ) : ℝ) * returnTimePMF m p (r + 1)) =
        1 + (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) -
          (m : ℝ) * survivalProd m p m := by
    have hcongr :
        (∑ r ∈ Finset.range m, ((r + 1 : ℕ) : ℝ) * returnTimePMF m p (r + 1)) =
          ∑ r ∈ Finset.range m,
            (((r + 1 : ℕ) : ℝ) * survivalProd m p r -
              ((r + 1 : ℕ) : ℝ) * survivalProd m p (r + 1)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm := Finset.mem_range.mp hr
      rw [returnTimePMF_succ]
      split_ifs
      rw [survivalProd_succ]
      ring
    rw [hcongr]
    cases m with
    | zero => omega
    | succ m' =>
      have hsplit :
          (∑ r ∈ Finset.range (m' + 1),
            (((r + 1 : ℕ) : ℝ) * survivalProd (m' + 1) p r -
              ((r + 1 : ℕ) : ℝ) * survivalProd (m' + 1) p (r + 1))) =
          (∑ r ∈ Finset.range (m' + 1),
            ((r : ℝ) * survivalProd (m' + 1) p r -
              ((r + 1 : ℕ) : ℝ) * survivalProd (m' + 1) p (r + 1))) +
          ∑ r ∈ Finset.range (m' + 1), survivalProd (m' + 1) p r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        ring
      rw [hsplit, Finset.sum_range_sub' (fun r ↦ (r : ℝ) * survivalProd (m' + 1) p r) (m' + 1),
        Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, survivalProd_zero, Nat.add_sub_cancel]
      ring
  rw [hpref, tsum_mul_left, Summable.tsum_add (hs0.mul_left (m + 1 : ℝ)) hs1,
    tsum_mul_left, tsum_geometric_of_norm_lt_one hq,
    (hasSum_coe_mul_geometric_of_norm_lt_one hq).tsum_eq,
    expectedReturnFrom_zero hm, returnMeanDenominator_def]
  have hsub1 : 1 - (1 - p (Fin.last m)) = p (Fin.last m) := by ring
  rw [hsub1]
  dsimp [c]
  field_simp [hpm.ne']
  ring

/-- Identity splitting the cross-sum in `secondMomentFrom_zero` into state-level survival
weights. -/
theorem two_mul_sum_expectedReturnFrom_succ {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ) :
    2 * (∑ i : Fin m, expectedReturnFrom m p i.succ * survivalProd m p (i.val + 1)) =
      (∑ i ∈ Finset.range (m - 1), 2 * ((i + 1 : ℕ) : ℝ) * survivalProd m p (i + 1)) +
        2 * (m : ℝ) * (survivalProd m p m / p (Fin.last m)) := by
  cases m with
  | zero => omega
  | succ m' =>
    rw [Fin.sum_univ_castSucc, Nat.add_sub_cancel]
    have hprod_eq :
        ∀ (a b : ℕ), a ≤ b →
          (∏ j ∈ Finset.Ico a b, (1 - probAt (m' + 1) p j)) * survivalProd (m' + 1) p a =
            survivalProd (m' + 1) p b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp), mul_assoc, ih, survivalProd_succ]
        ring
    have hterm :
        ∀ i : Fin m',
          expectedReturnFrom (m' + 1) p (i.castSucc : Fin (m' + 1)).succ *
            survivalProd (m' + 1) p ((i.castSucc : Fin (m' + 1)).val + 1) =
            survivalProd (m' + 1) p (i.val + 1) +
              (∑ r ∈ Finset.Ico (i.val + 1) m', survivalProd (m' + 1) p (r + 1)) +
              survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1)) := by
      intro i
      have hisucc : ((i.castSucc : Fin (m' + 1)).succ : Fin (m' + 2)).val < m' + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      rw [expectedReturnFrom_def]
      split_ifs
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
      have hsum_eq :
          (∑ r ∈ Finset.Ico (i.val + 1) m',
            ∏ j ∈ Finset.Icc (i.val + 1) r, (1 - probAt (m' + 1) p j)) *
            survivalProd (m' + 1) p (i.val + 1) =
          ∑ r ∈ Finset.Ico (i.val + 1) m', survivalProd (m' + 1) p (r + 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hir : i.val + 1 ≤ r + 1 := by simp only [Finset.mem_Ico] at hr; omega
        have hIcc_eq :
            Finset.Icc (i.val + 1) r = Finset.Ico (i.val + 1) (r + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc_eq, hprod_eq (i.val + 1) (r + 1) hir]
      rw [add_mul, add_mul, one_mul, hsum_eq, div_mul_eq_mul_div,
        hprod_eq (i.val + 1) (m' + 1) (by omega)]
    have hlast_term :
        expectedReturnFrom (m' + 1) p (Fin.last m').succ *
          survivalProd (m' + 1) p ((Fin.last m').val + 1) =
          survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1)) := by
      have hsucc : (Fin.last m').succ = Fin.last (m' + 1) := Fin.succ_last m'
      rw [hsucc, expectedReturnFrom_last, Fin.val_last]
      ring
    simp_rw [hterm]
    rw [hlast_term, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range (f := fun i ↦ survivalProd (m' + 1) p (i + 1)),
      Fin.sum_univ_eq_sum_range (f := fun i ↦
        ∑ r ∈ Finset.Ico (i + 1) m', survivalProd (m' + 1) p (r + 1))]
    have hswap :
        (∑ i ∈ Finset.range m', ∑ r ∈ Finset.Ico (i + 1) m', survivalProd (m' + 1) p (r + 1)) =
          ∑ r ∈ Finset.range m', (r : ℝ) * survivalProd (m' + 1) p (r + 1) := by
      have hfilt :
          (∑ i ∈ Finset.range m', ∑ r ∈ Finset.Ico (i + 1) m', survivalProd (m' + 1) p (r + 1)) =
            ∑ i ∈ Finset.range m', ∑ r ∈ Finset.range m',
              if i < r then survivalProd (m' + 1) p (r + 1) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him' := Finset.mem_range.mp hi
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm' := Finset.mem_range.mp hr
      rw [← Finset.sum_filter]
      have hf : (Finset.range m').filter (fun i ↦ i < r) = Finset.range r := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hswap]
    have hcomb :
        2 * ((∑ r ∈ Finset.range m', survivalProd (m' + 1) p (r + 1)) +
          ∑ r ∈ Finset.range m', (r : ℝ) * survivalProd (m' + 1) p (r + 1)) =
        ∑ r ∈ Finset.range m', 2 * ((r + 1 : ℕ) : ℝ) * survivalProd (m' + 1) p (r + 1) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast
      ring
    calc
      2 * ((∑ r ∈ Finset.range m', survivalProd (m' + 1) p (r + 1)) +
            (∑ r ∈ Finset.range m', (r : ℝ) * survivalProd (m' + 1) p (r + 1)) +
            (m' : ℝ) * (survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1))) +
            survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1)))
        = 2 * ((∑ r ∈ Finset.range m', survivalProd (m' + 1) p (r + 1)) +
            ∑ r ∈ Finset.range m', (r : ℝ) * survivalProd (m' + 1) p (r + 1)) +
          2 * ((m' + 1 : ℕ) : ℝ) *
            (survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1))) := by
          push_cast
          ring
      _ = (∑ r ∈ Finset.range m',
            2 * ((r + 1 : ℕ) : ℝ) * survivalProd (m' + 1) p (r + 1)) +
          2 * ((m' + 1 : ℕ) : ℝ) *
            (survivalProd (m' + 1) p (m' + 1) / p (Fin.last (m' + 1))) := by
          rw [hcomb]

/-- Second moment of `returnTimePMF m p` equals `secondMomentFrom m p 0`. -/
theorem summable_and_tsum_nat_sq_mul_returnTimePMF {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * returnTimePMF m p n) ∧
      (∑' n : ℕ, (n : ℝ) ^ 2 * returnTimePMF m p n) = secondMomentFrom m p 0 := by
  have hq : ‖1 - p (Fin.last m)‖ < 1 := norm_one_sub_lt_one hpm (hp1 (Fin.last m))
  let c := survivalProd m p m * p (Fin.last m)
  have htail_fn :
      (fun k : ℕ ↦ ((k + (m + 1) : ℕ) : ℝ) ^ 2 * returnTimePMF m p (k + (m + 1))) =
        fun k : ℕ ↦ c * (((m + 1 : ℝ) ^ 2 * (1 - p (Fin.last m)) ^ k) +
          (2 * (m + 1 : ℝ) * ((k : ℝ) * (1 - p (Fin.last m)) ^ k) +
            (k : ℝ) ^ 2 * (1 - p (Fin.last m)) ^ k)) := by
    ext k
    have hk_eq : k + (m + 1) = (k + m) + 1 := by omega
    rw [hk_eq, returnTimePMF_succ, ite_eq_right fun h ↦ absurd h (by omega)]
    have hsub : k + m - m = k := by omega
    rw [hsub]
    dsimp [c]
    push_cast
    ring
  have hs0 := summable_geometric_of_norm_lt_one hq
  have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable
  have hs2 := summable_pow_mul_geometric_of_norm_lt_one 2 hq
  have htail_sum :
      Summable (fun k : ℕ ↦ ((k + (m + 1) : ℕ) : ℝ) ^ 2 * returnTimePMF m p (k + (m + 1))) := by
    rw [htail_fn]
    exact ((hs0.mul_left ((m + 1 : ℝ) ^ 2)).add
      ((hs1.mul_left (2 * (m + 1 : ℝ))).add hs2)).mul_left c
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * returnTimePMF m p n) :=
    (summable_nat_add_iff (m + 1)).mp htail_sum
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add (m + 1), htail_fn, Finset.sum_range_succ']
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero]
  have hpref :
      (∑ r ∈ Finset.range m, ((r + 1 : ℕ) : ℝ) ^ 2 * returnTimePMF m p (r + 1)) =
        1 + (∑ i ∈ Finset.range (m - 1),
              (2 * ((i + 1 : ℕ) : ℝ) + 1) * survivalProd m p (i + 1)) -
          (m : ℝ) ^ 2 * survivalProd m p m := by
    have hcongr :
        (∑ r ∈ Finset.range m, ((r + 1 : ℕ) : ℝ) ^ 2 * returnTimePMF m p (r + 1)) =
          ∑ r ∈ Finset.range m,
            (((r + 1 : ℕ) : ℝ) ^ 2 * survivalProd m p r -
              ((r + 1 : ℕ) : ℝ) ^ 2 * survivalProd m p (r + 1)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm := Finset.mem_range.mp hr
      rw [returnTimePMF_succ]
      split_ifs
      rw [survivalProd_succ]
      ring
    rw [hcongr]
    cases m with
    | zero => omega
    | succ m' =>
      have hsplit :
          (∑ r ∈ Finset.range (m' + 1),
            (((r + 1 : ℕ) : ℝ) ^ 2 * survivalProd (m' + 1) p r -
              ((r + 1 : ℕ) : ℝ) ^ 2 * survivalProd (m' + 1) p (r + 1))) =
          (∑ r ∈ Finset.range (m' + 1),
            ((r : ℝ) ^ 2 * survivalProd (m' + 1) p r -
              ((r + 1 : ℕ) : ℝ) ^ 2 * survivalProd (m' + 1) p (r + 1))) +
          ∑ r ∈ Finset.range (m' + 1), (2 * (r : ℝ) + 1) * survivalProd (m' + 1) p r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast
        ring
      rw [hsplit, Finset.sum_range_sub' (fun r ↦ (r : ℝ) ^ 2 * survivalProd (m' + 1) p r) (m' + 1),
        Finset.sum_range_succ']
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero, zero_add, one_mul, survivalProd_zero, Nat.add_sub_cancel]
      ring
  rw [hpref, tsum_mul_left,
    Summable.tsum_add (hs0.mul_left ((m + 1 : ℝ) ^ 2))
      ((hs1.mul_left (2 * (m + 1 : ℝ))).add hs2),
    Summable.tsum_add (hs1.mul_left (2 * (m + 1 : ℝ))) hs2,
    tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hq, (hasSum_coe_mul_geometric_of_norm_lt_one hq).tsum_eq,
    tsum_sq_mul_geometric hq,
    secondMomentFrom_zero hm, two_mul_sum_expectedReturnFrom_succ hm, secondMomentFrom_last]
  have hsub1 : 1 - (1 - p (Fin.last m)) = p (Fin.last m) := by ring
  rw [hsub1]
  have hsum_comb :
      (∑ i ∈ Finset.range (m - 1), (2 * ((i + 1 : ℕ) : ℝ) + 1) * survivalProd m p (i + 1)) =
        (∑ i ∈ Finset.range (m - 1), survivalProd m p (i + 1)) +
          ∑ i ∈ Finset.range (m - 1), 2 * ((i + 1 : ℕ) : ℝ) * survivalProd m p (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_comb]
  dsimp [c]
  field_simp [hpm.ne']
  ring

/-- `ageReturnTimeReal m` is square-integrable (`MemLp _ 2`) under the path law started at `0`. -/
theorem memLp_two_ageReturnTimeReal {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    MemLp (ageReturnTimeReal m) 2
      (markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)) := by
  have hmeas : Measurable fun ω : ℕ → Fin (m + 1) ↦ (ageReturnTime m ω).toNat :=
    Measurable.of_discrete.comp (measurable_ageReturnTime m)
  rw [memLp_two_iff_integrable_sq (measurable_ageReturnTimeReal m).aestronglyMeasurable]
  have hcomp :
      (fun ω : ℕ → Fin (m + 1) ↦ (ageReturnTimeReal m ω) ^ 2) =
        (fun n : ℕ ↦ (n : ℝ) ^ 2) ∘ fun ω ↦ (ageReturnTime m ω).toNat := rfl
  rw [hcomp,
    ← integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable) hmeas.aemeasurable]
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have hterms :
      (fun n : ℕ ↦
        ENNReal.ofReal ‖(n : ℝ) ^ 2‖ *
          ((markovChainLaw (Measure.dirac (0 : Fin (m + 1))) (ageTransitionKernel hp0 hp1)).map
            fun ω ↦ (ageReturnTime m ω).toNat) {n}) =
      fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ 2 * returnTimePMF m p n) := by
    ext n
    rw [map_ageReturnTime_toNat_singleton hm hp0 hp1 hpm n,
      Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hterms]
  obtain ⟨hsum2, htsum2⟩ := summable_and_tsum_nat_sq_mul_returnTimePMF hm hp1 hpm
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ 2 * returnTimePMF m p n :=
    fun n ↦ mul_nonneg (sq_nonneg _) (returnTimePMF_nonneg hp0 hp1 n)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum2, htsum2]
  exact ENNReal.ofReal_lt_top

/-- Bochner expectation of the return time `T_0^+` started at `0` equals
`expectedReturnFrom m p 0`. -/
theorem integral_returnTime_eq_expectedReturnFrom_zero {m : ℕ} (hm : 1 ≤ m)
    {p : Fin (m + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    (∫ ω, ageReturnTimeReal m ω
        ∂markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)) =
      expectedReturnFrom m p 0 := by
  set P := markovChainLaw (Measure.dirac (0 : Fin (m + 1))) (ageTransitionKernel hp0 hp1)
  have hmeas : Measurable fun ω : ℕ → Fin (m + 1) ↦ (ageReturnTime m ω).toNat :=
    Measurable.of_discrete.comp (measurable_ageReturnTime m)
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) (P.map fun ω ↦ (ageReturnTime m ω).toNat) := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hmeas.aemeasurable]
    exact (memLp_two_ageReturnTimeReal hm hp0 hp1 hpm).integrable one_le_two
  change (∫ ω, (fun n : ℕ ↦ (n : ℝ)) ((ageReturnTime m ω).toNat) ∂P) = expectedReturnFrom m p 0
  rw [← integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_countable hint]
  obtain ⟨_, htsum1⟩ := summable_and_tsum_nat_mul_returnTimePMF hm hp1 hpm
  rw [← htsum1]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.real, map_ageReturnTime_toNat_singleton hm hp0 hp1 hpm n,
    ENNReal.toReal_ofReal (returnTimePMF_nonneg hp0 hp1 n), smul_eq_mul, mul_comm]

/-- Path-space variance of the return time `T_0^+` started at `0` equals
`returnTimeVariance m p`. -/
theorem variance_returnTime_eq_returnTimeVariance {m : ℕ} (hm : 1 ≤ m)
    {p : Fin (m + 1) → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpm : 0 < p (Fin.last m)) :
    variance (ageReturnTimeReal m)
        (markovChainLaw (Measure.dirac 0) (ageTransitionKernel hp0 hp1)) =
      returnTimeVariance m p := by
  set P := markovChainLaw (Measure.dirac (0 : Fin (m + 1))) (ageTransitionKernel hp0 hp1)
  have hmem := memLp_two_ageReturnTimeReal hm hp0 hp1 hpm
  rw [variance_eq_sub hmem]
  have hmeas : Measurable fun ω : ℕ → Fin (m + 1) ↦ (ageReturnTime m ω).toNat :=
    Measurable.of_discrete.comp (measurable_ageReturnTime m)
  have hint2 :
      Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (P.map fun ω ↦ (ageReturnTime m ω).toNat) := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hmeas.aemeasurable]
    exact (memLp_two_iff_integrable_sq
      (measurable_ageReturnTimeReal m).aestronglyMeasurable).mp hmem
  have hE2 :
      (∫ ω, (ageReturnTimeReal m ω) ^ 2 ∂P) = secondMomentFrom m p 0 := by
    have hmap2 :=
      (integral_map (μ := P) (φ := fun ω : ℕ → Fin (m + 1) ↦ (ageReturnTime m ω).toNat)
        (f := fun n : ℕ ↦ (n : ℝ) ^ 2) hmeas.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm
    change (∫ ω, (fun n : ℕ ↦ (n : ℝ) ^ 2) ((ageReturnTime m ω).toNat) ∂P) = secondMomentFrom m p 0
    rw [hmap2, integral_countable hint2]
    obtain ⟨_, htsum2⟩ := summable_and_tsum_nat_sq_mul_returnTimePMF hm hp1 hpm
    rw [← htsum2]
    refine tsum_congr fun n ↦ ?_
    rw [Measure.real, map_ageReturnTime_toNat_singleton hm hp0 hp1 hpm n,
      ENNReal.toReal_ofReal (returnTimePMF_nonneg hp0 hp1 n), smul_eq_mul, mul_comm]
  change (∫ ω, (ageReturnTimeReal m ω) ^ 2 ∂P) -
      (∫ ω, ageReturnTimeReal m ω ∂P) ^ 2 = returnTimeVariance m p
  rw [hE2, integral_returnTime_eq_expectedReturnFrom_zero hm hp0 hp1 hpm, returnTimeVariance_def]

end ReturnTimeMomentsBridge

end Papers.arxiv_2408_00217
