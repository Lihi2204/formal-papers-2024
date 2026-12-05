module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad El-Taha, "On BASTA for
   Discrete-Time Queues", arXiv:2410.05032v1, https://arxiv.org/abs/2410.05032v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_05032.CovarianceASTA

/-!
# Counterexamples for Theorem 3.1 (`thm:cov`)

Formal counterexample on a discrete-time queueing trace demonstrating the exact hypotheses
required in Theorem 3.1 (`thm:cov`, `main.tex`,
`arXiv:2410.05032`):

Theorem 3.1 states that when `λ` and `λ(B)` exist, *"then `π(B)` exists if and only if
`π^{PA}(B)` exists, in which case `λ(B)π^{PA}(B) = λπ^A(B)`."* On a `LAS-IA` discrete-time
queue (`base4OscillatingLAS_IA`) with arrival rate `λ = 1 > 0`, state-`{1}` arrival rate
`λ({1}) = 1 > 0`, and alternating slot-edge states `Z(u) = u mod 2`, the slot-edge limit
`π({1}) = 1/2` exists, whereas the potential-arrival limit `π^{PA}({1})` oscillates between
`> 3/4` and `< 1/4` along `τ = 4^{m+1} - 1` and therefore fails to exist.

## Main declarations

- `Papers.«arxiv-2410.05032».base4OscillatingLAS_IA`: `LAS-IA` simple-arrival queueing trace with
  convergent slot-edge frequency `π({1}) = 1/2` and divergent `π^{PA}({1})`.
- `Papers.«arxiv-2410.05032».thm_cov_edge_exists_but_preArr_diverges`: complete proof that
  `IsSchedulingConsistent .lasIA`, `HasArrivalRate _ 1`, `HasStateArrivalRate _ {1} 1`, and
  `HasEdgeDist _ {1} (1 / 2)` all hold while `¬ ∃ pPreArr, HasPreArrDist _ {1} pPreArr`.

## Source correspondence

- `main.tex` (`arXiv:2410.05032`), Section 3.1, Theorem 3.1
  (`thm:cov`).
-/

public section

namespace Papers.arxiv_2410_05032

open Filter Finset Topology

/-- Pre-potential-arrival state `Z(u^A -) ∈ {0, 1}` alternating on base-4 blocks `[4^m, 4^{m+1})`:
equal to `1` when `⌊log_4 u⌋` is even and `0` when `⌊log_4 u⌋` is odd. -/
def base4BlockState (u : ℕ) : ℕ :=
  if Nat.log 4 u % 2 = 0 then 1 else 0

/-- Concrete `LAS-IA` simple-arrival queueing trace:
- arrivals occur at every slot (`arrInd u = 1`, `arrEpoch k = k`, `arrCount τ = τ`);
- slot-edge state alternates `Z(u) = u mod 2`, so `π({1}) = 1 / 2`;
- early departures at `(u - 1)+` leave pre-arrival and slot-center states equal to
  `base4BlockState u`. -/
def base4OscillatingLAS_IA : SimpleArrivalTrace ℕ where
  edgeState u := u % 2
  centerState := base4BlockState
  preArrState := base4BlockState
  arrEpoch k := k
  arrEventState := base4BlockState
  arrCount τ := τ
  arrEpoch_pos {n} hn := hn
  le_arrCount_iff {n τ} _ := Iff.rfl
  arrInd _ := 1
  arrInd_zero_or_one _ := Or.inr rfl
  arrCount_eq_sum τ := by simp
  arrInd_arrEpoch _ := rfl
  arrEventState_eq_preArrState _ := rfl
  arrEpoch_strictMono _ hjk := hjk

/-- `base4OscillatingLAS_IA` is scheduling-consistent under `LAS-IA`. -/
theorem base4OscillatingLAS_IA_consistent :
    IsSchedulingConsistent .lasIA base4OscillatingLAS_IA.toQueueTrace := by
  intro _ _
  rfl

/-- `base4OscillatingLAS_IA` has arrival rate `λ = 1 > 0`. -/
theorem base4OscillatingLAS_IA_arrivalRate :
    HasArrivalRate base4OscillatingLAS_IA.toQueueTrace 1 := by
  rw [hasArrivalRate_iff]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with τ hτ
  have hne : (τ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ))
  simp [base4OscillatingLAS_IA, div_self hne]

/-- `base4OscillatingLAS_IA` has state-`{1}` arrival rate `λ({1}) = 1 > 0`. -/
theorem base4OscillatingLAS_IA_stateArrivalRate :
    HasStateArrivalRate base4OscillatingLAS_IA.toQueueTrace {1} 1 := by
  rw [hasStateArrivalRate_iff]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with τ hτ
  have hhits : arrTimeHits base4OscillatingLAS_IA.toQueueTrace {1} τ =
      preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} τ := by
    rw [arrTimeHits_apply, arrEventHits_def, preArrTimeCount_def]
    rfl
  have hpos : 0 < preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} τ := by
    rw [preArrTimeCount_def]
    have h1mem : 1 ∈ Icc 1 τ := Finset.mem_Icc.mpr ⟨le_rfl, hτ⟩
    have h1val : Set.indicator ({1} : Set ℕ) (fun _ ↦ (1 : ℝ))
        (base4OscillatingLAS_IA.preArrState 1) = 1 := by
      simp [base4OscillatingLAS_IA, base4BlockState]
    have hsum_le := Finset.single_le_sum
      (f := fun u ↦ Set.indicator ({1} : Set ℕ) (fun _ ↦ (1 : ℝ))
        (base4OscillatingLAS_IA.preArrState u))
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) h1mem
    linarith
  rw [hhits, div_self (ne_of_gt hpos)]

/-- `base4OscillatingLAS_IA` has convergent slot-edge distribution `π({1}) = 1 / 2`. -/
theorem base4OscillatingLAS_IA_edgeDist :
    HasEdgeDist base4OscillatingLAS_IA.toQueueTrace {1} (1 / 2) := by
  rw [hasEdgeDist_iff]
  have hcount : ∀ τ : ℕ,
      edgeTimeCount base4OscillatingLAS_IA.toQueueTrace {1} τ = (((τ + 1) / 2 : ℕ) : ℝ) := by
    intro τ
    induction τ with
    | zero => simp
    | succ k ih =>
      rw [edgeTimeCount_def] at ih ⊢
      have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      by_cases hpar : (k + 1) % 2 = 1
      · have hcast : (((k + 1 + 1) / 2 : ℕ) : ℝ) = (((k + 1) / 2 : ℕ) : ℝ) + 1 := by
          have : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
          exact_mod_cast this
        simp only [base4OscillatingLAS_IA, Set.indicator_apply, Set.mem_singleton_iff, hpar,
          ↓reduceIte, hcast]
        ring
      · have hcast : (((k + 1 + 1) / 2 : ℕ) : ℝ) = (((k + 1) / 2 : ℕ) : ℝ) := by
          have : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
          exact_mod_cast this
        simp only [base4OscillatingLAS_IA, Set.indicator_apply, Set.mem_singleton_iff, hpar,
          ↓reduceIte, hcast, zero_add]
  have hsq : Tendsto (fun τ : ℕ ↦ (((τ + 1) / 2 : ℕ) : ℝ) / (τ : ℝ) - 1 / 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      (a := (1 : ℝ)))
    · filter_upwards [eventually_ge_atTop 1] with τ hτ
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
      have hcast2 : (τ : ℝ) ≤ (((τ + 1) / 2 : ℕ) : ℝ) * 2 := by
        have : τ ≤ (τ + 1) / 2 * 2 := by omega
        exact_mod_cast this
      rw [sub_nonneg, le_div_iff₀ hτpos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with τ hτ
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
      have hcast : (((τ + 1) / 2 : ℕ) : ℝ) * 2 ≤ (τ : ℝ) + 1 := by
        exact_mod_cast Nat.div_mul_le_self (τ + 1) 2
      have hmul : (1 / (τ : ℝ) + 1 / 2) * (τ : ℝ) = 1 + (τ : ℝ) / 2 := by
        field_simp [ne_of_gt hτpos]
      rw [sub_le_iff_le_add, div_le_iff₀ hτpos, hmul]
      linarith
  refine Tendsto.congr' ?_ (by simpa using hsq.add_const (1 / 2 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with τ _
  rw [hcount τ]

private lemma base4BlockState_of_mem_Ico {m u : ℕ} (hlo : 4 ^ m ≤ u) (hhi : u < 4 ^ (m + 1)) :
    base4BlockState u = if m % 2 = 0 then 1 else 0 := by
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow m 4 (by norm_num)) hlo
  have hlog : Nat.log 4 u = m := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    exact ⟨hlo, hhi⟩
  simp [base4BlockState, hlog]

private lemma preArrTimeCount_at_base4_even (m : ℕ) (hm : m % 2 = 0) :
    (3 : ℝ) / 4 <
      preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} (4 ^ (m + 1) - 1) /
        ((4 ^ (m + 1) - 1 : ℕ) : ℝ) := by
  have hpow_ge : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
  have hsub_Icc : Icc (4 ^ m) (4 ^ (m + 1) - 1) ⊆ Icc 1 (4 ^ (m + 1) - 1) :=
    Icc_subset_Icc_left hpow_ge
  have hsum_ge : (3 * (4 ^ m : ℕ) : ℝ) ≤
      preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} (4 ^ (m + 1) - 1) := by
    rw [preArrTimeCount_def]
    calc
      (3 * (4 ^ m : ℕ) : ℝ)
          = ∑ _u ∈ Icc (4 ^ m) (4 ^ (m + 1) - 1), (1 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              have hcard : 4 ^ (m + 1) - 1 + 1 - 4 ^ m = 3 * 4 ^ m := by
                rw [pow_succ]; omega
              rw [hcard, Nat.cast_mul]
              norm_num
      _ = ∑ u ∈ Icc (4 ^ m) (4 ^ (m + 1) - 1),
            Set.indicator ({1} : Set ℕ) (fun _ ↦ (1 : ℝ))
              (base4OscillatingLAS_IA.preArrState u) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            simp only [Finset.mem_Icc] at hu
            have hst : base4OscillatingLAS_IA.preArrState u = 1 := by
              change base4BlockState u = 1
              simp [base4BlockState_of_mem_Ico hu.1 (by omega), hm]
            simp [hst]
      _ ≤ ∑ u ∈ Icc 1 (4 ^ (m + 1) - 1),
            Set.indicator ({1} : Set ℕ) (fun _ ↦ (1 : ℝ))
              (base4OscillatingLAS_IA.preArrState u) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc
              fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hdenom_pos : (0 : ℝ) < ((4 ^ (m + 1) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 4 ^ (m + 1) - 1 := by
      have : 4 ≤ 4 ^ (m + 1) := by
        calc 4 = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hdenom_cast : ((4 ^ (m + 1) - 1 : ℕ) : ℝ) = 4 * ((4 ^ m : ℕ) : ℝ) - 1 := by
    have h4 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow (m + 1) 4 (by norm_num)
    rw [Nat.cast_sub h4, pow_succ', Nat.cast_mul]
    norm_num
  rw [lt_div_iff₀ hdenom_pos, hdenom_cast]
  linarith

private lemma preArrTimeCount_at_base4_odd (m : ℕ) (hm : m % 2 = 1) :
    preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} (4 ^ (m + 1) - 1) /
        ((4 ^ (m + 1) - 1 : ℕ) : ℝ) < (1 : ℝ) / 4 := by
  have hpow_ge : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
  have hsplit : Icc 1 (4 ^ (m + 1) - 1) =
      Icc 1 (4 ^ m - 1) ∪ Icc (4 ^ m) (4 ^ (m + 1) - 1) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Icc 1 (4 ^ m - 1)) (Icc (4 ^ m) (4 ^ (m + 1) - 1)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_Icc] at hv1 hv2
    omega
  have hsum_le :
      preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} (4 ^ (m + 1) - 1) ≤
        ((4 ^ m - 1 : ℕ) : ℝ) := by
    rw [preArrTimeCount_def, hsplit, Finset.sum_union hdisj]
    have hzero_hi :
        (∑ u ∈ Icc (4 ^ m) (4 ^ (m + 1) - 1),
          Set.indicator ({1} : Set ℕ) (fun _ ↦ (1 : ℝ))
            (base4OscillatingLAS_IA.preArrState u)) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      simp only [Finset.mem_Icc] at hu
      have hst : base4OscillatingLAS_IA.preArrState u = 0 := by
        change base4BlockState u = 0
        have hne0 : m % 2 ≠ 0 := by omega
        simp [base4BlockState_of_mem_Ico hu.1 (by omega), hne0]
      simp [hst]
    rw [hzero_hi, add_zero]
    calc
      (∑ u ∈ Icc 1 (4 ^ m - 1),
          Set.indicator ({1} : Set ℕ) (fun _ ↦ (1 : ℝ))
            (base4OscillatingLAS_IA.preArrState u))
          ≤ ∑ _u ∈ Icc 1 (4 ^ m - 1), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦
              Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
      _ = ((4 ^ m - 1 : ℕ) : ℝ) := by simp
  have hdenom_pos : (0 : ℝ) < ((4 ^ (m + 1) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 4 ^ (m + 1) - 1 := by
      have : 4 ≤ 4 ^ (m + 1) := by
        calc 4 = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hnum_cast : ((4 ^ m - 1 : ℕ) : ℝ) = ((4 ^ m : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hpow_ge]; norm_num
  have hdenom_cast : ((4 ^ (m + 1) - 1 : ℕ) : ℝ) = 4 * ((4 ^ m : ℕ) : ℝ) - 1 := by
    have h4 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow (m + 1) 4 (by norm_num)
    rw [Nat.cast_sub h4, pow_succ', Nat.cast_mul]
    norm_num
  rw [div_lt_iff₀ hdenom_pos, hdenom_cast]
  linarith

/-- **Counterexample to Theorem 3.1 (`thm:cov`) slot-edge existence claim**:
On the `LAS-IA` discrete-time queue `base4OscillatingLAS_IA`, `λ = 1`, `λ({1}) = 1`, and
`π({1}) = 1 / 2` all exist, yet `π^{PA}({1})` fails to exist. -/
theorem thm_cov_edge_exists_but_preArr_diverges :
    IsSchedulingConsistent .lasIA base4OscillatingLAS_IA.toQueueTrace ∧
    HasArrivalRate base4OscillatingLAS_IA.toQueueTrace 1 ∧
    HasStateArrivalRate base4OscillatingLAS_IA.toQueueTrace {1} 1 ∧
    HasEdgeDist base4OscillatingLAS_IA.toQueueTrace {1} (1 / 2) ∧
    ¬ ∃ pPreArr : ℝ, HasPreArrDist base4OscillatingLAS_IA.toQueueTrace {1} pPreArr := by
  refine ⟨base4OscillatingLAS_IA_consistent, base4OscillatingLAS_IA_arrivalRate,
    base4OscillatingLAS_IA_stateArrivalRate, base4OscillatingLAS_IA_edgeDist, ?_⟩
  rintro ⟨pPreArr, hp⟩
  have hpt := hasPreArrDist_iff.mp hp
  by_cases hp_le : pPreArr ≤ 1 / 2
  · have hev_lo : ∀ᶠ τ : ℕ in atTop,
        preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} τ / (τ : ℝ) < 3 / 4 :=
      (tendsto_order.mp hpt).2 (3 / 4) (by linarith)
    rw [Filter.eventually_atTop] at hev_lo
    obtain ⟨N, hN⟩ := hev_lo
    let m := 2 * N
    have hτ_ge : N ≤ 4 ^ (m + 1) - 1 := by
      have : m + 1 ≤ 4 ^ (m + 1) := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
      omega
    linarith [hN (4 ^ (m + 1) - 1) hτ_ge, preArrTimeCount_at_base4_even m (by omega)]
  · push Not at hp_le
    have hev_hi : ∀ᶠ τ : ℕ in atTop,
        (1 : ℝ) / 4 < preArrTimeCount base4OscillatingLAS_IA.toQueueTrace {1} τ / (τ : ℝ) :=
      (tendsto_order.mp hpt).1 (1 / 4) (by linarith)
    rw [Filter.eventually_atTop] at hev_hi
    obtain ⟨N, hN⟩ := hev_hi
    let m := 2 * N + 1
    have hτ_ge : N ≤ 4 ^ (m + 1) - 1 := by
      have : m + 1 ≤ 4 ^ (m + 1) := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
      omega
    linarith [hN (4 ^ (m + 1) - 1) hτ_ge, preArrTimeCount_at_base4_odd m (by omega)]

end Papers.arxiv_2410_05032
