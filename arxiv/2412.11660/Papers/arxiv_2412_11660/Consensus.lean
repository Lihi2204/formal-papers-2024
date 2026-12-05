module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipanwita Thakur, Antonella Guzzo,
   Giancarlo Fortino, Sajal K. Das, "Non-Convex Optimization in Federated Learning via Variance
   Reduction and Adaptive Learning", arXiv:2412.11660, https://arxiv.org/abs/2412.11660.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11660.Variance
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterate and Momentum Consensus Error Bounds for `fedMVR`

Establishes the within-epoch consensus estimates for the client iterates `Δ_t^ω` and client
momentum directions `Δ_t^d` along the two-sided momentum trajectory `fedMVR`.

## Main results

* `Papers.arxiv_2412_11660.sum_iterConsensusErr_le`:
  `L^2 ∑_{t < T} η_t 𝔼[Δ_t^ω] ≤ (1 / 256) ∑_{t < T} η_t 𝔼[Δ_t^d]`.
* `Papers.arxiv_2412_11660.sum_sync_iterConsensusErr_le`:
  `∑_{t < T, (t+1)%E = 0} (1 / (32 E η_t)) 𝔼[Δ_t^ω] ≤ (1 / 16) ∑_{t < T} η_t 𝔼[Δ_t^d]`.
* `Papers.arxiv_2412_11660.sum_momConsensusErr_le`:
  `∑_{t < T} η_t 𝔼[Δ_t^d] ≤ (6 / 256) ∑_{t < T} η_t 𝔼‖d̄_t‖^2 +`
  `12 (E - 1) σ^2 ∑_{t < T} η_t β_t^2 + 6 (E - 1)^2 ζ^2 ∑_{t < T} η_t β_t^2`.
-/

public section

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_11660

section ConsensusBounds

variable {T N b E : ℕ} {V Ξ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ]

/-! ### Synchronization at epoch boundaries -/

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ] in
/-- At every epoch start `t ≤ T` with `t % E = 0`, all clients agree with the average iterate. -/
theorem iter_eq_avgIter_of_mod_eq_zero (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℕ → ℝ) (x₀ : V) (ξ : SampleSpace T N (b * E) Ξ) {t : ℕ} (ht : t ≤ T)
    (hmod : t % E = 0) (i : Fin N) :
    (fedMVR hE g η β x₀ ξ t).iter i = avgIter (fedMVR hE g η β x₀ ξ t) := by
  cases t with
  | zero =>
    rw [fedMVR_zero, avgIter_fedMVRInit hN]
    rfl
  | succ u =>
    have hu : u < T := Nat.lt_of_succ_le ht
    rw [fedMVR_succ hE g η β x₀ ξ hu, iter_fedMVRStep_sync hE g (η u) (β u) hmod,
      avgIter_fedMVRStep hN hE g (η u) (β u)]

private lemma epoch_step_isLocal {E t₀ k : ℕ} (hmod : t₀ % E = 0) (hk : k + 1 < E) :
    (t₀ + k + 1) % E ≠ 0 := by
  have h1 : (t₀ + (k + 1)) % E = (k + 1) % E := by
    rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod]
  rw [Nat.add_assoc, h1, Nat.mod_eq_of_lt hk]
  omega

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ] in
/-- At every epoch start `t ≤ T` with `t % E = 0`, all clients agree with the average momentum. -/
theorem mom_eq_avgMom_of_mod_eq_zero (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℕ → ℝ) (x₀ : V) (ξ : SampleSpace T N (b * E) Ξ) {t : ℕ} (ht : t ≤ T)
    (hmod : t % E = 0) (i : Fin N) :
    (fedMVR hE g η β x₀ ξ t).mom i = avgMom (fedMVR hE g η β x₀ ξ t) := by
  cases t with
  | zero =>
    rw [fedMVR_zero, mom_fedMVRInit, avgMom_fedMVRInit hN]
  | succ u =>
    have hu : u < T := Nat.lt_of_succ_le ht
    have hmom : (fedMVRStep hE g (η u) (β u) u (fedMVR hE g η β x₀ ξ u)
        (ξ ⟨u + 1, Nat.succ_lt_succ hu⟩)).mom = fun _ ↦
        clientAvg fun j ↦
          stormDirection (β u) ((fedMVR hE g η β x₀ ξ u).mom j)
            (batchGrad g j (b * E) le_rfl
              ((fedMVRStep hE g (η u) (β u) u (fedMVR hE g η β x₀ ξ u)
                (ξ ⟨u + 1, Nat.succ_lt_succ hu⟩)).iter j) (ξ ⟨u + 1, Nat.succ_lt_succ hu⟩))
            (batchGrad g j (b * E) le_rfl ((fedMVR hE g η β x₀ ξ u).iter j)
              (ξ ⟨u + 1, Nat.succ_lt_succ hu⟩)) :=
      funext fun k ↦ mom_fedMVRStep_sync hE g (η u) (β u) hmod _ _ k
    rw [fedMVR_succ hE g η β x₀ ξ hu, avgMom_eq, hmom, clientAvg_const hN]

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ] in
/-- Within an epoch starting at `t₀` (`t₀ % E = 0`), for `k < E` and `t₀ + k ≤ T`,
the iterate deviation equals the negated accumulated momentum deviation. -/
theorem iter_sub_avgIter_epoch (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℕ → ℝ) (x₀ : V) (ξ : SampleSpace T N (b * E) Ξ) {t₀ k : ℕ}
    (hmod : t₀ % E = 0) (hk : k < E) (ht : t₀ + k ≤ T) (i : Fin N) :
    let st := fun s ↦ fedMVR hE g η β x₀ ξ s
    (st (t₀ + k)).iter i - avgIter (st (t₀ + k)) =
      -∑ u ∈ Finset.Ico t₀ (t₀ + k), η u • ((st u).mom i - avgMom (st u)) := by
  intro st
  induction k with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, neg_zero]
    dsimp only [st]
    rw [iter_eq_avgIter_of_mod_eq_zero hN hE g η β x₀ ξ (by simpa using ht) hmod i, sub_self]
  | succ k ih =>
    have hk' : k < E := Nat.lt_of_succ_lt hk
    have ht' : t₀ + k < T := by omega
    have hloc : (t₀ + k + 1) % E ≠ 0 := epoch_step_isLocal hmod hk
    have ih' := ih hk' ht'.le
    have hstep : st (t₀ + k + 1) =
        fedMVRStep hE g (η (t₀ + k)) (β (t₀ + k)) (t₀ + k) (st (t₀ + k))
          (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) :=
      fedMVR_succ hE g η β x₀ ξ ht'
    have hsum : Finset.Ico t₀ (t₀ + (k + 1)) =
        insert (t₀ + k) (Finset.Ico t₀ (t₀ + k)) := by
      rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right t₀ k)]
    have hmem : t₀ + k ∉ Finset.Ico t₀ (t₀ + k) := by simp
    rw [hsum, Finset.sum_insert hmem, neg_add]
    have hiter : (st (t₀ + (k + 1))).iter i =
        (st (t₀ + k)).iter i - η (t₀ + k) • (st (t₀ + k)).mom i := by
      rw [← Nat.add_assoc, hstep, iter_fedMVRStep_local hE g _ _ hloc]
    have havg : avgIter (st (t₀ + (k + 1))) =
        avgIter (st (t₀ + k)) - η (t₀ + k) • avgMom (st (t₀ + k)) := by
      rw [← Nat.add_assoc, hstep, avgIter_fedMVRStep hN hE g]
    rw [hiter, havg, smul_sub]
    calc
      ((st (t₀ + k)).iter i - η (t₀ + k) • (st (t₀ + k)).mom i) -
          (avgIter (st (t₀ + k)) - η (t₀ + k) • avgMom (st (t₀ + k)))
          = -(η (t₀ + k) • (st (t₀ + k)).mom i - η (t₀ + k) • avgMom (st (t₀ + k))) +
              ((st (t₀ + k)).iter i - avgIter (st (t₀ + k))) := by abel
      _ = -(η (t₀ + k) • (st (t₀ + k)).mom i - η (t₀ + k) • avgMom (st (t₀ + k))) +
            -∑ u ∈ Finset.Ico t₀ (t₀ + k), η u • ((st u).mom i - avgMom (st u)) := by
            rw [ih']

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ] in
/-- Within an epoch starting at `t₀` (`t₀ % E = 0`), for `k < E` and `t₀ + k ≤ T`,
each client's iterate displacement from epoch start equals `-∑_{u ∈ [t₀, t₀+k)} η_u d_u^{(i)}`. -/
theorem iter_sub_epoch_start (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℕ → ℝ) (x₀ : V) (ξ : SampleSpace T N (b * E) Ξ) {t₀ k : ℕ}
    (hmod : t₀ % E = 0) (hk : k < E) (ht : t₀ + k ≤ T) (i : Fin N) :
    let st := fun s ↦ fedMVR hE g η β x₀ ξ s
    (st (t₀ + k)).iter i - avgIter (st t₀) =
      -∑ u ∈ Finset.Ico t₀ (t₀ + k), η u • (st u).mom i := by
  intro st
  induction k with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, neg_zero]
    dsimp only [st]
    rw [iter_eq_avgIter_of_mod_eq_zero hN hE g η β x₀ ξ (by simpa using ht) hmod i, sub_self]
  | succ k ih =>
    have hk' : k < E := Nat.lt_of_succ_lt hk
    have ht' : t₀ + k < T := by omega
    have hloc : (t₀ + k + 1) % E ≠ 0 := epoch_step_isLocal hmod hk
    have ih' := ih hk' ht'.le
    have hstep : st (t₀ + k + 1) =
        fedMVRStep hE g (η (t₀ + k)) (β (t₀ + k)) (t₀ + k) (st (t₀ + k))
          (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) :=
      fedMVR_succ hE g η β x₀ ξ ht'
    have hsum : Finset.Ico t₀ (t₀ + (k + 1)) =
        insert (t₀ + k) (Finset.Ico t₀ (t₀ + k)) := by
      rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right t₀ k)]
    have hmem : t₀ + k ∉ Finset.Ico t₀ (t₀ + k) := by simp
    rw [hsum, Finset.sum_insert hmem, neg_add]
    have hiter : (st (t₀ + (k + 1))).iter i =
        (st (t₀ + k)).iter i - η (t₀ + k) • (st (t₀ + k)).mom i := by
      rw [← Nat.add_assoc, hstep, iter_fedMVRStep_local hE g _ _ hloc]
    rw [hiter]
    calc
      ((st (t₀ + k)).iter i - η (t₀ + k) • (st (t₀ + k)).mom i) - avgIter (st t₀)
          = -(η (t₀ + k) • (st (t₀ + k)).mom i) + ((st (t₀ + k)).iter i - avgIter (st t₀)) := by
            abel
      _ = -(η (t₀ + k) • (st (t₀ + k)).mom i) +
            -∑ u ∈ Finset.Ico t₀ (t₀ + k), η u • (st u).mom i := by rw [ih']

/-! ### Double-sum helpers over epoch windows -/

/-- Weighted epoch double-sum bound: if `w` is nonnegative and antitone and `a` is nonnegative,
then `∑_{t < T} w t * ∑_{u ∈ [(t/E)*E, t)} a u ≤ (E - 1) ∑_{u < T} w u * a u`. -/
private lemma sum_weighted_epoch_Ico_le (hE : 0 < E) (T : ℕ) {w a : ℕ → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw_anti : ∀ s t, s ≤ t → w t ≤ w s) (ha0 : ∀ s, 0 ≤ a s) :
    ∑ t ∈ Finset.range T, w t * ∑ u ∈ Finset.Ico ((t / E) * E) t, a u ≤
      ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.range T, w u * a u := by
  have hinner : ∀ t ∈ Finset.range T,
      w t * ∑ u ∈ Finset.Ico ((t / E) * E) t, a u =
        ∑ u ∈ Finset.range T, if (t / E) * E ≤ u ∧ u < t then w t * a u else 0 := by
    intro t ht
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    have htT : t < T := Finset.mem_range.mp ht
    constructor
    · intro ⟨h1, h2⟩; exact ⟨lt_trans h2 htT, h1, h2⟩
    · intro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hfilt : ∑ t ∈ Finset.range T, (if (t / E) * E ≤ u ∧ u < t then w t * a u else 0) =
      (∑ t ∈ (Finset.range T).filter (fun t ↦ (t / E) * E ≤ u ∧ u < t), w t) * a u := by
    rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hfilt]
  set S := (Finset.range T).filter (fun t ↦ (t / E) * E ≤ u ∧ u < t)
  have hSsub : S ⊆ Finset.Ico (u + 1) ((u / E + 1) * E) := by
    intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_range] at ht
    rcases ht with ⟨_, h1, h2⟩
    have hdiv_le : u / E ≤ t / E := Nat.div_le_div_right h2.le
    have hdiv_lt : t / E < u / E + 1 := by
      have hu_lt : u < (u / E + 1) * E := by
        rw [Nat.add_mul, Nat.one_mul]
        have hdm := Nat.div_add_mod u E
        rw [Nat.mul_comm] at hdm
        have := Nat.mod_lt u hE
        omega
      have hmul_lt : (t / E) * E < (u / E + 1) * E := lt_of_le_of_lt h1 hu_lt
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hdiv_eq : t / E = u / E := by omega
    have ht_lt : t < (u / E + 1) * E := by
      rw [← hdiv_eq, Nat.add_mul, Nat.one_mul]
      have hdm := Nat.div_add_mod t E
      rw [Nat.mul_comm] at hdm
      have := Nat.mod_lt t hE
      omega
    exact Finset.mem_Ico.mpr ⟨h2, ht_lt⟩
  have hcard : S.card ≤ E - 1 := by
    calc
      S.card ≤ (Finset.Ico (u + 1) ((u / E + 1) * E)).card := Finset.card_le_card hSsub
      _ = (u / E + 1) * E - (u + 1) := Nat.card_Ico _ _
      _ ≤ E - 1 := by
        have hdm := Nat.div_mul_le_self u E
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have hsum_w : ∑ t ∈ S, w t ≤ ((E - 1 : ℕ) : ℝ) * w u := by
    calc
      ∑ t ∈ S, w t ≤ ∑ _t ∈ S, w u := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        simp only [S, Finset.mem_filter] at ht
        exact hw_anti u t ht.2.2.le
      _ = (S.card : ℝ) * w u := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((E - 1 : ℕ) : ℝ) * w u :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hw0 u)
  calc
    (∑ t ∈ S, w t) * a u ≤ (((E - 1 : ℕ) : ℝ) * w u) * a u :=
      mul_le_mul_of_nonneg_right hsum_w (ha0 u)
    _ = ((E - 1 : ℕ) : ℝ) * (w u * a u) := by ring

/-- Synchronization-step epoch double-sum bound: each `u < T` appears in at most one
synchronization window `[(t/E)*E, t)` with `(t + 1) % E = 0`. -/
private lemma sum_sync_epoch_Ico_le (hE : 0 < E) (T : ℕ) {a : ℕ → ℝ} (ha0 : ∀ s, 0 ≤ a s) :
    ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
        ∑ u ∈ Finset.Ico ((t / E) * E) t, a u ≤
      ∑ u ∈ Finset.range T, a u := by
  set Sync := (Finset.range T).filter (fun t ↦ (t + 1) % E = 0)
  have hinner : ∀ t ∈ Sync,
      ∑ u ∈ Finset.Ico ((t / E) * E) t, a u =
        ∑ u ∈ Finset.range T, if (t / E) * E ≤ u ∧ u < t then a u else 0 := by
    intro t ht
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    constructor
    · intro ⟨h1, h2⟩; exact ⟨lt_trans h2 htT, h1, h2⟩
    · intro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set Su := Sync.filter (fun t ↦ (t / E) * E ≤ u ∧ u < t)
  have hSu_sub : Su ⊆ {(u / E + 1) * E - 1} := by
    intro t ht
    simp only [Su, Sync, Finset.mem_filter, Finset.mem_range] at ht
    rcases ht with ⟨⟨_, hsync⟩, h1, h2⟩
    have hdiv_le : u / E ≤ t / E := Nat.div_le_div_right h2.le
    have hdiv_lt : t / E < u / E + 1 := by
      have hu_lt : u < (u / E + 1) * E := by
        rw [Nat.add_mul, Nat.one_mul]
        have hdm := Nat.div_add_mod u E
        rw [Nat.mul_comm] at hdm
        have := Nat.mod_lt u hE
        omega
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 hu_lt)
    have hdiv_eq : t / E = u / E := by omega
    have hmod_t : t % E = E - 1 := by
      have hmlt := Nat.mod_lt t hE
      have h1mod : (t % E + 1) % E = 0 := by
        have := Nat.add_mod t 1 E
        rw [hsync] at this
        simpa [Nat.mod_mod] using this.symm
      by_cases hlt : t % E + 1 < E
      · rw [Nat.mod_eq_of_lt hlt] at h1mod; omega
      · omega
    have ht_eq : t = (u / E + 1) * E - 1 := by
      have hdm := Nat.div_add_mod t E
      rw [hdiv_eq, hmod_t, Nat.mul_comm E (u / E)] at hdm
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Finset.mem_singleton.mpr ht_eq
  have hcard : Su.card ≤ 1 := (Finset.card_le_card hSu_sub).trans (by simp)
  have hcardR : (Su.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  nlinarith [ha0 u]

/-! ### Key Lemma 3: Iterate consensus error bounds -/

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ] in
/-- Pointwise iterate consensus error bound within each epoch:
`Δ_t^ω ≤ (E - 1) ∑_{u ∈ [(t/E)*E, t)} η_u^2 Δ_u^d`. -/
theorem iterConsensusErr_le_epoch_sum (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℕ → ℝ) (x₀ : V) (ξ : SampleSpace T N (b * E) Ξ) {t : ℕ} (ht : t ≤ T) :
    let st := fun s ↦ fedMVR hE g η β x₀ ξ s
    iterConsensusErr (st t) ≤
      ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico ((t / E) * E) t, (η u) ^ 2 * momConsensusErr (st u) := by
  intro st
  set t₀ := (t / E) * E
  set k := t - t₀
  have ht₀_le : t₀ ≤ t := Nat.div_mul_le_self t E
  have hk_eq : t₀ + k = t := Nat.add_sub_of_le ht₀_le
  have hk_lt : k < E := by
    have hdm := Nat.div_add_mod t E
    have hmlt := Nat.mod_lt t hE
    rw [Nat.mul_comm] at hdm
    omega
  have hmod : t₀ % E = 0 := Nat.mul_mod_left (t / E) E
  have hcard_le : ((Finset.Ico t₀ t).card : ℝ) ≤ ((E - 1 : ℕ) : ℝ) := by
    have hc : (Finset.Ico t₀ t).card ≤ E - 1 := by
      rw [Nat.card_Ico]; omega
    exact_mod_cast hc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hclient : ∀ i : Fin N,
      ‖(st t).iter i - avgIter (st t)‖ ^ 2 ≤
        ((E - 1 : ℕ) : ℝ) *
          ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u).mom i - avgMom (st u)‖ ^ 2 := by
    intro i
    have hdev := iter_sub_avgIter_epoch hN hE g η β x₀ ξ hmod hk_lt (hk_eq.symm ▸ ht) i
    rw [hk_eq] at hdev
    rw [hdev, norm_neg]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Ico t₀ t)
      (fun u ↦ η u • ((st u).mom i - avgMom (st u)))
    have hsum_eq : ∑ u ∈ Finset.Ico t₀ t, ‖η u • ((st u).mom i - avgMom (st u))‖ ^ 2 =
        ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u).mom i - avgMom (st u)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsum_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard_le
      (Finset.sum_nonneg fun u _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [iterConsensusErr_eq]
  simp_rw [momConsensusErr_eq]
  calc
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(st t).iter i - avgIter (st t)‖ ^ 2
        ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
            (((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u).mom i - avgMom (st u)‖ ^ 2) := by
          gcongr with i
          exact hclient i
    _ = ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t,
          (η u) ^ 2 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(st u).mom i - avgMom (st u)‖ ^ 2) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Expected iterate consensus error bound within each epoch. -/
theorem integral_iterConsensusErr_le_epoch_sum (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t : ℕ} (ht : t ≤ T) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ∫ ξ, iterConsensusErr (st t ξ) ∂μ ≤
      ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico ((t / E) * E) t,
        (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
  intro st μ
  have hstat_t : Integrable (fun ξ ↦ iterConsensusErr (st t ξ)) μ :=
    (integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ t).2.1
  have hstat_u : ∀ u, Integrable (fun ξ ↦ (η u) ^ 2 * momConsensusErr (st u ξ)) μ := fun u ↦
    (integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ u).2.2.1.const_mul _
  have hrhs_int : Integrable (fun ξ ↦ ((E - 1 : ℕ) : ℝ) *
      ∑ u ∈ Finset.Ico ((t / E) * E) t, (η u) ^ 2 * momConsensusErr (st u ξ)) μ :=
    (integrable_finsetSum _ fun u _ ↦ hstat_u u).const_mul _
  calc
    ∫ ξ, iterConsensusErr (st t ξ) ∂μ
        ≤ ∫ ξ, ((E - 1 : ℕ) : ℝ) *
            ∑ u ∈ Finset.Ico ((t / E) * E) t, (η u) ^ 2 * momConsensusErr (st u ξ) ∂μ :=
          integral_mono hstat_t hrhs_int fun ξ ↦
            iterConsensusErr_le_epoch_sum P.hN hE P.stochGrad η β x₀ ξ ht
    _ = ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico ((t / E) * E) t,
          (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun u _ ↦ hstat_u u]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ integral_const_mul _ _

/-- **Key Lemma 3a**: Weighted sum of expected iterate consensus errors across `T` iterations:
`L^2 ∑_{t < T} η_t 𝔼[Δ_t^ω] ≤ (1 / 256) ∑_{u < T} η_u 𝔼[Δ_u^d]`. -/
theorem sum_iterConsensusErr_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hη_anti : ∀ s t, s ≤ t → η t ≤ η s)
    (hη_le : ∀ s, η s ≤ 1 / (16 * P.L * (E : ℝ)))
    (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1) (x₀ : V) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    P.L ^ 2 * ∑ t ∈ Finset.range T, η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ ≤
      (1 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
  intro st μ
  have hmom0 : ∀ u, 0 ≤ ∫ ξ, momConsensusErr (st u ξ) ∂μ := fun u ↦
    integral_nonneg fun ξ ↦ momConsensusErr_nonneg (st u ξ)
  have hstep1 : ∑ t ∈ Finset.range T, η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ ≤
      ((E - 1 : ℕ) : ℝ) * ∑ t ∈ Finset.range T, η t *
        ∑ u ∈ Finset.Ico ((t / E) * E) t, (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t ≤ T := (Finset.mem_range.mp ht).le
    have h := integral_iterConsensusErr_le_epoch_sum (T := T) hE hb P hη0 hβ0 hβ1 x₀ htT
    calc
      η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
          ≤ η t * (((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico ((t / E) * E) t,
                (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ) :=
            mul_le_mul_of_nonneg_left h (hη0 t)
      _ = ((E - 1 : ℕ) : ℝ) * (η t *
            ∑ u ∈ Finset.Ico ((t / E) * E) t,
              (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ) := by ring
  have hstep2 := sum_weighted_epoch_Ico_le hE T hη0 hη_anti
    (a := fun u ↦ (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ)
    fun u ↦ mul_nonneg (sq_nonneg _) (hmom0 u)
  have hE1_le : ((E - 1 : ℕ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast Nat.sub_le E 1
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  calc
    P.L ^ 2 * ∑ t ∈ Finset.range T, η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
        ≤ P.L ^ 2 * (((E - 1 : ℕ) : ℝ) * (((E - 1 : ℕ) : ℝ) *
            ∑ u ∈ Finset.range T, η u * ((η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ))) :=
          mul_le_mul_of_nonneg_left
            (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg _))) (sq_nonneg _)
    _ = ∑ u ∈ Finset.range T,
          (P.L ^ 2 * ((E - 1 : ℕ) : ℝ) ^ 2 * (η u) ^ 2) *
            (η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ ∑ u ∈ Finset.range T, (1 / 256 : ℝ) * (η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hcoeff : P.L ^ 2 * ((E - 1 : ℕ) : ℝ) ^ 2 * (η u) ^ 2 ≤ 1 / 256 := by
            have h1 : (η u) ^ 2 ≤ (1 / (16 * P.L * (E : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (hη0 u) (hη_le u) 2
            have h2 : ((E - 1 : ℕ) : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hE1_le 2
            calc
              P.L ^ 2 * ((E - 1 : ℕ) : ℝ) ^ 2 * (η u) ^ 2
                  ≤ P.L ^ 2 * (E : ℝ) ^ 2 * (1 / (16 * P.L * (E : ℝ))) ^ 2 := by gcongr
              _ = 1 / 256 := by field_simp [P.hL.ne', hEpos.ne']; ring
          exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (hη0 u) (hmom0 u))
    _ = (1 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
          rw [← Finset.mul_sum]

/-- **Key Lemma 3b**: Synchronization-step iterate consensus error sum across `T` iterations:
`∑_{t < T, (t+1)%E = 0} (1 / (32 E η_t)) 𝔼[Δ_t^ω] ≤ (1 / 16) ∑_{u < T} η_u 𝔼[Δ_u^d]`. -/
theorem sum_sync_iterConsensusErr_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hηpos : ∀ s, 0 < η s)
    (hη_ratio : ∀ s t, s ≤ t → t - s < E → η s ≤ 2 * η t)
    (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1) (x₀ : V) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
        (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ ≤
      (1 / 16 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
  intro st μ
  have hη0 : ∀ s, 0 ≤ η s := fun s ↦ (hηpos s).le
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hE1_le : ((E - 1 : ℕ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast Nat.sub_le E 1
  have hmom0 : ∀ u, 0 ≤ ∫ ξ, momConsensusErr (st u ξ) ∂μ := fun u ↦
    integral_nonneg fun ξ ↦ momConsensusErr_nonneg (st u ξ)
  have hper_sync : ∀ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
      (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ ≤
        (1 / 16 : ℝ) * ∑ u ∈ Finset.Ico ((t / E) * E) t,
          η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
    intro t ht
    have htT : t ≤ T := (Finset.mem_range.mp (Finset.mem_filter.mp ht).1).le
    have h := integral_iterConsensusErr_le_epoch_sum (T := T) hE hb P hη0 hβ0 hβ1 x₀ htT
    have hcoeff_pos : 0 < 1 / (32 * (E : ℝ) * η t) := by
      have := hηpos t; positivity
    calc
      (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
          ≤ (1 / (32 * (E : ℝ) * η t)) *
              (((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico ((t / E) * E) t,
                (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ) :=
            mul_le_mul_of_nonneg_left h hcoeff_pos.le
      _ = ∑ u ∈ Finset.Ico ((t / E) * E) t,
            (((E - 1 : ℕ) : ℝ) / (32 * (E : ℝ))) * (((η u) ^ 2 / η t) *
              ∫ ξ, momConsensusErr (st u ξ) ∂μ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
      _ ≤ ∑ u ∈ Finset.Ico ((t / E) * E) t,
            (1 / 32 : ℝ) * ((2 * η u) * ∫ ξ, momConsensusErr (st u ξ) ∂μ) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            rcases Finset.mem_Ico.mp hu with ⟨hu1, hu2⟩
            have hdiff : t - u < E := by
              have hdm := Nat.div_add_mod t E
              have hmlt := Nat.mod_lt t hE
              rw [Nat.mul_comm] at hdm
              omega
            have hrat : η u ≤ 2 * η t := hη_ratio u t hu2.le hdiff
            have hdiv_le : (η u) ^ 2 / η t ≤ 2 * η u := by
              rw [div_le_iff₀ (hηpos t)]
              nlinarith [hη0 u]
            have hfrac_le : ((E - 1 : ℕ) : ℝ) / (32 * (E : ℝ)) ≤ 1 / 32 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            exact mul_le_mul hfrac_le
              (mul_le_mul_of_nonneg_right hdiv_le (hmom0 u))
              (mul_nonneg (div_nonneg (sq_nonneg _) (hη0 t)) (hmom0 u))
              (by norm_num)
      _ = (1 / 16 : ℝ) * ∑ u ∈ Finset.Ico ((t / E) * E) t,
            η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
  calc
    ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
        (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
        ≤ ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
            (1 / 16 : ℝ) * ∑ u ∈ Finset.Ico ((t / E) * E) t,
              η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ :=
          Finset.sum_le_sum hper_sync
    _ = (1 / 16 : ℝ) * ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
          ∑ u ∈ Finset.Ico ((t / E) * E) t, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
          rw [← Finset.mul_sum]
    _ ≤ (1 / 16 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
          gcongr
          exact sum_sync_epoch_Ico_le hE T fun u ↦ mul_nonneg (hη0 u) (hmom0 u)

/-! ### Key Lemma 4: Momentum consensus error bound -/

/-- Within-epoch scalar survival product `p_k = ∏_{u=0}^{k-1} (1 - β_{t₀ + u})`. -/
private def epochProd (β : ℕ → ℝ) (t₀ : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - β (t₀ + k)) * epochProd β t₀ k

private lemma epochProd_nonneg {β : ℕ → ℝ} (hβ1 : ∀ s, β s ≤ 1) (t₀ k : ℕ) :
    0 ≤ epochProd β t₀ k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    unfold epochProd
    exact mul_nonneg (sub_nonneg.mpr (hβ1 (t₀ + k))) ih

private lemma epochProd_le_one {β : ℕ → ℝ} (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (t₀ k : ℕ) : epochProd β t₀ k ≤ 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    unfold epochProd
    have h1 : 1 - β (t₀ + k) ≤ 1 := by linarith [hβ0 (t₀ + k)]
    have h2 : 0 ≤ 1 - β (t₀ + k) := sub_nonneg.mpr (hβ1 (t₀ + k))
    nlinarith [epochProd_nonneg hβ1 t₀ k]

private lemma one_sub_epochProd_le {β : ℕ → ℝ} (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (t₀ k : ℕ) :
    1 - epochProd β t₀ k ≤ ∑ u ∈ Finset.Ico t₀ (t₀ + k), β u := by
  induction k with
  | zero => simp [epochProd]
  | succ k ih =>
    unfold epochProd
    have hsum : Finset.Ico t₀ (t₀ + (k + 1)) =
        insert (t₀ + k) (Finset.Ico t₀ (t₀ + k)) := by
      rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right t₀ k)]
    have hmem : t₀ + k ∉ Finset.Ico t₀ (t₀ + k) := by simp
    rw [hsum, Finset.sum_insert hmem]
    have hp1 := epochProd_le_one hβ0 hβ1 t₀ k
    nlinarith [hβ0 (t₀ + k)]

/-- Within-epoch accumulated client innovation `q_k^{(i)}` starting from `q_0^{(i)} = 0` at `t₀`. -/
private noncomputable def momNoise (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) (t₀ : ℕ) : ℕ → SampleSpace T N (b * E) Ξ → Fin N → V
  | 0, _, _ => 0
  | k + 1, ξ, i =>
      (1 - β (t₀ + k)) • momNoise hE P η β x₀ t₀ k ξ i +
        if h : t₀ + k < T then
          clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
            (fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ h⟩) i
        else 0

private lemma momNoise_succ (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) (t₀ k : ℕ) (ξ : SampleSpace T N (b * E) Ξ) (i : Fin N) :
    momNoise (T := T) (b := b) hE P η β x₀ t₀ (k + 1) ξ i =
      (1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i +
        if h : t₀ + k < T then
          clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
            (fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ h⟩) i
        else 0 := rfl

/-- Exact within-epoch representation: `q_k^{(i)} = e_{t₀+k}^{(i)} - p_k e_{t₀}^{(i)}`. -/
private lemma momNoise_eq_sub_epochProd (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) {t₀ k : ℕ} (hmod : t₀ % E = 0) (hk : k < E) (ht : t₀ + k ≤ T)
    (ξ : SampleSpace T N (b * E) Ξ) (i : Fin N) :
    let st := fun s ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i =
      ((st (t₀ + k)).mom i - P.grad i ((st (t₀ + k)).iter i)) -
        epochProd β t₀ k • ((st t₀).mom i - P.grad i ((st t₀).iter i)) := by
  intro st
  induction k with
  | zero =>
    simp [momNoise, epochProd]
  | succ k ih =>
    have hk' : k < E := Nat.lt_of_succ_lt hk
    have ht' : t₀ + k < T := by omega
    have hloc : (t₀ + k + 1) % E ≠ 0 := epoch_step_isLocal hmod hk
    have ih' := ih hk' ht'.le
    unfold momNoise epochProd
    simp only [ht', ↓reduceDIte]
    have hci := clientInnovation_eq_local hE P η β x₀ ht' hloc ξ i
    dsimp only at hci
    rw [ih', hci, smul_sub, ← mul_smul, ← Nat.add_assoc]
    abel

/-- `momNoise ... t₀ k ξ i` depends only on sample coordinates `≤ t₀ + k`. -/
private lemma momNoise_congr (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) (t₀ k : ℕ) {ξ ξ' : SampleSpace T N (b * E) Ξ}
    (hξ : ∀ s : Fin (T + 1), (s : ℕ) ≤ t₀ + k → ξ s = ξ' s) (i : Fin N) :
    momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i =
      momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ' i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold momNoise
    have ih' := ih fun s hs ↦ hξ s (by omega)
    rw [ih']
    congr 1
    split_ifs with ht
    · have hst := fedMVR_congr hE P.stochGrad η β x₀ (t₀ + k) fun s hs ↦ hξ s (by omega)
      have hdraw := hξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht⟩ (by dsimp only; omega)
      rw [hst, hdraw]
    · rfl

/-- Updating sample coordinate `t₀ + k + 1` leaves `momNoise ... t₀ k ξ i` unchanged. -/
private lemma momNoise_update_succ (hE : 0 < E) (P : FedProblem N V Ξ)
    (η β : ℕ → ℝ) (x₀ : V) {t₀ k : ℕ} (ht : t₀ + k < T)
    (ξ : SampleSpace T N (b * E) Ξ) (z : StepDraw N (b * E) Ξ) (i : Fin N) :
    momNoise (T := T) (b := b) hE P η β x₀ t₀ k
        (Function.update ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht⟩ z) i =
      momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i := by
  refine momNoise_congr hE P η β x₀ t₀ k (fun s hs ↦ ?_) i
  have hne : s ≠ ⟨t₀ + k + 1, Nat.succ_lt_succ ht⟩ := by
    intro heq
    have : (s : ℕ) = t₀ + k + 1 := congrArg Fin.val heq
    omega
  exact Function.update_of_ne hne z ξ

/-- Measurability and uniform norm bound for `momNoise` within an epoch. -/
private lemma measurable_and_bdd_momNoise (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t₀ k : ℕ} (hmod : t₀ % E = 0) (hk : k < E) (ht : t₀ + k ≤ T) (i : Fin N) :
    Measurable (fun ξ : SampleSpace T N (b * E) Ξ ↦
        momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i) ∧
    ∃ C : ℝ, ∀ ξ : SampleSpace T N (b * E) Ξ,
      ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ≤ C := by
  have heq : ∀ ξ, momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i =
      ((fedMVR (T := T) hE P.stochGrad η β x₀ ξ (t₀ + k)).mom i -
        P.grad i ((fedMVR (T := T) hE P.stochGrad η β x₀ ξ (t₀ + k)).iter i)) -
      epochProd β t₀ k •
        ((fedMVR (T := T) hE P.stochGrad η β x₀ ξ t₀).mom i -
          P.grad i ((fedMVR (T := T) hE P.stochGrad η β x₀ ξ t₀).iter i)) :=
    fun ξ ↦ momNoise_eq_sub_epochProd hE P η β x₀ hmod hk ht ξ i
  have hm0 := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad η β x₀ t₀
  have hmk := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad η β x₀ (t₀ + k)
  have hgc : Continuous (P.grad i) := continuous_grad_of_isLSmooth (P.smooth i)
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact ((hmk.2 i).sub (hgc.measurable.comp (hmk.1 i))).sub
      (((hm0.2 i).sub (hgc.measurable.comp (hm0.1 i))).const_smul _)
  · set Rk := ‖x₀‖ + ∑ u ∈ Finset.range (t₀ + k), η u * ((2 * u + 1 : ℕ) : ℝ) * P.G
    set R0 := ‖x₀‖ + ∑ u ∈ Finset.range t₀, η u * ((2 * u + 1 : ℕ) : ℝ) * P.G
    set Ck := ((2 * (t₀ + k) + 1 : ℕ) : ℝ) * P.G + (‖P.grad i 0‖ + P.L * Rk)
    set C0 := ((2 * t₀ + 1 : ℕ) : ℝ) * P.G + (‖P.grad i 0‖ + P.L * R0)
    refine ⟨Ck + |epochProd β t₀ k| * C0, fun ξ ↦ ?_⟩
    rw [heq ξ]
    have hgi : ∀ (s : ℕ) (Rs : ℝ),
        ‖(fedMVR (T := T) hE P.stochGrad η β x₀ ξ s).iter i‖ ≤ Rs →
        ‖P.grad i ((fedMVR (T := T) hE P.stochGrad η β x₀ ξ s).iter i)‖ ≤
          ‖P.grad i 0‖ + P.L * Rs := by
      intro s Rs hle
      have hlip := (P.smooth i).grad_lip ((fedMVR hE P.stochGrad η β x₀ ξ s).iter i) 0
      simp only [sub_zero] at hlip
      have := norm_sub_norm_le (P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ s).iter i))
        (P.grad i 0)
      nlinarith [P.hL.le]
    have h1 : ‖(fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)).mom i -
        P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)).iter i)‖ ≤ Ck := by
      have hm := norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ (t₀ + k) i
      have hi := hgi (t₀ + k) Rk
        (norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ (t₀ + k) i)
      have := norm_sub_le ((fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)).mom i)
        (P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)).iter i))
      linarith
    have h2 : ‖(fedMVR hE P.stochGrad η β x₀ ξ t₀).mom i -
        P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ t₀).iter i)‖ ≤ C0 := by
      have hm := norm_fedMVR_mom_le P.hN hb hE P.boundedGrad η hβ0 hβ1 x₀ ξ t₀ i
      have hi := hgi t₀ R0
        (norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ t₀ i)
      have := norm_sub_le ((fedMVR hE P.stochGrad η β x₀ ξ t₀).mom i)
        (P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ t₀).iter i))
      linarith
    have htr := norm_sub_le
      ((fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)).mom i -
        P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ (t₀ + k)).iter i))
      (epochProd β t₀ k • ((fedMVR hE P.stochGrad η β x₀ ξ t₀).mom i -
        P.grad i ((fedMVR hE P.stochGrad η β x₀ ξ t₀).iter i)))
    rw [norm_smul, Real.norm_eq_abs] at htr
    nlinarith [abs_nonneg (epochProd β t₀ k)]

/-- Expected squared norm of `momNoise` averaged across clients within an epoch. -/
private lemma avg_integral_momNoise_sq_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t₀ k : ℕ} (hmod : t₀ % E = 0) (hk : k < E) (ht : t₀ + k ≤ T) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ((N : ℝ)⁻¹) * ∑ i : Fin N,
        ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ ≤
      ∑ u ∈ Finset.Ico t₀ (t₀ + k),
        (2 * (β u) ^ 2 * P.σ ^ 2 / (b : ℝ) +
          2 * P.L ^ 2 / (b : ℝ) *
            ((η u) ^ 2 * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
              (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ)) := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_stepMeasure (B := b * E) (D := P.dist)
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  induction k with
  | zero =>
    simp [momNoise]
  | succ k ih =>
    have hk' : k < E := Nat.lt_of_succ_lt hk
    have ht' : t₀ + k < T := by omega
    have hloc : (t₀ + k + 1) % E ≠ 0 := epoch_step_isLocal hmod hk
    have ih' := ih hk' ht'.le
    have hstep_i : ∀ i : Fin N,
        ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ (k + 1) ξ i‖ ^ 2 ∂μ =
          (1 - β (t₀ + k)) ^ 2 *
            ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ +
          ∫ ξ, ‖clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
            (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i‖ ^ 2 ∂μ := by
      intro i
      have hq := measurable_and_bdd_momNoise (T := T) hE hb P hη0 hβ0 hβ1 x₀ hmod hk' ht'.le i
      have hq1 := measurable_and_bdd_momNoise (T := T) hE hb P hη0 hβ0 hβ1 x₀ hmod hk ht i
      have hci_eq : ∀ ξ,
          clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
            (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i =
            momNoise (T := T) (b := b) hE P η β x₀ t₀ (k + 1) ξ i -
              (1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i := fun ξ ↦ by
        rw [momNoise_succ]; simp only [ht', ↓reduceDIte]; dsimp only [st]; abel
      have hci_meas : Measurable (fun ξ ↦
          clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
            (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i) := by
        simp_rw [hci_eq]
        exact hq1.1.sub (hq.1.const_smul _)
      rcases hq.2 with ⟨Cq, hCq⟩
      rcases hq1.2 with ⟨Cq1, hCq1⟩
      have hci_bdd : ∀ ξ, ‖clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
          (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i‖ ≤
          Cq1 + |1 - β (t₀ + k)| * Cq := fun ξ ↦ by
        rw [hci_eq ξ]
        refine (norm_sub_le _ _).trans (add_le_add (hCq1 ξ) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hCq ξ) (abs_nonneg _)
      set Cci := Cq1 + |1 - β (t₀ + k)| * Cq
      have hq_sq_int : Integrable (fun ξ ↦
          ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2) μ := by
        refine integrable_of_measurable_bounded ((hq.1.norm).pow_const 2)
          (C := (max Cq 0) ^ 2) fun ξ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hCq ξ).trans (le_max_left _ _)) 2
      have hci_sq_int : Integrable (fun ξ ↦
          ‖clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
            (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i‖ ^ 2) μ := by
        refine integrable_of_measurable_bounded ((hci_meas.norm).pow_const 2)
          (C := (max Cci 0) ^ 2) fun ξ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hci_bdd ξ).trans (le_max_left _ _)) 2
      have hcross_int : Integrable (fun ξ ↦
          ⟪(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i,
            clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
              (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i⟫) μ := by
        have hm : Measurable (fun ξ ↦
            ⟪(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i,
              clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
                (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i⟫) :=
          continuous_inner.measurable.comp
            ((hq.1.const_smul (1 - β (t₀ + k))).prodMk hci_meas)
        refine integrable_of_measurable_bounded hm
          (C := (|1 - β (t₀ + k)| * max Cq 0) * max Cci 0) fun ξ ↦ ?_
        rw [Real.norm_eq_abs]
        calc
          |⟪(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i,
              clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
                (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i⟫|
              ≤ ‖(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ *
                ‖clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
                  (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i‖ :=
                abs_real_inner_le_norm _ _
          _ ≤ (|1 - β (t₀ + k)| * max Cq 0) * max Cci 0 := by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left ((hCq ξ).trans (le_max_left _ _)) (abs_nonneg _))
                  ((hci_bdd ξ).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      have hortho : ∫ ξ, ⟪(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i,
          clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
            (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i⟫ ∂μ = 0 := by
        let Φ : SampleSpace T N (b * E) Ξ → StepDraw N (b * E) Ξ → ℝ := fun ξ z ↦
          ⟪(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i,
            clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
              (st (t₀ + k) ξ) z i⟫
        have hΦ : ∀ ξ z, Φ (Function.update ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩ z) = Φ ξ := by
          intro ξ z; ext w
          simp only [Φ, st, fedMVR_update_succ hE P.stochGrad η β x₀ ξ ht' z,
            momNoise_update_succ hE P η β x₀ ht' ξ z i]
        have hfub := integral_apply_eval_eq_integral_integral
          (μ := fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist)
          (i := ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) (Φ := Φ) hΦ hcross_int
        have hμ_eq : μ = Measure.pi (fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist) :=
          sampleMeasure_eq P.dist
        rw [hμ_eq]
        change ∫ ξ, Φ ξ (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩)
          ∂Measure.pi (fun _ : Fin (T + 1) ↦ stepMeasure (B := b * E) P.dist) = 0
        rw [hfub]
        have hinner0 : ∀ ξ, ∫ z, Φ ξ z ∂stepMeasure (B := b * E) P.dist = 0 := fun ξ ↦ by
          have hclm := ContinuousLinearMap.integral_comp_comm
            (innerSL ℝ ((1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i))
            (integrable_clientInnovation_draw hE hb P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
              (st (t₀ + k) ξ) (ξ 0) i)
          simp only [innerSL_apply_apply,
            integral_clientInnovation_eq_zero hE hb P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
              (st (t₀ + k) ξ) (ξ 0) i, inner_zero_right] at hclm
          exact hclm
        simp [hinner0]
      have hexp : ∀ ξ,
          ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ (k + 1) ξ i‖ ^ 2 =
            ((1 - β (t₀ + k)) ^ 2 * ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 +
              2 * ⟪(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i,
                clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
                  (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i⟫) +
            ‖clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
              (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i‖ ^ 2 := fun ξ ↦ by
        rw [momNoise_succ]
        simp only [ht', ↓reduceDIte]
        dsimp only [st]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h12_int : Integrable (fun ξ ↦
          (1 - β (t₀ + k)) ^ 2 * ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 +
            2 * ⟪(1 - β (t₀ + k)) • momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i,
              clientInnovation (b := b) hE P (η (t₀ + k)) (β (t₀ + k)) (t₀ + k)
                (st (t₀ + k) ξ) (ξ ⟨t₀ + k + 1, Nat.succ_lt_succ ht'⟩) i⟫) μ :=
        (hq_sq_int.const_mul _).add (hcross_int.const_mul 2)
      simp_rw [hexp]
      rw [integral_add h12_int hci_sq_int,
        integral_add (hq_sq_int.const_mul _) (hcross_int.const_mul 2),
        integral_const_mul, integral_const_mul, hortho, mul_zero, add_zero]
    have h1mβ_le : (1 - β (t₀ + k)) ^ 2 ≤ 1 := by
      have := hβ0 (t₀ + k); have := hβ1 (t₀ + k); nlinarith
    have hci_avg := fedMVR_client_innovation_sq_le_local (T := T) hE hb P hη0 hβ0 hβ1 x₀ ht' hloc
    dsimp only at hci_avg
    have hsum_ins : Finset.Ico t₀ (t₀ + (k + 1)) =
        insert (t₀ + k) (Finset.Ico t₀ (t₀ + k)) := by
      rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right t₀ k)]
    have hmem : t₀ + k ∉ Finset.Ico t₀ (t₀ + k) := by simp
    rw [hsum_ins, Finset.sum_insert hmem]
    simp_rw [hstep_i]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have hq_nonneg : 0 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
        ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hterm1 : ((N : ℝ)⁻¹) * ((1 - β (t₀ + k)) ^ 2 * ∑ i : Fin N,
        ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ) ≤
        ((N : ℝ)⁻¹) * ∑ i : Fin N,
          ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ := by
      calc
        ((N : ℝ)⁻¹) * ((1 - β (t₀ + k)) ^ 2 * ∑ i : Fin N,
            ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ)
            = (1 - β (t₀ + k)) ^ 2 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
                ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ) := by ring
        _ ≤ 1 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
              ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_right h1mβ_le hq_nonneg
        _ = ((N : ℝ)⁻¹) * ∑ i : Fin N,
              ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ := one_mul _
    linarith [hterm1, ih', hci_avg]

omit [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] in
/-- Elementary 3-term squared norm inequality `‖a + b + c‖^2 ≤ 3 (‖a‖^2 + ‖b‖^2 + ‖c‖^2)`. -/
private lemma norm_add_three_sq_le (a b c : V) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 := norm_add_sq_real (a + b) c
  have h2 := norm_add_sq_real a b
  have h3 := norm_sub_sq_real a b
  have h4 := norm_sub_sq_real a c
  have h5 := norm_sub_sq_real b c
  rw [inner_add_left] at h1
  nlinarith [sq_nonneg ‖a - b‖, sq_nonneg ‖a - c‖, sq_nonneg ‖b - c‖]

/-- Within-epoch expected momentum consensus error bound at iteration `t ≤ T`. -/
theorem integral_momConsensusErr_le_epoch_sum (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) {t : ℕ} (ht : t ≤ T) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ∫ ξ, momConsensusErr (st t ξ) ∂μ ≤
      (6 / (b : ℝ)) * P.σ ^ 2 * ∑ u ∈ Finset.Ico ((t / E) * E) t, (β u) ^ 2 +
      3 * P.L ^ 2 * (2 / (b : ℝ) + ((E - 1 : ℕ) : ℝ)) *
        ∑ u ∈ Finset.Ico ((t / E) * E) t,
          (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ) +
      3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico ((t / E) * E) t, (β u) ^ 2 := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  set t₀ := (t / E) * E
  set k := t - t₀
  have ht₀_le : t₀ ≤ t := Nat.div_mul_le_self t E
  have hk_eq : t₀ + k = t := Nat.add_sub_of_le ht₀_le
  have hk_lt : k < E := by
    have hdm := Nat.div_add_mod t E
    have hmlt := Nat.mod_lt t hE
    rw [Nat.mul_comm] at hdm
    omega
  have hmod : t₀ % E = 0 := Nat.mul_mod_left (t / E) E
  have hk_le_E1 : (k : ℝ) ≤ ((E - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ E - 1)
  -- Pointwise 3-term bound for `momConsensusErr (st t ξ)`.
  have hpw : ∀ ξ : SampleSpace T N (b * E) Ξ,
      momConsensusErr (st t ξ) ≤
        3 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
          ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2) +
        3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
          ∑ u ∈ Finset.Ico t₀ t,
            (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ)) +
        3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
    intro ξ
    let q : Fin N → V := fun i ↦ momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i
    let δg : Fin N → V := fun i ↦
      P.grad i ((st t ξ).iter i) - P.grad i (avgIter (st t₀ ξ))
    let h0 : Fin N → V := fun i ↦ P.grad i (avgIter (st t₀ ξ))
    let p := epochProd β t₀ k
    have hmom_i : ∀ i : Fin N,
        (st t ξ).mom i = p • avgMom (st t₀ ξ) + q i + δg i + (1 - p) • h0 i := by
      intro i
      have hq := momNoise_eq_sub_epochProd hE P η β x₀ hmod hk_lt (hk_eq.symm ▸ ht) ξ i
      rw [hk_eq] at hq
      have ht₀_le_T : t₀ ≤ T := le_trans ht₀_le ht
      have hiter0 := iter_eq_avgIter_of_mod_eq_zero P.hN hE P.stochGrad η β x₀ ξ ht₀_le_T hmod i
      have hmom0 := mom_eq_avgMom_of_mod_eq_zero P.hN hE P.stochGrad η β x₀ ξ ht₀_le_T hmod i
      dsimp only [q, δg, h0, p, st] at hq ⊢
      rw [hiter0, hmom0] at hq
      have h1 : (st t ξ).mom i =
          P.grad i ((st t ξ).iter i) + q i +
            p • (avgMom (st t₀ ξ) - P.grad i (avgIter (st t₀ ξ))) := by
        dsimp only [q, p, st]; rw [hq]; abel
      rw [h1]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have havg_eq : avgMom (st t ξ) =
        p • avgMom (st t₀ ξ) + clientAvg q + clientAvg δg + (1 - p) • clientAvg h0 := by
      have hfun : (st t ξ).mom = fun i ↦
          ((p • avgMom (st t₀ ξ) + q i) + δg i) + (1 - p) • h0 i := funext hmom_i
      rw [avgMom_eq, hfun, clientAvg_add, clientAvg_add, clientAvg_add, clientAvg_const P.hN,
        clientAvg_smul]
    have hdev_i : ∀ i : Fin N,
        (st t ξ).mom i - avgMom (st t ξ) =
          (q i - clientAvg q) + (δg i - clientAvg δg) + (1 - p) • (h0 i - clientAvg h0) := by
      intro i
      rw [hmom_i i, havg_eq, smul_sub]
      abel
    have hterm_3 : ∀ i : Fin N,
        ‖(st t ξ).mom i - avgMom (st t ξ)‖ ^ 2 ≤
          3 * ‖q i - clientAvg q‖ ^ 2 + 3 * ‖δg i - clientAvg δg‖ ^ 2 +
            3 * ‖(1 - p) • (h0 i - clientAvg h0)‖ ^ 2 := fun i ↦ by
      rw [hdev_i i]
      exact norm_add_three_sq_le _ _ _
    have havg1 : ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖q i - clientAvg q‖ ^ 2 ≤
        ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖q i‖ ^ 2 := by
      simpa only [sub_zero] using avg_norm_sub_avg_sq_le P.hN q 0
    have havg2 : ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖δg i - clientAvg δg‖ ^ 2 ≤
        P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
          ∑ u ∈ Finset.Ico t₀ t,
            (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ)) := by
      have h1 : ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖δg i - clientAvg δg‖ ^ 2 ≤
          ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖δg i‖ ^ 2 := by
        simpa only [sub_zero] using avg_norm_sub_avg_sq_le P.hN δg 0
      have h2 : ∀ i : Fin N, ‖δg i‖ ^ 2 ≤
          P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
            ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u ξ).mom i‖ ^ 2 := by
        intro i
        have hlip : ‖δg i‖ ≤ P.L * ‖(st t ξ).iter i - avgIter (st t₀ ξ)‖ :=
          (P.smooth i).grad_lip _ _
        have hlip2 : ‖δg i‖ ^ 2 ≤ P.L ^ 2 * ‖(st t ξ).iter i - avgIter (st t₀ ξ)‖ ^ 2 := by
          calc
            ‖δg i‖ ^ 2 ≤ (P.L * ‖(st t ξ).iter i - avgIter (st t₀ ξ)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlip 2
            _ = P.L ^ 2 * ‖(st t ξ).iter i - avgIter (st t₀ ξ)‖ ^ 2 := mul_pow _ _ 2
        have hdisp := iter_sub_epoch_start P.hN hE P.stochGrad η β x₀ ξ hmod hk_lt
          (hk_eq.symm ▸ ht) i
        rw [hk_eq] at hdisp
        have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Ico t₀ t)
          (fun u ↦ η u • (st u ξ).mom i)
        rw [← norm_neg, ← hdisp] at hcs
        have hsum_eq : ∑ u ∈ Finset.Ico t₀ t, ‖η u • (st u ξ).mom i‖ ^ 2 =
            ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u ξ).mom i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hsum_eq] at hcs
        have hcard : ((Finset.Ico t₀ t).card : ℝ) ≤ ((E - 1 : ℕ) : ℝ) := by
          rw [Nat.card_Ico]; exact hk_le_E1
        have h3 : ‖(st t ξ).iter i - avgIter (st t₀ ξ)‖ ^ 2 ≤
            ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u ξ).mom i‖ ^ 2 :=
          hcs.trans (mul_le_mul_of_nonneg_right hcard
            (Finset.sum_nonneg fun u _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        calc
          ‖δg i‖ ^ 2 ≤ P.L ^ 2 * (((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u ξ).mom i‖ ^ 2) :=
            hlip2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
          _ = P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u ξ).mom i‖ ^ 2 := by ring
      calc
        ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖δg i - clientAvg δg‖ ^ 2
            ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖δg i‖ ^ 2 := h1
        _ ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
              (P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
                ∑ u ∈ Finset.Ico t₀ t, (η u) ^ 2 * ‖(st u ξ).mom i‖ ^ 2) := by
              gcongr with i
              exact h2 i
        _ = P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico t₀ t,
                (η u) ^ 2 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(st u ξ).mom i‖ ^ 2) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico t₀ t,
                (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ)) := by
              refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
              rw [avg_norm_sq_eq_norm_avg_sq_add_var P.hN (st u ξ).mom]
              rfl
    have havg3 : ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(1 - p) • (h0 i - clientAvg h0)‖ ^ 2 ≤
        ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
      have h1mp0 : 0 ≤ 1 - p := sub_nonneg.mpr (epochProd_le_one hβ0 hβ1 t₀ k)
      have h1mp_le : 1 - p ≤ ∑ u ∈ Finset.Ico t₀ t, β u := by
        rw [← hk_eq]; exact one_sub_epochProd_le hβ0 hβ1 t₀ k
      have hsq_sum : (∑ u ∈ Finset.Ico t₀ t, β u) ^ 2 ≤
          ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico t₀ t) (fun _ ↦ (1 : ℝ)) β
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hcard : ((Finset.Ico t₀ t).card : ℝ) ≤ ((E - 1 : ℕ) : ℝ) := by
          rw [Nat.card_Ico]; exact hk_le_E1
        exact hcs.trans (mul_le_mul_of_nonneg_right hcard
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have h1mp_sq : (1 - p) ^ 2 ≤ ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 :=
        (pow_le_pow_left₀ h1mp0 h1mp_le 2).trans hsq_sum
      have hhet : ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖h0 i - clientAvg h0‖ ^ 2 ≤ P.ζ ^ 2 := by
        have h := P.boundedHet (avgIter (st t₀ ξ))
        simpa only [h0, clientAvg_eq, globalGrad_apply] using h
      have hpull : ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(1 - p) • (h0 i - clientAvg h0)‖ ^ 2 =
          (1 - p) ^ 2 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖h0 i - clientAvg h0‖ ^ 2) := by
        have hterm : ∀ i : Fin N, ‖(1 - p) • (h0 i - clientAvg h0)‖ ^ 2 =
            (1 - p) ^ 2 * ‖h0 i - clientAvg h0‖ ^ 2 := fun i ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [hterm, ← Finset.mul_sum]; ring
      rw [hpull]
      calc
        (1 - p) ^ 2 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖h0 i - clientAvg h0‖ ^ 2)
            ≤ (((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2) * P.ζ ^ 2 :=
              mul_le_mul h1mp_sq hhet
                (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by ring
    rw [momConsensusErr_eq]
    calc
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(st t ξ).mom i - avgMom (st t ξ)‖ ^ 2
          ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
              (3 * ‖q i - clientAvg q‖ ^ 2 + 3 * ‖δg i - clientAvg δg‖ ^ 2 +
                3 * ‖(1 - p) • (h0 i - clientAvg h0)‖ ^ 2) := by
            gcongr with i
            exact hterm_3 i
      _ = 3 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖q i - clientAvg q‖ ^ 2) +
            3 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖δg i - clientAvg δg‖ ^ 2) +
            3 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(1 - p) • (h0 i - clientAvg h0)‖ ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ 3 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖q i‖ ^ 2) +
            3 * (P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico t₀ t,
                (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ))) +
            3 * (((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2) := by
            gcongr
      _ = 3 * (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖q i‖ ^ 2) +
            3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
              ∑ u ∈ Finset.Ico t₀ t,
                (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ)) +
            3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by ring
  -- Integrate `hpw` over `μ`.
  have hmom_t_int : Integrable (fun ξ ↦ momConsensusErr (st t ξ)) μ :=
    (integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ t).2.2.1
  have hq_sq_int : ∀ i : Fin N,
      Integrable (fun ξ ↦ ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2) μ := fun i ↦ by
    have hq := measurable_and_bdd_momNoise (T := T) hE hb P hη0 hβ0 hβ1 x₀ hmod hk_lt
      (hk_eq.symm ▸ ht) i
    rcases hq.2 with ⟨C, hC⟩
    refine integrable_of_measurable_bounded ((hq.1.norm).pow_const 2)
      (C := (max C 0) ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hC ξ).trans (le_max_left _ _)) 2
  have hterm1_int : Integrable (fun ξ ↦ 3 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
      ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2)) μ :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hq_sq_int i).const_mul _).const_mul 3
  have hu_int : ∀ u, Integrable (fun ξ ↦
      (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ))) μ := fun u ↦ by
    have hs := integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ u
    exact (hs.1.add hs.2.2.1).const_mul _
  have hterm2_int : Integrable (fun ξ ↦
      3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t,
        (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ))) μ :=
    (integrable_finsetSum _ fun u _ ↦ hu_int u).const_mul _
  have h12_int : Integrable (fun ξ ↦
      3 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
        ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2) +
      3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t,
        (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ))) μ :=
    hterm1_int.add hterm2_int
  have hq_bound := avg_integral_momNoise_sq_le (T := T) hE hb P hη0 hβ0 hβ1 x₀ hmod hk_lt
    (hk_eq.symm ▸ ht)
  dsimp only at hq_bound
  rw [hk_eq] at hq_bound
  have hint_mono :
      ∫ ξ, momConsensusErr (st t ξ) ∂μ ≤
        3 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
          ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ) +
        3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
          ∑ u ∈ Finset.Ico t₀ t,
            (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ) +
        3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
    calc
      ∫ ξ, momConsensusErr (st t ξ) ∂μ
          ≤ ∫ ξ, (3 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
                ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2) +
              3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) * ∑ u ∈ Finset.Ico t₀ t,
                (η u) ^ 2 * (‖avgMom (st u ξ)‖ ^ 2 + momConsensusErr (st u ξ)) +
              3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2) ∂μ :=
            integral_mono hmom_t_int (h12_int.add (integrable_const _)) hpw
      _ = 3 * (((N : ℝ)⁻¹) * ∑ i : Fin N,
            ∫ ξ, ‖momNoise (T := T) (b := b) hE P η β x₀ t₀ k ξ i‖ ^ 2 ∂μ) +
          3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
            ∑ u ∈ Finset.Ico t₀ t,
              (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ) +
          3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
            rw [integral_add h12_int (integrable_const _), integral_add hterm1_int hterm2_int,
              integral_const, probReal_univ, one_smul,
              integral_const_mul, integral_const_mul,
              integral_finsetSum Finset.univ fun i _ ↦ hq_sq_int i,
              integral_const_mul, integral_finsetSum _ fun u _ ↦ hu_int u]
            congr 2
            congr 1
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hs := integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ u
            have hs1 : Integrable (fun ξ ↦ ‖avgMom (st u ξ)‖ ^ 2) μ := hs.1
            have hs3 : Integrable (fun ξ ↦ momConsensusErr (st u ξ)) μ := hs.2.2.1
            rw [integral_const_mul, integral_add hs1 hs3]
  calc
    ∫ ξ, momConsensusErr (st t ξ) ∂μ
        ≤ 3 * (∑ u ∈ Finset.Ico t₀ t,
            (2 * (β u) ^ 2 * P.σ ^ 2 / (b : ℝ) +
              2 * P.L ^ 2 / (b : ℝ) *
                ((η u) ^ 2 * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
                  (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ))) +
          3 * P.L ^ 2 * ((E - 1 : ℕ) : ℝ) *
            ∑ u ∈ Finset.Ico t₀ t,
              (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ) +
          3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
          linarith [hint_mono, hq_bound]
    _ = (6 / (b : ℝ)) * P.σ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 +
        3 * P.L ^ 2 * (2 / (b : ℝ) + ((E - 1 : ℕ) : ℝ)) *
          ∑ u ∈ Finset.Ico t₀ t,
            (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ) +
        3 * ((E - 1 : ℕ) : ℝ) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]
          have h1 : 3 * ∑ u ∈ Finset.Ico t₀ t, 2 * (β u) ^ 2 * P.σ ^ 2 / (b : ℝ) =
              (6 / (b : ℝ)) * P.σ ^ 2 * ∑ u ∈ Finset.Ico t₀ t, (β u) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          have h2 : 3 * ∑ u ∈ Finset.Ico t₀ t,
              2 * P.L ^ 2 / (b : ℝ) *
                ((η u) ^ 2 * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
                  (η u) ^ 2 * ∫ ξ, momConsensusErr (st u ξ) ∂μ) =
              3 * P.L ^ 2 * (2 / (b : ℝ)) *
                ∑ u ∈ Finset.Ico t₀ t,
                  (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
                    ∫ ξ, momConsensusErr (st u ξ) ∂μ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          rw [h1, h2]; ring

/-- **Key Lemma 4**: Weighted sum of expected momentum consensus errors across `T` iterations:
`∑_{t < T} η_t 𝔼[Δ_t^d] ≤ (6 / 256) ∑_{u < T} η_u 𝔼‖d̄_u‖^2 +`
`12 ((E : ℝ) - 1) σ^2 ∑_{u < T} η_u β_u^2 + 6 ((E : ℝ) - 1)^2 ζ^2 ∑_{u < T} η_u β_u^2`. -/
theorem sum_momConsensusErr_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hη_anti : ∀ s t, s ≤ t → η t ≤ η s)
    (hη_le : ∀ s, η s ≤ 1 / (16 * P.L * (E : ℝ)))
    (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1) (x₀ : V) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ ≤
      (6 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
      12 * ((E : ℝ) - 1) * P.σ ^ 2 * ∑ u ∈ Finset.range T, η u * (β u) ^ 2 +
      6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 * ∑ u ∈ Finset.range T, η u * (β u) ^ 2 := by
  intro st μ
  have hE1_eq : ((E - 1 : ℕ) : ℝ) = (E : ℝ) - 1 := by rw [Nat.cast_sub hE, Nat.cast_one]
  have hE1_nonneg : (0 : ℝ) ≤ (E : ℝ) - 1 := by rw [← hE1_eq]; exact Nat.cast_nonneg _
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2b_le2 : 2 / (b : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have havg0 : ∀ u, 0 ≤ ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ := fun u ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hmom0 : ∀ u, 0 ≤ ∫ ξ, momConsensusErr (st u ξ) ∂μ := fun u ↦
    integral_nonneg fun ξ ↦ momConsensusErr_nonneg (st u ξ)
  -- Step 1: Sum the per-iteration epoch bound weighted by `η t`.
  have hsum1 :
      ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ ≤
        ((6 / (b : ℝ)) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) * P.ζ ^ 2) *
          ∑ t ∈ Finset.range T, η t * ∑ u ∈ Finset.Ico ((t / E) * E) t, (β u) ^ 2 +
        3 * P.L ^ 2 * (2 / (b : ℝ) + ((E : ℝ) - 1)) *
          ∑ t ∈ Finset.range T, η t * ∑ u ∈ Finset.Ico ((t / E) * E) t,
            (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ) := by
    have hsplit : ∀ t ∈ Finset.range T,
        η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ ≤
          ((6 / (b : ℝ)) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) * P.ζ ^ 2) *
            (η t * ∑ u ∈ Finset.Ico ((t / E) * E) t, (β u) ^ 2) +
          3 * P.L ^ 2 * (2 / (b : ℝ) + ((E : ℝ) - 1)) *
            (η t * ∑ u ∈ Finset.Ico ((t / E) * E) t,
              (η u) ^ 2 *
                (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ)) := by
      intro t ht
      have h := integral_momConsensusErr_le_epoch_sum (T := T) hE hb P hη0 hβ0 hβ1 x₀
        (Finset.mem_range.mp ht).le
      dsimp only at h
      rw [hE1_eq] at h
      calc
        η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ
            ≤ η t * ((6 / (b : ℝ)) * P.σ ^ 2 * ∑ u ∈ Finset.Ico ((t / E) * E) t, (β u) ^ 2 +
                3 * P.L ^ 2 * (2 / (b : ℝ) + ((E : ℝ) - 1)) *
                  ∑ u ∈ Finset.Ico ((t / E) * E) t,
                    (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
                      ∫ ξ, momConsensusErr (st u ξ) ∂μ) +
                3 * ((E : ℝ) - 1) * P.ζ ^ 2 * ∑ u ∈ Finset.Ico ((t / E) * E) t, (β u) ^ 2) :=
              mul_le_mul_of_nonneg_left h (hη0 t)
        _ = _ := by ring
    calc
      ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ
          ≤ ∑ t ∈ Finset.range T, _ := Finset.sum_le_sum hsplit
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Step 2: Apply `sum_weighted_epoch_Ico_le` to both double sums.
  have hds1 := sum_weighted_epoch_Ico_le hE T hη0 hη_anti (a := fun u ↦ (β u) ^ 2)
    fun u ↦ sq_nonneg _
  have hds2 := sum_weighted_epoch_Ico_le hE T hη0 hη_anti
    (a := fun u ↦ (η u) ^ 2 * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
      ∫ ξ, momConsensusErr (st u ξ) ∂μ))
    fun u ↦ mul_nonneg (sq_nonneg _) (add_nonneg (havg0 u) (hmom0 u))
  rw [hE1_eq] at hds1 hds2
  have hprod_le : ((E : ℝ) - 1) * (2 / (b : ℝ) + ((E : ℝ) - 1)) ≤ (E : ℝ) ^ 2 := by
    nlinarith [hE1_nonneg, h2b_le2]
  have hcoeff1_le : ((6 / (b : ℝ)) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) * P.ζ ^ 2) * ((E : ℝ) - 1) ≤
      6 * ((E : ℝ) - 1) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 := by
    have h6b : 6 / (b : ℝ) ≤ 6 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h6bσ : 6 / (b : ℝ) * P.σ ^ 2 ≤ 6 * P.σ ^ 2 :=
      mul_le_mul_of_nonneg_right h6b (sq_nonneg _)
    nlinarith [h6bσ, hE1_nonneg]
  have hsum_β_nonneg : 0 ≤ ∑ u ∈ Finset.range T, η u * (β u) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (hη0 u) (sq_nonneg _)
  have hsum_η3_le :
      3 * P.L ^ 2 * (2 / (b : ℝ) + ((E : ℝ) - 1)) *
        (((E : ℝ) - 1) * ∑ u ∈ Finset.range T, η u * ((η u) ^ 2 *
          (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ))) ≤
        (3 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
        (3 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
    calc
      3 * P.L ^ 2 * (2 / (b : ℝ) + ((E : ℝ) - 1)) *
          (((E : ℝ) - 1) * ∑ u ∈ Finset.range T, η u * ((η u) ^ 2 *
            (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ)))
          = ∑ u ∈ Finset.range T,
              (3 * P.L ^ 2 * (((E : ℝ) - 1) * (2 / (b : ℝ) + ((E : ℝ) - 1))) * (η u) ^ 2) *
                (η u * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
      _ ≤ ∑ u ∈ Finset.range T,
            (3 / 256 : ℝ) *
              (η u * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ)) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have hcu : 3 * P.L ^ 2 * (((E : ℝ) - 1) * (2 / (b : ℝ) + ((E : ℝ) - 1))) *
                (η u) ^ 2 ≤ 3 / 256 := by
              have hη2 : (η u) ^ 2 ≤ (1 / (16 * P.L * (E : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (hη0 u) (hη_le u) 2
              calc
                3 * P.L ^ 2 * (((E : ℝ) - 1) * (2 / (b : ℝ) + ((E : ℝ) - 1))) * (η u) ^ 2
                    ≤ 3 * P.L ^ 2 * (E : ℝ) ^ 2 * (1 / (16 * P.L * (E : ℝ))) ^ 2 := by
                      have hprod0 : 0 ≤ ((E : ℝ) - 1) * (2 / (b : ℝ) + ((E : ℝ) - 1)) := by
                        positivity
                      gcongr
                _ = 3 / 256 := by field_simp [P.hL.ne', hEpos.ne']; ring
            exact mul_le_mul_of_nonneg_right hcu
              (mul_nonneg (hη0 u) (add_nonneg (havg0 u) (hmom0 u)))
      _ = (3 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
          (3 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
            have hmul : ∀ u, (3 / 256 : ℝ) *
                (η u * (∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ + ∫ ξ, momConsensusErr (st u ξ) ∂μ)) =
                (3 / 256 : ℝ) * (η u * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ) +
                (3 / 256 : ℝ) * (η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ) := fun u ↦ by ring
            simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcombined :
      ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ ≤
        (6 * ((E : ℝ) - 1) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2) *
          ∑ u ∈ Finset.range T, η u * (β u) ^ 2 +
        (3 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ +
        (3 / 256 : ℝ) * ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ := by
    have hA_nonneg : 0 ≤ (6 / (b : ℝ)) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) * P.ζ ^ 2 := by positivity
    have hB_nonneg : 0 ≤ 3 * P.L ^ 2 * (2 / (b : ℝ) + ((E : ℝ) - 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hds1 hA_nonneg
    have h2 := mul_le_mul_of_nonneg_left hds2 hB_nonneg
    have h1' : ((6 / (b : ℝ)) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) * P.ζ ^ 2) *
        (((E : ℝ) - 1) * ∑ u ∈ Finset.range T, η u * (β u) ^ 2) ≤
        (6 * ((E : ℝ) - 1) * P.σ ^ 2 + 3 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2) *
          ∑ u ∈ Finset.range T, η u * (β u) ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff1_le hsum_β_nonneg
    linarith [hsum1, h1, h1', h2, hsum_η3_le]
  have hsum_mom_nonneg : 0 ≤ ∑ u ∈ Finset.range T, η u * ∫ ξ, momConsensusErr (st u ξ) ∂μ :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (hη0 u) (hmom0 u)
  linarith

end ConsensusBounds

end Papers.arxiv_2412_11660
