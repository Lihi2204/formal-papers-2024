module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2410_08714.Stationary
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.MarkovChain.Period
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.Invariant

/-!
# Irreducibility, Aperiodicity, and Total-Variation Convergence

This module proves that whenever `σ` satisfies `(☆)`, the `σ`-MultiQueue Markov kernel
`multiQueueKernel σ` on `State n` is irreducible and aperiodic, admits `stationaryMeasure σ hσ`
as its unique stationary probability distribution, and converges in total variation distance to
`stationaryMeasure σ hσ` from every initial probability law (`main.tex`, lines 416–427, citing
Norris, *Markov Chains*, Theorem 1.8.3).

## Main results

* `isIrreducible_multiQueueKernel`: counting-measure irreducibility of `multiQueueKernel σ`.
* `isAperiodic_multiQueueKernel`: aperiodicity of `multiQueueKernel σ`.
* `unique_stationaryMeasure`: uniqueness of the stationary probability distribution.
* `tendsto_tvDist_pow_comp_multiQueueKernel`: convergence in total variation distance from
  every initial probability measure `ν`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2410_08714

/-- Positive one-step transition mass when ball `i` overtakes through zeros to ball `j` and
consumes one dot from `d_j > 0`. -/
private theorem multiQueueStepFrom_pos_overtake_stop (n : ℕ) (d : State n) (i j : Fin n)
    (hij : i.1 ≤ j.1) (hj_lt : j.1 + 1 < n)
    (hd_zero : ∀ k : Fin (n - 1), i.1 ≤ k.1 → k.1 < j.1 → d k = 0)
    (hdj : 0 < d ⟨j.1, by omega⟩) :
    0 < multiQueueStepFrom n d i (d - unitVec n j) := by
  have haux : ∀ diff (i : Fin n), j.1 - i.1 = diff → i.1 ≤ j.1 →
      (∀ k : Fin (n - 1), i.1 ≤ k.1 → k.1 < j.1 → d k = 0) →
      0 < multiQueueStepFrom n d i (d - unitVec n j) := by
    intro diff
    induction diff with
    | zero =>
      intro i hdiff hij' _
      have hij_eq : i = j := Fin.ext (by omega)
      subst hij_eq
      rw [multiQueueStepFrom_eq_map, transitionTraceFrom_pos n d i hj_lt hdj, PMF.map_bind,
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool, bernoulli_stopProb_true]
      simp only [↓reduceIte, PMF.pure_map, PMF.pure_apply, mul_one]
      exact lt_of_lt_of_le (by simp [ENNReal.inv_pos]) le_self_add
    | succ diff ih =>
      intro i hdiff hij' hz
      have hi_lt : i.1 + 1 < n := by omega
      have hdi : d ⟨i.1, by omega⟩ = 0 := hz ⟨i.1, by omega⟩ le_rfl (by dsimp only; omega)
      have hstep : multiQueueStepFrom n d i (d - unitVec n j) =
          multiQueueStepFrom n d ⟨i.1 + 1, hi_lt⟩ (d - unitVec n j) := by
        rw [multiQueueStepFrom_eq_map, multiQueueStepFrom_eq_map,
          transitionTraceFrom_zero n d i hi_lt hdi, PMF.map_comp]
        rfl
      rw [hstep]
      exact ih ⟨i.1 + 1, hi_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
        (fun k hk1 hk2 => hz k (by dsimp only at hk1; omega) hk2)
  exact haux (j.1 - i.1) i rfl hij hd_zero

/-- Positive one-step transition mass at `0` (ball `0` overtakes all zeros to ball `n - 1` and
immediately stops). -/
private theorem multiQueueStepFrom_zero_self_pos (n : ℕ) (hn : 0 < n) :
    0 < multiQueueStepFrom n (0 : State n) ⟨0, hn⟩ (0 : State n) := by
  have haux : ∀ rem (i : Fin n), n - 1 - i.1 = rem →
      0 < multiQueueStepFrom n (0 : State n) i (0 : State n) := by
    intro rem
    induction rem with
    | zero =>
      intro i hrem
      have hi : i.1 + 1 = n := by omega
      rw [multiQueueStepFrom_eq_map, transitionTraceFrom_last_step n 0 i hi, PMF.map_bind,
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool, bernoulli_stopProb_true]
      simp only [↓reduceIte, PMF.pure_map, PMF.pure_apply, mul_one]
      exact lt_of_lt_of_le (by simp [ENNReal.inv_pos]) le_self_add
    | succ rem ih =>
      intro i hrem
      have hilt : i.1 + 1 < n := by omega
      have hstep : multiQueueStepFrom n (0 : State n) i 0 =
          multiQueueStepFrom n (0 : State n) ⟨i.1 + 1, hilt⟩ 0 := by
        rw [multiQueueStepFrom_eq_map, multiQueueStepFrom_eq_map,
          transitionTraceFrom_zero n 0 i hilt rfl, PMF.map_comp]
        rfl
      rw [hstep]
      exact ih ⟨i.1 + 1, hilt⟩ (by dsimp only; omega)
  exact haux (n - 1) ⟨0, hn⟩ (by simp)

/-- Positive one-step probability of skipping `a` dots at ball `k` (`0 < k.1`) and stopping,
when all coordinates `< k.1` vanish and `d_k ≥ a + 1` (or `k.1 + 1 = n`). -/
private theorem multiQueueStepFrom_skip_stop_pos (n : ℕ) (k : Fin n) (hk : 0 < k.1)
    (a : ℕ) (d : State n)
    (hpre : ∀ j : Fin (n - 1), j.1 < k.1 → d j = 0)
    (hcap : k.1 + 1 = n ∨ ∃ h : k.1 < n - 1, a + 1 ≤ d ⟨k.1, h⟩) :
    0 < multiQueueStepFrom n d ⟨0, by omega⟩
      (d - (a + 1) • unitVec n k + a • prevUnitVec n k) := by
  let target : State n := d - (a + 1) • unitVec n k + a • prevUnitVec n k
  have hovertake : ∀ diff (i : Fin n), k.1 - i.1 = diff → i.1 ≤ k.1 →
      multiQueueStepFrom n d i target = multiQueueStepFrom n d k target := by
    intro diff
    induction diff with
    | zero =>
      intro i hdiff hik
      have : i = k := Fin.ext (by omega)
      subst this
      rfl
    | succ diff ih =>
      intro i hdiff hik
      have hilt : i.1 + 1 < n := by omega
      have hdi : d ⟨i.1, by omega⟩ = 0 := hpre ⟨i.1, by omega⟩ (by dsimp only; omega)
      have hstep : multiQueueStepFrom n d i target =
          multiQueueStepFrom n d ⟨i.1 + 1, hilt⟩ target := by
        rw [multiQueueStepFrom_eq_map, multiQueueStepFrom_eq_map,
          transitionTraceFrom_zero n d i hilt hdi, PMF.map_comp]
        rfl
      rw [hstep]
      exact ih ⟨i.1 + 1, hilt⟩ (by dsimp only; omega) (by dsimp only; omega)
  change 0 < multiQueueStepFrom n d ⟨0, by omega⟩ target
  rw [hovertake k.1 ⟨0, by omega⟩ (by simp) (Nat.zero_le _)]
  dsimp only [target]
  have hskip : ∀ a (d : State n),
      (k.1 + 1 = n ∨ ∃ h : k.1 < n - 1, a + 1 ≤ d ⟨k.1, h⟩) →
      0 < multiQueueStepFrom n d k (d - (a + 1) • unitVec n k + a • prevUnitVec n k) := by
    intro a
    induction a with
    | zero =>
      intro d hc
      simp only [zero_add, one_smul, zero_smul, add_zero]
      rcases hc with hlast | ⟨hlt, hge⟩
      · have hsub : d - unitVec n k = d := by
          rw [unitVec_last n k hlast]
          funext j
          exact Nat.sub_zero (d j)
        rw [hsub, multiQueueStepFrom_eq_map, transitionTraceFrom_last_step n d k hlast,
          PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, bernoulli_stopProb_true]
        simp only [↓reduceIte, PMF.pure_map, PMF.pure_apply, mul_one]
        exact lt_of_lt_of_le (by simp [ENNReal.inv_pos]) le_self_add
      · rw [multiQueueStepFrom_eq_map, transitionTraceFrom_pos n d k (by omega) (by omega),
          PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, bernoulli_stopProb_true]
        simp only [↓reduceIte, PMF.pure_map, PMF.pure_apply, mul_one]
        exact lt_of_lt_of_le (by simp [ENNReal.inv_pos]) le_self_add
    | succ a iha =>
      intro d hc
      have hskip_pos : (0 : ℝ≥0∞) < ((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞) :=
        ENNReal.div_pos (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _)
      have htarget_eq :
          d - (a + 1 + 1) • unitVec n k + (a + 1) • prevUnitVec n k =
            (d - unitVec n k + prevUnitVec n k) - (a + 1) • unitVec n k +
              a • prevUnitVec n k := by
        funext j
        change d j - (a + 1 + 1) * unitVec n k j + (a + 1) * prevUnitVec n k j =
          d j - unitVec n k j + prevUnitVec n k j - (a + 1) * unitVec n k j +
            a * prevUnitVec n k j
        by_cases hj : j.1 = k.1
        · rcases hc with hlast | ⟨hlt, _⟩
          · omega
          · have hj_eq : j = ⟨k.1, hlt⟩ := Fin.ext hj
            rw [hj_eq, unitVec_self, prevUnitVec_apply_eq]
            omega
        · rw [unitVec_ne n k j hj]
          by_cases hjp : j.1 + 1 = k.1
          · have hjp_eq : j = ⟨k.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hjp_eq, prevUnitVec_apply_self n k hk]
            omega
          · rw [prevUnitVec_apply_ne n k j hjp]
            omega
      rcases hc with hlast | ⟨hlt, hge⟩
      · have hu0 : unitVec n k = 0 := unitVec_last n k hlast
        have hstep_ge :
            (((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞)) *
                multiQueueStepFrom n (d + prevUnitVec n k) k
                  (d - (a + 1 + 1) • unitVec n k + (a + 1) • prevUnitVec n k) ≤
              multiQueueStepFrom n d k
                (d - (a + 1 + 1) • unitVec n k + (a + 1) • prevUnitVec n k) := by
          conv_rhs =>
            rw [multiQueueStepFrom_eq_map, transitionTraceFrom_last_step n d k hlast,
              PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
              bernoulli_stopProb_false]
          simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
          rw [multiQueueStepFrom_eq_map]
          exact le_add_of_nonneg_left zero_le
        refine lt_of_lt_of_le ?_ hstep_ge
        have hsub0 : d - unitVec n k = d := by
          rw [hu0]
          funext j
          exact Nat.sub_zero (d j)
        rw [htarget_eq, hsub0]
        exact ENNReal.mul_pos hskip_pos.ne' (iha (d + prevUnitVec n k) (Or.inl hlast)).ne'
      · have hstep_ge :
            (((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞)) *
                multiQueueStepFrom n (d - unitVec n k + prevUnitVec n k) k
                  (d - (a + 1 + 1) • unitVec n k + (a + 1) • prevUnitVec n k) ≤
              multiQueueStepFrom n d k
                (d - (a + 1 + 1) • unitVec n k + (a + 1) • prevUnitVec n k) := by
          conv_rhs =>
            rw [multiQueueStepFrom_eq_map, transitionTraceFrom_pos n d k (by omega) (by omega),
              PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
              bernoulli_stopProb_false]
          simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
          rw [multiQueueStepFrom_eq_map]
          exact le_add_of_nonneg_left zero_le
        refine lt_of_lt_of_le ?_ hstep_ge
        rw [htarget_eq]
        have hcap' : a + 1 ≤ (d - unitVec n k + prevUnitVec n k) ⟨k.1, hlt⟩ := by
          change a + 1 ≤ d ⟨k.1, hlt⟩ - unitVec n k ⟨k.1, hlt⟩ + prevUnitVec n k ⟨k.1, hlt⟩
          rw [unitVec_self, prevUnitVec_apply_eq]
          omega
        exact ENNReal.mul_pos hskip_pos.ne' (iha _ (Or.inr ⟨hlt, hcap'⟩)).ne'
  exact hskip a d hcap

/-- Helper: positive one-step kernel transition from ball `0` when `σ` satisfies `(☆)`. -/
private theorem kernel_pos_of_stepFrom_zero {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ)
    {d d' : State n} (h : 0 < multiQueueStepFrom n d ⟨0, pos_of_pmf_fin σ⟩ d') :
    0 < multiQueueKernel σ d {d'} := by
  rw [multiQueueKernel_eq_ofPMF, Kernel.ofPMF_apply_singleton, multiQueueStep_eq_bind,
    PMF.bind_apply, tsum_fintype]
  refine lt_of_lt_of_le (ENNReal.mul_pos hσ.sigma_zero_ne_zero h.ne') ?_
  exact Finset.single_le_sum (f := fun i : Fin n => σ i * multiQueueStepFrom n d i d')
    (fun _ _ => zero_le) (Finset.mem_univ (⟨0, pos_of_pmf_fin σ⟩ : Fin n))

/-- Every state reaches `0` under `multiQueueKernel σ` when `σ` satisfies `(☆)`. -/
private theorem reaches_zero {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) (d : State n) :
    (multiQueueKernel σ).Reaches d 0 := by
  have haux : ∀ s (d : State n), (∑ j : Fin (n - 1), d j) = s →
      (multiQueueKernel σ).Reaches d 0 := by
    intro s
    induction s with
    | zero =>
      intro d hd
      have h0 : d = 0 := funext fun j => Finset.sum_eq_zero_iff.mp hd j (Finset.mem_univ j)
      rw [h0]
      exact Kernel.Reaches.refl 0
    | succ s ih =>
      intro d hd
      have hex : ∃ j : Fin (n - 1), d j ≠ 0 := by
        by_contra h
        push Not at h
        have : ∑ j : Fin (n - 1), d j = 0 := Finset.sum_eq_zero fun j _ => h j
        omega
      let S : Finset ℕ := (Finset.univ.filter fun j : Fin (n - 1) => d j ≠ 0).image Fin.val
      have hSne : S.Nonempty := by
        obtain ⟨j, hj⟩ := hex
        exact ⟨j.1, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩
      let m := S.min' hSne
      have hm_mem : m ∈ S := Finset.min'_mem S hSne
      obtain ⟨j0, hj0_filt, hj0_val⟩ := Finset.mem_image.mp hm_mem
      have hj0_ne : d j0 ≠ 0 := (Finset.mem_filter.mp hj0_filt).2
      have hmin : ∀ k : Fin (n - 1), k.1 < j0.1 → d k = 0 := by
        intro k hk
        by_contra hne
        have hk_mem : k.1 ∈ S :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
        have := Finset.min'_le S k.1 hk_mem
        omega
      let j : Fin n := ⟨j0.1, by omega⟩
      have hstep_pos : 0 < multiQueueKernel σ d {d - unitVec n j} :=
        kernel_pos_of_stepFrom_zero hσ <|
          multiQueueStepFrom_pos_overtake_stop n d ⟨0, pos_of_pmf_fin σ⟩ j
            (Nat.zero_le _) (by dsimp [j]; omega)
            (fun k _ hk => hmin k (by simpa [j] using hk))
            (by simpa [j] using Nat.pos_of_ne_zero hj0_ne)
      have hsum_dec : ∑ k : Fin (n - 1), (d - unitVec n j) k = s := by
        have hsum_eq : (∑ k : Fin (n - 1), (d - unitVec n j) k) + 1 =
            ∑ k : Fin (n - 1), d k := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
          have hrest : ∑ k ∈ Finset.univ.erase j0, (d - unitVec n j) k =
              ∑ k ∈ Finset.univ.erase j0, d k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k.1 ≠ j.1 := fun h =>
              (Finset.mem_erase.mp hk).1 (Fin.ext (by dsimp [j] at h; exact h))
            change d k - unitVec n j k = d k
            rw [unitVec_ne n j k hne, Nat.sub_zero]
          rw [hrest]
          have hj0_sub : (d - unitVec n j) j0 + 1 = d j0 := by
            change d j0 - unitVec n j j0 + 1 = d j0
            have : unitVec n j j0 = 1 := by
              rw [unitVec_apply]
              simp [j]
            rw [this]
            omega
          omega
        omega
      exact (Kernel.reaches_of_pos hstep_pos).trans (ih (d - unitVec n j) hsum_dec)
  exact haux (∑ j : Fin (n - 1), d j) d rfl

/-- `0` reaches every state `d` under `multiQueueKernel σ` when `σ` satisfies `(☆)`. -/
private theorem zero_reaches {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) (d : State n) :
    (multiQueueKernel σ).Reaches 0 d := by
  have hn : 0 < n := pos_of_pmf_fin σ
  have haux : ∀ r (d : State n), (∀ j : Fin (n - 1), j.1 < n - 1 - r → d j = 0) →
      (multiQueueKernel σ).Reaches 0 d := by
    intro r
    induction r with
    | zero =>
      intro d hd
      have h0 : d = 0 := funext fun j => hd j (by omega)
      rw [h0]
      exact Kernel.Reaches.refl 0
    | succ r ih =>
      intro d hd
      by_cases hr : r < n - 1
      · let idx : ℕ := n - 1 - (r + 1)
        have hidx_lt : idx < n - 1 := by omega
        let k : Fin n := ⟨idx + 1, by omega⟩
        have hk_pos : 0 < k.1 := Nat.succ_pos idx
        let a : ℕ := d ⟨idx, hidx_lt⟩
        let dPrev : State n := fun j =>
          if j.1 = idx then 0
          else if j.1 = idx + 1 then d j + a + 1
          else d j
        have hdPrev_zero : ∀ j : Fin (n - 1), j.1 < n - 1 - r → dPrev j = 0 := by
          intro j hj
          dsimp [dPrev]
          split_ifs with h1 h2
          · rfl
          · omega
          · exact hd j (by omega)
        have hstep_eq : dPrev - (a + 1) • unitVec n k + a • prevUnitVec n k = d := by
          funext j
          change dPrev j - (a + 1) * unitVec n k j + a * prevUnitVec n k j = d j
          by_cases hj1 : j.1 = idx
          · have hj_eq : j = ⟨idx, hidx_lt⟩ := Fin.ext hj1
            rw [hj_eq]
            have hpu : prevUnitVec n k ⟨idx, hidx_lt⟩ = 1 := by
              simpa [k] using prevUnitVec_apply_self n k hk_pos
            have hu : unitVec n k ⟨idx, hidx_lt⟩ = 0 :=
              unitVec_ne n k ⟨idx, hidx_lt⟩ (by dsimp [k]; omega)
            simp [dPrev, a, hpu, hu]
          · by_cases hj2 : j.1 = idx + 1
            · have hu : unitVec n k j = 1 := by
                rw [unitVec_apply]
                simp [k, hj2]
              have hpu : prevUnitVec n k j = 0 :=
                prevUnitVec_apply_ne n k j (by dsimp [k]; omega)
              have hdPrev_j : dPrev j = d j + a + 1 := by
                dsimp [dPrev]
                simp [hj2]
              rw [hdPrev_j, hu, hpu]
              omega
            · have hu : unitVec n k j = 0 := unitVec_ne n k j (by dsimp [k]; omega)
              have hpu : prevUnitVec n k j = 0 :=
                prevUnitVec_apply_ne n k j (by dsimp [k]; omega)
              simp [dPrev, hj1, hj2, hu, hpu]
        have hcap : k.1 + 1 = n ∨ ∃ h : k.1 < n - 1, a + 1 ≤ dPrev ⟨k.1, h⟩ := by
          by_cases hlast : k.1 + 1 = n
          · exact Or.inl hlast
          · refine Or.inr ⟨by omega, ?_⟩
            dsimp [dPrev, k]
            have hne : idx + 1 ≠ idx := by omega
            simp only [hne, ↓reduceIte]
            omega
        have hidx_succ : idx + 1 = n - 1 - r := by
          dsimp only [idx]
          rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hr)]
        have hpre_k : ∀ j : Fin (n - 1), j.1 < k.1 → dPrev j = 0 := by
          intro j hj
          have hlt : j.1 < n - 1 - r := by
            have hkval : k.1 = idx + 1 := rfl
            rw [← hidx_succ, ← hkval]
            exact hj
          exact hdPrev_zero j hlt
        have hstep_pos : 0 < multiQueueKernel σ dPrev {d} := by
          rw [← hstep_eq]
          exact kernel_pos_of_stepFrom_zero hσ <|
            multiQueueStepFrom_skip_stop_pos n k hk_pos a dPrev hpre_k hcap
        exact (ih dPrev hdPrev_zero).trans (Kernel.reaches_of_pos hstep_pos)
      · exact ih d (fun j hj => hd j (by omega))
  exact haux (n - 1) d (fun j hj => by omega)

/-- The `σ`-MultiQueue Markov kernel is irreducible with respect to counting measure whenever
`σ` satisfies `(☆)` (`main.tex`, proof of Theorem `thm:main`, line 419). -/
theorem isIrreducible_multiQueueKernel {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    Kernel.IsIrreducible Measure.count (multiQueueKernel σ) :=
  Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y =>
    (reaches_zero σ hσ x).trans (zero_reaches σ hσ y)

/-- The `σ`-MultiQueue Markov kernel is aperiodic whenever `σ` satisfies `(☆)` (`main.tex`,
proof of Theorem `thm:main`, line 420). -/
theorem isAperiodic_multiQueueKernel {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    (multiQueueKernel σ).IsAperiodic := by
  have : Kernel.IsIrreducible Measure.count (multiQueueKernel σ) :=
    isIrreducible_multiQueueKernel σ hσ
  rw [Kernel.isAperiodic_iff_period_eq_one (0 : State n)]
  exact Kernel.period_eq_one_of_pos_apply
    (kernel_pos_of_stepFrom_zero hσ (multiQueueStepFrom_zero_self_pos n (pos_of_pmf_fin σ)))

/-- Uniqueness of the stationary probability distribution of `multiQueueKernel σ` under `(☆)`
(`main.tex`, line 421). -/
theorem unique_stationaryMeasure {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    {μ : Measure (State n)} [IsProbabilityMeasure μ]
    (hμ : (multiQueueKernel σ).Invariant μ) :
    μ = stationaryMeasure σ hσ := by
  have : Kernel.IsIrreducible Measure.count (multiQueueKernel σ) :=
    isIrreducible_multiQueueKernel σ hσ
  have hstat := thm_stationary σ hσ
  have hpos := (Kernel.exists_invariant_probability_iff_forall_isPositiveRecurrent
    (κ := multiQueueKernel σ)).mp ⟨stationaryMeasure σ hσ, inferInstance, hstat⟩ (0 : State n)
  obtain ⟨π₀, _, huniq⟩ := hpos.existsUnique_invariant_probability
  exact (huniq μ ⟨inferInstance, hμ⟩).trans
    (huniq (stationaryMeasure σ hσ) ⟨inferInstance, hstat⟩).symm

/-- Total-variation convergence of the `s`-step distribution `P^s ν` to `stationaryMeasure σ hσ`
from every initial probability measure `ν` on `State n` (`main.tex`, line 421, Norris
Theorem 1.8.3). -/
theorem tendsto_tvDist_pow_comp_multiQueueKernel {n : ℕ} (σ : PMF (Fin n))
    (hσ : SatisfiesStar σ) (ν : Measure (State n)) [IsProbabilityMeasure ν] :
    Tendsto (fun s : ℕ => tvDist (((multiQueueKernel σ) ^ s) ∘ₘ ν) (stationaryMeasure σ hσ))
      atTop (𝓝 0) := by
  have : Kernel.IsIrreducible Measure.count (multiQueueKernel σ) :=
    isIrreducible_multiQueueKernel σ hσ
  exact (thm_stationary σ hσ).tendsto_tvDist_pow_comp (isAperiodic_multiQueueKernel σ hσ) ν

end Papers.arxiv_2410_08714
