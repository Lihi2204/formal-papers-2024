module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.AsyncCollectionExec

/-!
# Stopped Coupon-Collector Supermartingale for Asynchronous Batch Collection

Harmonic workload bounds, trajectory distribution `trajPMF`, stopped fast-worker counter
`stoppedFast`, and the stopped coupon-collector supermartingale inequality
`trajPMF_supermartingale` (`\eqref{eq:hzHdbQumZOGv}` in `arXiv:2405.15545v1`) under standard
Lean axioms. (The pathwise wall-clock bounds and expected completion-time theorems live in
`Papers.arxiv_2405_15545.AsyncCollectionTime`.)

## Main declarations

* **Coupon-collector workload**: `Papers.arxiv_2405_15545.couponWorkload`,
  `Papers.arxiv_2405_15545.couponWorkload_nonneg`,
  `Papers.arxiv_2405_15545.harmTail`,
  `Papers.arxiv_2405_15545.harmTail_le_three_mul_couponWorkload`.
* **Trajectory process & stopped supermartingale**:
  `Papers.arxiv_2405_15545.unassigned`, `Papers.arxiv_2405_15545.snocState`,
  `Papers.arxiv_2405_15545.trajPMF`, `Papers.arxiv_2405_15545.activeAll`,
  `Papers.arxiv_2405_15545.stoppedFast`, `Papers.arxiv_2405_15545.stoppedPot`,
  `Papers.arxiv_2405_15545.trajPMF_supermartingale`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):
* `\label{thm:compute_batch}` (`\eqref{eq:hzHdbQumZOGv}`, lines 783–844):
  `unassigned`, `harmTail`, `stoppedFast`, `stoppedPot`, `trajPMF_supermartingale`,
  `harmTail_le_three_mul_couponWorkload`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_15545

/-! ### Coupon-collector workload and harmonic series estimate -/

/-- Effective batch workload `S + min(S, n) * log(min(S, n))` accounting for coupon-collector
collisions in `ComputeBatchAnySampling`. -/
noncomputable def couponWorkload (n S : ℕ) : ℝ :=
  (S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)

theorem couponWorkload_def (n S : ℕ) :
    couponWorkload n S = (S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ) := by rfl

theorem min_mul_log_min_nat_nonneg (a b : ℕ) :
    0 ≤ ((min a b : ℕ) : ℝ) * Real.log ((min a b : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (min a b) with h0 | hpos
  · simp [h0]
  · refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    exact_mod_cast hpos

theorem couponWorkload_nonneg (n S : ℕ) : 0 ≤ couponWorkload n S :=
  add_nonneg (Nat.cast_nonneg S) (min_mul_log_min_nat_nonneg S n)

private lemma sum_Icc_inv_le_one_add_log :
    ∀ M : ℕ, 1 ≤ M → ∑ p ∈ Finset.Icc 1 M, (p : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | (m + 1) + 1, _ => by
    have hm1 : 1 ≤ m + 1 := by omega
    have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have ih := sum_Icc_inv_le_one_add_log (m + 1) hm1
    set x : ℝ := ((m + 2 : ℕ) : ℝ)
    have hx_gt : (1 : ℝ) < x := by
      dsimp [x]; exact_mod_cast (show 1 < m + 2 by omega)
    have hx_pos : 0 < x := by linarith
    have hx1_pos : 0 < x - 1 := by linarith
    have hexp : (x - 1) / x ≤ Real.exp (-x⁻¹) := by
      have h1 : (x - 1) / x = -x⁻¹ + 1 := by
        rw [sub_div, div_self hx_pos.ne', one_div]; ring
      rw [h1]; exact Real.add_one_le_exp (-x⁻¹)
    have hlog := Real.log_le_log (div_pos hx1_pos hx_pos) hexp
    rw [Real.log_exp, Real.log_div hx1_pos.ne' hx_pos.ne'] at hlog
    have hx1_eq : x - 1 = ((m + 1 : ℕ) : ℝ) := by
      dsimp [x]; push_cast; ring
    rw [hx1_eq] at hlog
    linarith

/-- Coupon-collector harmonic potential `∑_{p=1}^u (1 + K / p)` on `u` remaining unassigned slots
and `K` fast-worker slots. -/
noncomputable def harmTail (K : ℕ) : ℕ → ℝ
  | 0 => 0
  | u + 1 => harmTail K u + (1 + (K : ℝ) / ((u : ℝ) + 1))

@[simp] theorem harmTail_zero (K : ℕ) : harmTail K 0 = 0 := by rfl

@[simp] theorem harmTail_succ (K u : ℕ) :
    harmTail K (u + 1) = harmTail K u + (1 + (K : ℝ) / ((u : ℝ) + 1)) := by rfl

theorem harmTail_nonneg (K : ℕ) : ∀ u : ℕ, 0 ≤ harmTail K u
  | 0 => le_rfl
  | u + 1 => add_nonneg (harmTail_nonneg K u) (by positivity)

theorem harmTail_mono (K : ℕ) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    harmTail K u₁ ≤ harmTail K u₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (le_add_of_nonneg_right (by positivity))

private lemma harmTail_eq_sum (K : ℕ) :
    ∀ u : ℕ, harmTail K u = (u : ℝ) + (K : ℝ) * ∑ p ∈ Finset.Icc 1 u, (p : ℝ)⁻¹
  | 0 => by simp [harmTail]
  | u + 1 => by
    have hsplit : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : u + 1 ∉ Finset.Icc 1 u := by simp
    rw [harmTail, harmTail_eq_sum K u, hsplit, Finset.sum_insert hnot, mul_add]
    push_cast; ring

/-- Harmonic tail bound `harmTail K S ≤ 3 * S + min(S, n) * log(min(S, n))` for `K ≤ min(S, n)`. -/
theorem harmTail_le_three_mul_couponWorkload {n S K : ℕ} (hn : 0 < n) (hS : 0 < S)
    (hK : K ≤ min S n) :
    harmTail K S ≤ 3 * (S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ) := by
  set M := min S n
  have hM_le_S : M ≤ S := Nat.min_le_left S n
  have hM_pos : 1 ≤ M := Nat.le_min.2 ⟨hS, hn⟩
  rw [harmTail_eq_sum]
  have hsum_nn : 0 ≤ ∑ p ∈ Finset.Icc 1 S, (p : ℝ)⁻¹ :=
    Finset.sum_nonneg fun p _ ↦ inv_nonneg.2 (Nat.cast_nonneg p)
  have hK_le : (K : ℝ) * ∑ p ∈ Finset.Icc 1 S, (p : ℝ)⁻¹ ≤
      (M : ℝ) * ∑ p ∈ Finset.Icc 1 S, (p : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hK) hsum_nn
  have hunion : Finset.Icc 1 S = Finset.Icc 1 M ∪ Finset.Ioc M S := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M S) :=
    Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
  have hpart : ∑ p ∈ Finset.Icc 1 S, (p : ℝ)⁻¹ =
      (∑ p ∈ Finset.Icc 1 M, (p : ℝ)⁻¹) + (∑ p ∈ Finset.Ioc M S, (p : ℝ)⁻¹) := by
    rw [hunion, Finset.sum_union hdisj]
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have htail : (M : ℝ) * ∑ p ∈ Finset.Ioc M S, (p : ℝ)⁻¹ ≤ (S : ℝ) := by
    have hle : ∑ p ∈ Finset.Ioc M S, (p : ℝ)⁻¹ ≤ ∑ _ ∈ Finset.Ioc M S, (M : ℝ)⁻¹ :=
      Finset.sum_le_sum fun p hp ↦ by
        have hpM : M ≤ p := le_of_lt (Finset.mem_Ioc.1 hp).1
        exact inv_anti₀ hM_real_pos (Nat.cast_le.2 hpM)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hle
    calc (M : ℝ) * ∑ p ∈ Finset.Ioc M S, (p : ℝ)⁻¹
        ≤ (M : ℝ) * (((S - M : ℕ) : ℝ) * (M : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hle hM_real_pos.le
      _ = ((S - M : ℕ) : ℝ) := by field_simp [hM_real_pos.ne']
      _ ≤ (S : ℝ) := Nat.cast_le.2 (Nat.sub_le S M)
  have hhead : (M : ℝ) * ∑ p ∈ Finset.Icc 1 M, (p : ℝ)⁻¹ ≤
      (M : ℝ) + (M : ℝ) * Real.log (M : ℝ) := by
    calc (M : ℝ) * ∑ p ∈ Finset.Icc 1 M, (p : ℝ)⁻¹
        ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log M hM_pos) hM_real_pos.le
      _ = (M : ℝ) + (M : ℝ) * Real.log (M : ℝ) := by ring
  have hMS_real : (M : ℝ) ≤ (S : ℝ) := Nat.cast_le.2 hM_le_S
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hlog_nn : 0 ≤ (M : ℝ) * Real.log (M : ℝ) := min_mul_log_min_nat_nonneg S n
  have hmul_part : (M : ℝ) * ∑ p ∈ Finset.Icc 1 S, (p : ℝ)⁻¹ =
      (M : ℝ) * ∑ p ∈ Finset.Icc 1 M, (p : ℝ)⁻¹ + (M : ℝ) * ∑ p ∈ Finset.Ioc M S, (p : ℝ)⁻¹ := by
    rw [hpart, mul_add]
  linarith

/-! ### Unassigned tasks and stopped coupon-collector supermartingale -/

/-- Set of batch slots in `Fin S` neither yet collected in `st.M` nor currently assigned to any
fast worker in `Fast`. -/
def unassigned {n S : ℕ} (Fast : Finset (Fin n)) (st : BatchCtrlState n S) :
    Finset (Fin S) :=
  (Finset.univ \ st.M) \ (Fast.image st.task)

theorem mem_unassigned_iff {n S : ℕ} {Fast : Finset (Fin n)} {st : BatchCtrlState n S}
    {u : Fin S} :
    u ∈ unassigned Fast st ↔ u ∉ st.M ∧ ∀ i ∈ Fast, st.task i ≠ u := by
  simp [unassigned, Finset.mem_sdiff, Finset.mem_image]

theorem unassigned_eq_empty_of_eq_univ {n S : ℕ} {Fast : Finset (Fin n)}
    {st : BatchCtrlState n S} (hM : st.M = Finset.univ) :
    unassigned Fast st = ∅ := by
  ext u; simp [mem_unassigned_iff, hM]

theorem unassigned_nonempty_ne_univ {n S : ℕ} {Fast : Finset (Fin n)}
    {st : BatchCtrlState n S} (hU : unassigned Fast st ≠ ∅) :
    st.M ≠ Finset.univ := fun hM ↦ hU (unassigned_eq_empty_of_eq_univ hM)

theorem unassigned_card_le {n S : ℕ} (Fast : Finset (Fin n)) (st : BatchCtrlState n S) :
    (unassigned Fast st).card ≤ S :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin S)

private lemma unassigned_slow_step_sub {n S : ℕ} {hn : 0 < n} {d : AsyncSchedule n}
    {Fast : Finset (Fin n)} {st st' : BatchCtrlState n S} (hM : st.M ≠ Finset.univ)
    (hw : nextWorker hn d st ∉ Fast) (hstep : st' ∈ (batchCtrlStep hn d st).support) :
    unassigned Fast st' ⊆ unassigned Fast st := by
  obtain ⟨hM'_eq, _, htask_ne⟩ := batchCtrlStep_support_props hM hstep
  intro u hu; rw [mem_unassigned_iff] at hu ⊢
  refine ⟨fun hm ↦ hu.1 (hM'_eq ▸ Finset.mem_insert_of_mem hm), fun i hi ↦ ?_⟩
  have hiw : i ≠ nextWorker hn d st := fun heq ↦ hw (heq ▸ hi)
  rw [← htask_ne i hiw]; exact hu.2 i hi

private lemma unassigned_fast_update_eq {n S : ℕ} {Fast : Finset (Fin n)}
    {st : BatchCtrlState n S} {w : Fin n} (hw : w ∈ Fast) (j : Fin S) :
    unassigned Fast (BatchCtrlState.mk (insert (st.task w) st.M) (Function.update st.task w j)
      (Function.update st.cnt w (nextCnt (st.cnt w)))) =
      (unassigned Fast st).erase j := by
  ext u; simp only [mem_unassigned_iff, Finset.mem_insert, Finset.mem_erase, not_or]
  constructor
  · rintro ⟨⟨hup, huM⟩, htask⟩
    refine ⟨Ne.symm (by simpa using htask w hw), huM, fun i hi ↦ ?_⟩
    by_cases hiw : i = w
    · subst hiw; exact Ne.symm hup
    · simpa [hiw] using htask i hi
  · rintro ⟨huj, huM, htask⟩
    refine ⟨⟨Ne.symm (htask w hw), huM⟩, fun i hi ↦ ?_⟩
    by_cases hiw : i = w
    · subst hiw; simp [Ne.symm huj]
    · simp [hiw, htask i hi]

private lemma unassigned_sub_sdiff_insert {n S : ℕ} {Fast : Finset (Fin n)}
    {st : BatchCtrlState n S} {w : Fin n} (hw : w ∈ Fast) :
    unassigned Fast st ⊆ Finset.univ \ insert (st.task w) st.M := by
  intro u hu; rw [mem_unassigned_iff] at hu
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or, true_and]
  exact ⟨Ne.symm (hu.2 w hw), hu.1⟩

private lemma card_sdiff_insert_le {n S : ℕ} {Fast : Finset (Fin n)}
    {st : BatchCtrlState n S} {w : Fin n} (hw : w ∈ Fast) :
    (Finset.univ \ insert (st.task w) st.M).card ≤
      (unassigned Fast st).card + min Fast.card S := by
  set R := Finset.univ \ insert (st.task w) st.M
  set U := unassigned Fast st
  have hsub : U ⊆ R := unassigned_sub_sdiff_insert hw
  have hdiff_sub : R \ U ⊆ Fast.image st.task := by
    intro x hx; rw [Finset.mem_sdiff] at hx
    have hxM : x ∉ st.M := fun hm ↦ (Finset.mem_sdiff.1 hx.1).2 (Finset.mem_insert_of_mem hm)
    by_contra hnot
    exact hx.2 (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxM⟩, hnot⟩)
  have himg_le : (Fast.image st.task).card ≤ min Fast.card S :=
    le_min Finset.card_image_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin S))
  have hcard_R : R.card = U.card + (R \ U).card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
  have hdiff_le : (R \ U).card ≤ min Fast.card S := (Finset.card_le_card hdiff_sub).trans himg_le
  omega

private lemma one_step_supermartingale {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (Fast : Finset (Fin n)) (st : BatchCtrlState n S) (hU : unassigned Fast st ≠ ∅) :
    ∑ st' : BatchCtrlState n S, (batchCtrlStep hn d st st').toReal *
        ((if nextWorker hn d st ∈ Fast then (1 : ℝ) else 0) +
          harmTail (min Fast.card S) (unassigned Fast st').card) ≤
      harmTail (min Fast.card S) (unassigned Fast st).card := by
  set K := min Fast.card S
  set w := nextWorker hn d st
  set U := unassigned Fast st
  have hM : st.M ≠ Finset.univ := unassigned_nonempty_ne_univ hU
  have hu_pos : 0 < U.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hU)
  by_cases hw : w ∈ Fast
  · simp only [ite_eq_left hw]
    rw [batchCtrlStep_def, dite_eq_right hM]; dsimp only
    split_ifs with hM'
    · let st₁ : BatchCtrlState n S :=
        { M := insert (st.task w) st.M, task := st.task,
          cnt := Function.update st.cnt w (nextCnt (st.cnt w)) }
      rw [Finset.sum_eq_single st₁]
      · change (PMF.pure st₁ st₁).toReal *
          ((1 : ℝ) + harmTail K (unassigned Fast st₁).card) ≤ harmTail K U.card
        simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
        have hemp : unassigned Fast st₁ = ∅ := unassigned_eq_empty_of_eq_univ hM'
        rw [hemp]; simp only [Finset.card_empty, harmTail, add_zero]
        have h1 : (1 : ℝ) ≤ harmTail K 1 := by simp [harmTail]
        exact h1.trans (harmTail_mono K hu_pos)
      · intro st' _ hne
        change (PMF.pure st₁ st').toReal *
          ((1 : ℝ) + harmTail K (unassigned Fast st').card) = 0
        simp [PMF.pure_apply, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · set R := Finset.univ \ insert (st.task w) st.M
      have hne : R.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hM'; ext x
        simp only [Finset.mem_univ, iff_true]; by_contra hx
        exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩)
      rw [sum_toReal_pmf_map]
      let g : Fin S → BatchCtrlState n S := fun j ↦
        { M := insert (st.task w) st.M, task := Function.update st.task w j,
          cnt := Function.update st.cnt w (nextCnt (st.cnt w)) }
      have hsum_R : ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal *
          ((1 : ℝ) + harmTail K (unassigned Fast (g j)).card) =
          1 + (R.card : ℝ)⁻¹ * ∑ j ∈ R, harmTail K (U.erase j).card := by
        have h1 : ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal *
            ((1 : ℝ) + harmTail K (U.erase j).card) =
            (∑ j : Fin S, (uniformFinsetPMF R hne j).toReal) +
            ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal * harmTail K (U.erase j).card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hfilt : Finset.univ.filter (· ∈ R) = R := by ext x; simp
        have houtside : ∀ j : Fin S, j ∉ R →
            (uniformFinsetPMF R hne j).toReal * harmTail K (U.erase j).card = 0 := by
          intro j hj; rw [uniformFinsetPMF_apply, ite_eq_right hj]; simp
        have hsum_filt : ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal *
            harmTail K (U.erase j).card =
            ∑ j ∈ Finset.univ.filter (· ∈ R), (uniformFinsetPMF R hne j).toReal *
              harmTail K (U.erase j).card := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by
            split_ifs with hj
            · rfl
            · exact houtside j hj
        calc ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal *
              ((1 : ℝ) + harmTail K (unassigned Fast (g j)).card)
            = ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal *
                ((1 : ℝ) + harmTail K (U.erase j).card) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hg : unassigned Fast (g j) = U.erase j := unassigned_fast_update_eq hw j
              rw [hg]
          _ = (∑ j : Fin S, (uniformFinsetPMF R hne j).toReal) +
                ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal * harmTail K (U.erase j).card := h1
          _ = 1 + (R.card : ℝ)⁻¹ * ∑ j ∈ R, harmTail K (U.erase j).card := by
              rw [sum_toReal_pmf_eq_one, hsum_filt, hfilt, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [uniformFinsetPMF_apply, ite_eq_left hj,
                ENNReal.toReal_inv, ENNReal.toReal_natCast]
      change ∑ j : Fin S, (uniformFinsetPMF R hne j).toReal *
          ((1 : ℝ) + harmTail K (unassigned Fast (g j)).card) ≤ harmTail K U.card
      rw [hsum_R]
      have hsub_UR : U ⊆ R := unassigned_sub_sdiff_insert hw
      have hsplit_R : ∑ j ∈ R, harmTail K (U.erase j).card =
          (∑ j ∈ U, harmTail K (U.erase j).card) + ∑ j ∈ R \ U, harmTail K (U.erase j).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_UR]
      rcases Nat.exists_eq_succ_of_ne_zero hu_pos.ne' with ⟨u₀, hu₀⟩
      have hsum_U : ∑ j ∈ U, harmTail K (U.erase j).card =
          (U.card : ℝ) * (harmTail K U.card - (1 + (K : ℝ) / (U.card : ℝ))) := by
        have hterm : ∀ j ∈ U, harmTail K (U.erase j).card =
            harmTail K U.card - (1 + (K : ℝ) / (U.card : ℝ)) := by
          intro j hj
          have hcard_er : (U.erase j).card = u₀ := by
            rw [Finset.card_erase_of_mem hj, hu₀]; omega
          rw [hcard_er, hu₀, harmTail]; push_cast; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hsum_diff : ∑ j ∈ R \ U, harmTail K (U.erase j).card =
          ((R \ U).card : ℝ) * harmTail K U.card := by
        have hterm : ∀ j ∈ R \ U, harmTail K (U.erase j).card = harmTail K U.card := by
          intro j hj; rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.1 hj).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hR_card : (R.card : ℝ) = (U.card : ℝ) + ((R \ U).card : ℝ) := by
        have := Finset.card_sdiff_add_card_eq_card hsub_UR
        exact_mod_cast this.symm.trans (add_comm _ _)
      have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hne.card_pos
      have hR_le : (R.card : ℝ) ≤ (U.card : ℝ) + (K : ℝ) := by
        exact_mod_cast card_sdiff_insert_le hw
      have hu_real_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hu_pos
      have hprod : (U.card : ℝ) * (1 + (K : ℝ) / (U.card : ℝ)) = (U.card : ℝ) + (K : ℝ) := by
        field_simp [hu_real_pos.ne']
      have hstep_ge : 1 ≤ ((U.card : ℝ) + (K : ℝ)) / (R.card : ℝ) :=
        (one_le_div hR_pos).2 hR_le
      rw [hsplit_R, hsum_U, hsum_diff]
      have halg : 1 + (R.card : ℝ)⁻¹ *
          ((U.card : ℝ) * (harmTail K U.card - (1 + (K : ℝ) / (U.card : ℝ))) +
            ((R \ U).card : ℝ) * harmTail K U.card) =
          harmTail K U.card + 1 - ((U.card : ℝ) + (K : ℝ)) / (R.card : ℝ) := by
        calc 1 + (R.card : ℝ)⁻¹ *
              ((U.card : ℝ) * (harmTail K U.card - (1 + (K : ℝ) / (U.card : ℝ))) +
                ((R \ U).card : ℝ) * harmTail K U.card)
            = 1 + (R.card : ℝ)⁻¹ *
                (((U.card : ℝ) + ((R \ U).card : ℝ)) * harmTail K U.card -
                  (U.card : ℝ) * (1 + (K : ℝ) / (U.card : ℝ))) := by ring
          _ = 1 + (R.card : ℝ)⁻¹ *
                ((R.card : ℝ) * harmTail K U.card - ((U.card : ℝ) + (K : ℝ))) := by
                rw [hR_card, hprod]
          _ = harmTail K U.card + 1 - ((U.card : ℝ) + (K : ℝ)) / (R.card : ℝ) := by
                field_simp [hR_pos.ne']; ring
      linarith
  · simp only [ite_eq_right hw, zero_add]
    calc ∑ st' : BatchCtrlState n S, (batchCtrlStep hn d st st').toReal *
          harmTail K (unassigned Fast st').card
        ≤ ∑ st' : BatchCtrlState n S, (batchCtrlStep hn d st st').toReal * harmTail K U.card := by
          refine Finset.sum_le_sum fun st' _ ↦ ?_
          by_cases hsupp : st' ∈ (batchCtrlStep hn d st).support
          · refine mul_le_mul_of_nonneg_left
              (harmTail_mono K (Finset.card_le_card (unassigned_slow_step_sub hM hw hsupp)))
              ENNReal.toReal_nonneg
          · have hzero : batchCtrlStep hn d st st' = 0 := by
              by_contra hne; exact hsupp ((PMF.mem_support_iff _ _).2 hne)
            simp [hzero]
      _ = (∑ st' : BatchCtrlState n S, (batchCtrlStep hn d st st').toReal) * harmTail K U.card := by
          rw [Finset.sum_mul]
      _ = harmTail K U.card := by rw [sum_toReal_pmf_eq_one, one_mul]

/-! ### Trajectory distribution and stopped supermartingale expectation -/

/-- Non-dependent `Fin.snoc` appending `st'` to a length-`(s + 1)` control trajectory `ω`. -/
noncomputable def snocState {n S s : ℕ} (ω : Fin (s + 1) → BatchCtrlState n S)
    (st' : BatchCtrlState n S) : Fin (s + 2) → BatchCtrlState n S :=
  @Fin.snoc (s + 1) (fun _ ↦ BatchCtrlState n S) ω st'

theorem init_snocState {n S s : ℕ} (ω : Fin (s + 1) → BatchCtrlState n S)
    (st' : BatchCtrlState n S) : Fin.init (snocState ω st') = ω :=
  @Fin.init_snoc (s + 1) (fun _ ↦ BatchCtrlState n S) st' ω

theorem snocState_last {n S s : ℕ} (ω : Fin (s + 1) → BatchCtrlState n S)
    (st' : BatchCtrlState n S) : snocState ω st' (Fin.last (s + 1)) = st' :=
  @Fin.snoc_last (s + 1) (fun _ ↦ BatchCtrlState n S) st' ω

theorem snocState_castSucc {n S s : ℕ} (ω : Fin (s + 1) → BatchCtrlState n S)
    (st' : BatchCtrlState n S) (i : Fin (s + 1)) : snocState ω st' i.castSucc = ω i :=
  @Fin.snoc_castSucc (s + 1) (fun _ ↦ BatchCtrlState n S) st' ω i

private lemma snocState_injective {n S s : ℕ} (ω : Fin (s + 1) → BatchCtrlState n S) :
    Function.Injective (snocState ω) := by
  intro a b h; have := congrFun h (Fin.last (s + 1))
  simpa [snocState_last] using this

/-- Joint probability mass function of length-`(s + 1)` control trajectories of
`ComputeBatchAnySampling`. -/
noncomputable def trajPMF {n S : ℕ} (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n) :
    ∀ s : ℕ, PMF (Fin (s + 1) → BatchCtrlState n S)
  | 0 => (batchCtrlInitPMF hS).map fun st₀ _ ↦ st₀
  | s + 1 => (trajPMF hn hS d s).bind fun ω ↦
      (batchCtrlStep hn d (ω (Fin.last s))).map fun st' ↦ snocState ω st'

theorem trajPMF_zero {n S : ℕ} (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n) :
    trajPMF hn hS d 0 = (batchCtrlInitPMF hS).map fun st₀ _ ↦ st₀ := by rfl

theorem trajPMF_succ {n S : ℕ} (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n) (s : ℕ) :
    trajPMF hn hS d (s + 1) = (trajPMF hn hS d s).bind fun ω ↦
      (batchCtrlStep hn d (ω (Fin.last s))).map fun st' ↦ snocState ω st' := by rfl

theorem trajPMF_succ_snoc {n S : ℕ} (hn : 0 < n) (hS : 0 < S) (d : AsyncSchedule n)
    (s : ℕ) (ω : Fin (s + 1) → BatchCtrlState n S) (st' : BatchCtrlState n S) :
    trajPMF hn hS d (s + 1) (snocState ω st') =
      trajPMF hn hS d s ω * batchCtrlStep hn d (ω (Fin.last s)) st' := by
  dsimp only [trajPMF]
  rw [PMF.bind_apply, tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim]
  rw [Finset.sum_eq_single ω]
  · rw [PMF.map_apply, tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim]
    rw [Finset.sum_eq_single st']
    · simp
    · intro st₁ _ hne
      have : snocState ω st' ≠ snocState ω st₁ :=
        fun heq ↦ hne ((snocState_injective ω) heq).symm
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro ω₁ _ hne
    have hzero : ((batchCtrlStep hn d (ω₁ (Fin.last s))).map (snocState ω₁))
        (snocState ω st') = 0 := by
      rw [PMF.map_apply, tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim]
      refine Finset.sum_eq_zero fun st₁ _ ↦ ?_
      have heq_not : snocState ω st' ≠ snocState ω₁ st₁ := by
        intro heq; apply hne
        funext i; have := congrFun heq i.castSucc
        simpa [snocState_castSucc] using this.symm
      simp [heq_not]
    rw [hzero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma sum_toReal_trajPMF_succ {n S : ℕ} (hn : 0 < n) (hS : 0 < S)
    (d : AsyncSchedule n) (s : ℕ) (F : (Fin (s + 2) → BatchCtrlState n S) → ℝ) :
    ∑ ω' : Fin (s + 2) → BatchCtrlState n S, (trajPMF hn hS d (s + 1) ω').toReal * F ω' =
      ∑ ω : Fin (s + 1) → BatchCtrlState n S, (trajPMF hn hS d s ω).toReal *
        ∑ st' : BatchCtrlState n S,
          (batchCtrlStep hn d (ω (Fin.last s)) st').toReal * F (snocState ω st') := by
  have heq : ∑ ω' : Fin (s + 2) → BatchCtrlState n S,
      (trajPMF hn hS d (s + 1) ω').toReal * F ω' =
      ∑ p : BatchCtrlState n S × (Fin (s + 1) → BatchCtrlState n S),
        (trajPMF hn hS d (s + 1) (snocState p.2 p.1)).toReal * F (snocState p.2 p.1) :=
    (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (s + 2) ↦ BatchCtrlState n S))
      (fun ω' ↦ (trajPMF hn hS d (s + 1) ω').toReal * F ω')).symm
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun st' _ ↦ ?_
  rw [trajPMF_succ_snoc, ENNReal.toReal_mul, mul_assoc]

private lemma batchCtrlRun_succ_right {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n) :
    ∀ (s : ℕ) (st : BatchCtrlState n S),
      (batchCtrlRun hn d s st).bind (batchCtrlStep hn d) = batchCtrlRun hn d (s + 1) st
  | 0, st => by
    have hrun0 : batchCtrlRun (S := S) hn d 0 = PMF.pure :=
      funext fun st' ↦ batchCtrlRun_zero hn d st'
    rw [batchCtrlRun_zero, PMF.pure_bind, batchCtrlRun_succ, hrun0, PMF.bind_pure]
  | s + 1, st => by
    conv_lhs => rw [batchCtrlRun_succ, PMF.bind_bind]
    conv_rhs => rw [batchCtrlRun_succ]
    exact congrArg _ (funext fun st₁ ↦ batchCtrlRun_succ_right hn d s st₁)

theorem trajPMF_last_eq_batchCtrlRun {n S : ℕ} (hn : 0 < n) (hS : 0 < S)
    (d : AsyncSchedule n) :
    ∀ s : ℕ, (trajPMF hn hS d s).map (fun ω ↦ ω (Fin.last s)) =
      (batchCtrlInitPMF hS).bind (batchCtrlRun hn d s)
  | 0 => by
    have hrun0 : batchCtrlRun (S := S) hn d 0 = PMF.pure :=
      funext fun st' ↦ batchCtrlRun_zero hn d st'
    dsimp only [trajPMF]; rw [PMF.map_comp, hrun0, PMF.bind_pure]
    have hid : ((fun ω : Fin 1 → BatchCtrlState n S ↦ ω (Fin.last 0)) ∘
        fun st₀ _ ↦ st₀) = id := funext fun _ ↦ rfl
    rw [hid, PMF.map_id]
  | s + 1 => by
    dsimp only [trajPMF]; rw [PMF.map_bind]
    have hstep : (fun ω : Fin (s + 1) → BatchCtrlState n S ↦
        ((batchCtrlStep hn d (ω (Fin.last s))).map (snocState ω)).map
          (fun ω' ↦ ω' (Fin.last (s + 1)))) =
        batchCtrlStep hn d ∘ (fun ω : Fin (s + 1) → BatchCtrlState n S ↦ ω (Fin.last s)) := by
      funext ω; rw [PMF.map_comp]
      have hcomp : ((fun ω' : Fin (s + 2) → BatchCtrlState n S ↦ ω' (Fin.last (s + 1))) ∘
          snocState ω) = id := funext fun st' ↦ snocState_last ω st'
      rw [hcomp, PMF.map_id]; rfl
    rw [hstep, ← PMF.bind_map, trajPMF_last_eq_batchCtrlRun hn hS d s, PMF.bind_bind]
    exact congrArg _ (funext fun st₀ ↦ batchCtrlRun_succ_right hn d s st₀)

/-- Indicator that every state along trajectory `ω` still has at least one unassigned slot. -/
noncomputable def activeAll {n S : ℕ} (Fast : Finset (Fin n)) :
    ∀ {s : ℕ}, (Fin (s + 1) → BatchCtrlState n S) → Bool
  | 0, ω => decide (unassigned Fast (ω 0) ≠ ∅)
  | s + 1, ω => activeAll Fast (Fin.init ω) && decide (unassigned Fast (ω (Fin.last (s + 1))) ≠ ∅)

theorem activeAll_zero {n S : ℕ} (Fast : Finset (Fin n))
    (ω : Fin 1 → BatchCtrlState n S) :
    activeAll Fast ω = decide (unassigned Fast (ω 0) ≠ ∅) := by rfl

theorem activeAll_succ {n S : ℕ} (Fast : Finset (Fin n)) {s : ℕ}
    (ω : Fin (s + 2) → BatchCtrlState n S) :
    activeAll Fast ω =
      (activeAll Fast (Fin.init ω) && decide (unassigned Fast (ω (Fin.last (s + 1))) ≠ ∅)) := by
  rfl

theorem activeAll_snoc {n S : ℕ} (Fast : Finset (Fin n)) {s : ℕ}
    (ω : Fin (s + 1) → BatchCtrlState n S) (st' : BatchCtrlState n S) :
    activeAll Fast (snocState ω st') =
      (activeAll Fast ω && decide (unassigned Fast st' ≠ ∅)) := by
  dsimp only [activeAll]; rw [init_snocState, snocState_last]

/-- Stopped count of fast-worker completions prior to the first state where `unassigned Fast = ∅`
(corresponding to `∑_{p=1}^S η_p` in Theorem 6). -/
noncomputable def stoppedFast {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (Fast : Finset (Fin n)) : ∀ {s : ℕ}, (Fin (s + 1) → BatchCtrlState n S) → ℕ
  | 0, _ => 0
  | s + 1, ω => stoppedFast hn d Fast (Fin.init ω) +
      if activeAll Fast (Fin.init ω) then
        (if nextWorker hn d (ω (Fin.last s).castSucc) ∈ Fast then 1 else 0)
      else 0

theorem stoppedFast_zero {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (Fast : Finset (Fin n)) (ω : Fin 1 → BatchCtrlState n S) :
    stoppedFast hn d Fast ω = 0 := by rfl

theorem stoppedFast_snoc {n S : ℕ} (hn : 0 < n) (d : AsyncSchedule n)
    (Fast : Finset (Fin n)) {s : ℕ} (ω : Fin (s + 1) → BatchCtrlState n S)
    (st' : BatchCtrlState n S) :
    stoppedFast hn d Fast (snocState ω st') = stoppedFast hn d Fast ω +
      if activeAll Fast ω then
        (if nextWorker hn d (ω (Fin.last s)) ∈ Fast then 1 else 0)
      else 0 := by
  dsimp only [stoppedFast]; rw [init_snocState, snocState_castSucc]

/-- Stopped harmonic potential `harmTail (min Fast.card S) (unassigned Fast (ω (Fin.last s))).card`
while `activeAll Fast ω = true`, and `0` thereafter. -/
noncomputable def stoppedPot {n S : ℕ} (Fast : Finset (Fin n)) {s : ℕ}
    (ω : Fin (s + 1) → BatchCtrlState n S) : ℝ :=
  if activeAll Fast ω then harmTail (min Fast.card S) (unassigned Fast (ω (Fin.last s))).card else 0

theorem stoppedPot_nonneg {n S : ℕ} (Fast : Finset (Fin n)) {s : ℕ}
    (ω : Fin (s + 1) → BatchCtrlState n S) : 0 ≤ stoppedPot Fast ω := by
  dsimp only [stoppedPot]; split_ifs
  · exact harmTail_nonneg _ _
  · exact le_rfl

private lemma stoppedPot_snoc_of_active {n S : ℕ} (Fast : Finset (Fin n)) {s : ℕ}
    {ω : Fin (s + 1) → BatchCtrlState n S} (hact : activeAll Fast ω = true)
    (st' : BatchCtrlState n S) :
    stoppedPot Fast (snocState ω st') =
      harmTail (min Fast.card S) (unassigned Fast st').card := by
  dsimp only [stoppedPot]; rw [activeAll_snoc, hact, Bool.true_and, snocState_last]
  by_cases hU : unassigned Fast st' = ∅
  · simp [hU]
  · simp [hU]

theorem activeAll_last_unassigned_ne {n S : ℕ} (Fast : Finset (Fin n)) :
    ∀ {s : ℕ} {ω : Fin (s + 1) → BatchCtrlState n S},
      activeAll Fast ω = true → unassigned Fast (ω (Fin.last s)) ≠ ∅
  | 0, ω, h => by simpa [activeAll] using h
  | _ + 1, ω, h => by
    dsimp only [activeAll] at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-- Stopped coupon-collector supermartingale bound (`\eqref{eq:hzHdbQumZOGv}`): for any subset
`Fast : Finset (Fin n)` and horizon `s : ℕ`,
`𝔼[stoppedFast + stoppedPot] ≤ harmTail (min #Fast S) S`. -/
theorem trajPMF_supermartingale {n S : ℕ} (hn : 0 < n) (hS : 0 < S)
    (d : AsyncSchedule n) (Fast : Finset (Fin n)) :
    ∀ s : ℕ, ∑ ω : Fin (s + 1) → BatchCtrlState n S,
      (trajPMF hn hS d s ω).toReal * ((stoppedFast hn d Fast ω : ℝ) + stoppedPot Fast ω) ≤
        harmTail (min Fast.card S) S
  | 0 => by
    dsimp only [trajPMF]; rw [sum_toReal_pmf_map]
    calc ∑ st₀ : BatchCtrlState n S, (batchCtrlInitPMF hS st₀).toReal *
          ((stoppedFast hn d Fast (fun _ ↦ st₀) : ℝ) + stoppedPot Fast (fun _ ↦ st₀))
        ≤ ∑ st₀ : BatchCtrlState n S, (batchCtrlInitPMF hS st₀).toReal *
            harmTail (min Fast.card S) S := by
          refine Finset.sum_le_sum fun st₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          dsimp only [stoppedFast, stoppedPot]; simp only [Nat.cast_zero, zero_add]
          split_ifs
          · exact harmTail_mono _ (unassigned_card_le Fast st₀)
          · exact harmTail_nonneg _ _
      _ = (∑ st₀, (batchCtrlInitPMF hS st₀).toReal) * harmTail (min Fast.card S) S := by
          rw [Finset.sum_mul]
      _ = harmTail (min Fast.card S) S := by rw [sum_toReal_pmf_eq_one, one_mul]
  | s + 1 => by
    rw [sum_toReal_trajPMF_succ]
    refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans (trajPMF_supermartingale hn hS d Fast s)
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hact : activeAll Fast ω = true
    · have hU : unassigned Fast (ω (Fin.last s)) ≠ ∅ := activeAll_last_unassigned_ne Fast hact
      have hterm : ∀ st' : BatchCtrlState n S,
          (batchCtrlStep hn d (ω (Fin.last s)) st').toReal *
            ((stoppedFast hn d Fast (snocState ω st') : ℝ) +
              stoppedPot Fast (snocState ω st')) =
          (batchCtrlStep hn d (ω (Fin.last s)) st').toReal * (stoppedFast hn d Fast ω : ℝ) +
          (batchCtrlStep hn d (ω (Fin.last s)) st').toReal *
            ((if nextWorker hn d (ω (Fin.last s)) ∈ Fast then (1 : ℝ) else 0) +
              harmTail (min Fast.card S) (unassigned Fast st').card) := by
        intro st'; rw [stoppedFast_snoc, ite_eq_left hact,
          stoppedPot_snoc_of_active Fast hact]
        push_cast; ring
      rw [Finset.sum_congr rfl fun st' _ ↦ hterm st', Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_toReal_pmf_eq_one, one_mul]
      have hpot_eq : stoppedPot Fast ω =
          harmTail (min Fast.card S) (unassigned Fast (ω (Fin.last s))).card := by
        simp [stoppedPot, hact]
      rw [hpot_eq]
      exact add_le_add_right (one_step_supermartingale hn d Fast (ω (Fin.last s)) hU) _
    · have hact_f : activeAll Fast ω = false := Bool.eq_false_iff.2 hact
      have hterm : ∀ st' : BatchCtrlState n S,
          (batchCtrlStep hn d (ω (Fin.last s)) st').toReal *
            ((stoppedFast hn d Fast (snocState ω st') : ℝ) +
              stoppedPot Fast (snocState ω st')) =
          (batchCtrlStep hn d (ω (Fin.last s)) st').toReal *
            ((stoppedFast hn d Fast ω : ℝ) + stoppedPot Fast ω) := by
        intro st'
        have hsnoc_f : activeAll Fast (snocState ω st') = false := by
          rw [activeAll_snoc, hact_f, Bool.false_and]
        rw [stoppedFast_snoc, ite_eq_right hact, add_zero]
        simp [stoppedPot, hact_f, hsnoc_f]
      rw [Finset.sum_congr rfl fun st' _ ↦ hterm st', ← Finset.sum_mul,
        sum_toReal_pmf_eq_one, one_mul]

end Papers.arxiv_2405_15545
