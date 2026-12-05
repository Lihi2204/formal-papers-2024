module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs
public import Papers.arxiv_2405_08595.BoundedUniformLB
public import Papers.arxiv_2405_08595.BoundedUniformAlg

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Upper Bound — Bounded Parallelism with Uniform Jobs

Formalization of Theorem `thm:bounded_uniform` (`main.tex:439-469`) of
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main definitions

- `uniformSchedulerAlgUniform`: Scaled version of `UniformScheduler` for bounded parallelism
  `g ≥ 1` and arbitrary uniform processing time `p > 0`.

## Main results

- `uniformSchedulerAlg_two_competitive`: `UniformScheduler` is `2`-competitive for bounded
  parallelism `g ≥ 1` and unit jobs.
- `bounded_uniform_two_competitive` (`thm:bounded_uniform`, `main.tex:439-441`): Online busy
  time scheduling with bounded parallelism `g ≥ 1` and uniform processing time `p > 0` admits
  a `2`-competitive `0`-lookahead online algorithm.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Optimal Bundle Decomposition & `2`-Competitiveness (`thm:bounded_uniform`) -/

/-- A unit-start-time slice `B*_m` of a feasible schedule `S*` for unit jobs. -/
private structure OptSlice (n : ℕ) where
  t0 : ℝ
  jobs : Finset (Fin n)

/-- Decompose any feasible bounded-parallelism schedule `S*` for unit jobs into a list of
unit-start-time slices `B*_1, ..., B*_k`, each of cardinality `≤ g`, covering all jobs,
with `k ≤ busyTime J S*`. -/
private lemma exists_opt_slices {g n : ℕ} (J : JobInstance n) (hJ : IsUniform 1 J)
    (Sstar : Schedule n) (hSstar : IsFeasible (g : ℕ∞) J Sstar) :
    ∃ slices : List (OptSlice n),
      (slices.length : ℝ) ≤ busyTime J Sstar ∧
      (∀ sl ∈ slices, sl.jobs.card ≤ g ∧
        ∀ j ∈ sl.jobs, (J j).release < sl.t0 + 1 ∧ sl.t0 + 1 ≤ (J j).deadline) ∧
      (∀ j : Fin n, ∃ sl ∈ slices, j ∈ sl.jobs) := by
  classical
  -- First decompose a single machine `m`.
  have hmach : ∀ m : ℕ, ∃ mslices : List (OptSlice n),
      (mslices.length : ℝ) ≤ machineSpan J Sstar m ∧
      (∀ sl ∈ mslices, sl.jobs.card ≤ g ∧
        ∀ j ∈ sl.jobs, (J j).release < sl.t0 + 1 ∧ sl.t0 + 1 ≤ (J j).deadline) ∧
      (∀ j : Fin n, Sstar.machine j = m → ∃ sl ∈ mslices, j ∈ sl.jobs) := by
    intro m
    let Jm : Finset (Fin n) := Finset.univ.filter fun j ↦ Sstar.machine j = m
    rcases exists_interval_components Jm Sstar.start (fun j ↦ Sstar.start j + 1)
        (fun _ _ ↦ by linarith) with ⟨cs, _, hcs_eq, hcs_in, hcs_span⟩
    have hmspan : (cs.map IntervalComponent.length).sum = machineSpan J Sstar m := by
      rw [machineSpan_eq, ← hcs_span]
      congr 1
      ext x
      simp only [Set.mem_iUnion, Jm, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_machineBusySet, mem_jobInterval, Set.mem_Ico, hJ.proc_eq]
      exact ⟨fun ⟨j, hmj, hxj⟩ ↦ ⟨j, hmj, hxj⟩, fun ⟨j, hmj, hxj⟩ ↦ ⟨j, hmj, hxj⟩⟩
    let compSlices (c : IntervalComponent) : List (OptSlice n) :=
      (List.range (Nat.floor c.length)).map fun (r : ℕ) ↦
        { t0 := c.lo + (r : ℝ)
          jobs := Jm.filter fun j ↦ c.lo + (r : ℝ) ≤ Sstar.start j ∧
            Sstar.start j < c.lo + (r : ℝ) + 1 }
    let mslices : List (OptSlice n) := cs.flatMap compSlices
    refine ⟨mslices, ?_, ?_, ?_⟩
    · have hlen_eq : (mslices.length : ℝ) = (cs.map fun c ↦ (Nat.floor c.length : ℝ)).sum := by
        have hnat : mslices.length = (cs.map fun c ↦ Nat.floor c.length).sum := by
          simp [mslices, compSlices, List.length_flatMap]
        rw [hnat]
        have hcast : ∀ xs : List IntervalComponent,
            ((xs.map fun c ↦ Nat.floor c.length).sum : ℝ) =
              (xs.map fun c ↦ (Nat.floor c.length : ℝ)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons c tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        exact hcast cs
      rw [hlen_eq, ← hmspan]
      have hle_sum : ∀ xs : List IntervalComponent,
          (xs.map fun c ↦ (Nat.floor c.length : ℝ)).sum ≤
            (xs.map IntervalComponent.length).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons c tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hfl : (Nat.floor c.length : ℝ) ≤ c.length :=
            Nat.floor_le (le_of_lt c.length_pos)
          linarith
      exact hle_sum cs
    · intro sl hsl
      rcases List.mem_flatMap.mp hsl with ⟨c, _, hslc⟩
      rcases List.mem_map.mp hslc with ⟨r, _, rfl⟩
      refine ⟨?_, fun j hj ↦ ?_⟩
      · by_cases hne : (Jm.filter fun j ↦ c.lo + (r : ℝ) ≤ Sstar.start j ∧
            Sstar.start j < c.lo + (r : ℝ) + 1).Nonempty
        · rcases Finset.exists_max_image _ Sstar.start hne with ⟨jmax, hjmax, hmax⟩
          have hsub : (Jm.filter fun j ↦ c.lo + (r : ℝ) ≤ Sstar.start j ∧
              Sstar.start j < c.lo + (r : ℝ) + 1) ⊆ runningOn J Sstar m (Sstar.start jmax) := by
            intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjJm, hj1, _⟩
            rcases Finset.mem_filter.mp hjmax with ⟨_, _, hjm2⟩
            rw [mem_runningOn, mem_jobInterval, hJ.proc_eq j]
            exact ⟨(Finset.mem_filter.mp hjJm).2, hmax j hj, by linarith⟩
          have hpar := hSstar.parallelism_le m (Sstar.start jmax)
          have hcard_le : (runningOn J Sstar m (Sstar.start jmax)).card ≤ g := by
            exact_mod_cast hpar
          exact le_trans (Finset.card_le_card hsub) hcard_le
        · simp only [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty]; exact Nat.zero_le _
      · rcases Finset.mem_filter.mp hj with ⟨_, h1, h2⟩
        have hr := hSstar.release_le j
        have hd := hSstar.end_le_deadline j
        rw [hJ.proc_eq j] at hd
        exact ⟨by linarith, by linarith⟩
    · intro j hmj
      have hjJm : j ∈ Jm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩
      rcases hcs_in j hjJm with ⟨c, hc, hc1, hc2⟩
      let r : ℕ := Nat.floor (Sstar.start j - c.lo)
      have hr_le : (r : ℝ) ≤ Sstar.start j - c.lo := Nat.floor_le (by linarith)
      have hr_lt : Sstar.start j - c.lo < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hr_lt_fl : r < Nat.floor c.length := by
        have h1 : Sstar.start j - c.lo + 1 ≤ c.length := by
          rw [IntervalComponent.length_eq]; linarith
        have hfl_lt : c.length < (Nat.floor c.length : ℝ) + 1 := Nat.lt_floor_add_one _
        have hlt_real : (r : ℝ) < (Nat.floor c.length : ℝ) := by linarith
        exact_mod_cast hlt_real
      let sl0 : OptSlice n :=
        { t0 := c.lo + (r : ℝ)
          jobs := Jm.filter fun u ↦ c.lo + (r : ℝ) ≤ Sstar.start u ∧
            Sstar.start u < c.lo + (r : ℝ) + 1 }
      refine ⟨sl0, ?_, Finset.mem_filter.mpr ⟨hjJm, by linarith, by linarith⟩⟩
      simp only [mslices, compSlices, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨c, hc, r, hr_lt_fl, rfl⟩
  choose fsl hfsl_len hfsl_ok hfsl_cov using hmach
  let mlist : List ℕ := (usedMachines Sstar).toList
  let slices : List (OptSlice n) := mlist.flatMap fsl
  refine ⟨slices, ?_, ?_, ?_⟩
  · have hnodup : mlist.Nodup := Finset.nodup_toList _
    have hlen_nat : slices.length = (mlist.map fun m ↦ (fsl m).length).sum := by
      simp [slices, List.length_flatMap]
    have hlen_real : (slices.length : ℝ) = ∑ m ∈ usedMachines Sstar, ((fsl m).length : ℝ) := by
      rw [hlen_nat]
      have hcast : ∀ xs : List ℕ, ((xs.map fun m ↦ (fsl m).length).sum : ℝ) =
          (xs.map fun m ↦ ((fsl m).length : ℝ)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x tl ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      rw [hcast, ← List.sum_toFinset _ hnodup]
      congr 1; ext m; simp [mlist]
    rw [hlen_real, busyTime_eq_sum]
    exact Finset.sum_le_sum fun m _ ↦ hfsl_len m
  · intro sl hsl
    rcases List.mem_flatMap.mp hsl with ⟨m, _, hslm⟩
    exact hfsl_ok m sl hslm
  · intro j
    have hm_used : Sstar.machine j ∈ usedMachines Sstar := mem_usedMachines.mpr ⟨j, rfl⟩
    rcases hfsl_cov (Sstar.machine j) j rfl with ⟨sl, hsl, hjsl⟩
    exact ⟨sl, List.mem_flatMap.mpr ⟨Sstar.machine j, Finset.mem_toList.mpr hm_used, hsl⟩, hjsl⟩

/-- Upper bound for `UniformScheduler` on unit jobs (`thm:bounded_uniform`, `main.tex:439-469`):
for every `g ≥ 1`, `uniformSchedulerAlg hg` is `2`-competitive. -/
public theorem uniformSchedulerAlg_two_competitive {g : ℕ} (hg : 1 ≤ g) :
    (uniformSchedulerAlg hg).IsCompetitive 2 := by
  classical
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ Sstar hSstar
  rcases exists_opt_slices J hJ Sstar hSstar with ⟨slices, hslices_len, hslices_ok, hslices_cov⟩
  rcases uniformSchedulerAlg_bundles_spec hg J hJ with ⟨bs, hbs_ok, hbs_pw, hbs_cov⟩
  -- Master Counting Lemma: `P(T) := {idx : Fin slices.length | (slices.get idx).t0 + 1 ≤ T}`
  -- satisfies `a + 1 ≤ (P (J (bs.get a).flag).deadline).card` for all `a : Fin bs.length`!
  let P (T : ℝ) : Finset (Fin slices.length) :=
    Finset.univ.filter fun idx ↦ (slices.get idx).t0 + 1 ≤ T
  have hcount : ∀ (a : ℕ) (ha : a < bs.length),
      a + 1 ≤ (P (J (bs.get ⟨a, ha⟩).flag).deadline).card := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      let af : Fin bs.length := ⟨a, ha⟩
      let T := (J (bs.get af).flag).deadline
      change a + 1 ≤ (P T).card
      let Sa : Finset (Fin bs.length) := Finset.univ.filter fun b ↦
        b.val < a ∧ ((bs.get b).jobs.card < g ∨ ∃ u ∈ (bs.get b).jobs, T < (J u).deadline)
      -- Helper: bound cardinality of a subset `W ⊆ Fin n` covered by slices in `Q`.
      have hcover_bound : ∀ (W : Finset (Fin n)) (Q : Finset (Fin slices.length)),
          (∀ w ∈ W, ∃ idx ∈ Q, w ∈ (slices.get idx).jobs) →
          W.card ≤ Q.card * g := by
        intro W Q hcov
        have hsub : W ⊆ Q.biUnion fun idx ↦ (slices.get idx).jobs := by
          intro w hw
          rcases hcov w hw with ⟨idx, hidx, hmem⟩
          exact Finset.mem_biUnion.mpr ⟨idx, hidx, hmem⟩
        calc W.card
            ≤ (Q.biUnion fun idx ↦ (slices.get idx).jobs).card := Finset.card_le_card hsub
          _ ≤ ∑ idx ∈ Q, (slices.get idx).jobs.card := Finset.card_biUnion_le
          _ ≤ ∑ _idx ∈ Q, g :=
              Finset.sum_le_sum fun idx _ ↦ (hslices_ok (slices.get idx) (List.get_mem _ _)).1
          _ = Q.card * g := by simp
      by_cases hSa : Sa.Nonempty
      · let bf : Fin bs.length := Sa.max' hSa
        have hbf_mem : bf ∈ Sa := Finset.max'_mem Sa hSa
        have hbf_spec := (Finset.mem_filter.mp hbf_mem).2
        have hb_lt_a : bf.val < a := hbf_spec.1
        let T₀ := (J (bs.get bf).flag).deadline
        have hIH : bf.val + 1 ≤ (P T₀).card := ih bf.val hb_lt_a bf.isLt
        have hT₀_le_T : T₀ ≤ T :=
          (List.pairwise_iff_getElem.mp hbs_pw bf.val a bf.isLt ha hb_lt_a).2.2.1
        have hP_sub : P T₀ ⊆ P T := fun idx hidx ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
          linarith
        let midIdx : Finset (Fin bs.length) :=
          Finset.univ.filter fun c ↦ bf.val < c.val ∧ c.val < a
        let W : Finset (Fin n) :=
          insert (bs.get af).flag (midIdx.biUnion fun c ↦ (bs.get c).jobs)
        -- Every `c ∈ midIdx` has `c ∉ Sa`, so `(bs.get c).jobs.card = g` and
        -- `∀ u ∈ bs[c], d_u ≤ T`.
        have hmid_props : ∀ c ∈ midIdx, (bs.get c).jobs.card = g ∧
            ∀ u ∈ (bs.get c).jobs, (J u).deadline ≤ T := by
          intro c hc
          rcases (Finset.mem_filter.mp hc).2 with ⟨hbc, hca⟩
          have hc_not_Sa : c ∉ Sa := fun hcSa ↦ by
            have := Finset.le_max' Sa c hcSa
            omega
          simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, hca, not_or, not_exists,
            not_and] at hc_not_Sa
          have hge : g ≤ (bs.get c).jobs.card := le_of_not_gt hc_not_Sa.1
          have hle : (bs.get c).jobs.card ≤ g := (hbs_ok (bs.get c) (List.get_mem _ _)).2.2.1
          exact ⟨le_antisymm hle hge, fun u hu ↦ le_of_not_gt (hc_not_Sa.2 u hu)⟩
        -- Every `w ∈ W` has `(J w).deadline ≤ T` and `T₀ < (J w).release`.
        have hW_bounds : ∀ w ∈ W, (J w).deadline ≤ T ∧ T₀ < (J w).release := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw_mid
          · have hpw := (List.pairwise_iff_getElem.mp hbs_pw bf.val a bf.isLt ha hb_lt_a).2.2.2
            have hfa_in : (bs.get af).flag ∈ (bs.get af).jobs :=
              (hbs_ok (bs.get af) (List.get_mem _ _)).1
            exact ⟨le_rfl, hpw T le_rfl hbf_spec.2 _ hfa_in le_rfl⟩
          · rcases Finset.mem_biUnion.mp hw_mid with ⟨c, hc, hwc⟩
            have hca : c.val < a := (Finset.mem_filter.mp hc).2.2
            have hbc : bf.val < c.val := (Finset.mem_filter.mp hc).2.1
            have hdw : (J w).deadline ≤ T := (hmid_props c hc).2 w hwc
            have hdc_le_T : (J (bs.get c).flag).deadline ≤ T :=
              (List.pairwise_iff_getElem.mp hbs_pw c.val a c.isLt ha hca).2.2.1
            have hpw := (List.pairwise_iff_getElem.mp hbs_pw bf.val c.val bf.isLt c.isLt
              hbc).2.2.2
            exact ⟨hdw, hpw T hdc_le_T hbf_spec.2 w hwc hdw⟩
        have hW_cov : ∀ w ∈ W, ∃ idx ∈ P T \ P T₀, w ∈ (slices.get idx).jobs := by
          intro w hw
          rcases hslices_cov w with ⟨sl, hsl, hwsl⟩
          rcases List.getElem_of_mem hsl with ⟨i, hi, rfl⟩
          let idx : Fin slices.length := ⟨i, hi⟩
          have hok := (hslices_ok (slices.get idx) (List.get_mem _ _)).2 w hwsl
          rcases hW_bounds w hw with ⟨h1, h2⟩
          refine ⟨idx, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hwsl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
          · intro hmem; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            linarith
        have hdisj_mid : (midIdx : Set (Fin bs.length)).PairwiseDisjoint
            fun c ↦ (bs.get c).jobs := by
          intro c₁ _ c₂ _ hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact (List.pairwise_iff_getElem.mp hbs_pw c₁.val c₂.val c₁.isLt c₂.isLt hlt).2.1
          · exact ((List.pairwise_iff_getElem.mp hbs_pw c₂.val c₁.val c₂.isLt c₁.isLt hlt).2.1).symm
        have hfa_not_mid : (bs.get af).flag ∉ midIdx.biUnion fun c ↦ (bs.get c).jobs := by
          intro hm
          rcases Finset.mem_biUnion.mp hm with ⟨c, hc, hfac⟩
          have hca : c.val < a := (Finset.mem_filter.mp hc).2.2
          have hdisj := (List.pairwise_iff_getElem.mp hbs_pw c.val a c.isLt ha hca).2.1
          exact Finset.disjoint_left.mp hdisj hfac (hbs_ok (bs.get af) (List.get_mem _ _)).1
        have hmid_card : midIdx.card = a - 1 - bf.val := by
          have hbi : midIdx = (Finset.Ioo bf.val a).attach.map
              ⟨fun x ↦ ⟨x.val, by have := (Finset.mem_Ioo.mp x.2).2; omega⟩,
                fun x y hxy ↦ Subtype.ext (congrArg Fin.val hxy)⟩ := by
            ext c
            simp only [midIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Subtype.exists, Finset.mem_Ioo]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨c.val, ⟨h1, h2⟩, Fin.ext rfl⟩
            · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
          rw [hbi, Finset.card_map, Finset.card_attach, Nat.card_Ioo]
          omega
        have hW_card : W.card = (a - 1 - bf.val) * g + 1 := by
          rw [Finset.card_insert_of_notMem hfa_not_mid, Finset.card_biUnion hdisj_mid,
            Finset.sum_congr rfl fun c hc ↦ (hmid_props c hc).1, Finset.sum_const, smul_eq_mul,
            hmid_card]
        have hle_mul := hcover_bound W (P T \ P T₀) hW_cov
        rw [hW_card] at hle_mul
        have hdiff_ge : a - bf.val ≤ (P T \ P T₀).card := by
          by_contra hlt
          have h1 : (P T \ P T₀).card ≤ a - 1 - bf.val := by omega
          have h2 : (P T \ P T₀).card * g ≤ (a - 1 - bf.val) * g := Nat.mul_le_mul_right g h1
          omega
        have hcard_sdiff : (P T \ P T₀).card = (P T).card - (P T₀).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP_sub]
        omega
      · -- `Sa = ∅`: every `b < a` has `|B_b| = g` and `∀ u ∈ B_b, d_u ≤ T`.
        let prevIdx : Finset (Fin bs.length) := Finset.univ.filter fun c ↦ c.val < a
        let W : Finset (Fin n) := insert (bs.get af).flag (prevIdx.biUnion fun c ↦ (bs.get c).jobs)
        have hprev_props : ∀ c ∈ prevIdx, (bs.get c).jobs.card = g ∧
            ∀ u ∈ (bs.get c).jobs, (J u).deadline ≤ T := by
          intro c hc
          have hca : c.val < a := (Finset.mem_filter.mp hc).2
          have hc_not_Sa : c ∉ Sa := fun hcSa ↦ hSa ⟨c, hcSa⟩
          simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, hca, not_or, not_exists,
            not_and] at hc_not_Sa
          have hge : g ≤ (bs.get c).jobs.card := le_of_not_gt hc_not_Sa.1
          have hle : (bs.get c).jobs.card ≤ g := (hbs_ok (bs.get c) (List.get_mem _ _)).2.2.1
          exact ⟨le_antisymm hle hge, fun u hu ↦ le_of_not_gt (hc_not_Sa.2 u hu)⟩
        have hW_cov : ∀ w ∈ W, ∃ idx ∈ P T, w ∈ (slices.get idx).jobs := by
          intro w hw
          have hdw : (J w).deadline ≤ T := by
            rcases Finset.mem_insert.mp hw with rfl | hw_prev
            · exact le_rfl
            · rcases Finset.mem_biUnion.mp hw_prev with ⟨c, hc, hwc⟩
              exact (hprev_props c hc).2 w hwc
          rcases hslices_cov w with ⟨sl, hsl, hwsl⟩
          rcases List.getElem_of_mem hsl with ⟨i, hi, rfl⟩
          let idx : Fin slices.length := ⟨i, hi⟩
          have hok := (hslices_ok (slices.get idx) (List.get_mem _ _)).2 w hwsl
          exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, hwsl⟩
        have hdisj_prev : (prevIdx : Set (Fin bs.length)).PairwiseDisjoint
            fun c ↦ (bs.get c).jobs := by
          intro c₁ _ c₂ _ hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact (List.pairwise_iff_getElem.mp hbs_pw c₁.val c₂.val c₁.isLt c₂.isLt hlt).2.1
          · exact ((List.pairwise_iff_getElem.mp hbs_pw c₂.val c₁.val c₂.isLt c₁.isLt hlt).2.1).symm
        have hfa_not_prev : (bs.get af).flag ∉ prevIdx.biUnion fun c ↦ (bs.get c).jobs := by
          intro hm
          rcases Finset.mem_biUnion.mp hm with ⟨c, hc, hfac⟩
          have hca : c.val < a := (Finset.mem_filter.mp hc).2
          have hdisj := (List.pairwise_iff_getElem.mp hbs_pw c.val a c.isLt ha hca).2.1
          exact Finset.disjoint_left.mp hdisj hfac (hbs_ok (bs.get af) (List.get_mem _ _)).1
        have hprev_card : prevIdx.card = a := by
          have hbi : prevIdx = (Finset.univ : Finset (Fin a)).map
              ⟨Fin.castLE (le_of_lt ha), Fin.castLE_injective _⟩ := by
            ext c
            simp only [prevIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            exact ⟨fun hlt ↦ ⟨⟨c.val, hlt⟩, Fin.ext rfl⟩, fun ⟨v, hv⟩ ↦ by subst hv; exact v.isLt⟩
          rw [hbi, Finset.card_map, Finset.card_fin]
        have hW_card : W.card = a * g + 1 := by
          rw [Finset.card_insert_of_notMem hfa_not_prev, Finset.card_biUnion hdisj_prev,
            Finset.sum_congr rfl fun c hc ↦ (hprev_props c hc).1, Finset.sum_const, smul_eq_mul,
            hprev_card]
        have hle_mul := hcover_bound W (P T) hW_cov
        rw [hW_card] at hle_mul
        by_contra hlt
        have h1 : (P T).card ≤ a := by omega
        have h2 : (P T).card * g ≤ a * g := Nat.mul_le_mul_right g h1
        omega
  -- Conclude `bs.length ≤ slices.length ≤ busyTime J Sstar` and `ALG ≤ 2 * bs.length`.
  have hbs_le_slices : bs.length ≤ slices.length := by
    by_cases hne : 0 < bs.length
    · have hlt : bs.length - 1 < bs.length := Nat.sub_lt hne Nat.zero_lt_one
      have h1 := hcount (bs.length - 1) hlt
      have h2 : (P (J (bs.get ⟨bs.length - 1, hlt⟩).flag).deadline).card ≤ slices.length := by
        simpa using Finset.card_le_univ (P (J (bs.get ⟨bs.length - 1, hlt⟩).flag).deadline)
      omega
    · omega
  have hALG_le : busyTime J ((uniformSchedulerAlg hg).run J hJ) ≤ 2 * (bs.length : ℝ) := by
    let machSet : Finset ℕ := (bs.map UniformBundle.machine).toFinset
    have hused_sub : usedMachines ((uniformSchedulerAlg hg).run J hJ) ⊆ machSet := by
      intro m hm
      rcases mem_usedMachines.mp hm with ⟨j, rfl⟩
      rcases hbs_cov j with ⟨b, hb, hjb⟩
      have hmeq := ((hbs_ok b hb).2.2.2 j hjb).2.2
      rw [hmeq, List.mem_toFinset]
      exact List.mem_map_of_mem hb
    have hsp_le2 : ∀ m ∈ machSet, machineSpan J ((uniformSchedulerAlg hg).run J hJ) m ≤ 2 := by
      intro m hm
      rw [List.mem_toFinset] at hm
      rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
      have hsub : machineBusySet J ((uniformSchedulerAlg hg).run J hJ) b.machine ⊆
          Ico ((J b.flag).deadline - 1) ((J b.flag).deadline + 1) := by
        intro x hx
        rcases mem_machineBusySet.mp hx with ⟨j, hmj, hxj⟩
        rcases hbs_cov j with ⟨b', hb', hjb'⟩
        have hjp := (hbs_ok b' hb').2.2.2 j hjb'
        have hbeq : b' = b := by
          rcases List.getElem_of_mem hb' with ⟨i, hi, rfl⟩
          rcases List.getElem_of_mem hb with ⟨k, hk, rfl⟩
          have hme : (bs[i]'hi).machine = (bs[k]'hk).machine := hjp.2.2.symm.trans hmj
          by_contra hne
          rcases lt_or_gt_of_ne (show i ≠ k from fun h ↦ hne (by subst h; rfl)) with hlt | hlt
          · have := (List.pairwise_iff_getElem.mp hbs_pw i k hi hk hlt).1; omega
          · have := (List.pairwise_iff_getElem.mp hbs_pw k i hk hi hlt).1; omega
        subst hbeq
        rw [mem_jobInterval, hJ.proc_eq j] at hxj
        exact ⟨le_trans hjp.1 hxj.1, by linarith [hjp.2.1, hxj.2]⟩
      rw [machineSpan_eq]
      calc span (machineBusySet J ((uniformSchedulerAlg hg).run J hJ) b.machine)
          ≤ span (Ico ((J b.flag).deadline - 1) ((J b.flag).deadline + 1)) :=
            span_mono_of_ne_top hsub (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        _ = 2 := by rw [span_Ico_of_le (by linarith)]; ring
    have hcard_le : (machSet.card : ℝ) ≤ (bs.length : ℝ) := by
      have h1 : machSet.card ≤ (bs.map UniformBundle.machine).length := List.toFinset_card_le _
      rw [List.length_map] at h1
      exact_mod_cast h1
    rw [busyTime_eq_sum_of_subset J _ hused_sub]
    calc ∑ m ∈ machSet, machineSpan J ((uniformSchedulerAlg hg).run J hJ) m
        ≤ ∑ _m ∈ machSet, (2 : ℝ) := Finset.sum_le_sum hsp_le2
      _ = 2 * (machSet.card : ℝ) := by simp [mul_comm]
      _ ≤ 2 * (bs.length : ℝ) := by linarith
  have hbs_real : (bs.length : ℝ) ≤ (slices.length : ℝ) := by exact_mod_cast hbs_le_slices
  linarith

/-- Scaled version of `UniformScheduler` for bounded parallelism `g ≥ 1` and arbitrary uniform
processing time `p > 0`. -/
public noncomputable def uniformSchedulerAlgUniform {g : ℕ} (hg : 1 ≤ g)
    {p : ℝ} (hp : 0 < p) : OnlineAlgorithm (g : ℕ∞) 0 (IsUniform p) where
  run J hJ :=
    scaleSchedule p ((uniformSchedulerAlg hg).run
      (scaleInstance (inv_pos.mpr hp) J) (isUniform_scaleInstance hp hJ))
  feasible J hJ := by
    have hinv := inv_pos.mpr hp
    have hfeas := (uniformSchedulerAlg hg).feasible
      (scaleInstance hinv J) (isUniform_scaleInstance hp hJ)
    have hfeas' :=
      (isFeasible_scale_iff hp (scaleInstance hinv J)
        ((uniformSchedulerAlg hg).run _ (isUniform_scaleInstance hp hJ))).mpr hfeas
    rwa [scaleInstance_mul_inv hp J] at hfeas'
  causal h J₁ J₂ hJ₁ hJ₂ t hpref hnew i := by
    have hinv := inv_pos.mpr hp
    have hp0 : p ≠ 0 := ne_of_gt hp
    have hct := (uniformSchedulerAlg hg).causal h
      (scaleInstance hinv J₁) (scaleInstance hinv J₂)
      (isUniform_scaleInstance hp hJ₁) (isUniform_scaleInstance hp hJ₂) (p⁻¹ * t)
      (fun k ↦ by rw [scaleInstance_apply, scaleInstance_apply, hpref k])
      (fun j hj ↦ by
        rw [scaleInstance_apply, scaleJob_release, add_zero]
        have := hnew j hj; rw [add_zero] at this
        exact mul_lt_mul_of_pos_left this hinv)
      i
    simp only [scaleSchedule_start, scaleSchedule_machine]
    have hle_iff : ∀ u : ℝ, p * u ≤ t ↔ u ≤ p⁻¹ * t := fun u ↦ by
      constructor
      · intro h1
        simpa [inv_mul_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hinv)
      · intro h1
        simpa [mul_inv_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
    rw [hle_iff, hle_iff]
    refine ⟨hct.1, fun h1 ↦ ?_⟩
    rcases hct.2 h1 with ⟨hs, hm⟩
    exact ⟨by rw [hs], hm⟩

/-- Theorem (`thm:bounded_uniform`, `main.tex:439-441`):
Online busy time scheduling with bounded parallelism `g ≥ 1` and uniform processing time
`p > 0` admits a `2`-competitive `0`-lookahead online algorithm (`uniformSchedulerAlgUniform`). -/
public theorem bounded_uniform_two_competitive {g : ℕ} (hg : 1 ≤ g) {p : ℝ} (hp : 0 < p) :
    (uniformSchedulerAlgUniform hg hp).IsCompetitive 2 := by
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ S hS
  have hinv := inv_pos.mpr hp
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hS_sc : IsFeasible (g : ℕ∞) (scaleInstance hinv J) (scaleSchedule p⁻¹ S) :=
    (isFeasible_scale_iff hinv J S).mpr hS
  have hbound := (uniformSchedulerAlg_two_competitive hg).bound
    (scaleInstance hinv J) (isUniform_scaleInstance hp hJ) (scaleSchedule p⁻¹ S) hS_sc
  have hbt1 : busyTime J ((uniformSchedulerAlgUniform hg hp).run J hJ) =
      p * busyTime (scaleInstance hinv J)
        ((uniformSchedulerAlg hg).run (scaleInstance hinv J) (isUniform_scaleInstance hp hJ)) := by
    have h := busyTime_scale hp (scaleInstance hinv J)
      ((uniformSchedulerAlg hg).run _ (isUniform_scaleInstance hp hJ))
    rwa [scaleInstance_mul_inv hp J] at h
  have hbt2 : busyTime (scaleInstance hinv J) (scaleSchedule p⁻¹ S) = p⁻¹ * busyTime J S :=
    busyTime_scale hinv J S
  rw [hbt1]
  rw [hbt2] at hbound
  have := mul_le_mul_of_nonneg_left hbound (le_of_lt hp)
  simpa [mul_left_comm, mul_inv_cancel_left₀ hp0] using this

end Papers.arxiv_2405_08595

