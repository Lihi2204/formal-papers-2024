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

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1 Lower Bounds — Unbounded Parallelism with Uniform & Agreeable Jobs

Formalization of the lower bound of `2` for online busy time scheduling with unbounded
parallelism and uniform jobs (even under strictly agreeable deadlines) in
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main results

- `exists_nonconsecutive_sum_ge_half` (`lem:unbounded_uniform_lb_independent_set`,
  `main.tex:167-170`): Every finite sequence `x : Fin k → ℝ` has a non-consecutive subset
  summing to at least half the total sum.
- `unbounded_agreeable_lower_bound` (`col:unbounded_agreeable_lb`, `main.tex:257-259`):
  No online algorithm achieves competitive ratio `< 2` for unbounded parallelism, uniform
  jobs, and strictly agreeable deadlines.
- `unbounded_uniform_lower_bound` (`thm:unbounded_uniform_lb`, `main.tex:186-188`):
  No online algorithm achieves competitive ratio `< 2` for unbounded parallelism and
  uniform jobs.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Lemma 1 (`lem:unbounded_uniform_lb_independent_set`, `main.tex:167-170`) -/

/-- Lemma (`lem:unbounded_uniform_lb_independent_set`, `main.tex:167-170`):
Given values `x : Fin k → ℝ`, there exists a subset `S ⊆ Fin k` containing no two
consecutive indices such that `∑ i ∈ S, x i ≥ (1/2) * ∑ i, x i`. -/
public theorem exists_nonconsecutive_sum_ge_half {k : ℕ} (x : Fin k → ℝ) :
    ∃ S : Finset (Fin k),
      (∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val) ∧
      (1 / 2 : ℝ) * (∑ i : Fin k, x i) ≤ ∑ i ∈ S, x i := by
  let S_even : Finset (Fin k) := Finset.univ.filter fun i ↦ i.val % 2 = 0
  let S_odd : Finset (Fin k) := Finset.univ.filter fun i ↦ i.val % 2 ≠ 0
  have hpart : (∑ i ∈ S_even, x i) + (∑ i ∈ S_odd, x i) = ∑ i : Fin k, x i := by
    have hdisj : Disjoint S_even S_odd := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [S_even, S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hi2 hi1
    have hunion : S_even ∪ S_odd = Finset.univ := by
      ext i
      simp only [S_even, S_odd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.sum_union hdisj, hunion]
  by_cases h : (∑ i ∈ S_odd, x i) ≤ (∑ i ∈ S_even, x i)
  · refine ⟨S_even, ?_, by linarith⟩
    intro i hi j hj hij
    simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    omega
  · refine ⟨S_odd, ?_, by linarith⟩
    intro i hi j hj hij
    simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    omega

/-! ### Adaptive Adversary for Lower Bound of `2` -/

private def listInst (L : List Job) : JobInstance L.length := fun i ↦ L.get i

private lemma listInst_eq_getElem (L : List Job) (i : Fin L.length) :
    listInst L i = L[i.val] := rfl

private lemma getElem_dropLast_eq {α : Type*} {L : List α} (hne : L ≠ [])
    {i : ℕ} (hi : i < L.dropLast.length) :
    L[i]'(by rw [List.length_dropLast] at hi; omega) = L.dropLast[i]'hi := by
  have hsp : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
  have := congrArg (fun l ↦ l[i]?) hsp
  rw [List.getElem?_eq_getElem (by rw [List.length_dropLast] at hi; omega),
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at this
  exact Option.some.inj this

/-- Component record maintained by the adaptive adversary for unit agreeable jobs. -/
private structure AdvComp where
  lo : ℝ
  hi : ℝ
  flagIdx : ℕ
  otherIdxs : List ℕ

/-- State of the adaptive adversary after constructing `m ≥ 1` components `C_0, ..., C_{m-1}`,
with the last component `C_{m-1}` freshly initialized as `{f_{m-1}}`. -/
private structure AdvState (A : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform 1 J ∧ IsStrictlyAgreeable J))
    (ε : ℝ) where
  jobs : List Job
  hjobs_ne : 0 < jobs.length
  hvalid : IsUniform 1 (listInst jobs) ∧ IsStrictlyAgreeable (listInst jobs)
  hrel_mono : ∀ (i j : Fin jobs.length), i.val < j.val →
    (listInst jobs i).release < (listInst jobs j).release
  hddl_mono : ∀ (i j : Fin jobs.length), i.val < j.val →
    (listInst jobs i).deadline < (listInst jobs j).deadline
  comps : List AdvComp
  hcomps_ne : 0 < comps.length
  hcomp_len : ∀ c ∈ comps, c.lo + 1 ≤ c.hi
  hcomp_disj : comps.Pairwise (fun c₁ c₂ ↦ c₁.hi ≤ c₂.lo)
  hcomp_cov : ∀ c ∈ comps,
    Ico c.lo c.hi ⊆ ⋃ i : Fin jobs.length, jobInterval (listInst jobs) (A.run _ hvalid) i
  hfirst_bd : ∀ c, comps.head? = some c → c.hi - c.lo ≤ 7
  hinit_ddl : comps.length = 1 →
    (listInst jobs ⟨jobs.length - 1, Nat.sub_lt hjobs_ne Nat.zero_lt_one⟩).deadline ≤
      (comps.get ⟨0, hcomps_ne⟩).lo + 1
  hlast_fresh : ∀ c, comps.getLast? = some c →
    c.hi = c.lo + 1 ∧ c.otherIdxs = [] ∧
    c.flagIdx = jobs.length - 1 ∧
    (∀ i : Fin jobs.length, (A.run _ hvalid).start i ≤ c.lo)
  hpart : ∀ i : Fin jobs.length,
    ∃ idx : Fin comps.length,
      let c := comps.get idx
      i.val = c.flagIdx ∨ i.val ∈ c.otherIdxs
  hflag_resched : ∀ (r : ℕ) (hr : r + 1 < comps.length),
    let cprev := comps.get ⟨r, by omega⟩
    let ccur := comps.get ⟨r + 1, hr⟩
    ∃ hfi : ccur.flagIdx < jobs.length,
      (listInst jobs ⟨ccur.flagIdx, hfi⟩).release = cprev.hi - 1 + ε
  hother_resched : ∀ (r : ℕ) (hr : r + 1 < comps.length),
    let ccur := comps.get ⟨r, by omega⟩
    let cnext := comps.get ⟨r + 1, hr⟩
    ∀ j ∈ ccur.otherIdxs, ∃ hj : j < jobs.length,
      (listInst jobs ⟨j, hj⟩).release ≤ cnext.lo ∧
      cnext.lo + 1 - ε / 2 ≤ (listInst jobs ⟨j, hj⟩).deadline
  hjob_in_comp : ∀ (idx : Fin comps.length),
    let c := comps.get idx
    (∃ hf : c.flagIdx < jobs.length,
      jobInterval (listInst jobs) (A.run _ hvalid) ⟨c.flagIdx, hf⟩ ⊆ Ico c.lo c.hi) ∧
    (∀ j ∈ c.otherIdxs, ∃ hj : j < jobs.length,
      jobInterval (listInst jobs) (A.run _ hvalid) ⟨j, hj⟩ ⊆ Ico c.lo c.hi)

private lemma strictlyAgreeable_of_strictMono {n : ℕ} (J : JobInstance n)
    (hr : ∀ i j : Fin n, i.val < j.val → (J i).release < (J j).release)
    (hd : ∀ i j : Fin n, i.val < j.val → (J i).deadline < (J j).deadline) :
    IsStrictlyAgreeable J := by
  rw [isStrictlyAgreeable_iff]
  intro i j
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact ⟨fun _ ↦ le_of_lt (hd i j hij), fun _ ↦ le_of_lt (hr i j hij)⟩
  · have : i = j := Fin.ext hij
    subst this; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · constructor
    · intro h; exfalso; exact not_lt_of_ge h (hr j i hji)
    · intro h; exfalso; exact not_lt_of_ge h (hd j i hji)

private noncomputable def initAdvState
    (A : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform 1 J ∧ IsStrictlyAgreeable J)) (ε : ℝ) :
    AdvState A ε := by
  let f₀ : Job := ⟨0, 1, 1, by norm_num, by norm_num⟩
  have hvalid : IsUniform 1 (listInst [f₀]) ∧ IsStrictlyAgreeable (listInst [f₀]) := by
    refine ⟨isUniform_iff.mpr fun i ↦ ?_, strictlyAgreeable_of_strictMono _ ?_ ?_⟩
    · fin_cases i; rfl
    · intro i j hij; have := i.isLt; have := j.isLt; simp at *
    · intro i j hij; have := i.isLt; have := j.isLt; simp at *
  have hs0 : (A.run (listInst [f₀]) hvalid).start ⟨0, by simp⟩ = 0 := by
    have hfeas := A.feasible (listInst [f₀]) hvalid
    have h1 : (listInst [f₀] ⟨0, by simp⟩).release ≤
        (A.run (listInst [f₀]) hvalid).start ⟨0, by simp⟩ := hfeas.release_le ⟨0, by simp⟩
    have h2 : (A.run (listInst [f₀]) hvalid).start ⟨0, by simp⟩ +
        (listInst [f₀] ⟨0, by simp⟩).proc ≤ (listInst [f₀] ⟨0, by simp⟩).deadline :=
      hfeas.end_le_deadline ⟨0, by simp⟩
    change 0 ≤ _ at h1
    change _ + 1 ≤ 1 at h2
    linarith
  refine
    { jobs := [f₀]
      hjobs_ne := by simp
      hvalid := hvalid
      hrel_mono := fun i j hij ↦ by have := i.isLt; have := j.isLt; simp at *
      hddl_mono := fun i j hij ↦ by have := i.isLt; have := j.isLt; simp at *
      comps := [⟨0, 1, 0, []⟩]
      hcomps_ne := by simp
      hcomp_len := by intro c hc; simp only [List.mem_singleton] at hc; subst hc; norm_num
      hcomp_disj := by simp
      hcomp_cov := by
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        intro x hx
        refine Set.mem_iUnion.mpr ⟨⟨0, by simp⟩, ?_⟩
        rw [mem_jobInterval, hs0]
        change 0 ≤ x ∧ x < 0 + 1
        exact ⟨hx.1, by linarith [hx.2]⟩
      hfirst_bd := by
        intro c hc; simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; norm_num
      hinit_ddl := by intro _; simp [listInst, f₀]
      hlast_fresh := by
        intro c hc
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
        refine ⟨by norm_num, rfl, rfl, fun i ↦ ?_⟩
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at *)
        rw [hi0, hs0]
      hpart := by
        intro i; fin_cases i; exact ⟨⟨0, by simp⟩, Or.inl rfl⟩
      hflag_resched := by intro r hr; simp at hr
      hother_resched := by intro r hr; simp at hr
      hjob_in_comp := by
        intro idx; fin_cases idx
        refine ⟨⟨by simp, ?_⟩, by simp⟩
        intro x hx
        rw [mem_jobInterval] at hx
        change (A.run (listInst [f₀]) hvalid).start ⟨0, by simp⟩ ≤ x ∧
          x < (A.run (listInst [f₀]) hvalid).start ⟨0, by simp⟩ + 1 at hx
        rw [hs0] at hx
        change 0 ≤ x ∧ x < 1
        exact ⟨hx.1, by linarith [hx.2]⟩ }

private lemma strictMono_append_job (L : List Job) (f : Job → ℝ)
    (hmono : ∀ i j : Fin L.length, i.val < j.val → f (listInst L i) < f (listInst L j))
    (j_new : Job) (hgt : ∀ i : Fin L.length, f (listInst L i) < f j_new) :
    ∀ i j : Fin (L ++ [j_new]).length, i.val < j.val →
      f (listInst (L ++ [j_new]) i) < f (listInst (L ++ [j_new]) j) := by
  intro i j hij
  have hjlen : j.val < L.length + 1 := by simpa using j.isLt
  by_cases hjl : j.val < L.length
  · have hil : i.val < L.length := lt_trans hij hjl
    have hi_eq : listInst (L ++ [j_new]) i = listInst L ⟨i.val, hil⟩ := by
      simp [listInst, List.getElem_append_left hil]
    have hj_eq : listInst (L ++ [j_new]) j = listInst L ⟨j.val, hjl⟩ := by
      simp [listInst, List.getElem_append_left hjl]
    rw [hi_eq, hj_eq]; exact hmono ⟨i.val, hil⟩ ⟨j.val, hjl⟩ hij
  · have hjeq : j.val = L.length := by omega
    have hil : i.val < L.length := by omega
    have hi_eq : listInst (L ++ [j_new]) i = listInst L ⟨i.val, hil⟩ := by
      simp [listInst, List.getElem_append_left hil]
    have hj_eq : listInst (L ++ [j_new]) j = j_new := by simp [listInst, hjeq]
    rw [hi_eq, hj_eq]; exact hgt ⟨i.val, hil⟩

private lemma append_unit_strictMono (L : List Job)
    (hunif : IsUniform 1 (listInst L))
    (hrel : ∀ i j : Fin L.length, i.val < j.val → (listInst L i).release < (listInst L j).release)
    (hddl : ∀ i j : Fin L.length, i.val < j.val → (listInst L i).deadline < (listInst L j).deadline)
    (j_new : Job) (hproc : j_new.proc = 1)
    (hr_gt : ∀ i : Fin L.length, (listInst L i).release < j_new.release)
    (hd_gt : ∀ i : Fin L.length, (listInst L i).deadline < j_new.deadline) :
    (IsUniform 1 (listInst (L ++ [j_new])) ∧ IsStrictlyAgreeable (listInst (L ++ [j_new]))) ∧
    (∀ i j : Fin (L ++ [j_new]).length, i.val < j.val →
      (listInst (L ++ [j_new]) i).release < (listInst (L ++ [j_new]) j).release) ∧
    (∀ i j : Fin (L ++ [j_new]).length, i.val < j.val →
      (listInst (L ++ [j_new]) i).deadline < (listInst (L ++ [j_new]) j).deadline) := by
  have hrel' := strictMono_append_job L Job.release hrel j_new hr_gt
  have hddl' := strictMono_append_job L Job.deadline hddl j_new hd_gt
  have hunif' : IsUniform 1 (listInst (L ++ [j_new])) := by
    rw [isUniform_iff]; intro i
    have hilen : i.val < L.length + 1 := by simpa using i.isLt
    by_cases hil : i.val < L.length
    · have hi_eq : listInst (L ++ [j_new]) i = listInst L ⟨i.val, hil⟩ := by
        simp [listInst, List.getElem_append_left hil]
      rw [hi_eq]; exact hunif.proc_eq ⟨i.val, hil⟩
    · have hieq : i.val = L.length := by omega
      have hi_eq : listInst (L ++ [j_new]) i = j_new := by simp [listInst, hieq]
      rw [hi_eq]; exact hproc
  exact ⟨⟨hunif', strictlyAgreeable_of_strictMono _ hrel' hddl'⟩, hrel', hddl'⟩

private lemma sum_comp_len_le_span (cs : List AdvComp)
    (hlen : ∀ c ∈ cs, c.lo + 1 ≤ c.hi)
    (hdisj : cs.Pairwise (fun c₁ c₂ ↦ c₁.hi ≤ c₂.lo))
    (U : Set ℝ) (hU : volume U ≠ ⊤)
    (hcov : ∀ c ∈ cs, Ico c.lo c.hi ⊆ U) :
    (cs.map fun c ↦ c.hi - c.lo).sum ≤ span U := by
  classical
  have hnodup : cs.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hdisj.imp_of_mem fun {c₁ c₂} hc₁ _ hle hEq ↦ ?_
    subst hEq
    linarith [hlen c₁ hc₁]
  have hsub : (⋃ c ∈ cs.toFinset, Ico c.lo c.hi) ⊆ U := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact hcov c (List.mem_toFinset.mp hc) hxc
  have hpw : (cs.toFinset : Set AdvComp).PairwiseDisjoint (fun c ↦ Ico c.lo c.hi) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
    have hpw_disj : cs.Pairwise (fun u v ↦ Disjoint (Ico u.lo u.hi) (Ico v.lo v.hi)) := by
      refine hdisj.imp fun {u v} hle ↦ Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      exact not_lt_of_ge (le_trans hle hx2.1) hx1.2
    rcases List.getElem_of_mem hc₁ with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hc₂ with ⟨j, hj, rfl⟩
    rcases lt_or_gt_of_ne (show i ≠ j from fun hij ↦ hne (by subst hij; rfl)) with hij | hji
    · exact List.pairwise_iff_getElem.mp hpw_disj i j hi hj hij
    · exact (List.pairwise_iff_getElem.mp hpw_disj j i hj hi hji).symm
  have hsp := span_biUnion_finset_eq cs.toFinset (fun c ↦ Ico c.lo c.hi) hpw
    (fun _ _ ↦ measurableSet_Ico) (fun c _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  calc (cs.map fun c ↦ c.hi - c.lo).sum
      = ∑ c ∈ cs.toFinset, (c.hi - c.lo) := (List.sum_toFinset _ hnodup).symm
    _ = ∑ c ∈ cs.toFinset, span (Ico c.lo c.hi) :=
        Finset.sum_congr rfl fun c hc ↦
          (span_Ico_of_le (by linarith [hlen c (List.mem_toFinset.mp hc)])).symm
    _ = span (⋃ c ∈ cs.toFinset, Ico c.lo c.hi) := hsp.symm
    _ ≤ span U := span_mono_of_ne_top hsub hU

private lemma sum_comp_len_le_busyTime {n : ℕ} (J : JobInstance n) (S : Schedule n)
    (cs : List AdvComp) (hlen : ∀ c ∈ cs, c.lo + 1 ≤ c.hi)
    (hdisj : cs.Pairwise (fun c₁ c₂ ↦ c₁.hi ≤ c₂.lo))
    (hcov : ∀ c ∈ cs, Ico c.lo c.hi ⊆ ⋃ i : Fin n, jobInterval J S i) :
    (cs.map fun c ↦ c.hi - c.lo).sum ≤ busyTime J S := by
  have hcol := busyTime_collapseToSingle_le J S
  rw [busyTime_single_machine _ _ 0 (fun j ↦ Schedule.collapseToSingle_machine _ j)] at hcol
  have hEq : (⋃ i : Fin n, jobInterval J S.collapseToSingle i) =
      (⋃ i : Fin n, jobInterval J S i) :=
    Set.iUnion_congr fun i ↦ by simp [jobInterval_eq_Ico, Schedule.collapseToSingle_start]
  rw [hEq] at hcol
  exact le_trans (sum_comp_len_le_span cs hlen hdisj _ (volume_iUnion_jobInterval_ne_top J S) hcov)
    hcol

private structure InnerAdvState
    (A : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform 1 J ∧ IsStrictlyAgreeable J))
    (ε D : ℝ) (S : AdvState A ε) (cl : AdvComp) where
  step : ℕ
  jobs : List Job
  hlen : jobs.length = S.jobs.length + step
  b : ℝ
  hb_ge : cl.lo + 1 + (step : ℝ) * ε ≤ b
  hvalid : IsUniform 1 (listInst jobs) ∧ IsStrictlyAgreeable (listInst jobs)
  hrel_mono : ∀ (i j : Fin jobs.length), i.val < j.val →
    (listInst jobs i).release < (listInst jobs j).release
  hddl_mono : ∀ (i j : Fin jobs.length), i.val < j.val →
    (listInst jobs i).deadline < (listInst jobs j).deadline
  hddl_le : ∀ i : Fin jobs.length, (listInst jobs i).deadline ≤ D - ε / (2 : ℝ) ^ step
  hstarts_le : ∀ i : Fin jobs.length, (A.run _ hvalid).start i ≤ b - 1
  hprefix_job : ∀ i : Fin S.jobs.length,
    listInst jobs (Fin.castLE (by omega) i) = listInst S.jobs i
  hprefix_start : ∀ i : Fin S.jobs.length,
    (A.run _ hvalid).start (Fin.castLE (by omega) i) = (A.run _ S.hvalid).start i
  hcur_cov : Ico cl.lo b ⊆ ⋃ i : Fin jobs.length, jobInterval (listInst jobs) (A.run _ hvalid) i
  hadded_rel : ∀ (idx : ℕ), S.jobs.length ≤ idx → (h2 : idx < jobs.length) →
    (listInst jobs ⟨idx, h2⟩).release ≤ D - 1 ∧
    (listInst jobs ⟨idx, h2⟩).release ≤ b - 1
  hadded_ddl : ∀ (idx : ℕ), S.jobs.length ≤ idx → (h2 : idx < jobs.length) →
    D - ε / 2 ≤ (listInst jobs ⟨idx, h2⟩).deadline
  hadded_in : ∀ (idx : ℕ), S.jobs.length ≤ idx → (h2 : idx < jobs.length) →
    jobInterval (listInst jobs) (A.run _ hvalid) ⟨idx, h2⟩ ⊆ Ico cl.lo b

private lemma adv_extend_component
    {A : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform 1 J ∧ IsStrictlyAgreeable J)}
    {c ε : ℝ} (hc : c < 2) (hcomp : A.IsCompetitive c)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (S : AdvState A ε) :
    ∃ S' : AdvState A ε, S'.comps.length = S.comps.length + 1 := by
  have hcomps_ne_nil : S.comps ≠ [] := List.ne_nil_of_length_pos S.hcomps_ne
  let cl : AdvComp := S.comps.getLast hcomps_ne_nil
  have hcl_eq : S.comps.getLast? = some cl := List.getLast?_eq_some_getLast hcomps_ne_nil
  rcases S.hlast_fresh cl hcl_eq with ⟨hcl_hi, hcl_other, hcl_flag, hcl_start_le⟩
  have hcomps_split : S.comps = S.comps.dropLast ++ [cl] :=
    (List.dropLast_append_getLast hcomps_ne_nil).symm
  let prevComps := S.comps.dropLast
  have hprev_len : prevComps.length = S.comps.length - 1 := List.length_dropLast
  let Lprev : ℝ := (prevComps.map fun x ↦ x.hi - x.lo).sum
  have hLprev_nonneg : 0 ≤ Lprev := by
    apply List.sum_nonneg
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx_in : x ∈ S.comps := by rw [hcomps_split]; exact List.mem_append_left _ hx
    linarith [S.hcomp_len x hx_in]
  let lastJob := listInst S.jobs ⟨S.jobs.length - 1, Nat.sub_lt S.hjobs_ne Nat.zero_lt_one⟩
  let D : ℝ := max (lastJob.deadline + 1) (cl.lo + 2 * Lprev + 8)
  have hD_ddl : lastJob.deadline + 1 ≤ D := le_max_left _ _
  have hD_big : cl.lo + 2 * Lprev + 8 ≤ D := le_max_right _ _
  have hD_first : S.comps.length = 1 → D = cl.lo + 8 := by
    intro hlen1
    have hprev_nil : prevComps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hL0 : Lprev = 0 := by simp [Lprev, hprev_nil]
    have hcl0 : S.comps.get ⟨0, S.hcomps_ne⟩ = cl := by
      have hlen0 : S.comps.length - 1 = 0 := by omega
      have hget := List.getLast_eq_getElem hcomps_ne_nil
      simpa [cl, hlen0] using hget.symm
    have hddl1 : lastJob.deadline ≤ cl.lo + 1 := by
      have h1 := S.hinit_ddl hlen1
      rw [hcl0] at h1
      exact h1
    simp only [D, hL0, mul_zero, add_zero]
    exact max_eq_right (by linarith)
  let hinit_inner : InnerAdvState A ε D S cl :=
    { step := 0
      jobs := S.jobs
      hlen := by simp
      b := cl.lo + 1
      hb_ge := by simp
      hvalid := S.hvalid
      hrel_mono := S.hrel_mono
      hddl_mono := S.hddl_mono
      hddl_le := fun i ↦ by
        simp only [pow_zero, div_one]
        have hle_last : (listInst S.jobs i).deadline ≤ lastJob.deadline := by
          by_cases heq : i.val = S.jobs.length - 1
          · have : i = ⟨S.jobs.length - 1, Nat.sub_lt S.hjobs_ne Nat.zero_lt_one⟩ := Fin.ext heq
            rw [this]
          · have hi := i.isLt
            exact le_of_lt (S.hddl_mono i ⟨S.jobs.length - 1, _⟩ (by dsimp; omega))
        linarith
      hstarts_le := fun i ↦ by linarith [hcl_start_le i]
      hprefix_job := fun i ↦ by simp
      hprefix_start := fun i ↦ by simp
      hcur_cov := by
        have hcl_mem : cl ∈ S.comps := by rw [hcomps_split]; simp
        simpa [hcl_hi] using S.hcomp_cov cl hcl_mem
      hadded_rel := fun _ h1 h2 ↦ by omega
      hadded_ddl := fun _ h1 h2 ↦ by omega
      hadded_in := fun _ h1 h2 ↦ by omega }
  have hno_escape : ∀ (I : InnerAdvState A ε D S cl), I.b ≤ D - 1 := by
    intro I
    by_contra hgt
    have hb_gt : D - 1 < I.b := lt_of_not_ge hgt
    have hA_cov_prev : ∀ x ∈ prevComps,
        Ico x.lo x.hi ⊆
          ⋃ i : Fin I.jobs.length, jobInterval (listInst I.jobs) (A.run _ I.hvalid) i := by
      intro x hx y hy
      have hx_in : x ∈ S.comps := by rw [hcomps_split]; exact List.mem_append_left _ hx
      rcases Set.mem_iUnion.mp (S.hcomp_cov x hx_in hy) with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨Fin.castLE (by rw [I.hlen]; omega) i, ?_⟩
      rw [jobInterval_eq_Ico] at hi ⊢
      simpa [I.hprefix_job i, I.hprefix_start i] using hi
    let curComp : AdvComp := ⟨cl.lo, I.b, cl.flagIdx, []⟩
    have hcur_len : curComp.lo + 1 ≤ curComp.hi := by
      have h0 : 0 ≤ (I.step : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hε_pos)
      linarith [I.hb_ge]
    have hprev_disj_cur : (prevComps ++ [curComp]).Pairwise (fun c₁ c₂ ↦ c₁.hi ≤ c₂.lo) := by
      have hpw := S.hcomp_disj
      rw [hcomps_split, List.pairwise_append] at hpw
      rw [List.pairwise_append]
      refine ⟨hpw.1, by simp, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      exact hpw.2.2 x hx cl (List.mem_singleton_self cl)
    have hALG_ge : Lprev + (I.b - cl.lo) ≤ busyTime (listInst I.jobs) (A.run _ I.hvalid) := by
      have hsp := sum_comp_len_le_busyTime (listInst I.jobs) (A.run _ I.hvalid)
        (prevComps ++ [curComp])
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx' | hx'
          · exact S.hcomp_len x (by rw [hcomps_split]; exact List.mem_append_left _ hx')
          · simp only [List.mem_singleton] at hx'; subst hx'; exact hcur_len)
        hprev_disj_cur
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hA_cov_prev x hx'
          · simp only [List.mem_singleton] at hx'; subst hx'; exact I.hcur_cov)
      simpa [Lprev, curComp] using hsp
    let Sstar : Schedule I.jobs.length :=
      { start := fun i ↦
          if h : i.val < S.jobs.length then (A.run _ S.hvalid).start ⟨i.val, h⟩
          else min (D - 1) ((listInst I.jobs i).deadline - 1)
        machine := fun _ ↦ 0 }
    have hSstar_feas : IsFeasible ⊤ (listInst I.jobs) Sstar := by
      rw [isFeasible_top_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp [Sstar]
        split_ifs with h
        · have hjeq : listInst I.jobs i = listInst S.jobs ⟨i.val, h⟩ := by
            simpa using I.hprefix_job ⟨i.val, h⟩
          rw [hjeq]
          exact (A.feasible _ S.hvalid).release_le ⟨i.val, h⟩
        · have hge : S.jobs.length ≤ i.val := Nat.le_of_not_lt h
          have h1 := (I.hadded_rel i.val hge i.isLt).1
          have h2 : (listInst I.jobs i).release ≤ (listInst I.jobs i).deadline - 1 := by
            have hf := (listInst I.jobs i).flexible
            have hp := I.hvalid.1.proc_eq i
            linarith
          exact le_min h1 h2
      · dsimp [Sstar]
        split_ifs with h
        · have hjeq : listInst I.jobs i = listInst S.jobs ⟨i.val, h⟩ := by
            simpa using I.hprefix_job ⟨i.val, h⟩
          rw [hjeq]
          exact (A.feasible _ S.hvalid).end_le_deadline ⟨i.val, h⟩
        · have hp := I.hvalid.1.proc_eq i
          have hm : min (D - 1) ((listInst I.jobs i).deadline - 1) ≤
              (listInst I.jobs i).deadline - 1 := min_le_right _ _
          linarith
    have hSstar_busy : busyTime (listInst I.jobs) Sstar ≤ Lprev + 3 := by
      classical
      rw [busyTime_single_machine _ _ 0 (fun _ ↦ rfl)]
      let tailSet : Set ℝ := Ico (D - 1 - ε / 2) D
      let prevSet : Set ℝ := ⋃ x ∈ prevComps.toFinset, Ico x.lo x.hi
      let flagSet : Set ℝ := Ico cl.lo (cl.lo + 1)
      have hsub_star :
          (⋃ i : Fin I.jobs.length, jobInterval (listInst I.jobs) Sstar i) ⊆
            (prevSet ∪ flagSet) ∪ tailSet := by
        intro y hy
        rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
        by_cases h : i.val < S.jobs.length
        · left
          have hjeq : listInst I.jobs i = listInst S.jobs ⟨i.val, h⟩ := by
            simpa using I.hprefix_job ⟨i.val, h⟩
          have hi' : y ∈ jobInterval (listInst S.jobs) (A.run _ S.hvalid) ⟨i.val, h⟩ := by
            rw [jobInterval_eq_Ico] at hi ⊢
            simpa [Sstar, h, hjeq] using hi
          rcases S.hpart ⟨i.val, h⟩ with ⟨idx, hmem⟩
          have hcomp_in : y ∈ Ico (S.comps.get idx).lo (S.comps.get idx).hi := by
            rcases S.hjob_in_comp idx with ⟨⟨hf, hfs⟩, hos⟩
            rcases hmem with hfl | hoth
            · have : (⟨i.val, h⟩ : Fin S.jobs.length) = ⟨(S.comps.get idx).flagIdx, hf⟩ :=
                Fin.ext hfl
              rw [this] at hi'
              exact hfs hi'
            · rcases hos i.val hoth with ⟨_, hjs⟩
              exact hjs hi'
          by_cases hlast : idx.val = S.comps.length - 1
          · right
            have hget_cl : S.comps.get idx = cl := by
              have hgl := List.getLast_eq_getElem hcomps_ne_nil
              simpa [cl, hlast] using hgl.symm
            rw [hget_cl, hcl_hi] at hcomp_in
            exact hcomp_in
          · left
            have hidx_lt : idx.val < prevComps.length := by omega
            have hmem_prev : S.comps.get idx ∈ prevComps := by
              have hget_eq : S.comps.get idx = prevComps[idx.val]'hidx_lt :=
                getElem_dropLast_eq hcomps_ne_nil hidx_lt
              rw [hget_eq]
              exact List.getElem_mem hidx_lt
            exact Set.mem_iUnion₂.mpr ⟨S.comps.get idx, List.mem_toFinset.mpr hmem_prev, hcomp_in⟩
        · right
          have hge : S.jobs.length ≤ i.val := Nat.le_of_not_lt h
          have hddl_ge : D - ε / 2 ≤ (listInst I.jobs i).deadline := I.hadded_ddl i.val hge i.isLt
          have hp := I.hvalid.1.proc_eq i
          rw [mem_jobInterval] at hi
          simp only [Sstar, h, ↓reduceDIte, hp] at hi
          have hmin_ge : D - 1 - ε / 2 ≤ min (D - 1) ((listInst I.jobs i).deadline - 1) :=
            le_min (by linarith) (by linarith)
          have hmin_le : min (D - 1) ((listInst I.jobs i).deadline - 1) ≤ D - 1 := min_le_left _ _
          exact ⟨le_trans hmin_ge hi.1, by linarith [hi.2]⟩
      have hv_prev : volume prevSet ≠ ⊤ := volume_biUnion_Ico_ne_top _ _ _
      have hv_flag : volume flagSet ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
      have hv_tail : volume tailSet ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
      have hv_pf : volume (prevSet ∪ flagSet) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv_prev, hv_flag⟩) (measure_union_le _ _)
      have hv_all : volume ((prevSet ∪ flagSet) ∪ tailSet) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv_pf, hv_tail⟩) (measure_union_le _ _)
      have hsp_prev : span prevSet ≤ Lprev := by
        have hnodup_prev : prevComps.Nodup := by
          have hpw := S.hcomp_disj
          rw [hcomps_split, List.pairwise_append] at hpw
          rw [List.nodup_iff_pairwise_ne]
          refine hpw.1.imp_of_mem fun {c₁ c₂} hc₁ _ hle hEq ↦ ?_
          subst hEq
          linarith [S.hcomp_len c₁ (by rw [hcomps_split]; exact List.mem_append_left _ hc₁)]
        calc span prevSet
            ≤ ∑ x ∈ prevComps.toFinset, span (Ico x.lo x.hi) :=
              span_biUnion_finset_le _ _ fun _ _ ↦ by
                rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
          _ = ∑ x ∈ prevComps.toFinset, (x.hi - x.lo) :=
              Finset.sum_congr rfl fun x hx ↦
                span_Ico_of_le (by
                  linarith [S.hcomp_len x
                    (by rw [hcomps_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hx))])
          _ = Lprev := List.sum_toFinset _ hnodup_prev
      have hsp_flag : span flagSet = 1 := by rw [span_Ico_of_le (by linarith)]; ring
      have hsp_tail : span tailSet ≤ 2 := by rw [span_Ico_of_le (by linarith)]; linarith
      calc span (⋃ i : Fin I.jobs.length, jobInterval (listInst I.jobs) Sstar i)
          ≤ span ((prevSet ∪ flagSet) ∪ tailSet) := span_mono_of_ne_top hsub_star hv_all
        _ ≤ span (prevSet ∪ flagSet) + span tailSet := span_union_le hv_pf hv_tail
        _ ≤ span prevSet + span flagSet + span tailSet := by
            linarith [span_union_le hv_prev hv_flag]
        _ ≤ Lprev + 3 := by linarith
    have hbound := hcomp.bound (listInst I.jobs) I.hvalid Sstar hSstar_feas
    have hOPT_nn : 0 ≤ busyTime (listInst I.jobs) Sstar := busyTime_nonneg _ _
    have hcOPT : c * busyTime (listInst I.jobs) Sstar ≤ 2 * (Lprev + 3) := by
      have h1 : c * busyTime (listInst I.jobs) Sstar ≤ 2 * busyTime (listInst I.jobs) Sstar :=
        mul_le_mul_of_nonneg_right (le_of_lt hc) hOPT_nn
      linarith
    linarith
  let N : ℕ := Nat.ceil ((D - cl.lo) / ε) + 1
  have hloop : ∀ (rem : ℕ) (I : InnerAdvState A ε D S cl), I.step + rem = N →
      ∃ S' : AdvState A ε, S'.comps.length = S.comps.length + 1 := by
    intro rem
    induction rem with
    | zero =>
      intro I hstepN
      exfalso
      have hble : I.b ≤ D - 1 := hno_escape I
      have hstep_eq : I.step = N := by omega
      have hceil : (D - cl.lo) / ε ≤ (Nat.ceil ((D - cl.lo) / ε) : ℝ) := Nat.le_ceil _
      have hN_gt : D - cl.lo < (N : ℝ) * ε := by
        have h1 : D - cl.lo ≤ (Nat.ceil ((D - cl.lo) / ε) : ℝ) * ε :=
          (div_le_iff₀ hε_pos).mp hceil
        have h2 : (N : ℝ) = (Nat.ceil ((D - cl.lo) / ε) : ℝ) + 1 := by simp [N]
        rw [h2]; nlinarith
      have hge := I.hb_ge
      rw [hstep_eq] at hge
      linarith
    | succ rem ih =>
      intro I hstepN
      have hble : I.b ≤ D - 1 := hno_escape I
      have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (I.step + 1) := by
        rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ I.step := one_le_pow₀ (by norm_num)
        linarith
      have hdiv_le : ε / (2 : ℝ) ^ (I.step + 1) ≤ ε / 2 :=
        div_le_div_of_nonneg_left (le_of_lt hε_pos) (by norm_num) hpow_ge2
      have hdiv_lt : ε / (2 : ℝ) ^ (I.step + 1) < ε / (2 : ℝ) ^ I.step := by
        apply div_lt_div_of_pos_left hε_pos (by positivity)
        rw [pow_succ]
        have : (0 : ℝ) < (2 : ℝ) ^ I.step := by positivity
        linarith
      let j_new : Job :=
        { release := I.b - 1 + ε
          deadline := D - ε / (2 : ℝ) ^ (I.step + 1)
          proc := 1
          proc_pos := by norm_num
          flexible := by linarith }
      have hr_gt : ∀ i : Fin I.jobs.length, (listInst I.jobs i).release < j_new.release := by
        intro i
        have h1 := (A.feasible _ I.hvalid).release_le i
        have h2 := I.hstarts_le i
        dsimp [j_new]; linarith
      have hd_gt : ∀ i : Fin I.jobs.length, (listInst I.jobs i).deadline < j_new.deadline := by
        intro i; dsimp [j_new]; linarith [I.hddl_le i]
      rcases append_unit_strictMono I.jobs I.hvalid.1 I.hrel_mono I.hddl_mono j_new rfl hr_gt hd_gt
        with ⟨hvalid', hrel', hddl'⟩
      let jobs' := I.jobs ++ [j_new]
      have hjobs'_len : jobs'.length = I.jobs.length + 1 := by simp [jobs']
      have hS_le_I : S.jobs.length ≤ I.jobs.length := by rw [I.hlen]; omega
      have hI_le_jobs' : I.jobs.length ≤ jobs'.length := by omega
      have hS_le_jobs' : S.jobs.length ≤ jobs'.length := le_trans hS_le_I hI_le_jobs'
      have hj_get : listInst jobs' ⟨I.jobs.length, by omega⟩ = j_new := by
        simp [listInst, jobs']
      have hjob_eq_old : ∀ (i : Fin I.jobs.length),
          listInst jobs' (Fin.castLE hI_le_jobs' i) = listInst I.jobs i := fun i ↦ by
        simp [listInst, jobs', List.getElem_append_left i.isLt]
      have hcausal : ∀ i : Fin I.jobs.length,
          (A.run (listInst jobs') hvalid').start (Fin.castLE hI_le_jobs' i) =
            (A.run (listInst I.jobs) I.hvalid).start i := by
        intro i
        have hc := A.causal hI_le_jobs' (listInst I.jobs) (listInst jobs')
          I.hvalid hvalid' (I.b - 1) hjob_eq_old
          (fun j hj ↦ by
            have hjeq : j.val = I.jobs.length := by have := j.isLt; omega
            have hgetj : listInst jobs' j = j_new := by simp [listInst, jobs', hjeq]
            rw [hgetj]; dsimp [j_new]; linarith)
          i
        exact (hc.2 (I.hstarts_le i)).1
      let s_new : ℝ := (A.run (listInst jobs') hvalid').start ⟨I.jobs.length, by omega⟩
      have hs_new_ge : I.b - 1 + ε ≤ s_new := by
        have h1 := (A.feasible (listInst jobs') hvalid').release_le ⟨I.jobs.length, by omega⟩
        rw [hj_get] at h1
        exact h1
      have hs_new_le : s_new + 1 ≤ D - ε / (2 : ℝ) ^ (I.step + 1) := by
        have h1 := (A.feasible (listInst jobs') hvalid').end_le_deadline ⟨I.jobs.length, by omega⟩
        rw [hj_get] at h1
        exact h1
      by_cases hjump : I.b ≤ s_new
      · let addedIdxs : List ℕ := List.range' S.jobs.length I.step
        let finComp : AdvComp := ⟨cl.lo, I.b, cl.flagIdx, addedIdxs⟩
        let newComp : AdvComp := ⟨s_new, s_new + 1, I.jobs.length, []⟩
        let comps' : List AdvComp := prevComps ++ [finComp, newComp]
        have hcomps'_len : comps'.length = S.comps.length + 1 := by
          have := S.hcomps_ne
          simp [comps', hprev_len]; omega
        have hfin_len : finComp.lo + 1 ≤ finComp.hi := by
          have : 0 ≤ (I.step : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hε_pos)
          linarith [I.hb_ge]
        have hS_start_eq : ∀ (i : Fin S.jobs.length),
            (A.run (listInst jobs') hvalid').start (Fin.castLE hS_le_jobs' i) =
              (A.run (listInst S.jobs) S.hvalid).start i := fun i ↦
          (hcausal (Fin.castLE hS_le_I i)).trans (I.hprefix_start i)
        have hS_job_eq : ∀ (i : Fin S.jobs.length),
            listInst jobs' (Fin.castLE hS_le_jobs' i) = listInst S.jobs i := fun i ↦
          (hjob_eq_old (Fin.castLE hS_le_I i)).trans (I.hprefix_job i)
        have hget_prev : ∀ (r : ℕ) (hr : r < prevComps.length),
            comps'.get ⟨r, by simp [comps']; omega⟩ = S.comps.get ⟨r, by omega⟩ := fun r hr ↦ by
          change comps'[r]'(by simp [comps']; omega) = S.comps[r]'(by omega)
          rw [List.getElem_append_left hr, getElem_dropLast_eq hcomps_ne_nil hr]
        refine ⟨{
          jobs := jobs'
          hjobs_ne := by omega
          hvalid := hvalid'
          hrel_mono := hrel'
          hddl_mono := hddl'
          comps := comps'
          hcomps_ne := by omega
          hcomp_len := by
            intro x hx
            simp only [comps', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx | rfl | rfl
            · exact S.hcomp_len x (by rw [hcomps_split]; exact List.mem_append_left _ hx)
            · exact hfin_len
            · dsimp [newComp]; linarith
          hcomp_disj := by
            have hpw := S.hcomp_disj
            rw [hcomps_split, List.pairwise_append] at hpw
            rw [List.pairwise_append]
            refine ⟨hpw.1, ?_, fun x hx y hy ↦ ?_⟩
            · simp [finComp, newComp, hjump]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              have hxcl : x.hi ≤ cl.lo := hpw.2.2 x hx cl (List.mem_singleton_self cl)
              rcases hy with rfl | rfl
              · exact hxcl
              · dsimp [newComp]; linarith
          hcomp_cov := by
            intro x hx y hy
            simp only [comps', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx | rfl | rfl
            · have hx_in : x ∈ S.comps := by rw [hcomps_split]; exact List.mem_append_left _ hx
              rcases Set.mem_iUnion.mp (S.hcomp_cov x hx_in hy) with ⟨i, hi⟩
              refine Set.mem_iUnion.mpr ⟨Fin.castLE hS_le_jobs' i, ?_⟩
              rw [jobInterval_eq_Ico] at hi ⊢
              simpa [hS_job_eq i, hS_start_eq i] using hi
            · rcases Set.mem_iUnion.mp (I.hcur_cov hy) with ⟨i, hi⟩
              refine Set.mem_iUnion.mpr ⟨Fin.castLE hI_le_jobs' i, ?_⟩
              rw [jobInterval_eq_Ico] at hi ⊢
              simpa [hjob_eq_old i, hcausal i] using hi
            · refine Set.mem_iUnion.mpr ⟨⟨I.jobs.length, by omega⟩, ?_⟩
              rw [jobInterval_eq_Ico]
              simpa [newComp, hj_get, j_new, s_new] using hy
          hfirst_bd := by
            intro x hx
            cases hprev : prevComps with
            | nil =>
              have hlen1 : S.comps.length = 1 := by
                have hpl : prevComps.length = 0 := by simp [hprev]
                have := S.hcomps_ne
                omega
              have hD8 := hD_first hlen1
              simp only [comps', hprev, List.nil_append, List.head?_cons, Option.some.injEq] at hx
              subst hx; dsimp [finComp]; linarith
            | cons p tl =>
              simp only [comps', hprev, List.cons_append, List.head?_cons, Option.some.injEq] at hx
              subst hx
              have hhead : S.comps.head? = some p := by
                have hsp : S.comps = prevComps ++ [cl] := hcomps_split
                rw [hsp, hprev]; rfl
              exact S.hfirst_bd p hhead
          hinit_ddl := by intro h1; have := S.hcomps_ne; omega
          hlast_fresh := by
            intro x hx
            have hgl : comps'.getLast? = some newComp := by simp [comps']
            rw [hgl] at hx
            have hx_eq := Option.some.inj hx
            subst hx_eq
            refine ⟨rfl, rfl, by dsimp [newComp]; omega, fun i ↦ ?_⟩
            by_cases hi : i.val < I.jobs.length
            · have hi_eq : i = Fin.castLE hI_le_jobs' ⟨i.val, hi⟩ := Fin.ext rfl
              rw [hi_eq, hcausal ⟨i.val, hi⟩]
              dsimp [newComp]; linarith [I.hstarts_le ⟨i.val, hi⟩]
            · have hieq : i.val = I.jobs.length := by have := i.isLt; omega
              have hif : i = ⟨I.jobs.length, by omega⟩ := Fin.ext hieq
              rw [hif]
          hpart := by
            intro i
            by_cases h1 : i.val < S.jobs.length
            · rcases S.hpart ⟨i.val, h1⟩ with ⟨idx, hmem⟩
              dsimp only at hmem
              by_cases hlast : idx.val = S.comps.length - 1
              · refine ⟨⟨prevComps.length, by simp [comps']⟩, ?_⟩
                have hget_fin : comps'.get ⟨prevComps.length, by simp [comps']⟩ = finComp := by
                  simp [comps']
                have hget_cl : S.comps.get idx = cl := by
                  have hgl := List.getLast_eq_getElem hcomps_ne_nil
                  simpa [cl, hlast] using hgl.symm
                dsimp only
                rw [hget_fin]
                rw [hget_cl, hcl_other] at hmem
                simp only [List.not_mem_nil, or_false] at hmem
                exact Or.inl hmem
              · have hidx_lt : idx.val < prevComps.length := by have := idx.isLt; omega
                refine ⟨⟨idx.val, by simp [comps']; omega⟩, ?_⟩
                dsimp only
                rw [hget_prev idx.val hidx_lt]
                exact hmem
            · by_cases h2 : i.val < I.jobs.length
              · refine ⟨⟨prevComps.length, by simp [comps']⟩, Or.inr ?_⟩
                have hget_fin : comps'.get ⟨prevComps.length, by simp [comps']⟩ = finComp := by
                  simp [comps']
                rw [hget_fin]
                dsimp only [finComp, addedIdxs]
                rw [List.mem_range'_1]
                exact ⟨by omega, by rw [I.hlen] at h2; omega⟩
              · have hieq : i.val = I.jobs.length := by have := i.isLt; omega
                refine ⟨⟨prevComps.length + 1, by simp [comps']⟩, Or.inl ?_⟩
                have hget_new : comps'.get ⟨prevComps.length + 1, by simp [comps']⟩ = newComp := by
                  simp [comps']
                rw [hget_new]; exact hieq
          hflag_resched := by
            intro r hr
            have hr_lt : r + 1 < prevComps.length + 2 := by simpa [comps'] using hr
            by_cases hr_last : r = prevComps.length
            · subst hr_last
              have hget1 : comps'.get ⟨prevComps.length, by omega⟩ = finComp := by simp [comps']
              have hget2 : comps'.get ⟨prevComps.length + 1, hr⟩ = newComp := by simp [comps']
              dsimp only
              rw [hget1, hget2]
              refine ⟨by dsimp [newComp]; omega, ?_⟩
              simp [newComp, finComp, hj_get, j_new]
            · have hr_S : r + 1 < S.comps.length := by omega
              have hrl : r < prevComps.length := by omega
              have hget1 := hget_prev r hrl
              rcases S.hflag_resched r hr_S with ⟨hfi, hrel_eq⟩
              by_cases hr1_last : r + 1 = prevComps.length
              · have hget2 : comps'.get ⟨r + 1, hr⟩ = finComp := by simp [comps', hr1_last]
                have hget2_S : S.comps.get ⟨r + 1, hr_S⟩ = cl := by
                  have hgl := List.getLast_eq_getElem hcomps_ne_nil
                  simpa [cl, hr1_last, hprev_len] using hgl.symm
                dsimp only
                rw [hget1, hget2]
                revert hfi hrel_eq
                rw [hget2_S]
                intro hfi hrel_eq
                refine ⟨by dsimp [finComp]; omega, ?_⟩
                have hjeq : listInst jobs' ⟨cl.flagIdx, by omega⟩ =
                    listInst S.jobs ⟨cl.flagIdx, hfi⟩ := hS_job_eq ⟨cl.flagIdx, hfi⟩
                dsimp [finComp]; rw [hjeq]; exact hrel_eq
              · have hrl1 : r + 1 < prevComps.length := by omega
                have hget2 := hget_prev (r + 1) hrl1
                dsimp only
                rw [hget1, hget2]
                refine ⟨by omega, ?_⟩
                have hjeq : listInst jobs' ⟨(S.comps.get ⟨r + 1, hr_S⟩).flagIdx, by omega⟩ =
                    listInst S.jobs ⟨(S.comps.get ⟨r + 1, hr_S⟩).flagIdx, hfi⟩ :=
                  hS_job_eq ⟨(S.comps.get ⟨r + 1, hr_S⟩).flagIdx, hfi⟩
                rw [hjeq]; exact hrel_eq
          hother_resched := by
            intro r hr
            have hr_lt : r + 1 < prevComps.length + 2 := by simpa [comps'] using hr
            by_cases hr_last : r = prevComps.length
            · subst hr_last
              have hget1 : comps'.get ⟨prevComps.length, by omega⟩ = finComp := by simp [comps']
              have hget2 : comps'.get ⟨prevComps.length + 1, hr⟩ = newComp := by simp [comps']
              dsimp only
              rw [hget1, hget2]
              intro j hj
              dsimp only [finComp, addedIdxs] at hj
              rw [List.mem_range'_1] at hj
              have hj_lt : j < I.jobs.length := by rw [I.hlen]; omega
              refine ⟨by omega, ?_, ?_⟩
              · have hjeq : listInst jobs' ⟨j, by omega⟩ = listInst I.jobs ⟨j, hj_lt⟩ :=
                  hjob_eq_old ⟨j, hj_lt⟩
                have hrel_le := (I.hadded_rel j hj.1 hj_lt).2
                rw [hjeq]; dsimp [newComp]; linarith
              · have hjeq : listInst jobs' ⟨j, by omega⟩ = listInst I.jobs ⟨j, hj_lt⟩ :=
                  hjob_eq_old ⟨j, hj_lt⟩
                have hddl_ge := I.hadded_ddl j hj.1 hj_lt
                have hpow_pos : (0 : ℝ) ≤ ε / (2 : ℝ) ^ (I.step + 1) := by positivity
                rw [hjeq]; dsimp [newComp]; linarith [hs_new_le]
            · have hr_S : r + 1 < S.comps.length := by omega
              have hrl : r < prevComps.length := by omega
              have hget1 := hget_prev r hrl
              have hget2_lo : (comps'.get ⟨r + 1, hr⟩).lo = (S.comps.get ⟨r + 1, hr_S⟩).lo := by
                by_cases hr1_last : r + 1 = prevComps.length
                · have h1 : comps'.get ⟨r + 1, hr⟩ = finComp := by simp [comps', hr1_last]
                  have h2 : S.comps.get ⟨r + 1, hr_S⟩ = cl := by
                    have hgl := List.getLast_eq_getElem hcomps_ne_nil
                    simpa [cl, hr1_last, hprev_len] using hgl.symm
                  rw [h1, h2]
                · exact congrArg AdvComp.lo (hget_prev (r + 1) (by omega))
              dsimp only
              rw [hget1, hget2_lo]
              intro j hj
              rcases S.hother_resched r hr_S j hj with ⟨hj_lt, h1, h2⟩
              refine ⟨by omega, ?_, ?_⟩
              · have hjeq : listInst jobs' ⟨j, by omega⟩ = listInst S.jobs ⟨j, hj_lt⟩ :=
                  hS_job_eq ⟨j, hj_lt⟩
                rw [hjeq]; exact h1
              · have hjeq : listInst jobs' ⟨j, by omega⟩ = listInst S.jobs ⟨j, hj_lt⟩ :=
                  hS_job_eq ⟨j, hj_lt⟩
                rw [hjeq]; exact h2
          hjob_in_comp := by
            intro idx
            have hidx_lt : idx.val < prevComps.length + 2 := by simpa [comps'] using idx.isLt
            by_cases h1 : idx.val < prevComps.length
            · have hidx_S : idx.val < S.comps.length := by omega
              have hget_eq : comps'.get idx = S.comps.get ⟨idx.val, hidx_S⟩ := hget_prev idx.val h1
              dsimp only
              rw [hget_eq]
              rcases S.hjob_in_comp ⟨idx.val, hidx_S⟩ with ⟨⟨hf, hfs⟩, hos⟩
              refine ⟨⟨by omega, ?_⟩, fun j hj ↦ ?_⟩
              · intro y hy
                have hjeq : listInst jobs' ⟨(S.comps.get ⟨idx.val, hidx_S⟩).flagIdx, by omega⟩ =
                    listInst S.jobs ⟨(S.comps.get ⟨idx.val, hidx_S⟩).flagIdx, hf⟩ :=
                  hS_job_eq ⟨(S.comps.get ⟨idx.val, hidx_S⟩).flagIdx, hf⟩
                have hseq : (A.run (listInst jobs') hvalid').start
                    ⟨(S.comps.get ⟨idx.val, hidx_S⟩).flagIdx, by omega⟩ =
                    (A.run (listInst S.jobs) S.hvalid).start
                    ⟨(S.comps.get ⟨idx.val, hidx_S⟩).flagIdx, hf⟩ :=
                  hS_start_eq ⟨(S.comps.get ⟨idx.val, hidx_S⟩).flagIdx, hf⟩
                rw [jobInterval_eq_Ico] at hy
                simp only [List.get_eq_getElem] at hjeq hseq
                exact hfs (by rw [jobInterval_eq_Ico]; simpa [hjeq, hseq] using hy)
              · rcases hos j hj with ⟨hj_lt, hjs⟩
                refine ⟨by omega, fun y hy ↦ ?_⟩
                have hjeq : listInst jobs' ⟨j, by omega⟩ = listInst S.jobs ⟨j, hj_lt⟩ :=
                  hS_job_eq ⟨j, hj_lt⟩
                have hseq : (A.run (listInst jobs') hvalid').start ⟨j, by omega⟩ =
                    (A.run (listInst S.jobs) S.hvalid).start ⟨j, hj_lt⟩ :=
                  hS_start_eq ⟨j, hj_lt⟩
                rw [jobInterval_eq_Ico] at hy
                exact hjs (by rw [jobInterval_eq_Ico]; simpa [hjeq, hseq] using hy)
            · by_cases h2 : idx.val = prevComps.length
              · have hget_fin : comps'.get idx = finComp := by simp [comps', h2]
                dsimp only
                rw [hget_fin]
                have hlast_S : S.comps.length - 1 < S.comps.length :=
                  Nat.sub_lt S.hcomps_ne Nat.zero_lt_one
                have hget_cl : S.comps.get ⟨S.comps.length - 1, hlast_S⟩ = cl := by
                  have hgl := List.getLast_eq_getElem hcomps_ne_nil
                  simpa [cl] using hgl.symm
                rcases (S.hjob_in_comp ⟨S.comps.length - 1, hlast_S⟩).1 with ⟨hf, hfs⟩
                revert hf hfs
                rw [hget_cl]
                intro hf hfs
                refine ⟨⟨by dsimp [finComp]; omega, fun y hy ↦ ?_⟩, fun j hj ↦ ?_⟩
                · have hjeq : listInst jobs' ⟨cl.flagIdx, by omega⟩ =
                      listInst S.jobs ⟨cl.flagIdx, hf⟩ := hS_job_eq ⟨cl.flagIdx, hf⟩
                  have hseq : (A.run (listInst jobs') hvalid').start ⟨cl.flagIdx, by omega⟩ =
                      (A.run (listInst S.jobs) S.hvalid).start ⟨cl.flagIdx, hf⟩ :=
                    hS_start_eq ⟨cl.flagIdx, hf⟩
                  rw [jobInterval_eq_Ico] at hy
                  have hcl_in :=
                    hfs (by rw [jobInterval_eq_Ico]; simpa [finComp, hjeq, hseq] using hy)
                  rw [hcl_hi] at hcl_in
                  have : 0 ≤ (I.step : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hε_pos)
                  exact ⟨hcl_in.1,
                    lt_of_lt_of_le hcl_in.2 (by dsimp [finComp]; linarith [I.hb_ge])⟩
                · dsimp only [finComp, addedIdxs] at hj
                  rw [List.mem_range'_1] at hj
                  have hj_lt : j < I.jobs.length := by rw [I.hlen]; omega
                  refine ⟨by omega, fun y hy ↦ ?_⟩
                  have hjeq : listInst jobs' ⟨j, by omega⟩ = listInst I.jobs ⟨j, hj_lt⟩ :=
                    hjob_eq_old ⟨j, hj_lt⟩
                  have hseq : (A.run (listInst jobs') hvalid').start ⟨j, by omega⟩ =
                      (A.run (listInst I.jobs) I.hvalid).start ⟨j, hj_lt⟩ := hcausal ⟨j, hj_lt⟩
                  rw [jobInterval_eq_Ico] at hy
                  exact I.hadded_in j hj.1 hj_lt
                    (by rw [jobInterval_eq_Ico]; simpa [hjeq, hseq] using hy)
              · have h3 : idx.val = prevComps.length + 1 := by omega
                have hget_new : comps'.get idx = newComp := by simp [comps', h3]
                dsimp only
                rw [hget_new]
                refine ⟨⟨by dsimp [newComp]; omega, fun y hy ↦ ?_⟩, by simp [newComp]⟩
                rw [jobInterval_eq_Ico] at hy
                simpa [newComp, hj_get, j_new, s_new] using hy }, hcomps'_len⟩
      · have hs_lt : s_new < I.b := lt_of_not_ge hjump
        let b' : ℝ := s_new + 1
        let hI' : InnerAdvState A ε D S cl :=
          { step := I.step + 1
            jobs := jobs'
            hlen := by rw [hjobs'_len, I.hlen]; omega
            b := b'
            hb_ge := by
              have hcast : ((I.step + 1 : ℕ) : ℝ) * ε = (I.step : ℝ) * ε + ε := by push_cast; ring
              rw [hcast]; dsimp [b']; linarith [I.hb_ge, hs_new_ge]
            hvalid := hvalid'
            hrel_mono := hrel'
            hddl_mono := hddl'
            hddl_le := by
              intro i
              by_cases hi : i.val < I.jobs.length
              · have hi_eq : i = Fin.castLE hI_le_jobs' ⟨i.val, hi⟩ := Fin.ext rfl
                rw [hi_eq, hjob_eq_old ⟨i.val, hi⟩]
                exact le_of_lt (hd_gt ⟨i.val, hi⟩)
              · have hieq : i.val = I.jobs.length := by have := i.isLt; omega
                have hget_i : listInst jobs' i = j_new := by simp [listInst, jobs', hieq]
                rw [hget_i]
            hstarts_le := by
              intro i
              by_cases hi : i.val < I.jobs.length
              · have hi_eq : i = Fin.castLE hI_le_jobs' ⟨i.val, hi⟩ := Fin.ext rfl
                rw [hi_eq, hcausal ⟨i.val, hi⟩]
                dsimp [b']; linarith [I.hstarts_le ⟨i.val, hi⟩]
              · have hieq : i.val = I.jobs.length := by have := i.isLt; omega
                have hif : i = ⟨I.jobs.length, by omega⟩ := Fin.ext hieq
                rw [hif]; dsimp [b', s_new]; linarith
            hprefix_job := fun i ↦ (hjob_eq_old (Fin.castLE hS_le_I i)).trans (I.hprefix_job i)
            hprefix_start := fun i ↦ (hcausal (Fin.castLE hS_le_I i)).trans (I.hprefix_start i)
            hcur_cov := by
              intro y hy
              by_cases hyb : y < I.b
              · rcases Set.mem_iUnion.mp (I.hcur_cov ⟨hy.1, hyb⟩) with ⟨i, hi⟩
                refine Set.mem_iUnion.mpr ⟨Fin.castLE hI_le_jobs' i, ?_⟩
                rw [jobInterval_eq_Ico] at hi ⊢
                simpa [hjob_eq_old i, hcausal i] using hi
              · refine Set.mem_iUnion.mpr ⟨⟨I.jobs.length, by omega⟩, ?_⟩
                have hy1 : s_new ≤ y := le_trans (le_of_lt hs_lt) (le_of_not_gt hyb)
                rw [jobInterval_eq_Ico]
                simpa [hj_get, j_new, s_new, b'] using And.intro hy1 hy.2
            hadded_rel := by
              intro idx h1 h2
              by_cases hlt : idx < I.jobs.length
              · have hjeq : listInst jobs' ⟨idx, h2⟩ = listInst I.jobs ⟨idx, hlt⟩ :=
                  hjob_eq_old ⟨idx, hlt⟩
                rcases I.hadded_rel idx h1 hlt with ⟨r1, r2⟩
                rw [hjeq]
                exact ⟨r1, le_trans r2 (by dsimp [b']; linarith)⟩
              · have heq : idx = I.jobs.length := by omega
                have hget_i : listInst jobs' ⟨idx, h2⟩ = j_new := by simp [listInst, jobs', heq]
                rw [hget_i]; dsimp [j_new, b']; exact ⟨by linarith, by linarith⟩
            hadded_ddl := by
              intro idx h1 h2
              by_cases hlt : idx < I.jobs.length
              · have hjeq : listInst jobs' ⟨idx, h2⟩ = listInst I.jobs ⟨idx, hlt⟩ :=
                  hjob_eq_old ⟨idx, hlt⟩
                rw [hjeq]; exact I.hadded_ddl idx h1 hlt
              · have heq : idx = I.jobs.length := by omega
                have hget_i : listInst jobs' ⟨idx, h2⟩ = j_new := by simp [listInst, jobs', heq]
                rw [hget_i]; dsimp [j_new]; linarith
            hadded_in := by
              intro idx h1 h2 y hy
              by_cases hlt : idx < I.jobs.length
              · have hjeq : listInst jobs' ⟨idx, h2⟩ = listInst I.jobs ⟨idx, hlt⟩ :=
                  hjob_eq_old ⟨idx, hlt⟩
                have hseq : (A.run (listInst jobs') hvalid').start ⟨idx, h2⟩ =
                    (A.run (listInst I.jobs) I.hvalid).start ⟨idx, hlt⟩ := hcausal ⟨idx, hlt⟩
                rw [jobInterval_eq_Ico] at hy
                have hin := I.hadded_in idx h1 hlt
                  (by rw [jobInterval_eq_Ico]; simpa [hjeq, hseq] using hy)
                exact ⟨hin.1, lt_of_lt_of_le hin.2 (by dsimp [b']; linarith)⟩
              · have heq : idx = I.jobs.length := by omega
                have hget_i : listInst jobs' ⟨idx, h2⟩ = j_new := by simp [listInst, jobs', heq]
                have hs_eq : (A.run (listInst jobs') hvalid').start ⟨idx, h2⟩ = s_new := by
                  dsimp [s_new]; congr 1; exact Fin.ext heq
                rw [mem_jobInterval] at hy
                rw [hget_i, hs_eq] at hy
                have hcl_le : cl.lo ≤ s_new := by
                  have : 0 ≤ (I.step : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hε_pos)
                  linarith [I.hb_ge, hs_new_ge]
                exact ⟨le_trans hcl_le hy.1, by dsimp [b', j_new] at hy ⊢; exact hy.2⟩ }
        exact ih hI' (by change I.step + 1 + rem = N; omega)
  exact hloop N hinit_inner (by change 0 + N = N; omega)

private lemma adv_build_state
    {A : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform 1 J ∧ IsStrictlyAgreeable J)}
    {c ε : ℝ} (hc : c < 2) (hcomp : A.IsCompetitive c)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    ∀ m : ℕ, ∃ S : AdvState A ε, S.comps.length = m + 1 := by
  intro m
  induction m with
  | zero => exact ⟨initAdvState A ε, rfl⟩
  | succ m ih =>
    rcases ih with ⟨S, hlen⟩
    rcases adv_extend_component hc hcomp hε_pos hε_lt S with ⟨S', hlen'⟩
    exact ⟨S', by omega⟩

private theorem unbounded_agreeable_lower_bound_unit
    (A : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform 1 J ∧ IsStrictlyAgreeable J))
    {c : ℝ} (hc : c < 2) : ¬ A.IsCompetitive c := by
  intro hcomp
  by_cases hc0 : c ≤ 0
  · let S₀ := initAdvState A (1 / 8)
    have hfeas := A.feasible (listInst S₀.jobs) S₀.hvalid
    have hbound := hcomp.bound (listInst S₀.jobs) S₀.hvalid (A.run _ S₀.hvalid) hfeas
    have hALG1 : (1 : ℝ) ≤ busyTime (listInst S₀.jobs) (A.run _ S₀.hvalid) := by
      have hsp := sum_comp_len_le_busyTime (listInst S₀.jobs) (A.run _ S₀.hvalid)
        S₀.comps S₀.hcomp_len S₀.hcomp_disj S₀.hcomp_cov
      simpa [S₀, initAdvState] using hsp
    have hnn : 0 ≤ busyTime (listInst S₀.jobs) (A.run _ S₀.hvalid) := busyTime_nonneg _ _
    have : c * busyTime (listInst S₀.jobs) (A.run _ S₀.hvalid) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc0 hnn
    linarith
  · have hc_pos : 0 < c := lt_of_not_ge hc0
    let k : ℕ := Nat.ceil (18 / (2 - c)) + 3
    have hk_ge3 : 3 ≤ k := by omega
    have hk_big : 18 < (2 - c) * (k : ℝ) := by
      have h2c : 0 < 2 - c := by linarith
      have h1 : 18 / (2 - c) ≤ (Nat.ceil (18 / (2 - c)) : ℝ) := Nat.le_ceil _
      have h2 : 18 ≤ (Nat.ceil (18 / (2 - c)) : ℝ) * (2 - c) := (div_le_iff₀ h2c).mp h1
      have hk_eq : (k : ℝ) = (Nat.ceil (18 / (2 - c)) : ℝ) + 3 := by simp [k]
      rw [hk_eq]; nlinarith
    let ε : ℝ := 1 / ((k : ℝ) ^ 2 + 4)
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < 1 / 4 := by
      dsimp [ε]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hkpos : (0 : ℝ) < k := by positivity
      nlinarith
    have h4εk : 4 * ε * (k : ℝ) < 1 := by
      dsimp [ε]
      have hden : (0 : ℝ) < (k : ℝ) ^ 2 + 4 := by positivity
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
      have hmul : 4 * (1 / ((k : ℝ) ^ 2 + 4)) * (k : ℝ) = (4 * (k : ℝ)) / ((k : ℝ) ^ 2 + 4) := by
        ring
      rw [hmul, div_lt_one hden]
      nlinarith
    rcases adv_build_state hc hcomp hε_pos hε_lt (k - 1) with ⟨S, hlen⟩
    have hSlen : S.comps.length = k := by omega
    let mid : ℕ := k - 2
    let xMid : Fin mid → ℝ := fun r ↦
      let comp := S.comps.get ⟨r.val + 1, by omega⟩
      comp.hi - comp.lo
    rcases exists_nonconsecutive_sum_ge_half xMid with ⟨S', hS'_nonconsec, hS'_sum⟩
    let xAll : Fin k → ℝ := fun r ↦
      let comp := S.comps.get ⟨r.val, by omega⟩
      comp.hi - comp.lo
    have hxAll_ge1 : ∀ r : Fin k, 1 ≤ xAll r := fun r ↦ by
      let comp := S.comps.get ⟨r.val, by omega⟩
      have hlen_c := S.hcomp_len comp (List.get_mem _ _)
      change 1 ≤ comp.hi - comp.lo
      linarith
    have hx0_le7 : xAll ⟨0, by omega⟩ ≤ 7 := by
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos S.hcomps_ne) with ⟨c0, tl, hcs⟩
      have hhd := S.hfirst_bd c0 (by simp [hcs])
      simpa [xAll, hcs] using hhd
    have hxk_eq1 : xAll ⟨k - 1, by omega⟩ = 1 := by
      have hne : S.comps ≠ [] := List.ne_nil_of_length_pos S.hcomps_ne
      let cl := S.comps.getLast hne
      have hfresh := (S.hlast_fresh cl (List.getLast?_eq_some_getLast hne)).1
      have hget : S.comps.get ⟨k - 1, by omega⟩ = cl := by
        have hgl := List.getLast_eq_getElem hne
        simpa [cl, hSlen] using hgl.symm
      change (S.comps.get ⟨k - 1, by omega⟩).hi - (S.comps.get ⟨k - 1, by omega⟩).lo = 1
      rw [hget]; linarith
    have hsum_all_eq :
        (S.comps.map fun comp ↦ comp.hi - comp.lo).sum = ∑ r : Fin k, xAll r := by
      have h1 : (S.comps.map fun comp ↦ comp.hi - comp.lo).sum =
          ∑ r : Fin S.comps.length, ((S.comps.get r).hi - (S.comps.get r).lo) := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
      rw [h1]
      exact Finset.sum_equiv (finCongr hSlen) (fun _ ↦ by simp) (fun i _ ↦ rfl)
    have hALG_ge_sum : (∑ r : Fin k, xAll r) ≤ busyTime (listInst S.jobs) (A.run _ S.hvalid) := by
      have hsp := sum_comp_len_le_busyTime (listInst S.jobs) (A.run _ S.hvalid)
        S.comps S.hcomp_len S.hcomp_disj S.hcomp_cov
      rwa [hsum_all_eq] at hsp
    have hsum_split :
        (∑ r : Fin k, xAll r) =
          xAll ⟨0, by omega⟩ + xAll ⟨k - 1, by omega⟩ + ∑ r : Fin mid, xMid r := by
      have hbi : (Finset.univ : Finset (Fin k)) =
          insert ⟨0, by omega⟩ (insert ⟨k - 1, by omega⟩
            (Finset.univ.image fun r : Fin mid ↦ (⟨r.val + 1, by omega⟩ : Fin k))) := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases h0 : r.val = 0
        · left; exact Fin.ext h0
        · by_cases hl : r.val = k - 1
          · right; left; exact Fin.ext hl
          · right; right; have := r.isLt
            exact ⟨⟨r.val - 1, by dsimp [mid]; omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hbi, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
      · ring
      · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
        have := congrArg Fin.val hr; dsimp at this; omega
      · intro hm
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
        rcases hm with h0 | ⟨r, hr⟩
        · have := congrArg Fin.val h0; dsimp at this; omega
        · have := congrArg Fin.val hr; dsimp at this; omega
    let isRemoved (idx : Fin S.comps.length) : Prop :=
      ∃ (r : Fin mid), r ∈ S' ∧ r.val + 1 = idx.val
    classical
    let compOf (i : Fin S.jobs.length) : Fin S.comps.length := Classical.choose (S.hpart i)
    have hcompOf_mem : ∀ i,
        i.val = (S.comps.get (compOf i)).flagIdx ∨ i.val ∈ (S.comps.get (compOf i)).otherIdxs :=
      fun i ↦ Classical.choose_spec (S.hpart i)
    let Sstar : Schedule S.jobs.length :=
      { start := fun i ↦
          let idx := compOf i
          if hrem : isRemoved idx then
            if i.val = (S.comps.get idx).flagIdx then
              (S.comps.get ⟨idx.val - 1, by omega⟩).hi - 1 + ε
            else
              min (S.comps.get ⟨idx.val + 1, by rcases hrem with ⟨r, _, hr⟩; omega⟩).lo
                ((listInst S.jobs i).deadline - 1)
          else
            (A.run _ S.hvalid).start i
        machine := fun _ ↦ 0 }
    have hSstar_feas : IsFeasible ⊤ (listInst S.jobs) Sstar := by
      rw [isFeasible_top_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp [Sstar]
        split_ifs with hrem hfl
        · rcases hrem with ⟨r, _, hr⟩
          have hr_lt : r.val + 1 < S.comps.length := by omega
          rcases S.hflag_resched r.val hr_lt with ⟨hfi, hrel_eq⟩
          have hidx_eq : compOf i = ⟨r.val + 1, hr_lt⟩ := Fin.ext hr.symm
          have hi_eq : i = ⟨(S.comps.get ⟨r.val + 1, hr_lt⟩).flagIdx, hfi⟩ := by
            apply Fin.ext; simpa [hidx_eq] using hfl
          have hprev_eq : (⟨(compOf i).val - 1, by omega⟩ : Fin S.comps.length) =
              ⟨r.val, by omega⟩ := Fin.ext (by simp [← hr])
          have hrel_i : (listInst S.jobs i).release =
              (S.comps.get ⟨(compOf i).val - 1, by omega⟩).hi - 1 + ε := by
            rw [hprev_eq]
            conv_lhs => rw [hi_eq]
            exact hrel_eq
          exact le_of_eq (by simpa only [List.get_eq_getElem] using hrel_i)
        · rcases hrem with ⟨r, _, hr⟩
          have hr_lt : (compOf i).val + 1 < S.comps.length := by omega
          have hoth : i.val ∈ (S.comps.get (compOf i)).otherIdxs :=
            (hcompOf_mem i).resolve_left hfl
          rcases S.hother_resched (compOf i).val hr_lt i.val hoth with ⟨_, h1, _⟩
          have h2 : (listInst S.jobs i).release ≤ (listInst S.jobs i).deadline - 1 := by
            have := (listInst S.jobs i).flexible; have := S.hvalid.1.proc_eq i; linarith
          exact le_min (by simpa using h1) h2
        · exact (A.feasible _ S.hvalid).release_le i
      · dsimp [Sstar]
        split_ifs with hrem hfl
        · rcases hrem with ⟨r, _, hr⟩
          have hr_lt : r.val + 1 < S.comps.length := by omega
          rcases S.hflag_resched r.val hr_lt with ⟨hfi, hrel_eq⟩
          have hidx_eq : compOf i = ⟨r.val + 1, hr_lt⟩ := Fin.ext hr.symm
          have hi_eq : i = ⟨(S.comps.get ⟨r.val + 1, hr_lt⟩).flagIdx, hfi⟩ := by
            apply Fin.ext; simpa [hidx_eq] using hfl
          have hprev_eq : (⟨(compOf i).val - 1, by omega⟩ : Fin S.comps.length) =
              ⟨r.val, by omega⟩ := Fin.ext (by simp [← hr])
          have hrel_i : (S.comps.get ⟨(compOf i).val - 1, by omega⟩).hi - 1 + ε =
              (listInst S.jobs i).release := by
            rw [hprev_eq]
            conv_rhs => rw [hi_eq]
            exact hrel_eq.symm
          simp only [List.get_eq_getElem] at hrel_i
          rw [hrel_i]
          exact (listInst S.jobs i).flexible
        · have hp := S.hvalid.1.proc_eq i
          have hm := min_le_right
            (S.comps.get ⟨(compOf i).val + 1, by rcases hrem with ⟨r, _, hr⟩; omega⟩).lo
            ((listInst S.jobs i).deadline - 1)
          simp only [List.get_eq_getElem] at hm
          linarith
        · exact (A.feasible _ S.hvalid).end_le_deadline i
    let keptFin : Finset (Fin S.comps.length) := Finset.univ.filter fun idx ↦ ¬ isRemoved idx
    have hSstar_cov :
        (⋃ i : Fin S.jobs.length, jobInterval (listInst S.jobs) Sstar i) ⊆
          (⋃ idx ∈ keptFin, Ico (S.comps.get idx).lo (S.comps.get idx).hi) ∪
          ((⋃ r ∈ S', Ico (S.comps.get ⟨r.val, by omega⟩).hi
              ((S.comps.get ⟨r.val, by omega⟩).hi + ε)) ∪
           (⋃ r ∈ S', Ico ((S.comps.get ⟨r.val + 2, by omega⟩).lo - ε / 2)
              (S.comps.get ⟨r.val + 2, by omega⟩).lo)) := by
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      by_cases hrem : isRemoved (compOf i)
      · rcases hrem with ⟨r, hrS', hreq⟩
        have hprev_kept : (⟨r.val, by omega⟩ : Fin S.comps.length) ∈ keptFin := by
          simp only [keptFin, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨r', hr'S', hr'eq⟩
          exact hS'_nonconsec r' hr'S' r hrS' (by omega)
        have hnext_kept : (⟨r.val + 2, by omega⟩ : Fin S.comps.length) ∈ keptFin := by
          simp only [keptFin, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨r', hr'S', hr'eq⟩
          exact hS'_nonconsec r hrS' r' hr'S' (by dsimp at hr'eq; omega)
        by_cases hfl : i.val = (S.comps.get (compOf i)).flagIdx
        · have hp := S.hvalid.1.proc_eq i
          have hprev_idx : (⟨(compOf i).val - 1, by omega⟩ : Fin S.comps.length) =
              ⟨r.val, by omega⟩ := Fin.ext (by simp [← hreq])
          rw [mem_jobInterval] at hi
          simp only [Sstar, show isRemoved (compOf i) from ⟨r, hrS', hreq⟩,
            hfl, ↓reduceDIte, ↓reduceIte, hprev_idx, hp] at hi
          have hlen_p := S.hcomp_len (S.comps.get ⟨r.val, by omega⟩) (List.get_mem _ _)
          by_cases hyh : y < (S.comps.get ⟨r.val, by omega⟩).hi
          · left
            refine Set.mem_iUnion₂.mpr ⟨⟨r.val, by omega⟩, hprev_kept, ?_, hyh⟩
            linarith
          · right; left
            refine Set.mem_iUnion₂.mpr ⟨r, hrS', le_of_not_gt hyh, by linarith⟩
        · have hp := S.hvalid.1.proc_eq i
          have hnext_idx : (⟨(compOf i).val + 1, by omega⟩ : Fin S.comps.length) =
              ⟨r.val + 2, by omega⟩ := Fin.ext (by simp [← hreq])
          have hoth : i.val ∈ (S.comps.get (compOf i)).otherIdxs :=
            (hcompOf_mem i).resolve_left hfl
          have hr_lt : (compOf i).val + 1 < S.comps.length := by omega
          rcases S.hother_resched (compOf i).val hr_lt i.val hoth with ⟨_, _, hddl_ge⟩
          rw [mem_jobInterval] at hi
          simp only [Sstar, show isRemoved (compOf i) from ⟨r, hrS', hreq⟩,
            hfl, ↓reduceDIte, ↓reduceIte, hp] at hi
          have hmin_ge : (S.comps.get ⟨r.val + 2, by omega⟩).lo - ε / 2 ≤
              min (S.comps.get ⟨(compOf i).val + 1, by omega⟩).lo
                ((listInst S.jobs i).deadline - 1) := by
            rw [hnext_idx]
            exact le_min (by linarith) (by
              have : (S.comps.get ⟨(compOf i).val + 1, hr_lt⟩).lo =
                  (S.comps.get ⟨r.val + 2, by omega⟩).lo := by rw [hnext_idx]
              linarith)
          have hmin_le : min (S.comps.get ⟨(compOf i).val + 1, by omega⟩).lo
              ((listInst S.jobs i).deadline - 1) ≤ (S.comps.get ⟨r.val + 2, by omega⟩).lo := by
            rw [hnext_idx]; exact min_le_left _ _
          have hlen_n := S.hcomp_len (S.comps.get ⟨r.val + 2, by omega⟩) (List.get_mem _ _)
          by_cases hyl : y < (S.comps.get ⟨r.val + 2, by omega⟩).lo
          · right; right
            exact Set.mem_iUnion₂.mpr ⟨r, hrS', le_trans hmin_ge hi.1, hyl⟩
          · left
            refine Set.mem_iUnion₂.mpr ⟨⟨r.val + 2, by omega⟩, hnext_kept, le_of_not_gt hyl, ?_⟩
            linarith
      · left
        have hkept : compOf i ∈ keptFin := by simp [keptFin, hrem]
        have hi' : y ∈ jobInterval (listInst S.jobs) (A.run _ S.hvalid) i := by
          rw [jobInterval_eq_Ico] at hi ⊢; simpa [Sstar, hrem] using hi
        rcases S.hjob_in_comp (compOf i) with ⟨⟨hf, hfs⟩, hos⟩
        refine Set.mem_iUnion₂.mpr ⟨compOf i, hkept, ?_⟩
        rcases hcompOf_mem i with hfl | hoth
        · have : i = ⟨(S.comps.get (compOf i)).flagIdx, hf⟩ := Fin.ext hfl
          rw [this] at hi'; exact hfs hi'
        · rcases hos i.val hoth with ⟨_, hjs⟩; exact hjs hi'
    have hSstar_busy : busyTime (listInst S.jobs) Sstar ≤
        xAll ⟨0, by omega⟩ + xAll ⟨k - 1, by omega⟩ +
        (∑ r ∈ Finset.univ \ S', xMid r) + 2 * ε * (k : ℝ) := by
      rw [busyTime_single_machine _ _ 0 (fun _ ↦ rfl)]
      have hv1 : volume (⋃ idx ∈ keptFin, Ico (S.comps.get idx).lo (S.comps.get idx).hi) ≠ ⊤ :=
        volume_biUnion_Ico_ne_top _ _ _
      have hv2 : volume (⋃ r ∈ S', Ico (S.comps.get ⟨r.val, by omega⟩).hi
          ((S.comps.get ⟨r.val, by omega⟩).hi + ε)) ≠ ⊤ := volume_biUnion_Ico_ne_top _ _ _
      have hv3 : volume (⋃ r ∈ S', Ico ((S.comps.get ⟨r.val + 2, by omega⟩).lo - ε / 2)
          (S.comps.get ⟨r.val + 2, by omega⟩).lo) ≠ ⊤ := volume_biUnion_Ico_ne_top _ _ _
      have hv23 : volume ((⋃ r ∈ S', Ico (S.comps.get ⟨r.val, by omega⟩).hi
          ((S.comps.get ⟨r.val, by omega⟩).hi + ε)) ∪
          (⋃ r ∈ S', Ico ((S.comps.get ⟨r.val + 2, by omega⟩).lo - ε / 2)
            (S.comps.get ⟨r.val + 2, by omega⟩).lo)) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv2, hv3⟩) (measure_union_le _ _)
      have hv_all := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv1, hv23⟩) (measure_union_le _ _)
      have hsp1 :
          span (⋃ idx ∈ keptFin, Ico (S.comps.get idx).lo (S.comps.get idx).hi) ≤
            xAll ⟨0, by omega⟩ + xAll ⟨k - 1, by omega⟩ + ∑ r ∈ Finset.univ \ S', xMid r := by
        calc span (⋃ idx ∈ keptFin, Ico (S.comps.get idx).lo (S.comps.get idx).hi)
            ≤ ∑ idx ∈ keptFin, span (Ico (S.comps.get idx).lo (S.comps.get idx).hi) :=
              span_biUnion_finset_le _ _ fun _ _ ↦ by
                rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
          _ = ∑ idx ∈ keptFin, ((S.comps.get idx).hi - (S.comps.get idx).lo) :=
              Finset.sum_congr rfl fun idx _ ↦
                span_Ico_of_le (by linarith [S.hcomp_len (S.comps.get idx) (List.get_mem _ _)])
          _ = xAll ⟨0, by omega⟩ + xAll ⟨k - 1, by omega⟩ + ∑ r ∈ Finset.univ \ S', xMid r := by
              have hkept_eq : keptFin =
                  insert ⟨0, by omega⟩ (insert ⟨k - 1, by omega⟩
                    ((Finset.univ \ S').image fun r : Fin mid ↦
                      (⟨r.val + 1, by omega⟩ : Fin S.comps.length))) := by
                ext idx
                simp only [keptFin, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, isRemoved]
                constructor
                · intro hnr
                  by_cases h0 : idx.val = 0
                  · left; exact Fin.ext h0
                  · by_cases hl : idx.val = k - 1
                    · right; left; exact Fin.ext hl
                    · right; right
                      have hidx_lt := idx.isLt
                      refine ⟨⟨idx.val - 1, by dsimp [mid]; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
                      intro hmem
                      exact hnr ⟨⟨idx.val - 1, by dsimp [mid]; omega⟩, hmem, by dsimp; omega⟩
                · rintro (h0 | hl | ⟨r, hr, hreq⟩)
                  · rintro ⟨r, _, hr⟩; have := congrArg Fin.val h0; dsimp at this; omega
                  · rintro ⟨r, _, hr⟩; have := congrArg Fin.val hl; dsimp at this; omega
                  · rintro ⟨r', hr', hr'eq⟩
                    have : r' = r := Fin.ext (by
                      have := congrArg Fin.val hreq; dsimp at this; omega)
                    subst this; exact hr hr'
              rw [hkept_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
              · simp only [xAll, xMid]; ring
              · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
              · intro hm
                rcases Finset.mem_image.mp hm with ⟨r, _, hr⟩
                have := congrArg Fin.val hr; dsimp at this; omega
              · intro hm
                simp only [Finset.mem_insert, Finset.mem_image] at hm
                rcases hm with h0 | ⟨r, _, hr⟩
                · have := congrArg Fin.val h0; dsimp at this; omega
                · have := congrArg Fin.val hr; dsimp at this; omega
      have hsp2 : span (⋃ r ∈ S', Ico (S.comps.get ⟨r.val, by omega⟩).hi
          ((S.comps.get ⟨r.val, by omega⟩).hi + ε)) ≤ (S'.card : ℝ) * ε := by
        calc _ ≤ ∑ r ∈ S', span (Ico (S.comps.get ⟨r.val, by omega⟩).hi
                ((S.comps.get ⟨r.val, by omega⟩).hi + ε)) :=
              span_biUnion_finset_le _ _ fun _ _ ↦ by
                rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
          _ = ∑ _r ∈ S', ε := Finset.sum_congr rfl fun _ _ ↦ by
              rw [span_Ico_of_le (by linarith)]; ring
          _ = (S'.card : ℝ) * ε := by simp
      have hsp3 : span (⋃ r ∈ S', Ico ((S.comps.get ⟨r.val + 2, by omega⟩).lo - ε / 2)
          (S.comps.get ⟨r.val + 2, by omega⟩).lo) ≤ (S'.card : ℝ) * (ε / 2) := by
        calc _ ≤ ∑ r ∈ S', span (Ico ((S.comps.get ⟨r.val + 2, by omega⟩).lo - ε / 2)
                (S.comps.get ⟨r.val + 2, by omega⟩).lo) :=
              span_biUnion_finset_le _ _ fun _ _ ↦ by
                rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
          _ = ∑ _r ∈ S', (ε / 2) := Finset.sum_congr rfl fun _ _ ↦ by
              rw [span_Ico_of_le (by linarith)]; ring
          _ = (S'.card : ℝ) * (ε / 2) := by simp
      have hcard_le : (S'.card : ℝ) ≤ (k : ℝ) := by
        have h1 : S'.card ≤ mid := by simpa using Finset.card_le_univ S'
        have h2 : S'.card ≤ k := by omega
        exact_mod_cast h2
      have hsp23 : (S'.card : ℝ) * ε + (S'.card : ℝ) * (ε / 2) ≤ 2 * ε * (k : ℝ) := by nlinarith
      calc span (⋃ i : Fin S.jobs.length, jobInterval (listInst S.jobs) Sstar i)
          ≤ span _ := span_mono_of_ne_top hSstar_cov hv_all
        _ ≤ _ := span_union_le hv1 hv23
        _ ≤ _ := by linarith [span_union_le hv2 hv3, hsp1, hsp2, hsp3, hsp23]
    have hcomp_sum :
        (∑ r ∈ Finset.univ \ S', xMid r) + (∑ r ∈ S', xMid r) = ∑ r : Fin mid, xMid r :=
      Finset.sum_sdiff (Finset.subset_univ S')
    have hrem_le : (∑ r ∈ Finset.univ \ S', xMid r) ≤ (1 / 2 : ℝ) * ∑ r : Fin mid, xMid r := by
      linarith
    have hALG_ge_k : (k : ℝ) ≤ ∑ r : Fin k, xAll r := by
      calc (k : ℝ) = ∑ _r : Fin k, (1 : ℝ) := by simp
        _ ≤ ∑ r : Fin k, xAll r := Finset.sum_le_sum fun r _ ↦ hxAll_ge1 r
    have h2OPT : 2 * busyTime (listInst S.jobs) Sstar < (∑ r : Fin k, xAll r) + 9 := by
      linarith [hSstar_busy, hsum_split, hx0_le7, hxk_eq1, hrem_le, h4εk]
    have hbound := hcomp.bound (listInst S.jobs) S.hvalid Sstar hSstar_feas
    have hcontra :
        c * busyTime (listInst S.jobs) Sstar < busyTime (listInst S.jobs) (A.run _ S.hvalid) := by
      have h1 : c * busyTime (listInst S.jobs) Sstar =
          (c / 2) * (2 * busyTime (listInst S.jobs) Sstar) := by ring
      rw [h1]
      have h2 : (c / 2) * (2 * busyTime (listInst S.jobs) Sstar) <
          (c / 2) * ((∑ r : Fin k, xAll r) + 9) :=
        mul_lt_mul_of_pos_left h2OPT (by linarith)
      have h3 : (c / 2) * ((∑ r : Fin k, xAll r) + 9) < ∑ r : Fin k, xAll r := by
        nlinarith [hk_big, hALG_ge_k]
      linarith [hALG_ge_sum]
    linarith

/-- Corollary (`col:unbounded_agreeable_lb`, `main.tex:257-259`):
No online algorithm has competitive ratio less than `2` for busy time scheduling with
unbounded parallelism, uniform processing time `p > 0`, and strictly agreeable deadlines. -/
public theorem unbounded_agreeable_lower_bound {p : ℝ} (hp : 0 < p)
    (A : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform p J ∧ IsStrictlyAgreeable J))
    {c : ℝ} (hc : c < 2) : ¬ A.IsCompetitive c := by
  have hinv : 0 < p⁻¹ := inv_pos.mpr hp
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hdom_scale : ∀ {n : ℕ} (J : JobInstance n),
      (IsUniform 1 J ∧ IsStrictlyAgreeable J) →
      (IsUniform p (scaleInstance hp J) ∧ IsStrictlyAgreeable (scaleInstance hp J)) := by
    intro n J ⟨hu, ha⟩
    refine ⟨isUniform_iff.mpr fun j ↦ ?_, isStrictlyAgreeable_iff.mpr fun i j ↦ ?_⟩
    · rw [scaleInstance_apply, scaleJob_proc, hu.proc_eq j, mul_one]
    · simp only [scaleInstance_apply, scaleJob_release, scaleJob_deadline]
      rw [mul_le_mul_iff_right₀ hp, mul_le_mul_iff_right₀ hp]
      exact ha.le_iff i j
  let A1 : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform 1 J ∧ IsStrictlyAgreeable J) :=
    { run := fun J hJ ↦ scaleSchedule p⁻¹ (A.run (scaleInstance hp J) (hdom_scale J hJ))
      feasible := fun J hJ ↦ by
        have hfeas := A.feasible (scaleInstance hp J) (hdom_scale J hJ)
        have hfeas' :=
          (isFeasible_scale_iff hinv (scaleInstance hp J) (A.run _ (hdom_scale J hJ))).mpr hfeas
        rwa [scaleInstance_inv hp J] at hfeas'
      causal := fun h J₁ J₂ hJ₁ hJ₂ t hpref hnew i ↦ by
        have hct := A.causal h (scaleInstance hp J₁) (scaleInstance hp J₂)
          (hdom_scale J₁ hJ₁) (hdom_scale J₂ hJ₂) (p * t)
          (fun k ↦ by rw [scaleInstance_apply, scaleInstance_apply, hpref k])
          (fun j hj ↦ by
            rw [scaleInstance_apply, scaleJob_release, add_zero]
            have := hnew j hj; rw [add_zero] at this
            exact mul_lt_mul_of_pos_left this hp)
          i
        simp only [scaleSchedule_start, scaleSchedule_machine]
        have hle_iff : ∀ u : ℝ, p⁻¹ * u ≤ t ↔ u ≤ p * t := fun u ↦ by
          constructor
          · intro h1
            simpa [mul_inv_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
          · intro h1
            simpa [inv_mul_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hinv)
        rw [hle_iff, hle_iff]
        refine ⟨hct.1, fun h1 ↦ ?_⟩
        rcases hct.2 h1 with ⟨hs, hm⟩
        exact ⟨by rw [hs], hm⟩ }
  intro hcomp
  apply unbounded_agreeable_lower_bound_unit A1 hc
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ S hS
  have hS_sc : IsFeasible ⊤ (scaleInstance hp J) (scaleSchedule p S) :=
    (isFeasible_scale_iff hp J S).mpr hS
  have hbound := hcomp.bound (scaleInstance hp J) (hdom_scale J hJ) (scaleSchedule p S) hS_sc
  have hbt1 : busyTime J (A1.run J hJ) =
      p⁻¹ * busyTime (scaleInstance hp J) (A.run (scaleInstance hp J) (hdom_scale J hJ)) := by
    have h := busyTime_scale hinv (scaleInstance hp J) (A.run _ (hdom_scale J hJ))
    rwa [scaleInstance_inv hp J] at h
  have hbt2 : busyTime (scaleInstance hp J) (scaleSchedule p S) = p * busyTime J S :=
    busyTime_scale hp J S
  rw [hbt1]
  rw [hbt2] at hbound
  have := mul_le_mul_of_nonneg_left hbound (le_of_lt hinv)
  simpa [mul_left_comm, inv_mul_cancel_left₀ hp0] using this

/-- Theorem (`thm:unbounded_uniform_lb`, `main.tex:186-188`):
No online algorithm has competitive ratio less than `2` for busy time scheduling with
unbounded parallelism and uniform processing time `p > 0`. -/
public theorem unbounded_uniform_lower_bound {p : ℝ} (hp : 0 < p)
    (A : OnlineAlgorithm ⊤ 0 (IsUniform p)) {c : ℝ} (hc : c < 2) :
    ¬ A.IsCompetitive c := by
  let A' : OnlineAlgorithm ⊤ 0 (fun J ↦ IsUniform p J ∧ IsStrictlyAgreeable J) :=
    { run := fun J hJ ↦ A.run J hJ.1
      feasible := fun J hJ ↦ A.feasible J hJ.1
      causal := fun h J₁ J₂ hJ₁ hJ₂ t hpref hnew i ↦
        A.causal h J₁ J₂ hJ₁.1 hJ₂.1 t hpref hnew i }
  intro hcomp
  exact unbounded_agreeable_lower_bound hp A' hc
    (OnlineAlgorithm.isCompetitive_iff _ _ |>.mpr fun J hJ S hS ↦ hcomp.bound J hJ.1 S hS)

end Papers.arxiv_2405_08595
