module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.PoBoundaryDefs
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(m³)` Benkert et al. Dynamic Program for `po`-Boundary Labeling

Self-contained, standard-axiom Lean 4 formalization of the `O(m³)` bottom-up interval dynamic
program of Benkert, Haverkort, Kroll, and Nöllenburg [5] for one-sided `po`-Boundary Labeling
with an arbitrary badness function `bad : Fin m → Fin m → WithTop ℝ` (`paper.md:169, 180`).

## Main definitions

* `Papers.arxiv_2403_19052.solvePoBoundaryLabeling`: `O(m³)` `TimeM ℕ` dynamic program computing
  an optimal crossing-free `po`-labeling (`PoTree m`) and its exact minimum badness.

## Main results

* `Papers.arxiv_2403_19052.solvePoBoundaryLabeling_time_le`: exact `O(m³)` time bound
  (`≤ 4 * m³ + 6 * m²`).
* `Papers.arxiv_2403_19052.solvePoBoundaryLabeling_correct`: exact soundness, witness
  reconstruction, and global optimality over all crossing-free bijections.
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Algorithms.Lean

/-! ### Rightmost-Feature Strip Invariant -/

/-- Features sorted in descending order of `featX` (rightmost first). -/
private noncomputable def featsByXDesc {m : ℕ} (P : PoInstance m) : List (Fin m) := by
  classical
  exact (List.finRange m).insertionSort fun i j => P.featX j ≤ P.featX i

/-- Features sorted in ascending order of `featY` (bottom to top). -/
private noncomputable def featsByYAsc {m : ℕ} (P : PoInstance m) : List (Fin m) := by
  classical
  exact (List.finRange m).insertionSort fun i j => P.featY i ≤ P.featY j

/-- The up to `b - a` rightmost features of `P` inside the open vertical strip `(a, b)`. -/
private noncomputable def activeRightmostList {m : ℕ} (P : PoInstance m) (a b : ℕ) :
    List (Fin m) := by
  classical
  exact ((featsByXDesc P).filter fun i => decide (inPoStrip P a b i)).take (b - a)

private lemma featsByXDesc_perm {m : ℕ} (P : PoInstance m) :
    (featsByXDesc P).Perm (List.finRange m) := by
  unfold featsByXDesc
  exact List.perm_insertionSort _ _

private lemma featsByXDesc_nodup {m : ℕ} (P : PoInstance m) : (featsByXDesc P).Nodup :=
  (featsByXDesc_perm P).nodup_iff.mpr (List.nodup_finRange m)

private lemma featsByXDesc_mem {m : ℕ} (P : PoInstance m) (i : Fin m) : i ∈ featsByXDesc P :=
  (featsByXDesc_perm P).mem_iff.mpr (List.mem_finRange i)

private lemma featsByXDesc_sorted {m : ℕ} (P : PoInstance m) :
    (featsByXDesc P).Pairwise (fun i j => P.featX j ≤ P.featX i) := by
  classical
  unfold featsByXDesc
  let r : Fin m → Fin m → Prop := fun i j => P.featX j ≤ P.featX i
  have : Std.Total r := ⟨fun i j => le_total (P.featX j) (P.featX i)⟩
  have : IsTrans (Fin m) r := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  exact List.pairwise_insertionSort r _

private lemma featsByYAsc_perm {m : ℕ} (P : PoInstance m) :
    (featsByYAsc P).Perm (List.finRange m) := by
  unfold featsByYAsc
  exact List.perm_insertionSort _ _

private lemma featsByYAsc_nodup {m : ℕ} (P : PoInstance m) : (featsByYAsc P).Nodup :=
  (featsByYAsc_perm P).nodup_iff.mpr (List.nodup_finRange m)

private lemma featsByYAsc_mem {m : ℕ} (P : PoInstance m) (i : Fin m) : i ∈ featsByYAsc P :=
  (featsByYAsc_perm P).mem_iff.mpr (List.mem_finRange i)

private lemma featsByYAsc_sorted {m : ℕ} (P : PoInstance m) :
    (featsByYAsc P).Pairwise (fun i j => P.featY i ≤ P.featY j) := by
  classical
  unfold featsByYAsc
  let r : Fin m → Fin m → Prop := fun i j => P.featY i ≤ P.featY j
  have : Std.Total r := ⟨fun i j => le_total (P.featY i) (P.featY j)⟩
  have : IsTrans (Fin m) r := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  exact List.pairwise_insertionSort r _

private lemma activeRightmostList_props {m : ℕ} (P : PoInstance m) (a b : ℕ) :
    let act := activeRightmostList P a b
    act.Nodup ∧
    act.Pairwise (fun i j => P.featX j ≤ P.featX i) ∧
    (∀ i ∈ act, inPoStrip P a b i) ∧
    (∀ i ∈ act, ∀ j : Fin m, inPoStrip P a b j → j ∉ act → P.featX j < P.featX i) := by
  classical
  intro act
  set filt := (featsByXDesc P).filter fun i => decide (inPoStrip P a b i)
  have hfilt_nd : filt.Nodup := (featsByXDesc_nodup P).filter _
  have hfilt_pw : filt.Pairwise (fun i j => P.featX j ≤ P.featX i) :=
    (featsByXDesc_sorted P).filter _
  have hfilt_mem : ∀ i, i ∈ filt ↔ inPoStrip P a b i := by
    intro i; simp [filt, featsByXDesc_mem P i]
  have hact_eq : act = filt.take (b - a) := rfl
  have hact_nd : act.Nodup := by rw [hact_eq]; exact hfilt_nd.take
  have hact_pw : act.Pairwise (fun i j => P.featX j ≤ P.featX i) := by
    rw [hact_eq]; exact hfilt_pw.take
  have hact_strip : ∀ i ∈ act, inPoStrip P a b i := fun i hi =>
    (hfilt_mem i).mp (List.mem_of_mem_take hi)
  have hsplit : act ++ filt.drop (b - a) = filt := List.take_append_drop (b - a) filt
  have hact_gt : ∀ i ∈ act, ∀ j : Fin m, inPoStrip P a b j → j ∉ act →
      P.featX j < P.featX i := by
    intro i hi j hj_strip hj_not
    have hj_filt : j ∈ filt := (hfilt_mem j).mpr hj_strip
    rw [← hsplit, List.mem_append] at hj_filt
    have hj_drop : j ∈ filt.drop (b - a) := hj_filt.resolve_left hj_not
    have hpw_app := List.pairwise_append.mp (hsplit.symm ▸ hfilt_pw)
    have hle : P.featX j ≤ P.featX i := hpw_app.2.2 i hi j hj_drop
    have hne : j ≠ i := fun h => hj_not (h ▸ hi)
    exact lt_of_le_of_ne hle (P.featX_inj.ne hne)
  exact ⟨hact_nd, hact_pw, hact_strip, hact_gt⟩

private lemma finset_eq_activeRightmost {m : ℕ} (P : PoInstance m) (a b : ℕ)
    (S : Finset (Fin m)) (hcard : S.card = b - a)
    (hstrip : ∀ i ∈ S, inPoStrip P a b i)
    (hdom : ∀ i ∈ S, ∀ j : Fin m, inPoStrip P a b j → j ∉ S → P.featX j < P.featX i) :
    (activeRightmostList P a b).length = b - a ∧
    ∀ i : Fin m, i ∈ S ↔ i ∈ activeRightmostList P a b := by
  classical
  set act := activeRightmostList P a b
  obtain ⟨hnd, _, hact_strip, hact_gt⟩ := activeRightmostList_props P a b
  set filt := (featsByXDesc P).filter fun i => decide (inPoStrip P a b i)
  have hS_sub_filt : S ⊆ filt.toFinset := by
    intro i hi; simp [filt, featsByXDesc_mem P i, hstrip i hi]
  have hlen_filt : b - a ≤ filt.length := by
    have h1 := Finset.card_le_card hS_sub_filt
    rw [hcard] at h1
    exact h1.trans (List.toFinset_card_le filt)
  have hact_len : act.length = b - a := by
    change (filt.take (b - a)).length = b - a
    rw [List.length_take, Nat.min_eq_left hlen_filt]
  have hcard_eq : act.toFinset.card = S.card := by
    rw [List.toFinset_card_of_nodup hnd, hact_len, hcard]
  have hsub : S ⊆ act.toFinset := by
    intro i hi
    rw [List.mem_toFinset]
    by_contra hi_not
    have hex : ∃ j ∈ act.toFinset, j ∉ S := by
      by_contra hall; push Not at hall
      have hsub' : act.toFinset ⊆ S := fun j hj => hall j hj
      have heq := Finset.eq_of_subset_of_card_le hsub' hcard_eq.ge
      exact hi_not (List.mem_toFinset.mp (heq ▸ hi))
    rcases hex with ⟨j, hj_act, hj_notS⟩
    rw [List.mem_toFinset] at hj_act
    have h1 : P.featX i < P.featX j := hact_gt j hj_act i (hstrip i hi) hi_not
    have h2 : P.featX j < P.featX i := hdom i hi j (hact_strip j hj_act) hj_notS
    linarith
  have heq : S = act.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_eq.le
  refine ⟨hact_len, fun i => ?_⟩
  rw [heq, List.mem_toFinset]

private lemma getLast_activeRightmost_min {m : ℕ} (P : PoInstance m) (a b : ℕ)
    (hne : activeRightmostList P a b ≠ []) :
    let pStar := (activeRightmostList P a b).getLast hne
    pStar ∈ activeRightmostList P a b ∧
    ∀ i ∈ activeRightmostList P a b, i ≠ pStar → P.featX pStar < P.featX i := by
  intro pStar
  obtain ⟨_, hpw, _, _⟩ := activeRightmostList_props P a b
  have hmem : pStar ∈ activeRightmostList P a b := List.getLast_mem hne
  refine ⟨hmem, fun i hi hne_i => ?_⟩
  have hsplit : (activeRightmostList P a b).dropLast ++ [pStar] = activeRightmostList P a b :=
    List.dropLast_append_getLast hne
  have hi_app : i ∈ (activeRightmostList P a b).dropLast ++ [pStar] := hsplit.symm ▸ hi
  rw [List.mem_append, List.mem_singleton] at hi_app
  have hi_dl : i ∈ (activeRightmostList P a b).dropLast := hi_app.resolve_right hne_i
  have hpw_app := List.pairwise_append.mp (hsplit.symm ▸ hpw)
  have hle : P.featX pStar ≤ P.featX i := hpw_app.2.2 i hi_dl pStar (List.mem_singleton_self _)
  exact lt_of_le_of_ne hle (P.featX_inj.ne hne_i.symm)

/-! ### `O(m)` Two-Pointer Split Sweep & `O(m³)` Bottom-Up Interval DP in `TimeM ℕ` -/

private noncomputable def bestPoEntry {m : ℕ} (a b : Option (PoTree m × ℝ)) :
    Option (PoTree m × ℝ) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some (tx, cx), some (ty, cy) => if cx ≤ cy then some (tx, cx) else some (ty, cy)

private noncomputable def combinePoSplit {m : ℕ} (P : PoInstance m)
    (pStar k : Fin m) (left right : Option (PoTree m × ℝ)) : Option (PoTree m × ℝ) :=
  match P.bad pStar k, left, right with
  | (w : ℝ), some (tL, cL), some (tR, cR) => some (PoTree.node pStar k tL tR, w + cL + cR)
  | _, _, _ => none

private noncomputable def peelBelow {m : ℕ} (P : PoInstance m) (yBound : ℝ) :
    List (Fin m) → ℕ → TimeM ℕ (List (Fin m) × ℕ)
  | [], cnt => pure ([], cnt)
  | q :: rest, cnt =>
    if P.featY q < yBound then do
      TimeM.tick 1
      peelBelow P yBound rest (cnt + 1)
    else
      pure (q :: rest, cnt)

private lemma peelBelow_spec {m : ℕ} (P : PoInstance m) (yBound : ℝ)
    (rem : List (Fin m)) (cnt : ℕ) :
    let res := peelBelow P yBound rem cnt
    res.time + res.ret.1.length = rem.length ∧
    res.ret.2 = cnt + (rem.length - res.ret.1.length) ∧
    (∃ pref : List (Fin m), pref ++ res.ret.1 = rem ∧
      pref.length = rem.length - res.ret.1.length ∧
      (∀ q ∈ pref, P.featY q < yBound) ∧
      (∀ h t, res.ret.1 = h :: t → yBound ≤ P.featY h)) := by
  induction rem generalizing cnt with
  | nil =>
    refine ⟨by simp [peelBelow, TimeM.time_pure, TimeM.ret_pure],
      by simp [peelBelow, TimeM.ret_pure], [], by simp [peelBelow, TimeM.ret_pure],
      by simp [peelBelow, TimeM.ret_pure], fun _ h => by simp at h,
      fun _ _ h => by simp [peelBelow, TimeM.ret_pure] at h⟩
  | cons q rest ih =>
    unfold peelBelow
    split_ifs with hlt
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
      obtain ⟨htime, hcnt, pref, hcat, hplen, hpref, hhd⟩ := ih (cnt + 1)
      have hlen_le : (peelBelow P yBound rest (cnt + 1)).ret.1.length ≤ rest.length := by omega
      refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
        q :: pref, by simp [hcat], by simp only [List.length_cons]; omega, ?_, hhd⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact hpref x hx'
    · simp only [TimeM.time_pure, TimeM.ret_pure, zero_add, tsub_self, add_zero]
      refine ⟨trivial, trivial, [], rfl, rfl, fun _ h => by simp at h, fun h t heq => ?_⟩
      cases heq
      exact not_lt.mp hlt

private noncomputable def headHitsPort {m : ℕ} (P : PoInstance m) (k : Fin m) :
    List (Fin m) → Bool
  | [] => false
  | h :: _ => decide (P.featY h = P.portY k)

private noncomputable def sweepPoSplits {m : ℕ} (P : PoInstance m) (a b : ℕ) (pStar : Fin m)
    (dp : ℕ → ℕ → Option (PoTree m × ℝ)) :
    List (Fin m) → List (Fin m) → ℕ → Option (PoTree m × ℝ) → TimeM ℕ (Option (PoTree m × ℝ))
  | [], _, _, best => pure best
  | k :: ks, rem, below, best => do
    TimeM.tick 1
    let (rem', below') ← peelBelow P (P.portY k) rem below
    let hitsPort : Bool := headHitsPort P k rem'
    let cand : Option (PoTree m × ℝ) :=
      if below' = k.val - a ∧ hitsPort = false then
        combinePoSplit P pStar k (dp a k.val) (dp (k.val + 1) b)
      else none
    sweepPoSplits P a b pStar dp ks rem' below' (bestPoEntry best cand)

private lemma sweepPoSplits_time_le {m : ℕ} (P : PoInstance m) (a b : ℕ) (pStar : Fin m)
    (dp : ℕ → ℕ → Option (PoTree m × ℝ))
    (ks rem : List (Fin m)) (below : ℕ) (best : Option (PoTree m × ℝ)) :
    (sweepPoSplits P a b pStar dp ks rem below best).time ≤ ks.length + rem.length := by
  induction ks generalizing rem below best with
  | nil => simp [sweepPoSplits, TimeM.time_pure]
  | cons k ks ih =>
    unfold sweepPoSplits
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hpeel := (peelBelow_spec P (P.portY k) rem below).1
    have hrec := ih (peelBelow P (P.portY k) rem below).ret.1
      (peelBelow P (P.portY k) rem below).ret.2
      (bestPoEntry best (if (peelBelow P (P.portY k) rem below).ret.2 = k.val - a ∧
        headHitsPort P k (peelBelow P (P.portY k) rem below).ret.1 = false then
        combinePoSplit P pStar k (dp a k.val) (dp (k.val + 1) b) else none))
    omega

private lemma bestPoEntry_spec {m : ℕ} (Q : PoTree m → ℝ → Prop)
    {x y : Option (PoTree m × ℝ)}
    (hx : ∀ t c, x = some (t, c) → Q t c)
    (hy : ∀ t c, y = some (t, c) → Q t c) :
    (∀ t c, bestPoEntry x y = some (t, c) → Q t c) ∧
    (bestPoEntry x y = none ↔ x = none ∧ y = none) ∧
    (∀ t c, bestPoEntry x y = some (t, c) →
      (∀ tx cx, x = some (tx, cx) → c ≤ cx) ∧
      (∀ ty cy, y = some (ty, cy) → c ≤ cy)) := by
  cases x with
  | none =>
    cases y with
    | none => simp [bestPoEntry]
    | some p =>
      rcases p with ⟨ty, cy⟩
      refine ⟨fun t c h => by simp only [bestPoEntry] at h; cases h; exact hy ty cy rfl,
        by simp [bestPoEntry], ?_⟩
      intro t c h
      simp only [bestPoEntry] at h; cases h
      constructor
      · intro _ _ h1; cases h1
      · intro _ _ h2; cases h2; exact le_rfl
  | some p =>
    rcases p with ⟨tx, cx⟩
    cases y with
    | none =>
      refine ⟨fun t c h => by simp only [bestPoEntry] at h; cases h; exact hx tx cx rfl,
        by simp [bestPoEntry], ?_⟩
      intro t c h
      simp only [bestPoEntry] at h; cases h
      constructor
      · intro _ _ h1; cases h1; exact le_rfl
      · intro _ _ h2; cases h2
    | some q =>
      rcases q with ⟨ty, cy⟩
      dsimp only [bestPoEntry]
      split_ifs with hle
      · refine ⟨fun t c h => by cases h; exact hx tx cx rfl, by simp, fun t c h => ?_⟩
        cases h
        constructor
        · intro _ _ h1; cases h1; exact le_rfl
        · intro _ _ h2; cases h2; exact hle
      · refine ⟨fun t c h => by cases h; exact hy ty cy rfl, by simp, fun t c h => ?_⟩
        cases h
        constructor
        · intro _ _ h1; cases h1; exact (not_le.mp hle).le
        · intro _ _ h2; cases h2; exact le_rfl

private lemma sweepPoSplits_spec {m : ℕ} (P : PoInstance m) (a b : ℕ) (pStar : Fin m)
    (dp : ℕ → ℕ → Option (PoTree m × ℝ))
    (Q : PoTree m → ℝ → Prop)
    (ks : List (Fin m)) (hks_sorted : ks.Pairwise (· < ·))
    (remAll : List (Fin m)) (hrem_sorted : remAll.Pairwise (fun i j => P.featY i ≤ P.featY j))
    (pref rem : List (Fin m)) (hcat : pref ++ rem = remAll)
    (hpref_lt : ∀ k ∈ ks, ∀ q ∈ pref, P.featY q < P.portY k)
    (best : Option (PoTree m × ℝ))
    (hbest_Q : ∀ t c, best = some (t, c) → Q t c)
    (hcand_Q : ∀ k ∈ ks,
      (remAll.filter fun q => decide (P.featY q < P.portY k)).length = k.val - a →
      (∀ q ∈ remAll, P.featY q ≠ P.portY k) →
      ∀ t c, combinePoSplit P pStar k (dp a k.val) (dp (k.val + 1) b) = some (t, c) → Q t c) :
    let res := (sweepPoSplits P a b pStar dp ks rem pref.length best).ret
    (∀ t c, res = some (t, c) → Q t c) ∧
    (∀ t c, res = some (t, c) → ∀ tb cb, best = some (tb, cb) → c ≤ cb) ∧
    (∀ k ∈ ks,
      (remAll.filter fun q => decide (P.featY q < P.portY k)).length = k.val - a →
      (∀ q ∈ remAll, P.featY q ≠ P.portY k) →
      ∀ tk ck, combinePoSplit P pStar k (dp a k.val) (dp (k.val + 1) b) = some (tk, ck) →
        ∃ t c, res = some (t, c) ∧ c ≤ ck) := by
  classical
  induction ks generalizing pref rem best with
  | nil =>
    simp only [sweepPoSplits, TimeM.ret_pure, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    exact ⟨hbest_Q, fun t c h tb cb h2 => by rw [h] at h2; cases h2; exact le_rfl⟩
  | cons k ks ih =>
    unfold sweepPoSplits
    simp only [TimeM.ret_bind]
    have hks_tail : ks.Pairwise (· < ·) := (List.pairwise_cons.mp hks_sorted).2
    have hk_lt_all : ∀ k' ∈ ks, k < k' := (List.pairwise_cons.mp hks_sorted).1
    obtain ⟨_, hbelow', prefStep, hstep_cat, hstep_len, hstep_lt, hstep_hd⟩ :=
      peelBelow_spec P (P.portY k) rem pref.length
    set rem' := (peelBelow P (P.portY k) rem pref.length).ret.1
    set below' := (peelBelow P (P.portY k) rem pref.length).ret.2
    set pref' := pref ++ prefStep
    have hcat' : pref' ++ rem' = remAll := by
      simp only [pref', List.append_assoc, hstep_cat, hcat]
    have hbelow'_eq : below' = pref'.length := by
      simp only [pref', List.length_append, hbelow', hstep_len]
    have hpref'_lt_k : ∀ q ∈ pref', P.featY q < P.portY k := by
      intro q hq
      rw [List.mem_append] at hq
      rcases hq with hq1 | hq2
      · exact hpref_lt k (List.mem_cons_self ..) q hq1
      · exact hstep_lt q hq2
    have hrem'_ge_k : ∀ q ∈ rem', P.portY k ≤ P.featY q := by
      rcases hrem' : rem' with _ | ⟨h, t⟩
      · intro _ h; simp at h
      · intro q hq
        have hh : P.portY k ≤ P.featY h := hstep_hd h t hrem'
        rcases List.mem_cons.mp hq with rfl | hqt
        · exact hh
        · have hpw_rem' : (h :: t).Pairwise (fun i j => P.featY i ≤ P.featY j) := by
            have := (List.pairwise_append.mp (hcat'.symm ▸ hrem_sorted)).2.1
            rwa [hrem'] at this
          exact hh.trans ((List.pairwise_cons.mp hpw_rem').1 q hqt)
    have hfilt_eq : (remAll.filter fun q => decide (P.featY q < P.portY k)) = pref' := by
      rw [← hcat', List.filter_append]
      have h1 : (pref'.filter fun q => decide (P.featY q < P.portY k)) = pref' :=
        List.filter_eq_self.mpr fun q hq => decide_eq_true (hpref'_lt_k q hq)
      have h2 : (rem'.filter fun q => decide (P.featY q < P.portY k)) = [] :=
        List.filter_eq_nil_iff.mpr fun q hq => by
          simp [not_lt.mpr (hrem'_ge_k q hq)]
      rw [h1, h2, List.append_nil]
    have hno_eq_iff_aux : ∀ (r : List (Fin m)),
        pref' ++ r = remAll →
        (∀ h t, r = h :: t → P.portY k ≤ P.featY h) →
        (headHitsPort P k r = false ↔
          ∀ q ∈ remAll, P.featY q ≠ P.portY k) := by
      intro r hr_cat hr_hd
      cases r with
      | nil =>
        simp only [headHitsPort, true_iff]
        intro q hq
        rw [← hr_cat, List.append_nil] at hq
        exact (hpref'_lt_k q hq).ne
      | cons h t =>
        simp only [headHitsPort, decide_eq_false_iff_not]
        constructor
        · intro hne q hq heq
          rw [← hr_cat, List.mem_append] at hq
          rcases hq with hqp | hqr
          · linarith [hpref'_lt_k q hqp]
          · rcases List.mem_cons.mp hqr with rfl | hqt
            · exact hne heq
            · have hpw_rem' : (h :: t).Pairwise (fun i j => P.featY i ≤ P.featY j) :=
                (List.pairwise_append.mp (hr_cat.symm ▸ hrem_sorted)).2.1
              have hle : P.featY h ≤ P.featY q := (List.pairwise_cons.mp hpw_rem').1 q hqt
              have hge : P.portY k ≤ P.featY h := hr_hd h t rfl
              exact hne (le_antisymm (by linarith) hge)
        · intro hall
          exact hall h (hr_cat ▸ List.mem_append_right pref' (List.mem_cons_self ..))
    have hno_eq_iff : headHitsPort P k rem' = false ↔ ∀ q ∈ remAll, P.featY q ≠ P.portY k :=
      hno_eq_iff_aux rem' hcat' hstep_hd
    set hitsPort := headHitsPort P k rem'
    set cand := if below' = k.val - a ∧ hitsPort = false then
        combinePoSplit P pStar k (dp a k.val) (dp (k.val + 1) b)
      else none
    have hcand_this : ∀ t c, cand = some (t, c) → Q t c := by
      intro t c h
      simp only [cand] at h
      split_ifs at h with hc
      rw [hbelow'_eq, ← hfilt_eq] at hc
      exact hcand_Q k (List.mem_cons_self ..) hc.1 (hno_eq_iff.mp hc.2) t c h
    have hnb := bestPoEntry_spec Q hbest_Q hcand_this
    have hpref'_lt_tail : ∀ k' ∈ ks, ∀ q ∈ pref', P.featY q < P.portY k' :=
      fun k' hk' q hq => (hpref'_lt_k q hq).trans (P.portY_strictMono (hk_lt_all k' hk'))
    have hrec := ih hks_tail pref' rem' hcat' hpref'_lt_tail (bestPoEntry best cand) hnb.1
      (fun k' hk' => hcand_Q k' (List.mem_cons_of_mem _ hk'))
    rw [hbelow'_eq]
    refine ⟨hrec.1, fun t c hres tb cb htb => ?_, fun k' hk' hlen hno tk ck hcomb => ?_⟩
    · have hnb_ne : bestPoEntry best cand ≠ none := by
        intro hnone
        have := hnb.2.1.mp hnone
        rw [htb] at this; cases this.1
      rcases Option.ne_none_iff_exists'.mp hnb_ne with ⟨⟨t', c'⟩, hnb_eq⟩
      exact (hrec.2.1 t c hres t' c' hnb_eq).trans ((hnb.2.2 t' c' hnb_eq).1 tb cb htb)
    · rcases List.mem_cons.mp hk' with hk_eq | hk'_tail
      · subst hk_eq
        have hc_cond : below' = k'.val - a ∧ hitsPort = false :=
          ⟨by rw [hbelow'_eq, ← hfilt_eq]; exact hlen, hno_eq_iff.mpr hno⟩
        have hcand_eq : cand = some (tk, ck) := by
          dsimp only [cand]
          simp only [hc_cond.1, hc_cond.2, and_self, ↓reduceIte]
          exact hcomb
        have hnb_ne : bestPoEntry best cand ≠ none := by
          intro hnone
          have := hnb.2.1.mp hnone
          rw [hcand_eq] at this; cases this.2
        rcases Option.ne_none_iff_exists'.mp hnb_ne with ⟨⟨t', c'⟩, hnb_eq⟩
        have hres_ne :
            (sweepPoSplits P a b pStar dp ks rem' pref'.length (bestPoEntry best cand)).ret ≠
              none := by
          have hne_rec : ∀ (ks' : List (Fin m)) (rm : List (Fin m)) (bl : ℕ)
              (bst : Option (PoTree m × ℝ)), bst ≠ none →
              (sweepPoSplits P a b pStar dp ks' rm bl bst).ret ≠ none := by
            intro ks'
            induction ks' with
            | nil => intro _ _ bst h; simpa [sweepPoSplits, TimeM.ret_pure] using h
            | cons _ _ ih' =>
              intro rm bl bst hbst
              unfold sweepPoSplits; simp only [TimeM.ret_bind]
              apply ih'
              intro hnone
              have := (bestPoEntry_spec (fun _ _ => True) (fun _ _ _ => trivial)
                (fun _ _ _ => trivial)).2.1.mp hnone
              exact hbst this.1
          exact hne_rec ks rem' pref'.length (bestPoEntry best cand) hnb_ne
        rcases Option.ne_none_iff_exists'.mp hres_ne with ⟨⟨t_res, c_res⟩, hres_eq⟩
        exact ⟨t_res, c_res, hres_eq,
          (hrec.2.1 t_res c_res hres_eq t' c' hnb_eq).trans
            ((hnb.2.2 t' c' hnb_eq).2 tk ck hcand_eq)⟩
      · exact hrec.2.2 k' hk'_tail hlen hno tk ck hcomb

private noncomputable def computePoCell {m : ℕ} (P : PoInstance m) (a b : ℕ)
    (dp : ℕ → ℕ → Option (PoTree m × ℝ)) : TimeM ℕ (Option (PoTree m × ℝ)) := by
  classical
  exact do
    TimeM.tick m
    let act := activeRightmostList P a b
    if hlen : act.length = b - a ∧ act ≠ [] then
      let pStar := act.getLast hlen.2
      TimeM.tick m
      let remByY := (featsByYAsc P).filter fun q =>
        decide (inPoStrip P a b q ∧ P.featX pStar < P.featX q)
      let ks := (List.finRange m).filter fun k => decide (a ≤ k.val ∧ k.val < b)
      sweepPoSplits P a b pStar dp ks remByY 0 none
    else
      pure none

private lemma computePoCell_time_le {m : ℕ} (P : PoInstance m) (a b : ℕ)
    (dp : ℕ → ℕ → Option (PoTree m × ℝ)) :
    (computePoCell P a b dp).time ≤ 4 * m := by
  classical
  unfold computePoCell
  simp only [TimeM.time_bind, TimeM.time_tick]
  split_ifs with hlen
  · simp only [TimeM.time_bind, TimeM.time_tick]
    set pStar := (activeRightmostList P a b).getLast hlen.2
    have hsw := sweepPoSplits_time_le P a b pStar dp
      ((List.finRange m).filter fun k => decide (a ≤ k.val ∧ k.val < b))
      ((featsByYAsc P).filter fun q =>
        decide (inPoStrip P a b q ∧ P.featX pStar < P.featX q))
      0 none
    have hks : ((List.finRange m).filter fun k => decide (a ≤ k.val ∧ k.val < b)).length ≤ m :=
      (List.length_filter_le _ _).trans (by simp)
    have hrem : ((featsByYAsc P).filter fun q =>
        decide (inPoStrip P a b q ∧ P.featX pStar < P.featX q)).length ≤ m := by
      refine (List.length_filter_le _ _).trans ?_
      rw [(featsByYAsc_perm P).length_eq, List.length_finRange]
    omega
  · simp only [TimeM.time_pure]; omega

private noncomputable def fillPoDiag {m : ℕ} (P : PoInstance m) (d : ℕ) :
    List ℕ → (ℕ → ℕ → Option (PoTree m × ℝ)) → TimeM ℕ (ℕ → ℕ → Option (PoTree m × ℝ))
  | [], dp => pure dp
  | a :: rest, dp => do
    let val ← computePoCell P a (a + d) dp
    let dp' : ℕ → ℕ → Option (PoTree m × ℝ) :=
      fun x y => if x = a ∧ y = a + d then val else dp x y
    fillPoDiag P d rest dp'

private lemma fillPoDiag_time_le {m : ℕ} (P : PoInstance m) (d : ℕ)
    (as : List ℕ) (dp : ℕ → ℕ → Option (PoTree m × ℝ)) :
    (fillPoDiag P d as dp).time ≤ as.length * (4 * m) := by
  induction as generalizing dp with
  | nil => simp [fillPoDiag, TimeM.time_pure]
  | cons a rest ih =>
    unfold fillPoDiag
    simp only [TimeM.time_bind, List.length_cons]
    have hc := computePoCell_time_le P a (a + d) dp
    have hr := ih (fun x y =>
      if x = a ∧ y = a + d then (computePoCell P a (a + d) dp).ret else dp x y)
    nlinarith

private noncomputable def fillPoTable {m : ℕ} (P : PoInstance m) :
    List ℕ → (ℕ → ℕ → Option (PoTree m × ℝ)) → TimeM ℕ (ℕ → ℕ → Option (PoTree m × ℝ))
  | [], dp => pure dp
  | d :: ds, dp => do
    let dp' ← fillPoDiag P d (List.range (m + 1 - d)) dp
    fillPoTable P ds dp'

private lemma fillPoTable_time_le {m : ℕ} (P : PoInstance m)
    (ds : List ℕ) (dp : ℕ → ℕ → Option (PoTree m × ℝ)) :
    (fillPoTable P ds dp).time ≤ ds.length * (m + 1) * (4 * m) := by
  induction ds generalizing dp with
  | nil => simp [fillPoTable, TimeM.time_pure]
  | cons d ds ih =>
    unfold fillPoTable
    simp only [TimeM.time_bind, List.length_cons]
    have hd := fillPoDiag_time_le P d (List.range (m + 1 - d)) dp
    rw [List.length_range] at hd
    have hle : m + 1 - d ≤ m + 1 := Nat.sub_le _ _
    have hd' : (fillPoDiag P d (List.range (m + 1 - d)) dp).time ≤ (m + 1) * (4 * m) :=
      hd.trans (Nat.mul_le_mul_right _ hle)
    have hr := ih (fillPoDiag P d (List.range (m + 1 - d)) dp).ret
    nlinarith

/-- **Benkert–Haverkort–Kroll–Nöllenburg [5] `O(m³)` Dynamic Program** (`paper.md:169`) in
`Cslib.Algorithms.Lean.TimeM ℕ`:
1. Sorts features by descending `x` and ascending `y` (`2m²` ticks).
2. Initializes empty intervals `dp[a][a] = some (PoTree.empty, 0)`.
3. Fills all intervals `[a, a + d)` for `d = 1, ..., m` bottom-up (`≤ 4m²(m + 1)` ticks).
Returns `some (tree, cost)` iff a finite-badness crossing-free `po`-labeling exists, where `tree`
decodes to an optimal crossing-free bijection achieving minimum total badness `cost`. -/
noncomputable def solvePoBoundaryLabeling {m : ℕ} (P : PoInstance m) :
    TimeM ℕ (Option (PoTree m × ℝ)) := do
  TimeM.tick (2 * m * m)
  let dp0 : ℕ → ℕ → Option (PoTree m × ℝ) :=
    fun a b => if a = b then some (PoTree.empty, 0) else none
  let dpFinal ← fillPoTable P ((List.range m).map (· + 1)) dp0
  pure (dpFinal 0 m)

/-- **`O(m³)` running-time theorem for `po`-Boundary Labeling (`paper.md:169`)**:
`solvePoBoundaryLabeling` runs in at most `4 * m³ + 6 * m²` elementary steps. -/
theorem solvePoBoundaryLabeling_time_le {m : ℕ} (P : PoInstance m) :
    (solvePoBoundaryLabeling P).time ≤ 4 * m ^ 3 + 6 * m ^ 2 := by
  unfold solvePoBoundaryLabeling
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hf := fillPoTable_time_le P ((List.range m).map (· + 1))
    (fun a b => if a = b then some (PoTree.empty, 0) else none)
  rw [List.length_map, List.length_range] at hf
  nlinarith

/-! ### Exact Soundness and Global Optimality of `solvePoBoundaryLabeling` -/

private def IsValidSubTree {m : ℕ} (P : PoInstance m) (a b : ℕ) (t : PoTree m) (c : ℝ) : Prop :=
  (activeRightmostList P a b).length = b - a ∧
  ∃ f : Fin m → Fin m,
    (∀ k : Fin m, a ≤ k.val → k.val < b → f k ∈ activeRightmostList P a b) ∧
    (∀ i ∈ activeRightmostList P a b, ∃ k : Fin m, a ≤ k.val ∧ k.val < b ∧ f k = i) ∧
    (∀ k₁ k₂ : Fin m, a ≤ k₁.val → k₁.val < b → a ≤ k₂.val → k₂.val < b →
      f k₁ = f k₂ → k₁ = k₂) ∧
    (∀ k₁ k₂ : Fin m, a ≤ k₁.val → k₁.val < b → a ≤ k₂.val → k₂.val < b → k₁ ≠ k₂ →
      Disjoint (P.leaderTrace (f k₁) k₁) (P.leaderTrace (f k₂) k₂)) ∧
    (∑ k ∈ Finset.univ.filter (fun k : Fin m => a ≤ k.val ∧ k.val < b), P.bad (f k) k =
      (c : WithTop ℝ)) ∧
    (∀ p ∈ t.pairs, a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = f p.1) ∧
    (∀ k : Fin m, a ≤ k.val → k.val < b → (k, f k) ∈ t.pairs)

private def IsOptimalCell {m : ℕ} (P : PoInstance m) (a b : ℕ)
    (entry : Option (PoTree m × ℝ)) : Prop :=
  (∀ t c, entry = some (t, c) → IsValidSubTree P a b t c) ∧
  (∀ (f : Fin m → Fin m) (c : ℝ),
    (activeRightmostList P a b).length = b - a →
    (∀ k : Fin m, a ≤ k.val → k.val < b → f k ∈ activeRightmostList P a b) →
    (∀ k₁ k₂ : Fin m, a ≤ k₁.val → k₁.val < b → a ≤ k₂.val → k₂.val < b →
      f k₁ = f k₂ → k₁ = k₂) →
    (∀ k₁ k₂ : Fin m, a ≤ k₁.val → k₁.val < b → a ≤ k₂.val → k₂.val < b → k₁ ≠ k₂ →
      Disjoint (P.leaderTrace (f k₁) k₁) (P.leaderTrace (f k₂) k₂)) →
    (∑ k ∈ Finset.univ.filter (fun k : Fin m => a ≤ k.val ∧ k.val < b), P.bad (f k) k =
      (c : WithTop ℝ)) →
    ∃ t' c', entry = some (t', c') ∧ c' ≤ c)

private lemma activeRightmost_split {m : ℕ} (P : PoInstance m) {a b : ℕ}
    (hlen : (activeRightmostList P a b).length = b - a)
    (hne : activeRightmostList P a b ≠ [])
    {k : Fin m} (hak : a ≤ k.val) (hkb : k.val < b) :
    let act := activeRightmostList P a b
    let pStar := act.getLast hne
    let remS : Finset (Fin m) := act.toFinset.erase pStar
    let SL := remS.filter fun q => P.featY q < P.portY k
    let SR := remS.filter fun q => P.portY k < P.featY q
    SL.card = k.val - a → (∀ q ∈ remS, P.featY q ≠ P.portY k) →
    ((activeRightmostList P a k.val).length = k.val - a ∧
      ∀ i, i ∈ SL ↔ i ∈ activeRightmostList P a k.val) ∧
    ((activeRightmostList P (k.val + 1) b).length = b - (k.val + 1) ∧
      ∀ i, i ∈ SR ↔ i ∈ activeRightmostList P (k.val + 1) b) := by
  classical
  intro act pStar remS SL SR hSL_card hno_eq
  obtain ⟨hnd, _, hact_strip, hact_gt⟩ := activeRightmostList_props P a b
  obtain ⟨hp_mem, hp_min⟩ := getLast_activeRightmost_min P a b hne
  have hremS_card : remS.card = b - a - 1 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hp_mem),
      List.toFinset_card_of_nodup hnd, hlen]
  have hdisj_LR : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [SL, SR, Finset.mem_filter] at h1 h2
    linarith
  have hunion_LR : SL ∪ SR = remS := by
    ext q
    simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hq
      rcases lt_or_gt_of_ne (hno_eq q hq) with hlt | hgt
      · exact Or.inl ⟨hq, hlt⟩
      · exact Or.inr ⟨hq, hgt⟩
  have hSR_card : SR.card = b - (k.val + 1) := by
    have hsum := Finset.card_union_of_disjoint hdisj_LR
    rw [hunion_LR, hremS_card, hSL_card] at hsum
    omega
  have hSL_strip : ∀ i ∈ SL, inPoStrip P a k.val i := by
    intro i hi
    simp only [SL, remS, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hi
    have hs := (inPoStrip_iff P a b i).mp (hact_strip i hi.1.2)
    rw [inPoStrip_iff]
    exact ⟨hs.1, fun _ => hi.2⟩
  have hSR_strip : ∀ i ∈ SR, inPoStrip P (k.val + 1) b i := by
    intro i hi
    simp only [SR, remS, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hi
    have hs := (inPoStrip_iff P a b i).mp (hact_strip i hi.1.2)
    rw [inPoStrip_iff]
    refine ⟨fun _ hlt => ?_, hs.2⟩
    have heq : (⟨k.val + 1 - 1, hlt⟩ : Fin m) = k := Fin.ext (by simp)
    rw [heq]; exact hi.2
  have hSL_dom : ∀ i ∈ SL, ∀ j : Fin m, inPoStrip P a k.val j → j ∉ SL →
      P.featX j < P.featX i := by
    intro i hi j hj_strip hj_not
    simp only [SL, remS, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hi
    have hi_gt_p : P.featX pStar < P.featX i := hp_min i hi.1.2 hi.1.1
    have hj_in_ab : inPoStrip P a b j := by
      rw [inPoStrip_iff] at hj_strip ⊢
      refine ⟨hj_strip.1, fun hb' => ?_⟩
      have hjk : P.featY j < P.portY k := hj_strip.2 k.isLt
      exact hjk.trans (P.portY_strictMono (show k < ⟨b, hb'⟩ from hkb))
    by_cases hj_act : j ∈ act
    · by_cases hjp : j = pStar
      · subst hjp; exact hi_gt_p
      · exfalso; apply hj_not
        simp only [SL, remS, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset]
        exact ⟨⟨hjp, hj_act⟩, (inPoStrip_iff P a k.val j).mp hj_strip |>.2 k.isLt⟩
    · exact (hact_gt pStar hp_mem j hj_in_ab hj_act).trans hi_gt_p
  have hSR_dom : ∀ i ∈ SR, ∀ j : Fin m, inPoStrip P (k.val + 1) b j → j ∉ SR →
      P.featX j < P.featX i := by
    intro i hi j hj_strip hj_not
    simp only [SR, remS, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hi
    have hi_gt_p : P.featX pStar < P.featX i := hp_min i hi.1.2 hi.1.1
    have hj_in_ab : inPoStrip P a b j := by
      rw [inPoStrip_iff] at hj_strip ⊢
      refine ⟨fun ha hlt => ?_, hj_strip.2⟩
      have hkj : P.portY k < P.featY j := by
        have := hj_strip.1 (Nat.succ_pos k.val) (by omega)
        have heq : (⟨k.val + 1 - 1, by omega⟩ : Fin m) = k := Fin.ext (by simp)
        rwa [heq] at this
      exact (P.portY_strictMono (show (⟨a - 1, hlt⟩ : Fin m) < k from by
        change a - 1 < k.val; omega)).trans hkj
    by_cases hj_act : j ∈ act
    · by_cases hjp : j = pStar
      · subst hjp; exact hi_gt_p
      · exfalso; apply hj_not
        simp only [SR, remS, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset]
        have hkj : P.portY k < P.featY j := by
          have := (inPoStrip_iff P (k.val + 1) b j).mp hj_strip |>.1 (Nat.succ_pos k.val) (by omega)
          have heq : (⟨k.val + 1 - 1, by omega⟩ : Fin m) = k := Fin.ext (by simp)
          rwa [heq] at this
        exact ⟨⟨hjp, hj_act⟩, hkj⟩
    · exact (hact_gt pStar hp_mem j hj_in_ab hj_act).trans hi_gt_p
  exact ⟨finset_eq_activeRightmost P a k.val SL hSL_card hSL_strip hSL_dom,
    finset_eq_activeRightmost P (k.val + 1) b SR hSR_card hSR_strip hSR_dom⟩

private lemma computePoCell_optimal {m : ℕ} (P : PoInstance m) {a b : ℕ}
    (hab : a < b) (hb : b ≤ m) (dp : ℕ → ℕ → Option (PoTree m × ℝ))
    (hdp : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → b' - a' < b - a →
      IsOptimalCell P a' b' (dp a' b')) :
    IsOptimalCell P a b (computePoCell P a b dp).ret := by
  classical
  unfold computePoCell
  simp only [TimeM.ret_bind]
  set act := activeRightmostList P a b
  split_ifs with hlen
  · simp only [TimeM.ret_bind]
    set pStar := act.getLast hlen.2
    obtain ⟨hp_mem, hp_min⟩ := getLast_activeRightmost_min P a b hlen.2
    obtain ⟨hact_nd, _, hact_strip, hact_gt⟩ := activeRightmostList_props P a b
    set remByY := (featsByYAsc P).filter fun q =>
      decide (inPoStrip P a b q ∧ P.featX pStar < P.featX q)
    set ks := (List.finRange m).filter fun k => decide (a ≤ k.val ∧ k.val < b)
    have hrem_mem : ∀ q, q ∈ remByY ↔ q ∈ act ∧ q ≠ pStar := by
      intro q
      simp only [remByY, List.mem_filter, featsByYAsc_mem P q, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨hstrip, hgt⟩
        by_contra hnot
        by_cases hq_act : q ∈ act
        · have hqp : q = pStar := by by_contra hne; exact hnot ⟨hq_act, hne⟩
          subst hqp; exact lt_irrefl _ hgt
        · linarith [hact_gt pStar hp_mem q hstrip hq_act]
      · rintro ⟨hq_act, hne⟩
        exact ⟨hact_strip q hq_act, hp_min q hq_act hne⟩
    have hrem_nd : remByY.Nodup := (featsByYAsc_nodup P).filter _
    have hrem_sorted : remByY.Pairwise (fun i j => P.featY i ≤ P.featY j) :=
      (featsByYAsc_sorted P).filter _
    have hks_sorted : ks.Pairwise (· < ·) := by
      have hfin : (List.finRange m).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_finRange]
        exact hij
      exact hfin.filter _
    have hks_mem : ∀ k : Fin m, k ∈ ks ↔ a ≤ k.val ∧ k.val < b := by
      intro k; simp [ks]
    have hrem_toFinset : remByY.toFinset = act.toFinset.erase pStar := by
      ext q; simp only [List.mem_toFinset, Finset.mem_erase, hrem_mem, and_comm]
    have hfilt_card : ∀ k : Fin m,
        (remByY.filter fun q => decide (P.featY q < P.portY k)).length =
        ((act.toFinset.erase pStar).filter fun q => P.featY q < P.portY k).card := by
      intro k
      rw [← hrem_toFinset, ← List.toFinset_card_of_nodup (hrem_nd.filter _)]
      congr 1
      ext q; simp
    have hcand_sound : ∀ k ∈ ks,
        (remByY.filter fun q => decide (P.featY q < P.portY k)).length = k.val - a →
        (∀ q ∈ remByY, P.featY q ≠ P.portY k) →
        ∀ t c, combinePoSplit P pStar k (dp a k.val) (dp (k.val + 1) b) = some (t, c) →
          IsValidSubTree P a b t c := by
      intro k hk hbelow hno_eq t c hcomb
      obtain ⟨hak, hkb⟩ := (hks_mem k).mp hk
      have hSL_card : ((act.toFinset.erase pStar).filter fun q => P.featY q < P.portY k).card =
          k.val - a := by rw [← hfilt_card k]; exact hbelow
      have hno_eq' : ∀ q ∈ act.toFinset.erase pStar, P.featY q ≠ P.portY k := by
        intro q hq; exact hno_eq q (List.mem_toFinset.mp (hrem_toFinset ▸ hq))
      obtain ⟨⟨hL_len, hL_iff⟩, ⟨hR_len, hR_iff⟩⟩ :=
        activeRightmost_split P hlen.1 hlen.2 hak hkb hSL_card hno_eq'
      unfold combinePoSplit at hcomb
      cases hbad : P.bad pStar k with
      | top => rw [hbad] at hcomb; cases hcomb
      | coe w =>
        cases hL : dp a k.val with
        | none => rw [hbad, hL] at hcomb; cases hcomb
        | some pL =>
          rcases pL with ⟨tL, cL⟩
          cases hR : dp (k.val + 1) b with
          | none => rw [hbad, hL, hR] at hcomb; cases hcomb
          | some pR =>
            rcases pR with ⟨tR, cR⟩
            rw [hbad, hL, hR] at hcomb
            injection hcomb with hpair
            injection hpair with ht_eq hc_eq
            subst ht_eq; subst hc_eq
            have hL_val := (hdp a k.val le_rfl hak (by omega) (by omega)).1 tL cL hL
            have hR_val := (hdp (k.val + 1) b (by omega) (by omega) le_rfl (by omega)).1 tR cR hR
            obtain ⟨_, fL, hfL_mem, hfL_surj, hfL_inj, hfL_cf, hfL_sum, hfL_p1, hfL_p2⟩ := hL_val
            obtain ⟨_, fR, hfR_mem, hfR_surj, hfR_inj, hfR_cf, hfR_sum, hfR_p1, hfR_p2⟩ := hR_val
            let f : Fin m → Fin m := fun j =>
              if j = k then pStar else if j.val < k.val then fL j else fR j
            refine ⟨hlen.1, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j haj hjb
              by_cases hjk : j = k
              · simp only [f, hjk, ↓reduceIte]; exact hp_mem
              · by_cases hjlt : j.val < k.val
                · simp only [f, hjk, ↓reduceIte, hjlt]
                  have hmemL := (hL_iff _).mpr (hfL_mem j haj hjlt)
                  simp only [Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hmemL
                  exact hmemL.1.2
                · simp only [f, hjk, ↓reduceIte, hjlt]
                  have hjgt : k.val + 1 ≤ j.val := by
                    have : j.val ≠ k.val := fun h => hjk (Fin.ext h)
                    omega
                  have hmemR := (hR_iff _).mpr (hfR_mem j hjgt hjb)
                  simp only [Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hmemR
                  exact hmemR.1.2
            · intro i hi
              by_cases hip : i = pStar
              · subst hip; exact ⟨k, hak, hkb, by simp only [f, ↓reduceIte]⟩
              · have hi_rem : i ∈ act.toFinset.erase pStar :=
                  Finset.mem_erase.mpr ⟨hip, List.mem_toFinset.mpr hi⟩
                rcases lt_or_gt_of_ne (hno_eq' i hi_rem) with hlt | hgt
                · have hi_L : i ∈ activeRightmostList P a k.val :=
                    (hL_iff i).mp (Finset.mem_filter.mpr ⟨hi_rem, hlt⟩)
                  obtain ⟨j, haj, hjk, hfj⟩ := hfL_surj i hi_L
                  have hjne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk
                  exact ⟨j, haj, by omega, by simp only [f, hjne, ↓reduceIte, hjk, hfj]⟩
                · have hi_R : i ∈ activeRightmostList P (k.val + 1) b :=
                    (hR_iff i).mp (Finset.mem_filter.mpr ⟨hi_rem, hgt⟩)
                  obtain ⟨j, hkj, hjb, hfj⟩ := hfR_surj i hi_R
                  have hjne : j ≠ k := fun h => by subst h; omega
                  have hjnot : ¬ j.val < k.val := by omega
                  exact ⟨j, by omega, hjb, by simp only [f, hjne, hjnot, ↓reduceIte, hfj]⟩
            · intro j₁ j₂ ha₁ hb₁ ha₂ hb₂ hfeq
              have hL_y : ∀ j, a ≤ j.val → j.val < k.val →
                  fL j ≠ pStar ∧ P.featY (fL j) < P.portY k := fun j h1 h2 => by
                have hm := (hL_iff _).mpr (hfL_mem j h1 h2)
                simp only [Finset.mem_filter, Finset.mem_erase] at hm
                exact ⟨hm.1.1, hm.2⟩
              have hR_y : ∀ j, k.val + 1 ≤ j.val → j.val < b →
                  fR j ≠ pStar ∧ P.portY k < P.featY (fR j) := fun j h1 h2 => by
                have hm := (hR_iff _).mpr (hfR_mem j h1 h2)
                simp only [Finset.mem_filter, Finset.mem_erase] at hm
                exact ⟨hm.1.1, hm.2⟩
              by_cases h1k : j₁ = k <;> by_cases h2k : j₂ = k
              · exact h1k.trans h2k.symm
              · simp only [f, h1k, h2k, ↓reduceIte] at hfeq
                split_ifs at hfeq with h2lt
                · exact absurd hfeq.symm (hL_y j₂ ha₂ h2lt).1
                · have h2gt : k.val + 1 ≤ j₂.val := by
                    have : j₂.val ≠ k.val := fun h => h2k (Fin.ext h); omega
                  exact absurd hfeq.symm (hR_y j₂ h2gt hb₂).1
              · simp only [f, h1k, h2k, ↓reduceIte] at hfeq
                split_ifs at hfeq with h1lt
                · exact absurd hfeq (hL_y j₁ ha₁ h1lt).1
                · have h1gt : k.val + 1 ≤ j₁.val := by
                    have : j₁.val ≠ k.val := fun h => h1k (Fin.ext h); omega
                  exact absurd hfeq (hR_y j₁ h1gt hb₁).1
              · simp only [f, h1k, h2k, ↓reduceIte] at hfeq
                split_ifs at hfeq with h1lt h2lt h2lt
                · exact hfL_inj j₁ j₂ ha₁ h1lt ha₂ h2lt hfeq
                · have h2gt : k.val + 1 ≤ j₂.val := by
                    have : j₂.val ≠ k.val := fun h => h2k (Fin.ext h); omega
                  linarith [(hL_y j₁ ha₁ h1lt).2, (hR_y j₂ h2gt hb₂).2, congrArg P.featY hfeq]
                · have h1gt : k.val + 1 ≤ j₁.val := by
                    have : j₁.val ≠ k.val := fun h => h1k (Fin.ext h); omega
                  linarith [(hL_y j₂ ha₂ h2lt).2, (hR_y j₁ h1gt hb₁).2, congrArg P.featY hfeq]
                · have h1gt : k.val + 1 ≤ j₁.val := by
                    have : j₁.val ≠ k.val := fun h => h1k (Fin.ext h); omega
                  have h2gt : k.val + 1 ≤ j₂.val := by
                    have : j₂.val ≠ k.val := fun h => h2k (Fin.ext h); omega
                  exact hfR_inj j₁ j₂ h1gt hb₁ h2gt hb₂ hfeq
            · have hL_props : ∀ j, a ≤ j.val → j.val < k.val →
                  fL j ∈ act ∧ fL j ≠ pStar ∧ P.featY (fL j) < P.portY k := fun j h1 h2 => by
                have hm := (hL_iff _).mpr (hfL_mem j h1 h2)
                simp only [Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hm
                exact ⟨hm.1.2, hm.1.1, hm.2⟩
              have hR_props : ∀ j, k.val + 1 ≤ j.val → j.val < b →
                  fR j ∈ act ∧ fR j ≠ pStar ∧ P.portY k < P.featY (fR j) := fun j h1 h2 => by
                have hm := (hR_iff _).mpr (hfR_mem j h1 h2)
                simp only [Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at hm
                exact ⟨hm.1.2, hm.1.1, hm.2⟩
              have hsep : ∀ (i₁ k₁ i₂ k₂ : Fin m),
                  P.featY i₁ < P.portY k → k₁ < k → P.portY k < P.featY i₂ → k < k₂ →
                  Disjoint (P.leaderTrace i₁ k₁) (P.leaderTrace i₂ k₂) := by
                intro i₁ k₁ i₂ k₂ hy₁ hk₁ hy₂ hk₂
                rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq,
                  poLeaderTrace_eq, poLeaderTrace_eq, Set.disjoint_left]
                intro q hq₁ hq₂
                have hq₁_lt : q 1 < P.portY k := by
                  rcases hq₁ with hv | hh
                  · rw [mem_vertical_segment_iff] at hv
                    exact hv.2.2.trans_lt (max_lt hy₁ (P.portY_strictMono hk₁))
                  · rw [mem_horizontal_segment_iff (P.featX_le i₁)] at hh
                    rw [hh.2.2]; exact P.portY_strictMono hk₁
                have hq₂_gt : P.portY k < q 1 := by
                  rcases hq₂ with hv | hh
                  · rw [mem_vertical_segment_iff] at hv
                    exact (lt_min hy₂ (P.portY_strictMono hk₂)).trans_le hv.2.1
                  · rw [mem_horizontal_segment_iff (P.featX_le i₂)] at hh
                    rw [hh.2.2]; exact P.portY_strictMono hk₂
                linarith
              intro j₁ j₂ ha₁ hb₁ ha₂ hb₂ hne12
              by_cases h1k : j₁ = k
              · subst h1k
                have h2ne : j₂ ≠ j₁ := hne12.symm
                simp only [f, ↓reduceIte, h2ne]
                split_ifs with h2lt
                · obtain ⟨hm, hne_p, hy⟩ := hL_props j₂ ha₂ h2lt
                  rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq,
                    disjoint_poLeaderTrace_iff (hp_min _ hm hne_p) (P.featX_le _)
                      (P.portY_strictMono.injective.ne hne12)]
                  exact ⟨fun hlt => absurd (P.portY_strictMono.lt_iff_lt.mp hlt)
                    (not_lt.mpr (le_of_lt h2lt)), fun _ => hy⟩
                · have h2gt : j₁.val + 1 ≤ j₂.val := by
                    have : j₂.val ≠ j₁.val := fun h => h2ne (Fin.ext h); omega
                  obtain ⟨hm, hne_p, hy⟩ := hR_props j₂ h2gt hb₂
                  rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq,
                    disjoint_poLeaderTrace_iff (hp_min _ hm hne_p) (P.featX_le _)
                      (P.portY_strictMono.injective.ne hne12)]
                  exact ⟨fun _ => hy, fun hgt => absurd (P.portY_strictMono.lt_iff_lt.mp hgt)
                    (not_lt.mpr (by change j₁.val ≤ j₂.val; omega))⟩
              · by_cases h2k : j₂ = k
                · subst h2k
                  simp only [f, h1k, ↓reduceIte]
                  split_ifs with h1lt
                  · obtain ⟨hm, hne_p, hy⟩ := hL_props j₁ ha₁ h1lt
                    rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq]
                    exact ((disjoint_poLeaderTrace_iff (hp_min _ hm hne_p) (P.featX_le _)
                      (P.portY_strictMono.injective.ne hne12.symm)).mpr
                      ⟨fun hlt => absurd (P.portY_strictMono.lt_iff_lt.mp hlt)
                        (not_lt.mpr (le_of_lt h1lt)), fun _ => hy⟩).symm
                  · have h1gt : j₂.val + 1 ≤ j₁.val := by
                      have : j₁.val ≠ j₂.val := fun h => h1k (Fin.ext h); omega
                    obtain ⟨hm, hne_p, hy⟩ := hR_props j₁ h1gt hb₁
                    rw [PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq]
                    exact ((disjoint_poLeaderTrace_iff (hp_min _ hm hne_p) (P.featX_le _)
                      (P.portY_strictMono.injective.ne hne12.symm)).mpr
                      ⟨fun _ => hy, fun hgt => absurd (P.portY_strictMono.lt_iff_lt.mp hgt)
                        (not_lt.mpr (by change j₂.val ≤ j₁.val; omega))⟩).symm
                · simp only [f, h1k, h2k, ↓reduceIte]
                  split_ifs with h1lt h2lt h2lt
                  · exact hfL_cf j₁ j₂ ha₁ h1lt ha₂ h2lt hne12
                  · have h2gt : k.val + 1 ≤ j₂.val := by
                      have : j₂.val ≠ k.val := fun h => h2k (Fin.ext h); omega
                    exact hsep _ _ _ _ (hL_props j₁ ha₁ h1lt).2.2 h1lt
                      (hR_props j₂ h2gt hb₂).2.2 (by change k.val < j₂.val; omega)
                  · have h1gt : k.val + 1 ≤ j₁.val := by
                      have : j₁.val ≠ k.val := fun h => h1k (Fin.ext h); omega
                    exact (hsep _ _ _ _ (hL_props j₂ ha₂ h2lt).2.2 h2lt
                      (hR_props j₁ h1gt hb₁).2.2 (by change k.val < j₁.val; omega)).symm
                  · have h1gt : k.val + 1 ≤ j₁.val := by
                      have : j₁.val ≠ k.val := fun h => h1k (Fin.ext h); omega
                    have h2gt : k.val + 1 ≤ j₂.val := by
                      have : j₂.val ≠ k.val := fun h => h2k (Fin.ext h); omega
                    exact hfR_cf j₁ j₂ h1gt hb₁ h2gt hb₂ hne12
            · let sAll := Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b)
              let sL := Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < k.val)
              let sR := Finset.univ.filter (fun j : Fin m => k.val + 1 ≤ j.val ∧ j.val < b)
              have hk_mem : k ∈ sAll := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak, hkb⟩
              have herase : sAll.erase k = sL ∪ sR := by
                ext j
                simp only [sAll, sL, sR, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_union]
                constructor
                · rintro ⟨hne, h1, h2⟩
                  have hval : j.val ≠ k.val := fun h => hne (Fin.ext h)
                  omega
                · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact ⟨fun h => by subst h; omega, h1, by omega⟩
                  · exact ⟨fun h => by subst h; omega, by omega, h2⟩
              have hdisj_s : Disjoint sL sR := by
                rw [Finset.disjoint_left]
                intro j h1 h2
                simp only [sL, sR, Finset.mem_filter] at h1 h2
                omega
              change ∑ j ∈ sAll, P.bad (f j) j = ((w + cL + cR : ℝ) : WithTop ℝ)
              rw [← Finset.add_sum_erase sAll _ hk_mem, herase, Finset.sum_union hdisj_s]
              have hfk : P.bad (f k) k = (w : WithTop ℝ) := by simp only [f, ↓reduceIte, hbad]
              have hsL : ∑ j ∈ sL, P.bad (f j) j = (cL : WithTop ℝ) := by
                rw [← hfL_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjk := (Finset.mem_filter.mp hj).2.2
                have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk
                simp only [f, hne, ↓reduceIte, hjk]
              have hsR : ∑ j ∈ sR, P.bad (f j) j = (cR : WithTop ℝ) := by
                rw [← hfR_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hkj := (Finset.mem_filter.mp hj).2.1
                have hne : j ≠ k := fun h => by subst h; omega
                have hnot : ¬ j.val < k.val := by omega
                simp only [f, hne, hnot, ↓reduceIte]
              rw [hfk, hsL, hsR, ← WithTop.coe_add, ← WithTop.coe_add, add_assoc]
            · intro p hp
              simp only [PoTree.pairs_node, List.mem_cons, List.mem_append] at hp
              rcases hp with rfl | hL' | hR'
              · exact ⟨hak, hkb, by simp only [f, ↓reduceIte]⟩
              · obtain ⟨h1, h2, h3⟩ := hfL_p1 p hL'
                have hne : p.1 ≠ k := fun h => by subst h; exact lt_irrefl _ h2
                exact ⟨h1, by omega, by simp only [f, hne, ↓reduceIte, h2, h3]⟩
              · obtain ⟨h1, h2, h3⟩ := hfR_p1 p hR'
                have hne : p.1 ≠ k := fun h => by subst h; omega
                have hnot : ¬ p.1.val < k.val := by omega
                exact ⟨by omega, h2, by simp only [f, hne, hnot, ↓reduceIte, h3]⟩
            · intro j haj hjb
              simp only [PoTree.pairs_node, List.mem_cons, List.mem_append]
              by_cases hjk : j = k
              · left; subst hjk; simp only [f, ↓reduceIte]
              · by_cases hjlt : j.val < k.val
                · right; left; simp only [f, hjk, ↓reduceIte, hjlt]; exact hfL_p2 j haj hjlt
                · right; right
                  have hjgt : k.val + 1 ≤ j.val := by
                    have : j.val ≠ k.val := fun h => hjk (Fin.ext h); omega
                  simp only [f, hjk, ↓reduceIte, hjlt]; exact hfR_p2 j hjgt hjb
    have hsw := sweepPoSplits_spec P a b pStar dp (IsValidSubTree P a b) ks hks_sorted
      remByY hrem_sorted [] remByY rfl (fun _ _ _ h => by simp at h) none
      (fun _ _ h => by cases h) hcand_sound
    refine ⟨hsw.1, fun f c _ hf_mem hf_inj hf_cf hf_sum => ?_⟩
    let sAll := Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < b)
    have hsAll_card : sAll.card = b - a := by
      have hbij : sAll.card = (Finset.Ico a b).card := by
        refine Finset.card_bij (fun (j : Fin m) _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [sAll, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro x hx
          rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
          exact ⟨⟨x, lt_of_lt_of_le h2 hb⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have himg_eq : sAll.image f = act.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        simp only [sAll, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact List.mem_toFinset.mpr (hf_mem j hj.1 hj.2)
      · rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h =>
          hf_inj j₁ j₂ (Finset.mem_filter.mp hj₁).2.1 (Finset.mem_filter.mp hj₁).2.2
            (Finset.mem_filter.mp hj₂).2.1 (Finset.mem_filter.mp hj₂).2.2 h),
          hsAll_card, List.toFinset_card_of_nodup hact_nd, hlen.1]
    have hp_img : pStar ∈ sAll.image f := himg_eq.symm ▸ List.mem_toFinset.mpr hp_mem
    rcases Finset.mem_image.mp hp_img with ⟨k, hk_sAll, hfk⟩
    obtain ⟨hak, hkb⟩ := (Finset.mem_filter.mp hk_sAll).2
    have hleft_y : ∀ j : Fin m, a ≤ j.val → j.val < k.val → P.featY (f j) < P.portY k := by
      intro j haj hjk
      have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk
      have hne_f : f j ≠ pStar := fun h =>
        hne (hf_inj j k haj (by omega) hak hkb (h.trans hfk.symm))
      have hx : P.featX pStar < P.featX (f j) := hp_min (f j) (hf_mem j haj (by omega)) hne_f
      have hdisj := hf_cf k j hak hkb haj (by omega) hne.symm
      rw [hfk, PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq,
        disjoint_poLeaderTrace_iff hx (P.featX_le _)
          (P.portY_strictMono.injective.ne hne.symm)] at hdisj
      exact hdisj.2 (P.portY_strictMono hjk)
    have hright_y : ∀ j : Fin m, k.val + 1 ≤ j.val → j.val < b → P.portY k < P.featY (f j) := by
      intro j hkj hjb
      have hne : j ≠ k := fun h => by subst h; omega
      have hne_f : f j ≠ pStar := fun h =>
        hne (hf_inj j k (by omega) hjb hak hkb (h.trans hfk.symm))
      have hx : P.featX pStar < P.featX (f j) := hp_min (f j) (hf_mem j (by omega) hjb) hne_f
      have hdisj := hf_cf k j hak hkb (by omega) hjb hne.symm
      rw [hfk, PoInstance.leaderTrace_eq, PoInstance.leaderTrace_eq,
        disjoint_poLeaderTrace_iff hx (P.featX_le _)
          (P.portY_strictMono.injective.ne hne.symm)] at hdisj
      exact hdisj.1 (P.portY_strictMono (show k < j from by change k.val < j.val; omega))
    let sL := Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < k.val)
    let sR := Finset.univ.filter (fun j : Fin m => k.val + 1 ≤ j.val ∧ j.val < b)
    have hSL_eq : (act.toFinset.erase pStar).filter (fun q => P.featY q < P.portY k) =
        sL.image f := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase, ← himg_eq, Finset.mem_image]
      constructor
      · rintro ⟨⟨hqne, ⟨j, hj, rfl⟩⟩, hylt⟩
        obtain ⟨haj, hjb⟩ := (Finset.mem_filter.mp hj).2
        have hjk_ne : j ≠ k := fun h => by subst h; exact hqne hfk
        have hjlt : j.val < k.val := by
          by_contra hge; push Not at hge
          have hgt : k.val + 1 ≤ j.val := by
            have : j.val ≠ k.val := fun h => hjk_ne (Fin.ext h); omega
          linarith [hright_y j hgt hjb]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, hjlt⟩, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨haj, hjk⟩ := (Finset.mem_filter.mp hj).2
        have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk
        exact ⟨⟨fun h => hne (hf_inj j k haj (by omega) hak hkb (h.trans hfk.symm)),
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, by omega⟩, rfl⟩⟩, hleft_y j haj hjk⟩
    have hsL_card : sL.card = k.val - a := by
      have hbij : sL.card = (Finset.Ico a k.val).card := by
        refine Finset.card_bij (fun (j : Fin m) _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro x hx
          rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
          exact ⟨⟨x, lt_trans h2 k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hSL_card : ((act.toFinset.erase pStar).filter fun q => P.featY q < P.portY k).card =
        k.val - a := by
      rw [hSL_eq, Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h =>
        hf_inj j₁ j₂ (Finset.mem_filter.mp hj₁).2.1 (lt_trans (Finset.mem_filter.mp hj₁).2.2 hkb)
          (Finset.mem_filter.mp hj₂).2.1 (lt_trans (Finset.mem_filter.mp hj₂).2.2 hkb) h), hsL_card]
    have hno_eq' : ∀ q ∈ act.toFinset.erase pStar, P.featY q ≠ P.portY k := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqne, hq_act⟩
      rw [← himg_eq] at hq_act
      rcases Finset.mem_image.mp hq_act with ⟨j, hj, rfl⟩
      obtain ⟨haj, hjb⟩ := (Finset.mem_filter.mp hj).2
      have hne : j ≠ k := fun h => by subst h; exact hqne hfk
      have hval : j.val ≠ k.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact (hleft_y j haj hlt).ne
      · exact (hright_y j (by omega) hjb).ne'
    obtain ⟨⟨hL_len, hL_iff⟩, ⟨hR_len, hR_iff⟩⟩ :=
      activeRightmost_split P hlen.1 hlen.2 hak hkb hSL_card hno_eq'
    have herase : sAll.erase k = sL ∪ sR := by
      ext j
      simp only [sAll, sL, sR, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union]
      constructor
      · rintro ⟨hne, h1, h2⟩
        have hval : j.val ≠ k.val := fun h => hne (Fin.ext h)
        omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨fun h => by subst h; omega, h1, by omega⟩
        · exact ⟨fun h => by subst h; omega, by omega, h2⟩
    have hdisj_s : Disjoint sL sR := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [sL, sR, Finset.mem_filter] at h1 h2; omega
    have hsum_split : P.bad pStar k + ((∑ j ∈ sL, P.bad (f j) j) + (∑ j ∈ sR, P.bad (f j) j)) =
        (c : WithTop ℝ) := by
      rw [← hfk, ← Finset.sum_union hdisj_s, ← herase,
        Finset.add_sum_erase sAll (fun j => P.bad (f j) j) hk_sAll]
      exact hf_sum
    have hne_top_all : P.bad pStar k ≠ ⊤ ∧ (∑ j ∈ sL, P.bad (f j) j) ≠ ⊤ ∧
        (∑ j ∈ sR, P.bad (f j) j) ≠ ⊤ := by
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [h, WithTop.top_add] at hsum_split; exact WithTop.top_ne_coe hsum_split
      · intro h; rw [h, WithTop.top_add, WithTop.add_top] at hsum_split
        exact WithTop.top_ne_coe hsum_split
      · intro h; rw [h, WithTop.add_top, WithTop.add_top] at hsum_split
        exact WithTop.top_ne_coe hsum_split
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hne_top_all.1
    obtain ⟨cL, hcL⟩ := WithTop.ne_top_iff_exists.mp hne_top_all.2.1
    obtain ⟨cR, hcR⟩ := WithTop.ne_top_iff_exists.mp hne_top_all.2.2
    have hsum_real : w + cL + cR = c := by
      rw [← hw, ← hcL, ← hcR, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_eq_coe] at hsum_split
      linarith
    have hL_opt := (hdp a k.val le_rfl hak (by omega) (by omega)).2 f cL hL_len
      (fun j haj hjk => (hL_iff (f j)).mp (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h => (by
          have hne : j ≠ k := fun he => by subst he; exact lt_irrefl _ hjk
          exact hne (hf_inj j k haj (by omega) hak hkb (h.trans hfk.symm))),
          List.mem_toFinset.mpr (hf_mem j haj (by omega))⟩, hleft_y j haj hjk⟩))
      (fun j₁ j₂ h1 h2 h3 h4 h => hf_inj j₁ j₂ h1 (by omega) h3 (by omega) h)
      (fun j₁ j₂ h1 h2 h3 h4 hne => hf_cf j₁ j₂ h1 (by omega) h3 (by omega) hne) hcL.symm
    have hR_opt := (hdp (k.val + 1) b (by omega) (by omega) le_rfl (by omega)).2 f cR hR_len
      (fun j hkj hjb => (hR_iff (f j)).mp (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h => (by
          have hne : j ≠ k := fun he => by subst he; omega
          exact hne (hf_inj j k (by omega) hjb hak hkb (h.trans hfk.symm))),
          List.mem_toFinset.mpr (hf_mem j (by omega) hjb)⟩, hright_y j hkj hjb⟩))
      (fun j₁ j₂ h1 h2 h3 h4 h => hf_inj j₁ j₂ (by omega) h2 (by omega) h4 h)
      (fun j₁ j₂ h1 h2 h3 h4 hne => hf_cf j₁ j₂ (by omega) h2 (by omega) h4 hne) hcR.symm
    rcases hL_opt with ⟨tL, cL', hdpL, hcL_le⟩
    rcases hR_opt with ⟨tR, cR', hdpR, hcR_le⟩
    have hcomb_eq : combinePoSplit P pStar k (dp a k.val) (dp (k.val + 1) b) =
        some (PoTree.node pStar k tL tR, w + cL' + cR') := by
      unfold combinePoSplit; rw [← hw, hdpL, hdpR]
    obtain ⟨tRes, cRes, hres_eq, hcRes_le⟩ := hsw.2.2 k ((hks_mem k).mpr ⟨hak, hkb⟩)
      (by rw [hfilt_card k]; exact hSL_card)
      (fun q hq => hno_eq' q (hrem_toFinset ▸ List.mem_toFinset.mpr hq))
      _ _ hcomb_eq
    exact ⟨tRes, cRes, hres_eq, by linarith⟩
  · simp only [TimeM.ret_pure]
    constructor
    · intro _ _ h; cases h
    · intro _ _ hact_len _ _ _ _
      exfalso
      apply hlen
      refine ⟨hact_len, fun hnil => ?_⟩
      rw [hnil, List.length_nil] at hact_len
      omega

private lemma exists_perm_of_poTree {m : ℕ} {P : PoInstance m} {t : PoTree m} {c : ℝ}
    (h : IsValidSubTree P 0 m t c) :
    ∃ π : Equiv.Perm (Fin m), P.IsCrossingFree π ∧ P.totalBad π = (c : WithTop ℝ) ∧
      ∀ k : Fin m, (k, π k) ∈ t.pairs := by
  obtain ⟨_, f, _, _, hinj, hcf, hsum, _, hp2⟩ := h
  have hf_inj : Function.Injective f := fun k₁ k₂ heq =>
    hinj k₁ k₂ (Nat.zero_le _) k₁.isLt (Nat.zero_le _) k₂.isLt heq
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, (P.isCrossingFree_iff π).mpr fun k₁ k₂ hne => ?_, ?_,
    fun k => hp2 k (Nat.zero_le _) k.isLt⟩
  · exact hcf k₁ k₂ (Nat.zero_le _) k₁.isLt (Nat.zero_le _) k₂.isLt hne
  · rw [PoInstance.totalBad_eq, ← hsum]
    have hfilt : (Finset.univ.filter fun k : Fin m => 0 ≤ k.val ∧ k.val < m) = Finset.univ := by
      ext k; simp
    rw [hfilt]; rfl

private lemma fillPoDiag_spec {m : ℕ} (P : PoInstance m) (d : ℕ) (hd : 0 < d)
    (as : List ℕ) (hnd : as.Nodup) (hbnd : ∀ a ∈ as, a + d ≤ m)
    (dp : ℕ → ℕ → Option (PoTree m × ℝ))
    (hprev : ∀ a b, a ≤ b → b ≤ m → b - a < d → IsOptimalCell P a b (dp a b)) :
    let dp' := (fillPoDiag P d as dp).ret
    (∀ x y, (∀ a ∈ as, ¬ (x = a ∧ y = a + d)) → dp' x y = dp x y) ∧
    (∀ a ∈ as, IsOptimalCell P a (a + d) (dp' a (a + d))) := by
  induction as generalizing dp with
  | nil =>
    simp [fillPoDiag, TimeM.ret_pure]
  | cons a rest ih =>
    unfold fillPoDiag
    simp only [TimeM.ret_bind]
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
    have ha_bnd : a + d ≤ m := hbnd a (List.mem_cons_self ..)
    have hrest_bnd : ∀ a' ∈ rest, a' + d ≤ m := fun a' h => hbnd a' (List.mem_cons_of_mem _ h)
    have hcell : IsOptimalCell P a (a + d) (computePoCell P a (a + d) dp).ret :=
      computePoCell_optimal P (by omega) ha_bnd dp (fun a' b' _ h1 h2 hlt =>
        hprev a' b' h1 (by omega) (by omega))
    let dp1 : ℕ → ℕ → Option (PoTree m × ℝ) :=
      fun x y => if x = a ∧ y = a + d then (computePoCell P a (a + d) dp).ret else dp x y
    have hprev1 : ∀ a' b', a' ≤ b' → b' ≤ m → b' - a' < d → IsOptimalCell P a' b' (dp1 a' b') := by
      intro a' b' h1 h2 hlt
      have hne : ¬ (a' = a ∧ b' = a + d) := fun ⟨e1, e2⟩ => by omega
      simp only [dp1, hne, ↓reduceIte]
      exact hprev a' b' h1 h2 hlt
    have hrec := ih hrest_nd hrest_bnd dp1 hprev1
    refine ⟨fun x y hnot => ?_, fun a' ha' => ?_⟩
    · have h1 : ¬ (x = a ∧ y = a + d) := hnot a (List.mem_cons_self ..)
      have h2 : ∀ a' ∈ rest, ¬ (x = a' ∧ y = a' + d) :=
        fun a' h => hnot a' (List.mem_cons_of_mem _ h)
      rw [hrec.1 x y h2]
      simp [dp1, h1]
    · rcases List.mem_cons.mp ha' with ha_eq | hmem
      · subst ha_eq
        have hnot : ∀ x ∈ rest, ¬ (a' = x ∧ a' + d = x + d) := fun x h ⟨e1, _⟩ => ha_not (e1 ▸ h)
        rw [hrec.1 a' (a' + d) hnot]
        simp only [dp1, and_self, ↓reduceIte]
        exact hcell
      · exact hrec.2 a' hmem

/-- **Exact correctness and global optimality of Benkert et al. [5]'s `O(m³)` DP (`paper.md:169`)**:
1. `(solvePoBoundaryLabeling P).ret = none` iff no crossing-free bijection `π` has finite total
   badness (`P.totalBad π ≠ ⊤`).
2. Whenever `(solvePoBoundaryLabeling P).ret = some (t, c)`, there exists a crossing-free
   bijection `π : Equiv.Perm (Fin m)` (encoded directly by `t.pairs`) with
   `P.totalBad π = (c : WithTop ℝ)`, and EVERY crossing-free bijection `π'` satisfies
   `(c : WithTop ℝ) ≤ P.totalBad π'`. -/
theorem solvePoBoundaryLabeling_correct {m : ℕ} (P : PoInstance m) :
    let res := (solvePoBoundaryLabeling P).ret
    (res = none ↔ ∀ π : Equiv.Perm (Fin m), P.IsCrossingFree π → P.totalBad π = ⊤) ∧
    (∀ t c, res = some (t, c) →
      (∃ π : Equiv.Perm (Fin m), P.IsCrossingFree π ∧ P.totalBad π = (c : WithTop ℝ) ∧
        ∀ k : Fin m, (k, π k) ∈ t.pairs) ∧
      (∀ π' : Equiv.Perm (Fin m), P.IsCrossingFree π' → (c : WithTop ℝ) ≤ P.totalBad π')) := by
  classical
  intro res
  let dp0 : ℕ → ℕ → Option (PoTree m × ℝ) :=
    fun a b => if a = b then some (PoTree.empty, 0) else none
  have hbase : ∀ a b, a ≤ b → b ≤ m → b - a < 1 → IsOptimalCell P a b (dp0 a b) := by
    intro a b hab _ hlt
    have heq : a = b := by omega
    subst heq
    simp only [dp0, ↓reduceIte]
    have hact_nil : activeRightmostList P a a = [] := by
      unfold activeRightmostList; simp
    refine ⟨fun t c h => ?_, fun f c _ _ _ _ hsum => ?_⟩
    · cases h
      refine ⟨by simp [hact_nil], id, fun _ h1 h2 => by omega,
        fun _ h => by simp [hact_nil] at h, fun _ _ h1 h2 => by omega,
        fun _ _ h1 h2 => by omega, ?_, fun _ h => by simp [PoTree.pairs_empty] at h,
        fun _ h1 h2 => by omega⟩
      have hfilt : (Finset.univ.filter fun k : Fin m => a ≤ k.val ∧ k.val < a) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      simp [hfilt]
    · have hfilt : (Finset.univ.filter fun k : Fin m => a ≤ k.val ∧ k.val < a) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hfilt, Finset.sum_empty] at hsum
      have hc0 : c = 0 := WithTop.coe_eq_coe.mp hsum.symm
      exact ⟨PoTree.empty, 0, rfl, by linarith⟩
  have hfill : ∀ (k : ℕ), k ≤ m →
      ∀ a b, a ≤ b → b ≤ m → b - a ≤ k →
        IsOptimalCell P a b ((fillPoTable P ((List.range k).map (· + 1)) dp0).ret a b) := by
    intro k
    induction k with
    | zero =>
      intro _ a b hab hb hle
      change IsOptimalCell P a b (dp0 a b)
      exact hbase a b hab hb (by omega)
    | succ k ih =>
      intro hkm
      have hcat : (List.range (k + 1)).map (· + 1) = (List.range k).map (· + 1) ++ [k + 1] := by
        rw [List.range_succ, List.map_append]; rfl
      have hret_app : ∀ (ds₁ ds₂ : List ℕ) (dp : ℕ → ℕ → Option (PoTree m × ℝ)),
          (fillPoTable P (ds₁ ++ ds₂) dp).ret =
            (fillPoTable P ds₂ (fillPoTable P ds₁ dp).ret).ret := by
        intro ds₁
        induction ds₁ with
        | nil => intro ds₂ dp; simp [fillPoTable, TimeM.ret_pure]
        | cons d ds₁ ih' =>
          intro ds₂ dp
          simp only [List.cons_append, fillPoTable, TimeM.ret_bind]
          exact ih' ds₂ _
      intro a b hab hb hle
      rw [hcat, hret_app]
      simp only [fillPoTable, TimeM.ret_bind, TimeM.ret_pure]
      have hprev := ih (by omega)
      have hdiag := fillPoDiag_spec P (k + 1) (Nat.succ_pos k) (List.range (m + 1 - (k + 1)))
        (List.nodup_range) (fun x hx => by rw [List.mem_range] at hx; omega)
        (fillPoTable P ((List.range k).map (· + 1)) dp0).ret
        (fun a' b' h1 h2 hlt => hprev a' b' h1 h2 (by omega))
      by_cases heq : b - a = k + 1
      · have hb_eq : b = a + (k + 1) := by omega
        subst hb_eq
        exact hdiag.2 a (List.mem_range.mpr (by omega))
      · have hnot : ∀ a' ∈ List.range (m + 1 - (k + 1)), ¬ (a = a' ∧ b = a' + (k + 1)) := by
          intro a' _ ⟨e1, e2⟩; omega
        rw [hdiag.1 a b hnot]
        exact hprev a b hab hb (by omega)
  have hfull : IsOptimalCell P 0 m res := hfill m le_rfl 0 m (Nat.zero_le m) le_rfl (by omega)
  have hact_all : (activeRightmostList P 0 m).length = m ∧
      ∀ i : Fin m, i ∈ activeRightmostList P 0 m := by
    have hfilt : ((featsByXDesc P).filter fun i => decide (inPoStrip P 0 m i)) = featsByXDesc P :=
      List.filter_eq_self.mpr fun i _ =>
        decide_eq_true ((inPoStrip_iff P 0 m i).mpr ⟨fun h => by omega, fun h => by omega⟩)
    have hlen : (featsByXDesc P).length = m := by
      rw [(featsByXDesc_perm P).length_eq, List.length_finRange]
    have hact_eq : activeRightmostList P 0 m = featsByXDesc P := by
      unfold activeRightmostList
      rw [hfilt, Nat.sub_zero, List.take_of_length_le hlen.le]
    rw [hact_eq]
    exact ⟨hlen, featsByXDesc_mem P⟩
  constructor
  · constructor
    · intro hnone π hcf
      by_contra hne_top
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 ≤ k.val ∧ k.val < m),
          P.bad (π k) k = (c : WithTop ℝ) := by
        have hfilt : (Finset.univ.filter fun k : Fin m => 0 ≤ k.val ∧ k.val < m) = Finset.univ := by
          ext k; simp
        rw [hfilt, ← PoInstance.totalBad_eq, hc]
      obtain ⟨t', c', hsome, _⟩ := hfull.2 π c hact_all.1 (fun k _ _ => hact_all.2 (π k))
        (fun _ _ _ _ _ _ h => π.injective h)
        (fun k₁ k₂ _ _ _ _ hne => (P.isCrossingFree_iff π).mp hcf k₁ k₂ hne) hsum
      rw [hnone] at hsome; cases hsome
    · intro hall
      cases hres : res with
      | none => rfl
      | some p =>
        rcases p with ⟨t, c⟩
        obtain ⟨π, hcf, hbad, _⟩ := exists_perm_of_poTree (hfull.1 t c hres)
        have htop := hall π hcf
        rw [hbad] at htop
        exact absurd htop WithTop.coe_ne_top
  · intro t c hres
    refine ⟨exists_perm_of_poTree (hfull.1 t c hres), fun π' hcf' => ?_⟩
    cases hbad : P.totalBad π' with
    | top => exact le_top
    | coe c' =>
      have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 ≤ k.val ∧ k.val < m),
          P.bad (π' k) k = (c' : WithTop ℝ) := by
        have hfilt : (Finset.univ.filter fun k : Fin m => 0 ≤ k.val ∧ k.val < m) = Finset.univ := by
          ext k; simp
        rw [hfilt, ← PoInstance.totalBad_eq, hbad]
      obtain ⟨t', cOpt, hsome, hle⟩ := hfull.2 π' c' hact_all.1 (fun k _ _ => hact_all.2 (π' k))
        (fun _ _ _ _ _ _ h => π'.injective h)
        (fun k₁ k₂ _ _ _ _ hne => (P.isCrossingFree_iff π').mp hcf' k₁ k₂ hne) hsum
      rw [hres] at hsome
      cases hsome
      exact WithTop.coe_le_coe.mpr hle

end Papers.arxiv_2403_19052
