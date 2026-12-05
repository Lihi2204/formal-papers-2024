module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17502.PillarModel

import Mathlib.Tactic.Linarith

/-!
# Constant-LCE Arithmetic-Progression Filters in the PILLAR Model

Helper PILLAR programs `filterRightMatchPillarProg` (`≤ 3` `LCE` queries) and
`filterLeftMatchPillarProg` (`≤ 3` `LCE` + `≤ 2` `LCE^R` queries) used to implement Period and
Cyclic Equivalence queries in Section 4 of Bathie, Charalampopoulos, and Starikovskaya
(`arXiv:2404.17502`, `main.tex` lines 503–510).

## Main definitions

* `filterRightMatchPillarProg`: filters an arithmetic progression of overlapping prefix matches
  to exact right-endpoint suffix matches using at most `3` `LCE` queries.
* `filterLeftMatchPillarProg`: filters an arithmetic progression of rotation shifts to exact
  left-wraparound matches using at most `5` `LCE`/`LCE^R` queries.

## Main results

* `filterRightMatchPillarProg_spec`, `filterRightMatchPillarProg_counts`
* `filterLeftMatchPillarProg_spec`, `filterLeftMatchPillarProg_counts`
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section RightFilter

variable {α : Type u}

/-- `O(1)`-LCE PILLAR filter for right-extension matches (`main.tex` Section 4, Period and Cyclic
Equivalence queries): given valid handles `u, v` and an arithmetic progression `ap` of starting
positions `j` in `U = u.eval X` where `V[0 .. h)` matches `U[j .. j + h)` (with `h > 0`,
`ap.step ≤ h` when `ap.count ≥ 3`, and `|U| - j ≤ |V|`), returns a single `ArithProg` containing
exactly `{j ∈ ap | slice U j |U| = slice V 0 (|U| - j)}` using at most `3` `LCE` queries. -/
@[expose] def filterRightMatchPillarProg {r : ℕ} (u v : FragmentHandle r)
    (ap : ArithProg) : (PillarF α r).FreeM (ULift.{u} ArithProg) :=
  pLength u fun lenU =>
  if ap.count = 0 then
    .pure (ULift.up ArithProg.empty)
  else if ap.count = 1 then
    pExtract u ap.start lenU fun uSuf =>
    pLCE uSuf v fun l =>
    if lenU - ap.start ≤ l then .pure (ULift.up (ArithProg.singleton ap.start ap.step))
    else .pure (ULift.up ArithProg.empty)
  else if ap.count = 2 then
    let j0 := ap.start
    let j1 := ap.start + ap.step
    pExtract u j0 lenU fun uSuf0 =>
    pLCE uSuf0 v fun l0 =>
    pExtract u j1 lenU fun uSuf1 =>
    pLCE uSuf1 v fun l1 =>
    let ok0 := decide (lenU - j0 ≤ l0)
    let ok1 := decide (lenU - j1 ≤ l1)
    if ok0 && ok1 then .pure (ULift.up ap)
    else if ok0 then .pure (ULift.up (ArithProg.singleton j0 ap.step))
    else if ok1 then .pure (ULift.up (ArithProg.singleton j1 ap.step))
    else .pure (ULift.up ArithProg.empty)
  else
    let a := ap.start
    let d := ap.step
    let c := ap.count
    pLength v fun lenV =>
    pExtract u a lenU fun uA =>
    pExtract u (a + d) lenU fun uAd =>
    pLCE uA uAd fun rU =>
    pExtract v d lenV fun vD =>
    pLCE v vD fun rV =>
    let eU := a + d + rU
    let eV := d + rV
    if eU = lenU then
      let thresh := lenU - eV
      let k0 := if thresh ≤ a then 0 else (thresh - a + d - 1) / d
      if k0 < c then .pure (ULift.up ⟨a + k0 * d, d, c - k0⟩)
      else .pure (ULift.up ArithProg.empty)
    else if eV ≤ eU then
      let jStar := eU - eV
      if ap.memDec jStar then
        pExtract u jStar lenU fun uStar =>
        pLCE uStar v fun lStar =>
        if lenU - jStar ≤ lStar then .pure (ULift.up (ArithProg.singleton jStar d))
        else .pure (ULift.up ArithProg.empty)
      else .pure (ULift.up ArithProg.empty)
    else .pure (ULift.up ArithProg.empty)

private lemma count_pure {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (b : β) :
    countPillarOps o (.pure b) = PillarCounts.zero := rfl

private lemma count_pLength {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (h : FragmentHandle r)
    (k : ℕ → (PillarF α r).FreeM β) :
    countPillarOps o (pLength h k) =
      let rest := countPillarOps o (k (o (.length h)).down)
      { rest with length := rest.length + 1 } := rfl

private lemma count_pExtract {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (h : FragmentHandle r) (l r' : ℕ)
    (k : FragmentHandle r → (PillarF α r).FreeM β) :
    countPillarOps o (pExtract h l r' k) =
      let rest := countPillarOps o (k (o (.extract h l r')).down)
      { rest with extract := rest.extract + 1 } := rfl

private lemma count_pLCE {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (h₁ h₂ : FragmentHandle r)
    (k : ℕ → (PillarF α r).FreeM β) :
    countPillarOps o (pLCE h₁ h₂ k) =
      let rest := countPillarOps o (k (o (.lce h₁ h₂)).down)
      { rest with lce := rest.lce + 1 } := rfl

private lemma count_pLCERev {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (h₁ h₂ : FragmentHandle r)
    (k : ℕ → (PillarF α r).FreeM β) :
    countPillarOps o (pLCERev h₁ h₂ k) =
      let rest := countPillarOps o (k (o (.lceRev h₁ h₂)).down)
      { rest with lceRev := rest.lceRev + 1 } := rfl

private lemma count_ite {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (c : Prop) [Decidable c]
    (a b : (PillarF α r).FreeM β) :
    countPillarOps o (if c then a else b) =
      if c then countPillarOps o a else countPillarOps o b := by
  split_ifs <;> rfl

private lemma evalPillarProg_if2 {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (p q : Prop) [Decidable p] [Decidable q]
    (a b c d : β) :
    evalPillarProg o (if decide p && decide q then .pure a else if decide p then .pure b
      else if decide q then .pure c else .pure d) =
      if p ∧ q then a else if p then b else if q then c else d := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> rfl

/-- Exact operation-count bound for `filterRightMatchPillarProg`: at most `3` `LCE` queries,
`0` `LCE^R` queries, and `0` `IPM` queries on every input and oracle. -/
theorem filterRightMatchPillarProg_counts {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (u v : FragmentHandle r) (ap : ArithProg) :
    let cnt := countPillarOps oracle (filterRightMatchPillarProg u v ap)
    cnt.lce ≤ 3 ∧ cnt.lceRev = 0 ∧ cnt.ipm = 0 := by
  dsimp only [filterRightMatchPillarProg]
  simp only [count_pLength, count_pExtract, count_pLCE, count_pure, count_ite,
    PillarCounts.zero_lce, PillarCounts.zero_lceRev, PillarCounts.zero_ipm,
    apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev,
    apply_ite PillarCounts.ipm]
  repeat (first | split_ifs | omega)

private theorem isPeriod_of_lcpLen_drop [DecidableEq α] {U : List α} {a d : ℕ}
    (hd : 0 < d) (had : a + d ≤ U.length) :
    let rU := List.lcpLen (slice U a U.length) (slice U (a + d) U.length)
    a + d + rU ≤ U.length ∧
    IsPeriod (slice U a (a + d + rU)) d ∧
    (a + d + rU < U.length → U[a + rU]? ≠ U[a + d + rU]?) := by
  intro rU
  have hle_len : rU ≤ U.length - (a + d) := by
    have h1 := (List.le_lcpLen_iff.mp (le_rfl : rU ≤ rU)).2.1
    rwa [slice_length U le_rfl] at h1
  have heU_le : a + d + rU ≤ U.length := by omega
  have htake : (slice U a U.length).take rU = (slice U (a + d) U.length).take rU :=
    (List.le_lcpLen_iff.mp le_rfl).2.2
  have hper : IsPeriod (slice U a (a + d + rU)) d := by
    refine ⟨hd, fun i hi => ?_⟩
    rw [slice_length U heU_le] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hget := congrArg (fun l => l[i]?) htake
    rw [List.getElem?_take, List.getElem?_take, ite_eq_left (by omega), ite_eq_left (by omega),
      slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
    simpa only [Nat.add_assoc, Nat.add_comm d i] using hget
  refine ⟨heU_le, hper, fun hlt => ?_⟩
  have hrU_lt1 : rU < (slice U a U.length).length := by rw [slice_length U le_rfl]; omega
  have hrU_lt2 : rU < (slice U (a + d) U.length).length := by rw [slice_length U le_rfl]; omega
  have hne : (slice U a U.length)[rU]? ≠ (slice U (a + d) U.length)[rU]? := by
    intro heq
    have hsucc : rU + 1 ≤ rU := by
      rw [List.le_lcpLen_iff]
      refine ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_take, List.getElem?_take]
      split_ifs with hk
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | rfl
        · have hget := congrArg (fun l => l[k]?) htake
          rwa [List.getElem?_take, List.getElem?_take, ite_eq_left hk', ite_eq_left hk'] at hget
        · exact heq
      · rfl
    omega
  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hne
  exact hne

private theorem sub_le_lcpLen_of_isPeriod [DecidableEq α] {U : List α} {a e d : ℕ}
    (he : e ≤ U.length) (had : a + d ≤ e) (hper : IsPeriod (slice U a e) d) :
    e - (a + d) ≤ List.lcpLen (slice U a U.length) (slice U (a + d) U.length) := by
  rw [List.le_lcpLen_iff, slice_length U le_rfl, slice_length U le_rfl]
  refine ⟨by omega, by omega, ?_⟩
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hk
  · rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hstep := hper.2 k (by rw [slice_length U he]; omega)
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hstep
    simpa only [Nat.add_assoc, Nat.add_comm d k] using hstep
  · rfl

private theorem lcpLen_slice_iff_eq [DecidableEq α] {U V : List α} {j : ℕ}
    (_ : j ≤ U.length) (hfit : U.length - j ≤ V.length) :
    U.length - j ≤ List.lcpLen (slice U j U.length) V ↔
      slice U j U.length = slice V 0 (U.length - j) := by
  rw [List.le_lcpLen_iff, slice_length U le_rfl]
  constructor
  · rintro ⟨_, _, htake⟩
    have hlen : (slice U j U.length).length = U.length - j := slice_length U le_rfl
    have h1 : (slice U j U.length).take (U.length - j) = slice U j U.length := by
      rw [← hlen]; exact List.take_length
    rw [h1] at htake
    simpa only [slice_zero] using htake
  · intro heq
    refine ⟨le_rfl, hfit, ?_⟩
    have hlen : (slice U j U.length).length = U.length - j := slice_length U le_rfl
    have h1 : (slice U j U.length).take (U.length - j) = slice U j U.length := by
      rw [← hlen]; exact List.take_length
    rw [h1, heq, slice_zero]

/-- Soundness and completeness of `filterRightMatchPillarProg` for any valid PILLAR oracle. -/
theorem filterRightMatchPillarProg_spec [DecidableEq α] {r : ℕ} {X : Fin r → List α}
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle)
    {u v : FragmentHandle r} (hu : u.Valid X) (hv : v.Valid X)
    {h : ℕ} (hh : 0 < h) {ap : ArithProg}
    (hstep_pos : 3 ≤ ap.count → 0 < ap.step)
    (hstep_le : 3 ≤ ap.count → ap.step ≤ h)
    (hap : ∀ j, ap.mem j →
      j + h ≤ (u.eval X).length ∧ (u.eval X).length - j ≤ (v.eval X).length ∧
      slice (u.eval X) j (j + h) = slice (v.eval X) 0 h) :
    let res := (evalPillarProg oracle (filterRightMatchPillarProg u v ap)).down
    ∀ j, res.mem j ↔
      ap.mem j ∧ slice (u.eval X) j (u.eval X).length =
        slice (v.eval X) 0 ((u.eval X).length - j) := by
  set U := u.eval X
  set V := v.eval X
  dsimp only [filterRightMatchPillarProg]
  rw [evalPillarProg_pLength, hor.length_spec hu]
  by_cases hc0 : ap.count = 0
  · rw [ite_eq_left hc0, evalPillarProg_pure]
    intro j; rw [ArithProg.mem_iff, ArithProg.mem_iff]; simp [hc0]
  · rw [ite_eq_right hc0]
    by_cases hc1 : ap.count = 1
    · rw [ite_eq_left hc1, evalPillarProg_pExtract, evalPillarProg_pLCE]
      have ha_mem : ap.mem ap.start := ⟨0, by omega, by simp⟩
      obtain ⟨ha_h, ha_fit, _⟩ := hap ap.start ha_mem
      obtain ⟨huS_v, huS_e⟩ := hor.extract_spec hu (by omega : ap.start ≤ U.length) le_rfl
      rw [hor.lce_spec huS_v hv, huS_e]
      by_cases hl : U.length - ap.start ≤ List.lcpLen (slice U ap.start U.length) V
      · rw [ite_eq_left hl, evalPillarProg_pure]
        intro j; rw [ArithProg.mem_singleton_iff]
        constructor
        · rintro rfl; exact ⟨ha_mem, (lcpLen_slice_iff_eq (by omega) ha_fit).mp hl⟩
        · rintro ⟨⟨k, hk, rfl⟩, _⟩; rw [show k = 0 by omega]; simp
      · rw [ite_eq_right hl, evalPillarProg_pure]
        intro j; simp only [ArithProg.mem_empty, false_iff, not_and]
        rintro ⟨k, hk, rfl⟩ hmatch
        have hk0 : k = 0 := by omega
        rw [hk0, zero_mul, add_zero] at hmatch
        exact hl ((lcpLen_slice_iff_eq (by omega) ha_fit).mpr hmatch)
    · rw [ite_eq_right hc1]
      by_cases hc2 : ap.count = 2
      · rw [ite_eq_left hc2, evalPillarProg_pExtract, evalPillarProg_pLCE,
          evalPillarProg_pExtract, evalPillarProg_pLCE]
        have h0_mem : ap.mem ap.start := ⟨0, by omega, by simp⟩
        have h1_mem : ap.mem (ap.start + ap.step) := ⟨1, by omega, by simp⟩
        obtain ⟨h0_h, h0_fit, _⟩ := hap _ h0_mem
        obtain ⟨h1_h, h1_fit, _⟩ := hap _ h1_mem
        obtain ⟨hv0, he0⟩ := hor.extract_spec hu (by omega : ap.start ≤ U.length) le_rfl
        obtain ⟨hv1, he1⟩ := hor.extract_spec hu (by omega : ap.start + ap.step ≤ U.length) le_rfl
        rw [hor.lce_spec hv0 hv, hor.lce_spec hv1 hv, he0, he1]
        have hiff0 := lcpLen_slice_iff_eq (U := U) (V := V) (j := ap.start) (by omega) h0_fit
        have hiff1 := lcpLen_slice_iff_eq (U := U) (V := V) (j := ap.start + ap.step)
          (by omega) h1_fit
        have hmem2 : ∀ j, ap.mem j ↔ j = ap.start ∨ j = ap.start + ap.step := by
          intro j; rw [ArithProg.mem_iff]
          constructor
          · rintro ⟨k, hk, rfl⟩
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, by omega, by simp⟩
            · exact ⟨1, by omega, by simp⟩
        rw [evalPillarProg_if2]
        by_cases hm0 : U.length - ap.start ≤ List.lcpLen (slice U ap.start U.length) V <;>
          by_cases hm1 : U.length - (ap.start + ap.step) ≤
            List.lcpLen (slice U (ap.start + ap.step) U.length) V
        · rw [ite_eq_left ⟨hm0, hm1⟩]
          intro j; rw [hmem2 j]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hiff0.mp hm0⟩
            · exact ⟨Or.inr rfl, hiff1.mp hm1⟩
          · exact And.left
        · rw [ite_eq_right (fun h => hm1 h.2), ite_eq_left hm0]
          intro j; rw [ArithProg.mem_singleton_iff, hmem2 j]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, hiff0.mp hm0⟩
          · rintro ⟨rfl | rfl, hmatch⟩
            · rfl
            · exact absurd (hiff1.mpr hmatch) hm1
        · rw [ite_eq_right (fun h => hm0 h.1), ite_eq_right hm0, ite_eq_left hm1]
          intro j; rw [ArithProg.mem_singleton_iff, hmem2 j]
          constructor
          · rintro rfl; exact ⟨Or.inr rfl, hiff1.mp hm1⟩
          · rintro ⟨rfl | rfl, hmatch⟩
            · exact absurd (hiff0.mpr hmatch) hm0
            · rfl
        · rw [ite_eq_right (fun h => hm0 h.1), ite_eq_right hm0, ite_eq_right hm1]
          intro j; simp only [ArithProg.mem_empty, false_iff, hmem2 j]
          rintro ⟨rfl | rfl, hmatch⟩
          · exact hm0 (hiff0.mpr hmatch)
          · exact hm1 (hiff1.mpr hmatch)
      · rw [ite_eq_right hc2, evalPillarProg_pLength, evalPillarProg_pExtract,
          evalPillarProg_pExtract, evalPillarProg_pLCE, evalPillarProg_pExtract,
          evalPillarProg_pLCE]
        have hc3 : 3 ≤ ap.count := by omega
        set a := ap.start
        set d := ap.step
        set c := ap.count
        have hd_pos : 0 < d := hstep_pos hc3
        have hd_le : d ≤ h := hstep_le hc3
        have ha_mem : ap.mem a := ⟨0, by omega, by simp [a]⟩
        have had_mem : ap.mem (a + d) := ⟨1, by omega, by simp [a, d]⟩
        have hlast_mem : ap.mem (a + (c - 1) * d) := ⟨c - 1, by omega, rfl⟩
        obtain ⟨ha_h, ha_fit, ha_sl⟩ := hap a ha_mem
        obtain ⟨had_h, _, had_sl⟩ := hap (a + d) had_mem
        obtain ⟨hlast_h, _, _⟩ := hap (a + (c - 1) * d) hlast_mem
        rw [hor.length_spec hv]
        obtain ⟨hvA, heA⟩ := hor.extract_spec hu (by omega : a ≤ U.length) le_rfl
        obtain ⟨hvAd, heAd⟩ := hor.extract_spec hu (by omega : a + d ≤ U.length) le_rfl
        obtain ⟨hvD, heD⟩ := hor.extract_spec hv (by omega : d ≤ V.length) le_rfl
        rw [hor.lce_spec hvA hvAd, hor.lce_spec hv hvD, heA, heAd, heD]
        set rU := List.lcpLen (slice U a U.length) (slice U (a + d) U.length)
        set rV := List.lcpLen V (slice V d V.length)
        set eU := a + d + rU
        set eV := d + rV
        obtain ⟨heU_le, hperU, hbrkU⟩ :=
          isPeriod_of_lcpLen_drop (U := U) (a := a) hd_pos (by omega)
        have heV_spec : eV ≤ V.length ∧ IsPeriod (slice V 0 eV) d ∧
            (eV < V.length → V[rV]? ≠ V[d + rV]?) := by
          have h0 := isPeriod_of_lcpLen_drop (U := V) (a := 0) hd_pos (by omega)
          simpa only [slice_zero_length, Nat.zero_add, rV, eV] using h0
        obtain ⟨heV_le, hperV, hbrkV⟩ := heV_spec
        have hperVh : IsPeriod (slice V 0 h) d := by
          refine ⟨hd_pos, fun i hi => ?_⟩
          rw [slice_length V (by omega)] at hi
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
          have h1 := congrArg (fun l => l[i + d]?) ha_sl
          have h2 := congrArg (fun l => l[i]?) had_sl
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
            ite_eq_left (by omega)] at h1 h2
          rw [show a + (i + d) = a + d + i by omega] at h1
          simpa only [Nat.zero_add] using h2.symm.trans h1
        have hh_le_eV : h ≤ eV := by
          have h1 := sub_le_lcpLen_of_isPeriod (U := V) (a := 0) (e := h) (d := d)
            (by omega) (by omega) hperVh
          simp only [slice_zero_length, Nat.zero_add] at h1
          omega
        have hperU_span : IsPeriod (slice U a (a + (c - 1) * d + h)) d := by
          refine ⟨hd_pos, fun i hi => ?_⟩
          rw [slice_length U hlast_h] at hi
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
          let k := min (i / d) (c - 1)
          have hk_lt : k < c := by omega
          have hmemk : ap.mem (a + k * d) := ⟨k, hk_lt, rfl⟩
          obtain ⟨_, _, hslk⟩ := hap (a + k * d) hmemk
          have hkd_le : k * d ≤ i := by
            have h1 : k ≤ i / d := min_le_left _ _
            calc k * d ≤ (i / d) * d := Nat.mul_le_mul_right d h1
              _ ≤ i := Nat.div_mul_le_self i d
          by_cases hk_last : k < c - 1
          · have hk_eq : k = i / d := by dsimp only [k] at hk_last ⊢; omega
            have hi_sub_lt : i - k * d < d := by
              have hdm := Nat.div_add_mod i d
              have hml := Nat.mod_lt i hd_pos
              rw [Nat.mul_comm, ← hk_eq] at hdm
              omega
            have hmemk1 : ap.mem (a + (k + 1) * d) := ⟨k + 1, by omega, rfl⟩
            obtain ⟨_, _, hslk1⟩ := hap (a + (k + 1) * d) hmemk1
            have h1 := congrArg (fun l => l[i - k * d]?) hslk
            have h2 := congrArg (fun l => l[i - k * d]?) hslk1
            rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
              ite_eq_left (by omega)] at h1 h2
            have e1 : a + k * d + (i - k * d) = a + i := by omega
            have e2 : a + (k + 1) * d + (i - k * d) = a + (i + d) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [e1] at h1; rw [e2] at h2
            exact h1.trans h2.symm
          · have hk_eq : k = c - 1 := by omega
            have hk_mul : k * d = (c - 1) * d := by rw [hk_eq]
            have hi_sub : i - k * d + d < h := by omega
            have h1 := congrArg (fun l => l[i - k * d]?) hslk
            have h2 := congrArg (fun l => l[i - k * d + d]?) hslk
            rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
              ite_eq_left (by omega)] at h1 h2
            have e1 : a + k * d + (i - k * d) = a + i := by omega
            have e2 : a + k * d + (i - k * d + d) = a + (i + d) := by omega
            rw [e1] at h1; rw [e2] at h2
            have hvstep := hperVh.2 (i - k * d) (by rw [slice_length V (by omega)]; omega)
            rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
              ite_eq_left (by omega)] at hvstep
            exact h1.trans (hvstep.trans h2.symm)
        have hspan_le_eU : a + (c - 1) * d + h ≤ eU := by
          have h1 := sub_le_lcpLen_of_isPeriod (U := U) (a := a) (e := a + (c - 1) * d + h)
            (d := d) hlast_h
            (by have : 1 * d ≤ (c - 1) * d := Nat.mul_le_mul_right d (by omega); omega)
            hperU_span
          omega
        by_cases heU_full : eU = U.length
        · rw [ite_eq_left heU_full]
          have hperU_full : IsPeriod (slice U a U.length) d := by
            have he' : a + d + rU = U.length := heU_full
            rwa [he'] at hperU
          have hmatch_iff : ∀ j, ap.mem j →
              (slice U j U.length = slice V 0 (U.length - j) ↔ U.length ≤ j + eV) := by
            intro j hj
            obtain ⟨hj_h, hj_fit, hj_sl⟩ := hap j hj
            have hja : a ≤ j := by obtain ⟨k, _, rfl⟩ := hj; omega
            constructor
            · intro heq
              by_contra hlt
              have heV_lt_len : eV < U.length - j := by omega
              have hneV : V[rV]? ≠ V[d + rV]? := hbrkV (by omega)
              have h1 := congrArg (fun l => l[rV]?) heq
              have h2 := congrArg (fun l => l[d + rV]?) heq
              rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                ite_eq_left (by omega)] at h1 h2
              have hstep := hperU_full.2 (j - a + rV) (by rw [slice_length U le_rfl]; omega)
              rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                ite_eq_left (by omega)] at hstep
              have e1 : a + (j - a + rV) = j + rV := by omega
              have e2 : a + (j - a + rV + d) = j + (d + rV) := by omega
              rw [e1, e2] at hstep
              simp only [Nat.zero_add] at h1 h2
              exact hneV (h1.symm.trans (hstep.trans h2))
            · intro hle
              apply slice_eq_of_getElem? (by omega)
              intro m hm
              have hmod_lt : m % d < d := Nat.mod_lt m hd_pos
              have hU_per := isPeriod_mod_eq hperU_full (i := j - a + m) (j := j - a + m % d)
                (by rw [slice_length U le_rfl]; omega)
                (by rw [slice_length U le_rfl]; omega) (by
                  rw [Nat.add_mod, Nat.add_mod (j - a) (m % d), Nat.mod_mod])
              rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                ite_eq_left (by omega)] at hU_per
              have hV_per := isPeriod_mod_eq hperV (i := m) (j := m % d)
                (by rw [slice_length V heV_le]; omega)
                (by rw [slice_length V heV_le]; omega) (by rw [Nat.mod_mod])
              rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                ite_eq_left (by omega)] at hV_per
              have hbase := congrArg (fun l => l[m % d]?) hj_sl
              rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                ite_eq_left (by omega)] at hbase
              have e1 : a + (j - a + m) = j + m := by omega
              have e2 : a + (j - a + m % d) = j + m % d := by omega
              rw [e1, e2] at hU_per
              simp only [Nat.zero_add] at hV_per hbase ⊢
              exact hU_per.trans (hbase.trans hV_per.symm)
          set thresh := U.length - eV
          set k0 := if thresh ≤ a then 0 else (thresh - a + d - 1) / d
          have hk0_iff : ∀ k, k0 ≤ k ↔ U.length ≤ a + k * d + eV := by
            intro k
            dsimp only [k0]
            by_cases hta : thresh ≤ a
            · rw [ite_eq_left hta]; omega
            · rw [ite_eq_right hta]
              have hdm := Nat.div_add_mod (thresh - a + d - 1) d
              have hml := Nat.mod_lt (thresh - a + d - 1) hd_pos
              rw [Nat.mul_comm] at hdm
              constructor
              · intro hle; have := Nat.mul_le_mul_right d hle; omega
              · intro hle
                by_contra hlt
                have hle1 : k + 1 ≤ (thresh - a + d - 1) / d := by omega
                have hmul := Nat.mul_le_mul_right d hle1
                rw [Nat.add_mul, Nat.one_mul] at hmul
                omega
          by_cases hk0_lt : k0 < c
          · rw [ite_eq_left hk0_lt, evalPillarProg_pure]
            intro j
            constructor
            · rintro ⟨m, hm, rfl⟩
              dsimp only at hm ⊢
              have hj_mem : ap.mem (a + (k0 + m) * d) := ⟨k0 + m, by omega, rfl⟩
              have heq_j : a + k0 * d + m * d = a + (k0 + m) * d := by rw [Nat.add_mul]; omega
              rw [heq_j]
              exact ⟨hj_mem, (hmatch_iff _ hj_mem).mpr ((hk0_iff (k0 + m)).mp (by omega))⟩
            · rintro ⟨hj_mem, hmatch⟩
              change ∃ k < c, j = a + k * d at hj_mem
              obtain ⟨k, hk, rfl⟩ := hj_mem
              have hk0_le : k0 ≤ k := (hk0_iff k).mpr ((hmatch_iff _ ⟨k, hk, rfl⟩).mp hmatch)
              refine ⟨k - k0, by dsimp only; omega, ?_⟩
              dsimp only
              have : (k - k0) * d + k0 * d = k * d := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hk0_le]
              omega
          · rw [ite_eq_right hk0_lt, evalPillarProg_pure]
            intro j; simp only [ArithProg.mem_empty, false_iff, not_and]
            rintro hj_mem hmatch
            change ∃ k < c, j = a + k * d at hj_mem
            obtain ⟨k, hk, rfl⟩ := hj_mem
            have hk0_le : k0 ≤ k := (hk0_iff k).mpr ((hmatch_iff _ ⟨k, hk, rfl⟩).mp hmatch)
            omega
        · rw [ite_eq_right heU_full]
          have heU_lt : eU < U.length := by omega
          have hneU : U[a + rU]? ≠ U[a + d + rU]? := hbrkU heU_lt
          have hunique : ∀ j, ap.mem j →
              slice U j U.length = slice V 0 (U.length - j) →
              eV ≤ eU ∧ j = eU - eV := by
            intro j hj heq
            obtain ⟨hj_h, hj_fit, _⟩ := hap j hj
            change ∃ k < c, j = a + k * d at hj
            obtain ⟨k, hk, rfl⟩ := hj
            have hjeU : a + k * d + h ≤ eU := by
              have : k * d ≤ (c - 1) * d := Nat.mul_le_mul_right d (by omega)
              omega
            have hdiff_eq : eU - (a + k * d) = eV := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hvstep := hperV.2 (eU - (a + k * d) - d)
                  (by rw [slice_length V heV_le]; omega)
                rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                  ite_eq_left (by omega)] at hvstep
                have h1 := congrArg (fun l => l[eU - (a + k * d) - d]?) heq
                have h2 := congrArg (fun l => l[eU - (a + k * d)]?) heq
                rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                  ite_eq_left (by omega)] at h1 h2
                have e1 : a + k * d + (eU - (a + k * d) - d) = a + rU := by omega
                have e2 : a + k * d + (eU - (a + k * d)) = a + d + rU := by omega
                have e3 : eU - (a + k * d) - d + d = eU - (a + k * d) := by omega
                rw [e1] at h1; rw [e2] at h2; rw [e3] at hvstep
                simp only [Nat.zero_add] at h1 h2 hvstep
                exact hneU (h1.trans (hvstep.trans h2.symm))
              · have hneV : V[rV]? ≠ V[d + rV]? := hbrkV (by omega)
                have h1 := congrArg (fun l => l[rV]?) heq
                have h2 := congrArg (fun l => l[d + rV]?) heq
                rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                  ite_eq_left (by omega)] at h1 h2
                have heU_le' : a + d + rU ≤ U.length := heU_le
                have hustep := hperU.2 (k * d + rV) (by rw [slice_length U heU_le']; omega)
                rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                  ite_eq_left (by omega)] at hustep
                have e1 : a + (k * d + rV) = a + k * d + rV := by omega
                have e2 : a + (k * d + rV + d) = a + k * d + (d + rV) := by omega
                rw [e1, e2] at hustep
                simp only [Nat.zero_add] at h1 h2
                exact hneV (h1.symm.trans (hustep.trans h2))
            exact ⟨by omega, by omega⟩
          by_cases hle_ev : eV ≤ eU
          · rw [ite_eq_left hle_ev]
            set jStar := eU - eV
            by_cases hmemStar : ap.memDec jStar = true
            · rw [ite_eq_left hmemStar, evalPillarProg_pExtract, evalPillarProg_pLCE]
              have hjS_mem : ap.mem jStar := (ArithProg.memDec_eq_true ap jStar).mp hmemStar
              obtain ⟨hjS_h, hjS_fit, _⟩ := hap jStar hjS_mem
              obtain ⟨hvS, heS⟩ := hor.extract_spec hu (by omega : jStar ≤ U.length) le_rfl
              rw [hor.lce_spec hvS hv, heS]
              by_cases hlS : U.length - jStar ≤ List.lcpLen (slice U jStar U.length) V
              · rw [ite_eq_left hlS, evalPillarProg_pure]
                intro j; rw [ArithProg.mem_singleton_iff]
                constructor
                · rintro rfl; exact ⟨hjS_mem, (lcpLen_slice_iff_eq (by omega) hjS_fit).mp hlS⟩
                · rintro ⟨hj_mem, hmatch⟩; exact (hunique j hj_mem hmatch).2
              · rw [ite_eq_right hlS, evalPillarProg_pure]
                intro j; simp only [ArithProg.mem_empty, false_iff, not_and]
                intro hj_mem hmatch
                have hjeq := (hunique j hj_mem hmatch).2
                subst hjeq
                exact hlS ((lcpLen_slice_iff_eq (by omega) hjS_fit).mpr hmatch)
            · rw [ite_eq_right hmemStar, evalPillarProg_pure]
              intro j; simp only [ArithProg.mem_empty, false_iff, not_and]
              intro hj_mem hmatch
              have hjeq := (hunique j hj_mem hmatch).2
              rw [hjeq] at hj_mem
              exact hmemStar ((ArithProg.memDec_eq_true ap jStar).mpr hj_mem)
          · rw [ite_eq_right hle_ev, evalPillarProg_pure]
            intro j; simp only [ArithProg.mem_empty, false_iff, not_and]
            intro hj_mem hmatch
            exact hle_ev (hunique j hj_mem hmatch).1

/-- When the input progression has at most `2` elements, `filterRightMatchPillarProg` outputs a
progression with at most `2` elements. -/
theorem filterRightMatchPillarProg_count_le_two {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (u v : FragmentHandle r) {ap : ArithProg} (hle : ap.count ≤ 2) :
    (evalPillarProg oracle (filterRightMatchPillarProg u v ap)).down.count ≤ 2 := by
  dsimp only [filterRightMatchPillarProg]
  rw [evalPillarProg_pLength]
  rcases (show ap.count = 0 ∨ ap.count = 1 ∨ ap.count = 2 by omega) with hc | hc | hc
  · rw [ite_eq_left hc, evalPillarProg_pure]; simp
  · rw [ite_eq_right (by omega : ap.count ≠ 0), ite_eq_left hc,
      evalPillarProg_pExtract, evalPillarProg_pLCE]
    split_ifs <;> rw [evalPillarProg_pure] <;> simp
  · rw [ite_eq_right (by omega : ap.count ≠ 0), ite_eq_right (by omega : ap.count ≠ 1),
      ite_eq_left hc, evalPillarProg_pExtract, evalPillarProg_pLCE,
      evalPillarProg_pExtract, evalPillarProg_pLCE]
    split_ifs <;> (rw [evalPillarProg_pure]; simp [hc])

/-- Whenever `3 ≤ ap.count` and `filterRightMatchPillarProg` outputs a progression of size `≥ 3`,
its step equals `ap.step`. -/
theorem filterRightMatchPillarProg_step_of_three_le {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (u v : FragmentHandle r) {ap : ArithProg} (hc : 3 ≤ ap.count)
    (h3 : 3 ≤ (evalPillarProg oracle (filterRightMatchPillarProg u v ap)).down.count) :
    (evalPillarProg oracle (filterRightMatchPillarProg u v ap)).down.step = ap.step := by
  dsimp only [filterRightMatchPillarProg] at h3 ⊢
  rw [evalPillarProg_pLength, ite_eq_right (by omega : ap.count ≠ 0),
    ite_eq_right (by omega : ap.count ≠ 1), ite_eq_right (by omega : ap.count ≠ 2),
    evalPillarProg_pLength, evalPillarProg_pExtract, evalPillarProg_pExtract,
    evalPillarProg_pLCE, evalPillarProg_pExtract, evalPillarProg_pLCE] at h3 ⊢
  split_ifs at h3 ⊢
  · rw [evalPillarProg_pure]
  · rw [evalPillarProg_pure] at h3; simp at h3
  · rw [evalPillarProg_pure]
  · rw [evalPillarProg_pure] at h3; simp at h3
  · rw [evalPillarProg_pExtract, evalPillarProg_pLCE] at h3 ⊢
    split_ifs at h3 ⊢ <;> (rw [evalPillarProg_pure] at h3; simp at h3)
  · rw [evalPillarProg_pure] at h3; simp at h3
  · rw [evalPillarProg_pure] at h3; simp at h3

end RightFilter

section LeftFilter

variable {α : Type u}

/-- `O(1)`-LCE/LCE^R PILLAR filter for left-extension (rotation wrap-around) matches:
given equal-length valid handles `u, v` (`|U| = |V| = ℓ`) and an arithmetic progression `ap`
of shifts `Δ ≤ ℓ` such that when `ap.count ≥ 3`, `ap.step > 0` and `slice U ap.start (ap.start +
(ap.count - 1) * ap.step)` has period `ap.step`, returns a single `ArithProg` containing exactly
`{Δ ∈ ap | slice U 0 Δ = slice V (ℓ - Δ) ℓ}` using at most `5` `LCE`/`LCE^R` queries. -/
@[expose] def filterLeftMatchPillarProg {r : ℕ} (u v : FragmentHandle r)
    (ap : ArithProg) : (PillarF α r).FreeM (ULift.{u} ArithProg) :=
  pLength u fun ℓ =>
  if ap.count = 0 then
    .pure (ULift.up ArithProg.empty)
  else if ap.count = 1 then
    let Δ0 := ap.start
    pExtract u 0 Δ0 fun uP =>
    pExtract v (ℓ - Δ0) ℓ fun vS =>
    pLCE uP vS fun l =>
    if Δ0 ≤ l then .pure (ULift.up (ArithProg.singleton Δ0 ap.step))
    else .pure (ULift.up ArithProg.empty)
  else if ap.count = 2 then
    let Δ0 := ap.start
    let Δ1 := ap.start + ap.step
    pExtract u 0 Δ0 fun uP0 =>
    pExtract v (ℓ - Δ0) ℓ fun vS0 =>
    pLCE uP0 vS0 fun l0 =>
    pExtract u 0 Δ1 fun uP1 =>
    pExtract v (ℓ - Δ1) ℓ fun vS1 =>
    pLCE uP1 vS1 fun l1 =>
    let ok0 := decide (Δ0 ≤ l0)
    let ok1 := decide (Δ1 ≤ l1)
    if ok0 && ok1 then .pure (ULift.up ap)
    else if ok0 then .pure (ULift.up (ArithProg.singleton Δ0 ap.step))
    else if ok1 then .pure (ULift.up (ArithProg.singleton Δ1 ap.step))
    else .pure (ULift.up ArithProg.empty)
  else
    let a := ap.start
    let d := ap.step
    let c := ap.count
    let b := a + (c - 1) * d
    pExtract u 0 a fun uP0 =>
    pExtract v (ℓ - a) ℓ fun vS0 =>
    pLCE uP0 vS0 fun l0 =>
    pExtract u (b - d) b fun uBlk =>
    pExtract v (ℓ - d) ℓ fun vBlk =>
    pLCE uBlk vBlk fun lBlk =>
    if lBlk < d then
      if a ≤ l0 then .pure (ULift.up (ArithProg.singleton a d))
      else .pure (ULift.up ArithProg.empty)
    else
      pExtract u 0 b fun uPref =>
      pExtract u 0 (b - d) fun uPrefD =>
      pLCERev uPref uPrefD fun lU =>
      pExtract v 0 (ℓ - d) fun vPrefD =>
      pLCERev v vPrefD fun lV =>
      let sU := b - d - lU
      let sV := ℓ - d - lV
      if sU = 0 then
        let lim := ℓ - sV
        if lim < a then .pure (ULift.up ArithProg.empty)
        else .pure (ULift.up ⟨a, d, min c ((lim - a) / d + 1)⟩)
      else
        let ΔStar := sU + (ℓ - sV)
        let tail : ArithProg := ⟨a + d, d, c - 1⟩
        if tail.memDec ΔStar then
          pExtract u 0 ΔStar fun uPS =>
          pExtract v (ℓ - ΔStar) ℓ fun vSS =>
          pLCE uPS vSS fun lStar =>
          let ok0 := decide (a ≤ l0)
          let okS := decide (ΔStar ≤ lStar)
          if ok0 && okS then .pure (ULift.up ⟨a, ΔStar - a, 2⟩)
          else if ok0 then .pure (ULift.up (ArithProg.singleton a d))
          else if okS then .pure (ULift.up (ArithProg.singleton ΔStar d))
          else .pure (ULift.up ArithProg.empty)
        else if a ≤ l0 then .pure (ULift.up (ArithProg.singleton a d))
        else .pure (ULift.up ArithProg.empty)

/-- Exact operation-count bound for `filterLeftMatchPillarProg`: at most `3` `LCE`, `2` `LCE^R`,
and `0` `IPM` queries (`≤ 5` total LCE/LCE^R queries) on every input and oracle. -/
theorem filterLeftMatchPillarProg_counts {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c)
    (u v : FragmentHandle r) (ap : ArithProg) :
    let cnt := countPillarOps oracle (filterLeftMatchPillarProg u v ap)
    cnt.lce ≤ 3 ∧ cnt.lceRev ≤ 2 ∧ cnt.ipm = 0 := by
  dsimp only [filterLeftMatchPillarProg]
  rw [count_pLength]; dsimp only
  by_cases h0 : ap.count = 0
  · rw [ite_eq_left h0, count_pure]; simp
  · rw [ite_eq_right h0]
    by_cases h1 : ap.count = 1
    · rw [ite_eq_left h1]
      simp only [count_pExtract, count_pLCE, count_pure, count_ite,
        PillarCounts.zero_lce, PillarCounts.zero_lceRev, PillarCounts.zero_ipm,
        apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev, apply_ite PillarCounts.ipm]
      split_ifs <;> omega
    · rw [ite_eq_right h1]
      by_cases h2 : ap.count = 2
      · rw [ite_eq_left h2]
        simp only [count_pExtract, count_pLCE, count_pure, count_ite,
          PillarCounts.zero_lce, PillarCounts.zero_lceRev, PillarCounts.zero_ipm,
          apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev, apply_ite PillarCounts.ipm]
        repeat (first | split_ifs | omega)
      · rw [ite_eq_right h2]
        rw [count_pExtract, count_pExtract, count_pLCE, count_pExtract, count_pExtract, count_pLCE]
        dsimp only
        by_cases hblk : (oracle (.lce (oracle (.extract u (ap.start + (ap.count - 1) * ap.step -
            ap.step) (ap.start + (ap.count - 1) * ap.step))).down
            (oracle (.extract v ((oracle (.length u)).down - ap.step)
              (oracle (.length u)).down)).down)).down < ap.step
        · rw [ite_eq_left hblk]
          simp only [count_pure, count_ite,
            PillarCounts.zero_lce, PillarCounts.zero_lceRev, PillarCounts.zero_ipm,
            apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev, apply_ite PillarCounts.ipm]
          split_ifs <;> omega
        · rw [ite_eq_right hblk]
          rw [count_pExtract, count_pExtract, count_pLCERev, count_pExtract, count_pLCERev]
          dsimp only
          set sU0 := ap.start + (ap.count - 1) * ap.step - ap.step -
            (oracle (.lceRev (oracle (.extract u 0 (ap.start + (ap.count - 1) * ap.step))).down
              (oracle (.extract u 0 (ap.start + (ap.count - 1) * ap.step - ap.step))).down)).down
          by_cases hsU : sU0 = 0
          · rw [ite_eq_left hsU]
            simp only [count_pure, count_ite,
              PillarCounts.zero_lce, PillarCounts.zero_lceRev, PillarCounts.zero_ipm,
              apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev, apply_ite PillarCounts.ipm]
            split_ifs <;> omega
          · rw [ite_eq_right hsU]
            set ℓ0 := (oracle (.length u)).down
            set sV0 := ℓ0 - ap.step - (oracle (.lceRev v
              (oracle (.extract v 0 (ℓ0 - ap.step))).down)).down
            by_cases hmS : (ArithProg.mk (ap.start + ap.step) ap.step (ap.count - 1)).memDec
                (sU0 + (ℓ0 - sV0)) = true
            · rw [ite_eq_left hmS]
              simp only [count_pExtract, count_pLCE, count_pure, count_ite,
                PillarCounts.zero_lce, PillarCounts.zero_lceRev, PillarCounts.zero_ipm,
                apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev,
                apply_ite PillarCounts.ipm]
              repeat (first | split_ifs | omega)
            · rw [ite_eq_right hmS]
              simp only [count_pure, count_ite,
                PillarCounts.zero_lce, PillarCounts.zero_lceRev, PillarCounts.zero_ipm,
                apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev,
                apply_ite PillarCounts.ipm]
              split_ifs <;> omega

private theorem lcpLen_prefix_suffix_iff [DecidableEq α] {U V : List α} {Δ : ℕ}
    (hlen : U.length = V.length) (hΔ : Δ ≤ U.length) :
    Δ ≤ List.lcpLen (slice U 0 Δ) (slice V (U.length - Δ) U.length) ↔
      slice U 0 Δ = slice V (U.length - Δ) U.length := by
  rw [List.le_lcpLen_iff, slice_length U hΔ, slice_length V (by omega)]
  constructor
  · rintro ⟨_, _, htake⟩
    have h1 : (slice U 0 Δ).take Δ = slice U 0 Δ := by
      have hl : (slice U 0 Δ).length = Δ := by rw [slice_length U hΔ]; omega
      simpa only [hl] using (List.take_length (l := slice U 0 Δ))
    have h2 : (slice V (U.length - Δ) U.length).take Δ = slice V (U.length - Δ) U.length := by
      have hl : (slice V (U.length - Δ) U.length).length = Δ := by
        rw [slice_length V (by omega)]; omega
      simpa only [hl] using (List.take_length (l := slice V (U.length - Δ) U.length))
    rwa [h1, h2] at htake
  · intro heq; refine ⟨by omega, by omega, ?_⟩; rw [heq]

private theorem isPeriod_of_lcpLen_reverse [DecidableEq α] {U : List α} {b d : ℕ}
    (hd : 0 < d) (hdb : d ≤ b) (hb : b ≤ U.length) :
    let lU := List.lcpLen (slice U 0 b).reverse (slice U 0 (b - d)).reverse
    lU ≤ b - d ∧
    IsPeriod (slice U (b - d - lU) b) d ∧
    (0 < b - d - lU → U[b - d - lU - 1]? ≠ U[b - d - lU - 1 + d]?) := by
  intro lU
  have hl1 : (slice U 0 b).length = b := by rw [slice_length U hb]; omega
  have hl2 : (slice U 0 (b - d)).length = b - d := by rw [slice_length U (by omega)]; omega
  have hle : lU ≤ b - d := by
    have h1 := (List.le_lcpLen_iff.mp (le_rfl : lU ≤ lU)).2.1
    rwa [List.length_reverse, hl2] at h1
  have htake : (slice U 0 b).reverse.take lU = (slice U 0 (b - d)).reverse.take lU :=
    (List.le_lcpLen_iff.mp le_rfl).2.2
  have hrev_get : ∀ {m k : ℕ}, m ≤ U.length → k < m →
      (slice U 0 m).reverse[k]? = U[m - 1 - k]? := by
    intro m k hm hk
    have hml : (slice U 0 m).length = m := by rw [slice_length U hm]; omega
    rw [List.getElem?_reverse (by omega), hml, slice_getElem?, ite_eq_left (by omega), Nat.zero_add]
  have hper : IsPeriod (slice U (b - d - lU) b) d := by
    refine ⟨hd, fun i hi => ?_⟩
    rw [slice_length U hb] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    let k := lU - 1 - i
    have hk : k < lU := by omega
    have hget := congrArg (fun l => l[k]?) htake
    rw [List.getElem?_take, List.getElem?_take, ite_eq_left hk, ite_eq_left hk,
      hrev_get hb (by omega), hrev_get (by omega) (by omega)] at hget
    have e1 : b - 1 - k = b - d - lU + (i + d) := by omega
    have e2 : b - d - 1 - k = b - d - lU + i := by omega
    rw [e1, e2] at hget
    exact hget.symm
  refine ⟨hle, hper, fun hpos => ?_⟩
  have hne : (slice U 0 b).reverse[lU]? ≠ (slice U 0 (b - d)).reverse[lU]? := by
    intro heq
    have hsucc : lU + 1 ≤ lU := by
      rw [List.le_lcpLen_iff, List.length_reverse, List.length_reverse, hl1, hl2]
      refine ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_take, List.getElem?_take]
      split_ifs with hk
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | rfl
        · have hget := congrArg (fun l => l[k]?) htake
          rwa [List.getElem?_take, List.getElem?_take, ite_eq_left hk', ite_eq_left hk'] at hget
        · exact heq
      · rfl
    omega
  rw [hrev_get hb (by omega), hrev_get (by omega) (by omega)] at hne
  have e1 : b - 1 - lU = b - d - lU - 1 + d := by omega
  have e2 : b - d - 1 - lU = b - d - lU - 1 := by omega
  rw [e1, e2] at hne
  exact fun h => hne h.symm

private theorem sub_le_lcpLen_reverse_of_isPeriod [DecidableEq α] {U : List α} {a b d : ℕ}
    (hb : b ≤ U.length) (had : a + d ≤ b) (hper : IsPeriod (slice U a b) d) :
    b - d - a ≤ List.lcpLen (slice U 0 b).reverse (slice U 0 (b - d)).reverse := by
  have hl1 : (slice U 0 b).length = b := by rw [slice_length U hb]; omega
  have hl2 : (slice U 0 (b - d)).length = b - d := by rw [slice_length U (by omega)]; omega
  rw [List.le_lcpLen_iff, List.length_reverse, List.length_reverse, hl1, hl2]
  refine ⟨by omega, by omega, ?_⟩
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hk
  · rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega), hl1, hl2,
      slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega),
      Nat.zero_add, Nat.zero_add]
    have hstep := hper.2 (b - d - 1 - k - a) (by rw [slice_length U hb]; omega)
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hstep
    have e1 : a + (b - d - 1 - k - a) = b - d - 1 - k := by omega
    have e2 : a + (b - d - 1 - k - a + d) = b - 1 - k := by omega
    rw [e1, e2] at hstep
    exact hstep.symm
  · rfl

/-- Soundness and completeness of `filterLeftMatchPillarProg` for any valid PILLAR oracle. -/
theorem filterLeftMatchPillarProg_spec [DecidableEq α] {r : ℕ} {X : Fin r → List α}
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle)
    {u v : FragmentHandle r} (hu : u.Valid X) (hv : v.Valid X)
    (heqLen : (u.eval X).length = (v.eval X).length)
    {ap : ArithProg}
    (hle : ∀ Δ, ap.mem Δ → Δ ≤ (u.eval X).length)
    (hstep_pos : 3 ≤ ap.count → 0 < ap.step)
    (hper_span : 3 ≤ ap.count →
      IsPeriod (slice (u.eval X) ap.start (ap.start + (ap.count - 1) * ap.step)) ap.step) :
    let res := (evalPillarProg oracle (filterLeftMatchPillarProg u v ap)).down
    ∀ Δ, res.mem Δ ↔
      ap.mem Δ ∧ slice (u.eval X) 0 Δ =
        slice (v.eval X) ((u.eval X).length - Δ) (u.eval X).length := by
  set U := u.eval X
  set V := v.eval X
  set ℓ := U.length
  have hVlen : (v.eval X).length = ℓ := heqLen.symm
  dsimp only [filterLeftMatchPillarProg]
  rw [evalPillarProg_pLength, hor.length_spec hu]
  by_cases hc0 : ap.count = 0
  · rw [ite_eq_left hc0, evalPillarProg_pure]
    intro Δ; rw [ArithProg.mem_iff, ArithProg.mem_iff]; simp [hc0]
  · rw [ite_eq_right hc0]
    by_cases hc1 : ap.count = 1
    · rw [ite_eq_left hc1, evalPillarProg_pExtract, evalPillarProg_pExtract, evalPillarProg_pLCE]
      have h0_mem : ap.mem ap.start := ⟨0, by omega, by simp⟩
      have h0_le : ap.start ≤ ℓ := hle _ h0_mem
      obtain ⟨hvU, heU⟩ := hor.extract_spec hu (Nat.zero_le _) h0_le
      obtain ⟨hvV, heV⟩ := hor.extract_spec hv (by omega : ℓ - ap.start ≤ ℓ) (by omega)
      rw [hor.lce_spec hvU hvV, heU, heV]
      have hiff0 := lcpLen_prefix_suffix_iff heqLen h0_le
      by_cases hok : ap.start ≤ List.lcpLen (slice U 0 ap.start) (slice V (ℓ - ap.start) ℓ)
      · rw [ite_eq_left hok, evalPillarProg_pure]
        intro Δ; rw [ArithProg.mem_singleton_iff]
        constructor
        · rintro rfl; exact ⟨h0_mem, hiff0.mp hok⟩
        · rintro ⟨⟨k, hk, rfl⟩, _⟩; rw [show k = 0 by omega]; simp
      · rw [ite_eq_right hok, evalPillarProg_pure]
        intro Δ; simp only [ArithProg.mem_empty, false_iff, not_and]
        rintro ⟨k, hk, rfl⟩ hmatch
        have hk0 : k = 0 := by omega
        rw [hk0, zero_mul, add_zero] at hmatch
        exact hok (hiff0.mpr hmatch)
    · rw [ite_eq_right hc1]
      by_cases hc2 : ap.count = 2
      · rw [ite_eq_left hc2, evalPillarProg_pExtract, evalPillarProg_pExtract,
          evalPillarProg_pLCE, evalPillarProg_pExtract, evalPillarProg_pExtract,
          evalPillarProg_pLCE]
        have h0_mem : ap.mem ap.start := ⟨0, by omega, by simp⟩
        have h1_mem : ap.mem (ap.start + ap.step) := ⟨1, by omega, by simp⟩
        have h0_le : ap.start ≤ ℓ := hle _ h0_mem
        have h1_le : ap.start + ap.step ≤ ℓ := hle _ h1_mem
        obtain ⟨hvU0, heU0⟩ := hor.extract_spec hu (Nat.zero_le _) h0_le
        obtain ⟨hvV0, heV0⟩ := hor.extract_spec hv (by omega : ℓ - ap.start ≤ ℓ) (by omega)
        obtain ⟨hvU1, heU1⟩ := hor.extract_spec hu (Nat.zero_le _) h1_le
        obtain ⟨hvV1, heV1⟩ := hor.extract_spec hv (by omega : ℓ - (ap.start + ap.step) ≤ ℓ)
          (by omega)
        rw [hor.lce_spec hvU0 hvV0, hor.lce_spec hvU1 hvV1, heU0, heV0, heU1, heV1]
        have hiff0 := lcpLen_prefix_suffix_iff heqLen h0_le
        have hiff1 := lcpLen_prefix_suffix_iff heqLen h1_le
        have hmem2 : ∀ Δ, ap.mem Δ ↔ Δ = ap.start ∨ Δ = ap.start + ap.step := by
          intro Δ; rw [ArithProg.mem_iff]
          constructor
          · rintro ⟨k, hk, rfl⟩
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, by omega, by simp⟩
            · exact ⟨1, by omega, by simp⟩
        rw [evalPillarProg_if2]
        by_cases hm0 : ap.start ≤ List.lcpLen (slice U 0 ap.start) (slice V (ℓ - ap.start) ℓ) <;>
          by_cases hm1 : ap.start + ap.step ≤
            List.lcpLen (slice U 0 (ap.start + ap.step)) (slice V (ℓ - (ap.start + ap.step)) ℓ)
        · rw [ite_eq_left ⟨hm0, hm1⟩]
          intro Δ; rw [hmem2 Δ]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hiff0.mp hm0⟩
            · exact ⟨Or.inr rfl, hiff1.mp hm1⟩
          · exact And.left
        · rw [ite_eq_right (fun h => hm1 h.2), ite_eq_left hm0]
          intro Δ; rw [ArithProg.mem_singleton_iff, hmem2 Δ]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, hiff0.mp hm0⟩
          · rintro ⟨rfl | rfl, hmatch⟩
            · rfl
            · exact absurd (hiff1.mpr hmatch) hm1
        · rw [ite_eq_right (fun h => hm0 h.1), ite_eq_right hm0, ite_eq_left hm1]
          intro Δ; rw [ArithProg.mem_singleton_iff, hmem2 Δ]
          constructor
          · rintro rfl; exact ⟨Or.inr rfl, hiff1.mp hm1⟩
          · rintro ⟨rfl | rfl, hmatch⟩
            · exact absurd (hiff0.mpr hmatch) hm0
            · rfl
        · rw [ite_eq_right (fun h => hm0 h.1), ite_eq_right hm0, ite_eq_right hm1]
          intro Δ; simp only [ArithProg.mem_empty, false_iff, hmem2 Δ]
          rintro ⟨rfl | rfl, hmatch⟩
          · exact hm0 (hiff0.mpr hmatch)
          · exact hm1 (hiff1.mpr hmatch)
      · rw [ite_eq_right hc2, evalPillarProg_pExtract, evalPillarProg_pExtract,
          evalPillarProg_pLCE, evalPillarProg_pExtract, evalPillarProg_pExtract,
          evalPillarProg_pLCE]
        have hc3 : 3 ≤ ap.count := by omega
        set a := ap.start
        set d := ap.step
        set c := ap.count
        set b := a + (c - 1) * d
        have hd_pos : 0 < d := hstep_pos hc3
        have hper_ab : IsPeriod (slice U a b) d := hper_span hc3
        have ha_mem : ap.mem a := ⟨0, by omega, by simp [a]⟩
        have hb_mem : ap.mem b := ⟨c - 1, by omega, rfl⟩
        have ha_le : a ≤ ℓ := hle a ha_mem
        have hb_le : b ≤ ℓ := hle b hb_mem
        have h2d_le : 2 * d ≤ (c - 1) * d := Nat.mul_le_mul_right d (by omega)
        have hd_le_b : d ≤ b := by omega
        have hd_le_ℓ : d ≤ ℓ := by omega
        obtain ⟨hvP0, heP0⟩ := hor.extract_spec hu (Nat.zero_le _) ha_le
        obtain ⟨hvS0, heS0⟩ := hor.extract_spec hv (by omega : ℓ - a ≤ ℓ) (by omega)
        obtain ⟨hvUBlk, heUBlk⟩ := hor.extract_spec hu (by omega : b - d ≤ b) hb_le
        obtain ⟨hvVBlk, heVBlk⟩ := hor.extract_spec hv (by omega : ℓ - d ≤ ℓ) (by omega)
        rw [hor.lce_spec hvP0 hvS0, hor.lce_spec hvUBlk hvVBlk, heP0, heS0, heUBlk, heVBlk]
        have hiff0 := lcpLen_prefix_suffix_iff heqLen ha_le
        have hblk_iff : d ≤ List.lcpLen (slice U (b - d) b) (slice V (ℓ - d) ℓ) ↔
            slice U (b - d) b = slice V (ℓ - d) ℓ := by
          rw [List.le_lcpLen_iff, slice_length U hb_le, slice_length V (by omega)]
          constructor
          · rintro ⟨_, _, htake⟩
            have h1 : (slice U (b - d) b).take d = slice U (b - d) b := by
              have hl : (slice U (b - d) b).length = d := by rw [slice_length U hb_le]; omega
              simpa only [hl] using (List.take_length (l := slice U (b - d) b))
            have h2 : (slice V (ℓ - d) ℓ).take d = slice V (ℓ - d) ℓ := by
              have hl : (slice V (ℓ - d) ℓ).length = d := by rw [slice_length V (by omega)]; omega
              simpa only [hl] using (List.take_length (l := slice V (ℓ - d) ℓ))
            rwa [h1, h2] at htake
          · intro heq; refine ⟨by omega, by omega, ?_⟩; rw [heq]
        have htail_blk : ∀ k, 1 ≤ k → k < c →
            slice U (a + k * d - d) (a + k * d) = slice U (b - d) b := by
          intro k hk1 hkc
          have hkd_ge : d ≤ k * d := by have := Nat.mul_le_mul_right d hk1; simpa using this
          have hkd_le : k * d ≤ (c - 1) * d := Nat.mul_le_mul_right d (by omega)
          apply slice_eq_of_getElem? (by omega)
          intro m hm
          have hstep := isPeriod_mod_eq hper_ab (i := k * d - d + m) (j := (c - 1) * d - d + m)
            (by rw [slice_length U hb_le]; omega)
            (by rw [slice_length U hb_le]; omega) (by
              have h1 : k * d - d = (k - 1) * d := by rw [Nat.sub_mul, Nat.one_mul]
              have h2 : (c - 1) * d - d = (c - 2) * d := by
                have hsm := Nat.sub_mul (c - 1) 1 d
                rw [Nat.one_mul, show c - 1 - 1 = c - 2 by omega] at hsm
                exact hsm.symm
              rw [h1, h2, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right])
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
            ite_eq_left (by omega)] at hstep
          have e1 : a + (k * d - d + m) = a + k * d - d + m := by omega
          have e2 : a + ((c - 1) * d - d + m) = b - d + m := by omega
          rwa [e1, e2] at hstep
        by_cases hblk : List.lcpLen (slice U (b - d) b) (slice V (ℓ - d) ℓ) < d
        · rw [ite_eq_left hblk]
          have hno_tail : ∀ k, 1 ≤ k → k < c →
              slice U 0 (a + k * d) ≠ slice V (ℓ - (a + k * d)) ℓ := by
            intro k hk1 hkc heq
            have hkd_ge : d ≤ k * d := by have := Nat.mul_le_mul_right d hk1; simpa using this
            have hkd_le : k * d ≤ (c - 1) * d := Nat.mul_le_mul_right d (by omega)
            have hsub : slice U (a + k * d - d) (a + k * d) = slice V (ℓ - d) ℓ := by
              have h1 : slice U (a + k * d - d) (a + k * d) =
                  slice (slice U 0 (a + k * d)) (a + k * d - d) (a + k * d) := by
                rw [slice_slice U (by omega)]; simp
              have h2 : slice V (ℓ - d) ℓ =
                  slice (slice V (ℓ - (a + k * d)) ℓ) (a + k * d - d) (a + k * d) := by
                rw [slice_slice V (by omega)]; congr 1 <;> omega
              rw [h1, heq, ← h2]
            have hbe : slice U (b - d) b = slice V (ℓ - d) ℓ :=
              (htail_blk k hk1 hkc).symm.trans hsub
            have := hblk_iff.mpr hbe; omega
          by_cases hok0 : a ≤ List.lcpLen (slice U 0 a) (slice V (ℓ - a) ℓ)
          · rw [ite_eq_left hok0, evalPillarProg_pure]
            intro Δ; rw [ArithProg.mem_singleton_iff]
            constructor
            · rintro rfl; exact ⟨ha_mem, hiff0.mp hok0⟩
            · rintro ⟨⟨k, hk, rfl⟩, hmatch⟩
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · simp [a]
              · exact absurd hmatch (hno_tail k hkpos hk)
          · rw [ite_eq_right hok0, evalPillarProg_pure]
            intro Δ; simp only [ArithProg.mem_empty, false_iff, not_and]
            rintro ⟨k, hk, rfl⟩ hmatch
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · simp only [zero_mul, add_zero] at hmatch; exact hok0 (hiff0.mpr hmatch)
            · exact hno_tail k hkpos hk hmatch
        · rw [ite_eq_right hblk, evalPillarProg_pExtract, evalPillarProg_pExtract,
            evalPillarProg_pLCERev, evalPillarProg_pExtract, evalPillarProg_pLCERev]
          have hblk_eq : slice U (b - d) b = slice V (ℓ - d) ℓ := hblk_iff.mp (by omega)
          obtain ⟨hvUp, heUp⟩ := hor.extract_spec hu (Nat.zero_le _) hb_le
          obtain ⟨hvUpD, heUpD⟩ := hor.extract_spec hu (Nat.zero_le _) (by omega : b - d ≤ ℓ)
          obtain ⟨hvVpD, heVpD⟩ := hor.extract_spec hv (Nat.zero_le _) (by omega : ℓ - d ≤ V.length)
          rw [hor.lceRev_spec hvUp hvUpD, hor.lceRev_spec hv hvVpD, heUp, heUpD, heVpD]
          set lU := List.lcpLen (slice U 0 b).reverse (slice U 0 (b - d)).reverse
          set lV := List.lcpLen V.reverse (slice V 0 (ℓ - d)).reverse
          set sU := b - d - lU
          set sV := ℓ - d - lV
          obtain ⟨hlU_le, hperU, hbrkU⟩ := isPeriod_of_lcpLen_reverse hd_pos hd_le_b hb_le
          have hlV_spec : lV ≤ ℓ - d ∧ IsPeriod (slice V sV ℓ) d ∧
              (0 < sV → V[sV - 1]? ≠ V[sV - 1 + d]?) := by
            have h0 := isPeriod_of_lcpLen_reverse (U := V) (b := ℓ) (d := d) hd_pos hd_le_ℓ
              (by omega)
            have hVsl : slice V 0 ℓ = V := by rw [heqLen]; exact slice_zero_length V
            simpa only [hVsl, lV, sV] using h0
          obtain ⟨hlV_le, hperV, hbrkV⟩ := hlV_spec
          have hsU_le_a : sU ≤ a := by
            have h1 := sub_le_lcpLen_reverse_of_isPeriod hb_le (by omega) hper_ab; omega
          by_cases hsU0 : sU = 0
          · rw [ite_eq_left hsU0]
            have hperU0 : IsPeriod (slice U 0 b) d := by
              have hs0 : b - d - lU = 0 := hsU0
              rwa [hs0] at hperU
            have hmatch_iff : ∀ Δ, ap.mem Δ →
                (slice U 0 Δ = slice V (ℓ - Δ) ℓ ↔ Δ ≤ ℓ - sV) := by
              intro Δ hΔ
              change ∃ k < c, Δ = a + k * d at hΔ
              obtain ⟨k, hk, rfl⟩ := hΔ
              have hΔ_le_b : a + k * d ≤ b := by
                have := Nat.mul_le_mul_right d (show k ≤ c - 1 by omega); omega
              constructor
              · intro heq
                by_contra hgt
                have hsV_pos : 0 < sV := by omega
                have hneV := hbrkV hsV_pos
                let i := sV - 1 - (ℓ - (a + k * d))
                have h1 := congrArg (fun l => l[i]?) heq
                have h2 := congrArg (fun l => l[i + d]?) heq
                rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                  ite_eq_left (by omega)] at h1 h2
                have e1 : ℓ - (a + k * d) + i = sV - 1 := by omega
                have e2 : ℓ - (a + k * d) + (i + d) = sV - 1 + d := by omega
                rw [e1] at h1; rw [e2] at h2
                have hustep := hperU0.2 i (by rw [slice_length U hb_le]; omega)
                rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                  ite_eq_left (by omega)] at hustep
                simp only [Nat.zero_add] at h1 h2 hustep
                exact hneV (h1.symm.trans (hustep.trans h2))
              · intro hle_lim
                apply slice_eq_of_getElem? (by omega)
                intro m hm
                have hΔ_eq : a + k * d + ((c - 1 - k) * d) = b := by
                  have := Nat.add_mul k (c - 1 - k) d
                  rw [Nat.add_sub_cancel' (show k ≤ c - 1 by omega)] at this; omega
                let t := a + k * d - 1 - m
                let r0 := t % d
                have hr0_lt : r0 < d := Nat.mod_lt t hd_pos
                have hm_mod : m % d = (b - 1 - r0) % d := by
                  have hdm := Nat.div_add_mod t d
                  have hsum : m + (t / d + (c - 1 - k)) * d = b - 1 - r0 := by
                    rw [Nat.add_mul]; rw [Nat.mul_comm] at hdm; omega
                  rw [← hsum, Nat.add_mul_mod_self_right]
                have hU_eq : U[m]? = U[b - 1 - r0]? := by
                  have hstep := isPeriod_mod_eq hperU0 (i := m) (j := b - 1 - r0)
                    (by rw [slice_length U hb_le]; omega)
                    (by rw [slice_length U hb_le]; omega) hm_mod
                  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                    ite_eq_left (by omega), Nat.zero_add, Nat.zero_add] at hstep
                  exact hstep
                have hblk_m : U[b - 1 - r0]? = V[ℓ - 1 - r0]? := by
                  have hget := congrArg (fun l => l[d - 1 - r0]?) hblk_eq
                  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                    ite_eq_left (by omega)] at hget
                  have e1 : b - d + (d - 1 - r0) = b - 1 - r0 := by omega
                  have e2 : ℓ - d + (d - 1 - r0) = ℓ - 1 - r0 := by omega
                  rwa [e1, e2] at hget
                have hV_eq : V[ℓ - (a + k * d) + m]? = V[ℓ - 1 - r0]? := by
                  have hmodV : (ℓ - (a + k * d) + m - sV) % d = (ℓ - 1 - r0 - sV) % d := by
                    have hdm := Nat.div_add_mod t d
                    have h1 : (ℓ - (a + k * d) + m - sV) + (t / d) * d = ℓ - 1 - r0 - sV := by
                      rw [Nat.mul_comm] at hdm; omega
                    rw [← h1, Nat.add_mul_mod_self_right]
                  have hstep := isPeriod_mod_eq hperV
                    (i := ℓ - (a + k * d) + m - sV) (j := ℓ - 1 - r0 - sV)
                    (by rw [slice_length V (by omega)]; omega)
                    (by rw [slice_length V (by omega)]; omega) hmodV
                  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                    ite_eq_left (by omega)] at hstep
                  have e1 : sV + (ℓ - (a + k * d) + m - sV) = ℓ - (a + k * d) + m := by omega
                  have e2 : sV + (ℓ - 1 - r0 - sV) = ℓ - 1 - r0 := by omega
                  rwa [e1, e2] at hstep
                simp only [Nat.zero_add]
                exact hU_eq.trans (hblk_m.trans hV_eq.symm)
            set lim := ℓ - sV
            by_cases hlim : lim < a
            · rw [ite_eq_left hlim, evalPillarProg_pure]
              intro Δ; simp only [ArithProg.mem_empty, false_iff, not_and]
              intro hΔ hmatch
              have hle' := (hmatch_iff Δ hΔ).mp hmatch
              change ∃ k < c, Δ = a + k * d at hΔ
              obtain ⟨k, _, rfl⟩ := hΔ; omega
            · rw [ite_eq_right hlim, evalPillarProg_pure]
              intro Δ
              constructor
              · rintro ⟨k, hk, rfl⟩
                dsimp only at hk ⊢
                have hk_lt_c : k < c := lt_of_lt_of_le hk (min_le_left _ _)
                have hk_le_div : k ≤ (lim - a) / d := by
                  have := lt_of_lt_of_le hk (min_le_right _ _); omega
                have hkd_le : k * d ≤ lim - a :=
                  (Nat.mul_le_mul_right d hk_le_div).trans (Nat.div_mul_le_self (lim - a) d)
                exact ⟨⟨k, hk_lt_c, rfl⟩,
                  (hmatch_iff (a + k * d) ⟨k, hk_lt_c, rfl⟩).mpr (by omega)⟩
              · rintro ⟨hΔ, hmatch⟩
                have hle' := (hmatch_iff Δ hΔ).mp hmatch
                change ∃ k < c, Δ = a + k * d at hΔ
                obtain ⟨k, hk, rfl⟩ := hΔ
                have hk_le_div : k ≤ (lim - a) / d :=
                  (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
                refine ⟨k, ?_, rfl⟩
                dsimp only; omega
          · rw [ite_eq_right hsU0]
            have hsU_pos : 0 < sU := by omega
            have hneU : U[sU - 1]? ≠ U[sU - 1 + d]? := hbrkU hsU_pos
            set ΔStar := sU + (ℓ - sV)
            set tail : ArithProg := ⟨a + d, d, c - 1⟩
            have htail_iff : ∀ Δ, tail.mem Δ ↔ ∃ k, 1 ≤ k ∧ k < c ∧ Δ = a + k * d := by
              intro Δ; rw [ArithProg.mem_iff]; dsimp only [tail]
              constructor
              · rintro ⟨m, hm, rfl⟩
                refine ⟨m + 1, by omega, by omega, ?_⟩
                rw [Nat.add_mul, Nat.one_mul]; omega
              · rintro ⟨k, hk1, hkc, rfl⟩
                refine ⟨k - 1, by omega, ?_⟩
                have := Nat.sub_mul k 1 d; rw [Nat.one_mul] at this
                have : d ≤ k * d := by have := Nat.mul_le_mul_right d hk1; simpa using this
                omega
            have htail_unique : ∀ Δ, tail.mem Δ →
                slice U 0 Δ = slice V (ℓ - Δ) ℓ → Δ = ΔStar := by
              intro Δ hΔ heq
              obtain ⟨k, hk1, hkc, rfl⟩ := (htail_iff Δ).mp hΔ
              have hΔ_ge : a + d ≤ a + k * d := by
                have := Nat.mul_le_mul_right d hk1; simpa using this
              have hΔ_le_b : a + k * d ≤ b := by
                have := Nat.mul_le_mul_right d (show k ≤ c - 1 by omega); omega
              have hdiff_eq : a + k * d - sU = ℓ - sV := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hvstep := hperV.2 (ℓ - (a + k * d) + (sU - 1) - sV)
                    (by rw [slice_length V (by omega)]; omega)
                  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                    ite_eq_left (by omega)] at hvstep
                  have h1 := congrArg (fun l => l[sU - 1]?) heq
                  have h2 := congrArg (fun l => l[sU - 1 + d]?) heq
                  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                    ite_eq_left (by omega)] at h1 h2
                  have e1 : sV + (ℓ - (a + k * d) + (sU - 1) - sV) =
                      ℓ - (a + k * d) + (sU - 1) := by omega
                  have e2 : sV + (ℓ - (a + k * d) + (sU - 1) - sV + d) =
                      ℓ - (a + k * d) + (sU - 1 + d) := by omega
                  rw [e1, e2] at hvstep
                  simp only [Nat.zero_add] at h1 h2
                  exact hneU (h1.trans (hvstep.trans h2.symm))
                · have hsV_pos : 0 < sV := by omega
                  have hneV := hbrkV hsV_pos
                  let i := sV - 1 - (ℓ - (a + k * d))
                  have h1 := congrArg (fun l => l[i]?) heq
                  have h2 := congrArg (fun l => l[i + d]?) heq
                  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                    ite_eq_left (by omega)] at h1 h2
                  have hustep := hperU.2 (i - sU) (by rw [slice_length U hb_le]; omega)
                  rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
                    ite_eq_left (by omega)] at hustep
                  have e1 : ℓ - (a + k * d) + i = sV - 1 := by omega
                  have e2 : ℓ - (a + k * d) + (i + d) = sV - 1 + d := by omega
                  have e3 : sU + (i - sU) = i := by omega
                  have e4 : sU + (i - sU + d) = i + d := by omega
                  rw [e1] at h1; rw [e2] at h2; rw [e3, e4] at hustep
                  simp only [Nat.zero_add] at h1 h2
                  exact hneV (h1.symm.trans (hustep.trans h2))
              omega
            by_cases hmemS : tail.memDec ΔStar = true
            · rw [ite_eq_left hmemS, evalPillarProg_pExtract, evalPillarProg_pExtract,
                evalPillarProg_pLCE]
              have hS_tail : tail.mem ΔStar := (ArithProg.memDec_eq_true tail ΔStar).mp hmemS
              obtain ⟨kS, hkS1, hkSc, hSeq⟩ := (htail_iff ΔStar).mp hS_tail
              have hS_mem : ap.mem ΔStar := ⟨kS, hkSc, hSeq⟩
              have hS_le : ΔStar ≤ ℓ := hle ΔStar hS_mem
              have ha_lt_S : a < ΔStar := by have := Nat.mul_le_mul_right d hkS1; omega
              obtain ⟨hvPS, hePS⟩ := hor.extract_spec hu (Nat.zero_le _) hS_le
              obtain ⟨hvSS, heSS⟩ := hor.extract_spec hv (by omega : ℓ - ΔStar ≤ ℓ) (by omega)
              rw [hor.lce_spec hvPS hvSS, hePS, heSS]
              have hiffS := lcpLen_prefix_suffix_iff heqLen hS_le
              rw [evalPillarProg_if2]
              by_cases hm0 : a ≤ List.lcpLen (slice U 0 a) (slice V (ℓ - a) ℓ) <;>
                by_cases hmS : ΔStar ≤
                  List.lcpLen (slice U 0 ΔStar) (slice V (ℓ - ΔStar) ℓ)
              · rw [ite_eq_left ⟨hm0, hmS⟩]
                intro Δ; rw [ArithProg.mem_iff]; dsimp only
                constructor
                · rintro ⟨m, hm, rfl⟩
                  have : m = 0 ∨ m = 1 := by omega
                  rcases this with rfl | rfl
                  · simp only [zero_mul, add_zero]; exact ⟨ha_mem, hiff0.mp hm0⟩
                  · simp only [one_mul, show a + (ΔStar - a) = ΔStar by omega]
                    exact ⟨hS_mem, hiffS.mp hmS⟩
                · rintro ⟨hΔ, hmatch⟩
                  change ∃ k < c, Δ = a + k * d at hΔ
                  obtain ⟨k, hk, rfl⟩ := hΔ
                  rcases Nat.eq_zero_or_pos k with rfl | hkpos
                  · exact ⟨0, by omega, by simp [a]⟩
                  · have hEq := htail_unique (a + k * d)
                      ((htail_iff _).mpr ⟨k, hkpos, hk, rfl⟩) hmatch
                    exact ⟨1, by omega, by simp only [one_mul]; omega⟩
              · rw [ite_eq_right (fun h => hmS h.2), ite_eq_left hm0]
                intro Δ; rw [ArithProg.mem_singleton_iff]
                constructor
                · rintro rfl; exact ⟨ha_mem, hiff0.mp hm0⟩
                · rintro ⟨⟨k, hk, rfl⟩, hmatch⟩
                  rcases Nat.eq_zero_or_pos k with rfl | hkpos
                  · simp [a]
                  · have hEq := htail_unique (a + k * d)
                      ((htail_iff _).mpr ⟨k, hkpos, hk, rfl⟩) hmatch
                    rw [hEq] at hmatch
                    exact absurd (hiffS.mpr hmatch) hmS
              · rw [ite_eq_right (fun h => hm0 h.1), ite_eq_right hm0, ite_eq_left hmS]
                intro Δ; rw [ArithProg.mem_singleton_iff]
                constructor
                · rintro rfl; exact ⟨hS_mem, hiffS.mp hmS⟩
                · rintro ⟨⟨k, hk, rfl⟩, hmatch⟩
                  rcases Nat.eq_zero_or_pos k with rfl | hkpos
                  · simp only [zero_mul, add_zero] at hmatch
                    exact absurd (hiff0.mpr hmatch) hm0
                  · exact htail_unique (a + k * d) ((htail_iff _).mpr ⟨k, hkpos, hk, rfl⟩) hmatch
              · rw [ite_eq_right (fun h => hm0 h.1), ite_eq_right hm0, ite_eq_right hmS]
                intro Δ; simp only [ArithProg.mem_empty, false_iff, not_and]
                rintro ⟨k, hk, rfl⟩ hmatch
                rcases Nat.eq_zero_or_pos k with rfl | hkpos
                · simp only [zero_mul, add_zero] at hmatch; exact hm0 (hiff0.mpr hmatch)
                · have hEq := htail_unique (a + k * d)
                    ((htail_iff _).mpr ⟨k, hkpos, hk, rfl⟩) hmatch
                  rw [hEq] at hmatch
                  exact hmS (hiffS.mpr hmatch)
            · rw [ite_eq_right hmemS]
              by_cases hok0 : a ≤ List.lcpLen (slice U 0 a) (slice V (ℓ - a) ℓ)
              · rw [ite_eq_left hok0, evalPillarProg_pure]
                intro Δ; rw [ArithProg.mem_singleton_iff]
                constructor
                · rintro rfl; exact ⟨ha_mem, hiff0.mp hok0⟩
                · rintro ⟨⟨k, hk, rfl⟩, hmatch⟩
                  rcases Nat.eq_zero_or_pos k with rfl | hkpos
                  · simp [a]
                  · have ht_mem : tail.mem (a + k * d) := (htail_iff _).mpr ⟨k, hkpos, hk, rfl⟩
                    have hEq := htail_unique (a + k * d) ht_mem hmatch
                    rw [hEq] at ht_mem
                    exact absurd ((ArithProg.memDec_eq_true tail ΔStar).mpr ht_mem) hmemS
              · rw [ite_eq_right hok0, evalPillarProg_pure]
                intro Δ; simp only [ArithProg.mem_empty, false_iff, not_and]
                rintro ⟨k, hk, rfl⟩ hmatch
                rcases Nat.eq_zero_or_pos k with rfl | hkpos
                · simp only [zero_mul, add_zero] at hmatch; exact hok0 (hiff0.mpr hmatch)
                · have ht_mem : tail.mem (a + k * d) := (htail_iff _).mpr ⟨k, hkpos, hk, rfl⟩
                  have hEq := htail_unique (a + k * d) ht_mem hmatch
                  rw [hEq] at ht_mem
                  exact hmemS ((ArithProg.memDec_eq_true tail ΔStar).mpr ht_mem)

end LeftFilter

end Papers.arxiv_2404_17502
