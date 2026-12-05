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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2404_17502.AnchoredIPM
public import Papers.arxiv_2404_17502.ExtendedIPMBase
public import Papers.arxiv_2404_17502.PartitionSet
public import Papers.arxiv_2404_17502.Strings
public import Papers.arxiv_2404_17502.TauRuns

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Internal Pattern Matching (Decision) — Theorem 3.7

Completes the formalization of **Theorem 3.7** from Section 3 (lines
379–443) of Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal
Pattern Matching in Small Space and Applications* (`arXiv:2404.17502`, CPM 2024):

* **Theorem 3.7 correctness (`extendedIPMQuery_spec`)**: unconditional soundness and completeness
  of `extendedIPMQuery` across Step 1 (periodic text `T`) and Step 2 (Case I via Property (a) on
  `(p + τ, p + 4τ)`, Case II(a) right/left/appended-letter run breaks, and Case II(b) periodic
  `P_ext` aligned to the first/last two Lyndon-root occurrences of a `τ`-run).
* **Case-I neighborhood counterexample (`caseI_literal_counterexample`)**: concrete 49-bit string
  and `4`-partitioning set with periodic avoidance demonstrating that picking
  `x = min([p .. p + 3τ] ∩ P)` (`main.tex` line 412) can yield `j + (x - p) ∉ P`, justifying our
  shifted Case-I window `(p + τ, p + 4τ)`.
* **Complexity composition (`thm_long_ipm_complexity`)**: exact Theorem 3.7 preprocessing, extra
  space, and query time bounds from Lemma 3.1 (`AnchoredIPM`), Theorem 3.3 (`PartitionSet`), and
  Lemma 3.6 (`TauRuns`).
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section Helpers

variable {α : Type u}

private lemma occursAt_slice_of_occursAt_ext {S : List α} {p p' j : ℕ} {a : Option α}
    (hp' : p' ≤ S.length) (hocc : OccursAt (extendedPattern S p p' a) S j) :
    OccursAt (slice S p p') S j := by
  have hlen : (extendedPattern S p p' a).length = (p' - p) + a.toList.length :=
    extendedPattern_length S hp' a
  have hsub_len : (slice S p p').length = p' - p := slice_length S hp'
  refine ⟨by have := hocc.1; omega, ?_⟩
  rw [hsub_len]
  have h1 : slice S j (j + (p' - p)) =
      slice (slice S j (j + (extendedPattern S p p' a).length)) 0 (p' - p) := by
    rw [slice_slice S (by omega)]; simp only [Nat.add_zero]
  rw [h1, hocc.2, extendedPattern_eq_append, ← hsub_len, slice_append_prefix]

private lemma minPeriod_extend_right_eq [DecidableEq α] {S : List α} {l r : ℕ}
    (hlr : l < r) (hr : r < S.length)
    (hmatch : S[r]? = S[r - minPeriod (slice S l r)]?) :
    minPeriod (slice S l (r + 1)) = minPeriod (slice S l r) := by
  let p := minPeriod (slice S l r)
  have hne : slice S l r ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S (by omega), List.length_nil] at this; omega
  have hp : IsPeriod (slice S l r) p := isPeriod_minPeriod hne
  have hper_ext : IsPeriod (slice S l (r + 1)) p := by
    refine ⟨hp.1, fun i hi => ?_⟩
    rw [slice_length S (by omega)] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    by_cases h1 : l + (i + p) < r
    · have h2 := hp.2 i (by rw [slice_length S (by omega)]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h2
      exact h2
    · have heq : l + (i + p) = r := by omega
      have heq1 : l + i = r - p := by omega
      rw [heq, heq1]
      exact hmatch.symm
  apply le_antisymm (minPeriod_le_of_isPeriod hper_ext)
  have hsub : slice S l r = slice (slice S l (r + 1)) 0 (r - l) := by
    rw [slice_slice S (by omega)]; simp only [Nat.add_zero]
    congr 1; omega
  change minPeriod (slice S l r) ≤ minPeriod (slice S l (r + 1))
  rw [hsub]
  exact minPeriod_slice_le (by rw [slice_length S (by omega)]; omega)

private lemma minPeriod_extend_left_eq [DecidableEq α] {S : List α} {l r : ℕ}
    (hl : 0 < l) (hlr : l < r) (hr : r ≤ S.length)
    (hmatch : S[l - 1]? = S[l - 1 + minPeriod (slice S l r)]?) :
    minPeriod (slice S (l - 1) r) = minPeriod (slice S l r) := by
  let p := minPeriod (slice S l r)
  have hne : slice S l r ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hr, List.length_nil] at this; omega
  have hp : IsPeriod (slice S l r) p := isPeriod_minPeriod hne
  have hper_ext : IsPeriod (slice S (l - 1) r) p := by
    refine ⟨hp.1, fun i hi => ?_⟩
    rw [slice_length S hr] at hi
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.add_zero, Nat.zero_add]; exact hmatch
    · have h2 := hp.2 (i - 1) (by rw [slice_length S hr]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h2
      have e1 : l + (i - 1) = l - 1 + i := by omega
      have e2 : l + (i - 1 + p) = l - 1 + (i + p) := by omega
      rwa [e1, e2] at h2
  apply le_antisymm (minPeriod_le_of_isPeriod hper_ext)
  have hsub : slice S l r = slice (slice S (l - 1) r) 1 (r - (l - 1)) := by
    rw [slice_slice S (by omega)]
    congr 1 <;> omega
  change minPeriod (slice S l r) ≤ minPeriod (slice S (l - 1) r)
  rw [hsub]
  exact minPeriod_slice_le (by rw [slice_length S hr])

private lemma runAnchored_spec [LinearOrder α] {S : List α} {A : Finset ℕ}
    (hA : ∀ y ∈ A, y ≤ S.length) {q : AnchoredIPMQuery α} (hq : q.Valid S A) :
    let res := runAnchored S A q
    (∀ j, res = some j → q.t ≤ j ∧ j + (extendedPattern S q.p q.p' q.a).length ≤ q.t' ∧
      OccursAt (extendedPattern S q.p q.p' q.a) S j) ∧
    (res = none → ∀ j, q.t ≤ j → j + (extendedPattern S q.p q.p' q.a).length ≤ q.t' →
      OccursAt (extendedPattern S q.p q.p' q.a) S j → j + (q.x - q.p) ∉ A) := by
  have hspec := anchoredIPMProg_spec hA hq
  refine ⟨fun j hj => ?_, fun hnone j hj1 hj2 hjocc hyA => ?_⟩
  · have hanc := hspec.1 j hj
    exact ⟨hanc.1, hanc.2.1, hanc.2.2.1⟩
  · exact hspec.2 hnone j ⟨hj1, hj2, hjocc, hyA⟩

private lemma slice_eq_of_occursAt_sub {S : List α} {p p' j a b : ℕ}
    (hp' : p' ≤ S.length) (hocc : OccursAt (slice S p p') S j)
    (ha : p ≤ a) (hab : a ≤ b) (hb : b ≤ p') :
    slice S (j + (a - p)) (j + (b - p)) = slice S a b := by
  have h1 : slice S (j + (a - p)) (j + (b - p)) =
      slice (slice S j (j + (slice S p p').length)) (a - p) (b - p) := by
    rw [slice_slice S (by rw [slice_length S hp']; omega)]
  have h2 : slice S a b = slice (slice S p p') (a - p) (b - p) := by
    rw [slice_slice S (by omega)]
    congr 1 <;> omega
  rw [h1, hocc.2, h2]

private lemma runAnchors_subset_anchors [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    {info : TauRunInfo α} (hinfo : info ∈ computeTauRuns S τ P) :
    runAnchors info ⊆ extendedIPMAnchors S τ P := by
  intro y hy
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨info, hinfo, hy⟩)

/-- Subcase II(b) helper: when `Pext` is periodic with period `≤ τ / 4` and `T` is not
contained in any `τ`-run, the two anchored queries on `info0` (`q1` near the left end, `q2` near
the right end) are sound and complete. -/
private lemma step2_subcase_II_b [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    (hP : IsTauPartitioningSet S τ P) (havoid : HasPeriodicAvoidance S τ P)
    {p p' t t' : ℕ} {a : Option α}
    (ht : t ≤ t') (ht' : t' ≤ S.length)
    (hlong : 5 * τ < (extendedPattern S p p' a).length)
    (hT_empty : ¬ ((computeTauRuns S τ P).filter fun info =>
      info.run.l ≤ t ∧ t' ≤ info.run.r).Nonempty)
    (hPext_per : 4 * minPeriod (extendedPattern S p p' a) ≤ τ)
    (occRuns : Finset (TauRunInfo α))
    (hoccRuns_mem : ∀ info, info ∈ occRuns ↔ info ∈ computeTauRuns S τ P ∧
      ∃ p0, info.run.l ≤ p0 ∧ p0 + (extendedPattern S p p' a).length ≤ info.run.r ∧
        OccursAt (extendedPattern S p p' a) S p0) :
    let Pext := extendedPattern S p p' a
    let A := extendedIPMAnchors S τ P
    let res := if hO : occRuns.Nonempty then
      let info0 := hO.choose
      let p0 := ((hoccRuns_mem info0).mp hO.choose_spec).2.choose
      let per0 := info0.period
      let f0 := info0.firstLyndonPos
      let p1 := info0.run.l + (p0 - info0.run.l) % per0
      let off1 := (f0 + per0 * (p1 / per0 + 1) - p1) % per0
      let q1 := p1 + off1
      let p2 := p0 + ((info0.run.r - (p0 + Pext.length)) / per0) * per0
      let last0 := f0 + ((info0.run.r - f0) / per0 - 1) * per0
      let q2 := if last0 + per0 ≤ p2 + Pext.length then last0 else last0 - per0
      match runAnchored S A ⟨p1, q1, p1 + Pext.length, t, t', none⟩ with
      | some j => some j
      | none => runAnchored S A ⟨p2, q2, p2 + Pext.length, t, t', none⟩
    else none
    (∀ j, res = some j → t ≤ j ∧ j + Pext.length ≤ t' ∧ OccursAt Pext S j) ∧
    (res = none → ∀ j, t ≤ j → j + Pext.length ≤ t' → ¬ OccursAt Pext S j) := by
  classical
  dsimp only
  set Pext := extendedPattern S p p' a
  set A := extendedIPMAnchors S τ P
  set runs := computeTauRuns S τ P
  have hA_le : ∀ y ∈ A, y ≤ S.length := extendedIPMAnchors_le hP havoid
  have hmem_of_run : ∀ R : TauRun, IsTauRun S τ R.l R.r →
      ∃ info ∈ runs, info.run = R ∧
        info.period = minPeriod (slice S R.l R.r) ∧
        info.lyndonRoot = lyndonRoot S R.l R.r ∧
        info.firstLyndonPos = firstLyndonOcc S R.l R.r := by
    intro R hR
    let info : TauRunInfo α :=
      ⟨R, minPeriod (slice S R.l R.r), lyndonRoot S R.l R.r, firstLyndonOcc S R.l R.r⟩
    exact ⟨info, (computeTauRuns_spec hP havoid info).mpr ⟨hR, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  have hocc_in_run : ∀ j, t ≤ j → j + Pext.length ≤ t' → OccursAt Pext S j →
      ∃ info ∈ runs, info.run.l ≤ j ∧ j + Pext.length ≤ info.run.r ∧
        IsTauRun S τ info.run.l info.run.r ∧
        info.period = minPeriod (slice S info.run.l info.run.r) ∧
        info.lyndonRoot = lyndonRoot S info.run.l info.run.r ∧
        info.firstLyndonPos = firstLyndonOcc S info.run.l info.run.r := by
    intro j hj1 hj2 hjocc
    have h4p : 4 * minPeriod (slice S j (j + Pext.length)) ≤ τ := by
      rw [hjocc.2]; exact hPext_per
    obtain ⟨R, ⟨hR, hRl, hRr⟩, _⟩ :=
      exists_unique_tauRun_containing (by omega : j + Pext.length ≤ S.length) (by omega) h4p
    obtain ⟨info, hinfo_mem, hinfo_run, hper, hroot, hf⟩ := hmem_of_run R hR
    refine ⟨info, hinfo_mem, by rw [hinfo_run]; exact hRl, by rw [hinfo_run]; exact hRr,
      by rw [hinfo_run]; exact hR, by rw [hinfo_run]; exact hper,
      by rw [hinfo_run]; exact hroot, by rw [hinfo_run]; exact hf⟩
  by_cases hO : occRuns.Nonempty
  · rw [dite_eq_left hO]
    set info0 := hO.choose
    have hinfo0_flt := (hoccRuns_mem info0).mp hO.choose_spec
    have hinfo0_mem : info0 ∈ runs := hinfo0_flt.1
    obtain ⟨hR0, hper0, hroot0, hf0⟩ := (computeTauRuns_spec hP havoid info0).mp hinfo0_mem
    set p0 := hinfo0_flt.2.choose
    obtain ⟨hp0_l, hp0_r, hp0_occ⟩ := hinfo0_flt.2.choose_spec
    set per0 := info0.period
    set f0 := info0.firstLyndonPos
    have hne0 : slice S info0.run.l info0.run.r ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [slice_length S hR0.2.1, List.length_nil] at this; have := hR0.1; omega
    have hper0_pos : 0 < per0 := by rw [hper0]; exact minPeriod_pos hne0
    have hpR0 : IsPeriod (slice S info0.run.l info0.run.r) per0 := by
      rw [hper0]; exact isPeriod_minPeriod hne0
    have h4p0 : 4 * per0 ≤ τ := by rw [hper0]; exact hR0.2.2.2.1
    obtain ⟨hf0_l, hf0_lt, hf0_occ⟩ := firstLyndonOcc_spec hR0
    have hf0_eq : f0 = firstLyndonOcc S info0.run.l info0.run.r := hf0
    have hL0_len : (lyndonRoot S info0.run.l info0.run.r).length = per0 := by
      rw [hper0]; exact (lyndonRoot_primitive hR0).1
    let p1 := info0.run.l + (p0 - info0.run.l) % per0
    let off1 := (f0 + per0 * (p1 / per0 + 1) - p1) % per0
    let q1 := p1 + off1
    let p2 := p0 + ((info0.run.r - (p0 + Pext.length)) / per0) * per0
    let last0 := f0 + ((info0.run.r - f0) / per0 - 1) * per0
    let q2 := if last0 + per0 ≤ p2 + Pext.length then last0 else last0 - per0
    -- Verify p1 and p2 are occurrences of Pext inside info0
    have hp1_bounds : info0.run.l ≤ p1 ∧ p1 < info0.run.l + per0 ∧ p1 ≤ p0 := by
      have hm := Nat.mod_lt (p0 - info0.run.l) hper0_pos
      have hle := Nat.mod_le (p0 - info0.run.l) per0
      omega
    have hp1_occ : slice S p1 (p1 + Pext.length) = Pext := by
      rw [← hp0_occ.2]
      apply slice_eq_of_getElem? (by rw [slice_length S (by have := hR0.2.1; omega)]; omega)
      intro k hk
      rw [slice_length S (by have := hR0.2.1; omega)] at hk
      apply periodic_getElem?_eq_of_mod_eq hR0.2.1 hpR0 (by omega) (by omega) (by omega) (by omega)
      have hp1_mod : p1 % per0 = p0 % per0 := by
        have h1 : p0 = info0.run.l + (p0 - info0.run.l) := by omega
        calc p1 % per0 = (info0.run.l % per0 + (p0 - info0.run.l) % per0) % per0 := by
              simp only [p1, Nat.add_mod, Nat.mod_mod]
          _ = (info0.run.l + (p0 - info0.run.l)) % per0 := (Nat.add_mod _ _ _).symm
          _ = p0 % per0 := by rw [← h1]
      rw [Nat.add_mod, Nat.add_mod p0 k, hp1_mod]
    have hp2_bounds : p0 ≤ p2 ∧ p2 + Pext.length ≤ info0.run.r ∧
        info0.run.r - (p2 + Pext.length) < per0 := by
      have hdm := Nat.div_add_mod (info0.run.r - (p0 + Pext.length)) per0
      have hml := Nat.mod_lt (info0.run.r - (p0 + Pext.length)) hper0_pos
      rw [Nat.mul_comm] at hdm
      omega
    have hp2_occ : slice S p2 (p2 + Pext.length) = Pext := by
      rw [← hp0_occ.2]
      apply slice_eq_of_getElem? (by rw [slice_length S (by have := hR0.2.1; omega)]; omega)
      intro k hk
      rw [slice_length S (by have := hR0.2.1; omega)] at hk
      apply periodic_getElem?_eq_of_mod_eq hR0.2.1 hpR0 (by omega) (by omega) (by omega) (by omega)
      have hp2_mod : p2 % per0 = p0 % per0 := by
        dsimp only [p2]; rw [Nat.add_mul_mod_self_right]
      rw [Nat.add_mod, Nat.add_mod p0 k, hp2_mod]
    -- Verify q1 ∈ A and q1 is a Lyndon-root occurrence in [p1, p1 + Pext.length - per0]
    have hoff1_lt : off1 < per0 := Nat.mod_lt _ hper0_pos
    have hq1_mod : q1 % per0 = f0 % per0 := by
      have hge : p1 ≤ f0 + per0 * (p1 / per0 + 1) := by
        have := Nat.lt_mul_div_succ p1 hper0_pos; omega
      have h1 : (p1 + (f0 + per0 * (p1 / per0 + 1) - p1)) % per0 = f0 % per0 := by
        have : p1 + (f0 + per0 * (p1 / per0 + 1) - p1) = f0 + per0 * (p1 / per0 + 1) := by omega
        rw [this, Nat.add_mul_mod_self_left]
      simpa only [q1, off1, Nat.add_mod, Nat.mod_mod] using h1
    have hq1_mem_A : q1 ∈ A := by
      apply runAnchors_subset_anchors hinfo0_mem
      have hcases : q1 = f0 ∨ q1 = f0 + per0 := by
        have hlo : info0.run.l ≤ q1 := by omega
        have hhi : q1 < info0.run.l + 2 * per0 := by omega
        have hf_lo : info0.run.l ≤ f0 := by rw [hf0_eq]; exact hf0_l
        have hf_hi : f0 < info0.run.l + per0 := by rw [hf0_eq, hper0]; exact hf0_lt
        by_cases hle : f0 ≤ q1
        · have hdvd : per0 ∣ q1 - f0 := by
            have h1 := Nat.div_add_mod q1 per0
            have h2 := Nat.div_add_mod f0 per0
            refine ⟨q1 / per0 - f0 / per0, ?_⟩
            have : f0 / per0 ≤ q1 / per0 := Nat.div_le_div_right hle
            have : per0 * (q1 / per0 - f0 / per0) =
                per0 * (q1 / per0) - per0 * (f0 / per0) := Nat.mul_sub_left_distrib _ _ _
            omega
          obtain ⟨k, hk⟩ := hdvd
          rcases k with _ | _ | k
          · left; omega
          · right; omega
          · exfalso; have hmul : per0 * (k + 1 + 1) = per0 * k + 2 * per0 := by ring
            omega
        · exfalso
          have hdvd : per0 ∣ f0 - q1 := by
            have h1 := Nat.div_add_mod q1 per0
            have h2 := Nat.div_add_mod f0 per0
            refine ⟨f0 / per0 - q1 / per0, ?_⟩
            have : q1 / per0 ≤ f0 / per0 := Nat.div_le_div_right (by omega)
            have : per0 * (f0 / per0 - q1 / per0) =
                per0 * (f0 / per0) - per0 * (q1 / per0) := Nat.mul_sub_left_distrib _ _ _
            omega
          obtain ⟨k, hk⟩ := hdvd
          rcases k with _ | k
          · omega
          · have hmul : per0 * (k + 1) = per0 * k + per0 := by ring
            omega
      rcases hcases with h1 | h2
      · rw [h1]; exact mem_runAnchors_f
      · rw [h2]; exact mem_runAnchors_fp
    have hq1_lyndon : slice S q1 (q1 + per0) = info0.lyndonRoot := by
      have hoccL := (lyndonRoot_occurs_iff_mod hR0 (j := q1) (by omega)
        (by rw [← hper0]; omega)).mpr (by rw [← hper0, ← hf0_eq]; exact hq1_mod)
      rw [hroot0]; have h2 := hoccL.2; rwa [hL0_len] at h2
    -- Verify q2 ∈ A, bounds on (p2 + Pext.length) - q2, and q2 is a Lyndon-root occurrence
    have hdiv_ge : 4 ≤ (info0.run.r - f0) / per0 := by
      apply (Nat.le_div_iff_mul_le hper0_pos).mpr
      have := hR0.2.2.1; rw [hf0_eq] at *; rw [← hper0] at hf0_lt; omega
    have hlast0_bounds : info0.run.r - 2 * per0 < last0 ∧ last0 + per0 ≤ info0.run.r ∧
        per0 ≤ last0 ∧ info0.run.l ≤ last0 - per0 ∧ last0 % per0 = f0 % per0 := by
      have hdm := Nat.div_add_mod (info0.run.r - f0) per0
      have hml := Nat.mod_lt (info0.run.r - f0) hper0_pos
      have hmul : ((info0.run.r - f0) / per0 - 1) * per0 + per0 =
          ((info0.run.r - f0) / per0) * per0 := by
        have := Nat.sub_add_cancel (show 1 ≤ (info0.run.r - f0) / per0 by omega)
        calc ((info0.run.r - f0) / per0 - 1) * per0 + per0
            = ((info0.run.r - f0) / per0 - 1 + 1) * per0 := by rw [Nat.add_mul, Nat.one_mul]
          _ = ((info0.run.r - f0) / per0) * per0 := by rw [this]
      rw [Nat.mul_comm] at hdm
      have hge_l : info0.run.l + per0 ≤ last0 := by
        have h3 : 3 * per0 ≤ ((info0.run.r - f0) / per0 - 1) * per0 :=
          Nat.mul_le_mul_right per0 (by omega)
        have hl_le_f : info0.run.l ≤ f0 := by rw [hf0_eq]; exact hf0_l
        omega
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      dsimp only [last0]; rw [Nat.add_mul_mod_self_right]
    have hq2_props : p2 ≤ q2 ∧ q2 + per0 ≤ p2 + Pext.length ∧
        p2 + Pext.length - q2 < 2 * per0 ∧ q2 ∈ A ∧ q2 % per0 = f0 % per0 := by
      dsimp only [q2]
      by_cases hc : last0 + per0 ≤ p2 + Pext.length
      · rw [ite_eq_left hc]
        refine ⟨by omega, hc, by omega,
          runAnchors_subset_anchors hinfo0_mem mem_runAnchors_last, hlast0_bounds.2.2.2.2⟩
      · rw [ite_eq_right hc]
        have hmod : (last0 - per0) % per0 = f0 % per0 := by
          have hsub : last0 - per0 + per0 = last0 := by omega
          rw [← hlast0_bounds.2.2.2.2]
          conv_rhs => rw [← hsub]
          exact (Nat.add_mod_right _ _).symm
        refine ⟨by omega, by omega, by omega,
          runAnchors_subset_anchors hinfo0_mem mem_runAnchors_last_sub, hmod⟩
    have hq2_lyndon : slice S q2 (q2 + per0) = info0.lyndonRoot := by
      have hoccL := (lyndonRoot_occurs_iff_mod hR0 (j := q2) (by omega)
        (by rw [← hper0]; omega)).mpr (by rw [← hper0, ← hf0_eq]; exact hq2_props.2.2.2.2)
      rw [hroot0]; have h2 := hoccL.2; rwa [hL0_len] at h2
    -- Run spec for the two anchored queries!
    let Q1 : AnchoredIPMQuery α := ⟨p1, q1, p1 + Pext.length, t, t', none⟩
    let Q2 : AnchoredIPMQuery α := ⟨p2, q2, p2 + Pext.length, t, t', none⟩
    have hQ1_valid : Q1.Valid S A :=
      ⟨by dsimp only [Q1]; omega, by dsimp only [Q1]; omega,
        by dsimp only [Q1]; have := hR0.2.1; omega, ht, ht', hq1_mem_A⟩
    have hQ2_valid : Q2.Valid S A :=
      ⟨hq2_props.1, by dsimp only [Q2]; omega,
        by dsimp only [Q2]; have := hR0.2.1; omega, ht, ht', hq2_props.2.2.2.1⟩
    have hQ1_pat : extendedPattern S Q1.p Q1.p' Q1.a = Pext := by
      simpa [Q1] using hp1_occ
    have hQ2_pat : extendedPattern S Q2.p Q2.p' Q2.a = Pext := by
      simpa [Q2] using hp2_occ
    have hspec1 := runAnchored_spec hA_le hQ1_valid
    have hspec2 := runAnchored_spec hA_le hQ2_valid
    rw [hQ1_pat] at hspec1
    rw [hQ2_pat] at hspec2
    dsimp only [Q1] at hspec1
    dsimp only [Q2] at hspec2
    change (∀ j, (match runAnchored S A Q1 with | some j => some j | none => runAnchored S A Q2) =
      some j → _) ∧ _
    cases hres1 : runAnchored S A Q1 with
    | some j0 =>
      refine ⟨fun j' hj' => ?_, fun h => absurd h (by simp)⟩
      have hjeq : j' = j0 := (Option.some.inj hj').symm
      rw [hjeq]
      exact hspec1.1 j0 hres1
    | none =>
      refine ⟨fun j hj => hspec2.1 j hj, fun hres2 j hj1 hj2 hjocc => ?_⟩
      -- Completeness: j lies in a τ-run info' with same Lyndon root & period per0!
      obtain ⟨info', hinfo'_mem, hRl', hRr', hR', hper', hroot', hf'⟩ :=
        hocc_in_run j hj1 hj2 hjocc
      have hsame := same_lyndonRoot_of_common_long hR0 hR' (P := Pext) (by omega)
        hp0_l hp0_r hp0_occ hRl' hRr' hjocc
      have hper'_eq : info'.period = per0 := by rw [hper', ← hsame.1, ← hper0]
      have hroot'_eq : info'.lyndonRoot = info0.lyndonRoot := by rw [hroot', ← hsame.2, ← hroot0]
      have hpR' : IsPeriod (slice S info'.run.l info'.run.r) per0 := by
        rw [← hper'_eq, hper']
        have hne' : slice S info'.run.l info'.run.r ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [slice_length S hR'.2.1, List.length_nil] at this; have := hR'.1; omega
        exact isPeriod_minPeriod hne'
      -- Since T is NOT contained in info', either t ≤ info'.run.l or info'.run.r ≤ t'!
      have hnot_T : ¬ (info'.run.l ≤ t ∧ t' ≤ info'.run.r) := fun h =>
        hT_empty ⟨info', Finset.mem_filter.mpr ⟨hinfo'_mem, h⟩⟩
      obtain ⟨hf'_l, hf'_lt, _⟩ := firstLyndonOcc_spec hR'
      let f' := info'.firstLyndonPos
      have hf'_eq : f' = firstLyndonOcc S info'.run.l info'.run.r := hf'
      by_cases hleft : t ≤ info'.run.l
      · -- Branch A: shift j left to j1 in [info'.run.l, info'.run.l + per0) -> caught by Q1!
        let j1 := info'.run.l + (j - info'.run.l) % per0
        have hj1_bounds : info'.run.l ≤ j1 ∧ j1 < info'.run.l + per0 ∧ j1 ≤ j := by
          have := Nat.mod_lt (j - info'.run.l) hper0_pos
          have := Nat.mod_le (j - info'.run.l) per0
          omega
        have hj1_occ : OccursAt Pext S j1 := by
          refine ⟨by have := hR'.2.1; omega, ?_⟩
          have hj_sl : slice S j (j + Pext.length) = Pext := hjocc.2
          rw [← hj_sl]
          apply slice_eq_of_getElem? (by rw [slice_length S (by have := hR'.2.1; omega)]; omega)
          intro k hk
          rw [slice_length S (by have := hR'.2.1; omega)] at hk
          apply periodic_getElem?_eq_of_mod_eq hR'.2.1 hpR' (by omega) (by omega)
            (by omega) (by omega)
          have hmod : j1 % per0 = j % per0 := by
            have h1 : j = info'.run.l + (j - info'.run.l) := by omega
            calc j1 % per0 = (info'.run.l % per0 + (j - info'.run.l) % per0) % per0 := by
                  simp only [j1, Nat.add_mod, Nat.mod_mod]
              _ = (info'.run.l + (j - info'.run.l)) % per0 := (Nat.add_mod _ _ _).symm
              _ = j % per0 := by rw [← h1]
          rw [Nat.add_mod, Nat.add_mod j k, hmod]
        let y1 := j1 + (q1 - p1)
        have hy1_lyndon : OccursAt (lyndonRoot S info'.run.l info'.run.r) S y1 := by
          have hL'_len : (lyndonRoot S info'.run.l info'.run.r).length = per0 := by
            rw [← hroot', hroot'_eq, hroot0]; exact hL0_len
          refine ⟨by have := hR'.2.1; omega, ?_⟩
          rw [hL'_len, ← hroot', hroot'_eq, ← hq1_lyndon]
          have h1 : slice S y1 (y1 + per0) =
              slice (slice S j1 (j1 + Pext.length)) (q1 - p1) (q1 - p1 + per0) := by
            rw [slice_slice S (by omega)]; congr 1; omega
          have h2 : slice S q1 (q1 + per0) =
              slice (slice S p1 (p1 + Pext.length)) (q1 - p1) (q1 - p1 + per0) := by
            rw [slice_slice S (by omega)]; congr 1 <;> omega
          rw [h1, h2, hj1_occ.2, hp1_occ]
        have hy1_mod : y1 % per0 = f' % per0 := by
          have := (lyndonRoot_occurs_iff_mod hR' (by omega) (by rw [← hper', hper'_eq]; omega)).mp
            hy1_lyndon
          rwa [← hper', hper'_eq, ← hf'_eq] at this
        have hy1_mem_A : y1 ∈ A := by
          apply runAnchors_subset_anchors hinfo'_mem
          have hcases : y1 = f' ∨ y1 = f' + per0 := by
            have hf_lo : info'.run.l ≤ f' := by rw [hf'_eq]; exact hf'_l
            have hf_hi : f' < info'.run.l + per0 := by rw [hf'_eq, ← hper'_eq, hper']; exact hf'_lt
            by_cases hle : f' ≤ y1
            · have hdvd : per0 ∣ y1 - f' := by
                have h1 := Nat.div_add_mod y1 per0
                have h2 := Nat.div_add_mod f' per0
                refine ⟨y1 / per0 - f' / per0, ?_⟩
                have : f' / per0 ≤ y1 / per0 := Nat.div_le_div_right hle
                have : per0 * (y1 / per0 - f' / per0) =
                    per0 * (y1 / per0) - per0 * (f' / per0) := Nat.mul_sub_left_distrib _ _ _
                omega
              obtain ⟨k, hk⟩ := hdvd
              rcases k with _ | _ | k
              · left; omega
              · right; omega
              · exfalso; have hmul : per0 * (k + 1 + 1) = per0 * k + 2 * per0 := by ring
                omega
            · exfalso
              have hdvd : per0 ∣ f' - y1 := by
                have h1 := Nat.div_add_mod y1 per0
                have h2 := Nat.div_add_mod f' per0
                refine ⟨f' / per0 - y1 / per0, ?_⟩
                have : y1 / per0 ≤ f' / per0 := Nat.div_le_div_right (by omega)
                have : per0 * (f' / per0 - y1 / per0) =
                    per0 * (f' / per0) - per0 * (y1 / per0) := Nat.mul_sub_left_distrib _ _ _
                omega
              obtain ⟨k, hk⟩ := hdvd
              rcases k with _ | k
              · omega
              · have hmul : per0 * (k + 1) = per0 * k + per0 := by ring
                omega
          rcases hcases with h1 | h2
          · rw [h1]; exact mem_runAnchors_f
          · rw [h2, ← hper'_eq]; exact mem_runAnchors_fp
        exact hspec1.2 hres1 j1 (by omega)
          (by change j1 + (extendedPattern S p p' a).length ≤ t'; omega) hj1_occ hy1_mem_A
      · -- Branch B: info'.run.r < t' -> shift j right to j2 near info'.run.r -> caught by Q2!
        have hright : info'.run.r ≤ t' := by omega
        let j2 := j + ((info'.run.r - (j + Pext.length)) / per0) * per0
        have hj2_bounds : j ≤ j2 ∧ j2 + Pext.length ≤ info'.run.r ∧
            info'.run.r - (j2 + Pext.length) < per0 := by
          have hdm := Nat.div_add_mod (info'.run.r - (j + Pext.length)) per0
          have hml := Nat.mod_lt (info'.run.r - (j + Pext.length)) hper0_pos
          rw [Nat.mul_comm] at hdm
          omega
        have hj2_occ : OccursAt Pext S j2 := by
          refine ⟨by have := hR'.2.1; omega, ?_⟩
          have hj_sl : slice S j (j + Pext.length) = Pext := hjocc.2
          rw [← hj_sl]
          apply slice_eq_of_getElem? (by rw [slice_length S (by have := hR'.2.1; omega)]; omega)
          intro k hk
          rw [slice_length S (by have := hR'.2.1; omega)] at hk
          apply periodic_getElem?_eq_of_mod_eq hR'.2.1 hpR' (by omega) (by omega)
            (by omega) (by omega)
          have hmod : j2 % per0 = j % per0 := by
            dsimp only [j2]; rw [Nat.add_mul_mod_self_right]
          rw [Nat.add_mod, Nat.add_mod j k, hmod]
        let y2 := j2 + (q2 - p2)
        have hy2_lyndon : OccursAt (lyndonRoot S info'.run.l info'.run.r) S y2 := by
          have hL'_len : (lyndonRoot S info'.run.l info'.run.r).length = per0 := by
            rw [← hroot', hroot'_eq, hroot0]; exact hL0_len
          refine ⟨by have := hR'.2.1; omega, ?_⟩
          rw [hL'_len, ← hroot', hroot'_eq, ← hq2_lyndon]
          have h1 : slice S y2 (y2 + per0) =
              slice (slice S j2 (j2 + Pext.length)) (q2 - p2) (q2 - p2 + per0) := by
            rw [slice_slice S (by omega)]; congr 1; omega
          have h2 : slice S q2 (q2 + per0) =
              slice (slice S p2 (p2 + Pext.length)) (q2 - p2) (q2 - p2 + per0) := by
            rw [slice_slice S (by omega)]; congr 1 <;> omega
          rw [h1, h2, hj2_occ.2, hp2_occ]
        have hy2_mod : y2 % per0 = f' % per0 := by
          have := (lyndonRoot_occurs_iff_mod hR' (by omega) (by rw [← hper', hper'_eq]; omega)).mp
            hy2_lyndon
          rwa [← hper', hper'_eq, ← hf'_eq] at this
        let last' := f' + ((info'.run.r - f') / info'.period - 1) * info'.period
        have hlast'_bounds : info'.run.r - 2 * per0 < last' ∧ last' + per0 ≤ info'.run.r ∧
            per0 ≤ last' ∧ last' % per0 = f' % per0 := by
          have hdiv' : 4 ≤ (info'.run.r - f') / per0 := by
            apply (Nat.le_div_iff_mul_le hper0_pos).mpr
            have := hR'.2.2.1; rw [hf'_eq] at *; rw [← hper', hper'_eq] at hf'_lt; omega
          have hdm := Nat.div_add_mod (info'.run.r - f') per0
          have hml := Nat.mod_lt (info'.run.r - f') hper0_pos
          have hmul : ((info'.run.r - f') / per0 - 1) * per0 + per0 =
              ((info'.run.r - f') / per0) * per0 := by
            have := Nat.sub_add_cancel (show 1 ≤ (info'.run.r - f') / per0 by omega)
            calc ((info'.run.r - f') / per0 - 1) * per0 + per0
                = ((info'.run.r - f') / per0 - 1 + 1) * per0 := by rw [Nat.add_mul, Nat.one_mul]
              _ = ((info'.run.r - f') / per0) * per0 := by rw [this]
          rw [Nat.mul_comm] at hdm
          have hlast'_eq : last' = f' + ((info'.run.r - f') / per0 - 1) * per0 := by
            dsimp only [last']; rw [hper'_eq]
          have hge_p : per0 ≤ last' := by
            have : 3 * per0 ≤ ((info'.run.r - f') / per0 - 1) * per0 :=
              Nat.mul_le_mul_right per0 (by omega)
            omega
          refine ⟨by omega, by omega, hge_p, ?_⟩
          rw [hlast'_eq, Nat.add_mul_mod_self_right]
        have hy2_mem_A : y2 ∈ A := by
          apply runAnchors_subset_anchors hinfo'_mem
          have hy2_hi : y2 + per0 ≤ info'.run.r := by omega
          have hy2_lo : info'.run.r < y2 + 3 * per0 := by omega
          have hcases : y2 = last' ∨ y2 = last' - per0 := by
            by_cases hle : y2 ≤ last'
            · have hdvd : per0 ∣ last' - y2 := by
                have h1 := Nat.div_add_mod last' per0
                have h2 := Nat.div_add_mod y2 per0
                refine ⟨last' / per0 - y2 / per0, ?_⟩
                have : y2 / per0 ≤ last' / per0 := Nat.div_le_div_right hle
                have : per0 * (last' / per0 - y2 / per0) =
                    per0 * (last' / per0) - per0 * (y2 / per0) := Nat.mul_sub_left_distrib _ _ _
                omega
              obtain ⟨k, hk⟩ := hdvd
              rcases k with _ | _ | k
              · left; omega
              · right; omega
              · exfalso; have hmul : per0 * (k + 1 + 1) = per0 * k + 2 * per0 := by ring
                omega
            · exfalso
              have hdvd : per0 ∣ y2 - last' := by
                have h1 := Nat.div_add_mod last' per0
                have h2 := Nat.div_add_mod y2 per0
                refine ⟨y2 / per0 - last' / per0, ?_⟩
                have : last' / per0 ≤ y2 / per0 := Nat.div_le_div_right (by omega)
                have : per0 * (y2 / per0 - last' / per0) =
                    per0 * (y2 / per0) - per0 * (last' / per0) := Nat.mul_sub_left_distrib _ _ _
                omega
              obtain ⟨k, hk⟩ := hdvd
              rcases k with _ | k
              · omega
              · have hmul : per0 * (k + 1) = per0 * k + per0 := by ring
                omega
          rcases hcases with h1 | h2
          · rw [h1]; exact mem_runAnchors_last
          · rw [h2, ← hper'_eq]; exact mem_runAnchors_last_sub
        exact hspec2.2 hres2 j2 (by omega) (by omega) hj2_occ hy2_mem_A
  · rw [dite_eq_right hO]
    refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 hjocc => ?_⟩
    obtain ⟨info, hinfo_mem, hRl, hRr, _, _, _, _⟩ := hocc_in_run j hj1 hj2 hjocc
    exact hO ⟨info, (hoccRuns_mem info).mpr ⟨hinfo_mem, j, hRl, hRr, hjocc⟩⟩

end Helpers

section MainTheorem

variable {α : Type u}

/-- **Theorem 3.7 (`\label{thm:long-ipm}`, unconditional soundness and completeness)**:
for any `τ ≥ 4` with `2 * τ ≤ |S|`, any `τ`-partitioning set `P` with periodic avoidance, and
any valid extended query `(p, p', t, t', a)` with `5 * τ < |S[p .. p') ++ a|`,
`extendedIPMQuery S τ P p p' t t' a` returns `some j` iff `S[p .. p') ++ a` occurs in
`S[t .. t')`, and any returned `j` is a genuine occurrence in `[t, t' - |P|]`. -/
theorem extendedIPMQuery_spec [LinearOrder α] {S : List α} {τ : ℕ} {P : Finset ℕ}
    (hP : IsTauPartitioningSet S τ P) (havoid : HasPeriodicAvoidance S τ P)
    {p p' t t' : ℕ} {a : Option α}
    (hp : p ≤ p') (hp' : p' ≤ S.length) (ht : t ≤ t') (ht' : t' ≤ S.length)
    (hlong : 5 * τ < (extendedPattern S p p' a).length) :
    let res := extendedIPMQuery S τ P p p' t t' a
    (∀ j, res = some j → t ≤ j ∧ j + (extendedPattern S p p' a).length ≤ t' ∧
      OccursAt (extendedPattern S p p' a) S j) ∧
    (res = none → ∀ j, t ≤ j → j + (extendedPattern S p p' a).length ≤ t' →
      ¬ OccursAt (extendedPattern S p p' a) S j) := by
  have hτ4 : 4 ≤ τ := hP.tau_ge
  set Pext := extendedPattern S p p' a
  have hPlen : Pext.length = (p' - p) + a.toList.length := extendedPattern_length S hp' a
  have ha_len : a.toList.length ≤ 1 := by cases a <;> simp
  have hp_sub_len : 5 * τ ≤ p' - p := by omega
  set A := extendedIPMAnchors S τ P
  have hA_le : ∀ y ∈ A, y ≤ S.length := extendedIPMAnchors_le hP havoid
  set runs := computeTauRuns S τ P
  have hrun_of_mem : ∀ info ∈ runs, IsTauRun S τ info.run.l info.run.r ∧
      info.period = minPeriod (slice S info.run.l info.run.r) ∧
      info.lyndonRoot = lyndonRoot S info.run.l info.run.r ∧
      info.firstLyndonPos = firstLyndonOcc S info.run.l info.run.r :=
    fun info hinfo => (computeTauRuns_spec hP havoid info).mp hinfo
  have hmem_of_run : ∀ R : TauRun, IsTauRun S τ R.l R.r →
      ∃ info ∈ runs, info.run = R ∧
        info.period = minPeriod (slice S R.l R.r) ∧
        info.lyndonRoot = lyndonRoot S R.l R.r ∧
        info.firstLyndonPos = firstLyndonOcc S R.l R.r := by
    intro R hR
    let info : TauRunInfo α :=
      ⟨R, minPeriod (slice S R.l R.r), lyndonRoot S R.l R.r, firstLyndonOcc S R.l R.r⟩
    exact ⟨info, (computeTauRuns_spec hP havoid info).mpr ⟨hR, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  by_cases hfit : t + Pext.length ≤ t'
  · set T_runs := runs.filter fun info => info.run.l ≤ t ∧ t' ≤ info.run.r
    by_cases hT : T_runs.Nonempty
    · -- ==================== STEP 1: T lies in a τ-run infoT ====================
      rw [extendedIPMQuery_of_step1 hfit hT]
      set infoT := hT.choose
      have hinfoT_mem := Finset.mem_filter.mp hT.choose_spec
      obtain ⟨hRT, hperT, hrootT, hfT⟩ := hrun_of_mem infoT hinfoT_mem.1
      have hTl : infoT.run.l ≤ t := hinfoT_mem.2.1
      have hTr : t' ≤ infoT.run.r := hinfoT_mem.2.2
      set P_runs := runs.filter fun info => info.run.l ≤ p ∧ p' ≤ info.run.r
      have hno_occ_of_not_per : ∀ j, t ≤ j → j + Pext.length ≤ t' → OccursAt Pext S j →
          4 * minPeriod Pext ≤ τ := by
        intro j hj1 hj2 hjocc
        have hsub : slice S j (j + Pext.length) =
            slice (slice S infoT.run.l infoT.run.r) (j - infoT.run.l)
              (j + Pext.length - infoT.run.l) := by
          rw [slice_slice S (by omega)]; congr 1 <;> omega
        rw [← hjocc.2, hsub]
        have := minPeriod_slice_le (T := slice S infoT.run.l infoT.run.r)
          (l := j - infoT.run.l) (r := j + Pext.length - infoT.run.l)
          (by rw [slice_length S hRT.2.1]; omega)
        have := hRT.2.2.2.1
        omega
      by_cases hP_ne : P_runs.Nonempty
      · rw [dite_eq_left hP_ne]
        set infoP := hP_ne.choose
        have hinfoP_mem := Finset.mem_filter.mp hP_ne.choose_spec
        obtain ⟨hRP, hperP, hrootP, hfP⟩ := hrun_of_mem infoP hinfoP_mem.1
        have hPl : infoP.run.l ≤ p := hinfoP_mem.2.1
        have hPr : p' ≤ infoP.run.r := hinfoP_mem.2.2
        have hne_RP : slice S infoP.run.l infoP.run.r ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [slice_length S hRP.2.1, List.length_nil] at this; have := hRP.1; omega
        have hpP_pos : 0 < infoP.period := by rw [hperP]; exact minPeriod_pos hne_RP
        have h4pP : 4 * infoP.period ≤ τ := by rw [hperP]; exact hRP.2.2.2.1
        have hpRP : IsPeriod (slice S infoP.run.l infoP.run.r) infoP.period := by
          rw [hperP]; exact isPeriod_minPeriod hne_RP
        have hmin_pp' : minPeriod (slice S p p') = infoP.period := by
          rw [hperP]
          exact minPeriod_eq_of_sub_tauRun hRP hPl hPr (by omega)
        by_cases ha_ok : match a with | none => True | some c => S[p' - infoP.period]? = some c
        · rw [dite_eq_left ?ha_ok_goal]
          swap
          · exact ha_ok
          by_cases hroot : infoP.lyndonRoot = infoT.lyndonRoot ∧ infoP.period = infoT.period
          · rw [ite_eq_left hroot]
            have hpRT : IsPeriod (slice S infoT.run.l infoT.run.r) infoP.period := by
              rw [hroot.2, hperT]
              have hneT : slice S infoT.run.l infoT.run.r ≠ [] := by
                intro hnil; have := congrArg List.length hnil
                rw [slice_length S hRT.2.1, List.length_nil] at this; have := hRT.1; omega
              exact isPeriod_minPeriod hneT
            have hstep1_iff : ∀ j, t ≤ j → j + Pext.length ≤ t' →
                (OccursAt Pext S j ↔ OccursAt (slice S p p') S j) := by
              intro j hj1 hj2
              constructor
              · exact occursAt_slice_of_occursAt_ext hp'
              · intro hjocc
                refine ⟨by have := hRT.2.1; omega, ?_⟩
                apply List.ext_getElem?
                intro k
                by_cases hk : k < Pext.length
                · rw [slice_getElem?, ite_eq_left (by omega)]
                  by_cases hk1 : k < p' - p
                  · have hget := congrArg (fun l => l[k]?) hjocc.2
                    rw [slice_length S hp', slice_getElem?, ite_eq_left (by omega)] at hget
                    rw [hget]
                    dsimp only [Pext]
                    rw [extendedPattern_eq_append,
                      List.getElem?_append_left (by rw [slice_length S hp']; exact hk1)]
                  · cases a with
                    | none => simp at hPlen; omega
                    | some c =>
                      have hk_eq : k = p' - p := by simp at hPlen; omega
                      subst hk_eq
                      dsimp only [Pext]
                      rw [extendedPattern_some,
                        List.getElem?_append_right (by rw [slice_length S hp']),
                        slice_length S hp', Nat.sub_self]
                      change S[j + (p' - p)]? = some c
                      rw [← ha_ok]
                      have hper_step : S[j + (p' - p)]? = S[j + (p' - p - infoP.period)]? :=
                        periodic_getElem?_eq_of_mod_eq hRT.2.1 hpRT (by omega) (by omega)
                          (by omega) (by omega) (by
                            have : j + (p' - p) = j + (p' - p - infoP.period) + infoP.period := by
                              omega
                            rw [this, Nat.add_mod_right])
                      have hget := congrArg (fun l => l[p' - p - infoP.period]?) hjocc.2
                      rw [slice_length S hp', slice_getElem?, ite_eq_left (by omega),
                        slice_getElem?, ite_eq_left (by omega)] at hget
                      have heq_idx : p + (p' - p - infoP.period) = p' - infoP.period := by omega
                      rw [heq_idx] at hget
                      exact hper_step.trans hget
                · rw [slice_getElem?, ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
            have hmod_base := step1_occursAt_iff_mod hRP hRT
              (by rw [← hrootP, ← hrootT]; exact hroot.1)
              (by rw [← hperP, ← hperT]; exact hroot.2)
              (P := slice S p p') (by rw [slice_length S hp']; omega)
              hPl (by rw [slice_length S hp']; omega)
              ⟨by rw [slice_length S hp']; omega, by rw [slice_length S hp']; congr 1; omega⟩
              hTl hTr
            let xP := (infoP.firstLyndonPos + infoP.period * (p / infoP.period + 1) - p) %
              infoP.period
            let xT := (infoT.firstLyndonPos + infoP.period * (t / infoP.period + 1) - t) %
              infoP.period
            have hmod_T : (t + xT) % infoP.period = infoT.firstLyndonPos % infoP.period := by
              have hge : t ≤ infoT.firstLyndonPos + infoP.period * (t / infoP.period + 1) := by
                have := Nat.lt_mul_div_succ t hpP_pos; omega
              have h1 : (t + (infoT.firstLyndonPos + infoP.period * (t / infoP.period + 1) - t)) %
                  infoP.period = infoT.firstLyndonPos % infoP.period := by
                have : t + (infoT.firstLyndonPos + infoP.period * (t / infoP.period + 1) - t) =
                    infoT.firstLyndonPos + infoP.period * (t / infoP.period + 1) := by omega
                rw [this, Nat.add_mul_mod_self_left]
              simpa only [xT, Nat.add_mod, Nat.mod_mod] using h1
            have hPext_eq : (extendedPattern S p p' a).length = Pext.length := rfl
            exact step1FourCaseWitness_spec_of_mod_iff hpP_pos
              (Nat.mod_lt _ hpP_pos) (Nat.mod_lt _ hpP_pos)
              (by have := Nat.mod_lt (infoP.firstLyndonPos + infoP.period *
                (p / infoP.period + 1) - p) hpP_pos; omega)
              (by have := Nat.mod_lt (infoT.firstLyndonPos + infoP.period *
                (t / infoP.period + 1) - t) hpP_pos; omega)
              ht hmod_T (fun j hj1 hj2 => by
                rw [hstep1_iff j hj1 hj2]
                have := hmod_base j hj1 (by rw [slice_length S hp']; omega)
                simpa only [← hperP, ← hfP, ← hfT] using this)
          · rw [ite_eq_right hroot]
            refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 hjocc => ?_⟩
            have hocc_sub := occursAt_slice_of_occursAt_ext hp' hjocc
            have hsame := same_lyndonRoot_of_common_long hRP hRT
              (P := slice S p p') (by rw [slice_length S hp']; omega)
              hPl (by rw [slice_length S hp']; omega)
              ⟨by rw [slice_length S hp']; omega, by rw [slice_length S hp']; congr 1; omega⟩
              (by omega) (by rw [slice_length S hp']; omega) hocc_sub
            exact hroot ⟨by rw [hrootP, hrootT]; exact hsame.2,
              by rw [hperP, hperT]; exact hsame.1⟩
        · rw [dite_eq_right ?ha_ok_neg]
          swap
          · exact ha_ok
          refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 hjocc => ?_⟩
          have h4p_Pext := hno_occ_of_not_per j hj1 hj2 hjocc
          cases a with
          | none => exact ha_ok trivial
          | some c =>
            have hne_Pext : Pext ≠ [] := List.ne_nil_of_length_pos (by omega)
            let q := minPeriod Pext
            have hq : IsPeriod Pext q := isPeriod_minPeriod hne_Pext
            have hq_pos : 0 < q := hq.1
            have hsub_P : slice Pext 0 (p' - p) = slice S p p' := by
              dsimp only [Pext]
              rw [extendedPattern_some]
              have hlen1 : (slice S p p').length = p' - p := slice_length S hp'
              rw [← hlen1, slice_append_prefix]
            have hq_per_pp' : IsPeriod (slice S p p') q := by
              rw [← hsub_P]; exact isPeriod_slice hq (by rw [hPlen]; simp)
            have hne_pp' : slice S p p' ≠ [] := by
              intro hnil; have := congrArg List.length hnil
              rw [slice_length S hp', List.length_nil] at this; omega
            have hp_per_pp' : IsPeriod (slice S p p') infoP.period := by
              rw [← hmin_pp']; exact isPeriod_minPeriod hne_pp'
            have hgcd : IsPeriod (slice S p p') (Nat.gcd q infoP.period) := by
              apply fine_wilf hq_per_pp' hp_per_pp'
              rw [slice_length S hp']
              have := Nat.gcd_pos_of_pos_left infoP.period hq.1
              omega
            have hge : infoP.period ≤ Nat.gcd q infoP.period := by
              simpa only [hmin_pp'] using minPeriod_le_of_isPeriod hgcd
            have hdvd : infoP.period ∣ q := by
              have hEq : Nat.gcd q infoP.period = infoP.period :=
                le_antisymm (Nat.gcd_le_right _ hpP_pos) hge
              rw [← hEq]; exact Nat.gcd_dvd_left _ _
            have hstep := hq.2 (p' - p - q) (by rw [hPlen]; simp; omega)
            have heq_rhs : p' - p - q + q = p' - p := by omega
            rw [heq_rhs] at hstep
            have hget_c : Pext[p' - p]? = some c := by
              dsimp only [Pext]
              rw [extendedPattern_some,
                List.getElem?_append_right (by rw [slice_length S hp']),
                slice_length S hp', Nat.sub_self]; rfl
            have hget_l : Pext[p' - p - q]? = S[p' - q]? := by
              dsimp only [Pext]
              rw [extendedPattern_some,
                List.getElem?_append_left (by rw [slice_length S hp']; omega),
                slice_getElem?, ite_eq_left (by omega)]
              congr 1; omega
            have hper_q : S[p' - q]? = S[p' - infoP.period]? := by
              apply periodic_getElem?_eq_of_mod_eq hRP.2.1 hpRP (by omega) (by omega)
                (by omega) (by omega)
              obtain ⟨k, hk⟩ := hdvd
              have hk1 : 1 ≤ k := by
                rcases k with _ | k
                · simp at hk; have := hq.1; omega
                · omega
              have h1 : p' - q + k * infoP.period = p' := by rw [Nat.mul_comm] at hk; omega
              have h2 : p' - infoP.period + infoP.period = p' := by omega
              calc (p' - q) % infoP.period
                  = (p' - q + k * infoP.period) % infoP.period :=
                    (Nat.add_mul_mod_self_right _ _ _).symm
                _ = (p' - infoP.period + infoP.period) % infoP.period := by rw [h1, h2]
                _ = (p' - infoP.period) % infoP.period := Nat.add_mod_right _ _
            exact ha_ok (hper_q.symm.trans (hget_l.symm.trans (hstep.trans hget_c)))
      · rw [dite_eq_right hP_ne]
        refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 hjocc => ?_⟩
        have h4p_Pext := hno_occ_of_not_per j hj1 hj2 hjocc
        have hsub_P : slice Pext 0 (p' - p) = slice S p p' := by
          dsimp only [Pext]
          rw [extendedPattern_eq_append]
          have hlen1 : (slice S p p').length = p' - p := slice_length S hp'
          rw [← hlen1, slice_append_prefix]
        have h4p_pp' : 4 * minPeriod (slice S p p') ≤ τ := by
          rw [← hsub_P]
          have := minPeriod_slice_le (T := Pext) (l := 0) (r := p' - p) (by omega)
          omega
        obtain ⟨R, ⟨hR, hRl, hRr⟩, _⟩ := exists_unique_tauRun_containing hp' (by omega) h4p_pp'
        obtain ⟨info, hinfo_mem, hinfo_run, _, _, _⟩ := hmem_of_run R hR
        exact hP_ne ⟨info, Finset.mem_filter.mpr ⟨hinfo_mem, by rw [hinfo_run]; exact ⟨hRl, hRr⟩⟩⟩
    · -- ==================== STEP 2: per(T) > τ / 4 ====================
      rw [extendedIPMQuery_of_step2 hfit hT]
      let coreAnchors := P.filter fun x => p + τ < x ∧ x < p + 4 * τ
      by_cases hI : coreAnchors.Nonempty
      · -- -------------------- Case I: anchor x ∈ (p + τ, p + 4 * τ) ∩ P --------------------
        rw [dite_eq_left hI]
        let x := coreAnchors.min' hI
        have hx_flt := Finset.mem_filter.mp (Finset.min'_mem coreAnchors hI)
        have hxP : x ∈ P := hx_flt.1
        obtain ⟨hx_lo, hx_hi⟩ := hx_flt.2
        have hxA : x ∈ A := Finset.mem_union_left _ hxP
        have hspec := runAnchored_spec hA_le
          (q := ⟨p, x, p', t, t', a⟩)
          ⟨by dsimp only; omega, by dsimp only; omega, hp', ht, ht', hxA⟩
        refine ⟨hspec.1, fun hnone j hj1 hj2 hjocc => ?_⟩
        have hocc_sub := occursAt_slice_of_occursAt_ext hp' hjocc
        let y := j + (x - p)
        have hctx : slice S (x - τ) (x + τ + 1) = slice S (y - τ) (y + τ + 1) := by
          have h1 := slice_eq_of_occursAt_sub hp' hocc_sub (a := x - τ) (b := x + τ + 1)
            (by omega) (by omega) (by omega)
          have e1 : j + (x - τ - p) = y - τ := by omega
          have e2 : j + (x + τ + 1 - p) = y + τ + 1 := by omega
          rw [e1, e2] at h1
          exact h1.symm
        have hyP : y ∈ P :=
          (hP.cond_a x y (by omega) (by omega) (by omega) (by omega) hctx).mp hxP
        exact hspec.2 hnone j hj1 hj2 hjocc (Finset.mem_union_left _ hyP)
      · -- -------------------- Case II: (p + τ, p + 4 * τ) is P-free --------------------
        rw [dite_eq_right hI]
        have hcore_free : ∀ k, p + τ < k → k < p + 4 * τ → k ∉ P := fun k hk1 hk2 hkP =>
          hI ⟨k, Finset.mem_filter.mpr ⟨hkP, hk1, hk2⟩⟩
        have h4p_core : 4 * minPeriod (slice S (p + τ) (p + 4 * τ + 1)) ≤ τ :=
          hP.cond_c (p + τ) (p + 4 * τ) (by omega) (by omega) (by omega) hcore_free
        obtain ⟨R0, ⟨hR0, hR0_l, hR0_r⟩, _⟩ :=
          exists_unique_tauRun_containing (by omega : p + 4 * τ + 1 ≤ S.length) (by omega) h4p_core
        obtain ⟨info0, hinfo0_mem, hinfo0_run, _, _, _⟩ := hmem_of_run R0 hR0
        set R_runs := runs.filter fun info => info.run.l ≤ p + τ ∧ p + 4 * τ + 1 ≤ info.run.r
        have hR : R_runs.Nonempty :=
          ⟨info0, Finset.mem_filter.mpr ⟨hinfo0_mem, by rw [hinfo0_run]; exact ⟨hR0_l, hR0_r⟩⟩⟩
        rw [dite_eq_left hR]
        set infoR := hR.choose
        have hinfoR_flt := Finset.mem_filter.mp hR.choose_spec
        obtain ⟨hRR, hperR, _, _⟩ := hrun_of_mem infoR hinfoR_flt.1
        have hRl : infoR.run.l ≤ p + τ := hinfoR_flt.2.1
        have hRr : p + 4 * τ + 1 ≤ infoR.run.r := hinfoR_flt.2.2
        have hneR : slice S infoR.run.l infoR.run.r ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [slice_length S hRR.2.1, List.length_nil] at this; have := hRR.1; omega
        have hperR_pos : 0 < infoR.period := by rw [hperR]; exact minPeriod_pos hneR
        have h4pR : 4 * infoR.period ≤ τ := by rw [hperR]; exact hRR.2.2.2.1
        have hpRR : IsPeriod (slice S infoR.run.l infoR.run.r) infoR.period := by
          rw [hperR]; exact isPeriod_minPeriod hneR
        by_cases hr_brk : infoR.run.r < p'
        · -- Subcase II(a1): infoR ends strictly inside S[p..p') -> anchor at infoR.run.r
          rw [ite_eq_left hr_brk]
          have hrA : infoR.run.r ∈ A := runAnchors_subset_anchors hinfoR_flt.1 mem_runAnchors_r
          have hspec := runAnchored_spec hA_le
            (q := ⟨p, infoR.run.r, p', t, t', a⟩)
            ⟨by dsimp only; omega, by dsimp only; omega, hp', ht, ht', hrA⟩
          refine ⟨hspec.1, fun hnone j hj1 hj2 hjocc => ?_⟩
          have hocc_sub := occursAt_slice_of_occursAt_ext hp' hjocc
          have hsub_eq := slice_eq_of_occursAt_sub hp' hocc_sub (a := p + τ) (b := infoR.run.r)
            (by omega) (by omega) (by omega)
          have hmin_sub : minPeriod (slice S (p + τ) infoR.run.r) = infoR.period := by
            rw [hperR]
            exact minPeriod_eq_of_sub_tauRun hRR hRl le_rfl (by omega)
          have h4p_j : 4 * minPeriod (slice S (j + τ) (j + (infoR.run.r - p))) ≤ τ := by
            have heq : j + (p + τ - p) = j + τ := by omega
            rw [heq] at hsub_eq
            rw [hsub_eq, hmin_sub]; exact h4pR
          obtain ⟨R', ⟨hR', hR'l, hR'r⟩, _⟩ := exists_unique_tauRun_containing
            (by omega : j + (infoR.run.r - p) ≤ S.length) (by omega) h4p_j
          have hmin_R' : minPeriod (slice S R'.l R'.r) = infoR.period := by
            have h1 := minPeriod_eq_of_sub_tauRun hR' hR'l hR'r (by have := hR'.2.2.2.1; omega)
            have heq : j + (p + τ - p) = j + τ := by omega
            rw [heq] at hsub_eq
            rw [← h1, hsub_eq, hmin_sub]
          have hR'r_eq : R'.r = j + (infoR.run.r - p) := by
            by_contra hne_r
            have hlt_r : j + (infoR.run.r - p) < R'.r := by omega
            have hneR' : slice S R'.l R'.r ≠ [] := by
              intro hnil; have := congrArg List.length hnil
              rw [slice_length S hR'.2.1, List.length_nil] at this; have := hR'.1; omega
            have hpR' : IsPeriod (slice S R'.l R'.r) infoR.period := by
              rw [← hmin_R']; exact isPeriod_minPeriod hneR'
            have hper_eq := periodic_getElem?_eq_of_mod_eq hR'.2.1 hpR'
              (i := j + (infoR.run.r - p)) (j := j + (infoR.run.r - p) - infoR.period)
              (by omega) hlt_r (by omega) (by omega) (by
                have : j + (infoR.run.r - p) =
                    j + (infoR.run.r - p) - infoR.period + infoR.period := by omega
                conv_lhs => rw [this]
                exact Nat.add_mod_right _ _)
            have hget1 := congrArg (fun l => l[infoR.run.r - p]?) hocc_sub.2
            rw [slice_length S hp', slice_getElem?, slice_getElem?,
              ite_eq_left (by omega), ite_eq_left (by omega)] at hget1
            have e1 : p + (infoR.run.r - p) = infoR.run.r := by omega
            rw [e1] at hget1
            have hget2 := congrArg (fun l => l[infoR.run.r - p - infoR.period]?) hocc_sub.2
            rw [slice_length S hp', slice_getElem?, slice_getElem?,
              ite_eq_left (by omega), ite_eq_left (by omega)] at hget2
            have e2 : p + (infoR.run.r - p - infoR.period) = infoR.run.r - infoR.period := by omega
            have e3 : j + (infoR.run.r - p - infoR.period) =
                j + (infoR.run.r - p) - infoR.period := by omega
            rw [e2, e3] at hget2
            have hmatch : S[infoR.run.r]? =
                S[infoR.run.r - minPeriod (slice S infoR.run.l infoR.run.r)]? := by
              rw [← hperR]
              exact hget1.symm.trans (hper_eq.trans hget2)
            exact hRR.2.2.2.2.2 (by omega)
              (minPeriod_extend_right_eq (by have := hRR.2.2.1; omega) (by omega) hmatch)
          obtain ⟨info', hinfo'_mem, hinfo'_run, _, _, _⟩ := hmem_of_run R' hR'
          have hyA : j + (infoR.run.r - p) ∈ A := by
            rw [← hR'r_eq, ← hinfo'_run]
            exact runAnchors_subset_anchors hinfo'_mem mem_runAnchors_r
          exact hspec.2 hnone j hj1 hj2 hjocc hyA
        · rw [ite_eq_right hr_brk]
          by_cases hl_brk : p < infoR.run.l
          · -- Subcase II(a2): infoR starts strictly inside S[p..p') -> anchor at infoR.run.l
            rw [ite_eq_left hl_brk]
            have hlA : infoR.run.l ∈ A := runAnchors_subset_anchors hinfoR_flt.1 mem_runAnchors_l
            have hspec := runAnchored_spec hA_le
              (q := ⟨p, infoR.run.l, p', t, t', a⟩)
              ⟨by dsimp only; omega, by dsimp only; omega, hp', ht, ht', hlA⟩
            refine ⟨hspec.1, fun hnone j hj1 hj2 hjocc => ?_⟩
            have hocc_sub := occursAt_slice_of_occursAt_ext hp' hjocc
            have hsub_eq := slice_eq_of_occursAt_sub hp' hocc_sub (a := infoR.run.l) (b := p')
              (by omega) (by omega) le_rfl
            have hmin_sub : minPeriod (slice S infoR.run.l p') = infoR.period := by
              rw [hperR]
              exact minPeriod_eq_of_sub_tauRun hRR le_rfl (by omega) (by omega)
            have h4p_j : 4 * minPeriod (slice S (j + (infoR.run.l - p)) (j + (p' - p))) ≤ τ := by
              rw [hsub_eq, hmin_sub]; exact h4pR
            obtain ⟨R', ⟨hR', hR'l, hR'r⟩, _⟩ := exists_unique_tauRun_containing
              (by omega : j + (p' - p) ≤ S.length) (by omega) h4p_j
            have hmin_R' : minPeriod (slice S R'.l R'.r) = infoR.period := by
              have h1 := minPeriod_eq_of_sub_tauRun hR' hR'l hR'r (by have := hR'.2.2.2.1; omega)
              rw [← h1, hsub_eq, hmin_sub]
            have hR'l_eq : R'.l = j + (infoR.run.l - p) := by
              by_contra hne_l
              have hlt_l : R'.l < j + (infoR.run.l - p) := by omega
              have hneR' : slice S R'.l R'.r ≠ [] := by
                intro hnil; have := congrArg List.length hnil
                rw [slice_length S hR'.2.1, List.length_nil] at this; have := hR'.1; omega
              have hpR' : IsPeriod (slice S R'.l R'.r) infoR.period := by
                rw [← hmin_R']; exact isPeriod_minPeriod hneR'
              have hper_eq := periodic_getElem?_eq_of_mod_eq hR'.2.1 hpR'
                (i := j + (infoR.run.l - p) - 1) (j := j + (infoR.run.l - p) - 1 + infoR.period)
                (by omega) (by omega) (by omega) (by omega) (Nat.add_mod_right _ _).symm
              have hget1 := congrArg (fun l => l[infoR.run.l - p - 1]?) hocc_sub.2
              rw [slice_length S hp', slice_getElem?, slice_getElem?,
                ite_eq_left (by omega), ite_eq_left (by omega)] at hget1
              have e1 : p + (infoR.run.l - p - 1) = infoR.run.l - 1 := by omega
              have e2 : j + (infoR.run.l - p - 1) = j + (infoR.run.l - p) - 1 := by omega
              rw [e1, e2] at hget1
              have hget2 := congrArg (fun l => l[infoR.run.l - p - 1 + infoR.period]?) hocc_sub.2
              rw [slice_length S hp', slice_getElem?, slice_getElem?,
                ite_eq_left (by omega), ite_eq_left (by omega)] at hget2
              have e3 : p + (infoR.run.l - p - 1 + infoR.period) =
                  infoR.run.l - 1 + infoR.period := by omega
              have e4 : j + (infoR.run.l - p - 1 + infoR.period) =
                  j + (infoR.run.l - p) - 1 + infoR.period := by omega
              rw [e3, e4] at hget2
              have hmatch : S[infoR.run.l - 1]? =
                  S[infoR.run.l - 1 + minPeriod (slice S infoR.run.l infoR.run.r)]? := by
                rw [← hperR]
                exact hget1.symm.trans (hper_eq.trans hget2)
              exact hRR.2.2.2.2.1 (by omega)
                (minPeriod_extend_left_eq (by omega) (by have := hRR.2.2.1; omega) hRR.2.1 hmatch)
            obtain ⟨info', hinfo'_mem, hinfo'_run, _, _, _⟩ := hmem_of_run R' hR'
            have hyA : j + (infoR.run.l - p) ∈ A := by
              rw [← hR'l_eq, ← hinfo'_run]
              exact runAnchors_subset_anchors hinfo'_mem mem_runAnchors_l
            exact hspec.2 hnone j hj1 hj2 hjocc hyA
          · rw [ite_eq_right hl_brk]
            -- Now infoR.run.l ≤ p ∧ p' ≤ infoR.run.r, so S[p..p') has minPeriod = infoR.period!
            have hmin_pp' : minPeriod (slice S p p') = infoR.period := by
              rw [hperR]
              exact minPeriod_eq_of_sub_tauRun hRR (by omega) (by omega) (by omega)
            by_cases ha_brk :
                match a with | none => False | some c => S[p' - infoR.period]? ≠ some c
            · rw [dite_eq_left ?ha_brk_pos]
              swap
              · exact ha_brk
              -- Subcase II(a3): a = some c breaks period infoR.period -> lookup QL
              set QL := runs.filter fun info =>
                info.run.l + (p' - p) ≤ info.run.r ∧
                slice S (info.run.r - (p' - p)) info.run.r = slice S p p'
              have hocc_gives_QL : ∀ j, t ≤ j → j + Pext.length ≤ t' → OccursAt Pext S j →
                  ∃ info' ∈ QL, info'.run.r = j + (p' - p) := by
                intro j hj1 hj2 hjocc
                have hocc_sub := occursAt_slice_of_occursAt_ext hp' hjocc
                have h4p_j : 4 * minPeriod (slice S j (j + (p' - p))) ≤ τ := by
                  have h1 : slice S j (j + (p' - p)) = slice S p p' := by
                    simpa [slice_length S hp'] using hocc_sub.2
                  rw [h1, hmin_pp']; exact h4pR
                obtain ⟨R', ⟨hR', hR'l, hR'r⟩, _⟩ := exists_unique_tauRun_containing
                  (by omega : j + (p' - p) ≤ S.length) (by omega) h4p_j
                have hmin_R' : minPeriod (slice S R'.l R'.r) = infoR.period := by
                  have h1 := minPeriod_eq_of_sub_tauRun hR' hR'l hR'r
                    (by have := hR'.2.2.2.1; omega)
                  have h2 : slice S j (j + (p' - p)) = slice S p p' := by
                    simpa [slice_length S hp'] using hocc_sub.2
                  rw [← h1, h2, hmin_pp']
                have hR'r_eq : R'.r = j + (p' - p) := by
                  by_contra hne_r
                  have hlt_r : j + (p' - p) < R'.r := by omega
                  cases a with
                  | none => exact ha_brk
                  | some c =>
                    have hneR' : slice S R'.l R'.r ≠ [] := by
                      intro hnil; have := congrArg List.length hnil
                      rw [slice_length S hR'.2.1, List.length_nil] at this; have := hR'.1; omega
                    have hpR' : IsPeriod (slice S R'.l R'.r) infoR.period := by
                      rw [← hmin_R']; exact isPeriod_minPeriod hneR'
                    have hper_eq := periodic_getElem?_eq_of_mod_eq hR'.2.1 hpR'
                      (i := j + (p' - p)) (j := j + (p' - p) - infoR.period)
                      (by omega) hlt_r (by omega) (by omega) (by
                        have : j + (p' - p) = j + (p' - p) - infoR.period + infoR.period := by omega
                        conv_lhs => rw [this]
                        exact Nat.add_mod_right _ _)
                    have hget_c := congrArg (fun l => l[p' - p]?) hjocc.2
                    rw [slice_getElem?, ite_eq_left (by simp at hPlen; omega)] at hget_c
                    have hrhs_c : Pext[p' - p]? = some c := by
                      dsimp only [Pext]
                      rw [extendedPattern_some,
                        List.getElem?_append_right (by rw [slice_length S hp']),
                        slice_length S hp', Nat.sub_self]; rfl
                    rw [hrhs_c] at hget_c
                    have hget_prev := congrArg (fun l => l[p' - p - infoR.period]?) hocc_sub.2
                    rw [slice_length S hp', slice_getElem?, slice_getElem?,
                      ite_eq_left (by omega), ite_eq_left (by omega)] at hget_prev
                    have e1 : p + (p' - p - infoR.period) = p' - infoR.period := by omega
                    have e2 : j + (p' - p - infoR.period) = j + (p' - p) - infoR.period := by omega
                    rw [e1, e2] at hget_prev
                    exact ha_brk (hget_prev.symm.trans (hper_eq.symm.trans hget_c))
                obtain ⟨info', hinfo'_mem, hinfo'_run, _, _, _⟩ := hmem_of_run R' hR'
                have hinfo'_r : info'.run.r = j + (p' - p) := by rw [hinfo'_run]; exact hR'r_eq
                have hinfo'_l : info'.run.l ≤ j := by rw [hinfo'_run]; exact hR'l
                have hslice_eq : slice S (info'.run.r - (p' - p)) info'.run.r = slice S p p' := by
                  have hsub : info'.run.r - (p' - p) = j := by omega
                  rw [hsub, hinfo'_r]
                  simpa [slice_length S hp'] using hocc_sub.2
                exact ⟨info', Finset.mem_filter.mpr ⟨hinfo'_mem, by omega, hslice_eq⟩, hinfo'_r⟩
              by_cases hQ : QL.Nonempty
              · rw [dite_eq_left hQ]
                set infoQ := hQ.choose
                have hinfoQ_flt := Finset.mem_filter.mp hQ.choose_spec
                obtain ⟨hRQ, _, _, _⟩ := hrun_of_mem infoQ hinfoQ_flt.1
                have hQ_len : infoQ.run.l + (p' - p) ≤ infoQ.run.r := hinfoQ_flt.2.1
                have hQ_eq : slice S (infoQ.run.r - (p' - p)) infoQ.run.r = slice S p p' :=
                  hinfoQ_flt.2.2
                let q := infoQ.run.r - (p' - p)
                let q' := infoQ.run.r
                have hpat_eq : extendedPattern S q q' a = Pext := by
                  dsimp only [Pext]
                  rw [extendedPattern_eq_append, extendedPattern_eq_append, hQ_eq]
                have hq'A : q' ∈ A := runAnchors_subset_anchors hinfoQ_flt.1 mem_runAnchors_r
                have hspec := runAnchored_spec hA_le
                  (q := ⟨q, q', q', t, t', a⟩)
                  ⟨by dsimp only [q, q']; omega, le_rfl, hRQ.2.1, ht, ht', hq'A⟩
                rw [hpat_eq] at hspec
                refine ⟨hspec.1, fun hnone j hj1 hj2 hjocc => ?_⟩
                obtain ⟨info', hinfo'_QL, hinfo'_r⟩ := hocc_gives_QL j hj1 hj2 hjocc
                have hyA : j + (q' - q) ∈ A := by
                  have heq : j + (q' - q) = info'.run.r := by omega
                  rw [heq]
                  exact runAnchors_subset_anchors (Finset.mem_filter.mp hinfo'_QL).1
                    mem_runAnchors_r
                exact hspec.2 hnone j hj1 hj2 hjocc hyA
              · rw [dite_eq_right hQ]
                refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 hjocc => ?_⟩
                obtain ⟨info', hinfo'_QL, _⟩ := hocc_gives_QL j hj1 hj2 hjocc
                exact hQ ⟨info', hinfo'_QL⟩
            · rw [dite_eq_right ?ha_brk_neg]
              swap
              · exact ha_brk
              -- Subcase II(b): entire Pext has period infoR.period ≤ τ / 4!
              have hPext_per : 4 * minPeriod Pext ≤ τ := by
                have hper_Pext : IsPeriod Pext infoR.period := by
                  refine ⟨hperR_pos, fun k hk => ?_⟩
                  dsimp only [Pext]
                  rw [extendedPattern_eq_append]
                  by_cases hk1 : k + infoR.period < p' - p
                  · rw [List.getElem?_append_left (by rw [slice_length S hp']; omega),
                      List.getElem?_append_left (by rw [slice_length S hp']; omega),
                      slice_getElem?, slice_getElem?,
                      ite_eq_left (by omega), ite_eq_left (by omega)]
                    exact periodic_getElem?_eq_of_mod_eq hRR.2.1 hpRR (by omega) (by omega)
                      (by omega) (by omega) (by
                        rw [← Nat.add_assoc]; exact (Nat.add_mod_right _ _).symm)
                  · cases a with
                    | none => simp at hPlen; omega
                    | some c =>
                      have hkeq : k + infoR.period = p' - p := by simp at hPlen; omega
                      have hok : S[p' - infoR.period]? = some c := by
                        by_contra hne; exact ha_brk hne
                      rw [List.getElem?_append_left (by rw [slice_length S hp']; omega),
                        slice_getElem?, ite_eq_left (by omega), hkeq,
                        List.getElem?_append_right (by rw [slice_length S hp']),
                        slice_length S hp', Nat.sub_self]
                      have e1 : p + k = p' - infoR.period := by omega
                      rw [e1]; exact hok
                have := minPeriod_le_of_isPeriod hper_Pext
                omega
              exact step2_subcase_II_b hP havoid ht ht' hlong hT hPext_per _
                (fun info => @Finset.mem_filter _ _ (Classical.decPred _) _ info)
  · rw [extendedIPMQuery_of_not_fit hfit]
    refine ⟨fun _ h => absurd h (by simp), fun _ j hj1 hj2 => by omega⟩

end MainTheorem

section CaseICounterexample

/-- Concrete 49-bit string demonstrating why the literal Case-I anchor window `[p .. p + 3τ]`
in `main.tex` line 412 fails to preserve membership in `P` under occurrence translation, whereas
our shifted window `(p + τ, p + 4τ)` in `extendedIPMQuery` succeeds via Property (a). -/
@[expose] def caseICexStr : List Bool :=
  [true, false, true, false, true] ++
  [false, false, true, false, true, false, true, false, true, false, true,
   false, true, false, true, false, true, false, true, false, true] ++
  [false, false] ++
  [false, false, true, false, true, false, true, false, true, false, true,
   false, true, false, true, false, true, false, true, false, true]

/-- Decidable `4`-partitioning set with periodic avoidance on `caseICexStr`: `i ∈ P` iff
`S[i] = true` or `S[i - 1..i + 1] = [true, false, false]`. -/
@[expose] def caseICexSet : Finset ℕ :=
  (Finset.range caseICexStr.length).filter fun i =>
    caseICexStr[i]? = some true ∨
      (0 < i ∧ caseICexStr[i - 1]? = some true ∧
       caseICexStr[i]? = some false ∧ caseICexStr[i + 1]? = some false)

/-- **Formalization Note witness (`main.tex` line 412)**: on `S = caseICexStr` (`|S| = 49`) with
`τ = 4` and `P = caseICexSet`:
1. `P` is a genuine `4`-partitioning set with periodic avoidance (`IsTauPartitioningSet` and
   `HasPeriodicAvoidance`);
2. `W = S[5 .. 26)` has length `21 > 5 * 4` and also occurs at `j = 28`;
3. the leftmost anchor `x = min([5 .. 5 + 3 * 4] ∩ P)` equals `5 ∈ P`, yet the translated
   position `j + (x - 5) = 28` is NOT in `P`.

This witnesses why Theorem 3.7 Case I must choose `x ∈ (p + τ, p + 4τ) ∩ P` (which lies at
distance `≥ τ` from both boundaries of `S[p .. p')`, enabling Property (a)). -/
theorem caseI_literal_counterexample :
    IsTauPartitioningSet caseICexStr 4 caseICexSet ∧
    HasPeriodicAvoidance caseICexStr 4 caseICexSet ∧
    5 * 4 < (slice caseICexStr 5 26).length ∧
    OccursAt (slice caseICexStr 5 26) caseICexStr 28 ∧
    5 ∈ caseICexSet ∧
    (∀ y ∈ caseICexSet, 5 ≤ y → y ≤ 5 + 3 * 4 → 5 ≤ y) ∧
    28 + (5 - 5) ∉ caseICexSet := by
  have hlen : caseICexStr.length = 49 := by decide
  have hno_const9 : ∀ i j, i + 8 ≤ j → j < caseICexStr.length →
      ¬ (4 * minPeriod (slice caseICexStr i (j + 1)) ≤ 4) := by
    intro i j hij hj hper
    have hne : slice caseICexStr i (j + 1) ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [slice_length caseICexStr (by omega), List.length_nil] at this; omega
    have hp1 : minPeriod (slice caseICexStr i (j + 1)) = 1 := by
      have := minPeriod_pos hne; omega
    have hper1 : IsPeriod (slice caseICexStr i (j + 1)) 1 := by
      have h := isPeriod_minPeriod hne
      rwa [hp1] at h
    have hall_eq : ∀ k < 8, caseICexStr[i + k]? = caseICexStr[i + k + 1]? := by
      intro k hk
      have h := hper1.2 k (by rw [slice_length caseICexStr (by omega)]; omega)
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
      simpa only [Nat.add_assoc] using h
    have hdec : ∀ i' : Fin 41,
        ¬ (caseICexStr[i'.1]? = caseICexStr[i'.1 + 1]? ∧
           caseICexStr[i'.1 + 1]? = caseICexStr[i'.1 + 2]? ∧
           caseICexStr[i'.1 + 2]? = caseICexStr[i'.1 + 3]? ∧
           caseICexStr[i'.1 + 3]? = caseICexStr[i'.1 + 4]? ∧
           caseICexStr[i'.1 + 4]? = caseICexStr[i'.1 + 5]? ∧
           caseICexStr[i'.1 + 5]? = caseICexStr[i'.1 + 6]? ∧
           caseICexStr[i'.1 + 6]? = caseICexStr[i'.1 + 7]? ∧
           caseICexStr[i'.1 + 7]? = caseICexStr[i'.1 + 8]?) := by
      decide
    exact hdec ⟨i, by omega⟩ ⟨hall_eq 0 (by omega), hall_eq 1 (by omega), hall_eq 2 (by omega),
      hall_eq 3 (by omega), hall_eq 4 (by omega), hall_eq 5 (by omega),
      hall_eq 6 (by omega), hall_eq 7 (by omega)⟩
  have hno_gap5 : ∀ i j, i < caseICexStr.length → j < caseICexStr.length → i + 4 < j →
      ∃ k, i < k ∧ k < j ∧ k ∈ caseICexSet := by
    have hdec : ∀ i : Fin 45,
        i.1 + 1 ∈ caseICexSet ∨ i.1 + 2 ∈ caseICexSet ∨
        i.1 + 3 ∈ caseICexSet ∨ i.1 + 4 ∈ caseICexSet := by
      decide
    intro i j hi hj hij
    rcases hdec ⟨i, by omega⟩ with h1 | h2 | h3 | h4
    · exact ⟨i + 1, by omega, by omega, h1⟩
    · exact ⟨i + 2, by omega, by omega, h2⟩
    · exact ⟨i + 3, by omega, by omega, h3⟩
    · exact ⟨i + 4, by omega, by omega, h4⟩
  have hmem_iff : ∀ idx, idx < 49 → (idx ∈ caseICexSet ↔
      caseICexStr[idx]? = some true ∨
        (0 < idx ∧ caseICexStr[idx - 1]? = some true ∧
         caseICexStr[idx]? = some false ∧ caseICexStr[idx + 1]? = some false)) := by
    intro idx hidx
    simp [caseICexSet, hlen, hidx]
  have htau : IsTauPartitioningSet caseICexStr 4 caseICexSet := by
    refine ⟨le_rfl, by omega, fun i hi => (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
      ?_, ?_, ?_⟩
    · intro i j hi1 hi2 hj1 hj2 hslice
      rw [hmem_iff i (by omega), hmem_iff j (by omega)]
      have hget : ∀ d ≤ 8, caseICexStr[i - 4 + d]? = caseICexStr[j - 4 + d]? := by
        intro d hd
        have h := congrArg (fun l => l[d]?) hslice
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
        exact h
      have hm1 : caseICexStr[i - 1]? = caseICexStr[j - 1]? := by
        have := hget 3 (by omega)
        have e1 : i - 4 + 3 = i - 1 := by omega
        have e2 : j - 4 + 3 = j - 1 := by omega
        rwa [e1, e2] at this
      have h0 : caseICexStr[i]? = caseICexStr[j]? := by
        have := hget 4 (by omega)
        have e1 : i - 4 + 4 = i := by omega
        have e2 : j - 4 + 4 = j := by omega
        rwa [e1, e2] at this
      have hp1 : caseICexStr[i + 1]? = caseICexStr[j + 1]? := by
        have := hget 5 (by omega)
        have e1 : i - 4 + 5 = i + 1 := by omega
        have e2 : j - 4 + 5 = j + 1 := by omega
        rwa [e1, e2] at this
      simp only [hm1, h0, hp1, show 0 < i by omega, show 0 < j by omega]
    · intro i hi j hj ℓ hiℓ hjℓ hslice d hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp [hi, hj]
      · rw [hmem_iff (i + d) (by omega), hmem_iff (j + d) (by omega)]
        have hget : ∀ k ≤ ℓ, caseICexStr[i + k]? = caseICexStr[j + k]? := by
          intro k hk
          have h := congrArg (fun l => l[k]?) hslice
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h
          exact h
        have hm1 : caseICexStr[i + d - 1]? = caseICexStr[j + d - 1]? := by
          have := hget (d - 1) (by omega)
          have e1 : i + (d - 1) = i + d - 1 := by omega
          have e2 : j + (d - 1) = j + d - 1 := by omega
          rwa [e1, e2] at this
        have h0 : caseICexStr[i + d]? = caseICexStr[j + d]? := hget d (by omega)
        have hp1 : caseICexStr[i + d + 1]? = caseICexStr[j + d + 1]? := by
          simpa only [Nat.add_assoc] using hget (d + 1) (by omega)
        simp only [hm1, h0, hp1, show 0 < i + d by omega, show 0 < j + d by omega]
    · intro i j hi hj hij hfree
      obtain ⟨k, h1, h2, h3⟩ := hno_gap5 i j hi hj hij
      exact absurd h3 (hfree k h1 h2)
  have havoid : HasPeriodicAvoidance caseICexStr 4 caseICexSet := by
    intro i j hij hj hper k hk1 hk2
    exact absurd hper (hno_const9 i j (by omega) hj)
  refine ⟨htau, havoid, by decide, ?_, by decide, fun _ _ h _ => h, by decide⟩
  refine ⟨by decide, by decide⟩

end CaseICounterexample

section Complexity

variable {α : Type u}

/-- **Theorem 3.7 (`\label{thm:long-ipm}`, complexity composition)**:
combining Theorem 3.3 (`exists_tauPartitioningSet`, `|P| ≤ 28 n / τ + 3`), Lemma 3.6
(`computeTauRuns`, `≤ 2 n / (5 τ)` `τ`-runs, `≤ 6` anchors per run), and Lemma 3.1
(`lemma_anchored_ipm_complexity`, 2 anchored IPM calls per extended IPM query):
for `ℓ ≥ 20` and `τ = ℓ / 5 ≥ 4`, the anchor set `A = extendedIPMAnchors S τ P` has cardinality
`|A| ≤ 31 * n / τ + 3 = O(n / ℓ)`, and each `extendedIPMQuery` invokes at most `2` calls to
`anchoredIPMProg` (giving `O(n / ℓ)` extra space and `O((log log n)^3)` query time with
`O(n · log(n / ℓ) / ℓ)` preprocessing time under the paper's word-RAM / 3D orthogonal range
emptiness model). -/
theorem thm_long_ipm_complexity [LinearOrder α] (S : List α) {ℓ : ℕ}
    (hℓ : 20 ≤ ℓ) (h2ℓ : 2 * (ℓ / 5) ≤ S.length) :
    let τ := ℓ / 5
    ∃ P : Finset ℕ,
      IsTauPartitioningSet S τ P ∧
      HasPeriodicAvoidance S τ P ∧
      (extendedIPMAnchors S τ P).card ≤ 31 * S.length / τ + 3 ∧
      (∀ (p p' t t' : ℕ) (a : Option α),
        p ≤ p' → p' ≤ S.length → t ≤ t' → t' ≤ S.length →
        ℓ < (extendedPattern S p p' a).length →
        let res := extendedIPMQuery S τ P p p' t t' a
        (∀ j, res = some j → t ≤ j ∧ j + (extendedPattern S p p' a).length ≤ t' ∧
          OccursAt (extendedPattern S p p' a) S j) ∧
        (res = none → ∀ j, t ≤ j → j + (extendedPattern S p p' a).length ≤ t' →
          ¬ OccursAt (extendedPattern S p p' a) S j)) := by
  let τ := ℓ / 5
  have hτ : 4 ≤ τ := by omega
  obtain ⟨P, hP, havoid, hcardP⟩ := exists_tauPartitioningSet S hτ h2ℓ
  have hcardA := card_extendedIPMAnchors_le hP havoid
  have hbound : P.card + 6 * (2 * S.length / (5 * τ)) ≤ 31 * S.length / τ + 3 := by
    have hdiv2 : 6 * (2 * S.length / (5 * τ)) ≤ 3 * S.length / τ := by
      have h1 : 5 * τ * (2 * S.length / (5 * τ)) ≤ 2 * S.length :=
        Nat.mul_div_le (2 * S.length) (5 * τ)
      have h2 : τ * (6 * (2 * S.length / (5 * τ))) ≤ 3 * S.length := by
        have : 5 * (τ * (6 * (2 * S.length / (5 * τ)))) =
            6 * (5 * τ * (2 * S.length / (5 * τ))) := by ring
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h2)
    have hadd : 28 * S.length / τ + 3 * S.length / τ ≤ 31 * S.length / τ := by
      have h1 := Nat.div_add_div_le_add_div (x := 28 * S.length) (y := 3 * S.length) (z := τ)
      have h2 : 28 * S.length + 3 * S.length = 31 * S.length := by ring
      rw [h2] at h1
      exact h1
    omega
  refine ⟨P, hP, havoid, hcardA.trans hbound, fun p p' t t' a hp hp' ht ht' hlong => ?_⟩
  exact extendedIPMQuery_spec hP havoid hp hp' ht ht' (by omega)

end Complexity

end Papers.arxiv_2404_17502
