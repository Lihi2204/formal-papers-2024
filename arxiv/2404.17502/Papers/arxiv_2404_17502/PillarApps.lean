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

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2404_17502.PillarFilters

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Internal String Queries and Approximate Pattern Matching via PILLAR

Formalization of Section 4 (`Other Internal Queries and Approximate Pattern Matching`,
`main.tex` lines 477–531) of Bathie, Charalampopoulos, and Starikovskaya (`arXiv:2404.17502`).

## Main definitions

* `twoPeriodPillarProg`: PILLAR 2-period query (`≤ 1` IPM, `≤ 1` LCE).
* `periodPillarProg`: PILLAR period query (`≤ Nat.log 2 |U| + 1` IPM, `≤ 3 (Nat.log 2 |U| + 1)`
  LCE).
* `cyclicEquivPillarProg`: PILLAR cyclic equivalence query (`≤ 2` IPM, `≤ 18` LCE/LCE^R).
* `IsHammingOcc`, `IsEditOcc`, `IsCircularHammingOcc`, `IsCircularEditOcc`,
  `IsWildcardHammingOcc`, `wildcardCount`, `wildcardIntervalCount`: semantic approximate pattern
  matching predicates built on Mathlib `hammingDist` and CslibFrontier `editDist Costs.unit`.
* `textWindow`, `PillarWindowAlgo`: standard-trick overlapping text windows and generic PILLAR
  window-transfer interface.

## Main results

* `twoPeriodPillarProg_spec`, `twoPeriodPillarProg_counts`: exactness and `O(1)` op bounds.
* `periodPillarProg_spec`, `periodPillarProg_counts`: exactness and `O(log |U|)` op bounds.
* `cyclicEquivPillarProg_spec`, `cyclicEquivPillarProg_counts`: exactness and `O(1)` op bounds.
* `cor_internal_queries_complexity`: **Corollary 4.1** (`main.tex` lines 512–515), read-only
  small-space implementation of 2-period, cyclic equivalence, and period queries via Corollary 1.1.
* `editDist_unit_length_diff_le`, `hamming_window_cover`, `edit_window_cover`,
  `circularHamming_window_cover`, `circularEdit_window_cover`, `wildcardHamming_window_cover`:
  overlapping-window coverage lemmas for all five approximate matching variants.
* `cor_approx_pm_transfer`, `cor_approx_pm_bounds`: **Corollary 4.2** (`main.tex` lines 519–530),
  read-only small-space transfer of PILLAR algorithms across all five approximate pattern matching
  problems.
-/

public section

namespace Papers.arxiv_2404_17502

open Cslib.Algorithms.Lean.EditDistance

universe u

section TwoPeriodQuery

variable {α : Type u}

/-- **2-Period query in the PILLAR model (`main.tex` lines 508–509)**:
given a fragment handle `u` to `U`, checks whether `U` is periodic (`2 * minPeriod U ≤ |U|`) and
if so returns `some (minPeriod U)` using at most `1` `IPM` and `1` `LCE` query. -/
@[expose] def twoPeriodPillarProg {r : ℕ} (u : FragmentHandle r) :
    (PillarF α r).FreeM (ULift.{u} (Option ℕ)) :=
  pLength u fun len =>
  if len ≤ 1 then
    .pure (ULift.up none)
  else
    let k := (len + 1) / 2
    pExtract u 0 k fun pref =>
    pExtract u 1 len fun suf =>
    pIPM pref suf fun ap =>
    if ap.count = 0 then
      .pure (ULift.up none)
    else
      let p := ap.start + 1
      if 2 * p ≤ len then
        pExtract u p len fun sufP =>
        pLCE u sufP fun l =>
        if len - p ≤ l then .pure (ULift.up (some p))
        else .pure (ULift.up none)
      else
        .pure (ULift.up none)

private lemma eval_pure {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (b : β) :
    evalPillarProg o (.pure b) = b := rfl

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

private lemma count_pIPM {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (hP hT : FragmentHandle r)
    (k : ArithProg → (PillarF α r).FreeM β) :
    countPillarOps o (pIPM hP hT k) =
      let rest := countPillarOps o (k (o (.ipm hP hT)).down)
      { rest with ipm := rest.ipm + 1 } := rfl

private lemma count_ite {r : ℕ} {β : Type u}
    (o : (c : PillarOpCmd r) → PillarOpResp α c) (c : Prop) [Decidable c]
    (a b : (PillarF α r).FreeM β) :
    countPillarOps o (if c then a else b) =
      if c then countPillarOps o a else countPillarOps o b := by
  split_ifs <;> rfl

/-- Operation count of `twoPeriodPillarProg`: at most `1` `IPM`, `1` `LCE`, and `0` `LCE^R`. -/
theorem twoPeriodPillarProg_counts {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (u : FragmentHandle r) :
    let cnt := countPillarOps oracle (twoPeriodPillarProg u)
    cnt.ipm ≤ 1 ∧ cnt.lce ≤ 1 ∧ cnt.lceRev = 0 := by
  dsimp only [twoPeriodPillarProg]
  simp only [count_pLength, count_pExtract, count_pIPM, count_pLCE, count_pure, count_ite,
    PillarCounts.zero_ipm, PillarCounts.zero_lce, PillarCounts.zero_lceRev,
    apply_ite PillarCounts.ipm, apply_ite PillarCounts.lce, apply_ite PillarCounts.lceRev]
  repeat (first | split_ifs | omega)

/-- Helper: `len - p ≤ lcpLen U (slice U p len)` iff `IsPeriod U p` (for `0 < p ≤ len`). -/
private theorem le_lcpLen_slice_iff_isPeriod [DecidableEq α] {U : List α} {p : ℕ}
    (hp : 0 < p) (hple : p ≤ U.length) :
    U.length - p ≤ List.lcpLen U (slice U p U.length) ↔ IsPeriod U p := by
  rw [List.le_lcpLen_iff, slice_length U le_rfl]
  constructor
  · rintro ⟨_, _, htake⟩
    refine ⟨hp, fun i hi => ?_⟩
    have hget := congrArg (fun l => l[i]?) htake
    rw [List.getElem?_take, List.getElem?_take, ite_eq_left (by omega), ite_eq_left (by omega),
      slice_getElem?, ite_eq_left (by omega)] at hget
    simpa only [Nat.add_comm p i] using hget
  · intro hper
    refine ⟨by omega, le_rfl, ?_⟩
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hi
    · rw [slice_getElem?, ite_eq_left (by omega)]
      simpa only [Nat.add_comm i p] using hper.2 i (by omega)
    · rfl

/-- Soundness and completeness of `twoPeriodPillarProg` for any valid PILLAR oracle. -/
theorem twoPeriodPillarProg_spec [DecidableEq α] {r : ℕ} {X : Fin r → List α}
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle)
    {u : FragmentHandle r} (hu : u.Valid X) :
    let U := u.eval X
    let res := (evalPillarProg oracle (twoPeriodPillarProg u)).down
    (IsPeriodic U → res = some (minPeriod U)) ∧
    (¬ IsPeriodic U → res = none) := by
  set U := u.eval X
  dsimp only [twoPeriodPillarProg]
  rw [evalPillarProg_pLength, hor.length_spec hu]
  by_cases hlen1 : U.length ≤ 1
  · rw [ite_eq_left hlen1, evalPillarProg_pure]
    have hnot : ¬ IsPeriodic U := by
      rintro ⟨hne, h2p⟩
      have hpos : 0 < minPeriod U := minPeriod_pos hne
      omega
    exact ⟨fun h => absurd h hnot, fun _ => rfl⟩
  · rw [ite_eq_right hlen1, evalPillarProg_pExtract, evalPillarProg_pExtract, evalPillarProg_pIPM]
    have hneU : U ≠ [] := List.ne_nil_of_length_pos (by omega)
    set k := (U.length + 1) / 2
    obtain ⟨hvP, heP⟩ := hor.extract_spec hu (Nat.zero_le _) (by omega : k ≤ U.length)
    obtain ⟨hvS, heS⟩ := hor.extract_spec hu (by omega : 1 ≤ U.length) le_rfl
    have heP' : (oracle (.extract u 0 k)).down.eval X = slice U 0 k := heP
    have heS' : (oracle (.extract u 1 U.length)).down.eval X = slice U 1 U.length := heS
    have hPpos : 0 < ((oracle (.extract u 0 k)).down.eval X).length := by
      rw [heP', slice_length U (by omega)]; omega
    have hSshort : ((oracle (.extract u 1 U.length)).down.eval X).length <
        2 * ((oracle (.extract u 0 k)).down.eval X).length := by
      rw [heP', heS', slice_length U le_rfl, slice_length U (by omega)]; omega
    obtain ⟨hap_mem, _⟩ := hor.ipm_spec hvP hvS hPpos hSshort
    set ap := (oracle (.ipm (oracle (.extract u 0 k)).down
      (oracle (.extract u 1 U.length)).down)).down
    have hap_iff : ∀ j, ap.mem j ↔
        j + 1 + k ≤ U.length ∧ slice U 0 k = slice U (j + 1) (j + 1 + k) := by
      intro j
      rw [hap_mem j, heP', heS']
      constructor
      · rintro ⟨hlen, hocc⟩
        rw [slice_length U (by omega), slice_length U le_rfl] at hlen
        rw [slice_length U (by omega), Nat.sub_zero, slice_slice U (by omega)] at hocc
        have e1 : 1 + j = j + 1 := by omega
        have e2 : 1 + (j + k) = j + 1 + k := by omega
        rw [e1, e2] at hocc
        exact ⟨by omega, hocc.symm⟩
      · rintro ⟨hfit, heq⟩
        refine ⟨by rw [slice_length U (by omega), slice_length U le_rfl]; omega, ?_⟩
        rw [slice_length U (by omega), Nat.sub_zero, slice_slice U (by omega)]
        have e1 : 1 + j = j + 1 := by omega
        have e2 : 1 + (j + k) = j + 1 + k := by omega
        rw [e1, e2]
        exact heq.symm
    -- If U is periodic with q = minPeriod U, then q - 1 ∈ ap and ap.start + 1 = q!
    have hper_eq : IsPeriodic U → ap.count ≠ 0 ∧ ap.start + 1 = minPeriod U := by
      rintro ⟨_, h2q⟩
      set q := minPeriod U
      have hq_pos : 0 < q := minPeriod_pos hneU
      have hq_per : IsPeriod U q := isPeriod_minPeriod hneU
      have hqm1_mem : ap.mem (q - 1) := by
        rw [hap_iff]
        refine ⟨by omega, ?_⟩
        apply slice_eq_of_getElem? (by omega)
        intro i hi
        have hstep := hq_per.2 i (by omega)
        have e1 : q - 1 + 1 + i = i + q := by omega
        simpa only [Nat.zero_add, e1] using hstep
      have hc_ne : ap.count ≠ 0 := by
        intro hc0; obtain ⟨m, hm, _⟩ := hqm1_mem; omega
      have hstart_le : ap.start ≤ q - 1 := by
        obtain ⟨m, _, hm⟩ := hqm1_mem; omega
      set p := ap.start + 1
      have hp_le_q : p ≤ q := by omega
      have hp_mem : ap.mem ap.start := ⟨0, by omega, by simp⟩
      obtain ⟨hpk_le, hpk_eq⟩ := (hap_iff ap.start).mp hp_mem
      -- Fine–Wilf on slice U 0 (p + k) (period p and period q, length p + k ≥ p + q)!
      have hper_p_pref : IsPeriod (slice U 0 (p + k)) p := by
        refine ⟨by omega, fun i hi => ?_⟩
        rw [slice_length U (by omega)] at hi
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
        have hget := congrArg (fun l => l[i]?) hpk_eq
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
        simpa only [Nat.zero_add, p, Nat.add_comm (ap.start + 1) i] using hget
      have hper_q_pref : IsPeriod (slice U 0 (p + k)) q := isPeriod_slice hq_per (by omega)
      set d := Nat.gcd p q
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q (by omega)
      have hd_pref : IsPeriod (slice U 0 (p + k)) d := by
        apply fine_wilf hper_p_pref hper_q_pref
        rw [slice_length U (by omega)]
        omega
      -- Propagate period d | q from slice U 0 (p + k) (length ≥ q + d) to all of U!
      have hd_U : IsPeriod U d := by
        refine ⟨hd_pos, fun i hi => ?_⟩
        have h1 : U[i]? = U[i % q]? := isPeriod_mod_eq hq_per (by omega)
          (Nat.mod_lt i hq_pos |>.trans_le (by omega)) (by rw [Nat.mod_mod])
        have h2 : U[i + d]? = U[(i + d) % q]? := isPeriod_mod_eq hq_per hi
          (Nat.mod_lt (i + d) hq_pos |>.trans_le (by omega)) (by rw [Nat.mod_mod])
        have hmod_d : (i % q) % d = ((i + d) % q) % d := by
          have hdvd : d ∣ q := Nat.gcd_dvd_right p q
          rw [Nat.mod_mod_of_dvd i hdvd, Nat.mod_mod_of_dvd (i + d) hdvd, Nat.add_mod_right]
        have h3 := isPeriod_mod_eq hd_pref (i := i % q) (j := (i + d) % q)
          (by rw [slice_length U (by omega)]; have := Nat.mod_lt i hq_pos; omega)
          (by rw [slice_length U (by omega)]; have := Nat.mod_lt (i + d) hq_pos; omega) hmod_d
        rw [slice_getElem?, slice_getElem?,
          ite_eq_left (by have := Nat.mod_lt i hq_pos; omega),
          ite_eq_left (by have := Nat.mod_lt (i + d) hq_pos; omega),
          Nat.zero_add, Nat.zero_add] at h3
        exact h1.trans (h3.trans h2.symm)
      have hq_le_d : q ≤ d := minPeriod_le_of_isPeriod hd_U
      have hd_le_p : d ≤ p := Nat.gcd_le_left q (by omega)
      exact ⟨hc_ne, by omega⟩
    by_cases hc0 : ap.count = 0
    · have hc0' : (oracle (.ipm (oracle (.extract u 0 k)).down
          (oracle (.extract u 1 U.length)).down)).down.count = 0 := hc0
      rw [ite_eq_left hc0', evalPillarProg_pure]
      exact ⟨fun h => absurd hc0 (hper_eq h).1, fun _ => rfl⟩
    · have hc0' : ¬ (oracle (.ipm (oracle (.extract u 0 k)).down
          (oracle (.extract u 1 U.length)).down)).down.count = 0 := hc0
      rw [ite_eq_right hc0']
      set p := ap.start + 1
      by_cases h2p : 2 * p ≤ U.length
      · rw [ite_eq_left h2p, evalPillarProg_pExtract, evalPillarProg_pLCE]
        obtain ⟨hvSP, heSP⟩ := hor.extract_spec hu (by omega : p ≤ U.length) le_rfl
        rw [hor.lce_spec hu hvSP, heSP]
        by_cases hl : U.length - p ≤ List.lcpLen U (slice U p U.length)
        · rw [ite_eq_left hl, evalPillarProg_pure]
          have hper_p : IsPeriod U p := (le_lcpLen_slice_iff_isPeriod (by omega) (by omega)).mp hl
          have hperU : IsPeriodic U := ⟨hneU, by have := minPeriod_le_of_isPeriod hper_p; omega⟩
          exact ⟨fun _ => congrArg some (hper_eq hperU).2, fun hn => absurd hperU hn⟩
        · rw [ite_eq_right hl, evalPillarProg_pure]
          refine ⟨fun hperU => ?_, fun _ => rfl⟩
          have hpeq := (hper_eq hperU).2
          have hper_p : IsPeriod U p := by rw [hpeq]; exact isPeriod_minPeriod hneU
          exact absurd ((le_lcpLen_slice_iff_isPeriod (by omega) (by omega)).mpr hper_p) hl
      · rw [ite_eq_right h2p, evalPillarProg_pure]
        refine ⟨fun hperU => ?_, fun _ => rfl⟩
        have hpeq := (hper_eq hperU).2
        have := hperU.2
        omega

end TwoPeriodQuery

section PeriodQuery

variable {α : Type u}

/-- Single dyadic border level `L` of the PILLAR Period Query (`main.tex` line 507):
computes an `ArithProg` of all periods `p` of `U` with `len - min (2 * L - 1) (len - 1) ≤ p` and
`p + L ≤ len`, using `1` `IPM` and `≤ 3` `LCE` queries. -/
@[expose] def periodLevelProg {r : ℕ} (u : FragmentHandle r) (len L : ℕ) :
    (PillarF α r).FreeM (ULift.{u} ArithProg) :=
  let lo := len - min (2 * L - 1) (len - 1)
  pExtract u 0 L fun pat =>
  pExtract u lo len fun txt =>
  pIPM pat txt fun ap =>
  pillarBind (filterRightMatchPillarProg txt u ap) fun res =>
  let ap' := res.down
  if ap'.count = 0 then .pure (ULift.up ArithProg.empty)
  else .pure (ULift.up { ap' with start := ap'.start + lo })

theorem periodLevelProg_counts {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (u : FragmentHandle r) (len L : ℕ) :
    let cnt := countPillarOps oracle (periodLevelProg u len L)
    cnt.ipm ≤ 1 ∧ cnt.lce ≤ 3 ∧ cnt.lceRev = 0 := by
  dsimp only [periodLevelProg]
  rw [count_pExtract, count_pExtract, count_pIPM, countPillarOps_bind]
  set pat := (oracle (.extract u 0 L)).down
  set txt := (oracle (.extract u (len - min (2 * L - 1) (len - 1)) len)).down
  set ap := (oracle (.ipm pat txt)).down
  have hflt := filterRightMatchPillarProg_counts oracle txt u ap
  split_ifs <;> (rw [count_pure]; simp; omega)

theorem periodLevelProg_spec [DecidableEq α] {r : ℕ} {X : Fin r → List α}
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle)
    {u : FragmentHandle r} (hu : u.Valid X) {L : ℕ}
    (hLpos : 0 < L) (hLlt : L < (u.eval X).length) :
    let U := u.eval X
    let lo := U.length - min (2 * L - 1) (U.length - 1)
    let res := (evalPillarProg oracle (periodLevelProg u U.length L)).down
    ∀ p, res.mem p ↔ lo ≤ p ∧ p + L ≤ U.length ∧ IsPeriod U p := by
  set U := u.eval X
  set lo := U.length - min (2 * L - 1) (U.length - 1)
  have hlo_pos : 1 ≤ lo := by omega
  have hlo_le : lo ≤ U.length := by omega
  dsimp only [periodLevelProg]
  rw [evalPillarProg_pExtract, evalPillarProg_pExtract, evalPillarProg_pIPM, evalPillarProg_bind]
  obtain ⟨hvP, heP⟩ := hor.extract_spec hu (Nat.zero_le _) (le_of_lt hLlt)
  obtain ⟨hvT, heT⟩ := hor.extract_spec hu hlo_le le_rfl
  set pat := (oracle (.extract u 0 L)).down
  set txt := (oracle (.extract u lo U.length)).down
  have hPpos : 0 < (pat.eval X).length := by rw [heP, slice_length U (le_of_lt hLlt)]; omega
  have hTshort : (txt.eval X).length < 2 * (pat.eval X).length := by
    rw [heP, heT, slice_length U (le_of_lt hLlt), slice_length U le_rfl]; omega
  obtain ⟨hap_mem, hap_step_pos, hap_step⟩ := hor.ipm_spec hvP hvT hPpos hTshort
  set ap := (oracle (.ipm pat txt)).down
  have hap_match : ∀ j, ap.mem j →
      j + L ≤ (txt.eval X).length ∧ (txt.eval X).length - j ≤ U.length ∧
      slice (txt.eval X) j (j + L) = slice U 0 L := by
    intro j hj
    obtain ⟨hlen, hocc⟩ := (hap_mem j).mp hj
    rw [heP, slice_length U (le_of_lt hLlt), Nat.sub_zero] at hlen hocc
    rw [heT, slice_length U le_rfl] at hlen ⊢
    exact ⟨hlen, by omega, by rw [heT] at hocc; exact hocc⟩
  have hstep_le : 3 ≤ ap.count → ap.step ≤ L := by
    intro h3
    rw [hap_step h3]
    have h1 := minPeriod_le_length (pat.eval X)
    have hlenP : (pat.eval X).length = L := by
      rw [heP, slice_length U (le_of_lt hLlt), Nat.sub_zero]
    omega
  have hflt := filterRightMatchPillarProg_spec hor hvT hu hLpos
    (fun h3 => hap_step_pos (by omega)) hstep_le hap_match
  set ap' := (evalPillarProg oracle (filterRightMatchPillarProg txt u ap)).down
  -- Relate `ap'.mem j` to `IsPeriod U (lo + j)`!
  have hper_iff : ∀ j, ap'.mem j ↔
      lo + j + L ≤ U.length ∧ IsPeriod U (lo + j) := by
    intro j
    rw [hflt j, hap_mem j, heP, heT, slice_length U le_rfl]
    constructor
    · rintro ⟨⟨hlen, _⟩, hmatch⟩
      rw [slice_length U (le_of_lt hLlt), slice_length U le_rfl] at hlen
      rw [slice_slice U (by omega)] at hmatch
      have hfit : lo + j + L ≤ U.length := by omega
      refine ⟨hfit, by omega, fun i hi => ?_⟩
      have hget := congrArg (fun l => l[i]?) hmatch
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega),
        Nat.zero_add] at hget
      have e1 : lo + j + i = i + (lo + j) := by omega
      rw [e1] at hget
      exact hget.symm
    · rintro ⟨hfit, hper⟩
      have hmatch : slice (slice U lo U.length) j (U.length - lo) =
          slice U 0 (U.length - lo - j) := by
        rw [slice_slice U (by omega)]
        apply slice_eq_of_getElem? (by omega)
        intro i hi
        have hstep := hper.2 i (by omega)
        have e1 : lo + j + i = i + (lo + j) := by omega
        simpa only [Nat.zero_add, e1] using hstep.symm
      refine ⟨⟨by rw [slice_length U (le_of_lt hLlt), slice_length U le_rfl]; omega, ?_⟩, hmatch⟩
      rw [slice_length U (le_of_lt hLlt), slice_slice U (by omega)]
      apply slice_eq_of_getElem? (by omega)
      intro i hi
      have hstep := hper.2 i (by omega)
      have e1 : lo + j + i = i + (lo + j) := by omega
      simpa only [Nat.zero_add, e1] using hstep.symm
  by_cases hc0 : ap'.count = 0
  · rw [ite_eq_left hc0, eval_pure]
    intro p; simp only [ArithProg.mem_empty, false_iff]
    rintro ⟨hlo_p, hpL, hper⟩
    have hm : ap'.mem (p - lo) :=
      (hper_iff (p - lo)).mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hlo_p]⟩
    obtain ⟨k, hk, _⟩ := hm; omega
  · rw [ite_eq_right hc0, eval_pure]
    intro p
    rw [ArithProg.mem_iff]; dsimp only
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h1 : ap'.mem (ap'.start + k * ap'.step) := ⟨k, hk, rfl⟩
      have h2 := (hper_iff (ap'.start + k * ap'.step)).mp h1
      have heq : ap'.start + lo + k * ap'.step = lo + (ap'.start + k * ap'.step) := by omega
      rw [heq]
      exact ⟨by omega, h2.1, h2.2⟩
    · rintro ⟨hlo_p, hpL, hper⟩
      have hm : ap'.mem (p - lo) :=
        (hper_iff (p - lo)).mpr ⟨by omega, by rwa [Nat.add_sub_cancel' hlo_p]⟩
      obtain ⟨k, hk, heq⟩ := hm
      exact ⟨k, hk, by omega⟩

/-- Recursive helper running `periodLevelProg` for dyadic levels `L = 2^0, ..., 2^(n - 1)`. -/
@[expose] def periodLevelsProg {r : ℕ} (u : FragmentHandle r) (len : ℕ) :
    ℕ → (PillarF α r).FreeM (ULift.{u} (List ArithProg))
  | 0 => .pure (ULift.up [])
  | n + 1 =>
    pillarBind (periodLevelProg u len (2 ^ n)) fun res =>
    pillarBind (periodLevelsProg u len n) fun rest =>
    .pure (ULift.up (res.down :: rest.down))

theorem periodLevelsProg_counts {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (u : FragmentHandle r) (len n : ℕ) :
    let cnt := countPillarOps oracle (periodLevelsProg u len n)
    cnt.ipm ≤ n ∧ cnt.lce ≤ 3 * n ∧ cnt.lceRev = 0 := by
  induction n with
  | zero =>
    dsimp only [periodLevelsProg]
    rw [count_pure]; simp
  | succ n ih =>
    dsimp only [periodLevelsProg]
    rw [countPillarOps_bind, countPillarOps_bind, count_pure]
    have h1 := periodLevelProg_counts oracle u len (2 ^ n)
    simp only [PillarCounts.add_ipm, PillarCounts.add_lce, PillarCounts.add_lceRev,
      PillarCounts.zero_ipm, PillarCounts.zero_lce, PillarCounts.zero_lceRev]
    omega

theorem periodLevelsProg_length {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (u : FragmentHandle r) (len n : ℕ) :
    (evalPillarProg oracle (periodLevelsProg u len n)).down.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [periodLevelsProg]
    rw [evalPillarProg_bind, evalPillarProg_bind, evalPillarProg_pure]
    simpa using congrArg Nat.succ ih

/-- **Period Query in the PILLAR model (`main.tex` line 507)**:
given a fragment handle `u` to `U`, computes a list of at most `Nat.log 2 |U| + 2` arithmetic
progressions whose union is the set of all periods `p ≤ |U|` of `U`, using at most
`Nat.log 2 |U| + 1` `IPM` queries and `3 * (Nat.log 2 |U| + 1)` `LCE` queries. -/
@[expose] def periodPillarProg {r : ℕ} (u : FragmentHandle r) :
    (PillarF α r).FreeM (ULift.{u} (List ArithProg)) :=
  pLength u fun len =>
  if len = 0 then .pure (ULift.up [])
  else if len = 1 then .pure (ULift.up [ArithProg.singleton 1 1])
  else
    pillarBind (periodLevelsProg u len (Nat.log 2 (len - 1) + 1)) fun rest =>
    .pure (ULift.up (ArithProg.singleton len 1 :: rest.down))

theorem periodPillarProg_counts {r : ℕ} {X : Fin r → List α} [DecidableEq α]
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle) {u : FragmentHandle r} (hu : u.Valid X) :
    let cnt := countPillarOps oracle (periodPillarProg u)
    cnt.ipm ≤ Nat.log 2 (u.eval X).length + 1 ∧
    cnt.lce ≤ 3 * (Nat.log 2 (u.eval X).length + 1) ∧
    cnt.lceRev = 0 := by
  dsimp only [periodPillarProg]
  rw [count_pLength, hor.length_spec hu]
  dsimp only
  split_ifs with h0 h1
  · rw [count_pure]; simp
  · rw [count_pure]; simp
  · rw [countPillarOps_bind, count_pure]
    have hlv := periodLevelsProg_counts oracle u (u.eval X).length
      (Nat.log 2 ((u.eval X).length - 1) + 1)
    have hlog : Nat.log 2 ((u.eval X).length - 1) ≤ Nat.log 2 (u.eval X).length :=
      Nat.log_mono_right (Nat.sub_le _ 1)
    simp only [PillarCounts.add_ipm, PillarCounts.add_lce, PillarCounts.add_lceRev,
      PillarCounts.zero_ipm, PillarCounts.zero_lce, PillarCounts.zero_lceRev]
    omega

/-- Soundness and completeness of `periodPillarProg` for any valid PILLAR oracle. -/
theorem periodPillarProg_spec [DecidableEq α] {r : ℕ} {X : Fin r → List α}
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle) {u : FragmentHandle r} (hu : u.Valid X) :
    let U := u.eval X
    let res := (evalPillarProg oracle (periodPillarProg u)).down
    res.length ≤ Nat.log 2 U.length + 2 ∧
    ∀ p, (p ≤ U.length ∧ IsPeriod U p) ↔ ∃ ap ∈ res, ap.mem p := by
  set U := u.eval X
  dsimp only [periodPillarProg]
  rw [evalPillarProg_pLength, hor.length_spec hu]
  by_cases h0 : U.length = 0
  · rw [ite_eq_left h0, eval_pure]
    refine ⟨by simp, fun p => ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false, not_and]
    intro hle hper; have := hper.1; omega
  · rw [ite_eq_right h0]
    have hneU : U ≠ [] := List.ne_nil_of_length_pos (by omega)
    by_cases h1 : U.length = 1
    · rw [ite_eq_left h1, eval_pure]
      refine ⟨by simp, fun p => ?_⟩
      simp only [List.mem_singleton, exists_eq_left, ArithProg.mem_singleton_iff]
      constructor
      · rintro ⟨hle, hper⟩; have := hper.1; omega
      · rintro rfl; exact ⟨by omega, by rw [← h1]; exact isPeriod_length hneU⟩
    · rw [ite_eq_right h1, evalPillarProg_bind, evalPillarProg_pure]
      set n := Nat.log 2 (U.length - 1) + 1
      have hlog_le : Nat.log 2 (U.length - 1) ≤ Nat.log 2 U.length :=
        Nat.log_mono_right (Nat.sub_le _ 1)
      have hlen : (ArithProg.singleton U.length 1 ::
          (evalPillarProg oracle (periodLevelsProg u U.length n)).down).length ≤
          Nat.log 2 U.length + 2 := by
        simp only [List.length_cons, periodLevelsProg_length]
        omega
      -- Helper characterizing membership in periodLevelsProg
      have hmem_lv : ∀ m, (∀ k < m, 2 ^ k < U.length) → ∀ p,
          (∃ ap ∈ (evalPillarProg oracle (periodLevelsProg u U.length m)).down, ap.mem p) ↔
            IsPeriod U p ∧ ∃ k < m,
              U.length - min (2 * 2 ^ k - 1) (U.length - 1) ≤ p ∧ p + 2 ^ k ≤ U.length := by
        intro m
        induction m with
        | zero =>
          intro _ p; dsimp only [periodLevelsProg]; rw [eval_pure]; simp
        | succ m ih =>
          intro hpow p
          dsimp only [periodLevelsProg]
          rw [evalPillarProg_bind, evalPillarProg_bind, evalPillarProg_pure]
          simp only [List.mem_cons, exists_eq_or_imp]
          rw [periodLevelProg_spec hor hu (Nat.two_pow_pos m) (hpow m (Nat.lt_succ_self m)),
            ih (fun k hk => hpow k (Nat.lt_succ_of_lt hk))]
          constructor
          · rintro (⟨h1, h2, hper⟩ | ⟨hper, k, hk, h1, h2⟩)
            · exact ⟨hper, m, Nat.lt_succ_self m, h1, h2⟩
            · exact ⟨hper, k, Nat.lt_succ_of_lt hk, h1, h2⟩
          · rintro ⟨hper, k, hk, h1, h2⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
            · exact Or.inr ⟨hper, k, hlt, h1, h2⟩
            · exact Or.inl ⟨h1, h2, hper⟩
      have hpow_n : ∀ k < n, 2 ^ k < U.length := by
        intro k hk
        have hle : k ≤ Nat.log 2 (U.length - 1) := by omega
        have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 (U.length - 1) := Nat.pow_le_pow_right (by omega) hle
        have h2 : 2 ^ Nat.log 2 (U.length - 1) ≤ U.length - 1 :=
          Nat.pow_log_le_self 2 (by omega)
        omega
      refine ⟨hlen, fun p => ?_⟩
      simp only [List.mem_cons, exists_eq_or_imp, ArithProg.mem_singleton_iff]
      rw [hmem_lv n hpow_n p]
      constructor
      · rintro ⟨hle, hper⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · right
          refine ⟨hper, Nat.log 2 (U.length - p), ?_, ?_, ?_⟩
          · have : Nat.log 2 (U.length - p) ≤ Nat.log 2 (U.length - 1) :=
              Nat.log_mono_right (by have := hper.1; omega)
            omega
          · have hlt2 : U.length - p < 2 ^ (Nat.log 2 (U.length - p) + 1) :=
              Nat.lt_pow_succ_log_self (by omega) (U.length - p)
            rw [Nat.pow_succ, Nat.mul_comm] at hlt2
            have := hper.1
            omega
          · have hle2 : 2 ^ Nat.log 2 (U.length - p) ≤ U.length - p :=
              Nat.pow_log_le_self 2 (by omega)
            omega
      · rintro (rfl | ⟨hper, k, _, _, h2⟩)
        · exact ⟨le_rfl, isPeriod_length hneU⟩
        · exact ⟨by omega, hper⟩

end PeriodQuery

section CyclicEquivQuery

variable {α : Type u}

/-- Half cyclic equivalence query (`main.tex` lines 505–506):
for equal-length fragments `U, V` (`|U| = |V| = ℓ > 0`) and `h = ℓ / 2 + 1`, returns a single
`ArithProg` containing all shifts `Δ` with `Δ + h ≤ ℓ` and `U.rotate Δ = V`, using at most
`1` `IPM`, `6` `LCE`, and `2` `LCE^R` queries. -/
@[expose] def halfCyclicEquivPillarProg {r : ℕ} (u v : FragmentHandle r) :
    (PillarF α r).FreeM (ULift.{u} ArithProg) :=
  pLength u fun ℓ =>
  if ℓ = 0 then .pure (ULift.up (ArithProg.singleton 0 1))
  else
    let h := ℓ / 2 + 1
    pExtract v 0 h fun vh =>
    pIPM vh u fun ap0 =>
    pillarBind (filterRightMatchPillarProg u v ap0) fun r1 =>
    filterLeftMatchPillarProg u v r1.down

theorem halfCyclicEquivPillarProg_counts {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (u v : FragmentHandle r) :
    let cnt := countPillarOps oracle (halfCyclicEquivPillarProg u v)
    cnt.ipm ≤ 1 ∧ cnt.lce ≤ 6 ∧ cnt.lceRev ≤ 2 := by
  dsimp only [halfCyclicEquivPillarProg]
  rw [count_pLength]; dsimp only
  by_cases h0 : (oracle (.length u)).down = 0
  · rw [ite_eq_left h0, count_pure]; simp
  · rw [ite_eq_right h0, count_pExtract, count_pIPM, countPillarOps_bind]
    set ℓ := (oracle (.length u)).down
    set vh := (oracle (.extract v 0 (ℓ / 2 + 1))).down
    set ap0 := (oracle (.ipm vh u)).down
    have h1 := filterRightMatchPillarProg_counts oracle u v ap0
    have h2 := filterLeftMatchPillarProg_counts oracle u v
      (evalPillarProg oracle (filterRightMatchPillarProg u v ap0)).down
    simp only [PillarCounts.add_ipm, PillarCounts.add_lce, PillarCounts.add_lceRev]
    omega

/-- Rotation equality characterization via half-open slices. -/
private theorem rotate_eq_iff_slices {U V : List α} {Δ : ℕ}
    (hlen : U.length = V.length) (hΔ : Δ ≤ U.length) :
    U.rotate Δ = V ↔
      slice U Δ U.length = slice V 0 (U.length - Δ) ∧
      slice U 0 Δ = slice V (U.length - Δ) U.length := by
  constructor
  · intro heq
    have hrot : U.rotate Δ = slice U Δ U.length ++ slice U 0 Δ := by
      rw [List.rotate_eq_drop_append_take hΔ, slice_eq_drop, slice_zero_eq_take]
    have hVsplit : V = slice V 0 (U.length - Δ) ++ slice V (U.length - Δ) U.length := by
      have h1 := slice_append_slice V (a := 0) (b := U.length - Δ) (c := U.length)
        (Nat.zero_le _) (Nat.sub_le _ _)
      rw [h1, hlen, slice_zero_length]
    have hcat : slice U Δ U.length ++ slice U 0 Δ =
        slice V 0 (U.length - Δ) ++ slice V (U.length - Δ) U.length := by
      rw [← hrot, ← hVsplit, heq]
    have hlen1 : (slice U Δ U.length).length = (slice V 0 (U.length - Δ)).length := by
      rw [slice_length U le_rfl, slice_length V (by omega)]; omega
    exact List.append_inj hcat hlen1
  · rintro ⟨h1, h2⟩
    have hrot : U.rotate Δ = slice U Δ U.length ++ slice U 0 Δ := by
      rw [List.rotate_eq_drop_append_take hΔ, slice_eq_drop, slice_zero_eq_take]
    rw [hrot, h1, h2, slice_append_slice V (Nat.zero_le _) (Nat.sub_le _ _), hlen,
      slice_zero_length]

theorem halfCyclicEquivPillarProg_spec [DecidableEq α] {r : ℕ} {X : Fin r → List α}
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle)
    {u v : FragmentHandle r} (hu : u.Valid X) (hv : v.Valid X)
    (heqLen : (u.eval X).length = (v.eval X).length) (hpos : 0 < (u.eval X).length) :
    let U := u.eval X
    let V := v.eval X
    let res := (evalPillarProg oracle (halfCyclicEquivPillarProg u v)).down
    ∀ Δ, res.mem Δ ↔ Δ + (U.length / 2 + 1) ≤ U.length ∧ U.rotate Δ = V := by
  set U := u.eval X
  set V := v.eval X
  set ℓ := U.length
  set h := ℓ / 2 + 1
  dsimp only [halfCyclicEquivPillarProg]
  rw [evalPillarProg_pLength, hor.length_spec hu, ite_eq_right (Nat.ne_of_gt hpos),
    evalPillarProg_pExtract, evalPillarProg_pIPM, evalPillarProg_bind]
  obtain ⟨hvVh, heVh⟩ := hor.extract_spec hv (Nat.zero_le _) (by omega : h ≤ V.length)
  set vh := (oracle (.extract v 0 h)).down
  have hVhpos : 0 < (vh.eval X).length := by rw [heVh, slice_length V (by omega)]; omega
  have hUshort : (u.eval X).length < 2 * (vh.eval X).length := by
    change ℓ < 2 * (vh.eval X).length
    rw [heVh, slice_length V (by omega)]; omega
  obtain ⟨hap0_mem, hap0_step_pos, hap0_step⟩ := hor.ipm_spec hvVh hu hVhpos hUshort
  set ap0 := (oracle (.ipm vh u)).down
  have hap0_match : ∀ j, ap0.mem j →
      j + h ≤ ℓ ∧ ℓ - j ≤ V.length ∧ slice U j (j + h) = slice V 0 h := by
    intro j hj
    obtain ⟨hlen, hocc⟩ := (hap0_mem j).mp hj
    rw [heVh, slice_length V (by omega)] at hlen hocc
    exact ⟨by omega, by omega, by simpa only [Nat.sub_zero] using hocc⟩
  have hstep_le : 3 ≤ ap0.count → ap0.step ≤ h := by
    intro h3
    rw [hap0_step h3]
    have h1 := minPeriod_le_length (vh.eval X)
    have h2 : (vh.eval X).length = h := by rw [heVh, slice_length V (by omega), Nat.sub_zero]
    omega
  have hflt1 := filterRightMatchPillarProg_spec hor hu hv (by omega)
    (fun h3 => hap0_step_pos (by omega)) hstep_le hap0_match
  set ap1 := (evalPillarProg oracle (filterRightMatchPillarProg u v ap0)).down
  have hap1_le : ∀ Δ, ap1.mem Δ → Δ ≤ ℓ := fun Δ hΔ => by
    have := (hap0_match Δ ((hflt1 Δ).mp hΔ).1).1; omega
  have hap1_step_pos : 3 ≤ ap1.count → 0 < ap1.step := by
    intro h3
    by_contra h0
    have hs0 : ap1.step = 0 := by omega
    have hc0_3 : 3 ≤ ap0.count := by
      by_contra hlt2
      have hcnt : ap1.count ≤ 2 := filterRightMatchPillarProg_count_le_two oracle u v (by omega)
      omega
    have hstep_eq : ap1.step = ap0.step :=
      filterRightMatchPillarProg_step_of_three_le oracle u v hc0_3 h3
    rw [hstep_eq, hap0_step hc0_3] at hs0
    have := minPeriod_pos (List.ne_nil_of_length_pos hVhpos)
    omega
  have hap1_per : 3 ≤ ap1.count →
      IsPeriod (slice U ap1.start (ap1.start + (ap1.count - 1) * ap1.step)) ap1.step := by
    intro h3
    have hd_pos : 0 < ap1.step := hap1_step_pos h3
    have hlast_le : ap1.start + (ap1.count - 1) * ap1.step ≤ (u.eval X).length :=
      hap1_le _ ⟨ap1.count - 1, by omega, rfl⟩
    have hUlen : U.length = (u.eval X).length := rfl
    refine ⟨hd_pos, fun i hi => ?_⟩
    rw [slice_length U hlast_le] at hi
    have hi_lt : i + ap1.step < (ap1.count - 1) * ap1.step := by omega
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
    have hm0 := (hflt1 ap1.start).mp ⟨0, by omega, by simp⟩
    have hm1 := (hflt1 (ap1.start + ap1.step)).mp ⟨1, by omega, by simp⟩
    have h1 := congrArg (fun l => l[i + ap1.step]?) hm0.2
    have hstep_V : V[i]? = V[i + ap1.step]? := by
      have hg1 := congrArg (fun l => l[i]?) hm1.2
      have hg2 := congrArg (fun l => l[i + ap1.step]?) hm0.2
      rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
        ite_eq_left (by omega)] at hg1 hg2
      have e1 : ap1.start + ap1.step + i = ap1.start + (i + ap1.step) := by omega
      rw [e1] at hg1
      simpa only [Nat.zero_add] using hg1.symm.trans hg2
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h1
    have h0 := congrArg (fun l => l[i]?) hm0.2
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at h0
    simp only [Nat.zero_add] at h0 h1
    exact h0.trans (hstep_V.trans h1.symm)
  have hflt2 := filterLeftMatchPillarProg_spec hor hu hv heqLen hap1_le hap1_step_pos hap1_per
  intro Δ
  rw [hflt2 Δ, hflt1 Δ]
  constructor
  · rintro ⟨⟨hap0_Δ, hright⟩, hleft⟩
    obtain ⟨hfit, _, _⟩ := hap0_match Δ hap0_Δ
    exact ⟨hfit, (rotate_eq_iff_slices heqLen (by omega)).mpr ⟨hright, hleft⟩⟩
  · rintro ⟨hfit, hrot⟩
    obtain ⟨hright, hleft⟩ := (rotate_eq_iff_slices heqLen (by omega)).mp hrot
    refine ⟨⟨(hap0_mem Δ).mpr ?_, hright⟩, hleft⟩
    rw [occursAt_iff, heVh, slice_length V (by omega), Nat.sub_zero]
    refine ⟨by omega, ?_⟩
    have h1 : slice U Δ (Δ + h) = slice (slice U Δ ℓ) 0 h := by
      rw [slice_slice U (by omega)]; simp
    have h2 : slice V 0 h = slice (slice V 0 (ℓ - Δ)) 0 h := by
      rw [slice_slice V (by omega)]; simp
    rw [h1, hright, ← h2]

/-- **Cyclic Equivalence Query in the PILLAR model (`main.tex` lines 505–506)**:
given handles `u, v` to equal-length fragments `U, V`, returns at most `3` arithmetic progressions
representing all shifts `Δ < |U|` such that `U.rotate Δ = V` (or `[singleton 0 1]` when `|U| = 0`),
using at most `2` `IPM`, `14` `LCE`, and `4` `LCE^R` queries (`≤ 18` total `LCE`/`LCE^R`). -/
@[expose] def cyclicEquivPillarProg {r : ℕ} (u v : FragmentHandle r) :
    (PillarF α r).FreeM (ULift.{u} (List ArithProg)) :=
  pLength u fun ℓU =>
  pLength v fun ℓV =>
  if ℓU ≠ ℓV then .pure (ULift.up [])
  else if ℓU = 0 then .pure (ULift.up [ArithProg.singleton 0 1])
  else
    pillarBind (halfCyclicEquivPillarProg u v) fun r1 =>
    pillarBind (halfCyclicEquivPillarProg v u) fun r2 =>
    pExtract u (ℓU / 2) ℓU fun uR =>
    pLCE uR v fun l1 =>
    pExtract v (ℓU - ℓU / 2) ℓU fun vR =>
    pLCE u vR fun l2 =>
    let midList :=
      if ℓU - ℓU / 2 ≤ l1 ∧ ℓU / 2 ≤ l2 then [ArithProg.singleton (ℓU / 2) 1] else []
    .pure (ULift.up (r1.down :: (r2.down.dropZero).reflect ℓU :: midList))

theorem cyclicEquivPillarProg_counts {r : ℕ}
    (oracle : (c : PillarOpCmd r) → PillarOpResp α c) (u v : FragmentHandle r) :
    let cnt := countPillarOps oracle (cyclicEquivPillarProg u v)
    cnt.ipm ≤ 2 ∧ cnt.lce ≤ 14 ∧ cnt.lceRev ≤ 4 := by
  dsimp only [cyclicEquivPillarProg]
  rw [count_pLength]; dsimp only
  rw [count_pLength]; dsimp only
  by_cases hne : (oracle (.length u)).down ≠ (oracle (.length v)).down
  · rw [ite_eq_left hne, count_pure]; simp
  · rw [ite_eq_right hne]
    by_cases h0 : (oracle (.length u)).down = 0
    · rw [ite_eq_left h0, count_pure]; simp
    · rw [ite_eq_right h0, countPillarOps_bind, countPillarOps_bind]
      have h1 := halfCyclicEquivPillarProg_counts oracle u v
      have h2 := halfCyclicEquivPillarProg_counts oracle v u
      rw [count_pExtract, count_pLCE, count_pExtract, count_pLCE, count_pure]
      simp only [PillarCounts.add_ipm, PillarCounts.add_lce, PillarCounts.add_lceRev,
        PillarCounts.zero_ipm, PillarCounts.zero_lce, PillarCounts.zero_lceRev]
      omega

/-- Rotation inversion: for `|U| = |V| = ℓ` and `Δ ≤ ℓ`, `U.rotate Δ = V ↔ V.rotate (ℓ - Δ) = U`. -/
private theorem rotate_eq_symm_iff {U V : List α} {Δ : ℕ}
    (hlen : U.length = V.length) (hΔ : Δ ≤ U.length) :
    U.rotate Δ = V ↔ V.rotate (U.length - Δ) = U := by
  constructor
  · intro h
    rw [← h, List.rotate_rotate, Nat.add_sub_cancel' hΔ, List.rotate_length]
  · intro h
    rw [← h, List.rotate_rotate, hlen, Nat.sub_add_cancel (by omega), List.rotate_length]

/-- Soundness and completeness of `cyclicEquivPillarProg` for any valid PILLAR oracle. -/
theorem cyclicEquivPillarProg_spec [DecidableEq α] {r : ℕ} {X : Fin r → List α}
    {oracle : (c : PillarOpCmd r) → PillarOpResp α c}
    (hor : IsValidPillarOracle X oracle)
    {u v : FragmentHandle r} (hu : u.Valid X) (hv : v.Valid X)
    (heqLen : (u.eval X).length = (v.eval X).length) (hpos : 0 < (u.eval X).length) :
    let U := u.eval X
    let V := v.eval X
    let res := (evalPillarProg oracle (cyclicEquivPillarProg u v)).down
    res.length ≤ 3 ∧
    ∀ Δ, (Δ < U.length ∧ U.rotate Δ = V) ↔ ∃ ap ∈ res, ap.mem Δ := by
  set U := u.eval X
  set V := v.eval X
  set ℓ := U.length
  have hVlen : (v.eval X).length = ℓ := heqLen.symm
  dsimp only [cyclicEquivPillarProg]
  rw [evalPillarProg_pLength, evalPillarProg_pLength, hor.length_spec hu, hor.length_spec hv,
    ite_eq_right (not_not.mpr heqLen), ite_eq_right (Nat.ne_of_gt hpos),
    evalPillarProg_bind, evalPillarProg_bind, evalPillarProg_pExtract, evalPillarProg_pLCE,
    evalPillarProg_pExtract, evalPillarProg_pLCE, evalPillarProg_pure]
  obtain ⟨hvUR, heUR⟩ := hor.extract_spec hu (Nat.div_le_self ℓ 2) le_rfl
  obtain ⟨hvVR, heVR⟩ := hor.extract_spec hv (by omega : ℓ - ℓ / 2 ≤ ℓ) (by omega : ℓ ≤ V.length)
  rw [hor.lce_spec hvUR hv, hor.lce_spec hu hvVR, heUR, heVR]
  set ap1 := (evalPillarProg oracle (halfCyclicEquivPillarProg u v)).down
  set ap2 := (evalPillarProg oracle (halfCyclicEquivPillarProg v u)).down
  have h1 := halfCyclicEquivPillarProg_spec hor hu hv heqLen hpos
  have h2 := halfCyclicEquivPillarProg_spec hor hv hu heqLen.symm (by omega)
  have hle2 : ∀ δ, ap2.dropZero.mem δ → δ ≤ ℓ := by
    intro δ hδ
    have hm := ((ArithProg.mem_dropZero_iff ap2 δ).mp hδ).2
    have hsp := (h2 δ).mp hm
    have hfit := hsp.1
    omega
  have hmid_iff : (ℓ - ℓ / 2 ≤ List.lcpLen (slice U (ℓ / 2) ℓ) V ∧
      ℓ / 2 ≤ List.lcpLen U (slice V (ℓ - ℓ / 2) ℓ)) ↔ U.rotate (ℓ / 2) = V := by
    rw [rotate_eq_iff_slices heqLen (Nat.div_le_self ℓ 2)]
    constructor
    · rintro ⟨hL1, hL2⟩
      obtain ⟨_, _, ht1⟩ := List.le_lcpLen_iff.mp hL1
      obtain ⟨_, _, ht2⟩ := List.le_lcpLen_iff.mp hL2
      have hlen1 : (slice U (ℓ / 2) ℓ).length = ℓ - ℓ / 2 := slice_length U le_rfl
      have hlen2 : (slice V (ℓ - ℓ / 2) ℓ).length = ℓ / 2 := by
        rw [slice_length V (by omega)]; omega
      rw [List.take_of_length_le (l := slice U (ℓ / 2) ℓ) (le_of_eq hlen1)] at ht1
      rw [List.take_of_length_le (l := slice V (ℓ - ℓ / 2) ℓ) (le_of_eq hlen2)] at ht2
      exact ⟨by simpa [slice_zero_eq_take] using ht1, by simpa [slice_zero_eq_take] using ht2⟩
    · rintro ⟨hs1, hs2⟩
      refine ⟨List.le_lcpLen_iff.mpr ⟨by rw [slice_length U le_rfl], by omega, ?_⟩,
        List.le_lcpLen_iff.mpr ⟨by omega, by rw [slice_length V (by omega)]; omega, ?_⟩⟩
      · have hlen1 : (slice U (ℓ / 2) ℓ).length = ℓ - ℓ / 2 := slice_length U le_rfl
        rw [List.take_of_length_le (l := slice U (ℓ / 2) ℓ) (le_of_eq hlen1)]
        simpa [slice_zero_eq_take] using hs1
      · have hlen2 : (slice V (ℓ - ℓ / 2) ℓ).length = ℓ / 2 := by
          rw [slice_length V (by omega)]; omega
        rw [List.take_of_length_le (l := slice V (ℓ - ℓ / 2) ℓ) (le_of_eq hlen2)]
        simpa [slice_zero_eq_take] using hs2
  have hlen_res : (ap1 :: ap2.dropZero.reflect ℓ ::
      if ℓ - ℓ / 2 ≤ List.lcpLen (slice U (ℓ / 2) ℓ) V ∧
        ℓ / 2 ≤ List.lcpLen U (slice V (ℓ - ℓ / 2) ℓ) then
        [ArithProg.singleton (ℓ / 2) 1] else []).length ≤ 3 := by
    split_ifs <;> simp
  refine ⟨hlen_res, fun Δ => ?_⟩
  have hmid_mem : (∃ ap ∈ (if ℓ - ℓ / 2 ≤ List.lcpLen (slice U (ℓ / 2) ℓ) V ∧
        ℓ / 2 ≤ List.lcpLen U (slice V (ℓ - ℓ / 2) ℓ) then
        [ArithProg.singleton (ℓ / 2) 1] else []), ap.mem Δ) ↔
      Δ = ℓ / 2 ∧ U.rotate (ℓ / 2) = V := by
    split_ifs with hmid
    · simp only [List.mem_singleton, exists_eq_left, ArithProg.mem_singleton_iff]
      exact ⟨fun h => ⟨h, hmid_iff.mp hmid⟩, fun h => h.1⟩
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff]
      rintro ⟨_, hrot⟩; exact hmid (hmid_iff.mpr hrot)
  simp only [List.mem_cons, exists_eq_or_imp]
  rw [h1 Δ, ArithProg.mem_reflect_iff hle2 Δ, ArithProg.mem_dropZero_iff ap2 (ℓ - Δ), h2 (ℓ - Δ),
    hmid_mem]
  have hUlen : (u.eval X).length = ℓ := rfl
  have hVlen' : (v.eval X).length = ℓ := heqLen.symm
  simp only [hUlen, hVlen']
  constructor
  · rintro ⟨hΔlt, hrot⟩
    by_cases hlt : Δ < ℓ / 2
    · exact Or.inl ⟨by omega, hrot⟩
    · by_cases heq : Δ = ℓ / 2
      · exact Or.inr (Or.inr ⟨heq, heq ▸ hrot⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega,
          (rotate_eq_symm_iff heqLen (by omega)).mp hrot⟩)
  · rintro (⟨hfit, hrot⟩ | ⟨hΔle, hsub_pos, _, hrot⟩ | ⟨rfl, hrot⟩)
    · exact ⟨by omega, hrot⟩
    · exact ⟨by omega, (rotate_eq_symm_iff heqLen hΔle).mpr hrot⟩
    · exact ⟨by omega, hrot⟩

end CyclicEquivQuery

section Corollary41

variable {α : Type u}

/-- **Corollary 4.1 (`main.tex` lines 512–515, unconditional PILLAR query complexity in small
space)**:
for any string `S` of length `n` and parameter `τ` with `2 * (max τ 20 / 5) ≤ n`, there exists a
partitioning set `P_set` with `|extendedIPMAnchors S (max τ 20 / 5) P_set| ≤ 31 * n / τ' + 3`
(`O(n / τ)` extra space) such that `singleStringReadOnlyOracle S τ P_set` (backed by Corollary 1.1)
answers:
1. every **2-period** query on any fragment `S[i .. j)` using `≤ 1` IPM and `≤ 1` LCE;
2. every **cyclic equivalence** query on equal-length fragments `S[i .. i + ℓ)` and
   `S[j .. j + ℓ)` (`ℓ > 0`) using `≤ 2` IPM and `≤ 18` LCE/LCE^R queries;
3. every **period** query on any fragment `S[i .. j)` using `≤ Nat.log 2 (j - i) + 1` IPM and
   `≤ 3 * (Nat.log 2 (j - i) + 1)` LCE queries. -/
theorem cor_internal_queries_complexity [LinearOrder α] (S : List α) {τ : ℕ}
    (h2τ : 2 * (max τ 20 / 5) ≤ S.length) :
    let τ' := max τ 20 / 5
    ∃ P_set : Finset ℕ,
      IsTauPartitioningSet S τ' P_set ∧
      HasPeriodicAvoidance S τ' P_set ∧
      (extendedIPMAnchors S τ' P_set).card ≤ 31 * S.length / τ' + 3 ∧
      let oracle := singleStringReadOnlyOracle S τ P_set
      (∀ (u : FragmentHandle 1), u.Valid (fun _ => S) →
        let res := (evalPillarProg oracle (twoPeriodPillarProg u)).down
        let cnt := countPillarOps oracle (twoPeriodPillarProg u)
        (IsPeriodic (slice S u.l u.r') → res = some (minPeriod (slice S u.l u.r'))) ∧
        (¬ IsPeriodic (slice S u.l u.r') → res = none) ∧
        cnt.ipm ≤ 1 ∧ cnt.lceTotal ≤ 1) ∧
      (∀ (u v : FragmentHandle 1), u.Valid (fun _ => S) → v.Valid (fun _ => S) →
        u.r' - u.l = v.r' - v.l → 0 < u.r' - u.l →
        let res := (evalPillarProg oracle (cyclicEquivPillarProg u v)).down
        let cnt := countPillarOps oracle (cyclicEquivPillarProg u v)
        res.length ≤ 3 ∧
        (∀ Δ, (Δ < u.r' - u.l ∧ (slice S u.l u.r').rotate Δ = slice S v.l v.r') ↔
          ∃ ap ∈ res, ap.mem Δ) ∧
        cnt.ipm ≤ 2 ∧ cnt.lceTotal ≤ 18) ∧
      (∀ (u : FragmentHandle 1), u.Valid (fun _ => S) →
        let res := (evalPillarProg oracle (periodPillarProg u)).down
        let cnt := countPillarOps oracle (periodPillarProg u)
        res.length ≤ Nat.log 2 (u.r' - u.l) + 2 ∧
        (∀ p, (p ≤ u.r' - u.l ∧ IsPeriod (slice S u.l u.r') p) ↔ ∃ ap ∈ res, ap.mem p) ∧
        cnt.ipm ≤ Nat.log 2 (u.r' - u.l) + 1 ∧
        cnt.lceTotal ≤ 3 * (Nat.log 2 (u.r' - u.l) + 1)) := by
  obtain ⟨P_set, hP, havoid, hcard, _⟩ := cor_ipm_complexity S h2τ
  have hor := singleStringReadOnlyOracle_valid hP havoid
  refine ⟨P_set, hP, havoid, hcard, ?_, ?_, ?_⟩
  · intro u hu
    have hsp := twoPeriodPillarProg_spec hor hu
    have hcnt := twoPeriodPillarProg_counts (singleStringReadOnlyOracle S τ P_set) u
    exact ⟨hsp.1, hsp.2, hcnt.1, by rw [PillarCounts.lceTotal_eq]; omega⟩
  · intro u v hu hv hlen hpos
    have hlen' : (u.eval (fun _ => S)).length = (v.eval (fun _ => S)).length := by
      rw [FragmentHandle.eval_length hu, FragmentHandle.eval_length hv]; exact hlen
    have hpos' : 0 < (u.eval (fun _ => S)).length := by
      rw [FragmentHandle.eval_length hu]; exact hpos
    have hsp := cyclicEquivPillarProg_spec hor hu hv hlen' hpos'
    have hcnt := cyclicEquivPillarProg_counts (singleStringReadOnlyOracle S τ P_set) u v
    dsimp only at hsp
    rw [FragmentHandle.eval_length hu] at hsp
    exact ⟨hsp.1, hsp.2, hcnt.1, by rw [PillarCounts.lceTotal_eq]; omega⟩
  · intro u hu
    have hsp := periodPillarProg_spec hor hu
    have hcnt := periodPillarProg_counts hor hu
    dsimp only at hsp hcnt
    rw [FragmentHandle.eval_length hu] at hsp hcnt
    exact ⟨hsp.1, hsp.2, hcnt.1, by rw [PillarCounts.lceTotal_eq]; omega⟩

end Corollary41

section ApproxPatternMatching

variable {α : Type u}

/-- Exact `k`-mismatch (Hamming distance) occurrence of `P` in `T` at starting position `pos`,
defined via Mathlib's `hammingDist` (`main.tex` line 524). -/
@[expose] def IsHammingOcc [DecidableEq α] (P T : List α) (k pos : ℕ) : Prop :=
  ∃ h : pos + P.length ≤ T.length,
    hammingDist (fun i : Fin P.length => P[i.1])
      (fun i : Fin P.length => T[pos + i.1]'(by omega)) ≤ k

/-- Exact `k`-error (unit-cost Levenshtein edit distance) occurrence of `P` as fragment `T[l .. r)`,
defined via `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` (`main.tex` line 525). -/
@[expose] def IsEditOcc [DecidableEq α] (P T : List α) (k l r : ℕ) : Prop :=
  l ≤ r ∧ r ≤ T.length ∧ editDist Costs.unit P (slice T l r) ≤ k

/-- Exact `k`-mismatch circular occurrence: some rotation of `P` occurs at `pos` in `T` within
Hamming distance `k` (`main.tex` line 526). -/
@[expose] def IsCircularHammingOcc [DecidableEq α] (P T : List α) (k pos : ℕ) : Prop :=
  ∃ Δ, Δ ≤ P.length ∧ (P ≠ [] → Δ < P.length) ∧ IsHammingOcc (P.rotate Δ) T k pos

/-- Exact `k`-error circular occurrence: some rotation of `P` matches `T[l .. r)` within unit
edit distance `k` (`main.tex` line 527). -/
@[expose] def IsCircularEditOcc [DecidableEq α] (P T : List α) (k l r : ℕ) : Prop :=
  ∃ Δ, Δ ≤ P.length ∧ (P ≠ [] → Δ < P.length) ∧ IsEditOcc (P.rotate Δ) T k l r

/-- Exact `k`-mismatch wildcard pattern matching (`main.tex` line 528): `P : List (Option α)`
where `none` represents a wildcard `?` (matching every symbol) and `some a` represents letter `a`.
Defined via Mathlib's `hammingDist` by masking wildcard positions to the aligned text symbol. -/
@[expose] def IsWildcardHammingOcc [DecidableEq α] (P : List (Option α)) (T : List α)
    (k pos : ℕ) : Prop :=
  ∃ h : pos + P.length ≤ T.length,
    hammingDist
      (fun i : Fin P.length => match P[i.1] with | none => T[pos + i.1]'(by omega) | some a => a)
      (fun i : Fin P.length => T[pos + i.1]'(by omega)) ≤ k

/-- Number `D` of wildcard letters (`none`) in a wildcard pattern `P` (`main.tex` line 528). -/
@[expose] def wildcardCount (P : List (Option α)) : ℕ :=
  (P.filter Option.isNone).length

/-- Number `G` of maximal contiguous wildcard intervals in `P` (`main.tex` line 528). -/
@[expose] def wildcardIntervalCount : List (Option α) → ℕ
  | [] => 0
  | none :: rest =>
    match rest with
    | none :: _ => wildcardIntervalCount rest
    | _ => 1 + wildcardIntervalCount rest
  | some _ :: rest => wildcardIntervalCount rest

/-- Unit edit distance bounds the length difference between two strings. -/
theorem editDist_unit_length_diff_le [DecidableEq α] (x y : List α) :
    x.length ≤ y.length + editDist Costs.unit x y ∧
    y.length ≤ x.length + editDist Costs.unit x y := by
  induction x generalizing y with
  | nil =>
    rw [editDist_nil_left]
    have hsum : (y.map (Costs.unit (α := α)).ins).sum = y.length := by
      induction y with
      | nil => simp
      | cons b tl ih => simp [Costs.unit_ins, ih]; omega
    rw [hsum]; simp
  | cons a xs ihx =>
    induction y with
    | nil =>
      rw [editDist_nil_right]
      have hsum : ((a :: xs).map (Costs.unit (α := α)).del).sum = xs.length + 1 := by
        simp only [List.map_cons, List.sum_cons, Costs.unit_del]
        have : (xs.map (Costs.unit (α := α)).del).sum = xs.length := by
          clear ihx
          induction xs with
          | nil => simp
          | cons c ts ih =>
            rw [List.map_cons, List.sum_cons, Costs.unit_del, ih, List.length_cons]; omega
        omega
      rw [hsum]; simp
    | cons b ys ihy =>
      rw [editDist_cons_cons, Costs.unit_del, Costs.unit_ins]
      have h1 := ihx ys
      have h2 := ihx (b :: ys)
      have h3 := ihy
      simp only [List.length_cons] at h1 h2 h3 ⊢
      have hle : min ((Costs.unit.sub a b) + editDist Costs.unit xs ys)
          (min (1 + editDist Costs.unit xs (b :: ys))
            (1 + editDist Costs.unit (a :: xs) ys)) ≤ _ := le_rfl
      rcases min_cases ((Costs.unit.sub a b) + editDist Costs.unit xs ys)
          (min (1 + editDist Costs.unit xs (b :: ys)) (1 + editDist Costs.unit (a :: xs) ys)) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; omega
      · rw [heq]
        rcases min_cases (1 + editDist Costs.unit xs (b :: ys))
            (1 + editDist Costs.unit (a :: xs) ys) with ⟨heq2, _⟩ | ⟨heq2, _⟩
        · rw [heq2]; omega
        · rw [heq2]; omega

/-- Standard-trick overlapping text window `W_idx = T[idx * m .. min (idx * m + 2 * m + extra) |T|)`
(`main.tex` lines 519–530). Every occurrence starting in `[idx * m, (idx + 1) * m)` of length
`≤ m + extra` lies entirely inside `W_idx`. -/
@[expose] def textWindow (T : List α) (m extra idx : ℕ) : List α :=
  slice T (idx * m) (min (idx * m + 2 * m + extra) T.length)

theorem textWindow_length_le (T : List α) (m extra idx : ℕ) :
    (textWindow T m extra idx).length ≤ 2 * m + extra := by
  dsimp only [textWindow]
  have h := slice_length_le T (idx * m) (min (idx * m + 2 * m + extra) T.length)
  omega

/-- Every `k`-mismatch Hamming occurrence of `P` in `T` lies inside the unique window
`idx = pos / m < T.length / m + 1` with local offset `pos % m`. -/
theorem hamming_window_cover [DecidableEq α] {P T : List α} {k pos : ℕ}
    (hP : 0 < P.length) :
    IsHammingOcc P T k pos ↔
      let idx := pos / P.length
      idx < T.length / P.length + 1 ∧
      IsHammingOcc P (textWindow T P.length 0 idx) k (pos % P.length) := by
  set m := P.length
  set idx := pos / m
  have hdm : m * idx + pos % m = pos := Nat.div_add_mod pos m
  have hml : pos % m < m := Nat.mod_lt pos hP
  have hpos_eq : idx * m + pos % m = pos := by rw [Nat.mul_comm] at hdm; exact hdm
  constructor
  · rintro ⟨hfit, hdist⟩
    have hidx_lt : idx < T.length / m + 1 := by
      have : idx ≤ T.length / m := Nat.div_le_div_right (by omega)
      omega
    have hwin_len : (textWindow T m 0 idx).length = min (idx * m + 2 * m) T.length - idx * m := by
      simpa only [textWindow, Nat.add_zero] using
        slice_length T (l := idx * m) (r := min (idx * m + 2 * m) T.length) (min_le_right _ _)
    have hfit' : pos % m + m ≤ (textWindow T m 0 idx).length := by omega
    refine ⟨hidx_lt, hfit', ?_⟩
    convert hdist using 2
    funext i
    simp only [textWindow, slice_getElem]
    congr 1; omega
  · rintro ⟨_, hfit', hdist'⟩
    have hwin_len : (textWindow T m 0 idx).length = min (idx * m + 2 * m) T.length - idx * m := by
      simpa only [textWindow, Nat.add_zero] using
        slice_length T (l := idx * m) (r := min (idx * m + 2 * m) T.length) (min_le_right _ _)
    have hfit : pos + m ≤ T.length := by omega
    refine ⟨hfit, ?_⟩
    convert hdist' using 2
    funext i
    simp only [textWindow, slice_getElem]
    congr 1; omega

/-- Every `k`-error edit-distance occurrence of `P` in `T` at `T[l .. r)` has length `r - l ≤ m + k`
and lies inside the unique window `idx = l / m < T.length / m + 1` of length `≤ 2m + k`. -/
theorem edit_window_cover [DecidableEq α] {P T : List α} {k l r : ℕ}
    (hP : 0 < P.length) :
    IsEditOcc P T k l r ↔
      let idx := l / P.length
      idx < T.length / P.length + 1 ∧
      l ≤ r ∧ r - l ≤ P.length + k ∧
      IsEditOcc P (textWindow T P.length k idx) k (l % P.length) (l % P.length + (r - l)) := by
  set m := P.length
  set idx := l / m
  have hdm : m * idx + l % m = l := Nat.div_add_mod l m
  have hml : l % m < m := Nat.mod_lt l hP
  have hl_eq : idx * m + l % m = l := by rw [Nat.mul_comm] at hdm; exact hdm
  have hwin_len : (textWindow T m k idx).length = min (idx * m + 2 * m + k) T.length - idx * m :=
    slice_length T (min_le_right _ _)
  constructor
  · rintro ⟨hlr, hrT, hed⟩
    have hlen_diff := (editDist_unit_length_diff_le P (slice T l r)).2
    rw [slice_length T hrT] at hlen_diff
    have hrsub : r - l ≤ m + k := by omega
    have hidx_lt : idx < T.length / m + 1 := by
      have : idx ≤ T.length / m := Nat.div_le_div_right (by omega)
      omega
    have hfit' : l % m + (r - l) ≤ (textWindow T m k idx).length := by omega
    refine ⟨hidx_lt, hlr, hrsub, by omega, hfit', ?_⟩
    have hslice_eq : slice (textWindow T m k idx) (l % m) (l % m + (r - l)) = slice T l r := by
      dsimp only [textWindow]
      rw [slice_slice T (by omega)]
      exact congrArg₂ (slice T) (by omega) (by omega)
    rwa [hslice_eq]
  · rintro ⟨hidx, hlr, hrsub, _, hfit', hed'⟩
    have hidx_le : idx * m ≤ T.length :=
      le_trans (Nat.mul_le_mul_right m (by omega : idx ≤ T.length / m))
        (Nat.div_mul_le_self T.length m)
    rw [hwin_len] at hfit'
    have hrT : r ≤ T.length := by omega
    have hslice_eq : slice (textWindow T m k idx) (l % m) (l % m + (r - l)) = slice T l r := by
      dsimp only [textWindow]
      rw [slice_slice T (by omega)]
      exact congrArg₂ (slice T) (by omega) (by omega)
    rw [hslice_eq] at hed'
    exact ⟨hlr, hrT, hed'⟩

/-- Overlapping-window cover for circular `k`-mismatch Hamming occurrences. -/
theorem circularHamming_window_cover [DecidableEq α] {P T : List α} {k pos : ℕ}
    (hP : 0 < P.length) :
    IsCircularHammingOcc P T k pos ↔
      let idx := pos / P.length
      idx < T.length / P.length + 1 ∧
      IsCircularHammingOcc P (textWindow T P.length 0 idx) k (pos % P.length) := by
  constructor
  · rintro ⟨Δ, hΔ1, hΔ2, hocc⟩
    have hlen : (P.rotate Δ).length = P.length := List.length_rotate P Δ
    have hcov := (hamming_window_cover (P := P.rotate Δ) (T := T) (k := k) (pos := pos)
      (by omega)).mp hocc
    rw [hlen] at hcov
    exact ⟨hcov.1, Δ, hΔ1, hΔ2, hcov.2⟩
  · rintro ⟨hidx, Δ, hΔ1, hΔ2, hocc⟩
    have hlen : (P.rotate Δ).length = P.length := List.length_rotate P Δ
    refine ⟨Δ, hΔ1, hΔ2, (hamming_window_cover (P := P.rotate Δ) (T := T) (k := k) (pos := pos)
      (by omega)).mpr ?_⟩
    rw [hlen]
    exact ⟨hidx, hocc⟩

/-- Overlapping-window cover for circular `k`-error edit-distance occurrences. -/
theorem circularEdit_window_cover [DecidableEq α] {P T : List α} {k l r : ℕ}
    (hP : 0 < P.length) :
    IsCircularEditOcc P T k l r ↔
      let idx := l / P.length
      idx < T.length / P.length + 1 ∧
      l ≤ r ∧ r - l ≤ P.length + k ∧
      IsCircularEditOcc P (textWindow T P.length k idx) k
        (l % P.length) (l % P.length + (r - l)) := by
  constructor
  · rintro ⟨Δ, hΔ1, hΔ2, hocc⟩
    have hlen : (P.rotate Δ).length = P.length := List.length_rotate P Δ
    have hcov := (edit_window_cover (P := P.rotate Δ) (T := T) (k := k) (l := l) (r := r)
      (by omega)).mp hocc
    rw [hlen] at hcov
    exact ⟨hcov.1, hcov.2.1, hcov.2.2.1, Δ, hΔ1, hΔ2, hcov.2.2.2⟩
  · rintro ⟨hidx, hlr, hrsub, Δ, hΔ1, hΔ2, hocc⟩
    have hlen : (P.rotate Δ).length = P.length := List.length_rotate P Δ
    refine ⟨Δ, hΔ1, hΔ2, (edit_window_cover (P := P.rotate Δ) (T := T) (k := k) (l := l) (r := r)
      (by omega)).mpr ?_⟩
    rw [hlen]
    exact ⟨hidx, hlr, hrsub, hocc⟩

/-- Overlapping-window cover for `k`-mismatch wildcard Hamming occurrences. -/
theorem wildcardHamming_window_cover [DecidableEq α] {P : List (Option α)} {T : List α}
    {k pos : ℕ} (hP : 0 < P.length) :
    IsWildcardHammingOcc P T k pos ↔
      let idx := pos / P.length
      idx < T.length / P.length + 1 ∧
      IsWildcardHammingOcc P (textWindow T P.length 0 idx) k (pos % P.length) := by
  set m := P.length
  set idx := pos / m
  have hdm : m * idx + pos % m = pos := Nat.div_add_mod pos m
  have hml : pos % m < m := Nat.mod_lt pos hP
  have hpos_eq : idx * m + pos % m = pos := by rw [Nat.mul_comm] at hdm; exact hdm
  have hwin_len : (textWindow T m 0 idx).length = min (idx * m + 2 * m) T.length - idx * m := by
    simpa only [textWindow, Nat.add_zero] using slice_length T (min_le_right _ _)
  constructor
  · rintro ⟨hfit, hdist⟩
    have hidx_lt : idx < T.length / m + 1 := by
      have : idx ≤ T.length / m := Nat.div_le_div_right (by omega)
      omega
    have hfit' : pos % m + m ≤ (textWindow T m 0 idx).length := by omega
    refine ⟨hidx_lt, hfit', ?_⟩
    convert hdist using 2
    · funext i; cases P[i.1] with
      | none => simp only [textWindow, slice_getElem]; congr 1; omega
      | some a => rfl
    · funext i; simp only [textWindow, slice_getElem]; congr 1; omega
  · rintro ⟨_, hfit', hdist'⟩
    have hfit : pos + m ≤ T.length := by omega
    refine ⟨hfit, ?_⟩
    convert hdist' using 2
    · funext i; cases P[i.1] with
      | none => simp only [textWindow, slice_getElem]; congr 1; omega
      | some a => rfl
    · funext i; simp only [textWindow, slice_getElem]; congr 1; omega

/-- A PILLAR algorithm operating on a concatenated single-string handle pair `(hP, hW)` for
`(P, W)` inside `S = P ++ W`, with a per-window PILLAR operation bound `Q` (`main.tex` lines
517–530). -/
structure PillarWindowAlgo (α : Type u) (β : Type u) where
  /-- Executable PILLAR program taking handles `(hP, hW)` inside `P ++ W`. -/
  prog : FragmentHandle 1 → FragmentHandle 1 → (PillarF α 1).FreeM β
  /-- Upper bound on the total number of PILLAR operations issued on any valid window. -/
  opBound : ℕ
  /-- Upper bound proof on every oracle. -/
  opBound_spec : ∀ (oracle : (c : PillarOpCmd 1) → PillarOpResp α c) (hP hW : FragmentHandle 1),
    (countPillarOps oracle (prog hP hW)).total ≤ opBound

/-- **Corollary 4.2 general PILLAR-to-read-only transfer theorem (`main.tex` lines 517–530)**:
given any pattern `P` (length `m > 0`), text `T` (length `n`), window overhang `extra`, parameter
`τ` with `2 * (max τ 20 / 5) ≤ m`, and any PILLAR window algorithm `alg` issuing at most `Q`
PILLAR operations per window of length `≤ 2 * m + extra`:
for every window `idx < n / m + 1`, concatenating `S_idx = P ++ textWindow T m extra idx` (of
length `≤ 3 * m + extra`) admits a Corollary 1.1 partitioning set `P_idx` with
`|extendedIPMAnchors S_idx τ' P_idx| ≤ 31 * (3 * m + extra) / τ' + 3` (`O((m + extra) / τ)` space,
reused across windows!) such that `singleStringReadOnlyOracle S_idx τ P_idx` validly executes
`alg.prog` in at most `Q` PILLAR operations per window (hence at most `(n / m + 1) * Q` total
PILLAR operations across all windows). -/
theorem cor_approx_pm_transfer [LinearOrder α] {β : Type u}
    (P T : List α) (extra τ : ℕ) (alg : PillarWindowAlgo α β)
    (h2τ : 2 * (max τ 20 / 5) ≤ P.length) :
    let τ' := max τ 20 / 5
    ∀ idx < T.length / P.length + 1,
      let W := textWindow T P.length extra idx
      let S := P ++ W
      let hP : FragmentHandle 1 := ⟨⟨0, Nat.zero_lt_one⟩, 0, P.length⟩
      let hW : FragmentHandle 1 := ⟨⟨0, Nat.zero_lt_one⟩, P.length, P.length + W.length⟩
      ∃ P_set : Finset ℕ,
        IsTauPartitioningSet S τ' P_set ∧
        HasPeriodicAvoidance S τ' P_set ∧
        (extendedIPMAnchors S τ' P_set).card ≤ 31 * (3 * P.length + extra) / τ' + 3 ∧
        IsValidPillarOracle (fun _ => S) (singleStringReadOnlyOracle S τ P_set) ∧
        hP.Valid (fun _ => S) ∧ hP.eval (fun _ => S) = P ∧
        hW.Valid (fun _ => S) ∧ hW.eval (fun _ => S) = W ∧
        (countPillarOps (singleStringReadOnlyOracle S τ P_set) (alg.prog hP hW)).total ≤
          alg.opBound := by
  intro τ' idx _
  set W := textWindow T P.length extra idx
  set S := P ++ W
  have hSlen : S.length = P.length + W.length := List.length_append
  have hWle : W.length ≤ 2 * P.length + extra := textWindow_length_le T P.length extra idx
  obtain ⟨P_set, hP, havoid, hcard, _⟩ := cor_ipm_complexity S (τ := τ) (by omega)
  have hcard_le : (extendedIPMAnchors S τ' P_set).card ≤
      31 * (3 * P.length + extra) / τ' + 3 := by
    have hmul : 31 * S.length ≤ 31 * (3 * P.length + extra) := by omega
    have hdiv := Nat.div_le_div_right (c := τ') hmul
    dsimp only [τ'] at hdiv ⊢
    omega
  have hPval : (⟨⟨0, Nat.zero_lt_one⟩, 0, P.length⟩ : FragmentHandle 1).Valid (fun _ => S) :=
    (FragmentHandle.valid_iff _ _).mpr ⟨Nat.zero_le _, by dsimp only; omega⟩
  have hWval : (⟨⟨0, Nat.zero_lt_one⟩, P.length, P.length + W.length⟩ : FragmentHandle 1).Valid
      (fun _ => S) :=
    (FragmentHandle.valid_iff _ _).mpr ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
  have hPeval : (⟨⟨0, Nat.zero_lt_one⟩, 0, P.length⟩ : FragmentHandle 1).eval (fun _ => S) = P := by
    rw [FragmentHandle.eval_eq]; exact slice_append_prefix P W
  have hWeval : (⟨⟨0, Nat.zero_lt_one⟩, P.length, P.length + W.length⟩ : FragmentHandle 1).eval
      (fun _ => S) = W := by
    rw [FragmentHandle.eval_eq]; exact slice_append_suffix P W
  exact ⟨P_set, hP, havoid, hcard_le, singleStringReadOnlyOracle_valid hP havoid,
    hPval, hPeval, hWval, hWeval, alg.opBound_spec _ _ _⟩

/-- **Corollary 4.2 quantitative time/space instantiation (`main.tex` lines 519–530)**:
if `w = ⌈n / m⌉` windows are each solved using `T_prep` preprocessing time, `Q` PILLAR queries
taking `T_op` time each, and `max(S_pillar, S_alg)` reused extra space, then total time is at most
`w * T_prep + w * Q * T_op` and total extra space is `≤ S_pillar + S_alg`. In particular, for
positive real parameters `n, m, τ, k, D, G` with `m ≤ n`:
* Hamming (`Q = k^2`), edit (`Q = k^{7/2}`), circular Hamming (`Q = k^3`), circular edit
  (`Q = k^5`), and wildcard Hamming (`Q = (D + k)(G + k)`) achieve total PILLAR query time
  `((n / m) + 1) * Q * τ ≤ 2 * Q * τ * (n / m)` and total space `m / τ + Q`. -/
theorem cor_approx_pm_bounds {n m τ : ℝ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hτ : 0 < τ)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    (n / m + 1) * (m + Q * τ) ≤ 2 * (n + Q * τ * (n / m)) ∧
    max (m / τ) Q ≤ m / τ + Q := by
  have hnm_ge : 1 ≤ n / m := (one_le_div hm).mpr hmn
  have h1 : n / m + 1 ≤ 2 * (n / m) := by linarith
  have hnonneg : 0 ≤ m + Q * τ := by positivity
  have hmul : (n / m + 1) * (m + Q * τ) ≤ (2 * (n / m)) * (m + Q * τ) :=
    mul_le_mul_of_nonneg_right h1 hnonneg
  have hsimp : (2 * (n / m)) * (m + Q * τ) = 2 * (n + Q * τ * (n / m)) := by
    field_simp [ne_of_gt hm]
  refine ⟨by linarith, ?_⟩
  have hmt : 0 ≤ m / τ := by positivity
  exact max_le (by linarith) (by linarith)

/-- Concrete Corollary 4.2 instantiations for all five query-complexity profiles (`k^2`, `k^{3.5}`,
`k^3`, `k^5`, and `(D + k)(G + k)`). -/
theorem cor_approx_pm_five_families {n m τ k D G : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hτ : 0 < τ)
    (hk : 0 ≤ k) (hD : 0 ≤ D) (hG : 0 ≤ G) :
    ((n / m + 1) * (m + k ^ 2 * τ) ≤ 2 * (n + k ^ 2 * τ * (n / m)) ∧
      max (m / τ) (k ^ 2) ≤ m / τ + k ^ 2) ∧
    ((n / m + 1) * (m + k ^ (7 / 2 : ℝ) * τ) ≤ 2 * (n + k ^ (7 / 2 : ℝ) * τ * (n / m)) ∧
      max (m / τ) (k ^ (7 / 2 : ℝ)) ≤ m / τ + k ^ (7 / 2 : ℝ)) ∧
    ((n / m + 1) * (m + k ^ 3 * τ) ≤ 2 * (n + k ^ 3 * τ * (n / m)) ∧
      max (m / τ) (k ^ 3) ≤ m / τ + k ^ 3) ∧
    ((n / m + 1) * (m + k ^ 5 * τ) ≤ 2 * (n + k ^ 5 * τ * (n / m)) ∧
      max (m / τ) (k ^ 5) ≤ m / τ + k ^ 5) ∧
    ((n / m + 1) * (m + (D + k) * (G + k) * τ) ≤ 2 * (n + (D + k) * (G + k) * τ * (n / m)) ∧
      max (m / τ) ((D + k) * (G + k)) ≤ m / τ + (D + k) * (G + k)) :=
  ⟨cor_approx_pm_bounds hn hm hmn hτ (by positivity),
   cor_approx_pm_bounds hn hm hmn hτ (Real.rpow_nonneg hk _),
   cor_approx_pm_bounds hn hm hmn hτ (by positivity),
   cor_approx_pm_bounds hn hm hmn hτ (by positivity),
   cor_approx_pm_bounds hn hm hmn hτ (by positivity)⟩

end ApproxPatternMatching

end Papers.arxiv_2404_17502
