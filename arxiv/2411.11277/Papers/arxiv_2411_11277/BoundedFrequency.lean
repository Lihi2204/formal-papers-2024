module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.Subsampling
public import Papers.arxiv_2411_11277.MPCCombinators
public import Papers.arxiv_2411_11277.MainPipeline
public import Papers.arxiv_2411_11277.MainTheorem
import Cslib.Probability.PMF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Frequency Massively Parallel Maximum Coverage (`arxiv-2411.11277`)

This module formalizes the bounded-frequency reduction (`main.tex:127, 298-301`), lifting the
`k = Ω(m)` assumption whenever every element appears in at most `f` sets.

## Main definitions

* `fastSelectTopOnSubsetSteps`, `fastSelectTopOnSubsetBandwidth`: constructive `(3 + Nat.clog 2 r)`-
  round MPC stage identifying the `r` largest sets and distributing their indicator mask exclusively
  within those `r` machines (zero `log m` round dependence).
* `boundedFreqProtocol`, `boundedFreqRounds`, `boundedFreqBandwidth`: constructive bounded-frequency
  MPC protocol embedding `mainProtocol` on the `r = min m (k + ⌈3 k f / ε⌉)` largest sets.

## Main results

* `fastSelectTopOnSubsetSteps_spec`: exact deterministic execution and `Õ(n)` strict bandwidth for
  top-`r` selection on the active subset.
* `thm_bounded_frequency`: `(1 - e⁻¹ - ε)`-approximation with probability `≥ 1 - r^(-d)` in
  `O((f³ / ε⁶) · log r · (log r + log(f / ε) + log d))` rounds (independent of `m` and `n`).
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Bounded-Frequency MPC Protocol (`main.tex:127, 298-301`) -/

/-- Unique-match characterization of `(List.finRange m).find?`. -/
private theorem find?_finRange_unique {m : ℕ} (P : Fin m → Bool) (u₀ : Fin m)
    (hu₀ : P u₀ = true) (huniq : ∀ u, P u = true → u = u₀) :
    (List.finRange m).find? P = some u₀ := by
  cases h : (List.finRange m).find? P with
  | none =>
    have := List.find?_eq_none.mp h u₀ (List.mem_finRange u₀)
    simp [hu₀] at this
  | some u =>
    exact congrArg some (huniq u (List.find?_some h))

/-- `PMF.bind` depends on its continuation only on the base support. -/
private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- Congruence for `(s.orderIsoOfFin hs i).val` under set equality. -/
private theorem orderIsoOfFin_val_congr {m r : ℕ} {s t : Finset (Fin m)} (hst : s = t)
    (hs : s.card = r) (ht : t.card = r) (i : Fin r) :
    ((s.orderIsoOfFin hs) i).val = ((t.orderIsoOfFin ht) i).val := by
  subst hst; rfl

/-- Congruence for `(s.orderIsoOfFin hs).symm` under set equality. -/
private theorem orderIsoOfFin_symm_congr {m r : ℕ} {s t : Finset (Fin m)} (hst : s = t)
    (hs : s.card = r) (ht : t.card = r) {u : Fin m} (hu : u ∈ s) (hu' : u ∈ t) :
    (s.orderIsoOfFin hs).symm ⟨u, hu⟩ = (t.orderIsoOfFin ht).symm ⟨u, hu'⟩ := by
  subst hst; rfl

/-- Extract the deterministic next-memory vector from a single-round `runSteps` equality. -/
private theorem nextMem_det_eq {m : ℕ} (send : Fin m → List Bool → Fin m → List Bool)
    (upd : Fin m → List Bool → (Fin m → List Bool) → List Bool)
    (mem mem' : Fin m → List Bool)
    (h : runSteps [MPCRound.det send upd] mem = PMF.pure mem') (c : Fin m → PUnit) :
    (MPCRound.det send upd).nextMem mem c = mem' := by
  rw [runSteps_cons, MPCRound.step_det, PMF.pure_bind, runSteps_nil] at h
  change (fun v ↦ upd v (mem v) (fun u ↦ send u (mem u) v)) = mem'
  by_contra hne
  have h1 := congrArg (fun p ↦ p mem') h
  simp [PMF.pure_apply, Ne.symm hne] at h1

/-- Constructive `(3 + Nat.clog 2 r)`-round MPC stage (independent of `m`!) that identifies the
`r` largest sets `top = topKIndices (fun j ↦ (S j).card) r` and distributes `encodeFinset top` to
all machines in `top`, leaving every machine `u` with
`(if u ∈ top then encodeFinset top else encodeFinset ∅) ++ encodeFinset (S u)` (`main.tex:298`). -/
noncomputable def fastSelectTopOnSubsetSteps (n m r : ℕ) : List (MPCRound m) :=
  let wSize := Nat.clog 2 (n + 1) + 1
  -- Round 1: every machine sends its set size (`wSize` bits) directly to machine 0
  let rGather : MPCRound m :=
    MPCRound.det
      (fun _ mem v ↦ if v.val = 0 then encodeNat wSize (decodeFinset n mem).card else [])
      (fun v mem inbox ↦
        if v.val = 0 then
          let sizes : Fin m → ℕ := fun u ↦ decodeNat (inbox u)
          mem ++ encodeFinset (topKIndices sizes r)
        else mem)
  -- Round 2: machine 0 seeds root = (e 0).val with `encodeFinset top`
  let rSeed : MPCRound m :=
    MPCRound.det
      (fun u mem v ↦
        if u.val = 0 then
          let top := decodeFinset m (mem.drop n)
          if htop : top.card = r then
            if hr : 0 < r then
              if v = (top.orderIsoOfFin htop ⟨0, hr⟩).val then mem.drop n else []
            else []
          else []
        else [])
      (fun _ mem inbox ↦
        if hm : 0 < m then
          let msg := inbox ⟨0, hm⟩
          if msg.length = m then mem.take n ++ [true] ++ msg else mem.take n ++ [false]
        else mem)
  -- Rounds 3 .. 2 + Nat.clog 2 r: binary doubling broadcast strictly within `top`
  let rBcastStep : ℕ → MPCRound m := fun t ↦
    MPCRound.det
      (fun u mem v ↦
        if (mem.drop n).headD false = true then
          let topBits := mem.drop (n + 1)
          let top := decodeFinset m topBits
          if htop : top.card = r then
            if hu : u ∈ top then
              let e := top.orderIsoOfFin htop
              let i := (e.symm ⟨u, hu⟩).val
              if hnext : i < 2 ^ t ∧ i + 2 ^ t < r then
                if v = (e ⟨i + 2 ^ t, hnext.2⟩).val then topBits else []
              else []
            else []
          else []
        else [])
      (fun _ mem inbox ↦
        if (mem.drop n).headD false = true then mem
        else
          match (List.finRange m).find? (fun u ↦ decide ((inbox u).length = m)) with
          | some u => mem.take n ++ [true] ++ inbox u
          | none => mem)
  let rBcast : List (MPCRound m) := (List.range (Nat.clog 2 r)).map rBcastStep
  -- Final local format round: put tag (`encodeFinset top` or `encodeFinset ∅`) before `S u`
  let rFormat := localComputeRound m fun _ mem ↦
    if (mem.drop n).headD false = true then mem.drop (n + 1) ++ mem.take n
    else encodeFinset (∅ : Finset (Fin m)) ++ mem.take n
  [rGather, rSeed] ++ rBcast ++ [rFormat]

/-- Exact round count of `fastSelectTopOnSubsetSteps`: `3 + Nat.clog 2 r` (zero `log m`). -/
@[simp] theorem length_fastSelectTopOnSubsetSteps (n m r : ℕ) :
    (fastSelectTopOnSubsetSteps n m r).length = 3 + Nat.clog 2 r := by
  simp only [fastSelectTopOnSubsetSteps, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

/-- Strict symmetric bandwidth bound for `fastSelectTopOnSubsetSteps`:
`max (n + m + 1) (m * (Nat.clog 2 (n + 1) + 1))` (`Õ(n)` when `m ≤ n`). -/
@[expose] def fastSelectTopOnSubsetBandwidth (n m : ℕ) : ℕ :=
  max (n + m + 1) (m * (Nat.clog 2 (n + 1) + 1))

/-- Exact deterministic execution and strict bandwidth specification for
`fastSelectTopOnSubsetSteps`. -/
theorem fastSelectTopOnSubsetSteps_spec {n m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m)
    (S : Fin m → Finset (Fin n)) :
    let top := topKIndices (fun j ↦ (S j).card) r
    let tagOf : Fin m → List Bool := fun u ↦
      if u ∈ top then encodeFinset top else encodeFinset (∅ : Finset (Fin m))
    runSteps (fastSelectTopOnSubsetSteps n m r) (fun u ↦ encodeFinset (S u)) =
      PMF.pure (fun u ↦ tagOf u ++ encodeFinset (S u)) ∧
    WithinStrictBandwidth (fastSelectTopOnSubsetBandwidth n m)
      (fastSelectTopOnSubsetSteps n m r) (fun u ↦ encodeFinset (S u)) := by
  intro top tagOf
  let B := fastSelectTopOnSubsetBandwidth n m
  let wSize := Nat.clog 2 (n + 1) + 1
  have htop_card : top.card = r := by rw [card_topKIndices, Nat.min_eq_left hrm]
  let e := top.orderIsoOfFin htop_card
  have hwSize_gt : ∀ u : Fin m, (S u).card < 2 ^ wSize := fun u ↦ by
    have h1 : (S u).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have h2 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h3 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ wSize :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hB_nm1 : n + m + 1 ≤ B := le_max_left _ _
  have hB_mw : m * wSize ≤ B := le_max_right _ _
  have hwSize_le_B : wSize ≤ B :=
    le_trans (by simpa using Nat.mul_le_mul_right wSize (show 1 ≤ m by omega)) hB_mw
  let rGatherSend : Fin m → List Bool → Fin m → List Bool :=
    fun _ mem v ↦ if v.val = 0 then encodeNat wSize (decodeFinset n mem).card else []
  let rGather : MPCRound m :=
    MPCRound.det rGatherSend
      (fun v mem inbox ↦
        if v.val = 0 then
          let sizes : Fin m → ℕ := fun u ↦ decodeNat (inbox u)
          mem ++ encodeFinset (topKIndices sizes r)
        else mem)
  have hrGather_send : ∀ u mem c v, rGather.send u mem c v = rGatherSend u mem v :=
    MPCRound.det_send_eq rfl
  let rSeedSend : Fin m → List Bool → Fin m → List Bool :=
    fun u mem v ↦
      if u.val = 0 then
        let top' := decodeFinset m (mem.drop n)
        if htop : top'.card = r then
          if hr' : 0 < r then
            if v = (top'.orderIsoOfFin htop ⟨0, hr'⟩).val then mem.drop n else []
          else []
        else []
      else []
  let rSeedUpd : Fin m → List Bool → (Fin m → List Bool) → List Bool :=
    fun _ mem inbox ↦
      if hm' : 0 < m then
        let msg := inbox ⟨0, hm'⟩
        if msg.length = m then mem.take n ++ [true] ++ msg else mem.take n ++ [false]
      else mem
  let rSeed : MPCRound m := MPCRound.det rSeedSend rSeedUpd
  have hrSeed_send : ∀ u mem c v, rSeed.send u mem c v = rSeedSend u mem v :=
    MPCRound.det_send_eq rfl
  have hrSeed_upd : ∀ v mem c inbox, rSeed.update v mem c inbox = rSeedUpd v mem inbox :=
    MPCRound.det_update_eq rfl
  let rBcastSend : ℕ → Fin m → List Bool → Fin m → List Bool := fun t u mem v ↦
    if (mem.drop n).headD false = true then
      let topBits := mem.drop (n + 1)
      let top' := decodeFinset m topBits
      if htop : top'.card = r then
        if hu : u ∈ top' then
          let e' := top'.orderIsoOfFin htop
          let i := (e'.symm ⟨u, hu⟩).val
          if hnext : i < 2 ^ t ∧ i + 2 ^ t < r then
            if v = (e' ⟨i + 2 ^ t, hnext.2⟩).val then topBits else []
          else []
        else []
      else []
    else []
  let rBcastUpd : Fin m → List Bool → (Fin m → List Bool) → List Bool :=
    fun _ mem inbox ↦
      if (mem.drop n).headD false = true then mem
      else
        match (List.finRange m).find? (fun u ↦ decide ((inbox u).length = m)) with
        | some u => mem.take n ++ [true] ++ inbox u
        | none => mem
  let rBcastStep : ℕ → MPCRound m := fun t ↦ MPCRound.det (rBcastSend t) rBcastUpd
  have hrBcast_send : ∀ t u mem c v, (rBcastStep t).send u mem c v = rBcastSend t u mem v :=
    fun t ↦ MPCRound.det_send_eq rfl
  have hrBcast_upd : ∀ t v mem c inbox, (rBcastStep t).update v mem c inbox =
    rBcastUpd v mem inbox :=
    fun t ↦ MPCRound.det_update_eq rfl
  let rFormat := localComputeRound m fun _ mem ↦
    if (mem.drop n).headD false = true then mem.drop (n + 1) ++ mem.take n
    else encodeFinset (∅ : Finset (Fin m)) ++ mem.take n
  let mem0 : Fin m → List Bool := fun u ↦ encodeFinset (S u)
  let mem1 : Fin m → List Bool := fun v ↦
    if v.val = 0 then encodeFinset (S v) ++ encodeFinset top else encodeFinset (S v)
  let memT : ℕ → Fin m → List Bool := fun t v ↦
    if hv : v ∈ top then
      if (e.symm ⟨v, hv⟩).val < 2 ^ t then encodeFinset (S v) ++ [true] ++ encodeFinset top
      else encodeFinset (S v) ++ [false]
    else encodeFinset (S v) ++ [false]
  -- Step 1: rGather
  have hrun1 : runSteps [rGather] mem0 = PMF.pure mem1 := by
    rw [runSteps_cons, MPCRound.step_det, PMF.pure_bind, runSteps_nil]
    congr 1; funext v
    dsimp only [mem0, mem1]
    split_ifs with hv
    · refine congrArg (encodeFinset (S v) ++ ·) (congrArg encodeFinset ?_)
      exact congrArg (fun fn ↦ topKIndices fn r) (funext fun u ↦ by
        simp only [rGatherSend, hv, ↓reduceIte, decodeFinset_encodeFinset,
          decodeNat_encodeNat (hwSize_gt u)])
    · rfl
  have hbw1 : WithinStrictBandwidth B [rGather] mem0 := by
    refine ⟨fun u ↦ by simp only [mem0, length_encodeFinset]; omega, fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro u
      let z : Fin m := ⟨0, hm⟩
      have hsum : ∑ v : Fin m, (rGather.send u (mem0 u) (c u) v).length = wSize := by
        rw [Finset.sum_eq_single z]
        · simp [hrGather_send, rGatherSend, z]
        · intro v _ hne
          have hv : v.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hrGather_send, rGatherSend, hv]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hsum]; exact hwSize_le_B
    · intro v
      by_cases hv : v.val = 0
      · have hsum : ∑ u : Fin m, (rGather.send u (mem0 u) (c u) v).length = m * wSize := by
          calc
            ∑ u : Fin m, (rGather.send u (mem0 u) (c u) v).length
                = ∑ _u : Fin m, wSize := Finset.sum_congr rfl fun u _ ↦ by
                    simp [hrGather_send, rGatherSend, hv]
            _ = m * wSize := by simp
        rw [hsum]; exact hB_mw
      · have hsum : ∑ u : Fin m, (rGather.send u (mem0 u) (c u) v).length = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by simp [hrGather_send, rGatherSend, hv]
        rw [hsum]; omega
    · intro v
      rw [congrFun (nextMem_det_eq _ _ mem0 mem1 hrun1 c) v]
      dsimp only [mem1]
      split_ifs <;> simp only [List.length_append, length_encodeFinset] <;> omega
  -- Step 2: rSeed
  let root : Fin m := (e ⟨0, hr⟩).val
  have hseed_send : ∀ (u v : Fin m),
      (if u.val = 0 then
        let top' := decodeFinset m ((mem1 u).drop n)
        if htop : top'.card = r then
          if hr' : 0 < r then
            if v = (top'.orderIsoOfFin htop ⟨0, hr'⟩).val then (mem1 u).drop n else []
          else []
        else []
      else []) = if u.val = 0 ∧ v = root then encodeFinset top else [] := by
    intro u v
    by_cases hu : u.val = 0
    · have hmem_eq : mem1 u = encodeFinset (S u) ++ encodeFinset top := by simp [mem1, hu]
      rw [hmem_eq]
      simp only [hu, true_and, ↓reduceIte]
      have hdrop_eq : (encodeFinset (S u) ++ encodeFinset top).drop n = encodeFinset top :=
        List.drop_left' (length_encodeFinset (S u))
      have htop_eq : decodeFinset m ((encodeFinset (S u) ++ encodeFinset top).drop n) = top := by
        rw [hdrop_eq, decodeFinset_encodeFinset]
      have hcard' :
          (decodeFinset m ((encodeFinset (S u) ++ encodeFinset top).drop n)).card = r := by
        rw [htop_eq]; exact htop_card
      simp only [hcard', hr, ↓reduceDIte]
      rw [orderIsoOfFin_val_congr htop_eq hcard' htop_card ⟨0, hr⟩, hdrop_eq]
    · simp [hu]
  have hrun2 : runSteps [rSeed] mem1 = PMF.pure (memT 0) := by
    rw [runSteps_cons, MPCRound.step_det, PMF.pure_bind, runSteps_nil]
    congr 1; funext v
    dsimp only [rSeedUpd, rSeedSend]
    simp only [hm, ↓reduceDIte]
    have hsend0 := hseed_send ⟨0, hm⟩ v
    simp only [true_and] at hsend0
    rw [hsend0]
    have htake : (mem1 v).take n = encodeFinset (S v) := by
      dsimp only [mem1]
      split_ifs
      · exact List.take_left' (length_encodeFinset (S v))
      · exact List.take_of_length_le (length_encodeFinset (S v)).le
    rw [htake]
    by_cases hvr : v = root
    · subst hvr
      have hroot_mem : root ∈ top := (e ⟨0, hr⟩).property
      have hsym : e.symm ⟨root, hroot_mem⟩ = ⟨0, hr⟩ := by
        apply e.injective; exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply _))
      simp [memT, hroot_mem, hsym]
    · have hne0 : (0 : ℕ) ≠ m := hm.ne
      simp only [hvr, ↓reduceIte, List.length_nil, hne0]
      dsimp only [memT]
      by_cases hv : v ∈ top
      · simp only [hv, ↓reduceDIte]
        have hnot : ¬ (e.symm ⟨v, hv⟩).val < 2 ^ 0 := by
          intro hlt
          have hval : (e.symm ⟨v, hv⟩).val = 0 := by simp at hlt; omega
          have hzero : e.symm ⟨v, hv⟩ = ⟨0, hr⟩ := Fin.ext hval
          have : v = root := by
            have := congrArg (fun x ↦ (e x).val) hzero
            simpa [root] using this
          exact hvr this
        simp only [hnot, ↓reduceIte]
      · simp [hv]
  have hbw2 : WithinStrictBandwidth B [rSeed] mem1 := by
    refine ⟨fun u ↦ by
        dsimp only [mem1]; split_ifs <;> simp only [List.length_append, length_encodeFinset] <;>
          omega,
      fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro u
      by_cases hu : u.val = 0
      · have hsum : ∑ v : Fin m, (rSeed.send u (mem1 u) (c u) v).length = m := by
          rw [Finset.sum_eq_single root]
          · rw [hrSeed_send]; dsimp only [rSeedSend]; rw [hseed_send]; simp [hu]
          · intro v _ hne; rw [hrSeed_send]; dsimp only [rSeedSend]; rw [hseed_send]; simp [hu, hne]
          · intro h; exact absurd (Finset.mem_univ root) h
        rw [hsum]; omega
      · have hsum : ∑ v : Fin m, (rSeed.send u (mem1 u) (c u) v).length = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            rw [hrSeed_send]; dsimp only [rSeedSend]; rw [hseed_send]; simp [hu]
        rw [hsum]; omega
    · intro v
      by_cases hvr : v = root
      · let z : Fin m := ⟨0, hm⟩
        have hsum : ∑ u : Fin m, (rSeed.send u (mem1 u) (c u) v).length = m := by
          rw [Finset.sum_eq_single z]
          · rw [hrSeed_send]; dsimp only [rSeedSend]; rw [hseed_send]; simp [z, hvr]
          · intro u _ hne
            have hu : u.val ≠ 0 := fun h ↦ hne (Fin.ext h)
            rw [hrSeed_send]; dsimp only [rSeedSend]; rw [hseed_send]; simp [hu]
          · intro h; exact absurd (Finset.mem_univ z) h
        rw [hsum]; omega
      · have hsum : ∑ u : Fin m, (rSeed.send u (mem1 u) (c u) v).length = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            rw [hrSeed_send]; dsimp only [rSeedSend]; rw [hseed_send]; simp [hvr]
        rw [hsum]; omega
    · intro v
      rw [congrFun (nextMem_det_eq _ _ mem1 (memT 0) hrun2 c) v]
      dsimp only [memT]
      split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil,
        length_encodeFinset] <;> omega
  -- Step 3: induction over `t` rounds of `rBcastStep`
  have hbcast_ind : ∀ k : ℕ,
      runSteps ((List.range k).map rBcastStep) (memT 0) = PMF.pure (memT k) ∧
      WithinStrictBandwidth B ((List.range k).map rBcastStep) (memT 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [runSteps_nil], fun v ↦ ?_⟩
      dsimp only [memT]
      split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil,
        length_encodeFinset] <;> omega
    | succ t ih =>
      obtain ⟨ih_run, ih_bw⟩ := ih
      have hstep_send : ∀ (u v : Fin m) (cu : (rBcastStep t).Coin u),
          (rBcastStep t).send u (memT t u) cu v =
            if hu : u ∈ top then
              if hnext : (e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r then
                if v = (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).val then encodeFinset top
                else []
              else []
            else [] := by
        intro u v _
        by_cases hu : u ∈ top
        · simp only [hu, ↓reduceDIte]
          by_cases hlt : (e.symm ⟨u, hu⟩).val < 2 ^ t
          · have hmem_eq : memT t u = encodeFinset (S u) ++ [true] ++ encodeFinset top := by
              simp [memT, hu, hlt]
            rw [hmem_eq, hrBcast_send]
            dsimp only [rBcastSend]
            have hdrop_n : ((encodeFinset (S u) ++ [true] ++ encodeFinset top).drop n).headD false
                = true := by
              rw [List.append_assoc, List.drop_left' (length_encodeFinset (S u))]; rfl
            have hdrop_n1 : (encodeFinset (S u) ++ [true] ++ encodeFinset top).drop (n + 1) =
                encodeFinset top :=
              List.drop_left' (by simp [length_encodeFinset])
            rw [hdrop_n]; simp only [↓reduceIte]
            generalize htb : (encodeFinset (S u) ++ [true] ++ encodeFinset top).drop (n + 1) = tb
            rw [hdrop_n1] at htb; subst htb
            have htop_eq : decodeFinset m (encodeFinset top) = top := decodeFinset_encodeFinset top
            have hcard' : (decodeFinset m (encodeFinset top)).card = r := by
              rw [htop_eq]; exact htop_card
            have hu' : u ∈ decodeFinset m (encodeFinset top) := by
              rw [htop_eq]; exact hu
            have hsym_eq : (decodeFinset m (encodeFinset top) |>.orderIsoOfFin hcard').symm ⟨u, hu'⟩
                = e.symm ⟨u, hu⟩ :=
              orderIsoOfFin_symm_congr htop_eq hcard' htop_card hu' hu
            simp only [hcard', hu', ↓reduceDIte]
            have hval_sym : ((decodeFinset m (encodeFinset top) |>.orderIsoOfFin hcard').symm
                ⟨u, hu'⟩).val = (e.symm ⟨u, hu⟩).val := congrArg Fin.val hsym_eq
            by_cases hadd : (e.symm ⟨u, hu⟩).val + 2 ^ t < r
            · have hboth : (e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r :=
                ⟨hlt, hadd⟩
              have hboth' : ((decodeFinset m (encodeFinset top) |>.orderIsoOfFin hcard').symm
                  ⟨u, hu'⟩).val < 2 ^ t ∧
                  ((decodeFinset m (encodeFinset top) |>.orderIsoOfFin hcard').symm
                    ⟨u, hu'⟩).val + 2 ^ t < r := by rw [hval_sym]; exact hboth
              simp only [hboth', hboth, and_self, ↓reduceDIte]
              have hfin_eq : (⟨((decodeFinset m (encodeFinset top) |>.orderIsoOfFin hcard').symm
                  ⟨u, hu'⟩).val + 2 ^ t, hboth'.2⟩ : Fin r) =
                  ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hboth.2⟩ := Fin.ext (by dsimp only; rw [hval_sym])
              rw [hfin_eq, orderIsoOfFin_val_congr htop_eq hcard' htop_card]
            · have hnot : ¬((e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r) :=
                fun h ↦ hadd h.2
              have hnot' : ¬(((decodeFinset m (encodeFinset top) |>.orderIsoOfFin hcard').symm
                  ⟨u, hu'⟩).val < 2 ^ t ∧
                  ((decodeFinset m (encodeFinset top) |>.orderIsoOfFin hcard').symm
                    ⟨u, hu'⟩).val + 2 ^ t < r) := by rw [hval_sym]; exact hnot
              simp only [hnot', hnot, ↓reduceDIte]
          · have hmem_eq : memT t u = encodeFinset (S u) ++ [false] := by simp [memT, hu, hlt]
            rw [hmem_eq, hrBcast_send]
            dsimp only [rBcastSend]
            have hnot : ¬((e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r) :=
              fun h ↦ hlt h.1
            simp only [List.drop_left' (length_encodeFinset (S u)), List.headD_cons,
              Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]
        · have hmem_eq : memT t u = encodeFinset (S u) ++ [false] := by simp [memT, hu]
          rw [hmem_eq, hrBcast_send]
          dsimp only [rBcastSend]
          simp only [hu, ↓reduceDIte, List.drop_left' (length_encodeFinset (S u)),
            List.headD_cons, Bool.false_eq_true, ↓reduceIte]
      have hone_run : runSteps [rBcastStep t] (memT t) = PMF.pure (memT (t + 1)) := by
        rw [runSteps_cons, MPCRound.step_det, PMF.pure_bind, runSteps_nil]
        congr 1; funext v
        have hstep_send' : ∀ u,
            (rBcastStep t).send u (memT t u) () v =
              if hu : u ∈ top then
                if hnext : (e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r then
                  if v = (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).val then encodeFinset top
                  else []
                else []
              else [] := fun u ↦ hstep_send u v ()
        change rBcastUpd v (memT t v) (fun u ↦ (rBcastStep t).send u (memT t u) () v)
          = memT (t + 1) v
        simp_rw [hstep_send']
        dsimp only [rBcastUpd, memT]
        by_cases hv : v ∈ top
        · simp only [hv, ↓reduceDIte]
          let j := (e.symm ⟨v, hv⟩).val
          have hj_lt_r : j < r := (e.symm ⟨v, hv⟩).isLt
          by_cases hlt1 : j < 2 ^ t
          · have hlt2 : j < 2 ^ (t + 1) := by rw [pow_succ]; omega
            have hdrop_n : ((encodeFinset (S v) ++ [true] ++ encodeFinset top).drop n).headD false
                = true := by
              rw [List.append_assoc, List.drop_left' (length_encodeFinset (S v))]
              rfl
            simp only [j] at hlt1 hlt2
            simp only [hlt1, hlt2, ↓reduceIte, hdrop_n]
          · simp only [j] at hlt1
            simp only [hlt1, ↓reduceIte, List.drop_left' (length_encodeFinset (S v)),
              List.headD_cons, Bool.false_eq_true]
            by_cases hlt2 : j < 2 ^ (t + 1)
            · simp only [j] at hlt2
              simp only [hlt2, ↓reduceIte]
              have hsrc_lt : j - 2 ^ t < r := by omega
              have hsrc_lt2t : j - 2 ^ t < 2 ^ t := by rw [pow_succ] at hlt2; omega
              let u₀ : Fin m := (e ⟨j - 2 ^ t, hsrc_lt⟩).val
              have hu₀_mem : u₀ ∈ top := (e ⟨j - 2 ^ t, hsrc_lt⟩).property
              have hsym_u₀ : e.symm ⟨u₀, hu₀_mem⟩ = ⟨j - 2 ^ t, hsrc_lt⟩ := by
                apply e.injective
                exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply _))
              have hsrc_add : (e.symm ⟨u₀, hu₀_mem⟩).val + 2 ^ t = j := by
                rw [hsym_u₀]; dsimp only; omega
              have hv_eq_e : v = (e ⟨(e.symm ⟨u₀, hu₀_mem⟩).val + 2 ^ t, by omega⟩).val := by
                have hfin : (⟨(e.symm ⟨u₀, hu₀_mem⟩).val + 2 ^ t, by omega⟩ : Fin r) =
                    e.symm ⟨v, hv⟩ := Fin.ext hsrc_add
                rw [hfin]
                exact (congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)).symm
              have hfind : (List.finRange m).find? (fun u ↦ decide ((
                  if hu : u ∈ top then
                    if hnext : (e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r then
                      if v = (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).val then encodeFinset top
                      else []
                    else []
                  else []).length = m)) = some u₀ := by
                refine find?_finRange_unique _ u₀ ?_ ?_
                · have hcond : (e.symm ⟨u₀, hu₀_mem⟩).val < 2 ^ t ∧
                      (e.symm ⟨u₀, hu₀_mem⟩).val + 2 ^ t < r := by rw [hsym_u₀]; omega
                  simp [hu₀_mem, hcond, hv_eq_e, length_encodeFinset]
                · intro u hpu
                  simp only [decide_eq_true_eq] at hpu
                  split_ifs at hpu with hu hnext hveq
                  · have hidx_eq : (e.symm ⟨u, hu⟩).val + 2 ^ t = j := by
                      have := congrArg (fun x ↦ (e.symm x).val) (show (⟨v, hv⟩ : top) =
                        e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩ from Subtype.ext hveq)
                      simpa [j] using this.symm
                    have hfin_u : e.symm ⟨u, hu⟩ = ⟨j - 2 ^ t, hsrc_lt⟩ :=
                      Fin.ext (by omega)
                    have := congrArg (fun x ↦ (e x).val) hfin_u
                    simpa [u₀] using this
                  · simp at hpu; omega
                  · simp at hpu; omega
                  · simp at hpu; omega
              rw [hfind]
              have hcond : (e.symm ⟨u₀, hu₀_mem⟩).val < 2 ^ t ∧
                  (e.symm ⟨u₀, hu₀_mem⟩).val + 2 ^ t < r := by rw [hsym_u₀]; omega
              simp [hu₀_mem, hcond, hv_eq_e]
            · dsimp only [j] at hlt2
              simp only [hlt2, ↓reduceIte]
              have hnone : (List.finRange m).find? (fun u ↦ decide ((
                  if hu : u ∈ top then
                    if hnext : (e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r then
                      if v = (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).val then encodeFinset top
                      else []
                    else []
                  else []).length = m)) = none := by
                rw [List.find?_eq_none]
                intro u _
                simp only [decide_eq_true_eq]
                split_ifs with hu hnext hveq
                · exfalso
                  have hidx_eq : (e.symm ⟨u, hu⟩).val + 2 ^ t = j := by
                    have := congrArg (fun x ↦ (e.symm x).val) (show (⟨v, hv⟩ : top) =
                      e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩ from Subtype.ext hveq)
                    simpa [j] using this.symm
                  rw [pow_succ] at hlt2; omega
                · simp; omega
                · simp; omega
                · simp; omega
              rw [hnone]
        · simp only [hv, ↓reduceDIte, List.drop_left' (length_encodeFinset (S v)),
            List.headD_cons, Bool.false_eq_true, ↓reduceIte]
          have hnone : (List.finRange m).find? (fun u ↦ decide ((
              if hu : u ∈ top then
                if hnext : (e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r then
                  if v = (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).val then encodeFinset top
                  else []
                else []
              else []).length = m)) = none := by
            rw [List.find?_eq_none]
            intro u _
            simp only [decide_eq_true_eq]
            split_ifs with hu hnext hveq
            · exfalso; exact hv (hveq ▸ (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).property)
            · simp; omega
            · simp; omega
            · simp; omega
          rw [hnone]
      have hone_bw : WithinStrictBandwidth B [rBcastStep t] (memT t) := by
        refine ⟨fun u ↦ by
            dsimp only [memT]; split_ifs <;> simp only [List.length_append, List.length_cons,
              List.length_nil, length_encodeFinset] <;> omega,
          fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
        · intro u
          have hsent_le : ∑ v : Fin m, ((rBcastStep t).send u (memT t u) (c u) v).length ≤ m := by
            by_cases hu : u ∈ top
            · by_cases hnext : (e.symm ⟨u, hu⟩).val < 2 ^ t ∧ (e.symm ⟨u, hu⟩).val + 2 ^ t < r
              · let dst : Fin m := (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).val
                rw [Finset.sum_eq_single dst]
                · rw [hstep_send u dst]; simp [hu, hnext, dst]
                · intro v _ hne; rw [hstep_send u v]; simp [hu, hnext, hne, dst]
                · intro h; exact absurd (Finset.mem_univ dst) h
              · have h0 : ∑ v : Fin m, ((rBcastStep t).send u (memT t u) (c u) v).length = 0 :=
                  Finset.sum_eq_zero fun v _ ↦ by rw [hstep_send u v]; simp [hu, hnext]
                omega
            · have h0 : ∑ v : Fin m, ((rBcastStep t).send u (memT t u) (c u) v).length = 0 :=
                Finset.sum_eq_zero fun v _ ↦ by rw [hstep_send u v]; simp [hu]
              omega
          omega
        · intro v
          have hrecv_le : ∑ u : Fin m, ((rBcastStep t).send u (memT t u) (c u) v).length ≤ m := by
            by_cases hv : v ∈ top
            · let j := (e.symm ⟨v, hv⟩).val
              by_cases hj : 2 ^ t ≤ j ∧ j < 2 ^ (t + 1)
              · have hsrc_lt : j - 2 ^ t < r := by have := (e.symm ⟨v, hv⟩).isLt; omega
                let u₀ : Fin m := (e ⟨j - 2 ^ t, hsrc_lt⟩).val
                rw [Finset.sum_eq_single u₀]
                · rw [hstep_send u₀ v]; split_ifs <;> simp [length_encodeFinset]
                · intro u _ hne
                  rw [hstep_send u v]
                  split_ifs with hu hnext hveq
                  · exfalso
                    have hidx_eq : (e.symm ⟨u, hu⟩).val + 2 ^ t = j := by
                      have := congrArg (fun x ↦ (e.symm x).val) (show (⟨v, hv⟩ : top) =
                        e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩ from Subtype.ext hveq)
                      simpa [j] using this.symm
                    have hval_u : (e.symm ⟨u, hu⟩).val = j - 2 ^ t := by omega
                    have hfin_u : e.symm ⟨u, hu⟩ = ⟨j - 2 ^ t, hsrc_lt⟩ := Fin.ext hval_u
                    exact hne (by simpa [u₀] using congrArg (fun x ↦ (e x).val) hfin_u)
                  · simp
                  · simp
                  · simp
                · intro h; exact absurd (Finset.mem_univ u₀) h
              · have h0 : ∑ u : Fin m, ((rBcastStep t).send u (memT t u) (c u) v).length = 0 :=
                  Finset.sum_eq_zero fun u _ ↦ by
                    rw [hstep_send u v]
                    split_ifs with hu hnext hveq
                    · exfalso
                      have hidx_eq : (e.symm ⟨u, hu⟩).val + 2 ^ t = j := by
                        have := congrArg (fun x ↦ (e.symm x).val) (show (⟨v, hv⟩ : top) =
                          e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩ from Subtype.ext hveq)
                        simpa [j] using this.symm
                      rw [pow_succ] at hj; omega
                    · simp
                    · simp
                    · simp
                omega
            · have h0 : ∑ u : Fin m, ((rBcastStep t).send u (memT t u) (c u) v).length = 0 :=
                Finset.sum_eq_zero fun u _ ↦ by
                  rw [hstep_send u v]
                  split_ifs with hu hnext hveq
                  · exfalso
                    exact hv (hveq ▸ (e ⟨(e.symm ⟨u, hu⟩).val + 2 ^ t, hnext.2⟩).property)
                  · simp
                  · simp
                  · simp
              omega
          omega
        · intro v
          rw [congrFun (nextMem_det_eq _ _ (memT t) (memT (t + 1)) hone_run c) v]
          dsimp only [memT]
          split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil,
            length_encodeFinset] <;> omega
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine ⟨by rw [runSteps_append, ih_run, PMF.pure_bind, hone_run],
        withinStrictBandwidth_append ih_bw fun m' hm' ↦ ?_⟩
      rw [ih_run, PMF.support_pure, Set.mem_singleton_iff] at hm'
      subst hm'
      exact hone_bw
  obtain ⟨hrun3, hbw3⟩ := hbcast_ind (Nat.clog 2 r)
  -- Step 4: rFormat
  have hr_le_pow : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by decide) r
  have hmemT_end : memT (Nat.clog 2 r) = fun v ↦
      if v ∈ top then encodeFinset (S v) ++ [true] ++ encodeFinset top
      else encodeFinset (S v) ++ [false] := by
    funext v
    dsimp only [memT]
    by_cases hv : v ∈ top
    · have hlt : (e.symm ⟨v, hv⟩).val < 2 ^ Nat.clog 2 r :=
        lt_of_lt_of_le (e.symm ⟨v, hv⟩).isLt hr_le_pow
      simp [hv, hlt]
    · simp [hv]
  have hrun4 : runSteps [rFormat] (memT (Nat.clog 2 r)) =
      PMF.pure (fun u ↦ tagOf u ++ encodeFinset (S u)) := by
    rw [hmemT_end, runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext v
    dsimp only [tagOf]
    by_cases hv : v ∈ top
    · have hdrop_n : ((encodeFinset (S v) ++ [true] ++ encodeFinset top).drop n).headD false =
          true := by
        rw [List.append_assoc, List.drop_left' (length_encodeFinset (S v))]; rfl
      have hdrop_n1 : (encodeFinset (S v) ++ [true] ++ encodeFinset top).drop (n + 1) =
          encodeFinset top :=
        List.drop_left' (by simp [length_encodeFinset])
      have htake_n : (encodeFinset (S v) ++ [true] ++ encodeFinset top).take n =
          encodeFinset (S v) := by
        rw [List.append_assoc, List.take_left' (length_encodeFinset (S v))]
      simp only [hv, ↓reduceIte, hdrop_n, hdrop_n1, htake_n]
    · simp only [hv, ↓reduceIte, List.drop_left' (length_encodeFinset (S v)), List.headD_cons,
        Bool.false_eq_true, List.take_left' (length_encodeFinset (S v))]
  have hbw4 : WithinStrictBandwidth B [rFormat] (memT (Nat.clog 2 r)) :=
    withinStrictBandwidth_localComputeRound _ (memT (Nat.clog 2 r))
      (fun v ↦ by
        rw [hmemT_end]; dsimp only; split_ifs <;> simp only [List.length_append, List.length_cons,
          List.length_nil, length_encodeFinset] <;> omega)
      (fun v ↦ by
        rw [hmemT_end]; dsimp only
        by_cases hv : v ∈ top
        · have hdrop_n : ((encodeFinset (S v) ++ [true] ++ encodeFinset top).drop n).headD false =
              true := by
            rw [List.append_assoc, List.drop_left' (length_encodeFinset (S v))]; rfl
          have hdrop_n1 : (encodeFinset (S v) ++ [true] ++ encodeFinset top).drop (n + 1) =
              encodeFinset top :=
            List.drop_left' (by simp [length_encodeFinset])
          have htake_n : (encodeFinset (S v) ++ [true] ++ encodeFinset top).take n =
              encodeFinset (S v) := by
            rw [List.append_assoc, List.take_left' (length_encodeFinset (S v))]
          simp only [hv, ↓reduceIte, hdrop_n, hdrop_n1, htake_n, List.length_append,
            length_encodeFinset]
          omega
        · simp only [hv, ↓reduceIte, List.drop_left' (length_encodeFinset (S v)), List.headD_cons,
            Bool.false_eq_true, List.take_left' (length_encodeFinset (S v)), List.length_append,
            length_encodeFinset]
          omega)
  -- Combine all 4 stages
  have hsteps_eq : fastSelectTopOnSubsetSteps n m r =
      [rGather] ++ [rSeed] ++ ((List.range (Nat.clog 2 r)).map rBcastStep) ++ [rFormat] := rfl
  have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  rw [hsteps_eq]
  refine ⟨?_, ?_⟩
  · rw [runSteps_append, runSteps_append, runSteps_append, hrun1, PMF.pure_bind,
      hrun2, PMF.pure_bind, hrun3, PMF.pure_bind, hrun4]
  · refine withinStrictBandwidth_append (withinStrictBandwidth_append
      (withinStrictBandwidth_append hbw1 ?_) ?_) ?_
    · intro m1 hm1; have := hsupp (hrun1 ▸ hm1); subst this; exact hbw2
    · intro m2 hm2
      rw [runSteps_append, hrun1, PMF.pure_bind, hrun2] at hm2
      have := hsupp hm2; subst this; exact hbw3
    · intro m3 hm3
      rw [runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind, hrun3]
        at hm3
      have := hsupp hm3; subst this; exact hbw4

/-- Constructive bounded-frequency MPC protocol (`main.tex:127, 298-301`):
1. Selects the `r = boundedFreqKeepCount m k f (ε / 3)` largest sets via
   `fastSelectTopOnSubsetSteps` in `3 + Nat.clog 2 r` rounds (zero `log m`).
2. Embeds `mainProtocol n r k d (k / r) (ε / 3)` onto those `r` machines via
   `embedOnSubsetSteps`.
3. Remaps and delivers the winning `k`-subset to machine `0` in 1 round. -/
noncomputable def boundedFreqProtocol (n m k f d : ℕ) (ε : ℝ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  let r := boundedFreqKeepCount m k f (ε / 3)
  let c_k' : ℝ := (k : ℝ) / (r : ℝ)
  let wTag := Nat.clog 2 (mainEffectiveN n r d c_k' (ε / 3) + 1) + 1
  let rTop := fastSelectTopOnSubsetSteps n m r
  let rSub := embedOnSubsetSteps m r (mainProtocol n r k d c_k' (ε / 3)).steps
  let rRemap : MPCRound m :=
    MPCRound.det
      (fun u mem v ↦
        if v.val = 0 then
          let top := decodeFinset m (mem.take m)
          if htop : top.card = r then
            if hr : 0 < r then
              let e := top.orderIsoOfFin htop
              if u = (e ⟨0, hr⟩).val then
                let A' := decodeFinset r ((mem.drop m).drop wTag)
                encodeFinset (A'.image (fun i ↦ (e i).val))
              else []
            else []
          else []
        else [])
      (fun v _ inbox ↦
        if v.val = 0 then
          match (List.finRange m).find? (fun u ↦ decide ((inbox u).length = m)) with
          | some u => inbox u
          | none => encodeFinset (∅ : Finset (Fin m))
        else encodeFinset (∅ : Finset (Fin m)))
  { init := fun _ setJ ↦ encodeFinset setJ
    steps := rTop ++ rSub ++ [rRemap]
    output := fun _ mem ↦ decodeFinset m mem }

/-- Round-count upper bound for `boundedFreqProtocol` (`main.tex:127, 298-301`):
`4 + Nat.clog 2 r + mainRounds r d (k / r) (ε / 3)` where `r = boundedFreqKeepCount m k f (ε / 3)
≤ k + ⌈3 k f / ε⌉`. Completely independent of `n` and with zero `log m` term: asymptotically
`O((f³ / ε⁶) · log r · (log r + log(f / ε) + log d))` (`O((f³ / ε⁶) · log²(k f / ε))` for
constant `d`). -/
@[expose] noncomputable def boundedFreqRounds (m k f d : ℕ) (ε : ℝ) : ℕ :=
  let r := boundedFreqKeepCount m k f (ε / 3)
  4 + Nat.clog 2 r + mainRounds r d ((k : ℝ) / (r : ℝ)) (ε / 3)

/-- Strict symmetric bandwidth bound for `boundedFreqProtocol`: `Õ(n)` when `m ≤ n`. -/
@[expose] noncomputable def boundedFreqBandwidth (n m k f d : ℕ) (ε : ℝ) : ℕ :=
  let r := boundedFreqKeepCount m k f (ε / 3)
  max (fastSelectTopOnSubsetBandwidth n m)
    (m + mainBandwidth n r d ((k : ℝ) / (r : ℝ)) (ε / 3))

/-- Bounded-Frequency Theorem (`main.tex:127, 298-301`):
Assuming every element appears in at most `f` sets (`0 < f`), `2 ≤ m`, `0 < k ≤ m`, and
`0 < ε ≤ 1 / 4` (with **no** `k = Ω(m)` requirement), let `r = boundedFreqKeepCount m k f (ε / 3)
= min m (k + ⌈3 k f / ε⌉)`. Then `boundedFreqProtocol n m k f d ε`:
1. Runs in at most `boundedFreqRounds m k f d ε` rounds (zero `log n` and zero `log m` terms:
   `O((f³ / ε⁶) · log r · (log r + log(f / ε) + log d))`).
2. Satisfies `WithinStrictBandwidth (boundedFreqBandwidth n m k f d ε)` (`Õ(n)` when `m ≤ n`).
3. Always outputs a subset of size `≤ k` on machine `0`.
4. Covers at least `(1 - e⁻¹ - ε) * optCoverage S k` elements with probability at least
   `1 - ((r : ℝ) ^ d)⁻¹`. -/
theorem thm_bounded_frequency {n m k f d : ℕ} (hm : 2 ≤ m) (hk_pos : 0 < k) (hk_le : k ≤ m)
    (hf : 0 < f) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (S : Fin m → Finset (Fin n)) (hfreq : ∀ i : Fin n, freq S i ≤ f) :
    let r := boundedFreqKeepCount m k f (ε / 3)
    let proto := boundedFreqProtocol n m k f d ε
    proto.rounds ≤ boundedFreqRounds m k f d ε ∧
    proto.WithinStrictBandwidth (boundedFreqBandwidth n m k f d ε) S ∧
    (∀ out ∈ (proto.run S).support, (out ⟨0, by omega⟩).card ≤ k) ∧
    1 - ((r : ℝ) ^ d)⁻¹ ≤
      ((proto.run S).toOuterMeasure
        {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
          (coverage S (out ⟨0, by omega⟩) : ℝ)}).toReal := by
  intro r proto
  have hm0 : 0 < m := by omega
  have hr_le_m : r ≤ m := Nat.min_le_left _ _
  have hr_ge_k : k ≤ r := by
    dsimp only [r]; rw [boundedFreqKeepCount_eq]
    exact le_min hk_le (Nat.le_add_right _ _)
  have hr_ge2 : 2 ≤ r := by
    dsimp only [r]; rw [boundedFreqKeepCount_eq]
    refine le_min hm ?_
    have h1 : (1 : ℝ) ≤ (k : ℝ) * (f : ℝ) / (ε / 3) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      have hkf : (1 : ℝ) ≤ (k : ℝ) * (f : ℝ) := by nlinarith
      rw [le_div_iff₀ (by positivity : 0 < ε / 3)]; linarith
    have h2 : 1 ≤ Nat.ceil ((k : ℝ) * (f : ℝ) / (ε / 3)) := by
      exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  have hr_pos : 0 < r := by omega
  let c_k' : ℝ := (k : ℝ) / (r : ℝ)
  have hc_pos : 0 < c_k' := by positivity
  have hc_le : c_k' ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr_ge_k)
  have hk_omega : c_k' * (r : ℝ) ≤ (k : ℝ) := by
    dsimp only [c_k']
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr_pos.ne')]
  let B_sub := mainBandwidth n r d c_k' (ε / 3)
  let B := boundedFreqBandwidth n m k f d ε
  have hB_top : fastSelectTopOnSubsetBandwidth n m ≤ B := le_max_left _ _
  have hB_sub : m + B_sub ≤ B := le_max_right _ _
  have hB_m : m ≤ B := le_trans (Nat.le_add_right m B_sub) hB_sub
  let top := topKIndices (fun j ↦ (S j).card) r
  have htop_card : top.card = r := by rw [card_topKIndices, Nat.min_eq_left hr_le_m]
  let e := top.orderIsoOfFin htop_card
  let S_sub : Fin r → Finset (Fin n) := fun i ↦ S (e i).val
  let subProto := mainProtocol n r k d c_k' (ε / 3)
  let wTag := Nat.clog 2 (mainEffectiveN n r d c_k' (ε / 3) + 1) + 1
  obtain ⟨hsub_rounds, hsub_bw, hsub_card, hsub_prob⟩ :=
    thm_main (d := d) hr_ge2 hk_pos hr_ge_k hc_pos hc_le hk_omega
      (by positivity : 0 < ε / 3) (by linarith : ε / 3 ≤ 1 / 4) S_sub
  have hrounds_le : proto.rounds ≤ boundedFreqRounds m k f d ε := by
    rw [MPCProtocol.rounds_eq_length]
    simp only [proto, boundedFreqProtocol, boundedFreqRounds,
      List.length_append,
      List.length_singleton, length_fastSelectTopOnSubsetSteps, length_embedOnSubsetSteps]
    have hsub_r : (mainProtocol n r k d ((k : ℝ) / (r : ℝ)) (ε / 3)).steps.length ≤
        mainRounds r d ((k : ℝ) / (r : ℝ)) (ε / 3) := hsub_rounds
    dsimp only [r] at hsub_r
    omega
  -- Stage 1: fastSelectTopOnSubsetSteps
  let tagOf : Fin m → List Bool := fun u ↦
    if u ∈ top then encodeFinset top else encodeFinset (∅ : Finset (Fin m))
  let pay : Fin m → List Bool := fun u ↦ encodeFinset (S u)
  obtain ⟨hrun_top, hbw_top_raw⟩ := fastSelectTopOnSubsetSteps_spec hm0 hr_pos hr_le_m S
  have hbw_top : WithinStrictBandwidth B (fastSelectTopOnSubsetSteps n m r)
      (fun u ↦ encodeFinset (S u)) :=
    withinStrictBandwidth_mono hB_top hbw_top_raw
  -- Stage 2: embedOnSubsetSteps
  have hpay_out : ∀ u ∉ top, (pay u).length ≤ B_sub := fun u _ ↦ by
    have h1 : n ≤ subsampleBandwidth n r := n_le_subsampleBandwidth n r
    have h2 : subsampleBandwidth n r ≤ B_sub :=
      subsampleBandwidth_le_mainBandwidth n r d c_k' (ε / 3)
    simpa [pay, length_encodeFinset] using h1.trans h2
  have hsub_bw' : WithinStrictBandwidth B_sub subProto.steps (fun i ↦ pay (e i).val) := by
    rw [MPCProtocol.withinStrictBandwidth_iff] at hsub_bw
    have hinit : (fun i ↦ subProto.init i (S_sub i)) = fun i ↦ pay (e i).val :=
      funext fun i ↦ mainCoreProtocol_init n r k d c_k' (ε / 3) false i (S_sub i)
    rwa [hinit] at hsub_bw
  obtain ⟨hrun_emb, hbw_emb_raw⟩ :=
    embedOnSubsetSteps_masked_spec hr_pos subProto.steps top htop_card pay hpay_out hsub_bw'
  have hbw_emb : WithinStrictBandwidth B (embedOnSubsetSteps m r subProto.steps)
      (fun u ↦ tagOf u ++ pay u) :=
    withinStrictBandwidth_mono hB_sub hbw_emb_raw
  let liftMem : (Fin r → List Bool) → Fin m → List Bool := fun memR u ↦
    tagOf u ++ (if hu : u ∈ top then memR (e.symm ⟨u, hu⟩) else pay u)
  -- Stage 3: rRemap
  let rRemapSend : Fin m → List Bool → Fin m → List Bool :=
    fun u mem v ↦
      if v.val = 0 then
        let top' := decodeFinset m (mem.take m)
        if htop : top'.card = r then
          if hr' : 0 < r then
            let e' := top'.orderIsoOfFin htop
            if u = (e' ⟨0, hr'⟩).val then
              let A' := decodeFinset r ((mem.drop m).drop wTag)
              encodeFinset (A'.image (fun i ↦ (e' i).val))
            else []
          else []
        else []
      else []
  let rRemap : MPCRound m :=
    MPCRound.det rRemapSend
      (fun v _ inbox ↦
        if v.val = 0 then
          match (List.finRange m).find? (fun u ↦ decide ((inbox u).length = m)) with
          | some u => inbox u
          | none => encodeFinset (∅ : Finset (Fin m))
        else encodeFinset (∅ : Finset (Fin m)))
  have hrRemap_send : ∀ u mem c v, rRemap.send u mem c v = rRemapSend u mem v :=
    MPCRound.det_send_eq rfl
  let root : Fin m := (e ⟨0, hr_pos⟩).val
  have hroot_mem : root ∈ top := (e ⟨0, hr_pos⟩).property
  have hsym_root : e.symm ⟨root, hroot_mem⟩ = ⟨0, hr_pos⟩ := by
    apply e.injective; exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply _))
  let remapSet : (Fin r → List Bool) → Finset (Fin m) := fun memR ↦
    (decodeFinset r ((memR ⟨0, hr_pos⟩).drop wTag)).image (fun i ↦ (e i).val)
  have hremap_send : ∀ (memR : Fin r → List Bool) (u v : Fin m) (cu : rRemap.Coin u),
      rRemap.send u (liftMem memR u) cu v =
        if v.val = 0 ∧ u = root then encodeFinset (remapSet memR) else [] := by
    intro memR u v _
    by_cases hv : v.val = 0
    · by_cases hu : u ∈ top
      · have hmem_eq : liftMem memR u = encodeFinset top ++ memR (e.symm ⟨u, hu⟩) := by
          simp [liftMem, tagOf, hu]
        rw [hmem_eq, hrRemap_send]
        dsimp only [rRemapSend]
        simp only [hv, true_and, ↓reduceIte]
        have htake_eq : (encodeFinset top ++ memR (e.symm ⟨u, hu⟩)).take m = encodeFinset top :=
          List.take_left' (length_encodeFinset top)
        have hdrop_eq : (encodeFinset top ++ memR (e.symm ⟨u, hu⟩)).drop m =
          memR (e.symm ⟨u, hu⟩) :=
          List.drop_left' (length_encodeFinset top)
        have htop_eq : decodeFinset m ((encodeFinset top ++ memR (e.symm ⟨u, hu⟩)).take m) =
          top := by
          rw [htake_eq, decodeFinset_encodeFinset]
        have hcard' :
            (decodeFinset m ((encodeFinset top ++ memR (e.symm ⟨u, hu⟩)).take m)).card = r := by
          rw [htop_eq]; exact htop_card
        simp only [hcard', hr_pos, ↓reduceDIte]
        have hval_eq : ∀ i : Fin r,
            ((decodeFinset m ((encodeFinset top ++ memR (e.symm ⟨u, hu⟩)).take m) |>.orderIsoOfFin
              hcard') i).val = (e i).val :=
          fun i ↦ orderIsoOfFin_val_congr htop_eq hcard' htop_card i
        simp_rw [hval_eq, hdrop_eq]
        by_cases hur : u = root
        · subst hur
          simp only [root, ↓reduceIte, remapSet, hsym_root]
        · simp [hur, root]
      · have hmem_eq : liftMem memR u = encodeFinset (∅ : Finset (Fin m)) ++ pay u := by
          simp [liftMem, tagOf, hu]
        rw [hmem_eq, hrRemap_send]
        dsimp only [rRemapSend]
        have hne_root : u ≠ root := fun h ↦ hu (h ▸ hroot_mem)
        have hzero_ne : (∅ : Finset (Fin m)).card ≠ r := by simp; omega
        simp only [hv, true_and, ↓reduceIte, List.take_left' (length_encodeFinset _),
          decodeFinset_encodeFinset, hzero_ne, ↓reduceDIte, hne_root]
    · rw [hrRemap_send]; simp [rRemapSend, hv]
  have hstage3 : ∀ memR ∈ (runSteps subProto.steps (fun i ↦ pay (e i).val)).support,
      runSteps [rRemap] (liftMem memR) =
        PMF.pure (fun v ↦ if v.val = 0 then encodeFinset (remapSet memR)
          else encodeFinset (∅ : Finset (Fin m))) ∧
      WithinStrictBandwidth B [rRemap] (liftMem memR) := by
    intro memR hmemR
    have hmemR_len : ∀ i : Fin r, (memR i).length ≤ B_sub :=
      final_length_le_of_withinStrictBandwidth hsub_bw' hmemR
    have hrun3 : runSteps [rRemap] (liftMem memR) =
        PMF.pure (fun v ↦ if v.val = 0 then encodeFinset (remapSet memR)
          else encodeFinset (∅ : Finset (Fin m))) := by
      rw [runSteps_cons, MPCRound.step_det, PMF.pure_bind, runSteps_nil]
      congr 1; funext v
      have hsend_v : ∀ u, rRemap.send u (liftMem memR u) () v =
          if v.val = 0 ∧ u = root then encodeFinset (remapSet memR) else [] :=
        fun u ↦ hremap_send memR u v ()
      change (if v.val = 0 then
          match (List.finRange m).find?
            (fun u ↦ decide ((rRemap.send u (liftMem memR u) () v).length = m)) with
          | some u => rRemap.send u (liftMem memR u) () v
          | none => encodeFinset (∅ : Finset (Fin m))
        else encodeFinset (∅ : Finset (Fin m))) = _
      simp_rw [hsend_v]
      by_cases hv : v.val = 0
      · simp only [hv, true_and, ↓reduceIte]
        have hfind : (List.finRange m).find?
            (fun u ↦ decide ((if u = root then encodeFinset (remapSet memR) else []).length = m))
            = some root := by
          refine find?_finRange_unique _ root (by simp [length_encodeFinset]) (fun u hpu ↦ ?_)
          simp only [decide_eq_true_eq] at hpu
          split_ifs at hpu with hur
          · exact hur
          · simp at hpu; omega
        rw [hfind]
        simp
      · simp [hv]
    have hbw3 : WithinStrictBandwidth B [rRemap] (liftMem memR) := by
      refine ⟨fun u ↦ by
          dsimp only [liftMem, tagOf]
          rw [List.length_append]
          split_ifs with hu
          · rw [length_encodeFinset]; have := hmemR_len (e.symm ⟨u, hu⟩); omega
          · rw [length_encodeFinset]; have := hpay_out u hu; omega,
        fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
      · intro u
        by_cases hur : u = root
        · let z : Fin m := ⟨0, hm0⟩
          have hsum : ∑ v : Fin m, (rRemap.send u (liftMem memR u) (c u) v).length = m := by
            rw [Finset.sum_eq_single z]
            · rw [hremap_send]; simp [z, hur]
            · intro v _ hne
              have hv : v.val ≠ 0 := fun h ↦ hne (Fin.ext h)
              rw [hremap_send]; simp [hv]
            · intro h; exact absurd (Finset.mem_univ z) h
          rw [hsum]; exact hB_m
        · have hsum : ∑ v : Fin m, (rRemap.send u (liftMem memR u) (c u) v).length = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by rw [hremap_send]; simp [hur]
          rw [hsum]; omega
      · intro v
        by_cases hv : v.val = 0
        · have hsum : ∑ u : Fin m, (rRemap.send u (liftMem memR u) (c u) v).length = m := by
            rw [Finset.sum_eq_single root]
            · rw [hremap_send]; simp [hv]
            · intro u _ hne; rw [hremap_send]; simp [hv, hne]
            · intro h; exact absurd (Finset.mem_univ root) h
          rw [hsum]; exact hB_m
        · have hsum : ∑ u : Fin m, (rRemap.send u (liftMem memR u) (c u) v).length = 0 :=
            Finset.sum_eq_zero fun u _ ↦ by rw [hremap_send]; simp [hv]
          rw [hsum]; omega
      · intro v
        rw [congrFun (nextMem_det_eq _ _ (liftMem memR)
          (fun v ↦ if v.val = 0 then encodeFinset (remapSet memR)
            else encodeFinset (∅ : Finset (Fin m))) hrun3 c) v]
        split_ifs <;> simp only [length_encodeFinset] <;> exact hB_m
    exact ⟨hrun3, hbw3⟩
  -- Combine Stages 1, 2, 3 into proto.run and proto.WithinStrictBandwidth
  let liftOut : (Fin r → Finset (Fin r)) → Fin m → Finset (Fin m) := fun outR v ↦
    if v.val = 0 then (outR ⟨0, hr_pos⟩).image (fun i ↦ (e i).val) else ∅
  have hrun_full : proto.run S = (subProto.run S_sub).map liftOut := by
    have hsub_run_eq : subProto.run S_sub =
        (runSteps subProto.steps (fun i ↦ pay (e i).val)).map
          (fun memR i ↦ decodeFinset r ((memR i).drop wTag)) := by
      rw [MPCProtocol.run_eq_map]
      have hinit : (fun i ↦ subProto.init i (S_sub i)) = fun i ↦ pay (e i).val :=
        funext fun i ↦ mainCoreProtocol_init n r k d c_k' (ε / 3) false i (S_sub i)
      have hout : (fun (memR : Fin r → List Bool) i ↦ subProto.output i (memR i)) =
          fun (memR : Fin r → List Bool) i ↦ decodeFinset r ((memR i).drop wTag) :=
        funext fun memR ↦ funext fun i ↦ mainCoreProtocol_output n r k d c_k' (ε / 3) false i _
      rw [hinit, hout]
    rw [hsub_run_eq, PMF.map_comp]
    change (runSteps (fastSelectTopOnSubsetSteps n m r ++ embedOnSubsetSteps m r subProto.steps ++
      [rRemap]) (fun u ↦ encodeFinset (S u))).map (fun mem v ↦ decodeFinset m (mem v)) = _
    rw [runSteps_append, runSteps_append, hrun_top, PMF.pure_bind, hrun_emb, PMF.bind_map,
      PMF.map_bind]
    symm
    rw [PMF.map]
    refine pmf_bind_congr_support (runSteps subProto.steps (fun i ↦ pay (e i).val)) _ _
      fun memR hmemR ↦ ?_
    dsimp only [Function.comp_apply]
    change PMF.pure (liftOut (fun i ↦ decodeFinset r ((memR i).drop wTag))) =
      (runSteps [rRemap] (liftMem memR)).map (fun mem v ↦ decodeFinset m (mem v))
    rw [(hstage3 memR hmemR).1]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
    congr 1; funext v
    dsimp only [liftOut, remapSet]
    split_ifs <;> simp [decodeFinset_encodeFinset]
  have hbw_full : proto.WithinStrictBandwidth B S := by
    rw [MPCProtocol.withinStrictBandwidth_iff]
    dsimp only [proto, boundedFreqProtocol]
    change WithinStrictBandwidth B (fastSelectTopOnSubsetSteps n m r ++
      embedOnSubsetSteps m r subProto.steps ++ [rRemap]) (fun u ↦ encodeFinset (S u))
    refine withinStrictBandwidth_append (withinStrictBandwidth_append hbw_top ?_) ?_
    · intro m1 hm1
      rw [hrun_top, PMF.support_pure, Set.mem_singleton_iff] at hm1
      subst hm1; exact hbw_emb
    · intro m2 hm2
      rw [runSteps_append, hrun_top, PMF.pure_bind, hrun_emb, PMF.mem_support_map_iff] at hm2
      obtain ⟨memR, hmemR, rfl⟩ := hm2
      exact (hstage3 memR hmemR).2
  -- Approximation transfer via bounded_freq_top_sets_opt
  have hopt_sub_ge : (1 - ε / 3) * (optCoverage S k : ℝ) ≤ (optCoverage S_sub k : ℝ) := by
    obtain ⟨J, hJsub, hJcard, hJcov⟩ :=
      bounded_freq_top_sets_opt S hfreq hk_pos hf (by positivity : 0 < ε / 3)
    let J' : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ (e i).val ∈ J)
    have hJ'_img : J'.image (fun i ↦ (e i).val) = J := by
      ext u
      simp only [Finset.mem_image, J', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hu
        have hu_top : u ∈ top := hJsub hu
        exact ⟨e.symm ⟨u, hu_top⟩, by simpa [e.apply_symm_apply] using hu,
          congrArg Subtype.val (e.apply_symm_apply ⟨u, hu_top⟩)⟩
    have hJ'_card : J'.card ≤ k := by
      have hinj : Function.Injective (fun i : Fin r ↦ (e i).val) :=
        fun a b h ↦ e.injective (Subtype.ext h)
      have hcard_eq : J'.card = J.card := by
        rw [← hJ'_img, Finset.card_image_of_injective _ hinj]
      omega
    have hcov_eq : coverage S_sub J' = coverage S J := by
      rw [coverage_eq_card_covered, coverage_eq_card_covered, covered_eq_biUnion,
        covered_eq_biUnion, ← hJ'_img]
      congr 1; ext x; simp [S_sub, Finset.mem_biUnion]
    have hle_opt : (coverage S J : ℝ) ≤ (optCoverage S_sub k : ℝ) := by
      rw [← hcov_eq]; exact_mod_cast coverage_le_optCoverage S_sub hJ'_card
    exact hJcov.trans hle_opt
  refine ⟨hrounds_le, hbw_full, ?_, ?_⟩
  · intro out hout
    rw [hrun_full, PMF.mem_support_map_iff] at hout
    obtain ⟨outR, houtR, rfl⟩ := hout
    simp only [liftOut, ↓reduceIte]
    exact Finset.card_image_le.trans (hsub_card outR houtR)
  · rw [hrun_full, pmf_toOuterMeasure_map]
    have hsub_ev :
        {outR : Fin r → Finset (Fin r) |
          (1 - Real.exp (-1) - ε / 3) * (optCoverage S_sub k : ℝ) ≤
            (coverage S_sub (outR ⟨0, hr_pos⟩) : ℝ)} ⊆
        liftOut ⁻¹' {out | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
          (coverage S (out ⟨0, hm0⟩) : ℝ)} := by
      intro outR houtR
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, liftOut, ↓reduceIte] at houtR ⊢
      have hcov_eq : coverage S ((outR ⟨0, hr_pos⟩).image (fun i ↦ (e i).val)) =
          coverage S_sub (outR ⟨0, hr_pos⟩) := by
        rw [coverage_eq_card_covered, coverage_eq_card_covered, covered_eq_biUnion,
          covered_eq_biUnion]
        congr 1; ext x; simp [S_sub, Finset.mem_biUnion]
      rw [hcov_eq]
      have hexp_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
      have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
      have hopt_nn : 0 ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
      have hA : 0 ≤ 1 - Real.exp (-1) - ε / 3 := by linarith
      have hprod : 1 - Real.exp (-1) - ε ≤ (1 - Real.exp (-1) - ε / 3) * (1 - ε / 3) := by
        nlinarith
      have hstep : (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
          (1 - Real.exp (-1) - ε / 3) * (optCoverage S_sub k : ℝ) :=
        (mul_le_mul_of_nonneg_right hprod hopt_nn).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hopt_sub_ge hA)
      exact hstep.trans houtR
    exact hsub_prob.trans (pmf_toOuterMeasure_toReal_mono (subProto.run S_sub) hsub_ev)

end Papers.arxiv_2411_11277

end
