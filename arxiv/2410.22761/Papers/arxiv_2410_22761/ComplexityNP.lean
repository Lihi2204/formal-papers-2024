module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2410_22761.ComplexityDefs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_22761.TrackingDFA

/-!
# Complexity of DSA Minimization: NP Membership

This file proves the `NP` upper bound of Theorem 4 (`thm:np-complete`, `main.tex:1798-1804`):
`DSAMinimization ∈ Cslib.Complexity.NP encDSAMinInstance`.
-/

public section

namespace Papers.arxiv_2410_22761

open Turing.MultiTapeTM ComputableInPolyTime

private theorem getD_eq_getElem' {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem length_frame_eq' (w : List Bool) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [frame_cons, List.length_cons, ih]
    omega

/-! ### Witness Representation `EncDSA` and Computable Verifier -/

private def isSuffixBool (l u : List ℕ) : Bool :=
  decide (l.length ≤ u.length) && decide (u.drop (u.length - l.length) = l)

private theorem isSuffixBool_eq_true_iff (l u : List ℕ) :
    isSuffixBool l u = true ↔ l <:+ u := by
  simp only [isSuffixBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hdrop⟩
    have h := List.take_append_drop (u.length - l.length) u
    rw [hdrop] at h
    exact ⟨u.take (u.length - l.length), h⟩
  · rintro ⟨p, hp⟩
    have hlen : l.length ≤ u.length := by
      have := congrArg List.length hp; simp only [List.length_append] at this; omega
    have hplen : p.length = u.length - l.length := by
      have := congrArg List.length hp; simp only [List.length_append] at this; omega
    refine ⟨hlen, ?_⟩
    rw [← hplen, ← hp, List.drop_left]

private def encDFAValidBool (M : EncDFA) : Bool :=
  decide (M.start < M.numStates) &&
  decide (M.accept.length = M.numStates) &&
  decide (M.transitions.length = M.numStates) &&
  M.transitions.all fun row =>
    decide (row.length = M.alphabetSize) &&
    row.all fun q => decide (q < M.numStates)

private theorem encDFAValidBool_eq_true_iff (M : EncDFA) :
    encDFAValidBool M = true ↔ M.IsValid := by
  rw [EncDFA.isValid_iff]
  simp only [encDFAValidBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

private def encDSANodupKeysBool (w : EncDSA) : Bool :=
  let keys := (w.transitions.map Prod.fst).zipIdx
  keys.all fun p₁ => keys.all fun p₂ =>
    !(decide (p₁.1 = p₂.1)) || decide (p₁.2 = p₂.2)

private theorem encDSANodupKeysBool_eq_true_iff (w : EncDSA) :
    encDSANodupKeysBool w = true ↔ (w.transitions.map Prod.fst).Nodup := by
  simp only [encDSANodupKeysBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    have h1 : ((w.transitions.map Prod.fst)[i]'hi, i) ∈ (w.transitions.map Prod.fst).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hi]
    have h2 : ((w.transitions.map Prod.fst)[j]'hj, j) ∈ (w.transitions.map Prod.fst).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hj]
    rcases h _ h1 _ h2 with hne | hij
    · exact absurd heq hne
    · exact Fin.ext hij
  · intro hinj ⟨k₁, i⟩ h₁ ⟨k₂, j⟩ h₂
    rw [List.mem_zipIdx_iff_getElem?] at h₁ h₂
    obtain ⟨hi, hk₁⟩ := List.getElem?_eq_some_iff.mp h₁
    obtain ⟨hj, hk₂⟩ := List.getElem?_eq_some_iff.mp h₂
    by_cases heq : k₁ = k₂
    · right
      have hfin : (⟨i, hi⟩ : Fin _) = ⟨j, hj⟩ := hinj (by dsimp only; rw [hk₁, hk₂, heq])
      exact Fin.mk.inj hfin
    · exact Or.inl heq

private def encDSAWellFormedBool (w : EncDSA) : Bool :=
  w.transitions.all fun t₁ =>
    w.transitions.all fun t₂ =>
      !(decide (t₁.1.1 = t₂.1.1)) ||
        (List.range t₂.1.2.length).all fun i => !isSuffixBool t₁.1.2 (t₂.1.2.take i)

private def encDSAValidBool (alpha : ℕ) (w : EncDSA) : Bool :=
  decide (w.accept.length = w.numStates) &&
  decide (0 < w.accept.length) &&
  decide (w.start < w.numStates) &&
  w.transitions.all (fun t =>
    decide (t.1.1 < w.numStates) &&
    decide (t.2 < w.numStates) &&
    !t.1.2.isEmpty &&
    t.1.2.all fun a => decide (a < alpha)) &&
  encDSANodupKeysBool w &&
  encDSAWellFormedBool w

private structure EncDSAValidParts (alpha : ℕ) (w : EncDSA) : Prop where
  len_accept : w.accept.length = w.numStates
  pos_accept : 0 < w.accept.length
  start_lt : w.start < w.numStates
  tr_spec : ∀ t ∈ w.transitions, t.1.1 < w.numStates ∧ t.2 < w.numStates ∧
    t.1.2 ≠ [] ∧ ∀ a ∈ t.1.2, a < alpha
  nodup_keys : (w.transitions.map Prod.fst).Nodup
  wf_bool : encDSAWellFormedBool w = true

private theorem encDSAValidBool_parts {alpha : ℕ} {w : EncDSA}
    (hw : encDSAValidBool alpha w = true) : EncDSAValidParts alpha w := by
  simp only [encDSAValidBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, encDSANodupKeysBool_eq_true_iff] at hw
  exact ⟨hw.1.1.1.1.1, hw.1.1.1.1.2, hw.1.1.1.2, fun t ht => by
    have h := hw.1.1.2 t ht
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, hw.1.2, hw.2⟩

private def dsaListSize (w : EncDSA) : ℕ :=
  w.accept.length + w.transitions.length + (w.transitions.flatMap fun t => t.1.2).length

private def outPrefs (w : EncDSA) (q : ℕ) : List (List ℕ) :=
  [] :: (w.transitions.filter fun t => decide (t.1.1 = q)).flatMap fun t =>
    (List.range (t.1.2.length + 1)).map fun i => t.1.2.take i

private def longestPrefSuf (w : EncDSA) (q : ℕ) (cand : List ℕ) : List ℕ :=
  let prefs := outPrefs w q
  (((List.range (cand.length + 1)).map fun i => cand.drop i).find? fun b =>
    decide (b ∈ prefs)).getD []

private def trackStep (w : EncDSA) (t : (ℕ × List ℕ) × Bool) (a : ℕ) :
    (ℕ × List ℕ) × Bool :=
  let q := t.1.1
  let β := if t.2 then [] else t.1.2
  let β' := longestPrefSuf w q (β ++ [a])
  (w.transitions.find? fun tr => decide (tr.1.1 = q) && decide (tr.1.2 = β')).elim
    (if β'.isEmpty then ((q, []), true) else ((q, β'), false))
    (fun tr => ((tr.2, []), false))

private def trackStates (w : EncDSA) : List ((ℕ × List ℕ) × Bool) :=
  (List.range w.accept.length).flatMap fun q =>
    ((q, []), true) :: (outPrefs w q).map fun b => ((q, b), false)

private def trackAccept (w : EncDSA) (t : (ℕ × List ℕ) × Bool) : Bool :=
  !t.2 && t.1.2.isEmpty && w.accept.zipIdx.any fun bi => bi.1 && decide (bi.2 = t.1.1)

private def dfaStepNat (M : EncDFA) (s a : ℕ) : ℕ :=
  (M.transitions.getD s []).getD a 0

private def prodStates (M : EncDFA) (w : EncDSA) :
    List (ℕ × ((ℕ × List ℕ) × Bool)) :=
  (List.range M.transitions.length).flatMap fun s =>
    (trackStates w).map fun t => (s, t)

private def prodStep (M : EncDFA) (w : EncDSA)
    (reached : List (ℕ × ((ℕ × List ℕ) × Bool))) :
    List (ℕ × ((ℕ × List ℕ) × Bool)) :=
  let alphaLen := (M.transitions.headD []).length
  (prodStates M w).filter fun p =>
    reached.contains p ||
      reached.any fun r =>
        (List.range alphaLen).any fun a =>
          decide (dfaStepNat M r.1 a = p.1) && decide (trackStep w r.2 a = p.2)

private def prodInit (M : EncDFA) (w : EncDSA) :
    List (ℕ × ((ℕ × List ℕ) × Bool)) :=
  (prodStates M w).filter fun p =>
    decide (p.1 = M.start) && decide (p.2 = ((w.start, []), false))

private def prodReach (M : EncDFA) (w : EncDSA) :
    List (ℕ × ((ℕ × List ℕ) × Bool)) :=
  (prodStep M w)^[(prodStates M w).length] (prodInit M w)

private def dfaEquivDSA (M : EncDFA) (w : EncDSA) : Bool :=
  (prodReach M w).all fun p =>
    decide (M.accept.getD p.1 false = trackAccept w p.2)

/-- Explicit polynomial-time verifier for `DSAMinimization` (`thm:np-complete`). -/
def dsaMinCheck (p : DSAMinInstance × EncDSA) : Bool :=
  let M := p.1.dfa
  let k := p.1.k
  let w := p.2
  let dfaSize := M.transitions.length +
    2 * M.transitions.length * (M.transitions.headD []).length
  encDFAValidBool M && decide (0 < k) &&
    (decide (dfaSize ≤ k) ||
      (encDSAValidBool M.alphabetSize w &&
       decide (dsaListSize w ≤ k) &&
       dfaEquivDSA M w))

/-! ### Decoding Valid `EncDSA` Witnesses into `DSA` -/

private def liftWord (alpha : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < alpha) :
    List (Fin alpha) :=
  l.attach.map fun ⟨a, ha⟩ => ⟨a, hl a ha⟩

private theorem liftWord_map_val (alpha : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < alpha) :
    (liftWord alpha l hl).map Fin.val = l := by
  simp [liftWord]

private theorem liftWord_length (alpha : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < alpha) :
    (liftWord alpha l hl).length = l.length := by
  simp [liftWord]

private def EncDSA.toDSA (alpha : ℕ) (w : EncDSA) (hw : encDSAValidBool alpha w = true) :
    DSA (Fin alpha) (Fin w.numStates) :=
  let hp := encDSAValidBool_parts hw
  let Tlist : List (Fin w.numStates × List (Fin alpha) × Fin w.numStates) :=
    w.transitions.attach.map fun ⟨t, ht⟩ =>
      (⟨t.1.1, (hp.tr_spec t ht).1⟩, liftWord alpha t.1.2 (hp.tr_spec t ht).2.2.2,
        ⟨t.2, (hp.tr_spec t ht).2.1⟩)
  { start := ⟨w.start, hp.start_lt⟩
    accept := { q | w.accept.getD q.1 false = true }
    transitions := Tlist.toFinset
    nonempty_label := fun tr htr => by
      rw [List.mem_toFinset] at htr
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp htr
      intro hnil
      have hlen := congrArg List.length hnil
      rw [liftWord_length] at hlen
      exact (hp.tr_spec t ht).2.2.1 (List.eq_nil_of_length_eq_zero hlen)
    deterministic := fun q l q₁ q₂ hm₁ hm₂ => by
      rw [List.mem_toFinset] at hm₁ hm₂
      obtain ⟨⟨t₁, ht₁⟩, _, he₁⟩ := List.mem_map.mp hm₁
      obtain ⟨⟨t₂, ht₂⟩, _, he₂⟩ := List.mem_map.mp hm₂
      have hq₁ : t₁.1.1 = q.1 := congrArg Fin.val (Prod.mk.inj he₁).1
      have hq₂ : t₂.1.1 = q.1 := congrArg Fin.val (Prod.mk.inj he₂).1
      have hl₁ : t₁.1.2 = l.map Fin.val := by
        have := congrArg (List.map Fin.val) (Prod.mk.inj (Prod.mk.inj he₁).2).1
        rwa [liftWord_map_val] at this
      have hl₂ : t₂.1.2 = l.map Fin.val := by
        have := congrArg (List.map Fin.val) (Prod.mk.inj (Prod.mk.inj he₂).2).1
        rwa [liftWord_map_val] at this
      have hkey : t₁.1 = t₂.1 := Prod.ext (hq₁.trans hq₂.symm) (hl₁.trans hl₂.symm)
      obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp ht₁
      obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp ht₂
      have hinj := List.nodup_iff_injective_getElem.mp hp.nodup_keys
      have hi_eq : i₁ = i₂ := Fin.mk.inj (@hinj ⟨i₁, by simp [hi₁]⟩ ⟨i₂, by simp [hi₂]⟩ (by
        simp only [List.getElem_map, hget₁, hget₂, hkey]))
      have ht_eq : t₁ = t₂ := by subst hi_eq; rw [← hget₁, hget₂]
      have htarget₁ : q₁.1 = t₁.2 := (congrArg Fin.val (Prod.mk.inj (Prod.mk.inj he₁).2).2).symm
      have htarget₂ : q₂.1 = t₂.2 := (congrArg Fin.val (Prod.mk.inj (Prod.mk.inj he₂).2).2).symm
      exact Fin.ext (by rw [htarget₁, htarget₂, ht_eq]) }

private theorem mem_transitions_toDSA (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true)
    (q q' : Fin w.numStates) (l : List (Fin alpha)) :
    (q, l, q') ∈ (w.toDSA alpha hw).transitions ↔
      ((q.1, l.map Fin.val), q'.1) ∈ w.transitions := by
  unfold EncDSA.toDSA
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨t, ht, heq⟩
    have h1 : t.1.1 = q.1 := congrArg Fin.val (Prod.mk.inj heq).1
    have h2 : t.1.2 = l.map Fin.val := by
      have := congrArg (List.map Fin.val) (Prod.mk.inj (Prod.mk.inj heq).2).1
      rwa [liftWord_map_val] at this
    have h3 : t.2 = q'.1 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hteq : t = ((q.1, l.map Fin.val), q'.1) := Prod.ext (Prod.ext h1 h2) h3
    rwa [← hteq]
  · intro hmem
    refine ⟨((q.1, l.map Fin.val), q'.1), hmem, ?_⟩
    refine Prod.ext (Fin.ext rfl) (Prod.ext ?_ (Fin.ext rfl))
    apply List.map_injective_iff.mpr Fin.val_injective
    exact liftWord_map_val alpha (l.map Fin.val) _

private theorem toDSA_size_eq (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true) :
    (w.toDSA alpha hw).size = dsaListSize w := by
  have hp := encDSAValidBool_parts hw
  have hnodup_w : w.transitions.Nodup := List.Nodup.of_map Prod.fst hp.nodup_keys
  rw [DSA.size_eq, dsaListSize, Fintype.card_fin, hp.len_accept]
  unfold EncDSA.toDSA
  dsimp only
  let f : { t // t ∈ w.transitions } → Fin w.numStates × List (Fin alpha) × Fin w.numStates :=
    fun ⟨t, ht⟩ => (⟨t.1.1, (hp.tr_spec t ht).1⟩,
      liftWord alpha t.1.2 (hp.tr_spec t ht).2.2.2, ⟨t.2, (hp.tr_spec t ht).2.1⟩)
  have hnodup_T : (w.transitions.attach.map f).Nodup := by
    apply List.Nodup.map
    · rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
      apply Subtype.ext
      have hq : t₁.1.1 = t₂.1.1 := congrArg Fin.val (Prod.mk.inj heq).1
      have hl : t₁.1.2 = t₂.1.2 := by
        have := congrArg (List.map Fin.val) (Prod.mk.inj (Prod.mk.inj heq).2).1
        simpa only [f, liftWord_map_val] using this
      have hq' : t₁.2 = t₂.2 := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact Prod.ext (Prod.ext hq hl) hq'
    · exact List.nodup_attach.mpr hnodup_w
  have hcard : (w.transitions.attach.map f).toFinset.card = w.transitions.length := by
    rw [List.toFinset_card_of_nodup hnodup_T]
    simp
  have hsum : (w.transitions.attach.map f).toFinset.sum (fun t => t.2.1.length) =
      (w.transitions.flatMap fun t => t.1.2).length := by
    rw [List.sum_toFinset _ hnodup_T, List.length_flatMap]
    congr 1
    calc (w.transitions.attach.map f).map (fun t => t.2.1.length)
        = w.transitions.attach.map (fun x => x.1.1.2.length) := by
          simp [f, List.map_map, Function.comp_def, liftWord_length]
      _ = w.transitions.map (fun t => t.1.2.length) :=
          List.attach_map_val (l := w.transitions) (f := fun t : (ℕ × List ℕ) × ℕ => t.1.2.length)
  change w.numStates + (w.transitions.attach.map f).toFinset.card +
    (w.transitions.attach.map f).toFinset.sum (fun t => t.2.1.length) = _
  rw [hcard, hsum]

private theorem toDSA_isWellFormed (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true) :
    (w.toDSA alpha hw).IsWellFormed := by
  have hwf := (encDSAValidBool_parts hw).wf_bool
  simp only [encDSAWellFormedBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_range] at hwf
  rw [DSA.isWellFormed_iff]
  intro q l₁ q₁ l₂ q₂ ht₁ ht₂ p hp hne hsuf
  rw [mem_transitions_toDSA] at ht₁ ht₂
  rcases hwf _ ht₁ _ ht₂ with hneq | hall
  · exact hneq rfl
  · have hplen : p.length < l₂.length := length_lt_of_isPrefix_ne hp hne
    have hnot := hall p.length (by simpa using hplen)
    have htake : (l₂.map Fin.val).take p.length = p.map Fin.val := by
      obtain ⟨r, hr⟩ := hp
      rw [← hr, List.map_append, List.take_left' (by simp)]
    rw [htake] at hnot
    have hsuf_map : l₁.map Fin.val <:+ p.map Fin.val := by
      obtain ⟨u, hu⟩ := hsuf
      exact ⟨u.map Fin.val, by rw [← List.map_append, hu]⟩
    exact Bool.eq_false_iff.mp hnot ((isSuffixBool_eq_true_iff _ _).mpr hsuf_map)

/-! ### Correspondence Between Computable Tracking DFA and `DSA.trackingDFA` -/

private def encodeTrackState {alpha n : ℕ} {A : DSA (Fin alpha) (Fin n)} :
    A.TrackingState → (ℕ × List ℕ) × Bool
  | .main q b => ((q.1, b.1.map Fin.val), false)
  | .copy q => ((q.1, []), true)

private theorem mem_outPrefs_iff (alpha : ℕ) (w : EncDSA) (hw : encDSAValidBool alpha w = true)
    (q : Fin w.numStates) (b : List (Fin alpha)) :
    b.map Fin.val ∈ outPrefs w q.1 ↔ b ∈ (w.toDSA alpha hw).outPrefixes q := by
  have hp := encDSAValidBool_parts hw
  rw [DSA.mem_outPrefixes]
  simp only [outPrefs, List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
    List.mem_map, List.mem_range]
  constructor
  · rintro (h0 | ⟨t, ⟨ht, hqt⟩, i, hi, htake⟩)
    · exact Or.inl (List.map_eq_nil_iff.mp h0)
    · right
      have ht_sp := hp.tr_spec t ht
      refine ⟨liftWord alpha t.1.2 ht_sp.2.2.2, ?_, ?_⟩
      · rw [DSA.mem_out]
        refine ⟨⟨t.2, ht_sp.2.1⟩, (mem_transitions_toDSA alpha w hw q _ _).mpr ?_⟩
        rw [liftWord_map_val, ← hqt]
        exact ht
      · refine ⟨(liftWord alpha t.1.2 ht_sp.2.2.2).drop i, ?_⟩
        apply List.map_injective_iff.mpr Fin.val_injective
        rw [List.map_append, ← htake, List.map_drop, liftWord_map_val, List.take_append_drop]
  · rintro (rfl | ⟨l, hl, hpre⟩)
    · exact Or.inl rfl
    · right
      obtain ⟨q', htr⟩ := (DSA.mem_out _).mp hl
      have ht : ((q.1, l.map Fin.val), q'.1) ∈ w.transitions :=
        (mem_transitions_toDSA alpha w hw q q' l).mp htr
      refine ⟨((q.1, l.map Fin.val), q'.1), ⟨ht, rfl⟩, b.length, ?_, ?_⟩
      · simp only [List.length_map]; exact Nat.lt_succ_of_le hpre.length_le
      · obtain ⟨r, hr⟩ := hpre
        rw [← hr, List.map_append, List.take_left' (by simp)]

private theorem outPrefs_valid_letters (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true) (q : ℕ) {u : List ℕ} (hu : u ∈ outPrefs w q) :
    ∀ a ∈ u, a < alpha := by
  have hp := encDSAValidBool_parts hw
  simp only [outPrefs, List.mem_cons, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
    List.mem_map, List.mem_range] at hu
  rcases hu with rfl | ⟨t, ⟨ht, _⟩, i, _, rfl⟩
  · intro _ h; exact absurd h List.not_mem_nil
  · intro a ha
    exact (hp.tr_spec t ht).2.2.2 a (List.mem_of_mem_take ha)

private theorem longestPrefSuf_eq (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true) (q : Fin w.numStates) (cand : List (Fin alpha)) :
    longestPrefSuf w q.1 (cand.map Fin.val) =
      ((w.toDSA alpha hw).longestPrefixSuffix q cand).map Fin.val := by
  set A := w.toDSA alpha hw
  set L := (List.range ((cand.map Fin.val).length + 1)).map fun i => (cand.map Fin.val).drop i
  have hnil_mem : [] ∈ L ∧ decide ([] ∈ outPrefs w q.1) = true := by
    refine ⟨?_, by simp [outPrefs]⟩
    refine List.mem_map.mpr ⟨(cand.map Fin.val).length, List.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    simp
  have hsome : (L.find? fun b => decide (b ∈ outPrefs w q.1)).isSome :=
    List.find?_isSome.mpr ⟨[], hnil_mem.1, hnil_mem.2⟩
  obtain ⟨res, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hres_eq : longestPrefSuf w q.1 (cand.map Fin.val) = res := by
    unfold longestPrefSuf
    change (L.find? fun b => decide (b ∈ outPrefs w q.1)).getD [] = res
    rw [hfind]
    rfl
  rw [hres_eq]
  have hres_mem_L : res ∈ L := List.mem_of_find?_eq_some hfind
  have hres_in : res ∈ outPrefs w q.1 :=
    of_decide_eq_true (List.find?_some (p := fun b => decide (b ∈ outPrefs w q.1)) hfind)
  have hres_alpha : ∀ a ∈ res, a < alpha := outPrefs_valid_letters alpha w hw q.1 hres_in
  set resF : List (Fin alpha) := liftWord alpha res hres_alpha
  have hresF_map : resF.map Fin.val = res := liftWord_map_val alpha res hres_alpha
  rw [← hresF_map]
  congr 1
  symm
  apply A.longestPrefixSuffix_eq_of_spec q cand resF
  · exact (mem_outPrefs_iff alpha w hw q resF).mp (hresF_map.symm ▸ hres_in)
  · obtain ⟨i, _, hi⟩ := List.mem_map.mp hres_mem_L
    have hsuf_map : resF.map Fin.val <:+ cand.map Fin.val := by
      rw [hresF_map, ← hi]
      exact List.drop_suffix i _
    obtain ⟨p, hp⟩ := hsuf_map
    have hp_eq : p = (cand.take i).map Fin.val := by
      have hcat : p ++ resF.map Fin.val = (cand.take i).map Fin.val ++ resF.map Fin.val := by
        rw [hp, hresF_map, ← hi, List.map_take, List.take_append_drop]
      exact List.append_cancel_right hcat
    exact ⟨cand.take i, List.map_injective_iff.mpr Fin.val_injective (by
      rw [List.map_append, ← hp_eq, hp])⟩
  · intro b' hb' hsuf'
    have hb'_in : b'.map Fin.val ∈ outPrefs w q.1 := (mem_outPrefs_iff alpha w hw q b').mpr hb'
    have hidx_b' : (cand.length - b'.length) < L.length := by
      simp only [L, List.length_map, List.length_range]
      omega
    have hL_b' : L[cand.length - b'.length]'hidx_b' = b'.map Fin.val := by
      simp only [L, List.getElem_map, List.getElem_range]
      obtain ⟨p, hp⟩ := hsuf'
      have hplen : p.length = cand.length - b'.length := by
        have := congrArg List.length hp; simp only [List.length_append] at this; omega
      rw [← hplen, ← hp, List.map_append, ← List.length_map (f := Fin.val), List.drop_left]
    obtain ⟨_, j, hj, hj_eq, hj_min⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hj_le : j ≤ cand.length - b'.length := by
      by_contra hlt
      have hlt' : cand.length - b'.length < j := Nat.lt_of_not_ge hlt
      have hfalse := hj_min (cand.length - b'.length) hlt'
      rw [hL_b'] at hfalse
      simp [decide_eq_true hb'_in] at hfalse
    have hres_len : res.length = cand.length - j := by
      have hLj : L[j]'hj = (cand.map Fin.val).drop j := by simp [L]
      rw [hj_eq] at hLj
      have hlen := congrArg List.length hLj
      simp only [List.length_drop, List.length_map] at hlen
      exact hlen
    have hlen_b' : b'.length ≤ cand.length := hsuf'.length_le
    rw [liftWord_length, hres_len]
    omega

private theorem trackStep_encodeTrackState (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true)
    (s : (w.toDSA alpha hw).TrackingState) (a : Fin alpha) :
    trackStep w (encodeTrackState s) a.1 =
      encodeTrackState ((w.toDSA alpha hw).trackingDFA.step s a) := by
  have hp := encDSAValidBool_parts hw
  have hstep : ∀ (q : Fin w.numStates) (β : List (Fin alpha)),
      trackStep w ((q.1, β.map Fin.val), false) a.1 =
        encodeTrackState ((w.toDSA alpha hw).trackingStep q β a) := by
    intro q β
    set A := w.toDSA alpha hw
    have hβ' : longestPrefSuf w q.1 ((β ++ [a]).map Fin.val) =
        (A.longestPrefixSuffix q (β ++ [a])).map Fin.val :=
      longestPrefSuf_eq alpha w hw q (β ++ [a])
    simp only [trackStep, Bool.false_eq_true, ↓reduceIte, ← List.map_singleton, ← List.map_append,
      hβ']
    set b := A.longestPrefixSuffix q (β ++ [a])
    cases hfind : w.transitions.find? (fun tr : (ℕ × List ℕ) × ℕ =>
        decide (tr.1.1 = q.1) && decide (tr.1.2 = b.map Fin.val)) with
    | some tr =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some (p := fun tr : (ℕ × List ℕ) × ℕ =>
        decide (tr.1.1 = q.1) && decide (tr.1.2 = b.map Fin.val)) hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      have htr_lt : tr.2 < w.numStates := (hp.tr_spec tr hmem).2.1
      have htr_A : (q, b, ⟨tr.2, htr_lt⟩) ∈ A.transitions := by
        rw [mem_transitions_toDSA]
        have hteq : ((q.1, b.map Fin.val), tr.2) = tr :=
          Prod.ext (Prod.ext hpred.1.symm hpred.2.symm) rfl
        rwa [hteq]
      rw [Option.elim_some, A.trackingStep_of_transition htr_A, DSA.trackingMainNil_eq]
      rfl
    | none =>
      have hnot_out : b ∉ A.out q := by
        rw [DSA.mem_out]
        rintro ⟨q', hq'⟩
        have hmem := (mem_transitions_toDSA alpha w hw q q' b).mp hq'
        have hbad := List.find?_eq_none.mp hfind _ hmem
        simp at hbad
      rw [Option.elim_none]
      by_cases hnil : b = []
      · have hnil' : (b.map Fin.val).isEmpty = true := by simp [hnil]
        simp only [hnil', ↓reduceIte]
        rw [A.trackingStep_of_eq_nil hnil]
        rfl
      · have hnil' : (b.map Fin.val).isEmpty = false := by
          cases hbeq : b with
          | nil => exact absurd hbeq hnil
          | cons _ _ => rfl
        simp only [hnil', Bool.false_eq_true, ↓reduceIte]
        rw [A.trackingStep_of_not_out_ne_nil hnot_out hnil]
        rfl
  cases s with
  | main q b =>
    rw [DSA.trackingDFA_step_main]
    exact hstep q b.1
  | copy q =>
    have hcopy : trackStep w ((q.1, []), true) a.1 = trackStep w ((q.1, []), false) a.1 := by
      simp [trackStep]
    rw [DSA.trackingDFA_step_copy]
    dsimp only [encodeTrackState]
    rw [hcopy]
    exact hstep q []

private theorem encodeTrackState_mem_trackStates (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true)
    (s : (w.toDSA alpha hw).TrackingState) :
    encodeTrackState s ∈ trackStates w := by
  have hp := encDSAValidBool_parts hw
  simp only [trackStates, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
  cases s with
  | main q b =>
    refine ⟨q.1, by rw [hp.len_accept]; exact q.2, Or.inr ⟨b.1.map Fin.val, ?_, rfl⟩⟩
    exact (mem_outPrefs_iff alpha w hw q b.1).mpr ((DSA.mem_outProperPrefixes _).mp b.2).1
  | copy q =>
    exact ⟨q.1, by rw [hp.len_accept]; exact q.2, Or.inl rfl⟩

private theorem trackAccept_encodeTrackState (alpha : ℕ) (w : EncDSA)
    (hw : encDSAValidBool alpha w = true)
    (s : (w.toDSA alpha hw).TrackingState) :
    trackAccept w (encodeTrackState s) = true ↔ s ∈ (w.toDSA alpha hw).trackingDFA.accept := by
  have hp := encDSAValidBool_parts hw
  have hacc_iff : ∀ q : Fin w.numStates,
      (w.accept.zipIdx.any fun bi => bi.1 && decide (bi.2 = q.1)) = true ↔
        w.accept.getD q.1 false = true := by
    intro q
    have hq : q.1 < w.accept.length := by rw [hp.len_accept]; exact q.2
    rw [getD_eq_getElem' _ _ _ hq]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨b, i⟩, hmem, hb, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      simp only [List.getElem?_eq_getElem hq, Option.some.injEq] at hmem
      exact hmem.trans hb
    · intro hget
      refine ⟨(w.accept[q.1]'hq, q.1), ?_, hget, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hq]
  rw [DSA.mem_trackingDFA_accept]
  cases s with
  | copy q =>
    simp only [encodeTrackState, trackAccept, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, false_iff]
    rintro ⟨r, _, hr⟩
    rw [DSA.trackingMainNil_eq] at hr
    cases hr
  | main q b =>
    simp only [encodeTrackState, trackAccept, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      List.isEmpty_iff, List.map_eq_nil_iff]
    have hq_acc : w.accept.getD q.1 false = true ↔ q ∈ (w.toDSA alpha hw).accept := Iff.rfl
    constructor
    · rintro ⟨hb, hq⟩
      refine ⟨q, hq_acc.mp ((hacc_iff q).mp hq), ?_⟩
      rw [DSA.trackingMainNil_eq]
      congr 1
      exact Subtype.ext hb
    · rintro ⟨r, hr, heq⟩
      rw [DSA.trackingMainNil_eq] at heq
      cases heq
      exact ⟨rfl, (hacc_iff q).mpr (hq_acc.mpr hr)⟩

/-! ### Correctness of Product-Automaton BFS (`dfaEquivDSA`) -/

private theorem prodStep_sublist (M : EncDFA) (w : EncDSA)
    (L : List (ℕ × ((ℕ × List ℕ) × Bool))) :
    (prodStep M w L).Sublist (prodStates M w) :=
  List.filter_sublist

private theorem prodStep_iter_sublist (M : EncDFA) (w : EncDSA) (i : ℕ) :
    ((prodStep M w)^[i] (prodInit M w)).Sublist (prodStates M w) := by
  cases i with
  | zero => exact List.filter_sublist
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact prodStep_sublist M w _

private theorem prodStep_mono_mem (M : EncDFA) (w : EncDSA)
    {L : List (ℕ × ((ℕ × List ℕ) × Bool))} {p : ℕ × ((ℕ × List ℕ) × Bool)}
    (hpU : p ∈ prodStates M w) (hpL : p ∈ L) :
    p ∈ prodStep M w L := by
  simp only [prodStep, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq]
  exact ⟨hpU, Or.inl hpL⟩

private theorem prodStep_eq_of_toFinset_eq (M : EncDFA) (w : EncDSA)
    {L₁ L₂ : List (ℕ × ((ℕ × List ℕ) × Bool))} (h : L₁.toFinset = L₂.toFinset) :
    prodStep M w L₁ = prodStep M w L₂ := by
  have hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂ := fun x => by
    have := Finset.ext_iff.mp h x
    simpa only [List.mem_toFinset] using this
  unfold prodStep
  refine List.filter_congr fun p _ => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, hmem]

private theorem mem_prodInit_iff (M : EncDFA) (hM : M.IsValid) (w : EncDSA)
    (hw : encDSAValidBool M.alphabetSize w = true) (p : ℕ × ((ℕ × List ℕ) × Bool)) :
    p ∈ prodInit M w ↔ p = (M.start, ((w.start, []), false)) := by
  simp only [prodInit, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact Prod.ext h1 h2
  · rintro rfl
    refine ⟨?_, rfl, rfl⟩
    simp only [prodStates, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨M.start, by rw [hM.length_transitions]; exact hM.start_lt,
      ((w.start, []), false), ?_, rfl⟩
    have hst := encodeTrackState_mem_trackStates M.alphabetSize w hw
      ((w.toDSA M.alphabetSize hw).trackingDFA.start)
    simpa [DSA.trackingDFA_start, DSA.trackingMainNil_eq, encodeTrackState, EncDSA.toDSA] using hst

private theorem prodReach_closed (M : EncDFA) (hM : M.IsValid) (w : EncDSA)
    (hw : encDSAValidBool M.alphabetSize w = true) :
    ∀ p ∈ prodReach M w, ∀ a : Fin M.alphabetSize,
      let r := (dfaStepNat M p.1 a.1, trackStep w p.2 a.1)
      r ∈ prodStates M w → r ∈ prodReach M w := by
  set U := prodStates M w
  set F := prodStep M w
  set L0 := prodInit M w
  have hsub : ∀ i, (F^[i] L0).toFinset ⊆ U.toFinset := fun i x hx => by
    rw [List.mem_toFinset] at hx ⊢
    exact (prodStep_iter_sublist M w i).subset hx
  have hinc : ∀ i, (F^[i] L0).toFinset ⊆ (F^[i + 1] L0).toFinset := fun i x hx => by
    rw [List.mem_toFinset] at hx ⊢
    rw [Function.iterate_succ_apply']
    exact prodStep_mono_mem M w ((prodStep_iter_sublist M w i).subset hx) hx
  have hex_fix : ∃ i < U.length, (F^[i] L0).toFinset = (F^[i + 1] L0).toFinset := by
    by_contra hno
    push Not at hno
    have hcard : ∀ i ≤ U.length, (L0.toFinset).card + i ≤ (F^[i] L0).toFinset.card := by
      intro i hi
      induction i with
      | zero => simp
      | succ j ih =>
        have hlt : (F^[j] L0).toFinset.card < (F^[j + 1] L0).toFinset.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hinc j, hno j (by omega)⟩)
        have hprev := ih (by omega)
        omega
    have hstart_mem : (M.start, ((w.start, []), false)) ∈ L0.toFinset := by
      rw [List.mem_toFinset, mem_prodInit_iff M hM w hw]
    have hpos : 1 ≤ L0.toFinset.card := Finset.card_pos.mpr ⟨_, hstart_mem⟩
    have hle1 := hcard U.length le_rfl
    have hle2 : (F^[U.length] L0).toFinset.card ≤ U.toFinset.card :=
      Finset.card_le_card (hsub U.length)
    have hle3 : U.toFinset.card ≤ U.length := List.toFinset_card_le U
    omega
  obtain ⟨i, hi, hfix⟩ := hex_fix
  have hstable : ∀ j, i ≤ j → (F^[j] L0).toFinset = (F^[i] L0).toFinset := by
    intro j hj
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; rfl
    | succ m ih =>
      by_cases hm : i ≤ m
      · have h1 := ih hm
        rw [Function.iterate_succ_apply']
        change (prodStep M w (F^[m] L0)).toFinset = _
        rw [prodStep_eq_of_toFinset_eq M w h1]
        have h2 : (F^[i + 1] L0).toFinset = (F^[i] L0).toFinset := hfix.symm
        rwa [Function.iterate_succ_apply'] at h2
      · have : i = m + 1 := by omega
        subst this; rfl
  have hfixU : (F^[U.length] L0).toFinset = (F^[U.length + 1] L0).toFinset := by
    rw [hstable U.length (by omega), hstable (U.length + 1) (by omega)]
  intro p hp a r hrU
  have hmem_next : r ∈ F (F^[U.length] L0) := by
    simp only [F, prodStep, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact ⟨hrU, Or.inr ⟨p, hp, a.1, by rw [hM.headD_length]; exact a.2, rfl, rfl⟩⟩
  have : r ∈ (F^[U.length + 1] L0).toFinset := by
    rw [List.mem_toFinset, Function.iterate_succ_apply']; exact hmem_next
  rw [← hfixU, List.mem_toFinset] at this
  exact this

private theorem dfaEquivDSA_eq_true_iff (M : EncDFA) (hM : M.IsValid)
    (w : EncDSA) (hw : encDSAValidBool M.alphabetSize w = true) :
    dfaEquivDSA M w = true ↔ (M.toDFA hM).accepts = (w.toDSA M.alphabetSize hw).accepts := by
  set D := M.toDFA hM
  set A := w.toDSA M.alphabetSize hw
  have hAacc : A.accepts = A.trackingDFA.accepts :=
    (A.trackingDFA_accepts (toDSA_isWellFormed M.alphabetSize w hw)).symm
  rw [hAacc]
  have heval_mem : ∀ v : List (Fin M.alphabetSize),
      ((D.eval v).1, encodeTrackState (A.trackingDFA.eval v)) ∈ prodReach M w := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      have h0 : (M.start, ((w.start, []), false)) ∈ prodInit M w :=
        (mem_prodInit_iff M hM w hw _).mpr rfl
      have hinc : ∀ i, (M.start, ((w.start, []), false)) ∈
          (prodStep M w)^[i] (prodInit M w) := by
        intro i
        induction i with
        | zero => exact h0
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact prodStep_mono_mem M w ((prodStep_iter_sublist M w j).subset ih) ih
      simpa [prodReach, D, A, DFA.eval, EncDFA.toDFA_start, DSA.trackingDFA_start,
        DSA.trackingMainNil_eq, encodeTrackState, EncDSA.toDSA] using hinc (prodStates M w).length
    | append_singleton v a ih =>
      have hstep_D : (D.eval (v ++ [a])).1 = dfaStepNat M (D.eval v).1 a.1 := by
        simp [D, DFA.eval, DFA.evalFrom_append_singleton, EncDFA.toDFA_step_val, dfaStepNat]
      have hstep_A : encodeTrackState (A.trackingDFA.eval (v ++ [a])) =
          trackStep w (encodeTrackState (A.trackingDFA.eval v)) a.1 := by
        rw [DFA.eval, DFA.evalFrom_append_singleton, ← trackStep_encodeTrackState]
      rw [hstep_D, hstep_A]
      apply prodReach_closed M hM w hw _ ih a
      simp only [prodStates, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨(D.eval (v ++ [a])).1, by rw [hM.length_transitions]; exact (D.eval (v ++ [a])).2,
        encodeTrackState (A.trackingDFA.eval (v ++ [a])),
        encodeTrackState_mem_trackStates M.alphabetSize w hw _, Prod.ext hstep_D hstep_A⟩
  have hreach_exists : ∀ i, ∀ p ∈ (prodStep M w)^[i] (prodInit M w),
      ∃ v : List (Fin M.alphabetSize),
        p = ((D.eval v).1, encodeTrackState (A.trackingDFA.eval v)) := by
    intro i
    induction i with
    | zero =>
      intro p hp
      rw [Function.iterate_zero_apply, mem_prodInit_iff M hM w hw] at hp
      refine ⟨[], ?_⟩
      simpa [D, A, DFA.eval, EncDFA.toDFA_start, DSA.trackingDFA_start, DSA.trackingMainNil_eq,
        encodeTrackState, EncDSA.toDSA] using hp
    | succ j ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp
      simp only [prodStep, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hp
      rcases hp.2 with hprev | ⟨r, hr, a, ha, h1, h2⟩
      · exact ih p hprev
      · obtain ⟨v, rfl⟩ := ih r hr
        let aF : Fin M.alphabetSize := ⟨a, hM.headD_length ▸ ha⟩
        refine ⟨v ++ [aF], Prod.ext ?_ ?_⟩
        · simp [← h1, D, DFA.eval, DFA.evalFrom_append_singleton, EncDFA.toDFA_step_val,
            dfaStepNat, aF]
        · rw [← h2]
          dsimp only
          rw [DFA.eval, DFA.evalFrom_append_singleton]
          exact trackStep_encodeTrackState M.alphabetSize w hw (A.trackingDFA.eval v) aF
  simp only [dfaEquivDSA, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    ext v
    have hp := hall _ (heval_mem v)
    simp only [DFA.mem_accepts]
    rw [EncDFA.mem_toDFA_accept M hM, ← trackAccept_encodeTrackState M.alphabetSize w hw, hp]
  · intro heq p hp
    obtain ⟨v, rfl⟩ := hreach_exists (prodStates M w).length p hp
    apply Bool.eq_iff_iff.mpr
    rw [trackAccept_encodeTrackState M.alphabetSize w hw, ← EncDFA.mem_toDFA_accept M hM]
    have hv : v ∈ D.accepts ↔ v ∈ A.trackingDFA.accepts := by rw [heq]
    simpa only [DFA.mem_accepts] using hv

/-! ### Soundness and Completeness of `dsaMinCheck` -/

private theorem dsaMinCheck_sound (x : DSAMinInstance) (w : EncDSA)
    (h : dsaMinCheck (x, w) = true) : x ∈ DSAMinimization := by
  rw [mem_DSAMinimization_iff]
  simp only [dsaMinCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    encDFAValidBool_eq_true_iff] at h
  rcases h with ⟨⟨hM, hk⟩, hbig | ⟨⟨hw, hsz⟩, hequiv⟩⟩
  · have hsize_eq : x.dfa.transitions.length +
        2 * x.dfa.transitions.length * (x.dfa.transitions.headD []).length =
        completeDFASize (x.dfa.toDFA hM) := by
      rw [hM.length_transitions, hM.headD_length, ← EncDFA.totalSize_eq,
        EncDFA.totalSize_eq_completeDFASize x.dfa hM]
    refine ⟨hM, hk, Fin x.dfa.numStates, inferInstance, inferInstance,
      DSA.ofDFA (x.dfa.toDFA hM), DSA.ofDFA_accepts _, ?_⟩
    rw [DSA.ofDFA_size, ← hsize_eq]
    exact hbig
  · refine ⟨hM, hk, Fin w.numStates, inferInstance, inferInstance,
      w.toDSA x.dfa.alphabetSize hw,
      ((dfaEquivDSA_eq_true_iff x.dfa hM w hw).mp hequiv).symm, ?_⟩
    rw [toDSA_size_eq x.dfa.alphabetSize w hw]
    exact hsz

private theorem length_encPair_eq {α β : Type*} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (a : α) (b : β) :
    (encPair ea eb (a, b)).length = 2 * (ea a).length + 1 + (eb b).length := by
  simp only [encPair_apply, List.length_append, length_frame_eq']

private theorem length_encEncDSA_le (w : EncDSA) (N : ℕ)
    (hN1 : w.numStates ≤ N) (hN2 : w.start ≤ N) (hN3 : w.accept.length ≤ N)
    (hN4 : w.transitions.length ≤ N)
    (hNt : ∀ t ∈ w.transitions, t.1.1 ≤ N ∧ t.2 ≤ N ∧ t.1.2.length ≤ N ∧
      ∀ a ∈ t.1.2, a ≤ N) :
    (encEncDSA w).length ≤ 60 * (N + 1) ^ 4 := by
  rw [congrArg List.length (encEncDSA_apply w)]
  rw [length_encPair_eq, length_encPair_eq, length_encPair_eq]
  have h1 : (encNat w.numStates).length ≤ N :=
    (length_encNat_le_self w.numStates).trans hN1
  have h2 : (encNat w.start).length ≤ N :=
    (length_encNat_le_self w.start).trans hN2
  have h3 : (encBits w.accept).length ≤ N := hN3
  have h4 : (encList (encPair (encPair encNat (encList encNat)) encNat) w.transitions).length ≤
      N * (2 * (4 * N ^ 2 + 7 * N + 3) + 1) := by
    apply (length_encList_le _ _ (b := 4 * N ^ 2 + 7 * N + 3) ?_).trans (Nat.mul_le_mul_right _ hN4)
    intro t ht
    obtain ⟨ht1, ht2, htl, hta⟩ := hNt t ht
    rw [length_encPair_eq, length_encPair_eq]
    have ha1 : (encNat t.1.1).length ≤ N := (length_encNat_le_self _).trans ht1
    have ha2 : (encNat t.2).length ≤ N := (length_encNat_le_self _).trans ht2
    have hal : (encList encNat t.1.2).length ≤ N * (2 * N + 1) :=
      (length_encList_le encNat t.1.2 (b := N) fun a ha =>
        (length_encNat_le_self a).trans (hta a ha)).trans (Nat.mul_le_mul_right _ htl)
    nlinarith
  have hpow : (N + 1) ^ 4 = N ^ 4 + 4 * N ^ 3 + 6 * N ^ 2 + 4 * N + 1 := by ring
  nlinarith [sq_nonneg N, sq_nonneg (N ^ 2)]

private theorem dsaMinCheck_complete (x : DSAMinInstance) (hx : x ∈ DSAMinimization) :
    ∃ w : EncDSA, dsaMinCheck (x, w) = true ∧
      (encEncDSA w).length ≤
        (Polynomial.C 60 * (Polynomial.X + 1) ^ 4 +
          Polynomial.C (encEncDSA default).length).eval (encDSAMinInstance x).length := by
  obtain ⟨hM, hk, n, A, hacc, hsz⟩ := mem_DSAMinimization_iff_exists_fin.mp hx
  set dfaSize := x.dfa.transitions.length +
    2 * x.dfa.transitions.length * (x.dfa.transitions.headD []).length
  by_cases hbig : dfaSize ≤ x.k
  · refine ⟨default, ?_, ?_⟩
    · simp only [dsaMinCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        encDFAValidBool_eq_true_iff]
      exact ⟨⟨hM, hk⟩, Or.inl hbig⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      omega
  · push Not at hbig
    classical
    let B : DSA (Fin x.dfa.alphabetSize) (Fin n) := A.toWellFormed
    have hB_wf : B.IsWellFormed := A.isWellFormed_toWellFormed
    have hB_acc : B.accepts = (x.dfa.toDFA hM).accepts := by
      rw [DSA.accepts_toWellFormed, hacc]
    have hB_sz : B.size ≤ x.k := (A.size_toWellFormed_le).trans hsz
    have hn_pos : 0 < n := Nat.zero_lt_of_lt B.start.2
    let w : EncDSA :=
      { numStates := n
        start := B.start.1
        accept := (List.range n).map fun i =>
          if h : i < n then decide (⟨i, h⟩ ∈ B.accept) else false
        transitions := B.transitions.toList.map fun t =>
          ((t.1.1, t.2.1.map Fin.val), t.2.2.1) }
    have hw_nodup_keys : (w.transitions.map Prod.fst).Nodup := by
      rw [List.map_map, List.nodup_map_iff_inj_on (Finset.nodup_toList B.transitions)]
      intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_toList] at ht₁ ht₂
      have hq : t₁.1 = t₂.1 := Fin.ext (Prod.mk.inj heq).1
      have hl : t₁.2.1 = t₂.2.1 :=
        List.map_injective_iff.mpr Fin.val_injective (Prod.mk.inj heq).2
      have hq' : t₁.2.2 = t₂.2.2 := B.deterministic t₁.1 t₁.2.1 t₁.2.2 t₂.2.2 ht₁
        (by rwa [hq, hl])
      exact Prod.ext hq (Prod.ext hl hq')
    have hw_valid : encDSAValidBool x.dfa.alphabetSize w = true := by
      simp only [encDSAValidBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', List.isEmpty_eq_false_iff, encDSANodupKeysBool_eq_true_iff]
      refine ⟨⟨⟨⟨⟨by simp [w], by simp [w, hn_pos]⟩, B.start.2⟩, ?_⟩, hw_nodup_keys⟩, ?_⟩
      · intro t ht
        obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ht
        rw [Finset.mem_toList] at htr
        exact ⟨⟨⟨tr.1.2, tr.2.2.2⟩, mt List.map_eq_nil_iff.mp (B.nonempty_label tr htr)⟩,
          fun a ha => by obtain ⟨aF, _, rfl⟩ := List.mem_map.mp ha; exact aF.2⟩
      · simp only [encDSAWellFormedBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, List.mem_range]
        intro t₁ ht₁ t₂ ht₂
        obtain ⟨tr₁, htr₁, rfl⟩ := List.mem_map.mp ht₁
        obtain ⟨tr₂, htr₂, rfl⟩ := List.mem_map.mp ht₂
        rw [Finset.mem_toList] at htr₁ htr₂
        by_cases hq : tr₁.1.1 = tr₂.1.1
        · right
          intro i hi
          have hqeq : tr₁.1 = tr₂.1 := Fin.ext hq
          have hilt : i < tr₂.2.1.length := by simpa using hi
          apply Bool.eq_false_iff.mpr
          intro hsuf_b
          have hsuf := (isSuffixBool_eq_true_iff _ _).mp hsuf_b
          rw [← List.map_take] at hsuf
          obtain ⟨u, hu⟩ := hsuf
          have hsuf_F : tr₁.2.1 <:+ tr₂.2.1.take i := by
            refine ⟨(tr₂.2.1.take i).take u.length, List.map_injective_iff.mpr Fin.val_injective ?_⟩
            rw [List.map_append, List.map_take, ← hu, List.take_left]
          exact DSA.isWellFormed_iff.mp hB_wf tr₁.1 tr₁.2.1 tr₁.2.2 tr₂.2.1 tr₂.2.2
            htr₁ (hqeq ▸ htr₂) (tr₂.2.1.take i) (List.take_prefix i _)
            (fun heq => by
              have := congrArg List.length heq
              simp only [List.length_take] at this
              omega)
            hsuf_F
        · exact Or.inl hq
    have htoDSA_eq : w.toDSA x.dfa.alphabetSize hw_valid = B := by
      apply DSA.ext
      · rfl
      · ext q
        change w.accept.getD q.1 false = true ↔ q ∈ B.accept
        have hq : q.1 < w.accept.length := by simp [w, q.2]
        rw [getD_eq_getElem' _ _ _ hq]
        simp [w, q.2]
      · ext ⟨q, l, q'⟩
        rw [mem_transitions_toDSA]
        simp only [w, List.mem_map, Finset.mem_toList]
        constructor
        · rintro ⟨tr, htr, heq⟩
          have h1 : tr.1 = q := Fin.ext (Prod.mk.inj (Prod.mk.inj heq).1).1
          have h2 : tr.2.1 = l :=
            List.map_injective_iff.mpr Fin.val_injective (Prod.mk.inj (Prod.mk.inj heq).1).2
          have h3 : tr.2.2 = q' := Fin.ext (Prod.mk.inj heq).2
          have htr_eq : tr = (q, l, q') := Prod.ext h1 (Prod.ext h2 h3)
          rwa [← htr_eq]
        · intro htr
          exact ⟨(q, l, q'), htr, rfl⟩
    have hsz_w : dsaListSize w ≤ x.k := by
      rw [← toDSA_size_eq x.dfa.alphabetSize w hw_valid, htoDSA_eq]
      exact hB_sz
    have hequiv_w : dfaEquivDSA x.dfa w = true := by
      rw [dfaEquivDSA_eq_true_iff x.dfa hM w hw_valid, htoDSA_eq, hB_acc]
    refine ⟨w, ?_, ?_⟩
    · simp only [dsaMinCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        encDFAValidBool_eq_true_iff]
      exact ⟨⟨hM, hk⟩, Or.inr ⟨⟨hw_valid, hsz_w⟩, hequiv_w⟩⟩
    · set N := (encDSAMinInstance x).length
      have hdfa_le_N : dfaSize ≤ N := by
        have h1 : dfaSize = x.dfa.totalSize := by
          rw [EncDFA.totalSize_eq]
          simp only [dfaSize, hM.length_transitions, hM.headD_length]
        rw [h1]
        exact (x.dfa.totalSize_le_enc_length hM).trans (encDSAMinInstance_dfa_length_le x)
      have hk_le_N : x.k ≤ N := le_trans (le_of_lt hbig) hdfa_le_N
      have hα_le_N : x.dfa.alphabetSize ≤ N := by
        have h1 : x.dfa.alphabetSize ≤ x.dfa.totalSize := by
          rw [EncDFA.totalSize_eq]
          have hpos : 0 < x.dfa.numStates := Nat.zero_lt_of_lt hM.start_lt
          nlinarith
        exact h1.trans
          ((x.dfa.totalSize_le_enc_length hM).trans (encDSAMinInstance_dfa_length_le x))
      have hN1 : w.numStates ≤ N := by
        have hle : w.numStates ≤ dsaListSize w := by
          dsimp only [dsaListSize, w]
          simp only [List.length_map, List.length_range]
          omega
        exact hle.trans (hsz_w.trans hk_le_N)
      have hN2 : w.start ≤ N := le_trans (le_of_lt B.start.2) hN1
      have hN3 : w.accept.length ≤ N := by
        simpa only [w, List.length_map, List.length_range] using hN1
      have hN4 : w.transitions.length ≤ N := by
        have hle : w.transitions.length ≤ dsaListSize w := by
          dsimp only [dsaListSize]; omega
        exact hle.trans (hsz_w.trans hk_le_N)
      have hNt : ∀ t ∈ w.transitions, t.1.1 ≤ N ∧ t.2 ≤ N ∧ t.1.2.length ≤ N ∧
          ∀ a ∈ t.1.2, a ≤ N := by
        intro t ht
        obtain ⟨tr, _, rfl⟩ := List.mem_map.mp ht
        refine ⟨le_trans (le_of_lt tr.1.2) hN1, le_trans (le_of_lt tr.2.2.2) hN1, ?_, ?_⟩
        · have hsub : (tr.2.1.map Fin.val).length ≤
              (w.transitions.flatMap fun u => u.1.2).length := by
            rw [List.length_flatMap]
            exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
              (List.mem_map.mpr ⟨((tr.1.1, tr.2.1.map Fin.val), tr.2.2.1), ht, rfl⟩)
          have hle : (w.transitions.flatMap fun u => u.1.2).length ≤ dsaListSize w := by
            dsimp only [dsaListSize]; omega
          exact (hsub.trans hle).trans (hsz_w.trans hk_le_N)
        · intro a ha
          obtain ⟨aF, _, rfl⟩ := List.mem_map.mp ha
          exact le_trans (le_of_lt aF.2) hα_le_N
      have hlen := length_encEncDSA_le w N hN1 hN2 hN3 hN4 hNt
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      omega

/-! ### Polynomial-Time Certificate for `dsaMinCheck` and NP Membership -/

private abbrev encTrans := encPair (encPair encNat (encList encNat)) encNat
private abbrev encTrackState := encPair (encPair encNat (encList encNat)) encBool
private abbrev encProdState := encPair encUnary encTrackState
private abbrev encCheckIn := encPair encDSAMinInstance encEncDSA

open scoped Papers.arxiv_2410_22761

private theorem computableInPolyTime_isSuffixBool {γ : Type} {encIn : γ ↪ List Bool}
    {l u : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn (encList encNat)) :
    ComputableInPolyTime (fun x => isSuffixBool (l x) (u x)) encIn encBool := by
  unfold isSuffixBool
  have hll : ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hl
  have hul : ComputableInPolyTime (fun x => (u x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hu
  have hdrop : ComputableInPolyTime (fun x => (u x).drop ((u x).length - (l x).length))
      encIn (encList encNat) :=
    (dropUnary (encA := encNat) (encL := encList encNat)).comp
      (hu.prod (unary_sub' hul hll))
  exact bool_and' (unary_le' hll hul) (decide_eq' hdrop hl)

private theorem computableInPolyTime_encDFAValidBool :
    ComputableInPolyTime encDFAValidBool encEncDFA encBool := by
  unfold encDFAValidBool
  have h1 : ComputableInPolyTime (fun M : EncDFA => decide (M.start < M.numStates))
      encEncDFA encBool := by
    refine binary_lt.comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
  have h2 : ComputableInPolyTime (fun M : EncDFA => decide (M.accept.length = M.numStates))
      encEncDFA encBool :=
    decide_eq' (unary_to_binary.comp (length_bits_comp (by fun_prop))) (by fun_prop)
  have h3 : ComputableInPolyTime (fun M : EncDFA => decide (M.transitions.length = M.numStates))
      encEncDFA encBool :=
    decide_eq' (length_list_binary' (by fun_prop)) (by fun_prop)
  have h4 : ComputableInPolyTime
      (fun M : EncDFA => M.transitions.all fun row =>
        decide (row.length = M.alphabetSize) && row.all fun q => decide (q < M.numStates))
      encEncDFA encBool := by
    refine allWithInput (by fun_prop) (bool_and'
      (decide_eq' (length_list_binary' (by fun_prop)) (by fun_prop))
      (allWithInput (by fun_prop) ?_))
    refine binary_lt.comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

private theorem computableInPolyTime_encDSANodupKeysBool :
    ComputableInPolyTime encDSANodupKeysBool encEncDSA encBool := by
  unfold encDSANodupKeysBool
  have hfst : ComputableInPolyTime (fun t : (ℕ × List ℕ) × ℕ => t.1)
      encTrans (encPair encNat (encList encNat)) := by fun_prop
  have hkeys : ComputableInPolyTime (fun w : EncDSA => (w.transitions.map Prod.fst).zipIdx)
      encEncDSA (encList (encPair (encPair encNat (encList encNat)) encUnary)) :=
    (ComputableInPolyTime.zipIdx _).comp ((ComputableInPolyTime.map hfst).comp (by fun_prop))
  refine allWithInput hkeys (allWithInput (hkeys.comp (by fun_prop)) ?_)
  exact bool_or' (bool_not.comp (decide_eq' (by fun_prop) (by fun_prop)))
    (decide_eq' (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_encDSAWellFormedBool :
    ComputableInPolyTime encDSAWellFormedBool encEncDSA encBool := by
  unfold encDSAWellFormedBool
  refine allWithInput (by fun_prop) (allWithInput (by fun_prop) ?_)
  refine bool_or' (bool_not.comp (decide_eq' (by fun_prop) (by fun_prop))) ?_
  refine allWithInput (unary_range' ((length_list encNat).comp (by fun_prop))) ?_
  refine bool_not.comp (computableInPolyTime_isSuffixBool (by fun_prop) ?_)
  refine (takeUnary encNat).comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop

private theorem computableInPolyTime_encDSAValidBool :
    ComputableInPolyTime (fun p : ℕ × EncDSA => encDSAValidBool p.1 p.2)
      (encPair encNat encEncDSA) encBool := by
  unfold encDSAValidBool
  have h1 : ComputableInPolyTime (fun p : ℕ × EncDSA => decide (p.2.accept.length = p.2.numStates))
      (encPair encNat encEncDSA) encBool :=
    decide_eq' (unary_to_binary.comp (length_bits_comp (by fun_prop))) (by fun_prop)
  have h2 : ComputableInPolyTime (fun p : ℕ × EncDSA => decide (0 < p.2.accept.length))
      (encPair encNat encEncDSA) encBool :=
    unary_lt' (const 0) (length_bits_comp (by fun_prop))
  have h3 : ComputableInPolyTime (fun p : ℕ × EncDSA => decide (p.2.start < p.2.numStates))
      (encPair encNat encEncDSA) encBool := by
    refine binary_lt.comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
  have h4 : ComputableInPolyTime
      (fun p : ℕ × EncDSA => p.2.transitions.all fun t =>
        decide (t.1.1 < p.2.numStates) && decide (t.2 < p.2.numStates) &&
        !t.1.2.isEmpty && t.1.2.all fun a => decide (a < p.1))
      (encPair encNat encEncDSA) encBool := by
    refine allWithInput (by fun_prop) (bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_)
    · refine binary_lt.comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
    · refine binary_lt.comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
    · exact bool_not.comp ((listIsEmpty' encNat).comp (by fun_prop))
    · refine allWithInput (by fun_prop) (binary_lt.comp (ComputableInPolyTime.prod ?_ ?_)) <;>
        fun_prop
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4)
    (computableInPolyTime_encDSANodupKeysBool.comp (by fun_prop)))
    (computableInPolyTime_encDSAWellFormedBool.comp (by fun_prop))

private theorem computableInPolyTime_dsaListSize :
    ComputableInPolyTime dsaListSize encEncDSA encUnary := by
  unfold dsaListSize
  have hflat : ComputableInPolyTime (fun w : EncDSA => w.transitions.flatMap fun t => t.1.2)
      encEncDSA (encList encNat) := flatMapWithInput (by fun_prop) (by fun_prop)
  exact unary_add'
    (unary_add' (length_bits_comp (by fun_prop)) ((length_list encTrans).comp (by fun_prop)))
    ((length_list encNat).comp hflat)

private theorem computableInPolyTime_outPrefs :
    ComputableInPolyTime (fun p : EncDSA × ℕ => outPrefs p.1 p.2)
      (encPair encEncDSA encNat) (encList (encList encNat)) := by
  unfold outPrefs
  have hfilt : ComputableInPolyTime
      (fun p : EncDSA × ℕ => p.1.transitions.filter fun t => decide (t.1.1 = p.2))
      (encPair encEncDSA encNat) (encList encTrans) :=
    filterWithInput (by fun_prop) (decide_eq' (by fun_prop) (by fun_prop))
  have hflat : ComputableInPolyTime
      (fun p : EncDSA × ℕ =>
        (p.1.transitions.filter fun t => decide (t.1.1 = p.2)).flatMap fun t =>
          (List.range (t.1.2.length + 1)).map fun i => t.1.2.take i)
      (encPair encEncDSA encNat) (encList (encList encNat)) := by
    refine flatMapWithInput hfilt ?_
    refine mapWithInput
      (unary_range' (unary_add' ((length_list encNat).comp (by fun_prop)) (const 1))) ?_
    refine (takeUnary encNat).comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
  exact (ComputableInPolyTime.cons (encList encNat)).comp ((const []).prod hflat)

private theorem computableInPolyTime_longestPrefSuf :
    ComputableInPolyTime (fun p : (EncDSA × ℕ) × List ℕ => longestPrefSuf p.1.1 p.1.2 p.2)
      (encPair (encPair encEncDSA encNat) (encList encNat)) (encList encNat) := by
  unfold longestPrefSuf
  have hsufs : ComputableInPolyTime
      (fun p : (EncDSA × ℕ) × List ℕ => (List.range (p.2.length + 1)).map fun i => p.2.drop i)
      (encPair (encPair encEncDSA encNat) (encList encNat)) (encList (encList encNat)) := by
    refine mapWithInput
      (unary_range' (unary_add' ((length_list encNat).comp (by fun_prop)) (const 1))) ?_
    refine (dropUnary (encA := encNat) (encL := encList encNat)).comp
      (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
  have hfind : ComputableInPolyTime
      (fun p : (EncDSA × ℕ) × List ℕ =>
        ((List.range (p.2.length + 1)).map fun i => p.2.drop i).find? fun b =>
          decide (b ∈ outPrefs p.1.1 p.1.2))
      (encPair (encPair encEncDSA encNat) (encList encNat)) (encOption (encList encNat)) :=
    findWithInput hsufs
      (decide_mem (computableInPolyTime_outPrefs.comp (by fun_prop)) (by fun_prop))
  exact optionGetDWithInput hfind (const [])

private theorem computableInPolyTime_trackStep {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → EncDSA} {t : γ → (ℕ × List ℕ) × Bool} {a : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encEncDSA)
    (ht : ComputableInPolyTime t encIn encTrackState)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun p => trackStep (w p) (t p) (a p)) encIn encTrackState := by
  unfold trackStep
  have ht1 : ComputableInPolyTime (fun p => (t p).1) encIn (encPair encNat (encList encNat)) :=
    fst' ht
  have hq : ComputableInPolyTime (fun p => (t p).1.1) encIn encNat := fst' ht1
  have hβ : ComputableInPolyTime (fun p => if (t p).2 then [] else (t p).1.2)
      encIn (encList encNat) :=
    ComputableInPolyTime.ite (snd' ht) (const (encOut := encList encNat) []) (snd' ht1)
  have haList : ComputableInPolyTime (fun p => [a p]) encIn (encList encNat) :=
    cons' (unary_to_binary.comp ha) (const (encOut := encList encNat) [])
  have hcand : ComputableInPolyTime (fun p => (if (t p).2 then [] else (t p).1.2) ++ [a p])
      encIn (encList encNat) :=
    (listAppend encNat).comp (hβ.prod haList)
  have hβ' : ComputableInPolyTime
      (fun p => longestPrefSuf (w p) (t p).1.1 ((if (t p).2 then [] else (t p).1.2) ++ [a p]))
      encIn (encList encNat) :=
    computableInPolyTime_longestPrefSuf.comp ((hw.prod hq).prod hcand)
  have hfind : ComputableInPolyTime
      (fun p => (w p).transitions.find? fun tr =>
        decide (tr.1.1 = (t p).1.1) &&
        decide (tr.1.2 = longestPrefSuf (w p) (t p).1.1
          ((if (t p).2 then [] else (t p).1.2) ++ [a p])))
      encIn (encOption encTrans) := by
    have hf1 : ComputableInPolyTime (fun x : γ × ((ℕ × List ℕ) × ℕ) => x.1)
        (encPair encIn encTrans) encIn := fst encIn encTrans
    have htr : ComputableInPolyTime (fun x : γ × ((ℕ × List ℕ) × ℕ) => x.2)
        (encPair encIn encTrans) encTrans := snd encIn encTrans
    have htr1 : ComputableInPolyTime (fun x : γ × ((ℕ × List ℕ) × ℕ) => x.2.1)
        (encPair encIn encTrans) (encPair encNat (encList encNat)) := fst' htr
    exact findWithInput (encEncDSA_transitions_polyTime hw)
      (bool_and' (decide_eq' (fst' htr1) (hq.comp hf1))
        (decide_eq' (snd' htr1) (hβ'.comp hf1)))
  have hnone : ComputableInPolyTime
      (fun p =>
        let β' := longestPrefSuf (w p) (t p).1.1 ((if (t p).2 then [] else (t p).1.2) ++ [a p])
        if β'.isEmpty then (((t p).1.1, []), true) else (((t p).1.1, β'), false))
      encIn encTrackState := by
    have hn1 : ComputableInPolyTime (fun p => (((t p).1.1, ([] : List ℕ)), true))
        encIn encTrackState :=
      (hq.prod (const (encOut := encList encNat) [])).prod (const (encOut := encBool) true)
    have hn2 : ComputableInPolyTime
        (fun p => (((t p).1.1,
          longestPrefSuf (w p) (t p).1.1 ((if (t p).2 then [] else (t p).1.2) ++ [a p])), false))
        encIn encTrackState :=
      (hq.prod hβ').prod (const (encOut := encBool) false)
    exact ComputableInPolyTime.ite ((listIsEmpty' encNat).comp hβ') hn1 hn2
  have hsome : ComputableInPolyTime
      (fun x : γ × ((ℕ × List ℕ) × ℕ) => ((x.2.2, ([] : List ℕ)), false))
      (encPair encIn encTrans) encTrackState :=
    ((snd' (snd encIn encTrans)).prod (const (encOut := encList encNat) [])).prod
      (const (encOut := encBool) false)
  exact optionElimWithInput hfind hnone hsome

private theorem computableInPolyTime_trackStates :
    ComputableInPolyTime trackStates encEncDSA (encList encTrackState) := by
  unfold trackStates
  have hacc : ComputableInPolyTime (fun w : EncDSA => w.accept) encEncDSA encBits :=
    encEncDSA_accept_polyTime .id'
  refine flatMapWithInput (unary_range' (length_bits_comp hacc)) ?_
  have hw : ComputableInPolyTime (fun p : EncDSA × ℕ => p.1)
      (encPair encEncDSA encUnary) encEncDSA := fst encEncDSA encUnary
  have hq : ComputableInPolyTime (fun p : EncDSA × ℕ => p.2)
      (encPair encEncDSA encUnary) encNat := unary_to_binary.comp (snd encEncDSA encUnary)
  have hprefs : ComputableInPolyTime (fun p : EncDSA × ℕ => outPrefs p.1 p.2)
      (encPair encEncDSA encUnary) (encList (encList encNat)) :=
    computableInPolyTime_outPrefs.comp (hw.prod hq)
  have hhead : ComputableInPolyTime
      (fun p : EncDSA × ℕ => ((p.2, ([] : List ℕ)), true))
      (encPair encEncDSA encUnary) encTrackState :=
    (hq.prod (const (encOut := encList encNat) [])).prod (const (encOut := encBool) true)
  have htail : ComputableInPolyTime
      (fun p : EncDSA × ℕ => (outPrefs p.1 p.2).map fun b => ((p.2, b), false))
      (encPair encEncDSA encUnary) (encList encTrackState) := by
    refine mapWithInput hprefs ?_
    exact ((hq.comp (fst (encPair encEncDSA encUnary) (encList encNat))).prod
      (snd (encPair encEncDSA encUnary) (encList encNat))).prod (const (encOut := encBool) false)
  exact cons' hhead htail

private theorem computableInPolyTime_trackAccept :
    ComputableInPolyTime (fun p : EncDSA × ((ℕ × List ℕ) × Bool) => trackAccept p.1 p.2)
      (encPair encEncDSA encTrackState) encBool := by
  unfold trackAccept
  have hzip : ComputableInPolyTime
      (fun p : EncDSA × ((ℕ × List ℕ) × Bool) => p.1.accept.zipIdx)
      (encPair encEncDSA encTrackState) (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp (bitsToList.comp (by fun_prop))
  have h3 : ComputableInPolyTime
      (fun p : EncDSA × ((ℕ × List ℕ) × Bool) =>
        p.1.accept.zipIdx.any fun bi => bi.1 && decide (bi.2 = p.2.1.1))
      (encPair encEncDSA encTrackState) encBool := by
    refine anyWithInput hzip ?_
    exact bool_and' (by fun_prop) (decide_eq' (unary_to_binary.comp (by fun_prop)) (by fun_prop))
  exact bool_and' (bool_and' (bool_not.comp (by fun_prop))
    ((listIsEmpty' encNat).comp (by fun_prop))) h3

private theorem computableInPolyTime_prodStates :
    ComputableInPolyTime (fun p : EncDFA × EncDSA => prodStates p.1 p.2)
      (encPair encEncDFA encEncDSA) (encList encProdState) := by
  unfold prodStates
  refine flatMapWithInput (unary_range' ((length_list (encList encNat)).comp (by fun_prop))) ?_
  refine mapWithInput (computableInPolyTime_trackStates.comp (by fun_prop)) ?_
  refine ComputableInPolyTime.prod ?_ ?_ <;> fun_prop

private theorem computableInPolyTime_prodInit :
    ComputableInPolyTime (fun p : EncDFA × EncDSA => prodInit p.1 p.2)
      (encPair encEncDFA encEncDSA) (encList encProdState) := by
  unfold prodInit
  refine filterWithInput computableInPolyTime_prodStates (bool_and' ?_ ?_)
  · exact decide_eq' (unary_to_binary.comp (by fun_prop)) (by fun_prop)
  · refine decide_eq' (by fun_prop) ?_
    refine ComputableInPolyTime.prod (ComputableInPolyTime.prod ?_ (const [])) (const false)
    fun_prop

private theorem computableInPolyTime_prodStepMatch_gen {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → EncDFA} {w : γ → EncDSA}
    {p r : γ → ℕ × ((ℕ × List ℕ) × Bool)} {a : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encEncDFA)
    (hw : ComputableInPolyTime w encIn encEncDSA)
    (hp : ComputableInPolyTime p encIn encProdState)
    (hr : ComputableInPolyTime r encIn encProdState)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime
      (fun x => decide (dfaStepNat (M x) (r x).1 (a x) = (p x).1) &&
                decide (trackStep (w x) (r x).2 (a x) = (p x).2))
      encIn encBool := by
  have hdfa : ComputableInPolyTime (fun x => dfaStepNat (M x) (r x).1 (a x)) encIn encNat := by
    unfold dfaStepNat
    exact listGetDWithInput
      (listGetDWithInput (encEncDFA_transitions_polyTime hM) (fst' hr) []) ha 0
  have h1 : ComputableInPolyTime (fun x => decide (dfaStepNat (M x) (r x).1 (a x) = (p x).1))
      encIn encBool :=
    decide_eq' hdfa (unary_to_binary.comp' (fst' hp))
  have hts : ComputableInPolyTime (fun x => trackStep (w x) (r x).2 (a x)) encIn encTrackState :=
    computableInPolyTime_trackStep hw (snd' hr) ha
  have h2a := decide_eq' (fst' (fst' hts)) (fst' (fst' (snd' hp)))
  have h2b := decide_eq' (snd' (fst' hts)) (snd' (fst' (snd' hp)))
  have h2c := decide_eq' (snd' hts) (snd' (snd' hp))
  have h2 : ComputableInPolyTime (fun x => decide (trackStep (w x) (r x).2 (a x) = (p x).2))
      encIn encBool :=
    (bool_and' (bool_and' h2a h2b) h2c).of_enc_eq fun x => congrArg encBool <| by
      cases trackStep (w x) (r x).2 (a x) with
      | mk ql1 b1 =>
        cases ql1 with
        | mk q1 l1 =>
          cases (p x).2 with
          | mk ql2 b2 =>
            cases ql2 with
            | mk q2 l2 =>
              by_cases hq : q1 = q2 <;> by_cases hl : l1 = l2 <;> by_cases hb : b1 = b2 <;>
                simp [hq, hl, hb]
  exact bool_and' h1 h2

private theorem computableInPolyTime_prodStepMatch :
    ComputableInPolyTime
      (fun x : (((EncDFA × EncDSA) × (ℕ × ((ℕ × List ℕ) × Bool))) ×
          (ℕ × ((ℕ × List ℕ) × Bool))) × ℕ =>
        decide (dfaStepNat x.1.1.1.1 x.1.2.1 x.2 = x.1.1.2.1) &&
        decide (trackStep x.1.1.1.2 x.1.2.2 x.2 = x.1.1.2.2))
      (encPair (encPair (encPair (encPair encEncDFA encEncDSA) encProdState) encProdState) encUnary)
      encBool := by
  let encA := encPair encEncDFA encEncDSA
  let encB := encPair encA encProdState
  let encC := encPair encB encProdState
  have hx1 := fst encC encUnary
  have hB := fst' hx1
  have hA := fst' hB
  exact computableInPolyTime_prodStepMatch_gen (fst' hA) (snd' hA) (snd' hB) (snd' hx1)
    (snd encC encUnary)

private theorem computableInPolyTime_prodStep :
    ComputableInPolyTime
      (fun p : (EncDFA × EncDSA) × List (ℕ × ((ℕ × List ℕ) × Bool)) => prodStep p.1.1 p.1.2 p.2)
      (encPair (encPair encEncDFA encEncDSA) (encList encProdState)) (encList encProdState) := by
  unfold prodStep
  let encA := encPair encEncDFA encEncDSA
  let encP0 := encPair encA (encList encProdState)
  let encP1 := encPair encP0 encProdState
  refine filterWithInput (computableInPolyTime_prodStates.comp (fst encA (encList encProdState)))
    (bool_or' ?_ ?_)
  · exact ComputableInPolyTime.contains (snd' (fst encP0 encProdState)) (snd encP0 encProdState)
  · refine anyWithInput (snd' (fst encP0 encProdState)) ?_
    let encY := encPair encP1 encProdState
    have hP1 : ComputableInPolyTime
        (fun y : (((EncDFA × EncDSA) × List (ℕ × ((ℕ × List ℕ) × Bool))) ×
            (ℕ × ((ℕ × List ℕ) × Bool))) × (ℕ × ((ℕ × List ℕ) × Bool)) => y.1)
        encY encP1 := fst encP1 encProdState
    have hA : ComputableInPolyTime
        (fun y : (((EncDFA × EncDSA) × List (ℕ × ((ℕ × List ℕ) × Bool))) ×
            (ℕ × ((ℕ × List ℕ) × Bool))) × (ℕ × ((ℕ × List ℕ) × Bool)) => y.1.1.1)
        encY encA := fst' (fst' hP1)
    have hpar : ComputableInPolyTime
        (fun y : (((EncDFA × EncDSA) × List (ℕ × ((ℕ × List ℕ) × Bool))) ×
            (ℕ × ((ℕ × List ℕ) × Bool))) × (ℕ × ((ℕ × List ℕ) × Bool)) =>
          ((y.1.1.1, y.1.2), y.2))
        encY (encPair (encPair encA encProdState) encProdState) :=
      (hA.prod (snd' hP1)).prod (snd encP1 encProdState)
    have hα : ComputableInPolyTime
        (fun y : (((EncDFA × EncDSA) × List (ℕ × ((ℕ × List ℕ) × Bool))) ×
            (ℕ × ((ℕ × List ℕ) × Bool))) × (ℕ × ((ℕ × List ℕ) × Bool)) =>
          List.range (y.1.1.1.1.transitions.headD []).length)
        encY (encList encUnary) :=
      unary_range' ((length_list encNat).comp
        (listHeadDWithInput (encEncDFA_transitions_polyTime (fst' hA))
          (const (encOut := encList encNat) [])))
    exact (anyWith computableInPolyTime_prodStepMatch hpar hα).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_prodReach :
    ComputableInPolyTime (fun p : EncDFA × EncDSA => prodReach p.1 p.2)
      (encPair encEncDFA encEncDSA) (encList encProdState) := by
  unfold prodReach
  exact ComputableInPolyTime.iterateWith
    .id'
    ((length_list encProdState).comp computableInPolyTime_prodStates)
    computableInPolyTime_prodInit
    computableInPolyTime_prodStep
    computableInPolyTime_prodStates.polyBounded_length
    (fun p i _ => length_encList_sublist encProdState (prodStep_iter_sublist p.1 p.2 i))

private theorem computableInPolyTime_dfaEquivDSA :
    ComputableInPolyTime (fun p : EncDFA × EncDSA => dfaEquivDSA p.1 p.2)
      (encPair encEncDFA encEncDSA) encBool := by
  unfold dfaEquivDSA
  refine allWithInput computableInPolyTime_prodReach (decide_eq' (encB := encBool) ?_ ?_)
  · refine (bitsGetD false).comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop
  · refine computableInPolyTime_trackAccept.comp (ComputableInPolyTime.prod ?_ ?_) <;> fun_prop

/-- Native multi-tape polynomial-time certificate for `dsaMinCheck`. -/
theorem computableInPolyTime_dsaMinCheck :
    ComputableInPolyTime dsaMinCheck (encPair encDSAMinInstance encEncDSA) encBool := by
  unfold dsaMinCheck
  have hM : ComputableInPolyTime (fun p : DSAMinInstance × EncDSA => p.1.dfa)
      (encPair encDSAMinInstance encEncDSA) encEncDFA := by fun_prop
  have hk : ComputableInPolyTime (fun p : DSAMinInstance × EncDSA => p.1.k)
      (encPair encDSAMinInstance encEncDSA) encNat := by fun_prop
  have hw : ComputableInPolyTime (fun p : DSAMinInstance × EncDSA => p.2)
      (encPair encDSAMinInstance encEncDSA) encEncDSA := by fun_prop
  have hrows : ComputableInPolyTime (fun p : DSAMinInstance × EncDSA => p.1.dfa.transitions.length)
      (encPair encDSAMinInstance encEncDSA) encUnary :=
    (length_list (encList encNat)).comp (encEncDFA_transitions_polyTime hM)
  have hcols : ComputableInPolyTime
      (fun p : DSAMinInstance × EncDSA => (p.1.dfa.transitions.headD []).length)
      (encPair encDSAMinInstance encEncDSA) encUnary :=
    (length_list encNat).comp (listHeadDWithInput (encEncDFA_transitions_polyTime hM) (const []))
  have hdfaSz := unary_add' hrows (unary_mul' (unary_mul' (const 2) hrows) hcols)
  exact bool_and'
    (bool_and' (computableInPolyTime_encDFAValidBool.comp hM) (binary_lt.comp ((const 0).prod hk)))
    (bool_or' (binary_le' (unary_to_binary.comp hdfaSz) hk)
      (bool_and'
        (bool_and' (computableInPolyTime_encDSAValidBool.comp
            ((encEncDFA_alphabetSize_polyTime hM).prod hw))
          (binary_le' (unary_to_binary.comp (computableInPolyTime_dsaListSize.comp hw)) hk))
        (computableInPolyTime_dfaEquivDSA.comp (hM.prod hw))))

/-- **Theorem 4 (NP membership, `thm:np-complete`, `main.tex:1798-1804`)**:
`DSAMinimization` belongs to `Cslib.Complexity.NP encDSAMinInstance`. -/
theorem DSAMinimization_mem_NP :
    DSAMinimization ∈ Cslib.Complexity.NP encDSAMinInstance :=
  Cslib.Complexity.mem_NP_of_check decEncDSA computableInPolyTime_dsaMinCheck
    dsaMinCheck_sound dsaMinCheck_complete

end Papers.arxiv_2410_22761
