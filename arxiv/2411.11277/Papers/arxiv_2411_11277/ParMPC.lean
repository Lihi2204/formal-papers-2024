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
public import Papers.arxiv_2411_11277.MWU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel MPC Composition Combinator

This module provides fixed-width slot packing (`packSlot` / `packSlots`), sparse tagged message
bundling (`encodeTagged` / `packSparse`), and the parallel MPC execution combinator
(`parRound` / `parSteps`), enabling `G` independent deterministic or randomized `R`-round MPC
protocols to run simultaneously in `R` rounds under `WithinStrictBandwidth`.

## Main definitions

- `packSlot`, `unpackSlot`, `packSlots`, `unpackSlots`: Fixed-width multi-slot bitstring storage.
- `encodeTagged`, `decodeTagged`, `packSparse`, `unpackSparse`: Sparse length-prefixed message
  bundling emitting zero bits for non-communicating machine pairs.
- `parRound`, `parSteps`: Parallel execution of `G` independent MPC protocols.

## Main results

- `bind_eq_pure_of_mem_support`, `bind_eq_const_of_support`: `PMF.bind` support characterization.
- `parRound_spec`, `parSteps_spec_pure`: Exact deterministic execution and strict symmetric
  bandwidth bound for parallel MPC execution.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Probability.PMF

/-! ### Fixed-Width Slot Packing and Sparse Tagged Message Bundling -/

/-- Pack a variable-length bitstring `bs` (of length `≤ slotB`) into a fixed-width chunk of
length `wLen + slotB`. -/
@[expose] def packSlot (wLen slotB : ℕ) (bs : List Bool) : List Bool :=
  encodeNat wLen bs.length ++ bs ++ List.replicate (slotB - bs.length) false

/-- Unpack a bitstring stored by `packSlot`. -/
@[expose] def unpackSlot (wLen : ℕ) (chunk : List Bool) : List Bool :=
  let len := decodeNat (chunk.take wLen)
  (chunk.drop wLen).take len

/-- Exact length of `packSlot` when `bs.length ≤ slotB`. -/
theorem length_packSlot {wLen slotB : ℕ} {bs : List Bool} (hbs : bs.length ≤ slotB) :
    (packSlot wLen slotB bs).length = wLen + slotB := by
  simp only [packSlot, List.length_append, length_encodeNat, List.length_replicate]
  omega

/-- Exact round-trip decoding of `packSlot`. -/
theorem unpackSlot_packSlot {wLen slotB : ℕ} {bs : List Bool}
    (hbs : bs.length ≤ slotB) (hw : slotB < 2 ^ wLen) :
    unpackSlot wLen (packSlot wLen slotB bs) = bs := by
  unfold unpackSlot packSlot
  simp only [List.append_assoc]
  rw [List.take_left' (length_encodeNat wLen bs.length),
    List.drop_left' (length_encodeNat wLen bs.length),
    decodeNat_encodeNat (lt_of_le_of_lt hbs hw),
    List.take_left' rfl]

/-- Pack `G` variable-length bitstrings into `G * (wLen + slotB)` bits. -/
@[expose] def packSlots (G wLen slotB : ℕ) (f : Fin G → List Bool) : List Bool :=
  encodeVec (fun g : Fin G ↦ packSlot wLen slotB (f g))

/-- Unpack slot `g` from `packSlots`. -/
@[expose] def unpackSlots (G wLen slotB : ℕ) (bits : List Bool) (g : Fin G) : List Bool :=
  unpackSlot wLen (decodeVec G (wLen + slotB) bits g)

/-- Exact length of `packSlots`. -/
theorem length_packSlots {G wLen slotB : ℕ} {f : Fin G → List Bool}
    (hf : ∀ g, (f g).length ≤ slotB) :
    (packSlots G wLen slotB f).length = G * (wLen + slotB) :=
  length_encodeVec (fun g ↦ length_packSlot (hf g))

/-- Exact round-trip decoding of `packSlots`. -/
theorem unpackSlots_packSlots {G wLen slotB : ℕ} {f : Fin G → List Bool}
    (hf : ∀ g, (f g).length ≤ slotB) (hw : slotB < 2 ^ wLen) (g : Fin G) :
    unpackSlots G wLen slotB (packSlots G wLen slotB f) g = f g := by
  unfold unpackSlots packSlots
  rw [decodeVec_encodeVec (fun h ↦ length_packSlot (hf h)) g]
  exact unpackSlot_packSlot (hf g) hw

/-- Encode a list of `(tag, payload)` records as concatenated fixed-header records. -/
@[expose] def encodeTagged (wG wLen : ℕ) : List (ℕ × List Bool) → List Bool
  | [] => []
  | (g, bs) :: rest =>
    encodeNat wG g ++ encodeNat wLen bs.length ++ bs ++ encodeTagged wG wLen rest

/-- Decode a bitstring produced by `encodeTagged` (requires `1 ≤ wG + wLen` for termination). -/
@[expose] def decodeTagged (wG wLen : ℕ) (hpos : 1 ≤ wG + wLen) (bits : List Bool) :
    List (ℕ × List Bool) :=
  if bits.length < wG + wLen then []
  else
    let g := decodeNat (bits.take wG)
    let r1 := bits.drop wG
    let len := decodeNat (r1.take wLen)
    let r2 := r1.drop wLen
    let payload := r2.take len
    let rest := r2.drop len
    (g, payload) :: decodeTagged wG wLen hpos rest
termination_by bits.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Exact round-trip decoding of `encodeTagged`. -/
theorem decodeTagged_encodeTagged (wG wLen : ℕ) (hpos : 1 ≤ wG + wLen)
    (l : List (ℕ × List Bool))
    (hg : ∀ p ∈ l, p.1 < 2 ^ wG) (hlen : ∀ p ∈ l, p.2.length < 2 ^ wLen) :
    decodeTagged wG wLen hpos (encodeTagged wG wLen l) = l := by
  induction l with
  | nil =>
    rw [encodeTagged]
    unfold decodeTagged
    have hlt : ([] : List Bool).length < wG + wLen := by simp; omega
    simp only [hlt, ↓reduceIte]
  | cons p rest ih =>
    rcases p with ⟨g, bs⟩
    rw [encodeTagged]
    unfold decodeTagged
    have hge : ¬ (encodeNat wG g ++ encodeNat wLen bs.length ++ bs ++
        encodeTagged wG wLen rest).length < wG + wLen := by
      simp only [List.length_append, length_encodeNat]
      omega
    simp only [hge, ↓reduceIte]
    simp only [List.append_assoc]
    have h1 := length_encodeNat wG g
    have h2 := length_encodeNat wLen bs.length
    have hg0 : g < 2 ^ wG := hg (g, bs) (List.mem_cons_self ..)
    have hl0 : bs.length < 2 ^ wLen := hlen (g, bs) (List.mem_cons_self ..)
    rw [List.take_left' h1, List.drop_left' h1,
      List.take_left' h2, List.drop_left' h2,
      decodeNat_encodeNat hg0, decodeNat_encodeNat hl0,
      List.take_left' rfl, List.drop_left' rfl,
      ih (fun q hq ↦ hg q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hlen q (List.mem_cons_of_mem _ hq))]

/-- Exact length of `encodeTagged` when every payload is nonempty. -/
theorem length_encodeTagged_le (wG wLen : ℕ) (l : List (ℕ × List Bool))
    (hne : ∀ p ∈ l, 1 ≤ p.2.length) :
    (encodeTagged wG wLen l).length ≤ (wG + wLen + 1) * (l.map (fun p ↦ p.2.length)).sum := by
  induction l with
  | nil => simp [encodeTagged]
  | cons p rest ih =>
    rcases p with ⟨g, bs⟩
    have h1 : 1 ≤ bs.length := hne (g, bs) (List.mem_cons_self ..)
    have hrest := ih (fun q hq ↦ hne q (List.mem_cons_of_mem _ hq))
    simp only [encodeTagged, List.length_append, length_encodeNat, List.map_cons, List.sum_cons]
    have hmul : wG + wLen + bs.length ≤ (wG + wLen + 1) * bs.length := by
      have : wG + wLen ≤ (wG + wLen) * bs.length := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    linarith

/-- Bundle `Fin G → List Bool` sparsely: only nonempty payloads are emitted. -/
@[expose] def packSparse {G : ℕ} (wG wLen : ℕ) (f : Fin G → List Bool) : List Bool :=
  encodeTagged wG wLen
    (((List.finRange G).filter (fun g ↦ !((f g).isEmpty))).map (fun g ↦ (g.val, f g)))

/-- Unpack slot `g` from `packSparse`. -/
@[expose] def unpackSparse (G wG wLen : ℕ) (hpos : 1 ≤ wG + wLen) (bits : List Bool)
    (g : Fin G) : List Bool :=
  match (decodeTagged wG wLen hpos bits).find? (fun p ↦ p.1 == g.val) with
  | some p => p.2
  | none => []

/-- Length bound of `packSparse`: at most `(wG + wLen + 1) * ∑ g, (f g).length` (and `0` if all
payloads are empty). -/
theorem length_packSparse_le {G : ℕ} (wG wLen : ℕ) (f : Fin G → List Bool) :
    (packSparse wG wLen f).length ≤ (wG + wLen + 1) * ∑ g : Fin G, (f g).length := by
  unfold packSparse
  let l := ((List.finRange G).filter (fun g ↦ !((f g).isEmpty))).map (fun g ↦ (g.val, f g))
  have hne : ∀ p ∈ l, 1 ≤ p.2.length := by
    intro p hp
    simp only [l, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp
    rcases hp with ⟨g, hg, rfl⟩
    cases hfg : f g with
    | nil => simp [hfg] at hg
    | cons _ _ => simp
  have hle := length_encodeTagged_le wG wLen l hne
  have hsum_le : (l.map (fun p ↦ p.2.length)).sum ≤ ∑ g : Fin G, (f g).length := by
    have hmap : l.map (fun p ↦ p.2.length) =
        ((List.finRange G).filter (fun g ↦ !((f g).isEmpty))).map (fun g ↦ (f g).length) := by
      simp [l, List.map_map, Function.comp_def]
    rw [hmap]
    have hsub : ∀ xs : List (Fin G),
        ((xs.filter (fun g ↦ !((f g).isEmpty))).map (fun g ↦ (f g).length)).sum ≤
          (xs.map (fun g ↦ (f g).length)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · omega
    have hfin : ((List.finRange G).map (fun g ↦ (f g).length)).sum = ∑ g : Fin G, (f g).length := by
      rw [← Fin.sum_univ_def]
    exact (hsub (List.finRange G)).trans hfin.le
  exact hle.trans (Nat.mul_le_mul_left _ hsum_le)

/-- Exact round-trip decoding of `packSparse`. -/
theorem unpackSparse_packSparse {G wG wLen : ℕ} (hpos : 1 ≤ wG + wLen)
    {f : Fin G → List Bool} (hG : G ≤ 2 ^ wG) (hf : ∀ g, (f g).length < 2 ^ wLen) (g : Fin G) :
    unpackSparse G wG wLen hpos (packSparse wG wLen f) g = f g := by
  unfold unpackSparse packSparse
  let active := (List.finRange G).filter (fun h ↦ !((f h).isEmpty))
  let l := active.map (fun h ↦ (h.val, f h))
  have hg : ∀ p ∈ l, p.1 < 2 ^ wG := by
    intro p hp
    simp only [l, List.mem_map] at hp
    rcases hp with ⟨h, _, rfl⟩
    exact lt_of_lt_of_le h.isLt hG
  have hl : ∀ p ∈ l, p.2.length < 2 ^ wLen := by
    intro p hp
    simp only [l, List.mem_map] at hp
    rcases hp with ⟨h, _, rfl⟩
    exact hf h
  rw [decodeTagged_encodeTagged wG wLen hpos l hg hl]
  by_cases hemp : (f g).isEmpty
  · have hnil : f g = [] := List.isEmpty_iff.mp hemp
    have hnone : l.find? (fun p ↦ p.1 == g.val) = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp only [l, active, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp
      rcases hp with ⟨h, hh, rfl⟩
      simp only [beq_iff_eq]
      intro heq
      have : h = g := Fin.ext heq
      subst this
      simp [hemp] at hh
    rw [hnone, hnil]
  · have hmem : (g.val, f g) ∈ l := by
      simp only [l, active, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨g, by simp [hemp], rfl⟩
    have hnodup : (l.map Prod.fst).Nodup := by
      have h1 : l.map Prod.fst = active.map Fin.val := by simp [l, List.map_map, Function.comp_def]
      rw [h1]
      exact (List.Nodup.filter _ (List.nodup_finRange G)).map (fun _ _ h ↦ Fin.ext h)
    have hfind : l.find? (fun p ↦ p.1 == g.val) = some (g.val, f g) := by
      have hex : ∃ p, l.find? (fun q ↦ q.1 == g.val) = some p := by
        cases hfnd : l.find? (fun q ↦ q.1 == g.val) with
        | none =>
          have := List.find?_eq_none.mp hfnd (g.val, f g) hmem
          simp at this
        | some p => exact ⟨p, rfl⟩
      rcases hex with ⟨p, hp⟩
      have hp_mem : p ∈ l := List.mem_of_find?_eq_some hp
      have hp_eq : p.1 = g.val := by
        have := List.find?_some hp
        simpa using this
      simp only [l, List.mem_map] at hp_mem
      rcases hp_mem with ⟨h, _, rfl⟩
      have hhg : h = g := Fin.ext hp_eq
      subst hhg
      exact hp
    rw [hfind]

/-! ### Parallel MPC Execution Combinator (`parRound` / `parSteps`) -/

/-- Execute `G` independent MPC rounds simultaneously on `Fin m` machines using fixed-width slot
memory and sparse tagged message bundling. -/
@[expose] noncomputable def parRound {m : ℕ} (G wG wLen slotB : ℕ) (hpos : 1 ≤ wG + wLen)
    (r : Fin G → MPCRound m) : MPCRound m where
  Coin u := ∀ g : Fin G, (r g).Coin u
  coinDist u := pi (fun g ↦ (r g).coinDist u)
  send u mem c v :=
    packSparse wG wLen (fun g ↦ (r g).send u (unpackSlots G wLen slotB mem g) (c g) v)
  update v mem c inbox :=
    packSlots G wLen slotB (fun g ↦
      (r g).update v (unpackSlots G wLen slotB mem g) (c g)
        (fun u ↦ unpackSparse G wG wLen hpos (inbox u) g))

/-- Execute `G` independent `R`-round MPC round lists in parallel in `R` rounds. -/
@[expose] noncomputable def parSteps {m : ℕ} (G wG wLen slotB : ℕ) (hpos : 1 ≤ wG + wLen) :
    (R : ℕ) → (Fin G → List (MPCRound m)) → List (MPCRound m)
  | 0, _ => []
  | R + 1, rs =>
    let head : Fin G → MPCRound m := fun g ↦
      match rs g with
      | [] => localComputeRound m (fun _ mem ↦ mem)
      | r :: _ => r
    let tail : Fin G → List (MPCRound m) := fun g ↦
      match rs g with
      | [] => []
      | _ :: t => t
    parRound G wG wLen slotB hpos head :: parSteps G wG wLen slotB hpos R tail

/-- Exact round count of `parSteps`. -/
@[simp] theorem length_parSteps {m : ℕ} (G wG wLen slotB : ℕ) (hpos : 1 ≤ wG + wLen) (R : ℕ)
    (rs : Fin G → List (MPCRound m)) :
    (parSteps G wG wLen slotB hpos R rs).length = R := by
  induction R generalizing rs with
  | zero => rfl
  | succ R ih => simp [parSteps, ih]

/-- Helper: if `p.bind f = PMF.pure y` and `x ∈ p.support`, then `f x = PMF.pure y`. -/
theorem bind_eq_pure_of_mem_support {α β : Type*} {p : PMF α} {f : α → PMF β} {y : β}
    (hbind : p.bind f = PMF.pure y) {x : α} (hx : x ∈ p.support) :
    f x = PMF.pure y := by
  have hzero : ∀ z, z ≠ y → f x z = 0 := by
    intro z hzy
    have hz : (p.bind f) z = 0 := by rw [hbind, PMF.pure_apply]; simp [hzy]
    rw [PMF.bind_apply] at hz
    have hle : p x * f x z ≤ ∑' a, p a * f a z := le_tsum (fun a ↦ p a * f a z) x
    rw [hz, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left ((PMF.mem_support_iff p x).mp hx)
  have h1 : f x y = 1 := by
    have hsum := (f x).tsum_coe
    rw [tsum_eq_single y (fun z hzy ↦ hzero z hzy)] at hsum
    exact hsum
  ext z
  rw [PMF.pure_apply]
  by_cases hzy : z = y
  · subst hzy; simp [h1]
  · simp [hzy, hzero z hzy]

/-- Helper: if `f a = y` for every `a ∈ p.support`, then `p.bind f = y` (for constant `PMF`). -/
theorem bind_eq_const_of_support {α β : Type*} {p : PMF α} {f : α → PMF β} {q : PMF β}
    (h : ∀ a ∈ p.support, f a = q) :
    p.bind f = q := by
  ext z
  rw [PMF.bind_apply]
  have hterm : ∀ a, p a * f a z = p a * q z := by
    intro a
    by_cases ha : a ∈ p.support
    · rw [h a ha]
    · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hp0]
  simp_rw [hterm, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- Single-step strict bandwidth and next-memory preservation for `parRound`. -/
theorem parRound_spec {m G wG wLen slotB B : ℕ} (hpos : 1 ≤ wG + wLen)
    (hG : G ≤ 2 ^ wG) (hB_le : B ≤ slotB) (hslot_lt : slotB < 2 ^ wLen)
    (r : Fin G → MPCRound m) (mem : Fin G → Fin m → List Bool)
    (hmem : ∀ g u, (mem g u).length ≤ B)
    (hbw : ∀ g, ∀ c : (u : Fin m) → (r g).Coin u, (∀ u, c u ∈ ((r g).coinDist u).support) →
      (∀ u, ∑ v : Fin m, ((r g).send u (mem g u) (c u) v).length ≤ B) ∧
      (∀ v, ∑ u : Fin m, ((r g).send u (mem g u) (c u) v).length ≤ B) ∧
      (∀ v, ((r g).nextMem (mem g) c v).length ≤ B)) :
    let packed : Fin m → List Bool := fun u ↦ packSlots G wLen slotB (fun g ↦ mem g u)
    let P := parRound G wG wLen slotB hpos r
    ∀ c : (u : Fin m) → P.Coin u, (∀ u, c u ∈ (P.coinDist u).support) →
      (∀ u, ∑ v : Fin m, (P.send u (packed u) (c u) v).length ≤ (wG + wLen + 1) * G * B) ∧
      (∀ v, ∑ u : Fin m, (P.send u (packed u) (c u) v).length ≤ (wG + wLen + 1) * G * B) ∧
      (P.nextMem packed c =
        fun v ↦ packSlots G wLen slotB (fun g ↦ (r g).nextMem (mem g) (fun u ↦ c u g) v)) := by
  intro packed P c hc
  have hmem_slot : ∀ u g, (mem g u).length ≤ slotB := fun u g ↦ (hmem g u).trans hB_le
  have hunpack : ∀ u g, unpackSlots G wLen slotB (packed u) g = mem g u := fun u g ↦
    unpackSlots_packSlots (hmem_slot u) hslot_lt g
  have hcg : ∀ g u, c u g ∈ ((r g).coinDist u).support := fun g u ↦
    (mem_support_pi_iff (fun g' ↦ (r g').coinDist u) (c u)).mp (hc u) g
  have hnext_eq : P.nextMem packed c =
      fun v ↦ packSlots G wLen slotB (fun g ↦ (r g).nextMem (mem g) (fun u ↦ c u g) v) := by
    funext v
    rw [MPCRound.nextMem_apply]; simp only [P, parRound, hunpack]
    congr 1
    funext g
    congr 1
    funext u
    have hmsg_lt : ∀ g', ((r g').send u (mem g' u) (c u g') v).length < 2 ^ wLen := by
      intro g'
      have h1 := (hbw g' (fun x ↦ c x g') (hcg g')).1 u
      have h2 : ((r g').send u (mem g' u) (c u g') v).length ≤ B :=
        (Finset.single_le_sum (f := fun v' ↦ ((r g').send u (mem g' u) (c u g') v').length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans h1
      omega
    exact unpackSparse_packSparse hpos hG hmsg_lt g
  refine ⟨?_, ?_, hnext_eq⟩
  · intro u
    calc
      ∑ v : Fin m, (P.send u (packed u) (c u) v).length
          ≤ ∑ v : Fin m, (wG + wLen + 1) * ∑ g : Fin G,
              ((r g).send u (mem g u) (c u g) v).length := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            simp only [P, parRound, hunpack]
            exact length_packSparse_le wG wLen _
      _ = (wG + wLen + 1) * ∑ g : Fin G, ∑ v : Fin m,
            ((r g).send u (mem g u) (c u g) v).length := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (wG + wLen + 1) * ∑ _g : Fin G, B := by
            refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun g _ ↦ ?_)
            exact (hbw g (fun x ↦ c x g) (hcg g)).1 u
      _ = (wG + wLen + 1) * G * B := by simp [Nat.mul_assoc]
  · intro v
    calc
      ∑ u : Fin m, (P.send u (packed u) (c u) v).length
          ≤ ∑ u : Fin m, (wG + wLen + 1) * ∑ g : Fin G,
              ((r g).send u (mem g u) (c u g) v).length := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            simp only [P, parRound, hunpack]
            exact length_packSparse_le wG wLen _
      _ = (wG + wLen + 1) * ∑ g : Fin G, ∑ u : Fin m,
            ((r g).send u (mem g u) (c u g) v).length := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (wG + wLen + 1) * ∑ _g : Fin G, B := by
            refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun g _ ↦ ?_)
            exact (hbw g (fun x ↦ c x g) (hcg g)).2.1 v
      _ = (wG + wLen + 1) * G * B := by simp [Nat.mul_assoc]

/-- Multi-step deterministic execution and strict symmetric bandwidth theorem for `parSteps`:
running `G` independent `R`-round MPC protocols in parallel whose runs are `PMF.pure (res g)`
produces `PMF.pure (fun u ↦ packSlots G wLen slotB (fun g ↦ res g u))` under strict symmetric
bandwidth `max (G * (wLen + slotB)) ((wG + wLen + 1) * G * B)`. -/
theorem parSteps_spec_pure {m G wG wLen slotB B R : ℕ} (hpos : 1 ≤ wG + wLen)
    (hG : G ≤ 2 ^ wG) (hB_le : B ≤ slotB) (hslot_lt : slotB < 2 ^ wLen)
    (rs : Fin G → List (MPCRound m)) (hlen : ∀ g, (rs g).length = R)
    (mem res : Fin G → Fin m → List Bool)
    (hrun : ∀ g, runSteps (rs g) (mem g) = PMF.pure (res g))
    (hbw : ∀ g, WithinStrictBandwidth B (rs g) (mem g)) :
    let packed : Fin m → List Bool := fun u ↦ packSlots G wLen slotB (fun g ↦ mem g u)
    let packedRes : Fin m → List Bool := fun u ↦ packSlots G wLen slotB (fun g ↦ res g u)
    let P := parSteps G wG wLen slotB hpos R rs
    let Bpar := max (G * (wLen + slotB)) ((wG + wLen + 1) * G * B)
    runSteps P packed = PMF.pure packedRes ∧
    WithinStrictBandwidth Bpar P packed := by
  induction R generalizing rs mem with
  | zero =>
    intro packed packedRes P Bpar
    have hnil : ∀ g, rs g = [] := fun g ↦ List.eq_nil_of_length_eq_zero (hlen g)
    have hmem : ∀ g u, (mem g u).length ≤ B := fun g ↦ by
      have h := hbw g; rw [hnil g] at h; exact h
    have hres : ∀ g, mem g = res g := fun g ↦ by
      have h := hrun g; rw [hnil g, runSteps_nil] at h; exact pmf_pure_inj h
    refine ⟨?_, ?_⟩
    · simp only [P, parSteps, runSteps_nil, packed, packedRes]
      congr 1; funext u; congr 1; funext g; exact congrFun (hres g) u
    · simp only [P, parSteps, withinStrictBandwidth_nil_iff]
      intro u
      rw [length_packSlots (fun g ↦ (hmem g u).trans hB_le)]
      exact le_max_left _ _
  | succ R ih =>
    intro packed packedRes P Bpar
    have hcons : ∀ g, ∃ r t, rs g = r :: t := fun g ↦
      List.exists_cons_of_length_eq_add_one (hlen g)
    choose r_hd r_tl hrs_eq using hcons
    have hhd : (fun g ↦ match rs g with
        | [] => localComputeRound m (fun _ mem ↦ mem)
        | r :: _ => r) = r_hd := by
      funext g; rw [hrs_eq g]
    have htl : (fun g ↦ match rs g with
        | [] => []
        | _ :: t => t) = r_tl := by
      funext g; rw [hrs_eq g]
    have htl_len : ∀ g, (r_tl g).length = R := fun g ↦ by
      have := hlen g; rw [hrs_eq g, List.length_cons] at this; omega
    have hmem : ∀ g u, (mem g u).length ≤ B := fun g ↦ by
      have h := hbw g; rw [hrs_eq g] at h; exact h.1
    have hbw_hd : ∀ g, ∀ c : (u : Fin m) → (r_hd g).Coin u,
        (∀ u, c u ∈ ((r_hd g).coinDist u).support) →
        (∀ u, ∑ v : Fin m, ((r_hd g).send u (mem g u) (c u) v).length ≤ B) ∧
        (∀ v, ∑ u : Fin m, ((r_hd g).send u (mem g u) (c u) v).length ≤ B) ∧
        (∀ v, ((r_hd g).nextMem (mem g) c v).length ≤ B) := by
      intro g c hc
      have h := hbw g; rw [hrs_eq g] at h
      obtain ⟨hs, hr, hrest⟩ := h.2 c hc
      refine ⟨hs, hr, fun v ↦ ?_⟩
      cases htl_g : r_tl g with
      | nil => rw [htl_g] at hrest; exact hrest v
      | cons r' rs' => rw [htl_g] at hrest; exact hrest.1 v
    have hbw_par := parRound_spec hpos hG hB_le hslot_lt r_hd mem hmem hbw_hd
    refine ⟨?_, ?_⟩
    · simp only [P, parSteps, hhd, htl, runSteps_cons]
      refine bind_eq_const_of_support fun m' hm' ↦ ?_
      rw [MPCRound.step_eq_map, PMF.mem_support_map_iff] at hm'
      rcases hm' with ⟨c, hc_pi, rfl⟩
      have hcu : ∀ u, c u ∈ ((parRound G wG wLen slotB hpos r_hd).coinDist u).support :=
        (mem_support_pi_iff _ c).mp hc_pi
      obtain ⟨_, _, hnext⟩ := hbw_par c hcu
      rw [hnext]
      have hcg : ∀ g u, c u g ∈ ((r_hd g).coinDist u).support := fun g u ↦
        (mem_support_pi_iff (fun g' ↦ (r_hd g').coinDist u) (c u)).mp (hcu u) g
      have hrun' : ∀ g, runSteps (r_tl g) ((r_hd g).nextMem (mem g) (fun u ↦ c u g)) =
          PMF.pure (res g) := by
        intro g
        have hg := hrun g
        rw [hrs_eq g, runSteps_cons] at hg
        have hsupp : (r_hd g).nextMem (mem g) (fun u ↦ c u g) ∈
            ((r_hd g).step (mem g)).support := by
          rw [MPCRound.step_eq_map, PMF.mem_support_map_iff]
          exact ⟨fun u ↦ c u g, (mem_support_pi_iff _ _).mpr (hcg g), rfl⟩
        exact bind_eq_pure_of_mem_support hg hsupp
      have hbw' : ∀ g, WithinStrictBandwidth B (r_tl g)
          ((r_hd g).nextMem (mem g) (fun u ↦ c u g)) := by
        intro g
        have h := hbw g; rw [hrs_eq g] at h
        exact (h.2 (fun u ↦ c u g) (hcg g)).2.2
      exact (ih r_tl htl_len (fun g ↦ (r_hd g).nextMem (mem g) (fun u ↦ c u g)) hrun' hbw').1
    · simp only [P, parSteps, hhd, htl, withinStrictBandwidth_cons_iff]
      refine ⟨fun u ↦ ?_, fun c hc ↦ ?_⟩
      · rw [length_packSlots (fun g ↦ (hmem g u).trans hB_le)]
        exact le_max_left _ _
      · obtain ⟨hs, hr, hnext⟩ := hbw_par c hc
        refine ⟨fun u ↦ (hs u).trans (le_max_right _ _),
          fun v ↦ (hr v).trans (le_max_right _ _), ?_⟩
        rw [hnext]
        have hcg : ∀ g u, c u g ∈ ((r_hd g).coinDist u).support := fun g u ↦
          (mem_support_pi_iff (fun g' ↦ (r_hd g').coinDist u) (c u)).mp (hc u) g
        have hrun' : ∀ g, runSteps (r_tl g) ((r_hd g).nextMem (mem g) (fun u ↦ c u g)) =
            PMF.pure (res g) := by
          intro g
          have hg := hrun g
          rw [hrs_eq g, runSteps_cons] at hg
          have hsupp : (r_hd g).nextMem (mem g) (fun u ↦ c u g) ∈
              ((r_hd g).step (mem g)).support := by
            rw [MPCRound.step_eq_map, PMF.mem_support_map_iff]
            exact ⟨fun u ↦ c u g, (mem_support_pi_iff _ _).mpr (hcg g), rfl⟩
          exact bind_eq_pure_of_mem_support hg hsupp
        have hbw' : ∀ g, WithinStrictBandwidth B (r_tl g)
            ((r_hd g).nextMem (mem g) (fun u ↦ c u g)) := by
          intro g
          have h := hbw g; rw [hrs_eq g] at h
          exact (h.2 (fun u ↦ c u g) (hcg g)).2.2
        exact (ih r_tl htl_len (fun g ↦ (r_hd g).nextMem (mem g) (fun u ↦ c u g)) hrun' hbw').2


/-- `parSteps` preserves round-by-round determinism (`Subsingleton` coin types). -/
theorem parSteps_det {m G wG wLen slotB : ℕ} (hpos : 1 ≤ wG + wLen) (R : ℕ)
    (rs : Fin G → List (MPCRound m))
    (hdet : ∀ g r, r ∈ rs g → ∀ u, Subsingleton (r.Coin u)) :
    ∀ r ∈ parSteps G wG wLen slotB hpos R rs, ∀ u, Subsingleton (r.Coin u) := by
  induction R generalizing rs with
  | zero => intro r hr; simp [parSteps] at hr
  | succ R ih =>
    intro r hr u
    simp only [parSteps, List.mem_cons] at hr
    rcases hr with rfl | htail
    · change Subsingleton (∀ g : Fin G, _)
      have hsub : ∀ g : Fin G, Subsingleton ((match rs g with
        | [] => localComputeRound m (fun _ mem ↦ mem)
        | r :: _ => r).Coin u) := fun g ↦ by
        cases hrg : rs g with
        | nil => exact localComputeRound_det _ u
        | cons r0 _ => exact hdet g r0 (by simp [hrg]) u
      exact ⟨fun f g ↦ funext fun x ↦ @Subsingleton.elim _ (hsub x) (f x) (g x)⟩
    · refine ih _ (fun g r' hr' v ↦ ?_) r htail u
      cases hrg : rs g with
      | nil => simp [hrg] at hr'
      | cons _ tl =>
        simp only [hrg] at hr'
        exact hdet g r' (by simp [hrg, hr']) v

end Papers.arxiv_2411_11277

end
