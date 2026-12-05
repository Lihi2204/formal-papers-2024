module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.EulerTour
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM unsigned-offset bottom-up segment tree

This module implements and verifies a 1-indexed power-of-2 (`P = 2 ^ h`) bottom-up segment tree
in `Cslib.WordRAM` (`Memory.Prog`) supporting point updates on a `{-1, 0, +1}` array and
rightmost-positive-suffix queries in `O(h)` time with zero auxiliary work (`work = 0`) and
100% unsigned arithmetic (`sumOff[v] = sum[v] + P ∈ [0, 2P]`, `maxSuff[v] ∈ [0, P]`).

## Main definitions

- `Papers.arxiv_2406_03632.segLo`, `Papers.arxiv_2406_03632.segHi`: half-open dyadic interval
  endpoints `[segLo P v, segHi P v)` covered by node `v`.
- `Papers.arxiv_2406_03632.SegTreeInv`, `Papers.arxiv_2406_03632.SegTreeValid`: memory
  representation invariant for the unsigned-offset segment tree.
- `Papers.arxiv_2406_03632.segInitProg`, `Papers.arxiv_2406_03632.segUpdateProg`,
  `Papers.arxiv_2406_03632.segQueryProg`: Word-RAM initialization (`O(P)`), point update
  (`O(h)`), and rightmost-positive-suffix query (`O(h)`) routines.

## Main results

- `Papers.arxiv_2406_03632.segInitProg_spec`, `Papers.arxiv_2406_03632.segUpdateProg_spec`,
  `Papers.arxiv_2406_03632.segQueryProg_spec`: functional correctness and framing.
- `Papers.arxiv_2406_03632.segInitProg_realizes`,
  `Papers.arxiv_2406_03632.segUpdateProg_realizes`,
  `Papers.arxiv_2406_03632.segQueryProg_realizes`: exact-basis Word-RAM realization.
- `Papers.arxiv_2406_03632.validHistory_segInitProg`,
  `Papers.arxiv_2406_03632.validHistory_segUpdateProg`,
  `Papers.arxiv_2406_03632.validHistory_segQueryProg`: memory-admissibility certificates.
- `Papers.arxiv_2406_03632.memoryCost_segInitProg_le`,
  `Papers.arxiv_2406_03632.memoryCost_segUpdateProg_le`,
  `Papers.arxiv_2406_03632.memoryCost_segQueryProg_le`: `O(P)` and `O(h)` memory-cost bounds.
-/

public section

namespace Papers.arxiv_2406_03632

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ## Dyadic intervals of a 1-indexed power-of-2 segment tree -/

/-- Left endpoint of the half-open interval `[segLo P v, segHi P v)` covered by node `v`. -/
def segLo (P v : ℕ) : ℕ :=
  if P ≤ v then v - P
  else if v = 0 then 0
  else segLo P (2 * v)
termination_by 2 * P - v

/-- Right endpoint of the half-open interval `[segLo P v, segHi P v)` covered by node `v`. -/
def segHi (P v : ℕ) : ℕ :=
  if P ≤ v then v - P + 1
  else if v = 0 then 0
  else segHi P (2 * v + 1)
termination_by 2 * P - v

theorem segLo_leaf {P v : ℕ} (hv : P ≤ v) : segLo P v = v - P := by
  rw [segLo, ite_eq_left hv]

theorem segHi_leaf {P v : ℕ} (hv : P ≤ v) : segHi P v = v - P + 1 := by
  rw [segHi, ite_eq_left hv]

theorem segLo_internal {P v : ℕ} (hv0 : 1 ≤ v) (hvP : v < P) :
    segLo P v = segLo P (2 * v) := by
  rw [segLo, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

theorem segHi_internal {P v : ℕ} (hv0 : 1 ≤ v) (hvP : v < P) :
    segHi P v = segHi P (2 * v + 1) := by
  rw [segHi, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Closed-form level formula for `segLo (2 ^ h) v` and `segHi (2 ^ h) v`. -/
theorem segLo_segHi_of_level (h lvl v : ℕ) (hlvl : lvl ≤ h)
    (hv1 : 2 ^ lvl ≤ v) (hv2 : v < 2 ^ (lvl + 1)) :
    segLo (2 ^ h) v = (v - 2 ^ lvl) * 2 ^ (h - lvl) ∧
    segHi (2 ^ h) v = (v - 2 ^ lvl + 1) * 2 ^ (h - lvl) := by
  induction hd : h - lvl generalizing lvl v with
  | zero =>
    have heq : lvl = h := by omega
    subst heq
    rw [segLo_leaf hv1, segHi_leaf hv1]
    simp
  | succ d ih =>
    have hlt : lvl < h := by omega
    have hvP : v < 2 ^ h :=
      lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hv0 : 1 ≤ v := le_trans (Nat.one_le_pow lvl 2 (by decide)) hv1
    have hpow1 : 2 ^ (lvl + 1) = 2 * 2 ^ lvl := by ring
    have hpow2 : 2 ^ (lvl + 2) = 2 * 2 ^ (lvl + 1) := by ring
    have h2v := ih (lvl + 1) (2 * v) (by omega) (by rw [hpow1]; omega) (by rw [hpow2]; omega)
      (by omega)
    have h2v1 := ih (lvl + 1) (2 * v + 1) (by omega) (by rw [hpow1]; omega) (by rw [hpow2]; omega)
      (by omega)
    rw [segLo_internal hv0 hvP, segHi_internal hv0 hvP, h2v.1, h2v1.2]
    have hsub1 : 2 * v - 2 ^ (lvl + 1) = 2 * (v - 2 ^ lvl) := by rw [hpow1]; omega
    have hsub2 : 2 * v + 1 - 2 ^ (lvl + 1) + 1 = 2 * (v - 2 ^ lvl + 1) := by rw [hpow1]; omega
    have hpowd : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [hsub1, hsub2, hpowd]
    exact ⟨by ring, by ring⟩

theorem exists_level_of_node {h v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2 * 2 ^ h) :
    ∃ lvl ≤ h, 2 ^ lvl ≤ v ∧ v < 2 ^ (lvl + 1) := by
  refine ⟨Nat.log 2 v, ?_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) v⟩
  have hlt : v < 2 ^ (h + 1) := by rw [pow_succ']; exact hv2
  exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)

theorem segLo_lt_segHi_le {h v : ℕ} (hv1 : 1 ≤ v) (hv2 : v < 2 * 2 ^ h) :
    segLo (2 ^ h) v < segHi (2 ^ h) v ∧ segHi (2 ^ h) v ≤ 2 ^ h := by
  obtain ⟨lvl, hlvl, h1, h2⟩ := exists_level_of_node hv1 hv2
  obtain ⟨hlo, hhi⟩ := segLo_segHi_of_level h lvl v hlvl h1 h2
  rw [hlo, hhi]
  have hpos : 0 < 2 ^ (h - lvl) := by positivity
  have hsub : v - 2 ^ lvl + 1 ≤ 2 ^ lvl := by
    have : 2 ^ (lvl + 1) = 2 * 2 ^ lvl := by ring
    omega
  refine ⟨by nlinarith, ?_⟩
  calc (v - 2 ^ lvl + 1) * 2 ^ (h - lvl)
      ≤ 2 ^ lvl * 2 ^ (h - lvl) := Nat.mul_le_mul_right _ hsub
    _ = 2 ^ (lvl + (h - lvl)) := (pow_add 2 _ _).symm
    _ = 2 ^ h := by congr 1; omega

theorem segLo_root (h : ℕ) : segLo (2 ^ h) 1 = 0 := by
  simpa using (segLo_segHi_of_level h 0 1 (Nat.zero_le h) (by simp) (by simp)).1

theorem segHi_root (h : ℕ) : segHi (2 ^ h) 1 = 2 ^ h := by
  simpa using (segLo_segHi_of_level h 0 1 (Nat.zero_le h) (by simp) (by simp)).2

theorem segHi_left_eq_segLo_right {h v : ℕ} (hv1 : 1 ≤ v) (hvP : v < 2 ^ h) :
    segHi (2 ^ h) (2 * v) = segLo (2 ^ h) (2 * v + 1) := by
  obtain ⟨lvl, hlvl, h1, h2⟩ := exists_level_of_node (h := h) hv1 (by omega)
  have hlt : lvl < h := by
    by_contra hge
    have heq : lvl = h := by omega
    subst heq; omega
  have hpow1 : 2 ^ (lvl + 1) = 2 * 2 ^ lvl := by ring
  have hpow2 : 2 ^ (lvl + 2) = 2 * 2 ^ (lvl + 1) := by ring
  have hL := (segLo_segHi_of_level h (lvl + 1) (2 * v) (by omega)
    (by rw [hpow1]; omega) (by rw [hpow2]; omega)).2
  have hR := (segLo_segHi_of_level h (lvl + 1) (2 * v + 1) (by omega)
    (by rw [hpow1]; omega) (by rw [hpow2]; omega)).1
  rw [hL, hR]
  congr 1
  rw [hpow1]; omega

/-! ## Segment-tree invariant and initialization (`segInitProg`) -/

/-- Memory invariant for a bottom-up 1-indexed unsigned-offset segment tree of capacity `P = 2 ^ h`
representing `A : ℕ → ℤ` in `[sumBase, sumBase + 2*P)` and `[maxBase, maxBase + 2*P)`. -/
def SegTreeInv (sumBase maxBase h : ℕ) (A : ℕ → ℤ) (s : Memory.State) : Prop :=
  let P := 2 ^ h
  (∀ i < P, -1 ≤ A i ∧ A i ≤ 1) ∧
  (∀ v, 1 ≤ v → v < 2 * P →
    s.mem (sumBase + v) = (intervalSum A (segLo P v) (segHi P v) + P).toNat ∧
    s.mem (maxBase + v) = intervalMaxSuff A (segLo P v) (segHi P v))

/-- Existential wrapper asserting that memory currently encodes a valid segment tree of height
`h`. -/
def SegTreeValid (sumBase maxBase h : ℕ) (s : Memory.State) : Prop :=
  ∃ A : ℕ → ℤ, SegTreeInv sumBase maxBase h A s

theorem SegTreeInv.toValid {sumBase maxBase h : ℕ} {A : ℕ → ℤ} {s : Memory.State}
    (hs : SegTreeInv sumBase maxBase h A s) : SegTreeValid sumBase maxBase h s :=
  ⟨A, hs⟩

theorem SegTreeValid.exists_array {sumBase maxBase h : ℕ} {s : Memory.State}
    (hs : SegTreeValid sumBase maxBase h s) : ∃ A : ℕ → ℤ, SegTreeInv sumBase maxBase h A s :=
  hs

theorem SegTreeInv.of_mem_eq {sumBase maxBase h : ℕ} {A : ℕ → ℤ} {s t : Memory.State}
    (hs : SegTreeInv sumBase maxBase h A s)
    (hsum : ∀ i < 2 * 2 ^ h, t.mem (sumBase + i) = s.mem (sumBase + i))
    (hmax : ∀ i < 2 * 2 ^ h, t.mem (maxBase + i) = s.mem (maxBase + i)) :
    SegTreeInv sumBase maxBase h A t := by
  refine ⟨hs.1, fun v hv1 hv2 ↦ ?_⟩
  rw [hsum v hv2, hmax v hv2]
  exact hs.2 v hv1 hv2

theorem SegTreeValid.of_mem_eq {sumBase maxBase h : ℕ} {s t : Memory.State}
    (hs : SegTreeValid sumBase maxBase h s)
    (hsum : ∀ i < 2 * 2 ^ h, t.mem (sumBase + i) = s.mem (sumBase + i))
    (hmax : ∀ i < 2 * 2 ^ h, t.mem (maxBase + i) = s.mem (maxBase + i)) :
    SegTreeValid sumBase maxBase h t := by
  obtain ⟨A, hA⟩ := hs
  exact ⟨A, hA.of_mem_eq hsum hmax⟩

/-- Initialize the segment tree arrays for `P = 2 ^ h` (representing the all-zero array `A = 0`).
Input tuple: `(sumBase, maxBase), P`. -/
@[expose] def segInitProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let sumBase := d.1.1
  let maxBase := d.1.2
  let P := d.2
  fillRangeProg ((sumBase, P), 2 * P)
  fillRangeProg ((maxBase, 0), 2 * P)

theorem segInitProg_realizes :
    Realizes .exact segInitProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦ let ((sumBase, maxBase), P) := d
        1 ≤ P ∧ Fits w (sumBase + 2 * P) ∧ Fits w (maxBase + 2 * P))
      (fun _ _ ↦ 0) := by
  unfold segInitProg
  realize [fillRangeProg_realizes]
  all_goals
    rcases d with ⟨⟨sumBase, maxBase⟩, P⟩
    obtain ⟨hP1, hfs, hfm⟩ := h
    dsimp only at *
    first
    | (refine hfs.of_le ?_; omega)
    | (refine hfm.of_le ?_; omega)

theorem segInitProg_spec {sumBase maxBase h : ℕ}
    (hdisj : sumBase + 2 * 2 ^ h ≤ maxBase ∨ maxBase + 2 * 2 ^ h ≤ sumBase)
    (s : Memory.State) :
    let P := 2 ^ h
    let s' := (Memory.spec 0).clientState s (segInitProg ((sumBase, maxBase), P))
    s'.frontier = s.frontier ∧
    SegTreeInv sumBase maxBase h (fun _ ↦ 0) s' ∧
    (∀ a, (a < sumBase ∨ sumBase + 2 * P ≤ a) → (a < maxBase ∨ maxBase + 2 * P ≤ a) →
      s'.mem a = s.mem a) := by
  set P := 2 ^ h
  dsimp only
  unfold segInitProg
  dsimp only
  rw [clientState_bind]
  set s1 := (Memory.spec 0).clientState s (fillRangeProg ((sumBase, P), 2 * P))
  obtain ⟨hfr1, hset1, hout1⟩ := fillRangeProg_mem_eq (base := sumBase) (val := P) (len := 2 * P) s
  obtain ⟨hfr2, hset2, hout2⟩ := fillRangeProg_mem_eq (base := maxBase) (val := 0) (len := 2 * P) s1
  refine ⟨hfr2.trans hfr1, ⟨fun _ _ ↦ by dsimp only; omega, fun v hv1 hv2 ↦ ?_⟩,
    fun a ha1 ha2 ↦ (hout2 a ha2).trans (hout1 a ha1)⟩
  have hlo_lt := segLo_lt_segHi_le hv1 hv2
  have hsum_zero : intervalSum (fun _ ↦ 0) (segLo P v) (segHi P v) = 0 := intervalSum_zero _ _
  have hmax_zero : intervalMaxSuff (fun _ ↦ 0) (segLo P v) (segHi P v) = 0 :=
    intervalMaxSuff_zero _ _ (le_of_lt hlo_lt.1)
  have hsum_out : sumBase + v < maxBase ∨ maxBase + 2 * P ≤ sumBase + v := by omega
  refine ⟨?_, ?_⟩
  · rw [hout2 (sumBase + v) hsum_out, hset1 v hv2, hsum_zero]
    omega
  · rw [hset2 v hv2, hmax_zero]

theorem validHistory_segInitProg {w F sumBase maxBase h : ℕ} {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ F ≤ s.frontier)
    (hsum : sumBase + 2 * 2 ^ h ≤ F) (hmax : maxBase + 2 * 2 ^ h ≤ F) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (segInitProg ((sumBase, maxBase), 2 ^ h))) := by
  unfold segInitProg
  dsimp only
  have hPfit : Fits w (2 ^ h) := hs.1.frontier_fits.of_le (by have := hs.2; omega)
  have h0fit : Fits w 0 := hs.1.frontier_fits.of_le (Nat.zero_le _)
  have hv1 := validHistory_fillRangeProg hs hsum hPfit
  have hs1 : Memory.WellFormed w
      ((Memory.spec 0).clientState s (fillRangeProg ((sumBase, 2 ^ h), 2 * 2 ^ h))) ∧
      F ≤ ((Memory.spec 0).clientState s (fillRangeProg ((sumBase, 2 ^ h), 2 * 2 ^ h))).frontier :=
    ⟨wellFormed_clientState hs.1 hv1, MonotoneMemInv.pres (Inv := fun t ↦ F ≤ t.frontier) hs.2 hv1⟩
  exact validHistory_bind_step hv1 (validHistory_fillRangeProg hs1 hmax h0fit)

theorem memoryCost_segInitProg_le (sumBase maxBase P : ℕ) (s : Memory.State) :
    memoryCost (segInitProg ((sumBase, maxBase), P)) s ≤ 4 * P := by
  unfold segInitProg
  dsimp only
  exact le_trans (memoryCost_bind_le (memoryCost_fillRangeProg_le ((sumBase, P), 2 * P) s)
    fun _ t ↦ memoryCost_fillRangeProg_le ((maxBase, 0), 2 * P) t) (by omega)

/-! ## Segment-tree point update (`segUpdateProg`) -/

/-- One upward pull-up step of `segUpdateProg`: move `v := v / 2` and recompute node `v` from
its children `2 * v` and `2 * v + 1`. -/
@[expose] def segPullStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let sumBase := d.1.1.1
  let maxBase := d.1.1.2
  let P := d.1.2
  let v := d.2 / 2
  let sL ← Memory.read (sumBase + 2 * v)
  let sR ← Memory.read (sumBase + (2 * v + 1))
  let mL ← Memory.read (maxBase + 2 * v)
  let mR ← Memory.read (maxBase + (2 * v + 1))
  let newSum := sL + sR - P
  let newMax := if P ≤ mL + sR then max mR (mL + sR - P) else mR
  Memory.write (sumBase + v) newSum
  Memory.write (maxBase + v) newMax
  pure v

/-- Point update on the segment tree: set `A[pos] := (valOff : ℤ) - 1` (`valOff ∈ {0, 1, 2}`)
and climb `h` levels to the root. Input tuple: `((sumBase, maxBase), (P, h)), (pos, valOff)`. -/
@[expose] def segUpdateProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let sumBase := d.1.1.1
  let maxBase := d.1.1.2
  let P := d.1.2.1
  let h := d.1.2.2
  let pos := d.2.1
  let valOff := d.2.2
  let leaf := P + pos
  let leafSum := P + valOff - 1
  let leafMax := if valOff = 2 then 1 else 0
  Memory.write (sumBase + leaf) leafSum
  Memory.write (maxBase + leaf) leafMax
  let _ ← iterate segPullStep ((sumBase, maxBase), P) h leaf
  pure ()

theorem segPullStep_realizes :
    Realizes .exact segPullStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((sumBase, maxBase), P) := d.1
        let v := d.2 / 2
        1 ≤ v ∧ v < P ∧
        Fits w (sumBase + 2 * P) ∧ Fits w (maxBase + 2 * P) ∧ Fits w (4 * P) ∧
        P ≤ s.mem (sumBase + 2 * v) + s.mem (sumBase + (2 * v + 1)) ∧
        s.mem (sumBase + 2 * v) ≤ 2 * P ∧
        s.mem (sumBase + (2 * v + 1)) ≤ 2 * P ∧
        s.mem (maxBase + 2 * v) ≤ P ∧
        s.mem (maxBase + (2 * v + 1)) ≤ P)
      (fun _ _ ↦ 0) := by
  unfold segPullStep
  realize
  all_goals
    rcases d with ⟨⟨⟨sumBase, maxBase⟩, P⟩, cur⟩
    obtain ⟨hv1, hvP, hfs, hfm, hf4, hsum_ge, hsL, hsR, hmL, hmR⟩ := h
    dsimp only at *
    first
    | omega
    | (refine hfs.of_le ?_; omega)
    | (refine hfm.of_le ?_; omega)
    | (refine hf4.of_le ?_; omega)

/-- Shared loop invariant for `segUpdateProg`: after `h - rem` pull-up steps, every node except
strict ancestors of `cur` (`cur / 2 ^ (j + 1)`, `j < rem`) matches `A'`. -/
private def SegUpdateInv (sumBase maxBase h pos : ℕ) (A' : ℕ → ℤ) (s₀ : Memory.State)
    (rem cur : ℕ) (t : Memory.State) : Prop :=
  let P := 2 ^ h
  rem ≤ h ∧
  cur = (P + pos) / 2 ^ (h - rem) ∧
  t.frontier = s₀.frontier ∧
  (∀ v, 1 ≤ v → v < 2 * P → (∀ j < rem, v ≠ cur / 2 ^ (j + 1)) →
    t.mem (sumBase + v) = (intervalSum A' (segLo P v) (segHi P v) + P).toNat ∧
    t.mem (maxBase + v) = intervalMaxSuff A' (segLo P v) (segHi P v)) ∧
  (∀ a, (a < sumBase ∨ sumBase + 2 * P ≤ a) → (a < maxBase ∨ maxBase + 2 * P ≤ a) →
    t.mem a = s₀.mem a)

private theorem segUpdate_init_inv {sumBase maxBase h pos valOff : ℕ} {A : ℕ → ℤ}
    {s : Memory.State} (hdisj : sumBase + 2 * 2 ^ h ≤ maxBase ∨ maxBase + 2 * 2 ^ h ≤ sumBase)
    (hinv : SegTreeInv sumBase maxBase h A s) (hpos : pos < 2 ^ h) (hval : valOff ≤ 2) :
    let P := 2 ^ h
    let A' := Function.update A pos ((valOff : ℤ) - 1)
    let s1 : Memory.State :=
      ⟨Function.update (Function.update s.mem (sumBase + (P + pos)) (P + valOff - 1))
        (maxBase + (P + pos)) (if valOff = 2 then 1 else 0), s.frontier⟩
    SegUpdateInv sumBase maxBase h pos A' s h (P + pos) s1 := by
  set P := 2 ^ h
  set A' := Function.update A pos ((valOff : ℤ) - 1)
  have hPpos : 1 ≤ P := Nat.one_le_pow h 2 (by decide)
  have hpos_in_node : ∀ (lvl v : ℕ), lvl ≤ h → 2 ^ lvl ≤ v → v < 2 ^ (lvl + 1) →
      (segLo P v ≤ pos ∧ pos < segHi P v ↔ v = (P + pos) / 2 ^ (h - lvl)) := by
    intro lvl v hlvl h1 h2
    obtain ⟨hlo, hhi⟩ := segLo_segHi_of_level h lvl v hlvl h1 h2
    rw [hlo, hhi]
    have hpow_pos : 0 < 2 ^ (h - lvl) := by positivity
    have hP_split : P = 2 ^ lvl * 2 ^ (h - lvl) := by dsimp only [P]; rw [← pow_add]; congr 1; omega
    have hdiv : (P + pos) / 2 ^ (h - lvl) = 2 ^ lvl + pos / 2 ^ (h - lvl) := by
      rw [hP_split, mul_comm, Nat.mul_add_div hpow_pos]
    rw [hdiv]
    have hq_lt : pos / 2 ^ (h - lvl) < 2 ^ lvl := by
      rw [Nat.div_lt_iff_lt_mul hpow_pos, ← hP_split]; exact hpos
    constructor
    · rintro ⟨hl, hr⟩
      have h1' : v - 2 ^ lvl ≤ pos / 2 ^ (h - lvl) := (Nat.le_div_iff_mul_le hpow_pos).mpr hl
      have h2' : pos / 2 ^ (h - lvl) < v - 2 ^ lvl + 1 := (Nat.div_lt_iff_lt_mul hpow_pos).mpr hr
      omega
    · intro heq
      have hsub : v - 2 ^ lvl = pos / 2 ^ (h - lvl) := by omega
      rw [hsub]
      exact ⟨Nat.div_mul_le_self pos _, by
        have := Nat.lt_div_mul_add (a := pos) hpow_pos; linarith⟩
  refine ⟨le_rfl, by simp [P], rfl, fun v hv1 hv2 hnotanc ↦ ?_, fun a ha1 ha2 ↦ ?_⟩
  · by_cases hvleaf : v = P + pos
    · subst hvleaf
      have hlo : segLo P (P + pos) = pos := by rw [segLo_leaf (by omega)]; omega
      have hhi : segHi P (P + pos) = pos + 1 := by rw [segHi_leaf (by omega)]; omega
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
      rw [hlo, hhi, intervalSum_succ, intervalMaxSuff_succ]
      simp only [A', Function.update_self]
      constructor
      · omega
      · split_ifs <;> omega
    · have hout : pos < segLo P v ∨ segHi P v ≤ pos := by
        by_contra hin
        push Not at hin
        obtain ⟨lvl, hlvl, h1, h2⟩ := exists_level_of_node hv1 hv2
        have hveq := (hpos_in_node lvl v hlvl h1 h2).mp hin
        by_cases hlh : lvl = h
        · subst hlh
          simp only [Nat.sub_self, pow_zero, Nat.div_one] at hveq
          exact hvleaf hveq
        · exact hnotanc (h - lvl - 1) (by omega) (by rw [hveq]; congr 2; omega)
      have hagree : ∀ j, segLo P v ≤ j → j < segHi P v → A' j = A j := fun j hj1 hj2 ↦
        Function.update_of_ne (by omega) _ A
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      rw [intervalSum_congr hagree, intervalMaxSuff_congr hagree]
      exact hinv.2 v hv1 hv2
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- Shared single-step lemma for `segPullStep`: proves both the arithmetic preconditions on the
children and preservation of `SegUpdateInv`. -/
private theorem segUpdate_step {sumBase maxBase h pos : ℕ} {A' : ℕ → ℤ} {s₀ t : Memory.State}
    {rem cur : ℕ} (hdisj : sumBase + 2 * 2 ^ h ≤ maxBase ∨ maxBase + 2 * 2 ^ h ≤ sumBase)
    (hA' : ∀ i < 2 ^ h, -1 ≤ A' i ∧ A' i ≤ 1) (hpos : pos < 2 ^ h)
    (hinv : SegUpdateInv sumBase maxBase h pos A' s₀ (rem + 1) cur t) :
    let P := 2 ^ h
    let v := cur / 2
    (1 ≤ v ∧ v < P ∧
      P ≤ t.mem (sumBase + 2 * v) + t.mem (sumBase + (2 * v + 1)) ∧
      t.mem (sumBase + 2 * v) ≤ 2 * P ∧
      t.mem (sumBase + (2 * v + 1)) ≤ 2 * P ∧
      t.mem (maxBase + 2 * v) ≤ P ∧
      t.mem (maxBase + (2 * v + 1)) ≤ P) ∧
    SegUpdateInv sumBase maxBase h pos A' s₀ rem
      ((Memory.spec 0).clientResult t (segPullStep (((sumBase, maxBase), P), cur)))
      ((Memory.spec 0).clientState t (segPullStep (((sumBase, maxBase), P), cur))) := by
  set P := 2 ^ h with hP_def
  obtain ⟨hrem_le, hcur, hfr, hgood, hout⟩ := hinv
  have hd_eq : h - rem = (h - (rem + 1)) + 1 := by omega
  let par := cur / 2
  have hpar_eq : par = (P + pos) / 2 ^ (h - rem) := by
    dsimp only [par]; rw [hcur, Nat.div_div_eq_div_mul, ← pow_succ, ← hd_eq]
  have hpow_pos : 0 < 2 ^ (h - rem) := by positivity
  have hP_split : P = 2 ^ rem * 2 ^ (h - rem) := by rw [hP_def, ← pow_add]; congr 1; omega
  have hpar_val : par = 2 ^ rem + pos / 2 ^ (h - rem) := by
    rw [hpar_eq, hP_split, mul_comm, Nat.mul_add_div hpow_pos]
  have hq_lt : pos / 2 ^ (h - rem) < 2 ^ rem := by
    rw [Nat.div_lt_iff_lt_mul hpow_pos, ← hP_split]; exact hpos
  have hpar_lo : 2 ^ rem ≤ par := by rw [hpar_val]; exact Nat.le_add_right _ _
  have hpar_hi : par < 2 ^ (rem + 1) := by
    calc par = 2 ^ rem + pos / 2 ^ (h - rem) := hpar_val
      _ < 2 ^ rem + 2 ^ rem := Nat.add_lt_add_left hq_lt _
      _ = 2 ^ (rem + 1) := by ring
  have hpar_ge1 : 1 ≤ par := le_trans (Nat.one_le_pow rem 2 (by decide)) hpar_lo
  have hpar_ltP : par < P :=
    lt_of_lt_of_le hpar_hi (Nat.pow_le_pow_right (by decide) hrem_le)
  have hcur_le : ∀ j, cur / 2 ^ (j + 1) ≤ par := fun j ↦ by
    have h1 : cur / 2 ^ (j + 1) = (cur / 2) / 2 ^ j := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [h1]; exact Nat.div_le_self _ _
  have hL_good : t.mem (sumBase + 2 * par) =
        (intervalSum A' (segLo P (2 * par)) (segHi P (2 * par)) + P).toNat ∧
      t.mem (maxBase + 2 * par) =
        intervalMaxSuff A' (segLo P (2 * par)) (segHi P (2 * par)) :=
    hgood (2 * par) (by omega) (by omega) (fun j _ ↦ by have := hcur_le j; omega)
  have hR_good : t.mem (sumBase + (2 * par + 1)) =
        (intervalSum A' (segLo P (2 * par + 1)) (segHi P (2 * par + 1)) + P).toNat ∧
      t.mem (maxBase + (2 * par + 1)) =
        intervalMaxSuff A' (segLo P (2 * par + 1)) (segHi P (2 * par + 1)) :=
    hgood (2 * par + 1) (by omega) (by omega) (fun j _ ↦ by have := hcur_le j; omega)
  have hL_ord : segLo P (2 * par) < segHi P (2 * par) ∧ segHi P (2 * par) ≤ P :=
    segLo_lt_segHi_le (h := h) (v := 2 * par) (by omega) (by omega)
  have hR_ord : segLo P (2 * par + 1) < segHi P (2 * par + 1) ∧ segHi P (2 * par + 1) ≤ P :=
    segLo_lt_segHi_le (h := h) (v := 2 * par + 1) (by omega) (by omega)
  have hpar_ord : segLo P par < segHi P par ∧ segHi P par ≤ P :=
    segLo_lt_segHi_le (h := h) (v := par) hpar_ge1 (by omega)
  have hsumL_b := intervalSum_bounds (segLo P (2 * par)) (segHi P (2 * par)) hA' hL_ord.2
  have hsumR_b := intervalSum_bounds (segLo P (2 * par + 1)) (segHi P (2 * par + 1)) hA' hR_ord.2
  have hsumP_b := intervalSum_bounds (segLo P par) (segHi P par) hA' hpar_ord.2
  have hmaxL_b := intervalMaxSuff_le_sub hA' (le_of_lt hL_ord.1) hL_ord.2
  have hmaxR_b := intervalMaxSuff_le_sub hA' (le_of_lt hR_ord.1) hR_ord.2
  have hlo_par : segLo P par = segLo P (2 * par) := segLo_internal hpar_ge1 hpar_ltP
  have hhi_par : segHi P par = segHi P (2 * par + 1) := segHi_internal hpar_ge1 hpar_ltP
  have hmid : segHi P (2 * par) = segLo P (2 * par + 1) :=
    segHi_left_eq_segLo_right hpar_ge1 hpar_ltP
  have hsumP_eq : intervalSum A' (segLo P par) (segHi P par) =
      intervalSum A' (segLo P (2 * par)) (segHi P (2 * par)) +
      intervalSum A' (segLo P (2 * par + 1)) (segHi P (2 * par + 1)) := by
    rw [hlo_par, hhi_par, ← hmid]
    exact (intervalSum_add_intervalSum A' (le_of_lt hL_ord.1)
      (by rw [hmid]; exact le_of_lt hR_ord.1)).symm
  have hmaxP_eq : intervalMaxSuff A' (segLo P par) (segHi P par) =
      max (intervalMaxSuff A' (segLo P (2 * par + 1)) (segHi P (2 * par + 1)))
        (((intervalMaxSuff A' (segLo P (2 * par)) (segHi P (2 * par)) : ℤ) +
          intervalSum A' (segLo P (2 * par + 1)) (segHi P (2 * par + 1))).toNat) := by
    rw [hlo_par, hhi_par]
    have := intervalMaxSuff_split A' (l := segLo P (2 * par)) (m := segHi P (2 * par))
      (r := segHi P (2 * par + 1)) (le_of_lt hL_ord.1) (by rw [hmid]; exact le_of_lt hR_ord.1)
    simpa only [hmid] using this
  refine ⟨⟨hpar_ge1, hpar_ltP, by rw [hL_good.1, hR_good.1]; omega,
    by rw [hL_good.1]; omega, by rw [hR_good.1]; omega,
    by rw [hL_good.2]; omega, by rw [hR_good.2]; omega⟩, ?_⟩
  unfold segPullStep
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
    clientResult_bind_read, clientResult_bind_write, clientResult_bind_write, clientResult_pure]
  rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
    clientState_bind_read, clientState_bind_write, clientState_bind_write, clientState_pure]
  refine ⟨by omega, hpar_eq, hfr, fun v hv1 hv2 hnotanc' ↦ ?_, fun a ha1 ha2 ↦ ?_⟩
  · dsimp only
    by_cases hvp : v = par
    · subst hvp
      rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
      rw [hL_good.1, hR_good.1, hL_good.2, hR_good.2, hsumP_eq, hmaxP_eq]
      constructor
      · omega
      · split_ifs <;> omega
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      refine hgood v hv1 hv2 fun j hj ↦ ?_
      cases j with
      | zero => simpa only [Nat.zero_add, pow_one] using hvp
      | succ j' =>
        have hdiv2 : cur / 2 ^ (j' + 1 + 1) = par / 2 ^ (j' + 1) := by
          dsimp only [par]; rw [Nat.div_div_eq_div_mul, pow_succ']
        rw [hdiv2]; exact hnotanc' j' (by omega)
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hout a ha1 ha2

/-- Functional specification and framing for `segUpdateProg`. -/
theorem segUpdateProg_spec {sumBase maxBase h pos valOff : ℕ} {A : ℕ → ℤ} {s : Memory.State}
    (hdisj : sumBase + 2 * 2 ^ h ≤ maxBase ∨ maxBase + 2 * 2 ^ h ≤ sumBase)
    (hinv : SegTreeInv sumBase maxBase h A s) (hpos : pos < 2 ^ h) (hval : valOff ≤ 2) :
    let P := 2 ^ h
    let A' := Function.update A pos ((valOff : ℤ) - 1)
    let s' := (Memory.spec 0).clientState s
      (segUpdateProg (((sumBase, maxBase), (P, h)), (pos, valOff)))
    s'.frontier = s.frontier ∧
    SegTreeInv sumBase maxBase h A' s' ∧
    (∀ a, (a < sumBase ∨ sumBase + 2 * P ≤ a) → (a < maxBase ∨ maxBase + 2 * P ≤ a) →
      s'.mem a = s.mem a) := by
  set P := 2 ^ h
  set A' := Function.update A pos ((valOff : ℤ) - 1)
  have hA' : ∀ i < P, -1 ≤ A' i ∧ A' i ≤ 1 := fun i hi ↦ by
    by_cases hEq : i = pos
    · subst hEq; simp only [A', Function.update_self]; omega
    · simp only [A', Function.update_of_ne hEq]; exact hinv.1 i hi
  unfold segUpdateProg
  dsimp only
  rw [clientState_bind, clientState_write, clientState_bind, clientState_write,
    clientState_bind, clientState_pure]
  have hend := iterate_invariant_of segPullStep ((sumBase, maxBase), P)
    (SegUpdateInv sumBase maxBase h pos A' s)
    (fun rem cur t hi ↦ (segUpdate_step hdisj hA' hpos hi).2)
    (segUpdate_init_inv hdisj hinv hpos hval)
  exact ⟨hend.2.2.1, ⟨hA', fun v hv1 hv2 ↦
    hend.2.2.2.1 v hv1 hv2 (fun _ h ↦ (Nat.not_lt_zero _ h).elim)⟩, hend.2.2.2.2⟩

theorem segUpdateProg_realizes :
    Realizes .exact segUpdateProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((sumBase, maxBase), (P, h)) := d.1
        let (pos, valOff) := d.2
        P = 2 ^ h ∧
        (sumBase + 2 * P ≤ maxBase ∨ maxBase + 2 * P ≤ sumBase) ∧
        pos < P ∧ valOff ≤ 2 ∧
        Fits w (sumBase + 2 * P) ∧ Fits w (maxBase + 2 * P) ∧ Fits w (4 * P) ∧
        SegTreeValid sumBase maxBase h s)
      (fun _ _ ↦ 0) := by
  unfold segUpdateProg
  realize [segPullStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨sumBase, maxBase⟩, ⟨P, h'⟩⟩, ⟨pos, valOff⟩⟩
    obtain ⟨hP, hdisj, hpos, hval, hfs, hfm, hf4, ⟨A, hinv⟩⟩ := h
    dsimp only at *
    have hPpos : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow _ 2 (by decide)
    try first
    | omega
    | (refine hfs.of_le ?_; omega)
    | (refine hfm.of_le ?_; omega)
    | (refine hf4.of_le ?_; omega)
  subst hP
  set A' := Function.update A pos ((valOff : ℤ) - 1)
  have hA' : ∀ i < 2 ^ h', -1 ≤ A' i ∧ A' i ≤ 1 := fun i hi ↦ by
    by_cases hEq : i = pos
    · subst hEq; simp only [A', Function.update_self]; omega
    · simp only [A', Function.update_of_ne hEq]; exact hinv.1 i hi
  refine iterationSafe_of_stepInv _ _ w _ (SegUpdateInv sumBase maxBase h' pos A' s)
    (fun rem cur t hi ↦ ?_) (segUpdate_init_inv hdisj hinv hpos hval)
  obtain ⟨⟨hv1, hvP, hge, hsL, hsR, hmL, hmR⟩, hnext⟩ := segUpdate_step hdisj hA' hpos hi
  exact ⟨⟨hv1, hvP, hfs, hfm, hf4, hge, hsL, hsR, hmL, hmR⟩, hnext⟩

theorem validHistory_segUpdateProg {w F sumBase maxBase h pos valOff : ℕ}
    {A : ℕ → ℤ} {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ F ≤ s.frontier)
    (hdisj : sumBase + 2 * 2 ^ h ≤ maxBase ∨ maxBase + 2 * 2 ^ h ≤ sumBase)
    (hsum : sumBase + 2 * 2 ^ h ≤ F) (hmax : maxBase + 2 * 2 ^ h ≤ F)
    (hfit4 : Fits w (4 * 2 ^ h)) (hinv : SegTreeInv sumBase maxBase h A s)
    (hpos : pos < 2 ^ h) (hval : valOff ≤ 2) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (segUpdateProg (((sumBase, maxBase), (2 ^ h, h)), (pos, valOff)))) := by
  set P := 2 ^ h
  set A' := Function.update A pos ((valOff : ℤ) - 1)
  have hPpos : 1 ≤ P := Nat.one_le_pow h 2 (by decide)
  have hA' : ∀ i < P, -1 ≤ A' i ∧ A' i ≤ 1 := fun i hi ↦ by
    by_cases hEq : i = pos
    · subst hEq; simp only [A', Function.update_self]; omega
    · simp only [A', Function.update_of_ne hEq]; exact hinv.1 i hi
  have hfit_leaf_sum : Fits w (P + valOff - 1) := hfit4.of_le (by omega)
  have hfit_leaf_max : Fits w (if valOff = 2 then 1 else 0) :=
    hfit4.of_le (by split_ifs <;> omega)
  unfold segUpdateProg
  dsimp only
  refine validHistory_write_bind (by have := hs.2; omega) hfit_leaf_sum ?_
  refine validHistory_write_bind (by dsimp only; have := hs.2; omega) hfit_leaf_max ?_
  have hiter : ∀ k cur t, SegUpdateInv sumBase maxBase h pos A' s k cur t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (iterate segPullStep ((sumBase, maxBase), P) k cur)) := by
    intro k
    induction k with
    | zero => intro _ _ _; exact validHistory_pure _ _ _
    | succ k ih =>
      intro cur t hi
      dsimp only [iterate]
      obtain ⟨⟨hv1, hvP, hge, hsL, hsR, hmL, hmR⟩, hnext⟩ := segUpdate_step hdisj hA' hpos hi
      have hfr_eq : t.frontier = s.frontier := hi.2.2.1
      have hstep_vh : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
          (segPullStep (((sumBase, maxBase), P), cur))) := by
        unfold segPullStep
        dsimp only
        refine validHistory_read_bind (by have := hs.2; omega) ?_
        refine validHistory_read_bind (by have := hs.2; omega) ?_
        refine validHistory_read_bind (by have := hs.2; omega) ?_
        refine validHistory_read_bind (by have := hs.2; omega) ?_
        refine validHistory_write_bind (by have := hs.2; omega) (hfit4.of_le (by omega)) ?_
        refine validHistory_write_bind (by dsimp only; have := hs.2; omega)
          (hfit4.of_le (by split_ifs <;> omega)) (validHistory_pure _ _ _)
      exact validHistory_bind_step hstep_vh (ih _ _ hnext)
  exact validHistory_bind_step
    (hiter h (P + pos) _ (segUpdate_init_inv hdisj hinv hpos hval))
    (validHistory_pure _ _ _)

theorem memoryCost_segUpdateProg_le (sumBase maxBase P h pos valOff : ℕ) (s : Memory.State) :
    memoryCost (segUpdateProg (((sumBase, maxBase), (P, h)), (pos, valOff))) s ≤ 6 * h + 2 := by
  unfold segUpdateProg
  have hstep : ∀ cur t, memoryCost (segPullStep (((sumBase, maxBase), P), cur)) t ≤ 6 := by
    intro cur t
    unfold segPullStep
    exact le_trans (memoryCost_bind_le (memoryCost_read _ t).le fun _ t1 ↦
      memoryCost_bind_le (memoryCost_read _ t1).le fun _ t2 ↦
        memoryCost_bind_le (memoryCost_read _ t2).le fun _ t3 ↦
          memoryCost_bind_le (memoryCost_read _ t3).le fun _ t4 ↦
            memoryCost_bind_le (memoryCost_write _ _ t4).le fun _ t5 ↦
              memoryCost_bind_le (memoryCost_write _ _ t5).le fun _ t6 ↦
                (memoryCost_pure _ t6).le) (by decide)
  exact le_trans (memoryCost_bind_le (memoryCost_write _ _ s).le fun _ t1 ↦
    memoryCost_bind_le (memoryCost_write _ _ t1).le fun _ t2 ↦
      memoryCost_bind_le (memoryCost_iterate_le_of segPullStep 6 ((sumBase, maxBase), P) hstep h
        (P + pos) t2) fun _ t3 ↦ (memoryCost_pure () t3).le) (by omega)

/-! ## Segment-tree rightmost positive suffix query (`segQueryProg`) -/

/-- One upward step of `segQueryProg`: if no hit has been found yet (`found = 0`), inspect the
left sibling `u - 1` whenever `u` is a right child (`u % 2 = 1`), then move up to `u / 2`. -/
@[expose] def segQueryUpStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let sumBase := d.1.1.1
  let maxBase := d.1.1.2
  let P := d.1.2
  let u := d.2.1
  let found := d.2.2.1
  let tailOff := d.2.2.2
  let _ ← Memory.read 0
  if found = 0 then
    if u % 2 = 1 then
      let sib := u - 1
      let ms ← Memory.read (maxBase + sib)
      if P < ms + tailOff then
        pure (u / 2, (sib, tailOff))
      else
        let ss ← Memory.read (sumBase + sib)
        pure (u / 2, (0, ss + tailOff - P))
    else
      pure (u / 2, (0, tailOff))
  else
    pure (u, (found, tailOff))

/-- One downward step of `segQueryProg`: if `v < P`, descend into the right child `2 * v + 1`
when it contains a positive suffix, otherwise absorb the right child's sum and descend into the
left child `2 * v`. -/
@[expose] def segQueryDownStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let sumBase := d.1.1.1
  let maxBase := d.1.1.2
  let P := d.1.2
  let v := d.2.1
  let tailOff := d.2.2
  let _ ← Memory.read 0
  if v < P then
    let rc := 2 * v + 1
    let mrc ← Memory.read (maxBase + rc)
    if P < mrc + tailOff then
      pure (rc, tailOff)
    else
      let src ← Memory.read (sumBase + rc)
      pure (2 * v, src + tailOff - P)
  else
    pure (v, tailOff)

/-- Query the rightmost index `p < q` with `intervalSum A p q > 0`, returning `P` if no such
index exists. Input tuple: `((sumBase, maxBase), (P, h)), q`. Read-only on memory. -/
@[expose] def segQueryProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let sumBase := d.1.1.1
  let maxBase := d.1.1.2
  let P := d.1.2.1
  let h := d.1.2.2
  let q := d.2
  if q = 0 then
    pure P
  else
    let u0 := P + q - 1
    let m0 ← Memory.read (maxBase + u0)
    if 0 < m0 then
      pure (q - 1)
    else
      let s0 ← Memory.read (sumBase + u0)
      let upRes ← iterate segQueryUpStep ((sumBase, maxBase), P) h (u0, (0, s0))
      let found := upRes.2.1
      let tailOff := upRes.2.2
      if found = 0 then
        pure P
      else
        let downRes ← iterate segQueryDownStep ((sumBase, maxBase), P) h (found, tailOff)
        pure (downRes.1 - P)

theorem segQueryUpStep_realizes :
    Realizes .exact segQueryUpStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s ↦
        let ((sumBase, maxBase), P) := d.1
        let (u, (found, tailOff)) := d.2
        Fits w (sumBase + 2 * P) ∧ Fits w (maxBase + 2 * P) ∧ Fits w (4 * P) ∧
        (found = 0 →
          2 ≤ u ∧ u < 2 * P ∧ tailOff ≤ P ∧
          (u % 2 = 1 →
            s.mem (maxBase + (u - 1)) ≤ P ∧
            (s.mem (maxBase + (u - 1)) + tailOff ≤ P →
              P ≤ s.mem (sumBase + (u - 1)) + tailOff ∧
              s.mem (sumBase + (u - 1)) ≤ 2 * P))))
      (fun _ _ ↦ 0) := by
  unfold segQueryUpStep
  realize
  all_goals
    rcases d with ⟨⟨⟨sumBase, maxBase⟩, P⟩, ⟨u, ⟨found, tailOff⟩⟩⟩
    obtain ⟨hfs, hfm, hf4, hcond⟩ := h
    dsimp only at *
    first
    | omega
    | (refine hfs.of_le ?_; omega)
    | (refine hfm.of_le ?_; omega)
    | (refine hf4.of_le ?_; omega)

theorem segQueryDownStep_realizes :
    Realizes .exact segQueryDownStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let ((sumBase, maxBase), P) := d.1
        let (v, tailOff) := d.2
        Fits w (sumBase + 2 * P) ∧ Fits w (maxBase + 2 * P) ∧ Fits w (4 * P) ∧
        (v < P →
          tailOff ≤ P ∧
          s.mem (maxBase + (2 * v + 1)) ≤ P ∧
          (s.mem (maxBase + (2 * v + 1)) + tailOff ≤ P →
            P ≤ s.mem (sumBase + (2 * v + 1)) + tailOff ∧
            s.mem (sumBase + (2 * v + 1)) ≤ 2 * P)))
      (fun _ _ ↦ 0) := by
  unfold segQueryDownStep
  realize
  all_goals
    rcases d with ⟨⟨⟨sumBase, maxBase⟩, P⟩, ⟨v, tailOff⟩⟩
    obtain ⟨hfs, hfm, hf4, hcond⟩ := h
    dsimp only at *
    first
    | omega
    | (refine hfs.of_le ?_; omega)
    | (refine hfm.of_le ?_; omega)
    | (refine hf4.of_le ?_; omega)

theorem clientState_segQueryUpStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    (Memory.spec 0).clientState s (segQueryUpStep d) = s := by
  unfold segQueryUpStep
  dsimp only
  rw [clientState_bind, clientState_read]
  split_ifs
  · rw [clientState_bind, clientState_read]
    split_ifs
    · rfl
    · rw [clientState_bind, clientState_read]; rfl
  · rfl
  · rfl

theorem clientState_segQueryDownStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (segQueryDownStep d) = s := by
  unfold segQueryDownStep
  dsimp only
  rw [clientState_bind, clientState_read]
  split_ifs
  · rw [clientState_bind, clientState_read]
    split_ifs
    · rfl
    · rw [clientState_bind, clientState_read]; rfl
  · rfl

/-- `segQueryProg` is completely read-only on memory. -/
theorem clientState_segQueryProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (segQueryProg d) = s := by
  unfold segQueryProg
  dsimp only
  split_ifs with hq
  · rfl
  · rw [clientState_bind, clientState_read]
    split_ifs with hm0
    · rfl
    · rw [clientState_bind, clientState_read, clientState_bind,
        clientState_iterate_eq_of segQueryUpStep _ (fun _ _ ↦ clientState_segQueryUpStep _ _)]
      split_ifs with hf
      · rfl
      · rw [clientState_bind,
          clientState_iterate_eq_of segQueryDownStep _ (fun _ _ ↦ clientState_segQueryDownStep _ _),
          clientState_pure]

/-- Shared upward-phase invariant for `segQueryProg`. -/
private def SegQueryUpInv (h q : ℕ) (A : ℕ → ℤ) (s : Memory.State)
    (rem : ℕ) (st : ℕ × (ℕ × ℕ)) (t : Memory.State) : Prop :=
  let P := 2 ^ h
  t = s ∧ rem ≤ h ∧
  (st.2.1 = 0 →
    2 ^ rem ≤ st.1 ∧ st.1 < 2 ^ (rem + 1) ∧
    segLo P st.1 < q ∧
    st.2.2 = (intervalSum A (segLo P st.1) q + P).toNat ∧
    st.2.2 ≤ P ∧
    (∀ p, segLo P st.1 ≤ p → p < q → intervalSum A p q ≤ 0)) ∧
  (st.2.1 ≠ 0 →
    1 ≤ st.2.1 ∧ st.2.1 < 2 * P ∧ segHi P st.2.1 ≤ q ∧
    st.2.2 = (intervalSum A (segHi P st.2.1) q + P).toNat ∧
    st.2.2 ≤ P ∧
    (∀ p, segHi P st.2.1 ≤ p → p < q → intervalSum A p q ≤ 0) ∧
    P < intervalMaxSuff A (segLo P st.2.1) (segHi P st.2.1) + st.2.2)

private theorem segQueryUp_init {sumBase maxBase h q : ℕ} {A : ℕ → ℤ} {s : Memory.State}
    (hinv : SegTreeInv sumBase maxBase h A s) (hq1 : 1 ≤ q) (hqP : q ≤ 2 ^ h)
    (hm0 : ¬0 < s.mem (maxBase + (2 ^ h + q - 1))) :
    let P := 2 ^ h
    let u0 := P + q - 1
    SegQueryUpInv h q A s h (u0, (0, s.mem (sumBase + u0))) s := by
  set P := 2 ^ h with hP_def
  set u0 := P + q - 1
  have hPpos : 1 ≤ P := Nat.one_le_pow h 2 (by decide)
  have hu0_lo : P ≤ u0 := by omega
  have hu0_hi : u0 < 2 * P := by omega
  have hu0_node : s.mem (sumBase + u0) = (intervalSum A (segLo P u0) (segHi P u0) + P).toNat ∧
      s.mem (maxBase + u0) = intervalMaxSuff A (segLo P u0) (segHi P u0) :=
    hinv.2 u0 (by omega) hu0_hi
  have hu0_segLo : segLo P u0 = q - 1 := by rw [segLo_leaf hu0_lo]; omega
  have hu0_segHi : segHi P u0 = q := by rw [segHi_leaf hu0_lo]; omega
  refine ⟨rfl, le_rfl, fun _ ↦ ?_, fun hne ↦ (hne rfl).elim⟩
  have hq_succ : q - 1 + 1 = q := by omega
  have hms : intervalMaxSuff A (q - 1) q = (A (q - 1)).toNat := by
    simpa only [hq_succ] using intervalMaxSuff_succ A (q - 1)
  have hsum_q : intervalSum A (q - 1) q = A (q - 1) := by
    simpa only [hq_succ] using intervalSum_succ A (q - 1)
  have hAq : A (q - 1) ≤ 0 := by
    rw [hu0_node.2, hu0_segLo, hu0_segHi, hms] at hm0
    omega
  have hpow : 2 ^ (h + 1) = 2 * P := by rw [hP_def, pow_succ']
  dsimp only
  refine ⟨hu0_lo, by omega, by rw [hu0_segLo]; omega, ?_, ?_, fun p hp1 hp2 ↦ ?_⟩
  · rw [hu0_node.1, hu0_segLo, hu0_segHi]
  · rw [hu0_node.1, hu0_segLo, hu0_segHi, hsum_q]; omega
  · rw [hu0_segLo] at hp1
    have hpeq : p = q - 1 := by omega
    subst hpeq; rw [hsum_q]; exact hAq

private theorem segQueryUp_step {sumBase maxBase h q rem : ℕ} {A : ℕ → ℤ} {s t : Memory.State}
    {st : ℕ × (ℕ × ℕ)} (hinv : SegTreeInv sumBase maxBase h A s) (hqP : q ≤ 2 ^ h)
    (hi : SegQueryUpInv h q A s (rem + 1) st t) :
    let P := 2 ^ h
    (st.2.1 = 0 →
      2 ≤ st.1 ∧ st.1 < 2 * P ∧ st.2.2 ≤ P ∧
      (st.1 % 2 = 1 →
        t.mem (maxBase + (st.1 - 1)) ≤ P ∧
        (t.mem (maxBase + (st.1 - 1)) + st.2.2 ≤ P →
          P ≤ t.mem (sumBase + (st.1 - 1)) + st.2.2 ∧
          t.mem (sumBase + (st.1 - 1)) ≤ 2 * P))) ∧
    SegQueryUpInv h q A s rem
      ((Memory.spec 0).clientResult t (segQueryUpStep (((sumBase, maxBase), P), st)))
      ((Memory.spec 0).clientState t (segQueryUpStep (((sumBase, maxBase), P), st))) := by
  set P := 2 ^ h with hP_def
  obtain ⟨ht, hrem_le, h0, h1⟩ := hi
  subst t
  rcases st with ⟨u, found, tailOff⟩
  dsimp only at h0 h1
  simp only [← hP_def] at h0 h1
  have hst_eq := clientState_segQueryUpStep (((sumBase, maxBase), P), (u, (found, tailOff))) s
  have hsafe : found = 0 →
      2 ≤ u ∧ u < 2 * P ∧ tailOff ≤ P ∧
      (u % 2 = 1 →
        s.mem (maxBase + (u - 1)) ≤ P ∧
        (s.mem (maxBase + (u - 1)) + tailOff ≤ P →
          P ≤ s.mem (sumBase + (u - 1)) + tailOff ∧
          s.mem (sumBase + (u - 1)) ≤ 2 * P)) := by
    intro hf
    obtain ⟨hu_lo, hu_hi, hlo_lt, htail_eq, htail_le, _⟩ := h0 hf
    have hu_ge2 : 2 ≤ u := by
      have := Nat.one_le_pow rem 2 (by decide)
      have : 2 ^ (rem + 1) = 2 * 2 ^ rem := by ring
      omega
    have hu_lt2P : u < 2 * P := by
      have : 2 ^ (rem + 1 + 1) ≤ 2 * P := by
        rw [show 2 * P = 2 ^ (h + 1) by rw [hP_def, pow_succ']]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine ⟨hu_ge2, hu_lt2P, htail_le, fun hodd ↦ ?_⟩
    have hsib_node : s.mem (sumBase + (u - 1)) =
          (intervalSum A (segLo P (u - 1)) (segHi P (u - 1)) + P).toNat ∧
        s.mem (maxBase + (u - 1)) = intervalMaxSuff A (segLo P (u - 1)) (segHi P (u - 1)) :=
      hinv.2 (u - 1) (by omega) (by omega)
    have hsib_ord : segLo P (u - 1) < segHi P (u - 1) ∧ segHi P (u - 1) ≤ P :=
      segLo_lt_segHi_le (h := h) (v := u - 1) (by omega) (by omega)
    have hmax_b := intervalMaxSuff_le_sub hinv.1 (le_of_lt hsib_ord.1) hsib_ord.2
    have hsum_b := intervalSum_bounds (segLo P (u - 1)) (segHi P (u - 1)) hinv.1 hsib_ord.2
    refine ⟨by rw [hsib_node.2]; omega, fun _ ↦ ⟨?_, by rw [hsib_node.1]; omega⟩⟩
    have hdiv_ge1 : 1 ≤ u / 2 := le_trans (Nat.one_le_pow rem 2 (by decide)) (by
      have : 2 ^ (rem + 1) = 2 * 2 ^ rem := by ring
      omega)
    have hdiv_ltP : u / 2 < P := by
      have : 2 ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by ring
      exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hrem_le)
    have hsib_eq : u - 1 = 2 * (u / 2) := by omega
    have hu_eq : u = 2 * (u / 2) + 1 := by omega
    have hsib_hi : segHi P (u - 1) = segLo P u := by
      have h1 := segHi_left_eq_segLo_right (h := h) hdiv_ge1 hdiv_ltP
      rw [← hu_eq, ← hsib_eq] at h1
      exact h1
    have hlo_lt' : segLo P u < q := hlo_lt
    have htail_eq' : tailOff = (intervalSum A (segLo P u) q + P).toNat := htail_eq
    have hsum_comb : intervalSum A (segLo P (u - 1)) q =
        intervalSum A (segLo P (u - 1)) (segHi P (u - 1)) + intervalSum A (segLo P u) q := by
      rw [← hsib_hi]
      exact (intervalSum_add_intervalSum A (le_of_lt hsib_ord.1) (by rw [hsib_hi]; omega)).symm
    have hcomb_b := intervalSum_bounds (segLo P (u - 1)) q hinv.1 hqP
    have htail_b := intervalSum_bounds (segLo P u) q hinv.1 hqP
    rw [hsib_node.1, htail_eq']; omega
  refine ⟨hsafe, ?_⟩
  rw [hst_eq]
  unfold segQueryUpStep
  dsimp only
  rw [clientResult_bind_read]
  by_cases hf : found = 0
  · rw [ite_eq_left hf]
    obtain ⟨hu_lo, hu_hi, hlo_lt, htail_eq, htail_le, hno_pos⟩ := h0 hf
    obtain ⟨hu_ge2, hu_lt2P, _, _⟩ := hsafe hf
    have hdiv_lo : 2 ^ rem ≤ u / 2 := by
      have : 2 ^ (rem + 1) = 2 * 2 ^ rem := by ring
      omega
    have hdiv_hi : u / 2 < 2 ^ (rem + 1) := by
      have : 2 ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by ring
      omega
    have hdiv_ge1 : 1 ≤ u / 2 := le_trans (Nat.one_le_pow rem 2 (by decide)) hdiv_lo
    have hdiv_ltP : u / 2 < P :=
      lt_of_lt_of_le hdiv_hi (Nat.pow_le_pow_right (by decide) hrem_le)
    by_cases hodd : u % 2 = 1
    · rw [ite_eq_left hodd, clientResult_bind_read]
      have hsib_eq : u - 1 = 2 * (u / 2) := by omega
      have hu_eq : u = 2 * (u / 2) + 1 := by omega
      have hsib_hi : segHi P (u - 1) = segLo P u := by
        have h1 := segHi_left_eq_segLo_right (h := h) hdiv_ge1 hdiv_ltP
        rw [← hu_eq, ← hsib_eq] at h1
        exact h1
      have hsib_lo : segLo P (u - 1) = segLo P (u / 2) := by
        have h1 := (segLo_internal (P := P) hdiv_ge1 hdiv_ltP).symm
        rwa [← hsib_eq] at h1
      have hsib_node : s.mem (sumBase + (u - 1)) =
            (intervalSum A (segLo P (u - 1)) (segHi P (u - 1)) + P).toNat ∧
          s.mem (maxBase + (u - 1)) = intervalMaxSuff A (segLo P (u - 1)) (segHi P (u - 1)) :=
        hinv.2 (u - 1) (by omega) (by omega)
      have hsib_ord : segLo P (u - 1) < segHi P (u - 1) ∧ segHi P (u - 1) ≤ P :=
        segLo_lt_segHi_le (h := h) (v := u - 1) (by omega) (by omega)
      by_cases hhit : P < s.mem (maxBase + (u - 1)) + tailOff
      · rw [ite_eq_left hhit, clientResult_pure]
        dsimp only [SegQueryUpInv]
        simp only [← hP_def]
        refine ⟨trivial, by omega, fun hc ↦ by omega, fun _ ↦ ?_⟩
        refine ⟨by omega, by omega, by rw [hsib_hi]; omega,
          by rw [hsib_hi]; exact htail_eq, htail_le,
          fun p hp1 hp2 ↦ hno_pos p (hsib_hi ▸ hp1) hp2, ?_⟩
        rw [← hsib_node.2]; exact hhit
      · rw [ite_eq_right hhit, clientResult_bind_read, clientResult_pure]
        dsimp only [SegQueryUpInv]
        simp only [← hP_def]
        refine ⟨trivial, by omega, fun _ ↦ ?_, fun hc ↦ (hc rfl).elim⟩
        have hsum_comb : intervalSum A (segLo P (u / 2)) q =
            intervalSum A (segLo P (u - 1)) (segHi P (u - 1)) +
            intervalSum A (segLo P u) q := by
          rw [← hsib_lo, ← hsib_hi]
          exact (intervalSum_add_intervalSum A (le_of_lt hsib_ord.1)
            (by rw [hsib_hi]; omega)).symm
        have hsum_sib_b := intervalSum_bounds (segLo P (u - 1)) (segHi P (u - 1)) hinv.1 hsib_ord.2
        have hsum_tail_b := intervalSum_bounds (segLo P u) q hinv.1 hqP
        have hsum_all_b := intervalSum_bounds (segLo P (u / 2)) q hinv.1 hqP
        have hno_pos' : ∀ p, segLo P (u / 2) ≤ p → p < q → intervalSum A p q ≤ 0 := by
          intro p hp1 hp2
          by_cases hpu : segLo P u ≤ p
          · exact hno_pos p hpu hp2
          · have hp_in : segLo P (u - 1) ≤ p ∧ p ≤ segHi P (u - 1) := by
              rw [hsib_lo, hsib_hi]; omega
            have hsp : intervalSum A p q =
                intervalSum A p (segHi P (u - 1)) + intervalSum A (segLo P u) q := by
              rw [← hsib_hi]
              exact (intervalSum_add_intervalSum A hp_in.2 (by rw [hsib_hi]; omega)).symm
            have hle_m := intervalSum_le_intervalMaxSuff A hp_in.1 hp_in.2
            rw [hsib_node.2] at hhit
            have hle_tail : intervalSum A (segLo P u) q ≤ 0 := hno_pos (segLo P u) le_rfl hlo_lt
            omega
        have hnew_nonpos : intervalSum A (segLo P (u / 2)) q ≤ 0 :=
          hno_pos' (segLo P (u / 2)) le_rfl (by rw [← hsib_lo]; omega)
        refine ⟨hdiv_lo, hdiv_hi, by rw [← hsib_lo]; omega, ?_, ?_, hno_pos'⟩
        · rw [hsib_node.1, htail_eq, hsum_comb]; omega
        · rw [hsib_node.1, htail_eq]; omega
    · rw [ite_eq_right hodd, clientResult_pure]
      dsimp only [SegQueryUpInv]
      simp only [← hP_def]
      have hu_even : u = 2 * (u / 2) := by omega
      have hlo_eq : segLo P (u / 2) = segLo P u := by
        conv_rhs => rw [hu_even]
        exact segLo_internal hdiv_ge1 hdiv_ltP
      refine ⟨trivial, by omega, fun _ ↦ ?_, fun hc ↦ (hc rfl).elim⟩
      exact ⟨hdiv_lo, hdiv_hi, hlo_eq.symm ▸ hlo_lt, hlo_eq.symm ▸ htail_eq,
        htail_le, fun p hp1 hp2 ↦ hno_pos p (hlo_eq ▸ hp1) hp2⟩
  · rw [ite_eq_right hf, clientResult_pure]
    dsimp only [SegQueryUpInv]
    simp only [← hP_def]
    exact ⟨trivial, by omega, fun hc ↦ (hf hc).elim, fun _ ↦ h1 hf⟩

/-- Shared downward-phase invariant for `segQueryProg`. -/
private def SegQueryDownInv (h q : ℕ) (A : ℕ → ℤ) (s : Memory.State)
    (rem : ℕ) (vt : ℕ × ℕ) (t : Memory.State) : Prop :=
  let P := 2 ^ h
  t = s ∧ rem ≤ h ∧
  2 ^ (h - rem) ≤ vt.1 ∧ vt.1 < 2 * P ∧ segHi P vt.1 ≤ q ∧
  vt.2 = (intervalSum A (segHi P vt.1) q + P).toNat ∧
  vt.2 ≤ P ∧
  (∀ p, segHi P vt.1 ≤ p → p < q → intervalSum A p q ≤ 0) ∧
  P < intervalMaxSuff A (segLo P vt.1) (segHi P vt.1) + vt.2

private theorem segQueryDown_step {sumBase maxBase h q rem : ℕ} {A : ℕ → ℤ} {s t : Memory.State}
    {vt : ℕ × ℕ} (hinv : SegTreeInv sumBase maxBase h A s) (hqP : q ≤ 2 ^ h)
    (hi : SegQueryDownInv h q A s (rem + 1) vt t) :
    let P := 2 ^ h
    (vt.1 < P →
      vt.2 ≤ P ∧
      t.mem (maxBase + (2 * vt.1 + 1)) ≤ P ∧
      (t.mem (maxBase + (2 * vt.1 + 1)) + vt.2 ≤ P →
        P ≤ t.mem (sumBase + (2 * vt.1 + 1)) + vt.2 ∧
        t.mem (sumBase + (2 * vt.1 + 1)) ≤ 2 * P)) ∧
    SegQueryDownInv h q A s rem
      ((Memory.spec 0).clientResult t (segQueryDownStep (((sumBase, maxBase), P), vt)))
      ((Memory.spec 0).clientState t (segQueryDownStep (((sumBase, maxBase), P), vt))) := by
  set P := 2 ^ h with hP_def
  obtain ⟨ht, hrem_le, hv_pow, hv_hi, hv_q, hv_tail, hv_tle, hv_no, hv_hit⟩ := hi
  subst t
  rcases vt with ⟨v, toff⟩
  dsimp only at hv_pow hv_hi hv_q hv_tail hv_tle hv_no hv_hit
  simp only [← hP_def] at hv_pow hv_hi hv_q hv_tail hv_tle hv_no hv_hit
  have hst_eq := clientState_segQueryDownStep (((sumBase, maxBase), P), (v, toff)) s
  have hv1 : 1 ≤ v := le_trans (Nat.one_le_pow _ 2 (by decide)) hv_pow
  have hsafe : v < P →
      toff ≤ P ∧ s.mem (maxBase + (2 * v + 1)) ≤ P ∧
      (s.mem (maxBase + (2 * v + 1)) + toff ≤ P →
        P ≤ s.mem (sumBase + (2 * v + 1)) + toff ∧
        s.mem (sumBase + (2 * v + 1)) ≤ 2 * P) := by
    intro hvP
    have hR_node : s.mem (sumBase + (2 * v + 1)) =
          (intervalSum A (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) + P).toNat ∧
        s.mem (maxBase + (2 * v + 1)) =
          intervalMaxSuff A (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) :=
      hinv.2 (2 * v + 1) (by omega) (by omega)
    have hR_ord : segLo P (2 * v + 1) < segHi P (2 * v + 1) ∧ segHi P (2 * v + 1) ≤ P :=
      segLo_lt_segHi_le (h := h) (v := 2 * v + 1) (by omega) (by omega)
    have hmax_b := intervalMaxSuff_le_sub hinv.1 (le_of_lt hR_ord.1) hR_ord.2
    have hsum_b := intervalSum_bounds (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) hinv.1 hR_ord.2
    have hhi_v : segHi P v = segHi P (2 * v + 1) := segHi_internal hv1 hvP
    have hsum_comb : intervalSum A (segLo P (2 * v + 1)) q =
        intervalSum A (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) +
        intervalSum A (segHi P v) q := by
      rw [hhi_v]
      exact (intervalSum_add_intervalSum A (le_of_lt hR_ord.1) (by rw [← hhi_v]; exact hv_q)).symm
    have hcomb_b := intervalSum_bounds (segLo P (2 * v + 1)) q hinv.1 hqP
    have htail_b := intervalSum_bounds (segHi P v) q hinv.1 hqP
    have hv_tail' : toff = (intervalSum A (segHi P v) q + P).toNat := hv_tail
    refine ⟨hv_tle, by rw [hR_node.2]; omega, fun _ ↦
      ⟨by rw [hR_node.1, hv_tail']; omega, by rw [hR_node.1]; omega⟩⟩
  refine ⟨hsafe, ?_⟩
  rw [hst_eq]
  unfold segQueryDownStep
  dsimp only
  rw [clientResult_bind_read]
  have hd_eq : h - rem = (h - (rem + 1)) + 1 := by omega
  have hpow_step : 2 ^ (h - rem) = 2 * 2 ^ (h - (rem + 1)) := by rw [hd_eq, pow_succ']
  by_cases hvP : v < P
  · rw [ite_eq_left hvP, clientResult_bind_read]
    have hlo_v : segLo P v = segLo P (2 * v) := segLo_internal hv1 hvP
    have hhi_v : segHi P v = segHi P (2 * v + 1) := segHi_internal hv1 hvP
    have hmid : segHi P (2 * v) = segLo P (2 * v + 1) := segHi_left_eq_segLo_right hv1 hvP
    have hL_ord : segLo P (2 * v) < segHi P (2 * v) ∧ segHi P (2 * v) ≤ P :=
      segLo_lt_segHi_le (h := h) (v := 2 * v) (by omega) (by omega)
    have hR_ord : segLo P (2 * v + 1) < segHi P (2 * v + 1) ∧ segHi P (2 * v + 1) ≤ P :=
      segLo_lt_segHi_le (h := h) (v := 2 * v + 1) (by omega) (by omega)
    have hR_node : s.mem (sumBase + (2 * v + 1)) =
          (intervalSum A (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) + P).toNat ∧
        s.mem (maxBase + (2 * v + 1)) =
          intervalMaxSuff A (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) :=
      hinv.2 (2 * v + 1) (by omega) (by omega)
    by_cases hrc : P < s.mem (maxBase + (2 * v + 1)) + toff
    · rw [ite_eq_left hrc, clientResult_pure]
      dsimp only [SegQueryDownInv]
      simp only [← hP_def]
      refine ⟨trivial, by omega, by omega, by omega, hhi_v ▸ hv_q,
        hhi_v ▸ hv_tail, hv_tle, fun p hp1 hp2 ↦ hv_no p (hhi_v ▸ hp1) hp2, ?_⟩
      rw [← hR_node.2]; exact hrc
    · rw [ite_eq_right hrc, clientResult_bind_read, clientResult_pure]
      dsimp only [SegQueryDownInv]
      simp only [← hP_def]
      have hsumR_b := intervalSum_bounds (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) hinv.1 hR_ord.2
      have hsumT_b := intervalSum_bounds (segHi P v) q hinv.1 hqP
      have hsumC_eq : intervalSum A (segHi P (2 * v)) q =
          intervalSum A (segLo P (2 * v + 1)) (segHi P (2 * v + 1)) +
          intervalSum A (segHi P v) q := by
        rw [hmid, hhi_v]
        exact (intervalSum_add_intervalSum A (le_of_lt hR_ord.1) (by rw [← hhi_v]; exact hv_q)).symm
      have hsumC_b := intervalSum_bounds (segHi P (2 * v)) q hinv.1 hqP
      have hno_left : ∀ p, segHi P (2 * v) ≤ p → p < q → intervalSum A p q ≤ 0 := by
        intro p hp1 hp2
        by_cases hpv : segHi P v ≤ p
        · exact hv_no p hpv hp2
        · have hp_in : segLo P (2 * v + 1) ≤ p ∧ p ≤ segHi P (2 * v + 1) := by
            rw [← hmid, ← hhi_v]; omega
          have hsp : intervalSum A p q =
              intervalSum A p (segHi P (2 * v + 1)) + intervalSum A (segHi P v) q := by
            rw [hhi_v]
            exact (intervalSum_add_intervalSum A hp_in.2 (by rw [← hhi_v]; exact hv_q)).symm
          have hle_m := intervalSum_le_intervalMaxSuff A hp_in.1 hp_in.2
          rw [hR_node.2] at hrc
          have htail_nonpos : intervalSum A (segHi P v) q ≤ 0 := by
            by_cases heq : segHi P v = q
            · rw [heq, intervalSum_self]
            · exact hv_no (segHi P v) le_rfl (by omega)
          omega
      have hnew_nonpos : intervalSum A (segHi P (2 * v)) q ≤ 0 :=
        hno_left (segHi P (2 * v)) le_rfl (by rw [hmid]; omega)
      have hmax_split := intervalMaxSuff_split A (l := segLo P (2 * v)) (m := segHi P (2 * v))
        (r := segHi P (2 * v + 1)) (le_of_lt hL_ord.1) (by rw [hmid]; exact le_of_lt hR_ord.1)
      have hv_hit' : P < intervalMaxSuff A (segLo P (2 * v)) (segHi P (2 * v + 1)) + toff := by
        rw [← hlo_v, ← hhi_v]; exact hv_hit
      have hv_tail' : toff = (intervalSum A (segHi P v) q + P).toNat := hv_tail
      rw [hmax_split, hmid] at hv_hit'
      rw [hR_node.2] at hrc
      refine ⟨trivial, by omega, by omega, by omega, by rw [hmid]; omega, ?_, ?_,
        hno_left, ?_⟩
      · rw [hR_node.1, hv_tail', hsumC_eq]; omega
      · rw [hR_node.1, hv_tail']; omega
      · rw [hR_node.1, hv_tail', hmid]
        have htail_nonpos : intervalSum A (segHi P v) q ≤ 0 := by
          by_cases heq : segHi P v = q
          · rw [heq, intervalSum_self]
          · exact hv_no (segHi P v) le_rfl (by omega)
        omega
  · rw [ite_eq_right hvP, clientResult_pure]
    dsimp only [SegQueryDownInv]
    simp only [← hP_def]
    have hpow_leP : 2 ^ (h - rem) ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨trivial, by omega, le_trans hpow_leP (by omega), hv_hi, hv_q, hv_tail,
      hv_tle, hv_no, hv_hit⟩

/-- **Functional specification of `segQueryProg`**: returns `P = 2 ^ h` iff every suffix
`intervalSum A p q ≤ 0` (`p < q`), and otherwise returns the UNIQUE largest `p < q` with
`intervalSum A p q > 0`. -/
theorem segQueryProg_spec {sumBase maxBase h q : ℕ} {A : ℕ → ℤ} {s : Memory.State}
    (hinv : SegTreeInv sumBase maxBase h A s) (hqP : q ≤ 2 ^ h) :
    let P := 2 ^ h
    let res := (Memory.spec 0).clientResult s
      (segQueryProg (((sumBase, maxBase), (P, h)), q))
    (res = P → ∀ p < q, intervalSum A p q ≤ 0) ∧
    (res ≠ P → res < q ∧ 0 < intervalSum A res q ∧
      ∀ p, res < p → p < q → intervalSum A p q ≤ 0) := by
  set P := 2 ^ h
  dsimp only
  unfold segQueryProg
  dsimp only
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceIte, clientResult_pure]
    exact ⟨fun _ _ h ↦ (Nat.not_lt_zero _ h).elim, fun h ↦ (h rfl).elim⟩
  · simp only [hq0, ↓reduceIte, clientResult_bind, clientResult_read]
    have hq1 : 1 ≤ q := by omega
    rw [clientState_read]
    by_cases hm0 : 0 < s.mem (maxBase + (P + q - 1))
    · simp only [hm0, ↓reduceIte, clientResult_pure]
      have hPpos : 1 ≤ P := Nat.one_le_pow h 2 (by decide)
      have hu0_node : s.mem (sumBase + (P + q - 1)) =
            (intervalSum A (segLo P (P + q - 1)) (segHi P (P + q - 1)) + P).toNat ∧
          s.mem (maxBase + (P + q - 1)) =
            intervalMaxSuff A (segLo P (P + q - 1)) (segHi P (P + q - 1)) :=
        hinv.2 (P + q - 1) (by omega) (by omega)
      have hlo : segLo P (P + q - 1) = q - 1 := by rw [segLo_leaf (by omega)]; omega
      have hhi : segHi P (P + q - 1) = q := by rw [segHi_leaf (by omega)]; omega
      have hq_succ : q - 1 + 1 = q := by omega
      have hms : intervalMaxSuff A (q - 1) q = (A (q - 1)).toNat := by
        simpa only [hq_succ] using intervalMaxSuff_succ A (q - 1)
      have hsum_q : intervalSum A (q - 1) q = A (q - 1) := by
        simpa only [hq_succ] using intervalSum_succ A (q - 1)
      rw [hu0_node.2, hlo, hhi, hms] at hm0
      refine ⟨fun hc ↦ by omega, fun _ ↦ ⟨by omega, ?_, fun p hp1 hp2 ↦ by omega⟩⟩
      rw [hsum_q]
      omega
    · simp only [hm0, ↓reduceIte, clientResult_bind, clientResult_read]
      rw [clientState_read]
      have hup := iterate_invariant_of segQueryUpStep ((sumBase, maxBase), P)
        (SegQueryUpInv h q A s) (fun _ _ _ hi ↦ (segQueryUp_step hinv hqP hi).2)
        (segQueryUp_init hinv hq1 hqP hm0)
      rw [clientState_iterate_eq_of segQueryUpStep _ (fun _ _ ↦ clientState_segQueryUpStep _ _)]
      set upRes := (Memory.spec 0).clientResult s
        (iterate segQueryUpStep ((sumBase, maxBase), P) h
          (P + q - 1, (0, s.mem (sumBase + (P + q - 1)))))
      by_cases hf : upRes.2.1 = 0
      · simp only [hf, ↓reduceIte, clientResult_pure]
        refine ⟨fun _ p hp ↦ ?_, fun h ↦ (h rfl).elim⟩
        obtain ⟨hu1, hu2, _, _, _, hno⟩ := hup.2.2.1 hf
        have hu_eq1 : upRes.1 = 1 := by omega
        have h0 : segLo P 1 = 0 := segLo_root h
        exact hno p (by rw [hu_eq1, h0]; exact Nat.zero_le p) hp
      · simp only [hf, ↓reduceIte, clientResult_bind, clientResult_pure]
        obtain ⟨hf1, hf2, hhi_le, htail_eq, htail_le, hno_pos, hhit⟩ := hup.2.2.2 hf
        have hdn := iterate_invariant_of segQueryDownStep ((sumBase, maxBase), P)
          (SegQueryDownInv h q A s) (fun _ _ _ hi ↦ (segQueryDown_step hinv hqP hi).2)
          ⟨rfl, le_rfl, by simpa using hf1, hf2, hhi_le, htail_eq, htail_le, hno_pos, hhit⟩
        set downRes := (Memory.spec 0).clientResult s
          (iterate segQueryDownStep ((sumBase, maxBase), P) h (upRes.2.1, upRes.2.2))
        obtain ⟨_, _, hres_ge, hres_lt, hres_q, hres_tail, hres_tle, hres_no, hres_hit⟩ := hdn
        have hres_P : P ≤ downRes.1 := by simpa [P] using hres_ge
        have hlo_res : segLo P downRes.1 = downRes.1 - P := segLo_leaf hres_P
        have hhi_res : segHi P downRes.1 = downRes.1 - P + 1 := segHi_leaf hres_P
        change segHi P downRes.1 ≤ q at hres_q
        change downRes.2 = (intervalSum A (segHi P downRes.1) q + P).toNat at hres_tail
        change ∀ p, segHi P downRes.1 ≤ p → p < q → intervalSum A p q ≤ 0 at hres_no
        change P < intervalMaxSuff A (segLo P downRes.1) (segHi P downRes.1) + downRes.2 at hres_hit
        rw [hhi_res] at hres_q hres_tail hres_no hres_hit
        rw [hlo_res] at hres_hit
        have hsum_split : intervalSum A (downRes.1 - P) q =
            A (downRes.1 - P) + intervalSum A (downRes.1 - P + 1) q := by
          rw [← intervalSum_succ A (downRes.1 - P)]
          exact (intervalSum_add_intervalSum A (Nat.le_succ _) hres_q).symm
        have hmax_leaf : intervalMaxSuff A (downRes.1 - P) (downRes.1 - P + 1) =
            (A (downRes.1 - P)).toNat := intervalMaxSuff_succ A (downRes.1 - P)
        have htail_b := intervalSum_bounds (downRes.1 - P + 1) q hinv.1 hqP
        have hA_b := hinv.1 (downRes.1 - P) (by omega)
        rw [hmax_leaf] at hres_hit
        refine ⟨fun hc ↦ by omega, fun _ ↦ ⟨by omega, ?_, fun p hp1 hp2 ↦ hres_no p (by omega) hp2⟩⟩
        rw [hsum_split]; omega

theorem segQueryProg_realizes :
    Realizes .exact segQueryProg (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((sumBase, maxBase), (P, h)) := d.1
        let q := d.2
        P = 2 ^ h ∧ q ≤ P ∧
        Fits w (sumBase + 2 * P) ∧ Fits w (maxBase + 2 * P) ∧ Fits w (4 * P) ∧
        SegTreeValid sumBase maxBase h s)
      (fun _ _ ↦ 0) := by
  unfold segQueryProg
  realize [segQueryUpStep_realizes, segQueryDownStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨sumBase, maxBase⟩, ⟨P, h'⟩⟩, q⟩
    obtain ⟨hP, hqP, hfs, hfm, hf4, ⟨A, hinv⟩⟩ := h
    dsimp only at *
    have hPpos : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow _ 2 (by decide)
    try first
    | omega
    | (refine hfs.of_le ?_; omega)
    | (refine hfm.of_le ?_; omega)
  -- Subgoal 1: `iterationSafe segQueryUpStep`
  · subst hP
    have hq1 : 1 ≤ q := by omega
    refine iterationSafe_of_stepInv _ _ w _ (SegQueryUpInv h' q A s)
      (fun _ _ _ hi ↦ ?_) (segQueryUp_init hinv hq1 hqP (by assumption))
    obtain ⟨hsafe, hnext⟩ := segQueryUp_step hinv hqP hi
    exact ⟨⟨hfs, hfm, hf4, hsafe⟩, hnext⟩
  -- Subgoal 2: `iterationSafe segQueryDownStep`
  · subst hP
    have hq1 : 1 ≤ q := by omega
    have hup := iterate_invariant_of segQueryUpStep ((sumBase, maxBase), 2 ^ h')
      (SegQueryUpInv h' q A s) (fun _ _ _ hi ↦ (segQueryUp_step hinv hqP hi).2)
      (segQueryUp_init hinv hq1 hqP (by assumption))
    obtain ⟨hf1, hf2, hhi_le, htail_eq, htail_le, hno_pos, hhit⟩ := hup.2.2.2 (by assumption)
    have hst_up := clientState_iterate_eq_of segQueryUpStep ((sumBase, maxBase), 2 ^ h')
      (fun _ _ ↦ clientState_segQueryUpStep _ _) h'
      (2 ^ h' + q - 1, (0, s.mem (sumBase + (2 ^ h' + q - 1)))) s
    refine iterationSafe_of_stepInv _ _ w _ (SegQueryDownInv h' q A s)
      (fun _ _ _ hi ↦ ?_)
      ⟨hst_up, le_rfl, by simpa using hf1, hf2, hhi_le, htail_eq, htail_le, hno_pos, hhit⟩
    obtain ⟨hsafe, hnext⟩ := segQueryDown_step hinv hqP hi
    exact ⟨⟨hfs, hfm, hf4, hsafe⟩, hnext⟩
  -- Subgoal 3: `P ≤ downRes.1`
  · subst hP
    have hq1 : 1 ≤ q := by omega
    have hup := iterate_invariant_of segQueryUpStep ((sumBase, maxBase), 2 ^ h')
      (SegQueryUpInv h' q A s) (fun _ _ _ hi ↦ (segQueryUp_step hinv hqP hi).2)
      (segQueryUp_init hinv hq1 hqP (by assumption))
    obtain ⟨hf1, hf2, hhi_le, htail_eq, htail_le, hno_pos, hhit⟩ := hup.2.2.2 (by assumption)
    have hst_up := clientState_iterate_eq_of segQueryUpStep ((sumBase, maxBase), 2 ^ h')
      (fun _ _ ↦ clientState_segQueryUpStep _ _) h'
      (2 ^ h' + q - 1, (0, s.mem (sumBase + (2 ^ h' + q - 1)))) s
    have hdn := iterate_invariant_of segQueryDownStep ((sumBase, maxBase), 2 ^ h')
      (SegQueryDownInv h' q A s) (fun _ _ _ hi ↦ (segQueryDown_step hinv hqP hi).2)
      ⟨rfl, le_rfl, by simpa using hf1, hf2, hhi_le, htail_eq, htail_le, hno_pos, hhit⟩
    rw [hst_up]
    simpa using hdn.2.2.1

theorem validHistory_segQueryProg {w F sumBase maxBase h q : ℕ} {A : ℕ → ℤ} {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ F ≤ s.frontier) (hF1 : 1 ≤ F)
    (hsum : sumBase + 2 * 2 ^ h ≤ F) (hmax : maxBase + 2 * 2 ^ h ≤ F)
    (hinv : SegTreeInv sumBase maxBase h A s) (hqP : q ≤ 2 ^ h) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (segQueryProg (((sumBase, maxBase), (2 ^ h, h)), q))) := by
  set P := 2 ^ h
  unfold segQueryProg
  dsimp only
  by_cases hq0 : q = 0
  · simp only [hq0, ↓reduceIte]; exact validHistory_pure _ _ _
  · simp only [hq0, ↓reduceIte]
    have hq1 : 1 ≤ q := by omega
    have hu0_hi : P + q - 1 < 2 * P := by omega
    refine validHistory_read_bind (by have := hs.2; omega) ?_
    by_cases hm0 : 0 < s.mem (maxBase + (P + q - 1))
    · simp only [hm0, ↓reduceIte]; exact validHistory_pure _ _ _
    · simp only [hm0, ↓reduceIte]
      refine validHistory_read_bind (by have := hs.2; omega) ?_
      have hup_vh : ∀ k st t, SegQueryUpInv h q A s k st t →
          (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (iterate segQueryUpStep ((sumBase, maxBase), P) k st)) := by
        intro k
        induction k with
        | zero => intro _ _ _; exact validHistory_pure _ _ _
        | succ k ih =>
          intro st t hi
          dsimp only [iterate]
          obtain ⟨hsafe, hnext⟩ := segQueryUp_step hinv hqP hi
          have ht : t = s := hi.1
          have hstep_vh : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
              (segQueryUpStep (((sumBase, maxBase), P), st))) := by
            subst t
            unfold segQueryUpStep
            dsimp only
            refine validHistory_read_bind (by have := hs.2; omega) ?_
            split_ifs with hf hodd
            · obtain ⟨_, hu_lt, _, _⟩ := hsafe hf
              refine validHistory_read_bind (by have := hs.2; omega) ?_
              split_ifs
              · exact validHistory_pure _ _ _
              · exact validHistory_read_bind (by have := hs.2; omega) (validHistory_pure _ _ _)
            · exact validHistory_pure _ _ _
            · exact validHistory_pure _ _ _
          exact validHistory_bind_step hstep_vh (ih _ _ hnext)
      have hinit := segQueryUp_init hinv hq1 hqP hm0
      refine validHistory_bind_step (hup_vh h _ _ hinit) ?_
      rw [clientState_iterate_eq_of segQueryUpStep _ (fun _ _ ↦ clientState_segQueryUpStep _ _)]
      have hup := iterate_invariant_of segQueryUpStep ((sumBase, maxBase), P)
        (SegQueryUpInv h q A s) (fun _ _ _ hi ↦ (segQueryUp_step hinv hqP hi).2) hinit
      by_cases hf : ((Memory.spec 0).clientResult s
          (iterate segQueryUpStep ((sumBase, maxBase), P) h
            (P + q - 1, (0, s.mem (sumBase + (P + q - 1)))))).2.1 = 0
      · simp only [hf, ↓reduceIte]; exact validHistory_pure _ _ _
      · simp only [hf, ↓reduceIte]
        obtain ⟨hf1, hf2, hhi_le, htail_eq, htail_le, hno_pos, hhit⟩ := hup.2.2.2 hf
        have hdn_vh : ∀ k vt t, SegQueryDownInv h q A s k vt t →
            (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
              (iterate segQueryDownStep ((sumBase, maxBase), P) k vt)) := by
          intro k
          induction k with
          | zero => intro _ _ _; exact validHistory_pure _ _ _
          | succ k ih =>
            intro vt t hi
            dsimp only [iterate]
            obtain ⟨_, hnext⟩ := segQueryDown_step hinv hqP hi
            have ht : t = s := hi.1
            have hstep_vh : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
                (segQueryDownStep (((sumBase, maxBase), P), vt))) := by
              subst t
              unfold segQueryDownStep
              dsimp only
              refine validHistory_read_bind (by have := hs.2; omega) ?_
              split_ifs with hvP
              · refine validHistory_read_bind (by have := hs.2; omega) ?_
                split_ifs
                · exact validHistory_pure _ _ _
                · exact validHistory_read_bind (by have := hs.2; omega) (validHistory_pure _ _ _)
              · exact validHistory_pure _ _ _
            exact validHistory_bind_step hstep_vh (ih _ _ hnext)
        exact validHistory_bind_step
          (hdn_vh h _ s ⟨rfl, le_rfl, by simpa using hf1, hf2, hhi_le, htail_eq, htail_le,
            hno_pos, hhit⟩)
          (validHistory_pure _ _ _)

theorem memoryCost_segQueryProg_le (sumBase maxBase P h q : ℕ) (s : Memory.State) :
    memoryCost (segQueryProg (((sumBase, maxBase), (P, h)), q)) s ≤ 6 * h + 2 := by
  unfold segQueryProg
  dsimp only
  split_ifs with hq0
  · simp
  · have hup : ∀ st t, memoryCost (segQueryUpStep (((sumBase, maxBase), P), st)) t ≤ 3 := by
      intro st t
      unfold segQueryUpStep
      dsimp only
      exact le_trans (memoryCost_bind_le (memoryCost_read 0 t).le fun _ t1 ↦
        memoryCost_ite_le (k := 2)
          (memoryCost_ite_le (k := 2)
            (memoryCost_bind_le (memoryCost_read _ t1).le fun _ t2 ↦
              memoryCost_ite_le (k := 1) ((memoryCost_pure _ t2).le.trans (Nat.zero_le 1))
                (memoryCost_bind_le (memoryCost_read _ t2).le fun _ t3 ↦
                  (memoryCost_pure _ t3).le))
            ((memoryCost_pure _ t1).le.trans (Nat.zero_le 2)))
          ((memoryCost_pure _ t1).le.trans (Nat.zero_le 2))) (by decide)
    have hdn : ∀ vt t, memoryCost (segQueryDownStep (((sumBase, maxBase), P), vt)) t ≤ 3 := by
      intro vt t
      unfold segQueryDownStep
      dsimp only
      exact le_trans (memoryCost_bind_le (memoryCost_read 0 t).le fun _ t1 ↦
        memoryCost_ite_le (k := 2)
          (memoryCost_bind_le (memoryCost_read _ t1).le fun _ t2 ↦
            memoryCost_ite_le (k := 1) ((memoryCost_pure _ t2).le.trans (Nat.zero_le 1))
              (memoryCost_bind_le (memoryCost_read _ t2).le fun _ t3 ↦
                (memoryCost_pure _ t3).le))
          ((memoryCost_pure _ t1).le.trans (Nat.zero_le 2))) (by decide)
    exact le_trans (memoryCost_bind_le (memoryCost_read _ s).le fun _ t1 ↦
      memoryCost_ite_le (k := 6 * h + 1)
        ((memoryCost_pure _ t1).le.trans (Nat.zero_le _))
        (le_trans (memoryCost_bind_le (memoryCost_read _ t1).le fun _ t2 ↦
          memoryCost_bind_le (memoryCost_iterate_le_of segQueryUpStep 3 ((sumBase, maxBase), P) hup
            h _ t2) fun upRes t3 ↦
            memoryCost_ite_le (k := 3 * h)
              ((memoryCost_pure P t3).le.trans (Nat.zero_le _))
              (le_trans (memoryCost_bind_le (memoryCost_iterate_le_of segQueryDownStep 3
                ((sumBase, maxBase), P) hdn h _ t3) fun _ t4 ↦ (memoryCost_pure _ t4).le)
                (by omega)))
          (by omega)))
      (by omega)

end Papers.arxiv_2406_03632

end
