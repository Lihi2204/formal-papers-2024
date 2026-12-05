module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05841.Defs
public import Papers.arxiv_2401_05841.VattaniGeometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vattani Two-Sequence DBA Instance and Monotone Assignment Map (`arXiv:2401.05841`, Section 4)

This module constructs the equal-length two-sequence planar DBA instance `vattaniDBAInstance` and
its valid irredundant DBA assignment map `vattaniDBAAssign` for Section 4 of Frederik Brüning,
Anne Driemel, Alperen Ergür, and Heiko Röglin, *On the number of iterations of the DBA algorithm*
(`main.tex:444-466,526`).

## Main definitions

* `warpingPathOfMonoSurj`: builds an irredundant `WarpingPath m k` from any monotone surjective
  function `f : Fin m → Fin k` with step size at most `1`.
* `vattaniSeqLen`, `vattaniCenterCount`, `vattaniBalLen2`, `balPos`, `DBAPointTag`, `seq1Tag`,
  `seq2Tag`, `vattaniDBAInstance`: the balanced two-sequence planar DBA instance of common length
  `m = b + 2500 * M + 32200 * M * g` and `k = b + (2 * g + 1)` centers.
* `fullOwner`, `isStealState`, `isLeftStealState`, `stealOffset`, `stealSlot`, `stealGadgetPt`,
  `seq2Owner`, `vattaniDBAAssign`: the exact DBA assignment map matching the nearest-neighbor
  `k`-means partition on `γ₁` and stealing a single boundary copy on `γ₂` whenever `c_e(G_{i+1})`
  owns no point of `γ₂` (`cfg i ∈ {S2, S3, S4, S5}`).

## Main results

* `isIrredundant_warpingPathOfMonoSurj`, `warpingCost_warpingPathOfMonoSurj`,
  `vattaniDBAAssign_isIrredundant`.
* `card_seq1Tag_eq`, `card_seq2Tag_eq`, `seq1Count_add_seq2Count_vat`: exact copy multiplicities.
* `seq2Owner_eq_fullOwner_iff`, `seq2Owner_stealSlot_eq`: exact characterization of stolen slots.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators

/-! ### Part 1: Monotone Surjective Warping Paths -/

/-- Construct an irredundant `WarpingPath m k` from any monotone surjective function
`f : Fin m → Fin k` whose consecutive steps increase by at most `1`. -/
def warpingPathOfMonoSurj {m k : ℕ} (hm : 0 < m) (_hk : 0 < k) (f : Fin m → Fin k)
    (hmono : ∀ t (ht : t + 1 < m), (f ⟨t, by omega⟩).val ≤ (f ⟨t + 1, ht⟩).val)
    (hstep : ∀ t (ht : t + 1 < m), (f ⟨t + 1, ht⟩).val ≤ (f ⟨t, by omega⟩).val + 1)
    (h0 : (f ⟨0, hm⟩).val = 0)
    (hlast : (f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val + 1 = k) :
    WarpingPath m k where
  toList := (List.finRange m).map fun t ↦ (t, f t)
  nonempty := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  head_eq := by
    rw [List.head_eq_getElem]
    simp [h0]
  last_eq := by
    rw [List.getLast_eq_getElem]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    exact ⟨by simp; omega, by simpa using hlast⟩
  chain := by
    rw [List.isChain_iff_getElem]
    intro r hr
    simp only [List.length_map, List.length_finRange] at hr
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, isWarpingStep_iff]
    have h1 := hmono r hr
    have h2 := hstep r hr
    by_cases heq : (f ⟨r + 1, hr⟩).val = (f ⟨r, by omega⟩).val
    · right; left; exact ⟨trivial, heq⟩
    · right; right; exact ⟨trivial, by omega⟩

/-- Membership characterization for `warpingPathOfMonoSurj`. -/
theorem mem_warpingPathOfMonoSurj {m k : ℕ} {hm : 0 < m} {hk : 0 < k} {f : Fin m → Fin k}
    {hmono hstep h0 hlast} (p : Fin m × Fin k) :
    p ∈ (warpingPathOfMonoSurj hm hk f hmono hstep h0 hlast).toList ↔ p.2 = f p.1 := by
  simp only [warpingPathOfMonoSurj, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨t, ht⟩
    have h1 : t = p.1 := congrArg Prod.fst ht
    have h2 : f t = p.2 := congrArg Prod.snd ht
    exact h2.symm.trans (congrArg f h1)
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

/-- Every warping path produced by `warpingPathOfMonoSurj` is irredundant (every step increments
the first coordinate by `1`, so no L-turn can occur). -/
theorem isIrredundant_warpingPathOfMonoSurj {m k : ℕ} {hm : 0 < m} {hk : 0 < k}
    {f : Fin m → Fin k} {hmono hstep h0 hlast} :
    (warpingPathOfMonoSurj hm hk f hmono hstep h0 hlast).IsIrredundant := by
  rw [WarpingPath.isIrredundant_iff_fin]
  rintro ⟨r, hr⟩ hturn
  simp only [warpingPathOfMonoSurj, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hturn
  omega

/-- Exact warping cost of `warpingPathOfMonoSurj`: one squared-distance term per `t : Fin m`. -/
theorem warpingCost_warpingPathOfMonoSurj {d m k : ℕ} {hm : 0 < m} {hk : 0 < k}
    (γ : PointSeq d m) (C : PointSeq d k) {f : Fin m → Fin k} {hmono hstep h0 hlast} :
    warpingCost γ C (warpingPathOfMonoSurj hm hk f hmono hstep h0 hlast) =
      ∑ t : Fin m, sqEuclidDist (γ t) (C (f t)) := by
  rw [warpingCost_eq_list_sum]
  simp only [warpingPathOfMonoSurj, List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def]

/-! ### Part 2: Equal-Length Two-Sequence Vattani DBA Instance (`main.tex:444,526`) -/

/-- Common sequence length `m = b + 2500 * M + 32200 * M * g` of both input sequences `γ₁, γ₂`
in the balanced Vattani DBA instance (`main.tex:444,526`). -/
@[expose]
def vattaniSeqLen (g b M : ℕ) : ℕ :=
  b + 2500 * M + 32200 * M * g

theorem vattaniSeqLen_eq (g b M : ℕ) : vattaniSeqLen g b M = b + 2500 * M + 32200 * M * g := rfl

/-- Number of centers `k = b + (2 * g + 1)` in the balanced Vattani DBA instance. -/
@[expose]
def vattaniCenterCount (g b : ℕ) : ℕ :=
  b + (2 * g + 1)

theorem vattaniCenterCount_eq (g b : ℕ) : vattaniCenterCount g b = b + (2 * g + 1) := rfl

/-- Prefix length of balancing points on the second sequence `γ₂`. -/
@[expose]
def vattaniBalLen2 (g b M : ℕ) : ℕ :=
  b + 31899 * M * g

theorem vattaniBalLen2_eq (g b M : ℕ) : vattaniBalLen2 g b M = b + 31899 * M * g := rfl

/-- Horizontal spacing between far-away balancing gadgets (`balStep g = (2g + 2) * 1000 * r_g`). -/
@[expose]
noncomputable def balStep (g : ℕ) : ℝ :=
  (2 * (g : ℝ) + 2) * (1000 * vRad g)

theorem balStep_eq (g : ℕ) : balStep g = (2 * (g : ℝ) + 2) * (1000 * vRad g) := rfl

/-- Position of balancing gadget `r : Fin b`, placed far to the left on the negative x-axis. -/
@[expose]
noncomputable def balPos (g b : ℕ) (r : Fin b) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (-(((b - r.val : ℕ) : ℝ) * balStep g)) 0

@[simp]
theorem balPos_zero (g b : ℕ) (r : Fin b) :
    balPos g b r 0 = -(((b - r.val : ℕ) : ℝ) * balStep g) :=
  pt2_zero _ _

/-- Tag identifying the logical point of the balanced Vattani instance (`bal r` or `vat p`). -/
inductive DBAPointTag (g b : ℕ) : Type
  | bal (r : Fin b)
  | vat (p : VattaniPt g)
  deriving DecidableEq

/-- Euclidean position of a tagged point in `ℝ²`. -/
@[expose]
noncomputable def DBAPointTag.pos {g b : ℕ} : DBAPointTag g b → EuclideanSpace ℝ (Fin 2)
  | .bal r => balPos g b r
  | .vat p => p.pos

@[simp]
theorem DBAPointTag.pos_bal {g b : ℕ} (r : Fin b) :
    (DBAPointTag.bal r : DBAPointTag g b).pos = balPos g b r := rfl

@[simp]
theorem DBAPointTag.pos_vat {g b : ℕ} (p : VattaniPt g) :
    (DBAPointTag.vat p : DBAPointTag g b).pos = p.pos := rfl

/-- Logical tag of index `t` on the first sequence `γ₁` (`main.tex:444,526`). -/
@[expose]
def seq1Tag {g b M : ℕ} (hM : 1 ≤ M) (t : Fin (vattaniSeqLen g b M)) : DBAPointTag g b :=
  if h1 : t.val < b then .bal ⟨t.val, h1⟩
  else if _h2 : t.val < b + 2500 * M then .vat .ptF
  else
    let u := t.val - (b + 2500 * M)
    let i : Fin g := ⟨u / (32200 * M), by
      have ht := t.isLt; unfold vattaniSeqLen at ht
      have hpos : 0 < 32200 * M := by omega
      have hcomm := Nat.mul_comm (32200 * M) g
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)⟩
    let r := u % (32200 * M)
    if r < 27400 * M then .vat (.gadget i .E)
    else if r < 30500 * M then .vat (.gadget i .D)
    else if r < 31600 * M then .vat (.gadget i .C)
    else if r < 32000 * M then .vat (.gadget i .B)
    else .vat (.gadget i .A)

/-- Logical tag of index `t` on the second sequence `γ₂` (`main.tex:444,526`). -/
@[expose]
def seq2Tag {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (t : Fin (vattaniSeqLen g b M)) :
    DBAPointTag g b :=
  if h1 : t.val < b - 1 then .bal ⟨t.val, by omega⟩
  else if _h2 : t.val < vattaniBalLen2 g b M then .bal ⟨b - 1, by omega⟩
  else if _h3 : t.val < vattaniBalLen2 g b M + 2500 * M then .vat .ptF
  else
    let u := t.val - (vattaniBalLen2 g b M + 2500 * M)
    let i : Fin g := ⟨u / (301 * M), by
      have ht := t.isLt; unfold vattaniSeqLen at ht
      have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
      have hpos : 0 < 301 * M := by omega
      have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)⟩
    let r := u % (301 * M)
    if r < 100 * M then .vat (.gadget i .P)
    else if r < 101 * M then .vat (.gadget i .Q)
    else .vat (.gadget i .A)

/-- Equal-length two-sequence planar DBA instance `X` (`main.tex:444,526`). -/
@[expose]
noncomputable def vattaniDBAInstance (g b M : ℕ) (hb : 1 ≤ b) (hM : 1 ≤ M) :
    PointSeqInstance 2 2 (vattaniSeqLen g b M) :=
  fun q t ↦
    match q with
    | 0 => (seq1Tag hM t).pos
    | 1 => (seq2Tag hb hM t).pos

@[simp]
theorem vattaniDBAInstance_zero (g b M : ℕ) (hb : 1 ≤ b) (hM : 1 ≤ M)
    (t : Fin (vattaniSeqLen g b M)) :
    vattaniDBAInstance g b M hb hM 0 t = (seq1Tag hM t).pos := rfl

@[simp]
theorem vattaniDBAInstance_one (g b M : ℕ) (hb : 1 ≤ b) (hM : 1 ≤ M)
    (t : Fin (vattaniSeqLen g b M)) :
    vattaniDBAInstance g b M hb hM 1 t = (seq2Tag hb hM t).pos := rfl

/-! ### Part 3: Four-State Steal Rule and Valid DBA Assignment Map (`main.tex:466`) -/

/-- Exact `k`-means owner in `Fin (b + (2 * g + 1))` of a tagged point under configuration `cfg`. -/
@[expose]
def fullOwner {g b : ℕ} (cfg : Fin g → GadgetState) :
    DBAPointTag g b → Fin (vattaniCenterCount g b)
  | .bal r => ⟨r.val, by unfold vattaniCenterCount; omega⟩
  | .vat p => ⟨b + (cfgOwner cfg p).val, by unfold vattaniCenterCount; omega⟩

@[simp]
theorem fullOwner_bal {g b : ℕ} (cfg : Fin g → GadgetState) (r : Fin b) :
    fullOwner cfg (.bal r) = ⟨r.val, by unfold vattaniCenterCount; omega⟩ := rfl

@[simp]
theorem fullOwner_vat {g b : ℕ} (cfg : Fin g → GadgetState) (p : VattaniPt g) :
    fullOwner (b := b) cfg (.vat p) =
      ⟨b + (cfgOwner cfg p).val, by unfold vattaniCenterCount; omega⟩ := rfl

/-- Predicate: center `b + 2 * i + 1` (`c_e(G_{i+1})`) owns no point on `γ₂` under `cfg` and
therefore steals a single boundary copy on `γ₂`. This occurs iff `cfg i ∈ {S2, S3, S4, S5}`. -/
@[expose]
def isStealState (s : GadgetState) : Bool :=
  s == .S2 || s == .S3 || s == .S4 || s == .S5

theorem isStealState_eq_true_iff (s : GadgetState) :
    isStealState s = true ↔ s = .S2 ∨ s = .S3 ∨ s = .S4 ∨ s = .S5 := by
  cases s <;> decide

/-- Predicate: `c_e(G_{i+1})` steals from the left neighbor center `b + 2 * i` (`S2, S4, S5`),
as opposed to stealing from `c_a(G_{i+1}) = b + 2 * i + 2` (`S3`). -/
@[expose]
def isLeftStealState (s : GadgetState) : Bool :=
  s == .S2 || s == .S4 || s == .S5

theorem isLeftStealState_eq_true_iff (s : GadgetState) :
    isLeftStealState s = true ↔ s = .S2 ∨ s = .S4 ∨ s = .S5 := by
  cases s <;> decide

@[simp] theorem isLeftStealState_S2 : isLeftStealState .S2 = true := rfl
@[simp] theorem isLeftStealState_S3 : isLeftStealState .S3 = false := rfl
@[simp] theorem isLeftStealState_S4 : isLeftStealState .S4 = true := rfl
@[simp] theorem isLeftStealState_S5 : isLeftStealState .S5 = true := rfl

/-- Offset `r ∈ [0, 301 * M)` inside gadget `i`'s `γ₂`-block of the single stolen copy when
`isStealState s = true`:
* `S2, S5`: `101 * M - 1` (last copy of `Q_i`),
* `S3`: `0` (first copy of `P_i`),
* `S4`: `100 * M - 1` (last copy of `P_i`). -/
@[expose]
def stealOffset (M : ℕ) : GadgetState → ℕ
  | .S2 | .S5 => 101 * M - 1
  | .S3 => 0
  | .S4 => 100 * M - 1
  | _ => 0

theorem stealOffset_ne_one {M : ℕ} (hM : 2 ≤ M) (s : GadgetState) : stealOffset M s ≠ 1 := by
  cases s <;> simp [stealOffset] <;> omega

/-- Global index on `γ₂` of the single stolen copy for gadget `i` in steal state `s`. -/
@[expose]
def stealSlot (g b M : ℕ) (i : Fin g) (s : GadgetState) : ℕ :=
  vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + stealOffset M s

theorem stealSlot_eq (g b M : ℕ) (i : Fin g) (s : GadgetState) :
    stealSlot g b M i s = vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + stealOffset M s :=
  rfl

/-- Gadget point type stolen by `c_e(G_{i+1})` in state `s` (`Q` for `S2, S5`, `P` otherwise). -/
@[expose]
def stealGadgetPt : GadgetState → GadgetPt
  | .S2 | .S5 => .Q
  | _ => .P

@[simp] theorem stealGadgetPt_S2 : stealGadgetPt .S2 = .Q := rfl
@[simp] theorem stealGadgetPt_S3 : stealGadgetPt .S3 = .P := rfl
@[simp] theorem stealGadgetPt_S4 : stealGadgetPt .S4 = .P := rfl
@[simp] theorem stealGadgetPt_S5 : stealGadgetPt .S5 = .Q := rfl

theorem stealGadgetPt_eq_P_or_Q (s : GadgetState) :
    stealGadgetPt s = .P ∨ stealGadgetPt s = .Q := by
  cases s <;> simp [stealGadgetPt]

/-- Local owner value in `{0, 1, 2}` on `γ₂` at offset `r < 301 * M` in a gadget of state `s`. -/
def seq2LocalOwner (M : ℕ) (s : GadgetState) (r : ℕ) : ℕ :=
  if isStealState s = true ∧ r = stealOffset M s then 1
  else if r < 100 * M then (localOwner s .P).val
  else if r < 101 * M then (localOwner s .Q).val
  else (localOwner s .A).val

/-- Point-level owner map on `γ₂` for `vattaniDBAAssign`: agrees with `fullOwner cfg (seq2Tag t)`
everywhere except at `t = stealSlot g b M i (cfg i)` when `isStealState (cfg i) = true`, where it
assigns that single copy to `c_e(G_{i+1}) = b + 2 * i + 1` (`main.tex:466`). -/
def seq2Owner {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (cfg : Fin g → GadgetState)
    (t : Fin (vattaniSeqLen g b M)) : Fin (vattaniCenterCount g b) :=
  if hpre : t.val < vattaniBalLen2 g b M + 2500 * M then
    fullOwner cfg (seq2Tag hb hM t)
  else
    let u := t.val - (vattaniBalLen2 g b M + 2500 * M)
    let i : Fin g := ⟨u / (301 * M), by
      have ht := t.isLt; unfold vattaniSeqLen at ht
      have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
      have hpos : 0 < 301 * M := by omega
      have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)⟩
    let r := u % (301 * M)
    if isStealState (cfg i) = true ∧ r = stealOffset M (cfg i) then
      ⟨b + (2 * i.val + 1), by unfold vattaniCenterCount; omega⟩
    else
      fullOwner cfg (seq2Tag hb hM t)

theorem localOwner_E (s : GadgetState) : (localOwner s .E).val = 1 := by
  cases s <;> decide

theorem localOwner_A (s : GadgetState) : (localOwner s .A).val = 2 := by
  cases s <;> decide

theorem localOwner_seq1_mono (s : GadgetState) :
    (localOwner s .E).val ≤ (localOwner s .D).val ∧
    (localOwner s .D).val ≤ (localOwner s .C).val ∧
    (localOwner s .C).val ≤ (localOwner s .B).val ∧
    (localOwner s .B).val ≤ (localOwner s .A).val := by
  cases s <;> decide

theorem cfgOwner_gadget_val' {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g)
    (pt : GadgetPt) :
    (cfgOwner cfg (.gadget i pt)).val = 2 * i.val + (localOwner (cfg i) pt).val :=
  cfgOwner_gadget_val cfg i pt

theorem localOwner_stealGadgetPt (s : GadgetState) (hst : isStealState s = true) :
    (localOwner s (stealGadgetPt s)).val = if isLeftStealState s = true then 0 else 2 := by
  revert hst; cases s <;> decide

theorem isStealState_eq_or (s : GadgetState) :
    isStealState s = true ↔ isLeftStealState s = true ∨ s = .S3 := by
  cases s <;> decide

private theorem localOwner_P_val (s : GadgetState) :
    (localOwner s .P).val =
      match s with
      | .S1 | .S2 | .S4 | .S5 => 0
      | .S3 => 2
      | .S0 | .S6 | .S7 | .S8 => 1 := by
  cases s <;> decide

private theorem localOwner_Q_val (s : GadgetState) :
    (localOwner s .Q).val =
      match s with
      | .S2 | .S5 => 0
      | .S3 | .S4 => 2
      | .S0 | .S1 | .S6 | .S7 | .S8 => 1 := by
  cases s <;> decide

private theorem seq2LocalOwner_zero {M : ℕ} (hM : 1 ≤ M) (s : GadgetState) :
    seq2LocalOwner M s 0 = 0 ∨ seq2LocalOwner M s 0 = 1 := by
  cases s <;>
    simp [seq2LocalOwner, isStealState, stealOffset, localOwner_P_val, localOwner_Q_val,
      localOwner_A] <;> split_ifs <;> omega

private theorem seq2LocalOwner_last {M : ℕ} (hM : 1 ≤ M) (s : GadgetState) :
    seq2LocalOwner M s (301 * M - 1) = 2 := by
  cases s <;>
    (simp [seq2LocalOwner, isStealState, stealOffset, localOwner_P_val, localOwner_Q_val,
      localOwner_A]; try split_ifs) <;> omega

private theorem seq2LocalOwner_mono_step {M : ℕ} (hM : 1 ≤ M) (s : GadgetState)
    {r : ℕ} (hr : r + 1 < 301 * M) :
    seq2LocalOwner M s r ≤ seq2LocalOwner M s (r + 1) ∧
    seq2LocalOwner M s (r + 1) ≤ seq2LocalOwner M s r + 1 := by
  cases s <;>
    simp [seq2LocalOwner, isStealState, stealOffset, localOwner_P_val, localOwner_Q_val,
      localOwner_A] <;> split_ifs <;> omega

/-- Exact index value of `fullOwner cfg (seq1Tag hM t)` for any `t`. -/
theorem fullOwner_seq1_val {g b M : ℕ} (hM : 1 ≤ M) (cfg : Fin g → GadgetState)
    (t : Fin (vattaniSeqLen g b M)) :
    (fullOwner cfg (seq1Tag hM t)).val =
      if _h1 : t.val < b then t.val
      else if _h2 : t.val < b + 2500 * M then b
      else
        let u := t.val - (b + 2500 * M)
        let i : Fin g := ⟨u / (32200 * M), by
          have ht := t.isLt; unfold vattaniSeqLen at ht
          have hcomm := Nat.mul_comm (32200 * M) g
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 32200 * M)).mpr (by omega)⟩
        let r := u % (32200 * M)
        b + 2 * i.val +
          if r < 27400 * M then (localOwner (cfg i) .E).val
          else if r < 30500 * M then (localOwner (cfg i) .D).val
          else if r < 31600 * M then (localOwner (cfg i) .C).val
          else if r < 32000 * M then (localOwner (cfg i) .B).val
          else (localOwner (cfg i) .A).val := by
  simp only [seq1Tag]
  split_ifs with h1 h2 hE hD hC hB
  · simp [fullOwner]
  · simp [fullOwner]
  all_goals (simp only [fullOwner, cfgOwner_gadget_val']; omega)

/-- Exact index value of `seq2Owner hb hM cfg t` for any `t`. -/
theorem seq2Owner_val {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (cfg : Fin g → GadgetState)
    (t : Fin (vattaniSeqLen g b M)) :
    (seq2Owner hb hM cfg t).val =
      if _h1 : t.val < b - 1 then t.val
      else if _h2 : t.val < vattaniBalLen2 g b M then b - 1
      else if _h3 : t.val < vattaniBalLen2 g b M + 2500 * M then b
      else
        let u := t.val - (vattaniBalLen2 g b M + 2500 * M)
        let i : Fin g := ⟨u / (301 * M), by
          have ht := t.isLt; unfold vattaniSeqLen at ht
          have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
          have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 301 * M)).mpr (by omega)⟩
        let r := u % (301 * M)
        b + 2 * i.val + seq2LocalOwner M (cfg i) r := by
  simp only [seq2Owner]
  by_cases hpre : t.val < vattaniBalLen2 g b M + 2500 * M
  · simp only [hpre, ↓reduceDIte, seq2Tag]
    by_cases h1 : t.val < b - 1
    · simp [h1, fullOwner]
    · by_cases h2 : t.val < vattaniBalLen2 g b M
      · simp [h1, h2, fullOwner]
      · simp [h1, h2, fullOwner]
  · have h1 : ¬(t.val < b - 1) := by unfold vattaniBalLen2 at hpre; omega
    have h2 : ¬(t.val < vattaniBalLen2 g b M) := by omega
    simp only [h1, h2, hpre, ↓reduceDIte, seq2LocalOwner]
    by_cases hst : isStealState (cfg ⟨(t.val - (vattaniBalLen2 g b M + 2500 * M)) / (301 * M), by
        have ht := t.isLt; unfold vattaniSeqLen at ht
        have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
        have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 301 * M)).mpr (by omega)⟩) = true ∧
        (t.val - (vattaniBalLen2 g b M + 2500 * M)) % (301 * M) =
          stealOffset M (cfg ⟨(t.val - (vattaniBalLen2 g b M + 2500 * M)) / (301 * M), by
            have ht := t.isLt; unfold vattaniSeqLen at ht
            have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
            have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
            exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 301 * M)).mpr (by omega)⟩)
    · simp only [hst, and_self, ↓reduceIte]; omega
    · simp only [hst, ↓reduceIte, seq2Tag, h1, h2, hpre, ↓reduceDIte]
      split_ifs <;> (simp only [fullOwner, cfgOwner_gadget_val']; omega)

private theorem div_mod_succ_eq {u B : ℕ} (hB : 0 < B) :
    (u % B + 1 < B → (u + 1) / B = u / B ∧ (u + 1) % B = u % B + 1) ∧
    (u % B + 1 = B → (u + 1) / B = u / B + 1 ∧ (u + 1) % B = 0) := by
  have hlt : u % B < B := Nat.mod_lt u hB
  have hdm : u = B * (u / B) + u % B := (Nat.div_add_mod u B).symm
  constructor
  · intro h
    have h1 : u + 1 = B * (u / B) + (u % B + 1) := by omega
    constructor
    · rw [h1, Nat.mul_add_div hB, Nat.div_eq_of_lt h, add_zero]
    · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · intro h
    have h1 : u + 1 = B * (u / B + 1) + 0 := by rw [Nat.mul_succ]; omega
    constructor
    · rw [h1, add_zero, Nat.mul_div_right _ hB]
    · rw [h1, add_zero, Nat.mul_mod_right]

/-- Helper: monotonicity and step-≤-1 for `seq1` owners. -/
private theorem seq1_mono_and_step {g b M : ℕ} (hM : 1 ≤ M) (cfg : Fin g → GadgetState)
    (t : ℕ) (ht : t + 1 < vattaniSeqLen g b M) :
    (fullOwner cfg (seq1Tag (b := b) hM ⟨t, lt_trans (Nat.lt_succ_self t) ht⟩)).val ≤
      (fullOwner cfg (seq1Tag (b := b) hM ⟨t + 1, ht⟩)).val ∧
    (fullOwner cfg (seq1Tag (b := b) hM ⟨t + 1, ht⟩)).val ≤
      (fullOwner cfg (seq1Tag (b := b) hM ⟨t, lt_trans (Nat.lt_succ_self t) ht⟩)).val + 1 := by
  rw [fullOwner_seq1_val, fullOwner_seq1_val]
  by_cases h1 : t < b
  · by_cases h1' : t + 1 < b
    · simp [h1, h1']
    · have h2' : t + 1 < b + 2500 * M := by omega
      simp [h1, h1', h2']; omega
  · by_cases h2 : t < b + 2500 * M
    · by_cases h2' : t + 1 < b + 2500 * M
      · simp [h1, show ¬(t + 1 < b) by omega, h2, h2']
      · have hu0 : t + 1 - (b + 2500 * M) = 0 := by omega
        simp only [h1, show ¬(t + 1 < b) by omega, h2, h2', ↓reduceDIte, hu0,
          Nat.zero_div, Nat.zero_mod, show 0 < 27400 * M by omega, ↓reduceIte, localOwner_E]
        omega
    · have h1' : ¬(t + 1 < b) := by omega
      have h2' : ¬(t + 1 < b + 2500 * M) := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      set u := t - (b + 2500 * M)
      have hu0 : t - (b + 2500 * M) = u := rfl
      have hu1 : t + 1 - (b + 2500 * M) = u + 1 := by omega
      simp only [hu0, hu1]
      have hB : 0 < 32200 * M := by omega
      have hdm := div_mod_succ_eq (u := u) hB
      have hrm := Nat.mod_lt u hB
      have hcomm := Nat.mul_comm (32200 * M) g
      by_cases hwrap : u % (32200 * M) + 1 < 32200 * M
      · obtain ⟨hd, hm'⟩ := hdm.1 hwrap
        simp only [hd, hm']
        have hmono := localOwner_seq1_mono (cfg ⟨u / (32200 * M), by
          unfold vattaniSeqLen at ht
          exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩)
        have hE := localOwner_E (cfg ⟨u / (32200 * M), by
          unfold vattaniSeqLen at ht
          exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩)
        have hA := localOwner_A (cfg ⟨u / (32200 * M), by
          unfold vattaniSeqLen at ht
          exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩)
        split_ifs <;> omega
      · obtain ⟨hd, hm'⟩ := hdm.2 (by omega)
        simp only [hd, hm', show ¬(u % (32200 * M) < 27400 * M) by omega,
          show ¬(u % (32200 * M) < 30500 * M) by omega,
          show ¬(u % (32200 * M) < 31600 * M) by omega,
          show ¬(u % (32200 * M) < 32000 * M) by omega,
          show 0 < 27400 * M by omega, ↓reduceIte, localOwner_A, localOwner_E]
        omega

/-- Helper: monotonicity and step-≤-1 for `seq2` owners. -/
private theorem seq2_mono_and_step {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) (t : ℕ) (ht : t + 1 < vattaniSeqLen g b M) :
    (seq2Owner hb hM cfg ⟨t, by omega⟩).val ≤ (seq2Owner hb hM cfg ⟨t + 1, ht⟩).val ∧
    (seq2Owner hb hM cfg ⟨t + 1, ht⟩).val ≤ (seq2Owner hb hM cfg ⟨t, by omega⟩).val + 1 := by
  rw [seq2Owner_val, seq2Owner_val]
  by_cases h1 : t < b - 1
  · by_cases h1' : t + 1 < b - 1
    · simp [h1, h1']
    · have h2' : t + 1 < vattaniBalLen2 g b M := by unfold vattaniBalLen2; omega
      simp [h1, h1', h2']; omega
  · by_cases h2 : t < vattaniBalLen2 g b M
    · by_cases h2' : t + 1 < vattaniBalLen2 g b M
      · simp [h1, show ¬(t + 1 < b - 1) by omega, h2, h2']
      · have h3' : t + 1 < vattaniBalLen2 g b M + 2500 * M := by omega
        simp [h1, show ¬(t + 1 < b - 1) by omega, h2, h2', h3']; omega
    · by_cases h3 : t < vattaniBalLen2 g b M + 2500 * M
      · by_cases h3' : t + 1 < vattaniBalLen2 g b M + 2500 * M
        · simp [h1, show ¬(t + 1 < b - 1) by omega, h2,
            show ¬(t + 1 < vattaniBalLen2 g b M) by omega, h3, h3']
        · have hu0 : t + 1 - (vattaniBalLen2 g b M + 2500 * M) = 0 := by omega
          simp only [h1, show ¬(t + 1 < b - 1) by omega, h2,
            show ¬(t + 1 < vattaniBalLen2 g b M) by omega, h3, h3', ↓reduceDIte, hu0,
            Nat.zero_div, Nat.zero_mod]
          have hg0 : 0 < g := by
            unfold vattaniSeqLen at ht
            have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
            by_contra hg; push Not at hg; have : g = 0 := by omega
            subst this; omega
          have hz := seq2LocalOwner_zero hM (cfg ⟨0, hg0⟩)
          omega
      · have h1' : ¬(t + 1 < b - 1) := by omega
        have h2' : ¬(t + 1 < vattaniBalLen2 g b M) := by omega
        have h3' : ¬(t + 1 < vattaniBalLen2 g b M + 2500 * M) := by omega
        simp only [h1, h1', h2, h2', h3, h3', ↓reduceDIte]
        set u := t - (vattaniBalLen2 g b M + 2500 * M)
        have hu0 : t - (vattaniBalLen2 g b M + 2500 * M) = u := rfl
        have hu1 : t + 1 - (vattaniBalLen2 g b M + 2500 * M) = u + 1 := by omega
        simp only [hu0, hu1]
        have hB : 0 < 301 * M := by omega
        have hdm := div_mod_succ_eq (u := u) hB
        have hrm := Nat.mod_lt u hB
        have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
        have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
        by_cases hwrap : u % (301 * M) + 1 < 301 * M
        · obtain ⟨hd, hm'⟩ := hdm.1 hwrap
          simp only [hd, hm']
          have hms := seq2LocalOwner_mono_step hM (cfg ⟨u / (301 * M), by
            unfold vattaniSeqLen at ht
            exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩) hwrap
          omega
        · obtain ⟨hd, hm'⟩ := hdm.2 (by omega)
          have hr_eq : u % (301 * M) = 301 * M - 1 := by omega
          simp only [hd, hm', hr_eq]
          have hlast := seq2LocalOwner_last hM (cfg ⟨u / (301 * M), by
            unfold vattaniSeqLen at ht
            exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩)
          have hzero := seq2LocalOwner_zero hM (cfg ⟨u / (301 * M) + 1, by
            unfold vattaniSeqLen at ht
            rw [← hd]; exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩)
          omega

/-- The valid irredundant DBA assignment map `vattaniDBAAssign` corresponding to configuration
`cfg` (`main.tex:466`). -/
def vattaniDBAAssign {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (cfg : Fin g → GadgetState) :
    AssignmentMap 2 (vattaniSeqLen g b M) (vattaniCenterCount g b) :=
  have hm : 0 < vattaniSeqLen g b M := by unfold vattaniSeqLen; omega
  have hk : 0 < vattaniCenterCount g b := by unfold vattaniCenterCount; omega
  fun q ↦
    match q with
    | 0 =>
      warpingPathOfMonoSurj hm hk (fun t ↦ fullOwner cfg (seq1Tag hM t))
        (fun t ht ↦ (seq1_mono_and_step hM cfg t ht).1)
        (fun t ht ↦ (seq1_mono_and_step hM cfg t ht).2)
        (by rw [fullOwner_seq1_val]; simp [show 0 < b by omega])
        (by
          rw [fullOwner_seq1_val]
          unfold vattaniSeqLen vattaniCenterCount
          by_cases hg : g = 0
          · subst hg
            have h1 : ¬(b + 2500 * M + 32200 * M * 0 - 1 < b) := by omega
            have h2 : b + 2500 * M + 32200 * M * 0 - 1 < b + 2500 * M := by omega
            simp only [h1, h2, ↓reduceDIte]
          · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg
            have hmg : 32200 * M ≤ 32200 * M * g := Nat.le_mul_of_pos_right _ hg1
            have h1 : ¬(b + 2500 * M + 32200 * M * g - 1 < b) := by omega
            have h2 : ¬(b + 2500 * M + 32200 * M * g - 1 < b + 2500 * M) := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hu : b + 2500 * M + 32200 * M * g - 1 - (b + 2500 * M) =
                (32200 * M) * (g - 1) + (32200 * M - 1) := by
              have hmul : 32200 * M * g = 32200 * M * (g - 1) + 32200 * M := by
                conv_lhs => rw [show g = (g - 1) + 1 by omega, Nat.mul_succ]
              omega
            have hB : 0 < 32200 * M := by omega
            have hdiv : (b + 2500 * M + 32200 * M * g - 1 - (b + 2500 * M)) / (32200 * M) =
                g - 1 := by
              rw [hu, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]
            have hmod : (b + 2500 * M + 32200 * M * g - 1 - (b + 2500 * M)) % (32200 * M) =
                32200 * M - 1 := by
              rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [hdiv, hmod, show ¬(32200 * M - 1 < 27400 * M) by omega,
              show ¬(32200 * M - 1 < 30500 * M) by omega,
              show ¬(32200 * M - 1 < 31600 * M) by omega,
              show ¬(32200 * M - 1 < 32000 * M) by omega, ↓reduceIte, localOwner_A]
            omega)
    | 1 =>
      warpingPathOfMonoSurj hm hk (seq2Owner hb hM cfg)
        (fun t ht ↦ (seq2_mono_and_step hb hM cfg t ht).1)
        (fun t ht ↦ (seq2_mono_and_step hb hM cfg t ht).2)
        (by
          rw [seq2Owner_val]
          by_cases hb1 : b = 1
          · subst hb1; unfold vattaniBalLen2; simp
          · simp [show 0 < b - 1 by omega])
        (by
          rw [seq2Owner_val]
          unfold vattaniSeqLen vattaniBalLen2 vattaniCenterCount
          by_cases hg : g = 0
          · subst hg
            have h1 : ¬(b + 2500 * M + 32200 * M * 0 - 1 < b - 1) := by omega
            have h2 : ¬(b + 2500 * M + 32200 * M * 0 - 1 < b + 31899 * M * 0) := by omega
            have h3 : b + 2500 * M + 32200 * M * 0 - 1 < b + 31899 * M * 0 + 2500 * M := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
          · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg
            have hsplit : 32200 * M * g = 31899 * M * g + 301 * M * g := by ring
            have hmg : 301 * M ≤ 301 * M * g := Nat.le_mul_of_pos_right _ hg1
            have h1 : ¬(b + 2500 * M + 32200 * M * g - 1 < b - 1) := by omega
            have h2 : ¬(b + 2500 * M + 32200 * M * g - 1 < b + 31899 * M * g) := by omega
            have h3 : ¬(b + 2500 * M + 32200 * M * g - 1 < b + 31899 * M * g + 2500 * M) := by
              omega
            simp only [h1, h2, h3, ↓reduceDIte]
            have hu : b + 2500 * M + 32200 * M * g - 1 - (b + 31899 * M * g + 2500 * M) =
                (301 * M) * (g - 1) + (301 * M - 1) := by
              have hmul : 301 * M * g = 301 * M * (g - 1) + 301 * M := by
                conv_lhs => rw [show g = (g - 1) + 1 by omega, Nat.mul_succ]
              omega
            have hB : 0 < 301 * M := by omega
            have hdiv : (b + 2500 * M + 32200 * M * g - 1 - (b + 31899 * M * g + 2500 * M)) /
                (301 * M) = g - 1 := by
              rw [hu, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]
            have hmod : (b + 2500 * M + 32200 * M * g - 1 - (b + 31899 * M * g + 2500 * M)) %
                (301 * M) = 301 * M - 1 := by
              rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [hdiv, hmod, seq2LocalOwner_last hM]
            omega)

/-- Every `vattaniDBAAssign` is irredundant. -/
theorem vattaniDBAAssign_isIrredundant {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) : (vattaniDBAAssign hb hM cfg).IsIrredundant := by
  rw [AssignmentMap.isIrredundant_iff]
  intro q
  fin_cases q <;> simp only [vattaniDBAAssign] <;> exact isIrredundant_warpingPathOfMonoSurj

/-- Membership characterization for `vattaniDBAAssign` on sequence `γ₁`. -/
theorem mem_vattaniDBAAssign_zero_iff {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) {t : Fin (vattaniSeqLen g b M)}
    {c : Fin (vattaniCenterCount g b)} :
    (t, c) ∈ (vattaniDBAAssign hb hM cfg 0).toList ↔ c = fullOwner cfg (seq1Tag hM t) := by
  simp only [vattaniDBAAssign, mem_warpingPathOfMonoSurj]

/-- Membership characterization for `vattaniDBAAssign` on sequence `γ₂`. -/
theorem mem_vattaniDBAAssign_one_iff {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) {t : Fin (vattaniSeqLen g b M)}
    {c : Fin (vattaniCenterCount g b)} :
    (t, c) ∈ (vattaniDBAAssign hb hM cfg 1).toList ↔ c = seq2Owner hb hM cfg t := by
  simp only [vattaniDBAAssign, mem_warpingPathOfMonoSurj]

/-- Warping cost of `vattaniDBAAssign` on sequence `γ₁`. -/
theorem warpingCost_vattaniDBAAssign_zero {d g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) (γ : PointSeq d (vattaniSeqLen g b M))
    (C : PointSeq d (vattaniCenterCount g b)) :
    warpingCost γ C (vattaniDBAAssign hb hM cfg 0) =
      ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (γ t) (C (fullOwner cfg (seq1Tag hM t))) := by
  simp only [vattaniDBAAssign]
  exact warpingCost_warpingPathOfMonoSurj γ C

/-- Warping cost of `vattaniDBAAssign` on sequence `γ₂`. -/
theorem warpingCost_vattaniDBAAssign_one {d g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) (γ : PointSeq d (vattaniSeqLen g b M))
    (C : PointSeq d (vattaniCenterCount g b)) :
    warpingCost γ C (vattaniDBAAssign hb hM cfg 1) =
      ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (γ t) (C (seq2Owner hb hM cfg t)) := by
  simp only [vattaniDBAAssign]
  exact warpingCost_warpingPathOfMonoSurj γ C

/-! ### Part 4: Exact Copy Multiplicities and Stolen-Slot Lemmas -/

/-- Exact count of copies of each `DBAPointTag g b` on `γ₁`. -/
@[expose]
def seq1Count (g b M : ℕ) : DBAPointTag g b → ℕ
  | .bal _ => 1
  | .vat .ptF => 2500 * M
  | .vat (.gadget _ .E) => 27400 * M
  | .vat (.gadget _ .D) => 3100 * M
  | .vat (.gadget _ .C) => 1100 * M
  | .vat (.gadget _ .B) => 400 * M
  | .vat (.gadget _ .A) => 200 * M
  | .vat (.gadget _ .P) => 0
  | .vat (.gadget _ .Q) => 0

/-- Exact count of copies of each `DBAPointTag g b` on `γ₂`. -/
def seq2Count (g b M : ℕ) : DBAPointTag g b → ℕ
  | .bal r => if r.val + 1 = b then 31899 * M * g + 1 else 1
  | .vat .ptF => 2500 * M
  | .vat (.gadget _ .P) => 100 * M
  | .vat (.gadget _ .Q) => M
  | .vat (.gadget _ .A) => 200 * M
  | .vat (.gadget _ .E) => 0
  | .vat (.gadget _ .D) => 0
  | .vat (.gadget _ .C) => 0
  | .vat (.gadget _ .B) => 0

/-- Combined multiplicity of each Vattani point across `γ₁` and `γ₂` equals `p.weight * M`. -/
theorem seq1Count_add_seq2Count_vat (g b M : ℕ) (p : VattaniPt g) :
    seq1Count g b M (.vat p) + seq2Count g b M (.vat p) = p.weight * M := by
  cases p with
  | ptF => simp [seq1Count, seq2Count]; ring
  | gadget i pt =>
    cases pt with
    | A => simp [seq1Count, seq2Count]; ring
    | P | Q | B | C | D | E => simp [seq1Count, seq2Count]

theorem seq1Count_pos_of_BCD {g b M : ℕ} (hM : 1 ≤ M) (i : Fin g) {pt : GadgetPt}
    (hpt : pt = .B ∨ pt = .C ∨ pt = .D) :
    0 < seq1Count g b M (.vat (.gadget i pt)) := by
  rcases hpt with rfl | rfl | rfl <;> simp [seq1Count] <;> omega

theorem seq1Tag_eq_bal_of_fullOwner {g b M : ℕ} (hM : 1 ≤ M) (cfg : Fin g → GadgetState)
    {t : Fin (vattaniSeqLen g b M)} {r : Fin b}
    (h : (fullOwner cfg (seq1Tag hM t)).val = r.val) :
    seq1Tag hM t = .bal r := by
  rw [fullOwner_seq1_val] at h
  unfold seq1Tag
  split_ifs at h ⊢ with h1 h2
  · exact congrArg DBAPointTag.bal (Fin.ext (by omega))
  · omega
  · dsimp only at h; omega

theorem seq2Tag_eq_bal_of_seq2Owner {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) {t : Fin (vattaniSeqLen g b M)} {r : Fin b}
    (h : (seq2Owner hb hM cfg t).val = r.val) :
    seq2Tag hb hM t = .bal r := by
  rw [seq2Owner_val] at h
  unfold seq2Tag
  split_ifs at h ⊢ with h1 h2 h3
  · exact congrArg DBAPointTag.bal (Fin.ext (by omega))
  · exact congrArg DBAPointTag.bal (Fin.ext (by omega))
  · omega
  · dsimp only at h; omega

theorem seq2Tag_ptF_of_range {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    {t : Fin (vattaniSeqLen g b M)} (hlo : vattaniBalLen2 g b M ≤ t.val)
    (hhi : t.val < vattaniBalLen2 g b M + 2500 * M) :
    seq2Tag hb hM t = .vat .ptF := by
  unfold seq2Tag
  have hbl : b - 1 ≤ vattaniBalLen2 g b M := by unfold vattaniBalLen2; omega
  have h1 : ¬(t.val < b - 1) := by omega
  have h2 : ¬(t.val < vattaniBalLen2 g b M) := by omega
  simp only [h1, h2, hhi, ↓reduceDIte]

/-- Cardinality of a half-open interval `[a, b)` inside `Fin m`. -/
theorem card_filter_fin_Ico {m : ℕ} (a b : ℕ) (_hab : a ≤ b) (hbm : b ≤ m) :
    (Finset.univ.filter fun t : Fin m ↦ a ≤ t.val ∧ t.val < b).card = b - a := by
  have hbij : (Finset.univ.filter fun t : Fin m ↦ a ≤ t.val ∧ t.val < b).card =
      (Finset.Ico a b).card := by
    refine Finset.card_bij (fun (t : Fin m) _ ↦ t.val)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ico.mpr ht)
      (fun t₁ _ t₂ _ h ↦ Fin.ext h)
      (fun n hn ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

/-- Exact number of indices on `γ₁` carrying each tag. -/
theorem card_seq1Tag_eq {g b M : ℕ} (hM : 1 ≤ M) (tag : DBAPointTag g b) :
    (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦ seq1Tag hM t = tag).card =
      seq1Count g b M tag := by
  cases tag with
  | bal r =>
    have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦ seq1Tag hM t = .bal r) =
        Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦ r.val ≤ t.val ∧ t.val < r.val + 1 :=
      by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, seq1Tag]
        split_ifs with h1 h2 hE hD hC hB <;>
          simp only [DBAPointTag.bal.injEq, Fin.ext_iff, false_iff] <;> omega
    rw [heq, card_filter_fin_Ico r.val (r.val + 1) (by omega)
      (by unfold vattaniSeqLen; omega)]
    simp [seq1Count]
  | vat p =>
    cases p with
    | ptF =>
      have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            seq1Tag hM t = .vat .ptF) =
          Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            b ≤ t.val ∧ t.val < b + 2500 * M := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, seq1Tag]
        split_ifs with h1 h2 hE hD hC hB <;>
          simp only [DBAPointTag.vat.injEq, reduceCtorEq, false_iff, true_iff] <;> omega
      rw [heq, card_filter_fin_Ico b (b + 2500 * M) (by omega) (by unfold vattaniSeqLen; omega)]
      simp [seq1Count]
    | gadget i pt =>
      have hB : 0 < 32200 * M := by omega
      have hdiv_iff : ∀ t : Fin (vattaniSeqLen g b M), ∀ lo hi : ℕ, lo ≤ hi → hi ≤ 32200 * M →
          ((¬(t.val < b + 2500 * M) ∧
            (t.val - (b + 2500 * M)) / (32200 * M) = i.val ∧
            lo ≤ (t.val - (b + 2500 * M)) % (32200 * M) ∧
            (t.val - (b + 2500 * M)) % (32200 * M) < hi) ↔
          (b + 2500 * M + i.val * (32200 * M) + lo ≤ t.val ∧
            t.val < b + 2500 * M + i.val * (32200 * M) + hi)) := by
        intro t lo hi hlo hhi
        constructor
        · rintro ⟨hge, hq, hr1, hr2⟩
          have hdm := (Nat.div_add_mod (t.val - (b + 2500 * M)) (32200 * M)).symm
          have hcomm := Nat.mul_comm i.val (32200 * M)
          rw [hq] at hdm; omega
        · rintro ⟨ht1, ht2⟩
          have hge : ¬(t.val < b + 2500 * M) := by omega
          have hu : t.val - (b + 2500 * M) = (32200 * M) * i.val +
              (t.val - (b + 2500 * M + i.val * (32200 * M))) := by
            have := Nat.mul_comm i.val (32200 * M); omega
          have hrem_lt : t.val - (b + 2500 * M + i.val * (32200 * M)) < 32200 * M := by omega
          refine ⟨hge, ?_, ?_, ?_⟩
          · rw [hu, Nat.mul_add_div hB, Nat.div_eq_of_lt hrem_lt, add_zero]
          · rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]; omega
          · rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]; omega
      have hib : b + 2500 * M + i.val * (32200 * M) + 32200 * M ≤ vattaniSeqLen g b M := by
        unfold vattaniSeqLen
        have h1 : (i.val + 1) * (32200 * M) ≤ g * (32200 * M) := Nat.mul_le_mul_right _ i.isLt
        nlinarith
      cases pt with
      | E =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq1Tag hM t = .vat (.gadget i .E)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              b + 2500 * M + i.val * (32200 * M) + 0 ≤ t.val ∧
              t.val < b + 2500 * M + i.val * (32200 * M) + 27400 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t 0 (27400 * M) (by omega) (by omega), seq1Tag]
          split_ifs with h1 h2 hE hD hC hB' <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff] <;> omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq1Count]
      | D =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq1Tag hM t = .vat (.gadget i .D)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              b + 2500 * M + i.val * (32200 * M) + 27400 * M ≤ t.val ∧
              t.val < b + 2500 * M + i.val * (32200 * M) + 30500 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t (27400 * M) (30500 * M) (by omega) (by omega), seq1Tag]
          split_ifs with h1 h2 hE hD hC hB' <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff] <;> omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq1Count]; omega
      | C =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq1Tag hM t = .vat (.gadget i .C)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              b + 2500 * M + i.val * (32200 * M) + 30500 * M ≤ t.val ∧
              t.val < b + 2500 * M + i.val * (32200 * M) + 31600 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t (30500 * M) (31600 * M) (by omega) (by omega), seq1Tag]
          split_ifs with h1 h2 hE hD hC hB' <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff] <;> omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq1Count]; omega
      | B =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq1Tag hM t = .vat (.gadget i .B)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              b + 2500 * M + i.val * (32200 * M) + 31600 * M ≤ t.val ∧
              t.val < b + 2500 * M + i.val * (32200 * M) + 32000 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t (31600 * M) (32000 * M) (by omega) (by omega), seq1Tag]
          split_ifs with h1 h2 hE hD hC hB' <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff] <;> omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq1Count]; omega
      | A =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq1Tag hM t = .vat (.gadget i .A)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              b + 2500 * M + i.val * (32200 * M) + 32000 * M ≤ t.val ∧
              t.val < b + 2500 * M + i.val * (32200 * M) + 32200 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t (32000 * M) (32200 * M) (by omega) (by omega), seq1Tag]
          split_ifs with h1 h2 hE hD hC hB' <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff]
          all_goals try omega
          have hlt := Nat.mod_lt (t.val - (b + 2500 * M)) hB
          omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq1Count]; omega
      | P =>
        dsimp only [seq1Count]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _; simp only [seq1Tag]; split_ifs <;> simp
      | Q =>
        dsimp only [seq1Count]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _; simp only [seq1Tag]; split_ifs <;> simp

/-- Exact number of indices on `γ₂` carrying each tag. -/
theorem card_seq2Tag_eq {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (tag : DBAPointTag g b) :
    (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦ seq2Tag hb hM t = tag).card =
      seq2Count g b M tag := by
  cases tag with
  | bal r =>
    by_cases hlast : r.val + 1 = b
    · have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            seq2Tag hb hM t = .bal r) =
          Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            b - 1 ≤ t.val ∧ t.val < vattaniBalLen2 g b M := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, seq2Tag]
        split_ifs with h1 h2 h3 hP hQ <;>
          simp only [DBAPointTag.bal.injEq, Fin.ext_iff, false_iff] <;> omega
      rw [heq, card_filter_fin_Ico (b - 1) (vattaniBalLen2 g b M)
        (by unfold vattaniBalLen2; omega) (by unfold vattaniSeqLen vattaniBalLen2; nlinarith)]
      simp only [seq2Count, hlast, ↓reduceIte, vattaniBalLen2]; omega
    · have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            seq2Tag hb hM t = .bal r) =
          Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            r.val ≤ t.val ∧ t.val < r.val + 1 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, seq2Tag]
        split_ifs with h1 h2 h3 hP hQ <;>
          simp only [DBAPointTag.bal.injEq, Fin.ext_iff, false_iff] <;> omega
      rw [heq, card_filter_fin_Ico r.val (r.val + 1) (by omega)
        (by unfold vattaniSeqLen; omega)]
      simp only [seq2Count, hlast, ↓reduceIte]; omega
  | vat p =>
    cases p with
    | ptF =>
      have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            seq2Tag hb hM t = .vat .ptF) =
          Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
            vattaniBalLen2 g b M ≤ t.val ∧ t.val < vattaniBalLen2 g b M + 2500 * M := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, seq2Tag]
        split_ifs with h1 h2 h3 hP hQ <;>
          simp only [DBAPointTag.vat.injEq, reduceCtorEq, false_iff, true_iff] <;>
          unfold vattaniBalLen2 at * <;> omega
      rw [heq, card_filter_fin_Ico _ _ (by omega)
        (by unfold vattaniSeqLen vattaniBalLen2; nlinarith)]
      simp [seq2Count]
    | gadget i pt =>
      have hB : 0 < 301 * M := by omega
      have hdiv_iff : ∀ t : Fin (vattaniSeqLen g b M), ∀ lo hi : ℕ, lo ≤ hi → hi ≤ 301 * M →
          ((¬(t.val < vattaniBalLen2 g b M + 2500 * M) ∧
            (t.val - (vattaniBalLen2 g b M + 2500 * M)) / (301 * M) = i.val ∧
            lo ≤ (t.val - (vattaniBalLen2 g b M + 2500 * M)) % (301 * M) ∧
            (t.val - (vattaniBalLen2 g b M + 2500 * M)) % (301 * M) < hi) ↔
          (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + lo ≤ t.val ∧
            t.val < vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + hi)) := by
        intro t lo hi hlo hhi
        constructor
        · rintro ⟨hge, hq, hr1, hr2⟩
          have hdm := (Nat.div_add_mod (t.val - (vattaniBalLen2 g b M + 2500 * M)) (301 * M)).symm
          have hcomm := Nat.mul_comm i.val (301 * M)
          rw [hq] at hdm; omega
        · rintro ⟨ht1, ht2⟩
          have hge : ¬(t.val < vattaniBalLen2 g b M + 2500 * M) := by omega
          have hu : t.val - (vattaniBalLen2 g b M + 2500 * M) = (301 * M) * i.val +
              (t.val - (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M))) := by
            have := Nat.mul_comm i.val (301 * M); omega
          have hrem_lt :
              t.val - (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M)) < 301 * M := by omega
          refine ⟨hge, ?_, ?_, ?_⟩
          · rw [hu, Nat.mul_add_div hB, Nat.div_eq_of_lt hrem_lt, add_zero]
          · rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]; omega
          · rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]; omega
      have hib : vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 301 * M ≤
          vattaniSeqLen g b M := by
        unfold vattaniSeqLen vattaniBalLen2
        have h1 : (i.val + 1) * (301 * M) ≤ g * (301 * M) := Nat.mul_le_mul_right _ i.isLt
        nlinarith
      cases pt with
      | P =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq2Tag hb hM t = .vat (.gadget i .P)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 0 ≤ t.val ∧
              t.val < vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 100 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t 0 (100 * M) (by omega) (by omega), seq2Tag]
          split_ifs with h1 h2 h3 hP hQ <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff] <;>
            unfold vattaniBalLen2 at * <;> omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq2Count]
      | Q =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq2Tag hb hM t = .vat (.gadget i .Q)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 100 * M ≤ t.val ∧
              t.val < vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 101 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t (100 * M) (101 * M) (by omega) (by omega), seq2Tag]
          split_ifs with h1 h2 h3 hP hQ <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff] <;>
            unfold vattaniBalLen2 at * <;> omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq2Count]; omega
      | A =>
        have heq : (Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              seq2Tag hb hM t = .vat (.gadget i .A)) =
            Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
              vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 101 * M ≤ t.val ∧
              t.val < vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 301 * M := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← hdiv_iff t (101 * M) (301 * M) (by omega) (by omega), seq2Tag]
          split_ifs with h1 h2 h3 hP hQ <;>
            simp only [DBAPointTag.vat.injEq, VattaniPt.gadget.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_iff]
          all_goals try (unfold vattaniBalLen2 at *; omega)
          have hlt := Nat.mod_lt (t.val - (vattaniBalLen2 g b M + 2500 * M)) hB
          omega
        rw [heq, card_filter_fin_Ico _ _ (by omega) (by omega)]; simp [seq2Count]; omega
      | E | D | C | B =>
        dsimp only [seq2Count]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _; simp only [seq2Tag]; split_ifs <;> simp

/-- Every `stealOffset M s` is strictly less than `101 * M` (and `< 301 * M`). -/
theorem stealOffset_lt {M : ℕ} (hM : 1 ≤ M) (s : GadgetState) : stealOffset M s < 101 * M := by
  cases s <;> simp [stealOffset] <;> omega

/-- Every `stealSlot g b M i s` lies strictly below `vattaniSeqLen g b M`. -/
theorem stealSlot_lt {g b M : ℕ} (hM : 1 ≤ M) (i : Fin g) (s : GadgetState) :
    stealSlot g b M i s < vattaniSeqLen g b M := by
  have hoff := stealOffset_lt hM s
  unfold stealSlot vattaniSeqLen vattaniBalLen2
  have h1 : (i.val + 1) * (301 * M) ≤ g * (301 * M) := Nat.mul_le_mul_right _ i.isLt
  nlinarith

/-- Evaluate `seq2Tag` at any offset `r < 301 * M` inside gadget `i`'s `γ₂`-block. -/
theorem seq2Tag_gadget_offset {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (i : Fin g) {r : ℕ}
    (hr : r < 301 * M) (t : Fin (vattaniSeqLen g b M))
    (ht : t.val = vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + r) :
    seq2Tag hb hM t =
      if r < 100 * M then .vat (.gadget i .P)
      else if r < 101 * M then .vat (.gadget i .Q)
      else .vat (.gadget i .A) := by
  unfold seq2Tag
  have h1 : ¬(t.val < b - 1) := by rw [ht]; unfold vattaniBalLen2; omega
  have h2 : ¬(t.val < vattaniBalLen2 g b M) := by omega
  have h3 : ¬(t.val < vattaniBalLen2 g b M + 2500 * M) := by omega
  simp only [h1, h2, h3, ↓reduceDIte]
  have hu : t.val - (vattaniBalLen2 g b M + 2500 * M) = (301 * M) * i.val + r := by
    rw [ht]; have := Nat.mul_comm i.val (301 * M); omega
  have hB : 0 < 301 * M := by omega
  have hdiv : (t.val - (vattaniBalLen2 g b M + 2500 * M)) / (301 * M) = i.val := by
    rw [hu, Nat.mul_add_div hB, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (t.val - (vattaniBalLen2 g b M + 2500 * M)) % (301 * M) = r := by
    rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hifin : (⟨(t.val - (vattaniBalLen2 g b M + 2500 * M)) / (301 * M), by
      have ht' := t.isLt; unfold vattaniSeqLen at ht'
      have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
      have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
      exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩ : Fin g) = i := Fin.ext hdiv
  simp only [hmod, hifin]

/-- Tag of the stolen slot `stealSlot g b M i s` when `isStealState s = true`. -/
theorem seq2Tag_stealSlot {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (i : Fin g) {s : GadgetState}
    (hst : isStealState s = true) :
    seq2Tag hb hM ⟨stealSlot g b M i s, stealSlot_lt hM i s⟩ =
      .vat (.gadget i (stealGadgetPt s)) := by
  have hoff := stealOffset_lt hM s
  rw [seq2Tag_gadget_offset hb hM i (by omega) _ rfl]
  cases s <;> simp_all [isStealState, stealOffset, stealGadgetPt] <;> omega

/-- Value of `seq2Owner` at `stealSlot g b M i (cfg i)` when `isStealState (cfg i) = true`. -/
theorem seq2Owner_stealSlot_eq {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (cfg : Fin g → GadgetState)
    (i : Fin g) (hst : isStealState (cfg i) = true) :
    seq2Owner hb hM cfg ⟨stealSlot g b M i (cfg i), stealSlot_lt hM i (cfg i)⟩ =
      ⟨b + (2 * i.val + 1), by unfold vattaniCenterCount; omega⟩ := by
  refine Fin.ext ?_
  rw [seq2Owner_val]
  have hoff := stealOffset_lt hM (cfg i)
  have h1 : ¬(stealSlot g b M i (cfg i) < b - 1) := by
    unfold stealSlot vattaniBalLen2; omega
  have h2 : ¬(stealSlot g b M i (cfg i) < vattaniBalLen2 g b M) := by
    unfold stealSlot; omega
  have h3 : ¬(stealSlot g b M i (cfg i) < vattaniBalLen2 g b M + 2500 * M) := by
    unfold stealSlot; omega
  simp only [h1, h2, h3, ↓reduceDIte]
  have hu : stealSlot g b M i (cfg i) - (vattaniBalLen2 g b M + 2500 * M) =
      (301 * M) * i.val + stealOffset M (cfg i) := by
    unfold stealSlot; have := Nat.mul_comm i.val (301 * M); omega
  have hB : 0 < 301 * M := by omega
  have hdiv : (stealSlot g b M i (cfg i) - (vattaniBalLen2 g b M + 2500 * M)) / (301 * M) =
      i.val := by
    rw [hu, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (stealSlot g b M i (cfg i) - (vattaniBalLen2 g b M + 2500 * M)) % (301 * M) =
      stealOffset M (cfg i) := by
    rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hifin : (⟨(stealSlot g b M i (cfg i) - (vattaniBalLen2 g b M + 2500 * M)) / (301 * M), by
      have ht' := stealSlot_lt (g := g) (b := b) hM i (cfg i)
      unfold vattaniSeqLen at ht'
      have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
      have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
      exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩ : Fin g) = i := Fin.ext hdiv
  simp only [hdiv, hmod, seq2LocalOwner, hst, and_self, ↓reduceIte]
  omega

/-- Exact characterization of the indices on `γ₂` where `seq2Owner` differs from `fullOwner`. -/
theorem seq2Owner_eq_fullOwner_iff {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) (t : Fin (vattaniSeqLen g b M)) :
    seq2Owner hb hM cfg t ≠ fullOwner cfg (seq2Tag hb hM t) ↔
      ∃ i : Fin g, t.val = stealSlot g b M i (cfg i) ∧ isStealState (cfg i) = true := by
  unfold seq2Owner
  by_cases hpre : t.val < vattaniBalLen2 g b M + 2500 * M
  · simp only [hpre, ↓reduceDIte, ne_eq, not_true_eq_false, false_iff, not_exists]
    intro i ⟨hi, _⟩; unfold stealSlot at hi; omega
  · simp only [hpre, ↓reduceDIte]
    set u := t.val - (vattaniBalLen2 g b M + 2500 * M)
    have hB : 0 < 301 * M := by omega
    set i0 : Fin g := ⟨u / (301 * M), by
      have ht := t.isLt; unfold vattaniSeqLen at ht
      have hbal : vattaniBalLen2 g b M = b + 31899 * M * g := rfl
      have hsum : 31899 * M * g + g * (301 * M) = 32200 * M * g := by ring
      exact (Nat.div_lt_iff_lt_mul hB).mpr (by omega)⟩
    split_ifs with hst
    · have ht_eq : t.val = stealSlot g b M i0 (cfg i0) := by
        unfold stealSlot
        have hdm := (Nat.div_add_mod u (301 * M)).symm
        have hi0 : i0.val = u / (301 * M) := rfl
        have hcomm := Nat.mul_comm i0.val (301 * M)
        have hmod_eq : u % (301 * M) = stealOffset M (cfg i0) := hst.2
        rw [hi0] at hcomm ⊢
        omega
      have htag : seq2Tag hb hM t = .vat (.gadget i0 (stealGadgetPt (cfg i0))) := by
        have hfin : t = ⟨stealSlot g b M i0 (cfg i0), stealSlot_lt hM i0 (cfg i0)⟩ := Fin.ext ht_eq
        rw [hfin]; exact seq2Tag_stealSlot hb hM i0 hst.1
      have hlo := localOwner_stealGadgetPt (cfg i0) hst.1
      have hne : (⟨b + (2 * i0.val + 1), by unfold vattaniCenterCount; omega⟩ :
          Fin (vattaniCenterCount g b)) ≠ fullOwner cfg (seq2Tag hb hM t) := by
        rw [htag]; intro h
        have hv := congrArg Fin.val h
        simp only [fullOwner, cfgOwner_gadget_val', hlo] at hv
        split_ifs at hv <;> omega
      exact ⟨fun _ ↦ ⟨i0, ht_eq, hst.1⟩, fun _ ↦ hne⟩
    · simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
      rintro i ⟨hi, hsi⟩
      apply hst
      have hoff := stealOffset_lt hM (cfg i)
      have hu : u = (301 * M) * i.val + stealOffset M (cfg i) := by
        unfold stealSlot at hi
        have := Nat.mul_comm i.val (301 * M); omega
      have hdiv : i0 = i := Fin.ext (by
        change u / (301 * M) = i.val
        rw [hu, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero])
      have hmod : u % (301 * M) = stealOffset M (cfg i) := by
        rw [hu, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hdiv ▸ hsi, hdiv ▸ hmod⟩

/-- Injectivity of `i ↦ stealSlot g b M i (cfg i)`. -/
theorem stealSlot_injective {g b M : ℕ} (hM : 1 ≤ M) (cfg : Fin g → GadgetState) :
    Function.Injective fun i : Fin g ↦ stealSlot g b M i (cfg i) := by
  intro i₁ i₂ heq
  have ho1 := stealOffset_lt hM (cfg i₁)
  have ho2 := stealOffset_lt hM (cfg i₂)
  unfold stealSlot at heq
  by_contra hne
  have hval : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · have : (i₁.val + 1) * (301 * M) ≤ i₂.val * (301 * M) := Nat.mul_le_mul_right _ h
    nlinarith
  · have : (i₂.val + 1) * (301 * M) ≤ i₁.val * (301 * M) := Nat.mul_le_mul_right _ h
    nlinarith

end Papers.arxiv_2401_05841
