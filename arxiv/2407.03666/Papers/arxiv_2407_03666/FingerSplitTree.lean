module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03666.FingerSplitLeftRight
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# Amortized `O(1)` Finger Split and Batch Block Splitting on 2-3-4 Trees

We assign each finger-encoded 2-3-4 tree `T` the pure-natural-number potential
`Φ(T) = 2400 * T.size - 600 * Nat.log 2 (T.size + 1) + 12 * T.psi` (with `Φ(T) ≤ 2424 * T.size`)
and prove:
1. **Single-key finger split (`fingerSplit_spec`)**: splitting `T` at any key `x ∈ elements T.toBT`
   produces two valid 2-3-4 trees `T_L`, `T_R` with a `BSTReconfig` from `T.toFingerBT` to
   `.node x T_L.toFingerBT T_R.toFingerBT` touching `U` (`x ∈ U`) such that
   `U.card + Φ(T_L) + Φ(T_R) ≤ Φ(T)`.
2. **Batch block split (`fingerSplitBatch_spec`)**: splitting `T` simultaneously at any subset
   `S ⊆ elements T.toBT` produces an ordered top tree `top` on `S` and valid gap 2-3-4 trees
   `rem lo hi` for every open interval `(lo, hi) ∈ leafIntervals lo₀ hi₀ top` with
   `U.card + ∑_{g ∈ leafIntervals} Φ(rem g) ≤ Φ(T)`.

## Main definitions

- `Tree234.potential`: pure-`ℕ` amortized potential for finger-encoded 2-3-4 trees.

## Main results

- `Tree234.potential_le`: `t.potential ≤ 2424 * t.size`.
- `Tree234.fingerSplit_spec`: `O(1)` amortized single-key split paid out of `potential`.
- `Tree234.fingerSplitBatch_spec`: amortized multi-key split of a 2-3-4 block at any subset `S`.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

namespace Tree234

section Potential

variable {α : Type*}

/-- Pure-`ℕ` amortized potential for finger-encoded 2-3-4 trees:
`2400 * size - 600 * Nat.log 2 (size + 1) + 12 * psi`. -/
@[expose]
public def potential (t : Tree234 α) : ℕ :=
  2400 * t.size - 600 * Nat.log 2 (t.size + 1) + 12 * t.psi

/-- `potential` of an empty leaf is `0`. -/
public theorem potential_leaf : (Tree234.leaf : Tree234 α).potential = 0 := by
  simp [potential, size, psi]

/-- `Nat.log 2 (m + 1) ≤ m` for every `m : ℕ`. -/
public theorem nat_log_two_le (m : ℕ) : Nat.log 2 (m + 1) ≤ m := by
  have h1 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  have h2 : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) := Nat.lt_two_pow_self
  omega

/-- `t.potential ≤ 2424 * t.size` for every `Tree234`. -/
public theorem potential_le (t : Tree234 α) : t.potential ≤ 2424 * t.size := by
  have hpsi := psi_le_two_mul_size t
  simp only [potential]
  omega

/-- Pure-`ℕ` log-split inequality:
`Nat.log 2 (m₁ + m₂ + 2) + min (Nat.log 2 (m₁ + 1)) (Nat.log 2 (m₂ + 1))
  ≤ Nat.log 2 (m₁ + 1) + Nat.log 2 (m₂ + 1) + 1`. -/
public theorem log_split_credit (m₁ m₂ : ℕ) :
    Nat.log 2 (m₁ + m₂ + 2) + min (Nat.log 2 (m₁ + 1)) (Nat.log 2 (m₂ + 1)) ≤
      Nat.log 2 (m₁ + 1) + Nat.log 2 (m₂ + 1) + 1 := by
  have haux : ∀ a b : ℕ, a ≤ b → Nat.log 2 (a + b + 2) ≤ Nat.log 2 (b + 1) + 1 := by
    intro a b hab
    have h1 : a + b + 2 ≤ 2 * (b + 1) := by omega
    have h2 : 2 * (b + 1) < 2 ^ (Nat.log 2 (b + 1) + 2) := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b + 1)
      rw [pow_succ']
      omega
    have hlt2 : Nat.log 2 (a + b + 2) < Nat.log 2 (b + 1) + 2 :=
      Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt h1 h2)
    omega
  rcases le_total m₁ m₂ with hle | hle
  · have hmin : min (Nat.log 2 (m₁ + 1)) (Nat.log 2 (m₂ + 1)) = Nat.log 2 (m₁ + 1) :=
      min_eq_left (Nat.log_mono_right (by omega))
    rw [hmin]
    have := haux m₁ m₂ hle
    omega
  · have hmin : min (Nat.log 2 (m₁ + 1)) (Nat.log 2 (m₂ + 1)) = Nat.log 2 (m₂ + 1) :=
      min_eq_right (Nat.log_mono_right (by omega))
    rw [hmin]
    have := haux m₂ m₁ hle
    rw [show m₁ + m₂ + 2 = m₂ + m₁ + 2 by omega]
    omega

/-- Master potential-accounting lemma for a single split removing one key `x`. -/
public theorem potential_split_bound {t tL tR : Tree234 α} {d u : ℕ}
    (hsize : t.size = tL.size + tR.size + 1)
    (hdL : d ≤ Nat.log 2 (tL.size + 1))
    (hdR : d ≤ Nat.log 2 (tR.size + 1))
    (hcost : u + 12 * tL.psi + 12 * tR.psi ≤ 12 * t.psi + 600 * d + 1800) :
    u + tL.potential + tR.potential ≤ t.potential := by
  have hlogT := nat_log_two_le t.size
  have hlogL := nat_log_two_le tL.size
  have hlogR := nat_log_two_le tR.size
  have hcr := log_split_credit tL.size tR.size
  have hmin : d ≤ min (Nat.log 2 (tL.size + 1)) (Nat.log 2 (tR.size + 1)) := le_min hdL hdR
  have hsz1 : t.size + 1 = tL.size + tR.size + 2 := by omega
  simp only [potential]
  rw [hsz1]
  omega

end Potential

section RootUnderflow

variable {α : Type*} [LinearOrder α]

private theorem card_pair_le_two_f (a b : α) : ({a, b} : Finset α).card ≤ 2 := by
  calc
    ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private theorem bstReconfig_leftFrame_spine_toBT (f : LeftFrame α) (t : Tree234 α)
    (hord : Ordered (encodeRightSpine t.toBT f.pairs)) :
    ∃ U : Finset α, BSTReconfig (encodeRightSpine t.toBT f.pairs) (f.plug t).toBT U ∧
      U.card ≤ 2 := by
  cases f with
  | f2 a r => exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | f3 a b m r => exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | f4 a b c m₁ m₂ r =>
    exact ⟨{a, b}, bstReconfig_rotRight hord, card_pair_le_two_f a b⟩

private theorem bstReconfig_rightFrame_spine_toBT (f : RightFrame α) (t : Tree234 α)
    (hord : Ordered (encodeLeftSpine t.toBT f.pairs)) :
    ∃ U : Finset α, BSTReconfig (encodeLeftSpine t.toBT f.pairs) (f.plug t).toBT U ∧
      U.card ≤ 5 := by
  cases f with
  | f2 a l => exact ⟨∅, bstReconfig_empty hord, by simp⟩
  | f3 a b l m =>
    exact ⟨{a, b}, bstReconfig_rotLeft hord, (card_pair_le_two_f a b).trans (by omega)⟩
  | f4 a b c l m₁ m₂ =>
    exact ⟨{b, c}, bstReconfig_rotLeft hord, (card_pair_le_two_f b c).trans (by omega)⟩

/-- Fix a height-1 underflow in the leftmost child of a root frame `f`, returning a valid
`SizedTree` in `toFingerBT` form with height `h + 1 ≤ T'.height ≤ h + 2`. -/
private theorem fixRootLeftShort (h : ℕ) (l' : Tree234 α) (f : LeftFrame α)
    (hl' : Is234 h l') (hf : f.Is234 (h + 1))
    (hord : Ordered (encodeRightSpine l'.toBT f.pairs)) :
    ∃ T' : SizedTree α,
      Is234 T'.height T'.tree ∧
      h + 1 ≤ T'.height ∧
      T'.height ≤ h + 2 ∧
      (∃ U : Finset α, BSTReconfig (encodeRightSpine l'.toBT f.pairs) T'.tree.toFingerBT U ∧
        U.card ≤ 6 * h + 30) ∧
      T'.tree.psi ≤ l'.psi + f.psi + 4 := by
  have hord' : Ordered (encodeRightSpine l'.toBT ([f].flatMap LeftFrame.pairs)) := by
    simpa using hord
  have huf := fixLeftUnderflow_spec h l' [f] hl' ⟨hf, trivial⟩ hord'
  dsimp only at huf
  obtain ⟨hval, ⟨U1, hU1, hU1c⟩, hpsi⟩ := huf
  cases hcall : fixLeftUnderflow l' [f] with
  | short td m =>
    rw [hcall] at hval hU1 hU1c hpsi
    simp only [LeftFixRes.valid_short,
      LeftFixRes.toSpineBT_short, LeftFixRes.totalPsi_short,
        LeftFixRes.steps_short, List.length_singleton, leftZipperPsi_nil,
          leftZipperPsi_cons] at hval hU1 hU1c hpsi
    have htd234 : Is234 (h + 1) td := by simpa [hval.2] using hval.1
    obtain ⟨U2, hU2, hU2c⟩ := bstReconfig_toBT_toFingerBT htd234 hU1.ordered_dst
    obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U2, hU2, hU2c⟩
    refine ⟨⟨h + 1, td⟩, htd234, le_rfl, by dsimp only; omega,
      ⟨U, by simpa using hU, by omega⟩, by dsimp only; omega⟩
  | done td fsd m =>
    rw [hcall] at hval hU1 hU1c hpsi
    simp only [LeftFixRes.valid_done, LeftFixRes.toSpineBT_done,
      LeftFixRes.totalPsi_done,
        LeftFixRes.steps_done, List.length_singleton, leftZipperPsi_nil,
          leftZipperPsi_cons] at hval hU1 hU1c hpsi
    rcases fsd with _ | ⟨f', fsd'⟩
    · exact absurd rfl hval.2.2.2
    · have hm0 : m = 0 := by simp at hval; omega
      have hnil : fsd' = [] := by
        cases fsd' with
        | nil => rfl
        | cons _ _ => simp at hval; omega
      subst hm0; subst hnil
      have htd234 : Is234 (h + 1) td := hval.1
      have hf'234 : f'.Is234 (h + 1) := hval.2.1.1
      have htree234 : Is234 (h + 2) (f'.plug td) := by
        have h1 := is234_plugLeftZipper (fs := [f']) htd234 ⟨hf'234, trivial⟩
        simpa using h1
      have hord_sp : Ordered (encodeRightSpine td.toBT f'.pairs) := by
        simpa using hU1.ordered_dst
      obtain ⟨U2, hU2, hU2c⟩ := bstReconfig_leftFrame_spine_toBT f' td hord_sp
      obtain ⟨U3, hU3, hU3c⟩ := bstReconfig_toBT_toFingerBT htree234 hU2.ordered_dst
      obtain ⟨U23, hU23, hU23c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ ⟨U3, hU3, hU3c⟩
      have hU23' : BSTReconfig (encodeRightSpine td.toBT ([f'].flatMap LeftFrame.pairs))
          (f'.plug td).toFingerBT U23 := by simpa using hU23
      obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U23, hU23', hU23c⟩
      have hpsi_plug : (f'.plug td).psi = td.psi + f'.psi := by
        simpa using psi_plugLeftZipper td [f']
      refine ⟨⟨h + 2, f'.plug td⟩, htree234, by dsimp only; omega, le_rfl,
        ⟨U, by simpa using hU, by omega⟩, ?_⟩
      dsimp only; simp only [leftZipperPsi_nil, leftZipperPsi_cons] at hpsi; omega

/-- Fix a height-1 underflow in the rightmost child of a root frame `f`, returning a valid
`SizedTree` in `toFingerBT` form with height `h + 1 ≤ T'.height ≤ h + 2`. -/
private theorem fixRootRightShort (h : ℕ) (r' : Tree234 α) (f : RightFrame α)
    (hr' : Is234 h r') (hf : f.Is234 (h + 1))
    (hord : Ordered (encodeLeftSpine r'.toBT f.pairs)) :
    ∃ T' : SizedTree α,
      Is234 T'.height T'.tree ∧
      h + 1 ≤ T'.height ∧
      T'.height ≤ h + 2 ∧
      (∃ U : Finset α, BSTReconfig (encodeLeftSpine r'.toBT f.pairs) T'.tree.toFingerBT U ∧
        U.card ≤ 6 * h + 40) ∧
      T'.tree.psi ≤ r'.psi + f.psi + 4 := by
  have hord' : Ordered (encodeLeftSpine r'.toBT ([f].flatMap RightFrame.pairs)) := by
    simpa using hord
  have huf := fixRightUnderflow_spec h r' [f] hr' ⟨hf, trivial⟩ hord'
  dsimp only at huf
  obtain ⟨hval, ⟨U1, hU1, hU1c⟩, hpsi⟩ := huf
  cases hcall : fixRightUnderflow r' [f] with
  | short td m =>
    rw [hcall] at hval hU1 hU1c hpsi
    simp only [RightFixRes.valid_short,
      RightFixRes.toSpineBT_short, RightFixRes.totalPsi_short,
        RightFixRes.steps_short, List.length_singleton, rightZipperPsi_nil,
          rightZipperPsi_cons] at hval hU1 hU1c hpsi
    have htd234 : Is234 (h + 1) td := by simpa [hval.2] using hval.1
    obtain ⟨U2, hU2, hU2c⟩ := bstReconfig_toBT_toFingerBT htd234 hU1.ordered_dst
    obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U2, hU2, hU2c⟩
    refine ⟨⟨h + 1, td⟩, htd234, le_rfl, by dsimp only; omega,
      ⟨U, by simpa using hU, by omega⟩, by dsimp only; omega⟩
  | done td fsd m =>
    rw [hcall] at hval hU1 hU1c hpsi
    simp only [RightFixRes.valid_done, RightFixRes.toSpineBT_done,
      RightFixRes.totalPsi_done,
        RightFixRes.steps_done, List.length_singleton, rightZipperPsi_nil,
          rightZipperPsi_cons] at hval hU1 hU1c hpsi
    rcases fsd with _ | ⟨f', fsd'⟩
    · exact absurd rfl hval.2.2.2
    · have hm0 : m = 0 := by simp at hval; omega
      have hnil : fsd' = [] := by
        cases fsd' with
        | nil => rfl
        | cons _ _ => simp at hval; omega
      subst hm0; subst hnil
      have htd234 : Is234 (h + 1) td := hval.1
      have hf'234 : f'.Is234 (h + 1) := hval.2.1.1
      have htree234 : Is234 (h + 2) (f'.plug td) := by
        have h1 := is234_plugRightZipper (fs := [f']) htd234 ⟨hf'234, trivial⟩
        simpa using h1
      have hord_sp : Ordered (encodeLeftSpine td.toBT f'.pairs) := by
        simpa using hU1.ordered_dst
      obtain ⟨U2, hU2, hU2c⟩ := bstReconfig_rightFrame_spine_toBT f' td hord_sp
      obtain ⟨U3, hU3, hU3c⟩ := bstReconfig_toBT_toFingerBT htree234 hU2.ordered_dst
      obtain ⟨U23, hU23, hU23c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ ⟨U3, hU3, hU3c⟩
      have hU23' : BSTReconfig (encodeLeftSpine td.toBT ([f'].flatMap RightFrame.pairs))
          (f'.plug td).toFingerBT U23 := by simpa using hU23
      obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U23, hU23', hU23c⟩
      have hpsi_plug : (f'.plug td).psi = td.psi + f'.psi := by
        simpa using psi_plugRightZipper td [f']
      refine ⟨⟨h + 2, f'.plug td⟩, htree234, by dsimp only; omega, le_rfl,
        ⟨U, by simpa using hU, by omega⟩, ?_⟩
      dsimp only; simp only [rightZipperPsi_nil, rightZipperPsi_cons] at hpsi; omega

end RootUnderflow

section FingerSplit

variable {α : Type*} [LinearOrder α]

/-- Helper: size relation directly from `BSTReconfig`. -/
private theorem numNodes_eq_of_reconfig {t₁ t₂ : BinaryTree α} {U : Finset α}
    (hrec : BSTReconfig t₁ t₂ U) : t₁.numNodes = t₂.numNodes := by
  rw [← card_elements hrec.ordered_src, ← card_elements hrec.ordered_dst, hrec.elements_eq]

omit [LinearOrder α] in
/-- `toFingerBT.numNodes = t.size` unconditionally. -/
public theorem numNodes_toFingerBT_eq_size (t : Tree234 α) : t.toFingerBT.numNodes = t.size := by
  have hinvL : ∀ v : Tree234 α, (invertLeft v).numNodes = v.size := by
    intro v
    have hsp : ∀ (b : BinaryTree α) (ps : List (α × BinaryTree α)),
        (encodeRightSpine b ps).numNodes = b.numNodes + (ps.map fun p => 1 + p.2.numNodes).sum := by
      intro b ps; induction ps generalizing b with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨_, r⟩
        simp [BinaryTree.numNodes, ih]; omega
    induction v with
    | leaf => rfl
    | node2 _ l r ihl _ =>
      simp only [invertLeft_eq_encodeRightSpine, peelLeft_node2,
        hsp, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, numNodes_toBT, size] at ihl ⊢
      simp only [BinaryTree.numNodes] at ihl ⊢; omega
    | node3 _ _ l m r ihl _ _ =>
      simp only [invertLeft_eq_encodeRightSpine,
        peelLeft_node3, hsp, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, numNodes_toBT, size] at ihl ⊢
      simp only [BinaryTree.numNodes] at ihl ⊢; omega
    | node4 _ _ _ l m₁ m₂ r ihl _ _ _ =>
      simp only [invertLeft_eq_encodeRightSpine,
        peelLeft_node4, hsp, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, numNodes_toBT, size] at ihl ⊢
      simp only [BinaryTree.numNodes] at ihl ⊢; omega
  have hinvR : ∀ v : Tree234 α, (invertRight v).numNodes = v.size := by
    intro v
    have hsp : ∀ (b : BinaryTree α) (ps : List (BinaryTree α × α)),
        (encodeLeftSpine b ps).numNodes = b.numNodes + (ps.map fun p => 1 + p.1.numNodes).sum := by
      intro b ps; induction ps generalizing b with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨l, _⟩
        simp [BinaryTree.numNodes, ih]; omega
    induction v with
    | leaf => rfl
    | node2 _ l r _ ihr =>
      simp only [invertRight_eq_encodeLeftSpine, peelRight_node2,
        hsp, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, numNodes_toBT, size] at ihr ⊢
      simp only [BinaryTree.numNodes] at ihr ⊢; omega
    | node3 _ _ l m r _ _ ihr =>
      simp only [invertRight_eq_encodeLeftSpine,
        peelRight_node3, hsp, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, numNodes_toBT, size] at ihr ⊢
      simp only [BinaryTree.numNodes] at ihr ⊢; omega
    | node4 _ _ _ l m₁ m₂ r _ _ _ ihr =>
      simp only [invertRight_eq_encodeLeftSpine,
        peelRight_node4, hsp, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, numNodes_toBT, size] at ihr ⊢
      simp only [BinaryTree.numNodes] at ihr ⊢; omega
  cases t <;> simp [BinaryTree.numNodes, size, hinvL, hinvR, numNodes_toBT] <;> omega

/-- `t.size = tL.size + tR.size + 1` under a finger split at `x`. -/
private theorem size_eq_of_finger_split {t tL tR : Tree234 α} {x : α} {U : Finset α}
    (hrec : BSTReconfig t.toFingerBT (.node x tL.toFingerBT tR.toFingerBT) U) :
    t.size = tL.size + tR.size + 1 := by
  have hnn := numNodes_eq_of_reconfig hrec
  simp only [BinaryTree.numNodes, numNodes_toFingerBT_eq_size] at hnn
  omega

/-- Helper: plain `split234` lifted through `toFingerBT` when both halves have log-size at least
`d` and `336 * T.height + 15 ≤ 600 * d + 1800`. -/
private theorem fingerSplit_plain (T : SizedTree α) (x : α) (d : ℕ)
    (hT : Is234 T.height T.tree) (hord : Ordered T.tree.toBT) (hx : x ∈ elements T.tree.toBT)
    (hdL : d ≤ Nat.log 2 (((elements T.tree.toBT).filter (· < x)).card + 1))
    (hdR : d ≤ Nat.log 2 (((elements T.tree.toBT).filter (x < ·)).card + 1))
    (hbudget : 336 * T.height + 15 ≤ 600 * d + 1800) :
    ∃ (tL tR : SizedTree α) (U : Finset α),
      Is234 tL.height tL.tree ∧
      Is234 tR.height tR.tree ∧
      x ∈ U ∧
      BSTReconfig T.tree.toFingerBT (.node x tL.tree.toFingerBT tR.tree.toFingerBT) U ∧
      U.card + tL.tree.potential + tR.tree.potential ≤ T.tree.potential := by
  obtain ⟨U0, hU0, hU0c⟩ := bstReconfig_toFingerBT_toBT hT hord
  have hsp := split234_spec T.height T.tree x hT hord hx
  dsimp only at hsp
  set p := split234 T.height T.tree x
  obtain ⟨hp1h, hp2h, hp1_234, hp2_234, ⟨U1, hx1, hU1, hU1c⟩, hpsi⟩ := hsp
  obtain ⟨U2, hU2, hU2c⟩ :=
    exists_reconfig_left hU1.ordered_dst (bstReconfig_toBT_toFingerBT hp1_234 hU1.ordered_dst.1)
  obtain ⟨U3, hU3, hU3c⟩ :=
    exists_reconfig_right hU2.ordered_dst (bstReconfig_toBT_toFingerBT hp2_234 hU2.ordered_dst.2.1)
  let U := U0 ∪ (U1 ∪ (U2 ∪ U3))
  have hrec : BSTReconfig T.tree.toFingerBT (.node x p.1.tree.toFingerBT p.2.tree.toFingerBT) U :=
    hU0.trans (hU1.trans (hU2.trans hU3))
  have hxU : x ∈ U := Finset.mem_union_right U0 (Finset.mem_union_left _ hx1)
  have hUc : U.card ≤ 72 * T.height + 15 := by
    have h1 := Finset.card_union_le U0 (U1 ∪ (U2 ∪ U3))
    have h2 := Finset.card_union_le U1 (U2 ∪ U3)
    have h3 := Finset.card_union_le U2 U3
    dsimp only [U]
    omega
  have hels := elements_split_of_reconfig hU1
  have hszL : p.1.tree.size = ((elements T.tree.toBT).filter (· < x)).card := by
    rw [← card_elements_toBT hU1.ordered_dst.1, hels.1]
  have hszR : p.2.tree.size = ((elements T.tree.toBT).filter (x < ·)).card := by
    rw [← card_elements_toBT hU1.ordered_dst.2.1, hels.2]
  have hszT : T.tree.size = p.1.tree.size + p.2.tree.size + 1 := size_eq_of_finger_split hrec
  refine ⟨p.1, p.2, U, hp1_234, hp2_234, hxU, hrec,
    potential_split_bound (d := d) hszT (by rw [hszL]; exact hdL) (by rw [hszR]; exact hdR)
      (by omega)⟩

/-- Recover `Ordered u.toBT` from `Is234 k u` and `Ordered (invertLeft u)`. -/
public theorem ordered_toBT_of_invertLeft {k : ℕ} {u : Tree234 α}
    (hu : Is234 k u) (hordI : Ordered (invertLeft u)) : Ordered u.toBT := by
  induction k generalizing u with
  | zero => cases u <;> simp [Is234, Ordered] at hu ⊢
  | succ k ih =>
    cases u with
    | leaf => simp [Is234] at hu
    | node2 a l r =>
      obtain ⟨_, hrec, _⟩ :=
        bstReconfig_encodeRightSpine_split .nil (peelLeft l) a r.toBT [] hordI
      have hdst := hrec.ordered_dst
      have hordL := ih hu.1 hdst.1
      have helL := (ordered_and_elements_invertLeft hordL).2
      exact ⟨hordL, hdst.2.1, fun y hy => hdst.2.2.1 y (helL.symm ▸ hy), hdst.2.2.2⟩
    | node3 a b l m r =>
      obtain ⟨_, hrec, _⟩ :=
        bstReconfig_encodeRightSpine_split .nil (peelLeft l) a m.toBT [(b, r.toBT)] hordI
      have hdst := hrec.ordered_dst
      have hordL := ih hu.1 hdst.1
      have helL := (ordered_and_elements_invertLeft hordL).2
      exact ⟨hordL, hdst.2.1, fun y hy => hdst.2.2.1 y (helL.symm ▸ hy), hdst.2.2.2⟩
    | node4 a b c l m₁ m₂ r =>
      obtain ⟨_, hrec, _⟩ := bstReconfig_encodeRightSpine_split .nil (peelLeft l) a m₁.toBT
        [(b, m₂.toBT), (c, r.toBT)] hordI
      have hdst := hrec.ordered_dst
      have hordL := ih hu.1 hdst.1
      have helL := (ordered_and_elements_invertLeft hordL).2
      have hnode : Ordered (.node a l.toBT (.node b m₁.toBT (.node c m₂.toBT r.toBT))) :=
        ⟨hordL, hdst.2.1, fun y hy => hdst.2.2.1 y (helL.symm ▸ hy), hdst.2.2.2⟩
      exact (bstReconfig_rotRight hnode).ordered_dst

/-- Recover `Ordered u.toBT` from `Is234 k u` and `Ordered (invertRight u)`. -/
public theorem ordered_toBT_of_invertRight {k : ℕ} {u : Tree234 α}
    (hu : Is234 k u) (hordI : Ordered (invertRight u)) : Ordered u.toBT := by
  induction k generalizing u with
  | zero => cases u <;> simp [Is234, Ordered] at hu ⊢
  | succ k ih =>
    cases u with
    | leaf => simp [Is234] at hu
    | node2 a l r =>
      obtain ⟨_, hrec, _⟩ :=
        bstReconfig_encodeLeftSpine_split .nil (peelRight r) l.toBT a [] hordI
      have hdst := hrec.ordered_dst
      have hordR := ih hu.2 hdst.2.1
      have helR := (ordered_and_elements_invertRight hordR).2
      exact ⟨hdst.1, hordR, hdst.2.2.1, fun y hy => hdst.2.2.2 y (helR.symm ▸ hy)⟩
    | node3 a b l m r =>
      obtain ⟨_, hrec, _⟩ :=
        bstReconfig_encodeLeftSpine_split .nil (peelRight r) m.toBT b [(l.toBT, a)] hordI
      have hdst := hrec.ordered_dst
      have hordR := ih hu.2.2 hdst.2.1
      have helR := (ordered_and_elements_invertRight hordR).2
      have hnode : Ordered (.node b (.node a l.toBT m.toBT) r.toBT) :=
        ⟨hdst.1, hordR, hdst.2.2.1, fun y hy => hdst.2.2.2 y (helR.symm ▸ hy)⟩
      exact (bstReconfig_rotLeft hnode).ordered_dst
    | node4 a b c l m₁ m₂ r =>
      obtain ⟨_, hrec, _⟩ := bstReconfig_encodeLeftSpine_split .nil (peelRight r) m₂.toBT c
        [(m₁.toBT, b), (l.toBT, a)] hordI
      have hdst := hrec.ordered_dst
      have hordR := ih hu.2.2.2 hdst.2.1
      have helR := (ordered_and_elements_invertRight hordR).2
      have hnode : Ordered (.node c (.node b (.node a l.toBT m₁.toBT) m₂.toBT) r.toBT) :=
        ⟨hdst.1, hordR, hdst.2.2.1, fun y hy => hdst.2.2.2 y (helR.symm ▸ hy)⟩
      exact (bstReconfig_rotLeft hnode).ordered_dst

/-- Recover `Ordered t.toBT` from `Is234 h t` and `Ordered t.toFingerBT`. -/
public theorem ordered_toBT_of_toFingerBT {h : ℕ} {t : Tree234 α}
    (ht : Is234 h t) (hordF : Ordered t.toFingerBT) : Ordered t.toBT := by
  cases h with
  | zero => cases t <;> simp [Is234, Ordered] at ht ⊢
  | succ h =>
    cases t with
    | leaf => simp [Is234] at ht
    | node2 a l r =>
      have hordL := ordered_toBT_of_invertLeft ht.1 hordF.1
      have hordR := ordered_toBT_of_invertRight ht.2 hordF.2.1
      have helL := (ordered_and_elements_invertLeft hordL).2
      have helR := (ordered_and_elements_invertRight hordR).2
      exact ⟨hordL, hordR, fun y hy => hordF.2.2.1 y (helL.symm ▸ hy),
        fun y hy => hordF.2.2.2 y (helR.symm ▸ hy)⟩
    | node3 a b l m r =>
      have hordL := ordered_toBT_of_invertLeft ht.1 hordF.1
      have hordR := ordered_toBT_of_invertRight ht.2.2 hordF.2.1.2.1
      have helL := (ordered_and_elements_invertLeft hordL).2
      have helR := (ordered_and_elements_invertRight hordR).2
      refine ⟨hordL, ⟨hordF.2.1.1, hordR, hordF.2.1.2.2.1,
        fun y hy => hordF.2.1.2.2.2 y (helR.symm ▸ hy)⟩,
        fun y hy => hordF.2.2.1 y (helL.symm ▸ hy), fun y hy => ?_⟩
      rcases mem_elements_node.mp hy with rfl | hm | hr
      · exact hordF.2.2.2 y (mem_elements_node.mpr (Or.inl rfl))
      · exact hordF.2.2.2 y (mem_elements_node.mpr (Or.inr (Or.inl hm)))
      · exact hordF.2.2.2 y (mem_elements_node.mpr (Or.inr (Or.inr (helR.symm ▸ hr))))
    | node4 a b c l m₁ m₂ r =>
      have hordL := ordered_toBT_of_invertLeft ht.1 hordF.1.1
      have hordR := ordered_toBT_of_invertRight ht.2.2.2 hordF.2.1.2.1
      have helL := (ordered_and_elements_invertLeft hordL).2
      have helR := (ordered_and_elements_invertRight hordR).2
      refine ⟨⟨hordL, hordF.1.2.1, fun y hy => hordF.1.2.2.1 y (helL.symm ▸ hy), hordF.1.2.2.2⟩,
        ⟨hordF.2.1.1, hordR, hordF.2.1.2.2.1, fun y hy => hordF.2.1.2.2.2 y (helR.symm ▸ hy)⟩,
        fun y hy => ?_, fun y hy => ?_⟩
      · rcases mem_elements_node.mp hy with rfl | hl | hm
        · exact hordF.2.2.1 y (mem_elements_node.mpr (Or.inl rfl))
        · exact hordF.2.2.1 y (mem_elements_node.mpr (Or.inr (Or.inl (helL.symm ▸ hl))))
        · exact hordF.2.2.1 y (mem_elements_node.mpr (Or.inr (Or.inr hm)))
      · rcases mem_elements_node.mp hy with rfl | hm | hr
        · exact hordF.2.2.2 y (mem_elements_node.mpr (Or.inl rfl))
        · exact hordF.2.2.2 y (mem_elements_node.mpr (Or.inr (Or.inl hm)))
        · exact hordF.2.2.2 y (mem_elements_node.mpr (Or.inr (Or.inr (helR.symm ▸ hr))))

/-- Left-finger branch of `fingerSplit_spec` when `T.height = H + 3` and `x` lies in
`leftmostChild (leftmostChild T.tree)`. -/
private theorem fingerSplit_left_root (H : ℕ) (t : Tree234 α) (x : α)
    (ht : Is234 (H + 3) t) (hord : Ordered t.toBT)
    (hx0 : x ∈ elements (leftmostChild (leftmostChild t)).toBT) :
    ∃ (tL tR : SizedTree α) (U : Finset α),
      Is234 tL.height tL.tree ∧
      Is234 tR.height tR.tree ∧
      x ∈ U ∧
      BSTReconfig t.toFingerBT (.node x tL.tree.toFingerBT tR.tree.toFingerBT) U ∧
      U.card + tL.tree.potential + tR.tree.potential ≤ t.potential := by
  have hordF : Ordered t.toFingerBT := (ordered_and_elements_toFingerBT ht hord).1
  cases t with
  | leaf => simp [Is234] at ht
  | node2 a l r =>
    obtain ⟨hl234, hr234⟩ := ht
    obtain ⟨tL, l', d, m, hdh, htL234, hl'234, hdL, hl'h, ⟨Usp, hxsp, hUsp, hUspc⟩, hpsi⟩ :=
      splitInvertLeft_spec (H + 1) l x hl234 hord.1 hx0
    obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_left hordF ⟨Usp, hxsp, hUsp, hUspc⟩
    have hrot := bstReconfig_rotLeft hU1.ordered_dst
    obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_trans ⟨U1, hx1, hU1, hU1c⟩
      ⟨{x, a}, hrot, card_pair_le_two_f x a⟩
    rcases hl'h with hfull | ⟨hshort, hHdm⟩
    · have hl'234' : Is234 (H + 2) l'.tree := hfull ▸ hl'234
      let tR : SizedTree α := ⟨H + 3, .node2 a l'.tree r⟩
      have htR234 : Is234 tR.height tR.tree := ⟨hl'234', hr234⟩
      have hsz := size_eq_of_finger_split (t := .node2 a l r) (tL := tL.tree) (tR := tR.tree) hU2
      have hdR : d ≤ Nat.log 2 (tR.tree.size + 1) :=
        (by dsimp only [tR]; omega : d ≤ tR.height).trans (height_le_log htR234)
      refine ⟨tL, tR, U2, htL234, htR234, hx2, hU2,
        potential_split_bound hsz hdL hdR ?_⟩
      simp only [tR, psi] at hpsi ⊢; omega
    · have hl'234' : Is234 (H + 1) l'.tree := hshort ▸ hl'234
      have hord_l' : Ordered l'.tree.toBT :=
        ordered_toBT_of_invertLeft hl'234' hU2.ordered_dst.2.1.1
      have hord_r : Ordered r.toBT := hord.2.1
      obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_left hU2.ordered_dst.2.1
        (bstReconfig_invertLeft_toBT hl'234' hord_l')
      obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_right hU3.ordered_dst
        (bstReconfig_invertRight_toBT hr234 hord_r)
      obtain ⟨tR, htR234, htR_ge, _, ⟨U5, hU5, hU5c⟩, htR_psi⟩ :=
        fixRootLeftShort (H + 1) l'.tree (.f2 a r) hl'234' hr234 hU4.ordered_dst
      obtain ⟨UR, hUR, hURc⟩ :=
        exists_reconfig_trans (exists_reconfig_trans ⟨U3, hU3, hU3c⟩ ⟨U4, hU4, hU4c⟩)
          ⟨U5, hU5, hU5c⟩
      obtain ⟨U, hxU, hU, hUc⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
        (exists_reconfig_right hU2.ordered_dst ⟨UR, hUR, hURc⟩)
      have hsz := size_eq_of_finger_split (t := .node2 a l r) (tL := tL.tree) (tR := tR.tree) hU
      have hdR : d ≤ Nat.log 2 (tR.tree.size + 1) :=
        (by omega : d ≤ tR.height).trans (height_le_log htR234)
      refine ⟨tL, tR, U, htL234, htR234, hxU, hU, potential_split_bound hsz hdL hdR ?_⟩
      simp only [LeftFrame.psi_f2, psi] at htR_psi hpsi ⊢; omega
  | node3 a b l m₁ r =>
    obtain ⟨hl234, hm₁234, hr234⟩ := ht
    obtain ⟨tL, l', d, m, hdh, htL234, hl'234, hdL, hl'h, ⟨Usp, hxsp, hUsp, hUspc⟩, hpsi⟩ :=
      splitInvertLeft_spec (H + 1) l x hl234 hord.1 hx0
    obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_left hordF ⟨Usp, hxsp, hUsp, hUspc⟩
    have hrot := bstReconfig_rotLeft hU1.ordered_dst
    obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_trans ⟨U1, hx1, hU1, hU1c⟩
      ⟨{x, a}, hrot, card_pair_le_two_f x a⟩
    rcases hl'h with hfull | ⟨hshort, hHdm⟩
    · have hl'234' : Is234 (H + 2) l'.tree := hfull ▸ hl'234
      let tR : SizedTree α := ⟨H + 3, .node3 a b l'.tree m₁ r⟩
      have htR234 : Is234 tR.height tR.tree := ⟨hl'234', hm₁234, hr234⟩
      have hsz := size_eq_of_finger_split (t := .node3 a b l m₁ r) (tL := tL.tree) (tR :=
        tR.tree) hU2
      have hdR : d ≤ Nat.log 2 (tR.tree.size + 1) :=
        (by dsimp only [tR]; omega : d ≤ tR.height).trans (height_le_log htR234)
      refine ⟨tL, tR, U2, htL234, htR234, hx2, hU2,
        potential_split_bound hsz hdL hdR ?_⟩
      simp only [tR, psi] at hpsi ⊢; omega
    · have hl'234' : Is234 (H + 1) l'.tree := hshort ▸ hl'234
      have hord_l' : Ordered l'.tree.toBT :=
        ordered_toBT_of_invertLeft hl'234' hU2.ordered_dst.2.1.1
      have hord_r : Ordered r.toBT := hord.2.1.2.1
      obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_left hU2.ordered_dst.2.1
        (bstReconfig_invertLeft_toBT hl'234' hord_l')
      obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_right hU3.ordered_dst
        (exists_reconfig_right hU3.ordered_dst.2.1
          (bstReconfig_invertRight_toBT hr234 hord_r))
      obtain ⟨tR, htR234, htR_ge, _, ⟨U5, hU5, hU5c⟩, htR_psi⟩ :=
        fixRootLeftShort (H + 1) l'.tree (.f3 a b m₁ r) hl'234' ⟨hm₁234, hr234⟩ hU4.ordered_dst
      obtain ⟨UR, hUR, hURc⟩ :=
        exists_reconfig_trans (exists_reconfig_trans ⟨U3, hU3, hU3c⟩ ⟨U4, hU4, hU4c⟩)
          ⟨U5, hU5, hU5c⟩
      obtain ⟨U, hxU, hU, hUc⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
        (exists_reconfig_right hU2.ordered_dst ⟨UR, hUR, hURc⟩)
      have hsz := size_eq_of_finger_split (t := .node3 a b l m₁ r) (tL := tL.tree) (tR :=
        tR.tree) hU
      have hdR : d ≤ Nat.log 2 (tR.tree.size + 1) :=
        (by omega : d ≤ tR.height).trans (height_le_log htR234)
      refine ⟨tL, tR, U, htL234, htR234, hxU, hU, potential_split_bound hsz hdL hdR ?_⟩
      simp only [LeftFrame.psi_f3, psi] at htR_psi hpsi ⊢; omega
  | node4 a b c l m₁ m₂ r =>
    obtain ⟨hl234, hm₁234, hm₂234, hr234⟩ := ht
    obtain ⟨tL, l', d, m, hdh, htL234, hl'234, hdL, hl'h, ⟨Usp, hxsp, hUsp, hUspc⟩, hpsi⟩ :=
      splitInvertLeft_spec (H + 1) l x hl234 hord.1.1 hx0
    obtain ⟨U0, hx0', hU0, hU0c⟩ := exists_reconfig_mem_left hordF.1 ⟨Usp, hxsp, hUsp, hUspc⟩
    have hrot0 := bstReconfig_rotLeft hU0.ordered_dst
    obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0', hU0, hU0c⟩
      ⟨{x, a}, hrot0, card_pair_le_two_f x a⟩
    obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_left hordF ⟨U1, hx1, hU1, hU1c⟩
    have hrot1 := bstReconfig_rotLeft hU2.ordered_dst
    obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
      ⟨{x, b}, hrot1, card_pair_le_two_f x b⟩
    rcases hl'h with hfull | ⟨hshort, hHdm⟩
    · have hl'234' : Is234 (H + 2) l'.tree := hfull ▸ hl'234
      let tR : SizedTree α := ⟨H + 3, .node4 a b c l'.tree m₁ m₂ r⟩
      have htR234 : Is234 tR.height tR.tree := ⟨hl'234', hm₁234, hm₂234, hr234⟩
      have hsz :=
        size_eq_of_finger_split (t := .node4 a b c l m₁ m₂ r) (tL := tL.tree) (tR := tR.tree) hU3
      have hdR : d ≤ Nat.log 2 (tR.tree.size + 1) :=
        (by dsimp only [tR]; omega : d ≤ tR.height).trans (height_le_log htR234)
      refine ⟨tL, tR, U3, htL234, htR234, hx3, hU3, potential_split_bound hsz hdL hdR ?_⟩
      simp only [tR, psi] at hpsi ⊢; omega
    · have hl'234' : Is234 (H + 1) l'.tree := hshort ▸ hl'234
      have hord_l' : Ordered l'.tree.toBT :=
        ordered_toBT_of_invertLeft hl'234' hU3.ordered_dst.2.1.1.1
      have hord_r : Ordered r.toBT := hord.2.1.2.1
      obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_left hU3.ordered_dst.2.1
        (exists_reconfig_left hU3.ordered_dst.2.1.1
          (bstReconfig_invertLeft_toBT hl'234' hord_l'))
      obtain ⟨U5, hU5, hU5c⟩ := exists_reconfig_right hU4.ordered_dst
        (exists_reconfig_right hU4.ordered_dst.2.1
          (bstReconfig_invertRight_toBT hr234 hord_r))
      have hrot2 := bstReconfig_rotLeft hU5.ordered_dst
      obtain ⟨tR, htR234, htR_ge, _, ⟨U6, hU6, hU6c⟩, htR_psi⟩ :=
        fixRootLeftShort (H + 1) l'.tree (.f4 a b c m₁ m₂ r) hl'234' ⟨hm₁234, hm₂234, hr234⟩
          hrot2.ordered_dst
      obtain ⟨UR1, hUR1, hUR1c⟩ := exists_reconfig_trans ⟨U4, hU4, hU4c⟩ ⟨U5, hU5, hU5c⟩
      obtain ⟨UR2, hUR2, hUR2c⟩ := exists_reconfig_trans ⟨UR1, hUR1, hUR1c⟩
        (exists_reconfig_trans ⟨{a, b}, hrot2, card_pair_le_two_f a b⟩ ⟨U6, hU6, hU6c⟩)
      obtain ⟨U, hxU, hU, hUc⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
        (exists_reconfig_right hU3.ordered_dst ⟨UR2, hUR2, hUR2c⟩)
      have hsz :=
        size_eq_of_finger_split (t := .node4 a b c l m₁ m₂ r) (tL := tL.tree) (tR := tR.tree) hU
      have hdR : d ≤ Nat.log 2 (tR.tree.size + 1) :=
        (by omega : d ≤ tR.height).trans (height_le_log htR234)
      refine ⟨tL, tR, U, htL234, htR234, hxU, hU, potential_split_bound hsz hdL hdR ?_⟩
      simp only [LeftFrame.psi_f4, psi] at htR_psi hpsi ⊢; omega

/-- Right-finger branch of `fingerSplit_spec` when `T.height = H + 3` and `x` lies in
`rightmostChild (rightmostChild T.tree)`. -/
private theorem fingerSplit_right_root (H : ℕ) (t : Tree234 α) (x : α)
    (ht : Is234 (H + 3) t) (hord : Ordered t.toBT)
    (hx0 : x ∈ elements (rightmostChild (rightmostChild t)).toBT) :
    ∃ (tL tR : SizedTree α) (U : Finset α),
      Is234 tL.height tL.tree ∧
      Is234 tR.height tR.tree ∧
      x ∈ U ∧
      BSTReconfig t.toFingerBT (.node x tL.tree.toFingerBT tR.tree.toFingerBT) U ∧
      U.card + tL.tree.potential + tR.tree.potential ≤ t.potential := by
  have hordF : Ordered t.toFingerBT := (ordered_and_elements_toFingerBT ht hord).1
  cases t with
  | leaf => simp [Is234] at ht
  | node2 a l r =>
    obtain ⟨hl234, hr234⟩ := ht
    obtain ⟨r', tR, d, m, hdh, hr'234, htR234, hdR, hr'h, ⟨Usp, hxsp, hUsp, hUspc⟩, hpsi⟩ :=
      splitInvertRight_spec (H + 1) r x hr234 hord.2.1 hx0
    obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_right hordF ⟨Usp, hxsp, hUsp, hUspc⟩
    have hrot := bstReconfig_rotRight hU1.ordered_dst
    obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_trans ⟨U1, hx1, hU1, hU1c⟩
      ⟨{a, x}, hrot, card_pair_le_two_f a x⟩
    rcases hr'h with hfull | ⟨hshort, hHdm⟩
    · have hr'234' : Is234 (H + 2) r'.tree := hfull ▸ hr'234
      let tL : SizedTree α := ⟨H + 3, .node2 a l r'.tree⟩
      have htL234 : Is234 tL.height tL.tree := ⟨hl234, hr'234'⟩
      have hsz := size_eq_of_finger_split (t := .node2 a l r) (tL := tL.tree) (tR := tR.tree) hU2
      have hdL : d ≤ Nat.log 2 (tL.tree.size + 1) :=
        (by dsimp only [tL]; omega : d ≤ tL.height).trans (height_le_log htL234)
      refine ⟨tL, tR, U2, htL234, htR234, hx2, hU2, potential_split_bound hsz hdL hdR ?_⟩
      simp only [tL, psi] at hpsi ⊢; omega
    · have hr'234' : Is234 (H + 1) r'.tree := hshort ▸ hr'234
      have hord_r' : Ordered r'.tree.toBT :=
        ordered_toBT_of_invertRight hr'234' hU2.ordered_dst.1.2.1
      have hord_l : Ordered l.toBT := hord.1
      obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_left hU2.ordered_dst.1
        (bstReconfig_invertLeft_toBT hl234 hord_l)
      obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_right hU3.ordered_dst
        (bstReconfig_invertRight_toBT hr'234' hord_r')
      obtain ⟨tL, htL234, htL_ge, _, ⟨U5, hU5, hU5c⟩, htL_psi⟩ :=
        fixRootRightShort (H + 1) r'.tree (.f2 a l) hr'234' hl234 hU4.ordered_dst
      obtain ⟨UL, hUL, hULc⟩ :=
        exists_reconfig_trans (exists_reconfig_trans ⟨U3, hU3, hU3c⟩ ⟨U4, hU4, hU4c⟩)
          ⟨U5, hU5, hU5c⟩
      obtain ⟨U, hxU, hU, hUc⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
        (exists_reconfig_left hU2.ordered_dst ⟨UL, hUL, hULc⟩)
      have hsz := size_eq_of_finger_split (t := .node2 a l r) (tL := tL.tree) (tR := tR.tree) hU
      have hdL : d ≤ Nat.log 2 (tL.tree.size + 1) :=
        (by omega : d ≤ tL.height).trans (height_le_log htL234)
      refine ⟨tL, tR, U, htL234, htR234, hxU, hU, potential_split_bound hsz hdL hdR ?_⟩
      simp only [RightFrame.psi_f2,
        psi] at htL_psi hpsi ⊢; omega
  | node3 a b l m₁ r =>
    obtain ⟨hl234, hm₁234, hr234⟩ := ht
    obtain ⟨r', tR, d, m, hdh, hr'234, htR234, hdR, hr'h, ⟨Usp, hxsp, hUsp, hUspc⟩, hpsi⟩ :=
      splitInvertRight_spec (H + 1) r x hr234 hord.2.1.2.1 hx0
    obtain ⟨U0, hx0', hU0, hU0c⟩ := exists_reconfig_mem_right hordF.2.1 ⟨Usp, hxsp, hUsp, hUspc⟩
    have hrot0 := bstReconfig_rotRight hU0.ordered_dst
    obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0', hU0, hU0c⟩
      ⟨{b, x}, hrot0, card_pair_le_two_f b x⟩
    obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_right hordF ⟨U1, hx1, hU1, hU1c⟩
    have hrot1 := bstReconfig_rotRight hU2.ordered_dst
    obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
      ⟨{a, x}, hrot1, card_pair_le_two_f a x⟩
    rcases hr'h with hfull | ⟨hshort, hHdm⟩
    · have hr'234' : Is234 (H + 2) r'.tree := hfull ▸ hr'234
      let tL : SizedTree α := ⟨H + 3, .node3 a b l m₁ r'.tree⟩
      have htL234 : Is234 tL.height tL.tree := ⟨hl234, hm₁234, hr'234'⟩
      have hsz := size_eq_of_finger_split (t := .node3 a b l m₁ r) (tL := tL.tree) (tR :=
        tR.tree) hU3
      have hdL : d ≤ Nat.log 2 (tL.tree.size + 1) :=
        (by dsimp only [tL]; omega : d ≤ tL.height).trans (height_le_log htL234)
      refine ⟨tL, tR, U3, htL234, htR234, hx3, hU3, potential_split_bound hsz hdL hdR ?_⟩
      simp only [tL, psi] at hpsi ⊢; omega
    · have hr'234' : Is234 (H + 1) r'.tree := hshort ▸ hr'234
      have hord_r' : Ordered r'.tree.toBT :=
        ordered_toBT_of_invertRight hr'234' hU3.ordered_dst.1.2.1.2.1
      have hord_l : Ordered l.toBT := hord.1
      obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_left hU3.ordered_dst.1
        (bstReconfig_invertLeft_toBT hl234 hord_l)
      obtain ⟨U5, hU5, hU5c⟩ := exists_reconfig_right hU4.ordered_dst
        (exists_reconfig_right hU4.ordered_dst.2.1
          (bstReconfig_invertRight_toBT hr'234' hord_r'))
      have hrot2 := bstReconfig_rotRight hU5.ordered_dst
      obtain ⟨tL, htL234, htL_ge, _, ⟨U6, hU6, hU6c⟩, htL_psi⟩ :=
        fixRootRightShort (H + 1) r'.tree (.f3 a b l m₁) hr'234' ⟨hl234, hm₁234⟩ hrot2.ordered_dst
      obtain ⟨UL1, hUL1, hUL1c⟩ := exists_reconfig_trans ⟨U4, hU4, hU4c⟩ ⟨U5, hU5, hU5c⟩
      obtain ⟨UL2, hUL2, hUL2c⟩ := exists_reconfig_trans ⟨UL1, hUL1, hUL1c⟩
        (exists_reconfig_trans ⟨{a, b}, hrot2, card_pair_le_two_f a b⟩ ⟨U6, hU6, hU6c⟩)
      obtain ⟨U, hxU, hU, hUc⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
        (exists_reconfig_left hU3.ordered_dst ⟨UL2, hUL2, hUL2c⟩)
      have hsz := size_eq_of_finger_split (t := .node3 a b l m₁ r) (tL := tL.tree) (tR :=
        tR.tree) hU
      have hdL : d ≤ Nat.log 2 (tL.tree.size + 1) :=
        (by omega : d ≤ tL.height).trans (height_le_log htL234)
      refine ⟨tL, tR, U, htL234, htR234, hxU, hU, potential_split_bound hsz hdL hdR ?_⟩
      simp only [RightFrame.psi_f3,
        psi] at htL_psi hpsi ⊢; omega
  | node4 a b c l m₁ m₂ r =>
    obtain ⟨hl234, hm₁234, hm₂234, hr234⟩ := ht
    obtain ⟨r', tR, d, m, hdh, hr'234, htR234, hdR, hr'h, ⟨Usp, hxsp, hUsp, hUspc⟩, hpsi⟩ :=
      splitInvertRight_spec (H + 1) r x hr234 hord.2.1.2.1 hx0
    obtain ⟨U0, hx0', hU0, hU0c⟩ := exists_reconfig_mem_right hordF.2.1 ⟨Usp, hxsp, hUsp, hUspc⟩
    have hrot0 := bstReconfig_rotRight hU0.ordered_dst
    obtain ⟨U1, hx1, hU1, hU1c⟩ := exists_reconfig_mem_trans ⟨U0, hx0', hU0, hU0c⟩
      ⟨{c, x}, hrot0, card_pair_le_two_f c x⟩
    obtain ⟨U2, hx2, hU2, hU2c⟩ := exists_reconfig_mem_right hordF ⟨U1, hx1, hU1, hU1c⟩
    have hrot1 := bstReconfig_rotRight hU2.ordered_dst
    obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_trans ⟨U2, hx2, hU2, hU2c⟩
      ⟨{b, x}, hrot1, card_pair_le_two_f b x⟩
    rcases hr'h with hfull | ⟨hshort, hHdm⟩
    · have hr'234' : Is234 (H + 2) r'.tree := hfull ▸ hr'234
      let tL : SizedTree α := ⟨H + 3, .node4 a b c l m₁ m₂ r'.tree⟩
      have htL234 : Is234 tL.height tL.tree := ⟨hl234, hm₁234, hm₂234, hr'234'⟩
      have hsz :=
        size_eq_of_finger_split (t := .node4 a b c l m₁ m₂ r) (tL := tL.tree) (tR := tR.tree) hU3
      have hdL : d ≤ Nat.log 2 (tL.tree.size + 1) :=
        (by dsimp only [tL]; omega : d ≤ tL.height).trans (height_le_log htL234)
      refine ⟨tL, tR, U3, htL234, htR234, hx3, hU3, potential_split_bound hsz hdL hdR ?_⟩
      simp only [tL, psi] at hpsi ⊢; omega
    · have hr'234' : Is234 (H + 1) r'.tree := hshort ▸ hr'234
      have hord_r' : Ordered r'.tree.toBT :=
        ordered_toBT_of_invertRight hr'234' hU3.ordered_dst.1.2.1.2.1
      have hord_l : Ordered l.toBT := hord.1.1
      obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_left hU3.ordered_dst.1
        (exists_reconfig_left hU3.ordered_dst.1.1 (bstReconfig_invertLeft_toBT hl234 hord_l))
      obtain ⟨U5, hU5, hU5c⟩ := exists_reconfig_right hU4.ordered_dst
        (exists_reconfig_right hU4.ordered_dst.2.1
          (bstReconfig_invertRight_toBT hr'234' hord_r'))
      have hrot2 := bstReconfig_rotRight hU5.ordered_dst
      obtain ⟨tL, htL234, htL_ge, _, ⟨U6, hU6, hU6c⟩, htL_psi⟩ :=
        fixRootRightShort (H + 1) r'.tree (.f4 a b c l m₁ m₂) hr'234' ⟨hl234, hm₁234, hm₂234⟩
          hrot2.ordered_dst
      obtain ⟨UL1, hUL1, hUL1c⟩ := exists_reconfig_trans ⟨U4, hU4, hU4c⟩ ⟨U5, hU5, hU5c⟩
      obtain ⟨UL2, hUL2, hUL2c⟩ := exists_reconfig_trans ⟨UL1, hUL1, hUL1c⟩
        (exists_reconfig_trans ⟨{b, c}, hrot2, card_pair_le_two_f b c⟩ ⟨U6, hU6, hU6c⟩)
      obtain ⟨U, hxU, hU, hUc⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
        (exists_reconfig_left hU3.ordered_dst ⟨UL2, hUL2, hUL2c⟩)
      have hsz :=
        size_eq_of_finger_split (t := .node4 a b c l m₁ m₂ r) (tL := tL.tree) (tR := tR.tree) hU
      have hdL : d ≤ Nat.log 2 (tL.tree.size + 1) :=
        (by omega : d ≤ tL.height).trans (height_le_log htL234)
      refine ⟨tL, tR, U, htL234, htR234, hxU, hU, potential_split_bound hsz hdL hdR ?_⟩
      simp only [RightFrame.psi_f4,
        psi] at htL_psi hpsi ⊢; omega

/-- Main single-key `O(1)` amortized finger split theorem on 2-3-4 trees. -/
public theorem fingerSplit_spec (T : SizedTree α) (x : α)
    (hT : Is234 T.height T.tree) (hord : Ordered T.tree.toBT)
    (hx : x ∈ elements T.tree.toBT) :
    ∃ (tL tR : SizedTree α) (U : Finset α),
      Is234 tL.height tL.tree ∧
      Is234 tR.height tR.tree ∧
      x ∈ U ∧
      BSTReconfig T.tree.toFingerBT (.node x tL.tree.toFingerBT tR.tree.toFingerBT) U ∧
      U.card + tL.tree.potential + tR.tree.potential ≤ T.tree.potential := by
  rcases T with ⟨h, t⟩
  dsimp only at hT hord hx ⊢
  match h with
  | 0 | 1 | 2 =>
    exact fingerSplit_plain ⟨_,
      t⟩ x 0 hT hord hx (Nat.zero_le _) (Nat.zero_le _) (by dsimp only; omega)
  | H + 3 =>
    by_cases hxL : x ∈ elements (leftmostChild (leftmostChild t)).toBT
    · exact fingerSplit_left_root H t x hT hord hxL
    · by_cases hxR : x ∈ elements (rightmostChild (rightmostChild t)).toBT
      · exact fingerSplit_right_root H t x hT hord hxR
      · have hl_234 : Is234 (H + 2) (leftmostChild t) := is234_leftmostChild hT
        have hr_234 : Is234 (H + 2) (rightmostChild t) := is234_rightmostChild hT
        have hl0_234 : Is234 (H + 1) (leftmostChild (leftmostChild t)) :=
          is234_leftmostChild hl_234
        have hr0_234 : Is234 (H + 1) (rightmostChild (rightmostChild t)) :=
          is234_rightmostChild hr_234
        have hl_ord : Ordered (leftmostChild t).toBT := by
          cases t with
          | leaf => simp [Is234] at hT
          | node2 _ _ _ => exact hord.1
          | node3 _ _ _ _ _ => exact hord.1
          | node4 _ _ _ _ _ _ _ => exact hord.1.1
        have hr_ord : Ordered (rightmostChild t).toBT := by
          cases t with
          | leaf => simp [Is234] at hT
          | node2 _ _ _ => exact hord.2.1
          | node3 _ _ _ _ _ => exact hord.2.1.2.1
          | node4 _ _ _ _ _ _ _ => exact hord.2.1.2.1
        have hl0_ord : Ordered (leftmostChild (leftmostChild t)).toBT := by
          cases hm : leftmostChild t with
          | leaf => rw [hm] at hl_234; simp [Is234] at hl_234
          | node2 _ _ _ => rw [hm] at hl_ord; exact hl_ord.1
          | node3 _ _ _ _ _ => rw [hm] at hl_ord; exact hl_ord.1
          | node4 _ _ _ _ _ _ _ => rw [hm] at hl_ord; exact hl_ord.1.1
        have hr0_ord : Ordered (rightmostChild (rightmostChild t)).toBT := by
          cases hm : rightmostChild t with
          | leaf => rw [hm] at hr_234; simp [Is234] at hr_234
          | node2 _ _ _ => rw [hm] at hr_ord; exact hr_ord.2.1
          | node3 _ _ _ _ _ => rw [hm] at hr_ord; exact hr_ord.2.1.2.1
          | node4 _ _ _ _ _ _ _ => rw [hm] at hr_ord; exact hr_ord.2.1.2.1
        have hel_sub_l : ∀ u, u ∈ elements (leftmostChild t).toBT → u ∈ elements t.toBT := by
          intro u hu
          cases t with
          | leaf => simp [Is234] at hT
          | node2 _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inl hu))
          | node3 _ _ _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inl hu))
          | node4 _ _ _ _ _ _ _ =>
            exact mem_elements_node.mpr
              (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inl hu)))))
        have hel_sub_r : ∀ u, u ∈ elements (rightmostChild t).toBT → u ∈ elements t.toBT := by
          intro u hu
          cases t with
          | leaf => simp [Is234] at hT
          | node2 _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inr hu))
          | node3 _ _ _ _ _ =>
            exact mem_elements_node.mpr
              (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hu)))))
          | node4 _ _ _ _ _ _ _ =>
            exact mem_elements_node.mpr
              (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hu)))))
        have hel_l0_l : ∀ u, u ∈ elements (leftmostChild (leftmostChild t)).toBT →
            u ∈ elements (leftmostChild t).toBT := by
          intro u hu
          cases hm : leftmostChild t with
          | leaf => rw [hm] at hl_234; simp [Is234] at hl_234
          | node2 _ _ _ => rw [hm] at hu; exact mem_elements_node.mpr (Or.inr (Or.inl hu))
          | node3 _ _ _ _ _ => rw [hm] at hu; exact mem_elements_node.mpr (Or.inr (Or.inl hu))
          | node4 _ _ _ _ _ _ _ =>
            rw [hm] at hu
            exact mem_elements_node.mpr
              (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inl hu)))))
        have hel_r0_r : ∀ u, u ∈ elements (rightmostChild (rightmostChild t)).toBT →
            u ∈ elements (rightmostChild t).toBT := by
          intro u hu
          cases hm : rightmostChild t with
          | leaf => rw [hm] at hr_234; simp [Is234] at hr_234
          | node2 _ _ _ => rw [hm] at hu; exact mem_elements_node.mpr (Or.inr (Or.inr hu))
          | node3 _ _ _ _ _ =>
            rw [hm] at hu
            exact mem_elements_node.mpr
              (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hu)))))
          | node4 _ _ _ _ _ _ _ =>
            rw [hm] at hu
            exact mem_elements_node.mpr
              (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hu)))))
        have hsubL : elements (leftmostChild (leftmostChild t)).toBT ⊆
            (elements t.toBT).filter (· < x) := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨hel_sub_l u (hel_l0_l u hu), ?_⟩
          by_cases hxl : x ∈ elements (leftmostChild t).toBT
          · exact lt_of_mem_leftmostChild hl_ord hxl hxL u hu
          · exact lt_of_mem_leftmostChild hord hx hxl u (hel_l0_l u hu)
        have hsubR : elements (rightmostChild (rightmostChild t)).toBT ⊆
            (elements t.toBT).filter (x < ·) := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨hel_sub_r u (hel_r0_r u hu), ?_⟩
          by_cases hxr : x ∈ elements (rightmostChild t).toBT
          · exact gt_of_mem_rightmostChild hr_ord hxr hxR u hu
          · exact gt_of_mem_rightmostChild hord hx hxr u (hel_r0_r u hu)
        have hdL : H + 1 ≤ Nat.log 2 (((elements t.toBT).filter (· < x)).card + 1) := by
          have hc := Finset.card_le_card hsubL
          rw [card_elements_toBT hl0_ord] at hc
          exact (height_le_log hl0_234).trans (Nat.log_mono_right (by omega))
        have hdR : H + 1 ≤ Nat.log 2 (((elements t.toBT).filter (x < ·)).card + 1) := by
          have hc := Finset.card_le_card hsubR
          rw [card_elements_toBT hr0_ord] at hc
          exact (height_le_log hr0_234).trans (Nat.log_mono_right (by omega))
        exact fingerSplit_plain ⟨H + 3, t⟩ x (H + 1) hT hord hx hdL hdR (by dsimp only; omega)

end FingerSplit

section BatchSplit

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
/-- Congruence for `plugGaps` when two gap maps agree on all `leafIntervals lo hi t`. -/
public theorem plugGaps_congr {g₁ g₂ : Option α → Option α → BinaryTree α}
    {lo hi : Option α} {t : BinaryTree α}
    (h : ∀ p ∈ leafIntervals lo hi t, g₁ p.1 p.2 = g₂ p.1 p.2) :
    plugGaps g₁ lo hi t = plugGaps g₂ lo hi t := by
  induction t generalizing lo hi with
  | nil => exact h (lo, hi) (List.mem_singleton_self _)
  | node a l r ihl ihr =>
    simp only [plugGaps_node]
    congr 1
    · exact ihl (fun p hp => h p (List.mem_append_left _ hp))
    · exact ihr (fun p hp => h p (List.mem_append_right _ hp))

/-- Every gap interval in `leafIntervals lo (some x) t` of an ordered tree `t` with all keys `< x`
has finite upper bound `v ≤ x`. -/
private theorem leafIntervals_hi_le_of_ordered {lo : Option α} {x : α} {t : BinaryTree α}
    (hord : Ordered t) (ht : ∀ y ∈ elements t, y < x) :
    ∀ g ∈ leafIntervals lo (some x) t, ∃ v, g.2 = some v ∧ v ≤ x := by
  induction t generalizing lo x with
  | nil =>
    intro g hg; simp only [leafIntervals_nil,
      List.mem_singleton] at hg; subst hg
    exact ⟨x, rfl, le_rfl⟩
  | node a l r ihl ihr =>
    have hax : a < x := ht a (mem_elements_node.mpr (Or.inl rfl))
    intro g hg
    rcases List.mem_append.mp hg with hL | hR
    · obtain ⟨v, hv, hva⟩ := ihl hord.1 hord.2.2.1 g hL
      exact ⟨v, hv, le_trans hva (le_of_lt hax)⟩
    · exact ihr hord.2.1 (fun y hy => ht y (mem_elements_node.mpr (Or.inr (Or.inr hy)))) g hR

/-- Every gap interval in `leafIntervals lo hi t` where `lo ≥ x`, `hi > x`, and all keys of `t` are
`> x` has finite lower bound `u ≥ x` and strictly greater upper bound. -/
private theorem leafIntervals_lo_ge {lo hi : Option α} {x : α} {t : BinaryTree α}
    (ht : ∀ y ∈ elements t, x < y)
    (hlo : ∃ u, lo = some u ∧ x ≤ u)
    (hhi : ∀ v, hi = some v → x < v) :
    ∀ g ∈ leafIntervals lo hi t,
      (∃ u, g.1 = some u ∧ x ≤ u) ∧ (∀ v, g.2 = some v → x < v) := by
  induction t generalizing lo hi with
  | nil =>
    intro g hg; simp only [leafIntervals_nil,
      List.mem_singleton] at hg; subst hg
    exact ⟨hlo, hhi⟩
  | node a l r ihl ihr =>
    have hxa : x < a := ht a (mem_elements_node.mpr (Or.inl rfl))
    intro g hg
    rcases List.mem_append.mp hg with hL | hR
    · exact ihl (fun y hy => ht y (mem_elements_node.mpr (Or.inr (Or.inl hy))))
        hlo (fun v hv => by cases hv; exact hxa) g hL
    · exact ihr (fun y hy => ht y (mem_elements_node.mpr (Or.inr (Or.inr hy))))
        ⟨a, rfl, le_of_lt hxa⟩ hhi g hR

/-- Batch finger split: splitting a valid 2-3-4 block `T` simultaneously at any subset
`S ⊆ elements T.tree.toBT` produces an ordered top BST `top` on `S` and valid gap 2-3-4 trees
`rem` with `U.card + ∑_{g ∈ leafIntervals} Φ(rem g) ≤ Φ(T)`. -/
public theorem fingerSplitBatch_spec (T : SizedTree α) (S : Finset α) (lo hi : Option α)
    (hT : Is234 T.height T.tree) (hord : Ordered T.tree.toBT)
    (hsub : S ⊆ elements T.tree.toBT)
    (hbounds : ∀ y ∈ elements T.tree.toBT, InOpenInterval lo hi y) :
    ∃ (top : BinaryTree α) (rem : Option α → Option α → SizedTree α) (U : Finset α),
      Ordered top ∧
      elements top = S ∧
      S ⊆ U ∧
      (∀ g ∈ leafIntervals lo hi top,
        Is234 (rem g.1 g.2).height (rem g.1 g.2).tree ∧
        Ordered (rem g.1 g.2).tree.toBT ∧
        ∀ y, y ∈ elements (rem g.1 g.2).tree.toBT ↔
          y ∈ elements T.tree.toBT ∧ InOpenInterval g.1 g.2 y) ∧
      BSTReconfig T.tree.toFingerBT
        (plugGaps (fun a b => (rem a b).tree.toFingerBT) lo hi top) U ∧
      U.card + ((leafIntervals lo hi top).map fun g => (rem g.1 g.2).tree.potential).sum ≤
        T.tree.potential := by
  suffices hgen : ∀ (k : ℕ) (T : SizedTree α) (S : Finset α) (lo hi : Option α),
      S.card ≤ k →
      Is234 T.height T.tree → Ordered T.tree.toBT → S ⊆ elements T.tree.toBT →
      (∀ y ∈ elements T.tree.toBT, InOpenInterval lo hi y) →
      ∃ (top : BinaryTree α) (rem : Option α → Option α → SizedTree α) (U : Finset α),
        Ordered top ∧ elements top = S ∧ S ⊆ U ∧
        (∀ g ∈ leafIntervals lo hi top,
          Is234 (rem g.1 g.2).height (rem g.1 g.2).tree ∧
          Ordered (rem g.1 g.2).tree.toBT ∧
          ∀ y, y ∈ elements (rem g.1 g.2).tree.toBT ↔
            y ∈ elements T.tree.toBT ∧ InOpenInterval g.1 g.2 y) ∧
        BSTReconfig T.tree.toFingerBT
          (plugGaps (fun a b => (rem a b).tree.toFingerBT) lo hi top) U ∧
        U.card + ((leafIntervals lo hi top).map fun g => (rem g.1 g.2).tree.potential).sum ≤
          T.tree.potential by
    exact hgen S.card T S lo hi le_rfl hT hord hsub hbounds
  intro k
  induction k with
  | zero =>
    intro T S lo hi hk hT hord _ hbounds
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hS
    refine ⟨.nil, fun _ _ => T, ∅, trivial, rfl, Finset.empty_subset _, ?_,
      bstReconfig_empty (ordered_and_elements_toFingerBT hT hord).1, by simp⟩
    intro g hg
    simp only [leafIntervals_nil, List.mem_singleton] at hg; subst hg
    exact ⟨hT, hord, fun y => ⟨fun hy => ⟨hy, hbounds y hy⟩, And.left⟩⟩
  | succ k ih =>
    intro T S lo hi hk hT hord hsub hbounds
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
    · refine ⟨.nil, fun _ _ => T, ∅, trivial, rfl, Finset.empty_subset _, ?_,
        bstReconfig_empty (ordered_and_elements_toFingerBT hT hord).1, by simp⟩
      intro g hg
      simp only [leafIntervals_nil, List.mem_singleton] at hg; subst hg
      exact ⟨hT, hord, fun y => ⟨fun hy => ⟨hy, hbounds y hy⟩, And.left⟩⟩
    · have hxT : x ∈ elements T.tree.toBT := hsub hxS
      obtain ⟨tL, tR, U0, htL234, htR234, hxU0, hrec0, hpot0⟩ :=
        fingerSplit_spec T x hT hord hxT
      have htL_ord : Ordered tL.tree.toBT :=
        ordered_toBT_of_toFingerBT htL234 hrec0.ordered_dst.1
      have htR_ord : Ordered tR.tree.toBT :=
        ordered_toBT_of_toFingerBT htR234 hrec0.ordered_dst.2.1
      have helF := elements_split_of_reconfig hrec0
      have helT := (ordered_and_elements_toFingerBT hT hord).2
      have helL : elements tL.tree.toBT = (elements T.tree.toBT).filter (· < x) := by
        rw [← (ordered_and_elements_toFingerBT htL234 htL_ord).2, helF.1, helT]
      have helR : elements tR.tree.toBT = (elements T.tree.toBT).filter (x < ·) := by
        rw [← (ordered_and_elements_toFingerBT htR234 htR_ord).2, helF.2, helT]
      let SL := S.filter (· < x)
      let SR := S.filter (x < ·)
      have hSL_lt : SL.card ≤ k := by
        have hss : SL ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ S, fun heq => by
            have := heq ▸ hxS; simp [SL] at this⟩
        have := Finset.card_lt_card hss; omega
      have hSR_lt : SR.card ≤ k := by
        have hss : SR ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ S, fun heq => by
            have := heq ▸ hxS; simp [SR] at this⟩
        have := Finset.card_lt_card hss; omega
      have hSL_sub : SL ⊆ elements tL.tree.toBT := by
        rw [helL]; exact Finset.filter_subset_filter _ hsub
      have hSR_sub : SR ⊆ elements tR.tree.toBT := by
        rw [helR]; exact Finset.filter_subset_filter _ hsub
      have hboundsL : ∀ y ∈ elements tL.tree.toBT, InOpenInterval lo (some x) y := by
        intro y hy
        rw [helL, Finset.mem_filter] at hy
        exact ⟨(hbounds y hy.1).1, fun v hv => by cases hv; exact hy.2⟩
      have hboundsR : ∀ y ∈ elements tR.tree.toBT, InOpenInterval (some x) hi y := by
        intro y hy
        rw [helR, Finset.mem_filter] at hy
        exact ⟨fun u hu => by cases hu; exact hy.2, (hbounds y hy.1).2⟩
      obtain ⟨topL, remL, UL, htopL_ord, hel_topL, hSL_UL, hremL, hrecL, hpotL⟩ :=
        ih tL SL lo (some x) hSL_lt htL234 htL_ord hSL_sub hboundsL
      obtain ⟨topR, remR, UR, htopR_ord, hel_topR, hSR_UR, hremR, hrecR, hpotR⟩ :=
        ih tR SR (some x) hi hSR_lt htR234 htR_ord hSR_sub hboundsR
      let top := BinaryTree.node x topL topR
      let rem : Option α → Option α → SizedTree α := fun a b =>
        if match b with | some v => decide (v ≤ x) | none => false then remL a b else remR a b
      have htopL_lt : ∀ y ∈ elements topL, y < x := by
        intro y hy; rw [hel_topL] at hy; exact (Finset.mem_filter.mp hy).2
      have htopR_gt : ∀ y ∈ elements topR, x < y := by
        intro y hy; rw [hel_topR] at hy; exact (Finset.mem_filter.mp hy).2
      have hrem_on_L : ∀ g ∈ leafIntervals lo (some x) topL, rem g.1 g.2 = remL g.1 g.2 := by
        intro g hg
        obtain ⟨v, hv, hvx⟩ := leafIntervals_hi_le_of_ordered htopL_ord htopL_lt g hg
        simp [rem, hv, hvx]
      have hrem_on_R : ∀ g ∈ leafIntervals (some x) hi topR, rem g.1 g.2 = remR g.1 g.2 := by
        intro g hg
        have hhi_x : ∀ v, hi = some v → x < v := (hbounds x hxT).2
        obtain ⟨_, hgv⟩ := leafIntervals_lo_ge htopR_gt ⟨x, rfl, le_rfl⟩ hhi_x g hg
        rcases hgb : g.2 with _ | v
        · simp [rem]
        · have hxv : x < v := hgv v hgb
          have hnot : ¬ (v ≤ x) := not_le.mpr hxv
          simp [rem, hnot]
      have hplugL_eq : plugGaps (fun a b => (rem a b).tree.toFingerBT) lo (some x) topL =
          plugGaps (fun a b => (remL a b).tree.toFingerBT) lo (some x) topL :=
        plugGaps_congr (fun g hg => by rw [hrem_on_L g hg])
      have hplugR_eq : plugGaps (fun a b => (rem a b).tree.toFingerBT) (some x) hi topR =
          plugGaps (fun a b => (remR a b).tree.toFingerBT) (some x) hi topR :=
        plugGaps_congr (fun g hg => by rw [hrem_on_R g hg])
      have hrec_node := BSTReconfig.node hrecL hrecR hrec0.ordered_dst.2.2.1 hrec0.ordered_dst.2.2.2
      have hrec_all : BSTReconfig T.tree.toFingerBT
          (plugGaps (fun a b => (rem a b).tree.toFingerBT) lo hi top)
          (U0 ∪ insert x (UL ∪ UR)) := by
        have h1 := hrec0.trans hrec_node
        simpa only [top, plugGaps_nil, plugGaps_node, hplugL_eq, hplugR_eq] using h1
      have hunion_eq : U0 ∪ insert x (UL ∪ UR) = U0 ∪ (UL ∪ UR) := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h | h)
          · exact Or.inl h
          · exact Or.inl hxU0
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      have hUcard : (U0 ∪ insert x (UL ∪ UR)).card ≤ U0.card + UL.card + UR.card := by
        rw [hunion_eq]
        have h1 := Finset.card_union_le U0 (UL ∪ UR)
        have h2 := Finset.card_union_le UL UR
        omega
      refine ⟨top, rem, U0 ∪ insert x (UL ∪ UR),
        ⟨htopL_ord, htopR_ord, htopL_lt, htopR_gt⟩, ?_, ?_, ?_, hrec_all, ?_⟩
      · ext y
        simp only [top, mem_elements_node, hel_topL, hel_topR, SL, SR, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hy, _⟩ | ⟨hy, _⟩)
          · exact hxS
          · exact hy
          · exact hy
        · intro hy
          rcases lt_trichotomy y x with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hy, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hy, hgt⟩)
      · intro y hy
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hSL_UL (Finset.mem_filter.mpr ⟨hy,
              hlt⟩))))
        · exact Finset.mem_union_left _ hxU0
        · exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hSR_UR (Finset.mem_filter.mpr ⟨hy,
              hgt⟩))))
      · intro g hg
        simp only [top, leafIntervals_node, List.mem_append] at hg
        rcases hg with hgL | hgR
        · rw [hrem_on_L g hgL]
          obtain ⟨h1, h2, h3⟩ := hremL g hgL
          refine ⟨h1, h2, fun y => ?_⟩
          rw [h3 y, helL, Finset.mem_filter]
          obtain ⟨v, hv, hvx⟩ := leafIntervals_hi_le_of_ordered htopL_ord htopL_lt g hgL
          exact ⟨fun ⟨⟨hyT, _⟩, hyI⟩ => ⟨hyT, hyI⟩,
            fun ⟨hyT, hyI⟩ => ⟨⟨hyT, lt_of_lt_of_le (hyI.2 v hv) hvx⟩, hyI⟩⟩
        · rw [hrem_on_R g hgR]
          obtain ⟨h1, h2, h3⟩ := hremR g hgR
          refine ⟨h1, h2, fun y => ?_⟩
          rw [h3 y, helR, Finset.mem_filter]
          have hhi_x : ∀ v, hi = some v → x < v := (hbounds x hxT).2
          obtain ⟨⟨u, hu, hxu⟩, _⟩ := leafIntervals_lo_ge htopR_gt ⟨x, rfl, le_rfl⟩ hhi_x g hgR
          exact ⟨fun ⟨⟨hyT, _⟩, hyI⟩ => ⟨hyT, hyI⟩,
            fun ⟨hyT, hyI⟩ => ⟨⟨hyT, lt_of_le_of_lt hxu (hyI.1 u hu)⟩, hyI⟩⟩
      · have hsumL :
            ((leafIntervals lo (some x) topL).map fun g => (rem g.1 g.2).tree.potential).sum =
            ((leafIntervals lo (some x) topL).map fun g => (remL g.1 g.2).tree.potential).sum := by
          congr 1; exact List.map_congr_left fun g hg => by rw [hrem_on_L g hg]
        have hsumR :
            ((leafIntervals (some x) hi topR).map fun g => (rem g.1 g.2).tree.potential).sum =
            ((leafIntervals (some x) hi topR).map fun g => (remR g.1 g.2).tree.potential).sum := by
          congr 1; exact List.map_congr_left fun g hg => by rw [hrem_on_R g hg]
        simp only [top, leafIntervals_node, List.map_append, List.sum_append,
          hsumL, hsumR]
        omega

end BatchSplit

end Tree234

end Papers.arxiv_2407_03666
