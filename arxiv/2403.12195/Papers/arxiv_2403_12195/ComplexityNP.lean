module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v2),
   https://arxiv.org/abs/2403.12195v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.ThreePartition
public import Papers.arxiv_2403_12195.Defs

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP Membership and Polynomial-Time Reduction for Solitaire PackIt! (`arXiv:2403.12195v2`)

Formalizes Section 6 (`complexity.tex:1-252`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): unconditional $\mathrm{NP}$ membership
(`solitairePackItLanguage_inNP`, via `cappedTurn` and fixed-slice certificate verification), plus
the reduction `packItReduction` from `RestrictedThreePartition.IsFourRestricted`, its bounds
`packItGadget_bounds`, and `computableInPolyTime_packItReduction`.

## Source correspondence

- `complexity.tex` (lines 1--16): `SolitairePackIt!` in
  $\mathrm{NP}$.
- `complexity.tex` (lines 30--248): $E$, $S(\alpha)$, $D(\alpha)$
  gadgets, grid $G_{\mathcal{A}}$, padding bounds, and polynomial-time construction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid Computability

/-! ### Local Polynomial-Time Combinator Helpers -/

section PolyHelpers
private abbrev CIP {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop := ComputableInPolyTime ea eb f
private abbrev lbId : List Bool → List Bool := id
private abbrev U := unaryUnit
private abbrev B := encodeBool
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] : CIP (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CIP (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CIP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma plift [Finite αΓ] {γ γΓ : Type} {ec : γ → List γΓ} {f : α → γ}
    (hf : CIP ea ec f) : CIP (encodeProdList ea U) ec (fun p ↦ f p.1) := pfst.comp hf
private lemma padd {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea B (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea B (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea B (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : CIP ea id f) (hg : CIP ea id g) :
    CIP ea lbId (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CIP ea id f) (hg : CIP ea U g) :
    CIP ea B (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pmin {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by simp [min_def]
end PolyHelpers

/-! ### Section 1: Binary Turn Decoding and Unconditional `InNP` Membership -/

private lemma sum_bits_pow_eq (t : ℕ) :
    ∑ j ∈ Finset.range (encodeBinaryNat t).length,
      (if (encodeBinaryNat t).getD j false then 2 ^ j else 0) = t := by
  induction t using Nat.strong_induction_on with | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0; · simp
    have hcons : encodeBinaryNat t = decide (t % 2 = 1) :: encodeBinaryNat (t / 2) := by
      rw [encodeBinaryNat_def, encodeBinaryNat_def]
      rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
      · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
        rfl
      · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
        rfl
    rw [hcons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
    rw [show ∑ j ∈ Finset.range (encodeBinaryNat (t / 2)).length,
          (if (encodeBinaryNat (t / 2)).getD j false then 2 * 2 ^ j else 0) =
          2 * ∑ j ∈ Finset.range (encodeBinaryNat (t / 2)).length,
            (if (encodeBinaryNat (t / 2)).getD j false then 2 ^ j else 0) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
      ih (t / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ht0) (by decide))]
    by_cases hmod : t % 2 = 1 <;> simp [hmod] <;> omega

/-- Turn number capped at `n * n + 1` so polynomial-time decoding from binary can maintain unary
counters bounded by `n^2 + 1`. -/
def cappedTurn (n t : ℕ) : ℕ := min t (n * n + 1)
lemma cappedTurn_def (n t : ℕ) : cappedTurn n t = min t (n * n + 1) := rfl

private def cappedPow (n j : ℕ) : ℕ := min (2 ^ j) (n * n + 1)
private def cappedPrefix (n t j : ℕ) : ℕ :=
  min (∑ i ∈ Finset.range j, if (encodeBinaryNat t).getD i false then 2 ^ i else 0) (n * n + 1)
private lemma min_add_min_eq_min (a b M : ℕ) : min (min a M + min b M) M = min (a + b) M := by
  simp only [min_def]; split_ifs <;> omega
private lemma getD_append_add (A B : List Bool) (j : ℕ) :
    (A ++ B).getD (A.length + j) false = B.getD j false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
private lemma hEncSol : CIP encodeSolitairePackIt lbId encodeSolitairePackIt :=
  (computableInPolyTime_id lbId).reencode fun _ ↦ rfl
private lemma hSolN : CIP encodeSolitairePackIt unaryUnit (fun x ↦ x.n) :=
  ((hEncSol.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun x ↦ by
    rw [Function.comp_apply, encodeSolitairePackIt_def, List.append_assoc,
      nthUnaryToken_encodeUnaryNat_append]

private lemma hSolCappedTurn :
    CIP encodeSolitairePackIt unaryUnit (fun x ↦ cappedTurn x.n x.turn) := by
  let off (x : SolitairePackItInstance) : ℕ := x.n + 1 + x.n * x.n
  let step : (SolitairePackItInstance × ℕ) × List Bool → List Bool := fun q ↦
    let M := q.1.1.n * q.1.1.n + 1; let acc := nthUnaryToken q.2 0; let pow := nthUnaryToken q.2 1
    let acc' := if (encodeSolitairePackIt q.1.1).getD (off q.1.1 + q.1.2) false
      then min (acc + pow) M else acc
    encodeUnaryNat acc' ++ encodeUnaryNat (min (pow + pow) M)
  have hoff := padd (padd hSolN (pconst 1)) (pmul hSolN hSolN)
  have hlenBin := psub (hEncSol.comp (computableInPolyTime_length lbId)) hoff
  let encS := encodeProdList (encodeProdList encodeSolitairePackIt unaryUnit) lbId
  have hx : CIP encS encodeSolitairePackIt (fun q ↦ q.1.1) := pfst.comp pfst
  have hs : CIP encS lbId (fun q ↦ q.2) := psnd
  have hM := padd (pmul (hx.comp hSolN) (hx.comp hSolN)) (pconst 1)
  have hacc := (hs.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken
  have hpow := (hs.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryToken
  have hstep : CIP encS lbId step := papp
    ((ComputableInPolyTime.ite (pgetD (hx.comp hEncSol) (padd (hx.comp hoff) (pfst.comp psnd)))
      (pmin (padd hacc hpow) hM) hacc).comp computableInPolyTime_encodeUnaryNat)
    ((pmin (padd hpow hpow) hM).comp computableInPolyTime_encodeUnaryNat)
  have hinv : ∀ x j, iterUnary step (fun _ ↦ encodeUnaryNat 0 ++ encodeUnaryNat 1) x j =
      encodeUnaryNat (cappedPrefix x.n x.turn j) ++ encodeUnaryNat (cappedPow x.n j) := by
    intro x j; induction j with | zero => simp [cappedPrefix, cappedPow] | succ j ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      have h1 : nthUnaryToken (encodeUnaryNat (cappedPrefix x.n x.turn j) ++
          encodeUnaryNat (cappedPow x.n j)) 1 = cappedPow x.n j := by
        rw [nthUnaryToken_encodeUnaryNat_append]
        simpa using nthUnaryToken_encodeUnaryNat_append (cappedPow x.n j) [] 0
      have hbit : (encodeSolitairePackIt x).getD (off x + j) false =
          (encodeBinaryNat x.turn).getD j false := by
        rw [encodeSolitairePackIt_def, ← show (encodeUnaryNat x.n ++ flattenGrid x.grid).length =
          off x by simp [off, length_flattenGrid], getD_append_add]
      rw [nthUnaryToken_encodeUnaryNat_append, h1, hbit, List.getD_eq_getElem?_getD]; congr 1
      · congr 1; simp only [cappedPrefix, cappedPow, Finset.sum_range_succ]
        cases hb : (encodeBinaryNat x.turn)[j]?.getD false <;> simp [hb, min_add_min_eq_min]
      · simp only [cappedPow, pow_succ', two_mul, min_add_min_eq_min]
  have hiter := hlenBin.iterate_unary (pconst (encodeUnaryNat 0 ++ encodeUnaryNat 1)) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun x j _ ↦ by
      rw [hinv, List.length_append, length_encodeUnaryNat, length_encodeUnaryNat]
      have hp1 : cappedPrefix x.n x.turn j ≤ x.n * x.n + 1 := min_le_right _ _
      have hp2 : cappedPow x.n j ≤ x.n * x.n + 1 := min_le_right _ _
      have hl : x.n * x.n ≤ (encodeSolitairePackIt x).length := by simp; omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  refine ((hiter.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; rw [hinv, nthUnaryToken_encodeUnaryNat_append]
  dsimp only; rw [show (encodeSolitairePackIt x).length - (x.n + 1 + x.n * x.n) =
      (encodeBinaryNat x.turn).length by simp only [length_encodeSolitairePackIt]; omega,
    cappedPrefix, sum_bits_pow_eq, cappedTurn_def]

private lemma flattenGrid_range_aux (m N : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.range m).flatMap fun i ↦ (List.range N).map fun j ↦ f i j) =
      (List.range (m * N)).map fun idx ↦ f (idx / N) (idx % N) := by
  induction m with | zero => simp | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih, Nat.add_one_mul, List.range_add, List.map_append, List.map_map]
    congr 1; by_cases hN : N = 0; · subst hN; simp
    · refine List.map_congr_left fun j hj ↦ ?_
      have hjN := List.mem_range.mp hj; have hNp := Nat.pos_of_ne_zero hN
      dsimp only [Function.comp_apply]; rw [Nat.mul_comm m N, Nat.mul_add_div hNp,
        Nat.div_eq_of_lt hjN, Nat.add_zero, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hjN]
private lemma flattenGrid_eq_range_map {N : ℕ} (f : ℕ → ℕ → Bool) :
    flattenGrid (Matrix.of fun r c : Fin N ↦ f r.1 c.1) =
      (List.range (N * N)).map fun idx ↦ f (idx / N) (idx % N) := by
  change (List.finRange N).flatMap (fun r ↦ (List.finRange N).map fun c ↦ f r.1 c.1) = _
  rw [← flattenGrid_range_aux, ← show (List.finRange N).map Fin.val = List.range N
    from List.ext_getElem (by simp) fun i hi _ ↦ by simp, List.flatMap_map]
  exact List.flatMap_congr fun r _ ↦ by rw [List.map_map]; exact List.map_congr_left fun _ _ ↦ rfl
private lemma gridBoolAt_eq (x : SolitairePackItInstance) {r c : ℕ} (hr : r < x.n) (hc : c < x.n) :
    (encodeSolitairePackIt x).getD (x.n + 1 + r * x.n + c) false = x.grid ⟨r, hr⟩ ⟨c, hc⟩ := by
  let f : ℕ → ℕ → Bool := fun i j ↦
    if hi : i < x.n then if hj : j < x.n then x.grid ⟨i, hi⟩ ⟨j, hj⟩ else false else false
  have hG : x.grid = Matrix.of fun i j : Fin x.n ↦ f i.1 j.1 := by ext i j; simp [f]
  rw [encodeSolitairePackIt_def, List.append_assoc, show x.n + 1 + r * x.n + c =
      (encodeUnaryNat x.n).length + (r * x.n + c) by rw [length_encodeUnaryNat]; omega,
    getD_append_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_flattenGrid]; nlinarith)]
  conv_lhs => rw [hG]
  rw [flattenGrid_eq_range_map, List.getElem?_map, List.getElem?_range (by nlinarith),
    Option.map_some, Option.getD_some, Nat.mul_comm r x.n, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hc]
  simp [f, hr, hc]
private def slotVal (w : List Bool) (n i slot : ℕ) : ℕ :=
  ((List.range n).filter fun j ↦ w.getD (n * n + (4 * i + slot) * n + j) false).length
private lemma pslotVal {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn : α → ℕ} {fw : α → List Bool} {fi : α → ℕ} (slot : ℕ)
    (hfn : CIP ea unaryUnit fn) (hfw : CIP ea id fw) (hfi : CIP ea unaryUnit fi) :
    CIP ea unaryUnit (fun a ↦ slotVal (fw a) (fn a) (fi a) slot) :=
  hfn.count_lt (pgetD (pfst.comp hfw) (padd (padd (pmul (pfst.comp hfn) (pfst.comp hfn))
    (pmul (padd (pmul (pconst 4) (pfst.comp hfi)) (pconst slot)) (pfst.comp hfn))) psnd))
private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with | zero => simp [show k = 0 by omega] | succ n ih =>
    by_cases h : k ≤ n
    · simp [List.range_succ, List.filter_append, show ¬ n < k by omega, ih h]
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp [List.mem_range.mp hi], List.length_range]
private lemma card_filter_range_eq {n : ℕ} (q : ℕ → Bool) :
    ((List.range n).filter q).length =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ q i.1).card := by
  have h1 : ((List.range n).filter q).length =
      ((Finset.range n).filter fun i ↦ q i = true).card := by
    induction n with | zero => simp | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
        Finset.filter_insert]; by_cases hq : q n = true <;> simp [hq]
  rw [h1]; exact Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) fun ⟨i, hi⟩ hj ↦
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, (Finset.mem_filter.mp hj).2⟩, rfl⟩
private def unaryFixed (len val : ℕ) : List Bool := (List.range len).map fun j ↦ decide (j < val)
private lemma getD_unaryFixed (len val j : ℕ) (hj : j < len) :
    (unaryFixed len val).getD j false = decide (j < val) := by
  rw [unaryFixed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; simp
private lemma getD_flatMap_const_block {α : Type*} (L : List α) (f : α → List Bool) (m : ℕ)
    (hf : ∀ a ∈ L, (f a).length = m) (i j : ℕ) (hi : i < L.length) (hj : j < m) :
    (L.flatMap f).getD (i * m + j) false = (f (L[i]'hi)).getD j false := by
  induction L generalizing i with | nil => simp at hi | cons a as ih => cases i with
    | zero => simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hf a (List.mem_cons_self ..)]; exact hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * m + j = (f a).length + (i' * m + j) by
        rw [hf a (List.mem_cons_self ..)]; ring, getD_append_add]
      exact ih (fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)) i' (by simpa using hi)
private lemma exists_nat_coords_of_mem_gridBox {n : ℕ} {p : Fin 2 → ℤ}
    (hp : p ∈ gridBoxFinset n n) : ∃ r c : ℕ, r < n ∧ c < n ∧ p = ![(r : ℤ), (c : ℤ)] := by
  rw [mem_gridBoxFinset_iff] at hp
  exact ⟨(p 0).toNat, (p 1).toNat, by omega, by omega, by ext i; fin_cases i <;> simp <;> omega⟩
private def inSlotRectBool (w : List Bool) (n i r c : ℕ) : Bool :=
  (decide (slotVal w n i 0 ≤ r) && decide (r < slotVal w n i 0 + slotVal w n i 2)) &&
    (decide (slotVal w n i 1 ≤ c) && decide (c < slotVal w n i 1 + slotVal w n i 3))
private lemma inSlotRectBool_eq_true (w : List Bool) (n i r c : ℕ) :
    inSlotRectBool w n i r c = true ↔ slotVal w n i 0 ≤ r ∧ r < slotVal w n i 0 + slotVal w n i 2 ∧
      slotVal w n i 1 ≤ c ∧ c < slotVal w n i 1 + slotVal w n i 3 := by
  simp only [inSlotRectBool, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
private lemma inSlotRectBool_mkGridRect {w : List Bool} {n i r c : ℕ}
    (hw : 1 ≤ slotVal w n i 2) (hh : 1 ≤ slotVal w n i 3) :
    inSlotRectBool w n i r c = true ↔ (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ (mkGridRect
      (slotVal w n i 0) (slotVal w n i 1) (slotVal w n i 2) (slotVal w n i 3) hw hh).toFinset := by
  rw [inSlotRectBool_eq_true, GenIntRect.mem_toFinset, Fin.forall_fin_two]
  simp only [mkGridRect_lower_zero, mkGridRect_lower_one, mkGridRect_upper_zero,
    mkGridRect_upper_one, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
private def packItWitness (n k : ℕ) (vals : ℕ → ℕ → ℕ) : List Bool :=
  unaryFixed (n * n) k ++
    (List.range k).flatMap fun i ↦ (List.range 4).flatMap fun s ↦ unaryFixed n (vals i s)
private lemma packItWitness_spec (n k : ℕ) (vals : ℕ → ℕ → ℕ) (hk : k ≤ n * n)
    (hvals : ∀ i < k, ∀ s < 4, vals i s ≤ n) :
    let w := packItWitness n k vals
    w.length = n * n + 4 * k * n ∧
    ((List.range (n * n)).filter fun j ↦ w.getD j false).length = k ∧
    (∀ i < k, ∀ s < 4, slotVal w n i s = vals i s) := by
  intro w; let blk (i : ℕ) := (List.range 4).flatMap fun s ↦ unaryFixed n (vals i s)
  have huf (m v : ℕ) : (unaryFixed m v).length = m := by simp [unaryFixed]
  have hblk (i : ℕ) : (blk i).length = 4 * n := by simp [blk, List.length_flatMap, huf]; ring
  have hlen : w.length = n * n + 4 * k * n := by
    dsimp only [w]; rw [packItWitness, List.length_append, huf, List.length_flatMap]
    change n * n + ((List.range k).map fun i ↦ (blk i).length).sum = n * n + 4 * k * n
    simp [hblk, List.map_const']; ring
  refine ⟨hlen, ?_, fun i hi s hs ↦ ?_⟩
  · rw [List.filter_congr (q := fun j ↦ decide (j < k)) fun j hj ↦ by
      have hjn := List.mem_range.mp hj; dsimp only [w]
      rw [packItWitness, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [huf, hjn])]
      exact getD_unaryFixed (n * n) k j hjn]; exact count_range_lt_eq (n * n) k hk
  · rw [slotVal, List.filter_congr (q := fun j ↦ decide (j < vals i s)) fun j hj ↦ ?_,
      count_range_lt_eq n _ (hvals i hi s hs)]
    have hjn := List.mem_range.mp hj; have hjm : s * n + j < 4 * n := by nlinarith
    dsimp only [w]; rw [packItWitness, show n * n + (4 * i + s) * n + j =
      (unaryFixed (n * n) k).length + (i * (4 * n) + (s * n + j)) by rw [huf]; ring]
    rw [getD_append_add]
    change ((List.range k).flatMap blk).getD (i * (4 * n) + (s * n + j)) false = _
    rw [getD_flatMap_const_block (List.range k) blk (4 * n) (fun b _ ↦ hblk b) i (s * n + j)
      (by simpa using hi) hjm, List.getElem_range]
    dsimp only [blk]; rw [getD_flatMap_const_block (List.range 4) (fun t ↦ unaryFixed n (vals i t))
      n (fun _ _ ↦ huf _ _) s j (by simpa using hs) hjn, List.getElem_range]
    exact getD_unaryFixed n _ j hjn
private lemma hdrc_eq_card {x : SolitairePackItInstance} {w : List Bool} {r c : ℕ}
    (hr : r < x.n) (hc : c < x.n)
    (hdrc : (if (encodeSolitairePackIt x).getD (x.n + 1 + r * x.n + c) false = true then 1 else 0) +
      ((List.range ((List.range (x.n * x.n)).filter fun j ↦ w.getD j false).length).filter
        fun i ↦ inSlotRectBool w x.n i r c).length = 1) :
    (if x.grid ⟨r, hr⟩ ⟨c, hc⟩ = true then 1 else 0) +
      ((Finset.univ : Finset (Fin ((List.range (x.n * x.n)).filter
        fun j ↦ w.getD j false).length)).filter
          fun i ↦ inSlotRectBool w x.n i.1 r c = true).card = 1 := by
  simp only [gridBoolAt_eq x hr hc] at hdrc; rwa [card_filter_range_eq] at hdrc

/-- `solitairePackItLanguage` belongs to `InNP encodeSolitairePackIt` (unconditionally). -/
theorem solitairePackItLanguage_inNP : InNP encodeSolitairePackIt solitairePackItLanguage := by
  let enc := encodeProdList encodeSolitairePackIt lbId
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let hx0 : CIP enc encodeSolitairePackIt Prod.fst := pfst; let hw0 : CIP enc lbId Prod.snd := psnd
  let hn0 := hx0.comp hSolN; let hturn0 := hx0.comp hSolCappedTurn
  let hk0 := (pmul hn0 hn0).count_lt (pgetD (plift hw0) psnd)
  let hx1 := plift hx0; let hw1 := plift hw0; let hi1 := psnd (ea := enc) (eb := unaryUnit)
  let hn1 := hx1.comp hSolN; let hturn1 := hx1.comp hSolCappedTurn
  let hxi1 := pslotVal 0 hn1 hw1 hi1; let hyi1 := pslotVal 1 hn1 hw1 hi1
  let hwi1 := pslotVal 2 hn1 hw1 hi1; let hhi1 := pslotVal 3 hn1 hw1 hi1
  have ha := ple (pconst 1) hturn0; have hb := (peq hk0 (pconst 0)).or (ple hturn0 (pmul hn0 hn0))
  have hc := hk0.forall_lt (((((ple (pconst 1) hwi1).and (ple (pconst 1) hhi1)).and
    (ple (padd hxi1 hwi1) hn1)).and (ple (padd hyi1 hhi1) hn1)).and
    ((peq (pmul hwi1 hhi1) (padd hturn1 hi1)).or
      (peq (pmul hwi1 hhi1) (padd (padd hturn1 hi1) (pconst 1)))))
  let hx2 := plift hx1; let hw2 := plift hw1; let hr2 := plift hi1
  let hc2 : CIP enc2 unaryUnit _ := psnd (ea := enc1); let hn2 := hx2.comp hSolN
  let hgridVal : CIP enc2 unaryUnit _ := ComputableInPolyTime.ite
    (pgetD (hx2.comp hEncSol) (padd (padd (padd hn2 (pconst 1)) (pmul hr2 hn2)) hc2))
    (pconst 1) (pconst 0)
  let hx3 := plift hx2; let hw3 := plift hw2; let hr3 := plift hr2; let hc3 := plift hc2
  let hn3 := hx3.comp hSolN; let hi3 := psnd (ea := enc2) (eb := unaryUnit)
  let hxi3 := pslotVal 0 hn3 hw3 hi3; let hyi3 := pslotVal 1 hn3 hw3 hi3
  let hwi3 := pslotVal 2 hn3 hw3 hi3; let hhi3 := pslotVal 3 hn3 hw3 hi3
  have hd := hn0.forall_lt ((plift hn0).forall_lt (peq (padd hgridVal ((plift (plift hk0)).count_lt
    (((ple hxi3 hr3).and (plt hr3 (padd hxi3 hwi3))).and
      ((ple hyi3 hc3).and (plt hc3 (padd hyi3 hhi3)))))) (pconst 1)))
  let q : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ 3 + Polynomial.X ^ 2
  refine inNP_iff.mpr ⟨q, _, ((ha.and hb).and hc).and hd, fun x ↦ ?_⟩
  simp only [mem_solitairePackItLanguage_iff, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨hturn, moves, hval, hcov⟩
    have hk_le : moves.length ≤ x.n * x.n := by
      have hcard := card_usedAfter_of_valid hval; rw [hcov, card_gridBoxFinset] at hcard
      have hs : moves.length ≤ ∑ i : Fin moves.length, (moves[i.1]).toFinset.card :=
        calc moves.length = ∑ _i : Fin moves.length, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (moves[i.1]).nonempty_toFinset
      omega
    have hturn_le : moves.length = 0 ∨ x.turn ≤ x.n * x.n := by
      by_cases hk0' : moves.length = 0; · exact Or.inl hk0'
      · right; have h0 := hval 0 (Nat.pos_of_ne_zero hk0')
        have hc0 : (moves[0]'(Nat.pos_of_ne_zero hk0')).toFinset.card ≤ x.n * x.n := by
          simpa [card_gridBoxFinset] using Finset.card_le_card (rectFits_iff.mp h0.2.1)
        rcases h0.2.2.1 with h | h <;> omega
    let vals (i s : ℕ) : ℕ := if hi : i < moves.length then
      if s = 0 then ((moves[i]'hi).lower 0).toNat else if s = 1 then ((moves[i]'hi).lower 1).toNat
      else if s = 2 then (moves[i]'hi).sideCard 0 else (moves[i]'hi).sideCard 1 else 0
    have hbd (i : ℕ) (hi : i < moves.length) :
        1 ≤ vals i 2 ∧ 1 ≤ vals i 3 ∧ vals i 0 + vals i 2 ≤ x.n ∧ vals i 1 + vals i 3 ≤ x.n ∧
          (vals i 2 * vals i 3 = x.turn + i ∨ vals i 2 * vals i 3 = x.turn + i + 1) := by
      have hvi := hval i hi; have hfit := rectFits_iff_bounds.mp hvi.2.1
      have hle0 := (moves[i]'hi).le 0; have hle1 := (moves[i]'hi).le 1
      have hs0 := (moves[i]'hi).natCast_sideCard 0; have hs1 := (moves[i]'hi).natCast_sideCard 1
      have hcard : (moves[i]'hi).toFinset.card = vals i 2 * vals i 3 := by
        rw [GenIntRect.card_toFinset, Fin.prod_univ_two]; simp [vals, hi]
      refine ⟨?_, ?_, ?_, ?_, by rw [← hcard]; exact hvi.2.2.1⟩ <;> simp [vals, hi] <;> omega
    obtain ⟨hw_len', hk_eq, hslot_eq⟩ := packItWitness_spec x.n moves.length vals hk_le
      fun i hi s hs ↦ by
        have := hbd i hi; rcases s with _ | _ | _ | _ | _ <;> simp [vals, hi] at this ⊢ <;> omega
    have hw_len :
        (packItWitness x.n moves.length vals).length ≤ q.eval (encodeSolitairePackIt x).length := by
      let L := (encodeSolitairePackIt x).length; have hnx : x.n ≤ L := by simp [L]; omega
      have hn2 : x.n * x.n ≤ L ^ 2 := by nlinarith
      have hkn : 4 * moves.length * x.n ≤ 4 * (x.n * x.n) * x.n := by nlinarith
      have hn3 : 4 * moves.length * x.n ≤ 4 * (L + 1) ^ 3 := by nlinarith
      rw [hw_len']; change _ ≤ q.eval L; simp only [q, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; omega
    refine ⟨packItWitness x.n moves.length vals, hw_len, ⟨⟨⟨by simp [cappedTurn_def]; omega,
      hturn_le.elim (fun h ↦ Or.inl (hk_eq.trans h)) fun _ ↦ Or.inr (by
        simp [cappedTurn_def]; omega)⟩, fun i hi ↦ ?_⟩, fun r hr c hc ↦ ?_⟩⟩
    · rw [hk_eq] at hi; have hb := hbd i hi
      rw [hslot_eq i hi 0 (by decide), hslot_eq i hi 1 (by decide),
        hslot_eq i hi 2 (by decide), hslot_eq i hi 3 (by decide)]
      have hcap : cappedTurn x.n x.turn = x.turn := hturn_le.elim (fun h ↦ absurd hi (by omega))
        fun _ ↦ by simp [cappedTurn_def]; omega
      rw [hcap]; exact ⟨⟨⟨⟨hb.1, hb.2.1⟩, hb.2.2.1⟩, hb.2.2.2.1⟩, hb.2.2.2.2⟩
    · have hp_mem : (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ usedAfter x.grid moves := by
        simp [hcov, hr, hc]
      have hfeq : ((Finset.univ : Finset (Fin moves.length)).filter fun i ↦
          inSlotRectBool (packItWitness x.n moves.length vals) x.n i.1 r c = true) =
          (Finset.univ : Finset (Fin moves.length)).filter fun i ↦
            (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ (moves[i.1]'i.2).toFinset := Finset.ext fun i ↦ by
        have hfit := rectFits_iff_bounds.mp (hval i.1 i.2).2.1
        have hs0 := (moves[i.1]'i.2).natCast_sideCard 0
        have hs1 := (moves[i.1]'i.2).natCast_sideCard 1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [inSlotRectBool_eq_true, hslot_eq i.1 i.2 0 (by decide), hslot_eq i.1 i.2 1 (by decide),
          hslot_eq i.1 i.2 2 (by decide), hslot_eq i.1 i.2 3 (by decide),
          GenIntRect.mem_toFinset, Fin.forall_fin_two]; simp [vals, i.2]; omega
      simp only [gridBoolAt_eq x hr hc]; rw [hk_eq, card_filter_range_eq]
      change (if x.grid ⟨r, hr⟩ ⟨c, hc⟩ = true then 1 else 0) +
        ((Finset.univ : Finset (Fin moves.length)).filter fun i ↦
          inSlotRectBool (packItWitness x.n moves.length vals) x.n i.1 r c = true).card = 1
      rw [hfeq]
      have hdg : ∀ i : Fin moves.length, x.grid ⟨r, hr⟩ ⟨c, hc⟩ = true →
          (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ (moves[i.1]'i.2).toFinset → False := fun i hg hpR ↦
        Finset.disjoint_left.mp (hval i.1 i.2).2.2.2 hpR ((mem_usedAfter_iff _ _ _).mpr
          (Or.inl ((mem_matrixUsedCells_iff x.grid ⟨r, hr⟩ ⟨c, hc⟩).mpr hg)))
      have hdl : ∀ a b : Fin moves.length, a.1 < b.1 →
          (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ (moves[a.1]'a.2).toFinset →
          (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ (moves[b.1]'b.2).toFinset → False :=
        fun a b hab hpa hpb ↦ Finset.disjoint_left.mp (hval b.1 b.2).2.2.2 hpb
          ((mem_usedAfter_iff _ _ _).mpr (Or.inr ⟨moves[a.1]'a.2, by
            rw [show moves[a.1]'a.2 = (moves.take b.1)[a.1]'(by rw [List.length_take]; omega) by
              simp [List.getElem_take]]; exact List.getElem_mem _, hpa⟩))
      rcases (mem_usedAfter_iff _ _ _).mp hp_mem with hgm | ⟨R, hRm, hpR⟩
      · have hgt := (mem_matrixUsedCells_iff x.grid ⟨r, hr⟩ ⟨c, hc⟩).mp hgm
        rw [hgt, Finset.filter_eq_empty_iff.mpr fun i _ ↦ hdg i hgt]; simp
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hRm
        have hgf := Bool.eq_false_iff.mpr fun h ↦ hdg ⟨i, hi⟩ h hpR
        rw [hgf, show ((Finset.univ : Finset (Fin moves.length)).filter fun j ↦
            (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ (moves[j.1]'j.2).toFinset) = {⟨i, hi⟩} from
          Finset.ext fun j ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hpj ↦ by_contra fun hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
              (fun h ↦ hdl j ⟨i, hi⟩ h hpj hpR) (fun h ↦ hdl ⟨i, hi⟩ j h hpR hpj), (· ▸ hpR)⟩]
        simp
  · rintro ⟨w, _, ⟨⟨⟨ha', hb'⟩, hc'⟩, hd'⟩⟩
    let k := ((List.range (x.n * x.n)).filter fun j ↦ w.getD j false).length
    have hturn_pos : 1 ≤ x.turn := by simp only [cappedTurn_def] at ha'; omega
    have hcap_eq : ∀ i, i < k → cappedTurn x.n x.turn = x.turn := fun i hi ↦
      hb'.elim (fun h ↦ absurd h (by omega)) fun h ↦ by simp only [cappedTurn_def] at h ⊢; omega
    let moves : List (GenIntRect 2) := (List.finRange k).map fun i ↦
      mkGridRect (slotVal w x.n i.1 0) (slotVal w x.n i.1 1)
        (max 1 (slotVal w x.n i.1 2)) (max 1 (slotVal w x.n i.1 3))
        (Nat.le_max_left 1 _) (Nat.le_max_left 1 _)
    have hmoves_len : moves.length = k := by simp [moves]
    have hmoves_get : ∀ i (hi : i < k), moves[i]'(by simpa [hmoves_len] using hi) =
        mkGridRect (slotVal w x.n i 0) (slotVal w x.n i 1) (slotVal w x.n i 2) (slotVal w x.n i 3)
          (hc' i hi).1.1.1.1 (hc' i hi).1.1.1.2 := fun i hi ↦ by
      have hbc := (hc' i hi).1.1.1; simp only [moves, List.getElem_map, List.getElem_finRange,
        Fin.cast_mk]; congr 1 <;> [exact max_eq_right hbc.1; exact max_eq_right hbc.2]
    have hval : IsValidSequenceFrom x.n x.n x.grid x.turn moves := by
      intro i hi; have hik : i < k := by simpa [hmoves_len] using hi
      have hci := hc' i hik; rw [hmoves_get i hik]
      refine ⟨by omega, (rectFits_mkGridRect_iff _ _).mpr ⟨hci.1.1.2, hci.1.2⟩,
        by rw [card_toFinset_mkGridRect, ← hcap_eq i hik]; exact hci.2, Finset.disjoint_left.mpr ?_⟩
      intro p hpR hpU
      obtain ⟨r, c, hr, hc, rfl⟩ := exists_nat_coords_of_mem_gridBox
        (rectFits_iff.mpr ((rectFits_mkGridRect_iff _ _).mpr ⟨hci.1.1.2, hci.1.2⟩) hpR)
      let S := (Finset.univ : Finset (Fin k)).filter fun j ↦ inSlotRectBool w x.n j.1 r c = true
      have hdrc : (if x.grid ⟨r, hr⟩ ⟨c, hc⟩ = true then 1 else 0) + S.card = 1 :=
        hdrc_eq_card hr hc (hd' r hr c hc)
      have hi_in : ⟨i, hik⟩ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inSlotRectBool_mkGridRect _ _).mpr hpR⟩
      rcases (mem_usedAfter_iff _ _ _).mp hpU with hgm | ⟨R, hRm, hpR'⟩
      · have hgt := (mem_matrixUsedCells_iff x.grid ⟨r, hr⟩ ⟨c, hc⟩).mp hgm
        have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨⟨i, hik⟩, hi_in⟩
        simp only [hgt, ↓reduceIte] at hdrc; omega
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hRm
        have hj_lt : j < i := by rw [List.length_take] at hj; omega
        have hjk : j < k := hj_lt.trans hik
        rw [show (moves.take i)[j]'hj = moves[j]'(by omega) from List.getElem_take,
          hmoves_get j hjk] at hpR'
        have hj_in : ⟨j, hjk⟩ ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inSlotRectBool_mkGridRect _ _).mpr hpR'⟩
        have h2 : 1 < S.card := Finset.one_lt_card.mpr ⟨⟨i, hik⟩, hi_in, ⟨j, hjk⟩, hj_in,
          fun heq ↦ by simp only [Fin.ext_iff] at heq; omega⟩
        split_ifs at hdrc <;> omega
    refine ⟨hturn_pos, moves, hval, Finset.Subset.antisymm (usedAfter_subset_gridBoxFinset _ _ fun
      R hR ↦ let ⟨i, hi, h⟩ := List.getElem_of_mem hR; h ▸ (hval i hi).2.1) fun p hp ↦ ?_⟩
    obtain ⟨r, c, hr, hc, rfl⟩ := exists_nat_coords_of_mem_gridBox hp
    have hdrc : (if x.grid ⟨r, hr⟩ ⟨c, hc⟩ = true then 1 else 0) +
        ((Finset.univ : Finset (Fin k)).filter fun j ↦
          inSlotRectBool w x.n j.1 r c = true).card = 1 := hdrc_eq_card hr hc (hd' r hr c hc)
    rw [mem_usedAfter_iff]
    by_cases hgt : x.grid ⟨r, hr⟩ ⟨c, hc⟩ = true
    · exact Or.inl ((mem_matrixUsedCells_iff x.grid ⟨r, hr⟩ ⟨c, hc⟩).mpr hgt)
    · right; have hgf := Bool.eq_false_iff.mpr hgt
      simp only [hgf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdrc
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset (Fin k)).filter
        fun j ↦ inSlotRectBool w x.n j.1 r c = true).card)
      refine ⟨moves[i.1]'(by rw [hmoves_len]; exact i.2), List.getElem_mem _, ?_⟩
      rw [hmoves_get i.1 i.2, ← inSlotRectBool_mkGridRect]; exact (Finset.mem_filter.mp hi).2

/-! ### Section 2: Gadgets, Reduction Grid $G_{\mathcal{A}}$, and Polytime Construction -/

/-- Entry `(r, c)` of the `(T + n) × (T + n)` reduction board $G_{\mathcal{A}}$ for list `xs`
with `T = targetSum xs` and `n = xs.length` (`true` = initially filled). -/
def gadgetCellBool (xs : List ℕ) (T n r c : ℕ) : Bool :=
  if T ≤ r then true else let g := c / 3; let k0 := n / 3
  if c % 3 ≠ 1 then true else if g < k0 then false else if g = k0 then decide (1 ≤ r)
  else let m := 2 * (g - k0 - 1) + 3
    if ¬ ∃ a ∈ xs, m < a then true
    else if m - 1 ∈ xs then decide (m + 1 ≤ r) else decide (r = m ∨ 2 * m + 1 ≤ r)
lemma gadgetCellBool_def (xs : List ℕ) (T n r c : ℕ) :
    gadgetCellBool xs T n r c =
      if T ≤ r then true else let g := c / 3; let k0 := n / 3
      if c % 3 ≠ 1 then true else if g < k0 then false else if g = k0 then decide (1 ≤ r)
      else let m := 2 * (g - k0 - 1) + 3
        if ¬ ∃ a ∈ xs, m < a then true
        else if m - 1 ∈ xs then decide (m + 1 ≤ r) else decide (r = m ∨ 2 * m + 1 ≤ r) := rfl

/-- Dimension `T + n` of the square reduction grid `packItGadgetGrid xs`. -/
def packItGridDim (xs : List ℕ) : ℕ := RestrictedThreePartition.targetSum xs + xs.length
lemma packItGridDim_def (xs : List ℕ) :
    packItGridDim xs = RestrictedThreePartition.targetSum xs + xs.length := rfl

/-- Reduction board $G_{\mathcal{A}}$ of dimension `(T + n) × (T + n)` constructed from
`xs : List ℕ`. -/
def packItGadgetGrid (xs : List ℕ) :
    Matrix (Fin (packItGridDim xs)) (Fin (packItGridDim xs)) Bool :=
  Matrix.of fun r c ↦ gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r.1 c.1
lemma packItGadgetGrid_def (xs : List ℕ) : packItGadgetGrid xs = Matrix.of fun r c ↦
    gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r.1 c.1 := rfl
@[simp, grind =] lemma packItGadgetGrid_apply (xs : List ℕ) (r c : Fin (packItGridDim xs)) :
    packItGadgetGrid xs r c =
      gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r.1 c.1 := rfl

/-- Total polynomial-time reduction mapping `4-Restricted-3-Partition` instances `xs` to
`SolitairePackItInstance` (`(G_xs, 1)` when `IsFourRestricted xs`, else a trivial `1 × 1` empty
board at turn `2`). -/
def packItReduction (xs : List ℕ) : SolitairePackItInstance :=
  if RestrictedThreePartition.IsFourRestricted xs then ⟨packItGridDim xs, packItGadgetGrid xs, 1⟩
  else ⟨1, Matrix.of (fun _ _ ↦ false), 2⟩
lemma packItReduction_def (xs : List ℕ) :
    packItReduction xs = if RestrictedThreePartition.IsFourRestricted xs then
      ⟨packItGridDim xs, packItGadgetGrid xs, 1⟩ else ⟨1, Matrix.of (fun _ _ ↦ false), 2⟩ := rfl
lemma packItReduction_of_isFourRestricted {xs : List ℕ}
    (h : RestrictedThreePartition.IsFourRestricted xs) :
    packItReduction xs = ⟨packItGridDim xs, packItGadgetGrid xs, 1⟩ :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn
lemma packItReduction_of_not_isFourRestricted {xs : List ℕ}
    (h : ¬ RestrictedThreePartition.IsFourRestricted xs) :
    packItReduction xs = ⟨1, Matrix.of (fun _ _ ↦ false), 2⟩ :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- The canonical fallback no-instance `(1 × 1` empty grid, `turn = 2)` is outside
`solitairePackItLanguage`. -/
theorem not_mem_solitairePackIt_noInstance :
    (⟨1, Matrix.of (fun _ _ ↦ false), 2⟩ : SolitairePackItInstance) ∉ solitairePackItLanguage := by
  rintro ⟨_, moves, hval, hcov⟩
  rcases moves with _ | ⟨R, rs⟩
  · rw [usedAfter_nil, matrixUsedCells_false] at hcov
    have := congrArg Finset.card hcov; simp at this
  · have h0 := hval 0 (by simp); dsimp only [List.getElem_cons_zero] at h0
    have hcard : R.toFinset.card ≤ 1 := by
      simpa [card_gridBoxFinset] using Finset.card_le_card (rectFits_iff.mp h0.2.1)
    rcases h0.2.2.1 with h | h <;> omega

private lemma foldl_max_spec (xs : List ℕ) (acc : ℕ) :
    acc ≤ xs.foldl max acc ∧ (∀ a ∈ xs, a ≤ xs.foldl max acc) ∧
      (xs.foldl max acc = acc ∨ xs.foldl max acc ∈ xs) := by
  induction xs generalizing acc with
  | nil => exact ⟨le_rfl, fun _ ha ↦ False.elim (List.not_mem_nil ha), Or.inl rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]; obtain ⟨h1, h2, h3⟩ := ih (max acc x)
    refine ⟨le_trans (le_max_left _ _) h1, fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ by subst h; exact le_trans (le_max_right _ _) h1) (h2 a), ?_⟩
    rcases h3 with heq | hmem
    · rw [heq]; exact (le_total acc x).elim (fun h ↦ Or.inr ((max_eq_right h).symm ▸
        List.mem_cons_self)) (fun h ↦ Or.inl (max_eq_left h))
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

/-- Gadget well-formedness bounds under `IsFourRestricted xs`: the maximum element `M` satisfies
`4 ≤ M`, `M ∈ xs`, `2 * M < T`, `24 ≤ T`, every `m < M` satisfies `2 * m + 1 < T`, and all
`n / 3 + M / 2` width-3 gadgets fit strictly within `T + n` columns. -/
theorem packItGadget_bounds {xs : List ℕ} (h4 : RestrictedThreePartition.IsFourRestricted xs) :
    let T := RestrictedThreePartition.targetSum xs; let n := xs.length; let M := xs.foldl max 0
    4 ≤ M ∧ M ∈ xs ∧ 2 * M < T ∧ 24 ≤ T ∧ (∀ m, m < M → 2 * m + 1 < T) ∧
      3 * (n / 3 + M / 2) < T + n := by
  -- Note: `complexity.tex` line 232 omits the `+3` columns of `S(1)`, giving actual gadget width
  -- `n + 3 * (M / 2)` rather than `n + 3 * (M / 2 - 1)`; this still lies strictly below `T + n`
  -- since `3 * (M / 2) < 2 * M < T`.
  have hwf := h4.1; have hn3 := RestrictedThreePartition.three_le_length_of_isWellFormed hwf
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_length_pos hwf.1
  have ha₀_pos := RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf ha₀
  obtain ⟨_, hle, hmem⟩ := foldl_max_spec xs 0
  have hM_mem : xs.foldl max 0 ∈ xs := hmem.elim (fun h ↦ by have := hle a₀ ha₀; omega) id
  have hM_2T := (hwf.2.2.2.2 _ hM_mem).2; have hM_dvd := h4.2 _ hM_mem
  have hM12 : 12 ≤ xs.foldl max 0 := by
    have hpt (i : ℕ) (hi : i < 3) : 0 < xs[i]'(by omega) ∧ 4 ∣ xs[i]'(by omega) ∧
        xs[i]'(by omega) ≤ xs.foldl max 0 :=
      have hm := List.getElem_mem (show i < xs.length by omega)
      ⟨RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf hm, h4.2 _ hm, hle _ hm⟩
    have h0 := hpt 0 (by omega); have h1 := hpt 1 (by omega); have h2 := hpt 2 (by omega)
    have h01 : xs[0] ≠ xs[1] := mt (List.Nodup.getElem_inj_iff hwf.2.2.1).mp (by decide)
    have h12 : xs[1] ≠ xs[2] := mt (List.Nodup.getElem_inj_iff hwf.2.2.1).mp (by decide)
    have h02 : xs[0] ≠ xs[2] := mt (List.Nodup.getElem_inj_iff hwf.2.2.1).mp (by decide)
    omega
  refine ⟨by omega, hM_mem, hM_2T, by omega, fun m hm ↦ by omega, ?_⟩
  have h3n : 3 * (xs.length / 3) = xs.length := by have := hwf.2.1; omega
  rcases hM_dvd with ⟨k, hk⟩; omega

private lemma length_flatMap_replicate_true (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).flatMap fun i ↦ List.replicate (g i) true).length =
      ∑ i ∈ Finset.range n, g i := by
  induction n with | zero => simp | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, List.length_replicate, Finset.sum_range_succ]
private lemma sum_range_getD_eq_sum (xs : List ℕ) :
    ∑ i ∈ Finset.range xs.length, xs.getD i 0 = xs.sum := by
  induction xs with | nil => simp | cons a xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    have h0 : (a :: xs).getD 0 0 = a := rfl
    have hsucc : ∀ k, (a :: xs).getD (k + 1) 0 = xs.getD k 0 := fun _ ↦ rfl
    simp_rw [hsucc, h0, ih]; omega
private lemma any_range_getD_eq_exists (xs : List ℕ) (p : ℕ → Bool) :
    ((List.range xs.length).any fun i ↦ p (xs.getD i 0)) = decide (∃ a ∈ xs, p a = true) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  simp only [List.mem_range, List.getD_eq_getElem?_getD]
  exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨xs[i], List.getElem_mem hi, by simpa [hi] using hp⟩,
    fun ⟨a, ha, hp⟩ ↦ let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha
      ⟨i, hi, by simpa [hi, heq] using hp⟩⟩
private lemma lt_any_getD (xs : List ℕ) (m : ℕ) :
    ((List.range xs.length).any fun i ↦ decide (m < xs.getD i 0)) = decide (∃ a ∈ xs, m < a) := by
  simpa using any_range_getD_eq_exists xs (fun a ↦ decide (m < a))
private lemma eq_any_getD (xs : List ℕ) (v : ℕ) :
    ((List.range xs.length).any fun i ↦ decide (xs.getD i 0 = v)) = decide (v ∈ xs) := by
  simpa [eq_comm] using any_range_getD_eq_exists xs (fun a ↦ decide (a = v))

/-- The reduction `packItReduction` is computable in deterministic polynomial time from
`encodeRestrictedThreePartition` to `encodeSolitairePackIt`. -/
theorem computableInPolyTime_packItReduction :
    ComputableInPolyTime encodeRestrictedThreePartition encodeSolitairePackIt packItReduction := by
  have hEncList : CIP encodeRestrictedThreePartition lbId encodeRestrictedThreePartition :=
    (computableInPolyTime_id lbId).reencode fun _ ↦ rfl
  have hLenList : CIP encodeRestrictedThreePartition unaryUnit List.length :=
    ((hEncList.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun xs ↦ by simp
  have hGetList : CIP (encodeProdList encodeRestrictedThreePartition unaryUnit) unaryUnit
      (fun p ↦ p.1.getD p.2 0) :=
    (((pfst.comp hEncList).prodMk (padd psnd (pconst 1))).comp
      computableInPolyTime_nthUnaryToken).of_eq fun p ↦ by simp
  have hSumList : CIP encodeRestrictedThreePartition unaryUnit List.sum :=
    ((hLenList.build_flatMap_bool ((hGetList.prodMk (pconst true)).comp
      computableInPolyTime_list_replicate)).comp (computableInPolyTime_length lbId)).of_eq
        fun xs ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [length_flatMap_replicate_true, sum_range_getD_eq_sum]
  have hTList : CIP encodeRestrictedThreePartition unaryUnit RestrictedThreePartition.targetSum :=
    (pdiv hSumList (pdiv hLenList (pconst 3))).of_eq fun _ ↦ rfl
  have hDimList : CIP encodeRestrictedThreePartition unaryUnit packItGridDim :=
    (padd hTList hLenList).of_eq fun _ ↦ rfl
  let encIdx := encodeProdList encodeRestrictedThreePartition unaryUnit
  have hxs : CIP encIdx encodeRestrictedThreePartition Prod.fst := pfst
  have hidx : CIP encIdx unaryUnit Prod.snd := psnd
  have hT := hxs.comp hTList; have hn := hxs.comp hLenList; have hN := hxs.comp hDimList
  have hr := pdiv hidx hN; have hc := pmod hidx hN
  have hg := pdiv hc (pconst 3); have hrem := pmod hc (pconst 3); have hk0 := pdiv hn (pconst 3)
  have hm := padd (pmul (pconst 2) (psub (psub hg hk0) (pconst 1))) (pconst 3)
  have hexGt := hn.exists_lt (plt (plift hm) (((plift hxs).prodMk psnd).comp hGetList))
  have hexMem := hn.exists_lt
    (peq (((plift hxs).prodMk psnd).comp hGetList) (plift (psub hm (pconst 1))))
  have hCell := ComputableInPolyTime.ite (ple hT hr) (pconst true)
    (ComputableInPolyTime.ite (peq hrem (pconst 1)).not (pconst true)
      (ComputableInPolyTime.ite (plt hg hk0) (pconst false)
        (ComputableInPolyTime.ite (peq hg hk0) (ple (pconst 1) hr)
          (ComputableInPolyTime.ite hexGt.not (pconst true)
            (ComputableInPolyTime.ite hexMem (ple (padd hm (pconst 1)) hr)
              ((peq hr hm).or (ple (padd (pmul (pconst 2) hm) (pconst 1)) hr)))))))
  have hPos : CIP encodeRestrictedThreePartition encodeSolitairePackIt
      (fun xs ↦ (⟨packItGridDim xs, packItGadgetGrid xs, 1⟩ : SolitairePackItInstance)) := by
    refine (papp (papp (hDimList.comp computableInPolyTime_encodeUnaryNat)
      ((pmul hDimList hDimList).build_bool_list hCell)) (pconst (encodeBinaryNat 1))).of_encode_eq
        fun xs ↦ ?_
    rw [encodeSolitairePackIt_def]; congr 1; congr 1
    rw [packItGadgetGrid_def, flattenGrid_eq_range_map]; refine List.map_congr_left fun idx _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [gadgetCellBool_def]
    simp only [lt_any_getD, eq_any_getD, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, Bool.decide_or]
  obtain ⟨d4, hd4_iff, hd4_poly⟩ := inP_iff.mp inP_restrictedThreePartition_isFourRestricted
  refine (ComputableInPolyTime.ite hd4_poly hPos
    (pconst ⟨1, Matrix.of (fun _ _ ↦ false), 2⟩)).of_eq fun xs ↦ ?_
  by_cases h4 : RestrictedThreePartition.IsFourRestricted xs
  · have hd : d4 xs = true := (hd4_iff xs).mp h4
    rw [packItReduction_of_isFourRestricted h4, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  · have hd : d4 xs = false := Bool.eq_false_iff.mpr fun h ↦ h4 ((hd4_iff xs).mpr h)
    rw [packItReduction_of_not_isFourRestricted h4, ite_eq_right_iff.mpr fun h ↦ by simp [hd] at h]

end Papers.arxiv_2403_12195
