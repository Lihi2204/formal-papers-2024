module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCIPoly

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.TilingReduction

/-!
# Polynomial-Time Computability of `reducePowTwoToConstCI` (`Section 5`)

Proves `computableInPolyTime_reducePowTwoToConstCI`, establishing that
`reducePowTwoToConstCI : PowTwoPeriodicTilingInst → BoundedCIInst` is computable in polynomial
time under `encodePowTwoPeriodicTilingInst` and `encodeBoundedCIInst`.

## Main declarations

- `computableInPolyTime_reducePowTwoToConstCI`

## Source correspondence

- `ci-conexptime.tex`, Section 5.

## Formalization Notes

None (edge cases `expWidth = 0` or `expHeight = 0` are handled via `hasOneDimPeriodicTiling`).
-/

public section

namespace Papers.arxiv_2408_02550

open Computability

section ReducePowTwoToConstCI

private lemma p_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma p_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma p_const {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma p_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (fun x ↦ g (f x)) :=
  (hf.comp hg).of_eq fun _ ↦ Function.comp_apply
private lemma c_bin {α β γ δ αΓ βΓ γΓ δΓ : Type} [Finite βΓ] [Finite γΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {ed : δ → List δΓ} {f : α → β} {g : α → γ}
    {op : β × γ → δ} (h : ComputableInPolyTime (encodeProdList eb ec) ed op)
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea ec g) :
    ComputableInPolyTime ea ed (fun x ↦ op (f x, g x)) := (hf.prodMk hg).comp h
private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  c_bin computableInPolyTime_add_unary hf hg
private lemma p_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  c_bin computableInPolyTime_sub_unary hf hg
private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  c_bin computableInPolyTime_mul_unary hf hg
private lemma p_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  c_bin computableInPolyTime_lt_unary hf hg
private lemma p_le {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  c_bin computableInPolyTime_le_unary hf hg
private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  c_bin computableInPolyTime_eq_unary hf hg

private def parseUnaryRun (L : List Bool) (pos : ℕ) : ℕ :=
  ((List.range L.length).filter fun k ↦
    decide (k < L.length - pos) && (List.range (k + 1)).all fun j ↦ L.getD (pos + j) false).length

private lemma parseUnaryRun_spec (L : List Bool) (pos a : ℕ) (rest : List Bool)
    (hL : L.drop pos = List.replicate a true ++ [false] ++ rest) : parseUnaryRun L pos = a := by
  have hlen : a < L.length - pos := by have := congrArg List.length hL; simp at this; omega
  have hget : ∀ j ≤ a, L.getD (pos + j) false = if j < a then true else false := fun j hj ↦ by
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, hL, List.append_assoc]; split_ifs with hlt
    · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]; simp [hlt]
    · obtain rfl : j = a := by omega
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
  have hpred : (fun k ↦ decide (k < L.length - pos) &&
      (List.range (k + 1)).all fun j ↦ L.getD (pos + j) false) =
      (fun k ↦ decide (k < a)) := funext fun k ↦ by
    by_cases hka : k < a
    · simp only [show k < L.length - pos by omega, decide_true, Bool.true_and, hka]
      rw [List.all_eq_true]; intro j hj; have : j < a := by simp only [List.mem_range] at hj; omega
      rw [hget j (by omega)]; simp only [this, ↓reduceIte]
    · rw [decide_eq_false hka, Bool.eq_false_iff]; intro h
      have hga := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 a (List.mem_range.2 (by omega))
      rw [hget a le_rfl] at hga; simp only [lt_irrefl a, ↓reduceIte, Bool.false_eq_true] at hga
  simp only [parseUnaryRun, hpred]
  rw [show L.length = a + (L.length - a) by omega, List.range_add, List.filter_append,
    List.filter_eq_self.2 (fun _ hx ↦ decide_eq_true (List.mem_range.1 hx)),
    List.filter_eq_nil_iff.2 (fun _ hx ↦ by
      simp only [List.mem_map, List.mem_range] at hx; rcases hx with ⟨y, _, rfl⟩; simp),
    List.append_nil, List.length_range]

private lemma p_parseUnaryRun {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List Bool} {fpos : α → ℕ} (hfL : ComputableInPolyTime ea id fL)
    (hfpos : ComputableInPolyTime ea unaryUnit fpos) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ parseUnaryRun (fL x) (fpos x)) :=
  (hfL.comp (computableInPolyTime_length id)).count_lt ((c_bin computableInPolyTime_lt_unary p_snd
    (p_sub (p_fst.comp (hfL.comp (computableInPolyTime_length id))) (p_fst.comp hfpos))).and
      ((p_add p_snd (p_const 1)).forall_lt (c_bin computableInPolyTime_list_getD
        ((p_fst.comp p_fst).comp hfL) (p_add ((p_fst.comp p_fst).comp hfpos) p_snd))))

private def sliceLen (L : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ L.getD (off + i) false

private lemma p_sliceLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List Bool} {foff flen : α → ℕ} (hfL : ComputableInPolyTime ea id fL)
    (hfoff : ComputableInPolyTime ea unaryUnit foff)
    (hflen : ComputableInPolyTime ea unaryUnit flen) :
    ComputableInPolyTime ea id (fun x ↦ sliceLen (fL x) (foff x) (flen x)) :=
  hflen.build_bool_list (c_bin computableInPolyTime_list_getD (p_fst.comp hfL)
    (p_add (p_fst.comp hfoff) p_snd))

private lemma parseSingletonPow_props (n : ℕ) (rest : List Bool) :
    let L := encodeBinaryNatList [n] ++ rest
    let p₀ := (encodeBinaryNat n).length
    (encodeBinaryNatList [n]).length = 2 * p₀ + 2 ∧ parseNumLen L = p₀ ∧
    parseNumBits L = encodeBinaryNat n ∧
    ∀ i, L.getD (2 * p₀ + 2 + i) false = rest.getD i false := by
  intro L p₀
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hlen : (encodeBinaryNatList [n]).length = 2 * p₀ + 2 := by
    rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil, List.length_append, hfm]
    simp [p₀]
  have hget : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  have hL : L = (encodeBinaryNat n).flatMap (fun b ↦ [true, b]) ++ ([false, false] ++ rest) := by
    simp [L, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_assoc]
  have hbits0 : ∀ q < p₀, L.getD (2 * q) false = true ∧
      L.getD (2 * q + 1) false = (encodeBinaryNat n).getD q false := fun q hq ↦ by
    rw [hL]; exact (hget _ _ q).1 hq
  have hp0_0 : L.getD (2 * p₀) false = false := by
    rw [hL]; simpa using (hget (encodeBinaryNat n) ([false, false] ++ rest) 0).2
  have hrest : ∀ i, L.getD (2 * p₀ + 2 + i) false = rest.getD i false := fun i ↦ by
    rw [hL]
    simpa [show 2 * p₀ + 2 + i = 2 * p₀ + (i + 2) by omega] using
      (hget (encodeBinaryNat n) ([false, false] ++ rest) (i + 2)).2
  have hLlen : L.length = 2 * p₀ + 2 + rest.length := by rw [List.length_append, hlen]
  have hpLen : parseNumLen L = p₀ := by
    change ((List.range L.length).filter fun p ↦
      (List.range (p + 1)).all fun q ↦ L.getD (2 * q) false).length = p₀
    have hfilt : ∀ m ≤ L.length, ((List.range m).filter fun p ↦
        (List.range (p + 1)).all fun q ↦ L.getD (2 * q) false).length = min m p₀ := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm; rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil]
        by_cases hmp : m < p₀
        · have hall : ((List.range (m + 1)).all fun q ↦ L.getD (2 * q) false) = true := by
            rw [List.all_eq_true]; intro q hq; rw [List.mem_range] at hq
            exact (hbits0 q (by omega)).1
          simp only [hall, ↓reduceIte, List.length_singleton, ihm (by omega)]; omega
        · have hall : ((List.range (m + 1)).all fun q ↦ L.getD (2 * q) false) = false := by
            rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]; push Not
            exact ⟨p₀, List.mem_range.mpr (by omega), by rw [hp0_0]; decide⟩
          simp only [hall, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero,
            ihm (by omega)]; omega
    rw [hfilt L.length le_rfl]; omega
  have hpBits : parseNumBits L = encodeBinaryNat n := by
    change (List.range (parseNumLen L)).map (fun q ↦ L.getD (2 * q + 1) false) = encodeBinaryNat n
    rw [hpLen]
    apply List.ext_getElem (by simp [p₀]) fun q h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 * q + 1 < L.length),
        List.getElem?_eq_getElem h1] using (hbits0 q h1).2
  exact ⟨hlen, hpLen, hpBits, hrest⟩

private lemma list_getD_append' (xs ys : List Bool) (i : ℕ) :
    (xs ++ ys).getD i false =
      if i < xs.length then xs.getD i false else ys.getD (i - xs.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl

private lemma flatMap_finRange_getD' (N : ℕ) (f : Fin N → Fin N → Bool) (a b : Fin N) :
    ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ f i j).getD
      (a.1 * N + b.1) false = f a b := by
  have haux : ∀ (l : List (Fin N)) (idx : ℕ),
      (l.flatMap fun i ↦ (List.finRange N).map fun j ↦ f i j).getD idx false =
        if h : idx / N < l.length then f l[idx / N] ⟨idx % N, Nat.mod_lt _ (Fin.pos a)⟩
        else false := by
    intro l; induction l with
    | nil => intro idx; simp
    | cons x xs ih =>
      intro idx; rw [List.flatMap_cons, list_getD_append']
      simp only [List.length_map, List.length_finRange, List.length_cons]
      by_cases hlt : idx < N
      · simp [hlt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · have hdiv : idx / N = (idx - N) / N + 1 := by
          conv_lhs => rw [show idx = (idx - N) + N by omega]
          rw [Nat.add_div_right _ (Fin.pos a)]
        have hmod : idx % N = (idx - N) % N := by
          conv_lhs => rw [show idx = (idx - N) + N by omega]
          rw [Nat.add_mod_right]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim), ih (idx - N)]
        simp only [hdiv]; split_ifs with h1 h2 <;> try omega
        · congr 1; exact Fin.ext hmod.symm
        · rfl
  rw [haux]
  have hdiv : (a.1 * N + b.1) / N = a.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (Fin.pos a), Nat.div_eq_of_lt b.2, Nat.add_zero]
  have hmod : (a.1 * N + b.1) % N = b.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  simp [hdiv, hmod]

private lemma parsePowTwoPeriodicTilingInst_eq (inst : PowTwoPeriodicTilingInst) :
    let L := encodePowTwoPeriodicTilingInst inst
    let wX := inst.expWidth; let wY := inst.expHeight
    let off := wX + 1 + wY + 1
    let S := sliceLen L off (L.length - off)
    let N := inst.D.numTiles
    let p₀ := (encodeBinaryNat N).length
    parseUnaryRun L 0 = wX ∧ parseUnaryRun L (wX + 1) = wY ∧
    parseNumLen S = p₀ ∧ parseNumUnary S = N ∧
    min (natOfBits (parseNumBits (parseTail S))) S.length = inst.targetTile.1 ∧
    (∀ a b : Fin N, S.getD (2 * p₀ + 2 + a.1 * N + b.1) false = inst.D.horiz a b) ∧
    (∀ a b : Fin N, S.getD (2 * p₀ + 2 + N * N + a.1 * N + b.1) false = inst.D.vert a b) := by
  intro L wX wY off S N p₀
  let H := (List.finRange N).flatMap fun a ↦ (List.finRange N).map fun b ↦ inst.D.horiz a b
  let V := (List.finRange N).flatMap fun a ↦ (List.finRange N).map fun b ↦ inst.D.vert a b
  let T := encodeBinaryNatList [inst.targetTile.1]
  let S₀ := encodeTilingSystem inst.D ++ T
  have hS₀ : S₀ = encodeBinaryNatList [N] ++ (H ++ V ++ T) := by
    simp only [S₀, encodeTilingSystem_def, H, V, T, N, List.append_assoc]
  have hL : L = List.replicate wX true ++ [false] ++ List.replicate wY true ++ [false] ++ S₀ := by
    simp only [L, encodePowTwoPeriodicTilingInst_def, wX, wY, S₀, T, List.append_assoc]
  have hwX : parseUnaryRun L 0 = wX := parseUnaryRun_spec L 0 wX
    (List.replicate wY true ++ [false] ++ S₀) (by simp [hL, List.append_assoc])
  have hwY : parseUnaryRun L (wX + 1) = wY := parseUnaryRun_spec L (wX + 1) wY S₀ (by
    rw [hL, show List.replicate wX true ++ [false] ++ List.replicate wY true ++ [false] ++ S₀ =
        (List.replicate wX true ++ [false]) ++ (List.replicate wY true ++ [false] ++ S₀) by
      simp only [List.append_assoc], List.drop_append, List.drop_of_length_le (by simp),
      List.nil_append, show (List.replicate wX true ++ [false]).length = wX + 1 by simp,
      Nat.sub_self, List.drop_zero])
  have hS_eq : S = S₀ := by
    have hpre_len :
        (List.replicate wX true ++ [false] ++ List.replicate wY true ++ [false]).length =
        off := by
      simp [off]; omega
    have hLlen : L.length - off = S₀.length := by rw [hL, List.length_append, hpre_len]; omega
    have hSlen : S.length = S₀.length := by
      change (sliceLen L off (L.length - off)).length = S₀.length
      simp [sliceLen, hLlen]
    refine List.ext_getElem hSlen fun i hi _ ↦ ?_
    have hi' : i < L.length - off := by
      change i < (sliceLen L off (L.length - off)).length at hi
      simpa [sliceLen] using hi
    have hmap : ((List.range (L.length - off)).map fun j ↦ L.getD (off +
      j) false)[i]'(by simp [hi']) =
        L.getD (off + i) false := by simp
    change ((List.range (L.length - off)).map fun j ↦ L.getD (off + j) false)[i]'(by simp [hi']) =
      S₀[i]
    rw [hmap, List.getD_eq_getElem?_getD, hL, List.getElem?_append_right (by omega), hpre_len,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨hlen0, hpLen, hpBits, hrest⟩ := parseSingletonPow_props N (H ++ V ++ T)
  rw [← hS₀] at hpLen hpBits hrest
  have hlenH : H.length = N * N := by simp [H, List.length_flatMap]
  have hlenV : V.length = N * N := by simp [V, List.length_flatMap]
  have hNleS : N ≤ S₀.length := by
    have : N ≤ N * N := Nat.le_mul_self N
    rw [hS₀, List.length_append, List.length_append, List.length_append, hlen0, hlenH, hlenV]
    omega
  have hpUnary : parseNumUnary S₀ = N := by
    change min (natOfBits (parseNumBits S₀)) S₀.length = N
    rw [hpBits, natOfBits_encodeBinaryNat]; exact Nat.min_eq_left hNleS
  have hpTail : parseTail S₀ = T := by
    change (List.range (S₀.length - (2 * parseNumLen S₀ + 2 +
      2 * parseNumUnary S₀ * parseNumUnary S₀))).map
      (fun i ↦ S₀.getD (2 * parseNumLen S₀ + 2 +
        2 * parseNumUnary S₀ * parseNumUnary S₀ + i) false) = T
    rw [hpLen, hpUnary]
    have hSlen : S₀.length = 2 * p₀ + 2 + 2 * N * N + T.length := by
      rw [hS₀, List.length_append, List.length_append, List.length_append, hlen0, hlenH, hlenV]
      ring
    apply List.ext_getElem (by simp [hSlen, p₀]) fun i h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      have hg := hrest (H.length + V.length + i)
      rw [show 2 * p₀ + 2 + (H.length + V.length + i) = 2 * p₀ + 2 + 2 * N * N + i by
        rw [hlenH, hlenV]; ring] at hg
      have hHV : (H ++ V ++ T).getD (H.length + V.length + i) false = T.getD i false := by
        rw [list_getD_append' (H ++ V) T (H.length + V.length + i)]
        simp only [List.length_append, show ¬ (H.length + V.length + i < H.length + V.length) by
          omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hHV] at hg; dsimp only [p₀] at hg
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem
          (by omega : 2 * (encodeBinaryNat N).length + 2 + 2 * N * N + i < S₀.length),
        List.getElem?_eq_getElem (by omega : i < T.length)] using hg
  obtain ⟨_, _, htBits, _⟩ := parseSingletonPow_props inst.targetTile.1 []
  rw [List.append_nil] at htBits
  have htVal : natOfBits (parseNumBits (parseTail S₀)) = inst.targetTile.1 := by
    rw [hpTail, htBits, natOfBits_encodeBinaryNat]
  rw [hS_eq]
  refine ⟨hwX, hwY, hpLen, hpUnary,
    by rw [htVal]; exact Nat.min_eq_left (inst.targetTile.2.trans_le hNleS).le,
    fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hg := hrest (a.1 * N + b.1)
    have hltH : a.1 * N + b.1 < H.length := by rw [hlenH]; nlinarith [a.2, b.2]
    rw [show 2 * p₀ + 2 + a.1 * N + b.1 = 2 * p₀ + 2 + (a.1 * N + b.1) by omega, hg,
      List.append_assoc, list_getD_append']
    simp only [hltH, ↓reduceIte]; exact flatMap_finRange_getD' N inst.D.horiz a b
  · have hg := hrest (H.length + (a.1 * N + b.1))
    rw [hlenH] at hg
    have hltV : a.1 * N + b.1 < V.length := by rw [hlenV]; nlinarith [a.2, b.2]
    have hgeH : ¬ (N * N + (a.1 * N + b.1) < N * N) := by omega
    rw [show 2 * p₀ + 2 + N * N + a.1 * N + b.1 =
      2 * p₀ + 2 + (N * N + (a.1 * N + b.1)) by omega,
      hg, List.append_assoc, list_getD_append', hlenH]
    simp only [hgeH, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [list_getD_append']; simp only [hltV, ↓reduceIte]
    exact flatMap_finRange_getD' N inst.D.vert a b

private def cappedPow2 (k N : ℕ) : ℕ :=
  (iterUnary (fun q ↦ if 2 * q.2.length < N then q.2 ++ q.2 else List.replicate N true)
    (fun _ ↦ [true]) () k).length

private lemma cappedPow2_eq_min (k N : ℕ) (hN : 0 < N) : cappedPow2 k N = min (2 ^ k) N := by
  let step : (Unit × ℕ) × List Bool → List Bool := fun q ↦
    if 2 * q.2.length < N then q.2 ++ q.2 else List.replicate N true
  have hinv : ∀ j, (iterUnary step (fun _ ↦ [true]) () j).length = min (2 ^ j) N := fun j ↦ by
    induction j with
    | zero => rw [iterUnary_zero]; simp; omega
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]
      by_cases hlt : 2 * (iterUnary step (fun _ ↦ [true]) () j).length < N
      · rw [ite_eq_left hlt, List.length_append, ih]
        rw [ih] at hlt
        have hle : 2 ^ j ≤ N := by
          by_contra hgt; have := Nat.min_eq_right (le_of_not_ge hgt); rw [this] at hlt; omega
        rw [min_eq_left hle] at hlt ⊢; rw [pow_succ']
        have h2 : min (2 ^ j * 2) N = 2 ^ j * 2 := Nat.min_eq_left (by omega)
        omega
      · rw [ite_eq_right hlt, List.length_replicate]
        rw [ih] at hlt; rw [pow_succ']
        by_cases hle : 2 ^ j ≤ N
        · rw [min_eq_left hle] at hlt; symm; exact Nat.min_eq_right (by omega)
        · have : N < 2 ^ j := Nat.lt_of_not_ge hle
          symm; exact Nat.min_eq_right (by have := Nat.one_le_two_pow (n := j); omega)
  exact hinv k

private lemma p_cappedPow2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fk fN : α → ℕ}
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hN : ComputableInPolyTime ea unaryUnit fN) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ cappedPow2 (fk x) (fN x)) := by
  let encQ := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let stepFn : (α × ℕ) × List Bool → List Bool := fun q ↦
    if 2 * q.2.length < fN q.1.1 then q.2 ++ q.2 else List.replicate (fN q.1.1) true
  have hcur : ComputableInPolyTime encQ id (fun q ↦ q.2) := p_snd
  have hlen : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.2.length) :=
    (hcur.comp (computableInPolyTime_length id)).of_eq fun _ ↦ rfl
  have hNx : ComputableInPolyTime encQ unaryUnit (fun q ↦ fN q.1.1) :=
    ((p_comp p_fst p_fst).comp hN).of_eq fun _ ↦ rfl
  have hstep : ComputableInPolyTime encQ id stepFn :=
    ((p_lt (p_mul (p_const 2) hlen) hNx).ite
      (c_bin computableInPolyTime_list_append hcur hcur)
      (c_bin computableInPolyTime_list_replicate hNx (p_const true))).of_eq fun _ ↦ by
      simp only [decide_eq_true_eq]; rfl
  rcases hN.exists_output_length_poly with ⟨BN, hBN⟩
  have hiter := (hk.iterate_unary (p_const [true]) hstep (BN + Polynomial.C 1) fun x j _ ↦ by
    have hNxB : fN x ≤ BN.eval (ea x).length := by simpa [length_unaryUnit] using hBN x
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    cases j with
    | zero => rw [iterUnary_zero]; simp
    | succ k =>
      rw [iterUnary_succ]; dsimp only [stepFn]; split_ifs with hlt
      · rw [List.length_append]; omega
      · rw [List.length_replicate]; omega)
  refine (hiter.comp (computableInPolyTime_length id)).of_eq fun x ↦ ?_
  have hst : ∀ j, iterUnary stepFn (fun _ ↦ [true]) x j =
      iterUnary (fun q ↦ if 2 * q.2.length < fN x then q.2 ++ q.2 else List.replicate (fN x) true)
        (fun _ ↦ [true]) () j := fun j ↦ by
    induction j with
    | zero => simp [iterUnary_zero]
    | succ k ih => simp [iterUnary_succ, ih, stepFn]
  dsimp only [Function.comp_apply, cappedPow2]; rw [hst (fk x)]; rfl

private lemma p_min_binary' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ min (f x) (g x)) :=
  (((hf.prodMk hg).comp computableInPolyTime_le_binary).ite hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp only [Function.comp_apply, h, decide_true, ↓reduceIte]; exact (Nat.min_eq_left h).symm
    · simp only [Function.comp_apply, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

private def powTwoSuffix (L : List Bool) : List Bool :=
  let off := parseUnaryRun L 0 + 1 + parseUnaryRun L (parseUnaryRun L 0 + 1) + 1
  sliceLen L off (L.length - off)

private lemma powTwoSuffix_eq (L : List Bool) :
    powTwoSuffix L = sliceLen L
      (parseUnaryRun L 0 + 1 + parseUnaryRun L (parseUnaryRun L 0 + 1) + 1)
      (L.length - (parseUnaryRun L 0 + 1 + parseUnaryRun L (parseUnaryRun L 0 + 1) + 1)) := rfl

private lemma p_powTwoSuffix_parts :
    ComputableInPolyTime (encodePowTwoPeriodicTilingInst) unaryUnit (fun inst ↦ inst.expWidth) ∧
    ComputableInPolyTime (encodePowTwoPeriodicTilingInst) unaryUnit (fun inst ↦ inst.expHeight) ∧
    ComputableInPolyTime (encodePowTwoPeriodicTilingInst) unaryUnit (fun inst ↦ inst.D.numTiles) ∧
    ComputableInPolyTime (encodePowTwoPeriodicTilingInst) unaryUnit
      (fun inst ↦ inst.targetTile.1) ∧
    ComputableInPolyTime
      (encodeProdList encodePowTwoPeriodicTilingInst (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : PowTwoPeriodicTilingInst × (ℕ × ℕ) ↦
        adjOfTable q.1.D.numTiles q.1.D.horiz q.2.1 q.2.2) ∧
    ComputableInPolyTime
      (encodeProdList encodePowTwoPeriodicTilingInst (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : PowTwoPeriodicTilingInst × (ℕ × ℕ) ↦
        adjOfTable q.1.D.numTiles q.1.D.vert q.2.1 q.2.2) := by
  let encL : List Bool → List Bool := id
  let idL : ComputableInPolyTime encL encL id := computableInPolyTime_id encL
  have hwX_L := p_parseUnaryRun idL (p_const 0)
  have hwY_L := p_parseUnaryRun idL (p_add hwX_L (p_const 1))
  have hoff_L := p_add (p_add hwX_L (p_const 1)) (p_add hwY_L (p_const 1))
  have hS_L : ComputableInPolyTime encL encL powTwoSuffix :=
    (p_sliceLen idL hoff_L
      (p_sub (idL.comp (computableInPolyTime_length encL)) hoff_L)).of_eq fun _ ↦ rfl
  have hnatOfBits : ComputableInPolyTime encL encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode fun L ↦
      (stripTrailingFalse_eq_encodeBinaryNat L).symm
  have hp0 := p_comp hS_L computableInPolyTime_parseNumLen
  have hN := p_comp hS_L computableInPolyTime_parseNumUnary
  have hTail := p_comp hS_L computableInPolyTime_parseTail
  have htBin := p_comp (p_comp hTail computableInPolyTime_parseNumBits) hnatOfBits
  have hlenS_u : ComputableInPolyTime encL unaryUnit (fun L ↦ (powTwoSuffix L).length) :=
    (hS_L.comp (computableInPolyTime_length encL)).of_eq fun _ ↦ rfl
  have hlenBin : ComputableInPolyTime encL encodeBinaryNat (fun L ↦ (powTwoSuffix L).length) :=
    (hlenS_u.comp computableInPolyTime_unaryToBinary).of_eq fun _ ↦ rfl
  have htIdx := computableInPolyTime_binaryToUnaryOfBound (p_min_binary' htBin hlenBin)
    hlenS_u (fun _ ↦ Nat.min_le_right _ _)
  let encL2 := encodeProdList encL (encodeProdList unaryUnit unaryUnit)
  have hL2 : ComputableInPolyTime encL2 encL (fun q ↦ q.1) := p_fst
  have ha2 : ComputableInPolyTime encL2 unaryUnit (fun q ↦ q.2.1) := p_comp p_snd p_fst
  have hb2 : ComputableInPolyTime encL2 unaryUnit (fun q ↦ q.2.2) := p_comp p_snd p_snd
  have hS2 := p_comp hL2 hS_L
  have hN2 := p_comp hL2 hN
  have hp2 := p_comp hL2 hp0
  have hIn2 := (p_lt ha2 hN2).and (p_lt hb2 hN2)
  have hH_tbl : ComputableInPolyTime encL2 encodeBool (fun q : List Bool × (ℕ × ℕ) ↦
      if q.2.1 < parseNumUnary (powTwoSuffix q.1) ∧ q.2.2 < parseNumUnary (powTwoSuffix q.1) then
        (powTwoSuffix q.1).getD
          (2 * parseNumLen (powTwoSuffix q.1) + 2 +
            q.2.1 * parseNumUnary (powTwoSuffix q.1) + q.2.2) false
      else false) :=
    (hIn2.ite (c_bin computableInPolyTime_list_getD hS2
      (p_add (p_add (p_add (p_mul (p_const 2) hp2) (p_const 2)) (p_mul ha2 hN2)) hb2))
      (p_const false)).of_eq fun _ ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hV_tbl : ComputableInPolyTime encL2 encodeBool (fun q : List Bool × (ℕ × ℕ) ↦
      if q.2.1 < parseNumUnary (powTwoSuffix q.1) ∧ q.2.2 < parseNumUnary (powTwoSuffix q.1) then
        (powTwoSuffix q.1).getD
          (2 * parseNumLen (powTwoSuffix q.1) + 2 +
            parseNumUnary (powTwoSuffix q.1) * parseNumUnary (powTwoSuffix q.1) +
            q.2.1 * parseNumUnary (powTwoSuffix q.1) + q.2.2) false
      else false) :=
    (hIn2.ite (c_bin computableInPolyTime_list_getD hS2
      (p_add (p_add (p_add (p_add (p_mul (p_const 2) hp2) (p_const 2)) (p_mul hN2 hN2))
        (p_mul ha2 hN2)) hb2))
      (p_const false)).of_eq fun _ ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hEncL : ComputableInPolyTime encodePowTwoPeriodicTilingInst encL
      encodePowTwoPeriodicTilingInst :=
    (computableInPolyTime_id encL).reencode fun _ ↦ rfl
  have hwX_inst : ComputableInPolyTime encodePowTwoPeriodicTilingInst unaryUnit
      (fun inst ↦ inst.expWidth) :=
    (p_comp hEncL hwX_L).of_eq fun inst ↦ (parsePowTwoPeriodicTilingInst_eq inst).1
  have hwY_inst : ComputableInPolyTime encodePowTwoPeriodicTilingInst unaryUnit
      (fun inst ↦ inst.expHeight) :=
    (p_comp hEncL hwY_L).of_eq fun inst ↦ by
      obtain ⟨h1, h2, _⟩ := parsePowTwoPeriodicTilingInst_eq inst
      dsimp only [Function.comp_apply, id_eq]
      rw [h1]; exact h2
  have hN_inst : ComputableInPolyTime encodePowTwoPeriodicTilingInst unaryUnit
      (fun inst ↦ inst.D.numTiles) :=
    (p_comp hEncL hN).of_eq fun inst ↦ by
      obtain ⟨h1, h2, _, hN_eq, _⟩ := parsePowTwoPeriodicTilingInst_eq inst
      rw [powTwoSuffix_eq, h1, h2]; exact hN_eq
  have ht_inst : ComputableInPolyTime encodePowTwoPeriodicTilingInst unaryUnit
      (fun inst ↦ inst.targetTile.1) :=
    (p_comp hEncL htIdx).of_eq fun inst ↦ by
      obtain ⟨h1, h2, _, _, ht_eq, _⟩ := parsePowTwoPeriodicTilingInst_eq inst
      rw [powTwoSuffix_eq, h1, h2]; exact ht_eq
  have hProdEnc : ComputableInPolyTime
      (encodeProdList encodePowTwoPeriodicTilingInst (encodeProdList unaryUnit unaryUnit))
      encL2 (fun q : PowTwoPeriodicTilingInst × (ℕ × ℕ) ↦
        (encodePowTwoPeriodicTilingInst q.1, q.2)) :=
    (p_comp p_fst hEncL).prodMk p_snd
  have hH_inst : ComputableInPolyTime
      (encodeProdList encodePowTwoPeriodicTilingInst (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : PowTwoPeriodicTilingInst × (ℕ × ℕ) ↦
        adjOfTable q.1.D.numTiles q.1.D.horiz q.2.1 q.2.2) :=
    (p_comp hProdEnc hH_tbl).of_eq fun ⟨inst, a, b⟩ ↦ by
      dsimp only [Function.comp_apply, id_eq]
      obtain ⟨hw1, hw2, hpLen, hpUnary, _, hH_get, _⟩ := parsePowTwoPeriodicTilingInst_eq inst
      rw [adjOfTable_def, powTwoSuffix_eq, hw1, hw2, hpLen, hpUnary]
      by_cases h : a < inst.D.numTiles ∧ b < inst.D.numTiles
      · rw [ite_eq_left h, dite_eq_left h]; exact hH_get ⟨a, h.1⟩ ⟨b, h.2⟩
      · rw [ite_eq_right h, dite_eq_right h]
  have hV_inst : ComputableInPolyTime
      (encodeProdList encodePowTwoPeriodicTilingInst (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : PowTwoPeriodicTilingInst × (ℕ × ℕ) ↦
        adjOfTable q.1.D.numTiles q.1.D.vert q.2.1 q.2.2) :=
    (p_comp hProdEnc hV_tbl).of_eq fun ⟨inst, a, b⟩ ↦ by
      dsimp only [Function.comp_apply, id_eq]
      obtain ⟨hw1, hw2, hpLen, hpUnary, _, _, hV_get⟩ := parsePowTwoPeriodicTilingInst_eq inst
      rw [adjOfTable_def, powTwoSuffix_eq, hw1, hw2, hpLen, hpUnary]
      by_cases h : a < inst.D.numTiles ∧ b < inst.D.numTiles
      · rw [ite_eq_left h, dite_eq_left h]; exact hV_get ⟨a, h.1⟩ ⟨b, h.2⟩
      · rw [ite_eq_right h, dite_eq_right h]
  exact ⟨hwX_inst, hwY_inst, hN_inst, ht_inst, hH_inst, hV_inst⟩

/-- Polynomial-time computability of `reducePowTwoToConstCI` under
`encodePowTwoPeriodicTilingInst` and `encodeBoundedCIInst`. -/
theorem computableInPolyTime_reducePowTwoToConstCI :
    ComputableInPolyTime encodePowTwoPeriodicTilingInst encodeBoundedCIInst
      reducePowTwoToConstCI := by
  obtain ⟨hwX_inst, hwY_inst, hN_inst, ht_inst, hH_inst, hV_inst⟩ := p_powTwoSuffix_parts
  have hH_self : ComputableInPolyTime (encodeProdList encodePowTwoPeriodicTilingInst unaryUnit)
      encodeBool (fun q : PowTwoPeriodicTilingInst × ℕ ↦
        selfOfTable q.1.D.numTiles q.1.D.horiz q.2) :=
    ((p_fst.prodMk (p_snd.prodMk p_snd)).comp hH_inst).of_eq fun ⟨inst, a⟩ ↦ by
      dsimp only [Function.comp_apply]; rw [adjOfTable_def, selfOfTable_def]
      by_cases h : a < inst.D.numTiles
      · rw [dite_eq_left ⟨h, h⟩, dite_eq_left h]
      · rw [dite_eq_right (fun ⟨h1, _⟩ ↦ h h1), dite_eq_right h]
  have hV_self : ComputableInPolyTime (encodeProdList encodePowTwoPeriodicTilingInst unaryUnit)
      encodeBool (fun q : PowTwoPeriodicTilingInst × ℕ ↦
        selfOfTable q.1.D.numTiles q.1.D.vert q.2) :=
    ((p_fst.prodMk (p_snd.prodMk p_snd)).comp hV_inst).of_eq fun ⟨inst, a⟩ ↦ by
      dsimp only [Function.comp_apply]; rw [adjOfTable_def, selfOfTable_def]
      by_cases h : a < inst.D.numTiles
      · rw [dite_eq_left ⟨h, h⟩, dite_eq_left h]
      · rw [dite_eq_right (fun ⟨h1, _⟩ ↦ h h1), dite_eq_right h]
  have hMain := computableInPolyTime_compileAEIP_const (ea := encodePowTwoPeriodicTilingInst)
    (fD := fun inst ↦ inst.D) (ftTile := fun inst ↦ inst.targetTile)
    (fm := fun inst ↦ 2 ^ inst.expWidth) (fn := fun inst ↦ 2 ^ inst.expHeight)
    (fN := fun inst ↦ inst.D.numTiles) (ftIdx := fun inst ↦ inst.targetTile.1)
    (fwX := fun inst ↦ inst.expWidth) (fwY := fun inst ↦ inst.expHeight)
    (fH := fun q ↦ adjOfTable q.1.D.numTiles q.1.D.horiz q.2.1 q.2.2)
    (fV := fun q ↦ adjOfTable q.1.D.numTiles q.1.D.vert q.2.1 q.2.2)
    hN_inst ht_inst hwX_inst hwY_inst hH_inst hV_inst
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x a b ha hb ↦ by rw [adjOfTable_def, dite_eq_left ⟨ha, hb⟩])
    (fun x a b ha hb ↦ by rw [adjOfTable_def, dite_eq_left ⟨ha, hb⟩])
  have hGe1X : ComputableInPolyTime encodePowTwoPeriodicTilingInst encodeBool
      (fun inst ↦ decide (1 ≤ inst.expWidth)) := p_le (p_const 1) hwX_inst
  have hGe1Y : ComputableInPolyTime encodePowTwoPeriodicTilingInst encodeBool
      (fun inst ↦ decide (1 ≤ inst.expHeight)) := p_le (p_const 1) hwY_inst
  have hZeroX : ComputableInPolyTime encodePowTwoPeriodicTilingInst encodeBool
      (fun inst ↦ decide (inst.expWidth = 0)) := p_eq hwX_inst (p_const 0)
  have hMinY : ComputableInPolyTime encodePowTwoPeriodicTilingInst unaryUnit
      (fun inst ↦ min (2 ^ inst.expHeight) inst.D.numTiles) :=
    (p_cappedPow2 hwY_inst hN_inst).of_eq fun inst ↦
      cappedPow2_eq_min inst.expHeight inst.D.numTiles (Nat.zero_lt_of_lt inst.targetTile.2)
  have hMinX : ComputableInPolyTime encodePowTwoPeriodicTilingInst unaryUnit
      (fun inst ↦ min (2 ^ inst.expWidth) inst.D.numTiles) :=
    (p_cappedPow2 hwX_inst hN_inst).of_eq fun inst ↦
      cappedPow2_eq_min inst.expWidth inst.D.numTiles (Nat.zero_lt_of_lt inst.targetTile.2)
  have hOneDim : ComputableInPolyTime encodePowTwoPeriodicTilingInst encodeBool
      (fun inst ↦ hasOneDimPeriodicTiling inst.D inst.targetTile
        (2 ^ inst.expWidth) (2 ^ inst.expHeight)) :=
    (hZeroX.ite (computableInPolyTime_hasReachCycle hN_inst ht_inst hMinY hV_inst hH_self)
      (computableInPolyTime_hasReachCycle hN_inst ht_inst hMinX hH_inst hV_self)).of_eq
      fun inst ↦ by
        rw [hasOneDimPeriodicTiling_def]
        have hpos1 : (2 ^ inst.expWidth = 0 ∨ 2 ^ inst.expHeight = 0) = False := by
          simp
        have hpX : (2 ^ inst.expWidth = 1) ↔ (inst.expWidth = 0) :=
          ⟨fun h ↦ Nat.pow_eq_one.mp h |>.resolve_left (by decide), fun h ↦ by simp [h]⟩
        simp only [hpos1, ↓reduceIte, hpX, decide_eq_true_eq]
  exact ((hGe1X.and hGe1Y).ite hMain
    (hOneDim.ite (p_const trivFalseCIInst) (p_const trivTrueCIInst))).of_eq fun inst ↦ by
    rw [reducePowTwoToConstCI_def]; simp only [Bool.and_eq_true, decide_eq_true_eq]

end ReducePowTwoToConstCI

end Papers.arxiv_2408_02550
