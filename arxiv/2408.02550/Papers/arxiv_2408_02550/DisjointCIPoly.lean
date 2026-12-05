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

public import Papers.arxiv_2408_02550.DisjointCI

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs

/-!
# Polynomial-Time Computability of the Disjoint CI Reduction

Formalizes polynomial-time computability of `reduceToDisjointCI` under `encodeBoundedCIInst` and
concludes polynomial-time many-one reducibility from `boundedCILang` (resp.
`constantBoundedCILang`) to `disjointBoundedCILang` (resp. `disjointConstantBoundedCILang`).

## Main declarations

- `computableInPolyTime_reduceToDisjointCI`
- `polyTimeManyOneReducible_boundedCI_disjoint`
- `polyTimeManyOneReducible_constBoundedCI_disjoint`

## Source correspondence

- `ci-conexptime.tex`, Section 6 (`\label{section:disjoint}`,
  Theorem `\label{thm:disjoint}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open Computability

private lemma p_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma p_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma p_const {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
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
private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  c_bin computableInPolyTime_eq_unary hf hg
private lemma p_app {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  c_bin computableInPolyTime_list_append hf hg
private lemma p_rep {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : ComputableInPolyTime ea unaryUnit fn) (hfb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (fn x) (fb x)) :=
  c_bin computableInPolyTime_list_replicate hfn hfb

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
private def singletonBits (len idx : ℕ) : List Bool := (List.range len).map fun j ↦ decide (j = idx)
private def eraseTwoBits (len a b : ℕ) : List Bool :=
  (List.range len).map fun j ↦ decide (j ≠ a) && decide (j ≠ b)
private def shiftTripleBits (L : List Bool) (n off : ℕ) : List Bool :=
  sliceLen L off n ++ List.replicate (6 * n) false ++ sliceLen L (off + n) n ++
    List.replicate (6 * n) false ++ sliceLen L (off + 2 * n) n ++ List.replicate (3 * n) false
private def eqresTripleBits (n k : ℕ) : List Bool :=
  let i := k / 6; let sub := k % 6; let a := i; let b := 3 * n + i; let c := i + n
  let d := 3 * n + (i + n); let m := 6 * n
  if decide (sub = 0) then singletonBits m a ++ singletonBits m b ++ singletonBits m c
  else if decide (sub = 1) then singletonBits m b ++ singletonBits m c ++ singletonBits m a
  else if decide (sub = 2) then singletonBits m c ++ singletonBits m a ++ singletonBits m b
  else if decide (sub = 3) then singletonBits m a ++ singletonBits m c ++ singletonBits m d
  else if decide (sub = 4) then singletonBits m c ++ singletonBits m d ++ singletonBits m a
  else singletonBits m d ++ singletonBits m a ++ singletonBits m c
private def markovTripleBits (n k : ℕ) : List Bool :=
  let i := k / 2; let sub := k % 2; let a := i; let b := 3 * n + i; let m := 6 * n
  let rest := eraseTwoBits m a b
  if decide (sub = 0) then singletonBits m a ++ rest ++ singletonBits m b
  else singletonBits m b ++ rest ++ singletonBits m a
private def disjointPremiseBits (L : List Bool) (m n k : ℕ) : List Bool :=
  if decide (k < 12 * n) then eqresTripleBits n k
  else if decide (k < 18 * n) then markovTripleBits n (k - 12 * n)
  else shiftTripleBits L n (m + n + 2 + 3 * n * (k - 18 * n))
private def disjointTransformState (p : List Bool × (ℕ × ℕ)) : List Bool :=
  let L := p.1; let m := p.2.1; let n := p.2.2; let m' := 18 * n + m; let n' := 6 * n
  let offC := m + n + 2 + m * (3 * n); let offB := offC + 3 * n
  let bs := sliceLen L offB (L.length - offB)
  List.replicate m' true ++ [false] ++ List.replicate n' true ++ [false] ++
    ((List.range m').flatMap fun k ↦ disjointPremiseBits L m n k) ++
    shiftTripleBits L n offC ++ bs ++ bs ++ bs ++ bs ++ bs ++ bs
private def disjointTransform (L : List Bool) : List Bool :=
  let m := parseUnaryRun L 0; disjointTransformState (L, (m, parseUnaryRun L (m + 1)))

private lemma sliceLen_encodeBoundedCIInst (inst : BoundedCIInst) (off len : ℕ)
    (sub : List Bool) (hs : sub.length = len) (r1 r2 : List Bool)
    (hr1 : r1.length = off) (hL : encodeBoundedCIInst inst = r1 ++ sub ++ r2) :
    sliceLen (encodeBoundedCIInst inst) off len = sub := by
  refine List.ext_getElem (by simp [sliceLen, hs]) fun i hi _ ↦ ?_
  simp only [sliceLen, List.length_map, List.length_range] at hi
  simp only [sliceLen, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, hL, List.append_assoc, List.getElem?_append_right (by omega),
    hr1, Nat.add_sub_cancel_left, List.getElem?_append_left (by omega),
    List.getElem?_eq_getElem (by omega)]; rfl
private lemma encodeFinsetFin_len {n : ℕ} (S : Finset (Fin n)) :
    (encodeFinsetFin S).length = n := by simp [encodeFinsetFin_def]
private lemma encodeCITriple_len {n : ℕ} (t : CITriple n) : (encodeCITriple t).length = 3 * n := by
  simp [encodeCITriple_def, encodeFinsetFin_len]; omega
private lemma encodeFinsetFin_singleton {n : ℕ} (a : Fin n) :
    encodeFinsetFin ({a} : Finset (Fin n)) = singletonBits n a.1 :=
  List.ext_getElem (by simp [encodeFinsetFin_len, singletonBits]) fun i hi _ ↦ by
    simp only [encodeFinsetFin_len] at hi; simp [encodeFinsetFin_def, singletonBits, Fin.ext_iff]
private lemma encodeFinsetFin_erase_two {n : ℕ} (a b : Fin n) :
    encodeFinsetFin ((Finset.univ.erase a).erase b) = eraseTwoBits n a.1 b.1 :=
  List.ext_getElem (by simp [encodeFinsetFin_len, eraseTwoBits]) fun i hi _ ↦ by
    simp only [encodeFinsetFin_len] at hi
    simp only [encodeFinsetFin_def, eraseTwoBits, List.getElem_map, List.getElem_finRange,
      List.getElem_range, Finset.mem_erase, Finset.mem_univ, and_true, Bool.decide_and, ne_eq,
      Fin.ext_iff, Fin.val_cast]; rw [Bool.and_comm]
private lemma encodeFinsetFin_image_shift {n : ℕ} (S : Finset (Fin n)) (lo : ℕ) (hlo : lo ≤ 5) :
    encodeFinsetFin (S.image fun j : Fin n ↦
      (⟨lo * n + j.1, by nlinarith [j.2]⟩ : Fin (6 * n))) =
    List.replicate (lo * n) false ++ encodeFinsetFin S ++ List.replicate ((5 - lo) * n) false := by
  let f : Fin n → Fin (6 * n) := fun j ↦ ⟨lo * n + j.1, by nlinarith [j.2]⟩
  have hlen : 6 * n = lo * n + n + (5 - lo) * n := by
    have : lo + 1 + (5 - lo) = 6 := by omega
    nlinarith
  let L₁ := List.replicate (lo * n) false ++ encodeFinsetFin S
  have hL₁ : L₁.length = lo * n + n := by simp [L₁, encodeFinsetFin_len]
  refine List.ext_getElem (by simp [encodeFinsetFin_len]; omega) fun i hi _ ↦ ?_
  simp only [encodeFinsetFin_len] at hi
  rw [show (encodeFinsetFin (S.image f))[i]'(by simp [encodeFinsetFin_len, hi]) =
      decide ((⟨i, hi⟩ : Fin (6 * n)) ∈ S.image f) by simp [encodeFinsetFin_def]]
  by_cases h1 : i < lo * n
  · rw [List.getElem_append_left (by simp [encodeFinsetFin_len]; omega),
      List.getElem_append_left (by simp [h1]), List.getElem_replicate]
    simp only [decide_eq_false_iff_not, Finset.mem_image]; rintro ⟨j, _, hj⟩
    have := congrArg Fin.val hj; dsimp [f] at this; omega
  · by_cases h2 : i < lo * n + n
    · have hi1 : i < L₁.length := by omega
      have hi2 : (List.replicate (lo * n) false).length ≤ i := by simp; omega
      have hltS : i - (List.replicate (lo * n) false).length < (encodeFinsetFin S).length := by
        simp [encodeFinsetFin_len]; omega
      rw [List.getElem_append_left hi1, List.getElem_append_right hi2,
        show (encodeFinsetFin S)[i - (List.replicate (lo * n) false).length]'hltS =
          decide ((⟨i - lo * n, by omega⟩ : Fin n) ∈ S) by
          simp only [encodeFinsetFin_def, List.getElem_map, List.getElem_finRange]
          congr 2; ext; simp]
      simp only [decide_eq_decide, Finset.mem_image]
      refine ⟨fun ⟨j, hj, hjeq⟩ ↦ ?_,
        fun h ↦ ⟨⟨i - lo * n, by omega⟩, h, Fin.ext (by dsimp [f]; omega)⟩⟩
      have hv := congrArg Fin.val hjeq; dsimp [f] at hv
      rwa [show (⟨i - lo * n, by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)]
    · rw [List.getElem_append_right (by simp [encodeFinsetFin_len]; omega), List.getElem_replicate]
      simp only [decide_eq_false_iff_not, Finset.mem_image]; rintro ⟨j, _, hj⟩
      have := congrArg Fin.val hj; dsimp [f] at this; omega
private lemma encodeCITriple_shiftTriple {n : ℕ} (t : CITriple n) :
    encodeCITriple (shiftTriple t) =
    encodeFinsetFin t.A ++ List.replicate (6 * n) false ++ encodeFinsetFin t.B ++
      List.replicate (6 * n) false ++ encodeFinsetFin t.C ++ List.replicate (3 * n) false := by
  have hA : t.A.image (fun j ↦ (⟨j.1, by omega⟩ : Fin (6 * n))) =
      t.A.image (fun j ↦ (⟨0 * n + j.1, by omega⟩ : Fin (6 * n))) := by simp
  have hB : t.B.image (fun j ↦ (⟨n + j.1, by omega⟩ : Fin (6 * n))) =
      t.B.image (fun j ↦ (⟨1 * n + j.1, by omega⟩ : Fin (6 * n))) := by simp
  rw [encodeCITriple_def, shiftTriple_def, hA, hB, encodeFinsetFin_image_shift t.A 0 (by decide),
    encodeFinsetFin_image_shift t.B 1 (by decide), encodeFinsetFin_image_shift t.C 2 (by decide)]
  have e1 : List.replicate (5 * n) false ++ List.replicate n false =
      List.replicate (6 * n) false := by rw [← List.replicate_add]; congr 1; omega
  have e2 : List.replicate (4 * n) false ++ List.replicate (2 * n) false =
      List.replicate (6 * n) false := by rw [← List.replicate_add]; congr 1; omega
  simp only [Nat.zero_mul, List.replicate_zero, List.nil_append, Nat.one_mul, Nat.reduceSub]
  simp only [List.append_assoc] at *; simp only [← List.append_assoc, e1, e2]
private lemma encodeBinaryNatList_replicate_six (n : ℕ) (f : Fin n → ℕ) :
    encodeBinaryNatList ((List.finRange (6 * n)).map fun k ↦
      f ⟨k.1 % n, Nat.mod_lt _ (by have := k.2; omega)⟩) =
    let bs := encodeBinaryNatList ((List.finRange n).map f); bs ++ bs ++ bs ++ bs ++ bs ++ bs := by
  by_cases hn : n = 0; · subst hn; simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let g (m : ℕ) := (List.finRange m).map fun k ↦ f ⟨k.1 % n, Nat.mod_lt _ hnpos⟩
  have hstep : ∀ c, g (c * n + n) = g (c * n) ++ (List.finRange n).map f := fun c ↦
    List.ext_getElem (by simp [g]) fun i hi _ ↦ by
      simp only [g, List.length_map, List.length_finRange] at hi; by_cases ha : i < c * n
      · rw [List.getElem_append_left (by simp [g, ha])]; simp [g]
      · rw [List.getElem_append_right (by simp [g]; omega)]
        simp only [g, List.getElem_map, List.getElem_finRange, List.length_map,
          List.length_finRange]; congr 1; ext; dsimp
        have hsub : (i - c * n) % n = i - c * n := Nat.mod_eq_of_lt (by omega)
        calc i % n = (i - c * n + n * c) % n := by
              rw [Nat.mul_comm n c, Nat.sub_add_cancel (by omega)]
          _ = i - c * n := by rw [Nat.add_mul_mod_self_left, hsub]
  have h1 : g (6 * n) = (List.finRange n).map f ++ (List.finRange n).map f ++
      (List.finRange n).map f ++ (List.finRange n).map f ++ (List.finRange n).map f ++
      (List.finRange n).map f := by
    rw [show 6 * n = 5 * n + n by omega, hstep 5, show 5 * n = 4 * n + n by omega, hstep 4,
      show 4 * n = 3 * n + n by omega, hstep 3, show 3 * n = 2 * n + n by omega, hstep 2,
      show 2 * n = 1 * n + n by omega, hstep 1, show 1 * n = 0 * n + n by omega, hstep 0,
      show g (0 * n) = [] by simp [g], List.nil_append]
  change encodeBinaryNatList (g (6 * n)) = _; rw [h1]
  simp only [encodeBinaryNatList_def, List.flatMap_append, List.append_assoc]
private lemma encodeBoundedCIInst_disjointTransform (inst : BoundedCIInst) :
    encodeBoundedCIInst (reduceToDisjointCI inst) =
      disjointTransform (encodeBoundedCIInst inst) := by
  set L := encodeBoundedCIInst inst; set m := inst.numPremises; set n := inst.numVars
  let pL := (List.finRange m).flatMap fun i ↦ encodeCITriple (inst.premises i)
  let cL := encodeCITriple inst.conclusion
  let bL := encodeBinaryNatList ((List.finRange n).map fun j ↦ inst.bounds j)
  have hpLen : pL.length = m * (3 * n) := by
    simp only [pL, List.length_flatMap, encodeCITriple_len, List.map_const',
      List.length_finRange, List.sum_replicate, smul_eq_mul]; rfl
  have hcLen : cL.length = 3 * n := encodeCITriple_len inst.conclusion
  have hL : L = List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++
      pL ++ cL ++ bL := by
    simp only [L, encodeBoundedCIInst_def, pL, cL, bL, List.append_assoc]; rfl
  have hm : parseUnaryRun L 0 = m := parseUnaryRun_spec L 0 m
    (List.replicate n true ++ [false] ++ pL ++ cL ++ bL)
    (by simp only [List.drop_zero, hL, List.append_assoc])
  have hn : parseUnaryRun L (m + 1) = n := parseUnaryRun_spec L (m + 1) n (pL ++ cL ++ bL) (by
    rw [hL, show List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ pL ++
        cL ++ bL = (List.replicate m true ++ [false]) ++
        (List.replicate n true ++ [false] ++ (pL ++ cL ++ bL)) by simp only [List.append_assoc],
      List.drop_append, List.drop_of_length_le (by simp), List.nil_append,
      show (List.replicate m true ++ [false]).length = m + 1 by simp, Nat.sub_self, List.drop_zero])
  have hshift : ∀ (t : CITriple n) (off : ℕ) (r1 r2 : List Bool), r1.length = off →
      L = r1 ++ encodeCITriple t ++ r2 → shiftTripleBits L n off = encodeCITriple (shiftTriple t) :=
    fun t off r1 r2 hr1 ht ↦ by
      have ht' : L = r1 ++ (encodeFinsetFin t.A ++ encodeFinsetFin t.B ++ encodeFinsetFin t.C) ++
          r2 := by rwa [← encodeCITriple_def]
      have hA := sliceLen_encodeBoundedCIInst inst off n (encodeFinsetFin t.A)
        (encodeFinsetFin_len t.A) r1 (encodeFinsetFin t.B ++ encodeFinsetFin t.C ++ r2) hr1
        (by simpa [List.append_assoc] using ht')
      have hB := sliceLen_encodeBoundedCIInst inst (off + n) n (encodeFinsetFin t.B)
        (encodeFinsetFin_len t.B) (r1 ++ encodeFinsetFin t.A) (encodeFinsetFin t.C ++ r2)
        (by simp [hr1, encodeFinsetFin_len]) (by simpa [List.append_assoc] using ht')
      have hC := sliceLen_encodeBoundedCIInst inst (off + 2 * n) n (encodeFinsetFin t.C)
        (encodeFinsetFin_len t.C) (r1 ++ encodeFinsetFin t.A ++ encodeFinsetFin t.B) r2
        (by simp [hr1, encodeFinsetFin_len]; omega) (by simpa [List.append_assoc] using ht')
      rw [shiftTripleBits, hA, hB, hC, encodeCITriple_shiftTriple]
  have hpmap : ∀ (N : ℕ) (g : ℕ → List Bool),
      (List.finRange N).flatMap (fun i ↦ g i.1) = (List.range N).flatMap g := fun N g ↦ by
    have hmf : (List.finRange N).map Fin.val = List.range N :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [← hmf, List.flatMap_map]
  have hprems : ((List.finRange (18 * n + m)).flatMap fun k ↦
      encodeCITriple (disjointPremise inst k)) =
      (List.range (18 * n + m)).flatMap fun k ↦ disjointPremiseBits L m n k := by
    rw [← hpmap (18 * n + m) (disjointPremiseBits L m n)]
    refine List.flatMap_congr fun k _ ↦ ?_; dsimp only [disjointPremiseBits]
    by_cases h1 : k.1 < 12 * n
    · simp only [decide_eq_true h1, ↓reduceIte]; rw [disjointPremise_def, dite_eq_left h1]
      rw [eqresPremise_def]; dsimp only [eqresTripleBits]; have hn' : inst.numVars = n := rfl
      rcases show k.1 % 6 = 0 ∨ k.1 % 6 = 1 ∨ k.1 % 6 = 2 ∨ k.1 % 6 = 3 ∨ k.1 % 6 = 4 ∨
          k.1 % 6 = 5 by omega with hm | hm | hm | hm | hm | hm <;>
        · rw [encodeCITriple_def]; simp [hm, hn', encodeFinsetFin_singleton]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]; by_cases h2 : k.1 < 18 * n
      · simp only [decide_eq_true h2, ↓reduceIte]
        rw [disjointPremise_def, dite_eq_right h1, dite_eq_left h2, markovPremise_def]
        dsimp only [markovTripleBits]; have hn' : inst.numVars = n := rfl
        rcases show (k.1 - 12 * n) % 2 = 0 ∨ (k.1 - 12 * n) % 2 = 1 by omega with hm | hm <;>
          · rw [encodeCITriple_def]
            simp [hm, hn', encodeFinsetFin_singleton, encodeFinsetFin_erase_two]
      · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
        rw [disjointPremise_def, dite_eq_right h1, dite_eq_right h2]
        set q := k.1 - 18 * n; have hq : q < m := by omega
        let g := fun i ↦ if hi : i < m then encodeCITriple (inst.premises ⟨i, hi⟩) else []
        have hp_range : pL = (List.range m).flatMap g := by
          dsimp only [pL, g]; rw [← hpmap m g]; exact List.flatMap_congr fun i _ ↦ by simp [g]
        let pref := (List.range q).flatMap g
        let suff := ((List.range (m - 1 - q)).map fun i ↦ g (q + 1 + i)).flatten
        have hp_split : pL = pref ++ encodeCITriple (inst.premises ⟨q, hq⟩) ++ suff := by
          rw [hp_range, show m = (q + 1) + (m - 1 - q) by omega, List.range_add,
            List.flatMap_append, List.range_succ, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          simp only [g, dite_eq_left hq, pref, suff, List.flatMap_map, List.append_assoc]
          rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
        have hpref_len : pref.length = q * (3 * n) := by
          simp only [pref, List.length_flatMap]
          rw [List.map_congr_left (g := fun _ ↦ 3 * n) fun i hi ↦ by
            simp only [List.mem_range] at hi; have him : i < m := by omega
            change (if hi' : i < inst.numPremises then
              encodeCITriple (inst.premises ⟨i, hi'⟩) else []).length = 3 * n
            rw [dite_eq_left him, encodeCITriple_len]]
          simp
        exact (hshift (inst.premises ⟨q, hq⟩) (m + n + 2 + 3 * n * q)
          (List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ pref)
          (suff ++ cL ++ bL) (by simp [hpref_len]; ring)
          (by rw [hL, hp_split]; simp only [List.append_assoc])).symm
  have hconcl : shiftTripleBits L n (m + n + 2 + m * (3 * n)) =
      encodeCITriple (shiftTriple inst.conclusion) :=
    hshift inst.conclusion (m + n + 2 + m * (3 * n))
      (List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ pL) bL
      (by simp [hpLen]; omega) (by simpa [List.append_assoc] using hL)
  have hbs : sliceLen L (m + n + 2 + m * (3 * n) + 3 * n)
      (L.length - (m + n + 2 + m * (3 * n) + 3 * n)) = bL := by
    refine sliceLen_encodeBoundedCIInst inst _ _ bL ?_
      (List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++ pL ++ cL) []
      (by simp [hpLen, hcLen]; omega) (by simpa [List.append_assoc] using hL)
    rw [hL, List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append]; simp [hpLen, hcLen]; omega
  change encodeBoundedCIInst (reduceToDisjointCI inst) = disjointTransform L
  rw [disjointTransform, hm, hn, disjointTransformState, encodeBoundedCIInst_reduceToDisjointCI_eq,
    hprems, hconcl, hbs, encodeBinaryNatList_replicate_six n inst.bounds]
  simp only [List.append_assoc]; rfl

/-- Polynomial-time computability of `reduceToDisjointCI` under `encodeBoundedCIInst`. -/
theorem computableInPolyTime_reduceToDisjointCI :
    ComputableInPolyTime encodeBoundedCIInst encodeBoundedCIInst reduceToDisjointCI := by
  let encL : List Bool → List Bool := id
  let encSt := encodeProdList encL (encodeProdList unaryUnit unaryUnit)
  let encStK := encodeProdList encSt unaryUnit
  have hL : ComputableInPolyTime encSt encL (fun p : List Bool × (ℕ × ℕ) ↦ p.1) := p_fst
  have hm : ComputableInPolyTime encSt unaryUnit (fun p : List Bool × (ℕ × ℕ) ↦ p.2.1) :=
    p_snd.comp p_fst
  have hn : ComputableInPolyTime encSt unaryUnit (fun p : List Bool × (ℕ × ℕ) ↦ p.2.2) :=
    p_snd.comp p_snd
  have hSlice : ∀ {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {fL : β → List Bool}
      {foff flen : β → ℕ}, ComputableInPolyTime eb encL fL →
      ComputableInPolyTime eb unaryUnit foff → ComputableInPolyTime eb unaryUnit flen →
      ComputableInPolyTime eb encL (fun x ↦ sliceLen (fL x) (foff x) (flen x)) :=
    fun hfL hfoff hflen ↦ hflen.build_bool_list (c_bin computableInPolyTime_list_getD
      (p_fst.comp hfL) (p_add (p_fst.comp hfoff) p_snd))
  have hSing : ∀ {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {flen fidx : β → ℕ},
      ComputableInPolyTime eb unaryUnit flen → ComputableInPolyTime eb unaryUnit fidx →
      ComputableInPolyTime eb encL (fun x ↦ singletonBits (flen x) (fidx x)) :=
    fun hflen hfidx ↦ hflen.build_bool_list (p_eq p_snd (p_fst.comp hfidx))
  have hErase : ∀ {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {flen fa fb : β → ℕ},
      ComputableInPolyTime eb unaryUnit flen → ComputableInPolyTime eb unaryUnit fa →
      ComputableInPolyTime eb unaryUnit fb →
      ComputableInPolyTime eb encL (fun x ↦ eraseTwoBits (flen x) (fa x) (fb x)) :=
    fun hflen hfa hfb ↦ (hflen.build_bool_list
      (((p_eq p_snd (p_fst.comp hfa)).not).and ((p_eq p_snd (p_fst.comp hfb)).not))).of_eq
      fun x ↦ by simp [eraseTwoBits, decide_not]
  have hShift : ∀ {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {fL : β → List Bool}
      {fn foff : β → ℕ}, ComputableInPolyTime eb encL fL →
      ComputableInPolyTime eb unaryUnit fn → ComputableInPolyTime eb unaryUnit foff →
      ComputableInPolyTime eb encL (fun x ↦ shiftTripleBits (fL x) (fn x) (foff x)) :=
    fun hfL hfn hfoff ↦
      have h0 := p_rep (p_mul (p_const 6) hfn) (p_const false)
      p_app (p_app (p_app (p_app (p_app (hSlice hfL hfoff hfn) h0)
        (hSlice hfL (p_add hfoff hfn) hfn)) h0)
        (hSlice hfL (p_add hfoff (p_mul (p_const 2) hfn)) hfn))
        (p_rep (p_mul (p_const 3) hfn) (p_const false))
  have hLk : ComputableInPolyTime encStK encL (fun q ↦ q.1.1) := p_fst.comp hL
  have hmk : ComputableInPolyTime encStK unaryUnit (fun q ↦ q.1.2.1) := p_fst.comp hm
  have hnk : ComputableInPolyTime encStK unaryUnit (fun q ↦ q.1.2.2) := p_fst.comp hn
  have hkk : ComputableInPolyTime encStK unaryUnit (fun q ↦ q.2) := p_snd
  have hEqr : ComputableInPolyTime encStK encL (fun q ↦ eqresTripleBits q.1.2.2 q.2) := by
    let hi := c_bin computableInPolyTime_div_unary hkk (p_const 6)
    let hsub := c_bin computableInPolyTime_mod_unary hkk (p_const 6)
    let hm6 := p_mul (p_const 6) hnk; let ha := hi; let hb := p_add (p_mul (p_const 3) hnk) hi
    let hc := p_add hi hnk; let hd := p_add (p_mul (p_const 3) hnk) hc
    let tri {fa fb fc : (List Bool × (ℕ × ℕ)) × ℕ → ℕ}
        (hfa : ComputableInPolyTime encStK unaryUnit fa)
        (hfb : ComputableInPolyTime encStK unaryUnit fb)
        (hfc : ComputableInPolyTime encStK unaryUnit fc) :=
      p_app (p_app (hSing hm6 hfa) (hSing hm6 hfb)) (hSing hm6 hfc)
    exact ComputableInPolyTime.ite (p_eq hsub (p_const 0)) (tri ha hb hc)
      (ComputableInPolyTime.ite (p_eq hsub (p_const 1)) (tri hb hc ha)
      (ComputableInPolyTime.ite (p_eq hsub (p_const 2)) (tri hc ha hb)
      (ComputableInPolyTime.ite (p_eq hsub (p_const 3)) (tri ha hc hd)
      (ComputableInPolyTime.ite (p_eq hsub (p_const 4)) (tri hc hd ha) (tri hd ha hc)))))
  have hMkv : ComputableInPolyTime encStK encL (fun q ↦ markovTripleBits q.1.2.2 q.2) := by
    let hi := c_bin computableInPolyTime_div_unary hkk (p_const 2)
    let hsub := c_bin computableInPolyTime_mod_unary hkk (p_const 2)
    let hm6 := p_mul (p_const 6) hnk; let ha := hi; let hb := p_add (p_mul (p_const 3) hnk) hi
    exact ComputableInPolyTime.ite (p_eq hsub (p_const 0))
      (p_app (p_app (hSing hm6 ha) (hErase hm6 ha hb)) (hSing hm6 hb))
      (p_app (p_app (hSing hm6 hb) (hErase hm6 ha hb)) (hSing hm6 ha))
  have hPremK : ComputableInPolyTime encStK encL
      (fun q ↦ disjointPremiseBits q.1.1 q.1.2.1 q.1.2.2 q.2) :=
    ComputableInPolyTime.ite (c_bin computableInPolyTime_lt_unary hkk (p_mul (p_const 12) hnk)) hEqr
      (ComputableInPolyTime.ite (c_bin computableInPolyTime_lt_unary hkk (p_mul (p_const 18) hnk))
        ((p_fst.prodMk (p_sub hkk (p_mul (p_const 12) hnk))).comp hMkv)
        (hShift hLk hnk (p_add (p_add (p_add hmk hnk) (p_const 2))
          (p_mul (p_mul (p_const 3) hnk) (p_sub hkk (p_mul (p_const 18) hnk))))))
  have hm' := p_add (p_mul (p_const 18) hn) hm
  have hoffC := p_add (p_add (p_add hm hn) (p_const 2)) (p_mul hm (p_mul (p_const 3) hn))
  have hoffB := p_add hoffC (p_mul (p_const 3) hn)
  have hbs := hSlice hL hoffB (p_sub (hL.comp (computableInPolyTime_length encL)) hoffB)
  have hState : ComputableInPolyTime encSt encL disjointTransformState :=
    p_app (p_app (p_app (p_app (p_app (p_app (p_app (p_app (p_app (p_app (p_app
      (p_rep hm' (p_const true)) (p_const [false])) (p_rep (p_mul (p_const 6) hn) (p_const true)))
      (p_const [false])) (hm'.build_flatMap_bool hPremK)) (hShift hL hn hoffC))
      hbs) hbs) hbs) hbs) hbs) hbs
  have hm0 := p_parseUnaryRun (computableInPolyTime_id encL) (p_const 0)
  have hn0 := p_parseUnaryRun (computableInPolyTime_id encL) (p_add hm0 (p_const 1))
  exact (((computableInPolyTime_id encL).prodMk (hm0.prodMk hn0)).comp hState).reencode
    encodeBoundedCIInst_disjointTransform

/-- Polynomial-time many-one reduction from `boundedCILang` to `disjointBoundedCILang`
(`Section 6`). -/
theorem polyTimeManyOneReducible_boundedCI_disjoint :
    PolyTimeManyOneReducible encodeBoundedCIInst encodeBoundedCIInst
      boundedCILang disjointBoundedCILang := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨reduceToDisjointCI, computableInPolyTime_reduceToDisjointCI, fun inst ↦ ?_⟩
  rw [mem_disjointBoundedCILang_iff]
  exact ⟨fun h ↦ ⟨reduceToDisjointCI_isDisjoint inst,
      (mem_boundedCILang_iff_reduceToDisjointCI inst).1 h⟩,
    fun h ↦ (mem_boundedCILang_iff_reduceToDisjointCI inst).2 h.2⟩

/-- Polynomial-time many-one reduction from `constantBoundedCILang` to
`disjointConstantBoundedCILang` (`Section 6`). -/
theorem polyTimeManyOneReducible_constBoundedCI_disjoint :
    PolyTimeManyOneReducible encodeBoundedCIInst encodeBoundedCIInst
      constantBoundedCILang disjointConstantBoundedCILang := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨reduceToDisjointCI, computableInPolyTime_reduceToDisjointCI, fun inst ↦ ?_⟩
  rw [mem_constantBoundedCILang_iff, mem_disjointConstantBoundedCILang_iff]
  refine ⟨fun ⟨hc, hm⟩ ↦ ⟨reduceToDisjointCI_isDisjoint inst,
      reduceToDisjointCI_isConstantBounded inst hc,
      (mem_boundedCILang_iff_reduceToDisjointCI inst).1 hm⟩,
    fun ⟨_, hc', hm'⟩ ↦ ⟨fun j ↦ ?_, (mem_boundedCILang_iff_reduceToDisjointCI inst).2 hm'⟩⟩
  obtain ⟨k, hk⟩ := reduceToDisjointCI_bounds_mem_rev inst j; rw [← hk]; exact hc' k

end Papers.arxiv_2408_02550
