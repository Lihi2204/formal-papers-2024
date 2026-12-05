module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PartitionReduction

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Complexity Encoding Combinators and Binary Arithmetic Helpers

Shared polynomial-time binary encoding combinators, `encodeBinaryNatList` slicing lemmas, and
injectivity helpers used by `Papers.arxiv_2411_01370.KnapsackReduction` and
`Papers.arxiv_2411_01370.Complexity` for `arXiv:2411.01370v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01370.encodeBinaryNatList_append`,
  `Papers.arxiv_2411_01370.encodeBinaryNatList_flatMap`,
  `Papers.arxiv_2411_01370.append_eq_of_length_eq`,
  `Papers.arxiv_2411_01370.flatMap_eq_of_const_length`,
  `Papers.arxiv_2411_01370.list_finRange_map_eq_iff`: list and encoding injectivity helpers.
- `Papers.arxiv_2411_01370.nonnegRatTok`,
  `Papers.arxiv_2411_01370.signedRatTok`: canonical injective token encodings for rational
  numbers in `encodeBinaryNatList`.
- `Papers.arxiv_2411_01370.computableInPolyTime_encodeBinaryNat`,
  `Papers.arxiv_2411_01370.computableInPolyTime_encodeBinaryNatSingleton`,
  `Papers.arxiv_2411_01370.computableInPolyTime_slicePairStep`,
  `Papers.arxiv_2411_01370.computableInPolyTime_of_encode_eq`: polynomial-time binary list
  and integer encoding combinators.
-/

@[expose] public section

open scoped BigOperators
open Computability

namespace Papers.arxiv_2411_01370

lemma prodList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : ea a₁ = ea a₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  have hb : eb b₁ = eb b₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (hea ha) (heb hb)

lemma encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) =
      encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  rw [encodeBinaryNatList_def, encodeBinaryNatList_def, encodeBinaryNatList_def]
  exact List.flatMap_append ..

lemma encodeBinaryNatList_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    encodeBinaryNatList (l.flatMap g) =
      l.flatMap (fun x ↦ encodeBinaryNatList (g x)) := by
  rw [encodeBinaryNatList_def, List.flatMap_assoc]
  exact List.flatMap_congr fun _ _ ↦ (encodeBinaryNatList_def _).symm

lemma append_eq_of_length_eq {α : Type*} {l₁ l₂ r₁ r₂ : List α}
    (h : l₁ ++ l₂ = r₁ ++ r₂) (hlen : l₁.length = r₁.length) : l₁ = r₁ ∧ l₂ = r₂ := by
  induction l₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases r₁ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨hl, hr⟩ := ih htail (by simpa using hlen)
      exact ⟨congrArg (x :: ·) hl, hr⟩

lemma flatMap_eq_of_const_length {α β : Type*} {L : List α} {f g : α → List β} {m : ℕ}
    (hf : ∀ a ∈ L, (f a).length = m) (hg : ∀ a ∈ L, (g a).length = m)
    (heq : L.flatMap f = L.flatMap g) : ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => intro _ ha; exact (List.not_mem_nil ha).elim
  | cons a as ih =>
    simp only [List.flatMap_cons] at heq
    have hlen : (f a).length = (g a).length :=
      (hf a (List.mem_cons_self ..)).trans (hg a (List.mem_cons_self ..)).symm
    obtain ⟨hhead, htail⟩ := append_eq_of_length_eq heq hlen
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hhead
    · exact ih (fun b hb ↦ hf b (List.mem_cons_of_mem _ hb))
        (fun b hb ↦ hg b (List.mem_cons_of_mem _ hb)) htail x hx'

lemma list_finRange_map_eq_iff {n : ℕ} {α : Type*} (f g : Fin n → α) :
    (List.finRange n).map f = (List.finRange n).map g ↔ f = g := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hget := congrArg (fun l : List α ↦ l[i.val]?) h
  simpa [List.getElem?_eq_getElem, i.isLt] using hget

/-- Two-token natural-number pair `[q.num.toNat, q.den]` encoding a nonnegative rational `q`. -/
def nonnegRatTok (q : ℚ) : List ℕ :=
  [q.num.toNat, q.den]

lemma nonnegRatTok_length (q : ℚ) : (nonnegRatTok q).length = 2 := rfl

lemma nonnegRatTok_injective :
    ∀ {q₁ q₂ : ℚ}, 0 ≤ q₁ → 0 ≤ q₂ → nonnegRatTok q₁ = nonnegRatTok q₂ → q₁ = q₂ := by
  intro q₁ q₂ h₁ h₂ heq
  simp only [nonnegRatTok, List.cons.injEq, and_true] at heq
  have hn₁ : 0 ≤ q₁.num := Rat.num_nonneg.mpr h₁
  have hn₂ : 0 ≤ q₂.num := Rat.num_nonneg.mpr h₂
  have hnum : q₁.num = q₂.num := by omega
  rw [← q₁.num_divInt_den, ← q₂.num_divInt_den, hnum, heq.2]

/-- Three-token natural-number list `[sign, |q.num|, q.den]` encoding a signed rational `q`. -/
def signedRatTok (q : ℚ) : List ℕ :=
  [if 0 ≤ q then 1 else 0, q.num.natAbs, q.den]

lemma signedRatTok_length (q : ℚ) : (signedRatTok q).length = 3 := rfl

lemma signedRatTok_injective : Function.Injective signedRatTok := by
  intro q₁ q₂ heq
  simp only [signedRatTok, List.cons.injEq, and_true] at heq
  obtain ⟨hsgn, _, hden⟩ := heq
  have hnum : q₁.num = q₂.num := by
    by_cases h₁ : 0 ≤ q₁ <;> by_cases h₂ : 0 ≤ q₂
    · have hn₁ : 0 ≤ q₁.num := Rat.num_nonneg.mpr h₁
      have hn₂ : 0 ≤ q₂.num := Rat.num_nonneg.mpr h₂
      omega
    · simp [h₁, h₂] at hsgn
    · simp [h₁, h₂] at hsgn
    · have hn₁ : q₁.num < 0 := Rat.num_neg.mpr (lt_of_not_ge h₁)
      have hn₂ : q₂.num < 0 := Rat.num_neg.mpr (lt_of_not_ge h₂)
      omega
  rw [← q₁.num_divInt_den, ← q₂.num_divInt_den, hnum, hden]

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons
lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end PolyCombinators

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma encodeBinaryNat_eq_cons_nz (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private def binPairStep (p : ℕ × List Bool) : ℕ × List Bool :=
  if p.1 = 0 then (0, p.2) else (p.1 / 2, decide (p.1 % 2 = 1) :: p.2)

private lemma binPairStep_iter_snd (q : ℕ) (acc : List Bool) (j : ℕ) :
    (binPairStep^[j] (q, acc)).2 = (binPairStep^[j] (q, [])).2 ++ acc := by
  induction j generalizing q acc with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hq : q = 0
    · subst hq; simp only [binPairStep, ↓reduceIte]; exact ih 0 acc
    · simp only [binPairStep, hq, ↓reduceIte]
      rw [ih (q / 2) (decide (q % 2 = 1) :: acc), ih (q / 2) [decide (q % 2 = 1)],
        List.append_assoc, List.singleton_append]

private lemma binPairStep_iter_eq_encodeBinaryNat (k : ℕ) :
    ∀ j, k < 2 ^ j → (binPairStep^[j] (k, [])).2.reverse = encodeBinaryNat k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    intro j hj
    rcases eq_or_ne k 0 with rfl | hk
    · have hz : ∀ t, binPairStep^[t] (0, []) = (0, []) := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply]; simpa [binPairStep] using iht
      rw [hz j]; simp
    · cases j with
      | zero => simp at hj; omega
      | succ j' =>
        have hk2 : k / 2 < 2 ^ j' := by
          rw [pow_succ'] at hj; exact Nat.div_lt_of_lt_mul hj
        rw [Function.iterate_succ_apply]
        simp only [binPairStep, hk, ↓reduceIte]
        rw [binPairStep_iter_snd, List.reverse_append, List.reverse_singleton,
          List.singleton_append,
          ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)) j' hk2,
          ← encodeBinaryNat_eq_cons_nz k hk]

private lemma binPairStep_iter_bounds (k j : ℕ) :
    (binPairStep^[j] (k, [])).1 ≤ k ∧ (binPairStep^[j] (k, [])).2.length ≤ j := by
  suffices h : ∀ (q : ℕ) (acc : List Bool),
      (binPairStep^[j] (q, acc)).1 ≤ q ∧ (binPairStep^[j] (q, acc)).2.length ≤ acc.length + j by
    simpa using h k []
  induction j with
  | zero => intro q acc; exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    intro q acc
    rw [Function.iterate_succ_apply]
    by_cases hq : q = 0
    · subst hq; simp only [binPairStep, ↓reduceIte]
      have := ih 0 acc; exact ⟨this.1, by omega⟩
    · simp only [binPairStep, hq, ↓reduceIte]
      have hsub := ih (q / 2) (decide (q % 2 = 1) :: acc)
      simp only [List.length_cons] at hsub
      exact ⟨hsub.1.trans (Nat.div_le_self q 2), by omega⟩

lemma computableInPolyTime_encodeBinaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
  let eid := (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList unaryUnit unaryUnit) eid
  let qCount (st : List Bool) : ℕ :=
    ((List.range st.length).filter
      (fun i ↦ (List.range (i + 1)).all (fun t ↦ st.getD t false))).length
  let binStep (st : List Bool) : List Bool :=
    if qCount st = 0 then st
    else List.replicate (qCount st / 2) true ++ [false] ++ (decide (qCount st % 2 = 1) ::
      (List.range (st.length - (qCount st + 1))).map
        (fun idx ↦ st.getD (qCount st + 1 + idx) false))
  have hst : ComputableInPolyTime encStep eid (fun p : (ℕ × ℕ) × List Bool ↦ p.2) := psnd
  have hlen : ComputableInPolyTime encStep unaryUnit
      (fun p : (ℕ × ℕ) × List Bool ↦ p.2.length) :=
    hst.comp (computableInPolyTime_length eid)
  have hAll : ComputableInPolyTime (encodeProdList encStep unaryUnit) encodeBool
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦
        (List.range (q.2 + 1)).all (fun t ↦ q.1.2.getD t false)) :=
    (psnd.comp computableInPolyTime_succ_unary).forall_lt
      (pgetD ((pfst.comp pfst).comp hst) psnd)
  have hq : ComputableInPolyTime encStep unaryUnit (fun p : (ℕ × ℕ) × List Bool ↦ qCount p.2) :=
    hlen.count_lt hAll
  have hAcc : ComputableInPolyTime encStep eid (fun p : (ℕ × ℕ) × List Bool ↦
      (List.range (p.2.length - (qCount p.2 + 1))).map
        (fun idx ↦ p.2.getD (qCount p.2 + 1 + idx) false)) :=
    (psub hlen (padd hq (pconst 1))).build_bool_list
      (pgetD (pfst.comp hst) (padd (padd (pfst.comp hq) (pconst 1)) psnd))
  have hRepTrue : ComputableInPolyTime encStep eid
      (fun p : (ℕ × ℕ) × List Bool ↦ List.replicate (qCount p.2 / 2) true) :=
    ((pdiv hq (pconst 2)).prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hStep : ComputableInPolyTime encStep eid (fun p : (ℕ × ℕ) × List Bool ↦ binStep p.2) :=
    (ComputableInPolyTime.ite (peq hq (pconst 0)) hst
      (papp (papp hRepTrue (pconst [false]))
        (pcons (peq (pmod hq (pconst 2)) (pconst 1)) hAcc))).of_eq fun p ↦ by
          dsimp only [binStep]; by_cases h0 : qCount p.2 = 0 <;> simp [h0]
  have hInit : ComputableInPolyTime unaryUnit eid (fun k ↦ List.replicate k true ++ [false]) :=
    papp (((computableInPolyTime_id unaryUnit).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate) (pconst [false])
  have hqCount_eq : ∀ (q : ℕ) (acc : List Bool),
      qCount (List.replicate q true ++ [false] ++ acc) = q := fun q acc ↦ by
    let st := List.replicate q true ++ [false] ++ acc
    have hflt : (List.range st.length).filter
        (fun i ↦ (List.range (i + 1)).all (fun t ↦ st.getD t false)) =
        (List.range st.length).filter (fun i ↦ decide (i < q)) := by
      refine List.filter_congr fun i _ ↦ Bool.eq_iff_iff.mpr ?_
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · intro h
        by_contra hge
        have hq_lt : q < i + 1 := by omega
        have hget := h q hq_lt
        have hfalse : st.getD q false = false := by
          rw [List.getD_eq_getElem?_getD]
          dsimp only [st]
          rw [List.append_assoc, List.singleton_append, List.getElem?_append_right (by simp)]
          simp
        rw [hfalse] at hget
        exact Bool.noConfusion hget
      · intro hi t ht
        have htq : t < q := by omega
        rw [List.getD_eq_getElem?_getD]
        dsimp only [st]
        rw [List.append_assoc, List.getElem?_append_left (by simp [htq]),
          List.getElem?_eq_getElem (by simp [htq]), List.getElem_replicate]
        rfl
    have hcnt : ∀ (n v : ℕ), v ≤ n →
        ((List.range n).filter (fun i ↦ decide (i < v))).length = v := by
      intro n v hvn
      induction n with
      | zero => simp [show v = 0 by omega]
      | succ n ihn =>
        by_cases hle : v ≤ n
        · simp [List.range_succ, List.filter_append, ihn hle, show ¬ n < v by omega]
        · obtain rfl : v = n + 1 := by omega
          rw [List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (List.mem_range.mp hi),
            List.length_range]
    have hqle : q ≤ st.length := by simp [st]
    exact (congrArg List.length hflt).trans (hcnt st.length q hqle)
  have hBinStep_eq : ∀ (q : ℕ) (acc : List Bool),
      binStep (List.replicate q true ++ [false] ++ acc) =
        List.replicate (binPairStep (q, acc)).1 true ++ [false] ++ (binPairStep (q, acc)).2 := by
    intro q acc
    dsimp only [binStep, binPairStep]
    rw [hqCount_eq q acc]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · simp only [hq0, ↓reduceIte]
      have hlen_st : (List.replicate q true ++ [false] ++ acc).length - (q + 1) = acc.length := by
        simp; omega
      have hmap : (List.range ((List.replicate q true ++ [false] ++ acc).length - (q + 1))).map
          (fun idx ↦ (List.replicate q true ++ [false] ++ acc).getD (q + 1 + idx) false) = acc := by
        rw [hlen_st]
        refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
        have hidx' : idx < acc.length := by simpa using hidx
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.append_assoc,
          List.singleton_append, List.getElem?_append_right (by simp; omega),
          List.length_replicate]
        rw [show q + 1 + idx - q = idx + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hidx']
        rfl
      rw [hmap]
  have hInv : ∀ k j,
      iterUnary (fun p ↦ binStep p.2) (fun n ↦ List.replicate n true ++ [false]) k j =
      List.replicate (binPairStep^[j] (k, [])).1 true ++ [false] ++
        (binPairStep^[j] (k, [])).2 := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ, ih, hBinStep_eq, Function.iterate_succ_apply']
  have hIter := (computableInPolyTime_id unaryUnit).iterate_unary hInit hStep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun k j hj ↦ by
      rw [hInv k j]
      have hb := binPairStep_iter_bounds k j
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        length_unaryUnit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, id_eq] at hj ⊢
      omega
  exact ((hIter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq
    fun k ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [hInv k k]
      have htail : (List.replicate (binPairStep^[k] (k, [])).1 true ++ [false] ++
          (binPairStep^[k] (k, [])).2).tail = (binPairStep^[k] (k, [])).2 := by
        have hklt : k < 2 ^ k := Nat.lt_two_pow_self
        have hz : (binPairStep^[k] (k, [])).1 = 0 := by
          suffices hq : ∀ (m q : ℕ) (acc : List Bool), q < 2 ^ m →
              (binPairStep^[m] (q, acc)).1 = 0 from hq k k [] hklt
          intro m; induction m with
          | zero =>
            intro q _ hq
            have hq0 : q = 0 := by simpa only [pow_zero] using Nat.lt_one_iff.mp hq
            rw [hq0]; rfl
          | succ m ihm =>
            intro q acc hq
            rw [Function.iterate_succ_apply]
            by_cases hq0 : q = 0
            · subst hq0; exact ihm 0 acc (by positivity)
            · simp only [binPairStep, hq0, ↓reduceIte]
              exact ihm (q / 2) _ (by rw [pow_succ'] at hq; exact Nat.div_lt_of_lt_mul hq)
        rw [hz]; rfl
      rw [htail]
      exact binPairStep_iter_eq_encodeBinaryNat k k Nat.lt_two_pow_self

lemma computableInPolyTime_encodeBinaryNatSingleton :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n ↦ encodeBinaryNatList [n]) := by
  let eid := (id : List Bool → List Bool)
  have hbin := computableInPolyTime_encodeBinaryNat
  have hdoub : ComputableInPolyTime unaryUnit eid
      (fun n ↦ (encodeBinaryNat n).flatMap (fun b ↦ [true, b])) := by
    refine ((hbin.comp (computableInPolyTime_length eid)).build_flatMap_bool
      (papp (pconst [true])
        ((pgetD (pfst.comp hbin) psnd).comp
          computableInPolyTime_list_encodeBool_to_list))).of_eq fun n ↦ ?_
    have hL : encodeBinaryNat n = (List.range (encodeBinaryNat n).length).map
        (fun i ↦ (encodeBinaryNat n).getD i false) :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    conv_rhs => rw [hL, List.flatMap_map]
    rfl
  exact (papp hdoub (pconst [false, false])).of_eq fun n ↦ by simp

lemma encodeBinaryNatList_cons (d : ℕ) (ds : List ℕ) :
    encodeBinaryNatList (d :: ds) =
      (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false] ++
        encodeBinaryNatList ds := by
  simp [encodeBinaryNatList_def, List.append_assoc]

/-- Number of `[false, false]` delimiter pairs strictly preceding pair index `p` in `L`. -/
def delimBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD (2 * q) false))).length

private lemma pair_enc_len_even (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega

private lemma pair_enc_len_cons (d : ℕ) (ds : List ℕ) :
    (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev := pair_enc_len_even ds
  rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega

private lemma getD_enc_cons_pair (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => simp | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private lemma delimBefore_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, delimBefore (encodeBinaryNatList (d :: ds)) p = 0) ∧
    (∀ q, delimBefore (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + delimBefore (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  have h0 : ∀ p ≤ m, delimBefore L p = 0 := fun p hp ↦ by
    rw [delimBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq
    have hqm : q < m := (List.mem_range.mp hq).trans_le hp
    rw [((getD_enc_cons_pair d ds q).1 hqm).1]; simp
  refine ⟨h0, fun q ↦ ?_⟩
  rw [delimBefore, list_range_add (m + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range m).filter (fun i ↦ !(L.getD (2 * i) false))).length = 0 := h0 m le_rfl
  have h2 : ([m].filter (fun i ↦ !(L.getD (2 * i) false))).length = 1 := by
    have hm_false : L.getD (2 * m) false = false := (getD_enc_cons_pair d ds 0).2.1
    rw [List.filter_cons, List.filter_nil, hm_false]
    rfl
  have h3 : (((List.range q).map (m + 1 + ·)).filter
      (fun i ↦ !(L.getD (2 * i) false))).length = delimBefore (encodeBinaryNatList ds) q := by
    rw [List.filter_map, List.length_map, delimBefore]
    congr 1
    exact List.filter_congr fun i _ ↦ by
      dsimp only [Function.comp_def, L]; rw [(getD_enc_cons_pair d ds i).2.2.2.1]
  change ((List.range m).filter (fun i ↦ !(L.getD (2 * i) false))).length +
      ([m].filter (fun i ↦ !(L.getD (2 * i) false))).length +
      (((List.range q).map (m + 1 + ·)).filter (fun i ↦ !(L.getD (2 * i) false))).length =
    1 + delimBefore (encodeBinaryNatList ds) q
  rw [h1, h2, h3]

/-- Single-pair slicing step copying encoded bits in token range `[a, b)` and optionally inserting
an encoded `1` token after each delimiter. -/
def slicePairStep (ins : Bool) (L : List Bool) (a b p : ℕ) : List Bool :=
  if a ≤ delimBefore L p && delimBefore L p < b then
    if L.getD (2 * p) false then [true, L.getD (2 * p + 1) false]
    else if ins then [false, false, true, true, false, false] else [false, false]
  else []

lemma flatMap_slicePairStep_eq (ins : Bool) (ds : List ℕ) (a b : ℕ) :
    (List.range ((encodeBinaryNatList ds).length / 2)).flatMap
        (slicePairStep ins (encodeBinaryNatList ds) a b) =
      encodeBinaryNatList
        (((ds.drop a).take (b - a)).flatMap fun d ↦ if ins then [d, 1] else [d]) := by
  induction ds generalizing a b with
  | nil => simp
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let B' := (encodeBinaryNatList ds).length / 2
    let L := encodeBinaryNatList (d :: ds)
    rw [pair_enc_len_cons d ds, list_range_add (m + 1) B', List.range_succ,
      List.flatMap_append, List.flatMap_append]
    have htail : ((List.range B').map (m + 1 + ·)).flatMap (slicePairStep ins L a b) =
        (List.range B').flatMap (slicePairStep ins (encodeBinaryNatList ds) (a - 1) (b - 1)) := by
      rw [List.flatMap_map]
      refine List.flatMap_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def, slicePairStep, L]
      rw [(delimBefore_cons d ds).2 q, (getD_enc_cons_pair d ds q).2.2.2.1,
        (getD_enc_cons_pair d ds q).2.2.2.2]
      have hcond : (a ≤ 1 + delimBefore (encodeBinaryNatList ds) q ∧
            1 + delimBefore (encodeBinaryNatList ds) q < b) ↔
          (a - 1 ≤ delimBefore (encodeBinaryNatList ds) q ∧
            delimBefore (encodeBinaryNatList ds) q < b - 1) := by omega
      by_cases h1 : a ≤ 1 + delimBefore (encodeBinaryNatList ds) q ∧
          1 + delimBefore (encodeBinaryNatList ds) q < b
      · have h2 := hcond.mp h1
        have hb1 : (decide (a ≤ 1 + delimBefore (encodeBinaryNatList ds) q) &&
            decide (1 + delimBefore (encodeBinaryNatList ds) q < b)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1
        have hb2 : (decide (a - 1 ≤ delimBefore (encodeBinaryNatList ds) q) &&
            decide (delimBefore (encodeBinaryNatList ds) q < b - 1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
        rw [ite_eq_left hb1]
        symm
        rw [ite_eq_left hb2]
      · have h2 : ¬ (a - 1 ≤ delimBefore (encodeBinaryNatList ds) q ∧
            delimBefore (encodeBinaryNatList ds) q < b - 1) := mt hcond.mpr h1
        rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2)]
    rw [htail, ih (a - 1) (b - 1)]
    have hpref : (List.range m).flatMap (slicePairStep ins L a b) ++
        [m].flatMap (slicePairStep ins L a b) =
        if a = 0 ∧ 0 < b then encodeBinaryNatList (if ins then [d, 1] else [d]) else [] := by
      by_cases hab : a = 0 ∧ 0 < b
      · rw [ite_eq_left hab]
        have h1 : (List.range m).flatMap (slicePairStep ins L a b) =
            (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) := by
          have hd_map : encodeBinaryNat d =
              (List.range m).map (fun p ↦ (encodeBinaryNat d).getD p false) :=
            List.ext_getElem (by simp [m]) fun p hp _ ↦ by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
          conv_rhs => rw [hd_map, List.flatMap_map]
          refine List.flatMap_congr fun p hp ↦ ?_
          have hpm : p < m := List.mem_range.mp hp
          dsimp only [Function.comp_def, slicePairStep, L]
          rw [(delimBefore_cons d ds).1 p hpm.le, ((getD_enc_cons_pair d ds p).1 hpm).1,
            ((getD_enc_cons_pair d ds p).1 hpm).2]
          simp [hab.1, hab.2]
        have h2 : [m].flatMap (slicePairStep ins L a b) =
            if ins then [false, false, true, true, false, false] else [false, false] := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, slicePairStep, L]
          rw [(delimBefore_cons d ds).1 m le_rfl, (getD_enc_cons_pair d ds 0).2.1]
          simp [hab.1, hab.2]
        rw [h1, h2]
        cases ins <;> simp [encodeBinaryNat_def, Nat.one_bits, List.append_assoc]
      · rw [ite_eq_right hab]
        have h1 : (List.range m).flatMap (slicePairStep ins L a b) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro p hp
          have hpm : p < m := List.mem_range.mp hp
          simp only [slicePairStep, L, (delimBefore_cons d ds).1 p hpm.le]
          rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
        have h2 : [m].flatMap (slicePairStep ins L a b) = [] := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, slicePairStep, L,
            (delimBefore_cons d ds).1 m le_rfl]
          rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
        rw [h1, h2, List.append_nil]
    rw [hpref]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b' =>
        simp only [Nat.zero_lt_succ, and_self, ↓reduceIte, List.drop_zero, Nat.sub_zero,
          List.take_succ_cons, List.flatMap_cons, encodeBinaryNatList_append]
        rfl
    | succ a' =>
      simp only [Nat.add_one_ne_zero, false_and, ↓reduceIte, List.nil_append, List.drop_succ_cons,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero, show b - 1 - a' = b - (a' + 1) by omega]

lemma computableInPolyTime_slicePairStep {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (ins : Bool) {fL : α → List Bool} {fa fb : α → ℕ}
    (hfL : ComputableInPolyTime ea id fL)
    (hfa : ComputableInPolyTime ea unaryUnit fa)
    (hfb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦
        (List.range ((fL x).length / 2)).flatMap (slicePairStep ins (fL x) (fa x) (fb x))) := by
  let eid := (id : List Bool → List Bool)
  let encP := encodeProdList ea unaryUnit
  have hB : ComputableInPolyTime ea unaryUnit (fun x ↦ (fL x).length / 2) :=
    pdiv (hfL.comp (computableInPolyTime_length eid)) (pconst 2)
  have hDelim : ComputableInPolyTime encP unaryUnit (fun q : α × ℕ ↦ delimBefore (fL q.1) q.2) :=
    psnd.count_lt (pgetD ((pfst.comp pfst).comp hfL) (pmul (pconst 2) psnd)).not
  have hCond : ComputableInPolyTime encP encodeBool
      (fun q : α × ℕ ↦ decide (fa q.1 ≤ delimBefore (fL q.1) q.2) &&
        decide (delimBefore (fL q.1) q.2 < fb q.1)) :=
    (ple (pfst.comp hfa) hDelim).and (plt hDelim (pfst.comp hfb))
  have hBit0 := pgetD (pfst.comp hfL) (pmul (pconst 2) psnd)
  have hBit1 := pgetD (pfst.comp hfL) (padd (pmul (pconst 2) psnd) (pconst 1))
  have hTrueBranch : ComputableInPolyTime encP eid
      (fun q : α × ℕ ↦ [true, (fL q.1).getD (2 * q.2 + 1) false]) :=
    pcons (pconst true) (hBit1.comp computableInPolyTime_list_encodeBool_to_list)
  have hFalseBranch : ComputableInPolyTime encP eid
      (fun _ : α × ℕ ↦ if ins then [false, false, true, true, false, false] else [false, false]) :=
    pconst _
  have hBody : ComputableInPolyTime encP eid
      (fun q : α × ℕ ↦ slicePairStep ins (fL q.1) (fa q.1) (fb q.1) q.2) :=
    ComputableInPolyTime.ite hCond
      (ComputableInPolyTime.ite hBit0 hTrueBranch hFalseBranch) (pconst [])
  exact hB.build_flatMap_bool hBody

/-- Fixed-width `r`-bit little-endian binary representation of `v mod 2^r`. -/
def twoPowBits (r v : ℕ) : List Bool :=
  (List.range r).map fun p ↦ decide ((v / 2 ^ p) % 2 = 1)

/-- Pair-encoded `r`-bit binary digit `[true, b₀, true, b₁, ...]` for `encodeBinaryNatList`. -/
def encodeTwoPowDigit (r v : ℕ) : List Bool :=
  (List.range r).flatMap fun p ↦ [true, decide ((v / 2 ^ p) % 2 = 1)]

/-- Base-`2^r` integer with top sentinel digit `c` at position `k` and low digits
`f 0, ..., f (k - 1)`. -/
def baseTwoPowTop (r c k : ℕ) (f : ℕ → ℕ) : ℕ :=
  c * (2 ^ r) ^ k + ∑ d ∈ Finset.range k, f d * (2 ^ r) ^ d

/-- Unfolding formula for `baseTwoPowTop`. -/
lemma baseTwoPowTop_def (r c k : ℕ) (f : ℕ → ℕ) :
    baseTwoPowTop r c k f = c * (2 ^ r) ^ k + ∑ d ∈ Finset.range k, f d * (2 ^ r) ^ d := rfl

private lemma list_range_succ_shift (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.cons_append]

lemma encodeBinaryNat_mul_two_pow_add (r q v : ℕ) (hq : q ≠ 0) (hv : v < 2 ^ r) :
    encodeBinaryNat (2 ^ r * q + v) = twoPowBits r v ++ encodeBinaryNat q := by
  induction r generalizing v with
  | zero =>
    have hv0 : v = 0 := by simpa using hv
    subst hv0
    simp [twoPowBits]
  | succ r ih =>
    have hnz : 2 ^ (r + 1) * q + v ≠ 0 := by
      have hpos : 0 < 2 ^ (r + 1) := by positivity
      have hqpos : 0 < q := Nat.pos_of_ne_zero hq
      nlinarith
    have hdiv : (2 ^ (r + 1) * q + v) / 2 = 2 ^ r * q + v / 2 := by
      rw [pow_succ', mul_assoc]; omega
    have hmod : (2 ^ (r + 1) * q + v) % 2 = v % 2 := by
      rw [pow_succ', mul_assoc]; omega
    have hv2 : v / 2 < 2 ^ r := by rw [pow_succ'] at hv; omega
    rw [encodeBinaryNat_eq_cons_nz _ hnz, hmod, hdiv, ih (v / 2) hv2]
    dsimp only [twoPowBits]
    rw [list_range_succ_shift r, List.map_cons, List.cons_append, List.map_map]
    simp [Function.comp_def, pow_succ', Nat.div_div_eq_div_mul, mul_comm 2]

lemma encodeBinaryNat_baseTwoPowTop (r c k : ℕ) (hc : c ≠ 0) (f : ℕ → ℕ)
    (hf : ∀ d < k, f d < 2 ^ r) :
    encodeBinaryNat (baseTwoPowTop r c k f) =
      (List.range k).flatMap (fun d ↦ twoPowBits r (f d)) ++ encodeBinaryNat c := by
  induction k generalizing f with
  | zero =>
    simp [baseTwoPowTop]
  | succ k ih =>
    have hsplit : baseTwoPowTop r c (k + 1) f =
        2 ^ r * baseTwoPowTop r c k (fun d ↦ f (d + 1)) + f 0 := by
      simp only [baseTwoPowTop, pow_succ', Finset.sum_range_succ', pow_zero, mul_one, mul_add,
        Finset.mul_sum]
      have h1 : 2 ^ r * (c * (2 ^ r) ^ k) = c * (2 ^ r * (2 ^ r) ^ k) := by ring
      have h2 : ∑ x ∈ Finset.range k, 2 ^ r * (f (x + 1) * (2 ^ r) ^ x) =
          ∑ x ∈ Finset.range k, f (x + 1) * (2 ^ r * (2 ^ r) ^ x) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      omega
    have hpos : baseTwoPowTop r c k (fun d ↦ f (d + 1)) ≠ 0 := by
      have hp : 0 < c * (2 ^ r) ^ k := Nat.mul_pos (Nat.pos_of_ne_zero hc) (by positivity)
      dsimp only [baseTwoPowTop]; omega
    rw [hsplit, encodeBinaryNat_mul_two_pow_add r _ _ hpos (hf 0 (Nat.zero_lt_succ k)),
      ih (fun d ↦ f (d + 1)) (fun d hd ↦ hf (d + 1) (by omega)), list_range_succ_shift k,
      List.flatMap_cons, List.flatMap_map, List.append_assoc]

lemma encodeBinaryNatList_singleton_baseTwoPowTop (r c k : ℕ) (hc : c ≠ 0) (f : ℕ → ℕ)
    (hf : ∀ d < k, f d < 2 ^ r) :
    encodeBinaryNatList [baseTwoPowTop r c k f] =
      (List.range k).flatMap (fun d ↦ encodeTwoPowDigit r (f d)) ++
        (encodeBinaryNat c).flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil,
    encodeBinaryNat_baseTwoPowTop r c k hc f hf, List.flatMap_append, List.flatMap_assoc,
    List.append_assoc]
  have hfm : ∀ d, (twoPowBits r (f d)).flatMap (fun b ↦ [true, b]) = encodeTwoPowDigit r (f d) :=
    fun d ↦ by simp [twoPowBits, encodeTwoPowDigit, List.flatMap_map]
  simp only [hfm, List.append_assoc]

lemma computableInPolyTime_pow2_div {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fv fp : α → ℕ}
    (hfv : ComputableInPolyTime ea unaryUnit fv)
    (hfp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fv x / 2 ^ fp x) := by
  let eid := (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList ea unaryUnit) eid
  have hInit : ComputableInPolyTime ea eid (fun x ↦ List.replicate (fv x) true) :=
    (hfv.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hStep : ComputableInPolyTime encS eid (fun s : (α × ℕ) × List Bool ↦
      List.replicate (s.2.length / 2) true) :=
    ((pdiv (psnd.comp (computableInPolyTime_length eid)) (pconst 2)).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hInv : ∀ x k,
      iterUnary (fun s ↦ List.replicate (s.2.length / 2) true)
        (fun x ↦ List.replicate (fv x) true) x k =
      List.replicate (fv x / 2 ^ k) true := fun x k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih, List.length_replicate, pow_succ', Nat.div_div_eq_div_mul, mul_comm 2]
  rcases hfv.exists_output_length_poly with ⟨Bv, hBv⟩
  have hIter := hfp.iterate_unary hInit hStep Bv fun x j _ ↦ by
    rw [hInv x j, List.length_replicate]
    exact (Nat.div_le_self _ _).trans (by simpa [length_unaryUnit] using hBv x)
  exact (hIter.comp (computableInPolyTime_length eid)).of_eq fun x ↦ by
    dsimp only [Function.comp_apply, eid, id_eq]
    rw [hInv x (fp x), List.length_replicate]

lemma computableInPolyTime_encodeTwoPowDigit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fr fv : α → ℕ}
    (hfr : ComputableInPolyTime ea unaryUnit fr)
    (hfv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeTwoPowDigit (fr x) (fv x)) := by
  let eid := (id : List Bool → List Bool)
  let hdiv := computableInPolyTime_pow2_div (pfst.comp hfv) psnd
  have hbit : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ decide ((fv q.1 / 2 ^ q.2) % 2 = 1)) :=
    peq (pmod hdiv (pconst 2)) (pconst 1)
  exact hfr.build_flatMap_bool (pcons (pconst true) (pcons hbit (pconst (eb := eid) [])))

/-- Transfer polynomial-time computability from an explicit tape-output function `g` to `f` when
`eb (f x) = g x` pointwise. -/
lemma computableInPolyTime_of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

end Papers.arxiv_2411_01370
