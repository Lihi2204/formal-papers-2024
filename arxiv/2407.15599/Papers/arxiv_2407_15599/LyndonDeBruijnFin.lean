module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15599.LyndonWords

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop

/-!
# Fredricksen–Maiorana Construction on Finite Alphabets `Fin σ`

Block-indexing API for `lyndonDeBruijn` and the Fredricksen–Maiorana injectivity proof on
`Fin σ` (`σ ≥ 2`, `k ≥ 2`) supporting Lemma `lemma:dBLyndon` (`main.tex:808-810`) and the prime
de Bruijn attractor theorem (`main.tex:856-876`) of Philip Whittington,
*"Online String Attractors"* (`arXiv:2407.15599`).

## Main definitions

* `Papers.arxiv_2407_15599.lyndonBlockStart`: 0-based start position of the `i`-th Lyndon word
  in `lyndonDeBruijn α k`.

## Main results

* `Papers.arxiv_2407_15599.lyndonWordsOfDiv_zero_eq`,
  `Papers.arxiv_2407_15599.lyndonWordsOfDiv_pen_eq`,
  `Papers.arxiv_2407_15599.lyndonWordsOfDiv_last_eq`: boundary Lyndon words of `L(k, Fin σ)`.
* `Papers.arxiv_2407_15599.isDeBruijnSeq_lyndonDeBruijn_fin`: `lyndonDeBruijn (Fin σ) k` is a
  de Bruijn sequence of order `k` for `σ ≥ 2, k ≥ 2`.
-/

namespace Papers.arxiv_2407_15599

public section

section BlockStructure

/-- Starting 0-based position of the `i`-th Lyndon word in `lyndonDeBruijn α k`. -/
def lyndonBlockStart (α : Type*) [Fintype α] [LinearOrder α] (k i : ℕ) : ℕ :=
  ((lyndonWordsOfDiv α k).take i).flatten.length

variable {α : Type*} [Fintype α] [LinearOrder α]

theorem lyndonBlockStart_zero (k : ℕ) : lyndonBlockStart α k 0 = 0 := by
  simp [lyndonBlockStart]

theorem lyndonBlockStart_length (k : ℕ) :
    lyndonBlockStart α k (lyndonWordsOfDiv α k).length = (lyndonDeBruijn α k).length := by
  simp [lyndonBlockStart, lyndonDeBruijn_eq_flatten]

theorem lyndonBlockStart_succ {k i : ℕ} (hi : i < (lyndonWordsOfDiv α k).length) :
    lyndonBlockStart α k (i + 1) =
      lyndonBlockStart α k i + (lyndonWordsOfDiv α k)[i].length := by
  simp only [lyndonBlockStart, List.take_succ_eq_append_getElem hi, List.flatten_append,
    List.flatten_singleton, List.length_append]

theorem lyndonBlockStart_mono (k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    lyndonBlockStart α k i ≤ lyndonBlockStart α k j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < (lyndonWordsOfDiv α k).length
    · rw [lyndonBlockStart_succ hm]; omega
    · have h1 : (lyndonWordsOfDiv α k).take (m + 1) = lyndonWordsOfDiv α k :=
        List.take_of_length_le (by omega)
      have h2 : (lyndonWordsOfDiv α k).take m = lyndonWordsOfDiv α k :=
        List.take_of_length_le (by omega)
      simp only [lyndonBlockStart, h1, h2] at ih ⊢; exact ih

theorem lyndonDeBruijn_block_getElem {k i j : ℕ} (hi : i < (lyndonWordsOfDiv α k).length)
    (hj : j < (lyndonWordsOfDiv α k)[i].length) :
    (lyndonDeBruijn α k)[lyndonBlockStart α k i + j]'(by
      have hle := lyndonBlockStart_mono (α := α) k (show i + 1 ≤ (lyndonWordsOfDiv α k).length by
        omega)
      rw [lyndonBlockStart_succ hi, lyndonBlockStart_length] at hle; omega) =
      (lyndonWordsOfDiv α k)[i][j] := by
  have h1 : lyndonWordsOfDiv α k = (lyndonWordsOfDiv α k).take i ++
      (lyndonWordsOfDiv α k)[i] :: (lyndonWordsOfDiv α k).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (lyndonWordsOfDiv α k)]
    rw [List.drop_eq_getElem_cons hi]
  have hsplit : lyndonDeBruijn α k = ((lyndonWordsOfDiv α k).take i).flatten ++
      (lyndonWordsOfDiv α k)[i] ++ ((lyndonWordsOfDiv α k).drop (i + 1)).flatten := by
    conv_lhs =>
      rw [lyndonDeBruijn_eq_flatten, h1, List.flatten_append, List.flatten_cons,
        ← List.append_assoc]
  have hle := lyndonBlockStart_mono (α := α) k (show i + 1 ≤ (lyndonWordsOfDiv α k).length by omega)
  rw [lyndonBlockStart_succ hi, lyndonBlockStart_length] at hle
  have hget := congrArg (fun l : List α ↦ l[lyndonBlockStart α k i + j]?) hsplit
  rw [List.getElem?_eq_getElem (by omega), List.append_assoc,
    List.getElem?_append_right (by simp [lyndonBlockStart]),
    show lyndonBlockStart α k i + j - ((lyndonWordsOfDiv α k).take i).flatten.length = j by
      simp [lyndonBlockStart],
    List.getElem?_append_left hj, List.getElem?_eq_getElem hj] at hget
  exact Option.some.inj hget

theorem exists_lyndonBlock_of_lt {k p : ℕ} (hp : p < (lyndonDeBruijn α k).length) :
    ∃ (i : ℕ) (hi : i < (lyndonWordsOfDiv α k).length) (j : ℕ),
      j < (lyndonWordsOfDiv α k)[i].length ∧ p = lyndonBlockStart α k i + j := by
  have hL_pos : 0 < (lyndonWordsOfDiv α k).length := by
    by_contra h0
    have hnil : lyndonWordsOfDiv α k = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : (lyndonDeBruijn α k).length = 0 := by simp [lyndonDeBruijn_eq_flatten, hnil]
    omega
  have hex : ∃ i, i < (lyndonWordsOfDiv α k).length ∧ p < lyndonBlockStart α k (i + 1) :=
    ⟨(lyndonWordsOfDiv α k).length - 1, by omega, by
      rw [show (lyndonWordsOfDiv α k).length - 1 + 1 = (lyndonWordsOfDiv α k).length by omega,
        lyndonBlockStart_length]
      exact hp⟩
  classical
  let i := Nat.find hex
  have hi_spec : i < (lyndonWordsOfDiv α k).length ∧ p < lyndonBlockStart α k (i + 1) :=
    Nat.find_spec hex
  have hlo : lyndonBlockStart α k i ≤ p := by
    cases hi0 : i with
    | zero => rw [lyndonBlockStart_zero]; exact Nat.zero_le p
    | succ m =>
      have hmin := Nat.find_min hex (show m < i by omega)
      push Not at hmin
      exact hmin (by omega)
  have hsucc := lyndonBlockStart_succ hi_spec.1
  exact ⟨i, hi_spec.1, p - lyndonBlockStart α k i, by omega, by omega⟩

end BlockStructure

section FinLyndonStructure

/-- Length-`k` periodic repetition `v̂_i` of the `i`-th Lyndon word in
`lyndonWordsOfDiv (Fin σ) k`. -/
private def lyndonVhat (σ k i : ℕ) : List (Fin σ) :=
  if h : i < (lyndonWordsOfDiv (Fin σ) k).length then
    let v := (lyndonWordsOfDiv (Fin σ) k)[i]
    repeatWord v (k / v.length)
  else
    []

private theorem lyndonVhat_length {σ k i : ℕ} (hk : 1 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length) :
    (lyndonVhat σ k i).length = k := by
  simp only [lyndonVhat, hi, ↓reduceDIte]
  have hdvd := ((mem_lyndonWordsOfDiv hk).mp (List.getElem_mem hi)).2
  rw [repeatWord_length, Nat.div_mul_cancel hdvd]

private theorem lyndonVhat_isNecklace {σ k i : ℕ} (hk : 1 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length) :
    IsNecklace (lyndonVhat σ k i) := by
  simp only [lyndonVhat, hi, ↓reduceDIte]
  exact ((mem_lyndonWordsOfDiv hk).mp (List.getElem_mem hi)).1.repeatWord_isNecklace _

private theorem lyndonVhat_mono {σ k i j : ℕ} (hk : 1 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length)
    (hj : j < (lyndonWordsOfDiv (Fin σ) k).length) (hij : i < j) :
    lyndonVhat σ k i < lyndonVhat σ k j := by
  simp only [lyndonVhat, hi, hj, ↓reduceDIte]
  have h1 := (mem_lyndonWordsOfDiv hk).mp (List.getElem_mem hi)
  have h2 := (mem_lyndonWordsOfDiv hk).mp (List.getElem_mem hj)
  have hlt :=
    List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) k) i j hi hj hij
  exact (repeatWord_lt_iff_of_isLyndon hk h1.1 h1.2 h2.1 h2.2).mpr hlt

private theorem lyndonVhat_mono_le {σ k i j : ℕ} (hk : 1 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length)
    (hj : j < (lyndonWordsOfDiv (Fin σ) k).length) (hij : i ≤ j) :
    lyndonVhat σ k i ≤ lyndonVhat σ k j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (lyndonVhat_mono hk hi hj hlt).le

private theorem fin_all_eq_max_of_necklace_head_max {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 1 ≤ k)
    {V : List (Fin σ)} (hV_len : V.length = k) (hV_neck : IsNecklace V)
    (h0 : V[0]'(by omega) = ⟨σ - 1, by omega⟩) :
    V = List.replicate k ⟨σ - 1, by omega⟩ := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hle_z : ∀ c : Fin σ, c ≤ z := fun c ↦ by simp only [z, Fin.le_def]; omega
  refine List.ext_getElem (by simp [hV_len]) fun t ht1 _ ↦ ?_
  rw [List.getElem_replicate]
  have hrot := hV_neck.le_rotate t
  obtain ⟨c, cs, rfl⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < V.length))
  have hc : c = z := h0
  cases hr : (c :: cs).rotate t with
  | nil => simp [List.rotate_eq_nil_iff] at hr
  | cons b bs =>
    have hb : b = (c :: cs)[t]'ht1 := by
      have h1 := congrArg (fun l : List (Fin σ) ↦ l[0]?) hr
      simp only [List.getElem?_cons_zero] at h1
      rw [List.getElem?_rotate (by omega : 0 < (c :: cs).length), Nat.zero_add,
        Nat.mod_eq_of_lt ht1, List.getElem?_eq_getElem ht1] at h1
      exact (Option.some.inj h1).symm
    rw [hr, hc] at hrot
    have hzb : z ≤ b := by
      rcases eq_or_lt_of_le hrot with heq | hlt
      · exact (List.cons.inj heq).1.le
      · exact List.head_le_of_lt hlt
    rw [← hb]
    exact le_antisymm (hle_z _) hzb

private def penLyndonWord (σ k : ℕ) (hσ : 2 ≤ σ) : List (Fin σ) :=
  ⟨σ - 2, by omega⟩ :: List.replicate (k - 1) ⟨σ - 1, by omega⟩

private theorem penLyndonWord_mem {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k) :
    penLyndonWord σ k hσ ∈ lyndonWordsOfDiv (Fin σ) k := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hlen : (penLyndonWord σ k hσ).length = k := by simp [penLyndonWord]; omega
  refine (mem_lyndonWordsOfDiv (by omega)).mpr ⟨isLyndon_iff.mpr ⟨by simp [penLyndonWord],
    fun i hi1 hi2 ↦ ?_⟩, by rw [hlen]⟩
  refine list_lt_of_getElem_lt (j := 0) (by omega) (by simp; omega) (fun _ h ↦ by omega) ?_
  rw [List.getElem_rotate]
  have hidx : (0 + i) % (penLyndonWord σ k hσ).length = i := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt hi2]
  simp only [hidx]
  have hi_eq : (penLyndonWord σ k hσ)[i]'hi2 = z := by
    cases i with
    | zero => omega
    | succ i => simp [penLyndonWord, z]
  rw [hi_eq]
  simp only [penLyndonWord, List.getElem_cons_zero, z, Fin.lt_def]
  omega

theorem lyndonWordsOfDiv_length_ge_three {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k) :
    3 ≤ (lyndonWordsOfDiv (Fin σ) k).length := by
  let a0 : Fin σ := ⟨0, by omega⟩
  let z : Fin σ := ⟨σ - 1, by omega⟩
  let wpen := penLyndonWord σ k hσ
  have ha0_in : [a0] ∈ lyndonWordsOfDiv (Fin σ) k :=
    (mem_lyndonWordsOfDiv (by omega)).mpr ⟨isLyndon_singleton a0, one_dvd k⟩
  have hz_in : [z] ∈ lyndonWordsOfDiv (Fin σ) k :=
    (mem_lyndonWordsOfDiv (by omega)).mpr ⟨isLyndon_singleton z, one_dvd k⟩
  have hwpen_in : wpen ∈ lyndonWordsOfDiv (Fin σ) k := penLyndonWord_mem hσ hk
  have h1 : [a0] < wpen := by
    rcases eq_or_lt_of_le (show 0 ≤ σ - 2 by omega) with h0 | hpos
    · refine list_lt_of_proper_prefix ?_ (by simp [wpen, penLyndonWord]; omega)
      refine ⟨List.replicate (k - 1) z, ?_⟩
      simp only [wpen, penLyndonWord, List.singleton_append, List.cons.injEq]
      exact ⟨Fin.ext (by simp [a0]; omega), rfl⟩
    · exact List.Lex.rel (by simp only [a0, Fin.lt_def]; omega)
  have h2 : wpen < [z] := List.Lex.rel (by simp only [z, Fin.lt_def]; omega)
  obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem ha0_in
  obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem hwpen_in
  obtain ⟨i3, hi3, hg3⟩ := List.getElem_of_mem hz_in
  have hmono := List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) k)
  have h12 : i1 < i2 := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · exact ne_of_lt h1 (hg1.symm.trans hg2)
    · exact lt_asymm h1 (hg2 ▸ hg1 ▸ hmono i2 i1 hi2 hi1 hgt)
  have h23 : i2 < i3 := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · exact ne_of_lt h2 (hg2.symm.trans hg3)
    · exact lt_asymm h2 (hg3 ▸ hg2 ▸ hmono i3 i2 hi3 hi2 hgt)
  omega

theorem lyndonWordsOfDiv_zero_eq {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k) :
    (lyndonWordsOfDiv (Fin σ) k)[0]'(by have := lyndonWordsOfDiv_length_ge_three hσ hk; omega) =
      [⟨0, by omega⟩] := by
  let a0 : Fin σ := ⟨0, by omega⟩
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  have ha0_in : [a0] ∈ lyndonWordsOfDiv (Fin σ) k :=
    (mem_lyndonWordsOfDiv (by omega)).mpr ⟨isLyndon_singleton a0, one_dvd k⟩
  obtain ⟨i0, hi0, hget⟩ := List.getElem_of_mem ha0_in
  have hi0_eq : i0 = 0 := by
    by_contra hne
    have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) k)
      0 i0 (by omega) hi0 (by omega)
    rw [hget] at hlt
    have hne0 := ((mem_lyndonWordsOfDiv (by omega)).mp
      (List.getElem_mem (show 0 < (lyndonWordsOfDiv (Fin σ) k).length by omega))).1.ne_nil
    cases h : (lyndonWordsOfDiv (Fin σ) k)[0]'(by omega) with
    | nil => exact hne0 h
    | cons c cs =>
      rw [h] at hlt
      cases hlt with
      | rel hc => exact Nat.not_lt_zero c.1 hc
      | cons hcs => cases hcs
  subst hi0_eq; exact hget

theorem lyndonWordsOfDiv_last_eq {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k) :
    (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 1]'(by
      have := lyndonWordsOfDiv_length_ge_three hσ hk; omega) = [⟨σ - 1, by omega⟩] := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  have hz_in : [z] ∈ lyndonWordsOfDiv (Fin σ) k :=
    (mem_lyndonWordsOfDiv (by omega)).mpr ⟨isLyndon_singleton z, one_dvd k⟩
  obtain ⟨iz, hiz, hget⟩ := List.getElem_of_mem hz_in
  have hiz_eq : iz = (lyndonWordsOfDiv (Fin σ) k).length - 1 := by
    by_contra hne
    have hlt := List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) k)
      iz ((lyndonWordsOfDiv (Fin σ) k).length - 1) hiz (by omega) (by omega)
    rw [hget] at hlt
    have hlyn := ((mem_lyndonWordsOfDiv (by omega)).mp
      (List.getElem_mem (show (lyndonWordsOfDiv (Fin σ) k).length - 1 <
        (lyndonWordsOfDiv (Fin σ) k).length by omega))).1
    cases h : (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 1]'(by omega) with
    | nil => exact hlyn.ne_nil h
    | cons c cs =>
      rw [h] at hlt hlyn
      cases hlt with
      | rel hc => simp only [z, Fin.lt_def] at hc; omega
      | cons hcs =>
        cases cs with
        | nil => cases hcs
        | cons c2 cs2 =>
          have hneck : IsNecklace (z :: c2 :: cs2) := isNecklace_iff.mpr fun r ↦ by
            rw [← List.rotate_mod]
            rcases Nat.eq_zero_or_pos (r % (z :: c2 :: cs2).length) with h0 | hpos
            · rw [h0, List.rotate_zero]
            · exact (hlyn.lt_rotate hpos (Nat.mod_lt _ (by simp))).le
          have hrep := fin_all_eq_max_of_necklace_head_max hσ
            (by simp : 1 ≤ (z :: c2 :: cs2).length) rfl hneck rfl
          have hrot1 : (z :: c2 :: cs2).rotate 1 = z :: c2 :: cs2 := by
            rw [hrep, List.rotate_replicate]
          exact ne_of_lt (hlyn.lt_rotate (by omega) (by simp)) hrot1.symm
  subst hiz_eq; exact hget

private theorem lyndonVhat_zero_lt_max {σ k i : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length - 1) :
    (lyndonVhat σ k i)[0]'(by
      rw [lyndonVhat_length (by omega) (by omega)]; omega) < ⟨σ - 1, by omega⟩ := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  have hlt := lyndonVhat_mono (σ := σ) (k := k) (by omega) (by omega) (by omega) hi
  have hv_last : lyndonVhat σ k ((lyndonWordsOfDiv (Fin σ) k).length - 1) = List.replicate k z := by
    have hlt_last : (lyndonWordsOfDiv (Fin σ) k).length - 1 <
        (lyndonWordsOfDiv (Fin σ) k).length := by omega
    simp only [lyndonVhat, hlt_last, ↓reduceDIte, lyndonWordsOfDiv_last_eq hσ hk,
      List.length_singleton, Nat.div_one, repeatWord_singleton, z]
  rw [hv_last] at hlt
  by_contra hge
  have h0_eq : (lyndonVhat σ k i)[0]'(by rw [lyndonVhat_length (by omega) (by omega)]; omega) = z :=
    le_antisymm (by simp only [z, Fin.le_def]; omega) (not_lt.mp hge)
  have hrep := fin_all_eq_max_of_necklace_head_max hσ (by omega)
    (lyndonVhat_length (by omega) (by omega)) (lyndonVhat_isNecklace (by omega) (by omega)) h0_eq
  exact ne_of_lt hlt hrep

theorem lyndonWordsOfDiv_pen_eq {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k) :
    (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2]'(by
      have := lyndonWordsOfDiv_length_ge_three hσ hk; omega) =
      ⟨σ - 2, by omega⟩ :: List.replicate (k - 1) ⟨σ - 1, by omega⟩ := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  let wpen := penLyndonWord σ k hσ
  have hwpen_len : wpen.length = k := by simp [wpen, penLyndonWord]; omega
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  obtain ⟨ip, hip, hget⟩ := List.getElem_of_mem (penLyndonWord_mem hσ hk)
  have hip_lt : ip < (lyndonWordsOfDiv (Fin σ) k).length - 1 := by
    by_contra hge
    have hEq : ip = (lyndonWordsOfDiv (Fin σ) k).length - 1 := by omega
    subst hEq
    have hlen := congrArg List.length (hget.symm.trans (lyndonWordsOfDiv_last_eq hσ hk))
    simp [penLyndonWord] at hlen; omega
  have hip_eq : ip = (lyndonWordsOfDiv (Fin σ) k).length - 2 := by
    by_contra hne
    have hlt1 := lyndonVhat_mono (σ := σ) (k := k)
      (i := ip) (j := (lyndonWordsOfDiv (Fin σ) k).length - 2) (by omega) hip (by omega) (by omega)
    have hv_ip : lyndonVhat σ k ip = wpen := by
      simp only [lyndonVhat, hip, ↓reduceDIte]
      rw [hget, hwpen_len, Nat.div_self (by omega : 0 < k), repeatWord_one]
    rw [hv_ip] at hlt1
    have h0_lt := lyndonVhat_zero_lt_max hσ hk (i := (lyndonWordsOfDiv (Fin σ) k).length - 2)
      (by omega)
    have hlen2 := lyndonVhat_length (σ := σ) (k := k) (i := (lyndonWordsOfDiv (Fin σ) k).length - 2)
      (by omega) (by omega)
    obtain ⟨j, hj1, hj2, _, hltj⟩ :=
      exists_diff_of_lt_of_length_eq (hwpen_len.trans hlen2.symm) hlt1
    cases j with
    | zero =>
      simp only [wpen, penLyndonWord, List.getElem_cons_zero, Fin.lt_def] at hltj
      simp only [Fin.lt_def] at h0_lt
      omega
    | succ j =>
      have hwj : wpen[j + 1]'hj1 = z := by simp [wpen, penLyndonWord, z]
      rw [hwj] at hltj
      simp only [z, Fin.lt_def] at hltj
      omega
  subst hip_eq; exact hget

private theorem trailingCount_lyndonWord_lt {σ k i : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length - 1) :
    trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] <
      (lyndonWordsOfDiv (Fin σ) k)[i].length := by
  have hi' : i < (lyndonWordsOfDiv (Fin σ) k).length := by omega
  have hpos : 0 < (lyndonWordsOfDiv (Fin σ) k)[i].length :=
    List.length_pos_of_ne_nil ((mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi')).1.ne_nil
  refine trailingCount_lt_of_exists_ne _ _ ⟨0, hpos, ?_⟩
  have h0 := lyndonVhat_zero_lt_max hσ hk hi
  simp only [lyndonVhat, hi', ↓reduceDIte] at h0
  rw [repeatWord_getElem hpos] at h0
  simp only [Nat.zero_mod] at h0
  exact ne_of_lt h0

private theorem trailingCount_lyndonVhat_eq {σ k i : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length - 1) :
    trailingCount ⟨σ - 1, by omega⟩ (lyndonVhat σ k i) =
      trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] := by
  have hi' : i < (lyndonWordsOfDiv (Fin σ) k).length := by omega
  have hmem := (mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi')
  have hpos : 0 < (lyndonWordsOfDiv (Fin σ) k)[i].length := List.length_pos_of_ne_nil hmem.1.ne_nil
  have hq : 1 ≤ k / (lyndonWordsOfDiv (Fin σ) k)[i].length :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hmem.2) hpos
  simp only [lyndonVhat, hi', ↓reduceDIte]
  exact trailingCount_repeatWord _ hq (trailingCount_lyndonWord_lt hσ hk hi)

/-- **Successor prefix lemma**: for `i < M - 1` with `r = trailingCount z L[i]`, `v̂_{i+1}` agrees
with `v̂_i` on `[0, k - 1 - r)`. -/
private theorem succ_lyndonVhat_prefix {σ k i : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length - 1) :
    let r := trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i]
    ∀ t (ht : t < k - 1 - r),
      (lyndonVhat σ k (i + 1))[t]'(by rw [lyndonVhat_length (by omega) (by omega)]; omega) =
        (lyndonVhat σ k i)[t]'(by rw [lyndonVhat_length (by omega) (by omega)]; omega) := by
  dsimp only
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hle_z : ∀ c : Fin σ, c ≤ z := fun c ↦ by simp only [z, Fin.le_def]; omega
  have hi' : i < (lyndonWordsOfDiv (Fin σ) k).length := by omega
  set r := trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i]
  have hr_lt_d : r < (lyndonWordsOfDiv (Fin σ) k)[i].length := trailingCount_lyndonWord_lt hσ hk hi
  have hd_le_k : (lyndonWordsOfDiv (Fin σ) k)[i].length ≤ k :=
    Nat.le_of_dvd (by omega) ((mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi')).2
  have hr_lt_k : r < k := by omega
  set V := lyndonVhat σ k i
  have hV_len : V.length = k := lyndonVhat_length (by omega) hi'
  have hr_eq : trailingCount z V = r := trailingCount_lyndonVhat_eq hσ hk hi
  have hc_ne : V[k - 1 - r]'(by omega) ≠ z := by
    have h1 := trailingCount_boundary_ne z V (by rw [hr_eq, hV_len]; exact hr_lt_k)
    simpa [hr_eq, hV_len] using h1
  let c : Fin σ := V[k - 1 - r]'(by omega)
  have hc_lt : c.1 + 1 < σ := by
    have : c < z := lt_of_le_of_ne (hle_z c) hc_ne
    simp only [z, Fin.lt_def] at this; omega
  let c' : Fin σ := ⟨c.1 + 1, hc_lt⟩
  let p : List (Fin σ) := V.take (k - 1 - r)
  have hp_len : p.length = k - 1 - r := by simp [p, hV_len]; omega
  let u : List (Fin σ) := p ++ [c']
  have hu_len : u.length = k - r := by simp [u, hp_len]; omega
  let W : List (Fin σ) := u ++ List.replicate r z
  have hW_len : W.length = k := by simp [W, hu_len]; omega
  have hV_split : V = p ++ [c] ++ List.replicate r z := by
    refine List.ext_getElem (by simp [hp_len, hV_len]; omega) fun t ht1 ht2 ↦ ?_
    simp only [List.append_assoc, List.singleton_append]
    by_cases ht1' : t < k - 1 - r
    · rw [List.getElem_append_left (by omega)]
      simp [p]
    · by_cases ht2' : t = k - 1 - r
      · subst ht2'
        rw [List.getElem_append_right (by omega)]
        simp only [show k - 1 - r - p.length = 0 by omega, List.getElem_cons_zero]
        rfl
      · rw [List.getElem_append_right (by omega)]
        set m := t - p.length - 1
        have hsucc : t - p.length = m + 1 := by omega
        have hget : (c :: List.replicate r z)[t - p.length]'(by simp; omega) = z := by
          simp only [hsucc, List.getElem_cons_succ, List.getElem_replicate]
        rw [hget]
        exact trailingCount_getElem_eq z V (by rw [hV_len, hr_eq]; omega) ht1
  have hW_neck : IsNecklace W := isNecklace_iff.mpr fun s ↦ by
    rw [← List.rotate_mod, hW_len]
    set s' := s % k
    have hs'_lt : s' < k := Nat.mod_lt _ (by omega)
    rcases Nat.eq_zero_or_pos s' with hs0 | hs_pos
    · rw [hs0, List.rotate_zero]
    · by_cases hs_ge : u.length ≤ s'
      · by_cases hp0 : p.length = 0
        · by_cases hc'z : c' = z
          · have hWz : W = List.replicate k z := by
              have hp_nil : p = [] := List.eq_nil_of_length_eq_zero hp0
              simp only [W, u, hp_nil, List.nil_append, List.singleton_append, hc'z]
              rw [show k = r + 1 by omega, List.replicate_succ]
            rw [hWz, List.rotate_replicate]
          · refine (list_lt_of_getElem_lt (j := 0) (by omega) (by simp [hW_len]; omega)
              (fun _ h ↦ by omega) ?_).le
            rw [List.getElem_rotate]
            have hW0 : W[0]'(by omega) = c' := by
              have hp_nil : p = [] := List.eq_nil_of_length_eq_zero hp0
              simp [W, u, hp_nil]
            have hWs : W[(0 + s') % W.length]'(Nat.mod_lt _ (by omega)) = z := by
              have hidx : (0 + s') % W.length = s' := by
                rw [Nat.zero_add, hW_len, Nat.mod_eq_of_lt hs'_lt]
              simp only [hidx]
              rw [List.getElem_append_right hs_ge, List.getElem_replicate]
            rw [hW0, hWs]
            exact lt_of_le_of_ne (hle_z c') hc'z
        · refine (list_lt_of_getElem_lt (j := 0) (by omega) (by simp [hW_len]; omega)
            (fun _ h ↦ by omega) ?_).le
          rw [List.getElem_rotate]
          have hW0 : W[0]'(by omega) = V[0]'(by omega) := by
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            simp [p]
          have hWs : W[(0 + s') % W.length]'(Nat.mod_lt _ (by omega)) = z := by
            have hidx : (0 + s') % W.length = s' := by
              rw [Nat.zero_add, hW_len, Nat.mod_eq_of_lt hs'_lt]
            simp only [hidx]
            rw [List.getElem_append_right hs_ge, List.getElem_replicate]
          rw [hW0, hWs]
          exact lyndonVhat_zero_lt_max hσ hk hi
      · set m := u.length - s'
        have hm_pos : 0 < m := by omega
        have hm_le_p : m ≤ p.length := by omega
        have hWm : W.take m = V.take m := by
          simp only [W, u, List.append_assoc, List.take_append_of_le_length hm_le_p, p,
            List.take_take, Nat.min_eq_left (by omega : m ≤ k - 1 - r)]
        have hVrot_m : (V.rotate s').take m = p.drop s' ++ [c] := by
          refine List.ext_getElem (by simp [hV_len, hp_len]; omega) fun j hj1 hj2 ↦ ?_
          simp only [List.length_take, List.length_rotate, hV_len] at hj1
          have hjm : j < m := by omega
          rw [List.getElem_take, List.getElem_rotate]
          have hidx : (j + s') % V.length = j + s' := by
            rw [hV_len, Nat.mod_eq_of_lt (by omega)]
          simp only [hidx]
          by_cases hj' : j < p.length - s'
          · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
            simp only [p, List.getElem_take, Nat.add_comm]
          · have hjeq : j + s' = k - 1 - r := by omega
            rw [List.getElem_append_right (by simp; omega)]
            have h0 : j - (p.drop s').length = 0 := by simp; omega
            simp only [h0, List.getElem_singleton, hjeq, c]
        have hWrot_m : (W.rotate s').take m = p.drop s' ++ [c'] := by
          refine List.ext_getElem (by simp [hW_len, hp_len]; omega) fun j hj1 hj2 ↦ ?_
          simp only [List.length_take, List.length_rotate, hW_len] at hj1
          have hjm : j < m := by omega
          rw [List.getElem_take, List.getElem_rotate]
          have hidx : (j + s') % W.length = j + s' := by
            rw [hW_len, Nat.mod_eq_of_lt (by omega)]
          simp only [hidx]
          by_cases hj' : j < p.length - s'
          · rw [List.getElem_append_left (by omega : j + s' < u.length),
              List.getElem_append_left (by omega : j + s' < p.length),
              List.getElem_append_left (by simp; omega), List.getElem_drop]
            simp only [p, List.getElem_take, Nat.add_comm]
          · rw [List.getElem_append_left (by omega : j + s' < u.length),
              List.getElem_append_right (by omega : p.length ≤ j + s'),
              List.getElem_append_right (by simp; omega)]
            simp only [show j + s' - p.length = 0 by omega,
              show j - (p.drop s').length = 0 by simp; omega, List.getElem_singleton]
        have hle1 : W.take m ≤ p.drop s' ++ [c] := by
          rw [hWm, ← hVrot_m]
          exact list_take_le_of_le ((lyndonVhat_isNecklace (by omega) hi').le_rotate s') m
        have hlt2 : p.drop s' ++ [c] < (W.rotate s').take m := by
          rw [hWrot_m]
          exact (list_lt_append_left_iff _).mpr
            (List.Lex.rel (by simp only [c', Fin.lt_def]; omega))
        exact (list_lt_of_take_lt (lt_of_le_of_lt hle1 hlt2)).le
  obtain ⟨⟨v', j'⟩, ⟨hlyn', hdvd', hj', hWeq⟩, _⟩ := existsUnique_lyndon_root (w := W) (by omega)
  dsimp only at hlyn' hdvd' hj' hWeq
  rw [hW_len] at hdvd' hWeq
  have hq'_pos : 1 ≤ k / v'.length :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd') (List.length_pos_of_ne_nil hlyn'.ne_nil)
  have hj'_zero : j' = 0 := by
    by_contra hjne
    have hlt_rot : repeatWord v' (k / v'.length) < W := by
      rw [hWeq, repeatWord_rotate]
      exact repeatWord_lt_repeatWord hq'_pos (by simp) (hlyn'.lt_rotate (by omega) hj')
    have hback : W.rotate (k - j') = repeatWord v' (k / v'.length) := by
      have hv_le : v'.length ≤ k := Nat.le_of_dvd (by omega) hdvd'
      have hrot_k : (repeatWord v' (k / v'.length)).rotate k = repeatWord v' (k / v'.length) := by
        conv_lhs => arg 2; rw [← show (repeatWord v' (k / v'.length)).length = k by
          rw [repeatWord_length, Nat.div_mul_cancel hdvd']]
        exact List.rotate_length _
      rw [hWeq, List.rotate_rotate, Nat.add_sub_of_le (by omega), hrot_k]
    exact not_lt_of_ge (hW_neck.le_rotate (k - j')) (hback ▸ hlt_rot)
  subst hj'_zero
  rw [List.rotate_zero] at hWeq
  have hv'_in : v' ∈ lyndonWordsOfDiv (Fin σ) k :=
    (mem_lyndonWordsOfDiv (by omega)).mpr ⟨hlyn', hdvd'⟩
  obtain ⟨i', hi'_lt, hget'⟩ := List.getElem_of_mem hv'_in
  have hW_eq_vhat : W = lyndonVhat σ k i' := by
    simp only [lyndonVhat, hi'_lt, ↓reduceDIte]
    rw [hget', hWeq]
  have hV_lt_W : V < W := by
    rw [hV_split]
    simp only [W, u, List.append_assoc]
    exact (list_lt_append_left_iff p).mpr (List.Lex.rel (by simp only [c', Fin.lt_def]; omega))
  have hi_lt_i' : i < i' := by
    by_contra hge
    exact not_lt_of_ge (lyndonVhat_mono_le (σ := σ) (k := k) (i := i') (j := i)
      (by omega) hi'_lt hi' (not_lt.mp hge)) (hW_eq_vhat ▸ hV_lt_W)
  have hnext_le_W : lyndonVhat σ k (i + 1) ≤ W :=
    hW_eq_vhat ▸ lyndonVhat_mono_le (σ := σ) (k := k) (i := i + 1) (j := i')
      (by omega) (by omega) hi'_lt (by omega)
  have hV_lt_next : V < lyndonVhat σ k (i + 1) :=
    lyndonVhat_mono (σ := σ) (k := k) (i := i) (j := i + 1) (by omega) hi' (by omega) (by omega)
  have hnext_len : (lyndonVhat σ k (i + 1)).length = k :=
    lyndonVhat_length (i := i + 1) (by omega) (by omega)
  have htake_eq : (lyndonVhat σ k (i + 1)).take u.length = u := by
    have hle_u : (lyndonVhat σ k (i + 1)).take u.length ≤ u := by
      have h1 := list_take_le_of_le hnext_le_W u.length
      simpa [W, List.take_left] using h1
    refine le_antisymm hle_u ?_
    by_contra hlt_u
    push Not at hlt_u
    have hlen_t : ((lyndonVhat σ k (i + 1)).take u.length).length = u.length := by
      simp [hnext_len]; omega
    obtain ⟨j, hj1, hj2, heqj, hltj⟩ := exists_diff_of_lt_of_length_eq hlen_t hlt_u
    have hnext_le_V : lyndonVhat σ k (i + 1) ≤ V := by
      by_cases hjp : j < p.length
      · refine (list_lt_of_getElem_lt (j := j) (by omega) (by omega) ?_ ?_).le
        · intro t ht
          have h1 := heqj t ht
          rw [List.getElem_take] at h1
          rw [h1, List.getElem_append_left (by omega)]
          simp [p]
        · rw [List.getElem_take] at hltj
          rw [List.getElem_append_left hjp] at hltj
          simpa [p] using hltj
      · have hjeq : j = p.length := by omega
        subst hjeq
        rw [List.getElem_take, List.getElem_append_right le_rfl] at hltj
        simp only [Nat.sub_self, List.getElem_singleton] at hltj
        have hle_c : (lyndonVhat σ k (i + 1))[p.length]'(by omega) ≤ c := by
          simp only [c', Fin.lt_def, Fin.le_def] at hltj ⊢; omega
        rcases lt_or_eq_of_le hle_c with hlt_c | heq_c
        · refine (list_lt_of_getElem_lt (j := p.length) (by omega) (by omega) ?_ ?_).le
          · intro t ht
            have h1 := heqj t ht
            rw [List.getElem_take, List.getElem_append_left ht] at h1
            simpa [p] using h1
          · simpa [hp_len, c] using hlt_c
        · by_contra hgtV
          push Not at hgtV
          obtain ⟨t, ht1, ht2, _, hltt⟩ :=
            exists_diff_of_lt_of_length_eq (hV_len.trans hnext_len.symm) hgtV
          by_cases htp : t < p.length
          · have h1 := heqj t htp
            rw [List.getElem_take, List.getElem_append_left htp] at h1
            simp only [p, List.getElem_take] at h1
            exact ne_of_lt hltt h1.symm
          · by_cases hteq : t = p.length
            · subst hteq
              exact ne_of_lt hltt (by simpa [hp_len, c] using heq_c.symm)
            · have hVz := trailingCount_getElem_eq z V (by rw [hV_len, hr_eq]; omega) ht1
              rw [hVz] at hltt
              exact not_lt_of_ge (hle_z _) hltt
    exact not_lt_of_ge hnext_le_V hV_lt_next
  intro t ht
  have hr_def : r = trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] := rfl
  have h1 := congrArg (fun l : List (Fin σ) ↦ l[t]?) htake_eq
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)] at h1
  have h2 := Option.some.inj h1
  rw [List.getElem_append_left (by omega)] at h2
  simpa [p] using h2

private theorem circularSubword_lyndonBlockStart {σ k i : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i ≤ (lyndonWordsOfDiv (Fin σ) k).length - 2) :
    circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k i) k =
      lyndonVhat σ k i := by
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  have hN_pos : 0 < (lyndonDeBruijn (Fin σ) k).length := by
    rw [length_lyndonDeBruijn (by omega), Fintype.card_fin]; exact Nat.pow_pos (by omega)
  suffices ∀ gap i (hi : i ≤ (lyndonWordsOfDiv (Fin σ) k).length - 2),
      (lyndonWordsOfDiv (Fin σ) k).length - 2 - i = gap →
      circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k i) k =
        lyndonVhat σ k i from
    this ((lyndonWordsOfDiv (Fin σ) k).length - 2 - i) i hi rfl
  intro gap
  induction gap with
  | zero =>
    intro i hi hgap
    have hi_eq : i = (lyndonWordsOfDiv (Fin σ) k).length - 2 := by omega
    subst hi_eq
    have hi' : (lyndonWordsOfDiv (Fin σ) k).length - 2 < (lyndonWordsOfDiv (Fin σ) k).length := by
      omega
    have hd : (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2].length = k := by
      rw [lyndonWordsOfDiv_pen_eq hσ hk]; simp; omega
    have hle := lyndonBlockStart_mono (α := Fin σ) k
      (show (lyndonWordsOfDiv (Fin σ) k).length - 2 + 1 ≤ (lyndonWordsOfDiv (Fin σ) k).length by
        omega)
    rw [lyndonBlockStart_succ hi', lyndonBlockStart_length, hd] at hle
    refine List.ext_getElem
      (by rw [circularSubword_length hN_pos, lyndonVhat_length (by omega) hi']) fun t ht1 ht2 ↦ ?_
    have htk : t < k := by rw [circularSubword_length hN_pos] at ht1; exact ht1
    rw [circularSubword_getElem hN_pos _ _ _ htk]
    have hmod : (lyndonBlockStart (Fin σ) k ((lyndonWordsOfDiv (Fin σ) k).length - 2) + t) %
        (lyndonDeBruijn (Fin σ) k).length =
        lyndonBlockStart (Fin σ) k ((lyndonWordsOfDiv (Fin σ) k).length - 2) + t :=
      Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    rw [lyndonDeBruijn_block_getElem hi' (by omega)]
    simp only [lyndonVhat, hi', ↓reduceDIte]
    rw [repeatWord_getElem (by omega)]
    simp only [Nat.mod_eq_of_lt (by omega : t < (lyndonWordsOfDiv (Fin σ) k)[
      (lyndonWordsOfDiv (Fin σ) k).length - 2].length)]
  | succ gap ih =>
    intro i hi hgap
    have hi_lt : i < (lyndonWordsOfDiv (Fin σ) k).length - 2 := by omega
    have hi' : i < (lyndonWordsOfDiv (Fin σ) k).length := by omega
    have hnext := ih (i + 1) (by omega) (by omega)
    have hmem := (mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi')
    have hd_pos : 0 < (lyndonWordsOfDiv (Fin σ) k)[i].length :=
      List.length_pos_of_ne_nil hmem.1.ne_nil
    have hd_le_k : (lyndonWordsOfDiv (Fin σ) k)[i].length ≤ k := Nat.le_of_dvd (by omega) hmem.2
    have hle := lyndonBlockStart_mono (α := Fin σ) k
      (show i + 1 ≤ (lyndonWordsOfDiv (Fin σ) k).length by omega)
    rw [lyndonBlockStart_succ hi', lyndonBlockStart_length] at hle
    refine List.ext_getElem
      (by rw [circularSubword_length hN_pos, lyndonVhat_length (by omega) hi']) fun t ht1 ht2 ↦ ?_
    have htk : t < k := by rw [circularSubword_length hN_pos] at ht1; exact ht1
    rw [circularSubword_getElem hN_pos _ _ _ htk]
    by_cases htd : t < (lyndonWordsOfDiv (Fin σ) k)[i].length
    · have hmod : (lyndonBlockStart (Fin σ) k i + t) % (lyndonDeBruijn (Fin σ) k).length =
          lyndonBlockStart (Fin σ) k i + t := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [lyndonDeBruijn_block_getElem hi' htd]
      simp only [lyndonVhat, hi', ↓reduceDIte]
      rw [repeatWord_getElem hd_pos]
      simp only [Nat.mod_eq_of_lt htd]
    · have hr_lt_d := trailingCount_lyndonWord_lt hσ hk (i := i) (by omega)
      have hsum : lyndonBlockStart (Fin σ) k i + t =
          lyndonBlockStart (Fin σ) k (i + 1) + (t - (lyndonWordsOfDiv (Fin σ) k)[i].length) := by
        rw [lyndonBlockStart_succ hi']; omega
      have h1 : (lyndonDeBruijn (Fin σ) k)[(lyndonBlockStart (Fin σ) k i + t) %
          (lyndonDeBruijn (Fin σ) k).length]'(Nat.mod_lt _ hN_pos) =
          (circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k (i + 1)) k)[
            t - (lyndonWordsOfDiv (Fin σ) k)[i].length]'(by
            rw [circularSubword_length hN_pos]; omega) := by
        rw [circularSubword_getElem hN_pos _ _ _ (by omega), hsum]
      rw [h1]
      have h2 : (circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k (i + 1))
          k)[t - (lyndonWordsOfDiv (Fin σ) k)[i].length]'(by
          rw [circularSubword_length hN_pos]; omega) =
          (lyndonVhat σ k (i + 1))[t - (lyndonWordsOfDiv (Fin σ) k)[i].length]'(by
            rw [lyndonVhat_length (by omega) (by omega)]; omega) := by
        simp only [hnext]
      rw [h2, succ_lyndonVhat_prefix hσ hk (by omega) (t - (lyndonWordsOfDiv (Fin σ) k)[i].length)
        (by omega)]
      simp only [lyndonVhat, hi', ↓reduceDIte]
      rw [repeatWord_getElem hd_pos, repeatWord_getElem hd_pos]
      have hmod_d : (t - (lyndonWordsOfDiv (Fin σ) k)[i].length) %
          (lyndonWordsOfDiv (Fin σ) k)[i].length = t % (lyndonWordsOfDiv (Fin σ) k)[i].length := by
        have h3 : t = (t - (lyndonWordsOfDiv (Fin σ) k)[i].length) +
            (lyndonWordsOfDiv (Fin σ) k)[i].length := by omega
        conv_rhs => rw [h3, Nat.add_mod_right]
      simp only [hmod_d]

private def IsTypeB {σ : ℕ} (hσ : 2 ≤ σ) (W : List (Fin σ)) : Prop :=
  let z : Fin σ := ⟨σ - 1, by omega⟩
  ∃ a s, 0 < a ∧ W = List.replicate a z ++ s ∧
    (∀ h : s ≠ [], s.head h ≠ z) ∧ IsNecklace (s ++ List.replicate a z)

private theorem decomp_max_uniq {σ a₁ a₂ : ℕ} (hσ : 2 ≤ σ) {s₁ s₂ : List (Fin σ)}
    (hs₁ : ∀ h : s₁ ≠ [], s₁.head h ≠ ⟨σ - 1, by omega⟩)
    (hs₂ : ∀ h : s₂ ≠ [], s₂.head h ≠ ⟨σ - 1, by omega⟩)
    (hEq : List.replicate a₁ ⟨σ - 1, by omega⟩ ++ s₁ =
      List.replicate a₂ ⟨σ - 1, by omega⟩ ++ s₂) : a₁ = a₂ ∧ s₁ = s₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exfalso
      have h1 := congrArg (fun l : List (Fin σ) ↦ l[a₁]?) hEq
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h1
      simp only [hlt, ↓reduceIte] at h1
      cases s₁ with
      | nil => simp at h1
      | cons b bs =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        exact hs₁ (by simp) (by simpa using h1)
    · exact heq
    · exfalso
      have h1 := congrArg (fun l : List (Fin σ) ↦ l[a₂]?) hEq
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
        List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at h1
      simp only [hgt, ↓reduceIte] at h1
      cases s₂ with
      | nil => simp at h1
      | cons b bs =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        exact hs₂ (by simp) (by simpa using h1.symm)
  subst ha
  exact ⟨rfl, List.append_cancel_left hEq⟩

private theorem circularSubword_typeA_eq {σ k i j : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length - 1)
    (hj : j < (lyndonWordsOfDiv (Fin σ) k)[i].length -
      trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i]) :
    circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k i + j) k =
      (lyndonVhat σ k i).rotate j := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  have hi' : i < (lyndonWordsOfDiv (Fin σ) k).length := by omega
  have hN_pos : 0 < (lyndonDeBruijn (Fin σ) k).length := by
    rw [length_lyndonDeBruijn (by omega), Fintype.card_fin]; exact Nat.pow_pos (by omega)
  have hmem := (mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi')
  have hd_pos : 0 < (lyndonWordsOfDiv (Fin σ) k)[i].length :=
    List.length_pos_of_ne_nil hmem.1.ne_nil
  have hd_le_k : (lyndonWordsOfDiv (Fin σ) k)[i].length ≤ k := Nat.le_of_dvd (by omega) hmem.2
  rcases eq_or_lt_of_le (show i ≤ (lyndonWordsOfDiv (Fin σ) k).length - 2 by omega) with rfl | hi_lt
  · have hpen := lyndonWordsOfDiv_pen_eq hσ hk
    have hlen :
        (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2].length = k := by
      rw [hpen]; simp; omega
    have htr : trailingCount z
        (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] = k - 1 := by
      have hge : k - 1 ≤ trailingCount z
          (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] := by
        by_contra hlt
        have hne := trailingCount_boundary_ne z
          (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] (by omega)
        have hidx : (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2].length -
            1 - trailingCount z
              (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] =
            (k - 2 - trailingCount z
              (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2]) + 1 := by
          omega
        simp only [hidx] at hne
        simp only [hpen, List.getElem_cons_succ, List.getElem_replicate] at hne
        exact hne rfl
      have hlt := trailingCount_lyndonWord_lt hσ hk hi
      have hz_tr : trailingCount z
          (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] =
          trailingCount ⟨σ - 1, by omega⟩
            (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] := rfl
      omega
    have hz_tr : trailingCount z
        (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] =
        trailingCount ⟨σ - 1, by omega⟩
          (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] := rfl
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using circularSubword_lyndonBlockStart hσ hk
      (i := (lyndonWordsOfDiv (Fin σ) k).length - 2) le_rfl
  · refine List.ext_getElem (by
        rw [circularSubword_length hN_pos, List.length_rotate, lyndonVhat_length (by omega) hi'])
      fun t ht1 ht2 ↦ ?_
    have htk : t < k := by rw [circularSubword_length hN_pos] at ht1; exact ht1
    rw [circularSubword_getElem hN_pos _ _ _ htk, List.getElem_rotate]
    have hmodk : (t + j) % (lyndonVhat σ k i).length = (t + j) % k := by
      rw [lyndonVhat_length (by omega) hi']
    simp only [hmodk]
    simp only [lyndonVhat, hi', ↓reduceDIte]
    rw [repeatWord_getElem hd_pos]
    have hmodd : (t + j) % k % (lyndonWordsOfDiv (Fin σ) k)[i].length =
        (t + j) % (lyndonWordsOfDiv (Fin σ) k)[i].length := Nat.mod_mod_of_dvd (t + j) hmem.2
    simp only [hmodd]
    by_cases hjt : j + t < (lyndonWordsOfDiv (Fin σ) k)[i].length
    · have hle := lyndonBlockStart_mono (α := Fin σ) k
        (show i + 1 ≤ (lyndonWordsOfDiv (Fin σ) k).length by omega)
      rw [lyndonBlockStart_succ hi', lyndonBlockStart_length] at hle
      have hmodS : (lyndonBlockStart (Fin σ) k i + j + t) % (lyndonDeBruijn (Fin σ) k).length =
          lyndonBlockStart (Fin σ) k i + (j + t) := by
        rw [Nat.add_assoc, Nat.mod_eq_of_lt (by omega)]
      simp only [hmodS]
      rw [lyndonDeBruijn_block_getElem hi' hjt]
      simp [Nat.add_comm t j, Nat.mod_eq_of_lt hjt]
    · set s := j + t - (lyndonWordsOfDiv (Fin σ) k)[i].length
      have hz_tr : trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i] =
          trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] := rfl
      have hs_lt : s < k - 1 - trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] := by
        omega
      have hsum : lyndonBlockStart (Fin σ) k i + j + t =
          lyndonBlockStart (Fin σ) k (i + 1) + s := by
        rw [lyndonBlockStart_succ hi']; omega
      have h1 : (lyndonDeBruijn (Fin σ) k)[(lyndonBlockStart (Fin σ) k i + j + t) %
          (lyndonDeBruijn (Fin σ) k).length]'(Nat.mod_lt _ hN_pos) =
          (circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k (i + 1)) k)[s]'(by
            rw [circularSubword_length hN_pos]; omega) := by
        rw [circularSubword_getElem hN_pos _ _ _ (by omega), hsum]
      rw [h1]
      have h2 : (circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k (i + 1))
          k)[s]'(by rw [circularSubword_length hN_pos]; omega) =
          (lyndonVhat σ k (i + 1))[s]'(by
            rw [lyndonVhat_length (by omega) (by omega)]; omega) := by
        simp only [circularSubword_lyndonBlockStart hσ hk
          (show i + 1 ≤ (lyndonWordsOfDiv (Fin σ) k).length - 2 by omega)]
      rw [h2, succ_lyndonVhat_prefix hσ hk hi s hs_lt]
      simp only [lyndonVhat, hi', ↓reduceDIte]
      rw [repeatWord_getElem hd_pos]
      have hmod_s : s % (lyndonWordsOfDiv (Fin σ) k)[i].length =
          (t + j) % (lyndonWordsOfDiv (Fin σ) k)[i].length := by
        have h3 : t + j = s + (lyndonWordsOfDiv (Fin σ) k)[i].length := by omega
        rw [h3, Nat.add_mod_right]
      simp only [hmod_s]

private theorem not_isTypeB_typeA {σ k i j : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length - 1)
    (hj : j < (lyndonWordsOfDiv (Fin σ) k)[i].length -
      trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i]) :
    ¬ IsTypeB hσ ((lyndonVhat σ k i).rotate j) := by
  rintro ⟨a, s, ha, hWeq, _, hneck⟩
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hi' : i < (lyndonWordsOfDiv (Fin σ) k).length := by omega
  have hmem := (mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi')
  have hd_pos : 0 < (lyndonWordsOfDiv (Fin σ) k)[i].length :=
    List.length_pos_of_ne_nil hmem.1.ne_nil
  have hd_le_k : (lyndonWordsOfDiv (Fin σ) k)[i].length ≤ k := Nat.le_of_dvd (by omega) hmem.2
  have hq_pos : 1 ≤ k / (lyndonWordsOfDiv (Fin σ) k)[i].length := Nat.div_pos hd_le_k hd_pos
  have hrot_eq : s ++ List.replicate a z = (lyndonVhat σ k i).rotate (j + a) := by
    have h1 : ((lyndonVhat σ k i).rotate j).rotate a = s ++ List.replicate a z := by
      have hlen_rep : (List.replicate a z).length = a := List.length_replicate
      rw [hWeq]
      conv_lhs => arg 2; rw [← hlen_rep]
      exact List.rotate_append_length_eq (List.replicate a z) s
    rw [List.rotate_rotate] at h1
    exact h1.symm
  have hle1 : lyndonVhat σ k i ≤ s ++ List.replicate a z :=
    hrot_eq ▸ (lyndonVhat_isNecklace (by omega) hi').le_rotate (j + a)
  have hle2 : s ++ List.replicate a z ≤ lyndonVhat σ k i := by
    have hback : (s ++ List.replicate a z).rotate (k - (j + a) % k) = lyndonVhat σ k i := by
      rw [hrot_eq, List.rotate_rotate, ← List.rotate_mod, lyndonVhat_length (by omega) hi']
      have hmod : (j + a + (k - (j + a) % k)) % k = 0 := by
        rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt _ (by omega)).le, Nat.mod_self]
      rw [hmod, List.rotate_zero]
    exact hback ▸ hneck.le_rotate (k - (j + a) % k)
  have heq_v : (lyndonVhat σ k i).rotate (j + a) = lyndonVhat σ k i :=
    hrot_eq.symm.trans (le_antisymm hle2 hle1)
  have hdvd : (lyndonWordsOfDiv (Fin σ) k)[i].length ∣ (j + a) := by
    simp only [lyndonVhat, hi', ↓reduceDIte] at heq_v
    exact (hmem.1.repeatWord_rotate_eq_iff hq_pos (j + a)).mp heq_v
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have h0 := lyndonVhat_zero_lt_max hσ hk hi
    have h1 := congrArg (fun l : List (Fin σ) ↦ l[0]?) hWeq
    rw [List.rotate_zero,
      List.getElem?_eq_getElem (by rw [lyndonVhat_length (by omega) hi']; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h1
    simp only [ha, ↓reduceIte, Option.some.injEq] at h1
    exact ne_of_lt h0 h1
  · have hja_ge : (lyndonWordsOfDiv (Fin σ) k)[i].length ≤ j + a := Nat.le_of_dvd (by omega) hdvd
    have htail_z : ∀ t (ht1 : j ≤ t) (ht2 : t < (lyndonWordsOfDiv (Fin σ) k)[i].length),
        (lyndonWordsOfDiv (Fin σ) k)[i][t] = z := by
      intro t ht1 ht2
      have h1 := congrArg (fun l : List (Fin σ) ↦ l[t - j]?) hWeq
      have hlt_k : t - j < (lyndonVhat σ k i).length := by
        rw [lyndonVhat_length (by omega) hi']; omega
      rw [List.getElem?_rotate hlt_k, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate] at h1
      have hsub_lt : t - j < a := by omega
      simp only [hsub_lt, ↓reduceIte] at h1
      have hidx : (t - j + j) % (lyndonVhat σ k i).length = t := by
        rw [Nat.sub_add_cancel ht1, lyndonVhat_length (by omega) hi', Nat.mod_eq_of_lt (by omega)]
      rw [hidx, List.getElem?_eq_getElem (by rw [lyndonVhat_length (by omega) hi']; omega)] at h1
      have h2 := Option.some.inj h1
      simp only [lyndonVhat, hi', ↓reduceDIte] at h2
      rw [repeatWord_getElem hd_pos] at h2
      simpa [Nat.mod_eq_of_lt ht2] using h2
    have hbd := trailingCount_boundary_ne z (lyndonWordsOfDiv (Fin σ) k)[i]
      (trailingCount_lyndonWord_lt hσ hk hi)
    have hz_tr : trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i] =
        trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] := rfl
    exact hbd (htail_z ((lyndonWordsOfDiv (Fin σ) k)[i].length - 1 -
      trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i]) (by omega) (by omega))

private theorem circularSubword_typeB_end {σ k i j : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length)
    (hj : j < (lyndonWordsOfDiv (Fin σ) k)[i].length)
    (hcase : i = (lyndonWordsOfDiv (Fin σ) k).length - 1 ∨
      (i = (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧ 1 ≤ j)) :
    let a := if i = (lyndonWordsOfDiv (Fin σ) k).length - 1 then 1 else k - j + 1
    circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k i + j) k =
        List.replicate a ⟨σ - 1, by omega⟩ ++ List.replicate (k - a) ⟨0, by omega⟩ ∧
      IsTypeB hσ (List.replicate a ⟨σ - 1, by omega⟩ ++ List.replicate (k - a) ⟨0, by omega⟩) := by
  dsimp only
  let a0 : Fin σ := ⟨0, by omega⟩
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have ha0_lt_z : a0 < z := by simp only [a0, z, Fin.lt_def]; omega
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  have hN_pos : 0 < (lyndonDeBruijn (Fin σ) k).length := by
    rw [length_lyndonDeBruijn (by omega), Fintype.card_fin]; exact Nat.pow_pos (by omega)
  have hLlast := lyndonWordsOfDiv_last_eq hσ hk
  have hLpen := lyndonWordsOfDiv_pen_eq hσ hk
  have hpen_len : (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2].length =
      k := by
    rw [hLpen]; simp; omega
  have hpos_last : lyndonBlockStart (Fin σ) k ((lyndonWordsOfDiv (Fin σ) k).length - 1) =
      (lyndonDeBruijn (Fin σ) k).length - 1 := by
    have h1 := lyndonBlockStart_succ (α := Fin σ) (k := k)
      (i := (lyndonWordsOfDiv (Fin σ) k).length - 1) (by omega)
    rw [show (lyndonWordsOfDiv (Fin σ) k).length - 1 + 1 = (lyndonWordsOfDiv (Fin σ) k).length by
      omega, lyndonBlockStart_length, hLlast, List.length_singleton] at h1
    omega
  have hpos_pen : lyndonBlockStart (Fin σ) k ((lyndonWordsOfDiv (Fin σ) k).length - 2) + k =
      (lyndonDeBruijn (Fin σ) k).length - 1 := by
    have h1 := lyndonBlockStart_succ (α := Fin σ) (k := k)
      (i := (lyndonWordsOfDiv (Fin σ) k).length - 2) (by omega)
    rw [show (lyndonWordsOfDiv (Fin σ) k).length - 2 + 1 =
      (lyndonWordsOfDiv (Fin σ) k).length - 1 by omega, hpos_last, hpen_len] at h1
    exact h1.symm
  set a := if i = (lyndonWordsOfDiv (Fin σ) k).length - 1 then 1 else k - j + 1
  have ha_bounds : 1 ≤ a ∧ a ≤ k := by
    rcases hcase with rfl | ⟨rfl, hj1⟩
    · simp only [a, ↓reduceIte]; omega
    · have hne : (lyndonWordsOfDiv (Fin σ) k).length - 2 ≠
          (lyndonWordsOfDiv (Fin σ) k).length - 1 := by omega
      simp only [a, hne, ↓reduceIte]
      rw [hpen_len] at hj; omega
  have hpos_eq : lyndonBlockStart (Fin σ) k i + j = (lyndonDeBruijn (Fin σ) k).length - a := by
    rcases hcase with rfl | ⟨rfl, hj1⟩
    · have hj0 : j = 0 := by rw [hLlast, List.length_singleton] at hj; omega
      subst hj0; simp only [a, ↓reduceIte, Nat.add_zero, hpos_last]
    · have hne : (lyndonWordsOfDiv (Fin σ) k).length - 2 ≠
          (lyndonWordsOfDiv (Fin σ) k).length - 1 := by omega
      simp only [a, hne, ↓reduceIte]
      rw [hpen_len] at hj; omega
  have hcirc0 : circularSubword (lyndonDeBruijn (Fin σ) k) 0 k = List.replicate k a0 := by
    have h1 := circularSubword_lyndonBlockStart hσ hk (i := 0) (by omega)
    rw [lyndonBlockStart_zero] at h1
    rw [h1]
    have h0lt : 0 < (lyndonWordsOfDiv (Fin σ) k).length := by omega
    simp only [lyndonVhat, h0lt, ↓reduceDIte, lyndonWordsOfDiv_zero_eq hσ hk,
      List.length_singleton, Nat.div_one, repeatWord_singleton, a0]
  have hlast_z : ∀ t (ht : t < a),
      (lyndonDeBruijn (Fin σ) k)[(lyndonDeBruijn (Fin σ) k).length - a + t]'(by omega) = z := by
    intro t ht
    by_cases ht_last :
        (lyndonDeBruijn (Fin σ) k).length - a + t = (lyndonDeBruijn (Fin σ) k).length - 1
    · have h1 := lyndonDeBruijn_block_getElem (α := Fin σ) (k := k)
        (i := (lyndonWordsOfDiv (Fin σ) k).length - 1) (j := 0) (by omega) (by rw [hLlast]; simp)
      simp only [hpos_last, Nat.add_zero] at h1
      simpa [ht_last, hLlast, z] using h1
    · have hidx : (lyndonDeBruijn (Fin σ) k).length - a + t =
          lyndonBlockStart (Fin σ) k ((lyndonWordsOfDiv (Fin σ) k).length - 2) +
            (k + 1 - a + t) := by
        omega
      have hblk := lyndonDeBruijn_block_getElem (α := Fin σ) (k := k)
        (i := (lyndonWordsOfDiv (Fin σ) k).length - 2) (j := k + 1 - a + t) (by omega)
        (by rw [hpen_len]; omega)
      have hget : (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2][
          k + 1 - a + t]'(by rw [hpen_len]; omega) = z := by
        have hsucc : k + 1 - a + t = (k - a + t) + 1 := by omega
        simp only [hsucc, hLpen, List.getElem_cons_succ, List.getElem_replicate, z]
      simpa [hidx] using hblk.trans hget
  have hcirc_eq : circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k i + j) k =
      List.replicate a z ++ List.replicate (k - a) a0 := by
    refine List.ext_getElem (by rw [circularSubword_length hN_pos]; simp; omega) fun t ht1 ht2 ↦ ?_
    have htk : t < k := by rw [circularSubword_length hN_pos] at ht1; exact ht1
    rw [circularSubword_getElem hN_pos _ _ _ htk, hpos_eq]
    by_cases hta : t < a
    · have hmod : ((lyndonDeBruijn (Fin σ) k).length - a + t) % (lyndonDeBruijn (Fin σ) k).length =
          (lyndonDeBruijn (Fin σ) k).length - a + t := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [hlast_z t hta, List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · have hmod : ((lyndonDeBruijn (Fin σ) k).length - a + t) % (lyndonDeBruijn (Fin σ) k).length =
          t - a := by
        have h1 : (lyndonDeBruijn (Fin σ) k).length - a + t =
            (lyndonDeBruijn (Fin σ) k).length + (t - a) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      have h0 := congrArg (fun l : List (Fin σ) ↦ l[t - a]?) hcirc0
      rw [List.getElem?_eq_getElem (by rw [circularSubword_length hN_pos]; omega),
        circularSubword_getElem hN_pos _ _ _ (by omega), List.getElem?_replicate] at h0
      simp only [Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : t - a < (lyndonDeBruijn (Fin σ) k).length),
        show t - a < k by omega, ↓reduceIte, Option.some.injEq] at h0
      exact h0
  refine ⟨hcirc_eq, a, List.replicate (k - a) a0, by omega, rfl, ?_, ?_⟩
  · intro hne
    rw [List.head_eq_getElem_zero, List.getElem_replicate]
    exact ne_of_lt ha0_lt_z
  · by_cases hak : a = k
    · rw [hak, Nat.sub_self, List.replicate_zero, List.nil_append]
      exact isNecklace_iff.mpr fun r ↦ by rw [List.rotate_replicate]
    · have h0_neck : IsNecklace (List.replicate k a0) :=
        isNecklace_iff.mpr fun r ↦ by rw [List.rotate_replicate]
      have h1 := isNecklace_take_append_replicate_max (k := k) (a := a) hσ (by omega) (by omega)
        (V := List.replicate k a0) (by simp) h0_neck (by simpa using ha0_lt_z)
      simpa [List.take_replicate, Nat.min_eq_left (by omega : k - a ≤ k)] using h1

private theorem circularSubword_typeB_mid {σ k i j : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi : i < (lyndonWordsOfDiv (Fin σ) k).length - 2)
    (hj1 : (lyndonWordsOfDiv (Fin σ) k)[i].length -
      trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] ≤ j)
    (hj2 : j < (lyndonWordsOfDiv (Fin σ) k)[i].length) :
    let a := (lyndonWordsOfDiv (Fin σ) k)[i].length - j
    let s := (lyndonVhat σ k (i + 1)).take (k - a)
    circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k i + j) k =
        List.replicate a ⟨σ - 1, by omega⟩ ++ s ∧
      IsTypeB hσ (List.replicate a ⟨σ - 1, by omega⟩ ++ s) ∧
      s ≠ List.replicate (k - a) ⟨0, by omega⟩ ∧
      (∀ h : s ≠ [], s.head h ≠ ⟨σ - 1, by omega⟩) := by
  dsimp only
  let a0 : Fin σ := ⟨0, by omega⟩
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hle_z : ∀ c : Fin σ, c ≤ z := fun c ↦ by simp only [z, Fin.le_def]; omega
  have hi' : i < (lyndonWordsOfDiv (Fin σ) k).length := by omega
  have hN_pos : 0 < (lyndonDeBruijn (Fin σ) k).length := by
    rw [length_lyndonDeBruijn (by omega), Fintype.card_fin]; exact Nat.pow_pos (by omega)
  set a := (lyndonWordsOfDiv (Fin σ) k)[i].length - j
  have hr_lt_d := trailingCount_lyndonWord_lt hσ hk (i := i) (by omega)
  have hd_le_k : (lyndonWordsOfDiv (Fin σ) k)[i].length ≤ k :=
    Nat.le_of_dvd (by omega) ((mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi')).2
  have ha_pos : 0 < a := by omega
  have ha_lt_k : a < k := by omega
  set s := (lyndonVhat σ k (i + 1)).take (k - a)
  have hnext_len : (lyndonVhat σ k (i + 1)).length = k :=
    lyndonVhat_length (i := i + 1) (by omega) (by omega)
  have hs_len : s.length = k - a := by simp [s, hnext_len]
  have hcirc_eq : circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k i + j) k =
      List.replicate a z ++ s := by
    refine List.ext_getElem (by rw [circularSubword_length hN_pos]; simp [hs_len]; omega)
      fun t ht1 ht2 ↦ ?_
    have htk : t < k := by rw [circularSubword_length hN_pos] at ht1; exact ht1
    rw [circularSubword_getElem hN_pos _ _ _ htk]
    by_cases hta : t < a
    · have hle := lyndonBlockStart_mono (α := Fin σ) k
        (show i + 1 ≤ (lyndonWordsOfDiv (Fin σ) k).length by omega)
      rw [lyndonBlockStart_succ hi', lyndonBlockStart_length] at hle
      have hmod : (lyndonBlockStart (Fin σ) k i + j + t) % (lyndonDeBruijn (Fin σ) k).length =
          lyndonBlockStart (Fin σ) k i + (j + t) := by
        rw [Nat.add_assoc, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      rw [lyndonDeBruijn_block_getElem hi' (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hz_tr : trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i] =
          trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i] := rfl
      exact trailingCount_getElem_eq z (lyndonWordsOfDiv (Fin σ) k)[i] (by omega) (by omega)
    · have hsum : lyndonBlockStart (Fin σ) k i + j + t =
          lyndonBlockStart (Fin σ) k (i + 1) + (t - a) := by
        rw [lyndonBlockStart_succ hi']; omega
      have h1 : (lyndonDeBruijn (Fin σ) k)[(lyndonBlockStart (Fin σ) k i + j + t) %
          (lyndonDeBruijn (Fin σ) k).length]'(Nat.mod_lt _ hN_pos) =
          (circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k (i + 1)) k)[
            t - a]'(by rw [circularSubword_length hN_pos]; omega) := by
        rw [circularSubword_getElem hN_pos _ _ _ (by omega), hsum]
      rw [h1]
      have h2 : (circularSubword (lyndonDeBruijn (Fin σ) k) (lyndonBlockStart (Fin σ) k (i + 1))
          k)[t - a]'(by rw [circularSubword_length hN_pos]; omega) =
          (lyndonVhat σ k (i + 1))[t - a]'(by
            rw [lyndonVhat_length (by omega) (by omega)]; omega) := by
        simp only [circularSubword_lyndonBlockStart hσ hk
          (show i + 1 ≤ (lyndonWordsOfDiv (Fin σ) k).length - 2 by omega)]
      rw [h2, List.getElem_append_right (by simp; omega)]
      simp [s]
  have hs_head : ∀ h : s ≠ [], s.head h ≠ z := by
    intro h
    rw [List.head_eq_getElem_zero]
    have h0 := lyndonVhat_zero_lt_max hσ hk (i := i + 1) (by omega)
    simpa [s, List.getElem_take] using ne_of_lt h0
  have hneck_s : IsNecklace (s ++ List.replicate a z) :=
    isNecklace_take_append_replicate_max hσ ha_pos ha_lt_k
      (lyndonVhat_length (by omega) (by omega))
      (lyndonVhat_isNecklace (by omega) (by omega))
      (lyndonVhat_zero_lt_max hσ hk (i := i + 1) (by omega))
  have hs_ne_zeros : s ≠ List.replicate (k - a) a0 := by
    intro hEq
    have h0lt : 0 < (lyndonWordsOfDiv (Fin σ) k).length := by omega
    have h0_eq : lyndonVhat σ k 0 = List.replicate k a0 := by
      simp only [lyndonVhat, h0lt, ↓reduceDIte, lyndonWordsOfDiv_zero_eq hσ hk,
        List.length_singleton, Nat.div_one, repeatWord_singleton, a0]
    have hle_i : (lyndonVhat σ k i).take (k - a) = List.replicate (k - a) a0 := by
      have h1 := list_take_le_of_le (lyndonVhat_mono_le (σ := σ) (k := k) (i := 0) (j := i)
        (by omega) h0lt hi' (Nat.zero_le _)) (k - a)
      have h2 := list_take_le_of_le (lyndonVhat_mono (σ := σ) (k := k) (i := i) (j := i + 1)
        (by omega) hi' (by omega) (by omega)).le (k - a)
      rw [h0_eq, List.take_replicate, Nat.min_eq_left (by omega)] at h1
      rw [show (lyndonVhat σ k (i + 1)).take (k - a) = List.replicate (k - a) a0 from hEq] at h2
      exact le_antisymm h2 h1
    have hvi_eq : lyndonVhat σ k i = List.replicate (k - a) a0 ++ List.replicate a z := by
      refine List.ext_getElem (by rw [lyndonVhat_length (by omega) hi']; simp; omega)
        fun t ht1 ht2 ↦ ?_
      by_cases ht : t < k - a
      · have h1 := congrArg (fun l : List (Fin σ) ↦ l[t]?) hle_i
        rw [List.getElem?_take_of_lt ht, List.getElem?_eq_getElem ht1,
          List.getElem?_replicate] at h1
        simp only [ht, ↓reduceIte, Option.some.injEq] at h1
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        exact h1
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact trailingCount_getElem_eq z (lyndonVhat σ k i)
          (by rw [lyndonVhat_length (by omega) hi',
            trailingCount_lyndonVhat_eq hσ hk (by omega)]; omega) ht1
    have hnext_le : lyndonVhat σ k (i + 1) ≤ lyndonVhat σ k i := by
      rw [hvi_eq]
      conv_lhs => rw [← List.take_append_drop (k - a) (lyndonVhat σ k (i + 1))]
      rw [show (lyndonVhat σ k (i + 1)).take (k - a) = List.replicate (k - a) a0 from hEq]
      by_contra hgt
      push Not at hgt
      have hgt' := (list_lt_append_left_iff (List.replicate (k - a) a0)).mp hgt
      obtain ⟨t, ht1, ht2, _, hltt⟩ :=
        exists_diff_of_lt_of_length_eq (by simp [hnext_len]; omega) hgt'
      rw [List.getElem_replicate] at hltt
      exact not_lt_of_ge (hle_z _) hltt
    exact not_lt_of_ge hnext_le
      (lyndonVhat_mono (σ := σ) (k := k) (i := i) (j := i + 1) (by omega) hi' (by omega) (by omega))
  exact ⟨hcirc_eq, ⟨a, s, ha_pos, rfl, hs_head, hneck_s⟩, hs_ne_zeros, hs_head⟩

private theorem typeB_mid_contra_lt {σ k i₁ i₂ j₂ : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k)
    (hi₁ : i₁ < (lyndonWordsOfDiv (Fin σ) k).length - 2)
    (hi₂ : i₂ < (lyndonWordsOfDiv (Fin σ) k).length - 2)
    (hii : i₁ < i₂)
    (hj₂1 : (lyndonWordsOfDiv (Fin σ) k)[i₂].length -
      trailingCount ⟨σ - 1, by omega⟩ (lyndonWordsOfDiv (Fin σ) k)[i₂] ≤ j₂)
    (hj₂2 : j₂ < (lyndonWordsOfDiv (Fin σ) k)[i₂].length)
    (hseq : (lyndonVhat σ k (i₁ + 1)).take (k - ((lyndonWordsOfDiv (Fin σ) k)[i₂].length - j₂)) =
      (lyndonVhat σ k (i₂ + 1)).take (k - ((lyndonWordsOfDiv (Fin σ) k)[i₂].length - j₂))) :
    False := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hle_z : ∀ c : Fin σ, c ≤ z := fun c ↦ by simp only [z, Fin.le_def]; omega
  have hi₂' : i₂ < (lyndonWordsOfDiv (Fin σ) k).length := by omega
  set a := (lyndonWordsOfDiv (Fin σ) k)[i₂].length - j₂
  have hd_le : (lyndonWordsOfDiv (Fin σ) k)[i₂].length ≤ k :=
    Nat.le_of_dvd (by omega) ((mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi₂')).2
  have h1 := list_take_le_of_le (lyndonVhat_mono_le (σ := σ) (k := k) (i := i₁ + 1) (j := i₂)
    (by omega) (by omega) hi₂' (by omega)) (k - a)
  have h2 := list_take_le_of_le (lyndonVhat_mono (σ := σ) (k := k) (i := i₂) (j := i₂ + 1)
    (by omega) hi₂' (by omega) (by omega)).le (k - a)
  rw [hseq] at h1
  have htake_eq : (lyndonVhat σ k i₂).take (k - a) = (lyndonVhat σ k (i₂ + 1)).take (k - a) :=
    le_antisymm h2 h1
  have hdrop_eq : (lyndonVhat σ k i₂).drop (k - a) = List.replicate a z := by
    refine List.ext_getElem (by simp [lyndonVhat_length (by omega) hi₂']; omega)
      fun t ht1 ht2 ↦ ?_
    rw [List.getElem_drop, List.getElem_replicate]
    exact trailingCount_getElem_eq z (lyndonVhat σ k i₂)
      (by rw [lyndonVhat_length (by omega) hi₂',
        trailingCount_lyndonVhat_eq hσ hk (by omega)]; omega)
      (by simp [lyndonVhat_length (by omega) hi₂'] at ht1 ⊢; omega)
  have hnext_le : lyndonVhat σ k (i₂ + 1) ≤ lyndonVhat σ k i₂ := by
    conv_lhs => rw [← List.take_append_drop (k - a) (lyndonVhat σ k (i₂ + 1))]
    conv_rhs => rw [← List.take_append_drop (k - a) (lyndonVhat σ k i₂)]
    rw [← htake_eq, hdrop_eq]
    by_contra hgt
    push Not at hgt
    have hgt' := (list_lt_append_left_iff ((lyndonVhat σ k i₂).take (k - a))).mp hgt
    have hnext_len : (lyndonVhat σ k (i₂ + 1)).length = k :=
      lyndonVhat_length (σ := σ) (k := k) (i := i₂ + 1) (by omega) (by omega)
    obtain ⟨t, ht1, ht2, _, hltt⟩ :=
      exists_diff_of_lt_of_length_eq (by simp [hnext_len]; omega) hgt'
    rw [List.getElem_replicate] at hltt
    exact not_lt_of_ge (hle_z _) hltt
  exact not_lt_of_ge hnext_le (lyndonVhat_mono (by omega) hi₂' (by omega) (by omega))

/-- **Fredricksen–Maiorana theorem on `Fin σ`** (`σ ≥ 2`, `k ≥ 2`): `lyndonDeBruijn (Fin σ) k` is
a de Bruijn sequence of order `k`. -/
theorem isDeBruijnSeq_lyndonDeBruijn_fin {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 2 ≤ k) :
    IsDeBruijnSeq k (lyndonDeBruijn (Fin σ) k) := by
  let a0 : Fin σ := ⟨0, by omega⟩
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have ha0_lt_z : a0 < z := by simp only [a0, z, Fin.lt_def]; omega
  have hM := lyndonWordsOfDiv_length_ge_three hσ hk
  have hN : (lyndonDeBruijn (Fin σ) k).length = σ ^ k := by
    simpa using length_lyndonDeBruijn (α := Fin σ) (by omega)
  have hN_pos : 0 < (lyndonDeBruijn (Fin σ) k).length := by rw [hN]; exact Nat.pow_pos (by omega)
  have hLlast := lyndonWordsOfDiv_last_eq hσ hk
  have hLpen := lyndonWordsOfDiv_pen_eq hσ hk
  have hpen_len : (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2].length =
      k := by
    rw [hLpen]; simp; omega
  have hnotA_to_mid : ∀ {i j : ℕ} (hi : i < (lyndonWordsOfDiv (Fin σ) k).length)
      (hj : j < (lyndonWordsOfDiv (Fin σ) k)[i].length),
      ¬ (i < (lyndonWordsOfDiv (Fin σ) k).length - 1 ∧
        j < (lyndonWordsOfDiv (Fin σ) k)[i].length -
          trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i]) →
      ¬ (i = (lyndonWordsOfDiv (Fin σ) k).length - 1 ∨
        (i = (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧ 1 ≤ j)) →
      i < (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧
        (lyndonWordsOfDiv (Fin σ) k)[i].length -
          trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i] ≤ j := by
    intro i j hi hj hnotA hnotEnd
    have hi_lt : i < (lyndonWordsOfDiv (Fin σ) k).length - 2 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · have hj0 : j = 0 := by by_contra hne; exact hnotEnd (Or.inr ⟨rfl, by omega⟩)
        have htr := trailingCount_lyndonWord_lt hσ hk
          (i := (lyndonWordsOfDiv (Fin σ) k).length - 2) (by omega)
        have hz_tr : trailingCount z
            (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] =
            trailingCount ⟨σ - 1, by omega⟩
              (lyndonWordsOfDiv (Fin σ) k)[(lyndonWordsOfDiv (Fin σ) k).length - 2] := rfl
        exact hnotA ⟨by omega, by omega⟩
      · exact hnotEnd (Or.inl (by omega))
    exact ⟨hi_lt, by by_contra hlt; exact hnotA ⟨by omega, not_le.mp hlt⟩⟩
  have hinj : ∀ p₁ p₂, p₁ < (lyndonDeBruijn (Fin σ) k).length →
      p₂ < (lyndonDeBruijn (Fin σ) k).length →
      circularSubword (lyndonDeBruijn (Fin σ) k) p₁ k =
        circularSubword (lyndonDeBruijn (Fin σ) k) p₂ k → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ hEq
    obtain ⟨i₁, hi₁, j₁, hj₁, rfl⟩ := exists_lyndonBlock_of_lt hp₁
    obtain ⟨i₂, hi₂, j₂, hj₂, rfl⟩ := exists_lyndonBlock_of_lt hp₂
    by_cases hA₁ : i₁ < (lyndonWordsOfDiv (Fin σ) k).length - 1 ∧
        j₁ < (lyndonWordsOfDiv (Fin σ) k)[i₁].length -
          trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i₁]
    · by_cases hA₂ : i₂ < (lyndonWordsOfDiv (Fin σ) k).length - 1 ∧
          j₂ < (lyndonWordsOfDiv (Fin σ) k)[i₂].length -
            trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i₂]
      · rw [circularSubword_typeA_eq hσ hk hA₁.1 hA₁.2,
          circularSubword_typeA_eq hσ hk hA₂.1 hA₂.2] at hEq
        set W := (lyndonVhat σ k i₁).rotate j₁
        have hW_len : W.length = k := by simp [W, lyndonVhat_length (by omega) hi₁]
        obtain ⟨_, _, huniq⟩ := existsUnique_lyndon_root (w := W) (by omega)
        have hmem1 := (mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi₁)
        have hmem2 := (mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hi₂)
        have h1 := huniq ((lyndonWordsOfDiv (Fin σ) k)[i₁], j₁)
          ⟨hmem1.1, by rw [hW_len]; exact hmem1.2, hj₁,
            by rw [hW_len]; simp [W, lyndonVhat, hi₁]⟩
        have h2 := huniq ((lyndonWordsOfDiv (Fin σ) k)[i₂], j₂)
          ⟨hmem2.1, by rw [hW_len]; exact hmem2.2, hj₂,
            by rw [hW_len, hEq]; simp [lyndonVhat, hi₂]⟩
        have h12 := h1.trans h2.symm
        have hi_eq : i₁ = i₂ :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (nodup_lyndonWordsOfDiv k))
            (a₁ := ⟨i₁, hi₁⟩) (a₂ := ⟨i₂, hi₂⟩) (congrArg Prod.fst h12))
        have hj_eq : j₁ = j₂ := congrArg Prod.snd h12
        rw [hi_eq, hj_eq]
      · exfalso
        rw [circularSubword_typeA_eq hσ hk hA₁.1 hA₁.2] at hEq
        refine not_isTypeB_typeA hσ hk hA₁.1 hA₁.2 (hEq ▸ ?_)
        by_cases h2end : i₂ = (lyndonWordsOfDiv (Fin σ) k).length - 1 ∨
            (i₂ = (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧ 1 ≤ j₂)
        · have hB := circularSubword_typeB_end hσ hk hi₂ hj₂ h2end
          exact hB.1 ▸ hB.2
        · obtain ⟨hi₂_lt, hj₂_ge⟩ := hnotA_to_mid hi₂ hj₂ hA₂ h2end
          have hB := circularSubword_typeB_mid hσ hk hi₂_lt hj₂_ge hj₂
          exact hB.1 ▸ hB.2.1
    · by_cases hA₂ : i₂ < (lyndonWordsOfDiv (Fin σ) k).length - 1 ∧
          j₂ < (lyndonWordsOfDiv (Fin σ) k)[i₂].length -
            trailingCount z (lyndonWordsOfDiv (Fin σ) k)[i₂]
      · exfalso
        rw [circularSubword_typeA_eq hσ hk hA₂.1 hA₂.2] at hEq
        refine not_isTypeB_typeA hσ hk hA₂.1 hA₂.2 (hEq.symm ▸ ?_)
        by_cases h1end : i₁ = (lyndonWordsOfDiv (Fin σ) k).length - 1 ∨
            (i₁ = (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧ 1 ≤ j₁)
        · have hB := circularSubword_typeB_end hσ hk hi₁ hj₁ h1end
          exact hB.1 ▸ hB.2
        · obtain ⟨hi₁_lt, hj₁_ge⟩ := hnotA_to_mid hi₁ hj₁ hA₁ h1end
          have hB := circularSubword_typeB_mid hσ hk hi₁_lt hj₁_ge hj₁
          exact hB.1 ▸ hB.2.1
      · by_cases h1end : i₁ = (lyndonWordsOfDiv (Fin σ) k).length - 1 ∨
            (i₁ = (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧ 1 ≤ j₁)
        · by_cases h2end : i₂ = (lyndonWordsOfDiv (Fin σ) k).length - 1 ∨
              (i₂ = (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧ 1 ≤ j₂)
          · rw [(circularSubword_typeB_end hσ hk hi₁ hj₁ h1end).1,
              (circularSubword_typeB_end hσ hk hi₂ hj₂ h2end).1] at hEq
            have hhead0 : ∀ n (h : List.replicate n a0 ≠ []), (List.replicate n a0).head h ≠ z :=
              fun n h ↦ by
                rw [List.head_eq_getElem_zero, List.getElem_replicate]; exact ne_of_lt ha0_lt_z
            have ha_eq := (decomp_max_uniq hσ (hhead0 _) (hhead0 _) hEq).1
            have hne_end : (lyndonWordsOfDiv (Fin σ) k).length - 2 ≠
                (lyndonWordsOfDiv (Fin σ) k).length - 1 := by omega
            rcases h1end with rfl | ⟨rfl, hj₁1⟩ <;> rcases h2end with rfl | ⟨rfl, hj₂1⟩
            · have hj10 : j₁ = 0 := by rw [hLlast, List.length_singleton] at hj₁; omega
              have hj20 : j₂ = 0 := by rw [hLlast, List.length_singleton] at hj₂; omega
              rw [hj10, hj20]
            · simp only [↓reduceIte, hne_end] at ha_eq
              rw [hpen_len] at hj₂; omega
            · simp only [↓reduceIte, hne_end] at ha_eq
              rw [hpen_len] at hj₁; omega
            · simp only [hne_end, ↓reduceIte] at ha_eq
              rw [hpen_len] at hj₁ hj₂
              rw [show j₁ = j₂ by omega]
          · exfalso
            obtain ⟨hi₂_lt, hj₂_ge⟩ := hnotA_to_mid hi₂ hj₂ hA₂ h2end
            have hmid₂ := circularSubword_typeB_mid hσ hk hi₂_lt hj₂_ge hj₂
            rw [(circularSubword_typeB_end hσ hk hi₁ hj₁ h1end).1, hmid₂.1] at hEq
            have ⟨ha_eq, hs_eq⟩ := decomp_max_uniq hσ (fun h ↦ by
              rw [List.head_eq_getElem_zero, List.getElem_replicate]; exact ne_of_lt ha0_lt_z)
              hmid₂.2.2.2 hEq
            exact hmid₂.2.2.1 (ha_eq ▸ hs_eq.symm)
        · by_cases h2end : i₂ = (lyndonWordsOfDiv (Fin σ) k).length - 1 ∨
              (i₂ = (lyndonWordsOfDiv (Fin σ) k).length - 2 ∧ 1 ≤ j₂)
          · exfalso
            obtain ⟨hi₁_lt, hj₁_ge⟩ := hnotA_to_mid hi₁ hj₁ hA₁ h1end
            have hmid₁ := circularSubword_typeB_mid hσ hk hi₁_lt hj₁_ge hj₁
            rw [hmid₁.1, (circularSubword_typeB_end hσ hk hi₂ hj₂ h2end).1] at hEq
            have ⟨ha_eq, hs_eq⟩ := decomp_max_uniq hσ hmid₁.2.2.2 (fun h ↦ by
              rw [List.head_eq_getElem_zero, List.getElem_replicate]; exact ne_of_lt ha0_lt_z) hEq
            exact hmid₁.2.2.1 (ha_eq ▸ hs_eq)
          · obtain ⟨hi₁_lt, hj₁_ge⟩ := hnotA_to_mid hi₁ hj₁ hA₁ h1end
            obtain ⟨hi₂_lt, hj₂_ge⟩ := hnotA_to_mid hi₂ hj₂ hA₂ h2end
            have hmid₁ := circularSubword_typeB_mid hσ hk hi₁_lt hj₁_ge hj₁
            have hmid₂ := circularSubword_typeB_mid hσ hk hi₂_lt hj₂_ge hj₂
            rw [hmid₁.1, hmid₂.1] at hEq
            have ⟨ha_eq, hs_eq⟩ := decomp_max_uniq hσ hmid₁.2.2.2 hmid₂.2.2.2 hEq
            have hi_eq : i₁ = i₂ := by
              rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
              · exact (typeB_mid_contra_lt hσ hk hi₁_lt hi₂_lt hlt hj₂_ge hj₂
                  (ha_eq ▸ hs_eq)).elim
              · exact heq
              · exact (typeB_mid_contra_lt hσ hk hi₂_lt hi₁_lt hgt hj₁_ge hj₁
                  (ha_eq ▸ hs_eq.symm)).elim
            subst hi_eq
            rw [show j₁ = j₂ by omega]
  classical
  let W : Finset (List (Fin σ)) := (allWordsOfLen (Fin σ) k).toFinset
  have hcard_W : W.card = (lyndonDeBruijn (Fin σ) k).length := by
    rw [List.toFinset_card_of_nodup (nodup_allWordsOfLen k), length_allWordsOfLen,
      Fintype.card_fin, hN]
  have himg : (Finset.range (lyndonDeBruijn (Fin σ) k).length).image
      (fun p ↦ circularSubword (lyndonDeBruijn (Fin σ) k) p k) = W :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun p _ ↦ by
        simp only [W, List.mem_toFinset, mem_allWordsOfLen, circularSubword_length hN_pos])
      (by
        rw [Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h ↦
            hinj p₁ p₂ (Finset.mem_range.mp (Finset.mem_coe.mp hp₁))
              (Finset.mem_range.mp (Finset.mem_coe.mp hp₂)) h),
          Finset.card_range, hcard_W])
  rw [isDeBruijnSeq_iff]
  intro w hw
  have hw_mem : w ∈ (Finset.range (lyndonDeBruijn (Fin σ) k).length).image
      (fun p ↦ circularSubword (lyndonDeBruijn (Fin σ) k) p k) := by
    rw [himg]; simp only [W, List.mem_toFinset, mem_allWordsOfLen, hw]
  obtain ⟨p, hp, hfp⟩ := Finset.mem_image.mp hw_mem
  exact ⟨p, ⟨Finset.mem_range.mp hp, hfp⟩,
    fun q ⟨hq, hfq⟩ ↦ hinj q p hq (Finset.mem_range.mp hp) (hfq.trans hfp.symm)⟩

end FinLyndonStructure

end

end Papers.arxiv_2407_15599
