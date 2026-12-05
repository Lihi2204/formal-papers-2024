module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Multi-dimensional Approximate
   Counting", arXiv:2411.03071, https://arxiv.org/abs/2411.03071. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variable-Length Integer Encoding

This module formalizes the variable-length integer encoding over `{0, 1, |}` (Definition 3,
`def:code`) and its four length properties (Lemma 1, `lem:encoding`) from Dingyu Wang,
*Multi-dimensional Approximate Counting* (`arXiv:2411.03071`).

## Main definitions

* `Papers.arxiv_2411_03071.CodeSymbol`: the three-symbol alphabet `{0, 1, |}`.
* `Papers.arxiv_2411_03071.encodeNat`: variable-length encoding of `k : ℕ`.
* `Papers.arxiv_2411_03071.encodeVec`: concatenated encoding of `V : Fin d → ℕ`.
* `Papers.arxiv_2411_03071.psi`: encoding length `ψ(k)` of a natural number `k`.
* `Papers.arxiv_2411_03071.psiVec`: total encoding length `ψ(V) = ∑ j, ψ(V j)`.

## Main results

* `Papers.arxiv_2411_03071.encodeVec_injective`: vectors are uniquely decodable from their code.
* `Papers.arxiv_2411_03071.card_validRel_le`: the number of vectors `V : Fin d → ℕ` with
  `ψ(V) ≤ M` is at most `3 ^ (M + 1)`.
* `Papers.arxiv_2411_03071.psiVec_le_log_bound`: `ψ(V) ≤ 2d + ∑ j, log₂(1 + V j)`
  (Lemma 1, item 1).
* `Papers.arxiv_2411_03071.psiVec_update_succ_le`: `ψ(V + e_j) ≤ ψ(V) + 1` (Lemma 1, item 2).
* `Papers.arxiv_2411_03071.psiVec_le_floor_half_add`: `ψ(⌊V/2⌋) ≥ ψ(V) - 2d` (Lemma 1, item 3).
* `Papers.arxiv_2411_03071.psiVec_ceil_half_le`: if `∃ j, V j ≥ 3`, then
  `ψ(⌈V/2⌉) ≤ ψ(V) - 1` (Lemma 1, item 4).
-/

public section

namespace Papers.arxiv_2411_03071

/-- The three-symbol code alphabet `{0, 1, |}` (Definition 3, `def:code`). -/
inductive CodeSymbol : Type
  | /-- Binary digit `0`. -/ zero
  | /-- Binary digit `1`. -/ one
  | /-- Separator `|`. -/ sep
  deriving DecidableEq, Repr

/-- `CodeSymbol` is finite with cardinality `3`. -/
instance instFintypeCodeSymbol : Fintype CodeSymbol where
  elems := {.zero, .one, .sep}
  complete := fun x ↦ by cases x <;> simp

/-- Cardinality of `CodeSymbol` is `3`. -/
@[simp]
theorem card_codeSymbol : Fintype.card CodeSymbol = 3 := rfl

/-- Binary digits of a positive integer `m` in most-significant-bit-first order (without separator).
-/
def binaryBits (m : ℕ) : List CodeSymbol :=
  ((Nat.digits 2 m).reverse).map fun b ↦ if b = 0 then CodeSymbol.zero else CodeSymbol.one

private theorem binaryBits_no_sep (m : ℕ) : CodeSymbol.sep ∉ binaryBits m := by
  simp only [binaryBits, List.mem_map, not_exists, not_and]
  intro b _
  split_ifs <;> simp

private theorem binaryBits_length {m : ℕ} (hm : 1 ≤ m) :
    (binaryBits m).length = Nat.log 2 m + 1 := by
  simp only [binaryBits, List.length_map, List.length_reverse]
  apply le_antisymm
  · exact (Nat.digits_length_le_iff (by norm_num) m).mpr
      (Nat.lt_pow_succ_log_self (by norm_num) m)
  · by_contra hlt
    push Not at hlt
    have hle : (Nat.digits 2 m).length ≤ Nat.log 2 m := by omega
    have h1 := (Nat.digits_length_le_iff (by norm_num) m).mp hle
    have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    omega

private theorem binaryBits_head_one {m : ℕ} (hm : 1 ≤ m) :
    (binaryBits m).head? = some CodeSymbol.one := by
  have hne : Nat.digits 2 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits 2 m).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 2 (by omega)
  have hlt : (Nat.digits 2 m).getLast hne < 2 :=
    Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
  have hone : (Nat.digits 2 m).getLast hne = 1 := by omega
  simp only [binaryBits, List.head?_map, List.head?_reverse, List.getLast?_eq_some_getLast hne,
    Option.map_some, hone]
  rfl

private theorem binaryBits_injective {a b : ℕ} (h : binaryBits a = binaryBits b) : a = b := by
  have hrev : (Nat.digits 2 a).reverse = (Nat.digits 2 b).reverse := by
    have hmap : List.map (fun x ↦ if x = 0 then CodeSymbol.zero else CodeSymbol.one)
        (Nat.digits 2 a).reverse =
      List.map (fun x ↦ if x = 0 then CodeSymbol.zero else CodeSymbol.one)
        (Nat.digits 2 b).reverse := h
    have hlen : (Nat.digits 2 a).reverse.length = (Nat.digits 2 b).reverse.length := by
      have := congrArg List.length hmap
      simpa using this
    refine List.ext_getElem hlen fun i hia hib ↦ ?_
    have hi := congrArg (fun l ↦ l[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib,
      Option.map_some, Option.some.injEq] at hi
    have ha2 : (Nat.digits 2 a).reverse[i] < 2 :=
      Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp (List.getElem_mem hia))
    have hb2 : (Nat.digits 2 b).reverse[i] < 2 :=
      Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp (List.getElem_mem hib))
    split_ifs at hi with h1 h2 h2 <;> simp at hi <;> omega
  have hdig : Nat.digits 2 a = Nat.digits 2 b := List.reverse_injective hrev
  have := congrArg (Nat.ofDigits 2) hdig
  simpa [Nat.ofDigits_digits] using this

/-- Variable-length integer encoding over `{0, 1, |}` (Definition 3, `def:code`):
`0 ↦ |`, `1 ↦ 0|`, and `k ≥ 2 ↦ [k - 1]₂|`. -/
def encodeNat : ℕ → List CodeSymbol
  | 0 => [CodeSymbol.sep]
  | 1 => [CodeSymbol.zero, CodeSymbol.sep]
  | k + 2 => binaryBits (k + 1) ++ [CodeSymbol.sep]

/-- Code length `ψ(k)` of a natural number `k` (Definition 3, `def:code`). -/
def psi (k : ℕ) : ℕ := (encodeNat k).length

/-- Variable-length encoding of a vector `V : Fin d → ℕ` by concatenating coordinate codes
(Definition 3, `def:code`). -/
def encodeVec {d : ℕ} (V : Fin d → ℕ) : List CodeSymbol :=
  (List.finRange d).flatMap fun j ↦ encodeNat (V j)

/-- Total code length `ψ(V) = ∑ j, ψ(V j)` of a vector `V : Fin d → ℕ`
(Definition 3, `def:code`). -/
@[expose]
def psiVec {d : ℕ} (V : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, psi (V j)

/-- Exact closed form of `ψ(0) = 1`. -/
@[simp]
theorem psi_zero : psi 0 = 1 := by
  simp [psi, encodeNat]

/-- Exact closed form of `ψ(1) = 2`. -/
@[simp]
theorem psi_one : psi 1 = 2 := by
  simp [psi, encodeNat]

/-- Exact closed form of `ψ(k)` for `k ≥ 2`: `ψ(k) = ⌊log₂(k - 1)⌋ + 2`. -/
theorem psi_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) : psi k = Nat.log 2 (k - 1) + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  simp only [psi, encodeNat, List.length_append, List.length_singleton,
    binaryBits_length (Nat.succ_pos m)]

/-- The length of `encodeVec V` equals `psiVec V`. -/
theorem length_encodeVec {d : ℕ} (V : Fin d → ℕ) : (encodeVec V).length = psiVec V := by
  have h : (encodeVec V).length = ((List.finRange d).map fun j ↦ psi (V j)).sum := by
    simp [encodeVec, psi, List.length_flatMap]
  rw [h, psiVec, ← Fin.sum_univ_def]

/-- `psiVec` of the zero vector equals `d`. -/
@[simp]
theorem psiVec_zero (d : ℕ) : psiVec (fun _ : Fin d ↦ 0) = d := by
  simp [psiVec]

/-- Explicit table verification for `k = 0, ..., 7` (Definition 3, `def:code`). -/
theorem encodeNat_table :
    encodeNat 0 = [.sep] ∧
    encodeNat 1 = [.zero, .sep] ∧
    encodeNat 2 = [.one, .sep] ∧
    encodeNat 3 = [.one, .zero, .sep] ∧
    encodeNat 4 = [.one, .one, .sep] ∧
    encodeNat 5 = [.one, .zero, .zero, .sep] ∧
    encodeNat 6 = [.one, .zero, .one, .sep] ∧
    encodeNat 7 = [.one, .one, .zero, .sep] := by
  decide

/-- Verification of the worked example `V = (3, 0, 4, 0, 1) ↦ 10||11||0|` (Definition 3). -/
theorem encodeVec_example :
    encodeVec ![3, 0, 4, 0, 1] =
      [.one, .zero, .sep, .sep, .one, .one, .sep, .sep, .zero, .sep] := by
  decide

private theorem encodeNat_split_prefix (k : ℕ) :
    ∃ p : List CodeSymbol, CodeSymbol.sep ∉ p ∧ encodeNat k = p ++ [CodeSymbol.sep] := by
  match k with
  | 0 => exact ⟨[], by simp, rfl⟩
  | 1 => exact ⟨[.zero], by simp, rfl⟩
  | m + 2 => exact ⟨binaryBits (m + 1), binaryBits_no_sep (m + 1), rfl⟩

private theorem prefix_sep_cancel {p₁ p₂ r₁ r₂ : List CodeSymbol}
    (hp₁ : CodeSymbol.sep ∉ p₁) (hp₂ : CodeSymbol.sep ∉ p₂)
    (h : p₁ ++ CodeSymbol.sep :: r₁ = p₂ ++ CodeSymbol.sep :: r₂) :
    p₁ = p₂ ∧ r₁ = r₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => simpa using h
    | cons b t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (by intro hb; exact hp₂ (hb ▸ List.mem_cons_self))
  | cons a t ih =>
    cases p₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (by intro ha; exact hp₁ (ha ▸ List.mem_cons_self))
    | cons b s =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hts := ih (fun hm ↦ hp₁ (List.mem_cons_of_mem a hm))
        (fun hm ↦ hp₂ (List.mem_cons_of_mem b hm)) h.2
      exact ⟨congrArg₂ List.cons h.1 hts.1, hts.2⟩

/-- `encodeNat` is injective. -/
theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  match a, b with
  | 0, 0 => rfl
  | 0, 1 => simp [encodeNat] at h
  | 0, m + 2 =>
    have hlen := congrArg List.length h
    simp [encodeNat, binaryBits_length (Nat.succ_pos m)] at hlen
  | 1, 0 => simp [encodeNat] at h
  | 1, 1 => rfl
  | 1, m + 2 =>
    have hhead := congrArg List.head? h
    have hne : binaryBits (m + 1) ≠ [] := by
      intro he
      have := binaryBits_length (Nat.succ_pos m)
      simp [he] at this
    simp only [encodeNat, List.head?_cons, List.head?_append_of_ne_nil _ hne,
      binaryBits_head_one (Nat.succ_pos m)] at hhead
    simp at hhead
  | m + 2, 0 =>
    have hlen := congrArg List.length h
    simp [encodeNat, binaryBits_length (Nat.succ_pos m)] at hlen
  | m + 2, 1 =>
    have hhead := congrArg List.head? h
    have hne : binaryBits (m + 1) ≠ [] := by
      intro he
      have := binaryBits_length (Nat.succ_pos m)
      simp [he] at this
    simp only [encodeNat, List.head?_cons, List.head?_append_of_ne_nil _ hne,
      binaryBits_head_one (Nat.succ_pos m)] at hhead
    simp at hhead
  | m + 2, n + 2 =>
    simp only [encodeNat, List.append_cancel_right_eq] at h
    have := binaryBits_injective h
    omega

/-- `encodeVec` is injective: distinct integer vectors have distinct concatenated encodings. -/
theorem encodeVec_injective {d : ℕ} : Function.Injective (@encodeVec d) := by
  intro V W hVW
  have haux : ∀ l : List (Fin d),
      (l.flatMap fun j ↦ encodeNat (V j)) = (l.flatMap fun j ↦ encodeNat (W j)) →
        ∀ j ∈ l, V j = W j := by
    intro l
    induction l with
    | nil => intro _ _ hj; simp at hj
    | cons a t ih =>
      intro h
      simp only [List.flatMap_cons] at h
      obtain ⟨p₁, hp₁, he₁⟩ := encodeNat_split_prefix (V a)
      obtain ⟨p₂, hp₂, he₂⟩ := encodeNat_split_prefix (W a)
      rw [he₁, he₂, List.append_assoc, List.append_assoc] at h
      simp only [List.singleton_append] at h
      obtain ⟨hp, hr⟩ := prefix_sep_cancel hp₁ hp₂ h
      have ha : V a = W a := encodeNat_injective (by rw [he₁, he₂, hp])
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hjt
      · exact ha
      · exact ih hr j hjt
  funext j
  exact haux (List.finRange d) hVW j (List.mem_finRange j)

/-- A vector `V : Fin d → ℕ` whose variable-length encoding uses at most `M` symbols. -/
@[ext]
structure ValidRel (d M : ℕ) where
  /-- Underlying relative count vector in `ℕ^d`. -/
  vec : Fin d → ℕ
  /-- Code length respects the budget `M`. -/
  psi_le : psiVec vec ≤ M

/-- Every coordinate of `V : ValidRel d M` is bounded by `2 ^ M`. -/
theorem ValidRel.coord_le {d M : ℕ} (v : ValidRel d M) (j : Fin d) : v.vec j ≤ 2 ^ M := by
  have hpsi : psi (v.vec j) ≤ M :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans v.psi_le
  by_cases h2 : 2 ≤ v.vec j
  · rw [psi_eq_of_two_le h2] at hpsi
    have hlog : Nat.log 2 (v.vec j - 1) + 1 ≤ M := by omega
    have hlt : v.vec j - 1 < 2 ^ (Nat.log 2 (v.vec j - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (v.vec j - 1)
    have hpow : 2 ^ (Nat.log 2 (v.vec j - 1) + 1) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) hlog
    omega
  · have hpow : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    omega

/-- Explicit `Fintype` instance on `ValidRel d M`. -/
noncomputable instance instFintypeValidRel (d M : ℕ) : Fintype (ValidRel d M) := by
  classical
  refine Fintype.ofInjective (fun v : ValidRel d M ↦
    (fun j : Fin d ↦ (⟨v.vec j, Nat.lt_succ_of_le (v.coord_le j)⟩ : Fin (2 ^ M + 1)))) ?_
  intro a b hab
  ext j
  exact congrArg Fin.val (congrFun hab j)

private theorem sigma_fin_fun_ext {M : ℕ} {l₁ l₂ : Fin (M + 1)}
    {f : Fin l₁.val → CodeSymbol} {g : Fin l₂.val → CodeSymbol}
    (h : (⟨l₁, f⟩ : Σ l : Fin (M + 1), Fin l.val → CodeSymbol) = ⟨l₂, g⟩)
    (i : ℕ) (hi₁ : i < l₁.val) (hi₂ : i < l₂.val) :
    f ⟨i, hi₁⟩ = g ⟨i, hi₂⟩ := by
  cases h
  rfl

private theorem sum_range_three_pow_le (M : ℕ) :
    ∑ l ∈ Finset.range (M + 1), 3 ^ l ≤ 3 ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by ring
    omega

/-- The number of vectors `V : Fin d → ℕ` with `ψ(V) ≤ M` is at most `3 ^ (M + 1)`. -/
theorem card_validRel_le (d M : ℕ) : Fintype.card (ValidRel d M) ≤ 3 ^ (M + 1) := by
  let enc : ValidRel d M → Σ l : Fin (M + 1), Fin l.val → CodeSymbol :=
    fun v ↦
      ⟨⟨(encodeVec v.vec).length, Nat.lt_succ_of_le ((length_encodeVec v.vec).le.trans v.psi_le)⟩,
        fun i ↦ (encodeVec v.vec)[i.val]'i.isLt⟩
  have henc : Function.Injective enc := by
    intro a b hab
    have hlen : (encodeVec a.vec).length = (encodeVec b.vec).length :=
      congrArg (fun x ↦ x.1.val) hab
    have hlist : encodeVec a.vec = encodeVec b.vec := by
      refine List.ext_getElem hlen fun i hia hib ↦ ?_
      exact sigma_fin_fun_ext hab i hia hib
    ext j
    exact congrFun (encodeVec_injective hlist) j
  calc
    Fintype.card (ValidRel d M)
      ≤ Fintype.card (Σ l : Fin (M + 1), Fin l.val → CodeSymbol) :=
        Fintype.card_le_of_injective enc henc
    _ = ∑ l : Fin (M + 1), 3 ^ l.val := by
        simp [Fintype.card_sigma, Fintype.card_pi, card_codeSymbol]
    _ = ∑ l ∈ Finset.range (M + 1), 3 ^ l := Fin.sum_univ_eq_sum_range (fun l ↦ 3 ^ l) (M + 1)
    _ ≤ 3 ^ (M + 1) := sum_range_three_pow_le M

/-- `psi` is monotone non-decreasing on `ℕ`. -/
theorem psi_mono : Monotone psi := by
  intro a b hab
  by_cases ha : 2 ≤ a
  · have hb : 2 ≤ b := ha.trans hab
    rw [psi_eq_of_two_le ha, psi_eq_of_two_le hb]
    have hlog := Nat.log_mono_right (b := 2) (Nat.sub_le_sub_right hab 1)
    omega
  · match a with
    | 0 =>
      match b with
      | 0 => simp
      | 1 => simp
      | k + 2 => rw [psi_zero, psi_eq_of_two_le (by omega)]; omega
    | 1 =>
      match b with
      | 0 => omega
      | 1 => simp
      | k + 2 => rw [psi_one, psi_eq_of_two_le (by omega)]; omega
    | k + 2 => omega

/-- `psiVec` is monotone non-decreasing in each coordinate. -/
theorem psiVec_mono {d : ℕ} {V W : Fin d → ℕ} (h : ∀ j, V j ≤ W j) :
    psiVec V ≤ psiVec W :=
  Finset.sum_le_sum fun j _ ↦ psi_mono (h j)

/-- Scalar space bound: `ψ(k) ≤ 2 + log₂(1 + k)` for every `k : ℕ`. -/
theorem psi_le_two_add_logb (k : ℕ) : (psi k : ℝ) ≤ 2 + Real.logb 2 (1 + (k : ℝ)) := by
  by_cases hk : 2 ≤ k
  · rw [psi_eq_of_two_le hk]
    push_cast
    have hpow : (2 : ℝ) ^ Nat.log 2 (k - 1) ≤ (1 + (k : ℝ)) := by
      have h1 : 2 ^ Nat.log 2 (k - 1) ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
      have h2 : (2 ^ Nat.log 2 (k - 1) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((k - 1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; linarith
      simpa using h2.trans h3
    have hlog : (Nat.log 2 (k - 1) : ℝ) ≤ Real.logb 2 (1 + (k : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact hpow
    linarith
  · match k with
    | 0 => simp
    | 1 => norm_num [psi_one]
    | m + 2 => omega

/-- **Lemma 1 (item 1)** (`lem:encoding`): space bound
`ψ(V) ≤ 2d + ∑_{j=1}^d log₂(1 + V_j)`. -/
theorem psiVec_le_log_bound {d : ℕ} (V : Fin d → ℕ) :
    (psiVec V : ℝ) ≤ 2 * (d : ℝ) + ∑ j : Fin d, Real.logb 2 (1 + (V j : ℝ)) := by
  rw [psiVec, Nat.cast_sum]
  calc
    ∑ j : Fin d, (psi (V j) : ℝ)
      ≤ ∑ j : Fin d, (2 + Real.logb 2 (1 + (V j : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ psi_le_two_add_logb (V j)
    _ = 2 * (d : ℝ) + ∑ j : Fin d, Real.logb 2 (1 + (V j : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm]

/-- Scalar increment bound: `ψ(k + 1) ≤ ψ(k) + 1` for every `k : ℕ`. -/
theorem psi_succ_le (k : ℕ) : psi (k + 1) ≤ psi k + 1 := by
  by_cases hk : 2 ≤ k
  · rw [psi_eq_of_two_le (by omega), psi_eq_of_two_le hk]
    simp only [Nat.add_sub_cancel]
    have hle : k ≤ 2 * (k - 1) := by omega
    have hlog : Nat.log 2 k ≤ Nat.log 2 (2 * (k - 1)) := Nat.log_mono_right hle
    have h2 : Nat.log 2 (2 * (k - 1)) = Nat.log 2 (k - 1) + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    omega
  · match k with
    | 0 => decide
    | 1 => decide
    | m + 2 => omega

/-- **Lemma 1 (item 2)** (`lem:encoding`): incrementing one coordinate increases `ψ(V)` by at
most `1`, i.e., `ψ(V + e_j) ≤ ψ(V) + 1`. -/
theorem psiVec_update_succ_le {d : ℕ} (V : Fin d → ℕ) (j : Fin d) :
    psiVec (Function.update V j (V j + 1)) ≤ psiVec V + 1 := by
  classical
  simp only [psiVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i ↦ psi (V i)) (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, psi (Function.update V j (V j + 1) i) =
      ∑ i ∈ Finset.univ.erase j, psi (V i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, hrest]
  have h1 := psi_succ_le (V j)
  omega

/-- Scalar floor-halving bound: `ψ(k) ≤ ψ(⌊k / 2⌋) + 2` for every `k : ℕ`. -/
theorem psi_le_psi_div_two_add_two (k : ℕ) : psi k ≤ psi (k / 2) + 2 := by
  by_cases hk : 5 ≤ k
  · rw [psi_eq_of_two_le (by omega), psi_eq_of_two_le (by omega)]
    have hle : k - 1 ≤ 2 * (2 * (k / 2 - 1)) := by omega
    have hlog := Nat.log_mono_right (b := 2) hle
    have h2a : Nat.log 2 (2 * (2 * (k / 2 - 1))) = Nat.log 2 (2 * (k / 2 - 1)) + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have h2b : Nat.log 2 (2 * (k / 2 - 1)) = Nat.log 2 (k / 2 - 1) + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    omega
  · match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | m + 5 => omega

/-- **Lemma 1 (item 3)** (`lem:encoding`): halving decreases code length by at most `2d`, i.e.,
`ψ(⌊V/2⌋) ≥ ψ(V) - 2d` (written additively in `ℕ` as `ψ(V) ≤ ψ(⌊V/2⌋) + 2d`). -/
theorem psiVec_le_floor_half_add {d : ℕ} (V : Fin d → ℕ) :
    psiVec V ≤ psiVec (fun j ↦ V j / 2) + 2 * d := by
  simp only [psiVec]
  calc
    ∑ j : Fin d, psi (V j) ≤ ∑ j : Fin d, (psi (V j / 2) + 2) :=
      Finset.sum_le_sum fun j _ ↦ psi_le_psi_div_two_add_two (V j)
    _ = (∑ j : Fin d, psi (V j / 2)) + 2 * d := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]

/-- Scalar ceil-halving monotonicity: `ψ(⌈k / 2⌉) ≤ ψ(k)` for every `k : ℕ`. -/
theorem psi_ceil_half_le (k : ℕ) : psi ((k + 1) / 2) ≤ psi k := by
  by_cases hk : 2 ≤ k
  · exact psi_mono (by omega)
  · match k with
    | 0 => decide
    | 1 => decide
    | m + 2 => omega

/-- Scalar ceil-halving strict drop: if `k ≥ 3`, then `ψ(⌈k / 2⌉) + 1 ≤ ψ(k)`. -/
theorem psi_ceil_half_add_one_le {k : ℕ} (hk : 3 ≤ k) : psi ((k + 1) / 2) + 1 ≤ psi k := by
  rw [psi_eq_of_two_le (by omega), psi_eq_of_two_le (by omega)]
  have hle : 2 * ((k + 1) / 2 - 1) ≤ k - 1 := by omega
  have hlog := Nat.log_mono_right (b := 2) hle
  have h2 : Nat.log 2 (2 * ((k + 1) / 2 - 1)) = Nat.log 2 ((k + 1) / 2 - 1) + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  omega

/-- **Lemma 1 (item 4)** (`lem:encoding`): if `∃ j, V_j ≥ 3`, then `ψ(⌈V/2⌉) ≤ ψ(V) - 1`. -/
theorem psiVec_ceil_half_le {d : ℕ} (V : Fin d → ℕ) (h : ∃ j : Fin d, 3 ≤ V j) :
    psiVec (fun j ↦ (V j + 1) / 2) + 1 ≤ psiVec V := by
  classical
  obtain ⟨j₀, hj₀⟩ := h
  simp only [psiVec]
  rw [← Finset.add_sum_erase _ (fun i ↦ psi ((V i + 1) / 2)) (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ (fun i ↦ psi (V i)) (Finset.mem_univ j₀)]
  have hdrop := psi_ceil_half_add_one_le hj₀
  have hrest : ∑ i ∈ Finset.univ.erase j₀, psi ((V i + 1) / 2) ≤
      ∑ i ∈ Finset.univ.erase j₀, psi (V i) :=
    Finset.sum_le_sum fun i _ ↦ psi_ceil_half_le (V i)
  omega

/-- If `ψ(V) > 2d`, then some coordinate satisfies `V_j ≥ 3`. -/
theorem exists_ge_three_of_two_mul_dim_lt_psiVec {d : ℕ} {V : Fin d → ℕ}
    (h : 2 * d < psiVec V) : ∃ j : Fin d, 3 ≤ V j := by
  by_contra hnone
  push Not at hnone
  have hle : psiVec V ≤ 2 * d := by
    simp only [psiVec]
    calc
      ∑ j : Fin d, psi (V j) ≤ ∑ _j : Fin d, 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj := hnone j
        match hv : V j with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | m + 3 => omega
      _ = 2 * d := by simp [mul_comm]
  omega

end Papers.arxiv_2411_03071
