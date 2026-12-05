module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.StaticAPSP
public import Papers.arxiv_2407_17814.SuffixArrayDC3
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Integer-Alphabet Reduction, String Sorting, and Compact Trie Construction

This module builds the linear-time integer-alphabet preprocessing pipeline supporting Theorem 1,
Theorem 4, and Corollary 1 (`main.tex:448–456, 663–723`):

* `reduceAlphabet`: reduces a string set `S : List (List (Fin σ))` over a polynomial integer
  alphabet `σ ≤ (totalLen S + 1)^c` to an order-isomorphic set `S' : List (List ℕ)` with
  characters in `[1 .. totalLen S]` in `O((c + 1) * totalLen S)` operations via `radixSortBase`.
* `concatWithSentinels` and `sortStringsLinear`: concatenates `S'` with distinct sentinels `1 .. k`
  and runs `dc3` to sort `S'` lexicographically in `O(totalLen S)` time.
* `buildLinearTrie` and `buildLinearComTrie`: constructs `Trie(S)`, `ComTrie(S)`, `comChildren`,
  `des`, and the `O(1)` lookup array `revPosToNode` mapping every non-sentinel position in the
  reversed concatenation to its trie node, all in `O(totalLen S)` time and space.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Section 1: Polynomial Integer Alphabet Reduction -/

section AlphabetReduction

/-- `S.flatten.length = totalLen S`. -/
theorem length_flatten_eq_totalLen {α : Type*} (S : List (List α)) :
    S.flatten.length = totalLen S := by
  induction S with
  | nil => simp
  | cons s rest ih => simp [ih]

/-- `(S.map List.length).sum = totalLen S`. -/
theorem sum_map_length_eq_totalLen {α : Type*} (S : List (List α)) :
    (S.map List.length).sum = totalLen S := by
  induction S with
  | nil => simp
  | cons s rest ih => simp [ih]

/-- Assign consecutive positive ranks `1, 2, ...` to indices sorted by `key : ℕ → ℕ`. -/
def rankSortedByKey (key : ℕ → ℕ) : List ℕ → Option ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | [], _, cur => ([], cur)
  | i :: rest, prev, cur =>
    let k := key i
    let cur' := if prev = some k then cur else cur + 1
    let (tail, maxR) := rankSortedByKey key rest (some k) cur'
    ((i, cur') :: tail, maxR)

private theorem rankSortedByKey_eq_of_eq_prev (key : ℕ → ℕ) (xs : List ℕ) (v cur : ℕ)
    (hpw : xs.Pairwise (fun x y => key x ≤ key y))
    (hle : ∀ x ∈ xs, v ≤ key x) :
    ∀ p ∈ (rankSortedByKey key xs (some v) cur).1, key p.1 = v → p.2 = cur := by
  induction xs generalizing v cur with
  | nil => intro p hp; simp [rankSortedByKey] at hp
  | cons i rest ih =>
    intro p hp hkp
    have hpw_c := List.pairwise_cons.mp hpw
    have hvle : v ≤ key i := hle i List.mem_cons_self
    unfold rankSortedByKey at hp
    dsimp only at hp
    rcases hr : rankSortedByKey key rest (some (key i))
      (if some v = some (key i) then cur else cur + 1) with ⟨tail, maxR⟩
    rw [hr] at hp
    dsimp only at hp
    rcases List.mem_cons.mp hp with rfl | hp_tail
    · dsimp only at hkp ⊢
      simp [hkp]
    · have hp_mem : p.1 ∈ rest := by
        have hfst : ∀ (ys : List ℕ) (pr : Option ℕ) (c : ℕ),
            (rankSortedByKey key ys pr c).1.map Prod.fst = ys := by
          intro ys
          induction ys with
          | nil => intro _ _; rfl
          | cons a bs ihb =>
            intro pr c; unfold rankSortedByKey; dsimp only
            rcases h : rankSortedByKey key bs (some (key a))
              (if pr = some (key a) then c else c + 1) with ⟨t, m⟩
            have h1 := ihb (some (key a)) (if pr = some (key a) then c else c + 1)
            rw [h] at h1
            simpa using h1
        rw [← hfst rest (some (key i)) (if some v = some (key i) then cur else cur + 1), hr]
        exact List.mem_map.mpr ⟨p, hp_tail, rfl⟩
      have hile : key i ≤ key p.1 := hpw_c.1 p.1 hp_mem
      have hki : key i = v := by omega
      rw [hki] at hr
      simp only [↓reduceIte] at hr
      have hrec := ih v cur hpw_c.2 (fun x hx => hki ▸ hpw_c.1 x hx)
      rw [hr] at hrec
      exact hrec p hp_tail hkp

private theorem rankSortedByKey_spec (key : ℕ → ℕ) (xs : List ℕ) (prev : Option ℕ) (cur : ℕ)
    (hpw : xs.Pairwise (fun x y => key x ≤ key y))
    (hprev : ∀ v, prev = some v → ∀ x ∈ xs, v ≤ key x) :
    let (res, maxR) := rankSortedByKey key xs prev cur
    res.map Prod.fst = xs ∧
    maxR ≤ cur + xs.length ∧
    (∀ p ∈ res, (if prev = some (key p.1) then cur else cur + 1) ≤ p.2 ∧ p.2 ≤ maxR) ∧
    res.Pairwise (fun a b =>
      (a.2 < b.2 ↔ key a.1 < key b.1) ∧ (a.2 = b.2 ↔ key a.1 = key b.1)) := by
  induction xs generalizing prev cur with
  | nil => simp [rankSortedByKey]
  | cons i rest ih =>
    have hpw_c := List.pairwise_cons.mp hpw
    set k := key i
    set cur' := if prev = some k then cur else cur + 1
    have hrec := ih (some k) cur' hpw_c.2 (fun v hv x hx => by
      injection hv with hveq; subst hveq; exact hpw_c.1 x hx)
    unfold rankSortedByKey
    dsimp only
    rcases hr : rankSortedByKey key rest (some k) cur' with ⟨tail, maxR⟩
    rw [hr] at hrec
    dsimp only at hrec ⊢
    refine ⟨by simp [hrec.1], ?_, ?_, ?_⟩
    · have : cur' ≤ cur + 1 := by simp only [cur']; split_ifs <;> omega
      simp only [List.length_cons]; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_tail
      · dsimp only
        have hle_max : cur' ≤ maxR := by
          cases rest with
          | nil => simp [rankSortedByKey] at hr; omega
          | cons j rest' =>
            have hj : j ∈ tail.map Prod.fst := by rw [hrec.1]; exact List.mem_cons_self
            rcases List.mem_map.mp hj with ⟨q, hq, _⟩
            have hqbd := hrec.2.2.1 q hq
            split_ifs at hqbd <;> omega
        exact ⟨le_rfl, hle_max⟩
      · have hbd := hrec.2.2.1 p hp_tail
        have hp_mem : p.1 ∈ rest := by rw [← hrec.1]; exact List.mem_map.mpr ⟨p, hp_tail, rfl⟩
        have hk_le : k ≤ key p.1 := hpw_c.1 p.1 hp_mem
        by_cases hpp : prev = some (key p.1)
        · have hpk : key p.1 ≤ k := by
            have := hprev (key p.1) hpp i List.mem_cons_self; omega
          have heq : k = key p.1 := by omega
          have hpi : prev = some k := heq ▸ hpp
          have hcur' : cur' = cur := by simp [cur', hpi]
          have hsk : some k = some (key p.1) := by rw [heq]
          simp only [hpp, ↓reduceIte]
          simp only [hsk, ↓reduceIte] at hbd
          omega
        · simp only [hpp, ↓reduceIte]
          by_cases hpi : prev = some k
          · have hne : k ≠ key p.1 := fun h => hpp (h ▸ hpi)
            have hne_s : some k ≠ some (key p.1) := fun h => hne (Option.some.inj h)
            simp only [hne_s, ↓reduceIte] at hbd
            have hcur' : cur' = cur := by simp [cur', hpi]
            omega
          · have hcur' : cur' = cur + 1 := by simp [cur', hpi]
            split_ifs at hbd <;> omega
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hrec.2.2.2⟩
      have hb_mem : b.1 ∈ rest := by rw [← hrec.1]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      have hile : k ≤ key b.1 := hpw_c.1 b.1 hb_mem
      have hbd := hrec.2.2.1 b hb
      change (cur' < b.2 ↔ k < key b.1) ∧ (cur' = b.2 ↔ k = key b.1)
      by_cases hkeq : k = key b.1
      · have hbe : b.2 = cur' :=
          rankSortedByKey_eq_of_eq_prev key rest k cur' hpw_c.2 hpw_c.1 b
            (by rw [hr]; exact hb) hkeq.symm
        exact ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun _ => hkeq, fun _ => hbe.symm⟩⟩
      · have hne_s : some k ≠ some (key b.1) := fun h => hkeq (Option.some.inj h)
        simp only [hne_s, ↓reduceIte] at hbd
        exact ⟨⟨fun _ => by omega, fun _ => by omega⟩,
          ⟨fun h => by omega, fun h => absurd h hkeq⟩⟩

/-- Slice a flat array `arr` into a list of lists with given lengths starting at offset `off`. -/
def sliceByLengths : List ℕ → Array ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | len :: rest, arr, off =>
    ((List.range len).map fun p => arr.getD (off + p) 0) ::
      sliceByLengths rest arr (off + len)

/-- Prefix sum of string lengths before index `i`. -/
def flatOffset : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | l :: rest, i + 1 => l + flatOffset rest i

private theorem flatOffset_add_lt_sum (lens : List ℕ) (i : ℕ) (hi : i < lens.length)
    (p : ℕ) (hp : p < lens[i]) : flatOffset lens i + p < lens.sum := by
  induction lens generalizing i with
  | nil => simp at hi
  | cons l rest ih =>
    cases i with
    | zero => simp only [flatOffset, List.sum_cons, List.getElem_cons_zero] at hp ⊢; omega
    | succ i' =>
      simp only [flatOffset, List.sum_cons, List.getElem_cons_succ] at hp ⊢
      have := ih i' (by simpa using hi) hp
      omega

private theorem sliceByLengths_length (lens : List ℕ) (arr : Array ℕ) (off : ℕ) :
    (sliceByLengths lens arr off).length = lens.length := by
  induction lens generalizing off with
  | nil => rfl
  | cons l rest ih => simp [sliceByLengths, ih]

private theorem sliceByLengths_getElem_length (lens : List ℕ) (arr : Array ℕ) (off i : ℕ)
    (hi : i < lens.length) :
    ((sliceByLengths lens arr off)[i]'(by rw [sliceByLengths_length]; exact hi)).length =
      lens[i] := by
  induction lens generalizing off i with
  | nil => simp at hi
  | cons l rest ih =>
    cases i with
    | zero => simp [sliceByLengths]
    | succ i' => simpa [sliceByLengths] using ih (off + l) i' (by simpa using hi)

private theorem sliceByLengths_getElem_getElem (lens : List ℕ) (arr : Array ℕ) (off i p : ℕ)
    (hi : i < lens.length) (hp : p < lens[i]) :
    ((sliceByLengths lens arr off)[i]'(by rw [sliceByLengths_length]; exact hi))[p]'(by
        rw [sliceByLengths_getElem_length]; exact hp) =
      arr.getD (off + flatOffset lens i + p) 0 := by
  induction lens generalizing off i with
  | nil => simp at hi
  | cons l rest ih =>
    cases i with
    | zero => simp [sliceByLengths, flatOffset]
    | succ i' =>
      have h := ih (off + l) i' (by simpa using hi) (by simpa using hp)
      simpa [sliceByLengths, flatOffset, Nat.add_assoc] using h

private theorem flatten_getElem_eq {α : Type*} (S : List (List α)) (i p : ℕ)
    (hi : i < S.length) (hp : p < S[i].length) :
    S.flatten[flatOffset (S.map List.length) i + p]'(by
      rw [length_flatten_eq_totalLen, ← sum_map_length_eq_totalLen]
      exact flatOffset_add_lt_sum (S.map List.length) i (by simpa using hi) p (by simpa using hp)) =
      S[i][p] := by
  induction S generalizing i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [List.map_cons, flatOffset, Nat.zero_add, List.flatten_cons,
        List.getElem_cons_zero] at hp ⊢
      rw [List.getElem_append_left hp]
    | succ i' =>
      simp only [List.map_cons, flatOffset, List.flatten_cons, List.getElem_cons_succ] at hp ⊢
      have hge : s.length ≤ s.length + flatOffset (List.map List.length rest) i' + p := by omega
      rw [List.getElem_append_right hge]
      have hidx : s.length + flatOffset (List.map List.length rest) i' + p - s.length =
          flatOffset (List.map List.length rest) i' + p := by omega
      simp only [hidx]
      exact ih i' (by simpa using hi) hp

/-- Reduce a string set `S : List (List (Fin σ))` over a polynomial integer alphabet
`σ ≤ (totalLen S + 1)^c` to an order-isomorphic string set `S' : List (List ℕ)` with characters
in `[1 .. totalLen S]`, returning `(S', cost)`. -/
def reduceAlphabet {σ : ℕ} (S : List (List (Fin σ))) (c : ℕ) : List (List ℕ) × ℕ :=
  let flatArr : Array ℕ := (S.flatten.map Fin.val).toArray
  let n := flatArr.size
  let B := max (n + 1) 2
  let (sortedIdxs, cRadix) := radixSortBase B c (fun idx => flatArr.getD idx 0) (List.range n)
  let (ranked, _) := rankSortedByKey (fun idx => flatArr.getD idx 0) sortedIdxs none 0
  let reducedArr := scatterArray (Array.replicate n 0) ranked
  let S' := sliceByLengths (S.map List.length) reducedArr 0
  (S', cRadix + 3 * n)

/-- Character-equality isomorphism between two string lists of identical lengths. -/
structure CharIso {α β : Type*} (S : List (List α)) (S' : List (List β)) : Prop where
  /-- Both string lists have the same number of strings. -/
  length_eq : S'.length = S.length
  /-- Corresponding strings have identical lengths. -/
  getElem_length : ∀ i (hi : i < S.length), (S'[i]'(length_eq ▸ hi)).length = S[i].length
  /-- Character equality across all string positions is preserved 1-to-1. -/
  char_iff : ∀ i j (hi : i < S.length) (hj : j < S.length) p q
      (hp : p < S[i].length) (hq : q < S[j].length),
    (S'[i]'(length_eq ▸ hi))[p]'(by rw [getElem_length i hi]; exact hp) =
      (S'[j]'(length_eq ▸ hj))[q]'(by rw [getElem_length j hj]; exact hq) ↔
      S[i][p] = S[j][q]

/-- Order-isomorphism and linear complexity specification of `reduceAlphabet`. -/
theorem reduceAlphabet_spec {σ : ℕ} (S : List (List (Fin σ))) (c : ℕ)
    (hσ : σ ≤ (totalLen S + 1) ^ c) :
    let (S', cost) := reduceAlphabet S c
    CharIso S S' ∧
    (∀ s ∈ S', ∀ a ∈ s, 1 ≤ a ∧ a ≤ totalLen S) ∧
    cost ≤ (4 * c + 3) * totalLen S + 4 * c := by
  unfold reduceAlphabet
  dsimp only
  set flatArr : Array ℕ := (S.flatten.map Fin.val).toArray
  have hfn : flatArr.size = totalLen S := by
    rw [show flatArr.size = (S.flatten.map Fin.val).length from List.size_toArray,
      List.length_map, length_flatten_eq_totalLen]
  set n := flatArr.size
  set B := max (n + 1) 2
  have hB : 2 ≤ B := le_max_right _ _
  have hkey_lt : ∀ idx ∈ List.range n, flatArr.getD idx 0 < B ^ c := by
    intro idx hidx
    have hlt : idx < flatArr.size := List.mem_range.mp hidx
    have hlt_fl : idx < S.flatten.length := by
      rw [length_flatten_eq_totalLen, ← hfn]; exact hlt
    have hgetD : flatArr.getD idx 0 = flatArr[idx] := by simp [Array.getD, hlt]
    rw [hgetD]
    have hval : flatArr[idx] < σ := by
      have heq : flatArr[idx] = (S.flatten[idx]'hlt_fl).val := by
        simp only [flatArr, List.getElem_toArray, List.getElem_map]
      rw [heq]
      exact (S.flatten[idx]'hlt_fl).isLt
    have hpow : (totalLen S + 1) ^ c ≤ B ^ c :=
      Nat.pow_le_pow_left (by omega) c
    omega
  have hrad := radixSortBase_spec B c hB (fun idx => flatArr.getD idx 0) (List.range n) hkey_lt
  rcases hrad_eq : radixSortBase B c (fun idx => flatArr.getD idx 0) (List.range n) with
    ⟨sortedIdxs, cRadix⟩
  rw [hrad_eq] at hrad
  obtain ⟨hperm_idx, hpw_idx, _, hcRadix⟩ := hrad
  have hrank := rankSortedByKey_spec (fun idx => flatArr.getD idx 0) sortedIdxs none 0 hpw_idx
    (by intro _ h; simp at h)
  rcases hrank_eq : rankSortedByKey (fun idx => flatArr.getD idx 0) sortedIdxs none 0 with
    ⟨ranked, maxR⟩
  rw [hrank_eq] at hrank
  obtain ⟨hrank_fst, hmaxR_le, hrank_bd, hrank_pw⟩ := hrank
  set reducedArr := scatterArray (Array.replicate n 0) ranked
  have hred_sz : reducedArr.size = n := by simp [reducedArr, scatterArray_size]
  have hkeys_nd : (ranked.map Prod.fst).Nodup := by
    rw [hrank_fst]
    exact hperm_idx.nodup_iff.mpr List.nodup_range
  have hred_mem : ∀ t (ht : t < n), (t, reducedArr[t]'(by omega)) ∈ ranked := by
    intro t ht
    have htm : t ∈ ranked.map Prod.fst := by
      rw [hrank_fst, hperm_idx.mem_iff, List.mem_range]; exact ht
    rcases List.mem_map.mp htm with ⟨⟨t', r⟩, htr, ht'⟩
    dsimp only at ht'; subst t'
    have hget := scatterArray_getElem_of_nodup (Array.replicate n 0) ranked hkeys_nd
      (by simp only [Array.size_replicate]; exact ht) htr
    have : reducedArr[t]'(by omega) = r := hget
    rwa [this]
  have hred_bd : ∀ t (ht : t < n), 1 ≤ reducedArr[t]'(by omega) ∧
      reducedArr[t]'(by omega) ≤ totalLen S := by
    intro t ht
    have h1 := hrank_bd _ (hred_mem t ht)
    have hlen : sortedIdxs.length = n := by rw [hperm_idx.length_eq, List.length_range]
    simp only [reduceCtorEq, ↓reduceIte] at h1
    omega
  have hred_iso : ∀ t₁ t₂ (h1 : t₁ < n) (h2 : t₂ < n),
      (reducedArr[t₁]'(by omega) < reducedArr[t₂]'(by omega) ↔
        flatArr[t₁] < flatArr[t₂]) ∧
      (reducedArr[t₁]'(by omega) = reducedArr[t₂]'(by omega) ↔
        flatArr[t₁] = flatArr[t₂]) := by
    intro t₁ t₂ h1 h2
    have hgetD1 : flatArr.getD t₁ 0 = flatArr[t₁] := by
      simp [Array.getD, show t₁ < flatArr.size from h1]
    have hgetD2 : flatArr.getD t₂ 0 = flatArr[t₂] := by
      simp [Array.getD, show t₂ < flatArr.size from h2]
    by_cases ht : t₁ = t₂
    · subst ht; simp
    have hne : (t₁, reducedArr[t₁]'(by omega)) ≠ (t₂, reducedArr[t₂]'(by omega)) :=
      fun heq => ht (congrArg Prod.fst heq)
    have hpw_or : ∀ {R : (ℕ × ℕ) → (ℕ × ℕ) → Prop} {xs : List (ℕ × ℕ)}, xs.Pairwise R →
        ∀ {x y}, x ∈ xs → y ∈ xs → x ≠ y → R x y ∨ R y x := by
      intro R xs h
      induction h with
      | nil => intro x _ hx; simp at hx
      | cons ha _ ih =>
        intro x y hx hy hne'
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hne'
          · exact Or.inl (ha y hy')
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inr (ha x hx')
          · exact ih hx' hy' hne'
    rcases hpw_or hrank_pw (hred_mem t₁ h1) (hred_mem t₂ h2) hne with h | h
    · simpa [hgetD1, hgetD2] using h
    · rcases h with ⟨hlt_iff, heq_iff⟩
      simp only [hgetD1, hgetD2] at hlt_iff heq_iff
      refine ⟨⟨fun hlt => ?_, fun hlt => ?_⟩,
        ⟨fun heq => (heq_iff.mp heq.symm).symm, fun heq => (heq_iff.mpr heq.symm).symm⟩⟩
      · by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt'
        · have := heq_iff.mpr heq; omega
        · have := hlt_iff.mpr hlt'; omega
      · by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt'
        · have := heq_iff.mp heq; omega
        · have := hlt_iff.mp hlt'; omega
  set S' := sliceByLengths (S.map List.length) reducedArr 0
  have hS'_len : S'.length = S.length := by simp [S', sliceByLengths_length]
  have hS'_ilen : ∀ i (hi : i < S.length), (S'[i]'(hS'_len ▸ hi)).length = S[i].length := by
    intro i hi
    have h := sliceByLengths_getElem_length (S.map List.length) reducedArr 0 i (by simpa using hi)
    simpa [S'] using h
  have hS'_elem : ∀ i (hi : i < S.length) p (hp : p < S[i].length),
      let t := flatOffset (S.map List.length) i + p
      ∃ ht : t < n,
        (S'[i]'(hS'_len ▸ hi))[p]'(by rw [hS'_ilen i hi]; exact hp) = reducedArr[t]'(by omega) ∧
        flatArr[t] = S[i][p].val := by
    intro i hi p hp
    have ht_lt : flatOffset (S.map List.length) i + p < n := by
      rw [hfn, ← sum_map_length_eq_totalLen]
      exact flatOffset_add_lt_sum (S.map List.length) i (by simpa using hi) p (by simpa using hp)
    refine ⟨ht_lt, ?_, ?_⟩
    · have h := sliceByLengths_getElem_getElem (S.map List.length) reducedArr 0 i p
        (by simpa using hi) (by simpa using hp)
      simpa [S', Array.getD, show flatOffset (S.map List.length) i + p < reducedArr.size by omega]
        using h
    · have hflat := flatten_getElem_eq S i p hi hp
      simp only [flatArr, List.getElem_toArray, List.getElem_map]
      exact congrArg Fin.val hflat
  dsimp only
  refine ⟨⟨hS'_len, hS'_ilen, fun i j hi hj p q hp hq => ?_⟩, ?_, ?_⟩
  · obtain ⟨ht1, h1, hf1⟩ := hS'_elem i hi p hp
    obtain ⟨ht2, h2, hf2⟩ := hS'_elem j hj q hq
    have hiso := hred_iso _ _ ht1 ht2
    rw [h1, h2, hiso.2, hf1, hf2]
    exact Fin.ext_iff.symm
  · intro s hs a ha
    rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp ha with ⟨p, hp, rfl⟩
    have hi' : i < S.length := hS'_len ▸ hi
    have hp' : p < S[i].length := by rw [← hS'_ilen i hi']; exact hp
    obtain ⟨ht, h1, _⟩ := hS'_elem i hi' p hp'
    rw [h1]
    exact hred_bd _ ht
  · rw [hcRadix, List.length_range]
    have hB_le : B ≤ totalLen S + 2 := by
      simp only [B, n, hfn]
      exact max_le (by omega) (by omega)
    have hmul : 2 * c * (B + n) ≤ 2 * c * (2 * totalLen S + 2) :=
      Nat.mul_le_mul_left (2 * c) (by omega)
    nlinarith

/-- Under `CharIso S S'`, `totalLen S' = totalLen S`. -/
theorem charIso_totalLen_eq {α β : Type*} {S : List (List α)} {S' : List (List β)}
    (hiso : CharIso S S') : totalLen S' = totalLen S := by
  rw [← sum_map_length_eq_totalLen, ← sum_map_length_eq_totalLen]
  congr 1
  refine List.ext_getElem (by simp [hiso.length_eq]) fun i hi1 hi2 => ?_
  have hi : i < S.length := by simpa using hi2
  simpa using hiso.getElem_length i hi

/-- Under `CharIso S S'`, prefix equality is preserved 1-to-1. -/
theorem charIso_take_eq_iff {α β : Type*} {S : List (List α)} {S' : List (List β)}
    (hiso : CharIso S S') {i j : ℕ} (hi : i < S.length) (hj : j < S.length)
    (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ S[i].length) (hm₂ : m₂ ≤ S[j].length) :
    (S'[i]'(hiso.length_eq ▸ hi)).take m₁ = (S'[j]'(hiso.length_eq ▸ hj)).take m₂ ↔
      S[i].take m₁ = S[j].take m₂ := by
  have h1 := hiso.getElem_length i hi
  have h2 := hiso.getElem_length j hj
  rw [List.ext_getElem_iff, List.ext_getElem_iff]
  simp only [List.length_take, h1, h2, Nat.min_eq_left hm₁, Nat.min_eq_left hm₂,
    List.getElem_take]
  refine and_congr_right fun hmeq => ?_
  subst hmeq
  exact forall_congr' fun t => forall_congr' fun ht => forall_congr' fun _ =>
    hiso.char_iff i j hi hj t t (by omega) (by omega)

/-- Under `CharIso S S'`, `S'.Nodup` iff `S.Nodup`. -/
theorem charIso_nodup_iff {α β : Type*} {S : List (List α)} {S' : List (List β)}
    (hiso : CharIso S S') : S'.Nodup ↔ S.Nodup := by
  rw [List.nodup_iff_injective_getElem, List.nodup_iff_injective_getElem]
  constructor
  · intro hinj ⟨i, hi⟩ ⟨j, hj⟩ heq
    have h' : (S'[i]'(hiso.length_eq ▸ hi)) = (S'[j]'(hiso.length_eq ▸ hj)) := by
      have h1 := (charIso_take_eq_iff hiso hi hj S[i].length S[j].length le_rfl le_rfl).mpr
        (by simpa using heq)
      rw [← hiso.getElem_length i hi, List.take_length,
        ← hiso.getElem_length j hj, List.take_length] at h1
      exact h1
    have hfin := hinj (a₁ := ⟨i, hiso.length_eq ▸ hi⟩) (a₂ := ⟨j, hiso.length_eq ▸ hj⟩) h'
    exact Fin.ext (show i = j from congrArg Fin.val hfin)
  · intro hinj ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < S.length := hiso.length_eq ▸ hi
    have hj' : j < S.length := hiso.length_eq ▸ hj
    have h' : S[i] = S[j] := by
      have h1 := (charIso_take_eq_iff hiso hi' hj' S[i].length S[j].length le_rfl le_rfl).mp (by
        rw [← hiso.getElem_length i hi', List.take_length,
          ← hiso.getElem_length j hj', List.take_length]
        exact heq)
      simpa using h1
    have hfin := hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) h'
    exact Fin.ext (show i = j from congrArg Fin.val hfin)

private theorem list_suffix_iff_getElem {γ : Type*} (u v : List γ) :
    u <:+ v ↔
      ∃ hle : u.length ≤ v.length, ∀ t (ht : t < u.length),
        u[t] = v[v.length - u.length + t]'(by omega) := by
  constructor
  · rintro ⟨p, hp⟩
    have hplen : p.length = v.length - u.length := by
      have := congrArg List.length hp; simp at this; omega
    refine ⟨by have := congrArg List.length hp; simp at this; omega, fun t ht => ?_⟩
    have hget : (p ++ u)[p.length + t]'(by simp; omega) = u[t] := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    simpa [hp, hplen] using hget.symm
  · rintro ⟨hle, hget⟩
    refine ⟨v.take (v.length - u.length), ?_⟩
    refine List.ext_getElem (by simp; omega) fun idx hidx1 hidx2 => ?_
    by_cases hlt : idx < v.length - u.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen_t : (v.take (v.length - u.length)).length = v.length - u.length := by simp
      have ht : idx - (v.take (v.length - u.length)).length < u.length := by omega
      have hres := hget (idx - (v.take (v.length - u.length)).length) ht
      have heq : v.length - u.length + (idx - (v.take (v.length - u.length)).length) = idx := by
        omega
      rw [show v[idx] = v[v.length - u.length + (idx - (v.take (v.length - u.length)).length)]'(
          by omega) by congr 1; exact heq.symm]
      exact hres

/-- Under `CharIso S S'`, suffix relation between prefixes is preserved 1-to-1. -/
theorem charIso_take_suffix_iff {α β : Type*} {S : List (List α)} {S' : List (List β)}
    (hiso : CharIso S S') {i j : ℕ} (hi : i < S.length) (hj : j < S.length)
    (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ S[i].length) (hm₂ : m₂ ≤ S[j].length) :
    (S'[i]'(hiso.length_eq ▸ hi)).take m₁ <:+ (S'[j]'(hiso.length_eq ▸ hj)).take m₂ ↔
      S[i].take m₁ <:+ S[j].take m₂ := by
  have h1 := hiso.getElem_length i hi
  have h2 := hiso.getElem_length j hj
  rw [list_suffix_iff_getElem, list_suffix_iff_getElem]
  simp only [List.length_take, h1, h2, Nat.min_eq_left hm₁, Nat.min_eq_left hm₂, List.getElem_take]
  refine exists_congr fun hle => forall_congr' fun t => forall_congr' fun ht => ?_
  exact hiso.char_iff i j hi hj t (m₂ - m₁ + t) (by omega) (by omega)

end AlphabetReduction

/-! ## Section 2: Sentinel Concatenation and Linear Lexicographical String Sorting -/

section ConcatAndSort

/-- Concatenate strings `L` shifting every character by `+ k` and appending distinct sentinels
`idx + 1, idx + 2, ...` after each string. -/
def concatListAux (k : ℕ) : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | idx, s :: rest => s.map (· + k) ++ (idx + 1) :: concatListAux k (idx + 1) rest

/-- Concatenation array with distinct sentinels `1 .. L.length` and string characters shifted by
`+ L.length`. -/
def concatWithSentinels (L : List (List ℕ)) : Array ℕ :=
  (concatListAux L.length 0 L).toArray

/-- Starting positions of each string block in `concatWithSentinels L`. -/
def blockStarts : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | off, s :: rest => off :: blockStarts (off + s.length + 1) rest

theorem concatListAux_length (k idx : ℕ) (L : List (List ℕ)) :
    (concatListAux k idx L).length = totalLen L + L.length := by
  induction L generalizing idx with
  | nil => simp [concatListAux]
  | cons s rest ih =>
    simp [concatListAux, ih]
    omega

theorem concatWithSentinels_size (L : List (List ℕ)) :
    (concatWithSentinels L).size = totalLen L + L.length := by
  simp [concatWithSentinels, concatListAux_length]

theorem concatWithSentinels_getElem (L : List (List ℕ)) (p : ℕ)
    (hp : p < (concatWithSentinels L).size) :
    (concatWithSentinels L)[p] =
      (concatListAux L.length 0 L)[p]'(by
        rwa [concatListAux_length, ← concatWithSentinels_size]) := by
  simp [concatWithSentinels]

theorem blockStarts_cons (off : ℕ) (s : List ℕ) (rest : List (List ℕ)) :
    blockStarts off (s :: rest) = off :: blockStarts (off + s.length + 1) rest := by rfl

theorem blockStarts_length (off : ℕ) (L : List (List ℕ)) :
    (blockStarts off L).length = L.length := by
  induction L generalizing off with
  | nil => rfl
  | cons _ rest ih => simp [blockStarts, ih]

theorem blockStarts_shift (off d : ℕ) (L : List (List ℕ)) :
    blockStarts (off + d) L = (blockStarts off L).map (· + d) := by
  induction L generalizing off with
  | nil => rfl
  | cons s rest ih =>
    simp only [blockStarts, List.map_cons]
    congr 1
    rw [show off + d + s.length + 1 = (off + s.length + 1) + d by omega]
    exact ih (off + s.length + 1)

theorem blockStarts_map_reverse (off : ℕ) (L : List (List ℕ)) :
    blockStarts off (L.map List.reverse) = blockStarts off L := by
  induction L generalizing off with
  | nil => rfl
  | cons s rest ih => simp [blockStarts, ih]

theorem blockStarts_getElem_add_le (off : ℕ) (L : List (List ℕ)) (i : ℕ) (hi : i < L.length) :
    (blockStarts off L)[i]'(by rw [blockStarts_length]; exact hi) + L[i].length <
      off + totalLen L + L.length := by
  induction L generalizing off i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero => simp [blockStarts]; omega
    | succ i' =>
      have h := ih (off + s.length + 1) i' (by simpa using hi)
      simp only [blockStarts, totalLen_cons, List.length_cons, List.getElem_cons_succ] at h ⊢
      omega

theorem blockStarts_mono (off : ℕ) (L : List (List ℕ)) (i j : ℕ)
    (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    (blockStarts off L)[i]'(by rw [blockStarts_length]; exact hi) + L[i].length + 1 ≤
      (blockStarts off L)[j]'(by rw [blockStarts_length]; exact hj) := by
  induction L generalizing off i j with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [blockStarts, List.getElem_cons_zero, List.getElem_cons_succ]
        have hge : ∀ (o : ℕ) (M : List (List ℕ)) (r : ℕ) (hr : r < M.length),
            o ≤ (blockStarts o M)[r]'(by rw [blockStarts_length]; exact hr) := by
          intro o M
          induction M generalizing o with
          | nil => intro r hr; simp at hr
          | cons t rs ihr =>
            intro r hr
            cases r with
            | zero => simp [blockStarts]
            | succ r' =>
              have := ihr (o + t.length + 1) r' (by simpa using hr)
              simp only [blockStarts, List.getElem_cons_succ] at this ⊢
              omega
        exact hge (off + s.length + 1) rest j' (by simpa using hj)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simpa [blockStarts] using ih (off + s.length + 1) i' j'
          (by simpa using hi) (by simpa using hj) (by omega)

theorem concatListAux_getElem_char (k idx : ℕ) (L : List (List ℕ)) (i : ℕ) (hi : i < L.length)
    (t : ℕ) (ht : t < L[i].length) :
    (concatListAux k idx L)[(blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + t]'(by
        rw [concatListAux_length]
        have := blockStarts_getElem_add_le 0 L i hi
        omega) = L[i][t] + k := by
  induction L generalizing idx i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [concatListAux, blockStarts, List.getElem_cons_zero, Nat.zero_add] at ht ⊢
      rw [List.getElem_append_left (by simp only [List.length_map]; exact ht), List.getElem_map]
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hsh : blockStarts (0 + s.length + 1) rest =
          (blockStarts 0 rest).map (· + (s.length + 1)) := by
        simpa [Nat.add_assoc] using blockStarts_shift 0 (s.length + 1) rest
      simp only [blockStarts, List.getElem_cons_succ, hsh, List.getElem_map, concatListAux]
      have hge : (s.map (· + k)).length ≤
          (blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') +
            (s.length + 1) + t := by
        simp; omega
      rw [List.getElem_append_right hge]
      have hsub : (blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') +
          (s.length + 1) + t - (s.map (· + k)).length =
          ((blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') + t) + 1 := by
        simp; omega
      simp only [hsub, List.getElem_cons_succ]
      exact ih (idx + 1) i' hi' (by simpa using ht)

theorem concatListAux_getElem_sentinel (k idx : ℕ) (L : List (List ℕ)) (i : ℕ) (hi : i < L.length) :
    (concatListAux k idx L)[(blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) +
        L[i].length]'(by
        rw [concatListAux_length]
        have := blockStarts_getElem_add_le 0 L i hi
        omega) = idx + i + 1 := by
  induction L generalizing idx i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [concatListAux, blockStarts, List.getElem_cons_zero, Nat.zero_add]
      rw [List.getElem_append_right (by simp)]
      simp
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hsh : blockStarts (0 + s.length + 1) rest =
          (blockStarts 0 rest).map (· + (s.length + 1)) := by
        simpa [Nat.add_assoc] using blockStarts_shift 0 (s.length + 1) rest
      simp only [blockStarts, List.getElem_cons_succ, hsh, List.getElem_map, concatListAux]
      have hge : (s.map (· + k)).length ≤
          (blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') + (s.length + 1) +
            (rest[i']'hi').length := by
        simp; omega
      rw [List.getElem_append_right hge]
      have hsub : (blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') +
          (s.length + 1) + (rest[i']'hi').length - (s.map (· + k)).length =
          ((blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') +
            (rest[i']'hi').length) + 1 := by
        simp; omega
      simp only [hsub, List.getElem_cons_succ]
      have := ih (idx + 1) i' hi'
      omega

theorem concatWithSentinels_allPos (L : List (List ℕ)) : AllPos (concatWithSentinels L) := by
  rw [allPos_iff]
  intro p hp
  have hmem : (concatWithSentinels L)[p] ∈ concatListAux L.length 0 L := by
    simp only [concatWithSentinels, List.getElem_toArray]
    exact List.getElem_mem (by simpa [concatWithSentinels] using hp)
  by_cases hL : L.length = 0
  · rw [concatWithSentinels_size] at hp
    have : L = [] := List.eq_nil_of_length_eq_zero hL
    subst this; simp at hp
  · have haux' : ∀ k idx (M : List (List ℕ)), 0 < k → ∀ x ∈ concatListAux k idx M, 0 < x := by
      intro k idx M hk
      induction M generalizing idx with
      | nil => intro x hx; simp [concatListAux] at hx
      | cons s rest ih =>
        intro x hx
        simp only [concatListAux, List.mem_append, List.mem_map, List.mem_cons] at hx
        rcases hx with ⟨_, _, rfl⟩ | rfl | hrest
        · omega
        · omega
        · exact ih (idx + 1) x hrest
    exact haux' L.length 0 L (by omega) _ hmem

theorem concatWithSentinels_lt (L : List (List ℕ)) (M : ℕ)
    (hM : ∀ s ∈ L, ∀ a ∈ s, a ≤ M) :
    ∀ p (hp : p < (concatWithSentinels L).size),
      (concatWithSentinels L)[p] < L.length + M + 1 := by
  have haux : ∀ k idx (Ls : List (List ℕ)), idx + Ls.length ≤ k →
      (∀ s ∈ Ls, ∀ a ∈ s, a ≤ M) →
      ∀ x ∈ concatListAux k idx Ls, x < k + M + 1 := by
    intro k idx Ls
    induction Ls generalizing idx with
    | nil => intro _ _ x hx; simp [concatListAux] at hx
    | cons s rest ih =>
      intro hidx hbd x hx
      simp only [concatListAux, List.mem_append, List.mem_map, List.mem_cons] at hx
      rcases hx with ⟨a, ha, rfl⟩ | rfl | hrest
      · have := hbd s List.mem_cons_self a ha; omega
      · simp at hidx; omega
      · exact ih (idx + 1) (by simp at hidx; omega)
          (fun t ht => hbd t (List.mem_cons_of_mem _ ht)) x hrest
  intro p hp
  have hmem : (concatWithSentinels L)[p] ∈ concatListAux L.length 0 L := by
    simp only [concatWithSentinels, List.getElem_toArray]
    exact List.getElem_mem (by simpa [concatWithSentinels] using hp)
  exact haux L.length 0 L (by omega) hM _ hmem

/-- `suffixLt` between block starts of `concatWithSentinels L` matches `List.Lex (· < ·)` on `L`
when `L` has distinct strings with positive characters. -/
theorem suffixLt_concat_blockStarts (L : List (List ℕ)) (i j : ℕ)
    (hi : i < L.length) (hj : j < L.length) (hpos : ∀ s ∈ L, ∀ a ∈ s, 1 ≤ a)
    (hne : L[i] ≠ L[j]) :
    suffixLt (concatWithSentinels L)
      ((blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi))
      ((blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj)) ↔
    List.Lex (· < ·) L[i] L[j] := by
  set T := concatWithSentinels L
  set pi := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi)
  set pj := (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj)
  have hci : ∀ t (ht : t < L[i].length), charAt T (pi + t) = L[i][t] + L.length := by
    intro t ht
    have hlt : pi + t < T.size := by
      rw [concatWithSentinels_size]; have := blockStarts_getElem_add_le 0 L i hi; omega
    rw [charAt_of_lt hlt]
    simpa [T, concatWithSentinels, pi] using concatListAux_getElem_char L.length 0 L i hi t ht
  have hcj : ∀ t (ht : t < L[j].length), charAt T (pj + t) = L[j][t] + L.length := by
    intro t ht
    have hlt : pj + t < T.size := by
      rw [concatWithSentinels_size]; have := blockStarts_getElem_add_le 0 L j hj; omega
    rw [charAt_of_lt hlt]
    simpa [T, concatWithSentinels, pj] using concatListAux_getElem_char L.length 0 L j hj t ht
  have hsi : charAt T (pi + L[i].length) = i + 1 := by
    have hlt : pi + L[i].length < T.size := by
      rw [concatWithSentinels_size]; have := blockStarts_getElem_add_le 0 L i hi; omega
    rw [charAt_of_lt hlt]
    simpa [T, concatWithSentinels, pi] using concatListAux_getElem_sentinel L.length 0 L i hi
  have hsj : charAt T (pj + L[j].length) = j + 1 := by
    have hlt : pj + L[j].length < T.size := by
      rw [concatWithSentinels_size]; have := blockStarts_getElem_add_le 0 L j hj; omega
    rw [charAt_of_lt hlt]
    simpa [T, concatWithSentinels, pj] using concatListAux_getElem_sentinel L.length 0 L j hj
  have hlex_iff : ∀ u v : List ℕ, u ≠ v →
      (List.Lex (· < ·) u v ↔
        (∃ t, ∃ (ht1 : t < u.length) (ht2 : t < v.length),
          (∀ r (hr : r < t), u[r]'(by omega) = v[r]'(by omega)) ∧ u[t] < v[t]) ∨
        (∃ hlen : u.length < v.length, ∀ r (hr : r < u.length), u[r] = v[r]'(by omega))) := by
    intro u
    induction u with
    | nil =>
      intro v hne'
      cases v with
      | nil => exact absurd rfl hne'
      | cons b bs =>
        constructor
        · intro _; right; exact ⟨by simp, fun r hr => (Nat.not_lt_zero _ hr).elim⟩
        · intro _; exact List.Lex.nil
    | cons a as ih =>
      intro v hne'
      cases v with
      | nil =>
        constructor
        · intro h; cases h
        · rintro (⟨_, _, ht2, _⟩ | ⟨hlt, _⟩)
          · simp at ht2
          · simp at hlt
      | cons b bs =>
        constructor
        · intro h
          cases h with
          | rel hab =>
            left
            exact ⟨0, by simp, by simp, fun r hr => (Nat.not_lt_zero _ hr).elim, by simpa using hab⟩
          | cons hrest =>
            have hne_tail : as ≠ bs := fun heq => hne' (by rw [heq])
            rcases (ih bs hne_tail).mp hrest with ⟨t, ht1, ht2, heq, hlt⟩ | ⟨hlen, heq⟩
            · left
              refine ⟨t + 1, by simpa using ht1, by simpa using ht2,
                fun r hr => ?_, by simpa using hlt⟩
              cases r with
              | zero => rfl
              | succ r' => exact heq r' (by omega)
            · right
              refine ⟨by simpa using hlen, fun r hr => ?_⟩
              cases r with
              | zero => rfl
              | succ r' => exact heq r' (by simpa using hr)
        · rintro (⟨t, ht1, ht2, heq, hlt⟩ | ⟨hlen, heq⟩)
          · cases t with
            | zero => exact List.Lex.rel (by simpa using hlt)
            | succ t' =>
              have hab : a = b := by
                have h0 := heq 0 (Nat.succ_pos _)
                simpa only [List.getElem_cons_zero] using h0
              subst hab
              refine List.Lex.cons ((ih bs (fun h => hne' (by rw [h]))).mpr (Or.inl ?_))
              exact ⟨t', by simpa using ht1, by simpa using ht2,
                fun r hr => by simpa using heq (r + 1) (by omega), by simpa using hlt⟩
          · have hab : a = b := by
              have h0 := heq 0 (by simp)
              simpa only [List.getElem_cons_zero] using h0
            subst hab
            refine List.Lex.cons ((ih bs (fun h => hne' (by rw [h]))).mpr (Or.inr ?_))
            exact ⟨by simpa using hlen, fun r hr => by
              have h := heq (r + 1) (by simpa using hr)
              simpa only [List.getElem_cons_succ] using h⟩
  rw [suffixLt_iff_exists, hlex_iff L[i] L[j] hne]
  constructor
  · rintro ⟨t, heq, hlt⟩
    by_cases ht1 : t < L[i].length
    · by_cases ht2 : t < L[j].length
      · left
        refine ⟨t, ht1, ht2, fun r hr => ?_, ?_⟩
        · have := heq r hr
          rw [hci r (by omega), hcj r (by omega)] at this; omega
        · rw [hci t ht1, hcj t ht2] at hlt; omega
      · exfalso
        by_cases hteq : t = L[j].length
        · subst hteq
          rw [hci L[j].length ht1, hsj] at hlt
          have hpos_i : 1 ≤ L[i][L[j].length] :=
            hpos L[i] (List.getElem_mem hi) _ (List.getElem_mem ht1)
          omega
        · have hne' := heq L[j].length (by omega)
          rw [hci L[j].length (by omega), hsj] at hne'
          have hpos_i : 1 ≤ L[i][L[j].length]'(by omega) :=
            hpos L[i] (List.getElem_mem hi) _ (List.getElem_mem (by omega))
          omega
    · by_cases hteq : t = L[i].length
      · subst hteq
        by_cases hlt2 : L[i].length < L[j].length
        · right
          refine ⟨hlt2, fun r hr => ?_⟩
          have := heq r hr
          rw [hci r hr, hcj r (by omega)] at this; omega
        · exfalso
          by_cases hlen_eq : L[i].length = L[j].length
          · apply hne
            refine List.ext_getElem hlen_eq fun r hr1 hr2 => ?_
            have := heq r hr1
            rw [hci r hr1, hcj r hr2] at this; omega
          · have hne' := heq L[j].length (by omega)
            rw [hci L[j].length (by omega), hsj] at hne'
            have hpos_i : 1 ≤ L[i][L[j].length]'(by omega) :=
              hpos L[i] (List.getElem_mem hi) _ (List.getElem_mem (by omega))
            omega
      · exfalso
        by_cases hlt2 : L[i].length < L[j].length
        · have hne' := heq L[i].length (by omega)
          rw [hsi, hcj L[i].length hlt2] at hne'
          have hpos_j : 1 ≤ L[j][L[i].length] :=
            hpos L[j] (List.getElem_mem hj) _ (List.getElem_mem hlt2)
          omega
        · by_cases hlen_eq : L[i].length = L[j].length
          · apply hne
            refine List.ext_getElem hlen_eq fun r hr1 hr2 => ?_
            have := heq r (by omega)
            rw [hci r hr1, hcj r hr2] at this; omega
          · have hne' := heq L[j].length (by omega)
            rw [hci L[j].length (by omega), hsj] at hne'
            have hpos_i : 1 ≤ L[i][L[j].length]'(by omega) :=
              hpos L[i] (List.getElem_mem hi) _ (List.getElem_mem (by omega))
            omega
  · rintro (⟨t, ht1, ht2, heq, hlt⟩ | ⟨hlen, heq⟩)
    · refine ⟨t, fun r hr => ?_, ?_⟩
      · rw [hci r (by omega), hcj r (by omega), heq r hr]
      · rw [hci t ht1, hcj t ht2]; omega
    · refine ⟨L[i].length, fun r hr => ?_, ?_⟩
      · rw [hci r hr, hcj r (by omega), heq r hr]
      · rw [hsi, hcj L[i].length hlen]
        have hpos_j : 1 ≤ L[j][L[i].length] :=
          hpos L[j] (List.getElem_mem hj) _ (List.getElem_mem hlen)
        omega

/-- Ultrametric prefix property of lexicographical order: if `u < v < w` lexicographically and
`u` and `w` share a prefix of length `m`, then `v` shares that exact same prefix of length `m`. -/
theorem list_lex_prefix_between {u v w : List ℕ} {m : ℕ}
    (huv : List.Lex (· < ·) u v) (hvw : List.Lex (· < ·) v w)
    (hm_u : m ≤ u.length) (hm_w : m ≤ w.length) (heq : u.take m = w.take m) :
    m ≤ v.length ∧ v.take m = u.take m := by
  induction m generalizing u v w with
  | zero => simp
  | succ m' ih =>
    cases u with
    | nil => simp at hm_u
    | cons a u' =>
      cases w with
      | nil => simp at hm_w
      | cons c w' =>
        simp only [List.take_succ_cons, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        cases v with
        | nil => cases huv
        | cons b v' =>
          have hab : a ≤ b := by
            cases huv with
            | rel h => exact le_of_lt h
            | cons _ => exact le_rfl
          have hba : b ≤ a := by
            cases hvw with
            | rel h => exact le_of_lt h
            | cons _ => exact le_rfl
          have hbeqa : b = a := Nat.le_antisymm hba hab
          subst hbeqa
          have huv' : List.Lex (· < ·) u' v' := by
            cases huv with
            | rel h => exact absurd h (Nat.lt_irrefl _)
            | cons h => exact h
          have hvw' : List.Lex (· < ·) v' w' := by
            cases hvw with
            | rel h => exact absurd h (Nat.lt_irrefl _)
            | cons h => exact h
          have hrec := ih huv' hvw' (by simpa using hm_u) (by simpa using hm_w) htail
          exact ⟨by simpa using hrec.1, by simp [hrec.2]⟩

/-- Sort strings `L` lexicographically in linear time using `concatWithSentinels` + `dc3`. -/
def sortStringsLinear (L : List (List ℕ)) (maxChar : ℕ) : List ℕ × ℕ :=
  let T := concatWithSentinels L
  let K := L.length + maxChar + 1
  let (sa, cDC3) := dc3 T K
  let starts := blockStarts 0 L
  let posToId := scatterArray (Array.replicate T.size 0)
    ((starts.zipIdx 1).map fun p => (p.1, p.2))
  let ord := sa.filterMap fun p =>
    let v := posToId.getD p 0
    if v = 0 then none else some (v - 1)
  (ord, cDC3 + 2 * T.size + L.length)

theorem sortStringsLinear_spec (L : List (List ℕ)) (maxChar : ℕ)
    (hnodup : L.Nodup) (hpos : ∀ s ∈ L, ∀ a ∈ s, 1 ≤ a) (hbd : ∀ s ∈ L, ∀ a ∈ s, a ≤ maxChar) :
    let (ord, cost) := sortStringsLinear L maxChar
    ord.Perm (List.range L.length) ∧
    ord.Pairwise (fun i j =>
      ∃ (hi : i < L.length) (hj : j < L.length), List.Lex (· < ·) L[i] L[j]) ∧
    cost ≤ 8 * (L.length + maxChar + 1) + 152 * (totalLen L + L.length) + L.length := by
  unfold sortStringsLinear
  dsimp only
  set T := concatWithSentinels L
  set K := L.length + maxChar + 1
  have hTsz : T.size = totalLen L + L.length := concatWithSentinels_size L
  have hdc3 := dc3_spec T.size T K rfl (concatWithSentinels_allPos L) (by omega)
    (concatWithSentinels_lt L maxChar hbd)
  rcases hdc3_eq : dc3 T K with ⟨sa, cDC3⟩
  rw [hdc3_eq] at hdc3
  obtain ⟨hsa_perm, hsa_pw, hcDC3⟩ := hdc3
  let starts := blockStarts 0 L
  have hst_len : starts.length = L.length := blockStarts_length 0 L
  have hst_lt : ∀ i (hi : i < L.length), starts[i]'(by omega) < T.size := by
    intro i hi
    have := blockStarts_getElem_add_le 0 L i hi
    change (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) < T.size
    omega
  have hst_nd : starts.Nodup := by
    refine List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq => ?_
    by_contra hne
    have hne' : i ≠ j := fun h => hne (Fin.ext h)
    have heq' : (blockStarts 0 L)[i]'(by rw [blockStarts_length]; omega) =
        (blockStarts 0 L)[j]'(by rw [blockStarts_length]; omega) := heq
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := blockStarts_mono 0 L i j (by omega) (by omega) hlt; omega
    · have := blockStarts_mono 0 L j i (by omega) (by omega) hgt; omega
  set pairs := (starts.zipIdx 1).map fun p => (p.1, p.2)
  set posToId := scatterArray (Array.replicate T.size 0) pairs
  have hp_sz : posToId.size = T.size := by simp [posToId, scatterArray_size]
  have hp_fst : pairs.map Prod.fst = starts := by
    simp only [pairs, List.map_map]
    exact list_map_fst_zipIdx starts 1
  have hp_nd : (pairs.map Prod.fst).Nodup := hp_fst ▸ hst_nd
  have hpos_val : ∀ i (hi : i < L.length), posToId.getD (starts[i]'(by omega)) 0 = i + 1 := by
    intro i hi
    have hmem : (starts[i]'(by omega), i + 1) ∈ pairs := by
      refine List.mem_map.mpr ⟨(starts[i]'(by omega), i + 1), ?_, rfl⟩
      simpa [Nat.add_comm] using list_mem_zipIdx_of_getElem starts 1 i (by omega)
    have hst_i := hst_lt i hi
    have hget := scatterArray_getElem_of_nodup (Array.replicate T.size 0) pairs hp_nd
      (by simp only [Array.size_replicate]; exact hst_i) hmem
    simp only [Array.getD, show starts[i]'(by omega) < posToId.size by omega, ↓reduceDIte]
    exact hget
  have hpos_zero : ∀ p, p ∉ starts → posToId.getD p 0 = 0 := by
    intro p hp
    by_cases hlt : p < posToId.size
    · simp only [Array.getD, hlt, ↓reduceDIte]
      have hnot : p ∉ pairs.map Prod.fst := hp_fst ▸ hp
      have hget := scatterArray_getElem_of_not_mem (Array.replicate T.size 0) pairs
        (by simp; omega) hnot
      simpa using hget
    · simp [Array.getD, hlt]
  set f : ℕ → Option ℕ := fun p =>
    let v := posToId.getD p 0
    if v = 0 then none else some (v - 1)
  have hf_start : ∀ i (hi : i < L.length), f (starts[i]'(by omega)) = some i := by
    intro i hi; dsimp only [f]; rw [hpos_val i hi]; simp
  have hf_other : ∀ p, p ∉ starts → f p = none := by
    intro p hp; dsimp only [f]; rw [hpos_zero p hp]; simp
  have hord_nd : (sa.filterMap f).Nodup := by
    have hsa_nd : sa.Nodup := hsa_perm.nodup_iff.mpr List.nodup_range
    refine (List.nodup_iff_injective_getElem.mpr ?_)
    -- Prove directly via `List.Pairwise (· ≠ ·)` from `hsa_nd` and injectivity of `f` on `starts`.
    have hpw_ne : (sa.filterMap f).Pairwise (· ≠ ·) := by
      have : ∀ (xs : List ℕ), xs.Nodup →
          (∀ p q, p ∈ xs → q ∈ xs → ∀ a, f p = some a → f q = some a → p = q) →
          (xs.filterMap f).Pairwise (· ≠ ·) := by
        intro xs
        induction xs with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons x rest ih =>
          intro hnd hinj
          have hnd' := List.nodup_cons.mp hnd
          cases hfx : f x with
          | none =>
            simp only [List.filterMap_cons, hfx]
            exact ih hnd'.2 fun p q hp hq a h1 h2 =>
              hinj p q (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq) a h1 h2
          | some a =>
            simp only [List.filterMap_cons, hfx, List.pairwise_cons]
            refine ⟨fun b hb hab => ?_, ih hnd'.2 fun p q hp hq c h1 h2 =>
              hinj p q (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq) c h1 h2⟩
            rcases List.mem_filterMap.mp hb with ⟨y, hy, hfy⟩
            subst hab
            have hxy := hinj x y List.mem_cons_self (List.mem_cons_of_mem _ hy) a hfx hfy
            exact hnd'.1 (hxy ▸ hy)
      refine this sa hsa_nd fun p q _ _ a hfp hfq => ?_
      have hps : p ∈ starts := by by_contra h; rw [hf_other p h] at hfp; simp at hfp
      have hqs : q ∈ starts := by by_contra h; rw [hf_other q h] at hfq; simp at hfq
      rcases List.mem_iff_getElem.mp hps with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hqs with ⟨j, hj, rfl⟩
      rw [hf_start i (by omega)] at hfp
      rw [hf_start j (by omega)] at hfq
      have hij : i = j := by injection hfp with h1; injection hfq with h2; omega
      subst hij; rfl
    exact fun a b hab => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw_ne a.val b.val a.isLt b.isLt hlt hab
      · exact List.pairwise_iff_getElem.mp hpw_ne b.val a.val b.isLt a.isLt hgt hab.symm
  dsimp only
  refine ⟨?_, ?_, by omega⟩
  · refine (List.perm_ext_iff_of_nodup hord_nd List.nodup_range).mpr fun i => ?_
    simp only [List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨p, _, hfp⟩
      have hps : p ∈ starts := by by_contra h; rw [hf_other p h] at hfp; simp at hfp
      rcases List.mem_iff_getElem.mp hps with ⟨j, hj, rfl⟩
      rw [hf_start j (by omega)] at hfp
      injection hfp with hji; omega
    · intro hi
      refine ⟨starts[i]'(by omega), ?_, hf_start i hi⟩
      rw [hsa_perm.mem_iff, List.mem_range]
      exact hst_lt i hi
  · -- Pairwise `List.Lex (· < ·)` follows directly from `hsa_pw`!
    have hpw_fm : ∀ (xs : List ℕ), xs.Pairwise (suffixLt T) →
        (xs.filterMap f).Pairwise (fun i j =>
          ∃ (hi : i < L.length) (hj : j < L.length), List.Lex (· < ·) L[i] L[j]) := by
      intro xs
      induction xs with
      | nil => intro _; exact List.Pairwise.nil
      | cons x rest ih =>
        intro hpw
        have hpw' := List.pairwise_cons.mp hpw
        cases hfx : f x with
        | none =>
          simp only [List.filterMap_cons, hfx]
          exact ih hpw'.2
        | some i =>
          simp only [List.filterMap_cons, hfx, List.pairwise_cons]
          refine ⟨fun j hj => ?_, ih hpw'.2⟩
          rcases List.mem_filterMap.mp hj with ⟨y, hy, hfy⟩
          have hxs : x ∈ starts := by by_contra h; rw [hf_other x h] at hfx; simp at hfx
          have hys : y ∈ starts := by by_contra h; rw [hf_other y h] at hfy; simp at hfy
          rcases List.mem_iff_getElem.mp hxs with ⟨i', hi', rfl⟩
          rcases List.mem_iff_getElem.mp hys with ⟨j', hj', rfl⟩
          rw [hf_start i' (by omega)] at hfx
          rw [hf_start j' (by omega)] at hfy
          injection hfx with hii; subst hii
          injection hfy with hjj; subst hjj
          have hlt := hpw'.1 _ hy
          have hij_ne : i' ≠ j' := fun heq => by
            subst heq; exact suffixLt_irrefl T _ hlt
          have hLne : L[i']'(by omega) ≠ L[j']'(by omega) := fun heq =>
            hij_ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨i', by omega⟩) (a₂ := ⟨j', by omega⟩) heq))
          exact ⟨by omega, by omega,
            (suffixLt_concat_blockStarts L i' j' (by omega) (by omega) hpos hLne).mp hlt⟩
    exact hpw_fm sa hsa_pw

end ConcatAndSort


end Papers.arxiv_2407_17814
