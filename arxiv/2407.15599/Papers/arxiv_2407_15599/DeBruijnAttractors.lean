module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2407_15599.LyndonDeBruijn

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Hom.Basic

/-!
# Attractors on De Bruijn Sequences

Formalization of the de Bruijn attractor constructions from Section 5.2 of Philip Whittington,
*"Online String Attractors"* (`arXiv:2407.15599`, `main.tex:825-878`):

* Equidistant `k`-markings (`equidistantMarks`) yielding optimal sharp `k`-attractors of size
  `⌊(σ^k + (k - 1)) / k⌋` on unfolded de Bruijn sequences `dB(k, Σ)` (`main.tex:913`).
* **Lemma `lemma:chainDeBruijn`** (`main.tex:825-835`): the chained unfolded de Bruijn string
  `∏_{i=1}^k dB(i, Σ)` (`chainDeBruijn`) covers all substrings of lengths `1..k` over `Σ` via a
  `k`-attractor of size `∑ i ∈ Finset.Icc 1 k, (σ^i + (i - 1)) / i`.
* **Theorem (`main.tex:856-876`)**: for every prime `p` and every finite nonempty linearly ordered
  alphabet `Σ`, the reverse-unfolded Lyndon de Bruijn sequence `dB'(p, Σ)` (`revUnfoldedDeBruijn`)
  has an optimal `p`-attractor consisting of every `p`-th position (`equidistantMarks`), of exact
  size `⌊(σ^p + (p - 1)) / p⌋`.

## Main definitions

* `Papers.arxiv_2407_15599.equidistantMarks`: 0-based `k`-equidistant marking
  `{k - 1, 2k - 1, ...}`.
* `Papers.arxiv_2407_15599.chainDeBruijn`: chained unfolded de Bruijn sequence
  `∏_{i=1}^k dB(i, Σ)`.
* `Papers.arxiv_2407_15599.chainDeBruijnMarks`: union of block-shifted equidistant markings.

## Main results

* `Papers.arxiv_2407_15599.minSharpKAttractorSize_unfoldedDeBruijn`: exact optimal sharp
  `k`-attractor size `(σ^k + (k - 1)) / k` for `dB(k, Σ)`.
* `Papers.arxiv_2407_15599.isKAttractor_chainDeBruijnMarks`,
  `Papers.arxiv_2407_15599.minKAttractorSize_chainDeBruijn_le`: Lemma `lemma:chainDeBruijn`
  (`main.tex:825-835`).
* `Papers.arxiv_2407_15599.isKAttractor_revUnfoldedDeBruijn_prime`,
  `Papers.arxiv_2407_15599.minKAttractorSize_revUnfoldedDeBruijn_prime`: optimal `p`-attractor
  theorem for prime orders `p` (`main.tex:856-876`).
-/

namespace Papers.arxiv_2407_15599

public section

section EquidistantAndSharp

variable {α : Type*}

/-- The 0-based `k`-equidistant marking `{k - 1, 2k - 1, ..., (n / k) * k - 1}` inside `[0, n)`. -/
@[expose] def equidistantMarks (k n : ℕ) : Finset ℕ :=
  (Finset.range (n / k)).image (fun j ↦ k * j + (k - 1))

theorem card_equidistantMarks {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (equidistantMarks k n).card = n / k := by
  rw [equidistantMarks, Finset.card_image_of_injective, Finset.card_range]
  intro j₁ j₂ h
  dsimp only at h
  have hmul : k * j₁ = k * j₂ := by omega
  exact Nat.eq_of_mul_eq_mul_left hk hmul

theorem equidistantMarks_lt {k : ℕ} (hk : 1 ≤ k) {n p : ℕ} (hp : p ∈ equidistantMarks k n) :
    p < n := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  have hj_lt : j < n / k := Finset.mem_range.mp hj
  have hmul : k * (j + 1) ≤ n := by
    calc k * (j + 1) ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega)
      _ ≤ n := Nat.mul_div_le n k
  have h1 : k * j + k = k * (j + 1) := by rw [Nat.mul_add, mul_one]
  omega

/-- Every length-`k` interval `[a, a + k) ⊆ [0, n)` contains a mark in `equidistantMarks k n`. -/
theorem equidistantMarks_hits_interval {k : ℕ} (hk : 1 ≤ k) {n a : ℕ} (ha : a + k ≤ n) :
    ∃ p ∈ equidistantMarks k n, a ≤ p ∧ p < a + k := by
  have hj_lt : a / k < n / k := by
    have h1 : (a / k + 1) * k ≤ n := by
      have hdiv := Nat.div_add_mod a k
      have hmul : (a / k + 1) * k = k * (a / k) + k := by rw [Nat.add_mul, one_mul, Nat.mul_comm]
      omega
    have h2 : a / k + 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr h1
    omega
  refine ⟨k * (a / k) + (k - 1),
    Finset.mem_image.mpr ⟨a / k, Finset.mem_range.mpr hj_lt, rfl⟩, ?_, ?_⟩
  · have hdiv := Nat.div_add_mod a k
    have hmod : a % k < k := Nat.mod_lt a hk
    omega
  · have hdiv := Nat.mul_div_le a k
    omega

/-- Marking every `k`-th position of any string `T` yields a sharp `k`-attractor of `T`. -/
theorem isSharpKAttractor_equidistantMarks {k : ℕ} (hk : 1 ≤ k) (T : List α) :
    IsSharpKAttractor k T (equidistantMarks k T.length) := by
  rw [isSharpKAttractor_iff]
  refine ⟨fun p hp ↦ equidistantMarks_lt hk hp, fun w _ hlen hinf ↦ ?_⟩
  obtain ⟨a, ha⟩ := isInfix_iff_exists_isOccurrence.mp hinf
  have hale : a + k ≤ T.length := by
    have := (isOccurrence_iff.mp ha).1; omega
  obtain ⟨p, hp, hap, hpa⟩ := equidistantMarks_hits_interval hk hale
  exact ⟨a, ha, p, hp, hap, by omega⟩

/-- Lower bound on any sharp `k`-attractor of a string containing all length-`k` words over `α`. -/
theorem div_le_card_of_isSharpKAttractor_all [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    {T : List α} (hall : ∀ w : List α, w.length = k → w <:+: T)
    {Γ : Finset ℕ} (hΓ : IsSharpKAttractor k T Γ) :
    (Fintype.card α ^ k + (k - 1)) / k ≤ Γ.card := by
  classical
  have hrel := card_distinctSubwords_le_mul_card_of_isSharpKAttractor hk hΓ
  let e := (Fintype.equivFin α).symm
  let W : Finset (List (Fin (Fintype.card α))) := (allWordsOfLen (Fin (Fintype.card α)) k).toFinset
  have hcard_W : W.card = Fintype.card α ^ k := by
    rw [List.toFinset_card_of_nodup (nodup_allWordsOfLen k), length_allWordsOfLen, Fintype.card_fin]
  have hsub_fin : W.image (List.map e) ⊆ distinctSubwords k T := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hv_len : v.length = k := mem_allWordsOfLen.mp (List.mem_toFinset.mp hv)
    exact mem_distinctSubwords_iff.mpr ⟨by simpa using hv_len, hall _ (by simpa using hv_len)⟩
  have hsub : Fintype.card α ^ k ≤ (distinctSubwords k T).card := by
    rw [← hcard_W, ← Finset.card_image_of_injective W (List.map_injective_iff.mpr e.injective)]
    exact Finset.card_le_card hsub_fin
  have hmul : Fintype.card α ^ k ≤ k * Γ.card := le_trans hsub hrel
  have hadd : Fintype.card α ^ k + (k - 1) < (Γ.card + 1) * k := by
    have h1 : (Γ.card + 1) * k = k * Γ.card + k := by rw [Nat.add_mul, one_mul, Nat.mul_comm]
    omega
  have hlt : (Fintype.card α ^ k + (k - 1)) / k < Γ.card + 1 :=
    (Nat.div_lt_iff_lt_mul hk).mpr hadd
  omega

/-- Optimal sharp `k`-attractor size on `unfoldedDeBruijn α k` (`main.tex:913`):
`γ_k^#(dB(k, Σ)) = ⌊(σ^k + (k - 1)) / k⌋`. -/
theorem minSharpKAttractorSize_unfoldedDeBruijn [Fintype α] [LinearOrder α] [Nonempty α]
    {k : ℕ} (hk : 1 ≤ k) :
    minSharpKAttractorSize k (unfoldedDeBruijn α k) =
      (Fintype.card α ^ k + (k - 1)) / k := by
  have hlen : (unfoldedDeBruijn α k).length = Fintype.card α ^ k + (k - 1) :=
    length_unfoldedDeBruijn hk
  have hle : minSharpKAttractorSize k (unfoldedDeBruijn α k) ≤
      (Fintype.card α ^ k + (k - 1)) / k := by
    have h1 := minSharpKAttractorSize_le (isSharpKAttractor_equidistantMarks hk
      (unfoldedDeBruijn α k))
    rwa [card_equidistantMarks hk, hlen] at h1
  have hge : (Fintype.card α ^ k + (k - 1)) / k ≤
      minSharpKAttractorSize k (unfoldedDeBruijn α k) := by
    obtain ⟨Γ, hΓ, hcard⟩ := exists_minSharpKAttractor k (unfoldedDeBruijn α k)
    rw [← hcard]
    refine div_le_card_of_isSharpKAttractor_all hk (fun w hw ↦ ?_) hΓ
    obtain ⟨i, _, hi⟩ := exists_isOccurrence_unfoldedDeBruijn (α := α) hk hw
    exact hi.isInfix
  exact le_antisymm hle hge

end EquidistantAndSharp

section ChainedDeBruijn

/-- Chained unfolded de Bruijn string `∏_{i=1}^k dB(i, Σ)` (`lemma:chainDeBruijn`,
`main.tex:825-828`). -/
@[expose] def chainDeBruijn (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List α :=
  ((List.range k).map (· + 1)).flatMap (fun i ↦ unfoldedDeBruijn α i)

/-- Block-shifted equidistant marking on `chainDeBruijn α k` (`main.tex:832-835`). -/
@[expose] def chainDeBruijnMarks (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).biUnion fun i ↦
    (equidistantMarks i (unfoldedDeBruijn α i).length).image
      (· + (chainDeBruijn α (i - 1)).length)

variable {α : Type*} [Fintype α] [LinearOrder α]

theorem chainDeBruijn_zero : chainDeBruijn α 0 = [] := rfl

theorem chainDeBruijn_succ (k : ℕ) :
    chainDeBruijn α (k + 1) = chainDeBruijn α k ++ unfoldedDeBruijn α (k + 1) := by
  simp [chainDeBruijn, List.range_succ, List.flatMap_append]

theorem chainDeBruijn_prefix {i k : ℕ} (hik : i ≤ k) :
    ∃ suf : List α, chainDeBruijn α k = chainDeBruijn α i ++ suf := by
  induction hik with
  | refl => exact ⟨[], by simp⟩
  | @step m _ ih =>
    obtain ⟨suf, hsuf⟩ := ih
    exact ⟨suf ++ unfoldedDeBruijn α (m + 1), by rw [chainDeBruijn_succ, hsuf, List.append_assoc]⟩

theorem chainDeBruijn_block_split {i k : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∃ suf : List α,
      chainDeBruijn α k = chainDeBruijn α (i - 1) ++ unfoldedDeBruijn α i ++ suf := by
  obtain ⟨suf, hsuf⟩ := chainDeBruijn_prefix (α := α) hik
  refine ⟨suf, ?_⟩
  have hi_eq : (i - 1) + 1 = i := by omega
  rw [hsuf]
  conv_lhs => arg 1; rw [← hi_eq, chainDeBruijn_succ]
  rw [hi_eq]

theorem length_chainDeBruijn_mono {i j : ℕ} (hij : i ≤ j) :
    (chainDeBruijn α i).length ≤ (chainDeBruijn α j).length := by
  obtain ⟨suf, hsuf⟩ := chainDeBruijn_prefix (α := α) hij
  rw [hsuf, List.length_append]
  omega

/-- Every word of length `1 ≤ l ≤ k` over `α` occurs as an infix of `chainDeBruijn α k`. -/
theorem all_subwords_infix_chainDeBruijn [Nonempty α] {k : ℕ} {w : List α}
    (hw1 : 1 ≤ w.length) (hwk : w.length ≤ k) :
    w <:+: chainDeBruijn α k := by
  obtain ⟨i, _, hi⟩ := exists_isOccurrence_unfoldedDeBruijn (α := α) hw1 rfl
  obtain ⟨suf, hsuf⟩ := chainDeBruijn_block_split (α := α) hw1 hwk
  rw [hsuf]
  exact hi.isInfix.trans (List.infix_append _ _ _)

/-- **Lemma `lemma:chainDeBruijn` (`main.tex:825-835`)**, validity: `chainDeBruijnMarks α k` is
a `k`-attractor of `chainDeBruijn α k`. -/
theorem isKAttractor_chainDeBruijnMarks [Nonempty α] (k : ℕ) :
    IsKAttractor k (chainDeBruijn α k) (chainDeBruijnMarks α k) := by
  rw [isKAttractor_iff]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
    have hq_lt : q < (unfoldedDeBruijn α i).length := equidistantMarks_lt hi1 hq
    obtain ⟨suf, hsuf⟩ := chainDeBruijn_block_split (α := α) hi1 hik
    rw [hsuf, List.length_append, List.length_append]
    omega
  · intro w hw1 hwk _
    set l := w.length
    obtain ⟨a, _, ha_occ⟩ := exists_isOccurrence_unfoldedDeBruijn (α := α) hw1 (w := w) rfl
    have hale : a + l ≤ (unfoldedDeBruijn α l).length := (isOccurrence_iff.mp ha_occ).1
    obtain ⟨q, hq_mem, haq, hqa⟩ := equidistantMarks_hits_interval hw1 hale
    obtain ⟨suf, hsuf⟩ := chainDeBruijn_block_split (α := α) hw1 hwk
    let off := (chainDeBruijn α (l - 1)).length
    have hocc : IsOccurrence (chainDeBruijn α k) w (off + a) := by
      rw [hsuf]
      have h1 : IsOccurrence (chainDeBruijn α (l - 1) ++ unfoldedDeBruijn α l) w (off + a) := by
        obtain ⟨h1le, h1sub⟩ := isOccurrence_iff.mp ha_occ
        rw [isOccurrence_iff]
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        dsimp only [off]
        rw [subword_append_right]
        exact h1sub
      obtain ⟨h2le, h2sub⟩ := isOccurrence_iff.mp h1
      rw [isOccurrence_iff]
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [subword_append_left h2le]
      exact h2sub
    refine ⟨off + a, hocc, q + off, ?_, by omega, by omega⟩
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hw1, hwk⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨q, hq_mem, rfl⟩

/-- **Lemma `lemma:chainDeBruijn` (`main.tex:825-835`)**, exact cardinality:
`|(chainDeBruijnMarks α k)| = ∑ i ∈ Finset.Icc 1 k, (σ^i + (i - 1)) / i`. -/
theorem card_chainDeBruijnMarks [Nonempty α] (k : ℕ) :
    (chainDeBruijnMarks α k).card =
      ∑ i ∈ Finset.Icc 1 k, (Fintype.card α ^ i + (i - 1)) / i := by
  rw [chainDeBruijnMarks, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
      card_equidistantMarks hi1, length_unfoldedDeBruijn hi1]
  · intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    obtain ⟨qi, hqi, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨qj, hqj, hEq⟩ := Finset.mem_image.mp hxj
    have hqi_lt : qi < (unfoldedDeBruijn α i).length := equidistantMarks_lt hi1 hqi
    have hqj_lt : qj < (unfoldedDeBruijn α j).length := equidistantMarks_lt hj1 hqj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (chainDeBruijn α i).length ≤ (chainDeBruijn α (j - 1)).length :=
        length_chainDeBruijn_mono (by omega)
      have hi_eq : (i - 1) + 1 = i := by omega
      have hlen_i : (chainDeBruijn α i).length =
          (chainDeBruijn α (i - 1)).length + (unfoldedDeBruijn α i).length := by
        conv_lhs => rw [← hi_eq, chainDeBruijn_succ, List.length_append]
        rw [hi_eq]
      omega
    · have hle : (chainDeBruijn α j).length ≤ (chainDeBruijn α (i - 1)).length :=
        length_chainDeBruijn_mono (by omega)
      have hj_eq : (j - 1) + 1 = j := by omega
      have hlen_j : (chainDeBruijn α j).length =
          (chainDeBruijn α (j - 1)).length + (unfoldedDeBruijn α j).length := by
        conv_lhs => rw [← hj_eq, chainDeBruijn_succ, List.length_append]
        rw [hj_eq]
      omega

/-- **Lemma `lemma:chainDeBruijn` (`main.tex:825-835`)**:
`γ_k*(∏_{i=1}^k dB(i, Σ)) ≤ ∑ i ∈ Finset.Icc 1 k, (σ^i + (i - 1)) / i`. -/
theorem minKAttractorSize_chainDeBruijn_le [Nonempty α] (k : ℕ) :
    minKAttractorSize k (chainDeBruijn α k) ≤
      ∑ i ∈ Finset.Icc 1 k, (Fintype.card α ^ i + (i - 1)) / i := by
  rw [← card_chainDeBruijnMarks (α := α) k]
  exact minKAttractorSize_le (isKAttractor_chainDeBruijnMarks k)

end ChainedDeBruijn

section PrimeDeBruijnAttractor

/-- No Lyndon word of length `≥ 2` over `Fin σ` ends with the minimum letter `0`. -/
private theorem lyndon_last_ne_zero {σ : ℕ} (hσ : 2 ≤ σ) {v : List (Fin σ)}
    (hv : IsLyndon v) (hlen : 2 ≤ v.length) :
    v[v.length - 1]'(by omega) ≠ ⟨0, by omega⟩ := by
  let a0 : Fin σ := ⟨0, by omega⟩
  intro hlast
  -- First, `v` must contain some non-`a0` letter (else `v = replicate n a0`, contradicting Lyndon).
  have hex_pos : ∃ t, ∃ ht : t < v.length, v[t]'ht ≠ a0 := by
    by_contra hall
    push Not at hall
    have hrep : v = List.replicate v.length a0 :=
      List.ext_getElem (by simp) fun t ht1 _ ↦ by rw [List.getElem_replicate]; exact hall t ht1
    have hrot : v.rotate 1 = v := by rw [hrep, List.rotate_replicate]
    exact ne_of_lt (hv.lt_rotate (by omega) (by omega)) hrot.symm
  classical
  let c := Nat.find hex_pos
  obtain ⟨hc_lt, hc_ne⟩ := Nat.find_spec hex_pos
  have hc_lt_last : c < v.length - 1 := by
    by_contra hge
    have hEq : Nat.find hex_pos = v.length - 1 := by omega
    have : v[v.length - 1]'(by omega) ≠ a0 := by simpa [hEq] using hc_ne
    exact this hlast
  have hc_min : ∀ t (ht : t < c), v[t]'(by omega) = a0 := by
    intro t ht
    by_contra hne
    exact Nat.find_min hex_pos ht ⟨by omega, hne⟩
  have hrot_lt : v.rotate (v.length - 1) < v := by
    refine list_lt_of_getElem_lt (j := c) (by simp; omega) hc_lt ?_ ?_
    · intro t ht
      rw [List.getElem_rotate]
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : v.length - 1 < v.length)]
        exact hlast.trans (hc_min 0 ht).symm
      · have hmod : (t + (v.length - 1)) % v.length = t - 1 := by
          have h1 : t + (v.length - 1) = v.length + (t - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]
        exact (hc_min (t - 1) (by omega)).trans (hc_min t ht).symm
    · rw [List.getElem_rotate]
      rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
      · have hmod : (c + (v.length - 1)) % v.length = v.length - 1 := by
          rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod, hlast]
        exact lt_of_le_of_ne (Nat.zero_le _) hc_ne.symm
      · have hmod : (c + (v.length - 1)) % v.length = c - 1 := by
          have h1 : c + (v.length - 1) = v.length + (c - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod, hc_min (c - 1) (by omega)]
        exact lt_of_le_of_ne (Nat.zero_le _) hc_ne.symm
  exact lt_asymm (hv.lt_rotate (by omega) (by omega)) hrot_lt

/-- Prime de Bruijn attractor theorem on `Fin σ` (`σ ≥ 2`, `p` prime). -/
private theorem isKAttractor_revUnfoldedDeBruijn_prime_fin {σ p : ℕ}
    (hσ : 2 ≤ σ) (hp : Nat.Prime p) :
    IsKAttractor p (revUnfoldedDeBruijn (Fin σ) p)
      (equidistantMarks p (revUnfoldedDeBruijn (Fin σ) p).length) := by
  have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
  have hp2 : 2 ≤ p := hp.two_le
  let a0 : Fin σ := ⟨0, by omega⟩
  let a1 : Fin σ := ⟨1, by omega⟩
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hM := lyndonWordsOfDiv_length_ge_three hσ hp2
  have hS_len : (lyndonDeBruijn (Fin σ) p).length = σ ^ p := by
    simpa using length_lyndonDeBruijn (α := Fin σ) (by omega : 1 ≤ p)
  have hS_ge_p : p ≤ (lyndonDeBruijn (Fin σ) p).length := by
    rw [hS_len]
    have h1 : 2 ^ p ≤ σ ^ p := Nat.pow_le_pow_left hσ p
    have h2 : p < 2 ^ p := Nat.lt_two_pow_self
    omega
  have hT_len : (revUnfoldedDeBruijn (Fin σ) p).length = σ ^ p + (p - 1) := by
    simpa using length_revUnfoldedDeBruijn (α := Fin σ) (by omega : 1 ≤ p)
  -- Step 1: Identify `revUnfoldedDeBruijn (Fin σ) p = replicate (p - 1) z ++ lyndonDeBruijn`.
  have hT_eq : revUnfoldedDeBruijn (Fin σ) p =
      List.replicate (p - 1) z ++ lyndonDeBruijn (Fin σ) p := by
    simp only [revUnfoldedDeBruijn_eq_append]
    congr 1
    set S := lyndonDeBruijn (Fin σ) p
    have hS_pos : 0 < S.length := by omega
    have hr : (S.length * p - (p - 1)) % S.length = S.length - (p - 1) := by
      have h1 : S.length * p - (p - 1) = S.length * (p - 1) + (S.length - (p - 1)) := by
        have hmul : S.length * p = S.length * (p - 1) + S.length := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.mul_add, mul_one]
        omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hLlast := lyndonWordsOfDiv_last_eq hσ hp2
    have hLpen := lyndonWordsOfDiv_pen_eq hσ hp2
    have hpen_len : (lyndonWordsOfDiv (Fin σ) p)[(lyndonWordsOfDiv (Fin σ) p).length - 2].length =
        p := by
      rw [hLpen]; simp; omega
    have hpos_last : lyndonBlockStart (Fin σ) p ((lyndonWordsOfDiv (Fin σ) p).length - 1) =
        S.length - 1 := by
      have h1 := lyndonBlockStart_succ (α := Fin σ) (k := p)
        (i := (lyndonWordsOfDiv (Fin σ) p).length - 1) (by omega)
      rw [show (lyndonWordsOfDiv (Fin σ) p).length - 1 + 1 =
        (lyndonWordsOfDiv (Fin σ) p).length by omega, lyndonBlockStart_length, hLlast,
        List.length_singleton] at h1
      have hS_def : (lyndonDeBruijn (Fin σ) p).length = S.length := rfl
      omega
    have hpos_pen : lyndonBlockStart (Fin σ) p ((lyndonWordsOfDiv (Fin σ) p).length - 2) + p =
        S.length - 1 := by
      have h1 := lyndonBlockStart_succ (α := Fin σ) (k := p)
        (i := (lyndonWordsOfDiv (Fin σ) p).length - 2) (by omega)
      rw [show (lyndonWordsOfDiv (Fin σ) p).length - 2 + 1 =
        (lyndonWordsOfDiv (Fin σ) p).length - 1 by omega, hpos_last, hpen_len] at h1
      exact h1.symm
    refine List.ext_getElem (by rw [circularSubword_length hS_pos, List.length_replicate])
      fun t ht1 ht2 ↦ ?_
    have htp : t < p - 1 := by rw [List.length_replicate] at ht2; exact ht2
    rw [circularSubword_getElem hS_pos _ _ _ htp, List.getElem_replicate, hr]
    have hmod : (S.length - (p - 1) + t) % S.length = S.length - (p - 1) + t :=
      Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    by_cases hlast : S.length - (p - 1) + t = S.length - 1
    · have h1 := lyndonDeBruijn_block_getElem (α := Fin σ) (k := p)
        (i := (lyndonWordsOfDiv (Fin σ) p).length - 1) (j := 0) (by omega) (by rw [hLlast]; simp)
      simp only [hpos_last, Nat.add_zero] at h1
      simpa [hlast, hLlast, z] using h1
    · have hidx : S.length - (p - 1) + t =
          lyndonBlockStart (Fin σ) p ((lyndonWordsOfDiv (Fin σ) p).length - 2) + (t + 2) := by
        omega
      have hblk := lyndonDeBruijn_block_getElem (α := Fin σ) (k := p)
        (i := (lyndonWordsOfDiv (Fin σ) p).length - 2) (j := t + 2) (by omega)
        (by rw [hpen_len]; omega)
      have hget : (lyndonWordsOfDiv (Fin σ) p)[(lyndonWordsOfDiv (Fin σ) p).length - 2][t + 2]'(by
          rw [hpen_len]; omega) = z := by
        simp only [hLpen, List.getElem_cons_succ, List.getElem_replicate, z]
      simpa [hidx] using hblk.trans hget
  -- Step 2: Locate `[a1]` at index `ib` in `lyndonWordsOfDiv (Fin σ) p`.
  have ha1_in : [a1] ∈ lyndonWordsOfDiv (Fin σ) p :=
    (mem_lyndonWordsOfDiv (by omega)).mpr ⟨isLyndon_singleton a1, one_dvd p⟩
  obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem ha1_in
  have hib_pos : 0 < ib := by
    by_contra h0
    have hEq : ib = 0 := by omega
    subst hEq
    have h1 := hib_eq.symm.trans (lyndonWordsOfDiv_zero_eq hσ hp2)
    have h2 := congrArg Fin.val (List.cons.inj h1).1
    simp [a1] at h2
  -- Every `i` with `1 ≤ i < ib` has length `p`.
  have hlen_lt_ib : ∀ i (hi1 : 1 ≤ i) (hi2 : i < ib),
      ((lyndonWordsOfDiv (Fin σ) p)[i]'(by omega)).length = p := by
    intro i hi1 hi2
    have hmem := (mem_lyndonWordsOfDiv (by omega)).mp
      (List.getElem_mem (show i < (lyndonWordsOfDiv (Fin σ) p).length by omega))
    rcases hp.eq_one_or_self_of_dvd _ hmem.2 with h1 | hp_eq
    · exfalso
      have hlt0 := List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) p)
        0 i (by omega) (by omega) (by omega)
      have hltb := List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) p)
        i ib (by omega) hib_lt hi2
      rw [lyndonWordsOfDiv_zero_eq hσ hp2] at hlt0
      rw [hib_eq] at hltb
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hmem.1.ne_nil
      have hnil : cs = [] := List.eq_nil_of_length_eq_zero (by rw [hcs] at h1; simpa using h1)
      subst hnil
      rw [hcs] at hlt0 hltb
      cases hlt0 with
      | rel hc0 =>
        cases hltb with
        | rel hcb => simp only [a1, Fin.lt_def] at hc0 hcb; omega
        | cons htail => cases htail
      | cons htail => cases htail
    · exact hp_eq
  -- Block start for `1 ≤ i ≤ ib`: `lyndonBlockStart (Fin σ) p i = 1 + p * (i - 1)`.
  have hstart_le_ib : ∀ i (hi1 : 1 ≤ i) (hi2 : i ≤ ib),
      lyndonBlockStart (Fin σ) p i = 1 + p * (i - 1) := by
    intro i hi1 hi2
    induction i with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [lyndonBlockStart_succ (by omega), lyndonBlockStart_zero,
          lyndonWordsOfDiv_zero_eq hσ hp2, List.length_singleton]
        simp
      · rw [lyndonBlockStart_succ (by omega), ih hm_pos (by omega), hlen_lt_ib m hm_pos (by omega)]
        have h1 : p * m = p * (m - 1) + p := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.mul_add, mul_one]
        simp only [Nat.add_sub_cancel]
        omega
  -- Every character at `q ≥ lyndonBlockStart (Fin σ) p ib` in `lyndonDeBruijn` is `≠ a0`.
  have hge_ib_ne_zero : ∀ q (hq1 : lyndonBlockStart (Fin σ) p ib ≤ q)
      (hq2 : q < (lyndonDeBruijn (Fin σ) p).length),
      (lyndonDeBruijn (Fin σ) p)[q]'hq2 ≠ a0 := by
    intro q hq1 hq2 hEq
    obtain ⟨m, hm_lt, r, hr_lt, hq_eq⟩ := exists_lyndonBlock_of_lt hq2
    have hm_ge : ib ≤ m := by
      by_contra hlt
      have hle := lyndonBlockStart_mono (α := Fin σ) p (show m + 1 ≤ ib by omega)
      rw [lyndonBlockStart_succ hm_lt] at hle
      omega
    have hchr : (lyndonWordsOfDiv (Fin σ) p)[m][r]'hr_lt = a0 := by
      have hblk := lyndonDeBruijn_block_getElem (α := Fin σ) (k := p) hm_lt hr_lt
      rw [← hblk]
      simpa [hq_eq] using hEq
    have hmem := (mem_lyndonWordsOfDiv (by omega)).mp (List.getElem_mem hm_lt)
    have hge_a1 : [a1] ≤ (lyndonWordsOfDiv (Fin σ) p)[m] := by
      rcases eq_or_lt_of_le hm_ge with rfl | hlt
      · rw [hib_eq]
      · rw [← hib_eq]
        exact (List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) p)
          ib m hib_lt hm_lt hlt).le
    have hrot_le : (lyndonWordsOfDiv (Fin σ) p)[m] ≤ (lyndonWordsOfDiv (Fin σ) p)[m].rotate r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [List.rotate_zero]
      · exact (hmem.1.lt_rotate hr_pos hr_lt).le
    have hrot_lt_a1 : (lyndonWordsOfDiv (Fin σ) p)[m].rotate r < [a1] := by
      refine list_lt_of_getElem_lt (j := 0) (by simp; omega) (by simp) (fun _ h ↦ by omega) ?_
      rw [List.getElem_rotate]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hr_lt, hchr, List.getElem_cons_zero, a0, a1,
        Fin.lt_def]
      omega
    exact not_lt_of_ge (le_trans hge_a1 hrot_le) hrot_lt_a1
  -- Identify `L[1].take (p - 1) = replicate (p - 1) a0`, giving `p` zeros starting at `p - 1`.
  have hfirst_zeros : ∀ t (ht : t < p),
      (revUnfoldedDeBruijn (Fin σ) p)[p - 1 + t]'(by omega) = a0 := by
    -- `w1 := replicate (p - 1) a0 ++ [a1]` is Lyndon of length `p`, so `L[1] ≤ w1`.
    let w1 : List (Fin σ) := List.replicate (p - 1) a0 ++ [a1]
    have hw1_len : w1.length = p := by simp [w1]; omega
    have hw1_lyn : IsLyndon w1 := isLyndon_iff.mpr ⟨by simp [w1], fun r hr1 hr2 ↦ by
      have hrp : r < p := by rw [hw1_len] at hr2; exact hr2
      refine list_lt_of_getElem_lt (j := p - 1 - r) (by omega) (by simp; omega) ?_ ?_
      · intro j hj
        rw [List.getElem_rotate]
        have hmod : (j + r) % w1.length = j + r := by rw [hw1_len, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate, List.getElem_replicate]
      · rw [List.getElem_rotate]
        have hmod : (p - 1 - r + r) % w1.length = p - 1 := by
          rw [Nat.sub_add_cancel (by omega), hw1_len, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]
        have hL : w1[p - 1 - r]'(by omega) = a0 := by
          simp only [w1]
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        have hR : w1[p - 1]'(by omega) = a1 := by
          simp only [w1]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hL, hR]
        simp only [a0, a1, Fin.lt_def]
        omega⟩
    have hw1_in : w1 ∈ lyndonWordsOfDiv (Fin σ) p :=
      (mem_lyndonWordsOfDiv (by omega)).mpr ⟨hw1_lyn, by rw [hw1_len]⟩
    obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.getElem_of_mem hw1_in
    have hi1_pos : 1 ≤ i1 := by
      by_contra h0
      have hEq : i1 = 0 := by omega
      subst hEq
      have := congrArg List.length (hi1_eq.symm.trans (lyndonWordsOfDiv_zero_eq hσ hp2))
      rw [hw1_len, List.length_singleton] at this; omega
    have hi1_lt_ib : 1 < ib := by
      have hlt : w1 < [a1] := by
        have hw1_cons : w1 = a0 :: (List.replicate (p - 2) a0 ++ [a1]) := by
          simp only [w1, show p - 1 = (p - 2) + 1 by omega, List.replicate_succ, List.cons_append]
        rw [hw1_cons]
        exact List.Lex.rel (by simp only [a0, a1, Fin.lt_def]; omega)
      have hle : i1 < ib := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact ne_of_lt hlt (hi1_eq.symm.trans hib_eq)
        · exact lt_asymm hlt (hib_eq ▸ hi1_eq ▸
            List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) p)
              ib i1 hib_lt hi1_lt hgt)
      omega
    have hL1_le_w1 : (lyndonWordsOfDiv (Fin σ) p)[1]'(by omega) ≤ w1 := by
      rw [← hi1_eq]
      rcases eq_or_lt_of_le hi1_pos with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp (pairwise_lt_lyndonWordsOfDiv (α := Fin σ) p)
          1 i1 (by omega) hi1_lt hlt).le
    have hL1_len : ((lyndonWordsOfDiv (Fin σ) p)[1]'(by omega)).length = p :=
      hlen_lt_ib 1 le_rfl hi1_lt_ib
    have hL1_zeros : ∀ j (hj : j < p - 1),
        ((lyndonWordsOfDiv (Fin σ) p)[1]'(by omega))[j]'(by omega) = a0 := by
      intro j hj
      by_contra hne
      have hgt0 : a0 < ((lyndonWordsOfDiv (Fin σ) p)[1]'(by omega))[j]'(by omega) :=
        lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hne)
      have hex : ∃ j', ∃ hj' : j' < p - 1,
          a0 < ((lyndonWordsOfDiv (Fin σ) p)[1]'(by omega))[j']'(by omega) := ⟨j, hj, hgt0⟩
      classical
      let j0 := Nat.find hex
      obtain ⟨hj0_lt, hj0_gt⟩ := Nat.find_spec hex
      have hw1_lt : w1 < (lyndonWordsOfDiv (Fin σ) p)[1]'(by omega) := by
        refine list_lt_of_getElem_lt (j := j0) (by omega) (by omega) ?_ ?_
        · intro r hr
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          have hnot : ¬ (a0 < ((lyndonWordsOfDiv (Fin σ) p)[1]'(by omega))[r]'(by omega)) :=
            fun h ↦ Nat.find_min hex hr ⟨by omega, h⟩
          exact (le_antisymm (not_lt.mp hnot) (Nat.zero_le _)).symm
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          exact hj0_gt
      exact not_lt_of_ge hL1_le_w1 hw1_lt
    intro t ht
    simp only [hT_eq]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_replicate, Nat.add_sub_cancel_left]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hblk := lyndonDeBruijn_block_getElem (α := Fin σ) (k := p) (i := 0) (j := 0)
        (by omega) (by rw [lyndonWordsOfDiv_zero_eq hσ hp2]; simp)
      simp only [lyndonBlockStart_zero, Nat.zero_add, lyndonWordsOfDiv_zero_eq hσ hp2,
        List.getElem_singleton] at hblk
      exact hblk
    · have hblk := lyndonDeBruijn_block_getElem (α := Fin σ) (k := p) (i := 1) (j := t - 1)
        (by omega) (by omega)
      have hst1 : lyndonBlockStart (Fin σ) p 1 = 1 := by
        simpa using hstart_le_ib 1 le_rfl (by omega)
      have hidx : lyndonBlockStart (Fin σ) p 1 + (t - 1) = t := by omega
      simp only [hidx] at hblk
      rw [hblk]
      exact hL1_zeros (t - 1) (by omega)
  -- Step 3: Prove `IsKAttractor p T (equidistantMarks p T.length)`.
  rw [isKAttractor_iff]
  refine ⟨fun q hq ↦ equidistantMarks_lt (by omega) hq, fun w hw1 hwp hinf ↦ ?_⟩
  rcases eq_or_lt_of_le hwp with hlen_p | hlen_lt
  · -- Length `p`: covered by `isSharpKAttractor_equidistantMarks`.
    exact (isSharpKAttractor_iff.mp (isSharpKAttractor_equidistantMarks (by omega)
      (revUnfoldedDeBruijn (Fin σ) p))).2 w hw1 hlen_p hinf
  · -- Length `1 ≤ w.length < p`: extend to `w* = a0^{p - w.length} ++ w`.
    let wStar := List.replicate (p - w.length) a0 ++ w
    have hwStar_len : wStar.length = p := by simp [wStar]; omega
    obtain ⟨pos, hpos_lt, hpos_occ⟩ :=
      exists_isOccurrence_revUnfoldedDeBruijn (α := Fin σ) (by omega : 1 ≤ p) hwStar_len
    obtain ⟨hpos_le, hpos_sub⟩ := isOccurrence_iff.mp hpos_occ
    have hpos_ge : p - 1 ≤ pos := by
      by_contra hlt
      have hT0 : (revUnfoldedDeBruijn (Fin σ) p)[pos]'(by omega) = z := by
        simp only [hT_eq]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hw0 : (revUnfoldedDeBruijn (Fin σ) p)[pos]'(by omega) = a0 := by
        have h1 := subword_getElem (T := revUnfoldedDeBruijn (Fin σ) p) (i := pos)
          (l := wStar.length) (j := 0) (by omega) hpos_le
        simp only [hpos_sub, Nat.add_zero] at h1
        rw [← h1]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hza : z = a0 := hT0.symm.trans hw0
      have hval := congrArg Fin.val hza
      simp [z, a0] at hval; omega
    have hpos_lt_ib : pos < p * ib := by
      by_contra hge
      have hstart_ib := hstart_le_ib ib (by omega) le_rfl
      have hq_ge : lyndonBlockStart (Fin σ) p ib ≤ pos - (p - 1) := by
        have h1 : p * (ib - 1) + p = p * ib := by
          conv_rhs => rw [show ib = (ib - 1) + 1 by omega, Nat.mul_add, mul_one]
        omega
      have hne0 := hge_ib_ne_zero (pos - (p - 1)) hq_ge (by omega)
      have hTpos : (revUnfoldedDeBruijn (Fin σ) p)[pos]'(by omega) =
          (lyndonDeBruijn (Fin σ) p)[pos - (p - 1)]'(by omega) := by
        simp only [hT_eq]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
      have hw0 : (revUnfoldedDeBruijn (Fin σ) p)[pos]'(by omega) = a0 := by
        have h1 := subword_getElem (T := revUnfoldedDeBruijn (Fin σ) p) (i := pos)
          (l := wStar.length) (j := 0) (by omega) hpos_le
        simp only [hpos_sub, Nat.add_zero] at h1
        rw [← h1, List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact hne0 (hTpos.symm.trans hw0)
    rcases eq_or_lt_of_le hpos_ge with rfl | hpos_ge_p
    · -- `pos = p - 1`: `w* = a0^p`, so `w = a0^{w.length}`, covered at `p - 1` by mark `p - 1`!
      have hw_zeros : ∀ j (hj : j < w.length), w[j]'hj = a0 := by
        intro j hj1
        have h1 := subword_getElem (T := revUnfoldedDeBruijn (Fin σ) p) (i := p - 1)
          (l := wStar.length) (j := p - w.length + j) (by omega) hpos_le
        simp only [hpos_sub] at h1
        have h2 : wStar[p - w.length + j]'(by omega) = w[j]'hj1 := by
          simp only [wStar]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [h2] at h1
        exact h1.trans (hfirst_zeros (p - w.length + j) (by omega))
      have hocc_w : IsOccurrence (revUnfoldedDeBruijn (Fin σ) p) w (p - 1) := by
        rw [isOccurrence_iff]
        refine ⟨by omega, ?_⟩
        refine List.ext_getElem (by rw [subword_length (by omega)]) fun j hj1 hj2 ↦ ?_
        rw [subword_getElem (by omega) (by omega), hfirst_zeros j (by omega), hw_zeros j hj2]
      have hmark0 : p - 1 ∈ equidistantMarks p (revUnfoldedDeBruijn (Fin σ) p).length := by
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ?_, by simp⟩
        exact Nat.div_pos (by omega) (by omega)
      exact ⟨p - 1, hocc_w, p - 1, hmark0, le_rfl, by omega⟩
    · -- `p ≤ pos < p * ib`: mark `q = p * (pos / p) + (p - 1)` is the last char of `L[pos / p]`,
      -- which is `≠ a0`, hence lies in the `w` suffix of `w*`!
      set m := pos / p with hm_def
      have hm1 : 1 ≤ m := Nat.div_pos (by omega) (by omega)
      have hm_lt_ib : m < ib :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hpos_lt_ib)
      set q := p * m + (p - 1)
      have hq_ge : pos ≤ q := by
        have hdiv := Nat.div_add_mod pos p
        rw [← hm_def] at hdiv
        have hmod := Nat.mod_lt pos (by omega : 0 < p)
        omega
      have hq_lt : q < pos + p := by
        have hdiv := Nat.mul_div_le pos p
        rw [← hm_def] at hdiv
        omega
      have hq_mark : q ∈ equidistantMarks p (revUnfoldedDeBruijn (Fin σ) p).length := by
        refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩
        have h1 : (m + 1) * p ≤ (revUnfoldedDeBruijn (Fin σ) p).length := by
          have h2 : (m + 1) * p = p * m + p := by rw [Nat.add_mul, one_mul, Nat.mul_comm]
          omega
        have h2 : m + 1 ≤ (revUnfoldedDeBruijn (Fin σ) p).length / p :=
          (Nat.le_div_iff_mul_le (by omega)).mpr h1
        omega
      have hTq_ne : (revUnfoldedDeBruijn (Fin σ) p)[q]'(by omega) ≠ a0 := by
        have hst := hstart_le_ib m hm1 (by omega)
        have hlen_m := hlen_lt_ib m hm1 hm_lt_ib
        have hblk := lyndonDeBruijn_block_getElem (α := Fin σ) (k := p) (i := m) (j := p - 1)
          (by omega) (by omega)
        have hidx : lyndonBlockStart (Fin σ) p m + (p - 1) = q - (p - 1) := by
          have hmul : p * (m - 1) + p = p * m := by
            conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.mul_add, mul_one]
          omega
        simp only [hidx] at hblk
        have hT_eq_S : (revUnfoldedDeBruijn (Fin σ) p)[q]'(by omega) =
            (lyndonDeBruijn (Fin σ) p)[q - (p - 1)]'(by omega) := by
          simp only [hT_eq]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
        rw [hT_eq_S, hblk]
        have hlyn_m := ((mem_lyndonWordsOfDiv (by omega)).mp
          (List.getElem_mem (show m < (lyndonWordsOfDiv (Fin σ) p).length by omega))).1
        have hne := lyndon_last_ne_zero hσ hlyn_m (by omega)
        simpa [hlen_m, a0] using hne
      have hq_in_w : pos + (p - w.length) ≤ q := by
        by_contra hlt
        have h1 := subword_getElem (T := revUnfoldedDeBruijn (Fin σ) p) (i := pos)
          (l := wStar.length) (j := q - pos) (by omega) hpos_le
        simp only [hpos_sub, show pos + (q - pos) = q by omega] at h1
        have h2 : wStar[q - pos]'(by omega) = a0 := by
          simp only [wStar]
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        exact hTq_ne (h1.symm.trans h2)
      have hocc_w : IsOccurrence (revUnfoldedDeBruijn (Fin σ) p) w (pos + (p - w.length)) := by
        rw [isOccurrence_iff]
        refine ⟨by omega, ?_⟩
        have h1 := subword_eq_subword_of_eq (T := revUnfoldedDeBruijn (Fin σ) p) (i := pos)
          (l := wStar.length) (a := p - w.length) (b := w.length) (by omega) hpos_le
        rw [hpos_sub] at h1
        have h2 : subword wStar (p - w.length) w.length = w := by
          have h := subword_append_right (T₁ := List.replicate (p - w.length) a0) (T₂ := w)
            (i := 0) (l := w.length)
          simp only [List.length_replicate, Nat.add_zero] at h
          exact h.trans (subword_zero_length w)
        rw [h2] at h1
        exact h1.symm
      exact ⟨pos + (p - w.length), hocc_w, q, hq_mark, hq_in_w, by omega⟩

variable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]

/-- **Theorem (`main.tex:856-876`)**, validity: for every prime `p` and every finite nonempty
linearly ordered alphabet `α`, marking every `p`-th position of `revUnfoldedDeBruijn α p`
(`dB'(p, Σ)`) yields a valid `p`-attractor. -/
theorem isKAttractor_revUnfoldedDeBruijn_prime {p : ℕ} (hp : Nat.Prime p) :
    IsKAttractor p (revUnfoldedDeBruijn α p)
      (equidistantMarks p (revUnfoldedDeBruijn α p).length) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  let σ := Fintype.card α
  have hσ_pos : 0 < σ := Fintype.card_pos
  let e1 : Fin σ ≃o (Finset.univ : Finset α) := Finset.univ.orderIsoOfFin Finset.card_univ
  let e : Fin σ ≃o α :=
    { toFun := fun i ↦ (e1 i).1
      invFun := fun a ↦ e1.symm ⟨a, Finset.mem_univ a⟩
      left_inv := fun i ↦ by simp
      right_inv := fun a ↦ by simp
      map_rel_iff' := fun {i j} ↦ e1.map_rel_iff }
  rw [← map_revUnfoldedDeBruijn e hp1, List.length_map, isKAttractor_map_iff e.injective]
  rcases eq_or_lt_of_le (show 1 ≤ σ by omega) with hσ1 | hσ2
  · -- `σ = 1`: `revUnfoldedDeBruijn (Fin 1) p` has length `p`, all letters are `0`, mark `{p - 1}`.
    have hlen : (revUnfoldedDeBruijn (Fin σ) p).length = p := by
      have h := length_revUnfoldedDeBruijn (α := Fin σ) (k := p) hp1
      have hpow : Fintype.card (Fin σ) ^ p = 1 := by rw [Fintype.card_fin, ← hσ1, one_pow]
      rw [hpow] at h
      omega
    have hmark : p - 1 ∈ equidistantMarks p (revUnfoldedDeBruijn (Fin σ) p).length := by
      rw [hlen]
      exact Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (by rw [Nat.div_self hp1]; omega), by simp⟩
    rw [isKAttractor_iff]
    refine ⟨fun q hq ↦ equidistantMarks_lt hp1 hq, fun w hw1 hwp _ ↦ ?_⟩
    have hocc : IsOccurrence (revUnfoldedDeBruijn (Fin σ) p) w (p - w.length) := by
      rw [isOccurrence_iff]
      refine ⟨by omega, ?_⟩
      refine List.ext_getElem (by rw [subword_length (by omega)]) fun t ht1 ht2 ↦ ?_
      exact Fin.ext (by omega)
    exact ⟨p - w.length, hocc, p - 1, hmark, by omega, by omega⟩
  · exact isKAttractor_revUnfoldedDeBruijn_prime_fin (by omega) hp

/-- **Theorem (`main.tex:856-876`)**, optimality: for every prime `p` and every finite nonempty
linearly ordered alphabet `α`, `equidistantMarks p (revUnfoldedDeBruijn α p).length` is an
optimal `p`-attractor of `dB'(p, Σ)`, of exact cardinality `⌊(σ^p + (p - 1)) / p⌋`. -/
theorem minKAttractorSize_revUnfoldedDeBruijn_prime {p : ℕ} (hp : Nat.Prime p) :
    minKAttractorSize p (revUnfoldedDeBruijn α p) =
      (equidistantMarks p (revUnfoldedDeBruijn α p).length).card ∧
    (equidistantMarks p (revUnfoldedDeBruijn α p).length).card =
      (Fintype.card α ^ p + (p - 1)) / p := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hcard : (equidistantMarks p (revUnfoldedDeBruijn α p).length).card =
      (Fintype.card α ^ p + (p - 1)) / p := by
    rw [card_equidistantMarks hp1, length_revUnfoldedDeBruijn hp1]
  refine ⟨le_antisymm (minKAttractorSize_le (isKAttractor_revUnfoldedDeBruijn_prime hp)) ?_, hcard⟩
  rw [hcard]
  obtain ⟨Γ, hΓ, hΓ_card⟩ := exists_minKAttractor p (revUnfoldedDeBruijn α p)
  rw [← hΓ_card]
  refine div_le_card_of_isSharpKAttractor_all hp1 (fun w hw ↦ ?_) (hΓ.toSharp le_rfl)
  obtain ⟨i, _, hi⟩ := exists_isOccurrence_revUnfoldedDeBruijn (α := α) hp1 hw
  exact hi.isInfix

end PrimeDeBruijnAttractor

end

end Papers.arxiv_2407_15599
