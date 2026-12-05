module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Nobach, "Pseudo-random generators
   using linear feedback shift registers with output extraction", arXiv:2404.12011,
   https://arxiv.org/abs/2404.12011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.DDGTree.Biased
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2404_12011.LFSR

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Von Neumann, Three-Bit, and Four-Bit LFSR Extractors (`arXiv:2404.12011`, §§3, 5, 7, 8)

This module proves the exact periodicity, alternation, output-count, zero/one balance, and
efficiency theorems for:

* the von Neumann extractor driven by a standard LFSR (`sLFSR-vNe`, Section 3,
  `sec:vonNeumann_generator`, Table 1), including the bit-recycling alternation theorem and the
  bridge to `Cslib.Probability.DDGTree.vonNeumann`;
* the three-bit extractor driven by an extended LFSR (`eLFSR-3be`, Section 5,
  `sec:threebit_generator`, Table 2); and
* the balanced four-bit extractor (`sLFSR-4be` / `eLFSR-4be`, Section 8, `main.tex:762–765`).

## Main results

* `sum_stride_sLFSR_eq`, `sum_stride_eLFSR_eq`: master stride-`d` block-counting identities for
  maximal-length `sLFSR` and `eLFSR` primary streams.
* `vonNeumann_biased_coin_unbiased`, `vonNeumann_fair_coin_expectedFlips`: direct recalls of
  `Cslib.Probability.DDGTree.vonNeumann_generatesWith_coin` and `expectedFlipsWith_coin_vonNeumann`.
* `vonNeumannSliding_alternates`: bit-recycling (step-1) von Neumann extraction always outputs
  strictly alternating `0` and `1` bits on any input stream (`main.tex:215–216`, `440–447`).
* `sLFSR_vonNeumann_counts`, `sLFSR_vonNeumann_efficiency`, `tendsto_vonNeumann_efficiency`:
  exact counts (`2^(n-1)` valid bits, `2^(n-2)` zeros, `2^(n-2)` ones) and efficiency
  `2^(n-2) / (2^n - 1) → 1/4` for `sLFSR-vNe` (`n ≥ 2`).
* `threeBitStep_table_counts`, `eLFSR_threeBit_counts`, `eLFSR_threeBit_efficiency`:
  Table 2 properties, exact counts (`5 * 2^(n-2)` valid bits, `5 * 2^(n-3)` zeros, `5 * 2^(n-3)`
  ones), and exact efficiency `5/12` for `eLFSR-3be` (`n ≥ 3`).
* `fourBitStep_table_counts`, `sLFSR_fourBit_counts`, `sLFSR_fourBit_efficiency`,
  `tendsto_fourBit_efficiency`, `eLFSR_fourBit_efficiency`: exact balance and `17/32` efficiency
  for the four-bit extractor (`n ≥ 4`, `main.tex:762–763`).
-/

public section

namespace Papers.arxiv_2404_12011

open Cslib Filter Topology

/-! ### Reusable stride-`d` counting and asymptotic efficiency lemmas -/

/-- Multiplication by `d` modulo `T` defines a bijection on `Fin T` whenever `Nat.Coprime T d`. -/
noncomputable def strideEquiv {T d : ℕ} (hT : 0 < T) (hcop : Nat.Coprime T d) : Fin T ≃ Fin T :=
  Equiv.ofBijective
    (fun j : Fin T ↦ ⟨(d * j.val) % T, Nat.mod_lt _ hT⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b hab ↦ by
          have hmod : d * a.val ≡ d * b.val [MOD T] := congrArg Fin.val hab
          have hcancel : a.val ≡ b.val [MOD T] :=
            Nat.ModEq.cancel_left_of_coprime hcop hmod
          rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hcancel
          exact Fin.ext hcancel,
        rfl⟩)

/-- Adding any shift `r` to a `T`-periodic sequence depends only on the base index modulo `T`. -/
theorem periodic_mod_add {α : Type*} {a : ℕ → α} {T : ℕ} (ha : Function.Periodic a T)
    (m r : ℕ) : a (m % T + r) = a (m + r) := by
  have hmul : ∀ q x, a (x + T * q) = a x := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      rw [Nat.mul_succ, ← add_assoc, ha, ih]
  have hdiv : m + r = (m % T + r) + T * (m / T) := by
    have := Nat.div_add_mod m T
    omega
  rw [hdiv, hmul]

/-- Summing a block observable `f : BitString k → ℕ` along coprime stride `d` over one period
`Fin T` of a `T`-periodic stream equals summing `f w` weighted by the `k`-tuple counts. -/
theorem sum_stride_window_eq {a : ℕ → Bool} {T d k : ℕ} (hT : 0 < T) (ha : Function.Periodic a T)
    (hcop : Nat.Coprime T d) (f : BitString k → ℕ) :
    ∑ j : Fin T, f (fun r : Fin k ↦ a (d * j.val + r.val)) =
      ∑ w : BitString k,
        (Finset.univ.filter fun t : Fin T ↦ (fun r : Fin k ↦ a (t.val + r.val)) = w).card *
          f w := by
  let e := strideEquiv hT hcop
  have hstep1 :
      ∑ j : Fin T, f (fun r : Fin k ↦ a (d * j.val + r.val)) =
        ∑ t : Fin T, f (fun r : Fin k ↦ a (t.val + r.val)) := by
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    congr 1
    funext r
    exact (periodic_mod_add ha (d * j.val) r.val).symm
  rw [hstep1]
  have hfiber :
      ∑ t : Fin T, f (fun r : Fin k ↦ a (t.val + r.val)) =
        ∑ w : BitString k,
          ∑ _t ∈ Finset.univ.filter
            (fun t : Fin T ↦ (fun r : Fin k ↦ a (t.val + r.val)) = w), f w := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun t : Fin T ↦ fun r : Fin k ↦ a (t.val + r.val))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ht]
  rw [hfiber]
  refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_const, smul_eq_mul]

/-- Master stride-`d` counting identity for a maximal-length `sLFSR`: whenever `k ≤ n`,
`Nat.Coprime (2 ^ n - 1) d`, and `f 0 = 0`, the sum of `f` over one period is
`2 ^ (n - k) * ∑ w : BitString k, f w`. -/
theorem IsMaximalLFSR.sum_stride_sLFSR_eq {n d k : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hk : k ≤ n)
    (hcop : Nat.Coprime (2 ^ n - 1) d) {f : BitString k → ℕ} (hf0 : f 0 = 0) :
    ∑ j : Fin (2 ^ n - 1),
        f (fun r : Fin k ↦ sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1 (d * j.val + r.val)) =
      2 ^ (n - k) * ∑ w : BitString k, f w := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have hT : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')
  rw [sum_stride_window_eq hT (hmax.stream_periodic hs) hcop f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = 0
  · subst hw; simp [hf0]
  · rw [hmax.count_kTuple_ne_zero hs hk hw]

/-- Master stride-`d` counting identity for a maximal-length `eLFSR`: whenever `k ≤ n` and
`Nat.Coprime (2 ^ n) d`, the sum of any `f : BitString k → ℕ` over one period is
`2 ^ (n - k) * ∑ w : BitString k, f w`. -/
theorem IsMaximalLFSR.sum_stride_eLFSR_eq {n d k : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) (s : BitString n) (hk : k ≤ n) (hcop : Nat.Coprime (2 ^ n) d)
    (f : BitString k → ℕ) :
    ∑ j : Fin (2 ^ n),
        f (fun r : Fin k ↦ eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1 (d * j.val + r.val)) =
      2 ^ (n - k) * ∑ w : BitString k, f w := by
  have hT : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [sum_stride_window_eq hT (hmax.eLFSR_stream_periodic s) hcop f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hmax.eLFSR_count_kTuple s hk w]

/-- Length of `(List.range T).flatMap g` written as a finite sum over `Fin T`. -/
theorem list_range_flatMap_length {α : Type*} (T : ℕ) (g : ℕ → List α) :
    ((List.range T).flatMap g).length = ∑ j : Fin T, (g j.val).length := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Fin.sum_univ_castSucc]
    simp

/-- Count of an element `b` in `(List.range T).flatMap g` written as a sum over `Fin T`. -/
theorem list_range_flatMap_count {α : Type*} [BEq α] (T : ℕ) (g : ℕ → List α) (b : α) :
    ((List.range T).flatMap g).count b = ∑ j : Fin T, (g j.val).count b := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih, Fin.sum_univ_castSucc]
    simp

/-- `List.filterMap h` equals `List.flatMap (fun x ↦ (h x).toList)`. -/
theorem list_filterMap_eq_flatMap_toList {α β : Type*} (l : List α) (h : α → Option β) :
    l.filterMap h = l.flatMap (fun x ↦ (h x).toList) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hx : h x <;> simp [hx, ih]

/-- Asymptotic limit `c * 2^(n - k) / (2^n - 1) → c / 2^k` as `n → ∞`, unifying the large-`n`
efficiency limits of `sLFSR-vNe` (`1/4`), `sLFSR-Re` (`1/2`), and `sLFSR-4be` (`17/32`). -/
theorem tendsto_const_mul_two_pow_div_two_pow_sub_one (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ c * ((2 ^ (n - k) : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ))
      atTop (𝓝 (c / (2 ^ k : ℝ))) := by
  have hhalf : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdenom : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hhalf
  have hquot :
      Tendsto (fun n : ℕ ↦ (c / (2 ^ k : ℝ)) / (1 - (1 / 2 : ℝ) ^ n)) atTop
        (𝓝 ((c / (2 ^ k : ℝ)) / (1 - 0))) :=
    tendsto_const_nhds.div hdenom (by norm_num)
  rw [sub_zero, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
  have hnk : k ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := h2n_pos.ne'
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hsub_cast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpow_split : (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hnk]
  have hden_ne : (2 : ℝ) ^ n - 1 ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn1
      linarith
    linarith
  have hhalf_eq : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [one_div, inv_pow]
  rw [hsub_cast, Nat.cast_pow, Nat.cast_ofNat, hhalf_eq]
  have h1m : 1 - ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
    field_simp [h2n_ne]
  rw [h1m]
  field_simp [h2k_ne, h2n_ne, hden_ne]
  rw [mul_assoc, mul_comm ((2 : ℝ) ^ k), hpow_split]

/-! ### Section 3: Von Neumann extractor (`sec:vonNeumann_generator`, Table 1) -/

/-- Exact verification of all four rows of Table 1 (`tab:vonNeumann_generator`). -/
theorem vonNeumannStep_table :
    vonNeumannStep false false = none ∧
      vonNeumannStep false true = some true ∧
      vonNeumannStep true false = some false ∧
      vonNeumannStep true true = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Von Neumann unbiasedness on any biased coin `0 < ρ < 1` (`main.tex:53–56`, citing von Neumann
1951): direct recall of `Cslib.Probability.DDGTree.vonNeumann_generatesWith_coin` and
`expectedFlipsWith_coin_vonNeumann`. On a fair coin (`ρ = 1/2`), the expected number of input bits
per output bit is `4` (efficiency `1/4`). -/
theorem vonNeumann_biased_coin_unbiased {ρ : Set.Icc (0 : ℝ) 1} (hρ0 : 0 < (ρ : ℝ))
    (hρ1 : (ρ : ℝ) < 1) :
    Cslib.Probability.DDGTree.vonNeumann.GeneratesWith (Cslib.Probability.PMF.coin ρ)
        (Cslib.Probability.PMF.uniformOfFintype Bool) ∧
      Cslib.Probability.DDGTree.vonNeumann.expectedFlipsWith (Cslib.Probability.PMF.coin ρ) =
        ENNReal.ofReal ((ρ : ℝ) * (1 - ρ))⁻¹ :=
  ⟨Cslib.Probability.DDGTree.vonNeumann_generatesWith_coin hρ0 hρ1,
    Cslib.Probability.DDGTree.expectedFlipsWith_coin_vonNeumann hρ0 hρ1⟩

private theorem vonNeumannSliding_invariant (a : ℕ → Bool) (N : ℕ) :
    (∀ (i : ℕ) (hi : i + 1 < (vonNeumannSlidingValidList a N).length),
        (vonNeumannSlidingValidList a N)[i]'(Nat.lt_of_succ_lt hi) ≠
          (vonNeumannSlidingValidList a N)[i + 1]'hi) ∧
      ∀ (hne : vonNeumannSlidingValidList a N ≠ []),
        (vonNeumannSlidingValidList a N).getLast hne = a N := by
  induction N with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i hi; simp [vonNeumannSlidingValidList_eq] at hi
    · intro hne; exact absurd rfl hne
  | succ N ih =>
    rcases ih with ⟨hchain, hlast⟩
    have hstep :
        vonNeumannSlidingValidList a (N + 1) =
          vonNeumannSlidingValidList a N ++ (vonNeumannStep (a N) (a (N + 1))).toList := by
      simp only [vonNeumannSlidingValidList_eq, List.range_succ, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, vonNeumannSliding_eq]
      cases vonNeumannStep (a N) (a (N + 1)) <;> simp
    rw [hstep]
    set L := vonNeumannSlidingValidList a N
    cases haN : a N <;> cases haS : a (N + 1)
    · -- `(false, false) ↦ none`
      simp only [vonNeumannStep_false_false, Option.toList_none, List.append_nil]
      exact ⟨hchain, fun hne ↦ (hlast hne).trans haN⟩
    · -- `(false, true) ↦ some true`
      simp only [vonNeumannStep_false_true, Option.toList_some]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
          exact hchain i hlt
        · have hi_eq : i + 1 = L.length := by omega
          have hLne : L ≠ [] := by
            intro hnil; simp [hnil] at hi_eq
          have hget_last : L[i]'(by omega) = L.getLast hLne := by
            rw [List.getLast_eq_getElem]
            congr 1; omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            hget_last, hlast hLne, haN]
          simp [hi_eq]
      · intro _
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
    · -- `(true, false) ↦ some false`
      simp only [vonNeumannStep_true_false, Option.toList_some]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
          exact hchain i hlt
        · have hi_eq : i + 1 = L.length := by omega
          have hLne : L ≠ [] := by
            intro hnil; simp [hnil] at hi_eq
          have hget_last : L[i]'(by omega) = L.getLast hLne := by
            rw [List.getLast_eq_getElem]
            congr 1; omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            hget_last, hlast hLne, haN]
          simp [hi_eq]
      · intro _
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
    · -- `(true, true) ↦ none`
      simp only [vonNeumannStep_true_true, Option.toList_none, List.append_nil]
      exact ⟨hchain, fun hne ↦ (hlast hne).trans haN⟩

/-- **Bit-recycling von Neumann alternation** (`main.tex:215–216`, `440–447`): if the von Neumann
extractor recycles one input bit by shifting only once per step, then for *every* input bit stream
`a` and every prefix length `N`, consecutive valid output bits strictly alternate between `0` and
`1`. -/
theorem vonNeumannSliding_alternates (a : ℕ → Bool) (N : ℕ) (i : ℕ)
    (hi : i + 1 < (vonNeumannSlidingValidList a N).length) :
    (vonNeumannSlidingValidList a N)[i]'(Nat.lt_of_succ_lt hi) ≠
      (vonNeumannSlidingValidList a N)[i + 1]'hi :=
  (vonNeumannSliding_invariant a N).1 i hi

/-- The three-state output stream of `sLFSR-vNe` is `(2 ^ n - 1)`-periodic (one full output period
spans two full periods of the primary `sLFSR` stream, `main.tex:217–219`). -/
theorem IsMaximalLFSR.sLFSR_vonNeumann_periodic {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) :
    Function.Periodic (vonNeumannOutput (sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1))
      (2 ^ n - 1) := by
  have hper := hmax.stream_periodic hs
  intro j
  simp only [vonNeumannOutput_eq]
  have h1 : 2 * (j + (2 ^ n - 1)) = 2 * j + (2 ^ n - 1) + (2 ^ n - 1) := by omega
  have h2 : 2 * (j + (2 ^ n - 1)) + 1 = (2 * j + 1) + (2 ^ n - 1) + (2 ^ n - 1) := by omega
  rw [h2, h1, hper, hper, hper, hper]

/-- Exact counts and zero/one balance of `sLFSR-vNe` over one full output period (`2 ^ n - 1`
three-state symbols, `2 * (2 ^ n - 1)` input bits) for any maximal-length `n`-bit `sLFSR` with
`n ≥ 2` (`main.tex:542–565`, Table 5). -/
theorem IsMaximalLFSR.sLFSR_vonNeumann_counts {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hn2 : 2 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    let out := vonNeumannValidList a (2 ^ n - 1)
    out.length = 2 ^ (n - 1) ∧ out.count false = 2 ^ (n - 2) ∧ out.count true = 2 ^ (n - 2) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have hcop : Nat.Coprime (2 ^ n - 1) 2 := coprime_two_pow_sub_one_two hn
  set a := sLFSRStream taps s hn
  have hflat : vonNeumannValidList a (2 ^ n - 1) =
      (List.range (2 ^ n - 1)).flatMap (fun j ↦ (vonNeumannOutput a j).toList) :=
    list_filterMap_eq_flatMap_toList _ _
  have hlen : (vonNeumannValidList a (2 ^ n - 1)).length = 2 ^ (n - 1) := by
    rw [hflat, list_range_flatMap_length]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn2 hcop
      (f := fun w : BitString 2 ↦ (vonNeumannStep (w 0) (w 1)).toList.length) rfl
    have htable : ∑ w : BitString 2, (vonNeumannStep (w 0) (w 1)).toList.length = 2 := by decide
    have hpow : 2 ^ (n - 2) * 2 = 2 ^ (n - 1) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    simpa [vonNeumannOutput_eq, htable, hpow] using hsum
  have hzeros : (vonNeumannValidList a (2 ^ n - 1)).count false = 2 ^ (n - 2) := by
    rw [hflat, list_range_flatMap_count]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn2 hcop
      (f := fun w : BitString 2 ↦ (vonNeumannStep (w 0) (w 1)).toList.count false) rfl
    have htable : ∑ w : BitString 2, (vonNeumannStep (w 0) (w 1)).toList.count false = 1 := by
      decide
    simpa [vonNeumannOutput_eq, htable] using hsum
  have hones : (vonNeumannValidList a (2 ^ n - 1)).count true = 2 ^ (n - 2) := by
    rw [hflat, list_range_flatMap_count]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn2 hcop
      (f := fun w : BitString 2 ↦ (vonNeumannStep (w 0) (w 1)).toList.count true) rfl
    have htable : ∑ w : BitString 2, (vonNeumannStep (w 0) (w 1)).toList.count true = 1 := by
      decide
    simpa [vonNeumannOutput_eq, htable] using hsum
  exact ⟨hlen, hzeros, hones⟩

/-- Exact efficiency of `sLFSR-vNe` (valid output bits per primary input bit) for `n ≥ 2`:
`2 ^ (n - 2) / (2 ^ n - 1)` (yielding `16384 / 65535` at `n = 16`, Table 5). -/
theorem IsMaximalLFSR.sLFSR_vonNeumann_efficiency {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hn2 : 2 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    ((vonNeumannValidList a (2 ^ n - 1)).length : ℝ) / ((2 * (2 ^ n - 1) : ℕ) : ℝ) =
      ((2 ^ (n - 2) : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) := by
  have hlen := (hmax.sLFSR_vonNeumann_counts hs hn2).1
  dsimp only at hlen ⊢
  rw [hlen]
  have hpow : (2 ^ (n - 1) : ℕ) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  rw [hpow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- As the register length `n → ∞`, the efficiency of `sLFSR-vNe` converges to `1 / 4`
(`main.tex:69–71`, `544–545`). -/
theorem tendsto_vonNeumann_efficiency :
    Tendsto (fun n : ℕ ↦ ((2 ^ (n - 2) : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ)) atTop (𝓝 (1 / 4)) := by
  have h := tendsto_const_mul_two_pow_div_two_pow_sub_one 1 2
  have hval : (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  simpa only [one_mul, hval] using h

/-- Waiting-time lower bound for `sLFSR-vNe` (`main.tex:728`): reading `k` discarded pairs followed
by a valid pair always consumes `2 * (k + 1) ≥ 2` primary input bits (an even number `≥ 2`). -/
theorem vonNeumann_input_bits_even_ge_two (k : ℕ) :
    2 ≤ 2 * (k + 1) ∧ Even (2 * (k + 1)) :=
  ⟨by omega, ⟨k + 1, by omega⟩⟩

/-! ### Section 5: Three-bit extractor (`sec:threebit_generator`, Table 2) -/

/-- Table 2 properties (`main.tex:386–388`, `728–729`): among the 8 three-bit input combinations,
exactly 2 emit 0 valid bits, 2 emit 1 valid bit, and 4 emit 2 valid bits (covering all 4 two-bit
pairs); total valid bits = `10` (5 zeros and 5 ones) out of `24` input bits (`5/12`). -/
theorem threeBitStep_table_counts :
    (Finset.univ.filter fun w : BitString 3 ↦
        (threeBitStepBits (w 0) (w 1) (w 2)).length = 0).card = 2 ∧
      (Finset.univ.filter fun w : BitString 3 ↦
          (threeBitStepBits (w 0) (w 1) (w 2)).length = 1).card = 2 ∧
      (Finset.univ.filter fun w : BitString 3 ↦
          (threeBitStepBits (w 0) (w 1) (w 2)).length = 2).card = 4 ∧
      (∑ w : BitString 3, (threeBitStepBits (w 0) (w 1) (w 2)).length) = 10 ∧
      (∑ w : BitString 3, (threeBitStepBits (w 0) (w 1) (w 2)).count false) = 5 ∧
      (∑ w : BitString 3, (threeBitStepBits (w 0) (w 1) (w 2)).count true) = 5 := by
  decide

/-- The four 2-bit-producing rows of Table 2 biject onto all four 2-bit combinations
(`main.tex:387`). -/
theorem threeBitStep_twoBit_covers_all :
    ∀ b0 b1 : Bool, ∃ x y z : Bool, threeBitStepBits x y z = [b0, b1] := by
  intro b0 b1
  cases b0 <;> cases b1
  · exact ⟨true, true, false, rfl⟩
  · exact ⟨false, true, true, rfl⟩
  · exact ⟨true, false, false, rfl⟩
  · exact ⟨false, true, false, rfl⟩

/-- The three-state output pair stream of `eLFSR-3be` is `(2 ^ n)`-periodic (spanning `3` full
periods of the `eLFSR` and `2 ^ (n + 1)` three-state output slots, `main.tex:394–396`). -/
theorem IsMaximalLFSR.eLFSR_threeBit_periodic {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) (s : BitString n) :
    Function.Periodic (threeBitOutput (eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1))
      (2 ^ n) := by
  have hper := hmax.eLFSR_stream_periodic s
  intro j
  simp only [threeBitOutput_eq]
  have h0 : 3 * (j + 2 ^ n) = 3 * j + 2 ^ n + 2 ^ n + 2 ^ n := by omega
  have h1 : 3 * (j + 2 ^ n) + 1 = (3 * j + 1) + 2 ^ n + 2 ^ n + 2 ^ n := by omega
  have h2 : 3 * (j + 2 ^ n) + 2 = (3 * j + 2) + 2 ^ n + 2 ^ n + 2 ^ n := by omega
  rw [h2, h1, h0, hper, hper, hper, hper, hper, hper, hper, hper, hper]

/-- Exact counts and zero/one balance of `eLFSR-3be` over one full output period (`2 ^ n` triples,
`2 ^ (n + 1)` three-state slots, `3 * 2 ^ n` input bits) for any maximal-length `n`-bit `eLFSR`
with `n ≥ 3` (`main.tex:542–565`, Table 5). -/
theorem IsMaximalLFSR.eLFSR_threeBit_counts {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) (s : BitString n) (hn3 : 3 ≤ n) :
    let a := eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    let out := threeBitValidList a (2 ^ n)
    out.length = 5 * 2 ^ (n - 2) ∧
      out.count false = 5 * 2 ^ (n - 3) ∧
      out.count true = 5 * 2 ^ (n - 3) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have hcop : Nat.Coprime (2 ^ n) 3 := coprime_two_pow_three n
  set a := eLFSRStream taps s hn
  have hlen : (threeBitValidList a (2 ^ n)).length = 5 * 2 ^ (n - 2) := by
    rw [threeBitValidList_eq, list_range_flatMap_length]
    have hsum := hmax.sum_stride_eLFSR_eq s hn3 hcop
      (fun w : BitString 3 ↦ (threeBitStepBits (w 0) (w 1) (w 2)).length)
    have htab := threeBitStep_table_counts.2.2.2.1
    have hmul : 2 ^ (n - 3) * 10 = 5 * 2 ^ (n - 2) := by
      have hpow : 2 ^ (n - 2) = 2 ^ (n - 3) * 2 := by
        rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
      rw [hpow]; ring
    simpa [htab, hmul] using hsum
  have hzeros : (threeBitValidList a (2 ^ n)).count false = 5 * 2 ^ (n - 3) := by
    rw [threeBitValidList_eq, list_range_flatMap_count]
    have hsum := hmax.sum_stride_eLFSR_eq s hn3 hcop
      (fun w : BitString 3 ↦ (threeBitStepBits (w 0) (w 1) (w 2)).count false)
    have htab := threeBitStep_table_counts.2.2.2.2.1
    simpa [htab, Nat.mul_comm] using hsum
  have hones : (threeBitValidList a (2 ^ n)).count true = 5 * 2 ^ (n - 3) := by
    rw [threeBitValidList_eq, list_range_flatMap_count]
    have hsum := hmax.sum_stride_eLFSR_eq s hn3 hcop
      (fun w : BitString 3 ↦ (threeBitStepBits (w 0) (w 1) (w 2)).count true)
    have htab := threeBitStep_table_counts.2.2.2.2.2
    simpa [htab, Nat.mul_comm] using hsum
  exact ⟨hlen, hzeros, hones⟩

/-- Exact efficiency of `eLFSR-3be` is `5 / 12` for *every* register length `n ≥ 3`
(`main.tex:83–84`, `545`, Table 5). -/
theorem IsMaximalLFSR.eLFSR_threeBit_efficiency {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) (s : BitString n) (hn3 : 3 ≤ n) :
    let a := eLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    ((threeBitValidList a (2 ^ n)).length : ℝ) / ((3 * 2 ^ n : ℕ) : ℝ) = 5 / 12 := by
  have hlen := (hmax.eLFSR_threeBit_counts s hn3).1
  dsimp only at hlen ⊢
  rw [hlen]
  have hpow : (2 ^ n : ℕ) = 4 * 2 ^ (n - 2) := by
    have : 2 ^ n = 2 ^ 2 * 2 ^ (n - 2) := by rw [← pow_add, show 2 + (n - 2) = n by omega]
    simpa using this
  rw [hpow]
  push_cast
  have hne : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  field_simp [hne]
  ring

/-! ### Section 8: Balanced four-bit extractor (`main.tex:762–765`) -/

/-- Table-level counts of `fourBitStep`: `34` valid output bits (`17` zeros and `17` ones) across
the `16` four-bit inputs (`64` input bits), giving exact efficiency `34 / 64 = 17 / 32`. -/
theorem fourBitStep_table_counts :
    (∑ w : BitString 4, (fourBitStep (w 0) (w 1) (w 2) (w 3)).length) = 34 ∧
      (∑ w : BitString 4, (fourBitStep (w 0) (w 1) (w 2) (w 3)).count false) = 17 ∧
      (∑ w : BitString 4, (fourBitStep (w 0) (w 1) (w 2) (w 3)).count true) = 17 := by
  decide

/-- Exact counts and balance of `sLFSR-4be` over one period (`2 ^ n - 1` blocks, `4 * (2 ^ n - 1)`
input bits) for any maximal-length `n`-bit `sLFSR` with `n ≥ 4` (`main.tex:762–763`). -/
theorem IsMaximalLFSR.sLFSR_fourBit_counts {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hn4 : 4 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    let out := fourBitValidList a (2 ^ n - 1)
    out.length = 17 * 2 ^ (n - 3) ∧
      out.count false = 17 * 2 ^ (n - 4) ∧
      out.count true = 17 * 2 ^ (n - 4) := by
  have hn : 0 < n := (isMaximalLFSR_iff.mp hmax).1
  have hcop : Nat.Coprime (2 ^ n - 1) 4 := coprime_two_pow_sub_one_four hn
  set a := sLFSRStream taps s hn
  have hlen : (fourBitValidList a (2 ^ n - 1)).length = 17 * 2 ^ (n - 3) := by
    rw [fourBitValidList_eq, list_range_flatMap_length]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn4 hcop
      (f := fun w : BitString 4 ↦ (fourBitStep (w 0) (w 1) (w 2) (w 3)).length) rfl
    have htab := fourBitStep_table_counts.1
    have hmul : 2 ^ (n - 4) * 34 = 17 * 2 ^ (n - 3) := by
      have hpow : 2 ^ (n - 3) = 2 ^ (n - 4) * 2 := by
        rw [← pow_succ, show n - 4 + 1 = n - 3 by omega]
      rw [hpow]; ring
    simpa [htab, hmul] using hsum
  have hzeros : (fourBitValidList a (2 ^ n - 1)).count false = 17 * 2 ^ (n - 4) := by
    rw [fourBitValidList_eq, list_range_flatMap_count]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn4 hcop
      (f := fun w : BitString 4 ↦ (fourBitStep (w 0) (w 1) (w 2) (w 3)).count false) rfl
    have htab := fourBitStep_table_counts.2.1
    simpa [htab, Nat.mul_comm] using hsum
  have hones : (fourBitValidList a (2 ^ n - 1)).count true = 17 * 2 ^ (n - 4) := by
    rw [fourBitValidList_eq, list_range_flatMap_count]
    have hsum := hmax.sum_stride_sLFSR_eq hs hn4 hcop
      (f := fun w : BitString 4 ↦ (fourBitStep (w 0) (w 1) (w 2) (w 3)).count true) rfl
    have htab := fourBitStep_table_counts.2.2
    simpa [htab, Nat.mul_comm] using hsum
  exact ⟨hlen, hzeros, hones⟩

/-- Exact efficiency of `sLFSR-4be` for `n ≥ 5`: `17 * 2^(n - 5) / (2^n - 1)`, which converges to
`17 / 32` as `n → ∞` (`main.tex:762–763`). -/
theorem IsMaximalLFSR.sLFSR_fourBit_efficiency {n : ℕ} {taps : BitString n}
    (hmax : IsMaximalLFSR taps) {s : BitString n} (hs : s ≠ 0) (hn5 : 5 ≤ n) :
    let a := sLFSRStream taps s (isMaximalLFSR_iff.mp hmax).1
    ((fourBitValidList a (2 ^ n - 1)).length : ℝ) / ((4 * (2 ^ n - 1) : ℕ) : ℝ) =
      17 * ((2 ^ (n - 5) : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ) := by
  have hlen := (hmax.sLFSR_fourBit_counts hs (by omega)).1
  dsimp only at hlen ⊢
  rw [hlen]
  have hpow : (2 ^ (n - 3) : ℕ) = 4 * 2 ^ (n - 5) := by
    have : 2 ^ (n - 3) = 2 ^ 2 * 2 ^ (n - 5) := by rw [← pow_add, show 2 + (n - 5) = n - 3 by omega]
    simpa using this
  rw [hpow]
  push_cast
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  field_simp [h4]

/-- As `n → ∞`, the efficiency of `sLFSR-4be` converges to `17 / 32` (`main.tex:762–763`). -/
theorem tendsto_fourBit_efficiency :
    Tendsto (fun n : ℕ ↦ 17 * ((2 ^ (n - 5) : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ))
      atTop (𝓝 (17 / 32)) := by
  have h := tendsto_const_mul_two_pow_div_two_pow_sub_one 17 5
  have hval : (17 : ℝ) / (2 : ℝ) ^ 5 = 17 / 32 := by norm_num
  simpa only [hval] using h

end Papers.arxiv_2404_12011
