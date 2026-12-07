module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Int.Basic
public import Papers.arxiv_2411_03451.WeightedChain

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Weighted Code and CSP Sparsification Theorems (§5 & Theorem 1.3)

Formalization of the main weighted code and CSP sparsification bounds (`thm:wspr-code` / Theorem
5.4, `thm:wspr-code-intro` / Theorem 1.3, `thm:wspr-csp` / Theorem 5.5, `cor:wspr-improved` /
Corollary 5.19, and `claim:NRD-CL-bound` / Claim 5.16) from §5 of `arXiv:2411.03451v2`
(*Redundancy Is All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan
Guruswami), proved under standard Lean axioms.

## Source note (`arXiv:2411.03451v2`, §5.3, Remark 5.17, lines 1404–1480)

In `v1`, the proof of `thm:wspr-code` omitted the non-negative contribution of `i ∈ supp(c)` with
`t(i) ≤ t - 2`; `v2` explicitly tracks this tail error in Remark 5.17. Setting `w̃_k` zero outside
`supp((C_k ∪ C_{k+1})|_{I_k})` via `exists_wspr_zero_outside_of_ratio` with parameter `ε / 4`
(for `ε > 4 / m`) bounds each retained weight by `(1 + ε / 4) m · m^{3 t(i) + 3}` and bounds the
`t(i) ≤ t - 2` tail by `(1 + ε / 4) / m · m^{3t} ≤ (5 / 16) ε · ⟨w, c⟩`, closing `thm:wspr-code`
cleanly at `4_000_000_000 * CL(C) * log_2^7(4m) / ε^2`.

## Main declarations

- `wsprCode_bounds` (§5 & §1, `thm:wspr-code` / Theorem 5.4, `thm:wspr-code-intro` / Theorem 1.3):
  `CL(C) ≤ wSPR(C, ε) ≤ 4_000_000_000 * CL(C) * log_2^7(4m) / ε^2`.
- `wsprCodeFixed_le_of_nonneg`: extends the `4_000_000_000 * CL(C) * log_2^7(4m) / ε^2` upper bound
  to arbitrary non-negative weight functions `w₀ : ι → ℝ_{≥ 0}`.
- `wsprCodeFixed_le_log_ratio` (§5.3, `cor:wspr-improved` / Corollary 5.19):
  `wSPRFixed(C, w₀, ε) ≤ 4_000_000_000 * NRD(C) * log_2(4 m w_max / w_min) * log_2^6(4m) / ε^2`.
- `wsprCSP_bounds` (§5, `thm:wspr-csp` / Theorem 5.5):
  `CL(Rᶜ, n) - 1 ≤ wSPR(R, n, ε) ≤ 4_000_000_000 * CL(Rᶜ, n) * (r log_2(4n))^7 / ε^2`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset
open scoped BigOperators

section MainWeightedSparsifier

private lemma two_le_logb_four_mul_w {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ≤ Real.logb 2 (4 * (m : ℝ)) := by
  have hm_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h4 : (2 : ℝ) = Real.logb 2 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; simp
  conv_lhs => rw [h4]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)

private def hasBucketType {ι : Type*} [Fintype ι] (t : ι → ℤ) (k : ℤ) (c : ι → Bool) : Prop :=
  (codewordSupp c).Nonempty ∧ (∃ i ∈ codewordSupp c, t i = k) ∧ ∀ i ∈ codewordSupp c, t i ≤ k

private noncomputable def codeBucket {ι : Type*} [Fintype ι] (C : Finset (ι → Bool))
    (t : ι → ℤ) (k : ℤ) : Finset (ι → Bool) := by
  classical exact C.filter (hasBucketType t k)

private lemma mem_codeBucket {ι : Type*} [Fintype ι] {C : Finset (ι → Bool)}
    {t : ι → ℤ} {k : ℤ} {c : ι → Bool} :
    c ∈ codeBucket C t k ↔ c ∈ C ∧ hasBucketType t k c := by
  classical simp [codeBucket]

private lemma exists_hasBucketType_of_ne_zero {ι : Type*} [Fintype ι] (t : ι → ℤ)
    {c : ι → Bool} (hne : c ≠ fun _ ↦ false) :
    ∃ k : ℤ, hasBucketType t k c := by
  have hne_supp : (codewordSupp c).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    exact hne (funext fun i ↦ by
      cases hci : c i
      · rfl
      · exact absurd (hem ▸ mem_codewordSupp.mpr hci) (notMem_empty _))
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (codewordSupp c) t hne_supp
  exact ⟨t i₀, hne_supp, ⟨i₀, hi₀, rfl⟩, hmax⟩

private noncomputable def bucketIndex {ι : Type*} (m : ℕ) (w₀ : ι → ℝ) (i : ι) : ℤ :=
  Int.floor (Real.log (w₀ i) / (3 * Real.log (m : ℝ)))

private lemma zpow_bucketIndex_bounds {ι : Type*} {m : ℕ} (hm : 2 ≤ m) {w₀ : ι → ℝ}
    (hw₀ : ∀ i, 0 < w₀ i) (i : ι) :
    (m : ℝ) ^ (3 * bucketIndex m w₀ i) ≤ w₀ i ∧ w₀ i < (m : ℝ) ^ (3 * bucketIndex m w₀ i + 3) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have h3_pos : 0 < 3 * Real.log (m : ℝ) := by positivity
  have hlo : (bucketIndex m w₀ i : ℝ) ≤ Real.log (w₀ i) / (3 * Real.log (m : ℝ)) :=
    Int.floor_le _
  have hhi : Real.log (w₀ i) / (3 * Real.log (m : ℝ)) < (bucketIndex m w₀ i : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hmul_lo : ((3 * bucketIndex m w₀ i : ℤ) : ℝ) * Real.log (m : ℝ) ≤ Real.log (w₀ i) := by
    have h1 := (le_div_iff₀ h3_pos).mp hlo
    push_cast; linarith
  have hmul_hi : Real.log (w₀ i) < ((3 * bucketIndex m w₀ i + 3 : ℤ) : ℝ) * Real.log (m : ℝ) := by
    have h1 := (div_lt_iff₀ h3_pos).mp hhi
    push_cast; linarith
  have hpow : ∀ k : ℤ, Real.exp ((k : ℝ) * Real.log (m : ℝ)) = (m : ℝ) ^ k := fun k ↦ by
    rw [mul_comm, ← Real.rpow_def_of_pos hm_pos, Real.rpow_intCast]
  constructor
  · calc (m : ℝ) ^ (3 * bucketIndex m w₀ i)
        = Real.exp (((3 * bucketIndex m w₀ i : ℤ) : ℝ) * Real.log (m : ℝ)) := (hpow _).symm
      _ ≤ Real.exp (Real.log (w₀ i)) := Real.exp_le_exp.mpr hmul_lo
      _ = w₀ i := Real.exp_log (hw₀ i)
  · calc w₀ i = Real.exp (Real.log (w₀ i)) := (Real.exp_log (hw₀ i)).symm
      _ < Real.exp (((3 * bucketIndex m w₀ i + 3 : ℤ) : ℝ) * Real.log (m : ℝ)) :=
          Real.exp_lt_exp.mpr hmul_hi
      _ = (m : ℝ) ^ (3 * bucketIndex m w₀ i + 3) := hpow _

private lemma sum_nrdCode_anti_step_le_clCode {ι : Type*} [Fintype ι]
    (C : Finset (ι → Bool)) (t : ι → ℤ) (U : Finset ℤ)
    (hstep : ∀ k₁ ∈ U, ∀ k₂ ∈ U, k₂ < k₁ → k₂ + 1 < k₁) :
    ∑ k ∈ U, nrdCode (punctureCode (Finset.univ.filter fun i ↦ t i = k)
        (codeBucket C t k ∪ codeBucket C t (k + 1))) ≤ clCode C := by
  classical
  let Ik : ℤ → Finset ι := fun k ↦ Finset.univ.filter fun i ↦ t i = k
  let Dk : (k : ℤ) → Finset (↥(Ik k) → Bool) := fun k ↦
    punctureCode (Ik k) (codeBucket C t k ∪ codeBucket C t (k + 1))
  have hex_pairs : ∀ k : ℤ, ∃ pairs : List (ι × (ι → Bool)),
      pairs.length = nrdCode (Dk k) ∧
      (pairs.map Prod.fst).Nodup ∧
      (∀ p ∈ pairs, p.1 ∈ Ik k ∧ p.2 ∈ C ∧
        (hasBucketType t k p.2 ∨ hasBucketType t (k + 1) p.2) ∧ p.2 p.1 = true) ∧
      (pairs.Pairwise fun p₁ p₂ ↦ p₂.2 p₁.1 = false) := fun k ↦ by
    obtain ⟨J, hJnr, hJcard⟩ := exists_isNonRedundantCode_card_eq_nrdCode (Dk k)
    let Jlist := J.toList
    have hex_cw : ∀ x ∈ Jlist, ∃ c ∈ C,
        (hasBucketType t k c ∨ hasBucketType t (k + 1) c) ∧
        ∀ y ∈ J, (c y.1 = true ↔ y = x) := fun x hx ↦ by
      obtain ⟨c', hc', hci⟩ := hJnr x (mem_toList.mp hx)
      obtain ⟨c, hcU, rfl⟩ := mem_punctureCode.mp hc'
      have hC : c ∈ C := by
        rcases mem_union.mp hcU with h | h <;> exact (mem_codeBucket.mp h).1
      have hty' : hasBucketType t k c ∨ hasBucketType t (k + 1) c := by
        rcases mem_union.mp hcU with h | h
        · exact Or.inl (mem_codeBucket.mp h).2
        · exact Or.inr (mem_codeBucket.mp h).2
      exact ⟨c, hC, hty', fun y hy ↦ hci y hy⟩
    choose cw hcw_C hcw_ty hcw_sep using fun x : {x : ↥(Ik k) // x ∈ Jlist} ↦ hex_cw x.1 x.2
    let pairs := Jlist.attach.map fun x ↦ (x.1.1, cw x)
    refine ⟨pairs, ?_, ?_, ?_, ?_⟩
    · simp [pairs, Jlist, hJcard]
    · have hnd_J : Jlist.Nodup := nodup_toList J
      rw [List.map_map]
      have hinj : Function.Injective (fun x : {x : ↥(Ik k) // x ∈ Jlist} ↦ x.1.1) :=
        fun x y h ↦ Subtype.ext (Subtype.ext h)
      exact List.Nodup.map hinj (List.nodup_attach.mpr hnd_J)
    · intro p hp
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨x.1.2, hcw_C x, hcw_ty x, (hcw_sep x x.1 (mem_toList.mp x.2)).mpr rfl⟩
    · have hnd_att : Jlist.attach.Nodup := List.nodup_attach.mpr (nodup_toList J)
      exact List.Pairwise.map _ (fun x₁ x₂ hne ↦ by
        cases hval : cw x₂ x₁.1.1
        · exact hval
        · exact absurd (Subtype.ext ((hcw_sep x₂ x₁.1 (mem_toList.mp x₁.2)).mp hval)) hne) hnd_att
  choose kpairs hkp_len hkp_nd hkp_mem hkp_pw using hex_pairs
  let ks := U.sort (· ≥ ·)
  have hks_sorted : ks.Pairwise (fun k₁ k₂ ↦ k₂ < k₁) := by
    have hnd : ks.Nodup := sort_nodup _ _
    have hpa : ks.Pairwise (· ≥ ·) := pairwise_sort _ _
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpa i j hi hj hij)
        ((List.pairwise_iff_getElem.mp hnd i j hi hj hij).symm)
  have hks_mem : ∀ k ∈ ks, k ∈ U := fun k hk ↦ (mem_sort (r := (· ≥ ·))).mp hk
  have hbuild : ∀ (ks' : List ℤ), (∀ k ∈ ks', k ∈ U) → ks'.Pairwise (fun k₁ k₂ ↦ k₂ < k₁) →
      ∃ L : List (ι × (ι → Bool)),
        L.length = (ks'.map fun k ↦ nrdCode (Dk k)).sum ∧
        (L.map Prod.fst).Nodup ∧
        (∀ p ∈ L, ∃ k ∈ ks', p.1 ∈ Ik k ∧ p.2 ∈ C ∧
          (hasBucketType t k p.2 ∨ hasBucketType t (k + 1) p.2) ∧ p.2 p.1 = true) ∧
        L.Pairwise fun p₁ p₂ ↦ p₂.2 p₁.1 = false := by
    intro ks' hmem hp
    induction ks' with
    | nil => exact ⟨[], by simp, by simp, fun _ h ↦ by simp at h, by simp⟩
    | cons k ks' ih =>
      obtain ⟨L', hL_len, hL_nd, hL_mem, hL_pw⟩ := ih
        (fun x hx ↦ hmem x (List.mem_cons_of_mem k hx)) (List.pairwise_cons.mp hp).2
      refine ⟨kpairs k ++ L', ?_, ?_, ?_, ?_⟩
      · simp [hL_len, hkp_len k]
      · rw [List.map_append, List.nodup_append]
        refine ⟨hkp_nd k, hL_nd, fun x hx1 y hy hxy ↦ ?_⟩
        obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hy
        have hp₁I : p₁.1 ∈ Ik k := (hkp_mem k p₁ hp₁).1
        obtain ⟨k₂, hk₂, hp₂I, _⟩ := hL_mem p₂ hp₂
        have hk₂_lt : k₂ < k := (List.pairwise_cons.mp hp).1 k₂ hk₂
        have ht₁ : t p₁.1 = k := (mem_filter.mp hp₁I).2
        have ht₂ : t p₂.1 = k₂ := (mem_filter.mp hp₂I).2
        rw [hxy, ht₂] at ht₁
        omega
      · intro p hp_in
        rcases List.mem_append.mp hp_in with hp1 | hp2
        · have h := hkp_mem k p hp1
          exact ⟨k, List.mem_cons_self, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
        · obtain ⟨k₂, hk₂, h1, h2, h3, h4⟩ := hL_mem p hp2
          exact ⟨k₂, List.mem_cons_of_mem k hk₂, h1, h2, h3, h4⟩
      · rw [List.pairwise_append]
        refine ⟨hkp_pw k, hL_pw, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
        have hp₁I : p₁.1 ∈ Ik k := (hkp_mem k p₁ hp₁).1
        have ht₁ : t p₁.1 = k := (mem_filter.mp hp₁I).2
        obtain ⟨k₂, hk₂, _, _, hty₂, _⟩ := hL_mem p₂ hp₂
        have hk₂_lt : k₂ < k := (List.pairwise_cons.mp hp).1 k₂ hk₂
        have hk_gap : k₂ + 1 < k :=
          hstep k (hmem k List.mem_cons_self) k₂ (hmem k₂ (List.mem_cons_of_mem k hk₂)) hk₂_lt
        cases hval : p₂.2 p₁.1
        · rfl
        · have hp₁_supp : p₁.1 ∈ codewordSupp p₂.2 := mem_codewordSupp.mpr hval
          have ht_le : t p₁.1 ≤ k₂ + 1 := by
            rcases hty₂ with hty | hty
            · exact (hty.2.2 p₁.1 hp₁_supp).trans (by omega)
            · exact hty.2.2 p₁.1 hp₁_supp
          omega
  obtain ⟨L, hL_len, hL_nd, hL_mem, hL_pw⟩ := hbuild ks hks_mem hks_sorted
  let a : Fin L.length → ι := fun i ↦ L[i.1].1
  let c : Fin L.length → ι → Bool := fun i ↦ L[i.1].2
  have ha : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    have hget : (L.map Prod.fst)[i.1]'(by simp) = (L.map Prod.fst)[j.1]'(by simp) := by
      simpa [a] using hij
    have hp_ne := List.pairwise_iff_getElem.mp hL_nd
    rcases lt_trichotomy i.1 j.1 with hlt | hEq | hgt
    · exact hp_ne i.1 j.1 (by simp) (by simp) hlt hget
    · exact hne (Fin.ext hEq)
    · exact hp_ne j.1 i.1 (by simp) (by simp) hgt hget.symm
  have hchain := IsCodeChain.mk' ha
    (fun i ↦ (hL_mem L[i.1] (List.getElem_mem _)).choose_spec.2.2.1)
    (fun i ↦ (hL_mem L[i.1] (List.getElem_mem _)).choose_spec.2.2.2.2)
    (fun i j hij ↦ List.pairwise_iff_getElem.mp hL_pw i.1 j.1 i.2 j.2 hij)
  have hsum_eq : ∑ k ∈ U, nrdCode (Dk k) = (ks.map fun k ↦ nrdCode (Dk k)).sum := by
    change (U.1.map fun k ↦ nrdCode (Dk k)).sum = _
    rw [← U.sort_eq (· ≥ ·)]
    rfl
  exact hsum_eq ▸ hL_len ▸ hchain.le_clCode

private lemma exists_bucketed_wspr {ι : Type*} [Fintype ι]
    (C : Finset (ι → Bool)) {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 < w₀ i) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm_pos : 1 ≤ Fintype.card ι)
    (hm_eps : 4 / (Fintype.card ι : ℝ) < ε) :
    let m := Fintype.card ι
    let t := bucketIndex m w₀
    let T := Finset.univ.image t
    let D := fun k : ℤ ↦ punctureCode (Finset.univ.filter fun i ↦ t i = k)
      (codeBucket C t k ∪ codeBucket C t (k + 1))
    ∃ w : ι → ℝ, IsWeightedCodeSparsifier C w₀ ε w ∧
      (weightSuppCard w : ℝ) ≤
        2000000000 * (∑ k ∈ T, (nrdCode (D k) : ℝ)) *
          (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2 := by
  classical
  set m := Fintype.card ι
  let t := bucketIndex m w₀
  let T := Finset.univ.image t
  let Ik : ℤ → Finset ι := fun k ↦ Finset.univ.filter fun i ↦ t i = k
  let Ck : ℤ → Finset (ι → Bool) := fun k ↦ codeBucket C t k ∪ codeBucket C t (k + 1)
  let D : (k : ℤ) → Finset (↥(Ik k) → Bool) := fun k ↦ punctureCode (Ik k) (Ck k)
  have hm5 : 5 ≤ m := by
    by_contra hm4
    have hm_le4 : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
    have h4m : 1 ≤ 4 / (m : ℝ) := (one_le_div (Nat.cast_pos.mpr hm_pos)).mpr hm_le4
    linarith
  have hm2 : 2 ≤ m := by omega
  have hm_r_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_r_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hex_bucket : ∀ k ∈ T, ∃ wk : ↥(Ik k) → ℝ,
      IsWeightedCodeSparsifier (D k) (fun x ↦ w₀ x.1) (ε / 4) wk ∧
      (∀ x, x ∉ codeSupp (D k) → wk x = 0) ∧
      (∀ x, wk x ≤ (1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k + 3)) ∧
      (weightSuppCard wk : ℝ) ≤
        2000000000 * (nrdCode (D k) : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2 := by
    intro k hkT
    obtain ⟨i₀, _, rfl⟩ := mem_image.mp hkT
    have hIk_pos : 1 ≤ Fintype.card ↥(Ik (t i₀)) := by
      rw [Fintype.card_coe]; exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hIk_le : Fintype.card ↥(Ik (t i₀)) ≤ m := by
      rw [Fintype.card_coe]; exact card_le_univ _
    have hlo : ∀ x : ↥(Ik (t i₀)), (m : ℝ) ^ (3 * t i₀) ≤ w₀ x.1 := fun x ↦ by
      have hx : t x.1 = t i₀ := (mem_filter.mp x.2).2
      have h1 := (zpow_bucketIndex_bounds hm2 hw₀ x.1).1
      change (m : ℝ) ^ (3 * t x.1) ≤ w₀ x.1 at h1
      rwa [hx] at h1
    have hhi : ∀ x : ↥(Ik (t i₀)), w₀ x.1 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ (3 * t i₀) := fun x ↦ by
      have hx : t x.1 = t i₀ := (mem_filter.mp x.2).2
      have h1 := (zpow_bucketIndex_bounds hm2 hw₀ x.1).2.le
      change w₀ x.1 ≤ (m : ℝ) ^ (3 * t x.1 + 3) at h1
      rw [hx, show 3 * t i₀ + 3 = 3 + 3 * t i₀ by omega,
        zpow_add₀ hm_r_pos.ne'] at h1
      simpa using h1
    obtain ⟨wk, hwk, hwk_out, hwk_card⟩ := exists_wspr_zero_outside_of_ratio m hIk_pos hIk_le
      (D (t i₀)) (zpow_pos hm_r_pos _) hlo hhi (ε := ε / 4) (by positivity) (by linarith)
    refine ⟨wk, hwk, hwk_out, fun x ↦ ?_, hwk_card.trans_eq (by ring)⟩
    by_cases hx_supp : x ∈ codeSupp (D (t i₀))
    · obtain ⟨c', hc', hcx⟩ := mem_codeSupp.mp hx_supp
      have h1 : wk x ≤ codeInner wk c' := by
        rw [codeInner_def]
        exact Finset.single_le_sum (fun y _ ↦ by split_ifs <;> [exact hwk.1 y; exact le_rfl])
          (mem_univ x) |>.trans_eq' (by simp [hcx])
      have h2 := (hwk.2 c' hc').2
      have h3 : codeInner (fun y : ↥(Ik (t i₀)) ↦ w₀ y.1) c' ≤
          (m : ℝ) * (m : ℝ) ^ (3 * t i₀ + 3) := by
        rw [codeInner_def]
        have hterm : ∀ y : ↥(Ik (t i₀)),
            (if c' y then w₀ y.1 else 0) ≤ (m : ℝ) ^ (3 * t i₀ + 3) := fun y ↦ by
          have hy_hi := hhi y
          rw [← show (m : ℝ) ^ (3 * t i₀ + 3) = (m : ℝ) ^ 3 * (m : ℝ) ^ (3 * t i₀) by
            rw [show 3 * t i₀ + 3 = 3 + 3 * t i₀ by omega, zpow_add₀ hm_r_pos.ne']
            norm_cast] at hy_hi
          split_ifs <;> [exact hy_hi; positivity]
        calc ∑ y : ↥(Ik (t i₀)), (if c' y then w₀ y.1 else 0)
            ≤ ∑ _y : ↥(Ik (t i₀)), (m : ℝ) ^ (3 * t i₀ + 3) := sum_le_sum fun y _ ↦ hterm y
          _ = (Fintype.card ↥(Ik (t i₀)) : ℝ) * (m : ℝ) ^ (3 * t i₀ + 3) := by simp
          _ ≤ (m : ℝ) * (m : ℝ) ^ (3 * t i₀ + 3) := by gcongr
      calc wk x ≤ codeInner wk c' := h1
        _ ≤ (1 + ε / 4) * codeInner (fun y ↦ w₀ y.1) c' := h2
        _ ≤ (1 + ε / 4) * ((m : ℝ) * (m : ℝ) ^ (3 * t i₀ + 3)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * t i₀ + 3) := by ring
    · rw [hwk_out x hx_supp]; positivity
  choose wk hwk_sp hwk_out hwk_pt hwk_card using fun k : {k : ℤ // k ∈ T} ↦ hex_bucket k.1 k.2
  have hwk_cong : ∀ {k₁ k₂ : ℤ} (hk₁ : k₁ ∈ T) (hk₂ : k₂ ∈ T), k₁ = k₂ →
      ∀ (x₁ : ↥(Ik k₁)) (x₂ : ↥(Ik k₂)), x₁.1 = x₂.1 →
        wk ⟨k₁, hk₁⟩ x₁ = wk ⟨k₂, hk₂⟩ x₂ := by
    rintro k₁ _ hk₁ hk₂ rfl ⟨x, hx₁⟩ ⟨_, hx₂⟩ rfl; rfl
  let w : ι → ℝ := fun i ↦ wk ⟨t i, mem_image_of_mem t (mem_univ i)⟩
    ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hwk_sp _).1 _
  have hcode_approx : ∀ c ∈ C,
      (1 - ε) * codeInner w₀ c ≤ codeInner w c ∧ codeInner w c ≤ (1 + ε) * codeInner w₀ c := by
    intro c hcC
    by_cases hcz : c = fun _ ↦ false
    · subst hcz; simp
    · obtain ⟨k, hbk⟩ := exists_hasBucketType_of_ne_zero t hcz
      have ⟨_, ⟨i₀, hi₀_supp, hi₀_t⟩, hmax_t⟩ := hbk
      have hkT : k ∈ T := mem_image.mpr ⟨i₀, mem_univ i₀, hi₀_t⟩
      have hw₀_lb : (m : ℝ) ^ (3 * k) ≤ codeInner w₀ c := by
        rw [codeInner_def]
        have hi₀_c : c i₀ = true := mem_codewordSupp.mp hi₀_supp
        have hle : w₀ i₀ ≤ ∑ i : ι, if c i then w₀ i else 0 :=
          Finset.single_le_sum (fun i _ ↦ by split_ifs <;> [exact (hw₀ i).le; exact le_rfl])
            (mem_univ i₀) |>.trans_eq' (by simp [hi₀_c])
        have hpow := (zpow_bucketIndex_bounds hm2 hw₀ i₀).1
        change (m : ℝ) ^ (3 * t i₀) ≤ w₀ i₀ at hpow
        rw [hi₀_t] at hpow
        exact hpow.trans hle
      let R : Finset ι := Finset.univ.filter fun i ↦ t i ≤ k - 2
      have hsplit_sum : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) →
          (∑ i : ι, if c i then f i else 0) =
            (∑ i ∈ Ik k, if c i then f i else 0) +
            (∑ i ∈ Ik (k - 1), if c i then f i else 0) +
            (∑ i ∈ R, if c i then f i else 0) := fun f _ ↦ by
        have hdisj1 : Disjoint (Ik k) (Ik (k - 1)) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
          simp only [Ik, mem_filter, mem_univ, true_and] at hi1 hi2; omega
        have hdisj2 : Disjoint (Ik k ∪ Ik (k - 1)) R := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
          simp only [Ik, R, mem_union, mem_filter, mem_univ, true_and] at hi1 hi2
          rcases hi1 with h | h <;> omega
        have hcomp : (∑ i ∈ (Ik k ∪ Ik (k - 1) ∪ R)ᶜ, if c i then f i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hni : i ∉ Ik k ∪ Ik (k - 1) ∪ R := mem_compl.mp hi
            cases hci : c i
            · simp
            · exfalso
              have hle := hmax_t i (mem_codewordSupp.mpr hci)
              simp only [Ik, R, mem_union, mem_filter, mem_univ, true_and] at hni
              omega
        rw [← Finset.sum_add_sum_compl (Ik k ∪ Ik (k - 1) ∪ R) (fun i ↦ if c i then f i else 0),
          hcomp, add_zero, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have h_eq_Ik : ∀ (s : ℤ) (f : ι → ℝ) (g : ↥(Ik s) → ℝ),
          (∀ (x : ↥(Ik s)), f x.1 = g x) →
          (∑ i ∈ Ik s, if c i then f i else 0) = codeInner g (punctureWord (Ik s) c) :=
        fun s f g hfg ↦ by
          rw [codeInner_def, ← Finset.sum_coe_sort (Ik s)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hc : c x.1 = true <;> simp [hc, punctureWord_apply, hfg x]
      have hIk_approx :
          (1 - ε / 4) * (∑ i ∈ Ik k, if c i then w₀ i else 0) ≤
            (∑ i ∈ Ik k, if c i then w i else 0) ∧
          (∑ i ∈ Ik k, if c i then w i else 0) ≤
            (1 + ε / 4) * (∑ i ∈ Ik k, if c i then w₀ i else 0) := by
        have hw_k : ∀ x : ↥(Ik k), w x.1 = wk ⟨k, hkT⟩ x := fun x ↦
          hwk_cong _ hkT (mem_filter.mp x.2).2 _ x rfl
        rw [h_eq_Ik k w (wk ⟨k, hkT⟩) hw_k, h_eq_Ik k w₀ (fun x ↦ w₀ x.1) (fun _ ↦ rfl)]
        exact (hwk_sp ⟨k, hkT⟩).2 (punctureWord (Ik k) c)
          (mem_punctureCode.mpr ⟨c, mem_union_left _ (mem_codeBucket.mpr ⟨hcC, hbk⟩), rfl⟩)
      have hIk1_approx :
          (1 - ε / 4) * (∑ i ∈ Ik (k - 1), if c i then w₀ i else 0) ≤
            (∑ i ∈ Ik (k - 1), if c i then w i else 0) ∧
          (∑ i ∈ Ik (k - 1), if c i then w i else 0) ≤
            (1 + ε / 4) * (∑ i ∈ Ik (k - 1), if c i then w₀ i else 0) := by
        by_cases hk1T : k - 1 ∈ T
        · have hw_k1 : ∀ x : ↥(Ik (k - 1)), w x.1 = wk ⟨k - 1, hk1T⟩ x := fun x ↦
            hwk_cong _ hk1T (mem_filter.mp x.2).2 _ x rfl
          rw [h_eq_Ik (k - 1) w (wk ⟨k - 1, hk1T⟩) hw_k1,
            h_eq_Ik (k - 1) w₀ (fun x ↦ w₀ x.1) (fun _ ↦ rfl)]
          have hc_Ck1 : c ∈ Ck (k - 1) :=
            mem_union_right _ (mem_codeBucket.mpr ⟨hcC, by simpa using hbk⟩)
          exact (hwk_sp ⟨k - 1, hk1T⟩).2 (punctureWord (Ik (k - 1)) c)
            (mem_punctureCode.mpr ⟨c, hc_Ck1, rfl⟩)
        · have hIk1_em : Ik (k - 1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            exact hk1T ((mem_filter.mp hi).2 ▸ mem_image_of_mem t (mem_univ i))
          simp [hIk1_em]
      have hR_w0_le : (∑ i ∈ R, if c i then w₀ i else 0) ≤ (ε / 4) * codeInner w₀ c := by
        have hterm : ∀ i ∈ R, (if c i then w₀ i else 0) ≤ (m : ℝ) ^ (3 * k - 3) := fun i hi ↦ by
          have hti : t i ≤ k - 2 := (mem_filter.mp hi).2
          have h1 := (zpow_bucketIndex_bounds hm2 hw₀ i).2.le
          change w₀ i ≤ (m : ℝ) ^ (3 * t i + 3) at h1
          have h2 : (m : ℝ) ^ (3 * t i + 3) ≤ (m : ℝ) ^ (3 * k - 3) :=
            zpow_le_zpow_right₀ hm_r_ge1 (by omega)
          split_ifs <;> [exact h1.trans h2; positivity]
        have hsum_R : (∑ i ∈ R, if c i then w₀ i else 0) ≤ (m : ℝ) * (m : ℝ) ^ (3 * k - 3) :=
          calc (∑ i ∈ R, if c i then w₀ i else 0)
              ≤ ∑ _i ∈ R, (m : ℝ) ^ (3 * k - 3) := sum_le_sum hterm
            _ = (#R : ℝ) * (m : ℝ) ^ (3 * k - 3) := by simp
            _ ≤ (m : ℝ) * (m : ℝ) ^ (3 * k - 3) := by gcongr; exact_mod_cast card_le_univ R
        have hpow_eq : (m : ℝ) * (m : ℝ) ^ (3 * k - 3) = (m : ℝ) ^ (3 * k) / (m : ℝ) ^ 2 := by
          have h1 : (m : ℝ) * (m : ℝ) ^ (3 * k - 3) = (m : ℝ) ^ (1 + (3 * k - 3)) := by
            rw [zpow_add₀ hm_r_pos.ne', zpow_one]
          have h2 : (m : ℝ) ^ (3 * k) / (m : ℝ) ^ 2 = (m : ℝ) ^ (3 * k - 2) := by
            rw [div_eq_mul_inv, ← zpow_natCast (m : ℝ) 2, ← zpow_neg, ← zpow_add₀ hm_r_pos.ne']
            rfl
          rw [h1, h2]; congr 1; omega
        have hm_eps_le : (1 : ℝ) / (m : ℝ) ^ 2 ≤ ε / 4 := by
          have h1 : 1 / (m : ℝ) < ε / 4 := by
            rw [show (1 : ℝ) / (m : ℝ) = (4 / (m : ℝ)) / 4 by ring]; linarith
          have h2 : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hm_r_pos) hm_r_pos]; nlinarith
          linarith
        calc (∑ i ∈ R, if c i then w₀ i else 0)
            ≤ (m : ℝ) ^ (3 * k) / (m : ℝ) ^ 2 := hsum_R.trans_eq hpow_eq
          _ = (1 / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * k) := by ring
          _ ≤ (ε / 4) * (m : ℝ) ^ (3 * k) := mul_le_mul_of_nonneg_right hm_eps_le (by positivity)
          _ ≤ (ε / 4) * codeInner w₀ c := mul_le_mul_of_nonneg_left hw₀_lb (by positivity)
      have hR_w_nn : 0 ≤ ∑ i ∈ R, if c i then w i else 0 :=
        sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw_nn i; exact le_rfl]
      have hR_w_le : (∑ i ∈ R, if c i then w i else 0) ≤ (5 / 16 : ℝ) * ε * codeInner w₀ c := by
        have hterm : ∀ i ∈ R,
            (if c i then w i else 0) ≤ (1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3) :=
          fun i hi ↦ by
            have hti : t i ≤ k - 2 := (mem_filter.mp hi).2
            have h1 := hwk_pt ⟨t i, mem_image_of_mem t (mem_univ i)⟩
              ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
            have h2 : (m : ℝ) ^ (3 * t i + 3) ≤ (m : ℝ) ^ (3 * k - 3) :=
              zpow_le_zpow_right₀ hm_r_ge1 (by omega)
            have h3 : w i ≤ (1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            split_ifs <;> [exact h3; positivity]
        have hsum_R : (∑ i ∈ R, if c i then w i else 0) ≤
            (m : ℝ) * ((1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3)) :=
          calc (∑ i ∈ R, if c i then w i else 0)
              ≤ ∑ _i ∈ R, ((1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3)) := sum_le_sum hterm
            _ = (#R : ℝ) * ((1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3)) := by simp
            _ ≤ (m : ℝ) * ((1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3)) := by
                gcongr; exact_mod_cast card_le_univ R
        have hpow_eq : (m : ℝ) * ((1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3)) =
            ((1 + ε / 4) / (m : ℝ)) * (m : ℝ) ^ (3 * k) := by
          have hpow2 : (m : ℝ) * (m : ℝ) = (m : ℝ) ^ (2 : ℤ) := by norm_cast; ring
          have hm_sq : (m : ℝ) ^ (2 : ℤ) * (m : ℝ) ^ (3 * k - 3) =
              (m : ℝ) ^ (3 * k) / (m : ℝ) := by
            rw [← zpow_add₀ hm_r_pos.ne', div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hm_r_pos.ne']
            congr 1; omega
          calc (m : ℝ) * ((1 + ε / 4) * (m : ℝ) * (m : ℝ) ^ (3 * k - 3))
              = (1 + ε / 4) * (((m : ℝ) * (m : ℝ)) * (m : ℝ) ^ (3 * k - 3)) := by ring
            _ = (1 + ε / 4) * ((m : ℝ) ^ (3 * k) / (m : ℝ)) := by rw [hpow2, hm_sq]
            _ = ((1 + ε / 4) / (m : ℝ)) * (m : ℝ) ^ (3 * k) := by ring
        have hcoef : (1 + ε / 4) / (m : ℝ) ≤ (5 / 16 : ℝ) * ε := by
          have h1 : 1 / (m : ℝ) < ε / 4 := by
            rw [show (1 : ℝ) / (m : ℝ) = (4 / (m : ℝ)) / 4 by ring]; linarith
          have h2 : 1 + ε / 4 ≤ 5 / 4 := by linarith
          calc (1 + ε / 4) / (m : ℝ) = (1 + ε / 4) * (1 / (m : ℝ)) := by ring
            _ ≤ (5 / 4) * (ε / 4) := mul_le_mul h2 h1.le (by positivity) (by positivity)
            _ = (5 / 16 : ℝ) * ε := by ring
        calc (∑ i ∈ R, if c i then w i else 0)
            ≤ ((1 + ε / 4) / (m : ℝ)) * (m : ℝ) ^ (3 * k) := hsum_R.trans_eq hpow_eq
          _ ≤ ((5 / 16 : ℝ) * ε) * (m : ℝ) ^ (3 * k) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ ≤ ((5 / 16 : ℝ) * ε) * codeInner w₀ c :=
              mul_le_mul_of_nonneg_left hw₀_lb (by positivity)
      rw [codeInner_def, codeInner_def, hsplit_sum w hw_nn, hsplit_sum w₀ (fun i ↦ (hw₀ i).le)]
      set A0 := ∑ i ∈ Ik k, if c i then w₀ i else 0
      set B0 := ∑ i ∈ Ik (k - 1), if c i then w₀ i else 0
      set C0 := ∑ i ∈ R, if c i then w₀ i else 0
      set A1 := ∑ i ∈ Ik k, if c i then w i else 0
      set B1 := ∑ i ∈ Ik (k - 1), if c i then w i else 0
      set C1 := ∑ i ∈ R, if c i then w i else 0
      have hA0_nn : 0 ≤ A0 := sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hw₀ i).le; exact le_rfl]
      have hB0_nn : 0 ≤ B0 := sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hw₀ i).le; exact le_rfl]
      have hC0_nn : 0 ≤ C0 := sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hw₀ i).le; exact le_rfl]
      have hw0_eq : codeInner w₀ c = A0 + B0 + C0 := by
        rw [codeInner_def, hsplit_sum w₀ (fun i ↦ (hw₀ i).le)]
      rw [hw0_eq] at hR_w0_le hR_w_le
      constructor
      · have h1 : (1 - ε / 4) * (A0 + B0) ≤ A1 + B1 := by linarith [hIk_approx.1, hIk1_approx.1]
        have h2 : (1 - ε / 4) * (A0 + B0 + C0) ≤ A0 + B0 := by nlinarith
        nlinarith
      · have h1 : A1 + B1 ≤ (1 + ε / 4) * (A0 + B0) := by linarith [hIk_approx.2, hIk1_approx.2]
        nlinarith
  refine ⟨w, ⟨hw_nn, hcode_approx⟩, ?_⟩
  have hsupp_sub : (Finset.univ.filter fun i : ι ↦ w i ≠ 0) ⊆
      T.attach.biUnion fun k ↦
        ((Finset.univ.filter fun x : ↥(Ik k.1) ↦ wk k x ≠ 0).image Subtype.val) := by
    intro i hi
    have hwi : w i ≠ 0 := (mem_filter.mp hi).2
    let k0 : {k : ℤ // k ∈ T} := ⟨t i, mem_image_of_mem t (mem_univ i)⟩
    refine mem_biUnion.mpr ⟨k0, mem_attach _ k0, mem_image.mpr
      ⟨⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩, mem_filter.mpr ⟨mem_univ _, hwi⟩, rfl⟩⟩
  have hsupp_nat : weightSuppCard w ≤ ∑ k ∈ T.attach, weightSuppCard (wk k) := by
    rw [weightSuppCard_def]
    calc #(Finset.univ.filter fun i ↦ w i ≠ 0)
        ≤ #(T.attach.biUnion fun k ↦
            ((Finset.univ.filter fun x : ↥(Ik k.1) ↦ wk k x ≠ 0).image Subtype.val)) :=
          card_le_card hsupp_sub
      _ ≤ ∑ k ∈ T.attach,
            #((Finset.univ.filter fun x : ↥(Ik k.1) ↦ wk k x ≠ 0).image Subtype.val) :=
          card_biUnion_le
      _ ≤ ∑ k ∈ T.attach, weightSuppCard (wk k) :=
          sum_le_sum fun k _ ↦ by rw [weightSuppCard_def]; exact card_image_le
  calc (weightSuppCard w : ℝ)
      ≤ ∑ k ∈ T.attach, (weightSuppCard (wk k) : ℝ) := by exact_mod_cast hsupp_nat
    _ ≤ ∑ k ∈ T.attach,
          (2000000000 * (nrdCode (D k.1) : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2) :=
        sum_le_sum fun k _ ↦ hwk_card k
    _ = ∑ k ∈ T,
          (2000000000 * (nrdCode (D k) : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2) :=
        Finset.sum_attach T fun k ↦
          2000000000 * (nrdCode (D k) : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2
    _ = 2000000000 * (∑ k ∈ T, (nrdCode (D k) : ℝ)) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2 := by
        rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Main weighted non-linear code sparsification theorem (`thm:wspr-code` / Theorem 5.4,
`thm:wspr-code-intro` / Theorem 1.3, §5 & §1): for every Boolean code `C : Finset (ι → Bool)` and
`ε ∈ (0, 1)`, `CL(C) ≤ wSPR(C, ε) ≤ 4_000_000_000 * CL(C) * log_2^7(4m) / ε^2`. -/
theorem wsprCode_bounds {ι : Type*} [Fintype ι] (C : Finset (ι → Bool))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    clCode C ≤ wsprCode C ε ∧
      (wsprCode C ε : ℝ) ≤
        4000000000 * (clCode C : ℝ) * (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 := by
  classical
  refine ⟨clCode_le_wsprCode C hε0 hε1, ?_⟩
  set m := Fintype.card ι
  let B : ℝ := 4000000000 * (clCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 / ε ^ 2
  have hm_r_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog_nn : 0 ≤ Real.logb 2 (4 * (m : ℝ)) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · simp [hm0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * m))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  suffices hfixed : ∀ w₀ : ι → ℝ, (∀ i, 0 < w₀ i) → (wsprCodeFixed C w₀ ε : ℝ) ≤ B by
    have hnat : wsprCode C ε ≤ Nat.floor B :=
      wsprCode_le_iff.mpr fun w₀ hw₀ ↦ Nat.le_floor (hfixed w₀ hw₀)
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hB_nn)
  intro w₀ hw₀
  rcases Nat.eq_zero_or_pos (clCode C) with hcl0 | hcl_pos
  · have hnrd0 : nrdCode C = 0 := Nat.eq_zero_of_le_zero ((nrdCode_le_clCode C).trans_eq hcl0)
    have hw_zero : IsWeightedCodeSparsifier C w₀ ε (fun _ ↦ 0) :=
      ⟨fun _ ↦ le_rfl, fun c hc ↦ by simp [nrdCode_eq_zero_iff.mp hnrd0 c hc]⟩
    have h0 : wsprCodeFixed C w₀ ε = 0 :=
      Nat.eq_zero_of_le_zero ((wsprCodeFixed_le_of_isWeightedCodeSparsifier hw_zero).trans_eq
        weightSuppCard_zero)
    simp [h0, hcl0, B]
  · have hm_pos : 1 ≤ m := Nat.lt_of_lt_of_le hcl_pos (clCode_le_card C)
    have hlog2 : 2 ≤ Real.logb 2 (4 * (m : ℝ)) := two_le_logb_four_mul_w hm_pos
    by_cases hε_small : ε ≤ 4 / (m : ℝ)
    · have hcard : (wsprCodeFixed C w₀ ε : ℝ) ≤ m :=
        Nat.cast_le.mpr (wsprCodeFixed_le_card C w₀ ε)
      have hm_le : (m : ℝ) ≤ 4 / ε := by
        rw [le_div_iff₀ hε0]; exact (le_div_iff₀' (Nat.cast_pos.mpr hm_pos)).mp hε_small
      have hdiv : 4 / ε ≤ 4 / ε ^ 2 := by
        rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
      have hlog7 : (128 : ℝ) ≤ (Real.logb 2 (4 * (m : ℝ))) ^ 7 := by
        have := pow_le_pow_left₀ (by norm_num) hlog2 7; linarith
      have hcl_r : (1 : ℝ) ≤ clCode C := Nat.one_le_cast.mpr hcl_pos
      have hnum : (4 : ℝ) ≤ 4000000000 * (clCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 := by
        nlinarith
      exact hcard.trans (hm_le.trans (hdiv.trans (div_le_div_of_nonneg_right hnum (sq_nonneg ε))))
    · push Not at hε_small
      obtain ⟨w, hw, hw_supp⟩ := exists_bucketed_wspr C hw₀ hε0 hε1 hm_pos hε_small
      set t := bucketIndex m w₀
      set T := Finset.univ.image t
      let D := fun k : ℤ ↦ punctureCode (Finset.univ.filter fun i ↦ t i = k)
        (codeBucket C t k ∪ codeBucket C t (k + 1))
      have hsum_even := sum_nrdCode_anti_step_le_clCode C t (T.filter Even)
        fun k₁ hk₁ k₂ hk₂ hlt ↦ by
          have h1 : Even k₁ := (mem_filter.mp hk₁).2
          have h2 : Even k₂ := (mem_filter.mp hk₂).2
          rcases h1 with ⟨a, rfl⟩; rcases h2 with ⟨b, rfl⟩; omega
      have hsum_odd := sum_nrdCode_anti_step_le_clCode C t (T.filter fun k ↦ ¬ Even k)
        fun k₁ hk₁ k₂ hk₂ hlt ↦ by
          have h1 : ¬ Even k₁ := (mem_filter.mp hk₁).2
          have h2 : ¬ Even k₂ := (mem_filter.mp hk₂).2
          rcases Int.not_even_iff_odd.mp h1 with ⟨a, rfl⟩
          rcases Int.not_even_iff_odd.mp h2 with ⟨b, rfl⟩
          omega
      have hsum_T : ∑ k ∈ T, nrdCode (D k) ≤ 2 * clCode C := by
        rw [← Finset.sum_filter_add_sum_filter_not T Even fun k ↦ nrdCode (D k), two_mul]
        exact Nat.add_le_add (by convert hsum_even) (by convert hsum_odd)
      have hsum_T_r : (∑ k ∈ T, (nrdCode (D k) : ℝ)) ≤ 2 * (clCode C : ℝ) := by
        exact_mod_cast hsum_T
      refine (Nat.cast_le.mpr (wsprCodeFixed_le_of_isWeightedCodeSparsifier hw)).trans ?_
      refine hw_supp.trans ?_
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      calc 2000000000 * (∑ k ∈ T, (nrdCode (D k) : ℝ)) * (Real.logb 2 (4 * (m : ℝ))) ^ 7
          ≤ 2000000000 * (2 * (clCode C : ℝ)) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 := by gcongr
        _ = 4000000000 * (clCode C : ℝ) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 := by ring

/-- Weighted code sparsification bound for arbitrary non-negative weights `w₀ : ι → ℝ_{≥ 0}`:
`wSPRFixed(C, w₀, ε) ≤ 4_000_000_000 * CL(C) * log_2^7(4m) / ε^2`. -/
theorem wsprCodeFixed_le_of_nonneg {ι : Type*} [Fintype ι] (C : Finset (ι → Bool))
    {w₀ : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w₀ i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (wsprCodeFixed C w₀ ε : ℝ) ≤
      4000000000 * (clCode C : ℝ) * (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ 0 < w₀ i
  by_cases hS : S.Nonempty
  · let C' : Finset (↥S → Bool) := punctureCode S C
    let w₀' : ↥S → ℝ := fun x ↦ w₀ x.1
    have hw₀' : ∀ x, 0 < w₀' x := fun x ↦ (mem_filter.mp x.2).2
    have hcl_le : clCode C' ≤ clCode C := by
      refine clCode_le_iff.mpr fun ℓ a c hch ↦ ?_
      choose cw hcw_mem hcw_eq using fun i : Fin ℓ ↦ mem_punctureCode.mp (hch.2.2.1 i)
      refine (IsCodeChain.mk' (a := fun i ↦ (a i).1) (c := cw)
        (Subtype.val_injective.comp hch.1) hcw_mem
        (fun i ↦ by
          have h1 := hch.2.2.2.1 i
          rw [← hcw_eq i, punctureWord_apply] at h1
          exact h1)
        (fun i j hij ↦ by
          have h1 := hch.2.2.2.2 i j hij
          rw [← hcw_eq j, punctureWord_apply] at h1
          exact h1)).le_clCode
    have hfixed_le : wsprCodeFixed C w₀ ε ≤ wsprCodeFixed C' w₀' ε := by
      obtain ⟨w', hw', hcard_w'⟩ :=
        exists_isWeightedCodeSparsifier_eq_wsprCodeFixed C' (fun x ↦ (hw₀' x).le) hε0.le
      let w : ι → ℝ := fun i ↦ if hi : i ∈ S then w' ⟨i, hi⟩ else 0
      have hinner_eq : ∀ (f : ι → ℝ) (g : ↥S → ℝ), (∀ x : ↥S, f x.1 = g x) →
          (∀ i, i ∉ S → f i = 0) → ∀ c : ι → Bool, codeInner f c = codeInner g (punctureWord S c) :=
        fun f g hfg hout c ↦ by
          rw [codeInner_def, codeInner_def, ← Finset.sum_add_sum_compl S]
          have hcomp0 : (∑ i ∈ Sᶜ, if c i then f i else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [hout i (mem_compl.mp hi)]
          rw [hcomp0, add_zero, ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hc : c x.1 = true <;> simp [hc, punctureWord_apply, hfg x]
      have hw₀_out : ∀ i, i ∉ S → w₀ i = 0 := fun i hi ↦ by
        simp only [S, mem_filter, mem_univ, true_and, not_lt] at hi; exact le_antisymm hi (hw₀ i)
      have hw_out : ∀ i, i ∉ S → w i = 0 := fun i hi ↦ by simp [w, hi]
      have hw_sp : IsWeightedCodeSparsifier C w₀ ε w := by
        refine ⟨fun i ↦ by dsimp [w]; split_ifs with hi; exacts [hw'.1 ⟨i, hi⟩, le_rfl],
          fun c hc ↦ ?_⟩
        rw [hinner_eq w₀ w₀' (fun _ ↦ rfl) hw₀_out c,
          hinner_eq w w' (fun x ↦ by simp [w, x.2]) hw_out c]
        exact hw'.2 (punctureWord S c) (mem_punctureCode.mpr ⟨c, hc, rfl⟩)
      have hsupp : weightSuppCard w ≤ weightSuppCard w' := by
        rw [weightSuppCard_def, weightSuppCard_def]
        have hsub : (Finset.univ.filter fun i ↦ w i ≠ 0) ⊆
            (Finset.univ.filter fun x : ↥S ↦ w' x ≠ 0).image Subtype.val := fun i hi ↦ by
          have hwi := (mem_filter.mp hi).2
          have hiS : i ∈ S := by by_contra hni; exact hwi (hw_out i hni)
          exact mem_image.mpr ⟨⟨i, hiS⟩, mem_filter.mpr ⟨mem_univ _, by simpa [w, hiS] using hwi⟩,
            rfl⟩
        exact (card_le_card hsub).trans card_image_le
      exact hcard_w' ▸ (wsprCodeFixed_le_of_isWeightedCodeSparsifier hw_sp).trans hsupp
    have hC'_bound := (wsprCode_bounds C' hε0 hε1).2
    have hS_pos : 1 ≤ Fintype.card ↥S := by rw [Fintype.card_coe]; exact card_pos.mpr hS
    have hS_le : Fintype.card ↥S ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact card_le_univ S
    have hlog_nn : 0 ≤ Real.logb 2 (4 * (Fintype.card ↥S : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card ↥S))
    have hlog_le : Real.logb 2 (4 * (Fintype.card ↥S : ℝ)) ≤
        Real.logb 2 (4 * (Fintype.card ι : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr)
    refine (Nat.cast_le.mpr (hfixed_le.trans (wsprCodeFixed_le_wsprCode C' hw₀' ε))).trans
      (hC'_bound.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε)))
    gcongr
  · have hw₀_zero : w₀ = fun _ ↦ 0 := funext fun i ↦ by
      have hi : ¬ 0 < w₀ i := fun hpos ↦ hS ⟨i, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩
      exact le_antisymm (not_lt.mp hi) (hw₀ i)
    have hw_zero : IsWeightedCodeSparsifier C w₀ ε (fun _ ↦ 0) :=
      ⟨fun _ ↦ le_rfl, fun c _ ↦ by simp [hw₀_zero]⟩
    have h0 : wsprCodeFixed C w₀ ε = 0 :=
      Nat.eq_zero_of_le_zero ((wsprCodeFixed_le_of_isWeightedCodeSparsifier hw_zero).trans_eq
        weightSuppCard_zero)
    have hlog_nn : 0 ≤ Real.logb 2 (4 * (Fintype.card ι : ℝ)) := by
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm0 | hm_pos
      · simp [hm0]
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card ι))
    rw [h0, Nat.cast_zero]; positivity

/-- Weight-ratio interpolation corollary (`cor:wspr-improved` / Corollary 5.19, §5.3): if
`0 < w_min ≤ w₀ i ≤ w_max` everywhere, then `C` has a `(w₀, ε)`-sparsifier of size at most
`4_000_000_000 * NRD(C) * log_2(4 m w_max / w_min) * log_2^6(4m) / ε^2`. -/
theorem wsprCodeFixed_le_log_ratio {ι : Type*} [Fintype ι] (C : Finset (ι → Bool))
    {w₀ : ι → ℝ} {w_min w_max : ℝ} (hwmin_pos : 0 < w_min) (hw_lo : ∀ i, w_min ≤ w₀ i)
    (hw_hi : ∀ i, w₀ i ≤ w_max) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (wsprCodeFixed C w₀ ε : ℝ) ≤
      4000000000 * (nrdCode C : ℝ) * Real.logb 2 (4 * (Fintype.card ι : ℝ) * (w_max / w_min)) *
        (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 6 / ε ^ 2 := by
  classical
  set m := Fintype.card ι
  by_cases hnrd0 : nrdCode C = 0
  · have hw_zero : IsWeightedCodeSparsifier C w₀ ε (fun _ ↦ 0) :=
      ⟨fun _ ↦ le_rfl, fun c hc ↦ by simp [nrdCode_eq_zero_iff.mp hnrd0 c hc]⟩
    have h0 : wsprCodeFixed C w₀ ε = 0 :=
      Nat.eq_zero_of_le_zero ((wsprCodeFixed_le_of_isWeightedCodeSparsifier hw_zero).trans_eq
        weightSuppCard_zero)
    simp [h0, hnrd0]
  · have hnrd_pos : 1 ≤ nrdCode C := Nat.pos_of_ne_zero hnrd0
    have hm_pos : 1 ≤ m := hnrd_pos.trans (nrdCode_le_card C)
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hm_pos
    have hw_min_le_max : w_min ≤ w_max := (hw_lo i₀).trans (hw_hi i₀)
    have hwmax_pos : 0 < w_max := hwmin_pos.trans_le hw_min_le_max
    have hratio_ge1 : 1 ≤ w_max / w_min := (one_le_div hwmin_pos).mpr hw_min_le_max
    have hlog_4m : 2 ≤ Real.logb 2 (4 * (m : ℝ)) := two_le_logb_four_mul_w hm_pos
    have hlog_4mr : Real.logb 2 (4 * (m : ℝ)) ≤
        Real.logb 2 (4 * (m : ℝ) * (w_max / w_min)) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      calc 4 * (m : ℝ) = (4 * (m : ℝ)) * 1 := (mul_one _).symm
        _ ≤ 4 * (m : ℝ) * (w_max / w_min) := mul_le_mul_of_nonneg_left hratio_ge1 (by positivity)
    have hlog_ratio_ge2 : 2 ≤ Real.logb 2 (4 * (m : ℝ) * (w_max / w_min)) :=
      hlog_4m.trans hlog_4mr
    by_cases hε_small : ε ≤ 4 / (m : ℝ)
    · have hcard : (wsprCodeFixed C w₀ ε : ℝ) ≤ m :=
        Nat.cast_le.mpr (wsprCodeFixed_le_card C w₀ ε)
      have hm_le : (m : ℝ) ≤ 4 / ε := by
        rw [le_div_iff₀ hε0]; exact (le_div_iff₀' (Nat.cast_pos.mpr hm_pos)).mp hε_small
      have hdiv : 4 / ε ≤ 4 / ε ^ 2 := by
        rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
      have hlog6 : (64 : ℝ) ≤ (Real.logb 2 (4 * (m : ℝ))) ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_4m 6; linarith
      have hnrd_r : (1 : ℝ) ≤ nrdCode C := Nat.one_le_cast.mpr hnrd_pos
      have hnum : (4 : ℝ) ≤ 4000000000 * (nrdCode C : ℝ) *
          Real.logb 2 (4 * (m : ℝ) * (w_max / w_min)) * (Real.logb 2 (4 * (m : ℝ))) ^ 6 :=
        calc (4 : ℝ) ≤ 4000000000 * 1 * 2 * 64 := by norm_num
          _ ≤ _ := by gcongr
      exact hcard.trans (hm_le.trans (hdiv.trans (div_le_div_of_nonneg_right hnum (sq_nonneg ε))))
    · push Not at hε_small
      have hm5 : 5 ≤ m := by
        by_contra hm4
        have hm_le4 : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
        have h4m : 1 ≤ 4 / (m : ℝ) := (one_le_div (Nat.cast_pos.mpr hm_pos)).mpr hm_le4
        linarith
      have hw₀ : ∀ i, 0 < w₀ i := fun i ↦ hwmin_pos.trans_le (hw_lo i)
      obtain ⟨w, hw, hw_supp⟩ := exists_bucketed_wspr C hw₀ hε0 hε1 hm_pos hε_small
      set t := bucketIndex m w₀
      set T := Finset.univ.image t
      let D := fun k : ℤ ↦ punctureCode (Finset.univ.filter fun i ↦ t i = k)
        (codeBucket C t k ∪ codeBucket C t (k + 1))
      have hnrd_each : ∀ k : ℤ, nrdCode (D k) ≤ nrdCode C := fun k ↦
        (nrdCode_punctureCode_le _ _).trans (nrdCode_mono (union_subset
          (fun _ hc ↦ (mem_codeBucket.mp hc).1) (fun _ hc ↦ (mem_codeBucket.mp hc).1)))
      have hsum_T : (∑ k ∈ T, (nrdCode (D k) : ℝ)) ≤ (#T : ℝ) * (nrdCode C : ℝ) := by
        calc (∑ k ∈ T, (nrdCode (D k) : ℝ))
            ≤ ∑ _k ∈ T, (nrdCode C : ℝ) := sum_le_sum fun k _ ↦ Nat.cast_le.mpr (hnrd_each k)
          _ = (#T : ℝ) * (nrdCode C : ℝ) := by simp
      have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let a : ℤ := Int.floor (Real.log w_min / (3 * Real.log (m : ℝ)))
      let b : ℤ := Int.floor (Real.log w_max / (3 * Real.log (m : ℝ)))
      have ha_le_b : a ≤ b := Int.floor_mono
        (div_le_div_of_nonneg_right (Real.log_le_log hwmin_pos hw_min_le_max) (by positivity))
      have hT_sub : T ⊆ Finset.Icc a b := fun k hk ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hk
        refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
        · exact div_le_div_of_nonneg_right (Real.log_le_log hwmin_pos (hw_lo i)) (by positivity)
        · exact div_le_div_of_nonneg_right (Real.log_le_log (hw₀ i) (hw_hi i)) (by positivity)
      have hcard_T : (#T : ℝ) ≤ 2 + Real.log (w_max / w_min) / (3 * Real.log (m : ℝ)) := by
        have h1 : (#T : ℝ) ≤ #(Finset.Icc a b) := by exact_mod_cast card_le_card hT_sub
        have hcard_int : (#(Finset.Icc a b) : ℤ) = b + 1 - a := by simp [Int.card_Icc]; omega
        have h2 : (#(Finset.Icc a b) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by exact_mod_cast hcard_int
        have ha_gt : Real.log w_min / (3 * Real.log (m : ℝ)) - 1 < (a : ℝ) := by
          have := Int.lt_floor_add_one (Real.log w_min / (3 * Real.log (m : ℝ))); linarith
        have hb_le : (b : ℝ) ≤ Real.log w_max / (3 * Real.log (m : ℝ)) := Int.floor_le _
        have hsub : Real.log w_max / (3 * Real.log (m : ℝ)) -
            Real.log w_min / (3 * Real.log (m : ℝ)) =
            Real.log (w_max / w_min) / (3 * Real.log (m : ℝ)) := by
          rw [Real.log_div hwmax_pos.ne' hwmin_pos.ne']; ring
        linarith
      have hmul_log : (#T : ℝ) * Real.logb 2 (4 * (m : ℝ)) ≤
          2 * Real.logb 2 (4 * (m : ℝ) * (w_max / w_min)) := by
        have h4m_le_sq : 4 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have hm5_r : (5 : ℝ) ≤ m := by exact_mod_cast hm5
          nlinarith
        have hlog4m_le : Real.log (4 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
          have h := Real.log_le_log (by positivity) h4m_le_sq
          rwa [Real.log_pow, Nat.cast_ofNat] at h
        have hdiv_le : Real.log (4 * (m : ℝ)) / (3 * Real.log (m : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hratio_log_nn : 0 ≤ Real.logb 2 (w_max / w_min) :=
          Real.logb_nonneg (by norm_num) hratio_ge1
        have hsplit_log : Real.logb 2 (4 * (m : ℝ) * (w_max / w_min)) =
            Real.logb 2 (4 * (m : ℝ)) + Real.logb 2 (w_max / w_min) :=
          Real.logb_mul (by positivity) (by positivity)
        have hterm2 : Real.log (w_max / w_min) / (3 * Real.log (m : ℝ)) *
              Real.logb 2 (4 * (m : ℝ)) ≤ 2 * Real.logb 2 (w_max / w_min) := by
          have hrew : Real.log (w_max / w_min) / (3 * Real.log (m : ℝ)) *
                Real.logb 2 (4 * (m : ℝ)) =
              Real.logb 2 (w_max / w_min) * (Real.log (4 * (m : ℝ)) / (3 * Real.log (m : ℝ))) := by
            rw [Real.logb, Real.logb]; ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_left hdiv_le hratio_log_nn).trans_eq (mul_comm _ _)
        calc (#T : ℝ) * Real.logb 2 (4 * (m : ℝ))
            ≤ (2 + Real.log (w_max / w_min) / (3 * Real.log (m : ℝ))) *
                Real.logb 2 (4 * (m : ℝ)) := by gcongr
          _ = 2 * Real.logb 2 (4 * (m : ℝ)) +
                Real.log (w_max / w_min) / (3 * Real.log (m : ℝ)) *
                  Real.logb 2 (4 * (m : ℝ)) := by ring
          _ ≤ 2 * Real.logb 2 (4 * (m : ℝ)) + 2 * Real.logb 2 (w_max / w_min) := by linarith
          _ = 2 * Real.logb 2 (4 * (m : ℝ) * (w_max / w_min)) := by rw [hsplit_log]; ring
      refine (Nat.cast_le.mpr (wsprCodeFixed_le_of_isWeightedCodeSparsifier hw)).trans ?_
      refine hw_supp.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
      calc 2000000000 * (∑ k ∈ T, (nrdCode (D k) : ℝ)) * (Real.logb 2 (4 * (m : ℝ))) ^ 7
          ≤ 2000000000 * ((#T : ℝ) * (nrdCode C : ℝ)) * (Real.logb 2 (4 * (m : ℝ))) ^ 7 := by
            gcongr
        _ = 2000000000 * (nrdCode C : ℝ) * ((#T : ℝ) * Real.logb 2 (4 * (m : ℝ))) *
              (Real.logb 2 (4 * (m : ℝ))) ^ 6 := by ring
        _ ≤ 2000000000 * (nrdCode C : ℝ) *
              (2 * Real.logb 2 (4 * (m : ℝ) * (w_max / w_min))) *
              (Real.logb 2 (4 * (m : ℝ))) ^ 6 := by gcongr
        _ = 4000000000 * (nrdCode C : ℝ) * Real.logb 2 (4 * (m : ℝ) * (w_max / w_min)) *
              (Real.logb 2 (4 * (m : ℝ))) ^ 6 := by ring

/-- Main weighted CSP sparsification theorem (`thm:wspr-csp` / Theorem 5.5, §5): for every relation
`R : Set (Fin r → D)` with `1 ≤ r`, `n ≥ 1`, and `ε ∈ (0, 1)`,
`CL(Rᶜ, n) - 1 ≤ wSPR(R, n, ε) ≤ 4_000_000_000 * CL(Rᶜ, n) * (r * log_2(4n))^7 / ε^2`. -/
theorem wsprCSP_bounds {r n : ℕ} {D : Type*} [Finite D] (R : Set (Fin r → D))
    (hr : 1 ≤ r) (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    clCSP Rᶜ n - 1 ≤ wsprCSP R n ε ∧
      (wsprCSP R n ε : ℝ) ≤
        4000000000 * (clCSP Rᶜ n : ℝ) * ((r : ℝ) * Real.logb 2 (4 * (n : ℝ))) ^ 7 / ε ^ 2 :=
  wsprCSP_bounds_of_wsprCode_bounds R hr hn (by norm_num) fun m C _ ↦ by
    simpa only [Fintype.card_fin] using wsprCode_bounds C hε0 hε1

end MainWeightedSparsifier

end Papers.arxiv_2411_03451
