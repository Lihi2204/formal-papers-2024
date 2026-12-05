module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.SumsetThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse-Power Cube Density Lower Bounds for Separated Linear Forms

This module formalizes Section 2.2 (`lines 223–250`) of Thomas Karam, *On small densities defined
without pseudorandomness* (`arXiv:2405.04391v1`), over prime fields `ZMod p` (`p ≥ 3`) under
standard Lean axioms:

1. **Example 4 (`\label{Example 4}`, `lines 227–239`)**: Whenever `p ≥ 3` is prime, `r ≥ 1`,
   `k ≥ 2 * r`, `T ≥ 2 * r`, and `p ^ (2 * r) * (k * T) ^ r < p ^ T`, greedy avoidance of
   radius-`(r - 1)` Hamming balls around `(r - 1)`-sparse combinations constructs tail linear
   forms `ψ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p` supported inside
   `𝒯 = {k, ..., k + T - 1}` such that `φ i = proj i + ψ i` is `r`-separated and satisfies
   `cubeDensity {0, 1} (fun x ↦ ∀ i, φ i x ∈ {0, 1}) ≥ 2 ^ (-T : ℤ)`. Choosing
   `T = ⌊((1 + ε) * r / log p) * log k⌋` yields the asymptotic inverse-power lower bound
   `k ^ (-((1 + ε) * log 2 / log p) * r)` for all sufficiently large `k`.
2. **Remark (`lines 246–250`)**: For any family `φ i = proj i + ψ i` with `ψ i` supported inside
   `𝒯`, every linear combination `∑ i, a i • φ i` with at least `p - 1` nonzero coefficients maps
   the zero-tail slice `{x ∈ {0, 1} ^ (k + T) | ∀ z ∈ 𝒯, x z = 0}` surjectively onto `ZMod p`
   (by iterated Cauchy–Davenport), while the remaining coefficient tuples `a : Fin k → ZMod p`
   having at most `p - 2` nonzero entries have exact count
   `∑ j ∈ Finset.range (p - 1), (p - 1) ^ j * k.choose j ≤ p ^ p * k.choose (p - 1)`.

## Main declarations

* `Papers.arxiv_2405_04391.exists_example4_separated_forms`,
  `Papers.arxiv_2405_04391.exists_example4_cubeDensity_ge`,
  `Papers.arxiv_2405_04391.eventually_exists_example4_cubeDensity_ge_rpow`.
* `Papers.arxiv_2405_04391.example4_tail_surjective_on_boolCube`,
  `Papers.arxiv_2405_04391.card_coeff_support_le_p_sub_two_eq`,
  `Papers.arxiv_2405_04391.card_coeff_support_le_p_sub_two_le`.

## Source correspondence

* Section 2.2, Example 4 (`\label{Example 4}`, `lines 227–239`) ↔
  `exists_example4_separated_forms`, `exists_example4_cubeDensity_ge`,
  `eventually_exists_example4_cubeDensity_ge_rpow`.
* Section 2.2, Remark (`lines 246–250`) ↔ `example4_tail_surjective_on_boolCube`,
  `card_coeff_support_le_p_sub_two_eq`, `card_coeff_support_le_p_sub_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04391

open LinearMap
open scoped BigOperators Pointwise

/-! ### Self-Contained Coordinate-Interval and Sparse-Support Counting Helpers -/

section Helpers

private lemma card_filter_Ico_fin {n a b : ℕ} (hbn : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.1 ∧ j.1 < b).card = b - a := by
  have himg : ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.1 ∧ j.1 < b).image Fin.val =
      Finset.Ico a b := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hm ↦ ⟨⟨m, hm.2.trans_le hbn⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma card_boolCube_alphabet {p : ℕ} (hp : 2 ≤ p) :
    ({0, 1} : Finset (ZMod p)).card = 2 := by
  have : NeZero p := ⟨by omega⟩
  refine Finset.card_pair fun h01 ↦ ?_
  have hv := congrArg ZMod.val h01
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma cubeDensity_boolCube_forall_mem_zero {p n : ℕ} (hp : 2 ≤ p) (J : Finset (Fin n)) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ j ∈ J, x j = 0) =
      (2 : ℝ) ^ (-(J.card : ℤ)) := by
  simpa [card_boolCube_alphabet hp] using Finset.cubeDensity_forall_mem_eq
    (S := ({0, 1} : Finset (ZMod p))) ⟨0, Finset.mem_insert_self _ _⟩ J (fun _ ↦ 0)
    (fun _ _ ↦ Finset.mem_insert_self _ _)

private lemma card_filter_support_eq {p m s : ℕ} [NeZero p] :
    ((Finset.univ : Finset (Fin m → ZMod p)).filter fun f ↦
        (Finset.univ.filter fun i : Fin m ↦ f i ≠ 0).card = s).card =
      (p - 1) ^ s * m.choose s := by
  classical
  let supp : (Fin m → ZMod p) → Finset (Fin m) := fun f ↦ Finset.univ.filter fun i ↦ f i ≠ 0
  let S : Finset (Fin m → ZMod p) := Finset.univ.filter fun f ↦ (supp f).card = s
  have hpart : S.card =
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s, (S.filter fun f ↦ supp f = I).card :=
    Finset.card_eq_sum_card_fiberwise fun _ hf ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
  have hfiber : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      (S.filter fun f ↦ supp f = I).card = (p - 1) ^ s := fun I hI ↦ by
    have hIcard : I.card = s := (Finset.mem_powersetCard.mp hI).2
    let NZ := {c : ZMod p // c ≠ 0}
    have hNZ : Fintype.card NZ = p - 1 := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun c : ZMod p ↦ c ≠ 0) =
          (Finset.univ : Finset (ZMod p)).erase 0 from by ext c; simp [Finset.mem_erase],
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    let e : {f : Fin m → ZMod p // f ∈ S ∧ supp f = I} ≃ (I → NZ) :=
      { toFun := fun f i ↦ ⟨f.1 i.1, by
          have hi : i.1 ∈ supp f.1 := by rw [f.2.2]; exact i.2
          exact (Finset.mem_filter.mp hi).2⟩
        invFun := fun g ↦ ⟨fun j ↦ if hj : j ∈ I then (g ⟨j, hj⟩).1 else 0, by
          have hs : supp (fun j ↦ if hj : j ∈ I then (g ⟨j, hj⟩).1 else 0) = I := by
            ext j
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hj <;> simp [hj, (g _).2]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (congrArg Finset.card hs).trans hIcard⟩, hs⟩⟩
        left_inv := fun f ↦ Subtype.ext <| funext fun j ↦ by
          by_cases hj : j ∈ I
          · simp [hj]
          · by_contra h0
            exact hj (by
              have hmem : j ∈ supp f.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
                intro h; apply h0; simp [hj, h]⟩
              rwa [f.2.2] at hmem)
        right_inv := fun g ↦ funext fun i ↦ Subtype.ext (by simp [i.2]) }
    rw [show (S.filter fun f ↦ supp f = I).card =
        Fintype.card {f : Fin m → ZMod p // f ∈ S ∧ supp f = I} by
        rw [Fintype.card_subtype]; congr 1; ext f; simp,
      Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, hNZ, hIcard]
  rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_filter_support_le {p m b : ℕ} [NeZero p] :
    ((Finset.univ : Finset (Fin m → ZMod p)).filter fun f ↦
        (Finset.univ.filter fun i : Fin m ↦ f i ≠ 0).card ≤ b).card =
      ∑ s ∈ Finset.range (b + 1), (p - 1) ^ s * m.choose s := by
  classical
  let supp : (Fin m → ZMod p) → ℕ := fun f ↦ (Finset.univ.filter fun i : Fin m ↦ f i ≠ 0).card
  rw [Finset.card_eq_sum_card_fiberwise (f := supp) (t := Finset.range (b + 1)) fun _ hf ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hf).2)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [show (Finset.univ.filter fun f ↦ supp f ≤ b).filter (fun f ↦ supp f = s) =
    Finset.univ.filter (fun f ↦ supp f = s) from Finset.ext fun f ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hs_le, h⟩⟩]
  exact card_filter_support_eq

private lemma sum_pow_mul_choose_le {p r m M : ℕ} (hp : 1 ≤ p) (hrM : r ≤ M) (hmM : m ≤ M) :
    ∑ s ∈ Finset.range r, (p - 1) ^ s * m.choose s ≤ p ^ r * M.choose r := by
  have hterm : ∀ s ∈ Finset.range r, (p - 1) ^ s * m.choose s ≤
      M.choose r * (r.choose s * (p - 1) ^ s) := fun s hs ↦ by
    have hsr : s ≤ r := (Finset.mem_range.mp hs).le
    have h2 : M.choose s ≤ M.choose r * r.choose s := by
      calc M.choose s ≤ M.choose s * (M - s).choose (r - s) :=
            Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
        _ = M.choose r * r.choose s := (Nat.choose_mul hsr).symm
    exact (Nat.mul_le_mul_left _ ((Nat.choose_le_choose s hmM).trans h2)).trans_eq (by ring)
  have hbinom : ∑ s ∈ Finset.range r, r.choose s * (p - 1) ^ s ≤ p ^ r := by
    have hadd := add_pow (p - 1) 1 r
    rw [Nat.sub_add_cancel hp] at hadd
    refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ r))).trans_eq ?_
    simpa [mul_comm] using hadd.symm
  calc ∑ s ∈ Finset.range r, (p - 1) ^ s * m.choose s
      ≤ ∑ s ∈ Finset.range r, M.choose r * (r.choose s * (p - 1) ^ s) := Finset.sum_le_sum hterm
    _ = M.choose r * ∑ s ∈ Finset.range r, r.choose s * (p - 1) ^ s := (Finset.mul_sum _ _ _).symm
    _ ≤ p ^ r * M.choose r := (Nat.mul_le_mul_left _ hbinom).trans_eq (Nat.mul_comm _ _)

private lemma card_filter_support_le_pow {p r m M : ℕ} [NeZero p] (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hrM : r ≤ M) (hmM : m ≤ M) :
    ((Finset.univ : Finset (Fin m → ZMod p)).filter fun f ↦
        (Finset.univ.filter fun i : Fin m ↦ f i ≠ 0).card ≤ r - 1).card ≤ p ^ r * M ^ r := by
  rw [card_filter_support_le, Nat.sub_add_cancel hr]
  refine (sum_pow_mul_choose_le hp hrM hmM).trans (Nat.mul_le_mul_left _ ?_)
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose M r).symm ▸ Nat.descFactorial_le_pow M r)

end Helpers

/-! ### Greedy Tail-Form Construction and Power Density Lower Bound -/

section PowerLowerBound

private lemma exists_example4_vectors {p r k T : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (hk : 2 * r ≤ k) (hT : 2 * r ≤ T) (hineq : p ^ (2 * r) * (k * T) ^ r < p ^ T) :
    ∀ u : ℕ, u ≤ k → ∃ v : Fin u → (Fin T → ZMod p), ∀ b : Fin u → ZMod p, b ≠ 0 →
      (Finset.univ.filter fun i : Fin u ↦ b i ≠ 0).card ≤ r - 1 →
      r ≤ (Finset.univ.filter fun j : Fin T ↦ (∑ i : Fin u, b i • v i) j ≠ 0).card
  | 0, _ => ⟨Fin.elim0, fun b hb _ ↦ (hb (Subsingleton.elim b 0)).elim⟩
  | u + 1, huk => by
    classical
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    obtain ⟨v, hv⟩ := exists_example4_vectors hr hk hT hineq u (Nat.le_of_succ_le huk)
    let A : Finset (Fin u → ZMod p) :=
      Finset.univ.filter fun a ↦ (Finset.univ.filter fun i : Fin u ↦ a i ≠ 0).card ≤ r - 1
    let B : Finset (Fin T → ZMod p) :=
      Finset.univ.filter fun w ↦ (Finset.univ.filter fun j : Fin T ↦ w j ≠ 0).card ≤ r - 1
    let U : Finset (Fin T → ZMod p) := (A ×ˢ B).image fun q ↦ (∑ i : Fin u, q.1 i • v i) + q.2
    have hU_lt : U.card < Fintype.card (Fin T → ZMod p) := by
      have hA : A.card ≤ p ^ r * k ^ r :=
        card_filter_support_le_pow (r := r) hp1 hr (by omega) (by omega)
      have hB : B.card ≤ p ^ r * T ^ r :=
        card_filter_support_le_pow (r := r) hp1 hr (by omega) le_rfl
      have hcard_U : U.card ≤ p ^ (2 * r) * (k * T) ^ r := by
        calc U.card ≤ (A ×ˢ B).card := Finset.card_image_le
          _ = A.card * B.card := Finset.card_product A B
          _ ≤ (p ^ r * k ^ r) * (p ^ r * T ^ r) := Nat.mul_le_mul hA hB
          _ = p ^ (2 * r) * (k * T) ^ r := by rw [← mul_pow]; ring_nf
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact hcard_U.trans_lt hineq
    have hU_ne : U ≠ Finset.univ := fun heq ↦ by
      rw [heq, Finset.card_univ] at hU_lt
      exact lt_irrefl _ hU_lt
    obtain ⟨v_next, hv_next⟩ : ∃ v_next : Fin T → ZMod p, v_next ∉ U := by
      by_contra hall
      push Not at hall
      exact hU_ne (Finset.eq_univ_iff_forall.mpr hall)
    refine ⟨Fin.snoc v v_next, fun b hb hwt ↦ ?_⟩
    by_cases hlast : b (Fin.last u) = 0
    · let b₀ : Fin u → ZMod p := fun i ↦ b (Fin.castSucc i)
      have hb₀ : b₀ ≠ 0 := fun h0 ↦ hb (funext (Fin.lastCases hlast fun j ↦ congrFun h0 j))
      have hwt₀ : (Finset.univ.filter fun i : Fin u ↦ b₀ i ≠ 0).card ≤ r - 1 :=
        (Finset.card_le_card_of_injOn Fin.castSucc
          (fun i hi ↦ by simpa [b₀] using (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective u h)).trans hwt
      rw [show (∑ i : Fin (u + 1), b i • Fin.snoc v v_next i) = ∑ i : Fin u, b₀ i • v i by
        rw [Fin.sum_univ_castSucc]; simp [b₀, hlast]]
      exact hv b₀ hb₀ hwt₀
    · let b_last := b (Fin.last u)
      let a : Fin u → ZMod p := fun i ↦ -(b (Fin.castSucc i) / b_last)
      have ha_mem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.card_le_card_of_injOn Fin.castSucc
          (fun i hi ↦ by
            have hne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
            simpa using fun h0 ↦ hne (by simp [a, h0]))
          (fun _ _ _ _ h ↦ Fin.castSucc_injective u h)).trans hwt⟩
      let w : Fin T → ZMod p := v_next - ∑ i : Fin u, a i • v i
      have hw_ge : r ≤ (Finset.univ.filter fun j : Fin T ↦ w j ≠ 0).card := by
        by_contra hlt
        push Not at hlt
        exact hv_next (Finset.mem_image.mpr ⟨(a, w), Finset.mem_product.mpr
          ⟨ha_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_pred_of_lt hlt⟩⟩,
          by dsimp [w]; abel⟩)
      have hsum_eq : (∑ i : Fin (u + 1), b i • Fin.snoc v v_next i) = b_last • w := by
        rw [Fin.sum_univ_castSucc]
        ext j
        have hcoeff : ∀ i : Fin u, b (Fin.castSucc i) = -(b_last * a i) := fun i ↦ by
          dsimp [a]
          rw [mul_neg, mul_div_cancel₀ _ hlast, neg_neg]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, w, Pi.sub_apply]
        have hsum_neg : (∑ i : Fin u, b (Fin.castSucc i) * v i j) =
            -(b_last * ∑ i : Fin u, a i * v i j) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]; ring
        rw [hsum_neg]
        change -(b_last * _) + b_last * v_next j = b_last * (v_next j - _)
        ring
      rw [hsum_eq, show (Finset.univ.filter fun j : Fin T ↦ (b_last • w) j ≠ 0) =
        Finset.univ.filter fun j : Fin T ↦ w j ≠ 0 by ext j; simp [b_last, hlast]]
      exact hw_ge

private def tailLift {p k T : ℕ} (v : Fin k → Fin T → ZMod p) (i : Fin k) :
    (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ j : Fin T, v i j • LinearMap.proj ⟨k + j.1, by omega⟩

private lemma tailLift_single {p k T : ℕ} (v : Fin k → Fin T → ZMod p) (i : Fin k)
    (j : Fin T) : tailLift v i (Pi.single ⟨k + j.1, by omega⟩ (1 : ZMod p)) = v i j := by
  dsimp [tailLift]
  rw [LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ htj
    have hne : (⟨k + j.1, by omega⟩ : Fin (k + T)) ≠ ⟨k + t.1, by omega⟩ :=
      fun h ↦ htj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma tailLift_zmodSupport {p k T : ℕ} (v : Fin k → Fin T → ZMod p) (i : Fin k) :
    (tailLift v i).zmodSupport ⊆ Finset.univ.filter fun z : Fin (k + T) ↦ k ≤ z.1 := by
  intro z hz
  rw [mem_zmodSupport_iff, tailLift, LinearMap.sum_apply] at hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hlt
  push Not at hlt
  apply hz
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : (⟨k + j.1, by omega⟩ : Fin (k + T)) ≠ z :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [LinearMap.smul_apply, LinearMap.proj_apply, hne]

private lemma example4_isSeparated {p r k T : ℕ} [Fact p.Prime] (v : Fin k → Fin T → ZMod p)
    (hv : ∀ b : Fin k → ZMod p, b ≠ 0 →
      (Finset.univ.filter fun i : Fin k ↦ b i ≠ 0).card ≤ r - 1 →
      r ≤ (Finset.univ.filter fun j : Fin T ↦ (∑ i : Fin k, b i • v i) j ≠ 0).card)
    (φ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p)
    (hφ : ∀ (i : Fin k) (x : Fin (k + T) → ZMod p), φ i x = x ⟨i.1, by omega⟩ + tailLift v i x) :
    IsSeparated r φ := by
  rw [isSeparated_iff]
  intro b hb
  by_cases hwt : r ≤ (Finset.univ.filter fun i : Fin k ↦ b i ≠ 0).card
  · refine hwt.trans (Finset.card_le_card_of_injOn (fun i ↦ (⟨i.1, by omega⟩ : Fin (k + T)))
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)))
    rw [Finset.mem_coe, mem_zmodSupport_iff, LinearMap.sum_apply]
    have hψ0_self : tailLift v i (Pi.single ⟨i.1, by omega⟩ (1 : ZMod p)) = 0 :=
      not_ne_iff.mp ((mem_zmodSupport_iff _ _).not.mp fun hm ↦
        by have := (Finset.mem_filter.mp (tailLift_zmodSupport v i hm)).2; dsimp at this; omega)
    have hsum_i : (∑ m : Fin k, (b m • φ m) (Pi.single ⟨i.1, by omega⟩ (1 : ZMod p))) = b i := by
      rw [Finset.sum_eq_single i]
      · simp [hφ i, hψ0_self]
      · intro m _ hmi
        have hψ0 : tailLift v m (Pi.single ⟨i.1, by omega⟩ (1 : ZMod p)) = 0 :=
          not_ne_iff.mp ((mem_zmodSupport_iff _ _).not.mp fun hm ↦ by
            have := (Finset.mem_filter.mp (tailLift_zmodSupport v m hm)).2
            dsimp at this; omega)
        have hm_ne : (⟨m.1, by omega⟩ : Fin (k + T)) ≠ ⟨i.1, by omega⟩ :=
          fun h ↦ hmi (Fin.ext (by simpa using congrArg Fin.val h))
        simp [LinearMap.smul_apply, hφ m, hm_ne, hψ0]
      · intro h
        exact absurd (Finset.mem_univ i) h
    exact hsum_i ▸ (Finset.mem_filter.mp hi).2
  · push Not at hwt
    refine (hv b hb (Nat.le_pred_of_lt hwt)).trans
      (Finset.card_le_card_of_injOn (fun j ↦ (⟨k + j.1, by omega⟩ : Fin (k + T)))
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)))
    rw [Finset.mem_coe, mem_zmodSupport_iff, LinearMap.sum_apply]
    have hsum_j : (∑ i : Fin k, (b i • φ i)
        (Pi.single ⟨k + j.1, by omega⟩ (1 : ZMod p))) = (∑ i : Fin k, b i • v i) j := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hproj0 : (⟨i.1, by omega⟩ : Fin (k + T)) ≠ ⟨k + j.1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [LinearMap.smul_apply, hφ i, hproj0, tailLift_single]
    exact hsum_j ▸ (Finset.mem_filter.mp hj).2

private lemma example4_cubeDensity_tail_le {p k T : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (ψ φ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p)
    (hψ : ∀ i, (ψ i).zmodSupport ⊆ Finset.univ.filter fun z : Fin (k + T) ↦ k ≤ z.1)
    (hφ : ∀ (i : Fin k) (x : Fin (k + T) → ZMod p), φ i x = x ⟨i.1, by omega⟩ + ψ i x) :
    (2 : ℝ) ^ (-(T : ℤ)) ≤ Finset.cubeDensity ({0, 1} : Finset (ZMod p))
      (fun x ↦ ∀ i : Fin k, φ i x ∈ ({0, 1} : Finset (ZMod p))) := by
  let tail : Finset (Fin (k + T)) := Finset.univ.filter fun z : Fin (k + T) ↦ k ≤ z.1
  have htail_card : tail.card = T := by
    have hfl : tail = Finset.univ.filter fun z : Fin (k + T) ↦ k ≤ z.1 ∧ z.1 < k + T := by
      ext z; simp [tail]
    rw [hfl, card_filter_Ico_fin le_rfl]
    omega
  have hmono : Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ z ∈ tail, x z = 0) ≤
      Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x ↦ ∀ i : Fin k, φ i x ∈ ({0, 1} : Finset (ZMod p))) := by
    refine Finset.cubeDensity_mono fun x hx htail_x i ↦ ?_
    have hψx0 : ψ i x = 0 := by
      rw [← map_zero (ψ i)]
      exact eq_of_eqOn_zmodSupport (ψ i) fun z hz ↦ htail_x z (hψ i hz)
    simp only [hφ i, hψx0, add_zero]
    exact Fintype.mem_piFinset.mp hx _
  rw [cubeDensity_boolCube_forall_mem_zero (by omega), htail_card] at hmono
  exact hmono

/-- Whenever `p ≥ 3` is prime, `r ≥ 1`, `k ≥ 2 * r`, `T ≥ 2 * r`, and
`p ^ (2 * r) * (k * T) ^ r < p ^ T`, there exists a family `ψ` supported on `{k, ..., k + T - 1}`
such that `φ i = proj i + ψ i` is `r`-separated and `{0, 1} ^ (k + T)` satisfies
`∀ i, φ i x ∈ {0, 1}` with density at least `2 ^ (-T : ℤ)`. -/
theorem exists_example4_separated_forms {p r k T : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hr : 1 ≤ r)
    (hk : 2 * r ≤ k) (hT : 2 * r ≤ T) (hineq : p ^ (2 * r) * (k * T) ^ r < p ^ T) :
    ∃ ψ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p,
      (∀ i, (ψ i).zmodSupport ⊆ Finset.univ.filter fun z : Fin (k + T) ↦ k ≤ z.1) ∧
      (let φ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p :=
        fun i ↦ LinearMap.proj ⟨i.1, by omega⟩ + ψ i
      IsSeparated r φ ∧
        (2 : ℝ) ^ (-(T : ℤ)) ≤ Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x ↦ ∀ i : Fin k, φ i x ∈ ({0, 1} : Finset (ZMod p)))) := by
  obtain ⟨v, hv⟩ := exists_example4_vectors hr hk hT hineq k le_rfl
  refine ⟨tailLift v, tailLift_zmodSupport v, ?_, ?_⟩
  · exact example4_isSeparated v hv _ (fun _ _ ↦ by simp)
  · exact example4_cubeDensity_tail_le hp (tailLift v) _ (tailLift_zmodSupport v)
      (fun _ _ ↦ by simp)

/-- Whenever `p ≥ 3` is prime, `r ≥ 1`, `k ≥ 2 * r`, `T ≥ 2 * r`, and
`p ^ (2 * r) * (k * T) ^ r < p ^ T`, there exists an `r`-separated family
`φ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p` with
`cubeDensity {0, 1} (fun x ↦ ∀ i, φ i x ∈ {0, 1}) ≥ 2 ^ (-T : ℤ)`. -/
theorem exists_example4_cubeDensity_ge {p r k T : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hr : 1 ≤ r)
    (hk : 2 * r ≤ k) (hT : 2 * r ≤ T) (hineq : p ^ (2 * r) * (k * T) ^ r < p ^ T) :
    ∃ φ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p,
      IsSeparated r φ ∧
        (2 : ℝ) ^ (-(T : ℤ)) ≤ Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x ↦ ∀ i : Fin k, φ i x ∈ ({0, 1} : Finset (ZMod p))) := by
  obtain ⟨_, _, hsep, hdens⟩ := exists_example4_separated_forms hp hr hk hT hineq
  exact ⟨_, hsep, hdens⟩

/-- For any prime `p ≥ 3`, `r ≥ 1`, and `ε > 0`, eventually as `k → ∞` there exist `T` and an
`r`-separated family `φ` such that
`cubeDensity {0, 1} (fun x ↦ ∀ i, φ i x ∈ {0, 1}) ≥ k ^ (-((1 + ε) * log 2 / log p) * r)`. -/
theorem eventually_exists_example4_cubeDensity_ge_rpow {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ (T : ℕ) (φ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p),
        IsSeparated r φ ∧
          (k : ℝ) ^ (-((1 + ε) * Real.log 2 / Real.log p) * (r : ℝ)) ≤
            Finset.cubeDensity ({0, 1} : Finset (ZMod p))
              (fun x ↦ ∀ i : Fin k, φ i x ∈ ({0, 1} : Finset (ZMod p))) := by
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := (1 + ε) * (r : ℝ) / Real.log p
  have hc_pos : 0 < c := by positivity
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have htend : Filter.Tendsto (fun k : ℕ ↦ Real.log k) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_o : ∀ᶠ k : ℕ in Filter.atTop, Real.log (Real.log k) ≤ (ε / 2) * Real.log k := by
    filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto htend).bound
      (by positivity : 0 < ε / 2), htend.eventually_ge_atTop 1] with k hk_o hk_1
    dsimp at hk_o
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at hk_o
    exact hk_o
  filter_upwards [(Filter.eventually_ge_atTop (2 * r)).and (Filter.eventually_ge_atTop 2),
    (htend.const_mul_atTop hc_pos).eventually_ge_atTop ((2 * r : ℕ) : ℝ),
    (htend.const_mul_atTop (by positivity : 0 < (ε / 2) * (r : ℝ))).eventually_gt_atTop
      ((r : ℝ) * Real.log c + (2 * (r : ℝ) + 1) * Real.log p), hev_o]
    with k ⟨hk2r, hk2⟩ hT_ge hlog_big ho_log
  let T : ℕ := Nat.floor (c * Real.log k)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hT_ge_nat : 2 * r ≤ T := Nat.le_floor hT_ge
  have hT_posR : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hT_ge_nat)
  have hT_le : (T : ℝ) ≤ c * Real.log k := Nat.floor_le (mul_nonneg hc_pos.le hlogk_pos.le)
  have hc_lt : c * Real.log k < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogT_le : Real.log T ≤ Real.log c + Real.log (Real.log k) :=
    (Real.log_le_log hT_posR hT_le).trans_eq (Real.log_mul hc_pos.ne' hlogk_pos.ne')
  have hlog_ineq :
      Real.log ((p : ℝ) ^ (2 * r) * ((k : ℝ) * (T : ℝ)) ^ r) < Real.log ((p : ℝ) ^ T) := by
    have hp_pos : (0 : ℝ) < p := by positivity
    rw [Real.log_mul (pow_pos hp_pos _).ne' (pow_pos (mul_pos hk_pos hT_posR) _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul hk_pos.ne' hT_posR.ne']
    have hT_mul : (1 + ε) * (r : ℝ) * Real.log k - Real.log p < (T : ℝ) * Real.log p := by
      have h1 : (c * Real.log k - 1) * Real.log p < (T : ℝ) * Real.log p :=
        mul_lt_mul_of_pos_right (by linarith) hlogp
      have h2 : (c * Real.log k - 1) * Real.log p =
          (1 + ε) * (r : ℝ) * Real.log k - Real.log p := by
        dsimp [c]
        field_simp [hlogp.ne']
      linarith
    have hlog_r_le : (r : ℝ) * Real.log (Real.log k) ≤ (ε / 2) * (r : ℝ) * Real.log k :=
      (mul_le_mul_of_nonneg_left ho_log hr_pos.le).trans_eq (by ring)
    push_cast
    nlinarith
  have hineq : p ^ (2 * r) * (k * T) ^ r < p ^ T := by
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_ineq
  obtain ⟨φ, hsep, hdens⟩ := exists_example4_cubeDensity_ge hp hr hk2r hT_ge_nat hineq
  refine ⟨T, φ, hsep, le_trans ?_ hdens⟩
  have hmul2 :
      (T : ℝ) * Real.log 2 ≤ ((1 + ε) * Real.log 2 / Real.log p) * (r : ℝ) * Real.log k :=
    (mul_le_mul_of_nonneg_right hT_le hlog2.le).trans_eq (by dsimp [c]; ring)
  calc (k : ℝ) ^ (-((1 + ε) * Real.log 2 / Real.log p) * (r : ℝ))
      = Real.exp (Real.log k * (-((1 + ε) * Real.log 2 / Real.log p) * (r : ℝ))) :=
          Real.rpow_def_of_pos hk_pos _
    _ ≤ Real.exp (-(T : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = (2 : ℝ) ^ (-(T : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
          ← Real.exp_neg]
        ring_nf

end PowerLowerBound

/-! ### Full-Span Surjectivity on the Zero-Tail Slice and Sparse-Coefficient Bounds -/

section SpanRemark

private lemma exists_boolCube_sum_eq {p : ℕ} :
    ∀ {m : ℕ} (c : Fin m → ZMod p) {y : ZMod p},
      y ∈ ∑ i : Fin m, c i • ({0, 1} : Finset (ZMod p)) →
      ∃ s : Fin m → ZMod p, (∀ i, s i ∈ ({0, 1} : Finset (ZMod p))) ∧ ∑ i, c i * s i = y
  | 0, _, y, hy => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_zero] at hy
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hy]⟩
  | m + 1, c, y, hy => by
    rw [Fin.sum_univ_castSucc] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨s₁, hs₁, hsum₁⟩ := exists_boolCube_sum_eq (fun i ↦ c (Fin.castSucc i)) hy₁
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_smul_finset.mp hy₂
    refine ⟨Fin.snoc (α := fun _ ↦ ZMod p) s₁ s₂,
      Fin.lastCases (by simpa using hs₂) (fun k ↦ by simpa using hs₁ k), ?_⟩
    have hcongr : (∑ k : Fin m, c (Fin.castSucc k) *
          Fin.snoc (α := fun _ ↦ ZMod p) s₁ s₂ (Fin.castSucc k)) =
        ∑ k : Fin m, c (Fin.castSucc k) * s₁ k := Finset.sum_congr rfl fun k _ ↦ by simp
    rw [Fin.sum_univ_castSucc, hcongr, hsum₁]
    simp [smul_eq_mul]

/-- For prime `3 ≤ p` and any family `φ i = proj i + ψ i` with `ψ i` supported inside
`𝒯 = {k, ..., k + T - 1}`, every linear combination `∑ i, a i • φ i` having at least `p - 1`
nonzero coefficients maps `{x ∈ {0, 1} ^ (k + T) | ∀ z ∈ 𝒯, x z = 0}` surjectively onto
`ZMod p`. -/
theorem example4_tail_surjective_on_boolCube {p k T : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (ψ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p)
    (hψ : ∀ i, (ψ i).zmodSupport ⊆ Finset.univ.filter fun z : Fin (k + T) ↦ k ≤ z.1)
    {a : Fin k → ZMod p} (ha : p - 1 ≤ (Finset.univ.filter fun i : Fin k ↦ a i ≠ 0).card) :
    let φ : Fin k → (Fin (k + T) → ZMod p) →ₗ[ZMod p] ZMod p :=
      fun i ↦ LinearMap.proj ⟨i.1, by omega⟩ + ψ i
    let tail : Finset (Fin (k + T)) := Finset.univ.filter fun z : Fin (k + T) ↦ k ≤ z.1
    ∀ y : ZMod p,
      ∃ x ∈ Fintype.piFinset (fun _ : Fin (k + T) ↦ ({0, 1} : Finset (ZMod p))),
        (∀ z ∈ tail, x z = 0) ∧ (∑ i : Fin k, a i • φ i) x = y := by
  classical
  intro φ tail y
  let J : Finset (Fin k) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hJ_ge : p - 1 ≤ J.card := ha
  let e : J ≃ Fin J.card := J.equivFin
  let c : Fin J.card → ZMod p := fun t ↦ a (e.symm t).1
  have hc : ∀ t, c t ≠ 0 := fun t ↦ (Finset.mem_filter.mp (e.symm t).2).2
  let sumset : Finset (ZMod p) := ∑ t : Fin J.card, c t • ({0, 1} : Finset (ZMod p))
  have hcd := Finset.card_sum_smul_ge_cauchy_davenport
    (S := ({0, 1} : Finset (ZMod p))) ⟨0, by simp⟩ c hc
  rw [card_boolCube_alphabet (by omega), show 2 - 1 = 1 from rfl, mul_one] at hcd
  have hcard_ge : p ≤ sumset.card :=
    (Nat.min_eq_left (by omega : p ≤ J.card + 1)).symm.trans_le hcd
  have hsum_univ : sumset = Finset.univ := Finset.eq_univ_of_card sumset (by
    rw [ZMod.card]
    exact le_antisymm (by simpa [ZMod.card] using Finset.card_le_univ sumset) hcard_ge)
  obtain ⟨s, hs_mem, hs_sum⟩ := exists_boolCube_sum_eq c (hsum_univ ▸ Finset.mem_univ y)
  let x : Fin (k + T) → ZMod p := fun z ↦
    if hz : z.1 < k then
      if hi : (⟨z.1, hz⟩ : Fin k) ∈ J then s (e ⟨⟨z.1, hz⟩, hi⟩) else 0
    else 0
  have htail_x : ∀ z ∈ tail, x z = 0 := fun z hz ↦ by
    have hnk : ¬ z.1 < k := Nat.not_lt.mpr (Finset.mem_filter.mp hz).2
    simp [x, hnk]
  refine ⟨x, Fintype.mem_piFinset.mpr fun z ↦ by
    dsimp [x]; split_ifs <;> [exact hs_mem _; simp; simp], htail_x, ?_⟩
  have hψ0 : ∀ i : Fin k, ψ i x = 0 := fun i ↦ by
    rw [← map_zero (ψ i)]
    exact eq_of_eqOn_zmodSupport (ψ i) fun z hz ↦ htail_x z (hψ i hz)
  rw [LinearMap.sum_apply]
  calc ∑ i : Fin k, (a i • φ i) x = ∑ i : Fin k, a i * x ⟨i.1, by omega⟩ :=
        Finset.sum_congr rfl fun i _ ↦ by simp [φ, hψ0 i]
    _ = ∑ i ∈ J, a i * x ⟨i.1, by omega⟩ := (Finset.sum_subset (Finset.subset_univ J)
        fun i _ hi ↦ by simp [not_ne_iff.mp (by simpa [J] using hi)]).symm
    _ = ∑ i ∈ J.attach, a i.1 * x ⟨i.1.1, by omega⟩ := (Finset.sum_attach J _).symm
    _ = ∑ i : J, a i.1 * s (e i) := Finset.sum_congr rfl fun i _ ↦ by
        dsimp [x]; simp only [i.1.isLt, ↓reduceDIte, i.2]; rfl
    _ = ∑ t : Fin J.card, c t * s t := Fintype.sum_equiv e _ _ fun i ↦ by simp [c]
    _ = y := hs_sum

/-- Exact count of coefficient tuples `a : Fin k → ZMod p` over a prime field `ZMod p` having at
most `p - 2` nonzero entries. -/
theorem card_coeff_support_le_p_sub_two_eq {p k : ℕ} [Fact p.Prime] :
    ((Finset.univ : Finset (Fin k → ZMod p)).filter fun a ↦
        (Finset.univ.filter fun i : Fin k ↦ a i ≠ 0).card ≤ p - 2).card =
      ∑ j ∈ Finset.range (p - 1), (p - 1) ^ j * k.choose j := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h : (p - 2) + 1 = p - 1 := by omega
  simpa [h] using card_filter_support_le (p := p) (m := k) (b := p - 2)

/-- Upper bound `≤ p ^ p * k.choose (p - 1)` on the number of coefficient tuples
`a : Fin k → ZMod p` having at most `p - 2` nonzero entries whenever `p - 1 ≤ k` (and in
particular whenever `2 * (p - 1) ≤ k`). -/
theorem card_coeff_support_le_p_sub_two_le {p k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hk : p - 1 ≤ k) :
    ((Finset.univ : Finset (Fin k → ZMod p)).filter fun a ↦
        (Finset.univ.filter fun i : Fin k ↦ a i ≠ 0).card ≤ p - 2).card ≤
      p ^ p * k.choose (p - 1) := by
  rw [card_coeff_support_le_p_sub_two_eq]
  exact (sum_pow_mul_choose_le (by omega) hk le_rfl).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

end SpanRemark

end Papers.arxiv_2405_04391
