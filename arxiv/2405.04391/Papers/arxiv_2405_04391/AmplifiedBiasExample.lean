module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2405_04391.AddedConditionExamples

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditioning Bias Amplification Example (`arXiv:2405.04391v1`, Section 2.1, Example 3)

This module formalizes Example 3 in Section 2.1 (`lines 212–218`) of Thomas Karam, *On small
densities defined without pseudorandomness* (`arXiv:2405.04391v1`), over prime fields `ZMod p`
(`p ≥ 3`) under standard Lean axioms:

1. **Disjoint block linear forms (`example3Psi`, `example3Phi`, `example3New`)**: For `i ∈ Fin k`,
   `example3Psi p r k n j` sums coordinate projections over `[j * r, (j + 1) * r)`,
   `example3Phi p r k n i = ψ₀ + ψ_{i + 1}`, and `example3New p r k n = ψ₀` satisfies
   `r ≤ (example3New p r k n - ∑ i, a i • example3Phi p r k n i).zmodSupport.card` for every
   `a : Fin k → ZMod p` when `(k + 1) * r ≤ n`.
2. **Common Boolean-cube distribution (`example3Dist`)**: Each `ψ_i` has identical Boolean-cube
   distribution `example3Dist p r`, which is strictly positive when `p - 1 ≤ r`, sums to `1`, and
   is non-constant on `ZMod p` for every odd prime `p ≥ 3` because `p` does not divide `2 ^ r`.
3. **Bias amplification (`example3MaxSet`, `example3_maxSet_exp_rate`,
   `example3_maxSet_tendsto_one`, `example3MinSet`, `example3_minSet_tendsto_zero`)**:
   Conditioning on `∀ i, example3Phi p r k n i x = u` factorizes the joint density via
   `example3_cubeDensity_prod_eq` and amplifies the probability of the maximizer set
   `example3MaxSet p r u` (`≠ Finset.univ`) exponentially to `1` as `k → ∞`, whereas the
   minimizer set `example3MinSet p r u` has conditional ratio tending to `0`.

## Main declarations

* `Papers.arxiv_2405_04391.example3Psi`, `Papers.arxiv_2405_04391.example3Psi_def`,
  `Papers.arxiv_2405_04391.example3Psi_apply`, `Papers.arxiv_2405_04391.example3Phi`,
  `Papers.arxiv_2405_04391.example3Phi_def`, `Papers.arxiv_2405_04391.example3Phi_apply`,
  `Papers.arxiv_2405_04391.example3New`, `Papers.arxiv_2405_04391.example3New_def`,
  `Papers.arxiv_2405_04391.example3New_apply`,
  `Papers.arxiv_2405_04391.example3_zmodSupport_sub_ge`: Example 3 linear forms and last-form
  `r`-separation lower bound.
* `Papers.arxiv_2405_04391.example3Dist`, `Papers.arxiv_2405_04391.example3Dist_def`,
  `Papers.arxiv_2405_04391.example3Dist_eq_cubeDensity_psi`,
  `Papers.arxiv_2405_04391.example3Dist_pos`,
  `Papers.arxiv_2405_04391.example3Dist_sum_eq_one`,
  `Papers.arxiv_2405_04391.example3Dist_not_const`: common Boolean-cube distribution of `ψ_i`
  and non-uniformity for odd primes.
* `Papers.arxiv_2405_04391.example3_cubeDensity_prod_eq`,
  `Papers.arxiv_2405_04391.example3_cubeDensity_phi_and_new`,
  `Papers.arxiv_2405_04391.example3_cubeDensity_phi`,
  `Papers.arxiv_2405_04391.example3MaxSet`, `Papers.arxiv_2405_04391.mem_example3MaxSet_iff`,
  `Papers.arxiv_2405_04391.example3MaxSet_ne_univ`,
  `Papers.arxiv_2405_04391.example3_maxSet_exp_rate`,
  `Papers.arxiv_2405_04391.example3_maxSet_tendsto_one`,
  `Papers.arxiv_2405_04391.example3MinSet`, `Papers.arxiv_2405_04391.mem_example3MinSet_iff`,
  `Papers.arxiv_2405_04391.example3_minSet_tendsto_zero`: product factorization, maximizer
  exponential amplification to `1`, and minimizer counterexample tending to `0`.

## Source correspondence

* Section 2.1, Example 3 (`lines 212–218` of `arXiv:2405.04391v1`) ↔ `example3Psi`,
  `example3Phi`, `example3New`, `example3_zmodSupport_sub_ge`, `example3Dist`,
  `example3Dist_not_const`, `example3_cubeDensity_prod_eq`, `example3MaxSet`,
  `example3_maxSet_exp_rate`, `example3_maxSet_tendsto_one`.

## Formalization Notes

* **Section 2.1, Example 3 (`line 218`, `arXiv:2405.04391v1`)**: The text defines `E` as the
  set of `y ∈ 𝔽_p` minimizing `D(u - y)`, which drives the conditional ratio to `0` as `k → ∞`
  (`example3_minSet_tendsto_zero`). Replacing minimizers with maximizers (`example3MaxSet`)
  yields the intended exponential convergence to `1` (`example3_maxSet_exp_rate`,
  `example3_maxSet_tendsto_one`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_04391

open Function LinearMap
open scoped BigOperators Topology

/-! ### Disjoint Coordinate-Block Linear Forms and Last-Form Separation -/

section Example3Forms

/-- Disjoint coordinate-block sum `ψᵢ` of length `r` over `[i * r, (i + 1) * r)` for
`i : Fin (k + 1)`. -/
def example3Psi (p r k n : ℕ) (i : Fin (k + 1)) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  blockProjSum p n (i.1 * r) ((i.1 + 1) * r)

/-- Definitional unfolding of `example3Psi`. -/
theorem example3Psi_def (p r k n : ℕ) (i : Fin (k + 1)) :
    example3Psi p r k n i = blockProjSum p n (i.1 * r) ((i.1 + 1) * r) := by rfl

/-- Evaluation of `example3Psi` on a vector `x : Fin n → ZMod p`. -/
@[simp]
theorem example3Psi_apply (p r k n : ℕ) (i : Fin (k + 1)) (x : Fin n → ZMod p) :
    example3Psi p r k n i x =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
        (fun j ↦ i.1 * r ≤ j.1 ∧ j.1 < (i.1 + 1) * r), x j := by
  rw [example3Psi_def, blockProjSum_apply]

/-- Shared-block sum linear form `φᵢ = ψ₀ + ψ_{i + 1}` for `i : Fin k`. -/
def example3Phi (p r k n : ℕ) (i : Fin k) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  example3Psi p r k n 0 + example3Psi p r k n i.succ

/-- Definitional unfolding of `example3Phi`. -/
theorem example3Phi_def (p r k n : ℕ) (i : Fin k) :
    example3Phi p r k n i = example3Psi p r k n 0 + example3Psi p r k n i.succ := by rfl

/-- Evaluation of `example3Phi` on a vector `x : Fin n → ZMod p`. -/
@[simp]
theorem example3Phi_apply (p r k n : ℕ) (i : Fin k) (x : Fin n → ZMod p) :
    example3Phi p r k n i x = example3Psi p r k n 0 x + example3Psi p r k n i.succ x := by
  rw [example3Phi_def, LinearMap.add_apply]

/-- Initial block linear form `φ_new = ψ₀` over `[0, r)`. -/
def example3New (p r k n : ℕ) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  example3Psi p r k n 0

/-- Definitional unfolding of `example3New`. -/
theorem example3New_def (p r k n : ℕ) :
    example3New p r k n = example3Psi p r k n 0 := by rfl

/-- Evaluation of `example3New` on a vector `x : Fin n → ZMod p`. -/
@[simp]
theorem example3New_apply (p r k n : ℕ) (x : Fin n → ZMod p) :
    example3New p r k n x = example3Psi p r k n 0 x := by
  rw [example3New_def]

/-- For prime `p` and `(k + 1) * r ≤ n`, every linear combination
`example3New p r k n - ∑ i, a i • example3Phi p r k n i` has coordinate support size at least
`r`. -/
theorem example3_zmodSupport_sub_ge {p r k n : ℕ} [Fact p.Prime] (hkn : (k + 1) * r ≤ n)
    (a : Fin k → ZMod p) :
    r ≤ (example3New p r k n - ∑ i, a i • example3Phi p r k n i).zmodSupport.card := by
  by_cases ha : ∃ i : Fin k, a i ≠ 0
  · obtain ⟨i, hai⟩ := ha
    let I : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ i.succ.1 * r ≤ j.1 ∧ j.1 < (i.succ.1 + 1) * r
    have hhi : (i.succ.1 + 1) * r ≤ n :=
      (Nat.mul_le_mul_right r (by have := i.succ.isLt; omega)).trans hkn
    have hI_card : I.card = r := by
      rw [card_filter_Ico_fin hhi, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    refine hI_card.symm.trans_le (Finset.card_le_card fun j hj ↦ ?_)
    rw [mem_zmodSupport_iff, LinearMap.sub_apply, LinearMap.sum_apply]
    have hj_b := (Finset.mem_filter.mp hj).2
    have hrj : r ≤ j.1 := le_trans (Nat.le_mul_of_pos_left r (by simp)) hj_b.1
    have hm0 : ¬ (0 ≤ j.1 ∧ j.1 < r) := by omega
    have hterm : ∀ m : Fin k, (a m • example3Phi p r k n m) (Pi.single j (1 : ZMod p)) =
        if m = i then a i else 0 := fun m ↦ by
      rw [LinearMap.smul_apply, example3Phi_def, LinearMap.add_apply, example3Psi_def,
        example3Psi_def, blockProjSum_single, blockProjSum_single, smul_eq_mul]
      simp only [Fin.val_zero, zero_mul, zero_add, one_mul, hm0, ↓reduceIte]
      by_cases hmi : m = i
      · subst hmi
        have hjm : (m.1 + 1) * r ≤ j.1 ∧ j.1 < (m.1 + 1 + 1) * r := by
          simpa [Fin.val_succ] using hj_b
        simp [Fin.val_succ, hjm]
      · have hdisj : ¬ ((m.1 + 1) * r ≤ j.1 ∧ j.1 < (m.1 + 1 + 1) * r) := by
          rcases Nat.lt_or_gt_of_ne (fun h ↦ hmi (Fin.ext h)) with h | h
          · have := Nat.mul_le_mul_right r (show m.1 + 1 + 1 ≤ i.succ.1 by
              simp only [Fin.val_succ]; omega)
            omega
          · have := Nat.mul_le_mul_right r (show i.succ.1 + 1 ≤ m.1 + 1 by
              simp only [Fin.val_succ]; omega)
            omega
        simp only [Fin.val_succ, hdisj, ↓reduceIte, mul_zero, hmi]
    rw [example3New_def, example3Psi_def, blockProjSum_single]
    simp only [Fin.val_zero, zero_mul, zero_add, one_mul, hm0, ↓reduceIte]
    simp_rw [hterm]
    rw [zero_sub, Finset.sum_ite_eq' Finset.univ i (fun _ ↦ a i)]
    simpa using neg_ne_zero.mpr hai
  · push Not at ha
    rw [Finset.sum_eq_zero (fun i _ ↦ by simp [ha i]), sub_zero, example3New_def,
      example3Psi_def, zmodSupport_blockProjSum,
      card_filter_Ico_fin ((Nat.mul_le_mul_right r (by omega)).trans hkn),
      Fin.val_zero, zero_mul, zero_add, one_mul, Nat.sub_zero]

end Example3Forms

/-! ### Common Boolean-Cube Distribution `example3Dist` and Non-Uniformity -/

section Example3Dist

/-- The common probability mass function `D(v)` on `{0, 1} ^ r` of `∑ j : Fin r, y j`. -/
noncomputable def example3Dist (p r : ℕ) (v : ZMod p) : ℝ :=
  Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun y : Fin r → ZMod p ↦ ∑ j : Fin r, y j = v)

/-- Definitional unfolding of `example3Dist`. -/
theorem example3Dist_def (p r : ℕ) (v : ZMod p) :
    example3Dist p r v =
      Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun y : Fin r → ZMod p ↦ ∑ j : Fin r, y j = v) := by rfl

/-- For every `i : Fin (k + 1)` and `n ≥ (k + 1) * r`, the cube density of `{x | ψᵢ x = v}` in
`{0, 1} ^ n` equals `example3Dist p r v`. -/
theorem example3Dist_eq_cubeDensity_psi {p r k n : ℕ} (hp : 2 ≤ p) (hkn : (k + 1) * r ≤ n)
    (i : Fin (k + 1)) (v : ZMod p) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p))
      (fun x : Fin n → ZMod p ↦ example3Psi p r k n i x = v) = example3Dist p r v := by
  classical
  let S : Finset (ZMod p) := {0, 1}
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i.1 * r ≤ j.1 ∧ j.1 < (i.1 + 1) * r
  have hir : (i.1 + 1) * r ≤ n := (Nat.mul_le_mul_right r (by have := i.isLt; omega)).trans hkn
  have hI_card : I.card = r := by
    rw [card_filter_Ico_fin hir, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  let J := {m : Fin n // m ∉ I}
  let f : (Fin r → ZMod p) × (J → ZMod p) → (Fin n → ZMod p) := fun yz m ↦
    if hm : i.1 * r ≤ m.1 ∧ m.1 < (i.1 + 1) * r then
      yz.1 ⟨m.1 - i.1 * r, by rw [add_mul, one_mul] at hm; omega⟩
    else yz.2 ⟨m, by simp [I, hm]⟩
  have hcard : ((Fintype.piFinset fun _ : Fin n ↦ S).filter
        (fun x ↦ example3Psi p r k n i x = v)).card =
      ((Fintype.piFinset fun _ : Fin r ↦ S).filter (fun y ↦ ∑ j : Fin r, y j = v)).card *
        (Fintype.piFinset fun _ : J ↦ S).card := by
    rw [← Finset.card_product]
    refine (Finset.card_bij (fun yz _ ↦ f yz) ?_ ?_ ?_).symm
    · rintro ⟨y, z⟩ hyz
      rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
      rcases Finset.mem_filter.mp hy with ⟨hyS, hy_sum⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun m ↦ ?_, ?_⟩
      · dsimp [f]
        split_ifs <;> [exact Fintype.mem_piFinset.mp hyS _; exact Fintype.mem_piFinset.mp hz _]
      · rw [example3Psi_apply]
        change ∑ m ∈ I, f (y, z) m = v
        rw [sum_filter_Ico_eq hir (f (y, z))]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hy_sum
        have hj := j.isLt
        dsimp [f]
        simp only [Nat.le_add_right, show i.1 * r + j.1 < (i.1 + 1) * r by
          rw [add_mul, one_mul]; omega, and_self, ↓reduceDIte]
        congr 1
        exact Fin.ext (by simp)
    · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ h
      refine Prod.ext (funext fun j ↦ ?_) (funext fun ⟨m, hm⟩ ↦ ?_)
      · have hj := j.isLt
        have hpos : i.1 * r ≤ i.1 * r + j.1 ∧ i.1 * r + j.1 < (i.1 + 1) * r :=
          ⟨Nat.le_add_right _ _, by rw [add_mul, one_mul]; omega⟩
        have h1 := congrFun h ⟨i.1 * r + j.1, lt_of_lt_of_le hpos.2 hir⟩
        dsimp [f] at h1
        simp only [hpos] at h1
        simpa using h1
      · have hneg : ¬ (i.1 * r ≤ m.1 ∧ m.1 < (i.1 + 1) * r) :=
          fun hc ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have h2 := congrFun h m
        dsimp [f] at h2
        simpa [hneg] using h2
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hx_sum⟩
      rw [example3Psi_apply] at hx_sum
      refine ⟨(fun j ↦ x ⟨i.1 * r + j.1, lt_of_lt_of_le (by
        have := j.isLt; rw [add_mul, one_mul]; omega) hir⟩, fun m ↦ x m.1),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦
          Fintype.mem_piFinset.mp hxS _, (sum_filter_Ico_eq hir x).symm.trans hx_sum⟩,
          Fintype.mem_piFinset.mpr fun _ ↦ Fintype.mem_piFinset.mp hxS _⟩, ?_⟩
      ext m
      dsimp [f]
      split_ifs with hm
      · congr 1; exact Fin.ext (by dsimp; omega)
      · rfl
  have hpi_J : (Fintype.piFinset fun _ : J ↦ S).card = S.card ^ (n - r) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin, hI_card]
  rw [Finset.cubeDensity_def, example3Dist_def, Finset.cubeDensity_def, hcard, hpi_J,
    Nat.cast_mul, Nat.cast_pow]
  have hScard : (S.card : ℝ) = 2 := by exact_mod_cast card_boolCube_alphabet hp
  have hrn : r ≤ n := le_trans (Nat.le_mul_of_pos_left r (Nat.succ_pos k)) hkn
  have hpow : (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hrn]
  rw [hScard]
  field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
  rw [mul_assoc, hpow, mul_comm]

/-- When `r ≥ p - 1`, `example3Dist p r v > 0` for every `v : ZMod p`. -/
theorem example3Dist_pos {p r : ℕ} [Fact p.Prime] (hr : p - 1 ≤ r) (v : ZMod p) :
    0 < example3Dist p r v := by
  classical
  rw [example3Dist_def, Finset.cubeDensity_def]
  refine div_pos ?_ (pow_pos (by
    rw [card_boolCube_alphabet (Fact.out : p.Prime).two_le]; norm_num) r)
  rw [Nat.cast_pos, Finset.card_pos]
  refine ⟨fun j ↦ if j.1 < v.val then 1 else 0, Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun j ↦ by split_ifs <;> simp, ?_⟩⟩
  have hv_le : v.val ≤ r := by have := ZMod.val_lt v; omega
  have hf : (Finset.univ : Finset (Fin r)).filter (fun j : Fin r ↦ j.1 < v.val) =
      Finset.univ.filter (fun j : Fin r ↦ 0 ≤ j.1 ∧ j.1 < v.val) := by ext j; simp
  calc
    ∑ j : Fin r, (if j.1 < v.val then (1 : ZMod p) else 0)
        = (((Finset.univ : Finset (Fin r)).filter (fun j ↦ j.1 < v.val)).card : ZMod p) := by
          simp
    _ = (v.val : ZMod p) := by rw [hf, card_filter_Ico_fin hv_le, Nat.sub_zero]
    _ = v := ZMod.natCast_zmod_val v

/-- The probability mass function `example3Dist p r` sums to `1` over `ZMod p`. -/
theorem example3Dist_sum_eq_one {p r : ℕ} [NeZero p] :
    ∑ v : ZMod p, example3Dist p r v = 1 := by
  classical
  simp_rw [example3Dist_def]
  exact (Finset.sum_congr rfl fun v _ ↦ Finset.cubeDensity_congr
    (P := fun y ↦ ∑ j : Fin r, y j = v)
    (Q := fun y ↦ True ∧ ∑ j : Fin r, y j = v) (fun _ _ ↦ by simp)).trans <|
    (Finset.cubeDensity_eq_sum_filter _ _ _).symm.trans (Finset.cubeDensity_true ⟨0, by simp⟩)

/-- For any odd prime `p ≥ 3` and any `r : ℕ`, `example3Dist p r` is not constant. -/
theorem example3Dist_not_const {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ¬ ∀ u v : ZMod p, example3Dist p r u = example3Dist p r v := by
  classical
  intro hconst
  have heq : ∑ _v : ZMod p, example3Dist p r 0 = 1 :=
    (Finset.sum_congr rfl fun v _ ↦ (hconst v 0).symm).trans example3Dist_sum_eq_one
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at heq
  let c : ℕ := ((Fintype.piFinset fun _ : Fin r ↦ ({0, 1} : Finset (ZMod p))).filter
      fun y : Fin r → ZMod p ↦ ∑ j : Fin r, y j = 0).card
  rw [show example3Dist p r 0 = (c : ℝ) / (2 : ℝ) ^ r by
    rw [example3Dist_def, Finset.cubeDensity_def, card_boolCube_alphabet (by omega)]
    norm_num; rfl] at heq
  have hmul : (p : ℝ) * (c : ℝ) = (2 : ℝ) ^ r := by
    have h2 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    field_simp [h2] at heq
    exact heq
  have hnat : p * c = 2 ^ r := by exact_mod_cast hmul
  exact absurd (Nat.le_of_dvd (by decide) ((Fact.out : p.Prime).dvd_of_dvd_pow ⟨c, hnat.symm⟩))
    (by omega)

end Example3Dist

/-! ### Product Factorization and Conditional Bias Amplification -/

section Example3Amplification

/-- Product factorization on `{0, 1} ^ n` for `3 ≤ p` and `(k + 1) * r ≤ n`:
`cubeDensity {0, 1} (fun x ↦ example3New p r k n x = y ∧ ∀ i, example3Phi p r k n i x = u)`
equals `example3Dist p r y * example3Dist p r (u - y) ^ k`. -/
theorem example3_cubeDensity_prod_eq {p r k n : ℕ} (hp : 3 ≤ p) (hkn : (k + 1) * r ≤ n)
    (y u : ZMod p) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x : Fin n → ZMod p ↦
          example3New p r k n x = y ∧ ∀ i : Fin k, example3Phi p r k n i x = u) =
      example3Dist p r y * example3Dist p r (u - y) ^ k := by
  let S : Finset (ZMod p) := {0, 1}
  let T : Fin (k + 1) → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun m : Fin n ↦ j.1 * r ≤ m.1 ∧ m.1 < (j.1 + 1) * r
  have hT : Pairwise (Disjoint on T) := fun j₁ j₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_filter]
    intro m _ hm₁ hm₂
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
    · have := Nat.mul_le_mul_right r (show j₁.1 + 1 ≤ j₂.1 by omega); omega
    · have := Nat.mul_le_mul_right r (show j₂.1 + 1 ≤ j₁.1 by omega); omega
  let P : Fin (k + 1) → (Fin n → ZMod p) → Prop :=
    Fin.cases (fun x ↦ example3Psi p r k n 0 x = y)
      (fun i x ↦ example3Psi p r k n i.succ x = u - y)
  have hcongr : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      (example3New p r k n x = y ∧ ∀ i : Fin k, example3Phi p r k n i x = u) ↔
        ∀ j : Fin (k + 1), P j x := fun x _ ↦ by
    rw [Fin.forall_fin_succ]
    refine ⟨fun ⟨hy, hφ⟩ ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨hy, hψ⟩ ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · rw [example3New_apply] at hy; exact hy
    · have h1 := hφ i
      rw [example3Phi_apply] at h1
      rw [example3New_apply] at hy
      rw [hy] at h1
      exact eq_sub_of_add_eq' h1
    · rw [example3New_apply]; exact hy
    · have hψi : example3Psi p r k n i.succ x = u - y := hψ i
      have hy0 : example3Psi p r k n 0 x = y := hy
      rw [example3Phi_apply, hy0, hψi]
      ring
  have hdep : ∀ j : Fin (k + 1), ∀ x₁ x₂ : Fin n → ZMod p,
      (∀ m ∈ T j, x₁ m = x₂ m) → (P j x₁ ↔ P j x₂) := by
    have hpsi : ∀ j : Fin (k + 1), ∀ x₁ x₂ : Fin n → ZMod p, (∀ m ∈ T j, x₁ m = x₂ m) →
        example3Psi p r k n j x₁ = example3Psi p r k n j x₂ := fun j _ _ hx ↦ by
      simp only [example3Psi_apply]
      exact Finset.sum_congr rfl fun m hm ↦ hx m hm
    refine Fin.cases (fun x₁ x₂ hx ↦ ?_) (fun i x₁ x₂ hx ↦ ?_) <;>
      [have heq := hpsi 0 x₁ x₂ hx; have heq := hpsi i.succ x₁ x₂ hx] <;>
      · simp only [P, Fin.cases_zero, Fin.cases_succ]; rw [heq]
  rw [Finset.cubeDensity_congr hcongr,
    Finset.cubeDensity_forall_eq_prod ⟨0, by simp [S]⟩ T hT P hdep, Fin.prod_univ_succ]
  have hd0 : Finset.cubeDensity S (P 0) = example3Dist p r y := by
    simpa [P] using example3Dist_eq_cubeDensity_psi (by omega) hkn 0 y
  have hdi : ∀ i : Fin k, Finset.cubeDensity S (P i.succ) = example3Dist p r (u - y) := fun i ↦ by
    simpa [P] using example3Dist_eq_cubeDensity_psi (by omega) hkn i.succ (u - y)
  simp [hd0, hdi]

/-- Joint Boolean-cube density of `(∀ i, example3Phi p r k n i x = u) ∧ example3New p r k n x ∈ E`
expressed as the weighted sum `∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k`. -/
theorem example3_cubeDensity_phi_and_new {p r k n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hkn : (k + 1) * r ≤ n) (u : ZMod p) (E : Finset (ZMod p)) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x : Fin n → ZMod p ↦
          (∀ i : Fin k, example3Phi p r k n i x = u) ∧ example3New p r k n x ∈ E) =
      ∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k := by
  classical
  rw [Finset.cubeDensity_eq_sum_filter _ _ (example3New p r k n)]
  have hterm : ∀ y : ZMod p, Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x : Fin n → ZMod p ↦ ((∀ i : Fin k, example3Phi p r k n i x = u) ∧
            example3New p r k n x ∈ E) ∧ example3New p r k n x = y) =
      if y ∈ E then example3Dist p r y * example3Dist p r (u - y) ^ k else 0 := fun y ↦ by
    by_cases hy : y ∈ E
    · simp only [hy, ↓reduceIte]
      rw [← example3_cubeDensity_prod_eq hp hkn y u]
      exact Finset.cubeDensity_congr fun _ _ ↦ ⟨fun ⟨⟨hφ, _⟩, hnew⟩ ↦ ⟨hnew, hφ⟩,
        fun ⟨hnew, hφ⟩ ↦ ⟨⟨hφ, hnew ▸ hy⟩, hnew⟩⟩
    · simp only [hy, ↓reduceIte]
      rw [Finset.cubeDensity_eq_zero_iff]
      intro _ _ ⟨⟨_, hxE⟩, hnew⟩
      exact hy (hnew ▸ hxE)
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Boolean-cube density of `∀ i, example3Phi p r k n i x = u` expressed as
`∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k`. -/
theorem example3_cubeDensity_phi {p r k n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hkn : (k + 1) * r ≤ n) (u : ZMod p) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x : Fin n → ZMod p ↦ ∀ i : Fin k, example3Phi p r k n i x = u) =
      ∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k := by
  rw [Finset.cubeDensity_congr (Q := fun x ↦ (∀ i : Fin k, example3Phi p r k n i x = u) ∧
    example3New p r k n x ∈ (Finset.univ : Finset (ZMod p))) (fun _ _ ↦ by simp)]
  exact example3_cubeDensity_phi_and_new hp hkn u Finset.univ

/-- Set of elements `y : ZMod p` maximizing `example3Dist p r (u - y)`. -/
noncomputable def example3MaxSet (p r : ℕ) [NeZero p] (u : ZMod p) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun y : ZMod p ↦
    ∀ z : ZMod p, example3Dist p r (u - z) ≤ example3Dist p r (u - y)

/-- Membership characterization for `example3MaxSet`. -/
@[simp]
theorem mem_example3MaxSet_iff {p r : ℕ} [NeZero p] {u y : ZMod p} :
    y ∈ example3MaxSet p r u ↔
      ∀ z : ZMod p, example3Dist p r (u - z) ≤ example3Dist p r (u - y) := by
  classical
  change y ∈ Finset.univ.filter _ ↔ _
  simp

/-- For prime `3 ≤ p`, `example3MaxSet p r u` is a strict subset of `ZMod p`. -/
theorem example3MaxSet_ne_univ {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (u : ZMod p) :
    example3MaxSet p r u ≠ Finset.univ := by
  intro huniv
  apply example3Dist_not_const (r := r) hp
  intro v₁ v₂
  have h₁ := mem_example3MaxSet_iff.mp (huniv ▸ Finset.mem_univ (u - v₁)) (u - v₂)
  have h₂ := mem_example3MaxSet_iff.mp (huniv ▸ Finset.mem_univ (u - v₂)) (u - v₁)
  simp only [sub_sub_cancel] at h₁ h₂
  exact le_antisymm h₂ h₁

private lemma example3_ratio_le_pow {p r : ℕ} [Fact p.Prime] (hr : p - 1 ≤ r)
    (u : ZMod p) (E : Finset (ZMod p)) (y₀ : ZMod p) (M₂ : ℝ) (hM₂_nn : 0 ≤ M₂)
    (hM₂ : ∀ y ∈ E, example3Dist p r (u - y) ≤ M₂) (k : ℕ) :
    (∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k) /
        (∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k) ≤
      ((∑ y ∈ E, example3Dist p r y) / example3Dist p r y₀) *
        (M₂ / example3Dist p r (u - y₀)) ^ k := by
  have hM_pos : 0 < example3Dist p r (u - y₀) := example3Dist_pos hr _
  have hden_ge : example3Dist p r y₀ * example3Dist p r (u - y₀) ^ k ≤
      ∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k :=
    Finset.single_le_sum (fun y _ ↦ mul_nonneg (example3Dist_pos hr y).le
      (pow_nonneg (example3Dist_pos hr _).le k)) (Finset.mem_univ y₀)
  have hnum_le : (∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k) ≤
      (∑ y ∈ E, example3Dist p r y) * M₂ ^ k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (example3Dist_pos hr _).le (hM₂ y hy) k) (example3Dist_pos hr y).le
  calc
    (∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k) /
          (∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k)
        ≤ ((∑ y ∈ E, example3Dist p r y) * M₂ ^ k) /
            (example3Dist p r y₀ * example3Dist p r (u - y₀) ^ k) :=
          div_le_div₀ (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ (example3Dist_pos hr _).le)
            (pow_nonneg hM₂_nn k)) hnum_le (mul_pos (example3Dist_pos hr y₀) (pow_pos hM_pos k))
            hden_ge
    _ = ((∑ y ∈ E, example3Dist p r y) / example3Dist p r y₀) *
          (M₂ / example3Dist p r (u - y₀)) ^ k := by rw [div_pow, mul_div_mul_comm]

private lemma example3_tendsto_aux {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hr : p - 1 ≤ r)
    (u : ZMod p) (n : ℕ → ℕ) (hn : ∀ k, (k + 1) * r ≤ n k) (E : Finset (ZMod p))
    (y₀ : ZMod p) (M₂ : ℝ) (hM₂_nn : 0 ≤ M₂)
    (hM₂ : ∀ y ∈ E, example3Dist p r (u - y) ≤ M₂)
    (hM₂_lt : M₂ < example3Dist p r (u - y₀)) :
    Filter.Tendsto
      (fun k ↦
        Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x : Fin (n k) → ZMod p ↦
            (∀ i : Fin k, example3Phi p r k (n k) i x = u) ∧
              example3New p r k (n k) x ∈ E) /
        Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x : Fin (n k) → ZMod p ↦
            ∀ i : Fin k, example3Phi p r k (n k) i x = u))
      Filter.atTop (𝓝 0) := by
  let C : ℝ := (∑ y ∈ E, example3Dist p r y) / example3Dist p r y₀
  have hM_pos : 0 < example3Dist p r (u - y₀) := example3Dist_pos hr _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hM₂_nn hM_pos.le) ((div_lt_one hM_pos).mpr hM₂_lt)).const_mul C)
    (fun k ↦ div_nonneg (Finset.cubeDensity_nonneg _ _) (Finset.cubeDensity_nonneg _ _))
    (fun k ↦ ?_)
  rw [example3_cubeDensity_phi_and_new hp (hn k) u E, example3_cubeDensity_phi hp (hn k) u]
  exact example3_ratio_le_pow hr u E y₀ M₂ hM₂_nn hM₂ k

/-- Explicit exponential convergence rate for Example 2.3 (`arXiv:2405.04391v1`, `line 218`):
for prime `3 ≤ p` and `p - 1 ≤ r`, there exist `C > 0` and `0 < c < 1` (depending only on `p`, `r`,
and `u`) such that for all `k` and `n ≥ (k + 1) * r`, the conditional Boolean-cube density ratio
for `example3New p r k n x ∈ example3MaxSet p r u` lies in `[1 - C * c ^ k, 1]` (so its distance
from `1` is at most `C * c ^ k`). -/
theorem example3_maxSet_exp_rate {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hr : p - 1 ≤ r)
    (u : ZMod p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ k n : ℕ, (k + 1) * r ≤ n →
        let ratio :=
          Finset.cubeDensity ({0, 1} : Finset (ZMod p))
            (fun x : Fin n → ZMod p ↦
              (∀ i : Fin k, example3Phi p r k n i x = u) ∧
                example3New p r k n x ∈ example3MaxSet p r u) /
          Finset.cubeDensity ({0, 1} : Finset (ZMod p))
            (fun x : Fin n → ZMod p ↦
              ∀ i : Fin k, example3Phi p r k n i x = u)
        1 - C * c ^ k ≤ ratio ∧ ratio ≤ 1 := by
  classical
  let E := example3MaxSet p r u
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun z ↦ example3Dist p r (u - z)) ⟨0, Finset.mem_univ _⟩
  have hC_ne : (Finset.univ \ E).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    example3MaxSet_ne_univ (r := r) hp u (Finset.ext fun y ↦ by
      have : y ∉ Finset.univ \ E := by rw [h0]; simp
      simpa [E] using this)
  obtain ⟨y₁, hy₁, hy₁_max⟩ := Finset.exists_max_image (Finset.univ \ E)
    (fun z ↦ example3Dist p r (u - z)) hC_ne
  have hM₂_lt : example3Dist p r (u - y₁) < example3Dist p r (u - y₀) :=
    lt_of_le_of_ne (hy₀ y₁ (Finset.mem_univ _)) fun heq ↦
      (Finset.mem_sdiff.mp hy₁).2 (mem_example3MaxSet_iff.mpr fun z ↦
        (hy₀ z (Finset.mem_univ _)).trans_eq heq.symm)
  let C : ℝ := (∑ y ∈ Finset.univ \ E, example3Dist p r y) / example3Dist p r y₀
  let c : ℝ := example3Dist p r (u - y₁) / example3Dist p r (u - y₀)
  have hC_pos : 0 < C := div_pos
    (Finset.sum_pos (fun y _ ↦ example3Dist_pos hr y) hC_ne) (example3Dist_pos hr y₀)
  have hc_pos : 0 < c := div_pos (example3Dist_pos hr _) (example3Dist_pos hr _)
  have hc_lt : c < 1 := (div_lt_one (example3Dist_pos hr (u - y₀))).mpr hM₂_lt
  refine ⟨C, c, hC_pos, hc_pos, hc_lt, fun k n hkn ↦ ?_⟩
  rw [example3_cubeDensity_phi_and_new hp hkn u E, example3_cubeDensity_phi hp hkn u]
  have hden_pos : 0 < ∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k :=
    lt_of_lt_of_le (mul_pos (example3Dist_pos hr y₀) (pow_pos (example3Dist_pos hr _) k))
      (Finset.single_le_sum (fun y _ ↦ mul_nonneg (example3Dist_pos hr y).le
        (pow_nonneg (example3Dist_pos hr _).le k)) (Finset.mem_univ y₀))
  have hsplit : ∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k =
      (∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k) +
      (∑ y ∈ Finset.univ \ E, example3Dist p r y * example3Dist p r (u - y) ^ k) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
  have hcomp :
      1 - (∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k) /
            (∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k) =
        (∑ y ∈ Finset.univ \ E, example3Dist p r y * example3Dist p r (u - y) ^ k) /
          (∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k) := by
    rw [one_sub_div hden_pos.ne']
    nth_rw 1 [hsplit]
    rw [add_sub_cancel_left]
  have hpow := example3_ratio_le_pow hr u (Finset.univ \ E) y₀
    (example3Dist p r (u - y₁)) (example3Dist_pos hr _).le hy₁_max k
  have hle_one :
      (∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k) /
        (∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k) ≤ 1 := by
    rw [div_le_one hden_pos]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun y _ _ ↦
      mul_nonneg (example3Dist_pos hr y).le (pow_nonneg (example3Dist_pos hr _).le k)
  exact ⟨by linarith, hle_one⟩

/-- For prime `3 ≤ p` and `p - 1 ≤ r`, the conditional Boolean-cube density ratio for
`example3New p r k (n k) x ∈ example3MaxSet p r u` given `∀ i, example3Phi p r k (n k) i x = u`
tends to `1` as `k → ∞`. -/
theorem example3_maxSet_tendsto_one {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hr : p - 1 ≤ r)
    (u : ZMod p) (n : ℕ → ℕ) (hn : ∀ k, (k + 1) * r ≤ n k) :
    Filter.Tendsto
      (fun k ↦
        Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x : Fin (n k) → ZMod p ↦
            (∀ i : Fin k, example3Phi p r k (n k) i x = u) ∧
              example3New p r k (n k) x ∈ example3MaxSet p r u) /
        Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x : Fin (n k) → ZMod p ↦
            ∀ i : Fin k, example3Phi p r k (n k) i x = u))
      Filter.atTop (𝓝 1) := by
  classical
  let E := example3MaxSet p r u
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun z ↦ example3Dist p r (u - z)) ⟨0, Finset.mem_univ _⟩
  have hC_ne : (Finset.univ \ E).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    example3MaxSet_ne_univ (r := r) hp u (Finset.ext fun y ↦ by
      have : y ∉ Finset.univ \ E := by rw [h0]; simp
      simpa [E] using this)
  obtain ⟨y₁, hy₁, hy₁_max⟩ := Finset.exists_max_image (Finset.univ \ E)
    (fun z ↦ example3Dist p r (u - z)) hC_ne
  have hM₂_lt : example3Dist p r (u - y₁) < example3Dist p r (u - y₀) :=
    lt_of_le_of_ne (hy₀ y₁ (Finset.mem_univ _)) fun heq ↦
      (Finset.mem_sdiff.mp hy₁).2 (mem_example3MaxSet_iff.mpr fun z ↦
        (hy₀ z (Finset.mem_univ _)).trans_eq heq.symm)
  have haux := example3_tendsto_aux hp hr u n hn (Finset.univ \ E) y₀
    (example3Dist p r (u - y₁)) (example3Dist_pos hr _).le hy₁_max hM₂_lt
  have hcongr : ∀ k : ℕ, 1 - (Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x : Fin (n k) → ZMod p ↦
          (∀ i : Fin k, example3Phi p r k (n k) i x = u) ∧
            example3New p r k (n k) x ∈ Finset.univ \ E) /
        Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x : Fin (n k) → ZMod p ↦
            ∀ i : Fin k, example3Phi p r k (n k) i x = u)) =
      Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x : Fin (n k) → ZMod p ↦
          (∀ i : Fin k, example3Phi p r k (n k) i x = u) ∧
            example3New p r k (n k) x ∈ E) /
      Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x : Fin (n k) → ZMod p ↦
          ∀ i : Fin k, example3Phi p r k (n k) i x = u) := fun k ↦ by
    rw [example3_cubeDensity_phi_and_new hp (hn k) u _,
      example3_cubeDensity_phi_and_new hp (hn k) u E, example3_cubeDensity_phi hp (hn k) u]
    have hden_pos : 0 < ∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k :=
      lt_of_lt_of_le (mul_pos (example3Dist_pos hr y₀) (pow_pos (example3Dist_pos hr _) k))
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg (example3Dist_pos hr y).le
          (pow_nonneg (example3Dist_pos hr _).le k)) (Finset.mem_univ y₀))
    have hsplit : ∑ y : ZMod p, example3Dist p r y * example3Dist p r (u - y) ^ k =
        (∑ y ∈ E, example3Dist p r y * example3Dist p r (u - y) ^ k) +
        (∑ y ∈ Finset.univ \ E, example3Dist p r y * example3Dist p r (u - y) ^ k) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ E), add_comm]
    rw [one_sub_div hden_pos.ne']
    nth_rw 1 [hsplit]
    rw [add_sub_cancel_right]
  simpa only [sub_zero, hcongr] using (tendsto_const_nhds (x := (1 : ℝ))).sub haux

/-- Set of elements `y : ZMod p` minimizing `example3Dist p r (u - y)`. -/
noncomputable def example3MinSet (p r : ℕ) [NeZero p] (u : ZMod p) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun y : ZMod p ↦
    ∀ z : ZMod p, example3Dist p r (u - y) ≤ example3Dist p r (u - z)

/-- Membership characterization for `example3MinSet`. -/
@[simp]
theorem mem_example3MinSet_iff {p r : ℕ} [NeZero p] {u y : ZMod p} :
    y ∈ example3MinSet p r u ↔
      ∀ z : ZMod p, example3Dist p r (u - y) ≤ example3Dist p r (u - z) := by
  classical
  change y ∈ Finset.univ.filter _ ↔ _
  simp

/-- For prime `3 ≤ p` and `p - 1 ≤ r`, when the target set consists of the minimizers
`example3MinSet p r u` of `example3Dist p r (u - y)`, the conditional Boolean-cube density ratio
tends to `0` as `k → ∞`. -/
theorem example3_minSet_tendsto_zero {p r : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hr : p - 1 ≤ r)
    (u : ZMod p) (n : ℕ → ℕ) (hn : ∀ k, (k + 1) * r ≤ n k) :
    Filter.Tendsto
      (fun k ↦
        Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x : Fin (n k) → ZMod p ↦
            (∀ i : Fin k, example3Phi p r k (n k) i x = u) ∧
              example3New p r k (n k) x ∈ example3MinSet p r u) /
        Finset.cubeDensity ({0, 1} : Finset (ZMod p))
          (fun x : Fin (n k) → ZMod p ↦
            ∀ i : Fin k, example3Phi p r k (n k) i x = u))
      Filter.atTop (𝓝 0) := by
  classical
  obtain ⟨y_min, _, hy_min⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod p))
    (fun z ↦ example3Dist p r (u - z)) ⟨0, Finset.mem_univ _⟩
  obtain ⟨y_max, _, hy_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun z ↦ example3Dist p r (u - z)) ⟨0, Finset.mem_univ _⟩
  have hm_lt_M : example3Dist p r (u - y_min) < example3Dist p r (u - y_max) :=
    lt_of_le_of_ne (hy_max y_min (Finset.mem_univ _)) fun heq ↦
      example3Dist_not_const (r := r) hp fun v₁ v₂ ↦ by
        have h₁ := hy_min (u - v₁) (Finset.mem_univ _)
        have h₁' := hy_max (u - v₁) (Finset.mem_univ _)
        have h₂ := hy_min (u - v₂) (Finset.mem_univ _)
        have h₂' := hy_max (u - v₂) (Finset.mem_univ _)
        simp only [sub_sub_cancel] at h₁ h₁' h₂ h₂'
        linarith
  exact example3_tendsto_aux hp hr u n hn (example3MinSet p r u) y_max
    (example3Dist p r (u - y_min)) (example3Dist_pos hr _).le
    (fun y hy ↦ mem_example3MinSet_iff.mp hy y_min) hm_lt_M

end Example3Amplification

end Papers.arxiv_2405_04391
