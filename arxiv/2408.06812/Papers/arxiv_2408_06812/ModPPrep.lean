module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Three Applications of
   Coverings to Difference Patterns", arXiv:2408.06812, https://arxiv.org/abs/2408.06812, DOI:
   https://doi.org/10.1137/24m1720111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2408_06812.ModPDefs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mod-`p` Preparatory Results: Fourier Uniformity and Erdős–Ginzburg–Ziv Block Grids

Preparatory theorems for the mod-`p` quasirandomness reduction in Section 3.3 of
`arXiv:2408.06812`:

1. Proposition 3.3 (`small_support_or_approx_uniform` and its generic finite-index version
   `linearForm_approx_uniform_fintype`): a mod-`p` linear form on `{0, 1}^n` with large support
   is exponentially close to uniform.
2. The prime-modulus Erdős–Ginzburg–Ziv theorem (`exists_card_eq_prime_sum_eq_zero`), proved via
   the Chevalley–Warning theorem under standard Lean axioms.
3. Greedy extraction of pairwise disjoint zero-sum blocks of size `p`
   (`exists_disjoint_zero_sum_blocks` and `exists_block_grid_egz`).

## Main declarations

* `Papers.arxiv_2408_06812.linearForm_approx_uniform_fintype`
* `Papers.arxiv_2408_06812.small_support_or_approx_uniform`
* `Papers.arxiv_2408_06812.exists_card_eq_prime_sum_eq_zero`
* `Papers.arxiv_2408_06812.exists_disjoint_zero_sum_blocks`
* `Papers.arxiv_2408_06812.exists_block_grid_egz`
-/

public section

namespace Papers.arxiv_2408_06812

/-! ### Section 1: Fourier proof of Proposition 3.3 -/

section FourierUniformity

/-- Additive character `x ↦ exp(2πi x.val / p)` on `ZMod p`. -/
private noncomputable def zmodChar (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (p : ℝ)))

private lemma zmodChar_zero (p : ℕ) : zmodChar p 0 = 1 := by
  simp [zmodChar]

private lemma norm_zmodChar (p : ℕ) (x : ZMod p) : ‖zmodChar p x‖ = 1 := by
  rw [zmodChar]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((x.val : ℝ) / (p : ℝ)) =
      (((2 * Real.pi * ((x.val : ℝ) / (p : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma zmodChar_natCast {p : ℕ} (hp : 0 < p) (k : ℕ) :
    zmodChar p (k : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (p : ℝ))) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [zmodChar, ZMod.val_natCast]
  have hdiv : ((k % p : ℕ) : ℝ) + (p : ℝ) * ((k / p : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.mod_add_div k p
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hquot : ((k : ℝ) / (p : ℝ)) = ((k % p : ℕ) : ℝ) / (p : ℝ) + ((k / p : ℕ) : ℝ) := by
    field_simp [hp0]
    linarith
  have harg : (2 : ℂ) * Real.pi * Complex.I * (((k : ℝ) / (p : ℝ) : ℝ) : ℂ) =
      (2 : ℂ) * Real.pi * Complex.I * ((((k % p : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) +
        ((k / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hquot]
    push_cast
    ring
  rw [show ((k : ℝ) / (p : ℝ) : ℂ) = (((k : ℝ) / (p : ℝ) : ℝ) : ℂ) by push_cast; rfl, harg,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  push_cast
  rfl

private lemma zmodChar_add {p : ℕ} (hp : 0 < p) (x y : ZMod p) :
    zmodChar p (x + y) = zmodChar p x * zmodChar p y := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod p) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, zmodChar_natCast hp, zmodChar, zmodChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zmodChar_sum {ι : Type*} {p : ℕ} (hp : 0 < p) (s : Finset ι) (f : ι → ZMod p) :
    zmodChar p (∑ i ∈ s, f i) = ∏ i ∈ s, zmodChar p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodChar_add hp, ih]

private lemma zmodChar_ne_one {p : ℕ} (hp : 0 < p) {x : ZMod p} (hx : x ≠ 0) :
    zmodChar p x ≠ 1 := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  intro h1
  rw [zmodChar, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hEqC : (((x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc (2 : ℂ) * Real.pi * Complex.I * (((x.val : ℝ) / (p : ℝ) : ℝ) : ℂ)
        = (2 : ℂ) * Real.pi * Complex.I * ((x.val : ℝ) / (p : ℝ)) := by push_cast; rfl
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by ring
  have hEqR : (x.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have := congrArg Complex.re hEqC
    simpa using this
  have hvalPos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
  have hvalLt : x.val < p := ZMod.val_lt x
  have hgt0 : (0 : ℝ) < (k : ℝ) := by
    rw [← hEqR]
    exact div_pos (Nat.cast_pos.mpr hvalPos) (Nat.cast_pos.mpr hp)
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hEqR, div_lt_one (Nat.cast_pos.mpr hp)]
    exact_mod_cast hvalLt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hgt0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_zmodChar_mul {p : ℕ} [NeZero p] (hp : 0 < p) (x : ZMod p) :
    ∑ r : ZMod p, zmodChar p (r * x) = if x = 0 then (p : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [zmodChar_zero, ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hmul : zmodChar p x * ∑ r : ZMod p, zmodChar p (r * x) =
        ∑ r : ZMod p, zmodChar p (r * x) := by
      rw [Finset.mul_sum]
      calc ∑ r : ZMod p, zmodChar p x * zmodChar p (r * x)
          = ∑ r : ZMod p, zmodChar p ((1 + r) * x) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← zmodChar_add hp, add_mul, one_mul]
        _ = ∑ r : ZMod p, zmodChar p (r * x) :=
            Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) fun r ↦ zmodChar p (r * x)
    have hzero : (zmodChar p x - 1) * ∑ r : ZMod p, zmodChar p (r * x) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (zmodChar_ne_one hp hx))

private lemma sum_finset_prod_eq_prod_one_add {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ∑ A : Finset ι, ∏ i ∈ A, g i = ∏ i : ι, (1 + g i) := by
  classical
  have hgen : ∀ s : Finset ι, ∑ A ∈ s.powerset, ∏ i ∈ A, g i = ∏ i ∈ s, (1 + g i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih]
      · rw [Finset.sum_image]
        · have hterm : ∑ x ∈ s.powerset, ∏ i ∈ insert a x, g i =
              g a * ∑ x ∈ s.powerset, ∏ i ∈ x, g i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hax : a ∉ x := fun h ↦ ha (Finset.mem_powerset.mp hx h)
            rw [Finset.prod_insert hax]
          rw [hterm]
          ring
        · intro x hx y hy hxy
          have hax : a ∉ x := fun h ↦ ha (Finset.mem_powerset.mp hx h)
          have hay : a ∉ y := fun h ↦ ha (Finset.mem_powerset.mp hy h)
          simpa [Finset.erase_insert hax, Finset.erase_insert hay] using congrArg (·.erase a) hxy
      · rw [Finset.disjoint_left]
        intro A hA hA'
        rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
  have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
    ext A; simp
  rw [hpow]
  exact hgen Finset.univ

private lemma norm_one_add_zmodChar_div_two_le_one (p : ℕ) (z : ZMod p) :
    ‖(1 + zmodChar p z) / 2‖ ≤ 1 := by
  calc ‖(1 + zmodChar p z) / 2‖
      = ‖1 + zmodChar p z‖ / ‖(2 : ℂ)‖ := norm_div _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖zmodChar p z‖) / 2 := by
        rw [Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = 1 := by rw [norm_one, norm_zmodChar]; norm_num

private lemma norm_one_add_zmodChar_div_two_le {p : ℕ} (hp : Nat.Prime p) {z : ZMod p}
    (hz : z ≠ 0) :
    ‖(1 + zmodChar p z) / 2‖ ≤ 1 - ((p : ℝ) ^ 2)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set θ : ℝ := Real.pi * ((z.val : ℝ) / (p : ℝ))
  have hEq : (1 + zmodChar p z) / 2 = Complex.exp (θ * Complex.I) * Complex.cos (θ : ℂ) := by
    rw [zmodChar, Complex.cos]
    have hexp2 : (2 : ℂ) * Real.pi * Complex.I * ((z.val : ℝ) / (p : ℝ)) =
        (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
      simp only [θ]
      push_cast
      ring
    rw [hexp2, Complex.exp_add]
    have hmul : Complex.exp ((θ : ℂ) * Complex.I) *
        ((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2) =
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp ((θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I)) / 2 := by
      rw [Complex.exp_add]
      ring
    rw [hmul, neg_mul, add_neg_cancel, Complex.exp_zero]
    ring
  have hnorm : ‖(1 + zmodChar p z) / 2‖ = |Real.cos θ| := by
    rw [hEq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_cos,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hzPos : 1 ≤ z.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hz ((ZMod.val_eq_zero z).mp h0)
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hθLo : Real.pi / (p : ℝ) ≤ θ := by
    simp only [θ]
    rw [show Real.pi / (p : ℝ) = Real.pi * (1 / (p : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hpPos.le) hpiPos.le
    exact_mod_cast hzPos
  have hθHi : θ ≤ Real.pi - Real.pi / (p : ℝ) := by
    simp only [θ]
    have hle : (z.val : ℝ) ≤ (p : ℝ) - 1 := by
      have h1 : z.val + 1 ≤ p := ZMod.val_lt z
      have h1' : (z.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith
    have hdiv : (z.val : ℝ) / (p : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      rw [show (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp [hpPos.ne']]
      exact div_le_div_of_nonneg_right hle hpPos.le
    calc Real.pi * ((z.val : ℝ) / (p : ℝ))
        ≤ Real.pi * (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_left hdiv hpiPos.le
      _ = Real.pi - Real.pi / (p : ℝ) := by ring
  have hθLePi : θ ≤ Real.pi := by
    linarith [div_pos hpiPos hpPos]
  have hθNonneg : 0 ≤ θ := by
    linarith [div_pos hpiPos hpPos]
  have habsCos : |Real.cos θ| ≤ Real.cos (Real.pi / (p : ℝ)) := by
    rw [abs_le]
    constructor
    · have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hθNonneg
        (by linarith [div_pos hpiPos hpPos]) hθHi
      rw [Real.cos_pi_sub] at h1
      exact h1
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg hpiPos.le hpPos.le) hθLePi hθLo
  set α : ℝ := Real.pi / (2 * (p : ℝ))
  have hcos2 : Real.cos (Real.pi / (p : ℝ)) = 1 - 2 * (Real.sin α) ^ 2 := by
    have h2α : Real.pi / (p : ℝ) = 2 * α := by simp only [α]; ring
    rw [h2α, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hα0 : 0 ≤ α := div_nonneg hpiPos.le (by positivity)
  have hαHalf : α ≤ Real.pi / 2 := by
    simp only [α]
    exact div_le_div_of_nonneg_left hpiPos.le (by norm_num) (by linarith)
  have hsin : (1 / (p : ℝ)) ≤ Real.sin α := by
    have h := Real.mul_le_sin hα0 hαHalf
    have hEqα : 2 / Real.pi * α = 1 / (p : ℝ) := by
      simp only [α]
      field_simp [hpiPos.ne', hpPos.ne']
    linarith
  have hsinSq : ((p : ℝ) ^ 2)⁻¹ ≤ (Real.sin α) ^ 2 := by
    have hsq : (1 / (p : ℝ)) ^ 2 ≤ (Real.sin α) ^ 2 := by
      nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hpPos.le]
    simpa [one_div, inv_pow] using hsq
  calc |Real.cos θ|
      ≤ Real.cos (Real.pi / (p : ℝ)) := habsCos
    _ = 1 - 2 * (Real.sin α) ^ 2 := hcos2
    _ ≤ 1 - 2 * ((p : ℝ) ^ 2)⁻¹ := by linarith
    _ ≤ 1 - ((p : ℝ) ^ 2)⁻¹ := by
        have hpos : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
        linarith

private lemma uniformProb_linearForm_eq_fourier {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (a : ι → ZMod p) (y : ZMod p) :
    ((uniformProb (fun A : Finset ι ↦ ∑ i ∈ A, a i = y) - (1 : ℝ) / (p : ℝ) : ℝ) : ℂ) =
      (1 / (p : ℂ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p),
        zmodChar p (-(r * y)) * ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2card : (Fintype.card (Finset ι) : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
    rw [Fintype.card_finset]
    push_cast
    rfl
  have hprob : ((uniformProb (fun A : Finset ι ↦ ∑ i ∈ A, a i = y) : ℝ) : ℂ) =
      (1 / (p : ℂ)) * ∑ r : ZMod p,
        zmodChar p (-(r * y)) * ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2) := by
    rw [uniformProb_def, uniformAvg_def]
    push_cast
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    rw [h2card]
    have hboole : ∀ A : Finset ι,
        (if ∑ i ∈ A, a i = y then (1 : ℂ) else 0) =
          (1 / (p : ℂ)) * ∑ r : ZMod p, zmodChar p (r * ((∑ i ∈ A, a i) - y)) := by
      intro A
      rw [sum_zmodChar_mul hp.pos]
      by_cases hA : ∑ i ∈ A, a i = y
      · simp [hA, sub_self, hpC]
      · have hsub : (∑ i ∈ A, a i) - y ≠ 0 := sub_ne_zero.mpr hA
        simp [hA, hsub]
    have hsum : (∑ A : Finset ι, if ∑ i ∈ A, a i = y then (1 : ℂ) else 0) =
        (1 / (p : ℂ)) * ∑ r : ZMod p,
          zmodChar p (-(r * y)) * ∏ i : ι, (1 + zmodChar p (r * a i)) := by
      calc ∑ A : Finset ι, (if ∑ i ∈ A, a i = y then (1 : ℂ) else 0)
          = ∑ A : Finset ι,
              (1 / (p : ℂ)) * ∑ r : ZMod p, zmodChar p (r * ((∑ i ∈ A, a i) - y)) :=
            Finset.sum_congr rfl fun A _ ↦ hboole A
        _ = (1 / (p : ℂ)) * ∑ A : Finset ι,
              ∑ r : ZMod p, zmodChar p (r * ((∑ i ∈ A, a i) - y)) := by
            rw [← Finset.mul_sum]
        _ = (1 / (p : ℂ)) * ∑ r : ZMod p,
              ∑ A : Finset ι, zmodChar p (r * ((∑ i ∈ A, a i) - y)) := by
            rw [Finset.sum_comm]
        _ = (1 / (p : ℂ)) * ∑ r : ZMod p,
              zmodChar p (-(r * y)) * ∏ i : ι, (1 + zmodChar p (r * a i)) := by
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← sum_finset_prod_eq_prod_one_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [mul_sub, sub_eq_add_neg, add_comm, zmodChar_add hp.pos, Finset.mul_sum,
              zmodChar_sum hp.pos]
    rw [hsum]
    have hprodDiv : ∀ r : ZMod p,
        (∏ i : ι, (1 + zmodChar p (r * a i))) / (2 : ℂ) ^ Fintype.card ι =
          ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2) := by
      intro r
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_div_assoc, hprodDiv r]
  push_cast
  rw [hprob]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have h0 : zmodChar p (-((0 : ZMod p) * y)) * ∏ i : ι, ((1 + zmodChar p (0 * a i)) / 2) = 1 := by
    simp only [zero_mul, neg_zero, zmodChar_zero, one_mul]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    norm_num
  rw [h0, mul_add, mul_one, add_sub_cancel_left]

/-- Generic finite-index form of Proposition 3.3 (`main.tex:445-449`): for a prime `p` and
coefficients `a : ι → ZMod p`, the distribution of `∑ i ∈ A, a i` for uniform `A ⊆ ι` is within
`p * (1 - p⁻²)^|Z(a)|` of uniform on `ZMod p`. -/
theorem linearForm_approx_uniform_fintype {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : Nat.Prime p) (a : ι → ZMod p) (y : ZMod p) :
    |uniformProb (fun A : Finset ι ↦ ∑ i ∈ A, a i = y) - (1 : ℝ) / (p : ℝ)| ≤
      (p : ℝ) * (1 - ((p : ℝ) ^ 2)⁻¹) ^ (Finset.univ.filter fun i ↦ a i ≠ 0).card := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set Z : Finset ι := Finset.univ.filter fun i ↦ a i ≠ 0
  set q : ℝ := 1 - ((p : ℝ) ^ 2)⁻¹
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hq0 : 0 ≤ q := by
    simp only [q]
    have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      nlinarith
    linarith
  have hEq := uniformProb_linearForm_eq_fourier hp a y
  have hnormEq : |uniformProb (fun A : Finset ι ↦ ∑ i ∈ A, a i = y) - (1 : ℝ) / (p : ℝ)| =
      ‖(1 / (p : ℂ)) * ∑ r ∈ Finset.univ.erase (0 : ZMod p),
        zmodChar p (-(r * y)) * ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2)‖ := by
    rw [← hEq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnormEq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsumBound :
      ‖∑ r ∈ Finset.univ.erase (0 : ZMod p),
        zmodChar p (-(r * y)) * ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2)‖ ≤
      ((p - 1 : ℕ) : ℝ) * q ^ Z.card := by
    calc ‖∑ r ∈ Finset.univ.erase (0 : ZMod p),
            zmodChar p (-(r * y)) * ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2)‖
        ≤ ∑ r ∈ Finset.univ.erase (0 : ZMod p),
            ‖zmodChar p (-(r * y)) * ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.erase (0 : ZMod p), q ^ Z.card := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
          rw [norm_mul, norm_zmodChar, one_mul, norm_prod]
          calc ∏ i : ι, ‖(1 + zmodChar p (r * a i)) / 2‖
              ≤ ∏ i : ι, (if i ∈ Z then q else 1) := by
                refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
                by_cases hi : i ∈ Z
                · simp only [hi, ↓reduceIte]
                  have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
                  exact norm_one_add_zmodChar_div_two_le hp (mul_ne_zero hr0 hai)
                · simp only [hi, ↓reduceIte]
                  exact norm_one_add_zmodChar_div_two_le_one p (r * a i)
            _ = q ^ Z.card := by
                rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
                congr 1
                rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ((p - 1 : ℕ) : ℝ) * q ^ Z.card := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card]
  have hstep : 1 / (p : ℝ) * (((p - 1 : ℕ) : ℝ) * q ^ Z.card) ≤ (p : ℝ) * q ^ Z.card := by
    have hcoeff : 1 / (p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      have hdiv : 1 / (p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hpPos]
        linarith
      linarith
    have hqpow : 0 ≤ q ^ Z.card := pow_nonneg hq0 _
    calc 1 / (p : ℝ) * (((p - 1 : ℕ) : ℝ) * q ^ Z.card)
        = (1 / (p : ℝ) * ((p - 1 : ℕ) : ℝ)) * q ^ Z.card := by ring
      _ ≤ (p : ℝ) * q ^ Z.card := mul_le_mul_of_nonneg_right hcoeff hqpow
  calc 1 / (p : ℝ) *
        ‖∑ r ∈ Finset.univ.erase (0 : ZMod p),
          zmodChar p (-(r * y)) * ∏ i : ι, ((1 + zmodChar p (r * a i)) / 2)‖
      ≤ 1 / (p : ℝ) * (((p - 1 : ℕ) : ℝ) * q ^ Z.card) :=
        mul_le_mul_of_nonneg_left hsumBound (by positivity)
    _ ≤ (p : ℝ) * q ^ Z.card := hstep

/-- Proposition 3.3 (`main.tex:445-449`): for a prime `p`, a mod-`p` linear form
`a : Fin n → ZMod p`, and any `y : ZMod p`, the probability that `linearFormEval a A = y` for
uniform `A ⊆ Fin n` satisfies `|ℙ[φ(A) = y] - 1 / p| ≤ p * (1 - p⁻²)^|Z(φ)|`. -/
theorem small_support_or_approx_uniform {p n : ℕ} (hp : Nat.Prime p) (a : Fin n → ZMod p)
    (y : ZMod p) :
    |uniformProb (fun A : Finset (Fin n) ↦ linearFormEval a A = y) - (1 : ℝ) / (p : ℝ)| ≤
      (p : ℝ) * (1 - ((p : ℝ) ^ 2)⁻¹) ^ (linearFormSupport a).card := by
  simpa only [linearFormEval_def, linearFormSupport_def] using
    linearForm_approx_uniform_fintype hp a y

end FourierUniformity

/-! ### Section 2: Erdős–Ginzburg–Ziv theorem for prime modulus `p` -/

section ErdosGinzburgZiv

private lemma totalDegree_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact hg a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)

/-- Prime-modulus Erdős–Ginzburg–Ziv theorem: any finite set `S` of size at least `2p - 1`
equipped with weights `f : α → ZMod p` contains a `p`-element subset `T ⊆ S` with
`∑ x ∈ T, f x = 0`. -/
theorem exists_card_eq_prime_sum_eq_zero {α : Type*} {p : ℕ} (hp : Nat.Prime p)
    {S : Finset α} (hS : 2 * p - 1 ≤ S.card) (f : α → ZMod p) :
    ∃ T ⊆ S, T.card = p ∧ ∑ x ∈ T, f x = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set n : ℕ := 2 * p - 1
  rcases Finset.exists_subset_card_eq hS with ⟨S', hS'sub, hS'card⟩
  let eFin : S' ≃ Fin n := S'.equivFinOfCardEq hS'card
  let emb : Fin n ↪ α :=
    ⟨fun i ↦ (eFin.symm i).1, fun i j h ↦ eFin.symm.injective (Subtype.ext h)⟩
  have hemb_mem : ∀ i : Fin n, emb i ∈ S := fun i ↦ hS'sub (eFin.symm i).2
  let P : Fin 2 → MvPolynomial (Fin n) (ZMod p) := fun k ↦
    if k = 0 then ∑ i : Fin n, (MvPolynomial.X i) ^ (p - 1)
    else ∑ i : Fin n, MvPolynomial.C (f (emb i)) * (MvPolynomial.X i) ^ (p - 1)
  have hdegX : ∀ i : Fin n,
      ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ (p - 1)).totalDegree ≤ p - 1 := by
    intro i
    rw [MvPolynomial.totalDegree_X_pow]
  have hdeg0 : (P 0).totalDegree ≤ p - 1 := by
    simp only [P, ↓reduceIte]
    exact totalDegree_sum_le Finset.univ _ (p - 1) fun i _ ↦ hdegX i
  have hdeg1 : (P 1).totalDegree ≤ p - 1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [P, h10, ↓reduceIte]
    refine totalDegree_sum_le Finset.univ _ (p - 1) fun i _ ↦ ?_
    calc (MvPolynomial.C (f (emb i)) *
            (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ (p - 1)).totalDegree
        ≤ (MvPolynomial.C (f (emb i)) : MvPolynomial (Fin n) (ZMod p)).totalDegree +
            ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ (p - 1)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + (p - 1) := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left (hdegX i) 0
      _ = p - 1 := zero_add _
  have hdegLt : (∑ k : Fin 2, (P k).totalDegree) < Fintype.card (Fin n) := by
    rw [Fin.sum_univ_two, Fintype.card_fin]
    have hp2 : 2 ≤ p := hp.two_le
    omega
  let Sol := { x : Fin n → ZMod p //
    ∀ k ∈ (Finset.univ : Finset (Fin 2)), MvPolynomial.eval x (P k) = 0 }
  have hdvd : p ∣ Fintype.card Sol := by
    have h := char_dvd_card_solutions_of_sum_lt (K := ZMod p) (p := p)
      (s := (Finset.univ : Finset (Fin 2))) (f := P) hdegLt
    convert h
  have hzeroSol : ∀ k ∈ (Finset.univ : Finset (Fin 2)),
      MvPolynomial.eval (0 : Fin n → ZMod p) (P k) = 0 := by
    intro k _
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    fin_cases k
    · simp [P, map_sum, zero_pow hp1]
    · simp [P, map_sum, zero_pow hp1]
  have hcardPos : 0 < Fintype.card Sol :=
    Fintype.card_pos_iff.mpr ⟨⟨0, hzeroSol⟩⟩
  have hcardGe : 2 ≤ Fintype.card Sol :=
    le_trans hp.two_le (Nat.le_of_dvd hcardPos hdvd)
  have hexNe : ∃ x : Fin n → ZMod p, x ≠ 0 ∧
      ∀ k ∈ (Finset.univ : Finset (Fin 2)), MvPolynomial.eval x (P k) = 0 := by
    by_contra hall
    push Not at hall
    have hle1 : Fintype.card Sol ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hx0 : x = 0 := by
        by_contra hne
        rcases hall x hne with ⟨k, hk, hne'⟩
        exact hne' (hx k hk)
      have hy0 : y = 0 := by
        by_contra hne
        rcases hall y hne with ⟨k, hk, hne'⟩
        exact hne' (hy k hk)
      exact Subtype.ext (hx0.trans hy0.symm)
    omega
  rcases hexNe with ⟨x, hxNe, hxSol⟩
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  let T : Finset α := I.map emb
  have hTsub : T ⊆ S := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩
    exact hemb_mem i
  have hIpos : 0 < I.card := by
    have hexI : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hxNe (funext h0)
    rcases hexI with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hIle : I.card ≤ 2 * p - 1 := by
    calc I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = 2 * p - 1 := by rw [Finset.card_univ, Fintype.card_fin]
  have hIdvd : p ∣ I.card := by
    have h0 := hxSol 0 (Finset.mem_univ 0)
    simp only [P, ↓reduceIte, map_sum, map_pow, MvPolynomial.eval_X] at h0
    have hcast : (I.card : ZMod p) = 0 := by
      rw [← h0, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (ZMod.pow_card_sub_one (x i)).symm
    exact (ZMod.natCast_eq_zero_iff I.card p).mp hcast
  have hIcard : I.card = p := by
    rcases hIdvd with ⟨q, hq⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hIlt : I.card < 2 * p := by omega
    have hq1 : 1 ≤ q := by nlinarith
    have hq2 : q < 2 := by nlinarith
    rw [hq, show q = 1 by omega, mul_one]
  have hTcard : T.card = p := by
    rw [Finset.card_map, hIcard]
  have hTsum : ∑ y ∈ T, f y = 0 := by
    have h1 := hxSol 1 (Finset.mem_univ 1)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [P, h10, ↓reduceIte, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X] at h1
    rw [Finset.sum_map, ← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ZMod.pow_card_sub_one]
    split_ifs <;> simp
  exact ⟨T, hTsub, hTcard, hTsum⟩

end ErdosGinzburgZiv

/-! ### Section 3: Greedy zero-sum block grids -/

section ZeroSumBlocks

/-- Sharp inductive extraction of `M` pairwise disjoint zero-sum blocks of size `p`: requires only
`p * M + (p - 1) ≤ n` whenever `M ≠ 0`. -/
private theorem exists_disjoint_zero_sum_blocks_sharp {p n : ℕ} (hp : Nat.Prime p)
    (a : Fin n → ZMod p) (M : ℕ) (hM : M ≠ 0 → p * M + (p - 1) ≤ n) :
    ∃ B : Fin M → Finset (Fin n),
      (Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (∀ k, (B k).card = p) ∧
      (∀ k, linearFormEval a (B k) = 0) := by
  induction M with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    intro k₁
    exact Fin.elim0 k₁
  | succ M ih =>
    have hMsucc : p * (M + 1) + (p - 1) ≤ n := hM (Nat.succ_ne_zero M)
    have hMprev : M ≠ 0 → p * M + (p - 1) ≤ n := fun _ ↦ by
      have h1 : p * M ≤ p * (M + 1) := Nat.mul_le_mul_left p (Nat.le_succ M)
      omega
    rcases ih hMprev with ⟨B, hBdisj, hBcard, hBzero⟩
    let U : Finset (Fin n) := Finset.univ.biUnion B
    let S : Finset (Fin n) := Finset.univ \ U
    have hUcard : U.card = p * M := by
      rw [Finset.card_biUnion]
      · simp only [hBcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      · intro k₁ _ k₂ _ hne
        exact hBdisj hne
    have hScard : 2 * p - 1 ≤ S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hUcard]
      have hp2 : 2 ≤ p := hp.two_le
      have hmul : p * (M + 1) = p * M + p := by ring
      omega
    rcases exists_card_eq_prime_sum_eq_zero hp hScard a with ⟨T, hTsub, hTcard, hTsum⟩
    have hTdisj : ∀ k : Fin M, Disjoint (B k) T := by
      intro k
      rw [Finset.disjoint_right]
      intro x hxT hxBk
      have hxS := Finset.mem_sdiff.mp (hTsub hxT)
      exact hxS.2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hxBk⟩)
    let B' : Fin (M + 1) → Finset (Fin n) := fun k ↦
      if hk : k.1 < M then B ⟨k.1, hk⟩ else T
    refine ⟨B', ?_, ?_, ?_⟩
    · intro k₁ k₂ hne
      simp only [B']
      split_ifs with h1 h2 h2
      · exact hBdisj fun heq ↦ hne (Fin.ext (congrArg (fun x : Fin M ↦ x.1) heq))
      · exact hTdisj ⟨k₁.1, h1⟩
      · exact (hTdisj ⟨k₂.1, h2⟩).symm
      · exfalso
        exact hne (Fin.ext (by omega))
    · intro k
      simp only [B']
      split_ifs with hk
      · exact hBcard ⟨k.1, hk⟩
      · exact hTcard
    · intro k
      simp only [B']
      split_ifs with hk
      · exact hBzero ⟨k.1, hk⟩
      · rw [linearFormEval_def]
        exact hTsum

/-- Greedy extraction of `M` pairwise disjoint `p`-element zero-sum blocks from `Fin n` whenever
`p * M + (2 * p - 2) ≤ n`. -/
theorem exists_disjoint_zero_sum_blocks {p n : ℕ} (hp : Nat.Prime p) (a : Fin n → ZMod p)
    (M : ℕ) (hM : p * M + (2 * p - 2) ≤ n) :
    ∃ B : Fin M → Finset (Fin n),
      (Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (∀ k, (B k).card = p) ∧
      (∀ k, linearFormEval a (B k) = 0) := by
  refine exists_disjoint_zero_sum_blocks_sharp hp a M fun _ ↦ ?_
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- Greedy `t × m` grid of pairwise disjoint `p`-element zero-sum blocks in `Fin n` with
`t ≥ n / (p * m) - 2`. -/
theorem exists_block_grid_egz {p m n : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (a : Fin n → ZMod p) :
    ∃ (t : ℕ) (X : Fin t → Fin m → Finset (Fin n)),
      (n : ℝ) / ((p : ℝ) * (m : ℝ)) - 2 ≤ (t : ℝ) ∧
      (Pairwise fun u v : Fin t × Fin m ↦ Disjoint (X u.1 u.2) (X v.1 v.2)) ∧
      (∀ i j, (X i j).card = p) ∧
      (∀ i j, linearFormEval a (X i j) = 0) := by
  let M : ℕ := (n - (p - 1)) / p
  let t : ℕ := M / m
  have hp2 : 2 ≤ p := hp.two_le
  have htmBound : t * m ≠ 0 → p * (t * m) + (p - 1) ≤ n := by
    intro htmNe
    have htPos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ htmNe (by simp [ht0])
    have hMpos : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
      have : t = 0 := by simp [t, hM0]
      omega
    have hnGe : p - 1 ≤ n := by
      by_contra hlt
      have hsub0 : n - (p - 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      have : M = 0 := by simp [M, hsub0]
      omega
    have htmLeM : t * m ≤ M := Nat.div_mul_le_self M m
    have hpMLe : p * M ≤ n - (p - 1) := Nat.mul_div_le (n - (p - 1)) p
    have h1 : p * (t * m) ≤ p * M := Nat.mul_le_mul_left p htmLeM
    omega
  rcases exists_disjoint_zero_sum_blocks_sharp hp a (t * m) htmBound with
    ⟨B, hBdisj, hBcard, hBzero⟩
  let X : Fin t → Fin m → Finset (Fin n) := fun i j ↦ B (finProdFinEquiv (i, j))
  refine ⟨t, X, ?_, ?_, fun i j ↦ hBcard _, fun i j ↦ hBzero _⟩
  · have hMrem : n - (p - 1) ≤ p * M + (p - 1) := by
      have hdm : p * M + (n - (p - 1)) % p = n - (p - 1) := Nat.div_add_mod (n - (p - 1)) p
      have hmod : (n - (p - 1)) % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos)
      omega
    have hnM : n ≤ p * M + 2 * p - 2 := by omega
    have hMt : M ≤ m * t + (m - 1) := by
      have hdm : m * t + M % m = M := Nat.div_add_mod M m
      have hmod : M % m ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
      omega
    have hpM : p * M ≤ p * m * t + p * (m - 1) := by
      calc p * M ≤ p * (m * t + (m - 1)) := Nat.mul_le_mul_left p hMt
        _ = p * m * t + p * (m - 1) := by ring
    have hpm : p * (m - 1) + p = p * m := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hm]
    have hnNat : n ≤ p * m * (t + 2) := by
      have h1 : p ≤ p * m := Nat.le_mul_of_pos_right p (by omega)
      have h2 : p * m * (t + 2) = p * m * t + p * m + p * m := by ring
      omega
    have hnReal : (n : ℝ) ≤ ((p : ℝ) * (m : ℝ)) * ((t : ℝ) + 2) := by
      exact_mod_cast hnNat
    have hpmPos : (0 : ℝ) < (p : ℝ) * (m : ℝ) := by positivity
    have hdiv : (n : ℝ) / ((p : ℝ) * (m : ℝ)) ≤ (t : ℝ) + 2 :=
      (div_le_iff₀ hpmPos).mpr (by linarith)
    linarith
  · intro u v huv
    exact hBdisj (finProdFinEquiv.injective.ne huv)

end ZeroSumBlocks

end Papers.arxiv_2408_06812
